/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Basic
public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.PassHelpers
public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.StageExprs
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proofs for Pass 4 (Greedy Disjoint Positive Pigeon Scan)
(`Vibesat.Proofs.Cardinality.Pass4`)

Factored into three stage theorems matching `StageExprs`:
1. `card_pass4_check_wp` — checks whether arena clause `cref` is a fresh positive pigeon clause.
2. `card_pass4_mark_wp` — marks `pused[v] = 1` for each unassigned literal in `cref` and refutes
   (`h.inconsistent := 1`, returns `20ULL`) once `pigeons + 1 > holes`.
3. `card_pass4_wp` — outer arena loop over `cref + 3 ≤ alen` returning `1ULL` if no refutation.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality

/-! ## Pure BitVec & Signed-`i8` Helpers -/

private theorem bv32_and1_eq0_iff (x : BitVec 32) :
    (x &&& 1#32) = 0#32 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht
    have h1 : 1 % 2 ^ 32 = 1 := rfl
    have h0 : 0 % 2 ^ 32 = 0 := rfl
    rw [h1, h0, Nat.and_one_is_mod] at ht
    exact ht
  · intro heven
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 32 = 1 := rfl
    have h0 : 0 % 2 ^ 32 = 0 := rfl
    rw [h1, h0, Nat.and_one_is_mod]
    exact heven

private theorem bv32_ushr1_toNat (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem bv8_sext32_eq_zero_iff (x : BitVec 8) :
    BitVec.signExtend 32 x = 0#32 ↔ x = 0#8 := by
  constructor
  · intro h
    have htr := congrArg (BitVec.setWidth 8) h
    have hx : BitVec.setWidth 8 (BitVec.signExtend 32 x) = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
      simp [hi, show i < 32 by omega]
    rw [hx] at htr
    exact htr
  · rintro rfl; decide

private theorem bv8_vals_eq_ff_of_sext32 {lv : BitVec 8}
    (hdom : lv = 0#8 ∨ lv = 1#8 ∨ lv = 0xFF#8)
    (hnotgt : ¬ (BitVec.slt 0#32 (BitVec.signExtend 32 lv) = true))
    (hne0 : BitVec.signExtend 32 lv ≠ 0#32) :
    lv = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · exact absurd (by decide) hne0
  · exfalso; exact hnotgt (by decide)
  · rfl

private theorem arenaClauseGarb_false_of_mask {ar : List (BitVec 32)} {cref : Nat}
    (hlt : cref < ar.length)
    (hmask : (ar[cref] &&& (524288#32 ||| 4194304#32)) = 0#32) :
    arenaClauseGarb ar cref = false := by
  unfold arenaClauseGarb arenaHdr
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  have hgarb : (ar[cref] &&& 0x00080000#32) = 0#32 := by
    have hsub : (524288#32 ||| 4194304#32) &&& 0x00080000#32 = 0x00080000#32 := by decide
    calc ar[cref] &&& 0x00080000#32
        = ar[cref] &&& ((524288#32 ||| 4194304#32) &&& 0x00080000#32) := by rw [hsub]
      _ = (ar[cref] &&& (524288#32 ||| 4194304#32)) &&& 0x00080000#32 := by rw [BitVec.and_assoc]
      _ = 0#32 &&& 0x00080000#32 := by rw [hmask]
      _ = 0#32 := by decide
  simp [hgarb]

/-- Clause check predicate established by `card_pass4_check_wp` on `0 ..< k`. -/
@[expose] public def Pass4ClauseChecked (cv cref : Nat) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (par csz pused : List (BitVec 32)) (bound : Nat) : Prop :=
  ∀ k < bound,
    let lit := (ar[cref + 3 + k]?.getD 0#32).toNat
    lit < 2 * cv ∧
    (vals[lit]?.getD 0#8 = 0xFF#8 ∨
     (vals[lit]?.getD 0#8 = 0#8 ∧ lit % 2 = 0 ∧
      (par[lit / 2]?.getD 0xFFFFFFFF#32).toNat ∈ ValidHoles cv par csz ∧
      pused[lit / 2]? = some 0#32))

/-! ## 1. `card_pass4_check_wp` -/

private structure Pass4CheckSt where
  posCnt : BitVec 32
  j : BitVec 32

/-- FrameCalc WP proof for `cardPass4CheckExpr`: checks every literal `0 ..< sz` of arena clause
`cref`, jumping to `J_chk (ok, pos_cnt, j, ())` with `ok = true → Pass4ClauseChecked ... sz`. -/
public theorem card_pass4_check_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par csz deg seen pused : List (BitVec 32)} {Frm : Mem 64 → Prop} {m0 : Mem 64}
    {cref : BitVec 64} {sz : BitVec 32}
    {J_chk : Cont [.bool, i32, i32]} {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hparL : par.length = 2 * h.max_vars.toNat)
    (hcszL : csz.length = 2 * h.max_vars.toNat)
    (hpusedL : pused.length = h.cur_vars.toNat)
    (hFlat : CardFlatInv F_cur h.cur_vars.toNat par csz)
    (hBound : cref.toNat + 3 + sz.toNat ≤ h.arena_len.toNat)
    (hm0 : (CardMem hp h vs par csz deg seen pused ⋆ Frm) m0)
    (hJ_chk : ∀ (ok : Bool) (posCnt j : BitVec 32),
      (ok = true →
        Pass4ClauseChecked h.cur_vars.toNat cref.toNat vs.arena vs.values par csz pused sz.toNat) →
      J_chk (ok, posCnt, j, ()) m0) :
    wp Γ Q X
      (cardPass4CheckExpr (h.cur_vars * 2#64) h.values h.work_stk1 h.work_stk2
        (h.tarjan_reach + h.cur_vars * 4#64) h.arena cref sz J_chk) m0 := by
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hAcapLt : h.arena_cap.toNat < 2 * dimacsBound := hb.dense.arena_cap_lt
  have hAlenLe : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.dense.arena_len_le
  have hvalsL : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
  have harL : vs.arena.length = h.arena_cap.toNat := hl .arena (by decide)
  have hNlits : (h.cur_vars * 2#64).toNat = 2 * h.cur_vars.toNat := by
    unfold dimacsBound at hMvLt; bv_omega
  dsimp only [cardPass4CheckExpr]
  refine wp_while_state (fun st : Pass4CheckSt => (st.posCnt, st.j, ()))
    (fun st => sz.toNat - st.j.toNat)
    (fun st ml => ml = m0 ∧ st.j.toNat ≤ sz.toNat ∧
      Pass4ClauseChecked h.cur_vars.toNat cref.toNat vs.arena vs.values par csz pused st.j.toNat)
    (fun _ hJw => hJw ⟨0#32, 0#32⟩ m0 ⟨rfl, Nat.zero_le _, fun _ hk => by cases hk⟩)
    (fun _ ⟨posC, jC⟩ ml ⟨hml, hj_le, hChkC⟩ ih => ?_)
  rw [hml]
  dsimp only [Blocks.get] at hj_le hChkC ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- jC < sz && lit >= nlits -> J_chk (false, ...)
        intro h; cases h
    · ftactic =>
        -- jC < sz && lit < nlits && lv > 0 -> J_chk (false, ...)
        intro h; cases h
    · ftactic =>
        -- jC < sz && lit < nlits && lv <= 0 -> enter J_lit join
        have hj_lt : jC.toNat < sz.toNat := by bv_omega
        have hj1 : (jC + 1#32).toNat = jC.toNat + 1 := by unfold dimacsBound at hAcapLt; bv_omega
        have hidx_ar' : (cref.toNat + 3 + jC.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            cref.toNat + 3 + jC.toNat := by
          unfold dimacsBound at hAcapLt; omega
        let litBv : BitVec 32 := vs.arena[cref.toNat + 3 + jC.toNat]'(by omega)
        have hlit_get : (vs.arena[cref.toNat + 3 + jC.toNat]?.getD 0#32) = litBv := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hlit_lt : litBv.toNat < 2 * h.cur_vars.toNat := by
          have h' : ¬ ((h.cur_vars * 2#64).toNat ≤
              (vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]).toNat % 2 ^ 64) := by
            assumption
          have h'' : ¬ (2 * h.cur_vars.toNat ≤ litBv.toNat % 2 ^ 64) := by
            simpa only [hidx_ar', hNlits] using h'
          have h32 := litBv.isLt
          omega
        let lvBv : BitVec 8 := vs.values[litBv.toNat]'(by omega)
        have hlv_get : vs.values[litBv.toNat]?.getD 0#8 = lvBv := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hdom : lvBv = 0#8 ∨ lvBv = 1#8 ∨ lvBv = 0xFF#8 := by
          have hd := hw.vals_domain litBv.toNat hlit_lt
          rwa [hlv_get] at hd
        have hlit_ar_eq :
            vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega) = litBv := by
          simp only [hidx_ar']; rfl
        have hlit_ar_lt :
            (vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)).toNat < vs.values.length := by
          rw [hlit_ar_eq]; omega
        have hnotgt : ¬ (BitVec.slt 0#32 (BitVec.signExtend 32 lvBv) = true) := by
          have h' : BitVec.slt 0#32
              (BitVec.signExtend 32 (vs.values[(vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)).toNat]'hlit_ar_lt)) =
              false := by
            assumption
          have h'' : BitVec.slt 0#32 (BitVec.signExtend 32 lvBv) = false := by
            simpa only [hlit_ar_eq] using h'
          rw [h'']; decide
        refine wp_join_state (fun st : Bool × BitVec 32 => (st.1, st.2, ()))
          (fun st m' => m' = m0 ∧
            (vs.values[litBv.toNat]?.getD 0#8 = 0xFF#8 ∨
             (vs.values[litBv.toNat]?.getD 0#8 = 0#8 ∧ litBv.toNat % 2 = 0 ∧
              (par[litBv.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
                ValidHoles h.cur_vars.toNat par csz ∧
              pused[litBv.toNat / 2]? = some 0#32))) ?_ ?_
        · intro _ ⟨_, posN⟩ m' ⟨hm', hThis⟩
          rw [hm']
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ih ⟨posN, jC + 1#32⟩ m0 (by dsimp only; omega)
                ⟨rfl, by dsimp only; omega, fun k hk => ?_⟩
              dsimp only at hk
              rw [hj1] at hk
              by_cases hkj : k = jC.toNat
              · subst hkj
                dsimp only
                rw [hlit_get]
                exact ⟨hlit_lt, hThis⟩
              · exact hChkC k (by omega)
        · intro J_lit hJ_lit
          have hv_lt : litBv.toNat / 2 < h.cur_vars.toNat := by omega
          have hv_ushr : (litBv >>> (1 : Nat)).toNat = litBv.toNat / 2 :=
            bv32_ushr1_toNat litBv
          let rBv : BitVec 32 := par[litBv.toNat / 2]'(by omega)
          have hpar_v : par[litBv.toNat / 2]? = some rBv :=
            List.getElem?_eq_getElem (by omega)
          have hr_lt_of_ne : rBv ≠ 0xFFFFFFFF#32 → rBv.toNat < h.cur_vars.toNat := by
            intro hr_ne
            rcases hFlat.1 (litBv.toNat / 2) hv_lt with hs | ⟨r, hr, hpr, _⟩
            · rw [hpar_v] at hs; exact absurd (Option.some.inj hs) hr_ne
            · rw [hpar_v] at hpr
              have heq := Option.some.inj hpr
              rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                unfold dimacsBound at hMvLt; omega)]
              exact hr
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- lv == 0 && lit & 1 != 0 -> J_chk (false, ...)
                intro h; cases h
            · ftactic =>
                -- lv == 0 && lit & 1 == 0 && par[v] == 0xFFFFFFFF -> J_chk (false, ...)
                intro h; cases h
            · ftactic =>
                -- lv == 0 && lit & 1 == 0 && par[v] != 0xFFFFFFFF && csz[r] < 2
                intro h; cases h
            · ftactic =>
                -- lv == 0 && lit & 1 == 0 && par[v] != 0xFFFFFFFF && csz[r] >= 2 && pused[v] != 0
                intro h; cases h
            · ftactic =>
                -- lv == 0 && lit & 1 == 0 && par[v] != 0xFFFFFFFF && csz[r] >= 2 && pused[v] == 0
                have hlv0_sext : BitVec.signExtend 32 lvBv = 0#32 := by
                  have h' : BitVec.signExtend 32
                      (vs.values[(vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)).toNat]'hlit_ar_lt) =
                      0#32 := by
                    assumption
                  simpa only [hlit_ar_eq] using h'
                have hlv0 : lvBv = 0#8 := (bv8_sext32_eq_zero_iff lvBv).mp hlv0_sext
                have heven_bv : (litBv &&& 1#32) = 0#32 := by
                  have h' :
                      ((vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)) &&& 1#32) =
                      0#32 := by
                    assumption
                  simpa only [hlit_ar_eq] using h'
                have heven : litBv.toNat % 2 = 0 := (bv32_and1_eq0_iff litBv).mp heven_bv
                have hlit_ushr_eq :
                    ((vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)) >>> (1 : Nat)).toNat =
                    litBv.toNat / 2 := by
                  rw [hlit_ar_eq]; exact hv_ushr
                have hr_ne_sent : rBv ≠ 0xFFFFFFFF#32 := by
                  have h' :
                      par[((vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)) >>>
                        (1 : Nat)).toNat]'(by rw [hlit_ushr_eq]; omega) ≠ 4294967295#32 := by
                    assumption
                  simpa only [hlit_ushr_eq] using h'
                have hr_lt : rBv.toNat < h.cur_vars.toNat := hr_lt_of_ne hr_ne_sent
                have hcsz_ge2 : 2 ≤ (csz[rBv.toNat]?.getD 0#32).toNat := by
                  have hpar_eq :
                      par[((vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)) >>>
                        (1 : Nat)).toNat]'(by rw [hlit_ushr_eq]; omega) = rBv := by
                    simp only [hlit_ushr_eq]; rfl
                  have h' :
                      ¬ ((csz[(par[((vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)) >>>
                        (1 : Nat)).toNat]'(by rw [hlit_ushr_eq]; omega)).toNat]'(by
                          rw [hpar_eq]; omega)).toNat < BitVec.toNat 2#32) := by
                    assumption
                  have h2 : BitVec.toNat 2#32 = 2 := rfl
                  have h'' : ¬ (csz[rBv.toNat].toNat < 2) := by
                    simpa only [hpar_eq, h2] using h'
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  omega
                have hvh : (par[litBv.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
                    ValidHoles h.cur_vars.toNat par csz := by
                  rw [hpar_v, Option.getD_some]
                  exact hFlat.2.2 (litBv.toNat / 2) hv_lt rBv hpar_v hr_ne_sent hcsz_ge2
                have hpu0 : pused[litBv.toNat / 2]? = some 0#32 := by
                  have h' :
                      pused[((vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)) >>>
                        (1 : Nat)).toNat]'(by rw [hlit_ushr_eq]; omega) = 0#32 := by
                    assumption
                  have h'' : pused[litBv.toNat / 2]'(by omega) = 0#32 := by
                    simpa only [hlit_ushr_eq] using h'
                  rw [List.getElem?_eq_getElem (by omega), h'']
                exact hJ_lit (true, posC + 1#32) m0
                  ⟨rfl, .inr ⟨by rw [hlv_get, hlv0], heven, hvh, hpu0⟩⟩
            · ftactic =>
                -- lv != 0 (and lv <= 0) -> lv = 0xFF
                have hne0_sext : BitVec.signExtend 32 lvBv ≠ 0#32 := by
                  have h' : BitVec.signExtend 32
                      (vs.values[(vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)).toNat]'hlit_ar_lt) ≠
                      0#32 := by
                    assumption
                  simpa only [hlit_ar_eq] using h'
                have hlv_ff : lvBv = 0xFF#8 :=
                  bv8_vals_eq_ff_of_sext32 hdom hnotgt hne0_sext
                exact hJ_lit (true, posC) m0 ⟨rfl, .inl (by rw [hlv_get, hlv_ff])⟩
    · ftactic =>
        -- jC >= sz: exit check loop with ok = true
        intro _
        have hj_eq : jC.toNat = sz.toNat := by bv_omega
        rw [hj_eq] at hChkC
        exact hChkC

/-! ## 2. `card_pass4_mark_wp` -/

private structure Pass4MarkSt where
  j : BitVec 32
  pused : List (BitVec 32)

/-- FrameCalc WP proof for `cardPass4MarkExpr`: marks `pused[v] := 1` for all unassigned positive
literals of verified clause `cref`, increments `pigeons`, and refutes (`h.inconsistent := 1`,
returns `20ULL`) once `pigeons + 1 > holes`. -/
public theorem card_pass4_mark_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par csz deg seen pused0 : List (BitVec 32)} {Frm : Mem 64 → Prop} {m0 : Mem 64}
    {cref pigeons holes : BitVec 64} {sz : BitVec 32} {pigList : List (List Nat)}
    {J_mark : Cont [i64, i32]} {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64)
    (hpusedL0 : pused0.length = h.cur_vars.toNat)
    (hFlat : CardFlatInv F_cur h.cur_vars.toNat par csz)
    (hPig0 : CardPigeonInv F_cur h.cur_vars.toNat par csz pused0 pigList)
    (hHolesEq : holes.toNat = (ValidHoles h.cur_vars.toNat par csz).length)
    (hPigLen : pigeons.toNat = pigList.length)
    (hPigLe : pigeons.toNat ≤ holes.toNat)
    (hCrefIn : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hNotGarb : arenaClauseGarb vs.arena cref.toNat = false)
    (hSzEq : sz.toNat = arenaClauseSize vs.arena cref.toNat)
    (hBound : cref.toNat + 3 + sz.toNat ≤ h.arena_len.toNat)
    (hChecked :
      Pass4ClauseChecked h.cur_vars.toNat cref.toNat vs.arena vs.values par csz pused0 sz.toNat)
    (hm0 : (CardMem hp h vs par csz deg seen pused0 ⋆ Frm) m0)
    (hRet20 : F0.Unsat → ∀ pused' m',
      pused'.length = h.cur_vars.toNat →
      (CardMem hp (h.set_inconsistent 1#64) vs par csz deg seen pused' ⋆ Frm) m' →
      Q (20#64, ()) m')
    (hJ_mark : ∀ pusedN pigListN mN,
      pusedN.length = h.cur_vars.toNat →
      (pigeons + 1#64).toNat = pigListN.length →
      (pigeons + 1#64).toNat ≤ holes.toNat →
      CardPigeonInv F_cur h.cur_vars.toNat par csz pusedN pigListN →
      (CardMem hp h vs par csz deg seen pusedN ⋆ Frm) mN →
      J_mark (pigeons + 1#64, sz, ()) mN) :
    wp Γ Q X
      (cardPass4MarkExpr hp h.values (h.tarjan_reach + h.cur_vars * 4#64) h.arena
        cref pigeons holes sz J_mark) m0 := by
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hAcapLt : h.arena_cap.toNat < 2 * dimacsBound := hb.dense.arena_cap_lt
  have hAlenLe : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.dense.arena_len_le
  have hvalsL : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
  have harL : vs.arena.length = h.arena_cap.toNat := hl .arena (by decide)
  have hHolesLeCv : holes.toNat ≤ h.cur_vars.toNat := by
    rw [hHolesEq]; unfold ValidHoles
    calc ((List.range h.cur_vars.toNat).filter _).length ≤ (List.range h.cur_vars.toNat).length :=
          List.length_filter_le _ _
      _ = h.cur_vars.toNat := List.length_range
  dsimp only [cardPass4MarkExpr]
  refine wp_while_state (fun st : Pass4MarkSt => (st.j, ()))
    (fun st => sz.toNat - st.j.toNat)
    (fun st ml =>
      st.j.toNat ≤ sz.toNat ∧
      st.pused.length = h.cur_vars.toNat ∧
      (∀ v < h.cur_vars.toNat, pused0[v]? = some 1#32 → st.pused[v]? = some 1#32) ∧
      (∀ k < st.j.toNat,
        let lit := (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat
        vs.values[lit]?.getD 0#8 = 0#8 → st.pused[lit / 2]? = some 1#32) ∧
      (CardMem hp h vs par csz deg seen st.pused ⋆ Frm) ml)
    (fun _ hJw =>
      hJw ⟨0#32, pused0⟩ m0
        ⟨Nat.zero_le _, hpusedL0, fun _ _ h => h, (fun _ hk => nomatch hk), hm0⟩)
    (fun _ ⟨jC, pusedC⟩ ml ⟨hj_le, hpuL, hMonoC, hMarkedC, hmC⟩ ih => ?_)
  dsimp only [Blocks.get] at hj_le hpuL hMonoC hMarkedC hmC ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- jC < sz
        have hj_lt : jC.toNat < sz.toNat := by bv_omega
        have hj1 : (jC + 1#32).toNat = jC.toNat + 1 := by unfold dimacsBound at hAcapLt; bv_omega
        have hidx_ar : ((cref + 3#64 + BitVec.setWidth 64 jC) * 4#64).toNat / 4 =
            cref.toNat + 3 + jC.toNat := by
          unfold dimacsBound at hAcapLt; bv_omega
        have hidx_ar' : (cref.toNat + 3 + jC.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            cref.toNat + 3 + jC.toNat := by
          unfold dimacsBound at hAcapLt; omega
        let litBv : BitVec 32 := vs.arena[cref.toNat + 3 + jC.toNat]'(by omega)
        have hlit_get : vs.arena[cref.toNat + 3 + jC.toNat]?.getD 0#32 = litBv := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hlit_lt : litBv.toNat < 2 * h.cur_vars.toNat := by
          have hc := hChecked jC.toNat hj_lt
          dsimp only at hc; rw [hlit_get] at hc; exact hc.1
        have hv_lt : litBv.toNat / 2 < h.cur_vars.toNat := by omega
        have hv_ushr : (litBv >>> (1 : Nat)).toNat = litBv.toNat / 2 :=
          bv32_ushr1_toNat litBv
        let lvBv : BitVec 8 := vs.values[litBv.toNat]'(by omega)
        have hlv_get : vs.values[litBv.toNat]?.getD 0#8 = lvBv := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        refine wp_join0 (fun m' => ∃ pusedN : List (BitVec 32),
            pusedN.length = h.cur_vars.toNat ∧
            (∀ v < h.cur_vars.toNat, pused0[v]? = some 1#32 → pusedN[v]? = some 1#32) ∧
            (∀ k < jC.toNat + 1,
              let lit := (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat
              vs.values[lit]?.getD 0#8 = 0#8 → pusedN[lit / 2]? = some 1#32) ∧
            (CardMem hp h vs par csz deg seen pusedN ⋆ Frm) m') ?_ ?_
        · intro _ m' ⟨pusedN, hpuNL, hMonoN, hMarkedN, hmN⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ih ⟨jC + 1#32, pusedN⟩ m' (by dsimp only; omega)
                ⟨by dsimp only; omega, hpuNL, hMonoN, by dsimp only; rw [hj1]; exact hMarkedN, hmN⟩
        · intro J_m hJ_m
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- lv == 0: store pused[lit >> 1] = 1
                rename_i m_s pk_p hpk_p _ hm_s
                have hpk_eq : pk_p = pusedC.set (litBv.toNat / 2) 1#32 := by
                  rw [hpk_p]
                  have h1 :
                      (vs.arena[((cref + 3#64 + BitVec.setWidth 64 jC) * 4#64).toNat / 4]'(by
                        rw [hidx_ar]; omega) >>> (1 : Nat)).toNat =
                      litBv.toNat / 2 := by
                    simp only [hidx_ar]
                    exact hv_ushr
                  rw [h1]
                rw [hpk_eq] at hm_s
                refine ⟨pusedC.set (litBv.toNat / 2) 1#32, by simp [hpuL], ?_, ?_,
                  by framecalc using hm_s⟩
                · intro v hv hp1
                  by_cases hvv : v = litBv.toNat / 2
                  · subst hvv; exact List.getElem?_set_self (by omega)
                  · rw [List.getElem?_set_ne (Ne.symm hvv)]; exact hMonoC v hv hp1
                · intro k hk h0
                  by_cases hkj : k = jC.toNat
                  · subst hkj
                    rw [hlit_get]
                    exact List.getElem?_set_self (by omega)
                  · by_cases hvv :
                        (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat / 2 = litBv.toNat / 2
                    · rw [hvv]; exact List.getElem?_set_self (by omega)
                    · rw [List.getElem?_set_ne (Ne.symm hvv)]
                      exact hMarkedC k (by omega) h0
            · ftactic =>
                -- lv != 0: pused unchanged
                have hlit_ar_eq :
                    vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega) = litBv := by
                  simp only [hidx_ar']; rfl
                have hlit_ar_lt :
                    (vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)).toNat <
                    vs.values.length := by
                  rw [hlit_ar_eq]; omega
                have hlv_ne0 : lvBv ≠ 0#8 := by
                  have h' : BitVec.signExtend 32
                      (vs.values[(vs.arena[(cref.toNat + 3 + jC.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar']; omega)).toNat]'hlit_ar_lt) ≠
                      0#32 := by
                    assumption
                  have h'' : BitVec.signExtend 32 lvBv ≠ 0#32 := by
                    simpa only [hlit_ar_eq] using h'
                  intro heq; exact h'' ((bv8_sext32_eq_zero_iff lvBv).mpr heq)
                refine ⟨pusedC, hpuL, hMonoC, ?_, hmC⟩
                intro k hk h0
                by_cases hkj : k = jC.toNat
                · subst hkj
                  rw [hlit_get, hlv_get] at h0
                  exact absurd h0 hlv_ne0
                · exact hMarkedC k (by omega) h0
    · ftactic =>
        -- jC >= sz && pigeons + 1 > holes -> F0.Unsat! Store h.inconsistent := 1 and return 20ULL
        have hj_eq : jC.toNat = sz.toNat := by bv_omega
        rw [hj_eq] at hMarkedC
        let P_new := clausePigeonVars vs.values (arenaClauseLits vs.arena cref.toNat)
        have hValid := pass4_clause_valid hw hl0 hCrefIn hNotGarb hSzEq (by omega) hChecked
        have hNewFresh : ∀ v ∈ P_new, v < h.cur_vars.toNat ∧
            (par[v]?.getD 0xFFFFFFFF#32).toNat ∈ ValidHoles h.cur_vars.toNat par csz ∧
            pused0[v]? = some 0#32 ∧ pusedC[v]? = some 1#32 := by
          intro v hv
          obtain ⟨h1, h2, h3⟩ := hValid.1 v hv
          refine ⟨h1, h2, h3, ?_⟩
          obtain ⟨l, hl_mem, hl0_eq, rfl⟩ := mem_clausePigeonVars_iff.mp hv
          have hbd' :
              cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by omega
          obtain ⟨k, hk, hl_eq⟩ := (arenaClauseLits_mem_iff hbd').mp hl_mem
          subst hl_eq
          exact hMarkedC k (by omega) hl0_eq
        have hPigN : CardPigeonInv F_cur h.cur_vars.toNat par csz pusedC (pigList ++ [P_new]) :=
          cardPigeonInv_snoc hPig0 hMonoC hNewFresh hValid.2
        have hpig1 : (pigeons + 1#64).toNat = pigeons.toNat + 1 := by
          unfold dimacsBound at hMvLt; bv_omega
        have hGt : (ValidHoles h.cur_vars.toNat par csz).length < (pigList ++ [P_new]).length := by
          have h' : holes.toNat < (pigeons.toNat + BitVec.toNat 1#64) % 2 ^ 64 := by assumption
          have h1 : BitVec.toNat 1#64 = 1 := rfl
          rw [h1] at h'
          rw [List.length_append, List.length_singleton]
          unfold dimacsBound at hMvLt; omega
        have hUnsat : F0.Unsat := card_unsat_of_pigeons_gt_holes hw.ext_sound hFlat hPigN hGt
        exact hRet20 hUnsat pusedC _ hpuL
          (by dsimp only [CardMem, FullHdr.set_inconsistent]; framecalc)
    · ftactic =>
        -- jC >= sz && pigeons + 1 <= holes -> J_mark (pigeons + 1, sz, ())
        have hj_eq : jC.toNat = sz.toNat := by bv_omega
        have hj_bv : jC = sz := BitVec.eq_of_toNat_eq hj_eq
        rw [hj_eq] at hMarkedC
        let P_new := clausePigeonVars vs.values (arenaClauseLits vs.arena cref.toNat)
        have hValid := pass4_clause_valid hw hl0 hCrefIn hNotGarb hSzEq (by omega) hChecked
        have hNewFresh : ∀ v ∈ P_new, v < h.cur_vars.toNat ∧
            (par[v]?.getD 0xFFFFFFFF#32).toNat ∈ ValidHoles h.cur_vars.toNat par csz ∧
            pused0[v]? = some 0#32 ∧ pusedC[v]? = some 1#32 := by
          intro v hv
          obtain ⟨h1, h2, h3⟩ := hValid.1 v hv
          refine ⟨h1, h2, h3, ?_⟩
          obtain ⟨l, hl_mem, hl0_eq, rfl⟩ := mem_clausePigeonVars_iff.mp hv
          have hbd' :
              cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by omega
          obtain ⟨k, hk, hl_eq⟩ := (arenaClauseLits_mem_iff hbd').mp hl_mem
          subst hl_eq
          exact hMarkedC k (by omega) hl0_eq
        have hPigN : CardPigeonInv F_cur h.cur_vars.toNat par csz pusedC (pigList ++ [P_new]) :=
          cardPigeonInv_snoc hPig0 hMonoC hNewFresh hValid.2
        have hpig1 : (pigeons + 1#64).toNat = pigeons.toNat + 1 := by
          unfold dimacsBound at hMvLt; bv_omega
        have hLenN : (pigeons + 1#64).toNat = (pigList ++ [P_new]).length := by
          rw [hpig1, List.length_append, List.length_singleton, hPigLen]
        have hLe : (pigeons + 1#64).toNat ≤ holes.toNat := by
          have h' : ¬ (holes.toNat < (pigeons.toNat + BitVec.toNat 1#64) % 2 ^ 64) := by assumption
          have h1 : BitVec.toNat 1#64 = 1 := rfl
          rw [h1] at h'
          unfold dimacsBound at hMvLt; omega
        rw [hj_bv]
        exact hJ_mark pusedC (pigList ++ [P_new]) ml hpuL hLenN hLe hPigN hmC

/-! ## 3. `card_pass4_wp` -/

private structure Pass4St where
  pigeons : BitVec 64
  cref : BitVec 64
  pused : List (BitVec 32)
  pigList : List (List Nat)

/-- FrameCalc WP proof for `cardPass4Expr`: scans the arena for pairwise-disjoint positive pigeon
clauses over valid AMO holes, returning `20ULL` (with `F0.Unsat` and `h.inconsistent = 1#64`) if
`pigeons > holes`, or `1ULL` if the scan finishes. -/
public theorem card_pass4_wp {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par csz deg seen pused0 : List (BitVec 32)} {Frm : Mem 64 → Prop} {m0 : Mem 64}
    {holes : BitVec 64} {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64)
    (hparL : par.length = 2 * h.max_vars.toNat)
    (hcszL : csz.length = 2 * h.max_vars.toNat)
    (hpusedL0 : pused0.length = h.cur_vars.toNat)
    (hFlat : CardFlatInv F_cur h.cur_vars.toNat par csz)
    (hHolesEq : holes.toNat = (ValidHoles h.cur_vars.toNat par csz).length)
    (hm0 : (CardMem hp h vs par csz deg seen pused0 ⋆ Frm) m0)
    (hRet1 : ∀ pused' m',
      pused'.length = h.cur_vars.toNat →
      (CardMem hp h vs par csz deg seen pused' ⋆ Frm) m' →
      Q (1#64, ()) m')
    (hRet20 : F0.Unsat → ∀ pused' m',
      pused'.length = h.cur_vars.toNat →
      (CardMem hp (h.set_inconsistent 1#64) vs par csz deg seen pused' ⋆ Frm) m' →
      Q (20#64, ()) m') :
    wp Γ Q X
      (cardPass4Expr hp (h.cur_vars * 2#64) h.values h.work_stk1 h.work_stk2
        (h.tarjan_reach + h.cur_vars * 4#64) holes) m0 := by
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hAcapLt : h.arena_cap.toNat < 2 * dimacsBound := hb.dense.arena_cap_lt
  have hAlenLe : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.dense.arena_len_le
  have harL : vs.arena.length = h.arena_cap.toNat := hl .arena (by decide)
  dsimp only [cardPass4Expr]
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Outer exit join J_ret1 (for break -> ret 1ULL)
      refine wp_join_state (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) => (st.1, st.2.1, ()))
        (fun st m' => st.2.2.length = h.cur_vars.toNat ∧
          (CardMem hp h vs par csz deg seen st.2.2 ⋆ Frm) m') ?_ ?_
      · intro _ st m' ⟨hpuL, hm'⟩
        sym =>
          fsteps_nogrp
          ftactic => exact hRet1 st.2.2 m' hpuL hm'
      · intro J_ret1 hJ_ret1
        refine wp_while_state (fun st : Pass4St => (st.pigeons, st.cref, ()))
          (fun st => h.arena_len.toNat - st.cref.toNat)
          (fun st ml =>
            st.cref.toNat ≤ h.arena_len.toNat ∧
            (st.cref.toNat + 3 ≤ h.arena_len.toNat →
              st.cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
            st.pused.length = h.cur_vars.toNat ∧
            st.pigeons.toNat = st.pigList.length ∧
            st.pigeons.toNat ≤ holes.toNat ∧
            CardPigeonInv F_cur h.cur_vars.toNat par csz st.pused st.pigList ∧
            (CardMem hp h vs par csz deg seen st.pused ⋆ Frm) ml)
          (fun _ hJw =>
            hJw ⟨0#64, 0#64, pused0, []⟩ m0
              ⟨Nat.zero_le _,
                fun h3 => arenaClauseRefs_zero_mem hw.arena (by omega),
                hpusedL0, rfl, Nat.zero_le _,
                ⟨(fun _ _ hi => nomatch hi), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩, hm0⟩)
          (fun _ ⟨pigC, crefC, pusedC, pigListC⟩ ml
            ⟨hcr_le, hcr_in, hpuL, hpigLen, hpigLe, hPigC, hmC⟩ ih => ?_)
        dsimp only [Blocks.get] at hcr_le hcr_in hpuL hpigLen hpigLe hPigC hmC ⊢
        sym =>
          fsteps_nogrp
          · ftactic =>
              -- crefC + 3 <= alen
              have hcr3 : crefC.toNat + 3 ≤ h.arena_len.toNat := by
                unfold dimacsBound at hAcapLt; bv_omega
              have hCrefIn : crefC.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := hcr_in hcr3
              have hcr32 : (BitVec.setWidth 32 crefC).toNat = crefC.toNat := by
                unfold dimacsBound at hAcapLt; bv_omega
              refine card_arena_next hNext hb hl hmC ?_
              rw [hcr32]
              let nextNat := arenaNextOff vs.arena h.arena_len.toNat crefC.toNat
              have hNextBds := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat)
                (cref := crefC.toNat) hcr3
              have hNextBv_toNat :
                  (BitVec.setWidth 64 (BitVec.ofNat 32 nextNat)).toNat = nextNat := by
                unfold dimacsBound at hAcapLt
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              sym =>
                fsteps_nogrp
                ftactic =>
                  -- Join J_step: advances crefC -> next
                  refine wp_join_state (fun st : BitVec 64 × List (BitVec 32) × List (List Nat) =>
                      (st.1, ()))
                    (fun st m' =>
                      st.2.1.length = h.cur_vars.toNat ∧
                      st.1.toNat = st.2.2.length ∧
                      st.1.toNat ≤ holes.toNat ∧
                      CardPigeonInv F_cur h.cur_vars.toNat par csz st.2.1 st.2.2 ∧
                      (CardMem hp h vs par csz deg seen st.2.1 ⋆ Frm) m') ?_ ?_
                  · intro _ ⟨pigN, pusedN, pigListN⟩ m' ⟨hpuNL, hpLenN, hpLeN, hPigN, hmN⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        -- next > crefC (next <= crefC is impossible since cref + 3 <= next)
                        have hNextIn : nextNat + 3 ≤ h.arena_len.toNat →
                            nextNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
                          intro h3
                          rcases arenaClauseRefs_next_mem hw.arena hCrefIn with hend | hmem
                          · omega
                          · exact hmem
                        exact ih
                          ⟨pigN, BitVec.setWidth 64 (BitVec.ofNat 32 nextNat), pusedN, pigListN⟩
                          m' (by dsimp only; rw [hNextBv_toNat]; omega)
                          ⟨by dsimp only; rw [hNextBv_toNat]; exact hNextBds.2,
                            by dsimp only; rw [hNextBv_toNat]; exact hNextIn,
                            hpuNL, hpLenN, hpLeN, hPigN, hmN⟩
                  · intro J_step hJ_step
                    have hcr4 : crefC.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = crefC.toNat := by
                      unfold dimacsBound at hAcapLt; omega
                    have hcr2_4 : (crefC.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                        crefC.toNat + 2 := by
                      unfold dimacsBound at hAcapLt; omega
                    have hcr2_mul : ((crefC + 2#64) * 4#64).toNat / 4 = crefC.toNat + 2 := by
                      unfold dimacsBound at hAcapLt; bv_omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          -- hdr & (GARB | DELETED) == 0 && sz >= 2 && cref + 3 + sz <= alen
                          have hmask :
                              (vs.arena[crefC.toNat]'(by omega) &&&
                                (524288#32 ||| 4194304#32)) = 0#32 := by
                            have h' :
                                (vs.arena[crefC.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                                  (524288#32 ||| 4194304#32)) = 0#32 := by
                              assumption
                            simpa only [hcr4] using h'
                          have hNotGarb : arenaClauseGarb vs.arena crefC.toNat = false :=
                            arenaClauseGarb_false_of_mask (by omega) hmask
                          let szBv : BitVec 32 := vs.arena[((crefC + 2#64) * 4#64).toNat / 4]'(by
                            rw [hcr2_mul]; omega)
                          have hSzEq : szBv.toNat = arenaClauseSize vs.arena crefC.toNat := by
                            dsimp only [szBv, arenaClauseSize]
                            simp only [hcr2_mul,
                              List.getElem?_eq_getElem
                                (by omega : crefC.toNat + 2 < vs.arena.length),
                              Option.getD_some]
                          have hBound : crefC.toNat + 3 + szBv.toNat ≤ h.arena_len.toNat := by
                            have h' : (crefC.toNat + BitVec.toNat 3#64 +
                                (vs.arena[(crefC.toNat + 2) % 2 ^ 64 *
                                  (4 % 2 ^ 64) % 2 ^ 64 / 4]).toNat) % 2 ^ 64 ≤
                                h.arena_len.toNat := by assumption
                            have h3_eq : BitVec.toNat 3#64 = 3 := rfl
                            have h'' :
                                (crefC.toNat + 3 +
                                  (vs.arena[crefC.toNat + 2]'(by omega)).toNat) % 2 ^ 64 ≤
                                h.arena_len.toNat := by
                              simpa only [hcr2_4, h3_eq] using h'
                            have hsz_eq2 : szBv = vs.arena[crefC.toNat + 2]'(by omega) := by
                              dsimp only [szBv]; simp only [hcr2_mul]
                            rw [hsz_eq2]
                            have h32 := (vs.arena[crefC.toNat + 2]'(by omega)).isLt
                            unfold dimacsBound at hAcapLt
                            omega
                          -- Join J_chk: receives (ok, pos_cnt, j) from card_pass4_check_wp
                          refine wp_join_state
                            (fun st : Bool × BitVec 32 × BitVec 32 => (st.1, st.2.1, st.2.2, ()))
                            (fun st m' => m' = ml ∧
                              (st.1 = true →
                                Pass4ClauseChecked h.cur_vars.toNat crefC.toNat vs.arena vs.values
                                  par csz pusedC szBv.toNat)) ?_ ?_
                          · intro _ ⟨ok, posCnt, jOut⟩ m' ⟨hm', hOk⟩
                            rw [hm']
                            -- Join J_mark: receives (pigeons', j') from card_pass4_mark_wp
                            refine wp_join_state
                              (fun st :
                                  BitVec 64 × BitVec 32 × List (BitVec 32) × List (List Nat) =>
                                (st.1, st.2.1, ()))
                              (fun st m2 =>
                                st.2.2.1.length = h.cur_vars.toNat ∧
                                st.1.toNat = st.2.2.2.length ∧
                                st.1.toNat ≤ holes.toNat ∧
                                CardPigeonInv F_cur h.cur_vars.toNat par csz st.2.2.1 st.2.2.2 ∧
                                (CardMem hp h vs par csz deg seen st.2.2.1 ⋆ Frm) m2) ?_ ?_
                            · intro _ ⟨pigN, _, pusedN, pigListN⟩ m2
                                ⟨hpuNL, hpLenN, hpLeN, hPigN, hm2⟩
                              exact hJ_step (pigN, pusedN, pigListN) m2
                                ⟨hpuNL, hpLenN, hpLeN, hPigN, hm2⟩
                            · intro J_mark hJ_mark
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    -- ok == true && posCnt >= 1 -> call card_pass4_mark_wp!
                                    have hok_true : ok = true := by assumption
                                    exact card_pass4_mark_wp hb hl hw hl0 hpuL hFlat hPigC hHolesEq
                                      hpigLen hpigLe hCrefIn hNotGarb hSzEq hBound
                                      (hOk hok_true) hmC hRet20
                                      fun pusedN pigListN mN hpuNL hpLenN hpLeN hPigN hmN =>
                                        hJ_mark (pigC + 1#64, szBv, pusedN, pigListN) mN
                                          ⟨hpuNL, hpLenN, hpLeN, hPigN, hmN⟩
                                · ftactic =>
                                    -- posCnt < 1
                                    exact hJ_mark (pigC, jOut, pusedC, pigListC) ml
                                      ⟨hpuL, hpigLen, hpigLe, hPigC, hmC⟩
                                · ftactic =>
                                    -- ok == false
                                    exact hJ_mark (pigC, jOut, pusedC, pigListC) ml
                                      ⟨hpuL, hpigLen, hpigLe, hPigC, hmC⟩
                          · intro J_chk hJ_chk
                            exact card_pass4_check_wp hb hl hw hparL hcszL hpuL hFlat hBound hmC
                              fun ok posCnt j hOk => hJ_chk (ok, posCnt, j) ml ⟨rfl, hOk⟩
                      · ftactic =>
                          -- cref + 3 + sz > alen
                          exact hJ_step (pigC, pusedC, pigListC) ml
                            ⟨hpuL, hpigLen, hpigLe, hPigC, hmC⟩
                      · ftactic =>
                          -- sz < 2
                          exact hJ_step (pigC, pusedC, pigListC) ml
                            ⟨hpuL, hpigLen, hpigLe, hPigC, hmC⟩
                      · ftactic =>
                          -- hdr & (GARB | DELETED) != 0
                          exact hJ_step (pigC, pusedC, pigListC) ml
                            ⟨hpuL, hpigLen, hpigLe, hPigC, hmC⟩
          · ftactic =>
              -- crefC + 3 > alen -> jump to J_ret1
              exact hJ_ret1 (pigC, crefC, pusedC) ml ⟨hpuL, hmC⟩

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
