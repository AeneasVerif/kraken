/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_tarjan_pop_scc
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_tarjan_pop_scc`
(`Proofs.Substitute.kissat_tarjan_pop_scc`)

Verifies `kissat_tarjan_pop_scc_body` against `Spec.Substitute.tarjanPopSccSpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem tarjanPop_mem_open {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h tarjanPopArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.shrink_stk vs.shrink_stk ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R) m := by
  simp only [SubstMem, tarjanPopArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
  framecalc using hm

private theorem tarjanPop_mem_close {hp : BitVec 64} {h h' : FullHdr} (hcfg : h.CfgEq h')
    {vs : ArrVals} {repr' units' trc' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h.repr repr' ⋆
      array (t := i32) h.shrink_stk units' ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.tarjan_reach trc' ⋆ R) m) :
    (SubstMem hp h' tarjanPopArrs
      { vs with repr := repr', shrink_stk := units', tarjan_reach := trc' } ⋆ R) m := by
  have h1 : h'.repr = h.repr := congrArg FullHdrCfg.repr hcfg
  have h2 : h'.shrink_stk = h.shrink_stk := congrArg FullHdrCfg.shrink_stk hcfg
  have h3 : h'.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
  have h4 : h'.tarjan_mark = h.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hcfg
  have h5 : h'.tarjan_reach = h.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hcfg
  simp only [SubstMem, tarjanPopArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
    h1, h2, h3, h4, h5]
  framecalc using hm

/-- Bundled pure invariant for loop 2 of `kissat_tarjan_pop_scc` (opaque to `grind`). -/
private structure PopLoop2Pure (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (k0 j : Nat) (mark_root : BitVec 32) (failed_b : Bool) (res_sz' : BitVec 64)
    (repr' trc' units' : List (BitVec 32)) : Prop where
  pr : PartialReprInv F_cur h.cur_vars.toNat repr'
  us : UnitsSoundInv F_cur h.cur_vars.toNat units' res_sz'.toNat
  fb_mr : failed_b = false → mark_root ≠ 0xFFFFFFFF#32
  done : ∀ i, k0 ≤ i → i < j →
    let x := (vs.work_stk1[i]?.getD 0#32).toNat
    repr'[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ trc'[x]?.getD 0#32 = 0xFFFFFFFF#32
  keep : ∀ l < 2 * h.cur_vars.toNat,
    (∀ i, k0 ≤ i → i < j → (vs.work_stk1[i]?.getD 0#32).toNat ≠ l) →
    repr'[l]? = vs.repr[l]? ∧ trc'[l]? = vs.tarjan_reach[l]?

/-- Bundled entry facts for `kissat_tarjan_pop_scc` (opaque to `grind`). -/
private structure PopEntryPure (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (k0 : Nat) (root_lit lit mark_root : BitVec 32) : Prop where
  k0_eq : vs.work_stk1[k0]?.getD 0#32 = lit
  k0_last : ∀ j, k0 < j → j < h.tmp_cnt.toNat → vs.work_stk1[j]?.getD 0#32 ≠ lit
  scc_lt : ∀ j < h.tmp_cnt.toNat, (vs.work_stk1[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  scc_eq : ∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
    LitEquiv (cnfOfClauses F_cur) (vs.work_stk1[j]?.getD 0#32).toNat lit.toNat
  repr_inv : PartialReprInv F_cur h.cur_vars.toNat vs.repr
  units_inv : UnitsSoundInv F_cur h.cur_vars.toNat vs.shrink_stk h.res_sz.toNat
  reach : mark_root ≠ 0xFFFFFFFF#32 →
    (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
      BinReach (cnfOfClauses F_cur) root_lit.toNat (vs.work_stk1[j]?.getD 0#32).toNat) ∧
    (∀ l < 2 * h.cur_vars.toNat,
      mark_root.toNat ≤ (vs.tarjan_mark[l]?.getD 0#32).toNat →
      BinReach (cnfOfClauses F_cur) root_lit.toNat l)

private theorem pop_loop2_inv_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {k0 j : Nat} {min_l other : BitVec 32} {repr trc : List (BitVec 32)}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp_len : repr.length = 2 * h.max_vars.toNat)
    (htr_len : trc.length = 2 * h.max_vars.toNat)
    (hj_ge : k0 ≤ j) (hj_lt : j < h.tmp_cnt.toNat)
    (hscc_lt : ∀ i < h.tmp_cnt.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hoth_get : other = vs.work_stk1[j]?.getD 0#32)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat)
    (hmin_lt : min_l.toNat < 2 * h.cur_vars.toNat)
    (hmin_ne_ff : min_l ≠ 0xFFFFFFFF#32)
    (hoth_eq_min : LitEquiv (cnfOfClauses F_cur) other.toNat min_l.toNat)
    (hpr : PartialReprInv F_cur h.cur_vars.toNat repr)
    (hdone : ∀ i, k0 ≤ i → i < j →
      let x := (vs.work_stk1[i]?.getD 0#32).toNat
      repr[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ trc[x]?.getD 0#32 = 0xFFFFFFFF#32)
    (hkeep : ∀ l < 2 * h.cur_vars.toNat,
      (∀ i, k0 ≤ i → i < j → (vs.work_stk1[i]?.getD 0#32).toNat ≠ l) →
      repr[l]? = vs.repr[l]? ∧ trc[l]? = vs.tarjan_reach[l]?) :
    let repr1 := repr.set other.toNat min_l
    let trc1 := trc.set other.toNat 0xFFFFFFFF#32
    PartialReprInv F_cur h.cur_vars.toNat repr1 ∧
    (∀ i, k0 ≤ i → i < j + 1 →
      let x := (vs.work_stk1[i]?.getD 0#32).toNat
      repr1[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ trc1[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
    (∀ l < 2 * h.cur_vars.toNat,
      (∀ i, k0 ≤ i → i < j + 1 → (vs.work_stk1[i]?.getD 0#32).toNat ≠ l) →
      repr1[l]? = vs.repr[l]? ∧ trc1[l]? = vs.tarjan_reach[l]?) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    dsimp only
    by_cases hlo : l = other.toNat
    · subst hlo
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      intro _; exact ⟨hmin_lt, hoth_eq_min⟩
    · rw [List.getElem?_set_ne (Ne.symm hlo)]; exact hpr l hl
  · intro i hi1 hi2
    dsimp only
    by_cases hij : i = j
    · have hx : (vs.work_stk1[i]?.getD 0#32).toNat = other.toNat := by rw [hij, ← hoth_get]
      rw [hx, List.getElem?_set_self (by omega), List.getElem?_set_self (by omega),
        Option.getD_some, Option.getD_some]
      exact ⟨hmin_ne_ff, rfl⟩
    · have hx_lt := hscc_lt i (by omega)
      by_cases hxo : (vs.work_stk1[i]?.getD 0#32).toNat = other.toNat
      · rw [hxo, List.getElem?_set_self (by omega), List.getElem?_set_self (by omega),
          Option.getD_some, Option.getD_some]
        exact ⟨hmin_ne_ff, rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm hxo), List.getElem?_set_ne (Ne.symm hxo)]
        exact hdone i hi1 (by omega)
  · intro l hl hall
    have hne_o : other.toNat ≠ l := by
      have := hall j hj_ge (by omega); rwa [← hoth_get] at this
    rw [List.getElem?_set_ne hne_o, List.getElem?_set_ne hne_o]
    exact hkeep l hl fun i hi1 hi2 => hall i hi1 (by omega)

private theorem pop_units_push {F_cur : List (List Nat)} {h : FullHdr}
    {units : List (BitVec 32)} {res_sz : BitVec 64} {u : BitVec 32}
    (hun_len : units.length = h.max_vars.toNat)
    (hrsz_lt : res_sz.toNat < h.max_vars.toNat)
    (hrsz1 : (res_sz + 1#64).toNat = res_sz.toNat + 1)
    (hu_lt : u.toNat < 2 * h.cur_vars.toNat)
    (hu_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hus : UnitsSoundInv F_cur h.cur_vars.toNat units res_sz.toNat) :
    UnitsSoundInv F_cur h.cur_vars.toNat (units.set res_sz.toNat u) (res_sz + 1#64).toNat := by
  intro i hi; rw [hrsz1] at hi
  by_cases hir : i = res_sz.toNat
  · subst hir
    rw [List.getElem?_set_self (by omega), Option.getD_some]
    exact ⟨hu_lt, hu_ent⟩
  · rw [List.getElem?_set_ne (Ne.symm hir)]; exact hus i (by omega)

private theorem pop_contra_unsat {F_cur : List (List Nat)} {h : FullHdr}
    {repr1 : List (BitVec 32)} {other min_l : BitVec 32}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp1 : repr1.length = 2 * h.max_vars.toNat)
    (hnoth_lt : (other ^^^ 1#32).toNat < 2 * h.cur_vars.toNat)
    (hmin_ne_ff : min_l ≠ 0xFFFFFFFF#32)
    (hoth_eq_min : LitEquiv (cnfOfClauses F_cur) other.toNat min_l.toNat)
    (hpr1 : PartialReprInv F_cur h.cur_vars.toNat repr1)
    (hro_eq : repr1[(other ^^^ 1#32).toNat]'(by omega) = min_l) :
    (cnfOfClauses F_cur).Unsat := by
  have hro_get : repr1[(other ^^^ 1#32).toNat]?.getD 0xFFFFFFFF#32 = min_l := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hro_eq
  have hno_eq := (hpr1 (other ^^^ 1#32).toNat hnoth_lt (by rw [hro_get]; exact hmin_ne_ff)).2
  rw [hro_get, bv32_xor1_toNat] at hno_eq
  exact litEquiv_contra_unsat hoth_eq_min hno_eq

private theorem pop_failed_entails {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {k0 j : Nat} {root_lit lit mark_root other : BitVec 32}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (hpure : PopEntryPure F_cur h vs k0 root_lit lit mark_root)
    (hj_ge : k0 ≤ j) (hj_lt : j < h.tmp_cnt.toNat)
    (hoth_get : other = vs.work_stk1[j]?.getD 0#32)
    (hnoth_lt : (other ^^^ 1#32).toNat < 2 * h.cur_vars.toNat)
    (hmr_ne : mark_root ≠ 0xFFFFFFFF#32)
    (hle : mark_root ≤ vs.tarjan_mark[(other ^^^ 1#32).toNat]'(by omega)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(root_lit ^^^ 1#32).toNat]) := by
  have hmr_le : mark_root.toNat ≤ (vs.tarjan_mark[(other ^^^ 1#32).toNat]?.getD 0#32).toNat := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact BitVec.le_def.mp hle
  have hbr1 : BinReach (cnfOfClauses F_cur) root_lit.toNat other.toNat := by
    have := (hpure.reach hmr_ne).1 j hj_ge hj_lt; rwa [← hoth_get] at this
  have hbr2 : BinReach (cnfOfClauses F_cur) root_lit.toNat (litNeg other.toNat) := by
    have := (hpure.reach hmr_ne).2 (other ^^^ 1#32).toNat hnoth_lt hmr_le
    rwa [bv32_xor1_toNat] at this
  rw [bv32_xor1_toNat]; exact binReach_failed_of_pair hbr1 hbr2

/-- Canonical FrameCalc WP soundness proof for `kissat_tarjan_pop_scc`. -/
public theorem kissat_tarjan_pop_scc_wp (Γ : Env) :
    ∀ args m Q X, tarjanPopSccSpec args m Q X →
      Func.wp Γ kissat_tarjan_pop_scc_body args m Q X := by
  rintro ⟨hp, root_lit, lit, mark_root, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, k0, R, hmx, hcv_le, hlen, hinc0, hroot_lt, hlit_lt, htc_le, hrsz_le,
     hk0_lt, hk0_eq, hk0_last, hscc_lt, hscc_eq, hrepr_inv, hunits_inv, hreach, hm0, hQ⟩
  unfold dimacsBound at hmx
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hun_len : vs.shrink_stk.length = h.max_vars.toNat := hlen .shrink_stk (by decide)
  have hscc_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hpure : PopEntryPure F_cur h vs k0 root_lit lit mark_root :=
    ⟨hk0_eq, hk0_last, hscc_lt, hscc_eq, hrepr_inv, hunits_inv, hreach⟩
  have hm := tarjanPop_mem_open hm0
  clear hm0 hlen hk0_eq hk0_last hscc_lt hscc_eq hrepr_inv hunits_inv hreach
  unfold Func.wp kissat_tarjan_pop_scc_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_break_group (brkTs := [i64, i32]) (lpTs := [i64, i32])
        (fun (k, min_l, ()) mb => mb = m ∧ k.toNat = k0 ∧
          min_l.toNat < 2 * h.cur_vars.toNat ∧
          LitEquiv (cnfOfClauses F_cur) min_l.toNat lit.toNat)
        (fun rem (k, min_l, ()) ml => rem = k.toNat ∧ ml = m ∧
          k0 < k.toNat ∧ k.toNat ≤ h.tmp_cnt.toNat ∧
          min_l.toNat < 2 * h.cur_vars.toNat ∧
          LitEquiv (cnfOfClauses F_cur) min_l.toNat lit.toNat)
        ?_ ?_ ?_
      · rintro _ ⟨k, min_l, ⟨⟩⟩ mb ⟨rfl, hk_eq, hmin_lt, hmin_eq⟩
        rw [Blocks.get_here]; dsimp only
        have hmin_ne_ff : min_l ≠ 0xFFFFFFFF#32 := fun heq => by
          rw [heq] at hmin_lt; revert hmin_lt; simp; omega
        have hk_ofNat : k = BitVec.ofNat 64 k0 :=
          BitVec.eq_of_toNat_eq (by rw [hk_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_break_group (brkTs := [.bool, i64]) (lpTs := [.bool, i64])
              (fun (failed_b, _j, ()) mb =>
                ∃ (inc' res_sz' : BitVec 64) (repr' trc' units' : List (BitVec 32)),
                  let h' := (h.set_res_sz res_sz').set_inconsistent inc'
                  repr'.length = 2 * h.max_vars.toNat ∧ trc'.length = 2 * h.max_vars.toNat ∧
                  units'.length = h.max_vars.toNat ∧ res_sz'.toNat ≤ h.max_vars.toNat ∧
                  PartialReprInv F_cur h.cur_vars.toNat repr' ∧
                  UnitsSoundInv F_cur h.cur_vars.toNat units' res_sz'.toNat ∧
                  (inc' = 0#64 ∨ inc' = 1#64) ∧
                  (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) ∧
                  (inc' = 0#64 →
                    (∀ i, k0 ≤ i → i < h.tmp_cnt.toNat →
                      let x := (vs.work_stk1[i]?.getD 0#32).toNat
                      repr'[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
                      trc'[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
                    (∀ l < 2 * h.cur_vars.toNat,
                      (∀ i, k0 ≤ i → i < h.tmp_cnt.toNat →
                        (vs.work_stk1[i]?.getD 0#32).toNat ≠ l) →
                      repr'[l]? = vs.repr[l]? ∧ trc'[l]? = vs.tarjan_reach[l]?)) ∧
                  (Eq (h'.At hp) ⋆ array (t := i32) h.repr repr' ⋆
                    array (t := i32) h.shrink_stk units' ⋆
                    array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                    array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
                    array (t := i32) h.tarjan_reach trc' ⋆ R) mb)
              (fun rem (failed_b, j, ()) ml =>
                ∃ (res_sz' : BitVec 64) (repr' trc' units' : List (BitVec 32)),
                  let h' := (h.set_res_sz res_sz').set_inconsistent 0#64
                  rem = h.tmp_cnt.toNat - j.toNat ∧ k0 ≤ j.toNat ∧ j.toNat ≤ h.tmp_cnt.toNat ∧
                  repr'.length = 2 * h.max_vars.toNat ∧ trc'.length = 2 * h.max_vars.toNat ∧
                  units'.length = h.max_vars.toNat ∧ res_sz'.toNat ≤ h.max_vars.toNat ∧
                  PopLoop2Pure F_cur h vs k0 j.toNat mark_root failed_b res_sz' repr' trc' units' ∧
                  (Eq (h'.At hp) ⋆ array (t := i32) h.repr repr' ⋆
                    array (t := i32) h.shrink_stk units' ⋆
                    array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                    array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
                    array (t := i32) h.tarjan_reach trc' ⋆ R) ml)
              ?_ ?_ ?_
            · rintro _ ⟨failed_b, _j, ⟨⟩⟩ mb
                ⟨inc', res_sz', repr', trc', units', hrp', htr', hun', hrsz',
                 hpr', hus', hinc_d, hinc_u, hinc_eff, hmb⟩
              clear hm
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hh_eq :
                      ((h.set_res_sz res_sz').set_inconsistent inc').set_tmp_cnt k =
                      ((h.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz res_sz').set_inconsistent
                        inc' := by
                    rw [hk_ofNat]; cases h; rfl
                  refine hQ failed_b inc' res_sz' repr' trc' units' _
                    hrp' htr' hun' hrsz' hpr' hus' hinc_d hinc_u hinc_eff ?_
                  apply tarjanPop_mem_close (h := h)
                    (h' := ((h.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz
                      res_sz').set_inconsistent inc') (by cases h; rfl)
                  rw [← hh_eq]; framecalc
            · rintro B L _ ⟨failed_b, j, ⟨⟩⟩ ml hB hL
                ⟨res_sz', repr', trc', units', rfl, hj_ge, hj_le, hrp', htr', hun', hrsz',
                 hlp2, hml⟩
              clear hm hQ
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hj_lt : j.toNat < h.tmp_cnt.toNat := by
                      have hlt : j < h.tmp_cnt := by assumption
                      exact BitVec.lt_def.mp hlt
                    have hj_idx : (j * 4#64).toNat / 4 = j.toNat := bv64_mul4_div4 j (by omega)
                    have hj_idx' : j.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = j.toNat := by omega
                    have hj_scc : j.toNat < vs.work_stk1.length := by omega
                    let other := vs.work_stk1[j.toNat]'hj_scc
                    have hoth_get : other = vs.work_stk1[j.toNat]?.getD 0#32 := by
                      simp [other, List.getElem?_eq_getElem hj_scc]
                    have hoth_lt : other.toNat < 2 * h.cur_vars.toNat := by
                      rw [hoth_get]; exact hpure.scc_lt j.toNat hj_lt
                    have hnoth_lt : (other ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
                      rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hoth_lt
                    have hoth_eq_lit : LitEquiv (cnfOfClauses F_cur) other.toNat lit.toNat := by
                      rw [hoth_get]; exact hpure.scc_eq j.toNat hj_ge hj_lt
                    have hoth_eq_min : LitEquiv (cnfOfClauses F_cur) other.toNat min_l.toNat :=
                      hoth_eq_lit.trans hmin_eq.symm
                    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat (by omega)
                    let repr1 := repr'.set other.toNat min_l
                    let trc1 := trc'.set other.toNat 0xFFFFFFFF#32
                    have hrp1_len : repr1.length = 2 * h.max_vars.toNat := by simp [repr1, hrp']
                    have htr1_len : trc1.length = 2 * h.max_vars.toNat := by simp [trc1, htr']
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ hm2
                          clear hml
                          have hpk1 : pk1 = repr1 := by rw [pk1_h]; simp only [hj_idx]; rfl
                          have hpk2 : pk2 = trc1 := by rw [pk2_h]; simp only [hj_idx]; rfl
                          subst hpk1; subst hpk2; clear pk1_h pk2_h
                          obtain ⟨hpr1, _, _⟩ :=
                            pop_loop2_inv_step hcv_le hrp' htr' hj_ge hj_lt hpure.scc_lt hoth_get
                              hoth_lt hmin_lt hmin_ne_ff hoth_eq_min hlp2.pr hlp2.done hlp2.keep
                          have hro_eq : repr1[(other ^^^ 1#32).toNat]'(by omega) = min_l := by
                            simpa only [hj_idx'] using hc
                          have hunsat := pop_contra_unsat hcv_le hrp1_len hnoth_lt hmin_ne_ff
                            hoth_eq_min hpr1 hro_eq
                          refine wp_join0
                            (fun m1 => ∃ (rsz2 : BitVec 64) (units2 : List (BitVec 32)),
                              units2.length = h.max_vars.toNat ∧ rsz2.toNat ≤ h.max_vars.toNat ∧
                              UnitsSoundInv F_cur h.cur_vars.toNat units2 rsz2.toNat ∧
                              (Eq (((h.set_res_sz rsz2).set_inconsistent 0#64).At hp) ⋆
                                array (t := i32) h.repr repr1 ⋆
                                array (t := i32) h.shrink_stk units2 ⋆
                                array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                                array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
                                array (t := i32) h.tarjan_reach trc1 ⋆ R) m1) ?_ ?_
                          · rintro _ m1 ⟨rsz2, units2, hun2, hrsz2, hus2, hm1⟩
                            clear hm2
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hh2 :
                                    ((h.set_res_sz rsz2).set_inconsistent 0#64).set_inconsistent
                                      1#64 = (h.set_res_sz rsz2).set_inconsistent 1#64 := by
                                  cases h; rfl
                                refine ⟨1#64, rsz2, repr1, trc1, units2, hrp1_len, htr1_len,
                                  hun2, hrsz2, hpr1, hus2, Or.inr rfl, fun _ => hunsat,
                                  (fun h0 => by cases h0), ?_⟩
                                rw [← hh2]; framecalc
                          · intro _ hJ
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i _ pku pku_h _ hmu _ hmh
                                  clear hm2 hmu
                                  have hrsz_lt : res_sz'.toNat < h.max_vars.toNat :=
                                    BitVec.lt_def.mp (by assumption)
                                  have hrsz1 : (res_sz' + 1#64).toNat = res_sz'.toNat + 1 :=
                                    bv64_add1_toNat (by omega)
                                  have hpku : pku = units'.set res_sz'.toNat min_l := by
                                    rw [pku_h, bv64_mul4_div4 res_sz' (by omega)]
                                  subst hpku; clear pku_h
                                  have hh2 :
                                      ((h.set_res_sz res_sz').set_inconsistent 0#64).set_res_sz
                                        (res_sz' + 1#64) =
                                      (h.set_res_sz (res_sz' + 1#64)).set_inconsistent 0#64 := by
                                    cases h; rfl
                                  refine ⟨res_sz' + 1#64, units'.set res_sz'.toNat min_l,
                                    by simp [hun'], by omega,
                                    pop_units_push hun' hrsz_lt hrsz1 hmin_lt
                                      (CNF.entails_clause_def.mpr fun α hα =>
                                        absurd hα (CNF.unsat_iff_not_sat.mp hunsat α)) hlp2.us, ?_⟩
                                  rw [← hh2]; framecalc using hmh
                              · ftactic =>
                                  exact ⟨res_sz', units', hun', hrsz', hlp2.us,
                                    by framecalc using hm2⟩
                      · ftactic =>
                          rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ hm2
                          clear hml
                          have hpk1 : pk1 = repr1 := by rw [pk1_h]; simp only [hj_idx]; rfl
                          have hpk2 : pk2 = trc1 := by rw [pk2_h]; simp only [hj_idx]; rfl
                          subst hpk1; subst hpk2; clear pk1_h pk2_h
                          obtain ⟨hpr1, hdone1, hkeep1⟩ :=
                            pop_loop2_inv_step hcv_le hrp' htr' hj_ge hj_lt hpure.scc_lt hoth_get
                              hoth_lt hmin_lt hmin_ne_ff hoth_eq_min hlp2.pr hlp2.done hlp2.keep
                          refine wp_join_group (ts := [.bool])
                            (fun (fb', ()) m1 => ∃ (rsz2 : BitVec 64) (units2 : List (BitVec 32)),
                              units2.length = h.max_vars.toNat ∧ rsz2.toNat ≤ h.max_vars.toNat ∧
                              UnitsSoundInv F_cur h.cur_vars.toNat units2 rsz2.toNat ∧
                              (fb' = false → mark_root ≠ 0xFFFFFFFF#32) ∧
                              (Eq (((h.set_res_sz rsz2).set_inconsistent 0#64).At hp) ⋆
                                array (t := i32) h.repr repr1 ⋆
                                array (t := i32) h.shrink_stk units2 ⋆
                                array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                                array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
                                array (t := i32) h.tarjan_reach trc1 ⋆ R) m1) ?_ ?_
                          · rintro _ ⟨fb', ⟨⟩⟩ m1 ⟨rsz2, units2, hun2, hrsz2, hus2, hfb2, hm1⟩
                            clear hm2
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hL (h.tmp_cnt.toNat - (j + 1#64).toNat) _ _
                                  (by rw [hj1]; omega)
                                  ⟨rsz2, repr1, trc1, units2, rfl,
                                    (by change k0 ≤ (j + 1#64).toNat; rw [hj1]; omega),
                                    (by change (j + 1#64).toNat ≤ _; rw [hj1]; omega),
                                    hrp1_len, htr1_len, hun2, hrsz2,
                                    ⟨hpr1, hus2, hfb2,
                                      fun i hi1 hi2 => hdone1 i hi1 (by
                                        change i < (j + 1#64).toNat at hi2; rw [hj1] at hi2; omega),
                                      fun l hl hall => hkeep1 l hl fun i hi1 hi2 =>
                                        hall i hi1 (by
                                          change i < (j + 1#64).toNat; rw [hj1]; omega)⟩, hm1⟩
                          · intro _ hJ
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ⟨res_sz', units', hun', hrsz', hlp2.us, hlp2.fb_mr,
                                    by framecalc using hm2⟩
                              · ftactic =>
                                  have hfb_f : failed_b = false := by assumption
                                  have hmr_ne : mark_root ≠ 0xFFFFFFFF#32 := hlp2.fb_mr hfb_f
                                  have hle_oth :
                                      mark_root ≤ vs.tarjan_mark[(other ^^^ 1#32).toNat]'(by
                                        omega) :=
                                    BitVec.le_def.mpr (by simpa only [hj_idx'] using hc)
                                  have hent_rf := pop_failed_entails hcv_le htmk_len hpure hj_ge
                                    hj_lt hoth_get hnoth_lt hmr_ne hle_oth
                                  refine wp_join0
                                    (fun m2 => ∃ (rsz2 : BitVec 64) (units2 : List (BitVec 32)),
                                      units2.length = h.max_vars.toNat ∧
                                      rsz2.toNat ≤ h.max_vars.toNat ∧
                                      UnitsSoundInv F_cur h.cur_vars.toNat units2 rsz2.toNat ∧
                                      (Eq (((h.set_res_sz rsz2).set_inconsistent 0#64).At hp) ⋆
                                        array (t := i32) h.repr repr1 ⋆
                                        array (t := i32) h.shrink_stk units2 ⋆
                                        array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                                        array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
                                        array (t := i32) h.tarjan_reach trc1 ⋆ R) m2) ?_ ?_
                                  · rintro _ m2 ⟨rsz2, units2, hun2, hrsz2, hus2, hm2'⟩
                                    clear hm2
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact ⟨rsz2, units2, hun2, hrsz2, hus2,
                                          (fun hf => by cases hf), hm2'⟩
                                  · intro _ hJ2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i _ pku pku_h _ hmu _ hmh
                                          clear hm2 hmu
                                          have hrsz_lt : res_sz'.toNat < h.max_vars.toNat :=
                                            BitVec.lt_def.mp (by assumption)
                                          have hrsz1 : (res_sz' + 1#64).toNat = res_sz'.toNat + 1 :=
                                            bv64_add1_toNat (by omega)
                                          have hpku :
                                              pku = units'.set res_sz'.toNat (root_lit ^^^ 1#32) :=
                                            by rw [pku_h, bv64_mul4_div4 res_sz' (by omega)]
                                          subst hpku; clear pku_h
                                          have hh2 :
                                              ((h.set_res_sz res_sz').set_inconsistent
                                                0#64).set_res_sz (res_sz' + 1#64) =
                                              (h.set_res_sz (res_sz' + 1#64)).set_inconsistent
                                                0#64 := by
                                            cases h; rfl
                                          refine ⟨res_sz' + 1#64,
                                            units'.set res_sz'.toNat (root_lit ^^^ 1#32),
                                            by simp [hun'], by omega,
                                            pop_units_push hun' hrsz_lt hrsz1
                                              (by rw [bv32_xor1_toNat]
                                                  exact litNeg_lt_two_mul hroot_lt)
                                              hent_rf hlp2.us, ?_⟩
                                          rw [← hh2]; framecalc using hmh
                                      · ftactic =>
                                          exact ⟨res_sz', units', hun', hrsz', hlp2.us,
                                            by framecalc using hm2⟩
                              · ftactic =>
                                  exact ⟨res_sz', units', hun', hrsz', hlp2.us, hlp2.fb_mr,
                                    by framecalc using hm2⟩
                              · ftactic =>
                                  exact ⟨res_sz', units', hun', hrsz', hlp2.us, hlp2.fb_mr,
                                    by framecalc using hm2⟩
                · ftactic =>
                    have hj_eq : j.toNat = h.tmp_cnt.toNat := by
                      have hnl : ¬ j < h.tmp_cnt := by assumption
                      have hge : h.tmp_cnt.toNat ≤ j.toNat :=
                        Nat.le_of_not_lt fun hlt => hnl (BitVec.lt_def.mpr hlt)
                      omega
                    exact ⟨0#64, res_sz', repr', trc', units', hrp', htr', hun', hrsz',
                      hlp2.pr, hlp2.us, Or.inl rfl, fun h0 => absurd rfl h0, fun _ =>
                      ⟨fun i hi1 hi2 => hlp2.done i hi1 (by omega),
                       fun l hl hall => hlp2.keep l hl fun i hi1 hi2 => hall i hi1 (by omega)⟩, hml⟩
            · intro B L _ hL
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hfail_init : (mark_root == 0xFFFFFFFF#32) = false →
                      mark_root ≠ 0xFFFFFFFF#32 := by simp
                  have hh0 : (h.set_res_sz h.res_sz).set_inconsistent 0#64 = h := by
                    rw [← hinc0]; cases h; rfl
                  refine hL (h.tmp_cnt.toNat - k.toNat) _ _ ⟨h.res_sz, vs.repr, vs.tarjan_reach,
                    vs.shrink_stk, rfl, by omega, by omega, hrp_len, htrc_len, hun_len, hrsz_le,
                    ⟨hpure.repr_inv, hpure.units_inv, hfail_init, fun _ _ _ => by omega,
                     fun _ _ _ => ⟨rfl, rfl⟩⟩, ?_⟩
                  rw [hh0]; exact hm
      · rintro B L _ ⟨k, min_l, ⟨⟩⟩ ml hB hL ⟨rfl, rfl, hk_gt, hk_le, hmin_lt, hmin_eq⟩
        rw [Blocks.get_here]; dsimp only
        have hk_sub : (k - 1#64).toNat = k.toNat - 1 := bv64_sub1_toNat (by omega)
        have hk_idx : ((k - 1#64) * 4#64).toNat / 4 = k.toNat - 1 := by
          rw [bv64_mul4_div4 _ (by omega), hk_sub]
        have hk_scc : k.toNat - 1 < vs.work_stk1.length := by omega
        have hx_get : vs.work_stk1[((k - 1#64) * 4#64).toNat / 4]'(by rw [hk_idx]; exact hk_scc) =
            vs.work_stk1[k.toNat - 1]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem hk_scc, Option.getD_some]; congr 1
        have hx_lt :
            (vs.work_stk1[((k - 1#64) * 4#64).toNat / 4]'(by
              rw [hk_idx]; exact hk_scc)).toNat < 2 * h.cur_vars.toNat := by
          rw [hx_get]; exact hpure.scc_lt (k.toNat - 1) (by omega)
        have hx_eq : LitEquiv (cnfOfClauses F_cur)
            (vs.work_stk1[((k - 1#64) * 4#64).toNat / 4]'(by
              rw [hk_idx]; exact hk_scc)).toNat lit.toNat := by
          rw [hx_get]; exact hpure.scc_eq (k.toNat - 1) (by omega) (by omega)
        have hk_eq_or_gt :
            (vs.work_stk1[((k - 1#64) * 4#64).toNat / 4]'(by rw [hk_idx]; exact hk_scc) = lit →
              (k - 1#64).toNat = k0) ∧
            (vs.work_stk1[((k - 1#64) * 4#64).toNat / 4]'(by rw [hk_idx]; exact hk_scc) ≠ lit →
              k0 < (k - 1#64).toNat) := by
          refine ⟨fun heq => Classical.byContradiction fun hne0 => ?_,
                  fun hne => Classical.byContradiction fun hle0 => ?_⟩
          · have hgt0 : k0 < k.toNat - 1 := by omega
            exact hpure.k0_last (k.toNat - 1) hgt0 (by omega) (by rw [← hx_get]; exact heq)
          · have heq0 : k.toNat - 1 = k0 := by omega
            exact hne (by rw [hx_get, heq0]; exact hpure.k0_eq)
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i32])
              (fun (min_l', ()) mj => mj = ml ∧ min_l'.toNat < 2 * h.cur_vars.toNat ∧
                LitEquiv (cnfOfClauses F_cur) min_l'.toNat lit.toNat) ?_ ?_
            · rintro _ ⟨min_l', ⟨⟩⟩ mj ⟨rfl, hml_lt, hml_eq⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, hk_eq_or_gt.1 (by assumption), hml_lt, hml_eq⟩
                · ftactic =>
                    exact hL (k - 1#64).toNat _ _ (by rw [hk_sub]; omega)
                      ⟨rfl, rfl, hk_eq_or_gt.2 (by assumption),
                       by change (k - 1#64).toNat ≤ _; rw [hk_sub]; omega,
                       hml_lt, hml_eq⟩
            · intro _ hJ
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, hx_lt, hx_eq⟩
                · ftactic => exact ⟨rfl, hmin_lt, hmin_eq⟩
      · intro B L _ hL
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hL h.tmp_cnt.toNat _ _
              ⟨rfl, rfl, hk0_lt, Nat.le_refl _, hlit_lt, LitEquiv.refl _ _⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
