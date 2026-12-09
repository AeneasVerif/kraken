/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Program
public import LeanQbe.T.Examples.Vibesat.Xor.TheoryProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Vibesat.Xor.Proofs1`: FrameCalc WP Proofs for `VXG2` Leaf & Subsumption-Tolerant Slot Primitives

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` sorry) for:
`vxg2_popcnt32`, `vxg2_expected_mask64`, `vxg2_copy_u32`, `vxg2_zero_u32`, `vxg2_clear_marks`,
`vxg2_append_clause`, `vxg2_scan_clauses`, `vxg2_check_bcp_clause`, and `vxg2_check_subsumed_slot`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. Pure Indexing & List Update Helpers -/

public theorem idx32_nat_x (i : Nat) (h : i < 2 ^ 60) :
    i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := Common.idx32_nat i h
public theorem idx32_bv_x (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := Common.idx32_bv i h
public theorem idx32_add_bv_x (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := Common.idx32_add_bv a b h
public theorem idx32_add3_bv_x (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := Common.idx32_add3_bv a b c h
public theorem getElem_eq_idx_x {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] :=
  Common.getElem_eq_idx xs ha hb h
public theorem bv_setWidth64_toNat_x (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := Common.bv_setWidth64_toNat x
public theorem bv32_toNat_mod64_x (x : BitVec 32) :
    x.toNat % 2 ^ 64 = x.toNat := Common.bv32_toNat_mod64 x
public theorem take_set_self_snoc_x {α : Type} (xs : List α) (w : Nat) (v : α)
    (hw : w < xs.length) :
    (xs.set w v).take (w + 1) = xs.take w ++ [v] := Common.take_set_self_snoc xs w v hw
public theorem drop_set_of_lt_x {α : Type} (xs : List α) (w i : Nat) (v : α) (hw : w < i) :
    (xs.set w v).drop i = xs.drop i := Common.drop_set_of_lt xs w i v hw
public theorem getD_set_self_x {α : Type} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := Common.getD_set_self xs i v d hi
public theorem getD_set_ne_x {α : Type} (xs : List α) {i j : Nat} (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := Common.getD_set_ne xs v d hne
public theorem getElem_eq_getD_u32_x (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) :
    xs[i] = xs.getD i 0#32 := Common.getElem_eq_getD_u32 xs i hi
public theorem getElem_idx_eq_getD_x (xs : List (BitVec 32)) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) :
    xs[a] = xs.getD b 0#32 := Common.getElem_idx_eq_getD xs ha hb h
public theorem slice32_snoc_x (xs : List (BitVec 32)) (off i : Nat) (hi : off + i < xs.length) :
    slice32 xs off (i + 1) = slice32 xs off i ++ [xs[off + i]] := Common.slice32_snoc xs off i hi
public theorem slice32_set_snoc_x (xs : List (BitVec 32)) (lo o : Nat) (v : BitVec 32)
    (hlo : lo ≤ o) (ho : o < xs.length) :
    slice32 (xs.set o v) lo (o + 1 - lo) = slice32 xs lo (o - lo) ++ [v] :=
  Common.slice32_set_snoc xs lo o v hlo ho
public theorem slice32_getElem_x (xs : List (BitVec 32)) (off len j : Nat)
    (hj : j < (slice32 xs off len).length) :
    (slice32 xs off len)[j]'hj = xs[off + j]'(by simp [slice32] at hj; omega) :=
  Common.slice32_getElem xs off len j hj
public theorem bv32_ushr1_toNat_x (x : BitVec 32) :
    (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := Common.bv32_ushr1_toNat x
public theorem bv32_xor1_toNat_x (p : BitVec 32) :
    (p ^^^ 1#32).toNat = p.toNat ^^^ 1 := Common.bv32_xor1_toNat p

/-! ## 2. `vxg2_popcnt32`, `vxg2_expected_mask64`, `vxg2_copy_u32`, `vxg2_zero_u32` -/

public theorem vxg2_popcnt32_wp (Γ : Env) :
    ∀ xs m Q X, vxg2Popcnt32Spec xs m Q X → Func.wp Γ vxg2_popcnt32_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp vxg2_popcnt32_body vxg2Popcnt32Spec at *
  sym => fsteps; tactic => exact hQ

public theorem vxg2_expected_mask64_wp (Γ : Env) :
    ∀ xs m Q X, vxg2ExpectedMask64Spec xs m Q X → Func.wp Γ vxg2_expected_mask64_body xs m Q X := by
  rintro ⟨k, rhs, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp vxg2_expected_mask64_body
  dsimp only [vxg2ExpectedMask64Spec, parityMask64] at hQ
  have hk_ne : ∀ (n : Nat) (b : Val i32), b.toNat = n → k ≠ b → k.toNat ≠ n :=
    fun _ _ hb hne heq => hne (BitVec.eq_of_toNat_eq (heq.trans hb.symm))
  sym =>
    fsteps
    all_goals
      tactic =>
        try subst k
        by_cases hr : rhs = 0#32
        · subst hr
          try simp only [hk_ne 1 1 rfl ‹_›, hk_ne 2 2 rfl ‹_›, hk_ne 3 3 rfl ‹_›,
            hk_ne 4 4 rfl ‹_›, hk_ne 5 5 rfl ‹_›, hk_ne 6 6 rfl ‹_›, ↓reduceIte] at hQ
          first | exact hQ | contradiction
        · have hrB : (rhs != 0#32) = true := bne_iff_ne.mpr hr
          try simp only [hk_ne 1 1 rfl ‹_›, hk_ne 2 2 rfl ‹_›, hk_ne 3 3 rfl ‹_›,
            hk_ne 4 4 rfl ‹_›, hk_ne 5 5 rfl ‹_›, hk_ne 6 6 rfl ‹_›, ↓reduceIte] at hQ
          try dsimp only at hQ
          try rw [hrB] at hQ
          first | exact hQ | contradiction

public theorem vxg2_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, vxg2CopySpec xs m Q X → Func.wp Γ vxg2_copy_u32_body xs m Q X :=
  Common.wasm_cnf_copy_u32_wp Γ

public theorem vxg2_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, vxg2ZeroSpec xs m Q X → Func.wp Γ vxg2_zero_u32_body xs m Q X :=
  Common.wasm_cnf_zero_u32_wp Γ

public theorem vxg2_clear_marks_wp (Γ : Env) :
    ∀ xs m Q X, vxg2ClearMarksSpec xs m Q X → Func.wp Γ vxg2_clear_marks_body xs m Q X := by
  rintro ⟨mrk, tq, tcnt, ⟨⟩⟩ mem Q X ⟨ms, qs, nv, R, hm, htcnt, hnv, hfm, hfq, hqBnd, hcov, hQ⟩
  unfold Func.wp vxg2_clear_marks_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ ms' : List (BitVec 32),
          ms'.length = ms.length ∧ i.toNat ≤ tcnt.toNat ∧
          (∀ v < nv, ms'.getD v 0#32 ≠ 0#32 →
            ∃ k, i.toNat ≤ k ∧ k < tcnt.toNat ∧ (qs.getD k 0#32).toNat = v) ∧
          (array (t := i32) mrk ms' ⋆ array (t := i32) tq qs ⋆ R) ml)
        (fun (i, ()) _ => tcnt.toNat - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi _ => ?_)
      · sym => fsteps; tactic =>
          exact ⟨ms, rfl, Nat.zero_le _,
            fun v hv hne => let ⟨k, hk, heq⟩ := hcov v hv hne; ⟨k, Nat.zero_le _, hk, heq⟩, hm⟩
      · rcases hi with ⟨ms', hmlen, hle, hrem, hml⟩
        sym =>
          fsteps
          · ftactic =>
              have hiLt := hc
              have hvLt := hqBnd i.toNat hiLt
              have hqIn : i.toNat < qs.length := by wnf_omega
              have hstoreM : (qs[i.toNat]'hqIn).toNat < ms'.length := by
                rw [getElem_eq_getD_u32_x qs i.toNat hqIn]; wnf_omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
              sym =>
                fsteps
                · tactic => wnf_omega
                · tactic =>
                    rename_i m1 pk hpkeq hlenPk hmem1
                    simp only [getElem_eq_getD_u32_x] at hpkeq
                    refine ⟨pk, by wnf_omega, by wnf_omega, fun v hv hne => ?_, by framecalc⟩
                    rw [hi1]; rw [hpkeq] at hne
                    by_cases hvq : v = (qs.getD i.toNat 0#32).toNat
                    · subst hvq; rw [getD_set_self_x _ _ _ _ (by wnf_omega)] at hne
                      exact absurd rfl hne
                    · rw [getD_set_ne_x _ _ _ (Ne.symm hvq)] at hne
                      obtain ⟨k, hki, hkt, hkval⟩ := hrem v hv hne
                      have hne_ki : k ≠ i.toNat := fun h => hvq (h ▸ hkval).symm
                      exact ⟨k, by wnf_omega, hkt, hkval⟩
          · tactic =>
              refine hQ ms' ml hmlen (fun v hv => Classical.byContradiction fun hne => ?_) hml
              obtain ⟨k, hki, hkt, _⟩ := hrem v hv hne; wnf_omega

/-! ## 3. `vxg2_append_clause` & `vxg2_scan_clauses` -/

public theorem decodeClauseAt_congr_ge {ws1 ws2 : List (BitVec 32)} {pos posEnd : Nat}
    (hp : pos < posEnd) (hb : pos + 1 + (ws1.getD pos 0#32).toNat ≤ posEnd)
    (hle1 : posEnd ≤ ws1.length) (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    decodeClauseAt ws1 pos = decodeClauseAt ws2 pos :=
  Common.decodeClauseAt_congr_ge hp hb hle1 hle2 heq

public theorem scanClausesRel_congr_ge {ws1 ws2 : List (BitVec 32)} {twoNv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (h : ScanClausesRel ws1 twoNv pos posEnd offs cls) (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    ScanClausesRel ws2 twoNv pos posEnd offs cls :=
  Common.scanClausesRel_congr_ge h hle2 heq

public theorem vxg2_append_clause_wp (Γ : Env) :
    ∀ xs m Q X, vxg2AppendClauseSpec xs m Q X → Func.wp Γ vxg2_append_clause_body xs m Q X := by
  rintro ⟨outCnf, litsPtr, clen, ⟨⟩⟩ mem Q X
    ⟨outWs, litWs, nv, F0, Facc, R, hm, houtLen, hclenLe, hlitLt60, hdec, hinv, hlitsBnd, hent, hQ⟩
  rcases hdec with ⟨_, hmagic, hnvEq, hnv28, htot4, htotLe, offs, hoffsLen, hscanTk⟩
  let curNc := (outWs.getD 2 0#32).toNat
  let wpos := (outWs.getD 3 0#32).toNat
  have hscan := scanClausesRel_untake htotLe hscanTk
  let keep0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs mem houtLen (Or.inl rfl)
      ⟨Facc, ⟨by wnf_omega, hmagic, hnvEq, hnv28, htot4, htotLe, offs, hoffsLen, hscanTk⟩, hinv⟩ hm
  unfold Func.wp vxg2_append_clause_body
  sym =>
    fsteps_nogrp
    · tactic => exact keep0
    · tactic => exact keep0
    · tactic => exact keep0
    · ftactic =>
        rename_i hc2 hc3 m0 pk0 hpkeq0 hlen0 hmem0
        simp only [getElem_eq_getD_u32_x,
          show (1 : Val i64).toNat = 1 from rfl, show (1024 : Val i64).toNat = 1024 from rfl,
          show (16384 : Val i64).toNat = 16384 from rfl] at hc2 hc3 hc hpkeq0
        have _ := (outWs.getD 2 0#32).isLt; have _ := (outWs.getD 3 0#32).isLt
        have hncFit : curNc + 1 ≤ 16384 := by dsimp only [curNc]; wnf_omega
        have hwFit : wpos + 1 + clen.toNat ≤ 16384 := by dsimp only [wpos] at htotLe ⊢; wnf_omega
        change pk0 = outWs.set wpos (BitVec.setWidth 32 clen) at hpkeq0
        refine wp_loop_inv (ts := [i64])
          (fun (j, ()) ml => ∃ wsJ : List (BitVec 32),
            wsJ.length = 16384 ∧ j.toNat ≤ clen.toNat ∧ wsJ.take wpos = outWs.take wpos ∧
            wsJ.getD wpos 0#32 = BitVec.ofNat 32 clen.toNat ∧
            slice32 wsJ (wpos + 1) j.toNat = litWs.take j.toNat ∧
            (array (t := i32) outCnf wsJ ⋆ array (t := i32) litsPtr litWs ⋆ R) ml)
          (fun (j, ()) _ => clen.toNat - j.toNat) (fun J hJ => ?_) (fun J (j, ()) ml hj _ => ?_)
        · sym => fsteps; tactic =>
            refine ⟨pk0, by wnf_omega, Nat.zero_le _, ?_, ?_,
              by simp only [slice32, show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero],
              by framecalc⟩
            · rw [hpkeq0, List.take_set_of_le (Nat.le_refl _)]
            · rw [hpkeq0, getD_set_self_x _ _ _ _ (by wnf_omega)]
              exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
        · rcases hj with ⟨wsJ, hwsJLen, hjLe, htkW, hhdrW, hslJ, hml⟩
          by_cases hjLt : j.toNat < clen.toNat
          · have hw3Eq : (outWs[3]'(by wnf_omega)).toNat = wpos := by
              rw [getElem_eq_getD_u32_x outWs 3 (by wnf_omega)]
            have hdstLt : (outWs[3]'(by wnf_omega)).toNat + j.toNat + 1 < wsJ.length := by
              rw [hw3Eq]; wnf_omega
            have hj1 : (j + 1).toNat = j.toNat + 1 := by wnf_omega
            sym =>
              fsteps
              · tactic => wnf_omega
              · tactic =>
                  rename_i pkJ hpkeqJ hlenJ hmemJ
                  rw [hw3Eq, show j.toNat + wpos + 1 = wpos + 1 + j.toNat by wnf_omega] at hpkeqJ
                  refine ⟨pkJ, by wnf_omega, by wnf_omega, ?_, ?_, ?_, by framecalc⟩
                  · rw [hpkeqJ, List.take_set_of_le (by wnf_omega), htkW]
                  · rw [hpkeqJ, getD_set_ne_x _ _ _ (by wnf_omega), hhdrW]
                  · have hslStep := slice32_set_snoc_x wsJ (wpos + 1) (wpos + 1 + j.toNat)
                      (litWs[j.toNat]'(by wnf_omega)) (by wnf_omega) (by wnf_omega)
                    rw [show (wpos + 1 + j.toNat) + 1 - (wpos + 1) = j.toNat + 1 by wnf_omega,
                      show (wpos + 1 + j.toNat) - (wpos + 1) = j.toNat by wnf_omega, hslJ]
                      at hslStep
                    rw [hj1, hpkeqJ, hslStep, List.take_add_one,
                      List.getElem?_eq_getElem (by wnf_omega), Option.toList_some]
          · sym =>
              fsteps; tactic =>
                rename_i pkNc hpkeqNc hlenNc hsep1 m2 pkTot hpkeqTot hlenTot hmemEnd
                have hjEq : j.toNat = clen.toNat := by wnf_omega
                have htkLen := List.length_take_of_le hclenLe
                let newTot := wpos + 1 + clen.toNat
                have hscanWsJ : ScanClausesRel wsJ (2 * nv) 4 newTot
                    (offs ++ [BitVec.ofNat 32 wpos])
                    (Facc ++ [(litWs.take clen.toNat).map BitVec.toNat]) := by
                  have hsn := scanClausesRel_snoc hscan (by wnf_omega) (by rw [htkLen]; wnf_omega)
                    (by rw [htkLen]; wnf_omega) htkW (by rw [htkLen]; exact hhdrW)
                    (by rw [htkLen, ← hjEq]; exact hslJ) hlitsBnd
                  rwa [htkLen] at hsn
                have hscanPk := scanClausesRel_congr_ge (ws2 := pkTot) hscanWsJ (by wnf_omega)
                  fun k hk4 _ => by
                    rw [hpkeqTot, getD_set_ne_x _ _ _ (by wnf_omega),
                      hpkeqNc, getD_set_ne_x _ _ _ (by wnf_omega)]
                have hget01 : ∀ i < 2, pkTot.getD i 0#32 = outWs.getD i 0#32 := fun i hi => by
                  rw [hpkeqTot, getD_set_ne_x _ _ _ (by wnf_omega),
                    hpkeqNc, getD_set_ne_x _ _ _ (by wnf_omega)]
                  have h0 := congrArg (·[i]?) htkW
                  rw [List.getElem?_take_of_lt (by wnf_omega),
                    List.getElem?_take_of_lt (by wnf_omega)] at h0
                  simp only [List.getD_eq_getElem?_getD, h0]
                have hget2' : (pkTot.getD 2 0#32).toNat = curNc + 1 := by
                  rw [hpkeqTot, getD_set_ne_x _ _ _ (by decide),
                    hpkeqNc, getD_set_self_x _ _ _ _ (by wnf_omega), BitVec.toNat_setWidth,
                    BitVec.toNat_add, bv_setWidth64_toNat_x, show (1#64).toNat = 1 from rfl,
                    getElem_eq_getD_u32_x outWs 2 (by wnf_omega)]
                  dsimp only [curNc]; wnf_omega
                have hget3' : (pkTot.getD 3 0#32).toNat = newTot := by
                  rw [hpkeqTot, getD_set_self_x _ _ _ _ (by wnf_omega), BitVec.toNat_setWidth,
                    BitVec.toNat_add, BitVec.toNat_add, bv_setWidth64_toNat_x,
                    show (1#64).toNat = 1 from rfl,
                    getElem_eq_getD_u32_x outWs 3 (by wnf_omega)]
                  dsimp only [newTot, wpos]; wnf_omega
                exact hQ 1#64 pkTot m2 (by wnf_omega) (Or.inr rfl)
                  ⟨_, ⟨by wnf_omega, (hget01 0 (by decide)).trans hmagic,
                    hnvEq.trans (congrArg BitVec.toNat (hget01 1 (by decide))).symm, hnv28,
                    by rw [hget3']; wnf_omega, by rw [hget3']; wnf_omega,
                    offs ++ [BitVec.ofNat 32 wpos],
                    by rw [hget2', List.length_append, hoffsLen]; rfl,
                    by rw [hget3']; exact scanClausesRel_take_self (by wnf_omega) hscanPk⟩,
                    vxg2StreamInv_snoc hinv hlitsBnd hent⟩ (by framecalc)

public theorem vxg2_scan_clauses_wp (Γ : Env) :
    ∀ xs m Q X, vxg2ScanClausesSpec xs m Q X → Func.wp Γ vxg2_scan_clauses_body xs m Q X :=
  Common.wasm_cnf_scan_clauses_wp Γ

/-! ## 4. `vxg2_check_bcp_clause` & `vxg2_check_subsumed_slot` -/

public theorem vxg2_check_bcp_clause_wp (Γ : Env) :
    ∀ xs m Q X, vxg2CheckBcpClauseSpec xs m Q X →
      Func.wp Γ vxg2_check_bcp_clause_body xs m Q X := by
  rintro ⟨(cnf : BitVec 64), (cOff : BitVec 64), ulit, (vals : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨cs, vs, nv, R, hm, hcLt, hcBnd, hlitsLt, hvsLen, hfCs, _, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  have hclMod : (cs[cOff.toNat]'hcLt).toNat % 2 ^ 64 = clLen := by
    rw [bv32_toNat_mod64_x, getElem_eq_getD_u32_x cs cOff.toNat hcLt]
  obtain ⟨_, _, hstepC⟩ := Common.clause_lit_step_bounds hcLt hcBnd hfCs hlitsLt
  unfold Func.wp vxg2_check_bcp_clause_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => ml = mem ∧ j.toNat ≤ clLen ∧
          ∀ l ∈ (slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat,
            l = ulit.toNat ∨ vs.getD (l ^^^ 1) 0#32 ≠ 0#32)
        (fun (j, ()) _ => clLen - j.toNat)
        (fun J hJ => ?_) (fun J ((j : BitVec 64), ()) ml hj _ => ?_)
      · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩
      · rcases hj with ⟨rfl, hjLe, hjInv⟩
        by_cases hjLt : j.toNat < clLen
        · have hjCondB : j.toNat < (cs[cOff.toNat]'hcLt).toNat % 2 ^ 64 := by
            rw [hclMod]; exact hjLt
          obtain ⟨hjIn, _, _, hj1, hl2⟩ := hstepC j hjLt
          have hjIn' : cOff.toNat + j.toNat + 1 < cs.length := by wnf_omega
          have hcsEq : cs[cOff.toNat + j.toNat + 1]'hjIn' = cs[cOff.toNat + 1 + j.toNat]'hjIn :=
            getElem_eq_idx_x cs hjIn' hjIn (by wnf_omega)
          have hloadVs : ((cs[cOff.toNat + j.toNat + 1]'hjIn') ^^^ 1#32).toNat < vs.length := by
            rw [hcsEq, bv32_xor1_toNat_x]
            have := xor1_lt_even hl2 (by wnf_omega); wnf_omega
          sym =>
            fsteps
            · tactic => exact Or.inl rfl
            · tactic => intro h; exact absurd h (by decide)
            · tactic => dsimp only [clLen]; wnf_omega
            · tactic =>
                have hvsNz : vs[((cs[cOff.toNat + j.toNat + 1]'hjIn') ^^^ 1#32).toNat]'hloadVs ≠
                    0#32 := hc
                rw [getElem_eq_getD_u32_x vs _ hloadVs, hcsEq, bv32_xor1_toNat_x] at hvsNz
                refine ⟨rfl, by wnf_omega, fun l hl => ?_⟩
                rw [hj1, Common.slice32_snoc_mem_iff cs (cOff.toNat + 1) j.toNat hjIn] at hl
                rcases hl with hl | rfl
                · exact hjInv l hl
                · exact Or.inr hvsNz
            · tactic => dsimp only [clLen]; wnf_omega
            · tactic =>
                have hlEq : cs[cOff.toNat + j.toNat + 1]'hjIn' = ulit := hc
                refine ⟨rfl, by wnf_omega, fun l hl => ?_⟩
                rw [hj1, Common.slice32_snoc_mem_iff cs (cOff.toNat + 1) j.toNat hjIn] at hl
                rcases hl with hl | rfl
                · exact hjInv l hl
                · rw [hcsEq] at hlEq
                  exact Or.inl (congrArg BitVec.toNat hlEq)
        · have hjNotB : ¬ j.toNat < (cs[cOff.toNat]'hcLt).toNat % 2 ^ 64 := by
            rw [hclMod]; exact hjLt
          sym =>
            fsteps
            · tactic => exact Or.inr rfl
            · tactic =>
                intro _
                have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe hjLt; wnf_omega
                unfold decodeClauseAt; dsimp only [clLen] at hjEq; rwa [← hjEq]

private theorem lit_mem_xorMaskClause_of_hit {vws : List (BitVec 32)} {k m lit : BitVec 32}
    {t : Nat} (hk6 : k.toNat ≤ 6) (hk : k.toNat ≤ vws.length) (ht : t < k.toNat)
    (hvar : vws[t]'(Nat.lt_of_lt_of_le ht hk) = (lit >>> (OfNat.ofNat 1 : BitVec 32)))
    (hpol : (lit &&& 1#32) = ((m >>> BitVec.ofNat 32 t) &&& 1#32)) :
    lit.toNat ∈ xorMaskClause ((vws.take k.toNat).map BitVec.toNat) m.toNat := by
  unfold xorMaskClause; rw [List.mem_map]
  have hlen : ((vws.take k.toNat).map BitVec.toNat).length = k.toNat := by
    simp only [List.length_map, List.length_take, Nat.min_eq_left hk]
  have htIn : t < vws.length := Nat.lt_of_lt_of_le ht hk
  refine ⟨t, List.mem_range.mpr (by rw [hlen]; exact ht), ?_⟩
  rw [List.getElem?_eq_getElem (by rw [hlen]; exact ht), Option.getD_some,
    List.getElem_map, List.getElem_take, hvar, bv32_ushr1_toNat_x lit]
  have hl_and : (lit &&& 1#32).toNat = lit.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod lit.toNat
  have hm_sh : (m >>> BitVec.ofNat 32 t) = (m >>> t) := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega : t < 2 ^ 32)]
  have hm_and : (((m >>> BitVec.ofNat 32 t) &&& 1#32)).toNat = (m.toNat >>> t) % 2 := by
    rw [hm_sh, BitVec.toNat_and, BitVec.toNat_ushiftRight]; exact Nat.and_one_is_mod (m.toNat >>> t)
  have heq_mod : lit.toNat % 2 = (m.toNat >>> t) % 2 := by rw [← hl_and, ← hm_and, hpol]
  unfold mkLit
  rcases (by wnf_omega : lit.toNat % 2 = 0 ∨ lit.toNat % 2 = 1) with h0 | h1
  · rw [← heq_mod, h0]; change 2 * (lit.toNat / 2) = lit.toNat; wnf_omega
  · rw [← heq_mod, h1]; change 2 * (lit.toNat / 2) + 1 = lit.toNat; wnf_omega

public theorem vxg2_check_subsumed_slot_wp (Γ : Env) :
    ∀ xs m Q X, vxg2CheckSubsumedSlotSpec xs m Q X →
      Func.wp Γ vxg2_check_subsumed_slot_body xs m Q X := by
  rintro ⟨(cnf : BitVec 64), (cOff : BitVec 64), (vals : BitVec 64), (varsPtr : BitVec 64),
    k, m, ⟨⟩⟩ mem Q X
    ⟨cs, vs, vws, nv, R, hm, hcLt, hcBnd, hlitsLt, hk6, hkLen, _, _, hvsLen, hfCs, _, _, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  let varList := (vws.take k.toNat).map BitVec.toNat
  have hclMod : (cs[cOff.toNat]'hcLt).toNat % 2 ^ 64 = clLen := by
    rw [bv32_toNat_mod64_x, getElem_eq_getD_u32_x cs cOff.toNat hcLt]
  obtain ⟨_, _, hstepC⟩ := Common.clause_lit_step_bounds hcLt hcBnd hfCs hlitsLt
  unfold Func.wp vxg2_check_subsumed_slot_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => ml = mem ∧ j.toNat ≤ clLen ∧
          ClauseSubsumesXorMask vs varList m.toNat
            ((slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat))
        (fun (j, ()) _ => clLen - j.toNat)
        (fun J hJ => ?_) (fun J ((j : BitVec 64), ()) ml hj _ => ?_)
      · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩
      · rcases hj with ⟨rfl, hjLe, hjSub⟩
        by_cases hjLt : j.toNat < clLen
        · have hjCondB : j.toNat < (cs[cOff.toNat]'hcLt).toNat % 2 ^ 64 := by
            rw [hclMod]; exact hjLt
          obtain ⟨hjIn, _, _, hj1, hl2⟩ := hstepC j hjLt
          have hjIn' : cOff.toNat + j.toNat + 1 < cs.length := by wnf_omega
          have hcsEq : cs[cOff.toNat + j.toNat + 1]'hjIn' = cs[cOff.toNat + 1 + j.toNat]'hjIn :=
            getElem_eq_idx_x cs hjIn' hjIn (by wnf_omega)
          have hloadVs : ((cs[cOff.toNat + j.toNat + 1]'hjIn') ^^^ 1#32).toNat < vs.length := by
            rw [hcsEq, bv32_xor1_toNat_x]
            have := xor1_lt_even hl2 (by wnf_omega); wnf_omega
          sym =>
            fsteps_nogrp; fstep; fsteps_nogrp
            · fstep; ftactic =>
                refine wp_loop_inv (ts := [i64]) (fun (t, ()) mlT => mlT = ml ∧ t.toNat ≤ k.toNat)
                  (fun (t, ()) _ => k.toNat - t.toNat)
                  (fun Jt hJt => ?_) (fun Jt ((t : BitVec 64), ()) mlT ht _ => ?_)
                · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩
                · rcases ht with ⟨rfl, htLe⟩
                  sym =>
                    fsteps
                    · tactic => dsimp only [clLen]; wnf_omega
                    · tactic =>
                        rename_i htCond hvarEq hpolEq
                        rw [bv32_toNat_mod64_x] at htCond
                        have htIn : t.toNat < vws.length := Nat.lt_of_lt_of_le htCond hkLen
                        rw [show t.toNat % 2 ^ 32 % 32 = t.toNat by wnf_omega,
                          ← (show (m >>> BitVec.ofNat 32 t.toNat) = (m >>> t.toNat) by
                              rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by wnf_omega)])] at hpolEq
                        rw [hcsEq] at hvarEq hpolEq
                        refine ⟨rfl, by wnf_omega, fun l hl => ?_⟩
                        rw [hj1, Common.slice32_snoc_mem_iff cs (cOff.toNat + 1) j.toNat hjIn] at hl
                        rcases hl with hl | rfl
                        · exact hjSub l hl
                        · exact Or.inr (lit_mem_xorMaskClause_of_hit hk6 hkLen htCond hvarEq hpolEq)
                    · tactic =>
                        have h : t.toNat < k.toNat % 2 ^ 64 := ‹_›; rw [bv32_toNat_mod64_x] at h
                        wnf_omega
                    · tactic =>
                        have h : t.toNat < k.toNat % 2 ^ 64 := ‹_›; rw [bv32_toNat_mod64_x] at h
                        exact ⟨rfl, by wnf_omega⟩
                    · tactic =>
                        have h : t.toNat < k.toNat % 2 ^ 64 := ‹_›; rw [bv32_toNat_mod64_x] at h
                        wnf_omega
                    · tactic =>
                        have h : t.toNat < k.toNat % 2 ^ 64 := ‹_›; rw [bv32_toNat_mod64_x] at h
                        exact ⟨rfl, by wnf_omega⟩
                    · tactic => exact Or.inl rfl
                    · tactic => intro h; exact absurd h (by decide)
            · tactic => dsimp only [clLen]; wnf_omega
            · tactic =>
                have hvsNz : vs[((cs[cOff.toNat + j.toNat + 1]'hjIn') ^^^ 1#32).toNat]'hloadVs ≠
                    0#32 := hc
                rw [getElem_eq_getD_u32_x vs _ hloadVs, hcsEq, bv32_xor1_toNat_x] at hvsNz
                refine ⟨rfl, by wnf_omega, fun l hl => ?_⟩
                rw [hj1, Common.slice32_snoc_mem_iff cs (cOff.toNat + 1) j.toNat hjIn] at hl
                rcases hl with hl | rfl
                · exact hjSub l hl
                · exact Or.inl hvsNz
        · have hjNotB : ¬ j.toNat < (cs[cOff.toNat]'hcLt).toNat % 2 ^ 64 := by
            rw [hclMod]; exact hjLt
          sym =>
            fsteps
            · tactic => exact Or.inr rfl
            · tactic =>
                intro _
                have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe hjLt; wnf_omega
                unfold decodeClauseAt; dsimp only [clLen] at hjEq; rwa [← hjEq]

end LeanQbe.T.Examples.Vibesat.Xor
