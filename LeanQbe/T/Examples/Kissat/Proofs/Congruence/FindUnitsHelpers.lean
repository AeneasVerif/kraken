/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find_units_equivs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Helpers for `kissat_congruence_find_units_equivs` (`Proofs.Congruence.FindUnitsHelpers`)

Pure BitVec, dense-watch-slice, resolution, `FueMarkPrefix`, `FueState`, `ArrSet`
carve/merge, loop invariant definitions, and callee call wrappers for
`kissat_congruence_find_units_equivs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Pure BitVec, Slice, Resolution & Mark-Prefix Helpers -/

public theorem fue_bv64_shl1_nat_eq {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)) = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hx]

public theorem fue_bv32_shr1_div2 (w : BitVec 32) :
    (BitVec.setWidth 64 (w >>> (1 : Nat))).toNat = w.toNat / 2 := by
  have h1 : (w >>> (1 : Nat)).toNat = w.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [BitVec.toNat_setWidth, h1]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
    (Nat.lt_trans w.isLt (by decide : 2 ^ 32 < 2 ^ 64)))

public theorem fue_wvec_off {wvec : List (BitVec 32)} {l i : Nat}
    (hi : i = 2 * l) (hlt : i < wvec.length) :
    (BitVec.setWidth 64 (wvec[i]'hlt)).toNat = watchOff wvec l := by
  subst hi
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (wvec[2 * l]'hlt).isLt (by decide))]
  simp [watchOff, List.getElem?_eq_getElem hlt]

public theorem fue_wvec_add_toNat {wvec : List (BitVec 32)} {l i0 i1 : Nat}
    (h0 : i0 = 2 * l) (h1 : i1 = 2 * l + 1) (hlt0 : i0 < wvec.length) (hlt1 : i1 < wvec.length) :
    (wvec[i0]'hlt0).toNat + (wvec[i1]'hlt1).toNat = watchOff wvec l + watchSize wvec l := by
  subst h0 h1
  simp [watchOff, watchSize, List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1]

public theorem fue_bv32_msb_zero {x : BitVec 32} (h : x.toNat < 2147483648) :
    x &&& 0x80000000#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.zero_testBit,
    show (2147483648 : Nat) % 4294967296 = 2 ^ 31 from rfl, Nat.testBit_two_pow]
  by_cases hj : 31 = j
  · subst hj; rw [Nat.testBit_lt_two_pow h]; rfl
  · simp [hj]

public theorem fue_two_mul_or_bit (x b : Nat) (hb : b < 2) : (2 * x) ||| b = 2 * x + b := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp
  · apply Nat.eq_of_testBit_eq; intro j
    cases j with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      simp [Nat.mul_mod_right]
    | succ k =>
      have h0 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [Nat.testBit_or, h0, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ,
        show (2 * x + 1) / 2 = x by omega, show (2 * x) / 2 = x by omega]

public theorem fue_two_mul_xor_one (x : Nat) : (2 * x) ^^^ 1 = 2 * x + 1 := by
  apply Nat.eq_of_testBit_eq; intro j
  cases j with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp [Nat.mul_mod_right]
  | succ k =>
    have h0 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
    rw [Nat.testBit_xor, h0, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
      show (2 * x + 1) / 2 = x by omega, show (2 * x) / 2 = x by omega]

public theorem fue_nat_xor_one_lt {a n : Nat} (h : a < 2 * n) : a ^^^ 1 < 2 * n := by
  have hm := Nat.div_add_mod a 2
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h0 | h1
  · rw [show a = 2 * (a / 2) by omega, fue_two_mul_xor_one]; omega
  · have ha : a = (2 * (a / 2)) ^^^ 1 := by rw [fue_two_mul_xor_one]; omega
    rw [ha, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; omega

public theorem fue_dense_slices {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : CongDenseCore F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) :
    watchOff vs.watch_vec l + watchSize vs.watch_vec l ≤ h.wcap.toNat ∧
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk l
      (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) := by
  have hb := cg_watchBounds_of_dense hc.bounds hc.witness l hl
  have hw := hc.witness.watches
  unfold ModeWatchesInv at hw
  simp only [hc.dense_nonzero, ↓reduceIte] at hw
  exact ⟨hb, hw.slices l hl⟩

private theorem fue_denseSlice_step_aux {F_cur : List (List Nat)} {cv alen wcap : Nat}
    {ar wstk : List (BitVec 32)} {lit i end_ n : Nat}
    (hn : n = end_ - i) (hi : i < end_) (hb : end_ ≤ wcap) (hwl : wstk.length = wcap)
    (hslice : DenseWatchSliceOk F_cur cv alen ar wstk lit i n) :
    i < wstk.length ∧
    ((wstk[i]'(by omega) &&& 0x80000000#32) ≠ 0#32 →
      let ot := wstk[i]'(by omega) &&& 0x7FFFFFFF#32
      ot.toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, ot.toNat]) ∧
      DenseWatchSliceOk F_cur cv alen ar wstk lit (i + 1) (end_ - (i + 1))) ∧
    ((wstk[i]'(by omega) &&& 0x80000000#32) = 0#32 →
      i + 2 ≤ end_ ∧
      ((wstk[i + 1]?.getD 0#32 &&& 0x80000000#32) = 0#32) ∧
      DenseWatchSliceOk F_cur cv alen ar wstk lit (i + 2) (end_ - (i + 2))) := by
  have hi_len : i < wstk.length := by omega
  have hw0_eq : ∀ {w : BitVec 32}, wstk[i]? = some w → w = wstk[i]'hi_len := fun hw =>
    Option.some.inj (hw.symm.trans (List.getElem?_eq_getElem hi_len))
  refine ⟨hi_len, ?_, ?_⟩
  · intro hmsb
    cases hslice with
    | empty => omega
    | bin hw0 _ _ hlt hent hrest =>
      rw [hw0_eq hw0] at hlt hent
      exact ⟨hlt, hent, (fun {r} hh (hr : r = end_ - (i + 1)) => hr ▸ hh) hrest (by omega)⟩
    | occ hw0 _ hf =>
      rw [hw0_eq hw0] at hf; exact absurd hf hmsb
  · intro hz
    cases hslice with
    | empty => omega
    | bin hw0 hf =>
      rw [hw0_eq hw0] at hf; exact absurd hz hf
    | occ hw0 hcref _ _ hlt _ hrest =>
      have hcr_z : wstk[i + 1]?.getD 0#32 &&& 0x80000000#32 = 0#32 := by
        rw [hcref, Option.getD_some]; exact fue_bv32_msb_zero hlt
      exact ⟨by omega, hcr_z,
        (fun {r} hh (hr : r = end_ - (i + 2)) => hr ▸ hh) hrest (by omega)⟩

public theorem fue_denseSlice_step {F_cur : List (List Nat)} {cv alen wcap : Nat}
    {ar wstk : List (BitVec 32)} {lit i end_ : Nat}
    (hi : i < end_) (hb : end_ ≤ wcap) (hwl : wstk.length = wcap)
    (hslice : DenseWatchSliceOk F_cur cv alen ar wstk lit i (end_ - i)) :
    i < wstk.length ∧
    ((wstk[i]'(by omega) &&& 0x80000000#32) ≠ 0#32 →
      let ot := wstk[i]'(by omega) &&& 0x7FFFFFFF#32
      ot.toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, ot.toNat]) ∧
      DenseWatchSliceOk F_cur cv alen ar wstk lit (i + 1) (end_ - (i + 1))) ∧
    ((wstk[i]'(by omega) &&& 0x80000000#32) = 0#32 →
      i + 2 ≤ end_ ∧
      ((wstk[i + 1]?.getD 0#32 &&& 0x80000000#32) = 0#32) ∧
      DenseWatchSliceOk F_cur cv alen ar wstk lit (i + 2) (end_ - (i + 2))) :=
  fue_denseSlice_step_aux rfl hi hb hwl hslice

public theorem fue_resolve_unit {F : CNF Nat} {a b : Nat}
    (h1 : F.EntailsClause (cnfClause [a, b]))
    (h2 : F.EntailsClause (cnfClause [a, litNeg b])) :
    F.EntailsClause (cnfClause [a]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hs1 : clauseEvalVal α [a, b] = true :=
    (clauseEvalVal_iff α [a, b]).mpr (CNF.entails_clause_def.mp h1 α hα)
  have hs2 : clauseEvalVal α [a, litNeg b] = true :=
    (clauseEvalVal_iff α [a, litNeg b]).mpr (CNF.entails_clause_def.mp h2 α hα)
  have hm1 : evalLitVal α a = true ∨ evalLitVal α b = true := by
    simpa [clauseEvalVal] using hs1
  have hm2 : evalLitVal α a = true ∨ evalLitVal α (litNeg b) = true := by
    simpa [clauseEvalVal] using hs2
  rcases hm1 with ha | hb
  · exact ⟨a, by simp, ha⟩
  · rcases hm2 with ha | hnb
    · exact ⟨a, by simp, ha⟩
    · rw [evalLitVal_litNeg, hb] at hnb; exact Bool.noConfusion hnb

public theorem fue_self_unit {F : CNF Nat} {a : Nat}
    (h1 : F.EntailsClause (cnfClause [a, a])) : F.EntailsClause (cnfClause [a]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hs1 : clauseEvalVal α [a, a] = true :=
    (clauseEvalVal_iff α [a, a]).mpr (CNF.entails_clause_def.mp h1 α hα)
  have hm1 : evalLitVal α a = true := by simpa [clauseEvalVal] using hs1
  exact ⟨a, by simp, hm1⟩

@[expose] public def FueMarkPrefix (wstk : List (BitVec 32)) (lo hi maxv cv lit : Nat)
    (P : Nat → Prop) (F_cur : List (List Nat)) (lm : List (BitVec 8)) : Prop :=
  lm.length = 2 * maxv ∧
  ∀ l < 2 * maxv, lm[l]?.getD 0#8 ≠ 0#8 →
    l < 2 * cv ∧ P l ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, l]) ∧
    ∃ pos, lo ≤ pos ∧ pos < hi ∧
      ∃ w : BitVec 32, wstk[pos]? = some w ∧
        w &&& 0x80000000#32 ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = l

public theorem fueMarkPrefix_init {wstk : List (BitVec 32)} {lo maxv cv lit : Nat}
    {P : Nat → Prop} {F_cur : List (List Nat)} {lm : List (BitVec 8)}
    (hlen : lm.length = 2 * maxv) (hzero : CongLitMarksClear maxv lm) :
    FueMarkPrefix wstk lo lo maxv cv lit P F_cur lm :=
  ⟨hlen, fun l hl hnz => absurd (hzero l hl) hnz⟩

public theorem fueMarkPrefix_mono {wstk : List (BitVec 32)} {lo hi hi' maxv cv lit : Nat}
    {P : Nat → Prop} {F_cur : List (List Nat)} {lm : List (BitVec 8)}
    (hle : hi ≤ hi') (h : FueMarkPrefix wstk lo hi maxv cv lit P F_cur lm) :
    FueMarkPrefix wstk lo hi' maxv cv lit P F_cur lm :=
  ⟨h.1, fun l hl hnz =>
    let ⟨hcv, hp, hent, pos, h1, h2, w, hw, hm, hot⟩ := h.2 l hl hnz
    ⟨hcv, hp, hent, pos, h1, Nat.lt_of_lt_of_le h2 hle, w, hw, hm, hot⟩⟩

public theorem fueMarkPrefix_set {wstk : List (BitVec 32)} {lo hi maxv cv lit : Nat}
    {P : Nat → Prop} {F_cur : List (List Nat)} {lm : List (BitVec 8)}
    (h : FueMarkPrefix wstk lo hi maxv cv lit P F_cur lm)
    (hle : lo ≤ hi) {w : BitVec 32} (hw : wstk[hi]? = some w) (hmsb : w &&& 0x80000000#32 ≠ 0#32)
    (hot_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * cv) (_hcv : cv ≤ maxv)
    (hp : P (w &&& 0x7FFFFFFF#32).toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w &&& 0x7FFFFFFF#32).toNat])) (v8 : BitVec 8) :
    FueMarkPrefix wstk lo (hi + 1) maxv cv lit P F_cur
      (lm.set (w &&& 0x7FFFFFFF#32).toNat v8) := by
  refine ⟨by rw [List.length_set, h.1], fun l hl hnz => ?_⟩
  by_cases heq : l = (w &&& 0x7FFFFFFF#32).toNat
  · subst heq; exact ⟨hot_lt, hp, hent, hi, hle, by omega, w, hw, hmsb, rfl⟩
  · have hget : (lm.set (w &&& 0x7FFFFFFF#32).toNat v8)[l]? = lm[l]? :=
      List.getElem?_set_ne (Ne.symm heq)
    rw [hget] at hnz
    exact (fueMarkPrefix_mono (by omega) h).2 l hl hnz

public theorem fueMarkPrefix_set_nz {wstk : List (BitVec 32)} {lo end_ maxv cv lit : Nat}
    {P : Nat → Prop} {F_cur : List (List Nat)} {lm : List (BitVec 8)}
    (h : FueMarkPrefix wstk lo end_ maxv cv lit P F_cur lm) {idx : Nat}
    (hidx : idx < 2 * maxv) (hnz_old : lm[idx]?.getD 0#8 ≠ 0#8) (v8 : BitVec 8) :
    FueMarkPrefix wstk lo end_ maxv cv lit P F_cur (lm.set idx v8) := by
  refine ⟨by rw [List.length_set, h.1], fun l hl hnz => ?_⟩
  by_cases heq : l = idx
  · subst heq; exact h.2 l hl hnz_old
  · have hget : (lm.set idx v8)[l]? = lm[l]? := List.getElem?_set_ne (Ne.symm heq)
    rw [hget] at hnz; exact h.2 l hl hnz

public theorem fueClear_step_occ {wstk : List (BitVec 32)} {i end_ maxv cv lit : Nat}
    {P : Nat → Prop} {F_cur : List (List Nat)} {lm : List (BitVec 8)}
    (h : FueMarkPrefix wstk i end_ maxv cv lit P F_cur lm)
    (hmsb0 : (wstk[i]?.getD 0#32 &&& 0x80000000#32) = 0#32)
    (hmsb1 : (wstk[i + 1]?.getD 0#32 &&& 0x80000000#32) = 0#32) :
    FueMarkPrefix wstk (i + 2) end_ maxv cv lit P F_cur lm := by
  refine ⟨h.1, fun l hl hnz => ?_⟩
  obtain ⟨hcv, hp, hent, pos, h1, h2, w, hw, hm, hot⟩ := h.2 l hl hnz
  refine ⟨hcv, hp, hent, pos, ?_, h2, w, hw, hm, hot⟩
  rcases (by omega : pos = i ∨ pos = i + 1 ∨ i + 2 ≤ pos) with rfl | rfl | hge
  · rw [hw, Option.getD_some] at hmsb0; exact absurd hmsb0 hm
  · rw [hw, Option.getD_some] at hmsb1; exact absurd hmsb1 hm
  · exact hge

public theorem fueClear_step_bin_set0 {wstk : List (BitVec 32)} {i end_ maxv cv lit : Nat}
    {P : Nat → Prop} {F_cur : List (List Nat)} {lm : List (BitVec 8)}
    (h : FueMarkPrefix wstk i end_ maxv cv lit P F_cur lm)
    {w : BitVec 32} (hw : wstk[i]? = some w) :
    FueMarkPrefix wstk (i + 1) end_ maxv cv lit P F_cur
      (lm.set (w &&& 0x7FFFFFFF#32).toNat 0#8) := by
  refine ⟨by rw [List.length_set, h.1], fun l hl hnz => ?_⟩
  by_cases heq : l = (w &&& 0x7FFFFFFF#32).toNat
  · subst heq
    by_cases hbd : (w &&& 0x7FFFFFFF#32).toNat < lm.length
    · rw [List.getElem?_set_self hbd, Option.getD_some] at hnz; exact absurd rfl hnz
    · rw [h.1] at hbd; omega
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hnz
    obtain ⟨hcv, hp, hent, pos, h1, h2, w', hw', hm', hot'⟩ := h.2 l hl hnz
    refine ⟨hcv, hp, hent, pos, ?_, h2, w', hw', hm', hot'⟩
    rcases (by omega : pos = i ∨ i + 1 ≤ pos) with rfl | hge
    · rw [hw] at hw'; cases Option.some.inj hw'; exact absurd hot' (Ne.symm heq)
    · exact hge

public theorem fueClear_step_bin_skip {wstk : List (BitVec 32)} {i end_ maxv cv lit : Nat}
    {P : Nat → Prop} {F_cur : List (List Nat)} {lm : List (BitVec 8)}
    (h : FueMarkPrefix wstk i end_ maxv cv lit P F_cur lm)
    {w : BitVec 32} (hw : wstk[i]? = some w)
    (hnot : ¬ P (w &&& 0x7FFFFFFF#32).toNat) :
    FueMarkPrefix wstk (i + 1) end_ maxv cv lit P F_cur lm := by
  refine ⟨h.1, fun l hl hnz => ?_⟩
  obtain ⟨hcv, hp, hent, pos, h1, h2, w', hw', hm', hot'⟩ := h.2 l hl hnz
  refine ⟨hcv, hp, hent, pos, ?_, h2, w', hw', hm', hot'⟩
  rcases (by omega : pos = i ∨ i + 1 ≤ pos) with rfl | hge
  · rw [hw] at hw'; cases Option.some.inj hw'; subst hot'; exact absurd hp hnot
  · exact hge

public theorem fueClear_done {wstk : List (BitVec 32)} {end_ maxv cv lit : Nat}
    {P : Nat → Prop} {F_cur : List (List Nat)} {lm : List (BitVec 8)}
    (h : FueMarkPrefix wstk end_ end_ maxv cv lit P F_cur lm) :
    CongLitMarksClear maxv lm := by
  intro l hl
  by_cases hnz : lm[l]?.getD 0#8 = 0#8
  · exact hnz
  · obtain ⟨_, _, _, pos, h1, h2, _⟩ := h.2 l hl hnz
    omega

public theorem fue_s2_tmp_set {F_cur : List (List Nat)} {cv v2 mcnt : Nat}
    {tmp : List (BitVec 32)} {ot : BitVec 32}
    (hmc_lt : mcnt < tmp.length) (hot_lt : ot.toNat < 2 * cv)
    (hle : LitEquiv (cnfOfClauses F_cur) (2 * v2) ot.toNat)
    (hold : ∀ k < mcnt, (tmp[k]?.getD 0#32).toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) (2 * v2) (tmp[k]?.getD 0#32).toNat) :
    ∀ k < mcnt + 1, ((tmp.set mcnt ot)[k]?.getD 0#32).toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) (2 * v2) ((tmp.set mcnt ot)[k]?.getD 0#32).toNat := by
  intro k hk
  by_cases hkm : k = mcnt
  · subst hkm
    rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hmc_lt),
      Option.getD_some, List.getElem_set_self]
    exact ⟨hot_lt, hle⟩
  · rw [List.getElem?_set_ne (Ne.symm hkm)]; exact hold k (by omega)

/-! ## 2. `FueState`, `ArrSet` Carve/Merge, Loop Invariants & Callee Transport -/

@[expose] public def FueQueuePreserved (g_len ctrl_off ht_off ht_sz : Nat)
    (h0 : FullHdr) (scr0 scr : List (BitVec 32)) : Prop :=
  CongQueueCtx h0 scr g_len ctrl_off ht_off ht_sz ∧
  ((ctrl_off = 0 ∨ h0.scratch_cap.toNat ≤ ctrl_off) → scr = scr0) ∧
  (∀ occ_bkt bkt_off tail_off inq_off q_off,
    CongCtrlLayout h0 scr0 g_len ctrl_off occ_bkt bkt_off tail_off
      inq_off q_off ht_off ht_sz →
    scr[ctrl_off]? = some (BitVec.ofNat 32 occ_bkt) ∧
    scr[ctrl_off + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
    scr[ctrl_off + 2]? = some (BitVec.ofNat 32 inq_off) ∧
    scr[ctrl_off + 3]? = some (BitVec.ofNat 32 q_off) ∧
    scr[ctrl_off + 4]? = scr0[ctrl_off + 4]? ∧
    scr[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off) ∧
    scr[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
    scr[ctrl_off + 8]? = scr0[ctrl_off + 8]? ∧
    scr[ctrl_off + 9]? = some (BitVec.ofNat 32 tail_off) ∧
    scr[ctrl_off + 10]? = scr0[ctrl_off + 10]? ∧
    scr[ctrl_off + 11]? = scr0[ctrl_off + 11]? ∧
    (∀ idx, idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h0.cur_vars.toNat) →
      scr[idx]? = scr0[idx]?))

private theorem fue_ctrlLayout_congr_hdr {h h' : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hsc : h'.scratch_cap = h.scratch_cap) (hcv : h'.cur_vars = h.cur_vars)
    (hl : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off
      inq_off q_off ht_off ht_sz) :
    CongCtrlLayout h' scr g_len ctrl_off occ_bkt bkt_off tail_off
      inq_off q_off ht_off ht_sz := by
  simpa only [CongCtrlLayout, hsc, hcv] using hl

private theorem fue_queueCtx_congr_hdr {h h' : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off ht_off ht_sz : Nat}
    (hsc : h'.scratch_cap = h.scratch_cap) (hcv : h'.cur_vars = h.cur_vars)
    (hq : CongQueueCtx h scr g_len ctrl_off ht_off ht_sz) :
    CongQueueCtx h' scr g_len ctrl_off ht_off ht_sz := by
  rcases hq with h0 | hcap | ⟨occ_bkt, bkt_off, tail_off, inq_off, q_off, hl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl (by rw [hsc]; exact hcap))
  · exact Or.inr (Or.inr ⟨occ_bkt, bkt_off, tail_off, inq_off, q_off,
      fue_ctrlLayout_congr_hdr hsc hcv hl⟩)

private theorem fue_bv32_ofNat_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (heq : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have ht := congrArg BitVec.toNat heq
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using ht

private theorem fue_ctrlLayout_params_eq {h0 : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off occ1 bkt1 tail1 inq1 q1 occ2 bkt2 tail2 inq2 q2 ht_off ht_sz : Nat}
    (hmax : h0.scratch_cap.toNat < dimacsBound)
    (hl1 : CongCtrlLayout h0 scr g_len ctrl_off occ1 bkt1 tail1 inq1 q1 ht_off ht_sz)
    (h0s : scr[ctrl_off]? = some (BitVec.ofNat 32 occ2))
    (h1s : scr[ctrl_off + 1]? = some (BitVec.ofNat 32 bkt2))
    (h2s : scr[ctrl_off + 2]? = some (BitVec.ofNat 32 inq2))
    (h3s : scr[ctrl_off + 3]? = some (BitVec.ofNat 32 q2))
    (h9s : scr[ctrl_off + 9]? = some (BitVec.ofNat 32 tail2))
    (hl2 : occ2 ≤ congOccBktMax ∧ bkt2 < dimacsBound ∧ tail2 < dimacsBound ∧
      inq2 < dimacsBound ∧ q2 < dimacsBound) :
    occ1 = occ2 ∧ bkt1 = bkt2 ∧ tail1 = tail2 ∧ inq1 = inq2 ∧ q1 = q2 := by
  unfold dimacsBound at hmax hl2
  unfold congOccBktMax at hl2
  obtain ⟨_, _, _, _, _, e0, e1, e2, e3, _, _, e9, _, hocc1, _, _, _, _, hq1, hinq1,
    htail1, hbkt1, hht1, _⟩ := hl1
  have hocc1_lt : occ1 < 2 ^ 32 := by unfold congOccBktMax at hocc1; omega
  have hbkt1_lt : bkt1 < 2 ^ 32 := by omega
  have htail1_lt : tail1 < 2 ^ 32 := by omega
  have hinq1_lt : inq1 < 2 ^ 32 := by omega
  have hq1_lt : q1 < 2 ^ 32 := by omega
  rw [h0s, Option.getD_some] at e0
  rw [h1s, Option.getD_some] at e1
  rw [h2s, Option.getD_some] at e2
  rw [h3s, Option.getD_some] at e3
  rw [h9s, Option.getD_some] at e9
  refine ⟨fue_bv32_ofNat_inj hocc1_lt (by omega) e0.symm,
    fue_bv32_ofNat_inj hbkt1_lt (by omega) e1.symm,
    fue_bv32_ofNat_inj htail1_lt (by omega) e9.symm,
    fue_bv32_ofNat_inj hinq1_lt (by omega) e2.symm,
    fue_bv32_ofNat_inj hq1_lt (by omega) e3.symm⟩

public theorem fue_queuePreserved_init {g_len ctrl_off ht_off ht_sz : Nat}
    {h : FullHdr} {scr : List (BitVec 32)} (hscrl : scr.length = h.scratch_cap.toNat)
    (hq : CongQueueCtx h scr g_len ctrl_off ht_off ht_sz) :
    FueQueuePreserved g_len ctrl_off ht_off ht_sz h scr scr := by
  refine ⟨hq, fun _ => rfl, fun occ_bkt bkt_off tail_off inq_off q_off hl => ?_⟩
  have h12 : ctrl_off + 12 ≤ scr.length := by
    have := hl.2.2.1
    omega
  obtain ⟨_, _, _, _, _, e0, e1, e2, e3, e6, e7, e9, _⟩ := hl
  have hget : ∀ (k : Nat) (_hk : k < 12),
      scr[ctrl_off + k]? = some (scr[ctrl_off + k]'(by omega)) :=
    fun k hk => List.getElem?_eq_getElem (by omega)
  have hgd : ∀ (k : Nat) (hk : k < 12),
      scr[ctrl_off + k]?.getD 0#32 = scr[ctrl_off + k]'(by omega) :=
    fun k hk => by rw [hget k hk, Option.getD_some]
  refine ⟨by rw [show scr[ctrl_off]? = scr[ctrl_off + 0]? from rfl,
      hget 0 (by omega), ← hgd 0 (by omega)]; exact congrArg some e0,
    by rw [hget 1 (by omega), ← hgd 1 (by omega), e1],
    by rw [hget 2 (by omega), ← hgd 2 (by omega), e2],
    by rw [hget 3 (by omega), ← hgd 3 (by omega), e3],
    rfl,
    by rw [hget 6 (by omega), ← hgd 6 (by omega), e6],
    by rw [hget 7 (by omega), ← hgd 7 (by omega), e7],
    rfl,
    by rw [hget 9 (by omega), ← hgd 9 (by omega), e9],
    rfl, rfl, fun _ _ _ _ => rfl⟩

public theorem fue_queuePreserved_hdr {g_len ctrl_off ht_off ht_sz : Nat}
    {h0 h1 : FullHdr} {scr0 scr1 : List (BitVec 32)}
    (hsc : h1.scratch_cap = h0.scratch_cap) (hcv : h1.cur_vars = h0.cur_vars)
    (hp : FueQueuePreserved g_len ctrl_off ht_off ht_sz h0 scr0 scr1) :
    FueQueuePreserved g_len ctrl_off ht_off ht_sz h1 scr0 scr1 := by
  refine ⟨fue_queueCtx_congr_hdr hsc hcv hp.1,
    fun hbad => hp.2.1 (by rwa [← hsc]),
    fun occ_bkt bkt_off tail_off inq_off q_off hl => ?_⟩
  have h := hp.2.2 occ_bkt bkt_off tail_off inq_off q_off
    (fue_ctrlLayout_congr_hdr hsc.symm hcv.symm hl)
  simpa only [hcv] using h

public theorem fue_queuePreserved_trans {g_len ctrl_off ht_off ht_sz : Nat}
    {h0 h1 : FullHdr} {scr0 scr1 scr2 : List (BitVec 32)}
    (hmax : h0.scratch_cap.toNat < dimacsBound)
    (hsc : h1.scratch_cap = h0.scratch_cap) (hcv : h1.cur_vars = h0.cur_vars)
    (hp01 : FueQueuePreserved g_len ctrl_off ht_off ht_sz h0 scr0 scr1)
    (hp12 : FueQueuePreserved g_len ctrl_off ht_off ht_sz h1 scr1 scr2) :
    FueQueuePreserved g_len ctrl_off ht_off ht_sz h0 scr0 scr2 := by
  refine ⟨fue_queueCtx_congr_hdr hsc.symm hcv.symm hp12.1,
    fun hbad => (hp12.2.1 (by rw [hsc]; exact hbad)).trans (hp01.2.1 hbad),
    fun occ_bkt bkt_off tail_off inq_off q_off hl0 => ?_⟩
  have h01 := hp01.2.2 occ_bkt bkt_off tail_off inq_off q_off hl0
  have hctrl_pos : 0 < ctrl_off := hl0.1
  have hctrl_lt : ctrl_off < h0.scratch_cap.toNat := hl0.2.1
  have hq1_h1 : CongQueueCtx h1 scr1 g_len ctrl_off ht_off ht_sz :=
    fue_queueCtx_congr_hdr hsc hcv hp01.1
  rcases hq1_h1 with hc0 | hccap | ⟨occ1, bkt1, tail1, inq1, q1, hl1⟩
  · exact absurd hc0 (by omega)
  · rw [hsc] at hccap; exact absurd hccap (by omega)
  · have hbds0 : occ_bkt ≤ congOccBktMax ∧ bkt_off < dimacsBound ∧
        tail_off < dimacsBound ∧ inq_off < dimacsBound ∧ q_off < dimacsBound := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hocc0, _, _, _, hq0, hinq0, htail0, hbkt0,
        hht0, _⟩ := hl0
      exact ⟨hocc0, by omega, by omega, by omega, by omega⟩
    have hpeq := fue_ctrlLayout_params_eq
      (by rw [hsc]; exact hmax) hl1
      h01.1 h01.2.1 h01.2.2.1 h01.2.2.2.1 h01.2.2.2.2.2.2.2.2.1 hbds0
    rcases hpeq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h12 := hp12.2.2 occ1 bkt1 tail1 inq1 q1 hl1
    refine ⟨h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
      h12.2.2.2.2.2.1, h12.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.1,
      h12.2.2.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.1,
      h12.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.1,
      fun idx h5 hnq hni => ?_⟩
    have h12_idx := h12.2.2.2.2.2.2.2.2.2.2.2 idx h5 hnq (by rw [hcv]; exact hni)
    exact h12_idx.trans (h01.2.2.2.2.2.2.2.2.2.2.2 idx h5 hnq hni)

public structure FueState (g_len ctrl_off ht_off ht_sz : Nat) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop where
  coreSt : CongCoreState F0 F_cur congFindUnitsArrs h0 h vs0 vs
  marks : CongLitMarksClear h.max_vars.toNat vs.lit_mark
  queue : FueQueuePreserved g_len ctrl_off ht_off ht_sz h0 vs0.scratch_buf vs.scratch_buf

@[expose] public def fueWatchTags : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .lit_mark, .tmp_lits]

@[expose] public def fueFvTags : List ArrayFieldTag := [.flags, .values]

public theorem fue_carve_watch (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFindUnitsArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h (congFindUnitsArrs.filter (· ∉ fueWatchTags)) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFindUnitsArrs) (vs := vs) fueWatchTags
    (by decide) congFindUnitsArrs_nodup (by decide)
  simpa only [fueWatchTags, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem fue_merge_watch (h : FullHdr) (vs : ArrVals)
    (lm' : List (BitVec 8)) (tmp' : List (BitVec 32)) :
    (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i8) h.lit_mark lm' ⋆
        array (t := i32) h.tmp_lits tmp' ⋆
        ArrSet h (congFindUnitsArrs.filter (· ∉ fueWatchTags)) vs) =
      ArrSet h congFindUnitsArrs ((vs.set .lit_mark lm').set .tmp_lits tmp') := by
  let vs' := (vs.set .lit_mark lm').set .tmp_lits tmp'
  have hrem : ArrSet h (congFindUnitsArrs.filter (· ∉ fueWatchTags)) vs =
      ArrSet h (congFindUnitsArrs.filter (· ∉ fueWatchTags)) vs' :=
    ArrSet.congr_vals fun a ha => by
      have hf := (List.mem_filter.mp ha).2
      simp only [decide_eq_true_eq] at hf
      have hnl : a ≠ .lit_mark := fun he => hf (he ▸ (by decide))
      have hnt : a ≠ .tmp_lits := fun he => hf (he ▸ (by decide))
      dsimp only [vs']
      rw [ArrVals.get_set_ne _ hnt tmp', ArrVals.get_set_ne _ hnl lm']
  have hm := ArrSet.merge (h := h) (as := congFindUnitsArrs) (vs := vs') fueWatchTags
    (by decide) congFindUnitsArrs_nodup (by decide)
  change (array (t := i32) h.watch_vec vs'.watch_vec ⋆
    array (t := i32) h.watch_stk vs'.watch_stk ⋆
    array (t := i8) h.lit_mark vs'.lit_mark ⋆
    array (t := i32) h.tmp_lits vs'.tmp_lits ⋆
    ArrSet h (congFindUnitsArrs.filter (· ∉ fueWatchTags)) vs) = _
  rw [hrem]
  simpa only [fueWatchTags, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm

public abbrev fue_watch_mem (h0 : FullHdr) (vs : ArrVals)
    (lm' : List (BitVec 8)) (tmp' : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h0.watch_vec vs.watch_vec ⋆
    array (t := i32) h0.watch_stk vs.watch_stk ⋆
    array (t := i8) h0.lit_mark lm' ⋆
    array (t := i32) h0.tmp_lits tmp' ⋆
    ArrSet h0 (congFindUnitsArrs.filter (· ∉ fueWatchTags)) vs

@[expose] public def FueM2Inv (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs : ArrVals) (v2 : BitVec 64)
    (off0 sz0 : Nat) (R : Mem 64 → Prop) : Tup Val [i64, .bool] → Mem 64 → Prop :=
  fun (im2, mkd, _) mm =>
    ∃ lm', lm'.length = 2 * h.max_vars.toNat ∧
      off0 ≤ im2.toNat ∧ im2.toNat ≤ off0 + sz0 ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        (2 * v2.toNat) im2.toNat (off0 + sz0 - im2.toNat) ∧
      FueMarkPrefix vs.watch_stk off0 im2.toNat h.max_vars.toNat h.cur_vars.toNat
        (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm' ∧
      (mkd = false → ∀ l < 2 * h.max_vars.toNat, lm'[l]?.getD 0#8 = 0#8) ∧
      (Eq (h.At hp) ⋆ fue_watch_mem h0 vs lm' vs.tmp_lits ⋆ R) mm

@[expose] public def FueS2Inv (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs : ArrVals) (v2 : BitVec 64)
    (off0 sz0 off1 sz1 : Nat) (R : Mem 64 → Prop) :
    Tup Val [i64, i64] → Mem 64 → Prop :=
  fun (is2, mcnt, _) ms =>
    ∃ lm' tmp', lm'.length = 2 * h.max_vars.toNat ∧ tmp'.length = h.max_vars.toNat ∧
      off1 ≤ is2.toNat ∧ is2.toNat ≤ off1 + sz1 ∧ mcnt.toNat ≤ h.cur_vars.toNat ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        (2 * v2.toNat + 1) is2.toNat (off1 + sz1 - is2.toNat) ∧
      FueMarkPrefix vs.watch_stk off0 (off0 + sz0) h.max_vars.toNat h.cur_vars.toNat
        (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm' ∧
      (∀ k < mcnt.toNat, (tmp'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat) (tmp'[k]?.getD 0#32).toNat) ∧
      (Eq (h.At hp) ⋆ fue_watch_mem h0 vs lm' tmp' ⋆ R) ms

@[expose] public def FueC2Inv (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs : ArrVals) (v2 : BitVec 64)
    (off0 sz0 : Nat) (tmp_s : List (BitVec 32)) (R : Mem 64 → Prop) :
    Tup Val [i64] → Mem 64 → Prop :=
  fun (ic2, _) mc =>
    ∃ lm', lm'.length = 2 * h.max_vars.toNat ∧
      off0 ≤ ic2.toNat ∧ ic2.toNat ≤ off0 + sz0 ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        (2 * v2.toNat) ic2.toNat (off0 + sz0 - ic2.toNat) ∧
      FueMarkPrefix vs.watch_stk ic2.toNat (off0 + sz0) h.max_vars.toNat h.cur_vars.toNat
        (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm' ∧
      (Eq (h.At hp) ⋆ fue_watch_mem h0 vs lm' tmp_s ⋆ R) mc

@[expose] public def FueM1Inv (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs : ArrVals) (lit : BitVec 32)
    (off sz : Nat) (R : Mem 64 → Prop) : Tup Val [i64] → Mem 64 → Prop :=
  fun (im1, _) mm =>
    ∃ lm', lm'.length = 2 * h.max_vars.toNat ∧
      off ≤ im1.toNat ∧ im1.toNat ≤ off + sz ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        lit.toNat im1.toNat (off + sz - im1.toNat) ∧
      FueMarkPrefix vs.watch_stk off im1.toNat h.max_vars.toNat h.cur_vars.toNat
        lit.toNat (fun _ => True) F_cur lm' ∧
      (Eq (h.At hp) ⋆ fue_watch_mem h0 vs lm' vs.tmp_lits ⋆ R) mm

@[expose] public def FueC1Inv (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs : ArrVals) (lit : BitVec 32)
    (off sz : Nat) (R : Mem 64 → Prop) : Tup Val [i64] → Mem 64 → Prop :=
  fun (ic1, _) mc =>
    ∃ lm', lm'.length = 2 * h.max_vars.toNat ∧
      off ≤ ic1.toNat ∧ ic1.toNat ≤ off + sz ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        lit.toNat ic1.toNat (off + sz - ic1.toNat) ∧
      FueMarkPrefix vs.watch_stk ic1.toNat (off + sz) h.max_vars.toNat h.cur_vars.toNat
        lit.toNat (fun _ => True) F_cur lm' ∧
      (Eq (h.At hp) ⋆ fue_watch_mem h0 vs lm' vs.tmp_lits ⋆ R) mc

public theorem fue_carve_fv (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFindUnitsArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
        array (t := i8) h.values vs.values ⋆
        ArrSet h (congFindUnitsArrs.filter (· ∉ fueFvTags)) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFindUnitsArrs) (vs := vs) fueFvTags
    (by decide) congFindUnitsArrs_nodup (by decide)
  simpa only [fueFvTags, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem fue_carve_assignUnit (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFindUnitsArrs vs =
      (ArrSet h assignUnitArrs vs ⋆
        ArrSet h (congFindUnitsArrs.filter (· ∉ assignUnitArrs)) vs) :=
  ArrSet.carve assignUnitArrs assignUnitArrs_sub_findUnits congFindUnitsArrs_nodup (by decide)

public theorem fue_carve_unitFold (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFindUnitsArrs vs =
      (ArrSet h congUnitFoldArrs vs ⋆
        ArrSet h (congFindUnitsArrs.filter (· ∉ congUnitFoldArrs)) vs) :=
  ArrSet.carve congUnitFoldArrs congUnitFoldArrs_sub_findUnits congFindUnitsArrs_nodup (by decide)

public theorem fue_carve_evalEquiv (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFindUnitsArrs vs =
      (ArrSet h congEvalEquivArrs vs ⋆
        ArrSet h (congFindUnitsArrs.filter (· ∉ congEvalEquivArrs)) vs) :=
  ArrSet.carve congEvalEquivArrs congEvalEquivArrs_sub_findUnits
    congFindUnitsArrs_nodup (by decide)

public theorem fue_state_with_tmp_lm {g_len ctrl_off ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0 vs)
    {lm' : List (BitVec 8)} {tmp' : List (BitVec 32)}
    (hlml : lm'.length = 2 * h.max_vars.toNat) (htl : tmp'.length = h.max_vars.toNat)
    (hclr : CongLitMarksClear h.max_vars.toNat lm') :
    FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0
      ((vs.set .lit_mark lm').set .tmp_lits tmp') := by
  let vs' := (vs.set .lit_mark lm').set .tmp_lits tmp'
  have hun : ∀ a, a ≠ .lit_mark → a ≠ .tmp_lits → vs' a = vs a := fun a hnl hnt => by
    dsimp only [vs']; rw [ArrVals.get_set_ne _ hnt tmp', ArrVals.get_set_ne _ hnl lm']
  have hlen' : ArrLensOk h congFindUnitsArrs vs' := fun a ha => by
    by_cases hl : a = .lit_mark
    · subst hl; exact hlml
    · by_cases ht : a = .tmp_lits
      · subst ht; exact htl
      · rw [hun a hl ht]; exact hst.coreSt.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.coreSt.core rfl rfl rfl rfl rfl
    hst.coreSt.core.cur_level_zero rfl rfl hst.coreSt.core.witness.inconsistent_sound
    (hun .values (by decide) (by decide)) (hun .level (by decide) (by decide))
    (hun .reason (by decide) (by decide)) (hun .trail (by decide) (by decide))
    (hun .trail_pos (by decide) (by decide)) (hun .frame_trail (by decide) (by decide))
    (hun .arena (by decide) (by decide)) (hun .watch_vec (by decide) (by decide))
    (hun .watch_stk (by decide) (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide) (by decide)]
    exact hst.coreSt.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = vs.repr from hun .repr (by decide) (by decide)]
    exact hst.coreSt.repr_inv
  have hscr' : vs'.scratch_buf = vs.scratch_buf := hun .scratch_buf (by decide) (by decide)
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide) (by decide)]
    exact hst.coreSt.glue_used23_eq
  exact ⟨⟨hlen', hcore', hst.coreSt.hdr, hrefs', hrepr', hgu'⟩, hclr,
    by rw [hscr']; exact hst.queue⟩

public theorem fue_state_of_assignUnit {g_len ctrl_off ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hst : FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0 vs)
    (hpost : AssignUnitPost F0 F_cur h
      (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vs vs' lit ok) :
    FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0
      (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql') vs0 vs' := by
  refine ⟨cg_coreState_of_assignUnit hst.coreSt hpost, ?_, ?_⟩
  · have hlm' : vs'.lit_mark = vs.lit_mark := hpost.unowned_eq .lit_mark (by decide)
    change CongLitMarksClear h.max_vars.toNat vs'.lit_mark
    rw [hlm']; exact hst.marks
  · have hscr' : vs'.scratch_buf = vs.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
    rw [hscr']; exact hst.queue

public theorem fue_state_of_unitFold {g_len ctrl_off ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h')
    (hlen_uf : ArrLensOk h' congUnitFoldArrs vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hrefs_uf : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr) :
    FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h' vs0
      (cgOverlay congUnitFoldArrs vs' vs) := by
  refine ⟨cg_coreState_of_unitFold hst.coreSt hhdr hlen_uf hcore' hrefs_uf hrepr', ?_, ?_⟩
  · have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hhdr.cfg
    have hlm : (cgOverlay congUnitFoldArrs vs' vs).lit_mark = vs.lit_mark :=
      cgOverlay_not_mem (a := .lit_mark) (by decide)
    rw [hmv, hlm]; exact hst.marks
  · have hscr : (cgOverlay congUnitFoldArrs vs' vs).scratch_buf = vs.scratch_buf :=
      cgOverlay_not_mem (a := .scratch_buf) (by decide)
    rw [hscr]; exact hst.queue

public theorem fue_state_of_evalEquiv {g_len ctrl_off ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h')
    (hlen_ef : ArrLensOk h' congEvalEquivArrs vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hrefs_ef : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr)
    (hq_step : FueQueuePreserved g_len ctrl_off ht_off ht_sz h vs.scratch_buf vs'.scratch_buf)
    (hgu' : vs'.glue_used[23]? = vs.glue_used[23]?) :
    FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h' vs0
      (cgOverlay congEvalEquivArrs vs' vs) := by
  let vs_m := cgOverlay congEvalEquivArrs vs' vs
  have heq_ef : ∀ a ∈ congEvalEquivArrs, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl hcore'.cur_level_zero
    rfl rfl hcore'.witness.inconsistent_sound
    (heq_ef .values (by decide)) (heq_ef .level (by decide)) (heq_ef .reason (by decide))
    (heq_ef .trail (by decide)) (heq_ef .trail_pos (by decide)) (heq_ef .frame_trail (by decide))
    (heq_ef .arena (by decide)) (heq_ef .watch_vec (by decide)) (heq_ef .watch_stk (by decide))
  have hlen_m := cgOverlay_arrLensOk hhdr.cfg hlen_ef hst.coreSt.arr_lens
  have hrefs_m : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs_m.arena = vs'.arena from heq_ef .arena (by decide), hrefs_ef]
    exact hst.coreSt.arena_refs
  have hrepr_m : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [show vs_m.repr = vs'.repr from heq_ef .repr (by decide)]; exact hrepr'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hhdr.cfg
  have hlm : vs_m.lit_mark = vs.lit_mark := cgOverlay_not_mem (a := .lit_mark) (by decide)
  have hscr_m : vs_m.scratch_buf = vs'.scratch_buf := heq_ef .scratch_buf (by decide)
  have hq0h : FueQueuePreserved g_len ctrl_off ht_off ht_sz h0 vs0.scratch_buf vs_m.scratch_buf :=
    by
    rw [hscr_m]
    exact fue_queuePreserved_trans
      (by
        have hsc0 : h0.scratch_cap = h.scratch_cap :=
          (congrArg FullHdrCfg.scratch_cap hst.coreSt.hdr.cfg).symm
        rw [hsc0]; exact hst.coreSt.core.caps.scratch_cap_lt)
      (congrArg FullHdrCfg.scratch_cap hst.coreSt.hdr.cfg) hst.coreSt.hdr.cur_vars
      hst.queue hq_step
  have hgu_m : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs_m.glue_used = vs'.glue_used from heq_ef .glue_used (by decide), hgu']
    exact hst.coreSt.glue_used23_eq
  exact ⟨⟨hlen_m, hcore_m, hst.coreSt.hdr.trans hhdr, hrefs_m, hrepr_m, hgu_m⟩,
    by rw [hmv, hlm]; exact hst.marks, hq0h⟩

/-! ## 3. Callee Call Wrappers & Finish -/

public theorem fue_call_assignUnit {Γ : Env}
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {hp : BitVec 64} {lit : BitVec 32} {g_len ctrl_off ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [.bool] → Expr Val Cont bs}
    (hst : FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0 vs)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hlit_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m)
    (hcont : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h' vs0 vs' →
      (ok = false → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' →
      wp Γ Q X (cont (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
      (Arg.var hp, Arg.var lit, ()) cont) m := by
  have hm_au : (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆
      (ArrSet h (congFindUnitsArrs.filter (· ∉ assignUnitArrs)) vs ⋆ R)) m := by
    rw [fue_carve_assignUnit] at hm; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddUnit
  refine ⟨F0, F_cur, h, vs, _,
    cg_assignUnitOk_of_core hst.coreSt.core.bounds
      (fun a ha => hst.coreSt.arr_lens a (assignUnitArrs_sub_findUnits ha))
      hst.coreSt.core.witness,
    fun _ => hlit_ent, hm_au, ?_⟩
  intro ok te1 prop1 cl1 unass1 unfl1 inc1 ta1 ba1 hl1 qsi1 qss1 qf1 ql1 vs1 m1 h1 hpost1 hm1
  have hst1 := fue_state_of_assignUnit hst hpost1
  have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congFindUnitsArrs vs1 ⋆ R) m1 := by
    have hrest : ArrSet h (congFindUnitsArrs.filter (· ∉ assignUnitArrs)) vs =
        ArrSet h1 (congFindUnitsArrs.filter (· ∉ assignUnitArrs)) vs1 := by
      rw [ArrSet.congr_hdr (h := h) (h' := h1) rfl]
      exact ArrSet.congr_vals fun c hc => by
        have hf := (List.mem_filter.mp hc).2
        simp only [decide_eq_true_eq] at hf
        exact (hpost1.unowned_eq c hf).symm
    rw [fue_carve_assignUnit, ← hrest]; exact sep_cast hm1 (by ac_rfl)
  exact hcont ok h1 vs1 m1 hst1 (fun hf => by
    have := hpost1.on_false_lt hlit_lt hf; exact ⟨this.2, this.1⟩) hm1_pack

public theorem fue_call_unitFold {Γ : Env}
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {hp : BitVec 64} {g_len ctrl_off ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [i64] → Expr Val Cont bs}
    (hst : FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m)
    (hcont : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h' vs0 vs' →
      (r = 2#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' →
      wp Γ Q X (cont (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_congruence_unit_fold"
      (Arg.var hp, Arg.imm 0xFFFFFFFF#32, Arg.imm 0#32, ()) cont) m := by
  have hm_uf : (Eq (h.At hp) ⋆ ArrSet h congUnitFoldArrs vs ⋆
      (ArrSet h (congFindUnitsArrs.filter (· ∉ congUnitFoldArrs)) vs ⋆ R)) m := by
    rw [fue_carve_unitFold] at hm; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hUnit
  refine ⟨F0, F_cur, h, vs, _,
    fun a ha => hst.coreSt.arr_lens a (congUnitFoldArrs_sub_findUnits ha),
    hst.coreSt.core, hst.coreSt.repr_inv, Or.inl rfl, hm_uf, ?_⟩
  intro r h' vs_uf m' hcfg hlen_uf hcore_uf hcv hfu hal htl hmc hex hdel hd har hrepr _ hr2 hm'
  have hhdr : UnitHdrFrame h h' := ⟨hcfg, hcv, hfu, hal, htl, hmc, hex, hdel, hd⟩
  let vs' := cgOverlay congUnitFoldArrs vs_uf vs
  have hst' := fue_state_of_unitFold hst hhdr hlen_uf hcore_uf har hrepr
  have hm_pack : (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' := by
    have hrest : ArrSet h (congFindUnitsArrs.filter (· ∉ congUnitFoldArrs)) vs =
        ArrSet h' (congFindUnitsArrs.filter (· ∉ congUnitFoldArrs)) vs :=
      ArrSet.congr_hdr hcfg
    rw [cgOverlay_arrSet congUnitFoldArrs_sub_findUnits congFindUnitsArrs_nodup (by decide),
      ← hrest]
    exact sep_cast hm' (by ac_rfl)
  exact hcont r h' vs' m' hst' (fun h2 => (hr2 h2).2) hm_pack

public theorem fue_call_evalEquiv {Γ : Env}
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp ctrl_off : BitVec 64} {a b : BitVec 32} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [i64] → Expr Val Cont bs}
    (hst : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h0 h vs0 vs)
    (ha_lt : a.toNat < 2 * h.cur_vars.toNat) (hb_lt : b.toNat < 2 * h.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m)
    (hcont : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h0 h' vs0 vs' →
      h'.cur_vars = h.cur_vars → vs'.tmp_lits = vs.tmp_lits →
      (r = 2#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' →
      wp Γ Q X (cont (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32, i32, i64]) (bs := [i64])
      "kissat_congruence_eval_equiv"
      (Arg.var hp, Arg.var a, Arg.var b, Arg.imm 1#32, Arg.var ctrl_off, ()) cont) m := by
  have hm_ef : (Eq (h.At hp) ⋆ ArrSet h congEvalEquivArrs vs ⋆
      (ArrSet h (congFindUnitsArrs.filter (· ∉ congEvalEquivArrs)) vs ⋆ R)) m := by
    rw [fue_carve_evalEquiv] at hm; exact sep_cast hm (by ac_rfl)
  have hq_h : CongQueueCtx h vs.scratch_buf g_len ctrl_off.toNat ht_off ht_sz :=
    fue_queueCtx_congr_hdr (congrArg FullHdrCfg.scratch_cap hst.coreSt.hdr.cfg)
      hst.coreSt.hdr.cur_vars hst.queue.1
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEval
  refine ⟨F0, F_cur, h, vs, g_len, ht_off, ht_sz, _,
    fun t ht => hst.coreSt.arr_lens t (congEvalEquivArrs_sub_findUnits ht),
    hst.coreSt.core, hst.coreSt.repr_inv, ha_lt, hb_lt, heqv, hq_h, hm_ef, ?_⟩
  intro r h' vs_ef m' hcfg hlen_ef hcore_ef hcv hfu hal htl hmc hex hdel hd har hrepr
    hq_ctx' hzero' hctrl' _ hr2 hgu' hm'
  have hhdr : UnitHdrFrame h h' := ⟨hcfg, hcv, hfu, hal, htl, hmc, hex, hdel, hd⟩
  let vs' := cgOverlay congEvalEquivArrs vs_ef vs
  have hq_step : FueQueuePreserved g_len ctrl_off.toNat ht_off ht_sz h
      vs.scratch_buf vs_ef.scratch_buf :=
    ⟨fue_queueCtx_congr_hdr (congrArg FullHdrCfg.scratch_cap hcfg.symm) hcv.symm hq_ctx',
      hzero', hctrl'⟩
  have hst' := fue_state_of_evalEquiv hst hhdr hlen_ef hcore_ef har hrepr hq_step hgu'
  have hm_pack : (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' := by
    have hrest : ArrSet h (congFindUnitsArrs.filter (· ∉ congEvalEquivArrs)) vs =
        ArrSet h' (congFindUnitsArrs.filter (· ∉ congEvalEquivArrs)) vs :=
      ArrSet.congr_hdr hcfg
    rw [cgOverlay_arrSet congEvalEquivArrs_sub_findUnits congFindUnitsArrs_nodup (by decide),
      ← hrest]
    exact sep_cast hm' (by ac_rfl)
  have htmp_keep : vs'.tmp_lits = vs.tmp_lits := by
    change cgOverlay congEvalEquivArrs vs_ef vs ArrayFieldTag.tmp_lits = vs.tmp_lits
    exact cgOverlay_not_mem (a := .tmp_lits) (by decide)
  exact hcont r h' vs' m' hst' hcv htmp_keep (fun h2 => (hr2 h2).2) hm_pack

public theorem fue_finish {hp ctrl_off r : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hst : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h0 h vs0 vs)
    (hr : r = 1#64 ∨ r = 20#64) (h20 : r = 20#64 → F0.Unsat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congFindUnitsArrs vs' →
      CongDenseCore F0 F_cur h' vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      CongQueueCtx h' vs'.scratch_buf g_len ctrl_off.toNat ht_off ht_sz →
      ((ctrl_off.toNat = 0 ∨ h0.scratch_cap.toNat ≤ ctrl_off.toNat) →
        vs'.scratch_buf = vs0.scratch_buf) →
      (∀ occ_bkt bkt_off tail_off inq_off q_off,
        CongCtrlLayout h0 vs0.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
          inq_off q_off ht_off ht_sz →
        vs'.scratch_buf[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
        vs'.scratch_buf[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 4]? = vs0.scratch_buf[ctrl_off.toNat + 4]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
        vs'.scratch_buf[ctrl_off.toNat + 8]? = vs0.scratch_buf[ctrl_off.toNat + 8]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 10]? = vs0.scratch_buf[ctrl_off.toNat + 10]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 11]? = vs0.scratch_buf[ctrl_off.toNat + 11]? ∧
        (∀ idx, idx ≠ ctrl_off.toNat + 5 →
          ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
          ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h0.cur_vars.toNat) →
          vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?)) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' → Q (r, ()) m') :
    Q (r, ()) m :=
  hQ r h vs m hst.coreSt.hdr.cfg hst.coreSt.arr_lens hst.coreSt.core hst.marks
    hst.coreSt.hdr.cur_vars hst.coreSt.hdr.fuel hst.coreSt.hdr.arena_len
    hst.coreSt.hdr.tmp_len hst.coreSt.hdr.min_clr_len hst.coreSt.hdr.extend_len
    hst.coreSt.hdr.delayed_len hst.coreSt.hdr.d_eq hst.coreSt.arena_refs
    hst.coreSt.repr_inv
    (fue_queueCtx_congr_hdr (congrArg FullHdrCfg.scratch_cap hst.coreSt.hdr.cfg)
      hst.coreSt.hdr.cur_vars hst.queue.1)
    hst.queue.2.1 hst.queue.2.2 hr h20 hst.coreSt.glue_used23_eq hm

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
