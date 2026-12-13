/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic

/-!
# Gate, Hash-Table, Worklist & XOR/ITE Semantic Theory (`Proofs.Congruence.GateTheory`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. `xorEvalList` & Gate Semantic Constructors -/

public theorem xorEvalList_nil (α : Nat → Bool) : xorEvalList α [] = false := rfl

public theorem xorEvalList_cons (α : Nat → Bool) (x : Nat) (xs : List Nat) :
    xorEvalList α (x :: xs) = (evalLitVal α x != xorEvalList α xs) := rfl

public theorem xorEvalList_append (α : Nat → Bool) (xs ys : List Nat) :
    xorEvalList α (xs ++ ys) = (xorEvalList α xs != xorEvalList α ys) := by
  induction xs with
  | nil => rw [List.nil_append, xorEvalList_nil, Bool.false_bne]
  | cons a as ih =>
    rw [List.cons_append, xorEvalList_cons, xorEvalList_cons, ih]
    cases evalLitVal α a <;> cases xorEvalList α as <;> cases xorEvalList α ys <;> rfl

public theorem xorEvalList_pair (α : Nat → Bool) (a b : Nat) :
    xorEvalList α [a, b] = (evalLitVal α a != evalLitVal α b) := by
  rw [xorEvalList_cons, xorEvalList_cons, xorEvalList_nil]
  cases evalLitVal α a <;> cases evalLitVal α b <;> rfl

public theorem xorEvalList_triple (α : Nat → Bool) (a b c : Nat) :
    xorEvalList α [a, b, c] = (evalLitVal α a != (evalLitVal α b != evalLitVal α c)) := by
  rw [xorEvalList_cons, xorEvalList_cons, xorEvalList_cons, xorEvalList_nil]
  cases evalLitVal α a <;> cases evalLitVal α b <;> cases evalLitVal α c <;> rfl

public theorem xorEvalList_perm (α : Nat → Bool) {xs ys : List Nat} (hp : List.Perm xs ys) :
    xorEvalList α xs = xorEvalList α ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [xorEvalList_cons, xorEvalList_cons, ih]
  | swap a b l =>
    rw [xorEvalList_cons, xorEvalList_cons, xorEvalList_cons, xorEvalList_cons]
    cases evalLitVal α a <;> cases evalLitVal α b <;> cases xorEvalList α l <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem xorEvalList_of_litEquiv {f : CNF Nat} {α : Nat → Bool} (hα : f.Sat α) :
    ∀ {xs ys : List Nat}, xs.length = ys.length →
      (∀ i < xs.length, LitEquiv f (xs[i]?.getD 0) (ys[i]?.getD 0)) →
      xorEvalList α xs = xorEvalList α ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    have h0 := heq 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.getD_some] at h0
    have ih := xorEvalList_of_litEquiv (xs := xs) (ys := ys) hα (by simpa using hlen)
      (fun i hi => by simpa using heq (i + 1) (by simpa using Nat.succ_lt_succ hi))
    rw [xorEvalList_cons, xorEvalList_cons, litEquiv_eval hα h0, ih]

public theorem xorEvalList_litNeg_head (α : Nat → Bool) (x : Nat) (xs : List Nat) :
    xorEvalList α (litNeg x :: xs) = !(xorEvalList α (x :: xs)) := by
  rw [xorEvalList_cons, xorEvalList_cons, evalLitVal_litNeg]
  cases evalLitVal α x <;> cases xorEvalList α xs <;> rfl

public theorem xorEvalList_dedup_adj (α : Nat → Bool) (x : Nat) (xs : List Nat) :
    xorEvalList α (x :: x :: xs) = xorEvalList α xs := by
  rw [xorEvalList_cons, xorEvalList_cons]
  cases evalLitVal α x <;> cases xorEvalList α xs <;> rfl

public theorem xorGateDef_of_eval_eq {f : CNF Nat} {g a b : Nat}
    (h : ∀ α : Nat → Bool, f.Sat α →
      evalLitVal α g = (evalLitVal α a != evalLitVal α b)) :
    XorGateDef f g a b := by
  refine ⟨cg_entails_of_eval_mem fun α hα => ?_, cg_entails_of_eval_mem fun α hα => ?_,
    cg_entails_of_eval_mem fun α hα => ?_, cg_entails_of_eval_mem fun α hα => ?_⟩
  · have hv := h α hα
    cases ha : evalLitVal α a <;> cases hb : evalLitVal α b
    · exact ⟨litNeg a, by simp, by simp [evalLitVal_litNeg, ha]⟩
    · exact ⟨g, by simp, by simp [hv, ha, hb]⟩
    · exact ⟨g, by simp, by simp [hv, ha, hb]⟩
    · exact ⟨b, by simp, hb⟩
  · have hv := h α hα
    cases ha : evalLitVal α a <;> cases hb : evalLitVal α b
    · exact ⟨litNeg b, by simp, by simp [evalLitVal_litNeg, hb]⟩
    · exact ⟨g, by simp, by simp [hv, ha, hb]⟩
    · exact ⟨g, by simp, by simp [hv, ha, hb]⟩
    · exact ⟨a, by simp, ha⟩
  · have hv := h α hα
    cases ha : evalLitVal α a <;> cases hb : evalLitVal α b
    · exact ⟨litNeg g, by simp, by simp [evalLitVal_litNeg, hv, ha, hb]⟩
    · exact ⟨b, by simp, hb⟩
    · exact ⟨a, by simp, ha⟩
    · exact ⟨a, by simp, ha⟩
  · have hv := h α hα
    cases ha : evalLitVal α a <;> cases hb : evalLitVal α b
    · exact ⟨litNeg a, by simp, by simp [evalLitVal_litNeg, ha]⟩
    · exact ⟨litNeg a, by simp, by simp [evalLitVal_litNeg, ha]⟩
    · exact ⟨litNeg b, by simp, by simp [evalLitVal_litNeg, hb]⟩
    · exact ⟨litNeg g, by simp, by simp [evalLitVal_litNeg, hv, ha, hb]⟩

public theorem iteGateDef_of_eval_eq {f : CNF Nat} {g c t e : Nat}
    (h : ∀ α : Nat → Bool, f.Sat α →
      evalLitVal α g = if evalLitVal α c then evalLitVal α t else evalLitVal α e) :
    IteGateDef f g c t e := by
  refine ⟨cg_entails_of_eval_mem fun α hα => ?_, cg_entails_of_eval_mem fun α hα => ?_,
    cg_entails_of_eval_mem fun α hα => ?_, cg_entails_of_eval_mem fun α hα => ?_⟩
  · have hv := h α hα
    cases hc : evalLitVal α c <;> cases ht : evalLitVal α t
    · exact ⟨litNeg c, by simp, by simp [evalLitVal_litNeg, hc]⟩
    · exact ⟨litNeg c, by simp, by simp [evalLitVal_litNeg, hc]⟩
    · exact ⟨litNeg t, by simp, by simp [evalLitVal_litNeg, ht]⟩
    · exact ⟨g, by simp, by simp [hv, hc, ht]⟩
  · have hv := h α hα
    cases hc : evalLitVal α c <;> cases he : evalLitVal α e
    · exact ⟨litNeg e, by simp, by simp [evalLitVal_litNeg, he]⟩
    · exact ⟨g, by simp, by simp [hv, hc, he]⟩
    · exact ⟨c, by simp, hc⟩
    · exact ⟨c, by simp, hc⟩
  · have hv := h α hα
    cases hc : evalLitVal α c <;> cases ht : evalLitVal α t
    · exact ⟨litNeg c, by simp, by simp [evalLitVal_litNeg, hc]⟩
    · exact ⟨litNeg c, by simp, by simp [evalLitVal_litNeg, hc]⟩
    · exact ⟨litNeg g, by simp, by simp [evalLitVal_litNeg, hv, hc, ht]⟩
    · exact ⟨t, by simp, ht⟩
  · have hv := h α hα
    cases hc : evalLitVal α c <;> cases he : evalLitVal α e
    · exact ⟨litNeg g, by simp, by simp [evalLitVal_litNeg, hv, hc, he]⟩
    · exact ⟨e, by simp, he⟩
    · exact ⟨c, by simp, hc⟩
    · exact ⟨c, by simp, hc⟩

/-! ## 2. `CongGateAt`, `CongGateSeqOk`, `CongGateInSeq`, `CongHtInv` -/

public theorem congGateArity_of_ne3 {mword : BitVec 32} (h : (mword >>> 28) ≠ 3#32) :
    congGateArity mword = (mword &&& 0xFF#32).toNat := by
  simp [congGateArity, h]

public theorem congGateArity_of_eq3 {mword : BitVec 32} (h : (mword >>> 28) = 3#32) :
    congGateArity mword = (mword &&& 0x03FFFFFF#32).toNat := by
  simp [congGateArity, h]

public theorem congGateStride_eq_arity {mword : BitVec 32}
    (h : (mword &&& 0x08000000#32) = 0#32) :
    congGateStride mword = congGateArity mword := by
  simp [congGateStride, h]

public theorem congGateStride_of_flag {mword : BitVec 32}
    (h : (mword &&& 0x08000000#32) ≠ 0#32) :
    congGateStride mword = 3 := by
  simp [congGateStride, h]

private theorem congGateAt_mono {maxA maxB : Nat} (hle : maxA ≤ maxB)
    {F_cur : List (List Nat)} {cv : Nat} {scr : List (BitVec 32)} {g_len g : Nat}
    (h : CongGateAt maxA F_cur cv scr g_len g) : CongGateAt maxB F_cur cv scr g_len g := by
  obtain ⟨lhs, mword, eff_a, h0, h1, hlhs, hbd, hst, hcv, ha, heff, hfl, hsent, hrhs, hsem⟩ := h
  exact ⟨lhs, mword, eff_a, h0, h1, hlhs, hbd, hst, hcv, Nat.le_trans ha hle, heff, hfl, hsent,
    hrhs, hsem⟩

private theorem congGateAt_frame_span {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr scr' : List (BitVec 32)}
    (hpref : ∀ idx, g ≤ idx → idx < g + 2 + congGateStride (scr[g + 1]?.getD 0#32) →
      scr'[idx]? = scr[idx]?)
    (h : CongGateAt maxA F_cur cv scr g_len g) : CongGateAt maxA F_cur cv scr' g_len g := by
  obtain ⟨lhs, mword, eff_a, h0, h1, hlhs, hbd, hst, hcv, ha, heff, hfl, hsent, hrhs, hsem⟩ := h
  have hm_eq : scr[g + 1]?.getD 0#32 = mword := by rw [h1, Option.getD_some]
  have ha_le_s : congGateArity mword ≤ congGateStride (scr[g + 1]?.getD 0#32) := by
    rw [hm_eq]; exact hst
  have hdt : (scr'.drop (g + 2)).take eff_a = (scr.drop (g + 2)).take eff_a := by
    have hle1 : g + 2 + eff_a ≤ scr.length := by
      have h1l : g + 1 < scr.length := (List.getElem?_eq_some_iff.mp h1).1
      rcases Nat.eq_zero_or_pos eff_a with hz | hp
      · omega
      · obtain ⟨_, hr, _⟩ := hrhs (eff_a - 1) (by omega)
        have hrl := (List.getElem?_eq_some_iff.mp hr).1; omega
    have hle2 : g + 2 + eff_a ≤ scr'.length := by
      have h1' := (hpref (g + 1) (by omega) (by rw [hm_eq]; omega)).trans h1
      have h1l : g + 1 < scr'.length := (List.getElem?_eq_some_iff.mp h1').1
      rcases Nat.eq_zero_or_pos eff_a with hz | hp
      · omega
      · obtain ⟨_, hr, _⟩ := hrhs (eff_a - 1) (by omega)
        have hr' := (hpref (g + 2 + (eff_a - 1)) (by omega)
          (by rw [hm_eq]; omega)).trans hr
        have hrl := (List.getElem?_eq_some_iff.mp hr').1; omega
    refine List.ext_getElem
      (by simp only [List.length_take, List.length_drop]; omega) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop]
    have hk_lt : k < eff_a := by simp only [List.length_take, List.length_drop] at hk1; omega
    have heq := hpref (g + 2 + k) (by omega) (by rw [hm_eq]; omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
    exact Option.some.inj heq
  refine ⟨lhs, mword, eff_a,
    (hpref g (by omega) (by rw [hm_eq]; omega)).trans h0,
    (hpref (g + 1) (by omega) (by rw [hm_eq]; omega)).trans h1,
    hlhs, hbd, hst, hcv, ha, heff, hfl,
    fun hlt => (hpref (g + 2 + eff_a) (by omega) (by rw [hm_eq]; omega)).trans (hsent hlt),
    fun k hk => ?_, fun hng => ?_⟩
  · obtain ⟨r, hr, hne, hlt⟩ := hrhs k hk
    exact ⟨r, (hpref (g + 2 + k) (by omega) (by rw [hm_eq]; omega)).trans hr, hne, hlt⟩
  · obtain ⟨h2eff, hsem0⟩ := hsem hng
    refine ⟨h2eff, ?_⟩
    rcases hsem0 with ⟨ht, hand⟩ | ⟨ht, h2, h4, hxor⟩ | ⟨ht, h3, he3, hite⟩
    · exact Or.inl ⟨ht, by rwa [hdt]⟩
    · exact Or.inr (Or.inl ⟨ht, h2, h4, by rwa [hdt]⟩)
    · refine Or.inr (Or.inr ⟨ht, h3, he3, ?_⟩)
      have har3 : congGateArity mword = 3 := h3
      have hst3 : 3 ≤ congGateStride (scr[g + 1]?.getD 0#32) := har3 ▸ ha_le_s
      rw [hpref (g + 2) (by omega) (by omega), hpref (g + 3) (by omega) (by omega),
        hpref (g + 4) (by omega) (by omega)]
      exact hite

public theorem congGateAt_frame {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr scr' : List (BitVec 32)}
    (hpref : ∀ idx < g_len, scr'[idx]? = scr[idx]?)
    (h : CongGateAt maxA F_cur cv scr g_len g) : CongGateAt maxA F_cur cv scr' g_len g :=
  congGateAt_frame_span (fun idx _ hi => by
    obtain ⟨_, mword, _, _, h1, _, hbd, _⟩ := h
    rw [h1, Option.getD_some] at hi; exact hpref idx (by omega)) h

private theorem congGateAt_ext_len {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g_len' g : Nat}
    {scr : List (BitVec 32)} (hle : g_len ≤ g_len')
    (h : CongGateAt maxA F_cur cv scr g_len g) : CongGateAt maxA F_cur cv scr g_len' g := by
  obtain ⟨lhs, mword, eff_a, h0, h1, hlhs, hbd, hst, hcv, ha, heff, hfl, hsent, hrhs, hsem⟩ := h
  exact ⟨lhs, mword, eff_a, h0, h1, hlhs, Nat.le_trans hbd hle, hst, hcv, ha, heff, hfl, hsent,
    hrhs, hsem⟩

public theorem congGateSeqOk_mono {maxA maxB : Nat} (hle : maxA ≤ maxB)
    {F_cur : List (List Nat)} {cv : Nat} {scr : List (BitVec 32)} {g_len g : Nat}
    (h : CongGateSeqOk maxA F_cur cv scr g_len g) :
    CongGateSeqOk maxB F_cur cv scr g_len g := by
  induction h with
  | done => exact .done
  | step hg _ ih => exact .step (congGateAt_mono hle hg) ih

public theorem congGateSeqOk_append_gate {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len g_len' g : Nat} {scr scr' : List (BitVec 32)}
    (hpref : ∀ idx < g_len, scr'[idx]? = scr[idx]?)
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len g)
    (htail : CongGateSeqOk maxA F_cur cv scr' g_len' g_len)
    (hle : g_len ≤ g_len') :
    CongGateSeqOk maxA F_cur cv scr' g_len' g := by
  induction hseq with
  | done => exact htail
  | @step g0 hg _ ih =>
    have hg' := congGateAt_ext_len hle (congGateAt_frame hpref hg)
    obtain ⟨_, mword, _, _, h1, _, hbd, _⟩ := hg
    have hm_eq : scr'[g0 + 1]?.getD 0#32 = scr[g0 + 1]?.getD 0#32 := by
      rw [hpref (g0 + 1) (by omega)]
    exact .step hg' (by rw [hm_eq]; exact ih)

private theorem congGateSeqOk_inv_lt {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr : List (BitVec 32)} {g_len g : Nat}
    (hs : CongGateSeqOk maxA F_cur cur_vars scr g_len g) (hlt : g < g_len) :
    CongGateAt maxA F_cur cur_vars scr g_len g ∧
      CongGateSeqOk maxA F_cur cur_vars scr g_len
        (g + 2 + congGateStride (scr[g + 1]?.getD 0#32)) := by
  cases hs with
  | done => omega
  | step hg hrest => exact ⟨hg, hrest⟩

public theorem congGateAt_end_le {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr : List (BitVec 32)} (hg : CongGateAt maxA F_cur cv scr g_len g) :
    g + 2 + congGateStride (scr[g + 1]?.getD 0#32) ≤ g_len := by
  obtain ⟨_, mword, _, _, h1, _, hbd, _⟩ := hg
  have hm : scr[g + 1]?.getD 0#32 = mword := by rw [h1, Option.getD_some]
  rw [hm]; exact hbd

private theorem congGateAt_min_step {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr : List (BitVec 32)} (hg : CongGateAt maxA F_cur cv scr g_len g)
    (hng : (scr[g + 1]?.getD 0#32 &&& congGarbFlag) = 0#32) :
    2 ≤ congGateStride (scr[g + 1]?.getD 0#32) ∧
    g + 2 + congGateStride (scr[g + 1]?.getD 0#32) ≤ g_len := by
  obtain ⟨_, mword, eff_a, _, h1, _, hbd, hst, _, _, heff, _, _, _, hsem⟩ := hg
  have hm : scr[g + 1]?.getD 0#32 = mword := by rw [h1, Option.getD_some]
  rw [hm] at hng
  have h2eff := (hsem hng).1
  rw [hm]; exact ⟨by omega, hbd⟩

public theorem congGateSeqOk_frame_slice {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len g : Nat} {scr scr' : List (BitVec 32)}
    (hpref : ∀ idx, g ≤ idx → idx < g_len → scr'[idx]? = scr[idx]?)
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len g) :
    CongGateSeqOk maxA F_cur cv scr' g_len g := by
  induction hseq with
  | done => exact .done
  | @step g0 hg _ ih =>
    have hbd := congGateAt_end_le hg
    have hm_eq : scr'[g0 + 1]?.getD 0#32 = scr[g0 + 1]?.getD 0#32 := by
      rw [hpref (g0 + 1) (by omega) (by omega)]
    refine .step (congGateAt_frame_span
      (fun idx hi1 hi2 => hpref idx hi1 (by omega)) hg) ?_
    rw [hm_eq]
    exact ih fun idx h1 h2 => hpref idx (by omega) h2

private theorem congGateInSeq_frame_slice {scr scr' : List (BitVec 32)} {g_len t k : Nat}
    (hpref : ∀ idx, k ≤ idx → idx < g_len → scr'[idx]? = scr[idx]?)
    (hin : CongGateInSeq scr g_len t k) : CongGateInSeq scr' g_len t k := by
  induction hin with
  | here hlt => exact .here hlt
  | @step g hlt _ ih =>
    have hm_eq : scr'[g + 1]?.getD 0#32 = scr[g + 1]?.getD 0#32 := by
      rw [hpref (g + 1) (by omega) hlt]
    refine .step hlt ?_
    rw [hm_eq]
    exact ih fun idx h1 h2 => hpref idx (by omega) h2

public theorem congGateInSeq_frame {scr scr' : List (BitVec 32)} {g_len t k : Nat}
    (hpref : ∀ idx < g_len, scr'[idx]? = scr[idx]?)
    (hin : CongGateInSeq scr g_len t k) : CongGateInSeq scr' g_len t k :=
  congGateInSeq_frame_slice (fun idx _ hi => hpref idx hi) hin

public theorem congGateSeqOk_at_of_inSeq {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len t k : Nat} {scr : List (BitVec 32)}
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len k) (hin : CongGateInSeq scr g_len t k) :
    CongGateAt maxA F_cur cv scr g_len t := by
  induction hin with
  | here hlt => exact (congGateSeqOk_inv_lt hseq hlt).1
  | @step g hlt _ ih => exact ih (congGateSeqOk_inv_lt hseq (by omega)).2

private theorem congGateSeqOk_inSeq_le {maxA : Nat} {F_cur : List (List Nat)} {cv g_len t k : Nat}
    {scr : List (BitVec 32)}
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len k) (hin : CongGateInSeq scr g_len t k) :
    k ≤ t ∧ t < g_len := by
  induction hin with
  | here hlt => exact ⟨Nat.le_refl _, hlt⟩
  | @step g _ _ ih =>
    have hle := ih (congGateSeqOk_inv_lt hseq (by omega)).2
    omega

private theorem congGateSeqOk_inSeq_step_of_lt {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len g k : Nat} {scr : List (BitVec 32)}
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len k) (hin : CongGateInSeq scr g_len g k)
    (hlt : k < g) :
    CongGateInSeq scr g_len g (k + 2 + congGateStride (scr[k + 1]?.getD 0#32)) ∧
      k + 2 + congGateStride (scr[k + 1]?.getD 0#32) ≤ g := by
  cases hin with
  | here => omega
  | step _ hrest =>
    exact ⟨hrest, (congGateSeqOk_inSeq_le (congGateSeqOk_inv_lt hseq (by omega)).2 hrest).1⟩

private theorem congGateInSeq_step_prefix_aux {scr : List (BitVec 32)} {g_len k0 k1 cur : Nat}
    (h1 : k0 + 1 < g_len) (h2 : k1 < g_len)
    (heq : k1 = k0 + 2 + congGateStride (scr[k0 + 1]?.getD 0#32))
    (hin : CongGateInSeq scr g_len k0 cur) :
    CongGateInSeq scr g_len k1 cur := by
  subst heq
  induction hin with
  | here => exact .step h1 (.here h2)
  | step hlt _ ih => exact .step hlt ih

public theorem congGateInSeq_step_prefix {scr : List (BitVec 32)} {g_len k0 k1 : Nat}
    (h1 : k0 + 1 < g_len) (h2 : k1 < g_len)
    (heq : k1 = k0 + 2 + congGateStride (scr[k0 + 1]?.getD 0#32))
    (hin : CongGateInSeq scr g_len k0 0) :
    CongGateInSeq scr g_len k1 0 :=
  congGateInSeq_step_prefix_aux h1 h2 heq hin

public theorem congGateSeqOk_replace_gate {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len g k : Nat} {scr scr' : List (BitVec 32)}
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len k) (hin : CongGateInSeq scr g_len g k)
    (hfr : ∀ idx < g_len,
      (idx < g ∨ g + 2 + congGateStride (scr[g + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hstride : congGateStride (scr'[g + 1]?.getD 0#32) = congGateStride (scr[g + 1]?.getD 0#32))
    (hg' : CongGateAt maxA F_cur cv scr' g_len g) :
    CongGateSeqOk maxA F_cur cv scr' g_len k := by
  induction hin with
  | here hlt =>
    obtain ⟨_, hrest⟩ := congGateSeqOk_inv_lt hseq hlt
    have hrest' := congGateSeqOk_frame_slice
      (fun idx hi1 hi2 => hfr idx hi2 (Or.inr hi1)) hrest
    exact .step hg' (by rw [hstride]; exact hrest')
  | @step g0 hlt hin_rest ih =>
    obtain ⟨hg0, hrest⟩ := congGateSeqOk_inv_lt hseq (by omega)
    have ⟨_, _⟩ := congGateSeqOk_inSeq_le hrest hin_rest
    have hg0' := congGateAt_frame_span
      (fun idx _ _ => hfr idx (by omega) (Or.inl (by omega))) hg0
    have hm0 : scr'[g0 + 1]?.getD 0#32 = scr[g0 + 1]?.getD 0#32 := by
      rw [hfr (g0 + 1) hlt (Or.inl (by omega))]
    exact .step hg0' (by rw [hm0]; exact ih hrest)

public theorem congGateInSeq_replace_gate {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len g k t : Nat} {scr scr' : List (BitVec 32)}
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len k)
    (hin_g : CongGateInSeq scr g_len g k)
    (hfr : ∀ idx < g_len,
      (idx < g ∨ g + 2 + congGateStride (scr[g + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hstride : congGateStride (scr'[g + 1]?.getD 0#32) = congGateStride (scr[g + 1]?.getD 0#32))
    (hin_t : CongGateInSeq scr g_len t k) :
    CongGateInSeq scr' g_len t k := by
  induction hin_t with
  | here hlt => exact .here hlt
  | @step k0 hlt hrest ih =>
    obtain ⟨_, hseq_rest⟩ := congGateSeqOk_inv_lt hseq (by omega)
    have ⟨hle_g, _⟩ := congGateSeqOk_inSeq_le hseq hin_g
    rcases Nat.eq_or_lt_of_le hle_g with rfl | hlt_kg
    · refine .step hlt ?_
      rw [hstride]
      exact congGateInSeq_frame_slice
        (fun idx hi1 hi2 => hfr idx hi2 (Or.inr hi1)) hrest
    · obtain ⟨hin_g', _⟩ := congGateSeqOk_inSeq_step_of_lt hseq hin_g hlt_kg
      have hm0 : scr'[k0 + 1]?.getD 0#32 = scr[k0 + 1]?.getD 0#32 := by
        rw [hfr (k0 + 1) hlt (Or.inl (by omega))]
      refine .step hlt ?_
      rw [hm0]
      exact ih hseq_rest hin_g'

public theorem congHtInv_replace_gate {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len g ht_off ht_sz : Nat} {scr scr' scr_ht : List (BitVec 32)}
    (hht : CongHtInv maxA F_cur cv scr scr_ht g_len ht_off ht_sz)
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len 0)
    (hin_g : CongGateInSeq scr g_len g 0)
    (hfr : ∀ idx < g_len,
      (idx < g ∨ g + 2 + congGateStride (scr[g + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hstride : congGateStride (scr'[g + 1]?.getD 0#32) = congGateStride (scr[g + 1]?.getD 0#32))
    (hseq' : CongGateSeqOk maxA F_cur cv scr' g_len 0) :
    CongHtInv maxA F_cur cv scr' scr_ht g_len ht_off ht_sz := by
  intro k hk
  rcases hht k hk with he | ht | ⟨_, hin_e⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl ht)
  · have hin_e' := congGateInSeq_replace_gate hseq hin_g hfr hstride hin_e
    exact Or.inr (Or.inr ⟨congGateSeqOk_at_of_inSeq hseq' hin_e', hin_e'⟩)

private theorem congHtInv_mono {maxA maxB : Nat} (hle : maxA ≤ maxB)
    {F_cur : List (List Nat)} {cv : Nat} {scr0 scr : List (BitVec 32)}
    {g_len ht_off ht_sz : Nat}
    (h : CongHtInv maxA F_cur cv scr0 scr g_len ht_off ht_sz) :
    CongHtInv maxB F_cur cv scr0 scr g_len ht_off ht_sz := fun k hk => by
  rcases h k hk with he | ht | ⟨hg, hin⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨congGateAt_mono hle hg, hin⟩)

public theorem congHtInv_clear {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len ht_off ht_sz : Nat} {scr0 scr : List (BitVec 32)}
    (hall : ∀ k < ht_sz, scr[ht_off + k]? = some 0xFFFFFFFF#32) :
    CongHtInv maxA F_cur cv scr0 scr g_len ht_off ht_sz := fun k hk => by
  left; rw [hall k hk, Option.getD_some]

public theorem congHtInv_set_gate {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len ht_off ht_sz : Nat} {scr0 scr : List (BitVec 32)} {slot : Nat} {g : BitVec 32}
    (hinv : CongHtInv maxA F_cur cv scr0 scr g_len ht_off ht_sz)
    (hslot : slot < ht_sz) (harr : ht_off + slot < scr.length)
    (hg : CongGateAt maxA F_cur cv scr0 g_len g.toNat)
    (hin : CongGateInSeq scr0 g_len g.toNat 0) :
    CongHtInv maxA F_cur cv scr0 (scr.set (ht_off + slot) g) g_len ht_off ht_sz := by
  intro k hk
  by_cases hks : k = slot
  · subst hks; right; right
    rw [List.getElem?_set_self harr, Option.getD_some]; exact ⟨hg, hin⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hinv k hk

private theorem congHtInv_set_tomb {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len ht_off ht_sz : Nat} {scr0 scr : List (BitVec 32)} {slot : Nat}
    (hinv : CongHtInv maxA F_cur cv scr0 scr g_len ht_off ht_sz)
    (hslot : slot < ht_sz) (harr : ht_off + slot < scr.length) :
    CongHtInv maxA F_cur cv scr0 (scr.set (ht_off + slot) 0xFFFFFFFE#32) g_len ht_off ht_sz := by
  intro k hk
  by_cases hks : k = slot
  · subst hks; right; left
    rw [List.getElem?_set_self harr, Option.getD_some]
  · rw [List.getElem?_set_ne (by omega)]; exact hinv k hk

/-! ## 3. `CongCtrlLayout` Helpers -/

private theorem cong_pow2_sub1_and_eq_mod {n p : Nat} (_hp : 1 ≤ p) (hp22 : p ≤ 22)
    (x : BitVec 32) (hn : n = 2 ^ p) :
    (x &&& (BitVec.ofNat 32 n - 1#32)).toNat = x.toNat % n := by
  have hlt : 2 ^ p ≤ 4194304 := Nat.pow_le_pow_right (by omega) hp22
  have hsub : (BitVec.ofNat 32 n - 1#32).toNat = 2 ^ p - 1 := by
    have hof : (BitVec.ofNat 32 n).toNat = 2 ^ p := by
      rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hof]; exact Nat.one_le_two_pow)), hof]
    rfl
  rw [BitVec.toNat_and, hsub, hn, Nat.and_two_pow_sub_one_eq_mod]

public theorem cong_and_sub1_u32_eq_mod {occ_bkt : Nat}
    (hp : ∃ p : Nat, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p) (x : BitVec 32) :
    (x &&& (BitVec.ofNat 32 occ_bkt - 1#32)).toNat = x.toNat % occ_bkt := by
  obtain ⟨p, h1, h2, rfl⟩ := hp; exact cong_pow2_sub1_and_eq_mod h1 h2 x rfl

private theorem congCtrlLayout_set_q {h : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hc : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    {scr' : List (BitVec 32)} (_hlen' : scr'.length = scr.length)
    (hk05 : ∀ i < 12, i ≠ 4 → i ≠ 5 → scr'[ctrl_off + i]? = scr[ctrl_off + i]?)
    (hqh' : (scr'[ctrl_off + 4]?.getD 0#32).toNat < occ_bkt)
    (hql' : (scr'[ctrl_off + 5]?.getD 0#32).toNat ≤ occ_bkt)
    (hqok' : ∀ k < (scr'[ctrl_off + 5]?.getD 0#32).toNat,
      (scr'[q_off + ((scr'[ctrl_off + 4]?.getD 0#32).toNat + k) % occ_bkt]?.getD 0#32).toNat <
        2 * h.cur_vars.toNat) :
    CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
  rcases hc with
    ⟨h0, h1, h2, h3, h4, s0, s1, s2, s3, s6, s7, s9, h5, h6, hpow, h7, h8, h9, h10, h11, h12,
     h13, _, _, _⟩
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h5, h6, hpow, h7, h8, h9, h10, h11, h12, h13, hqh', hql', hqok'⟩
  · have hz := hk05 0 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hz; exact (congrArg (Option.getD · 0#32) hz).trans s0
  · exact (congrArg (Option.getD · 0#32) (hk05 1 (by decide) (by decide) (by decide))).trans s1
  · exact (congrArg (Option.getD · 0#32) (hk05 2 (by decide) (by decide) (by decide))).trans s2
  · exact (congrArg (Option.getD · 0#32) (hk05 3 (by decide) (by decide) (by decide))).trans s3
  · exact (congrArg (Option.getD · 0#32) (hk05 6 (by decide) (by decide) (by decide))).trans s6
  · exact (congrArg (Option.getD · 0#32) (hk05 7 (by decide) (by decide) (by decide))).trans s7
  · exact (congrArg (Option.getD · 0#32) (hk05 9 (by decide) (by decide) (by decide))).trans s9

public theorem congCtrlLayout_same_tail {h : FullHdr} {scr scr' : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hc : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hlen' : scr'.length = scr.length)
    (hql' : (scr'[ctrl_off + 5]?.getD 0#32).toNat ≤ occ_bkt)
    (hk : ∀ i < 12, i ≠ 5 → scr'[ctrl_off + i]? = scr[ctrl_off + i]?)
    (hqok' : ∀ k < (scr'[ctrl_off + 5]?.getD 0#32).toNat,
      (scr'[q_off + ((scr'[ctrl_off + 4]?.getD 0#32).toNat + k) % occ_bkt]?.getD 0#32).toNat <
        2 * h.cur_vars.toNat) :
    CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
  refine congCtrlLayout_set_q hc hlen' (fun i hi _ h5 => hk i hi h5) ?_ hql' hqok'
  rw [hk 4 (by decide) (by decide)]
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

public theorem congCtrlLayout_pop_q {h : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hc : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hlen : scr.length = h.scratch_cap.toNat)
    (hpos : 0 < (scr[ctrl_off + 5]?.getD 0#32).toNat) :
    let qh := scr[ctrl_off + 4]?.getD 0#32
    let ql := scr[ctrl_off + 5]?.getD 0#32
    let lit := scr[q_off + qh.toNat]?.getD 0#32
    let tv := lit >>> 1
    let widx := inq_off + (tv >>> 5).toNat
    let mask := ~~~(1#32 <<< (tv &&& 31#32))
    let nqh := (qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)
    let scr' := ((scr.set (ctrl_off + 4) nqh).set (ctrl_off + 5) (ql - 1#32)).set
      widx (scr[widx]?.getD 0#32 &&& mask)
    lit.toNat < 2 * h.cur_vars.toNat ∧ nqh.toNat < occ_bkt ∧
    widx < inq_off + congInqWords h.cur_vars.toNat ∧
    CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
  intro qh ql lit tv widx mask nqh scr'
  rcases hc with
    ⟨h0, h1, h2, h3, h4, s0, s1, s2, s3, s6, s7, s9, h5, h6, hpow, h7, h8, h9, h10, h11, h12, h13,
     hqh_lt, hql_le, hqok⟩
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
    have := hqok 0 hpos; rwa [Nat.add_zero, Nat.mod_eq_of_lt hqh_lt] at this
  have htv_lt : tv.toNat < h.cur_vars.toNat := by
    dsimp only [tv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change lit.toNat / 2 < h.cur_vars.toNat; omega
  have hw_lt : (tv >>> 5).toNat < congInqWords h.cur_vars.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change tv.toNat / 32 < max 1 ((h.cur_vars.toNat + 31) / 32)
    omega
  have hwidx_lt : widx < inq_off + congInqWords h.cur_vars.toNat := by
    dsimp only [widx]; omega
  have hnqh_lt : nqh.toNat < occ_bkt := by
    dsimp only [nqh]; rw [cong_and_sub1_u32_eq_mod hpow]; exact Nat.mod_lt _ h5
  have hql_sub : (ql - 1#32).toNat = ql.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#32 : BitVec 32).toNat ≤ ql.toNat from
      Nat.succ_le_of_lt hpos))]; rfl
  have hnqh_mod : nqh.toNat = (qh.toNat + 1) % occ_bkt := by
    dsimp only [nqh]; rw [cong_and_sub1_u32_eq_mod hpow]
    have hqh1 : (qh + 1#32).toNat = qh.toNat + 1 := by
      have hqh_lt' : qh.toNat < occ_bkt := hqh_lt
      have : qh.toNat + 1 < 2 ^ 32 := by unfold congOccBktMax at h6; omega
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt this]
    rw [hqh1]
  have hscr'_ctrl : ∀ i, i < 12 → i ≠ 4 → i ≠ 5 → scr'[ctrl_off + i]? = scr[ctrl_off + i]? := by
    intro i _ h4' h5'; dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hscr'_4 : scr'[ctrl_off + 4]?.getD 0#32 = nqh := by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hlen]; omega), Option.getD_some]
  have hscr'_5 : scr'[ctrl_off + 5]?.getD 0#32 = ql - 1#32 := by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hlen]; omega),
      Option.getD_some]
  refine ⟨hlit_lt, hnqh_lt, hwidx_lt, ?_⟩
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h5, h6, hpow, h7, h8, h9, h10, h11, h12, h13,
    by rw [hscr'_4]; exact hnqh_lt,
    by rw [hscr'_5, hql_sub]; exact Nat.le_trans (Nat.sub_le _ _) hql_le, ?_⟩
  · have hz := hscr'_ctrl 0 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hz; exact (congrArg (Option.getD · 0#32) hz).trans s0
  · exact (congrArg (Option.getD · 0#32)
      (hscr'_ctrl 1 (by decide) (by decide) (by decide))).trans s1
  · exact (congrArg (Option.getD · 0#32)
      (hscr'_ctrl 2 (by decide) (by decide) (by decide))).trans s2
  · exact (congrArg (Option.getD · 0#32)
      (hscr'_ctrl 3 (by decide) (by decide) (by decide))).trans s3
  · exact (congrArg (Option.getD · 0#32)
      (hscr'_ctrl 6 (by decide) (by decide) (by decide))).trans s6
  · exact (congrArg (Option.getD · 0#32)
      (hscr'_ctrl 7 (by decide) (by decide) (by decide))).trans s7
  · exact (congrArg (Option.getD · 0#32)
      (hscr'_ctrl 9 (by decide) (by decide) (by decide))).trans s9
  · intro k hk; rw [hscr'_5, hql_sub] at hk; rw [hscr'_4, hnqh_mod]
    have hidx : ((qh.toNat + 1) % occ_bkt + k) % occ_bkt = (qh.toNat + (k + 1)) % occ_bkt := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
    rw [hidx]
    have hslot_lt : q_off + (qh.toNat + (k + 1)) % occ_bkt < widx := by
      have := Nat.mod_lt (qh.toNat + (k + 1)) h5; dsimp only [widx]; omega
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
    exact hqok (k + 1) (by change k < (scr[ctrl_off + 5]?.getD 0#32).toNat - 1 at hk; omega)

public theorem congCtrlLayout_unique {h : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off o1 b1 t1 i1 q1 h1 s1 o2 b2 t2 i2 q2 h2 s2 : Nat}
    (hcap : h.scratch_cap.toNat < dimacsBound)
    (hl1 : CongCtrlLayout h scr g_len ctrl_off o1 b1 t1 i1 q1 h1 s1)
    (hl2 : CongCtrlLayout h scr g_len ctrl_off o2 b2 t2 i2 q2 h2 s2) :
    o1 = o2 ∧ b1 = b2 ∧ t1 = t2 ∧ i1 = i2 ∧ q1 = q2 ∧ h1 = h2 ∧ s1 = s2 := by
  have heqc : ∀ {a b : Nat}, a < 2 ^ 32 → b < 2 ^ 32 →
      BitVec.ofNat 32 a = BitVec.ofNat 32 b → a = b := fun ha hb hv => by
    have hv' := congrArg BitVec.toNat hv
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at hv'
  rcases hl1 with ⟨_, _, _, _, _, e1_0, e1_1, e1_2, e1_3, e1_6, e1_7, e1_9,
    _, ho1_le, _, _, _, _, _, _, _, hh1_hi, _, _, _⟩
  rcases hl2 with ⟨_, _, _, _, _, e2_0, e2_1, e2_2, e2_3, e2_6, e2_7, e2_9,
    _, ho2_le, _, _, _, _, _, _, _, hh2_hi, _, _, _⟩
  unfold dimacsBound at hcap; unfold congOccBktMax at ho1_le ho2_le
  exact ⟨heqc (by omega) (by omega) (e1_0.symm.trans e2_0),
    heqc (by omega) (by omega) (e1_1.symm.trans e2_1),
    heqc (by omega) (by omega) (e1_9.symm.trans e2_9),
    heqc (by omega) (by omega) (e1_2.symm.trans e2_2),
    heqc (by omega) (by omega) (e1_3.symm.trans e2_3),
    heqc (by omega) (by omega) (e1_6.symm.trans e2_6),
    heqc (by omega) (by omega) (e1_7.symm.trans e2_7)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
