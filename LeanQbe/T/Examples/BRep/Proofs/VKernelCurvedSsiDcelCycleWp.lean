/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 4 Stage-3 Cycle-Extraction DCEL WP Proof (`VKernelCurvedSsiDcelCycleWp`, `1` Fn)

Proves 100% Tier-1 full functional `byteSem` WP specification for:
- `brep_vkssi_dcel_extract_cycles_wp` (fn 22b: exact canonical ascending-`repHe` cycle partition
  `VkSsiStage3CyclesOk`, extreme-vertex `vkSsiCycleIsCcwRef` orientation at a cycle-member
  lex-min `vMin`, exact `compId`, and CCW outer painting)
  (`brep_vkssi_dcel_ray_climb_cw_wp` lives in `VKernelCurvedSsiDcelRayWp.lean`.)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

private theorem dcc_ne_f {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = false) :
    a = b := Classical.byContradiction (of_decide_eq_false h)

private theorem dcc_ne_t {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = true) :
    a ≠ b := of_decide_eq_true h

private theorem dcc_eq_f {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = false) :
    a ≠ b := of_decide_eq_false h

private theorem dcc_eq_t {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = true) :
    a = b := of_decide_eq_true h

private theorem dcc_ult_t {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = true) :
    a.toNat < b.toNat := vkSsi_ult_true h

private theorem dcc_ult_f {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = false) :
    b.toNat ≤ a.toNat := vkSsi_ult_false h

private theorem dcc_ugt_f {a b : BitVec 64} (h : (CmpOp.ugt.evalBits a b, ()).fst = false) :
    a.toNat ≤ b.toNat := vkSsi_ugt_false h

private theorem dcc_uge_f {a b : BitVec 64} (h : (CmpOp.uge.evalBits a b, ()).fst = false) :
    a.toNat < b.toNat := by
  simp only [CmpOp.evalBits] at h
  have h1 : ¬ (b ≤ a) := fun hle => by
    have h2 : b.ule a = true := BitVec.ule_iff_le.mpr hle
    rw [h2] at h; cases h
  rw [BitVec.le_def] at h1; omega

private theorem dcc_zero_lt_u32 : (0 : Nat) < 2 ^ 32 := by decide

private theorem dcc_getD_eq {α : Type} [Inhabited α] (ls : List α) {i : Nat} (hi : i < ls.length) :
    ls.getD i default = ls[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem dcc_getD_set_self {α : Type} [Inhabited α] (ls : List α) {i : Nat} (v : α)
    (hi : i < ls.length) : (ls.set i v).getD i default = v := by
  rw [dcc_getD_eq _ (by simp [hi]), List.getElem_set_self]

private theorem dcc_getD_set_ne {α : Type} [Inhabited α] (ls : List α) {i j : Nat} (v : α)
    (hj : j < ls.length) (hne : j ≠ i) : (ls.set i v).getD j default = ls.getD j default := by
  rw [dcc_getD_eq _ (by simp [hj]), List.getElem_set_ne (Ne.symm hne), dcc_getD_eq _ hj]

private theorem dcc_nat_getD_eq (ls : List Nat) {i d : Nat} (hi : i < ls.length) :
    ls.getD i d = ls[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem dcc_wp_cmp_guard {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : Arg Val i64} {rc : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : Q (rc, ()) m)
    (hk : (op.evalBits a.val b.val, ()).fst = false → wp Γ Q X k m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl,
                          args := (a, b, ()) }
      fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (rs := [i64]) (Arg.imm rc, ())) k) m := by
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _; apply vkSsi_wp_ret1; exact hFail
  · exact hk

/-! ## 1. Pure Stage-3 Cycle Walk, Lex-Min Vertex, & Outer-Paint Helpers -/

private theorem vkSsi_vertLexLt_irrefl (a : VkSsiVert2Model) : ¬ vkSsiVertLexLt a a := by
  rintro (h | ⟨_, h⟩) <;> { unfold vkSsiRatLt at h; omega }

private theorem vkSsi_vertLexLt_trans {a b c : VkSsiVert2Model}
    (haU : 0 < a.uDen) (hbU : 0 < b.uDen) (hcU : 0 < c.uDen)
    (haV : 0 < a.vDen) (hbV : 0 < b.vDen) (hcV : 0 < c.vDen)
    (h1 : vkSsiVertLexLt a b) (h2 : vkSsiVertLexLt b c) : vkSsiVertLexLt a c := by
  have hRatT : ∀ (n1 n2 n3 : Int) (d1 d2 d3 : Nat), 0 < d1 → 0 < d2 → 0 < d3 →
      n1 * d2 < n2 * d1 → n2 * d3 < n3 * d2 → n1 * d3 < n3 * d1 := by
    intro n1 n2 n3 d1 d2 d3 h1p h2p h3p hlt1 hlt2
    have hm1 : (n1 * d2) * (d3 : Int) < (n2 * d1) * (d3 : Int) :=
      Int.mul_lt_mul_of_pos_right hlt1 (by omega)
    have hm2 : (n2 * d3) * (d1 : Int) < (n3 * d2) * (d1 : Int) :=
      Int.mul_lt_mul_of_pos_right hlt2 (by omega)
    have hEq1 : (n1 * d2) * (d3 : Int) = (n1 * d3) * (d2 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d2 : Int), ← Int.mul_assoc]
    have hEq2 : (n2 * d1) * (d3 : Int) = (n2 * d3) * (d1 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d1 : Int), ← Int.mul_assoc]
    have hEq3 : (n3 * d2) * (d1 : Int) = (n3 * d1) * (d2 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d2 : Int), ← Int.mul_assoc]
    rw [hEq1, hEq2] at hm1; rw [hEq3] at hm2
    have hlt : (n1 * d3) * (d2 : Int) < (n3 * d1) * (d2 : Int) := Int.lt_trans hm1 hm2
    exact Classical.byContradiction fun hge => by
      have hle : n3 * d1 ≤ n1 * d3 := by omega
      have := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ d2); omega
  have hRatEqL : ∀ (n1 n2 n3 : Int) (d1 d2 d3 : Nat), 0 < d1 → 0 < d2 → 0 < d3 →
      n1 * d2 = n2 * d1 → n2 * d3 < n3 * d2 → n1 * d3 < n3 * d1 := by
    intro n1 n2 n3 d1 d2 d3 h1p h2p h3p heq hlt2
    have hm1 : (n1 * d2) * (d3 : Int) = (n2 * d1) * (d3 : Int) := congrArg (· * (d3 : Int)) heq
    have hm2 : (n2 * d3) * (d1 : Int) < (n3 * d2) * (d1 : Int) :=
      Int.mul_lt_mul_of_pos_right hlt2 (by omega)
    have hEq1 : (n1 * d2) * (d3 : Int) = (n1 * d3) * (d2 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d2 : Int), ← Int.mul_assoc]
    have hEq2 : (n2 * d1) * (d3 : Int) = (n2 * d3) * (d1 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d1 : Int), ← Int.mul_assoc]
    have hEq3 : (n3 * d2) * (d1 : Int) = (n3 * d1) * (d2 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d2 : Int), ← Int.mul_assoc]
    rw [hEq1, hEq2] at hm1; rw [hEq3] at hm2; rw [← hm1] at hm2
    exact Classical.byContradiction fun hge => by
      have hle : n3 * d1 ≤ n1 * d3 := by omega
      have := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ d2); omega
  have hRatEqR : ∀ (n1 n2 n3 : Int) (d1 d2 d3 : Nat), 0 < d1 → 0 < d2 → 0 < d3 →
      n1 * d2 < n2 * d1 → n2 * d3 = n3 * d2 → n1 * d3 < n3 * d1 := by
    intro n1 n2 n3 d1 d2 d3 h1p h2p h3p hlt1 heq
    have hm1 : (n1 * d2) * (d3 : Int) < (n2 * d1) * (d3 : Int) :=
      Int.mul_lt_mul_of_pos_right hlt1 (by omega)
    have hm2 : (n2 * d3) * (d1 : Int) = (n3 * d2) * (d1 : Int) := congrArg (· * (d1 : Int)) heq
    have hEq1 : (n1 * d2) * (d3 : Int) = (n1 * d3) * (d2 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d2 : Int), ← Int.mul_assoc]
    have hEq2 : (n2 * d1) * (d3 : Int) = (n2 * d3) * (d1 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d1 : Int), ← Int.mul_assoc]
    have hEq3 : (n3 * d2) * (d1 : Int) = (n3 * d1) * (d2 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d2 : Int), ← Int.mul_assoc]
    rw [hEq1, hEq2] at hm1; rw [hEq3] at hm2; rw [hm2] at hm1
    exact Classical.byContradiction fun hge => by
      have hle : n3 * d1 ≤ n1 * d3 := by omega
      have := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ d2); omega
  have hRatEqEq : ∀ (n1 n2 n3 : Int) (d1 d2 d3 : Nat), 0 < d2 →
      n1 * d2 = n2 * d1 → n2 * d3 = n3 * d2 → n1 * d3 = n3 * d1 := by
    intro n1 n2 n3 d1 d2 d3 h2p heq1 heq2
    have hm1 : (n1 * d2) * (d3 : Int) = (n2 * d1) * (d3 : Int) := congrArg (· * (d3 : Int)) heq1
    have hm2 : (n2 * d3) * (d1 : Int) = (n3 * d2) * (d1 : Int) := congrArg (· * (d1 : Int)) heq2
    have hEq1 : (n1 * d2) * (d3 : Int) = (n1 * d3) * (d2 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d2 : Int), ← Int.mul_assoc]
    have hEq2 : (n2 * d1) * (d3 : Int) = (n2 * d3) * (d1 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d1 : Int), ← Int.mul_assoc]
    have hEq3 : (n3 * d2) * (d1 : Int) = (n3 * d1) * (d2 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d2 : Int), ← Int.mul_assoc]
    rw [hEq1, hEq2] at hm1; rw [hEq3] at hm2
    have hEq := hm1.trans hm2
    exact Int.eq_of_mul_eq_mul_right (by omega : (d2 : Int) ≠ 0) hEq
  rcases h1 with h1u | ⟨h1e, h1v⟩ <;> rcases h2 with h2u | ⟨h2e, h2v⟩
  · exact Or.inl (hRatT _ _ _ _ _ _ haU hbU hcU h1u h2u)
  · exact Or.inl (hRatEqR _ _ _ _ _ _ haU hbU hcU h1u h2e)
  · exact Or.inl (hRatEqL _ _ _ _ _ _ haU hbU hcU h1e h2u)
  · exact Or.inr ⟨hRatEqEq _ _ _ _ _ _ hbU h1e h2e, hRatT _ _ _ _ _ _ haV hbV hcV h1v h2v⟩

private theorem vkSsi_vertLexLt_not_of_ge {a b c : VkSsiVert2Model}
    (haU : 0 < a.uDen) (hbU : 0 < b.uDen) (hcU : 0 < c.uDen)
    (haV : 0 < a.vDen) (hbV : 0 < b.vDen) (hcV : 0 < c.vDen)
    (hab : ¬ vkSsiVertLexLt a b) (hcb : vkSsiVertLexLt c b) : ¬ vkSsiVertLexLt a c :=
  fun hac => hab (vkSsi_vertLexLt_trans haU hcU hbU haV hcV hbV hac hcb)

private theorem vkSsi_nextIter_step (hes : List Dcel2DHeModel) (k start : Nat) :
    dcel2dNextIter hes (k + 1) start = (hes.getD (dcel2dNextIter hes k start) default).next := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => unfold dcel2dNextIter; exact ih _

private theorem vkSsi_nextIter_congr {hes1 hes2 : List Dcel2DHeModel}
    (hlen : hes2.length = hes1.length)
    (hNx : ∀ (e : Nat) (h1 : e < hes1.length) (h2 : e < hes2.length),
      (hes2[e]'h2).next = (hes1[e]'h1).next) :
    ∀ k s, (∀ j, j < k → dcel2dNextIter hes1 j s < hes1.length) →
      dcel2dNextIter hes2 k s = dcel2dNextIter hes1 k s := by
  intro k; induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro s hB
    rw [vkSsi_nextIter_step, vkSsi_nextIter_step, ih s (fun j hj => hB j (by omega))]
    have hlt := hB k (by omega)
    rw [dcc_getD_eq hes2 (by omega), dcc_getD_eq hes1 hlt]; exact hNx _ hlt (by omega)

private theorem vkSsi_hasConic_iff (hes : List Dcel2DHeModel) (k start : Nat) :
    dcel2dCycleHasConic hes k start ↔
      ∃ s, s < k ∧ ((hes.getD (dcel2dNextIter hes s start) default).flags &&& dcel2dHeConicFlag) ≠
        0#32 := by
  induction k generalizing start with
  | zero => simp [dcel2dCycleHasConic]
  | succ k ih =>
    unfold dcel2dCycleHasConic
    constructor
    · rintro (h | h)
      · exact ⟨0, by omega, h⟩
      · obtain ⟨s, hs, hfl⟩ := (ih _).mp h
        exact ⟨s + 1, by omega, hfl⟩
    · rintro ⟨s, hs, hfl⟩
      cases s with
      | zero => exact Or.inl hfl
      | succ s' => exact Or.inr ((ih _).mpr ⟨s', by omega, hfl⟩)

private theorem vkSsi_hasConic_congr {hes1 hes2 : List Dcel2DHeModel}
    (hlen : hes2.length = hes1.length)
    (hNx : ∀ (e : Nat) (h1 : e < hes1.length) (h2 : e < hes2.length),
      (hes2[e]'h2).next = (hes1[e]'h1).next ∧
      ((hes2[e]'h2).flags &&& dcel2dHeConicFlag) = ((hes1[e]'h1).flags &&& dcel2dHeConicFlag))
    {k start : Nat} (hB : ∀ s, s < k → dcel2dNextIter hes1 s start < hes1.length) :
    dcel2dCycleHasConic hes2 k start ↔ dcel2dCycleHasConic hes1 k start := by
  rw [vkSsi_hasConic_iff, vkSsi_hasConic_iff]
  constructor <;> rintro ⟨s, hs, hfl⟩
  · have hEq := vkSsi_nextIter_congr hlen (fun e h1 h2 => (hNx e h1 h2).1) s start
      (fun j hj => hB j (by omega))
    rw [hEq] at hfl
    have hlt := hB s hs
    rw [dcc_getD_eq hes2 (by omega), (hNx _ hlt (by omega)).2, ← dcc_getD_eq hes1 hlt] at hfl
    exact ⟨s, hs, hfl⟩
  · have hEq := vkSsi_nextIter_congr hlen (fun e h1 h2 => (hNx e h1 h2).1) s start
      (fun j hj => hB j (by omega))
    have hlt := hB s hs
    refine ⟨s, hs, ?_⟩
    rw [hEq, dcc_getD_eq hes2 (by omega), (hNx _ hlt (by omega)).2, ← dcc_getD_eq hes1 hlt]
    exact hfl

private theorem vkSsi_cycleIsCcwAux_congr {hes1 hes2 : List Dcel2DHeModel}
    {arcs : List VkSsiArcModel} {vMin nHe : Nat}
    (hlen1 : hes1.length = nHe) (hlen2 : hes2.length = nHe)
    (hSame : ∀ (e : Nat) (h1 : e < hes1.length) (h2 : e < hes2.length),
      (hes2[e]'h2).vFrom = (hes1[e]'h1).vFrom ∧ (hes2[e]'h2).twin = (hes1[e]'h1).twin ∧
      (hes2[e]'h2).next = (hes1[e]'h1).next ∧ (hes2[e]'h2).prev = (hes1[e]'h1).prev) :
    ∀ steps cur acc,
      vkSsiCycleIsCcwAux hes2 arcs vMin nHe steps cur acc =
        vkSsiCycleIsCcwAux hes1 arcs vMin nHe steps cur acc := by
  intro steps; induction steps with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro cur acc
    unfold vkSsiCycleIsCcwAux
    by_cases hc : cur ≥ nHe
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      have hc1 : cur < hes1.length := by omega
      have hc2 : cur < hes2.length := by omega
      have hsC := hSame cur hc1 hc2
      rw [dcc_getD_eq hes2 hc2, dcc_getD_eq hes1 hc1, hsC.1, hsC.2.2.1, hsC.2.2.2]
      by_cases hv : (hes1[cur]'hc1).vFrom = vMin
      · simp only [hv, ↓reduceIte]
        by_cases hp : (hes1[cur]'hc1).prev ≥ nHe
        · simp only [hp, ↓reduceIte]
        · simp only [hp, ↓reduceIte]
          have hp1 : (hes1[cur]'hc1).prev < hes1.length := by omega
          have hp2 : (hes1[cur]'hc1).prev < hes2.length := by omega
          rw [dcc_getD_eq hes2 hp2, dcc_getD_eq hes1 hp1, (hSame _ hp1 hp2).2.1]
          by_cases ht : (hes1[(hes1[cur]'hc1).prev]'hp1).twin ≥ nHe
          · simp only [ht, ↓reduceIte]
          · simp only [ht, ↓reduceIte]; exact ih _ _
      · simp only [hv, ↓reduceIte]; exact ih _ _

private theorem vkSsi_cycleLenSum_append (cs : List Dcel2DCycleModel) (c : Dcel2DCycleModel) :
    dcel2dCycleLenSum (cs ++ [c]) = dcel2dCycleLenSum cs + c.cycleLen := by
  have hgen : ∀ (xs : List Dcel2DCycleModel) (init : Nat),
      xs.foldl (fun acc x => acc + x.cycleLen) init = init + dcel2dCycleLenSum xs := by
    intro xs; induction xs with
    | nil => intro init; simp [dcel2dCycleLenSum]
    | cons a t ih =>
      intro init; unfold dcel2dCycleLenSum; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih, ih]; omega
  unfold dcel2dCycleLenSum; rw [List.foldl_append]; simp

private theorem vkSsi_countOrient_append (cs : List Dcel2DCycleModel) (c : Dcel2DCycleModel)
    (ori : Nat) :
    dcel2dCountOrient (cs ++ [c]) ori =
      dcel2dCountOrient cs ori + if c.orient = ori then 1 else 0 := by
  unfold dcel2dCountOrient; rw [List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : c.orient = ori
  · simp [h]
  · simp [h]

private theorem dcc_bv32_hi_false (n k : Nat) (hn : n < 16) :
    (BitVec.ofNat 32 n).getLsbD (k + 4) = false := by
  simp only [BitVec.getLsbD_ofNat, Bool.and_eq_false_iff]
  right; exact Nat.testBit_lt_two_pow (by
    have h4 : 16 ≤ 2 ^ (k + 4) := by
      calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega)

private theorem vkSsi_or4_bit_props (fl : BitVec 32) :
    ((fl ||| 4#32) &&& 1#32) = (fl &&& 1#32) ∧
    ((fl ||| 4#32) &&& 2#32) = (fl &&& 2#32) ∧
    ((fl ||| 4#32) &&& 4#32) = 4#32 ∧
    ((fl ||| 4#32) &&& 8#32) = (fl &&& 8#32) ∧
    ((fl ||| 4#32) &&& 11#32) = (fl &&& 11#32) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> {
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    match i with
    | 0 | 1 | 2 | 3 => simp
    | k + 4 =>
      have h1 : (1#32 : BitVec 32).getLsbD (k + 4) = false := dcc_bv32_hi_false 1 k (by decide)
      have h2 : (2#32 : BitVec 32).getLsbD (k + 4) = false := dcc_bv32_hi_false 2 k (by decide)
      have h4 : (4#32 : BitVec 32).getLsbD (k + 4) = false := dcc_bv32_hi_false 4 k (by decide)
      have h8 : (8#32 : BitVec 32).getLsbD (k + 4) = false := dcc_bv32_hi_false 8 k (by decide)
      have h11 : (11#32 : BitVec 32).getLsbD (k + 4) = false := dcc_bv32_hi_false 11 k (by decide)
      simp [h1, h2, h4, h8, h11] }

private def VkSsiExtPack (outPtr euPtr hesPtr cycPtr starsPtr facPtr
    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
    (heCap cycCap faceCap vCap hCap : Nat) (eu : Dcel2DEulerModel)
    (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel)
    (heCyc compMap : List Nat) (mR : Mem 64) : Mem 64 → Prop :=
  VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
  VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
  VkSsiDcelEulerAt euPtr eu ⋆ VkSsiDcelHeArrayAt hesPtr hes heCap ⋆
  VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆
  VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ Eq mR

private theorem vkSsi_ext_pack_to_slots {outPtr euPtr hesPtr cycPtr starsPtr facPtr
    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {heCap cycCap faceCap vCap hCap : Nat} {eu : Dcel2DEulerModel}
    {hes : List Dcel2DHeModel} {cycles : List Dcel2DCycleModel}
    {heCyc compMap : List Nat} {mR ml : Mem 64}
    (hI : VkSsiExtPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
      ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu hes cycles heCyc compMap mR ml) :
    (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
     VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
     VkSsiWordSlots euPtr 8 ⋆ VkSsiU32Slots hesPtr (8 * heCap) ⋆
     VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots hcPtr hCap ⋆
     VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ Eq mR) ml := by
  have h1 := vkSsiDcelEulerAt_to_slots (fperm% [VkSsiExtPack] hI)
  have h2 := vkSsiDcelHeArray_to_slots (fperm% h1)
  have h3 := vkSsiDcelCycArray_to_slots (fperm% h2)
  exact fperm% (vkSsiU64CapArray_to_slots (base := hcPtr) (fperm% h3))

private theorem dcc_filter_set_inc {α : Type} (p : α → Bool) (ls : List α) {i : Nat} (v : α)
    (hi : i < ls.length) (hOld : p (ls[i]'hi) = false) (hNew : p v = true) :
    ((ls.set i v).filter p).length = (ls.filter p).length + 1 := by
  induction ls generalizing i with
  | nil => cases hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.filter_cons, List.getElem_cons_zero] at hOld ⊢
      rw [hOld, hNew]; simp
    | succ i' =>
      simp only [List.set_cons_succ, List.filter_cons, List.getElem_cons_succ] at hOld ⊢
      have h := ih (i := i') (by simp at hi; omega) hOld
      cases p a <;> simp [h]

private theorem dcc_filter_lt_of_false {α : Type} (p : α → Bool) (ls : List α) {i : Nat}
    (hi : i < ls.length) (hF : p (ls[i]'hi) = false) :
    (ls.filter p).length < ls.length := by
  induction ls generalizing i with
  | nil => cases hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hF
      simp only [List.filter_cons, hF, List.length_cons, Bool.false_eq_true, ↓reduceIte]
      have := List.length_filter_le p t; omega
    | succ i' =>
      simp only [List.getElem_cons_succ] at hF
      have h := ih (i := i') (by simp only [List.length_cons] at hi; omega) hF
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem dcc_filter_congr {α : Type} (p q : α → Bool) (ls : List α)
    (h : ∀ x ∈ ls, p x = q x) : ls.filter p = ls.filter q := by
  induction ls with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..)]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem vkSsi_wp_ext_write_cyc8 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (cycPtr scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
    {ncBv fidBv stBv clBv ccwBv hcFlagBv sumBv vmBv : BitVec 64}
    {cycCap vCap hCap : Nat} {cycles : List Dcel2DCycleModel} {compMap : List Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hncEq : ncBv.toNat = cycles.length) (hncLt : cycles.length < cycCap)
    (hvmLt : vmBv.toNat < compMap.length)
    (hFid32 : fidBv.toNat < 2 ^ 32) (hSt32 : stBv.toNat < 2 ^ 32)
    (hCl32 : clBv.toNat < 2 ^ 32) (hCcw32 : ccwBv.toNat < 2 ^ 32)
    (hSum32 : sumBv.toNat < 2 ^ 32) (hCm32 : compMap.getD vmBv.toNat 0 < 2 ^ 32)
    (hm : (VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆
      VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ F) m)
    (hk : ∀ m',
      (VkSsiDcelCycArrayAt cycPtr (cycles ++ [⟨fidBv.toNat, stBv.toNat, clBv.toNat, ccwBv.toNat,
        fidBv.toNat, if hcFlagBv = 1#64 then dcel2dCycHasConicFlag else 0#32,
        sumBv.toNat, compMap.getD vmBv.toNat 0⟩]) cycCap ⋆
       VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
       VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var ncBv, Arg.imm 32, ()) } fun p0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var cycPtr, Arg.var p0.fst, ()) } fun b0 =>
       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var fidBv, ()) } fun t0 =>
       Expr.store (Arg.var t0.fst) (Arg.var b0.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var ncBv, Arg.imm 32, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var cycPtr, Arg.var p1.fst, ()) } fun b1 =>
         Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                     args := (Arg.var stBv, ()) } fun t1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var b1.fst, Arg.imm 4, ()) } fun o1 =>
         Expr.store (Arg.var t1.fst) (Arg.var o1.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var ncBv, Arg.imm 32, ()) } fun p2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var cycPtr, Arg.var p2.fst, ()) } fun b2 =>
           Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                       args := (Arg.var clBv, ()) } fun t2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var b2.fst, Arg.imm 8, ()) } fun o2 =>
           Expr.store (Arg.var t2.fst) (Arg.var o2.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var ncBv, Arg.imm 32, ()) } fun p3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var cycPtr, Arg.var p3.fst, ()) } fun b3 =>
             Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                         args := (Arg.var ccwBv, ()) } fun t3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var b3.fst, Arg.imm 12, ()) } fun o3 =>
             Expr.store (Arg.var t3.fst) (Arg.var o3.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var ncBv, Arg.imm 32, ()) } fun p4 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var cycPtr, Arg.var p4.fst, ()) } fun b4 =>
               Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                           args := (Arg.var fidBv, ()) } fun t4 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var b4.fst, Arg.imm 16, ()) } fun o4 =>
               Expr.store (Arg.var t4.fst) (Arg.var o4.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var ncBv, Arg.imm 32, ()) } fun p5 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var cycPtr, Arg.var p5.fst, ()) } fun b5 =>
                 Expr.group (sig := [[i32]])
                   (fun _ => Blocks.cons (fun cfl =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var b5.fst, Arg.imm 20, ()) } fun o5 =>
                     Expr.store (Arg.var cfl.fst) (Arg.var o5.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var ncBv, Arg.imm 32, ()) } fun p6 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var cycPtr, Arg.var p6.fst, ()) } fun b6 =>
                       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                                   args := (Arg.var sumBv, ()) } fun t6 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var b6.fst, Arg.imm 24, ()) } fun o6 =>
                       Expr.store (Arg.var t6.fst) (Arg.var o6.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.var ncBv, Arg.imm 32, ()) } fun p7 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var cycPtr, Arg.var p7.fst, ()) } fun b7 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var scrPtr, Arg.imm 32, ()) } fun sc =>
                         Expr.load i64 (Arg.var sc.fst) fun cm =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.var vmBv, Arg.imm 8, ()) } fun vo =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var cm, Arg.var vo.fst, ()) } fun ca =>
                         Expr.load i64 (Arg.var ca.fst) fun cv =>
                         Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                                     args := (Arg.var cv, ()) } fun t7 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var b7.fst, Arg.imm 28, ()) } fun o7 =>
                         Expr.store (Arg.var t7.fst) (Arg.var o7.fst) k))) Blocks.nil)
                   (fun Jf =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                 args := (Arg.var hcFlagBv, Arg.imm 1, ()) } fun bh =>
                     Expr.jnz (Arg.var bh.fst)
                       (Expr.jump Jf.1 (Arg.imm 1, ()))
                       (Expr.jump Jf.1 (Arg.imm 0, ()))))))))) m := by
  have hm0 : (VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆
      (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
       VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ F)) m := fperm% hm
  obtain ⟨c0, hmA⟩ := vkSsiDcelCycArray_append_slot hncLt hm0
  obtain ⟨_, _, _, _, ⟨hlenA, hcap, hInA, _⟩, _⟩ := sep_iff.mp hmA
  have hIdx : cycles.length < (cycles ++ [c0]).length := by simp
  have hOld := hInA _ (List.getElem_mem hIdx)
  have hGet0 : (cycles ++ [c0])[cycles.length]'hIdx = c0 := by simp
  rw [hGet0] at hOld
  have hTr : ∀ (bv : BitVec 64), bv.toNat < 2 ^ 32 →
      BitVec.setWidth 32 bv = BitVec.ofNat 32 bv.toNat := fun bv h => by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt h]
  let cid := compMap.getD vmBv.toNat 0
  let cfl := if hcFlagBv = 1#64 then dcel2dCycHasConicFlag else 0#32
  let c1 : Dcel2DCycleModel := ⟨fidBv.toNat, c0.repHe, c0.cycleLen, c0.orient,
    c0.enclosedFace, c0.flags, c0.heOffset, c0.compId⟩
  let c2 : Dcel2DCycleModel := ⟨fidBv.toNat, stBv.toNat, c0.cycleLen, c0.orient,
    c0.enclosedFace, c0.flags, c0.heOffset, c0.compId⟩
  let c3 : Dcel2DCycleModel := ⟨fidBv.toNat, stBv.toNat, clBv.toNat, c0.orient,
    c0.enclosedFace, c0.flags, c0.heOffset, c0.compId⟩
  let c4 : Dcel2DCycleModel := ⟨fidBv.toNat, stBv.toNat, clBv.toNat, ccwBv.toNat,
    c0.enclosedFace, c0.flags, c0.heOffset, c0.compId⟩
  let c5 : Dcel2DCycleModel := ⟨fidBv.toNat, stBv.toNat, clBv.toNat, ccwBv.toNat,
    fidBv.toNat, c0.flags, c0.heOffset, c0.compId⟩
  let c6 : Dcel2DCycleModel := ⟨fidBv.toNat, stBv.toNat, clBv.toNat, ccwBv.toNat,
    fidBv.toNat, cfl, c0.heOffset, c0.compId⟩
  let c7 : Dcel2DCycleModel := ⟨fidBv.toNat, stBv.toNat, clBv.toNat, ccwBv.toNat,
    fidBv.toNat, cfl, sumBv.toNat, c0.compId⟩
  let c8 : Dcel2DCycleModel := ⟨fidBv.toNat, stBv.toNat, clBv.toNat, ccwBv.toNat,
    fidBv.toNat, cfl, sumBv.toNat, cid⟩
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_cyc_fld0 cycPtr c1 (by omega) ⟨hFid32, hOld.2⟩
    (by simp only [Arg.val, vkSsiDcelCycU32s, c1, hncEq, hGet0, hTr fidBv hFid32]; rfl) hmA
  intro m1 hm1
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_cyc_fld cycPtr (fld := 1) c2 rfl (by decide) (by simp [hncEq])
    ⟨hFid32, hSt32, hOld.2.2⟩
    (by rw [List.getElem_set_self]
        simp only [Arg.val, vkSsiDcelCycU32s, c2, c1, hTr stBv hSt32]; rfl) hm1
  intro m2 hm2; rw [List.set_set] at hm2
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_cyc_fld cycPtr (fld := 2) c3 rfl (by decide) (by simp [hncEq])
    ⟨hFid32, hSt32, hCl32, hOld.2.2.2⟩
    (by rw [List.getElem_set_self]
        simp only [Arg.val, vkSsiDcelCycU32s, c3, c2, hTr clBv hCl32]; rfl) hm2
  intro m3 hm3; rw [List.set_set] at hm3
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_cyc_fld cycPtr (fld := 3) c4 rfl (by decide) (by simp [hncEq])
    ⟨hFid32, hSt32, hCl32, hCcw32, hOld.2.2.2.2⟩
    (by rw [List.getElem_set_self]
        simp only [Arg.val, vkSsiDcelCycU32s, c4, c3, hTr ccwBv hCcw32]; rfl) hm3
  intro m4 hm4; rw [List.set_set] at hm4
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_cyc_fld cycPtr (fld := 4) c5 rfl (by decide) (by simp [hncEq])
    ⟨hFid32, hSt32, hCl32, hCcw32, hFid32, hOld.2.2.2.2.2⟩
    (by rw [List.getElem_set_self]
        simp only [Arg.val, vkSsiDcelCycU32s, c5, c4, hTr fidBv hFid32]; rfl) hm4
  intro m5 hm5; rw [List.set_set] at hm5
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap
  apply wp_join_group (ts := [i32]) (P := fun (fl32, ()) ml => ml = m5 ∧ fl32 = cfl)
  · rintro _ ⟨fl32, ⟨⟩⟩ m5 ⟨rfl, rfl⟩; apply vkSsi_wp_blk
    apply vkSsi_wp_store_cyc_fld cycPtr (fld := 5) c6 rfl (by decide) (by simp [hncEq])
      ⟨hFid32, hSt32, hCl32, hCcw32, hFid32, hOld.2.2.2.2.2.1, hOld.2.2.2.2.2.2⟩
      (by rw [List.getElem_set_self]; rfl) hm5
    intro m6 hm6; rw [List.set_set] at hm6
    apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
    apply vkSsi_wp_store_cyc_fld cycPtr (fld := 6) c7 rfl (by decide) (by simp [hncEq])
      ⟨hFid32, hSt32, hCl32, hCcw32, hFid32, hSum32, hOld.2.2.2.2.2.2⟩
      (by rw [List.getElem_set_self]
          simp only [Arg.val, vkSsiDcelCycU32s, c7, c6, hTr sumBv hSum32]; rfl) hm6
    intro m7 hm7; rw [List.set_set] at hm7
    apply vkSsi_wp_addr_rec32_0 (by omega) hcap
    apply vkSsi_wp_add64
    apply vkSsi_wp_load64 (vkSsi_dcel_scrHdr_loads (fperm% hm7)).2.2.2.2.2.2.1
    apply vkSsi_wp_load_u64cap_idx cmPtr hvmLt (fperm% hm7)
    apply vkSsi_wp_trunc64
    apply vkSsi_wp_store_cyc_fld cycPtr (fld := 7) c8 rfl (by decide) (by simp [hncEq])
      ⟨hFid32, hSt32, hCl32, hCcw32, hFid32, hSum32, hCm32⟩
      (by rw [List.getElem_set_self]
          simp only [Arg.val, vkSsiDcelCycU32s, c8, c7, cid,
            vkSsi_dcel_trunc_ofNat64_small hCm32]; rfl) hm7
    intro m8 hm8; rw [List.set_set, hncEq] at hm8
    have hAppEq : (cycles ++ [c0]).set cycles.length c8 = cycles ++ [c8] := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      by_cases h : i = cycles.length
      · subst h; rw [List.getElem_set_self]; simp
      · rw [List.getElem_set_ne (Ne.symm h), List.getElem_append_left (by simp at hi1; omega),
          List.getElem_append_left (by simp at hi1; omega)]
    rw [hAppEq] at hm8; exact hk m8 (fperm% hm8)
  · intro Jf hJf; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h1
      have heq : hcFlagBv = 1#64 := by have h := dcc_eq_t h1; dsimp only [Arg.val] at h; exact h
      apply vkSsi_wp_jump
      exact hJf _ m5 ⟨rfl, by dsimp [Arg.val, cfl]; simp [heq, dcel2dCycHasConicFlag]⟩
    · intro h0
      have hne : hcFlagBv ≠ 1#64 := by have h := dcc_eq_f h0; dsimp only [Arg.val] at h; exact h
      apply vkSsi_wp_jump; exact hJf _ m5 ⟨rfl, by dsimp [Arg.val, cfl]; simp [hne]⟩

private theorem vkSsi_wired_next_prev_inv {hes : List Dcel2DHeModel} {nv nf : Nat}
    (hW : VkSsiStarWiredTwinsOk hes nv nf) :
    ∀ (e : Nat) (he : e < hes.length),
      let h := hes[e]'he
      ∃ (hnx : h.next < hes.length) (hpr : h.prev < hes.length),
        (hes[h.next]'hnx).prev = e ∧ (hes[h.prev]'hpr).next = e := by
  intro e he
  rcases hW with ⟨_, _, _, _, _, _, _, succ, succInv, hSB, hIB, hIS, hSI, hFor⟩
  have hBij := vkSsi_star_wiring_next_prev_bijection (nHe := hes.length)
    (fun x => (hes.getD x default).twin) succ succInv
    (fun x hx => by
      obtain ⟨htw, _, _, _, hinv, _⟩ := (hFor x hx).2.2.2.2.2
      rw [dcc_getD_eq hes hx, dcc_getD_eq hes htw]; exact hinv)
    hSB
    (fun x hx => by
      obtain ⟨htw, _⟩ := (hFor x hx).2.2.2.2.2
      rw [dcc_getD_eq hes hx]; exact htw)
    hIS hSI
  obtain ⟨htw, hnx, hpr, _, _, _, _, _, _, hPrEq, hNxEq, _⟩ := (hFor e he).2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, hNxPrEq, _, _⟩ := (hFor _ hnx).2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hPrNxEq, _⟩ := (hFor _ hpr).2.2.2.2.2
  refine ⟨hnx, hpr, ?_, ?_⟩
  · rw [hNxPrEq, hNxEq]
    have h1 := hBij.2 e he; dsimp only at h1
    rw [dcc_getD_eq hes he] at h1; exact h1
  · rw [hPrNxEq, ← dcc_getD_eq hes hpr, hPrEq]
    have h2 := hBij.1 e he; dsimp only at h2; exact h2

private theorem vkSsi_ext_cycle_step_ok {hes : List Dcel2DHeModel}
    {cycles : List Dcel2DCycleModel} {heCyc : List Nat}
    {nv nCcw nComp st clen isCcw fid compId : Nat} {hasConic : BitVec 64}
    (hWired : VkSsiStarWiredTwinsOk hes nv (nCcw + 1))
    (hNoSeam : ∀ (e : Nat) (he : e < hes.length),
      ((hes[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32)
    (hCcwLt : nCcw + 1 < dcel2dMaxCount) (_hhcL : heCyc.length = hes.length)
    (hstLt : st < hes.length) (hclLo : 2 ≤ clen) (hclLe : clen ≤ hes.length) (hisCcw : isCcw ≤ 1)
    (hFid : (isCcw = 1 → fid = nCcw + 1) ∧ (isCcw = 0 → fid = 0))
    (hConicIff : hasConic = 1#64 ↔ dcel2dCycleHasConic hes clen st)
    (hCl2Conic : clen = 2 → hasConic = 1#64) (hCompLt : compId < nComp)
    (hClose : dcel2dNextIter hes clen st = st)
    (hNoEarlyClose : ∀ s, 0 < s → s < clen → dcel2dNextIter hes s st ≠ st)
    (hBefSt : ∀ e, e < st → heCyc.getD e hes.length < cycles.length)
    (hOrbitIff : ∀ e, e < hes.length →
      (heCyc.getD e hes.length = cycles.length ↔ ∃ s, s < clen ∧ dcel2dNextIter hes s st = e))
    (hOrbit : ∀ s, s < clen →
      let cur := dcel2dNextIter hes s st
      ∃ hc : cur < hes.length,
        heCyc.getD cur hes.length = cycles.length ∧
        (hes[cur]'hc).faceId = 0 ∧
        ((hes[cur]'hc).flags &&& dcel2dHeOuterFlag) = 0#32)
    (hPrevCyc : ∀ (c : Nat) (hc : c < cycles.length),
      let cyc := cycles[c]'hc
      cyc.orient ≤ 1 ∧ cyc.compId < nComp ∧
      cyc.heOffset = dcel2dCycleLenSum (cycles.take c) ∧
      (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∧
      (cyc.orient = 1 → 1 ≤ cyc.faceId ∧ cyc.faceId ≤ nCcw ∧ cyc.enclosedFace = cyc.faceId) ∧
      (cyc.orient = 0 → cyc.faceId = 0 ∧ cyc.enclosedFace = 0) ∧
      Dcel2DOneCycleOk hes cyc ∧
      (∀ s, s < cyc.cycleLen → heCyc.getD (dcel2dNextIter hes s cyc.repHe) hes.length = c))
    (hPrevRep : ∀ (c : Nat) (hc : c < cycles.length), (cycles[c]'hc).repHe < st)
    (hAsc : ∀ (c : Nat) (hc : c + 1 < cycles.length),
      (cycles[c]'(Nat.lt_of_succ_lt hc)).repHe < (cycles[c + 1]'hc).repHe)
    (hCcwAsc : ∀ (c1 c2 : Nat) (h1 : c1 < cycles.length) (h2 : c2 < cycles.length),
      c1 < c2 → (cycles[c1]'h1).orient = 1 → (cycles[c2]'h2).orient = 1 →
      (cycles[c1]'h1).faceId < (cycles[c2]'h2).faceId)
    {hes' : List Dcel2DHeModel} (hLen' : hes'.length = hes.length)
    (hPaint : ∀ (e : Nat) (he : e < hes.length) (he' : e < hes'.length),
      if isCcw = 1 ∧ heCyc.getD e hes.length = cycles.length then
        hes'[e]'he' = { hes[e]'he with
          faceId := fid, flags := (hes[e]'he).flags ||| dcel2dHeOuterFlag }
      else hes'[e]'he' = hes[e]'he) :
    let nCcw' := if isCcw = 1 then nCcw + 1 else nCcw
    let newCyc : Dcel2DCycleModel := ⟨fid, st, clen, isCcw, fid,
      if hasConic = 1#64 then dcel2dCycHasConicFlag else 0#32, dcel2dCycleLenSum cycles, compId⟩
    let cycles' := cycles ++ [newCyc]
    VkSsiStarWiredTwinsOk hes' nv (nCcw' + 1) ∧
    (∀ (e : Nat) (he : e < hes'.length),
      ((hes'[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32) ∧
    (∀ (c : Nat) (hc : c < cycles'.length),
      let cyc := cycles'[c]'hc
      cyc.orient ≤ 1 ∧ cyc.compId < nComp ∧
      cyc.heOffset = dcel2dCycleLenSum (cycles'.take c) ∧
      (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∧
      (cyc.orient = 1 → 1 ≤ cyc.faceId ∧ cyc.faceId ≤ nCcw' ∧ cyc.enclosedFace = cyc.faceId) ∧
      (cyc.orient = 0 → cyc.faceId = 0 ∧ cyc.enclosedFace = 0) ∧
      Dcel2DOneCycleOk hes' cyc ∧
      (∀ s, s < cyc.cycleLen → heCyc.getD (dcel2dNextIter hes' s cyc.repHe) hes'.length = c)) ∧
    (∀ (c : Nat) (hc : c + 1 < cycles'.length),
      (cycles'[c]'(Nat.lt_of_succ_lt hc)).repHe < (cycles'[c + 1]'hc).repHe) ∧
    (∀ (c1 c2 : Nat) (h1 : c1 < cycles'.length) (h2 : c2 < cycles'.length),
      c1 < c2 → (cycles'[c1]'h1).orient = 1 → (cycles'[c2]'h2).orient = 1 →
      (cycles'[c1]'h1).faceId < (cycles'[c2]'h2).faceId) := by
  dsimp only
  have hInv := vkSsi_wired_next_prev_inv hWired
  have hSameBase : ∀ (e : Nat) (he : e < hes.length) (he' : e < hes'.length),
      (hes'[e]'he').vFrom = (hes[e]'he).vFrom ∧ (hes'[e]'he').vTo = (hes[e]'he).vTo ∧
      (hes'[e]'he').twin = (hes[e]'he).twin ∧ (hes'[e]'he').next = (hes[e]'he).next ∧
      (hes'[e]'he').prev = (hes[e]'he).prev ∧ (hes'[e]'he').curveId = (hes[e]'he).curveId ∧
      ((hes'[e]'he').flags &&& 1#32) = ((hes[e]'he).flags &&& 1#32) ∧
      ((hes'[e]'he').flags &&& 2#32) = ((hes[e]'he).flags &&& 2#32) ∧
      ((hes'[e]'he').flags &&& 8#32) = ((hes[e]'he).flags &&& 8#32) ∧
      ((hes'[e]'he').flags &&& 11#32) = ((hes[e]'he).flags &&& 11#32) := by
    intro e he he'
    have hp := hPaint e he he'
    by_cases h : isCcw = 1 ∧ heCyc.getD e hes.length = cycles.length
    · simp only [h] at hp; rw [hp]
      have hb := vkSsi_or4_bit_props (hes[e]'he).flags
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
    · simp only [h, ↓reduceIte] at hp; rw [hp]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOrbNx : ∀ (e : Nat) (he : e < hes.length),
      heCyc.getD e hes.length = cycles.length →
      heCyc.getD (hes[e]'he).next hes.length = cycles.length := by
    intro e he hEq
    obtain ⟨s, hs, rfl⟩ := (hOrbitIff e he).mp hEq
    have hnxEq : (hes[dcel2dNextIter hes s st]'he).next = dcel2dNextIter hes (s + 1) st := by
      rw [vkSsi_nextIter_step, dcc_getD_eq hes he]
    rw [hnxEq]
    by_cases h1 : s + 1 < clen
    · exact (hOrbit (s + 1) h1).2.1
    · have hsEq : s + 1 = clen := by omega
      rw [hsEq, hClose]; exact (hOrbit 0 (by omega)).2.1
  have hOrbPr : ∀ (e : Nat) (he : e < hes.length),
      heCyc.getD e hes.length = cycles.length →
      heCyc.getD (hes[e]'he).prev hes.length = cycles.length := by
    intro e he hEq
    obtain ⟨s, hs, rfl⟩ := (hOrbitIff e he).mp hEq
    obtain ⟨_, hpr, _, hprN⟩ := hInv (dcel2dNextIter hes s st) he
    have hPrevStep : (hes[dcel2dNextIter hes s st]'he).prev =
        dcel2dNextIter hes (if s = 0 then clen - 1 else s - 1) st := by
      let pIdx := if s = 0 then clen - 1 else s - 1
      have hpLt : pIdx < clen := by dsimp [pIdx]; split <;> omega
      obtain ⟨hpHe, _⟩ := hOrbit pIdx hpLt
      have hNxP : (hes[dcel2dNextIter hes pIdx st]'hpHe).next = dcel2dNextIter hes s st := by
        rw [← dcc_getD_eq hes hpHe, ← vkSsi_nextIter_step]
        dsimp [pIdx]; split
        · rename_i h0; subst h0; rw [show clen - 1 + 1 = clen by omega, hClose]; rfl
        · rw [show s - 1 + 1 = s by omega]
      obtain ⟨hnxP, _, hNxPr, _⟩ := hInv (dcel2dNextIter hes pIdx st) hpHe
      have hEq1 : (hes[(hes[dcel2dNextIter hes pIdx st]'hpHe).next]'hnxP).prev =
          (hes[dcel2dNextIter hes s st]'he).prev := by simp only [hNxP]
      rw [hNxPr] at hEq1; exact hEq1.symm
    rw [hPrevStep]; exact (hOrbit _ (by split <;> omega)).2.1
  have hOrbNxIff : ∀ (e : Nat) (he : e < hes.length),
      heCyc.getD (hes[e]'he).next hes.length = cycles.length ↔
      heCyc.getD e hes.length = cycles.length := by
    intro e he; constructor
    · intro hNx
      obtain ⟨hnx, _, hnxP, _⟩ := hInv e he
      have := hOrbPr (hes[e]'he).next hnx hNx; rwa [hnxP] at this
    · exact hOrbNx e he
  have hOrbPrIff : ∀ (e : Nat) (he : e < hes.length),
      heCyc.getD (hes[e]'he).prev hes.length = cycles.length ↔
      heCyc.getD e hes.length = cycles.length := by
    intro e he; constructor
    · intro hPr
      obtain ⟨_, hpr, _, hprN⟩ := hInv e he
      have := hOrbNx (hes[e]'he).prev hpr hPr; rwa [hprN] at this
    · exact hOrbPr e he
  have hWired' : VkSsiStarWiredTwinsOk hes' nv ((if isCcw = 1 then nCcw + 1 else nCcw) + 1) := by
    obtain ⟨h0, hM, hEv, hv0, hvM, hf0, hfM, succ, succInv, hSB, hIB, hIS, hSI, hFor⟩ := hWired
    refine ⟨by omega, by omega, by omega, hv0, hvM, by split <;> omega, by split <;> omega,
      succ, succInv, fun e he => by rw [hLen']; exact hSB e (by omega),
      fun e he => by rw [hLen']; exact hIB e (by omega),
      fun e he => hIS e (by omega), fun e he => hSI e (by omega), fun e he' => ?_⟩
    have he : e < hes.length := by omega
    have hfe := hFor e he
    have hsb := hSameBase e he he'
    obtain ⟨htw, hnx, hpr, htwNe, htwInv, htwVf, htwVt, htwC, htwFl, hPrEq, hNxEq,
      hnxNe, hprNe, hnxVf, hnxF, hprF⟩ := hfe.2.2.2.2.2
    have htw' : (hes'[e]'he').twin < hes'.length := by rw [hsb.2.2.1, hLen']; exact htw
    have hnx' : (hes'[e]'he').next < hes'.length := by rw [hsb.2.2.2.1, hLen']; exact hnx
    have hpr' : (hes'[e]'he').prev < hes'.length := by rw [hsb.2.2.2.2.1, hLen']; exact hpr
    have hFIdB : (hes'[e]'he').faceId < (if isCcw = 1 then nCcw + 1 else nCcw) + 1 := by
      have hp := hPaint e he he'
      by_cases h : isCcw = 1 ∧ heCyc.getD e hes.length = cycles.length
      · simp only [h] at hp; rw [hp, hFid.1 h.1]; simp [h.1]
      · simp only [h, ↓reduceIte] at hp; rw [hp]; have := hfe.2.2.2.1; split <;> omega
    have hFIdSame : ∀ (x : Nat) (hx : x < hes.length) (hx' : x < hes'.length),
        (heCyc.getD x hes.length = cycles.length ↔ heCyc.getD e hes.length = cycles.length) →
        (hes[x]'hx).faceId = (hes[e]'he).faceId →
        (hes'[x]'hx').faceId = (hes'[e]'he').faceId := by
      intro x hx hx' hiff hfeq
      have hpx := hPaint x hx hx'; have hpe := hPaint e he he'
      by_cases h : isCcw = 1 ∧ heCyc.getD e hes.length = cycles.length
      · have hxC : isCcw = 1 ∧ heCyc.getD x hes.length = cycles.length := ⟨h.1, hiff.mpr h.2⟩
        simp only [h, hxC] at hpx hpe; rw [hpx, hpe]
      · have hxN : ¬ (isCcw = 1 ∧ heCyc.getD x hes.length = cycles.length) :=
          fun hc => h ⟨hc.1, hiff.mp hc.2⟩
        simp only [h, hxN, ↓reduceIte] at hpx hpe; rw [hpx, hpe]; exact hfeq
    refine ⟨by rw [hsb.1]; exact hfe.1, by rw [hsb.2.1]; exact hfe.2.1,
      by rw [hsb.1, hsb.2.1]; exact hfe.2.2.1, hFIdB,
      by rw [show dcel2dHeActiveFlag = 1#32 from rfl, hsb.2.2.2.2.2.2.1]; exact hfe.2.2.2.2.1,
      htw', hnx', hpr', by rw [hsb.2.2.1]; exact htwNe,
      by simp only [hsb.2.2.1]; rw [(hSameBase _ htw (by omega)).2.2.1]; exact htwInv,
      by simp only [hsb.2.2.1, hsb.2.1]; rw [(hSameBase _ htw (by omega)).1]; exact htwVf,
      by simp only [hsb.2.2.1, hsb.1]; rw [(hSameBase _ htw (by omega)).2.1]; exact htwVt,
      by simp only [hsb.2.2.1, hsb.2.2.2.2.2.1]
         rw [(hSameBase _ htw (by omega)).2.2.2.2.2.1]; exact htwC,
      by simp only [hsb.2.2.1]; rw [(hSameBase _ htw (by omega)).2.2.2.2.2.2.2.2.2,
          hsb.2.2.2.2.2.2.2.2.2]; exact htwFl,
      by rw [hsb.2.2.2.2.1, hPrEq, dcc_getD_eq hes' (by rw [hLen']; exact hSB e he),
          dcc_getD_eq hes (hSB e he),
          (hSameBase _ (hSB e he) (by rw [hLen']; exact hSB e he)).2.2.1],
      by rw [hsb.2.2.2.1, hsb.2.2.1]; exact hNxEq,
      by rw [hsb.2.2.2.1]; exact hnxNe, by rw [hsb.2.2.2.2.1]; exact hprNe,
      by simp only [hsb.2.2.2.1, hsb.2.1]; rw [(hSameBase _ hnx (by omega)).1]; exact hnxVf,
      by simp only [hsb.2.2.2.1]; exact hFIdSame _ hnx (by omega) (hOrbNxIff e he) hnxF,
      by simp only [hsb.2.2.2.2.1]; exact hFIdSame _ hpr (by omega) (hOrbPrIff e he) hprF⟩
  have hNoSeam' : ∀ (e : Nat) (he : e < hes'.length),
      ((hes'[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32 := by
    intro e he'; have he : e < hes.length := by omega
    rw [show dcel2dHeMergedSeamFlag = 8#32 from rfl, (hSameBase e he he').2.2.2.2.2.2.2.2.1]
    exact hNoSeam e he
  have hNxCongr := vkSsi_nextIter_congr hLen' (fun e h1 h2 => (hSameBase e h1 h2).2.2.2.1)
  have hConicCongr := fun {k s} hB =>
    vkSsi_hasConic_congr hLen' (fun e h1 h2 => ⟨(hSameBase e h1 h2).2.2.2.1,
      (hSameBase e h1 h2).2.2.2.2.2.2.2.1⟩) (k := k) (start := s) hB
  let newC : Dcel2DCycleModel := ⟨fid, st, clen, isCcw, fid,
    if hasConic = 1#64 then dcel2dCycHasConicFlag else 0#32, dcel2dCycleLenSum cycles, compId⟩
  refine ⟨hWired', hNoSeam', fun c hc => ?_, fun c hc => ?_, fun c1 c2 h1 h2 hlt ho1 ho2 => ?_⟩
  · by_cases hLast : c = cycles.length
    · subst hLast
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have hTake : (cycles ++ [newC]).take cycles.length = cycles := by
        rw [List.take_left]
      have hUnb0 : ((if hasConic = 1#64 then dcel2dCycHasConicFlag else 0#32) &&&
          dcel2dCycUnboundedFlag) = 0#32 := by split <;> decide
      have hOne : Dcel2DOneCycleOk hes' newC := by
        dsimp only [newC]
        have hOrbB : ∀ s, s < clen → dcel2dNextIter hes s st < hes.length :=
          fun s hs => (hOrbit s hs).1
        refine ⟨by rw [hLen']; exact hstLt, hclLo, by rw [hLen']; exact hclLe, hisCcw,
          fun s hs => ?_, ?_, ?_, ?_⟩
        · dsimp only [newC] at hs
          have hEqIt := hNxCongr s st (fun j hj => hOrbB j (by omega))
          obtain ⟨hcur, hcurC, hcurF0, hcurO0⟩ := hOrbit s hs
          have hcur' : dcel2dNextIter hes s st < hes'.length := by omega
          have hGtSt : 0 < s → st < dcel2dNextIter hes s st := fun hsPos => by
            have hNotLt : ¬ dcel2dNextIter hes s st < st := fun hlt => by
              have := hBefSt _ hlt; omega
            have hNeSt := hNoEarlyClose s hsPos hs
            omega
          dsimp only; rw [hEqIt, dcc_getD_eq hes' hcur']
          have hp := hPaint _ hcur hcur'
          refine ⟨hcur', ?_, hGtSt, ?_, ?_⟩
          · by_cases hi1 : isCcw = 1
            · simp only [hi1, hcurC, and_self, ↓reduceIte] at hp; rw [hp]
            · have hi0 : isCcw = 0 := by omega
              simp only [hi1, false_and, ↓reduceIte] at hp; rw [hp, hcurF0, hFid.2 hi0]
          · by_cases hi1 : isCcw = 1
            · simp only [hi1, hcurC, and_self, ↓reduceIte] at hp; rw [hp]
              have hb := vkSsi_or4_bit_props (hes[dcel2dNextIter hes s st]'hcur).flags
              simp only [hi1, iff_true, dcel2dHeOuterFlag]; rw [hb.2.2.1]; decide
            · simp only [hi1, false_and, ↓reduceIte] at hp; rw [hp, hcurO0]; simp [hi1]
          · rw [(hSameBase _ hcur hcur').2.2.2.1]
            obtain ⟨hnx, _⟩ := hInv _ hcur; omega
        · rw [hNxCongr clen st hOrbB]; exact hClose
        · intro h2; rw [hConicCongr hOrbB]; exact hConicIff.mp (hCl2Conic h2)
        · rw [hConicCongr hOrbB, ← hConicIff]
          by_cases hc1 : hasConic = 1#64 <;> simp [hc1, dcel2dCycHasConicFlag]
      refine ⟨hisCcw, hCompLt, by rw [hTake], hUnb0,
        fun hi1 => by rw [hFid.1 hi1]; simp [hi1],
        fun hi0 => by rw [hFid.2 hi0]; exact ⟨rfl, rfl⟩, hOne, fun s hs => ?_⟩
      rw [hNxCongr s st (fun j hj => (hOrbit j (by omega)).1), hLen']
      exact (hOrbit s hs).2.1
    · have hcOld : c < cycles.length := by simp at hc; omega
      have hGet : (cycles ++ [newC])[c]'hc = cycles[c]'hcOld := List.getElem_append_left hcOld
      have hTake : (cycles ++ [newC]).take c = cycles.take c :=
        List.take_append_of_le_length (by omega)
      have hp := hPrevCyc c hcOld
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      rw [hGet, hTake]
      have hOneOld := hp.2.2.2.2.2.2.1
      have hOldB : ∀ s, s < (cycles[c]'hcOld).cycleLen →
          dcel2dNextIter hes s (cycles[c]'hcOld).repHe < hes.length :=
        fun s hs => (hOneOld.2.2.2.2.1 s hs).1
      have hOne' : Dcel2DOneCycleOk hes' (cycles[c]'hcOld) := by
        refine ⟨by rw [hLen']; exact hOneOld.1, hOneOld.2.1, by rw [hLen']; exact hOneOld.2.2.1,
          hOneOld.2.2.2.1, fun s hs => ?_, ?_, ?_, ?_⟩
        · have hEqIt := hNxCongr s (cycles[c]'hcOld).repHe (fun j hj => hOldB j (by omega))
          have hS := hOneOld.2.2.2.2.1 s hs
          have hhcC := hp.2.2.2.2.2.2.2 s hs
          have hcur' : dcel2dNextIter hes s (cycles[c]'hcOld).repHe < hes'.length := by omega
          have hNotNew : ¬ (isCcw = 1 ∧
              heCyc.getD (dcel2dNextIter hes s (cycles[c]'hcOld).repHe) hes.length =
                cycles.length) := fun hc => by omega
          have hEqHe := hPaint _ hS.1 hcur'
          simp only [hNotNew, ↓reduceIte] at hEqHe
          dsimp only; rw [hEqIt, dcc_getD_eq hes' hcur', hEqHe, ← dcc_getD_eq hes hS.1]
          exact ⟨hcur', hS.2.1, hS.2.2.1, hS.2.2.2.1, by rw [hLen']; exact hS.2.2.2.2⟩
        · rw [hNxCongr _ _ hOldB]; exact hOneOld.2.2.2.2.2.1
        · intro h2; rw [hConicCongr hOldB]; exact hOneOld.2.2.2.2.2.2.1 h2
        · rw [hConicCongr hOldB]; exact hOneOld.2.2.2.2.2.2.2
      refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun hi1 => by
          have h := hp.2.2.2.2.1 hi1; exact ⟨h.1, by split <;> omega, h.2.2⟩,
        hp.2.2.2.2.2.1, hOne', fun s hs => ?_⟩
      rw [hNxCongr s _ (fun j hj => hOldB j (by omega)), hLen']; exact hp.2.2.2.2.2.2.2 s hs
  · by_cases hLast : c + 1 = cycles.length
    · have hcOld : c < cycles.length := by omega
      rw [List.getElem_append_left hcOld, List.getElem_append_right (by omega)]
      simp only [show c + 1 - cycles.length = 0 by omega, List.getElem_cons_zero]
      exact hPrevRep c hcOld
    · have hc1 : c + 1 < cycles.length := by simp at hc; omega
      rw [List.getElem_append_left (by omega), List.getElem_append_left hc1]
      exact hAsc c hc1
  · by_cases h2Last : c2 = cycles.length
    · subst h2Last
      have hc1 : c1 < cycles.length := by omega
      have hG1 : (cycles ++ [newC])[c1]'h1 = cycles[c1]'hc1 := List.getElem_append_left hc1
      have hG2 : (cycles ++ [newC])[cycles.length]'h2 = newC := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      change ((cycles ++ [newC])[c1]'h1).faceId < ((cycles ++ [newC])[cycles.length]'h2).faceId
      rw [hG1, hG2]
      have h1F := (hPrevCyc c1 hc1).2.2.2.2.1 (by rwa [← hG1])
      have ho2' : isCcw = 1 := by simpa [hG2, newC] using ho2
      dsimp only [newC]; rw [hFid.1 ho2']; omega
    · have hc2 : c2 < cycles.length := by simp at h2; omega
      have hc1 : c1 < cycles.length := by omega
      have hG1 : (cycles ++ [newC])[c1]'h1 = cycles[c1]'hc1 := List.getElem_append_left hc1
      have hG2 : (cycles ++ [newC])[c2]'h2 = cycles[c2]'hc2 := List.getElem_append_left hc2
      change ((cycles ++ [newC])[c1]'h1).faceId < ((cycles ++ [newC])[c2]'h2).faceId
      rw [hG1, hG2]
      exact hCcwAsc c1 c2 hc1 hc2 hlt (by rwa [← hG1]) (by rwa [← hG2])

private theorem vkSsi_ext_stage3_finish {hes : List Dcel2DHeModel} {cycles : List Dcel2DCycleModel}
    {heCyc : List Nat} {nv nCcw nComp : Nat}
    (hnvLo : 2 ≤ nv) (hnvHi : nv ≤ vkSsiMaxVerts)
    (hHeLo : 4 ≤ hes.length) (hHeHi : hes.length ≤ 2 * vkSsiMaxArcs) (hHeEv : hes.length % 2 = 0)
    (hhcL : heCyc.length = hes.length) (hCycPos : 0 < cycles.length)
    (hCycHi : cycles.length ≤ dcel2dMaxCount) (hCcwHi : nCcw < dcel2dMaxCount)
    (hCmpLo : 0 < nComp) (hCmpHi : nComp ≤ nv)
    (hWired : VkSsiStarWiredTwinsOk hes nv (nCcw + 1))
    (hNoSeam : ∀ (e : Nat) (he : e < hes.length),
      ((hes[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32)
    (hSum : dcel2dCycleLenSum cycles = hes.length) (hCnt1 : dcel2dCountOrient cycles 1 = nCcw)
    (_hAllAssigned : ∀ e, e < hes.length → heCyc.getD e hes.length < cycles.length)
    (hCycOfHe : ∀ (e : Nat) (he : e < hes.length),
      ∃ hc : heCyc.getD e hes.length < cycles.length,
        let cyc := cycles[heCyc.getD e hes.length]'hc
        (hes[e]'he).faceId = cyc.faceId ∧
        ∃ s < cyc.cycleLen, dcel2dNextIter hes s cyc.repHe = e)
    (hPerCyc : ∀ (c : Nat) (hc : c < cycles.length),
      let cyc := cycles[c]'hc
      cyc.orient ≤ 1 ∧ cyc.compId < nComp ∧
      cyc.heOffset = dcel2dCycleLenSum (cycles.take c) ∧
      (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∧
      (cyc.orient = 1 → 1 ≤ cyc.faceId ∧ cyc.faceId ≤ nCcw ∧ cyc.enclosedFace = cyc.faceId) ∧
      (cyc.orient = 0 → cyc.faceId = 0 ∧ cyc.enclosedFace = 0) ∧
      Dcel2DOneCycleOk hes cyc ∧
      (∀ s, s < cyc.cycleLen → heCyc.getD (dcel2dNextIter hes s cyc.repHe) hes.length = c))
    (hAsc : ∀ (c : Nat) (hc : c + 1 < cycles.length),
      (cycles[c]'(Nat.lt_of_succ_lt hc)).repHe < (cycles[c + 1]'hc).repHe)
    (hCcwAsc : ∀ (c1 c2 : Nat) (h1 : c1 < cycles.length) (h2 : c2 < cycles.length),
      c1 < c2 → (cycles[c1]'h1).orient = 1 → (cycles[c2]'h2).orient = 1 →
      (cycles[c1]'h1).faceId < (cycles[c2]'h2).faceId) :
    VkSsiStage3CyclesOk hes cycles heCyc nv nCcw nComp := by
  have hGdEq : ∀ e, e < hes.length → heCyc.getD e cycles.length = heCyc.getD e hes.length := by
    intro e he; rw [dcc_nat_getD_eq heCyc (by omega), dcc_nat_getD_eq heCyc (by omega)]
  refine ⟨hnvLo, hnvHi, hHeLo, hHeHi, hHeEv, hhcL, hCycPos, hCycHi, hCcwHi, hCmpLo, hCmpHi,
    hWired, hNoSeam, hSum, hCnt1, fun e he => ?_, fun c hc => ?_, hAsc, hCcwAsc⟩
  · rw [hGdEq e he]; exact hCycOfHe e he
  · have hp := hPerCyc c hc
    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      fun s hs => ?_⟩
    have hlt := (hp.2.2.2.2.2.2.1.2.2.2.2.1 s hs).1
    rw [hGdEq _ hlt]; exact hp.2.2.2.2.2.2.2 s hs

private theorem vkSsi_or4_and3 (f : BitVec 32) :
    ((f ||| dcel2dHeOuterFlag) &&& 3#32) = (f &&& 3#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  match i with
  | 0 | 1 | 2 | 3 => simp [dcel2dHeOuterFlag]
  | k + 4 =>
    have h3 : (3#32 : BitVec 32).getLsbD (k + 4) = false := dcc_bv32_hi_false 3 k (by decide)
    simp [h3]

private def VkSsiExtOuterInv (hes0 : List Dcel2DHeModel) (verts : List VkSsiVert2Model)
    (arcs : List VkSsiArcModel) (compMap : List Nat) (nComp : Nat) (st nc nccw sum : Nat)
    (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel) (heCyc : List Nat) : Prop :=
  sum ≤ hes0.length ∧ nccw ≤ nc ∧ 2 * nc ≤ sum ∧
  hes.length = hes0.length ∧ cycles.length = nc ∧ heCyc.length = hes0.length ∧
  (heCyc.filter fun c => decide (c < cycles.length)).length = sum ∧
  dcel2dCycleLenSum cycles = sum ∧ dcel2dCountOrient cycles 1 = nccw ∧
  (∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hes.length),
    (hes[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hes[e]'h2).vTo = (hes0[e]'h1).vTo ∧
    (hes[e]'h2).twin = (hes0[e]'h1).twin ∧ (hes[e]'h2).next = (hes0[e]'h1).next ∧
    (hes[e]'h2).prev = (hes0[e]'h1).prev ∧ (hes[e]'h2).curveId = (hes0[e]'h1).curveId ∧
    ((hes[e]'h2).flags &&& 3#32) = ((hes0[e]'h1).flags &&& 3#32)) ∧
  VkSsiStarWiredTwinsOk hes verts.length (nccw + 1) ∧
  (∀ (e : Nat) (he : e < hes.length), ((hes[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32) ∧
  (∀ e, e < hes.length →
    heCyc.getD e hes.length = hes.length ∨ heCyc.getD e hes.length < cycles.length) ∧
  (∀ e, e < st → heCyc.getD e hes.length < cycles.length) ∧
  (∀ (e : Nat) (he : e < hes.length), heCyc.getD e hes.length = hes.length →
    (hes[e]'he).faceId = 0 ∧ ((hes[e]'he).flags &&& dcel2dHeOuterFlag) = 0#32) ∧
  (∀ (e : Nat) (he : e < hes.length), (hc : heCyc.getD e hes.length < cycles.length) →
    let cyc := cycles[heCyc.getD e hes.length]'hc
    (hes[e]'he).faceId = cyc.faceId ∧ ∃ s < cyc.cycleLen, dcel2dNextIter hes s cyc.repHe = e) ∧
  (∀ (c : Nat) (hc : c < cycles.length),
    let cyc := cycles[c]'hc
    cyc.repHe < st ∧ cyc.orient ≤ 1 ∧ cyc.compId < nComp ∧
    cyc.heOffset = dcel2dCycleLenSum (cycles.take c) ∧
    (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∧
    (cyc.orient = 1 → 1 ≤ cyc.faceId ∧ cyc.faceId ≤ nccw ∧ cyc.enclosedFace = cyc.faceId) ∧
    (cyc.orient = 0 → cyc.faceId = 0 ∧ cyc.enclosedFace = 0) ∧
    Dcel2DOneCycleOk hes cyc ∧
    (∀ s, s < cyc.cycleLen → heCyc.getD (dcel2dNextIter hes s cyc.repHe) hes.length = c) ∧
    ∃ vMin, vMin < verts.length ∧
      (∃ s < cyc.cycleLen, (hes.getD (dcel2dNextIter hes s cyc.repHe) default).vFrom = vMin) ∧
      cyc.compId = compMap.getD vMin 0 ∧
      cyc.orient = vkSsiCycleIsCcwRef hes arcs cyc.repHe cyc.cycleLen vMin hes.length ∧
      ∀ s, s < cyc.cycleLen →
        let vc := (hes.getD (dcel2dNextIter hes s cyc.repHe) default).vFrom
        vc < verts.length ∧
        (vc ≠ vMin → ¬ vkSsiVertLexLt (verts.getD vc default) (verts.getD vMin default))) ∧
  (∀ (c : Nat) (hc : c + 1 < cycles.length),
    (cycles[c]'(Nat.lt_of_succ_lt hc)).repHe < (cycles[c + 1]'hc).repHe) ∧
  (∀ (c1 c2 : Nat) (h1 : c1 < cycles.length) (h2 : c2 < cycles.length),
    c1 < c2 → (cycles[c1]'h1).orient = 1 → (cycles[c2]'h2).orient = 1 →
    (cycles[c1]'h1).faceId < (cycles[c2]'h2).faceId)

private theorem vkSsi_ext_outer_step_inv {hes0 hesS hesNext : List Dcel2DHeModel}
    {verts : List VkSsiVert2Model} {arcs : List VkSsiArcModel}
    {cycS : List Dcel2DCycleModel} {hcS hcW compMap : List Nat}
    {nComp st nc nccw sum clen ccwVal fid compId vMin : Nat} {hasConic : BitVec 64}
    (hInv : VkSsiExtOuterInv hes0 verts arcs compMap nComp st nc nccw sum hesS cycS hcS)
    (hnaHi : arcs.length ≤ vkSsiMaxArcs) (hhes0L : hes0.length = 2 * arcs.length)
    (hstLt : st < hes0.length) (hhcWL : hcW.length = hes0.length)
    (hFiltW : (hcW.filter fun c => decide (c < cycS.length + 1)).length = sum + clen)
    (hclLo : 2 ≤ clen) (hclLe : clen ≤ hesS.length) (hCcwB : ccwVal ≤ 1)
    (hCcwEq : ccwVal = vkSsiCycleIsCcwRef hesS arcs st clen vMin hesS.length)
    (hvmLt : vMin < verts.length)
    (hVmMem : ∃ s < clen, (hesS.getD (dcel2dNextIter hesS s st) default).vFrom = vMin)
    (hCompEq : compId = compMap.getD vMin 0)
    (hVmMin : ∀ s, s < clen →
      let vc := (hesS.getD (dcel2dNextIter hesS s st) default).vFrom
      vc < verts.length ∧
      (vc ≠ vMin → ¬ vkSsiVertLexLt (verts.getD vc default) (verts.getD vMin default)))
    (hFid1 : ccwVal = 1 → fid = nccw + 1) (hFid0 : ccwVal = 0 → fid = 0)
    (hConicW : hasConic = 1#64 ↔ dcel2dCycleHasConic hesS clen st)
    (hCl2C : clen = 2 → hasConic = 1#64) (hCmVm : compId < nComp)
    (hClose : dcel2dNextIter hesS clen st = st)
    (hOrbIffW : ∀ e, e < hesS.length →
      (hcW.getD e hesS.length = cycS.length ↔ ∃ s, s < clen ∧ dcel2dNextIter hesS s st = e))
    (hHcWPres : ∀ e, e < hesS.length → hcW.getD e hesS.length ≠ cycS.length →
      hcW.getD e hesS.length = hcS.getD e hesS.length)
    (hOrbW : ∀ s, s < clen →
      ∃ hc : dcel2dNextIter hesS s st < hesS.length,
        hcW.getD (dcel2dNextIter hesS s st) hesS.length = cycS.length ∧
        hcS.getD (dcel2dNextIter hesS s st) hesS.length = hesS.length ∧
        (hesS[dcel2dNextIter hesS s st]'hc).faceId = 0 ∧
        ((hesS[dcel2dNextIter hesS s st]'hc).flags &&& dcel2dHeOuterFlag) = 0#32 ∧
        (0 < s → dcel2dNextIter hesS s st ≠ st))
    (hhesNL : hesNext.length = hesS.length)
    (hPaintN : ∀ (e : Nat) (he : e < hesS.length) (he' : e < hesNext.length),
      if ccwVal = 1 ∧ hcW.getD e hesS.length = cycS.length then
        hesNext[e]'he' = { hesS[e]'he with
          faceId := fid, flags := (hesS[e]'he).flags ||| dcel2dHeOuterFlag }
      else hesNext[e]'he' = hesS[e]'he) :
    let nccw' := if ccwVal = 1 then nccw + 1 else nccw
    let newCyc : Dcel2DCycleModel := ⟨fid, st, clen, ccwVal, fid,
      if hasConic = 1#64 then dcel2dCycHasConicFlag else 0#32, sum, compId⟩
    VkSsiExtOuterInv hes0 verts arcs compMap nComp (st + 1) (nc + 1) nccw' (sum + clen)
      hesNext (cycS ++ [newCyc]) hcW := by
  dsimp only
  rcases hInv with ⟨hsumLe, hnccwLe, h2nc, hhesSL, hcycSL, hhcSL, hFiltS, hsumEq, hcnt1Eq,
    hPresS, hWiredS, hNoSeamS, hHcSAll, hBefS, hUnassS, hAssS, hCycSInv, hAscS, hCcwAscS⟩
  have hSumNextLe : sum + clen ≤ hes0.length := by
    have := List.length_filter_le (fun c => decide (c < cycS.length + 1)) hcW; omega
  have hBefW : ∀ e, e < st → hcW.getD e hesS.length < cycS.length := by
    intro e he
    have hOld := hBefS e he
    have hNe : hcW.getD e hesS.length ≠ cycS.length := fun hc => by
      obtain ⟨s, hs, hEq⟩ := (hOrbIffW e (by omega)).mp hc
      have hWas := (hOrbW s hs).2.2.1; rw [hEq] at hWas; omega
    rw [hHcWPres e (by omega) hNe]; exact hOld
  have hStepOk := vkSsi_ext_cycle_step_ok hWiredS hNoSeamS
    (by unfold dcel2dMaxCount vkSsiMaxArcs at *; omega) (by omega) (by omega) hclLo hclLe hCcwB
    ⟨hFid1, hFid0⟩ hConicW hCl2C hCmVm hClose (fun s hs1 hs2 => (hOrbW s hs2).2.2.2.2.2 hs1)
    hBefW hOrbIffW (fun s hs => let ⟨hc, h1, _, h2, h3, _⟩ := hOrbW s hs; ⟨hc, h1, h2, h3⟩)
    (fun c hc => let h := hCycSInv c hc; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, fun s hs => by
        have hOld := h.2.2.2.2.2.2.2.2.1 s hs
        have hOrbB := (h.2.2.2.2.2.2.2.1.2.2.2.2.1 s hs).1
        have hNe : hcW.getD (dcel2dNextIter hesS s (cycS[c]'hc).repHe) hesS.length ≠
            cycS.length := fun hcEq => by
          obtain ⟨t, ht, hEq⟩ := (hOrbIffW _ hOrbB).mp hcEq
          have hWas := (hOrbW t ht).2.2.1; rw [hEq] at hWas; omega
        rw [hHcWPres _ hOrbB hNe]; exact hOld⟩)
    (fun c hc => (hCycSInv c hc).1) hAscS hCcwAscS hhesNL hPaintN
  have hPresN : ∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hesNext.length),
      (hesNext[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hesNext[e]'h2).vTo = (hes0[e]'h1).vTo ∧
      (hesNext[e]'h2).twin = (hes0[e]'h1).twin ∧ (hesNext[e]'h2).next = (hes0[e]'h1).next ∧
      (hesNext[e]'h2).prev = (hes0[e]'h1).prev ∧
      (hesNext[e]'h2).curveId = (hes0[e]'h1).curveId ∧
      ((hesNext[e]'h2).flags &&& 3#32) = ((hes0[e]'h1).flags &&& 3#32) := by
    intro e h1 h2; have hp := hPaintN e (by omega) h2; have h0 := hPresS e h1 (by omega)
    by_cases h : ccwVal = 1 ∧ hcW.getD e hesS.length = cycS.length
    · simp only [h] at hp; rw [hp]
      exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
        by rw [vkSsi_or4_and3]; exact h0.2.2.2.2.2.2⟩
    · simp only [h] at hp; rw [hp]; exact h0
  let newCyc : Dcel2DCycleModel := ⟨fid, st, clen, ccwVal, fid,
    if hasConic = 1#64 then dcel2dCycHasConicFlag else 0#32, sum, compId⟩
  let cycNext := cycS ++ [newCyc]
  have hCycNextL : cycNext.length = cycS.length + 1 := by simp [cycNext]
  have hNxEq : ∀ (x : Nat) (h1 : x < hesS.length) (h2 : x < hesNext.length),
      (hesNext[x]'h2).next = (hesS[x]'h1).next := fun x h1 h2 => by
    have := hPresN x (by omega) h2; have := hPresS x (by omega) h1; omega
  refine ⟨hSumNextLe, by split <;> omega, by omega, by omega, by rw [hCycNextL, hcycSL], hhcWL,
    by simpa [cycNext] using hFiltW, by rw [vkSsi_cycleLenSum_append, hsumEq],
    by rw [vkSsi_countOrient_append, hcnt1Eq]; dsimp only [newCyc]; split <;> rfl,
    hPresN, hStepOk.1, hStepOk.2.1,
    fun e he => ?_, fun e he => ?_, fun e he hUn => ?_, fun e he hcLt => ?_, fun c hc => ?_,
    by simpa [cycNext, newCyc, hsumEq] using hStepOk.2.2.2.1,
    by simpa [cycNext, newCyc, hsumEq] using hStepOk.2.2.2.2⟩
  · by_cases h : hcW.getD e hesNext.length = cycS.length
    · right; rw [hCycNextL]; omega
    · rw [hhesNL] at h ⊢; rw [hHcWPres e (by omega) h]
      rcases hHcSAll e (by omega) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by rw [hCycNextL]; omega)
  · by_cases h : e = st
    · subst h; rw [hhesNL]
      have h0 := (hOrbW 0 (by omega)).2.1; simp only [dcel2dNextIter] at h0
      rw [h0, hCycNextL]; omega
    · rw [hhesNL, hCycNextL]; have := hBefW e (by omega); omega
  · have hNe : hcW.getD e hesS.length ≠ cycS.length := by rw [← hhesNL]; omega
    have hUnS : hcS.getD e hesS.length = hesS.length := by
      rw [← hHcWPres e (by omega) hNe, ← hhesNL]; exact hUn
    have hp := hPaintN e (by omega) he; simp only [hNe, and_false, ↓reduceIte] at hp
    rw [hp]; exact hUnassS e (by omega) hUnS
  · by_cases hNew : hcW.getD e hesNext.length = cycS.length
    · have hGet : cycNext[hcW.getD e hesNext.length]'hcLt = newCyc := by
        simp only [hNew, cycNext, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      rw [hGet]
      obtain ⟨s, hs, hIt⟩ := (hOrbIffW e (by omega)).mp (by rwa [← hhesNL])
      have hItN := vkSsi_nextIter_congr hhesNL hNxEq s st (fun j hj => (hOrbW j (by omega)).1)
      have hp := hPaintN e (by omega) he
      refine ⟨?_, s, hs, by rw [hItN]; exact hIt⟩
      by_cases hi1 : ccwVal = 1
      · simp only [hi1, show hcW.getD e hesS.length = cycS.length by rwa [← hhesNL],
          and_self, ↓reduceIte] at hp; rw [hp]
      · have hi0 : ccwVal = 0 := by omega
        simp only [hi1, false_and, ↓reduceIte] at hp; rw [hp]
        have hF0 := (hOrbW s hs).2.2.2.1; simp only [hIt] at hF0
        dsimp only [newCyc]; rw [hF0, hFid0 hi0]
    · have hcOld : hcW.getD e hesS.length < cycS.length := by
        rw [← hhesNL]; rw [hCycNextL] at hcLt; omega
      have hNeS : hcW.getD e hesS.length ≠ cycS.length := by omega
      have hEqS := hHcWPres e (by omega) hNeS
      have hcSOld : hcS.getD e hesS.length < cycS.length := by rw [← hEqS]; exact hcOld
      have hGet : cycNext[hcW.getD e hesNext.length]'hcLt =
          cycS[hcS.getD e hesS.length]'hcSOld := by
        rw [List.getElem_append_left (by rw [hhesNL]; exact hcOld)]; simp only [hhesNL, hEqS]
      have hp := hPaintN e (by omega) he; simp only [hNeS, and_false, ↓reduceIte] at hp
      rw [hGet, hp]
      obtain ⟨hF, s, hs, hIt⟩ := hAssS e (by omega) hcSOld
      have hOne := (hCycSInv _ hcSOld).2.2.2.2.2.2.2.1
      have hItN := vkSsi_nextIter_congr hhesNL hNxEq s (cycS[hcS.getD e hesS.length]'hcSOld).repHe
        (fun j hj => (hOne.2.2.2.2.1 j (by omega)).1)
      exact ⟨hF, s, hs, by rw [hItN]; exact hIt⟩
  · have hS := hStepOk.2.2.1 c (by simpa [cycNext, newCyc, hsumEq] using hc)
    simp only [hsumEq] at hS
    refine ⟨?_, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.1, fun s hs => by
        simpa [cycNext, newCyc, hsumEq] using
          hS.2.2.2.2.2.2.2 s (by simpa [cycNext, newCyc, hsumEq] using hs), ?_⟩
    · by_cases hLast : c = cycS.length
      · subst hLast; simp
      · rw [List.getElem_append_left (by simp at hc; omega)]
        have := (hCycSInv c (by simp at hc; omega)).1; omega
    · by_cases hLast : c = cycS.length
      · subst hLast
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        refine ⟨vMin, hvmLt, ?_, hCompEq, ?_, fun s hs => ?_⟩
        · obtain ⟨s0, hs0, hEq0⟩ := hVmMem
          have hItN := vkSsi_nextIter_congr hhesNL hNxEq s0 st (fun j hj => (hOrbW j (by omega)).1)
          have hBnd := (hOrbW s0 hs0).1
          exact ⟨s0, hs0, by
            rw [hItN, dcc_getD_eq hesNext (by omega), (hPresN _ (by omega) (by omega)).1,
              ← (hPresS _ (by omega) hBnd).1, ← dcc_getD_eq hesS hBnd]; exact hEq0⟩
        · dsimp only [newCyc, vkSsiCycleIsCcwRef]; rw [hCcwEq, hhesNL]
          exact (vkSsi_cycleIsCcwAux_congr rfl hhesNL (fun x h1 h2 =>
            let hA := hPresN x (by omega) h2; let hB := hPresS x (by omega) h1
            ⟨by omega, by omega, by omega, by omega⟩) _ _ _).symm
        · have hItN := vkSsi_nextIter_congr hhesNL hNxEq s st (fun j hj => (hOrbW j (by omega)).1)
          have hBnd := (hOrbW s hs).1
          rw [hItN, dcc_getD_eq hesNext (by omega), (hPresN _ (by omega) (by omega)).1,
            ← (hPresS _ (by omega) hBnd).1, ← dcc_getD_eq hesS hBnd]; exact hVmMin s hs
      · have hcOld : c < cycS.length := by simp at hc; omega
        rw [List.getElem_append_left hcOld]
        obtain ⟨vm, hvmL, hMemOld, hCmOld, hCcwOld, hMinOld⟩ := (hCycSInv c hcOld).2.2.2.2.2.2.2.2.2
        have hOne := (hCycSInv c hcOld).2.2.2.2.2.2.2.1
        refine ⟨vm, hvmL, ?_, hCmOld, ?_, fun s hs => ?_⟩
        · obtain ⟨s0, hs0, hEq0⟩ := hMemOld
          have hItN := vkSsi_nextIter_congr hhesNL hNxEq s0 _
            (fun j hj => (hOne.2.2.2.2.1 j (by omega)).1)
          have hBnd := (hOne.2.2.2.2.1 s0 hs0).1
          exact ⟨s0, hs0, by
            rw [hItN, dcc_getD_eq hesNext (by omega), (hPresN _ (by omega) (by omega)).1,
              ← (hPresS _ (by omega) hBnd).1, ← dcc_getD_eq hesS hBnd]; exact hEq0⟩
        · rw [hCcwOld]; dsimp only [vkSsiCycleIsCcwRef]; rw [hhesNL]
          exact (vkSsi_cycleIsCcwAux_congr rfl hhesNL (fun x h1 h2 =>
            let hA := hPresN x (by omega) h2; let hB := hPresS x (by omega) h1
            ⟨by omega, by omega, by omega, by omega⟩) _ _ _).symm
        · have hItN := vkSsi_nextIter_congr hhesNL hNxEq s _
            (fun j hj => (hOne.2.2.2.2.1 j (by omega)).1)
          have hBnd := (hOne.2.2.2.2.1 s hs).1
          rw [hItN, dcc_getD_eq hesNext (by omega), (hPresN _ (by omega) (by omega)).1,
            ← (hPresS _ (by omega) hBnd).1, ← dcc_getD_eq hesS hBnd]; exact hMinOld s hs

private theorem vkSsi_ext_update_min_ok {hesS : List Dcel2DHeModel} {verts : List VkSsiVert2Model}
    {st cl cur vm vmNew : Nat}
    (hAllVerts : ∀ (v : Nat) (hv : v < verts.length), VkSsiVert2Valid (verts[v]'hv) v)
    (hCurLt : cur < hesS.length) (hCurIt : cur = dcel2dNextIter hesS cl st)
    (hVcLt : (hesS[cur]'hCurLt).vFrom < verts.length) (hvmLt : vm < verts.length)
    (hVmMin : ∀ s, s < cl →
      let vS := (hesS.getD (dcel2dNextIter hesS s st) default).vFrom
      vS < verts.length ∧
      (vS ≠ vm → ¬ vkSsiVertLexLt (verts.getD vS default) (verts.getD vm default)))
    (hCase : vmNew = vm ∧ ((hesS[cur]'hCurLt).vFrom ≠ vm →
        ¬ vkSsiVertLexLt (verts[(hesS[cur]'hCurLt).vFrom]'hVcLt) (verts[vm]'hvmLt)) ∨
      vmNew = (hesS[cur]'hCurLt).vFrom ∧
        vkSsiVertLexLt (verts[(hesS[cur]'hCurLt).vFrom]'hVcLt) (verts[vm]'hvmLt)) :
    ∀ s, s < cl + 1 →
      let vS := (hesS.getD (dcel2dNextIter hesS s st) default).vFrom
      vS < verts.length ∧
      (vS ≠ vmNew → ¬ vkSsiVertLexLt (verts.getD vS default) (verts.getD vmNew default)) := by
  let vc := (hesS[cur]'hCurLt).vFrom
  have hVcVal := hAllVerts vc hVcLt; have hVmVal := hAllVerts vm hvmLt
  have hGdVc := dcc_getD_eq verts hVcLt; have hGdVm := dcc_getD_eq verts hvmLt
  have hVcU : 0 < (verts[vc]'hVcLt).uDen := by have := hVcVal.2.1; omega
  have hVcV : 0 < (verts[vc]'hVcLt).vDen := by have := hVcVal.2.2.2.1; omega
  have hVmU : 0 < (verts[vm]'hvmLt).uDen := by have := hVmVal.2.1; omega
  have hVmV : 0 < (verts[vm]'hvmLt).vDen := by have := hVmVal.2.2.2.1; omega
  intro s hs
  by_cases hsl : s = cl
  · subst hsl; rw [← hCurIt, dcc_getD_eq hesS hCurLt]
    refine ⟨hVcLt, fun hne => ?_⟩
    rcases hCase with ⟨rfl, hNot⟩ | ⟨rfl, _⟩
    · rw [hGdVc, hGdVm]; exact hNot hne
    · exact absurd rfl hne
  · obtain ⟨hvSLt, hvSMin⟩ := hVmMin s (by omega)
    refine ⟨hvSLt, fun hne => ?_⟩
    rcases hCase with ⟨rfl, _⟩ | ⟨rfl, hLt⟩
    · exact hvSMin hne
    · by_cases hEqOld : (hesS.getD (dcel2dNextIter hesS s st) default).vFrom = vm
      · rw [hEqOld, hGdVc, hGdVm]; intro hBack
        exact vkSsi_vertLexLt_irrefl _
          (vkSsi_vertLexLt_trans hVmU hVcU hVmU hVmV hVcV hVmV hBack hLt)
      · have hSVal := hAllVerts _ hvSLt
        rw [dcc_getD_eq verts hvSLt, hGdVc]
        have hNotOld := hvSMin hEqOld; rw [dcc_getD_eq verts hvSLt, hGdVm] at hNotOld
        exact vkSsi_vertLexLt_not_of_ge (by have := hSVal.2.1; omega) hVmU hVcU
          (by have := hSVal.2.2.2.1; omega) hVmV hVcV hNotOld hLt

private theorem vkSsi_ext_walk_hc_step {hesS : List Dcel2DHeModel} {hcS hcW : List Nat}
    {st cl cur nc sum : Nat} (hhcWL : hcW.length = hesS.length)
    (hNcLt : nc < hesS.length) (hCurLt : cur < hesS.length)
    (hCurIt : cur = dcel2dNextIter hesS cl st)
    (hHcCurUnass : hcW.getD cur hesS.length = hesS.length)
    (hCurSUnass : hcS.getD cur hesS.length = hesS.length)
    (hCurF0 : (hesS[cur]'hCurLt).faceId = 0 ∧
      ((hesS[cur]'hCurLt).flags &&& dcel2dHeOuterFlag) = 0#32)
    (hDn0 : ∀ s, 0 < s → s ≤ cl → dcel2dNextIter hesS s st ≠ st)
    (hFiltW : (hcW.filter fun c => decide (c < nc + 1)).length = sum + cl)
    (hOrbIffW : ∀ e, e < hesS.length →
      (hcW.getD e hesS.length = nc ↔ ∃ s, s < cl ∧ dcel2dNextIter hesS s st = e))
    (hHcWPres : ∀ e, e < hesS.length → hcW.getD e hesS.length ≠ nc →
      hcW.getD e hesS.length = hcS.getD e hesS.length)
    (hOrbW : ∀ s, s < cl →
      ∃ hc : dcel2dNextIter hesS s st < hesS.length,
        hcW.getD (dcel2dNextIter hesS s st) hesS.length = nc ∧
        hcS.getD (dcel2dNextIter hesS s st) hesS.length = hesS.length ∧
        (hesS[dcel2dNextIter hesS s st]'hc).faceId = 0 ∧
        ((hesS[dcel2dNextIter hesS s st]'hc).flags &&& dcel2dHeOuterFlag) = 0#32 ∧
        (0 < s → dcel2dNextIter hesS s st ≠ st))
    (hOrbInj : ∀ s1 s2, s1 < cl → s2 < cl →
      dcel2dNextIter hesS s1 st = dcel2dNextIter hesS s2 st → s1 = s2) :
    let hcW' := hcW.set cur nc
    hcW'.length = hesS.length ∧
    (hcW'.filter fun c => decide (c < nc + 1)).length = sum + (cl + 1) ∧
    (∀ e, e < hesS.length →
      (hcW'.getD e hesS.length = nc ↔ ∃ s, s < cl + 1 ∧ dcel2dNextIter hesS s st = e)) ∧
    (∀ e, e < hesS.length → hcW'.getD e hesS.length ≠ nc →
      hcW'.getD e hesS.length = hcS.getD e hesS.length) ∧
    (∀ s, s < cl + 1 →
      ∃ hc : dcel2dNextIter hesS s st < hesS.length,
        hcW'.getD (dcel2dNextIter hesS s st) hesS.length = nc ∧
        hcS.getD (dcel2dNextIter hesS s st) hesS.length = hesS.length ∧
        (hesS[dcel2dNextIter hesS s st]'hc).faceId = 0 ∧
        ((hesS[dcel2dNextIter hesS s st]'hc).flags &&& dcel2dHeOuterFlag) = 0#32 ∧
        (0 < s → dcel2dNextIter hesS s st ≠ st)) ∧
    (∀ s1 s2, s1 < cl + 1 → s2 < cl + 1 →
      dcel2dNextIter hesS s1 st = dcel2dNextIter hesS s2 st → s1 = s2) := by
  dsimp only
  have hFilt' : ((hcW.set cur nc).filter fun c => decide (c < nc + 1)).length = sum + (cl + 1) := by
    have hF : decide (hcW[cur]'(by omega) < nc + 1) = false := by
      have h1 := hHcCurUnass; rw [dcc_nat_getD_eq hcW (by omega)] at h1
      simp only [h1, decide_eq_false_iff_not]; omega
    have hT : decide (nc < nc + 1) = true := by simp
    have := dcc_filter_set_inc (fun c => decide (c < nc + 1)) hcW nc (by omega) hF hT; omega
  refine ⟨by simp [hhcWL], hFilt', fun e he => ?_, fun e he hne => ?_, fun s hs => ?_,
    fun s1 s2 hs1 hs2 hEq => ?_⟩
  · by_cases hEq : e = cur
    · subst hEq; rw [dcc_nat_getD_eq _ (by simp [hhcWL]; exact he), List.getElem_set_self]
      exact ⟨fun _ => ⟨cl, by omega, hCurIt.symm⟩, fun _ => rfl⟩
    · rw [dcc_nat_getD_eq _ (by simp [hhcWL]; exact he), List.getElem_set_ne (Ne.symm hEq),
        ← dcc_nat_getD_eq hcW (by omega), hOrbIffW e he]
      constructor
      · rintro ⟨s, hs, h⟩; exact ⟨s, by omega, h⟩
      · rintro ⟨s, hs, h⟩
        by_cases hsl : s = cl
        · subst hsl; exact absurd (h.symm.trans hCurIt.symm) hEq
        · exact ⟨s, by omega, h⟩
  · by_cases hEq : e = cur
    · subst hEq; rw [dcc_nat_getD_eq _ (by simp [hhcWL]; exact he), List.getElem_set_self] at hne
      exact absurd rfl hne
    · rw [dcc_nat_getD_eq _ (by simp [hhcWL]; exact he), List.getElem_set_ne (Ne.symm hEq),
        ← dcc_nat_getD_eq hcW (by omega)] at hne ⊢
      exact hHcWPres e he hne
  · by_cases hsl : s = cl
    · subst hsl; refine ⟨by rw [← hCurIt]; exact hCurLt, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hCurIt, dcc_nat_getD_eq _ (by simp [hhcWL]; omega), List.getElem_set_self]
      · rw [← hCurIt]; exact hCurSUnass
      · simp only [← hCurIt]; exact hCurF0.1
      · simp only [← hCurIt]; exact hCurF0.2
      · intro hsPos; exact hDn0 s hsPos (Nat.le_refl _)
    · obtain ⟨hc, h1, h2, h3, h4, h5⟩ := hOrbW s (by omega)
      refine ⟨hc, ?_, h2, h3, h4, h5⟩
      have hNeC : dcel2dNextIter hesS s st ≠ cur := fun heq => by rw [heq] at h1; omega
      rw [dcc_nat_getD_eq _ (by simp [hhcWL]; omega), List.getElem_set_ne (Ne.symm hNeC),
        ← dcc_nat_getD_eq hcW (by omega)]; exact h1
  · by_cases h1 : s1 = cl <;> by_cases h2 : s2 = cl
    · omega
    · subst h1; have hc2 := (hOrbW s2 (by omega)).2.1; rw [← hEq, ← hCurIt] at hc2; omega
    · subst h2; have hc1 := (hOrbW s1 (by omega)).2.1; rw [hEq, ← hCurIt] at hc1; omega
    · exact hOrbInj s1 s2 (by omega) (by omega) hEq

private theorem vkSsi_ro_arc_lift {aPtr : BitVec 64} {arcs : List VkSsiArcModel}
    {mR m : Mem 64} {F : Mem 64 → Prop} (hEq : (Eq mR ⋆ F) m)
    (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) : VkSsiArcRoArrayAt aPtr arcs m :=
  ⟨hRoA.1, fun i hi =>
    let ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
         l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hRoA.2 i hi
    ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
     loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
     loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
     loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
     loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14, loadVal_frame hEq l15⟩⟩

private theorem vkSsi_wp_store_euler_at {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (p : BitVec 64) {i : Nat} {vArg : Arg Val i64} {eu : Dcel2DEulerModel}
    (eu' : Dcel2DEulerModel) {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < 8) (hIn' : vkSsiDcelEulerInU64 eu')
    (hSet : (vkSsiDcelEulerWords eu).set i vArg.val = vkSsiDcelEulerWords eu')
    (hm : (VkSsiDcelEulerAt p eu ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelEulerAt p eu' ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (p + BitVec.ofNat 64 (8 * i))) k) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, ha⟩, hF⟩ := sep_iff.mp hm
  have hA : (array64 p (vkSsiDcelEulerWords eu) ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
  have hlt : i < (vkSsiDcelEulerWords eu).length := by simp [vkSsiDcelEulerWords]; exact hi
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val hlt hA
  rw [hSet] at hm'
  obtain ⟨m1', m2', hu', hdj', ha', hF'⟩ := sep_iff.mp hm'
  exact ⟨ok, hk _ (sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨hIn', ha'⟩, hF'⟩)⟩

private theorem vkSsi_ext_init_no_flags {hes0 : List Dcel2DHeModel}
    (hFl0 : ∀ (e : Nat) (he : e < hes0.length), ((hes0[e]'he).flags &&& 12#32) = 0#32) :
    (∀ (e : Nat) (he : e < hes0.length), ((hes0[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32) ∧
    (∀ (e : Nat) (he : e < hes0.length), ((hes0[e]'he).flags &&& dcel2dHeOuterFlag) = 0#32) := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · have h := hFl0 e he; apply BitVec.eq_of_getLsbD_eq; intro i
    have hgi := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hgi ⊢
    match i with
    | 0 | 1 | 2 => simp [dcel2dHeMergedSeamFlag]
    | 3 => simpa [dcel2dHeMergedSeamFlag] using hgi
    | k + 4 =>
      have h8 : dcel2dHeMergedSeamFlag.getLsbD (k + 4) = false := dcc_bv32_hi_false 8 k (by decide)
      simp [h8]
  · have h := hFl0 e he; apply BitVec.eq_of_getLsbD_eq; intro i
    have hgi := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hgi ⊢
    match i with
    | 0 | 1 | 3 => simp [dcel2dHeOuterFlag]
    | 2 => simpa [dcel2dHeOuterFlag] using hgi
    | k + 4 =>
      have h4 : dcel2dHeOuterFlag.getLsbD (k + 4) = false := dcc_bv32_hi_false 4 k (by decide)
      simp [h4]

private theorem vkSsi_ext_ccw_le2 (hes : List Dcel2DHeModel) (arcs : List VkSsiArcModel)
    (st cl vm nHe : Nat) : vkSsiCycleIsCcwRef hes arcs st cl vm nHe ≤ 2 := by
  have haux : ∀ steps cur acc, acc ≤ 2 →
      vkSsiCycleIsCcwAux hes arcs vm nHe steps cur acc ≤ 2 := by
    intro steps; induction steps with
    | zero => intro _ _ ha; exact ha
    | succ k ih =>
      intro cur acc ha; unfold vkSsiCycleIsCcwAux; dsimp only
      split; · decide
      split
      · split; · decide
        split; · decide
        exact ih _ _ (by split <;> omega)
      · exact ih _ _ ha
  exact haux _ _ _ (by decide)

private def VkSsiExtWalkInv (hesS : List Dcel2DHeModel) (verts : List VkSsiVert2Model)
    (hcS : List Nat) (st nc sum : Nat) (curBv clBv hcFlagBv vmBv dnBv : BitVec 64)
    (hcW : List Nat) : Prop :=
  clBv.toNat ≤ hesS.length ∧ vmBv.toNat < verts.length ∧
  (hcFlagBv = 0#64 ∨ hcFlagBv = 1#64) ∧ (dnBv = 0#64 ∨ dnBv = 1#64) ∧
  (dnBv = 1#64 → 0 < clBv.toNat ∧ curBv.toNat = st) ∧
  (dnBv = 0#64 → ∀ s, 0 < s → s ≤ clBv.toNat → dcel2dNextIter hesS s st ≠ st) ∧
  curBv.toNat = dcel2dNextIter hesS clBv.toNat st ∧
  (hcFlagBv = 1#64 ↔ dcel2dCycleHasConic hesS clBv.toNat st) ∧
  ((clBv.toNat = 0 → vmBv.toNat = (hesS.getD st default).vFrom) ∧
   (0 < clBv.toNat → ∃ s < clBv.toNat,
     (hesS.getD (dcel2dNextIter hesS s st) default).vFrom = vmBv.toNat)) ∧
  (∀ s, s < clBv.toNat →
    let vc := (hesS.getD (dcel2dNextIter hesS s st) default).vFrom
    vc < verts.length ∧
    (vc ≠ vmBv.toNat → ¬ vkSsiVertLexLt (verts.getD vc default) (verts.getD vmBv.toNat default))) ∧
  hcW.length = hesS.length ∧
  (hcW.filter fun c => decide (c < nc + 1)).length = sum + clBv.toNat ∧
  (∀ e, e < hesS.length →
    (hcW.getD e hesS.length = nc ↔ ∃ s, s < clBv.toNat ∧ dcel2dNextIter hesS s st = e)) ∧
  (∀ e, e < hesS.length → hcW.getD e hesS.length ≠ nc →
    hcW.getD e hesS.length = hcS.getD e hesS.length) ∧
  (∀ s, s < clBv.toNat →
    ∃ hc : dcel2dNextIter hesS s st < hesS.length,
      hcW.getD (dcel2dNextIter hesS s st) hesS.length = nc ∧
      hcS.getD (dcel2dNextIter hesS s st) hesS.length = hesS.length ∧
      (hesS[dcel2dNextIter hesS s st]'hc).faceId = 0 ∧
      ((hesS[dcel2dNextIter hesS s st]'hc).flags &&& dcel2dHeOuterFlag) = 0#32 ∧
      (0 < s → dcel2dNextIter hesS s st ≠ st)) ∧
  (∀ s1 s2, s1 < clBv.toNat → s2 < clBv.toNat →
    dcel2dNextIter hesS s1 st = dcel2dNextIter hesS s2 st → s1 = s2)

private theorem vkSsi_ext_paint_step_inv {hesS hesP : List Dcel2DHeModel} {st cl s2 c2 fid : Nat}
    (hs2 : s2 < cl) (hc2Lt : c2 < hesP.length) (hhesPL : hesP.length = hesS.length)
    (hc2It : c2 = dcel2dNextIter hesS s2 st)
    (hOrbInj : ∀ a b, a < cl → b < cl → dcel2dNextIter hesS a st = dcel2dNextIter hesS b st → a = b)
    (hPaintP : ∀ (e : Nat) (he : e < hesS.length) (he' : e < hesP.length),
      if ∃ s, s < s2 ∧ dcel2dNextIter hesS s st = e then
        hesP[e]'he' = { hesS[e]'he with
          faceId := fid, flags := (hesS[e]'he).flags ||| dcel2dHeOuterFlag }
      else hesP[e]'he' = hesS[e]'he) :
    hesP[c2]'hc2Lt = hesS[c2]'(by omega) ∧
    ∀ (e : Nat) (he : e < hesS.length)
      (he' : e < (hesP.set c2 { hesP[c2]'hc2Lt with
        faceId := fid, flags := (hesP[c2]'hc2Lt).flags ||| dcel2dHeOuterFlag }).length),
      if ∃ s, s < s2 + 1 ∧ dcel2dNextIter hesS s st = e then
        (hesP.set c2 { hesP[c2]'hc2Lt with
          faceId := fid, flags := (hesP[c2]'hc2Lt).flags ||| dcel2dHeOuterFlag })[e]'he' =
        { hesS[e]'he with faceId := fid, flags := (hesS[e]'he).flags ||| dcel2dHeOuterFlag }
      else
        (hesP.set c2 { hesP[c2]'hc2Lt with
          faceId := fid, flags := (hesP[c2]'hc2Lt).flags ||| dcel2dHeOuterFlag })[e]'he' =
        hesS[e]'he := by
  have hNotYet : ¬ ∃ s, s < s2 ∧ dcel2dNextIter hesS s st = c2 := by
    rintro ⟨s, hs, hEq⟩; have := hOrbInj s s2 (by omega) hs2 (hEq.trans hc2It); omega
  have hHePEqS : hesP[c2]'hc2Lt = hesS[c2]'(by omega) := by
    have hp := hPaintP c2 (by omega) hc2Lt; simp only [hNotYet, ↓reduceIte] at hp; exact hp
  refine ⟨hHePEqS, fun e he he' => ?_⟩
  by_cases hEq : e = c2
  · subst e
    have hEx : ∃ s, s < s2 + 1 ∧ dcel2dNextIter hesS s st = c2 := ⟨s2, by omega, hc2It.symm⟩
    simp only [hEx, ↓reduceIte, List.getElem_set_self, hHePEqS]
  · rw [List.getElem_set_ne (Ne.symm hEq)]
    have hIff : (∃ s, s < s2 + 1 ∧ dcel2dNextIter hesS s st = e) ↔
        (∃ s, s < s2 ∧ dcel2dNextIter hesS s st = e) := by
      constructor
      · rintro ⟨s, hs, h⟩
        by_cases hs2e : s = s2
        · subst hs2e; exact absurd (h.symm.trans hc2It.symm) hEq
        · exact ⟨s, by omega, h⟩
      · rintro ⟨s, hs, h⟩; exact ⟨s, by omega, h⟩
    simp only [hIff]; exact hPaintP e he (by omega)

/-! ## 2. `brep_vkssi_dcel_extract_cycles` WP Helpers & Main Proof (fn 22b) -/

private theorem vkSsi_wp_ext_init_hc {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64) {nhe vCap hCap : Nat}
    {hc0 : List Nat} {F : Mem 64 → Prop} {kAfter : Expr Val Cont [i64]}
    (hMax : nhe ≤ 2 * vkSsiMaxArcs) (hhc0L : hc0.length = nhe)
    (hm : (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      VkSsiU64CapArrayAt hcPtr hc0 hCap ⋆ F) m)
    (hk : ∀ (hc : List Nat) (ml : Mem 64), hc.length = nhe →
      (∀ k, k < nhe → hc.getD k nhe = nhe) →
      (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
        VkSsiU64CapArrayAt hcPtr hc hCap ⋆ F) ml → wp Γ Q X kAfter ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Je => Blocks.cons (fun lp =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    args := (Arg.var lp.fst, Arg.var (BitVec.ofNat 64 nhe), ()) } fun b =>
        Expr.jnz (Arg.var b.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var scrPtr, Arg.imm 16, ()) } fun p1 =>
           Expr.load i64 (Arg.var p1.fst) fun hc =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var lp.fst, Arg.imm 8, ()) } fun o =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hc, Arg.var o.fst, ()) } fun a =>
           Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nhe)) (Arg.var a.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var lp.fst, Arg.imm 1, ()) } fun e1 =>
             Expr.jump Je.1 (Arg.var e1.fst, ())))
          kAfter) Blocks.nil) (fun Je => Expr.jump Je.1 (Arg.imm 0, ()))) m := by
  have hNheTo : (BitVec.ofNat 64 nhe).toNat = nhe :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  floop_inv
    (inv := fun (eBv, ()) ml =>
      eBv.toNat ≤ nhe ∧ ∃ heCyc : List Nat, heCyc.length = nhe ∧
        (∀ k, k < eBv.toNat → heCyc.getD k nhe = nhe) ∧
        (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
          VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ F) ml)
    (μ := fun (eBv, ()) => nhe - eBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, hc0, hhc0L, fun _ h => by simp at h, hm⟩
  rename_i mlE ihE heLe hcE hhcEL hHcEInv hInvE
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro heLt
    have he : eBv.toNat < nhe := by
      have h := dcc_ult_t heLt; dsimp only [Arg.val] at h; rwa [hNheTo] at h
    have hE1 := vkSsi_bv64_add1_toNat (x := eBv) (by unfold vkSsiMaxArcs at *; omega)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_scrHdr_loads (fperm% hInvE)).2.2.2.2.1
    apply vkSsi_wp_store_u64cap_idx hcPtr (by dsimp only [Arg.val]; omega) (fperm% hInvE)
    intro m1 hm1; apply vkSsi_wp_add64; apply vkSsi_wp_jump
    refine ihE (eBv + 1#64, ()) m1 (by dsimp only; omega)
      ⟨by dsimp only; omega, _, by simp [hhcEL], fun k hk => ?_, fperm% hm1⟩
    dsimp only [Arg.val] at hk ⊢; rw [hE1] at hk
    by_cases hke : k = eBv.toNat
    · subst hke; rw [dcc_nat_getD_eq _ (by simp [hhcEL]; exact he), List.getElem_set_self, hNheTo]
    · rw [dcc_nat_getD_eq _ (by simp [hhcEL]; omega), List.getElem_set_ne (Ne.symm hke),
        ← dcc_nat_getD_eq hcE (by omega)]; exact hHcEInv k (by omega)
  · intro heGe
    have heEq : eBv.toNat = nhe := by
      have h := dcc_ult_f heGe; dsimp only [Arg.val] at h; rw [hNheTo] at h; omega
    exact hk hcE mlE hhcEL (fun k hk' => hHcEInv k (by omega)) hInvE

private theorem vkSsi_wp_ext_paint_ccw {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hesPtr : BitVec 64) {stBv clBv fidBv : BitVec 64} {heCap : Nat}
    {hesS : List Dcel2DHeModel} {F : Mem 64 → Prop} {Jp : Cont [i64]}
    (hMax : hesS.length ≤ 2 * vkSsiMaxArcs) (hHeLe : hesS.length ≤ heCap)
    (hHeCap : heCap ≤ vkAlgMaxCount) (_hClLe : clBv.toNat ≤ hesS.length)
    (hFid32 : fidBv.toNat < 2 ^ 32)
    (hOrbInj : ∀ a b, a < clBv.toNat → b < clBv.toNat →
      dcel2dNextIter hesS a stBv.toNat = dcel2dNextIter hesS b stBv.toNat → a = b)
    (hFail : ∀ hes ml, (VkSsiDcelHeArrayAt hesPtr hes heCap ⋆ F) ml → Q (3#64, ()) ml)
    (hm : (VkSsiDcelHeArrayAt hesPtr hesS heCap ⋆ F) m)
    (hJp : ∀ (c2Bv : BitVec 64) (hesP : List Dcel2DHeModel) (ml : Mem 64),
      hesP.length = hesS.length →
      (∀ (e : Nat) (he : e < hesS.length) (he' : e < hesP.length),
        if ∃ s, s < clBv.toNat ∧ dcel2dNextIter hesS s stBv.toNat = e then
          hesP[e]'he' = { hesS[e]'he with
            faceId := fidBv.toNat, flags := (hesS[e]'he).flags ||| dcel2dHeOuterFlag }
        else hesP[e]'he' = hesS[e]'he) →
      (VkSsiDcelHeArrayAt hesPtr hesP heCap ⋆ F) ml →
      wp Γ Q X (Expr.jump Jp (Arg.var c2Bv, ())) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun lp =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    args := (Arg.var lp.snd.fst, Arg.var clBv, ()) } fun b =>
        Expr.jnz (Arg.var b.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                       args := (Arg.var lp.fst, Arg.var (BitVec.ofNat 64 hesS.length), ()) }
            fun bg =>
           Expr.jnz (Arg.var bg.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var lp.fst, Arg.imm 32, ()) } fun p1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var hesPtr, Arg.var p1.fst, ()) } fun b1 =>
             Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                         args := (Arg.var fidBv, ()) } fun tf =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var b1.fst, Arg.imm 20, ()) } fun o1 =>
             Expr.store (Arg.var tf.fst) (Arg.var o1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var lp.fst, Arg.imm 32, ()) } fun p2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var hesPtr, Arg.var p2.fst, ()) } fun b2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var lp.fst, Arg.imm 32, ()) } fun p3 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var hesPtr, Arg.var p3.fst, ()) } fun b3 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var b3.fst, Arg.imm 28, ()) } fun f3 =>
               Expr.load i32 (Arg.var f3.fst) fun fl =>
               Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                           args := (Arg.var fl, Arg.imm 4, ()) } fun fl2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var b2.fst, Arg.imm 28, ()) } fun o2 =>
               Expr.store (Arg.var fl2.fst) (Arg.var o2.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var lp.fst, Arg.imm 32, ()) } fun p4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var hesPtr, Arg.var p4.fst, ()) } fun b4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var b4.fst, Arg.imm 12, ()) } fun f4 =>
                 Expr.load i32 (Arg.var f4.fst) fun nx32 =>
                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var nx32, ()) } fun nx =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var lp.snd.fst, Arg.imm 1, ()) } fun s1 =>
                 Expr.jump Js.1 (Arg.var nx.fst, Arg.var s1.fst, ())))))
          (Expr.jump Jp (Arg.var lp.fst, ()))) Blocks.nil)
       (fun Js => Expr.jump Js.1 (Arg.var stBv, Arg.imm 0, ()))) m := by
  have hNheTo : (BitVec.ofNat 64 hesS.length).toNat = hesS.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  floop_inv
    (inv := fun (c2Bv, s2Bv, ()) ml =>
      s2Bv.toNat ≤ clBv.toNat ∧ c2Bv.toNat = dcel2dNextIter hesS s2Bv.toNat stBv.toNat ∧
      ∃ hesP : List Dcel2DHeModel, hesP.length = hesS.length ∧
        (∀ (e : Nat) (he : e < hesS.length) (he' : e < hesP.length),
          if ∃ s, s < s2Bv.toNat ∧ dcel2dNextIter hesS s stBv.toNat = e then
            hesP[e]'he' = { hesS[e]'he with
              faceId := fidBv.toNat, flags := (hesS[e]'he).flags ||| dcel2dHeOuterFlag }
          else hesP[e]'he' = hesS[e]'he) ∧
        (VkSsiDcelHeArrayAt hesPtr hesP heCap ⋆ F) ml)
    (μ := fun (_, s2Bv, ()) => clBv.toNat - s2Bv.toNat)
  · fjump; exact ⟨Nat.zero_le _, rfl, hesS, rfl, fun _ _ _ => by simp, hm⟩
  rename_i mlP ihP hs2Le hc2It hesP hhesPL hPaintP hInvP
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hs2Lt
    have hs2 : s2Bv.toNat < clBv.toNat := by
      have h := dcc_ult_t hs2Lt; dsimp only [Arg.val] at h; exact h
    have hS21 := vkSsi_bv64_add1_toNat (x := s2Bv) (by unfold vkSsiMaxArcs at *; omega)
    apply dcc_wp_cmp_guard (hFail _ mlP hInvP); intro hc2Ok
    have hc2Lt : c2Bv.toNat < hesP.length := by
      have h := dcc_uge_f hc2Ok; dsimp only [Arg.val] at h; rwa [hNheTo, ← hhesPL] at h
    have hInP := (vkSsiDcelHeArray_load_fld (fld := 0) hc2Lt (by decide) hInvP).1
    have hTrFid : BitVec.setWidth 32 fidBv = BitVec.ofNat 32 fidBv.toNat := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hFid32]
    obtain ⟨hHePEqS, hPaintNext⟩ :=
      vkSsi_ext_paint_step_inv hs2 hc2Lt hhesPL hc2It hOrbInj hPaintP
    let hP1 := { hesP[c2Bv.toNat]'hc2Lt with faceId := fidBv.toNat }
    let hP2 := { hP1 with flags := hP1.flags ||| dcel2dHeOuterFlag }
    apply vkSsi_wp_addr_rec32_0 (by dsimp only [Arg.val]; omega) hHeCap; apply vkSsi_wp_trunc64
    apply vkSsi_wp_store_he_fld hesPtr (fld := 5) hP1 rfl (by decide) hc2Lt
      ⟨hInP.1, hInP.2.1, hInP.2.2.1, hInP.2.2.2.1, hInP.2.2.2.2.1, hFid32, hInP.2.2.2.2.2.2⟩
      (by dsimp [Arg.val, vkSsiDcelHeU32s, hP1]; rw [hTrFid]) hInvP; intro mP1 hmP1
    apply vkSsi_wp_addr_rec32_0 (by dsimp only [Arg.val]; omega) hHeCap
    apply vkSsi_wp_load_he_fld hesPtr (fld := 7) rfl (by decide) (by simp [hc2Lt]) hmP1
    apply vkSsi_wp_or32
    apply vkSsi_wp_store_he_fld hesPtr (fld := 7) hP2 rfl (by decide) (by simp [hc2Lt])
      ⟨hInP.1, hInP.2.1, hInP.2.2.1, hInP.2.2.2.1, hInP.2.2.2.2.1, hFid32, hInP.2.2.2.2.2.2⟩
      (by dsimp only [Arg.val]; rw [List.getElem_set_self]
          simp only [vkSsiDcelHeU32s, List.getElem_cons_succ, List.getElem_cons_zero,
            List.set_cons_succ, List.set_cons_zero, hP2, hP1, dcel2dHeOuterFlag]; rfl) hmP1
    intro mP2 hmP2; rw [List.set_set] at hmP2
    apply vkSsi_wp_load_he_fld hesPtr (fld := 3) rfl (by decide) (by simp [hc2Lt]) hmP2
    apply vkSsi_wp_zext32; apply vkSsi_wp_add64; apply vkSsi_wp_jump
    have h32_64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
    have hNx32 : (hesS[c2Bv.toNat]'(by omega)).next < 2 ^ 32 := by
      rw [← hHePEqS]; exact hInP.2.2.2.1
    refine ihP (_, s2Bv + 1#64, ()) mP2 (by dsimp only; omega)
      ⟨by dsimp only; omega, ?_, hesP.set c2Bv.toNat hP2, by simp [hhesPL],
       by dsimp only; rw [hS21]; exact hPaintNext, hmP2⟩
    dsimp only [Arg.val, vkSsiDcelHeU32s]
    simp only [List.getElem_set_self, List.getElem_cons_succ, List.getElem_cons_zero, hP2, hP1,
      hHePEqS, hS21, vkSsi_dcel_zext_ofNat32 hNx32]
    rw [vkSsi_bv64_ofNat_toNat (by omega), vkSsi_nextIter_step, ← hc2It,
      dcc_getD_eq hesS (by omega)]
  · intro hs2Ge
    have hs2Eq : s2Bv.toNat = clBv.toNat := by
      have h := dcc_ult_f hs2Ge; dsimp only [Arg.val] at h; omega
    exact hJp c2Bv hesP mlP hhesPL (by rw [← hs2Eq]; exact hPaintP) hInvP

private theorem vkSsi_wp_ext_update_vmin {Γ : Env} {Q : Cont [i64]} {X : XPost} {m mR : Mem 64}
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (vPtr : BitVec 64) {vcBv vmBv : BitVec 64} {vc : Nat}
    {verts : List VkSsiVert2Model} {F : Mem 64 → Prop} {Jvm : Cont [i64]}
    (hVcTo : vcBv.toNat = vc) (hVcLt : vc < verts.length) (hvmLt : vmBv.toNat < verts.length)
    (hVcVal : VkSsiVert2Valid (verts[vc]'hVcLt) vc)
    (hVmVal : VkSsiVert2Valid (verts[vmBv.toNat]'hvmLt) vmBv.toNat)
    (hRoV : VkSsiVert2RoArrayAt vPtr verts mR) (hEq : (Eq mR ⋆ F) m)
    (hJvm : ∀ vm' : BitVec 64,
      ((vm' = vmBv ∧ (vc ≠ vmBv.toNat →
          ¬ vkSsiVertLexLt (verts[vc]'hVcLt) (verts[vmBv.toNat]'hvmLt))) ∨
       (vm' = vcBv ∧ vkSsiVertLexLt (verts[vc]'hVcLt) (verts[vmBv.toNat]'hvmLt))) →
      wp Γ Q X (Expr.jump Jvm (Arg.var vm', ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var vcBv, Arg.var vmBv, ()) } fun bne =>
       Expr.jnz (Arg.var bne.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var vcBv, Arg.imm 64, ()) } fun p1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var vPtr, Arg.var p1.fst, ()) } fun b1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var b1.fst, Arg.imm 16, ()) } fun f1 =>
          Expr.load i64 (Arg.var f1.fst) fun u1n =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var vcBv, Arg.imm 64, ()) } fun p2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var vPtr, Arg.var p2.fst, ()) } fun b2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var b2.fst, Arg.imm 24, ()) } fun f2 =>
          Expr.load i64 (Arg.var f2.fst) fun u1d =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var vmBv, Arg.imm 64, ()) } fun p3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var vPtr, Arg.var p3.fst, ()) } fun b3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var b3.fst, Arg.imm 16, ()) } fun f3 =>
          Expr.load i64 (Arg.var f3.fst) fun u2n =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var vmBv, Arg.imm 64, ()) } fun p4 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var vPtr, Arg.var p4.fst, ()) } fun b4 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var b4.fst, Arg.imm 24, ()) } fun f4 =>
          Expr.load i64 (Arg.var f4.fst) fun u2d =>
          Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun r => Expr.jump Jvm (Arg.var r.fst, ())) Blocks.nil)
            (fun Js1 =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
                (Arg.var u1n, Arg.var u1d, Arg.var u2n, Arg.var u2d, ()) fun ru =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var ru.fst, Arg.imm 1, ()) } fun bu =>
              Expr.jnz (Arg.var bu.fst) (Expr.jump Js1.1 (Arg.var vcBv, ()))
                (Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun r => Expr.jump Js1.1 (Arg.var r.fst, ())) Blocks.nil)
                  (fun Js2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var u1n, Arg.var u2d, ()) } fun m1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var u2n, Arg.var u1d, ()) } fun m2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var m1.fst, Arg.var m2.fst, ()) } fun beq =>
                    Expr.jnz (Arg.var beq.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var vcBv, Arg.imm 64, ()) } fun q1 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var vPtr, Arg.var q1.fst, ()) } fun c1 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var c1.fst, Arg.imm 32, ()) } fun g1 =>
                       Expr.load i64 (Arg.var g1.fst) fun v1n =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var vcBv, Arg.imm 64, ()) } fun q2 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var vPtr, Arg.var q2.fst, ()) } fun c2 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var c2.fst, Arg.imm 40, ()) } fun g2 =>
                       Expr.load i64 (Arg.var g2.fst) fun v1d =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var vmBv, Arg.imm 64, ()) } fun q3 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var vPtr, Arg.var q3.fst, ()) } fun c3 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var c3.fst, Arg.imm 32, ()) } fun g3 =>
                       Expr.load i64 (Arg.var g3.fst) fun v2n =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var vmBv, Arg.imm 64, ()) } fun q4 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var vPtr, Arg.var q4.fst, ()) } fun c4 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var c4.fst, Arg.imm 40, ()) } fun g4 =>
                       Expr.load i64 (Arg.var g4.fst) fun v2d =>
                       Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                         "brep_vkssi_rat_lt_i64"
                         (Arg.var v1n, Arg.var v1d, Arg.var v2n, Arg.var v2d, ()) fun rv =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                   args := (Arg.var rv.fst, Arg.imm 1, ()) } fun bv =>
                       Expr.jnz (Arg.var bv.fst) (Expr.jump Js2.1 (Arg.var vcBv, ()))
                         (Expr.jump Js2.1 (Arg.var vmBv, ())))
                      (Expr.jump Js2.1 (Arg.var vmBv, ()))))))
         (Expr.jump Jvm (Arg.var vmBv, ()))) m := by
  let P : Tup Val [i64] → Mem 64 → Prop := fun (vm', ()) ml => ml = m ∧
    ((vm' = vmBv ∧ (vc ≠ vmBv.toNat →
        ¬ vkSsiVertLexLt (verts[vc]'hVcLt) (verts[vmBv.toNat]'hvmLt))) ∨
     (vm' = vcBv ∧ vkSsiVertLexLt (verts[vc]'hVcLt) (verts[vmBv.toNat]'hvmLt)))
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    have hRoVc := hRoV.2 vc hVcLt; have hRoVm := hRoV.2 vmBv.toNat hvmLt
    apply vkSsi_wp_load_vert2_fld (off := 16#64) (by rw [hVcTo]; exact hVcLt) hRoV hEq
      (by rw [hVcTo]; exact hRoVc.2.2.2.2.2.2.2.2.2.2.1)
    apply vkSsi_wp_load_vert2_fld (off := 24#64) (by rw [hVcTo]; exact hVcLt) hRoV hEq
      (by rw [hVcTo]; exact hRoVc.2.2.2.2.2.2.2.2.2.2.2.1)
    apply vkSsi_wp_load_vert2_fld (off := 16#64) hvmLt hRoV hEq hRoVm.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_load_vert2_fld (off := 24#64) hvmLt hRoV hEq hRoVm.2.2.2.2.2.2.2.2.2.2.2.1
    apply wp_join_group (ts := [i64]) (P := P)
    · rintro _ ⟨vm', ⟨⟩⟩ ml ⟨rfl, h⟩; apply vkSsi_wp_blk; exact hJvm vm' h
    · intro Js1 hJs1
      apply vkSsi_wp_call_rat_lt_exact hRat hVcVal.2.2.2.2.2.1 hVcVal.2.2.1
        hVmVal.2.2.2.2.2.1 hVmVal.2.2.1
      intro _ _ hRatUIff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hULt1
        have hULt := hRatUIff.mp (by have h := dcc_eq_t hULt1; dsimp only [Arg.val] at h; exact h)
        apply vkSsi_wp_jump; exact hJs1 (vcBv, ()) m ⟨rfl, Or.inr ⟨rfl, Or.inl hULt⟩⟩
      · intro hUNotLt
        have hNotULt : ¬ vkSsiRatLt (verts[vc]'hVcLt).uNum (verts[vc]'hVcLt).uDen
            (verts[vmBv.toNat]'hvmLt).uNum (verts[vmBv.toNat]'hvmLt).uDen := fun h =>
          dcc_eq_f hUNotLt (by dsimp only [Arg.val]; exact hRatUIff.mpr h)
        apply wp_join_group (ts := [i64]) (P := P)
        · rintro _ ⟨vm', ⟨⟩⟩ ml h; apply vkSsi_wp_blk; apply vkSsi_wp_jump
          exact hJs1 (vm', ()) ml h
        · intro Js2 hJs2
          apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hUEq1
            have hUEq := (vkSsi_dcel_prod_eq_iff hVcVal.2.2.2.2.2.1 hVmVal.2.2.2.2.2.1
              hVcVal.2.2.1 hVmVal.2.2.1).mp
              (by have h := dcc_eq_t hUEq1; dsimp only [Arg.val] at h; exact h)
            apply vkSsi_wp_load_vert2_fld (off := 32#64) (by rw [hVcTo]; exact hVcLt) hRoV hEq
              (by rw [hVcTo]; exact hRoVc.2.2.2.2.2.2.2.2.2.2.2.2.1)
            apply vkSsi_wp_load_vert2_fld (off := 40#64) (by rw [hVcTo]; exact hVcLt) hRoV hEq
              (by rw [hVcTo]; exact hRoVc.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            apply vkSsi_wp_load_vert2_fld (off := 32#64) hvmLt hRoV hEq
              hRoVm.2.2.2.2.2.2.2.2.2.2.2.2.1
            apply vkSsi_wp_load_vert2_fld (off := 40#64) hvmLt hRoV hEq
              hRoVm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            apply vkSsi_wp_call_rat_lt_exact hRat hVcVal.2.2.2.2.2.2 hVcVal.2.2.2.2.1
              hVmVal.2.2.2.2.2.2 hVmVal.2.2.2.2.1
            intro _ _ hRatVIff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hVLt1
              have hVLt := hRatVIff.mp
                (by have h := dcc_eq_t hVLt1; dsimp only [Arg.val] at h; exact h)
              apply vkSsi_wp_jump
              exact hJs2 (vcBv, ()) m ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨hUEq, hVLt⟩⟩⟩
            · intro hVNotLt
              have hNotVLt : ¬ vkSsiRatLt (verts[vc]'hVcLt).vNum (verts[vc]'hVcLt).vDen
                  (verts[vmBv.toNat]'hvmLt).vNum (verts[vmBv.toNat]'hvmLt).vDen := fun h =>
                dcc_eq_f hVNotLt (by dsimp only [Arg.val]; exact hRatVIff.mpr h)
              apply vkSsi_wp_jump
              exact hJs2 (vmBv, ()) m ⟨rfl, Or.inl ⟨rfl, fun _ h =>
                h.elim hNotULt fun ⟨_, hv⟩ => hNotVLt hv⟩⟩
          · intro hUNe1
            have hUNe : (verts[vc]'hVcLt).uNum * ((verts[vmBv.toNat]'hvmLt).uDen : Int) ≠
                (verts[vmBv.toNat]'hvmLt).uNum * ((verts[vc]'hVcLt).uDen : Int) := fun heq =>
              dcc_eq_f hUNe1 (by dsimp only [Arg.val]; exact
                (vkSsi_dcel_prod_eq_iff hVcVal.2.2.2.2.2.1 hVmVal.2.2.2.2.2.1
                  hVcVal.2.2.1 hVmVal.2.2.1).mpr heq)
            apply vkSsi_wp_jump
            exact hJs2 (vmBv, ()) m ⟨rfl, Or.inl ⟨rfl, fun _ h =>
              h.elim hNotULt fun ⟨heq, _⟩ => hUNe heq⟩⟩
  · intro hVcEq
    have hEqV : vc = vmBv.toNat := by
      have h := congrArg BitVec.toNat (dcc_ne_f hVcEq); dsimp only [Arg.val] at h; rwa [hVcTo] at h
    exact hJvm vmBv (Or.inl ⟨rfl, fun hne => absurd hEqV hne⟩)

private theorem vkSsi_wp_ext_check_conic {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hesPtr : BitVec 64) {curBv hcFlagBv : BitVec 64} {heCap st cl : Nat}
    {hesS : List Dcel2DHeModel} {F : Mem 64 → Prop} {Jcon : Cont [i64]}
    (hCurLt : curBv.toNat < hesS.length) (hCurIt : curBv.toNat = dcel2dNextIter hesS cl st)
    (hhcFl : hcFlagBv = 0#64 ∨ hcFlagBv = 1#64)
    (hConicW : hcFlagBv = 1#64 ↔ dcel2dCycleHasConic hesS cl st)
    (hm : (VkSsiDcelHeArrayAt hesPtr hesS heCap ⋆ F) m)
    (hJcon : ∀ hcFl' : BitVec 64, (hcFl' = 0#64 ∨ hcFl' = 1#64) →
      (hcFl' = 1#64 ↔ dcel2dCycleHasConic hesS (cl + 1) st) →
      wp Γ Q X (Expr.jump Jcon (Arg.var hcFl', ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var curBv, Arg.imm 32, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hesPtr, Arg.var p.fst, ()) } fun b =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var b.fst, Arg.imm 28, ()) } fun f =>
       Expr.load i32 (Arg.var f.fst) fun fl =>
       Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                   args := (Arg.var fl, Arg.imm 2, ()) } fun a =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                   args := (Arg.var a.fst, Arg.imm 0, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.jump Jcon (Arg.imm 1, ()))
         (Expr.jump Jcon (Arg.var hcFlagBv, ()))) m := by
  apply vkSsi_wp_load_he_fld hesPtr (fld := 7) rfl (by decide) hCurLt hm
  apply vkSsi_wp_and32; apply vkSsi_wp_cmp32; apply vkSsi_wp_jnz
  · intro hConNe
    have hCon : ((hesS[curBv.toNat]'hCurLt).flags &&& dcel2dHeConicFlag) ≠ 0#32 := by
      simp only [CmpOp.evalBits, Arg.val, vkSsiDcelHeU32s, List.getElem_cons_succ,
        List.getElem_cons_zero] at hConNe
      exact of_decide_eq_true hConNe
    exact hJcon 1#64 (Or.inr rfl) (by
      rw [vkSsi_hasConic_iff]; simp only [true_iff]
      exact ⟨cl, by omega, by rw [← hCurIt, dcc_getD_eq hesS hCurLt]; exact hCon⟩)
  · intro hConEq
    have hNoCon : ((hesS[curBv.toNat]'hCurLt).flags &&& dcel2dHeConicFlag) = 0#32 := by
      simp only [CmpOp.evalBits, Arg.val, vkSsiDcelHeU32s, List.getElem_cons_succ,
        List.getElem_cons_zero] at hConEq
      exact Classical.byContradiction (of_decide_eq_false hConEq)
    exact hJcon hcFlagBv hhcFl (by
      rw [hConicW, vkSsi_hasConic_iff, vkSsi_hasConic_iff]
      constructor
      · rintro ⟨s, hs, h⟩; exact ⟨s, by omega, h⟩
      · rintro ⟨s, hs, h⟩
        by_cases hsl : s = cl
        · subst hsl; rw [← hCurIt, dcc_getD_eq hesS hCurLt] at h; exact absurd hNoCon h
        · exact ⟨s, by omega, h⟩)

private theorem vkSsi_wp_ext_assign_fid {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {nccwBv : BitVec 64} {ccwVal : Nat} {Jf : Cont [i64, i64]}
    (hCcwB : ccwVal ≤ 1) (hNccwB : nccwBv.toNat < vkSsiMaxArcs)
    (hJf : ∀ nccw1 fidBv : BitVec 64,
      nccw1.toNat = (if ccwVal = 1 then nccwBv.toNat + 1 else nccwBv.toNat) →
      (ccwVal = 1 → fidBv.toNat = nccwBv.toNat + 1) → (ccwVal = 0 → fidBv.toNat = 0) →
      wp Γ Q X (Expr.jump Jf (Arg.var nccw1, Arg.var fidBv, ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 ccwVal), Arg.imm 1, ()) } fun b =>
       Expr.jnz (Arg.var b.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var nccwBv, Arg.imm 1, ()) } fun n1 =>
          Expr.jump Jf (Arg.var n1.fst, Arg.var n1.fst, ()))
         (Expr.jump Jf (Arg.var nccwBv, Arg.imm 0, ()))) m := by
  have hCcwTo : (BitVec.ofNat 64 ccwVal).toNat = ccwVal := vkSsi_bv64_ofNat_toNat (by omega)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hEq1
    have hc1 : ccwVal = 1 := by
      have h := congrArg BitVec.toNat (dcc_eq_t hEq1); dsimp only [Arg.val] at h; rwa [hCcwTo] at h
    have hN1 := vkSsi_bv64_add1_toNat (x := nccwBv) (by unfold vkSsiMaxArcs at *; omega)
    apply vkSsi_wp_add64
    exact hJf (nccwBv + 1#64) (nccwBv + 1#64) (by simp [hc1, hN1]) (fun _ => hN1)
      (fun h0 => by omega)
  · intro hNe1
    have hc0 : ccwVal = 0 := by
      have hne := dcc_eq_f hNe1; dsimp only [Arg.val] at hne
      have : ccwVal ≠ 1 := fun h1 => hne (by rw [h1]; rfl)
      omega
    exact hJf nccwBv 0#64 (by simp [hc0]) (fun h1 => by omega) (fun _ => rfl)

private theorem vkSsi_wp_ext_check_cl2 {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {clBv hcFlagBv : BitVec 64} {Jc2 : Cont []} (hFail : Q (3#64, ()) m)
    (hhcFl : hcFlagBv = 0#64 ∨ hcFlagBv = 1#64)
    (hJc2 : (clBv.toNat = 2 → hcFlagBv = 1#64) → wp Γ Q X (Expr.jump Jc2 ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var clBv, Arg.imm 2, ()) } fun b =>
       Expr.jnz (Arg.var b.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var hcFlagBv, Arg.imm 0, ()) } fun c =>
          Expr.jnz (Arg.var c.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ())) (Expr.jump Jc2 ()))
         (Expr.jump Jc2 ())) m := by
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _; apply dcc_wp_cmp_guard hFail; intro hHcNe0
    exact hJc2 fun _ =>
      hhcFl.resolve_left (by have h := dcc_eq_f hHcNe0; dsimp only [Arg.val] at h; exact h)
  · intro hNe2
    exact hJc2 fun h2 => absurd h2 fun h =>
      dcc_eq_f hNe2 (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; exact h)

private theorem vkSsi_ext_walk_init_ok {hesS : List Dcel2DHeModel} {verts : List VkSsiVert2Model}
    {hcS : List Nat} {st nc sum : Nat} {stBv : BitVec 64}
    (hStTo : stBv.toNat = st) (hst : st < hesS.length) (hhcL : hcS.length = hesS.length)
    (hNcLt : nc < hesS.length) (hFilt : (hcS.filter fun c => decide (c < nc)).length = sum)
    (hAll : ∀ e, e < hesS.length →
      hcS.getD e hesS.length = hesS.length ∨ hcS.getD e hesS.length < nc)
    (hIn32 : (hesS[st]'hst).vFrom < 2 ^ 32) (hVm0 : (hesS[st]'hst).vFrom < verts.length) :
    VkSsiExtWalkInv hesS verts hcS st nc sum stBv 0#64 0#64
      (BitVec.ofNat 64 (hesS[st]'hst).vFrom) 0#64 hcS := by
  have hFilt0 : (hcS.filter fun c => decide (c < nc + 1)).length = sum := by
    rw [← hFilt]; congr 1; apply dcc_filter_congr
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hA := hAll k (by omega); rw [dcc_nat_getD_eq hcS hk] at hA
    rcases hA with h | h
    · simp [h, show ¬ (hesS.length < nc) by omega, show ¬ (hesS.length < nc + 1) by omega]
    · simp [h, show hcS[k]'hk < nc + 1 by omega]
  have h32_64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
  exact ⟨Nat.zero_le _, (by rw [vkSsi_bv64_ofNat_toNat (by omega)]; exact hVm0), Or.inl rfl,
    Or.inl rfl, (fun hc => by cases hc), (fun _ _ _ h2 => by simp at h2; omega),
    (by rw [hStTo]; rfl), ⟨(fun hc => by cases hc), (fun h => by simp [dcel2dCycleHasConic] at h)⟩,
    ⟨fun _ => by rw [vkSsi_bv64_ofNat_toNat (by omega), dcc_getD_eq hesS hst],
     fun h => by simp at h⟩,
    (fun _ hs => by simp at hs), hhcL, (by simpa using hFilt0),
    (fun e he => ⟨(fun hEq => (hAll e he).elim (fun h => by rw [h] at hEq; omega)
      (fun h => by omega)), (fun ⟨_, hs, _⟩ => by simp at hs)⟩),
    (fun _ _ _ => rfl), (fun _ hs => by simp at hs), (fun _ _ hs => by simp at hs)⟩

private theorem vkSsi_ext_hcW_unass {hcS hcW : List Nat} {nhe nc cur : Nat}
    (hMax : nhe ≤ 2 * vkSsiMaxArcs) (hCur : cur < nhe) (hNcLt : nc < nhe)
    (hL : hcW.length = nhe) (hAll : hcS.getD cur nhe = nhe ∨ hcS.getD cur nhe < nc)
    (hPres : hcW.getD cur nhe ≠ nc → hcW.getD cur nhe = hcS.getD cur nhe)
    (hEq : BitVec.ofNat 64 (hcW.getD cur 0) = BitVec.ofNat 64 nhe) :
    hcW.getD cur nhe = nhe ∧ hcS.getD cur nhe = nhe := by
  have h := congrArg BitVec.toNat hEq
  have hNheTo : (BitVec.ofNat 64 nhe).toNat = nhe :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hNe : hcW.getD cur nhe ≠ nc := fun hc => by
    rw [dcc_nat_getD_eq hcW (by omega)] at h hc
    have hlt : hcW[cur]'(by omega) < 2 ^ 64 := by unfold vkSsiMaxArcs at *; omega
    rw [vkSsi_bv64_ofNat_toNat hlt, hNheTo] at h; omega
  have hEqS := hPres hNe
  have hlt : hcW.getD cur 0 < 2 ^ 64 := by
    rw [dcc_nat_getD_eq hcW (by omega), ← dcc_nat_getD_eq hcW (by omega), hEqS]
    rcases hAll with h1 | h1 <;> { unfold vkSsiMaxArcs at *; omega }
  rw [vkSsi_bv64_ofNat_toNat hlt, hNheTo] at h
  have h1 : hcW.getD cur nhe = nhe := by
    rwa [dcc_nat_getD_eq hcW (by omega), ← dcc_nat_getD_eq hcW (by omega)]
  exact ⟨h1, by rw [← hEqS]; exact h1⟩

/-- 22b. [Tier 1] `brep_vkssi_dcel_extract_cycles` exact canonical cycle partition WP. -/
public theorem brep_vkssi_dcel_extract_cycles_wp (Γ : Env)
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (hCcw : Γ.Has "brep_vkssi_dcel_cycle_is_ccw" brepVkSsiDcelCycleIsCcwSpec) :
    ∀ xs m Q X, brepVkSsiDcelExtractCyclesSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_extract_cycles.body xs m Q X := by
  dsimp [brep_vkssi_dcel_extract_cycles]
  rintro ⟨vPtr, aPtr, nheBv, outPtr, scrPtr, nccwPtr, ⟨⟩⟩ m Q X
    ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
     heCap, cycCap, faceCap, vCap, hCap, eu0, hes0, verts, arcs, compMap, R,
     hnccwEq, hnvLo, hnvHi, hnaLo, hnaHi, hhes0L, rfl, hHLe, hEuV, hEuHe, hCmpLo, hCmpHi,
     hAllVerts, hAllArcs, hWired0, hFl0, hcmL, hcmBnd, hm0, hRoR, hQ⟩
  subst hnccwEq
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq :
      (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
       VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
       VkSsiDcelEulerAt euPtr eu0 ⋆ VkSsiDcelHeArrayAt hesPtr hes0 heCap ⋆
       VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots hcPtr hCap ⋆
       VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : (_ ⋆ Eq mR) m)
  obtain ⟨hHeCap, hCycCap, hFacCap, _⟩ := vkSsi_dcel_outHdr_loads (fperm% hmEq)
  obtain ⟨_, _, _, _, ⟨hHeLe, _, _, _⟩, _⟩ :=
    sep_iff.mp (fperm% hmEq : (VkSsiDcelHeArrayAt hesPtr hes0 heCap ⋆ _) m)
  obtain ⟨hVCap, hHCap, _⟩ := vkSsi_dcel_scrHdr_loads (fperm% hmEq)
  obtain ⟨hRoV, hRoA⟩ := hRoR mR hRm
  obtain ⟨hc0, hhc0L, hmHc0⟩ := vkSsiU64CapArray_of_slots (base := hcPtr) hHLe hHCap (fperm% hmEq)
  have hmCyc0 := vkSsiDcelCycArray_init_nil (base := cycPtr) hCycCap (fperm% hmHc0)
  have hNheTo : (BitVec.ofNat 64 hes0.length).toNat = hes0.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hNvTo : (BitVec.ofNat 64 verts.length).toNat = verts.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
  have hFail : ∀ rc hes cycles heCyc ml, vkSsiStatusOk rc → rc ≠ 1#64 →
      VkSsiExtPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
        cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hes cycles heCyc compMap mR ml →
      Q (rc, ()) ml := fun rc _ _ _ ml hrc hne hI => hQ rc ml hrc (fun h1 => absurd h1 hne)
    (fun _ => vkSsi_sep_eq_to_pred hRm (vkSsi_ext_pack_to_slots hI))
  obtain ⟨hNoSeam0, hNoOuter0⟩ := vkSsi_ext_init_no_flags hFl0
  unfold Func.wp brep_vkssi_dcel_extract_cycles_body
  apply vkSsi_wp_ext_init_hc scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv
    (by omega) hhc0L (fperm% hmCyc0); intro hcE mlE hhcEL hHcEInv hInvE0
  have hInvE : VkSsiExtPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
      ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hes0 [] hcE compMap mR mlE :=
    fperm% [VkSsiExtPack] hInvE0
  have hLdO0 := vkSsi_dcel_outHdr_loads (fperm% [VkSsiExtPack] hInvE)
  have hEuLd0 := vkSsiDcelEulerAt_loads (fperm% [VkSsiExtPack] hInvE)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdO0.2.2.2.2.1; apply vkSsi_wp_add64
  apply vkSsi_wp_load64 hLdO0.2.2.2.2.2.1; apply vkSsi_wp_load64 hLdO0.2.2.2.1
  apply vkSsi_wp_load64 hEuLd0.2.1
  floop_inv
    (inv := fun (ncBv, nccwBv, sumBv, stBv, ()) ml => stBv.toNat ≤ hes0.length ∧
      ∃ (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel) (heCyc : List Nat),
        VkSsiExtOuterInv hes0 verts arcs compMap eu0.nComponents stBv.toNat ncBv.toNat
          nccwBv.toNat sumBv.toNat hes cycles heCyc ∧
        VkSsiExtPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
          ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hes cycles heCyc compMap mR ml)
    (μ := fun (_, _, _, stBv, ()) => hes0.length - stBv.toNat)
  · fjump
    refine ⟨Nat.zero_le _, hes0, [], hcE, ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
      hhcEL, by simp, rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWired0,
      hNoSeam0, fun e he => Or.inl (hHcEInv e (by omega)), fun _ h => by simp at h,
      fun e he _ => ⟨by rcases hWired0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hF⟩
                        have := (hF e he).2.2.2.1; omega, hNoOuter0 e he⟩,
      fun _ _ hc => by simp at hc, fun _ hc => by simp at hc, fun _ hc => by simp at hc,
      fun _ _ h1 => by simp at h1⟩, hInvE⟩
  rename_i ncBv nccwBv sumBv stBv mlS ihS hstLe hesS cycS hcS hOutS hInvS
  rcases hOutS with ⟨hsumLe, hnccwLe, h2nc, hhesSL, hcycSL, hhcSL, hFiltS, hsumEq, hcnt1Eq,
    hPresS, hWiredS, hNoSeamS, hHcSAll, hBefS, hUnassS, hAssS, hCycSInv, hAscS, hCcwAscS⟩
  have hOutS' : VkSsiExtOuterInv hes0 verts arcs compMap eu0.nComponents stBv.toNat ncBv.toNat
      nccwBv.toNat sumBv.toNat hesS cycS hcS :=
    ⟨hsumLe, hnccwLe, h2nc, hhesSL, hcycSL, hhcSL, hFiltS, hsumEq, hcnt1Eq, hPresS, hWiredS,
     hNoSeamS, hHcSAll, hBefS, hUnassS, hAssS, hCycSInv, hAscS, hCcwAscS⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hstLt
    have hst : stBv.toNat < hes0.length := by
      have h := dcc_ult_t hstLt; dsimp only [Arg.val] at h; rwa [hNheTo] at h
    have hSt1 := vkSsi_bv64_add1_toNat (x := stBv) (by unfold vkSsiMaxArcs at *; omega)
    have hLdS := vkSsi_dcel_scrHdr_loads (fperm% [VkSsiExtPack] hInvS)
    have hLdOS := vkSsi_dcel_outHdr_loads (fperm% [VkSsiExtPack] hInvS)
    apply wp_join_group (ts := [i64, i64, i64]) (P := fun (nc', nccw', sum', ()) ml =>
      ∃ (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel) (heCyc : List Nat),
        VkSsiExtOuterInv hes0 verts arcs compMap eu0.nComponents (stBv.toNat + 1) nc'.toNat
          nccw'.toNat sum'.toNat hes cycles heCyc ∧
        VkSsiExtPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
          ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hes cycles heCyc compMap mR ml)
    · rintro _ ⟨nc', nccw', sum', ⟨⟩⟩ ml' hStep; apply vkSsi_wp_blk
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      refine ihS (nc', nccw', sum', stBv + 1#64, ()) ml' (by dsimp only; omega) ?_
      dsimp only; rw [hSt1]; exact ⟨by omega, hStep⟩
    · intro Jst hJst
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS.2.2.2.2.1
      apply vkSsi_wp_load_u64cap_idx hcPtr (by dsimp only [Arg.val]; omega)
        (fperm% [VkSsiExtPack] hInvS)
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hUnassEq
        have hStUnass : hcS.getD stBv.toNat hesS.length = hesS.length := by
          have h := congrArg BitVec.toNat (dcc_eq_t hUnassEq); dsimp only [Arg.val] at h
          have hVal := hHcSAll stBv.toNat (by omega)
          have hLt64 : hcS.getD stBv.toNat 0 < 2 ^ 64 := by
            rw [dcc_nat_getD_eq hcS (by omega)]
            rw [dcc_nat_getD_eq hcS (by omega)] at hVal; unfold vkSsiMaxArcs at *; omega
          rw [vkSsi_bv64_ofNat_toNat hLt64, hNheTo, ← hhesSL] at h
          rwa [dcc_nat_getD_eq hcS (by omega), ← dcc_nat_getD_eq hcS (by omega)]
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOS.2.2.2.2.2.2.2.2.2.1
        apply dcc_wp_cmp_guard (hFail 5#64 _ _ _ mlS (Or.inr (Or.inr (Or.inl rfl)))
          (by decide) hInvS)
        intro hNcCap
        have hNcLtCap : cycS.length < cycCap := by
          have h := dcc_uge_f hNcCap; dsimp only [Arg.val] at h
          rwa [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega), ← hcycSL] at h
        have hInSt := (vkSsiDcelHeArray_load_fld (fld := 0) (i := stBv.toNat) (by omega)
          (by decide) (fperm% [VkSsiExtPack] hInvS)).1
        apply vkSsi_wp_load_he_0 hesPtr (by dsimp only [Arg.val]; omega)
          (fperm% [VkSsiExtPack] hInvS)
        apply vkSsi_wp_zext32; dsimp only [Arg.val]; rw [vkSsi_dcel_zext_ofNat32 hInSt.1]
        apply dcc_wp_cmp_guard (hFail 3#64 _ _ _ mlS (Or.inr (Or.inl rfl)) (by decide) hInvS)
        intro hVm0Ok
        have hVm0Lt : (hesS[stBv.toNat]'(by omega)).vFrom < verts.length := by
          have h := dcc_uge_f hVm0Ok; dsimp only [Arg.val] at h
          rwa [hEuV, hNvTo, vkSsi_bv64_ofNat_toNat (by have := hInSt.1; omega)] at h
        have hSumLtNhe : sumBv.toNat < hesS.length := by
          have hF : decide (hcS[stBv.toNat]'(by omega) < cycS.length) = false := by
            have h1 := hStUnass; rw [dcc_nat_getD_eq hcS (by omega)] at h1
            simp only [h1, decide_eq_false_iff_not]; omega
          have := dcc_filter_lt_of_false (fun c => decide (c < cycS.length)) hcS (by omega) hF
          omega
        have hNcLtNhe : cycS.length < hesS.length := by omega
        floop_inv
          (inv := fun (curBv, clBv, hcFlagBv, vmBv, dnBv, ()) ml => ∃ hcW : List Nat,
            VkSsiExtWalkInv hesS verts hcS stBv.toNat cycS.length sumBv.toNat
              curBv clBv hcFlagBv vmBv dnBv hcW ∧
            VkSsiExtPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
              ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hesS cycS hcW compMap mR ml)
          (μ := fun (_, clBv, _, _, dnBv, ()) =>
            (hesS.length - clBv.toNat) + if dnBv = 0#64 then 1 else 0)
        · fjump
          exact ⟨hcS, vkSsi_ext_walk_init_ok rfl (by omega) (by omega) hNcLtNhe hFiltS hHcSAll
            hInSt.1 hVm0Lt, hInvS⟩
        rename_i curBv clBv hcFlagBv vmBv dnBv mlW ihW hcW hWalkW hInvW
        rcases hWalkW with ⟨hclLe, hvmLt, hhcFl, hdnFl, hDn1, hDn0, hCurIt, hConicW, hVmMem,
          hVmMin, hhcWL, hFiltW, hOrbIffW, hHcWPres, hOrbW, hOrbInj⟩
        apply wp_join_group (ts := []) (P := fun () ml =>
          ml = mlW ∧ (dnBv = 1#64 ∨ clBv.toNat = hesS.length))
        · rintro _ ⟨⟩ mlW ⟨rfl, hExitW⟩; apply vkSsi_wp_blk
          have hFW := hFail 3#64 _ _ _ mlW (Or.inr (Or.inl rfl)) (by decide) hInvW
          apply dcc_wp_cmp_guard hFW; intro hDnNe0
          have hDnEq1 : dnBv = 1#64 :=
            hdnFl.resolve_left (by have h := dcc_eq_f hDnNe0; dsimp only [Arg.val] at h; exact h)
          obtain ⟨hclPos, hCurSt⟩ := hDn1 hDnEq1
          apply dcc_wp_cmp_guard hFW; intro hClGe2
          have hclLo : 2 ≤ clBv.toNat := by
            have h := dcc_ult_f hClGe2; dsimp only [Arg.val] at h; exact h
          apply wp_join_group (ts := []) (P := fun () ml =>
            ml = mlW ∧ (clBv.toNat = 2 → hcFlagBv = 1#64))
          · rintro _ ⟨⟩ mlW ⟨rfl, hCl2C⟩; apply vkSsi_wp_blk
            apply wp_call_of_spec; apply hCcw
            dsimp only [vals, Arg.val, brepVkSsiDcelCycleIsCcwSpec]
            refine ⟨hesS, arcs, heCap, _, hnaLo, hnaHi, by omega, by rw [hhesSL],
              fun a ha => ⟨(hAllArcs a ha).2.2.2.2.2.2.2.2.1, (hAllArcs a ha).2.2.2.2.2.2.2.2.2⟩,
              fperm% [VkSsiExtPack] hInvW, fun _ hmR' => vkSsi_ro_arc_lift (fperm% hmR') hRoA, ?_⟩
            let ccwVal := vkSsiCycleIsCcwRef hesS arcs stBv.toNat clBv.toNat vmBv.toNat hesS.length
            apply dcc_wp_cmp_guard hFW; intro hCcwLe1
            have hCcwBound : ccwVal ≤ 1 := by
              have h := dcc_ugt_f hCcwLe1; dsimp only [Arg.val] at h
              have hle2 := vkSsi_ext_ccw_le2 hesS arcs stBv.toNat clBv.toNat vmBv.toNat hesS.length
              rwa [vkSsi_bv64_ofNat_toNat (by omega)] at h
            have hCcwTo : (BitVec.ofNat 64 ccwVal).toNat = ccwVal :=
              vkSsi_bv64_ofNat_toNat (by omega)
            apply wp_join_group (ts := [i64, i64]) (P := fun (nccw1, fidBv, ()) ml =>
              ml = mlW ∧ nccw1.toNat = (if ccwVal = 1 then nccwBv.toNat + 1 else nccwBv.toNat) ∧
              (ccwVal = 1 → fidBv.toNat = nccwBv.toNat + 1) ∧ (ccwVal = 0 → fidBv.toNat = 0))
            · rintro _ ⟨nccw1, fidBv, ⟨⟩⟩ mlW ⟨rfl, hnccw1Eq, hFid1, hFid0⟩; apply vkSsi_wp_blk
              have hSumNextLe : sumBv.toNat + clBv.toNat ≤ hes0.length := by
                have := List.length_filter_le (fun c => decide (c < cycS.length + 1)) hcW; omega
              have hSumAdd : (sumBv + clBv).toNat = sumBv.toNat + clBv.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]
              have hNc1 := vkSsi_bv64_add1_toNat (x := ncBv) (by unfold vkSsiMaxArcs at *; omega)
              have hFid32 : fidBv.toNat < 2 ^ 32 := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hCcwBound with h0 | h1
                · rw [hFid0 h0]; decide
                · rw [hFid1 h1]; unfold vkSsiMaxArcs at *; omega
              have hCmVm : compMap.getD vmBv.toNat 0 < eu0.nComponents := hcmBnd vmBv.toNat hvmLt
              have hCm32 : compMap.getD vmBv.toNat 0 < 2 ^ 32 := by
                unfold vkSsiMaxVerts at *; omega
              apply vkSsi_wp_ext_write_cyc8 cycPtr scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv
                hcycSL.symm hNcLtCap (by omega) hFid32 (by unfold vkSsiMaxArcs at *; omega)
                (by unfold vkSsiMaxArcs at *; omega) (by rw [hCcwTo]; omega)
                (by unfold vkSsiMaxArcs at *; omega) hCm32 (fperm% [VkSsiExtPack] hInvW)
              intro mCyc hmCyc
              let newCyc : Dcel2DCycleModel := ⟨fidBv.toNat, stBv.toNat, clBv.toNat, ccwVal,
                fidBv.toNat, if hcFlagBv = 1#64 then dcel2dCycHasConicFlag else 0#32,
                sumBv.toNat, compMap.getD vmBv.toNat 0⟩
              have hNewCycEq : (⟨fidBv.toNat, stBv.toNat, clBv.toNat,
                  (BitVec.ofNat 64 ccwVal).toNat, fidBv.toNat,
                  if hcFlagBv = 1#64 then dcel2dCycHasConicFlag else 0#32,
                  sumBv.toNat, compMap.getD vmBv.toNat 0⟩ : Dcel2DCycleModel) = newCyc := by
                dsimp only [newCyc]; rw [hCcwTo]
              rw [hNewCycEq] at hmCyc; let cycNext := cycS ++ [newCyc]
              apply wp_join_group (ts := [i64]) (P := fun (_, ()) ml =>
                ∃ hesNext : List Dcel2DHeModel, hesNext.length = hesS.length ∧
                  (∀ (e : Nat) (he : e < hesS.length) (he' : e < hesNext.length),
                    if ccwVal = 1 ∧ hcW.getD e hesS.length = cycS.length then
                      hesNext[e]'he' = { hesS[e]'he with
                        faceId := fidBv.toNat, flags := (hesS[e]'he).flags ||| dcel2dHeOuterFlag }
                    else hesNext[e]'he' = hesS[e]'he) ∧
                  VkSsiExtPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
                    ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hesNext cycNext hcW
                    compMap mR ml)
              · rintro _ ⟨_, ⟨⟩⟩ mP ⟨hesNext, hhesNL, hPaintN, hInvP⟩; apply vkSsi_wp_blk
                have hOutNext := vkSsi_ext_outer_step_inv hOutS' hnaHi hhes0L hst (by omega) hFiltW
                  hclLo hclLe hCcwBound rfl hvmLt (hVmMem.2 (by omega)) rfl hVmMin hFid1 hFid0
                  hConicW hCl2C hCmVm (by rw [← hCurIt, hCurSt]) hOrbIffW hHcWPres hOrbW hhesNL
                  hPaintN
                apply vkSsi_wp_add64; apply vkSsi_wp_add64; apply vkSsi_wp_jump
                exact hJst (ncBv + 1#64, nccw1, sumBv + clBv, ()) mP
                  ⟨hesNext, cycNext, hcW, by rw [hNc1, hnccw1Eq, hSumAdd]; exact hOutNext, hInvP⟩
              · intro Jp hJp; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro hCcw1
                  have hCcwIs1 : ccwVal = 1 := by
                    have h := congrArg BitVec.toNat (dcc_eq_t hCcw1); dsimp only [Arg.val] at h
                    rwa [hCcwTo] at h
                  have hHesEq : BitVec.ofNat 64 hes0.length = BitVec.ofNat 64 hesS.length := by
                    rw [hhesSL]
                  rw [hHesEq]; apply vkSsi_wp_ext_paint_ccw (heCap := heCap)
                    (F := VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap
                      cycCap faceCap ⋆ VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr
                      surfBv vCap hCap ⋆ VkSsiDcelEulerAt euPtr eu0 ⋆
                      VkSsiDcelCycArrayAt cycPtr cycNext cycCap ⋆
                      VkSsiU64CapArrayAt hcPtr hcW hCap ⋆ VkSsiU64CapArrayAt cmPtr compMap vCap ⋆
                      Eq mR) hesPtr (by omega) (by omega) hHeCap hclLe hFid32 hOrbInj
                    (fun hes ml h => hFail 3#64 hes cycNext hcW ml (Or.inr (Or.inl rfl))
                      (by decide) (fperm% [VkSsiExtPack] h)) (fperm% hmCyc)
                  intro c2Bv hesP mlP hhesPL hPaintP hInvP; apply vkSsi_wp_jump
                  refine hJp (c2Bv, ()) mlP ⟨hesP, hhesPL, fun e he he' => ?_,
                    fperm% [VkSsiExtPack] hInvP⟩
                  have hIff : (ccwVal = 1 ∧ hcW.getD e hesS.length = cycS.length) ↔
                      (∃ s, s < clBv.toNat ∧ dcel2dNextIter hesS s stBv.toNat = e) := by
                    rw [hOrbIffW e he]; simp [hCcwIs1]
                  simp only [hIff]; exact hPaintP e he he'
                · intro hCcwNe1
                  have hCcw0 : ccwVal ≠ 1 := fun h1 => dcc_eq_f hCcwNe1
                    (by dsimp only [Arg.val]; dsimp only [ccwVal] at h1; rw [h1]; rfl)
                  apply vkSsi_wp_jump; refine hJp (curBv, ()) mCyc ⟨hesS, rfl, fun e he he' => ?_,
                    fperm% [VkSsiExtPack] hmCyc⟩
                  simp only [hCcw0, false_and, ↓reduceIte]
            · intro Jf hJf; apply vkSsi_wp_ext_assign_fid hCcwBound (by omega)
              intro n1 f1 h1 h2 h3; apply vkSsi_wp_jump
              exact hJf (n1, f1, ()) mlW ⟨rfl, h1, h2, h3⟩
          · intro Jc2 hJc2; apply vkSsi_wp_ext_check_cl2 hFW hhcFl
            intro hCl2; apply vkSsi_wp_jump; exact hJc2 () mlW ⟨rfl, hCl2⟩
        · intro Jw hJw; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hclLt
            have hcl : clBv.toNat < hesS.length := by
              have h := dcc_ult_t hclLt; dsimp only [Arg.val] at h; rwa [hNheTo, ← hhesSL] at h
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hdn0
              have hdnZ : dnBv = 0#64 := by
                have h := dcc_eq_t hdn0; dsimp only [Arg.val] at h; exact h
              have hFW := hFail 3#64 _ _ _ mlW (Or.inr (Or.inl rfl)) (by decide) hInvW
              apply dcc_wp_cmp_guard hFW; intro hCurOk
              have hCurLt : curBv.toNat < hesS.length := by
                have h := dcc_uge_f hCurOk; dsimp only [Arg.val] at h; rwa [hNheTo, ← hhesSL] at h
              have hLdW := vkSsi_dcel_scrHdr_loads (fperm% [VkSsiExtPack] hInvW)
              apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdW.2.2.2.2.1
              apply vkSsi_wp_load_u64cap_idx hcPtr (by dsimp only [Arg.val]; omega)
                (fperm% [VkSsiExtPack] hInvW)
              apply dcc_wp_cmp_guard hFW; intro hHcCurEq
              obtain ⟨hHcCurUnass, hCurSUnass⟩ := vkSsi_ext_hcW_unass (by omega) hCurLt hNcLtNhe
                hhcWL (hHcSAll curBv.toNat hCurLt) (hHcWPres curBv.toNat hCurLt)
                (by have h := dcc_ne_f hHcCurEq; dsimp only [Arg.val] at h; rwa [← hhesSL] at h)
              have hCurF0 := hUnassS curBv.toNat hCurLt hCurSUnass
              have hCl1 := vkSsi_bv64_add1_toNat (x := clBv) (by unfold vkSsiMaxArcs at *; omega)
              apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdW.2.2.2.2.1
              apply vkSsi_wp_store_u64cap_idx hcPtr (by dsimp only [Arg.val]; omega)
                (fperm% [VkSsiExtPack] hInvW)
              intro mW1 hmW1
              let hcW' := hcW.set curBv.toNat ncBv.toNat
              apply wp_join_group (ts := [i64]) (P := fun (hcFl', ()) ml =>
                ml = mW1 ∧ (hcFl' = 0#64 ∨ hcFl' = 1#64) ∧
                (hcFl' = 1#64 ↔ dcel2dCycleHasConic hesS (clBv.toNat + 1) stBv.toNat))
              · rintro _ ⟨hcFl', ⟨⟩⟩ mW1 ⟨rfl, hhcFl', hConic'⟩; apply vkSsi_wp_blk
                have hInCur := (vkSsiDcelHeArray_load_fld (fld := 0) hCurLt (by decide)
                  (fperm% hmW1)).1
                apply vkSsi_wp_load_he_0 hesPtr hCurLt (fperm% hmW1); apply vkSsi_wp_zext32
                dsimp only [Arg.val]; rw [vkSsi_dcel_zext_ofNat32 hInCur.1]
                apply dcc_wp_cmp_guard (hFail 3#64 _ _ _ mW1 (Or.inr (Or.inl rfl)) (by decide)
                  (fperm% [VkSsiExtPack] hmW1))
                intro hVcOk
                have hVcLt : (hesS[curBv.toNat]'hCurLt).vFrom < verts.length := by
                  have h := dcc_uge_f hVcOk; dsimp only [Arg.val] at h
                  rwa [hEuV, hNvTo, vkSsi_bv64_ofNat_toNat (by have := hInCur.1; omega)] at h
                have hVcTo : (BitVec.ofNat 64 (hesS[curBv.toNat]'hCurLt).vFrom).toNat =
                    (hesS[curBv.toNat]'hCurLt).vFrom :=
                  vkSsi_bv64_ofNat_toNat (by have := hInCur.1; omega)
                apply wp_join_group (ts := [i64]) (P := fun (vm', ()) ml =>
                  ml = mW1 ∧ vm'.toNat < verts.length ∧
                  (∃ s < clBv.toNat + 1,
                    (hesS.getD (dcel2dNextIter hesS s stBv.toNat) default).vFrom = vm'.toNat) ∧
                  ∀ s, s < clBv.toNat + 1 →
                    let vc := (hesS.getD (dcel2dNextIter hesS s stBv.toNat) default).vFrom
                    vc < verts.length ∧
                    (vc ≠ vm'.toNat →
                      ¬ vkSsiVertLexLt (verts.getD vc default) (verts.getD vm'.toNat default)))
                · rintro _ ⟨vm', ⟨⟩⟩ mW1 ⟨rfl, hvm'Lt, hVmMem', hVmMin'⟩; apply vkSsi_wp_blk
                  apply vkSsi_wp_load_he_fld hesPtr (fld := 3) rfl (by decide) hCurLt (fperm% hmW1)
                  apply vkSsi_wp_zext32; apply vkSsi_wp_add64
                  have h32_64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
                  have hNx32 : (hesS[curBv.toNat]'hCurLt).next < 2 ^ 32 := hInCur.2.2.2.1
                  have hNxEq : (BitVec.setWidth 64
                      ((vkSsiDcelHeU32s (hesS[curBv.toNat]'hCurLt))[3]'
                        (by simp only [vkSsiDcelHeU32s, List.length_cons,
                              List.length_nil]; decide))).toNat =
                      (hesS[curBv.toNat]'hCurLt).next := by
                    simp only [vkSsiDcelHeU32s, List.getElem_cons_succ, List.getElem_cons_zero,
                      vkSsi_dcel_zext_ofNat32 hNx32]
                    exact vkSsi_bv64_ofNat_toNat (by omega)
                  have hNxIt : (hesS[curBv.toNat]'hCurLt).next =
                      dcel2dNextIter hesS (clBv.toNat + 1) stBv.toNat := by
                    rw [vkSsi_nextIter_step, ← hCurIt, dcc_getD_eq hesS hCurLt]
                  apply wp_join_group (ts := [i64]) (P := fun (dn', ()) ml =>
                    ml = mW1 ∧ (dn' = 0#64 ∨ dn' = 1#64) ∧
                    (dn' = 1#64 → (hesS[curBv.toNat]'hCurLt).next = stBv.toNat) ∧
                    (dn' = 0#64 → (hesS[curBv.toNat]'hCurLt).next ≠ stBv.toNat))
                  · rintro _ ⟨dn', ⟨⟩⟩ mW1 ⟨rfl, hdn', hDn1', hDn0'⟩; apply vkSsi_wp_blk
                    have hWk := vkSsi_ext_walk_hc_step (nc := ncBv.toNat) (by omega)
                      (by rw [← hcycSL]; exact hNcLtNhe)
                      hCurLt hCurIt hHcCurUnass hCurSUnass hCurF0 (hDn0 hdnZ)
                      (by rw [hcycSL] at hFiltW; exact hFiltW)
                      (by rw [hcycSL] at hOrbIffW; exact hOrbIffW)
                      (by rw [hcycSL] at hHcWPres; exact hHcWPres)
                      (by rw [hcycSL] at hOrbW; exact hOrbW) hOrbInj
                    apply vkSsi_wp_jump
                    exact ihW (_, clBv + 1#64, hcFl', vm', dn', ()) mW1
                      (by dsimp only; rw [hCl1, hdnZ]; simp only [↓reduceIte]; split <;> omega)
                      ⟨hcW', ⟨by dsimp only; omega, hvm'Lt, hhcFl', hdn',
                       fun h1 => ⟨by dsimp only; omega,
                         by dsimp only [Arg.val]; rw [hNxEq]; exact hDn1' h1⟩,
                       fun h0 s hs1 hs2 => by
                         dsimp only at hs2; rw [hCl1] at hs2
                         by_cases hEnd : s = clBv.toNat + 1
                         · subst hEnd; rw [← hNxIt]; exact hDn0' h0
                         · exact hDn0 hdnZ s hs1 (by omega),
                       by dsimp only [Arg.val]; rw [hCl1, hNxEq]; exact hNxIt,
                       by dsimp only; rw [hCl1]; exact hConic',
                       ⟨fun h0 => by dsimp only at h0; rw [hCl1] at h0; omega,
                        fun _ => by dsimp only; rw [hCl1]; exact hVmMem'⟩,
                       by dsimp only; rw [hCl1]; exact hVmMin',
                       hWk.1, by dsimp only; rw [hCl1, hcycSL]; exact hWk.2.1,
                       by dsimp only; rw [hCl1, hcycSL]; exact hWk.2.2.1,
                       by rw [hcycSL]; exact hWk.2.2.2.1,
                       by dsimp only; rw [hCl1, hcycSL]; exact hWk.2.2.2.2.1,
                       by dsimp only; rw [hCl1]; exact hWk.2.2.2.2.2⟩,
                       fperm% [VkSsiExtPack] hmW1⟩
                  · intro Jdn hJdn; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro hEqSt
                      have hnxS : (hesS[curBv.toNat]'hCurLt).next = stBv.toNat := by
                        have h := congrArg BitVec.toNat (dcc_eq_t hEqSt); dsimp only [Arg.val] at h
                        rwa [hNxEq] at h
                      apply vkSsi_wp_jump
                      exact hJdn (1#64, ()) mW1
                        ⟨rfl, Or.inr rfl, fun _ => hnxS, fun hc => by cases hc⟩
                    · intro hNeSt
                      have hnxNe : (hesS[curBv.toNat]'hCurLt).next ≠ stBv.toNat := fun heq =>
                        dcc_eq_f hNeSt (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq
                                           rw [hNxEq, heq])
                      apply vkSsi_wp_jump
                      exact hJdn (dnBv, ()) mW1
                        ⟨rfl, Or.inl hdnZ, (fun hc => by rw [hdnZ] at hc; cases hc), fun _ => hnxNe⟩
                · intro Jvm hJvm
                  let vc := (hesS[curBv.toNat]'hCurLt).vFrom
                  apply vkSsi_wp_ext_update_vmin hRat vPtr hVcTo hVcLt hvmLt
                    (hAllVerts vc hVcLt) (hAllVerts vmBv.toNat hvmLt) hRoV (fperm% hmW1)
                  rintro vm' (⟨hEqV, hKeep⟩ | ⟨hEqV, hLt⟩)
                  · rw [hEqV]; apply vkSsi_wp_jump; refine hJvm (vmBv, ()) mW1 ⟨rfl, hvmLt, ?_,
                      vkSsi_ext_update_min_ok (vmNew := vmBv.toNat) hAllVerts hCurLt hCurIt
                        hVcLt hvmLt hVmMin (Or.inl ⟨rfl, hKeep⟩)⟩
                    by_cases h0 : clBv.toNat = 0
                    · exact ⟨0, by omega, by simpa [dcel2dNextIter] using (hVmMem.1 h0).symm⟩
                    · obtain ⟨s0, hs0, heq0⟩ := hVmMem.2 (by omega); exact ⟨s0, by omega, heq0⟩
                  · rw [hEqV]; apply vkSsi_wp_jump
                    exact hJvm (BitVec.ofNat 64 vc, ()) mW1 ⟨rfl, by rw [hVcTo]; exact hVcLt,
                      ⟨clBv.toNat, by omega, by rw [← hCurIt, dcc_getD_eq hesS hCurLt, hVcTo]⟩,
                      by rw [hVcTo]; exact vkSsi_ext_update_min_ok (vmNew := vc) hAllVerts
                           hCurLt hCurIt hVcLt hvmLt hVmMin (Or.inr ⟨rfl, hLt⟩)⟩
              · intro Jcon hJcon
                apply vkSsi_wp_ext_check_conic hesPtr hCurLt hCurIt hhcFl hConicW (fperm% hmW1)
                intro hcFl' hFl' hC'; apply vkSsi_wp_jump
                exact hJcon (hcFl', ()) mW1 ⟨rfl, hFl', hC'⟩
            · intro hdnNe0
              have hdn1 : dnBv = 1#64 := hdnFl.resolve_left
                (by have h := dcc_eq_f hdnNe0; dsimp only [Arg.val] at h; exact h)
              apply vkSsi_wp_jump; exact hJw () mlW ⟨rfl, Or.inl hdn1⟩
          · intro hclGe
            have hclEq : clBv.toNat = hesS.length := by
              have h := dcc_ult_f hclGe; dsimp only [Arg.val] at h
              rw [hNheTo, ← hhesSL] at h; omega
            apply vkSsi_wp_jump; exact hJw () mlW ⟨rfl, Or.inr hclEq⟩
      · intro hAssNe
        have hStAss : hcS.getD stBv.toNat hesS.length < cycS.length := by
          have hne := dcc_eq_f hAssNe; dsimp only [Arg.val] at hne
          rcases hHcSAll stBv.toNat (by omega) with h | h
          · exfalso; apply hne
            rw [dcc_nat_getD_eq hcS (by omega), ← dcc_nat_getD_eq hcS (by omega), h, hhesSL]
          · exact h
        apply vkSsi_wp_jump
        exact hJst (ncBv, nccwBv, sumBv, ()) mlS ⟨hesS, cycS, hcS, ⟨hsumLe, hnccwLe, h2nc, hhesSL,
          hcycSL, hhcSL, hFiltS, hsumEq, hcnt1Eq, hPresS, hWiredS, hNoSeamS, hHcSAll,
          fun e he => by by_cases h : e = stBv.toNat; · subst h; exact hStAss
                         · exact hBefS e (by omega),
          hUnassS, hAssS, fun c hc => let h := hCycSInv c hc; ⟨by omega, h.2⟩,
          hAscS, hCcwAscS⟩, hInvS⟩
  intro hstGe
  have hstEq : stBv.toNat = hes0.length := by
    have h := dcc_ult_f hstGe; dsimp only [Arg.val] at h; rw [hNheTo] at h; omega
  have hFS := hFail 3#64 _ _ _ mlS (Or.inr (Or.inl rfl)) (by decide) hInvS
  apply dcc_wp_cmp_guard hFS; intro hSumEqNhe
  have hSumFull : sumBv.toNat = hes0.length := by
    have h := congrArg BitVec.toNat (dcc_ne_f hSumEqNhe); dsimp only [Arg.val] at h
    rwa [hNheTo] at h
  apply dcc_wp_cmp_guard hFS; intro hNcNe0
  have hNcPos : 0 < cycS.length := Nat.pos_of_ne_zero fun h0 =>
    dcc_eq_f hNcNe0 (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; rw [← hcycSL, h0]; rfl)
  obtain ⟨hEuIn, _⟩ := vkSsiDcelEulerAt_loads (fperm% [VkSsiExtPack] hInvS)
  have hLdO2 := vkSsi_dcel_outHdr_loads (fperm% [VkSsiExtPack] hInvS)
  let eu1 : Dcel2DEulerModel := { eu0 with nCycles := cycS.length }
  let eu2 : Dcel2DEulerModel := { eu0 with nCycles := cycS.length, pad0 := nccwBv.toNat }
  apply vkSsi_wp_load64 hLdO2.2.2.2.1; apply vkSsi_wp_add64
  apply vkSsi_wp_store_euler_fld euPtr (i := 3) eu1 (by decide) rfl
    ⟨hEuIn.1, hEuIn.2.1, hEuIn.2.2.1, by dsimp only [eu1]; rw [hcycSL]; exact ncBv.isLt,
     hEuIn.2.2.2.2⟩
    (by simp only [Arg.val, vkSsiDcelEulerWords, List.set_cons_succ, List.set_cons_zero,
          eu1, hcycSL, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (fperm% [VkSsiExtPack] hInvS); intro m1 hm1
  apply vkSsi_wp_store_euler_at euPtr (i := 5) eu2 (by decide)
    ⟨hEuIn.1, hEuIn.2.1, hEuIn.2.2.1, by dsimp only [eu2]; rw [hcycSL]; exact ncBv.isLt,
     hEuIn.2.2.2.2.1, nccwBv.isLt, hEuIn.2.2.2.2.2.2⟩
    (by simp only [Arg.val, vkSsiDcelEulerWords, List.set_cons_succ, List.set_cons_zero,
          eu2, eu1, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hm1; intro m2 hm2
  have hStage3 := vkSsi_ext_stage3_finish hnvLo hnvHi (by omega) (by omega) (by omega) (by omega)
    hNcPos (by unfold dcel2dMaxCount vkSsiMaxArcs at *; omega)
    (by unfold dcel2dMaxCount vkSsiMaxArcs at *; omega) hCmpLo hCmpHi hWiredS hNoSeamS
    (by omega) hcnt1Eq (fun e he => hBefS e (by omega))
    (fun e he => ⟨hBefS e (by omega), hAssS e he (hBefS e (by omega))⟩)
    (fun c hc => let h := hCycSInv c hc; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩) hAscS hCcwAscS
  apply vkSsi_wp_ret1; exact hQ 1#64 m2 (Or.inl rfl) (fun _ => ⟨hesS, cycS, hcS, nccwBv.toNat,
    hhesSL, hPresS, hStage3, fun c hc => (hCycSInv c hc).2.2.2.2.2.2.2.2.2,
    vkSsi_sep_eq_to_pred hRm (fperm% [VkSsiExtPack] hm2)⟩) (fun hc => absurd rfl hc)

#assert_std3 brep_vkssi_dcel_extract_cycles_wp

end LeanQbe.T.Examples.BRep.Proofs
