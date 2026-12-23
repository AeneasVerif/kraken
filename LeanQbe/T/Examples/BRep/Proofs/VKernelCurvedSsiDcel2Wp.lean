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
# Stage V3 Layer 4 Stage-4 & Top-Level DCEL Producer WP Proofs (`VKernelCurvedSsiDcel2Wp`, `2` Fns)

Proves 100% Tier-1 full functional `byteSem` WP specifications for the final two exported Stage V3
DCEL producer functions (completing all `30 / 30` functions):
- `brep_vkssi_dcel_bind_holes_wp` (fn 23b, EXPORT: exact vertical-ray CW hole binding,
  `vkSsiArrangeFaces`, Euler-Poincaré verification, and `Dcel2D` twins/cycles/Euler/merge)
- `brep_vkssi_arrange_uv_dcel_wp` (fn 24, EXPORT: full end-to-end 2D algebraic DCEL arrangement
  certifying `Dcel2DAllOk eu' hes' cycles' stars' faces' 0`, `planarEulerHolds`,
  `planarCycleCountHolds`, and `vkSsiRayClimbCwRef`)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

private theorem dc2_ne_f {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = false) :
    a = b := Classical.byContradiction (of_decide_eq_false h)

private theorem dc2_ne_t {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = true) :
    a ≠ b := of_decide_eq_true h

private theorem dc2_eq_f {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = false) :
    a ≠ b := of_decide_eq_false h

private theorem dc2_eq_t {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = true) :
    a = b := of_decide_eq_true h

private theorem dc2_ult_t {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = true) :
    a.toNat < b.toNat := vkSsi_ult_true h

private theorem dc2_ult_f {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = false) :
    b.toNat ≤ a.toNat := vkSsi_ult_false h

private theorem dc2_ugt_f {a b : BitVec 64} (h : (CmpOp.ugt.evalBits a b, ()).fst = false) :
    a.toNat ≤ b.toNat := vkSsi_ugt_false h

private theorem dc2_uge_f {a b : BitVec 64} (h : (CmpOp.uge.evalBits a b, ()).fst = false) :
    a.toNat < b.toNat := by
  simp only [CmpOp.evalBits] at h
  have h1 : ¬ (b ≤ a) := fun hle => by rw [BitVec.ule_iff_le.mpr hle] at h; cases h
  rw [BitVec.le_def] at h1; omega

private theorem dc2_getD_eq {α : Type} [Inhabited α] (ls : List α) {i : Nat} (hi : i < ls.length) :
    ls.getD i default = ls[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem dc2_nat_getD_eq (ls : List Nat) {i d : Nat} (hi : i < ls.length) :
    ls.getD i d = ls[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem dc2_wp_cmp_guard {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : Arg Val i64} {rc : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : Q (rc, ()) m)
    (hk : (op.evalBits a.val b.val, ()).fst = false → wp Γ Q X k m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl,
                          args := (a, b, ()) }
      fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (rs := [i64]) (Arg.imm rc, ())) k) m := by
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _; apply vkSsi_wp_ret1; exact hFail
  · exact hk

private theorem dc2_ro_arc_lift {aPtr : BitVec 64} {arcs : List VkSsiArcModel}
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

private theorem dc2_ro_vert_lift {vPtr : BitVec 64} {verts : List VkSsiVert2Model}
    {mR m : Mem 64} {F : Mem 64 → Prop} (hEq : (Eq mR ⋆ F) m)
    (hRoV : VkSsiVert2RoArrayAt vPtr verts mR) : VkSsiVert2RoArrayAt vPtr verts m :=
  ⟨hRoV.1, fun i hi =>
    let ⟨c1, c2, c3, c4, c5, c6, c7, c8, l0, l1, l2, l3, l4, l5, l6, l7⟩ := hRoV.2 i hi
    ⟨c1, c2, c3, c4, c5, c6, c7, c8,
     loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
     loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7⟩⟩

/-! ## 1. Pure Stage-4 Face Table, Coplanar Merge, & Cycle-Binding Combinatorial Lemmas -/

private theorem dc2_nextIter_step (hes : List Dcel2DHeModel) (k start : Nat) :
    dcel2dNextIter hes (k + 1) start = (hes.getD (dcel2dNextIter hes k start) default).next := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => unfold dcel2dNextIter; exact ih _

private theorem dc2_nextIter_congr {hes1 hes2 : List Dcel2DHeModel}
    (hlen : hes2.length = hes1.length)
    (hNx : ∀ (e : Nat) (h1 : e < hes1.length) (h2 : e < hes2.length),
      (hes2[e]'h2).next = (hes1[e]'h1).next) :
    ∀ k s, (∀ j, j < k → dcel2dNextIter hes1 j s < hes1.length) →
      dcel2dNextIter hes2 k s = dcel2dNextIter hes1 k s := by
  intro k; induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro s hB
    rw [dc2_nextIter_step, dc2_nextIter_step, ih s (fun j hj => hB j (by omega))]
    have hlt := hB k (by omega)
    rw [dc2_getD_eq hes2 (by omega), dc2_getD_eq hes1 hlt]; exact hNx _ hlt (by omega)

private theorem dc2_hasConic_congr {hes1 hes2 : List Dcel2DHeModel}
    (hlen : hes2.length = hes1.length)
    (hNx : ∀ (e : Nat) (h1 : e < hes1.length) (h2 : e < hes2.length),
      (hes2[e]'h2).next = (hes1[e]'h1).next ∧ (hes2[e]'h2).flags = (hes1[e]'h1).flags) :
    ∀ k s, (∀ j, j < k → dcel2dNextIter hes1 j s < hes1.length) →
      (dcel2dCycleHasConic hes2 k s ↔ dcel2dCycleHasConic hes1 k s) := by
  intro k; induction k with
  | zero => intro _ _; simp [dcel2dCycleHasConic]
  | succ k ih =>
    intro s hB
    unfold dcel2dCycleHasConic
    have hs0 : s < hes1.length := hB 0 (by omega)
    have hEqS := hNx s hs0 (by omega)
    rw [dc2_getD_eq hes2 (by omega), dc2_getD_eq hes1 hs0, hEqS.1, hEqS.2]
    have hRest := ih (hes1[s]'hs0).next (fun j hj => by
      have h := hB (j + 1) (by omega)
      unfold dcel2dNextIter at h; rwa [dc2_getD_eq hes1 hs0] at h)
    rw [hRest]

private theorem dc2_bv32_hi_false (n k : Nat) (hn : n < 4) :
    (BitVec.ofNat 32 n).getLsbD (k + 2) = false := by
  simp only [BitVec.getLsbD_ofNat, Bool.and_eq_false_iff]
  right; exact Nat.testBit_lt_two_pow (by
    have h4 : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega)

private theorem dc2_or2_bit_props (fl : BitVec 32) :
    ((fl ||| 2#32) &&& 1#32) = (fl &&& 1#32) ∧
    ((fl ||| 2#32) &&& 2#32) = 2#32 := by
  refine ⟨?_, ?_⟩ <;> {
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    match i with
    | 0 | 1 => simp
    | k + 2 =>
      have h1 : (1#32 : BitVec 32).getLsbD (k + 2) = false := dc2_bv32_hi_false 1 k (by decide)
      have h2 : (2#32 : BitVec 32).getLsbD (k + 2) = false := dc2_bv32_hi_false 2 k (by decide)
      simp [h1, h2] }

private theorem dc2_cycleLenSum_congr {c1 c2 : List Dcel2DCycleModel}
    (hlen : c2.length = c1.length)
    (hEq : ∀ (i : Nat) (h1 : i < c1.length) (h2 : i < c2.length),
      (c2[i]'h2).cycleLen = (c1[i]'h1).cycleLen) :
    dcel2dCycleLenSum c2 = dcel2dCycleLenSum c1 := by
  have hgen : ∀ (l1 l2 : List Dcel2DCycleModel) (init : Nat), l2.length = l1.length →
      (∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length),
        (l2[i]'h2).cycleLen = (l1[i]'h1).cycleLen) →
      l2.foldl (fun acc c => acc + c.cycleLen) init =
        l1.foldl (fun acc c => acc + c.cycleLen) init := by
    intro l1; induction l1 with
    | nil => intro l2 init hl _; cases l2 with | nil => rfl | cons _ _ => simp at hl
    | cons a t1 ih =>
      intro l2 init hl heq
      cases l2 with
      | nil => simp at hl
      | cons b t2 =>
        simp only [List.foldl_cons]
        have h0 : b.cycleLen = a.cycleLen := heq 0 (by simp) (by simp)
        rw [h0]
        exact ih t2 _ (by simp at hl; exact hl)
          (fun i h1 h2 => heq (i + 1) (by simp; omega) (by simp; omega))
  exact hgen c1 c2 0 hlen hEq

private theorem dc2_countOrient_congr {c1 c2 : List Dcel2DCycleModel} {ori : Nat}
    (hlen : c2.length = c1.length)
    (hEq : ∀ (i : Nat) (h1 : i < c1.length) (h2 : i < c2.length),
      (c2[i]'h2).orient = (c1[i]'h1).orient) :
    dcel2dCountOrient c2 ori = dcel2dCountOrient c1 ori := by
  unfold dcel2dCountOrient
  induction c1 generalizing c2 with
  | nil => cases c2 with | nil => rfl | cons _ _ => simp at hlen
  | cons a t1 ih =>
    cases c2 with
    | nil => simp at hlen
    | cons b t2 =>
      have h0 : b.orient = a.orient := hEq 0 (by simp) (by simp)
      have hRest := ih (c2 := t2) (by simp at hlen; exact hlen)
        (fun i h1 h2 => hEq (i + 1) (by simp; omega) (by simp; omega))
      simp only [List.filter_cons, h0]
      cases (a.orient == ori) <;> simp [hRest]

private theorem dc2_countOrient_take_succ (cs : List Dcel2DCycleModel) {c : Nat}
    (hc : c < cs.length) (ori : Nat) :
    dcel2dCountOrient (cs.take (c + 1)) ori =
      dcel2dCountOrient (cs.take c) ori + if (cs[c]'hc).orient = ori then 1 else 0 := by
  unfold dcel2dCountOrient
  rw [List.take_succ_eq_append_getElem hc, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : (cs[c]'hc).orient = ori <;> simp [h]

private theorem dc2_countUnb_take_succ (cs : List Dcel2DCycleModel) {c : Nat}
    (hc : c < cs.length) :
    dcel2dCountUnbCycles (cs.take (c + 1)) =
      dcel2dCountUnbCycles (cs.take c) +
        if ((cs[c]'hc).flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 then 1 else 0 := by
  unfold dcel2dCountUnbCycles
  rw [List.take_succ_eq_append_getElem hc, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : ((cs[c]'hc).flags &&& dcel2dCycUnboundedFlag) = 0#32
  · simp [h]
  · simp [h]

private theorem dc2_arrangeFaces_length (sid nFaces : Nat) :
    (vkSsiArrangeFaces sid nFaces).length = nFaces := by
  simp [vkSsiArrangeFaces]

private theorem dc2_arrangeFaces_getElem (sid nFaces : Nat) {f : Nat} (hf : f < nFaces) :
    (vkSsiArrangeFaces sid nFaces)[f]'(by rw [dc2_arrangeFaces_length]; exact hf) =
      vkSsiArrangeFaceEntry sid f := by
  simp [vkSsiArrangeFaces]

private theorem dc2_arrangeFaces_countUnb (sid nFaces : Nat) (hPos : 0 < nFaces) :
    dcel2dCountUnbounded (vkSsiArrangeFaces sid nFaces) = 1 := by
  cases nFaces with
  | zero => omega
  | succ m =>
    have h0 : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
    unfold dcel2dCountUnbounded vkSsiArrangeFaces
    rw [h0, List.map_cons, List.filter_cons]
    simp only [vkSsiArrangeFaceEntry, ↓reduceIte, beq_self_eq_true, List.length_cons]
    have hZero : (((List.range m).map (· + 1)).map (vkSsiArrangeFaceEntry sid)).filter
        (fun f => f.isUnbounded == 1) = [] := by
      rw [List.map_map]; apply List.filter_eq_nil_iff.mpr
      intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      simp [vkSsiArrangeFaceEntry]
    rw [hZero]; rfl

private theorem vkSsi_bind_coplanar_merge_ok {hes : List Dcel2DHeModel} {nv nFaces sid : Nat}
    (hWired : VkSsiStarWiredTwinsOk hes nv nFaces)
    (hNoSeam : ∀ (e : Nat) (he : e < hes.length),
      ((hes[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32) :
    Dcel2DCoplanarMergeOk (vkSsiArrangeFaces sid nFaces) hes 0 := by
  obtain ⟨hHe0, hHeM, _, _, _, hF0, hFM, _, _, _, _, _, _, hFor⟩ := hWired
  have hFL : (vkSsiArrangeFaces sid nFaces).length = nFaces := dc2_arrangeFaces_length sid nFaces
  refine ⟨by decide, by omega, by omega, hHe0, hHeM, ⟨by omega, ?_, fun f hf => ?_⟩,
    dc2_arrangeFaces_countUnb sid nFaces hF0, fun e he => ?_⟩
  · rw [dc2_arrangeFaces_getElem sid nFaces hF0]; simp [vkSsiArrangeFaceEntry]
  · have hft : f < nFaces := by omega
    rw [dc2_arrangeFaces_getElem sid nFaces hft, dc2_arrangeFaces_getElem sid nFaces hF0]
    by_cases hf0 : f = 0
    · subst hf0; simp [vkSsiArrangeFaceEntry, dcel2dExpectedKeep, boolOpOfNat, dcelBoolKeep,
        hFL, hF0]
    · simp only [vkSsiArrangeFaceEntry, hf0, ↓reduceIte, dcel2dExpectedKeep, boolOpOfNat,
        dcelBoolKeep]
      refine ⟨trivial, trivial, trivial, by decide, by decide, by decide, by decide, by omega,
        fun _ => by omega, rfl, fun _ => by omega, fun _ => ⟨by omega, ?_, ?_⟩⟩ <;>
        { rw [dc2_arrangeFaces_getElem sid nFaces hft]; simp [vkSsiArrangeFaceEntry, hf0] }
  · have hfe := hFor e he
    obtain ⟨htw, _⟩ := hfe.2.2.2.2.2
    have hfa : (hes[e]'he).faceId < (vkSsiArrangeFaces sid nFaces).length := by
      rw [hFL]; exact hfe.2.2.2.1
    have hfb : (hes[(hes[e]'he).twin]'htw).faceId < (vkSsiArrangeFaces sid nFaces).length := by
      rw [hFL]; exact (hFor _ htw).2.2.2.1
    refine ⟨htw, hfa, hfb, ?_, ?_⟩
    · simp [hNoSeam e he, hNoSeam _ htw]
    · simp only [hNoSeam e he, ne_eq, not_true_eq_false, false_iff, not_and]
      intro hNe _ _ hMF
      rw [dc2_arrangeFaces_getElem sid nFaces (by omega),
        dc2_arrangeFaces_getElem sid nFaces (by omega)] at hMF
      by_cases h1 : (hes[e]'he).faceId = 0 <;> by_cases h2 : (hes[(hes[e]'he).twin]'htw).faceId = 0
      · exact hNe (by omega)
      · simp [vkSsiArrangeFaceEntry, h1, h2] at hMF; omega
      · simp [vkSsiArrangeFaceEntry, h1, h2] at hMF
      · simp [vkSsiArrangeFaceEntry, h1, h2] at hMF; exact hNe hMF

private theorem vkSsi_bind_faceCycles_ok {cycles : List Dcel2DCycleModel} {nFaces sid : Nat}
    (hCyc0 : 0 < cycles.length) (hCycM : cycles.length ≤ dcel2dMaxCount)
    (hF0 : 0 < nFaces) (hFM : nFaces ≤ dcel2dMaxCount)
    (hCnt1 : dcel2dCountOrient cycles 1 + 1 = nFaces)
    (hUnbPos : 0 < dcel2dCountUnbCycles cycles)
    (hCcwAsc : ∀ (c1 c2 : Nat) (h1 : c1 < cycles.length) (h2 : c2 < cycles.length),
      c1 < c2 → (cycles[c1]'h1).orient = 1 → (cycles[c2]'h2).orient = 1 →
      (cycles[c1]'h1).faceId < (cycles[c2]'h2).faceId)
    (hEach : ∀ (c : Nat) (hc : c < cycles.length),
      let cyc := cycles[c]'hc
      cyc.orient ≤ 1 ∧ cyc.faceId < nFaces ∧
      (cyc.orient = 1 → 1 ≤ cyc.faceId ∧ (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32) ∧
      (cyc.orient = 0 →
        ((cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 → cyc.faceId = 0) ∧
        ((cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 → 1 ≤ cyc.faceId))) :
    Dcel2DFaceCyclesOk cycles (vkSsiArrangeFaces sid nFaces) := by
  have hFL := dc2_arrangeFaces_length sid nFaces
  refine ⟨hCyc0, hCycM, by omega, by omega, fun c hc => ?_, hCcwAsc, by omega, hUnbPos⟩
  obtain ⟨hor, hfid, h1, h0⟩ := hEach c hc
  refine ⟨by omega, hor, ?_, fun ho1 => ?_, fun ho0 => ?_⟩
  · rw [dc2_arrangeFaces_getElem sid nFaces hfid]
    unfold vkSsiArrangeFaceEntry; split <;> (dsimp only; omega)
  · obtain ⟨hfPos, hUnb0⟩ := h1 ho1
    rw [dc2_arrangeFaces_getElem sid nFaces hfid]
    exact ⟨by simp [vkSsiArrangeFaceEntry, show (cycles[c]'hc).faceId ≠ 0 by omega], hUnb0⟩
  · obtain ⟨hU, hH⟩ := h0 ho0
    rw [dc2_arrangeFaces_getElem sid nFaces hfid]
    refine ⟨fun hu => ?_, fun hh => ?_⟩
    · simp [vkSsiArrangeFaceEntry, hU hu]
    · simp [vkSsiArrangeFaceEntry, show (cycles[c]'hc).faceId ≠ 0 by have := hH hh; omega]

private def VkSsiBindPack (outPtr euPtr hesPtr cycPtr starsPtr facPtr
    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
    (heCap cycCap faceCap vCap hCap : Nat) (eu : Dcel2DEulerModel)
    (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel)
    (heCyc : List Nat) (mR : Mem 64) : Mem 64 → Prop :=
  VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
  VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
  VkSsiDcelEulerAt euPtr eu ⋆ VkSsiDcelHeArrayAt hesPtr hes heCap ⋆
  VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆
  VkSsiU32Slots facPtr (8 * faceCap) ⋆ VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ Eq mR

private theorem vkSsi_bind_pack_to_slots {outPtr euPtr hesPtr cycPtr starsPtr facPtr
    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {heCap cycCap faceCap vCap hCap : Nat} {eu : Dcel2DEulerModel}
    {hes : List Dcel2DHeModel} {cycles : List Dcel2DCycleModel}
    {heCyc : List Nat} {mR ml : Mem 64}
    (hI : VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
      ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu hes cycles heCyc mR ml) :
    (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
     VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
     VkSsiWordSlots euPtr 8 ⋆ VkSsiU32Slots hesPtr (8 * heCap) ⋆
     VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiU32Slots facPtr (8 * faceCap) ⋆
     VkSsiWordSlots hcPtr hCap ⋆ Eq mR) ml := by
  have h1 := vkSsiDcelEulerAt_to_slots (fperm% [VkSsiBindPack] hI)
  have h2 := vkSsiDcelHeArray_to_slots (fperm% h1)
  have h3 := vkSsiDcelCycArray_to_slots (fperm% h2)
  exact fperm% (vkSsiU64CapArray_to_slots (base := hcPtr) (fperm% h3))

private theorem vkSsi_wp_bind_write_face8 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (facPtr : BitVec 64) {fBv : BitVec 64} {sidBv : BitVec 32}
    {faceCap : Nat} {faces : List Dcel2DMergeEntryModel} {F : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hfEq : fBv.toNat = faces.length) (hfLt : faces.length < faceCap)
    (hf32 : fBv.toNat < 2 ^ 32)
    (hm : (VkSsiDcelFaceArrayAt facPtr faces faceCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelFaceArrayAt facPtr
      (faces ++ [vkSsiArrangeFaceEntry sidBv.toNat fBv.toNat]) faceCap ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var fBv, Arg.imm 32, ()) } fun p0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var facPtr, Arg.var p0.fst, ()) } fun b0 =>
       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var fBv, ()) } fun t0 =>
       Expr.store (Arg.var t0.fst) (Arg.var b0.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var fBv, Arg.imm 32, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var facPtr, Arg.var p1.fst, ()) } fun b1 =>
         Expr.group (sig := [[i32]])
           (fun _ => Blocks.cons (fun ina =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var b1.fst, Arg.imm 4, ()) } fun o1 =>
             Expr.store (Arg.var ina.fst) (Arg.var o1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var fBv, Arg.imm 32, ()) } fun p2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var facPtr, Arg.var p2.fst, ()) } fun b2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var b2.fst, Arg.imm 8, ()) } fun o2 =>
               Expr.store (t := i32) (Arg.imm 0) (Arg.var o2.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var fBv, Arg.imm 32, ()) } fun p3 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var facPtr, Arg.var p3.fst, ()) } fun b3 =>
                 Expr.group (sig := [[i32]])
                   (fun _ => Blocks.cons (fun kp =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var b3.fst, Arg.imm 12, ()) } fun o3 =>
                     Expr.store (Arg.var kp.fst) (Arg.var o3.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var fBv, Arg.imm 32, ()) } fun p4 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var facPtr, Arg.var p4.fst, ()) } fun b4 =>
                       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                                   args := (Arg.var fBv, ()) } fun t4 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var b4.fst, Arg.imm 16, ()) } fun o4 =>
                       Expr.store (Arg.var t4.fst) (Arg.var o4.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.var fBv, Arg.imm 32, ()) } fun p5 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var facPtr, Arg.var p5.fst, ()) } fun b5 =>
                         Expr.group (sig := [[i32]])
                           (fun _ => Blocks.cons (fun unb =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var b5.fst, Arg.imm 20, ()) } fun o5 =>
                             Expr.store (Arg.var unb.fst) (Arg.var o5.fst)
                              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                           args := (Arg.var fBv, Arg.imm 32, ()) } fun p6 =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var facPtr, Arg.var p6.fst, ()) } fun b6 =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var b6.fst, Arg.imm 24, ()) } fun o6 =>
                               Expr.store (t := i32) (Arg.var sidBv) (Arg.var o6.fst)
                                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                             args := (Arg.var fBv, Arg.imm 32, ()) } fun p7 =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var facPtr, Arg.var p7.fst, ()) }
                                   fun b7 =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var b7.fst, Arg.imm 28, ()) } fun o7 =>
                                 Expr.store (t := i32) (Arg.imm 0) (Arg.var o7.fst) k))) Blocks.nil)
                           (fun J5 =>
                             Expr.let_ { sig := [i64, i64],
                                         code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                         args := (Arg.var fBv, Arg.imm 0, ()) } fun b5c =>
                             Expr.jnz (Arg.var b5c.fst)
                               (Expr.jump J5.1 (Arg.imm 1, ()))
                               (Expr.jump J5.1 (Arg.imm 0, ())))))) Blocks.nil)
                   (fun J3 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                 args := (Arg.var fBv, Arg.imm 0, ()) } fun b3c =>
                     Expr.jnz (Arg.var b3c.fst)
                       (Expr.jump J3.1 (Arg.imm 0, ()))
                       (Expr.jump J3.1 (Arg.imm 1, ())))))) Blocks.nil)
           (fun J1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var fBv, Arg.imm 0, ()) } fun b1c =>
             Expr.jnz (Arg.var b1c.fst)
               (Expr.jump J1.1 (Arg.imm 0, ()))
               (Expr.jump J1.1 (Arg.imm 1, ()))))) m := by
  obtain ⟨f0, hmA⟩ := vkSsiDcelFaceArray_append_slot hfLt hm
  obtain ⟨_, _, _, _, ⟨_, hcap, hInA, _⟩, _⟩ := sep_iff.mp hmA
  have hIdx : faces.length < (faces ++ [f0]).length := by simp
  have hOld := hInA _ (List.getElem_mem hIdx)
  have hGet0 : (faces ++ [f0])[faces.length]'hIdx = f0 := by simp
  rw [hGet0] at hOld
  have hTrF : BitVec.setWidth 32 fBv = BitVec.ofNat 32 fBv.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hf32]
  have h0u : (0 : Nat) < 2 ^ 32 := by decide
  have h1u : (1 : Nat) < 2 ^ 32 := by decide
  let bIn := if fBv.toNat = 0 then 0 else 1
  let bUn := if fBv.toNat = 0 then 1 else 0
  have hbIn : bIn < 2 ^ 32 := by dsimp [bIn]; split <;> decide
  have hbUn : bUn < 2 ^ 32 := by dsimp [bUn]; split <;> decide
  let m1 : Dcel2DMergeEntryModel := ⟨fBv.toNat, f0.inA, f0.inB, f0.kept, f0.mergedFaceId,
    f0.isUnbounded, f0.surfId, f0.orientBit⟩
  let m2 : Dcel2DMergeEntryModel := ⟨fBv.toNat, bIn, f0.inB, f0.kept, f0.mergedFaceId,
    f0.isUnbounded, f0.surfId, f0.orientBit⟩
  let m3 : Dcel2DMergeEntryModel := ⟨fBv.toNat, bIn, 0, f0.kept, f0.mergedFaceId,
    f0.isUnbounded, f0.surfId, f0.orientBit⟩
  let m4 : Dcel2DMergeEntryModel := ⟨fBv.toNat, bIn, 0, bIn, f0.mergedFaceId,
    f0.isUnbounded, f0.surfId, f0.orientBit⟩
  let m5 : Dcel2DMergeEntryModel := ⟨fBv.toNat, bIn, 0, bIn, fBv.toNat,
    f0.isUnbounded, f0.surfId, f0.orientBit⟩
  let m6 : Dcel2DMergeEntryModel :=
    ⟨fBv.toNat, bIn, 0, bIn, fBv.toNat, bUn, f0.surfId, f0.orientBit⟩
  let m7 : Dcel2DMergeEntryModel :=
    ⟨fBv.toNat, bIn, 0, bIn, fBv.toNat, bUn, sidBv.toNat, f0.orientBit⟩
  let m8 : Dcel2DMergeEntryModel := ⟨fBv.toNat, bIn, 0, bIn, fBv.toNat, bUn, sidBv.toNat, 0⟩
  have hm8Eq : m8 = vkSsiArrangeFaceEntry sidBv.toNat fBv.toNat := by
    dsimp only [m8, bIn, bUn, vkSsiArrangeFaceEntry]; split
    · rename_i h0; rw [h0]
    · rfl
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_face_fld0 facPtr m1 (by omega) ⟨hf32, hOld.2⟩
    (by simp only [Arg.val, vkSsiDcelFaceU32s, m1, hfEq, hGet0, hTrF]; rfl) hmA
  intro s1 hs1
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap
  apply wp_join_group (ts := [i32]) (P := fun (v1, ()) ml => ml = s1 ∧ v1 = BitVec.ofNat 32 bIn)
  · rintro _ ⟨v1, ⟨⟩⟩ s1 ⟨rfl, rfl⟩; apply vkSsi_wp_blk
    apply vkSsi_wp_store_face_fld facPtr (fld := 1) m2 rfl (by decide) (by simp [hfEq])
      ⟨hf32, hbIn, hOld.2.2⟩ (by rw [List.getElem_set_self]; rfl) hs1
    intro s2 hs2; rw [List.set_set] at hs2
    apply vkSsi_wp_store_face_idx facPtr (fld := 2) m3 rfl (by decide) (by simp [hfEq])
      ⟨hf32, hbIn, h0u, hOld.2.2.2⟩ (by rw [List.getElem_set_self]; rfl) hs2
    intro s3 hs3; rw [List.set_set] at hs3
    apply vkSsi_wp_addr_rec32_0 (by omega) hcap
    apply wp_join_group (ts := [i32]) (P := fun (v3, ()) ml => ml = s3 ∧ v3 = BitVec.ofNat 32 bIn)
    · rintro _ ⟨v3, ⟨⟩⟩ s3 ⟨rfl, rfl⟩; apply vkSsi_wp_blk
      apply vkSsi_wp_store_face_fld facPtr (fld := 3) m4 rfl (by decide) (by simp [hfEq])
        ⟨hf32, hbIn, h0u, hbIn, hOld.2.2.2.2⟩ (by rw [List.getElem_set_self]; rfl) hs3
      intro s4 hs4; rw [List.set_set] at hs4
      apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
      apply vkSsi_wp_store_face_fld facPtr (fld := 4) m5 rfl (by decide) (by simp [hfEq])
        ⟨hf32, hbIn, h0u, hbIn, hf32, hOld.2.2.2.2.2⟩
        (by rw [List.getElem_set_self]
            simp only [Arg.val, vkSsiDcelFaceU32s, m5, m4, hTrF]; rfl) hs4
      intro s5 hs5; rw [List.set_set] at hs5
      apply vkSsi_wp_addr_rec32_0 (by omega) hcap
      apply wp_join_group (ts := [i32]) (P := fun (v5, ()) ml => ml = s5 ∧ v5 = BitVec.ofNat 32 bUn)
      · rintro _ ⟨v5, ⟨⟩⟩ s5 ⟨rfl, rfl⟩; apply vkSsi_wp_blk
        apply vkSsi_wp_store_face_fld facPtr (fld := 5) m6 rfl (by decide) (by simp [hfEq])
          ⟨hf32, hbIn, h0u, hbIn, hf32, hbUn, hOld.2.2.2.2.2.2⟩
          (by rw [List.getElem_set_self]; rfl) hs5
        intro s6 hs6; rw [List.set_set] at hs6
        apply vkSsi_wp_store_face_idx facPtr (fld := 6) m7 rfl (by decide) (by simp [hfEq])
          ⟨hf32, hbIn, h0u, hbIn, hf32, hbUn, sidBv.isLt, hOld.2.2.2.2.2.2.2⟩
          (by rw [List.getElem_set_self]
              simp only [Arg.val, vkSsiDcelFaceU32s, m7, m6, BitVec.ofNat_toNat]; rfl) hs6
        intro s7 hs7; rw [List.set_set] at hs7
        apply vkSsi_wp_store_face_idx facPtr (fld := 7) m8 rfl (by decide) (by simp [hfEq])
          ⟨hf32, hbIn, h0u, hbIn, hf32, hbUn, sidBv.isLt, h0u⟩
          (by rw [List.getElem_set_self]; rfl) hs7
        intro s8 hs8; rw [List.set_set, hfEq, hm8Eq] at hs8
        have hAppEq : (faces ++ [f0]).set faces.length
            (vkSsiArrangeFaceEntry sidBv.toNat fBv.toNat) =
            faces ++ [vkSsiArrangeFaceEntry sidBv.toNat fBv.toNat] := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          by_cases h : i = faces.length
          · subst h; rw [List.getElem_set_self]; simp
          · rw [List.getElem_set_ne (Ne.symm h), List.getElem_append_left (by simp at hi1; omega),
              List.getElem_append_left (by simp at hi1; omega)]
        rw [hAppEq] at hs8; exact hk s8 hs8
      · intro J5 hJ5; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro h0
          have hz : fBv.toNat = 0 := by have h := congrArg BitVec.toNat (dc2_eq_t h0); exact h
          apply vkSsi_wp_jump; exact hJ5 _ s5 ⟨rfl, by dsimp [Arg.val, bUn]; simp [hz]⟩
        · intro hne
          have hnz : fBv.toNat ≠ 0 := fun h0 =>
            dc2_eq_f hne (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; exact h0)
          apply vkSsi_wp_jump; exact hJ5 _ s5 ⟨rfl, by dsimp [Arg.val, bUn]; simp [hnz]⟩
    · intro J3 hJ3; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro h0
        have hz : fBv.toNat = 0 := by have h := congrArg BitVec.toNat (dc2_eq_t h0); exact h
        apply vkSsi_wp_jump; exact hJ3 _ s3 ⟨rfl, by dsimp [Arg.val, bIn]; simp [hz]⟩
      · intro hne
        have hnz : fBv.toNat ≠ 0 := fun h0 =>
          dc2_eq_f hne (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; exact h0)
        apply vkSsi_wp_jump; exact hJ3 _ s3 ⟨rfl, by dsimp [Arg.val, bIn]; simp [hnz]⟩
  · intro J1 hJ1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h0
      have hz : fBv.toNat = 0 := by have h := congrArg BitVec.toNat (dc2_eq_t h0); exact h
      apply vkSsi_wp_jump; exact hJ1 _ s1 ⟨rfl, by dsimp [Arg.val, bIn]; simp [hz]⟩
    · intro hne
      have hnz : fBv.toNat ≠ 0 := fun h0 =>
        dc2_eq_f hne (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; exact h0)
      apply vkSsi_wp_jump; exact hJ1 _ s1 ⟨rfl, by dsimp [Arg.val, bIn]; simp [hnz]⟩

private def VkSsiBindLoopInv (arcs : List VkSsiArcModel) (hes0 : List Dcel2DHeModel)
    (cyc0 : List Dcel2DCycleModel) (heCyc : List Nat) (nv nCcw _nComp cLim nCw nUnb : Nat)
    (hes : List Dcel2DHeModel) (cyc : List Dcel2DCycleModel) : Prop :=
  hes.length = hes0.length ∧ cyc.length = cyc0.length ∧
  dcel2dCountOrient (cyc.take cLim) 0 = nCw ∧
  dcel2dCountUnbCycles (cyc.take cLim) = nUnb ∧
  (∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hes.length),
    (hes[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hes[e]'h2).vTo = (hes0[e]'h1).vTo ∧
    (hes[e]'h2).twin = (hes0[e]'h1).twin ∧ (hes[e]'h2).next = (hes0[e]'h1).next ∧
    (hes[e]'h2).prev = (hes0[e]'h1).prev ∧ (hes[e]'h2).curveId = (hes0[e]'h1).curveId ∧
    (hes[e]'h2).flags = (hes0[e]'h1).flags) ∧
  VkSsiStarWiredTwinsOk hes nv (nCcw + 1) ∧
  (∀ (e : Nat) (he : e < hes.length),
    ∃ hc : heCyc.getD e cyc.length < cyc.length,
      (hes[e]'he).faceId = (cyc[heCyc.getD e cyc.length]'hc).faceId) ∧
  (∀ (i : Nat) (hi0 : i < cyc0.length) (hi : i < cyc.length),
    let c0 := cyc0[i]'hi0; let ci := cyc[i]'hi
    ci.repHe = c0.repHe ∧ ci.cycleLen = c0.cycleLen ∧ ci.orient = c0.orient ∧
    ci.heOffset = c0.heOffset ∧ ci.compId = c0.compId ∧
    ((ci.flags &&& dcel2dCycHasConicFlag) = (c0.flags &&& dcel2dCycHasConicFlag)) ∧
    (ci.orient = 1 → ci = c0) ∧
    (i ≥ cLim → ci = c0) ∧
    (i < cLim → ci.orient = 0 →
      ci.faceId < nCcw + 1 ∧ ci.enclosedFace < nCcw + 1 ∧
      vkSsiRayClimbCwRef arcs i cyc0 heCyc = some ci.faceId ∧
      ((ci.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 ∧ ci.faceId = 0 ∧ ci.enclosedFace = 0 ∨
       (ci.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∧ 1 ≤ ci.faceId ∧ 1 ≤ ci.enclosedFace ∧
         ci.enclosedFace ≠ ci.faceId ∧
         ∃ (hrep : ci.repHe < hes.length) (htw : (hes[ci.repHe]'hrep).twin < hes.length),
           (hes[(hes[ci.repHe]'hrep).twin]'htw).faceId = ci.enclosedFace)) ∧
    Dcel2DOneCycleOk hes ci)

private theorem vkSsi_bind_cw_step_inv {arcs : List VkSsiArcModel}
    {hes0 hesC hesNext : List Dcel2DHeModel} {cyc0 cycC : List Dcel2DCycleModel}
    {heCyc : List Nat} {nv nCcw nComp c nCw nUnb boundFid enclFid : Nat} {unbFlag : BitVec 32}
    (hSt3 : VkSsiStage3CyclesOk hes0 cyc0 heCyc nv nCcw nComp)
    (hInv : VkSsiBindLoopInv arcs hes0 cyc0 heCyc nv nCcw nComp c nCw nUnb hesC cycC)
    (hc : c < cycC.length) (hOri0 : (cycC[c]'hc).orient = 0)
    (hClimb : vkSsiRayClimbCwRef arcs c cycC heCyc = some boundFid)
    (hBndLt : boundFid < nCcw + 1)
    (hBranch : (boundFid = 0 ∧ enclFid = 0 ∧
        unbFlag = (cycC[c]'hc).flags ||| dcel2dCycUnboundedFlag) ∨
      (1 ≤ boundFid ∧ 1 ≤ enclFid ∧ enclFid ≠ boundFid ∧ enclFid < nCcw + 1 ∧
        unbFlag = (cycC[c]'hc).flags ∧
        ∃ (hrep : (cycC[c]'hc).repHe < hesC.length)
          (htw : (hesC[(cycC[c]'hc).repHe]'hrep).twin < hesC.length),
          (hesC[(hesC[(cycC[c]'hc).repHe]'hrep).twin]'htw).faceId = enclFid))
    (hhesNL : hesNext.length = hesC.length)
    (hPaint : ∀ (e : Nat) (he : e < hesC.length) (he' : e < hesNext.length),
      if heCyc.getD e cycC.length = c then
        hesNext[e]'he' = { hesC[e]'he with faceId := boundFid }
      else hesNext[e]'he' = hesC[e]'he) :
    let cycNext := cycC.set c { cycC[c]'hc with
      faceId := boundFid, enclosedFace := enclFid, flags := unbFlag }
    let nUnbNext := if boundFid = 0 then nUnb + 1 else nUnb
    VkSsiBindLoopInv arcs hes0 cyc0 heCyc nv nCcw nComp (c + 1) (nCw + 1) nUnbNext
      hesNext cycNext := by
  dsimp only
  rcases hSt3 with ⟨_, _, _, _, _, _, _, _, _, _, _, hWired0, _, _, _, hSt3He, hSt3Per, _, _⟩
  rcases hInv with ⟨hhesCL, hcycCL, hCnt0, hCntU, hPresC, hWiredC, hHeF, hPerC⟩
  have hClim0 : vkSsiRayClimbCwRef arcs c cyc0 heCyc = some boundFid := by
    rw [← hClimb]
    exact (vkSsi_stage4_ray_climb_invar hcycCL (fun i h1 h2 =>
      let h := hPerC i h1 h2
      ⟨h.2.2.1, fun ho => by rw [h.2.2.2.2.2.2.1 (by rw [h.2.2.1]; exact ho)]⟩) c).symm
  have hSameBase : ∀ (e : Nat) (he : e < hesC.length) (he' : e < hesNext.length),
      (hesNext[e]'he').vFrom = (hesC[e]'he).vFrom ∧ (hesNext[e]'he').vTo = (hesC[e]'he).vTo ∧
      (hesNext[e]'he').twin = (hesC[e]'he).twin ∧ (hesNext[e]'he').next = (hesC[e]'he).next ∧
      (hesNext[e]'he').prev = (hesC[e]'he).prev ∧ (hesNext[e]'he').curveId = (hesC[e]'he).curveId ∧
      (hesNext[e]'he').flags = (hesC[e]'he).flags := by
    intro e he he'; have hp := hPaint e he he'
    by_cases h : heCyc.getD e cycC.length = c
    · simp only [h, ↓reduceIte] at hp; rw [hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h, ↓reduceIte] at hp; rw [hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPresN : ∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hesNext.length),
      (hesNext[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hesNext[e]'h2).vTo = (hes0[e]'h1).vTo ∧
      (hesNext[e]'h2).twin = (hes0[e]'h1).twin ∧ (hesNext[e]'h2).next = (hes0[e]'h1).next ∧
      (hesNext[e]'h2).prev = (hes0[e]'h1).prev ∧ (hesNext[e]'h2).curveId = (hes0[e]'h1).curveId ∧
      (hesNext[e]'h2).flags = (hes0[e]'h1).flags := fun e h1 h2 => by
    have a := hSameBase e (by omega) h2; have b := hPresC e h1 (by omega)
    exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, a.2.2.2.1.trans b.2.2.2.1,
      a.2.2.2.2.1.trans b.2.2.2.2.1, a.2.2.2.2.2.1.trans b.2.2.2.2.2.1,
      a.2.2.2.2.2.2.trans b.2.2.2.2.2.2⟩
  have hCycAtC := hPerC c (by omega) hc
  have hC0Eq : cycC[c]'hc = cyc0[c]'(by omega) := hCycAtC.2.2.2.2.2.2.2.1 (Nat.le_refl _)
  have hUnb0C : ((cycC[c]'hc).flags &&& dcel2dCycUnboundedFlag) = 0#32 := by
    rw [hC0Eq]; exact (hSt3Per c (by omega)).2.2.2.1
  let newC := { cycC[c]'hc with faceId := boundFid, enclosedFace := enclFid, flags := unbFlag }
  let cycNext := cycC.set c newC
  have hTakeC : cycNext.take c = cycC.take c := by
    apply List.ext_getElem (by simp [cycNext])
    intro i hi1 hi2; simp only [List.getElem_take]
    have hlt : i < c := (Nat.lt_min.mp (by simpa [List.length_take, cycNext] using hi1)).1
    dsimp only [cycNext]; exact List.getElem_set_ne (Nat.ne_of_gt hlt) _
  have hCnt0' : dcel2dCountOrient (cycNext.take (c + 1)) 0 = nCw + 1 := by
    rw [dc2_countOrient_take_succ cycNext (by simp [cycNext]; exact hc) 0, hTakeC, hCnt0]
    simp [cycNext, newC, hOri0]
  have hCntU' : dcel2dCountUnbCycles (cycNext.take (c + 1)) =
      if boundFid = 0 then nUnb + 1 else nUnb := by
    rw [dc2_countUnb_take_succ cycNext (by simp [cycNext]; exact hc), hTakeC, hCntU]
    simp only [cycNext, List.getElem_set_self, newC]
    rcases hBranch with ⟨h0, _, rfl⟩ | ⟨hPos, _, _, _, rfl, _⟩
    · have hb := dc2_or2_bit_props (cycC[c]'hc).flags
      simp [h0, dcel2dCycUnboundedFlag, hb.2]
    · simp [show boundFid ≠ 0 by omega, hUnb0C]
  -- Prove orbit invariance of heCyc[e] = c under next & prev (via Stage-3 cycles)
  have hSameOrb : ∀ (e : Nat) (he : e < hesC.length),
      heCyc.getD (hesC[e]'he).next cycC.length = heCyc.getD e cycC.length ∧
      heCyc.getD (hesC[e]'he).prev cycC.length = heCyc.getD e cycC.length := by
    intro e he
    have he0 : e < hes0.length := by omega
    obtain ⟨hcE, _, s, hs, hIt⟩ := hSt3He e he0
    have hPerE := hSt3Per _ hcE
    have hOneE := hPerE.2.2.2.2.2.2.1
    have hMemb := hPerE.2.2.2.2.2.2.2
    have hEqCyc : heCyc.getD e cycC.length = heCyc.getD e cyc0.length := by rw [hcycCL]
    have hNx0 : (hesC[e]'he).next = (hes0[e]'he0).next := (hPresC e he0 he).2.2.2.1
    have hPr0 : (hesC[e]'he).prev = (hes0[e]'he0).prev := (hPresC e he0 he).2.2.2.2.1
    have hNxStep : (hes0[e]'he0).next =
        dcel2dNextIter hes0 (s + 1) (cyc0[heCyc.getD e cyc0.length]'hcE).repHe := by
      rw [dc2_nextIter_step, hIt, dc2_getD_eq hes0 he0]
    have hNxMem : heCyc.getD (hes0[e]'he0).next cyc0.length = heCyc.getD e cyc0.length := by
      rw [hNxStep]
      by_cases h1 : s + 1 < (cyc0[heCyc.getD e cyc0.length]'hcE).cycleLen
      · exact hMemb (s + 1) h1
      · have hsEq : s + 1 = (cyc0[heCyc.getD e cyc0.length]'hcE).cycleLen := by omega
        rw [hsEq, hOneE.2.2.2.2.2.1]; exact hMemb 0 (by have := hOneE.2.1; omega)
    have hPrMem : heCyc.getD (hes0[e]'he0).prev cyc0.length = heCyc.getD e cyc0.length := by
      obtain ⟨_, _, _, _, _, _, _, succ, succInv, hSB, hIB, hIS, hSI, hFor0⟩ := hWired0
      have hBij := vkSsi_star_wiring_next_prev_bijection (nHe := hes0.length)
        (fun x => (hes0.getD x default).twin) succ succInv
        (fun x hx => let ⟨htw, _, _, _, hinv, _⟩ := (hFor0 x hx).2.2.2.2.2
          by rw [dc2_getD_eq hes0 hx, dc2_getD_eq hes0 htw]; exact hinv)
        hSB
        (fun x hx => let ⟨htw, _⟩ := (hFor0 x hx).2.2.2.2.2; by rw [dc2_getD_eq hes0 hx]; exact htw)
        hIS hSI
      obtain ⟨_, _, hpr0, _, _, _, _, _, _, hPrEq0, _, _⟩ := (hFor0 e he0).2.2.2.2.2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hPrNxEq0, _⟩ := (hFor0 _ hpr0).2.2.2.2.2
      have hPrNx : (hes0[(hes0[e]'he0).prev]'hpr0).next = e := by
        rw [hPrNxEq0, ← dc2_getD_eq hes0 hpr0, hPrEq0]; exact hBij.1 e he0
      obtain ⟨hcP, _, sP, hsP, hItP⟩ := hSt3He _ hpr0
      have hPerP := hSt3Per _ hcP
      have hOneP := hPerP.2.2.2.2.2.2.1
      have hMembP := hPerP.2.2.2.2.2.2.2
      have hStepP : e = dcel2dNextIter hes0 (sP + 1)
          (cyc0[heCyc.getD (hes0[e]'he0).prev cyc0.length]'hcP).repHe := by
        rw [dc2_nextIter_step, hItP, dc2_getD_eq hes0 hpr0, hPrNx]
      have hEqP : heCyc.getD e cyc0.length = heCyc.getD (dcel2dNextIter hes0 (sP + 1)
          (cyc0[heCyc.getD (hes0[e]'he0).prev cyc0.length]'hcP).repHe) cyc0.length :=
        congrArg (fun x => heCyc.getD x cyc0.length) hStepP
      rw [hEqP]
      by_cases h1 : sP + 1 < (cyc0[heCyc.getD (hes0[e]'he0).prev cyc0.length]'hcP).cycleLen
      · exact (hMembP (sP + 1) h1).symm
      · have hsEq : sP + 1 =
            (cyc0[heCyc.getD (hes0[e]'he0).prev cyc0.length]'hcP).cycleLen := by omega
        rw [hsEq, hOneP.2.2.2.2.2.1]; exact (hMembP 0 (by have := hOneP.2.1; omega)).symm
    exact ⟨by rw [hNx0, hcycCL]; exact hNxMem, by rw [hPr0, hcycCL]; exact hPrMem⟩
  have hWiredN : VkSsiStarWiredTwinsOk hesNext nv (nCcw + 1) := by
    obtain ⟨h0, hM, hEv, hv0, hvM, hf0, hfM, succ, succInv, hSB, hIB, hIS, hSI, hFor⟩ := hWiredC
    refine ⟨by omega, by omega, by omega, hv0, hvM, hf0, hfM, succ, succInv,
      fun e he => by rw [hhesNL]; exact hSB e (by omega),
      fun e he => by rw [hhesNL]; exact hIB e (by omega),
      fun e he => hIS e (by omega), fun e he => hSI e (by omega), fun e he' => ?_⟩
    have he : e < hesC.length := by omega
    have hfe := hFor e he; have hsb := hSameBase e he he'
    obtain ⟨htw, hnx, hpr, htwNe, htwInv, htwVf, htwVt, htwC, htwFl, hPrEq, hNxEq,
      hnxNe, hprNe, hnxVf, hnxF, hprF⟩ := hfe.2.2.2.2.2
    have htw' : (hesNext[e]'he').twin < hesNext.length := by rw [hsb.2.2.1, hhesNL]; exact htw
    have hnx' : (hesNext[e]'he').next < hesNext.length := by rw [hsb.2.2.2.1, hhesNL]; exact hnx
    have hpr' : (hesNext[e]'he').prev < hesNext.length := by rw [hsb.2.2.2.2.1, hhesNL]; exact hpr
    have hFIdB : (hesNext[e]'he').faceId < nCcw + 1 := by
      have hp := hPaint e he he'
      by_cases h : heCyc.getD e cycC.length = c
      · simp only [h, ↓reduceIte] at hp; rw [hp]; exact hBndLt
      · simp only [h, ↓reduceIte] at hp; rw [hp]; exact hfe.2.2.2.1
    have hFIdSame : ∀ (x : Nat) (hx : x < hesC.length) (hx' : x < hesNext.length),
        heCyc.getD x cycC.length = heCyc.getD e cycC.length →
        (hesC[x]'hx).faceId = (hesC[e]'he).faceId →
        (hesNext[x]'hx').faceId = (hesNext[e]'he').faceId := by
      intro x hx hx' hEqC hfeq
      have hpx := hPaint x hx hx'; have hpe := hPaint e he he'
      rw [hEqC] at hpx
      by_cases h : heCyc.getD e cycC.length = c
      · simp only [h, ↓reduceIte] at hpx hpe; rw [hpx, hpe]
      · simp only [h, ↓reduceIte] at hpx hpe; rw [hpx, hpe]; exact hfeq
    refine ⟨by rw [hsb.1]; exact hfe.1, by rw [hsb.2.1]; exact hfe.2.1,
      by rw [hsb.1, hsb.2.1]; exact hfe.2.2.1, hFIdB,
      by rw [hsb.2.2.2.2.2.2]; exact hfe.2.2.2.2.1, htw', hnx', hpr',
      by rw [hsb.2.2.1]; exact htwNe,
      by simp only [hsb.2.2.1]; rw [(hSameBase _ htw (by omega)).2.2.1]; exact htwInv,
      by simp only [hsb.2.2.1, hsb.2.1]; rw [(hSameBase _ htw (by omega)).1]; exact htwVf,
      by simp only [hsb.2.2.1, hsb.1]; rw [(hSameBase _ htw (by omega)).2.1]; exact htwVt,
      by simp only [hsb.2.2.1, hsb.2.2.2.2.2.1]
         rw [(hSameBase _ htw (by omega)).2.2.2.2.2.1]; exact htwC,
      by simp only [hsb.2.2.1, hsb.2.2.2.2.2.2]
         rw [(hSameBase _ htw (by omega)).2.2.2.2.2.2]; exact htwFl,
      by rw [hsb.2.2.2.2.1, hPrEq, dc2_getD_eq hesNext (by rw [hhesNL]; exact hSB e he),
          dc2_getD_eq hesC (hSB e he),
          (hSameBase _ (hSB e he) (by rw [hhesNL]; exact hSB e he)).2.2.1],
      by rw [hsb.2.2.2.1, hsb.2.2.1]; exact hNxEq,
      by rw [hsb.2.2.2.1]; exact hnxNe, by rw [hsb.2.2.2.2.1]; exact hprNe,
      by simp only [hsb.2.2.2.1, hsb.2.1]; rw [(hSameBase _ hnx (by omega)).1]; exact hnxVf,
      by simp only [hsb.2.2.2.1]; exact hFIdSame _ hnx (by omega) (hSameOrb e he).1 hnxF,
      by simp only [hsb.2.2.2.2.1]; exact hFIdSame _ hpr (by omega) (hSameOrb e he).2 hprF⟩
  have hNxCongr := dc2_nextIter_congr hhesNL (fun e h1 h2 => (hSameBase e h1 h2).2.2.2.1)
  have hConicCongr := dc2_hasConic_congr hhesNL
    (fun e h1 h2 => ⟨(hSameBase e h1 h2).2.2.2.1, (hSameBase e h1 h2).2.2.2.2.2.2⟩)
  refine ⟨by omega, by simp [hcycCL], hCnt0', hCntU', hPresN, hWiredN,
    fun e he' => ?_, fun i hi0 hi => ?_⟩
  · have he : e < hesC.length := by omega
    obtain ⟨hcE, hF⟩ := hHeF e he
    have hcE' : heCyc.getD e cycNext.length < cycNext.length := by simpa [cycNext] using hcE
    refine ⟨hcE', ?_⟩
    have hp := hPaint e he he'
    by_cases hEc : heCyc.getD e cycC.length = c
    · simp only [hEc, ↓reduceIte] at hp; rw [hp]
      have hEc' : heCyc.getD e cycNext.length = c := by simpa [cycNext] using hEc
      simp only [hEc', cycNext, List.getElem_set_self, newC]
    · simp only [hEc, ↓reduceIte] at hp; rw [hp, hF]
      have hNe' : heCyc.getD e cycNext.length ≠ c := by simpa [cycNext] using hEc
      rw [List.getElem_set_ne (Ne.symm hNe')]; simp only [cycNext, List.length_set]
  · by_cases hic : i = c
    · subst hic
      simp only [List.getElem_set_self]
      have hOld := hPerC i hi0 hc
      have hFl1 : (unbFlag &&& dcel2dCycHasConicFlag) =
          ((cyc0[i]'hi0).flags &&& dcel2dCycHasConicFlag) := by
        rcases hBranch with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl, _⟩
        · dsimp only [dcel2dCycUnboundedFlag, dcel2dCycHasConicFlag]
          rw [(dc2_or2_bit_props _).1]; exact hOld.2.2.2.2.2.1
        · exact hOld.2.2.2.2.2.1
      have hOneOld := hOld.2.2.2.2.2.2.2.2.2
      have hOneB : ∀ s, s < (cycC[i]'hc).cycleLen →
          dcel2dNextIter hesC s (cycC[i]'hc).repHe < hesC.length :=
        fun s hs => (hOneOld.2.2.2.2.1 s hs).1
      have hOneN : Dcel2DOneCycleOk hesNext newC := by
        dsimp only [newC]
        refine ⟨by rw [hhesNL]; exact hOneOld.1, hOneOld.2.1, by rw [hhesNL]; exact hOneOld.2.2.1,
          hOneOld.2.2.2.1, fun s hs => ?_, ?_, ?_, ?_⟩
        · dsimp only [newC] at hs
          have hS := hOneOld.2.2.2.2.1 s hs
          have hItEq := hNxCongr s _ (fun j hj => hOneB j (by omega))
          have hcur' : dcel2dNextIter hesC s (cycC[i]'hc).repHe < hesNext.length := by omega
          have hMem0 := (hSt3Per i hi0).2.2.2.2.2.2.2 s (by rw [← hOld.2.1]; exact hs)
          have hIt0 : dcel2dNextIter hesC s (cycC[i]'hc).repHe =
              dcel2dNextIter hes0 s (cyc0[i]'hi0).repHe := by
            rw [hOld.1]
            exact dc2_nextIter_congr hhesCL (fun x h1 h2 => (hPresC x h1 h2).2.2.2.1) s _
              (fun j hj => ((hSt3Per i hi0).2.2.2.2.2.2.1.2.2.2.2.1 j
                (by rw [← hOld.2.1]; omega)).1)
          have hIsC : heCyc.getD (dcel2dNextIter hesC s (cycC[i]'hc).repHe) cycC.length = i := by
            rw [hIt0, hcycCL]; exact hMem0
          have hp := hPaint _ hS.1 hcur'
          simp only [hIsC, ↓reduceIte] at hp
          dsimp only; rw [hItEq, dc2_getD_eq hesNext hcur', hp]
          refine ⟨hcur', rfl, hS.2.2.1, by rw [← dc2_getD_eq hesC hS.1]; exact hS.2.2.2.1,
            by rw [← dc2_getD_eq hesC hS.1, hhesNL]; exact hS.2.2.2.2⟩
        · rw [hNxCongr _ _ hOneB]; exact hOneOld.2.2.2.2.2.1
        · intro h2; rw [hConicCongr _ _ hOneB]; exact hOneOld.2.2.2.2.2.2.1 h2
        · rw [hConicCongr _ _ hOneB, hFl1, ← hOld.2.2.2.2.2.1]; exact hOneOld.2.2.2.2.2.2.2
      refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1, hFl1,
        (fun ho1 => by rw [hOri0] at ho1; cases ho1), (fun hge => by omega), (fun _ _ => ?_),
        hOneN⟩
      refine ⟨hBndLt, ?_, hClim0, ?_⟩
      · rcases hBranch with ⟨_, rfl, _⟩ | ⟨_, _, _, hEnclLt, _, _⟩
        · omega
        · exact hEnclLt
      · rcases hBranch with ⟨rfl, rfl, rfl⟩ | ⟨hBPos, hEPos, hNe, _, rfl, hrep, htw, hTwF⟩
        · left; have hb := dc2_or2_bit_props (cycC[i]'hc).flags
          exact ⟨by simp [dcel2dCycUnboundedFlag, hb.2], rfl, rfl⟩
        · right
          have hrep' : (cycC[i]'hc).repHe < hesNext.length := by omega
          have htw' : (hesNext[(cycC[i]'hc).repHe]'hrep').twin < hesNext.length := by
            rw [(hSameBase _ hrep hrep').2.2.1, hhesNL]; exact htw
          have hTwNeC : heCyc.getD (hesC[(cycC[i]'hc).repHe]'hrep).twin cycC.length ≠ i := by
            intro hEq
            obtain ⟨hcTw, hFTw⟩ := hHeF _ htw
            rw [← dc2_getD_eq cycC hcTw, hEq, dc2_getD_eq cycC hc] at hFTw
            have hF0 : (cycC[i]'hc).faceId = 0 := by
              rw [hC0Eq]; exact ((hSt3Per i hi0).2.2.2.2.2.1 (by rw [← hOld.2.2.1]; exact hOri0)).1
            omega
          have hpTw := hPaint _ htw (by omega)
          simp only [hTwNeC, ↓reduceIte] at hpTw
          refine ⟨hUnb0C, hBPos, hEPos, hNe, hrep', htw', ?_⟩
          simp only [(hSameBase _ hrep hrep').2.2.1]; rw [hpTw]; exact hTwF
    · have hiC : i < cycC.length := by simp at hi; exact hi
      have hOld := hPerC i hi0 hiC
      dsimp only [cycNext]; rw [List.getElem_set_ne (Ne.symm hic)]
      have hOneOld := hOld.2.2.2.2.2.2.2.2.2
      have hOneB : ∀ s, s < (cycC[i]'hiC).cycleLen →
          dcel2dNextIter hesC s (cycC[i]'hiC).repHe < hesC.length :=
        fun s hs => (hOneOld.2.2.2.2.1 s hs).1
      have hOneN : Dcel2DOneCycleOk hesNext (cycC[i]'hiC) := by
        refine ⟨by rw [hhesNL]; exact hOneOld.1, hOneOld.2.1, by rw [hhesNL]; exact hOneOld.2.2.1,
          hOneOld.2.2.2.1, fun s hs => ?_, ?_, ?_, ?_⟩
        · have hS := hOneOld.2.2.2.2.1 s hs
          have hItEq := hNxCongr s _ (fun j hj => hOneB j (by omega))
          have hcur' : dcel2dNextIter hesC s (cycC[i]'hiC).repHe < hesNext.length := by omega
          have hMem0 := (hSt3Per i hi0).2.2.2.2.2.2.2 s (by rw [← hOld.2.1]; exact hs)
          have hIt0 : dcel2dNextIter hesC s (cycC[i]'hiC).repHe =
              dcel2dNextIter hes0 s (cyc0[i]'hi0).repHe := by
            rw [hOld.1]
            exact dc2_nextIter_congr hhesCL (fun x h1 h2 => (hPresC x h1 h2).2.2.2.1) s _
              (fun j hj =>
                ((hSt3Per i hi0).2.2.2.2.2.2.1.2.2.2.2.1 j (by rw [← hOld.2.1]; omega)).1)
          have hNeC : heCyc.getD (dcel2dNextIter hesC s (cycC[i]'hiC).repHe) cycC.length ≠ c := by
            rw [hIt0, hcycCL, hMem0]; exact hic
          have hp := hPaint _ hS.1 hcur'
          simp only [hNeC, ↓reduceIte] at hp
          dsimp only; rw [hItEq, dc2_getD_eq hesNext hcur', hp, ← dc2_getD_eq hesC hS.1]
          exact ⟨hcur', hS.2.1, hS.2.2.1, hS.2.2.2.1, by rw [hhesNL]; exact hS.2.2.2.2⟩
        · rw [hNxCongr _ _ hOneB]; exact hOneOld.2.2.2.2.2.1
        · intro h2; rw [hConicCongr _ _ hOneB]; exact hOneOld.2.2.2.2.2.2.1 h2
        · rw [hConicCongr _ _ hOneB]; exact hOneOld.2.2.2.2.2.2.2
      refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1, hOld.2.2.2.2.2.1,
        hOld.2.2.2.2.2.2.1, fun hge => hOld.2.2.2.2.2.2.2.1 (by omega), fun hlt ho0 => ?_, hOneN⟩
      obtain ⟨hf, henc, hcl, hbr⟩ := hOld.2.2.2.2.2.2.2.2.1 (by omega) ho0
      refine ⟨hf, henc, hcl, ?_⟩
      rcases hbr with hU | ⟨hUnb, hFPos, hEPos, hNe, hrep, htw, hTwF⟩
      · exact Or.inl hU
      · right
        have hrep' : (cycC[i]'hiC).repHe < hesNext.length := by omega
        have htw' : (hesNext[(cycC[i]'hiC).repHe]'hrep').twin < hesNext.length := by
          rw [(hSameBase _ hrep hrep').2.2.1, hhesNL]; exact htw
        have hTwNeC : heCyc.getD (hesC[(cycC[i]'hiC).repHe]'hrep).twin cycC.length ≠ c := by
          intro hEq
          obtain ⟨hcTw, hFTw⟩ := hHeF _ htw
          rw [← dc2_getD_eq cycC hcTw, hEq, dc2_getD_eq cycC hc] at hFTw
          have hF0 : (cycC[c]'hc).faceId = 0 := by
            rw [hC0Eq]
            exact ((hSt3Per c (by omega)).2.2.2.2.2.1 (by rw [← hCycAtC.2.2.1]; exact hOri0)).1
          omega
        have hpTw := hPaint _ htw (by omega)
        simp only [hTwNeC, ↓reduceIte] at hpTw
        exact ⟨hUnb, hFPos, hEPos, hNe, hrep', htw',
          by simp only [(hSameBase _ hrep hrep').2.2.1]; rw [hpTw]; exact hTwF⟩

private theorem vkSsi_bind_stage4_finish {arcs : List VkSsiArcModel}
    {hes0 hes : List Dcel2DHeModel} {cyc0 cyc : List Dcel2DCycleModel} {heCyc : List Nat}
    {eu0 : Dcel2DEulerModel} {nCcw nCw nUnb sid : Nat}
    (hSt3 : VkSsiStage3CyclesOk hes0 cyc0 heCyc eu0.nVerts nCcw eu0.nComponents)
    (hInv : VkSsiBindLoopInv arcs hes0 cyc0 heCyc eu0.nVerts nCcw eu0.nComponents
      cyc0.length nCw nUnb hes cyc)
    (hEuHe : eu0.nHe = hes0.length) (hEuCyc : cyc0.length = eu0.nCycles)
    (hNaEq : hes0.length = 2 * arcs.length)
    (hCwEq : nCw = eu0.nComponents) (hUnbPos : 0 < nUnb)
    (hEuler : eu0.nVerts + (nCcw + 1) = 1 + eu0.nComponents + arcs.length)
    (hCycCnt : cyc0.length = nCcw + eu0.nComponents) :
    let eu' := { eu0 with nFaces := nCcw + 1 }
    let faces := vkSsiArrangeFaces sid (nCcw + 1)
    VkSsiStarWiredTwinsOk hes eu'.nVerts eu'.nFaces ∧
    Dcel2DCyclesOk hes cyc eu'.nFaces eu'.nComponents ∧
    Dcel2DEulerOk eu' cyc ∧
    Dcel2DCoplanarMergeOk faces hes 0 ∧
    Dcel2DFaceCyclesOk cyc faces ∧
    (∀ (c : Nat) (hc : c < cyc.length), (cyc[c]'hc).orient = 0 →
      vkSsiRayClimbCwRef arcs c cyc0 heCyc = some (cyc[c]'hc).faceId ∧
      vkSsiRayClimbCwRef arcs c cyc heCyc = some (cyc[c]'hc).faceId) := by
  dsimp only
  rcases hSt3 with ⟨hnvLo, hnvHi, hHeLo, hHeHi, hHeEv, hhcL, hCycPos, hCycHi, hCcwHi,
    hCmpLo, hCmpHi, hWired0, hNoSeam0, hSum0, hCnt10, hSt3He, hSt3Per, hAsc0, hCcwAsc0⟩
  rcases hInv with ⟨hhesL, hcycL, hCnt0, hCntU, hPres, hWired, hHeF, hPer⟩
  have hTakeAll : cyc.take cyc0.length = cyc := by rw [← hcycL, List.take_length]
  rw [hTakeAll] at hCnt0 hCntU
  have hCnt1 : dcel2dCountOrient cyc 1 = nCcw := by
    rw [dc2_countOrient_congr hcycL (fun i h1 h2 => (hPer i h1 h2).2.2.1)]; exact hCnt10
  have hSum : dcel2dCycleLenSum cyc = hes.length := by
    rw [dc2_cycleLenSum_congr hcycL (fun i h1 h2 => (hPer i h1 h2).2.1), hSum0, ← hhesL]
  have hNoSeam : ∀ (e : Nat) (he : e < hes.length),
      ((hes[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32 := by
    intro e he; rw [(hPres e (by omega) he).2.2.2.2.2.2]; exact hNoSeam0 e (by omega)
  have hCcwAsc : ∀ (c1 c2 : Nat) (h1 : c1 < cyc.length) (h2 : c2 < cyc.length),
      c1 < c2 → (cyc[c1]'h1).orient = 1 → (cyc[c2]'h2).orient = 1 →
      (cyc[c1]'h1).faceId < (cyc[c2]'h2).faceId := by
    intro c1 c2 h1 h2 hlt ho1 ho2
    have p1 := hPer c1 (by omega) h1; have p2 := hPer c2 (by omega) h2
    rw [p1.2.2.2.2.2.2.1 ho1, p2.2.2.2.2.2.2.1 ho2]
    exact hCcwAsc0 c1 c2 (by omega) (by omega) hlt (by rw [← p1.2.2.1]; exact ho1)
      (by rw [← p2.2.2.1]; exact ho2)
  have hCyclesOk : Dcel2DCyclesOk hes cyc (nCcw + 1) eu0.nComponents := by
    refine ⟨by omega, by unfold dcel2dMaxCount vkSsiMaxArcs at *; omega, by omega, by omega,
      by omega, by omega, hCmpLo, by unfold dcel2dMaxCount vkSsiMaxVerts at *; omega, hSum,
      fun c hc => ?_, fun c hc => ?_⟩
    · have hc0 : c < cyc0.length := by omega
      have hp := hPer c hc0 hc; have h0 := hSt3Per c hc0
      have hTakeLen : dcel2dCycleLenSum (cyc.take c) = dcel2dCycleLenSum (cyc0.take c) :=
        dc2_cycleLenSum_congr (by simp [hcycL])
          (fun i h1 h2 => by simp only [List.getElem_take]; exact (hPer i (by simp at h1; omega)
            (by simp at h2; omega)).2.1)
      have hOffEq : (cyc[c]'hc).heOffset = dcel2dCycleLenSum (cyc.take c) := by
        rw [hp.2.2.2.1, hTakeLen]; exact h0.2.2.1
      by_cases hor : (cyc[c]'hc).orient = 1
      · have hEq0 := hp.2.2.2.2.2.2.1 hor
        have h1 := h0.2.2.2.2.1 (by rw [← hp.2.2.1]; exact hor)
        refine ⟨by rw [hEq0]; omega, by rw [hp.2.2.2.2.1]; exact h0.2.1, hOffEq,
          Or.inl ⟨hor, by rw [hEq0]; exact h1.2.2, by rw [hEq0]; exact h0.2.2.2.1⟩,
          hp.2.2.2.2.2.2.2.2.2⟩
      · have ho0 : (cyc[c]'hc).orient = 0 := by have := h0.1; rw [← hp.2.2.1] at this; omega
        obtain ⟨hf, henc, _, hbr⟩ := hp.2.2.2.2.2.2.2.2.1 hc0 ho0
        refine ⟨hf, by rw [hp.2.2.2.2.1]; exact h0.2.1, hOffEq, Or.inr ⟨ho0, henc, ?_⟩,
          hp.2.2.2.2.2.2.2.2.2⟩
        rcases hbr with ⟨hU, hF0, hE0⟩ | ⟨hUnb, _, _, hNe, hrep, htw, hTwF⟩
        · exact Or.inl ⟨hU, by omega⟩
        · exact Or.inr ⟨hUnb, hNe, hrep, htw, hTwF⟩
    · have p1 := hPer c (by omega) (Nat.lt_of_succ_lt hc)
      have p2 := hPer (c + 1) (by omega) hc
      rw [p1.1, p2.1]; exact hAsc0 c (by omega)
  have hEulerOk : Dcel2DEulerOk { eu0 with nFaces := nCcw + 1 } cyc := by
    dsimp only [Dcel2DEulerOk]
    refine ⟨by omega, by unfold dcel2dMaxCount vkSsiMaxVerts at *; omega,
      by omega, by unfold dcel2dMaxCount vkSsiMaxArcs at *; omega, by omega,
      by omega, by omega, hCmpLo, hCmpHi, by omega, by omega, by omega,
      fun c hc => ?_, by omega, by omega⟩
    have hp := hPer c (by omega) hc; have h0 := hSt3Per c (by omega)
    exact ⟨(hCyclesOk.2.2.2.2.2.2.2.2.2.1 c hc).1,
      by rw [hp.2.2.2.2.1]; exact h0.2.1, by rw [hp.2.2.1]; exact h0.1⟩
  have hMergeOk := vkSsi_bind_coplanar_merge_ok (sid := sid) hWired hNoSeam
  have hFaceCycOk := vkSsi_bind_faceCycles_ok (nFaces := nCcw + 1) (sid := sid)
    (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hCcwAsc (fun c hc => by
      have hc0 : c < cyc0.length := by omega
      have hp := hPer c hc0 hc; have h0 := hSt3Per c hc0
      refine ⟨by rw [hp.2.2.1]; exact h0.1, (hCyclesOk.2.2.2.2.2.2.2.2.2.1 c hc).1,
        fun ho1 => ?_, fun ho0 => ?_⟩
      · have hEq0 := hp.2.2.2.2.2.2.1 ho1
        have h1 := h0.2.2.2.2.1 (by rw [← hp.2.2.1]; exact ho1)
        exact ⟨by rw [hEq0]; exact h1.1, by rw [hEq0]; exact h0.2.2.2.1⟩
      · obtain ⟨_, _, _, hbr⟩ := hp.2.2.2.2.2.2.2.2.1 hc0 ho0
        rcases hbr with ⟨hU, hF0, _⟩ | ⟨hUnb, hFPos, _, _, _, _, _⟩
        · exact ⟨fun _ => hF0, fun hc => absurd hc hU⟩
        · exact ⟨fun hc => absurd hUnb hc, fun _ => hFPos⟩)
  refine ⟨hWired, hCyclesOk, hEulerOk, hMergeOk, hFaceCycOk, fun c hc ho0 => ?_⟩
  have hc0 : c < cyc0.length := by omega
  have hClim0 := (hPer c hc0 hc).2.2.2.2.2.2.2.2.1 hc0 ho0 |>.2.2.1
  have hInvar := vkSsi_stage4_ray_climb_invar (arcs := arcs) (heCyc := heCyc) hcycL
    (fun i h1 h2 => let h := hPer i h1 h2
      ⟨h.2.2.1, fun ho => by rw [h.2.2.2.2.2.2.1 (by rw [h.2.2.1]; exact ho)]⟩) c
  exact ⟨hClim0, by rw [hInvar]; exact hClim0⟩

/-! ## 2. `brep_vkssi_dcel_bind_holes` Tier-1 WP Proof (fn 23b, EXPORT) -/

private theorem vkSsi_bind_ori1_step_inv {arcs : List VkSsiArcModel}
    {hes0 hesC : List Dcel2DHeModel} {cyc0 cycC : List Dcel2DCycleModel} {heCyc : List Nat}
    {nv nCcw nComp c nCw nUnb : Nat}
    (hSt3 : VkSsiStage3CyclesOk hes0 cyc0 heCyc nv nCcw nComp)
    (hInv : VkSsiBindLoopInv arcs hes0 cyc0 heCyc nv nCcw nComp c nCw nUnb hesC cycC)
    (hc : c < cyc0.length) (hcC : c < cycC.length) (hOri1 : (cycC[c]'hcC).orient = 1) :
    VkSsiBindLoopInv arcs hes0 cyc0 heCyc nv nCcw nComp (c + 1) nCw nUnb hesC cycC := by
  have hSt3Per := hSt3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUnb0 : ((cycC[c]'hcC).flags &&& dcel2dCycUnboundedFlag) = 0#32 := by
    have hp := hInv.2.2.2.2.2.2.2 c hc hcC
    rw [hp.2.2.2.2.2.2.1 hOri1]; exact (hSt3Per c hc).2.2.2.1
  rcases hInv with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  refine ⟨a1, a2, ?_, ?_, a5, a6, a7, fun i hi0 hi => ?_⟩
  · rw [dc2_countOrient_take_succ cycC hcC 0, a3]; simp [hOri1]
  · rw [dc2_countUnb_take_succ cycC hcC, a4]; simp [hUnb0]
  · have hp := a8 i hi0 hi
    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, fun hge => hp.2.2.2.2.2.2.2.1 (by omega), fun hlt ho0 => ?_,
      hp.2.2.2.2.2.2.2.2.2⟩
    by_cases hic : i = c
    · subst hic; omega
    · exact hp.2.2.2.2.2.2.2.2.1 (by omega) ho0

private theorem vkSsi_wp_bind_paint_cw {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr cmPtr
     surfBv nheBv cBv repBv clenBv : BitVec 64}
    {heCap cycCap faceCap vCap hCap nCcw nComp nCw nUnb boundFid enclFid : Nat}
    {unbFlag : BitVec 32} {eu0 : Dcel2DEulerModel} {arcs : List VkSsiArcModel}
    {hes0 hesC : List Dcel2DHeModel} {cyc0 cycC : List Dcel2DCycleModel} {heCyc : List Nat}
    {mR mCyc : Mem 64} {kExit : Expr Val Cont [i64]}
    (hSt3 : VkSsiStage3CyclesOk hes0 cyc0 heCyc eu0.nVerts nCcw nComp)
    (hBindInv : VkSsiBindLoopInv arcs hes0 cyc0 heCyc eu0.nVerts nCcw nComp
      cBv.toNat nCw nUnb hesC cycC)
    (hc : cBv.toNat < cyc0.length) (hcC : cBv.toNat < cycC.length)
    (hhes0L : hes0.length = nheBv.toNat) (hHeCap : heCap ≤ vkAlgMaxCount)
    (hBnd32 : boundFid < 2 ^ 32)
    (hRepZ : repBv = BitVec.ofNat 64 (cycC[cBv.toNat]'hcC).repHe)
    (hClZ : clenBv = BitVec.ofNat 64 (cycC[cBv.toNat]'hcC).cycleLen)
    (hFail : ∀ (hes : List Dcel2DHeModel) (ml : Mem 64),
      VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
        cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hes
        (cycC.set cBv.toNat { cycC[cBv.toNat]'hcC with
          faceId := boundFid, enclosedFace := enclFid, flags := unbFlag }) heCyc mR ml →
      Q (3#64, ()) ml)
    (hInvCyc : VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
      ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hesC
      (cycC.set cBv.toNat { cycC[cBv.toNat]'hcC with
        faceId := boundFid, enclosedFace := enclFid, flags := unbFlag }) heCyc mR mCyc)
    (hExit : ∀ (hesP : List Dcel2DHeModel) (ml : Mem 64),
      hesP.length = hesC.length →
      (∀ (e : Nat) (he : e < hesC.length) (he' : e < hesP.length),
        if heCyc.getD e cycC.length = cBv.toNat then
          hesP[e]'he' = { hesC[e]'he with faceId := boundFid }
        else hesP[e]'he' = hesC[e]'he) →
      VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
        cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hesP
        (cycC.set cBv.toNat { cycC[cBv.toNat]'hcC with
          faceId := boundFid, enclosedFace := enclFid, flags := unbFlag }) heCyc mR ml →
      wp Γ Q X kExit ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun lp =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var lp.snd.fst, Arg.var clenBv, ()) } fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                         args := (Arg.var lp.fst, Arg.var nheBv, ()) } fun p2 =>
             Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 3, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var lp.fst, Arg.imm 32, ()) } fun p3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var hesPtr, Arg.var p3.fst, ()) } fun p4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var cBv, Arg.imm 32, ()) } fun p5 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var cycPtr, Arg.var p5.fst, ()) } fun p6 =>
                Expr.load i32 (Arg.var p6.fst) fun ld =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p4.fst, Arg.imm 20, ()) } fun p7 =>
                Expr.store (t := i32) (Arg.var ld) (Arg.var p7.fst)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var lp.fst, Arg.imm 32, ()) } fun p8 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var hesPtr, Arg.var p8.fst, ()) } fun p9 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var p9.fst, Arg.imm 12, ()) } fun p10 =>
                   Expr.load i32 (Arg.var p10.fst) fun ld =>
                   Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                               args := (Arg.var ld, ()) } fun p11 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var lp.snd.fst, Arg.imm 1, ()) } fun p12 =>
                   Expr.jump Js.fst (Arg.var p11.fst, Arg.var p12.fst, ()))))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var repBv, Arg.imm 0, ()))) mCyc := by
  have hSt3' := hSt3
  rcases hSt3' with ⟨_, _, _, hHeHi, _, _, _, _, _, _, _, _, _, _, _, hSt3He, hSt3Per, _, _⟩
  have hhesCL := hBindInv.1
  let newC := { cycC[cBv.toNat]'hcC with
    faceId := boundFid, enclosedFace := enclFid, flags := unbFlag }
  let cycNext := cycC.set cBv.toNat newC
  have hcNext : cBv.toNat < cycNext.length := by simp [cycNext]; exact hcC
  have hGetNext : cycNext[cBv.toNat]'hcNext = newC := by simp [cycNext]
  have hOneC := (hBindInv.2.2.2.2.2.2.2 cBv.toNat hc hcC).2.2.2.2.2.2.2.2.2
  have hRepTo : (BitVec.ofNat 64 newC.repHe).toNat = newC.repHe :=
    vkSsi_bv64_ofNat_toNat (by have := hOneC.1; dsimp only [newC]; unfold vkSsiMaxArcs at *; omega)
  have hClTo : (BitVec.ofNat 64 newC.cycleLen).toNat = newC.cycleLen :=
    vkSsi_bv64_ofNat_toNat
      (by have := hOneC.2.2.1; dsimp only [newC]; unfold vkSsiMaxArcs at *; omega)
  floop_inv
    (inv := fun (curBv, s2Bv, ()) ml =>
      s2Bv.toNat ≤ newC.cycleLen ∧
      curBv.toNat = dcel2dNextIter hesC s2Bv.toNat newC.repHe ∧
      ∃ hesP : List Dcel2DHeModel, hesP.length = hesC.length ∧
        (∀ (e : Nat) (he : e < hesC.length) (he' : e < hesP.length),
          if ∃ s, s < s2Bv.toNat ∧ dcel2dNextIter hesC s newC.repHe = e then
            hesP[e]'he' = { hesC[e]'he with faceId := boundFid }
          else hesP[e]'he' = hesC[e]'he) ∧
        VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
          cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hesP cycNext heCyc mR ml)
    (μ := fun (_, s2Bv, ()) => newC.cycleLen - s2Bv.toNat)
  · fjump
    exact ⟨Nat.zero_le _, by rw [hRepZ]; exact hRepTo, hesC, rfl, fun _ _ _ => by simp, hInvCyc⟩
  rename_i curBv s2Bv mlP ihP hs2Le hcurIt hesP hhesPL hPaintP hInvP
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hs2Lt
    have hhesCL := hBindInv.1
    have hs2 : s2Bv.toNat < newC.cycleLen := by
      have h := dc2_ult_t hs2Lt; dsimp only [Arg.val] at h; rw [hClZ] at h; rwa [hClTo] at h
    have hS21 := vkSsi_bv64_add1_toNat (x := s2Bv)
      (by have := hOneC.2.2.1; unfold vkSsiMaxArcs at *; omega)
    apply dc2_wp_cmp_guard (hFail hesP mlP hInvP); intro hcurOk
    have hcurLt : curBv.toNat < hesP.length := by
      have h := dc2_uge_f hcurOk; dsimp only [Arg.val] at h; rw [hhesPL, hhesCL, hhes0L]; exact h
    have hInP := (vkSsiDcelHeArray_load_fld (fld := 0) hcurLt (by decide)
      (fperm% [VkSsiBindPack] hInvP)).1
    have hCurS : (hesP[curBv.toNat]'hcurLt).next = (hesC[curBv.toNat]'(by omega)).next ∧
        (hesP[curBv.toNat]'hcurLt).vFrom = (hesC[curBv.toNat]'(by omega)).vFrom ∧
        (hesP[curBv.toNat]'hcurLt).vTo = (hesC[curBv.toNat]'(by omega)).vTo ∧
        (hesP[curBv.toNat]'hcurLt).twin = (hesC[curBv.toNat]'(by omega)).twin ∧
        (hesP[curBv.toNat]'hcurLt).prev = (hesC[curBv.toNat]'(by omega)).prev ∧
        (hesP[curBv.toNat]'hcurLt).curveId = (hesC[curBv.toNat]'(by omega)).curveId ∧
        (hesP[curBv.toNat]'hcurLt).flags = (hesC[curBv.toNat]'(by omega)).flags := by
      have hp := hPaintP curBv.toNat (by omega) hcurLt
      split at hp <;> { rw [hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
    let hPNew := { hesP[curBv.toNat]'hcurLt with faceId := boundFid }
    have hHePLeCap : hesP.length ≤ heCap := by
      obtain ⟨_, _, _, _, ⟨hLe, _⟩, _⟩ :=
        sep_iff.mp (fperm% [VkSsiBindPack] hInvP : (VkSsiDcelHeArrayAt hesPtr hesP heCap ⋆ _) mlP)
      exact hLe
    apply vkSsi_wp_addr_rec32_0 (by dsimp only [Arg.val]; omega) hHeCap
    apply vkSsi_wp_load_cyc_0 cycPtr hcNext (fperm% [VkSsiBindPack] hInvP)
    apply vkSsi_wp_store_he_fld hesPtr (fld := 5) hPNew rfl (by decide) hcurLt
      ⟨hInP.1, hInP.2.1, hInP.2.2.1, hInP.2.2.2.1, hInP.2.2.2.2.1, hBnd32, hInP.2.2.2.2.2.2⟩
      (by rw [hGetNext]; rfl) (fperm% [VkSsiBindPack] hInvP)
    intro mP1 hmP1
    apply vkSsi_wp_load_he_fld hesPtr (fld := 3) rfl (by decide) (by simp [hcurLt]) hmP1
    apply vkSsi_wp_zext32; apply vkSsi_wp_add64; apply vkSsi_wp_jump
    have h32_64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
    have hNx32 : (hesC[curBv.toNat]'(by omega)).next < 2 ^ 32 := by
      rw [← hCurS.1]; exact hInP.2.2.2.1
    refine ihP (_, s2Bv + 1#64, ()) mP1
      (by dsimp only [Arg.val, newC] at hs2 ⊢; rw [hS21]; omega)
      ⟨by dsimp only [Arg.val, newC] at hs2 ⊢; rw [hS21]; omega,
       ?_, hesP.set curBv.toNat hPNew, by simp [hhesPL], fun e he he' => ?_,
       fperm% [VkSsiBindPack] hmP1⟩
    · dsimp only [Arg.val, vkSsiDcelHeU32s]
      simp only [List.getElem_set_self, List.getElem_cons_succ, List.getElem_cons_zero,
        hPNew, hCurS.1, hS21, vkSsi_dcel_zext_ofNat32 hNx32]
      rw [vkSsi_bv64_ofNat_toNat (by omega), dc2_nextIter_step, ← hcurIt,
        dc2_getD_eq hesC (by omega)]
    · dsimp only; rw [hS21]
      by_cases hEq : e = curBv.toNat
      · subst e
        have hEx : ∃ s, s < s2Bv.toNat + 1 ∧ dcel2dNextIter hesC s newC.repHe = curBv.toNat :=
          ⟨s2Bv.toNat, by omega, hcurIt.symm⟩
        rw [ite_eq_left_iff.mpr fun h => absurd hEx h]; simp only [List.getElem_set_self, hPNew]
        have hp := hPaintP curBv.toNat he hcurLt; split at hp <;> simp [hp]
      · rw [List.getElem_set_ne (Ne.symm hEq)]
        have hIff : (∃ s, s < s2Bv.toNat + 1 ∧ dcel2dNextIter hesC s newC.repHe = e) ↔
            (∃ s, s < s2Bv.toNat ∧ dcel2dNextIter hesC s newC.repHe = e) := by
          constructor
          · rintro ⟨s, hs, h⟩
            by_cases hse : s = s2Bv.toNat
            · subst hse; exact absurd (h.symm.trans hcurIt.symm) hEq
            · exact ⟨s, by omega, h⟩
          · rintro ⟨s, hs, h⟩; exact ⟨s, by omega, h⟩
        have hP := hPaintP e he (by omega)
        by_cases hE : ∃ s, s < s2Bv.toNat + 1 ∧ dcel2dNextIter hesC s newC.repHe = e
        · have hE' := hIff.mp hE
          rw [ite_eq_left_iff.mpr fun h => absurd hE h]
          rw [ite_eq_left_iff.mpr fun h => absurd hE' h] at hP; exact hP
        · have hE' : ¬ (∃ s, s < s2Bv.toNat ∧ dcel2dNextIter hesC s newC.repHe = e) :=
            fun h => hE (hIff.mpr h)
          rw [ite_eq_right_iff.mpr fun h => absurd h hE]
          rw [ite_eq_right_iff.mpr fun h => absurd h hE'] at hP; exact hP
  · intro hs2Ge
    have hs2Eq : s2Bv.toNat = newC.cycleLen := by
      have h := dc2_ult_f hs2Ge; dsimp only [Arg.val] at h
      rw [hClZ] at h; rw [hClTo] at h; dsimp only [newC] at hs2Le h ⊢; omega
    have hPaintFull : ∀ (e : Nat) (he : e < hesC.length) (he' : e < hesP.length),
        if heCyc.getD e cycC.length = cBv.toNat then
          hesP[e]'he' = { hesC[e]'he with faceId := boundFid }
        else hesP[e]'he' = hesC[e]'he := by
      intro e he he'
      have hIff : heCyc.getD e cycC.length = cBv.toNat ↔
          ∃ s, s < s2Bv.toNat ∧ dcel2dNextIter hesC s newC.repHe = e := by
        rw [hs2Eq]
        have hItEq : ∀ s, s < newC.cycleLen →
            dcel2dNextIter hesC s newC.repHe =
              dcel2dNextIter hes0 s (cyc0[cBv.toNat]'hc).repHe := fun s hs => by
          have hPerC0 := hBindInv.2.2.2.2.2.2.2 cBv.toNat hc hcC
          dsimp only [newC]; rw [hPerC0.1]
          exact dc2_nextIter_congr hBindInv.1
            (fun x h1 h2 => (hBindInv.2.2.2.2.1 x h1 h2).2.2.2.1) s _
            (fun j hj => ((hSt3Per cBv.toNat hc).2.2.2.2.2.2.1.2.2.2.2.1
              j (by rw [← hPerC0.2.1]; omega)).1)
        constructor
        · intro hEq
          obtain ⟨hcE, _, s, hs, hIt⟩ := hSt3He e (by rw [← hBindInv.1]; exact he)
          have hEq0 : heCyc.getD e cyc0.length = cBv.toNat := by
            rw [← hBindInv.2.1]; exact hEq
          simp only [hEq0] at hs hIt
          have hLenEq := (hBindInv.2.2.2.2.2.2.2 cBv.toNat hc hcC).2.1
          exact ⟨s, by dsimp only [newC]; rw [hLenEq]; exact hs,
            by rw [hItEq s (by dsimp only [newC]; rw [hLenEq]; exact hs)]; exact hIt⟩
        · rintro ⟨s, hs, hIt⟩
          have hLenEq := (hBindInv.2.2.2.2.2.2.2 cBv.toNat hc hcC).2.1
          rw [hItEq s hs] at hIt; subst hIt; rw [hBindInv.2.1]
          exact (hSt3Per cBv.toNat hc).2.2.2.2.2.2.2 s
            (by dsimp only [newC] at hs; rw [← hLenEq]; exact hs)
      simp only [hIff]; exact hPaintP e he he'
    exact hExit hesP mlP hhesPL hPaintFull hInvP

private theorem vkSsi_wp_bind_cw_eq0 {Γ : Env} {Q : Post [i64]} {X : XPost} {Jbf : Cont [i64]}
    {outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr cmPtr
     surfBv cBv nunbBv : BitVec 64}
    {heCap cycCap faceCap vCap hCap : Nat} {eu0 : Dcel2DEulerModel}
    {hesC : List Dcel2DHeModel} {cycC : List Dcel2DCycleModel} {heCyc : List Nat}
    {mR mlC : Mem 64}
    (hcC : cBv.toNat < cycC.length) (hCLtCap : cBv.toNat < cycCap)
    (hCycCap : cycCap ≤ vkAlgMaxCount)
    (hInC : vkSsiDcelCycInU32 (cycC[cBv.toNat]'hcC))
    (hInvC : VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
      ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hesC cycC heCyc mR mlC)
    (hJbf : ∀ m3,
      VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
        cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hesC
        (cycC.set cBv.toNat { cycC[cBv.toNat]'hcC with
          faceId := 0, enclosedFace := 0,
          flags := (cycC[cBv.toNat]'hcC).flags ||| dcel2dCycUnboundedFlag }) heCyc mR m3 →
      Jbf (nunbBv + 1#64, ()) m3) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var cBv, Arg.imm 32, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var cycPtr, Arg.var p.fst, ()) } fun p =>
       Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var cBv, Arg.imm 32, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var cycPtr, Arg.var p.fst, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p.fst, Arg.imm 16, ()) } fun p =>
         Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var cBv, Arg.imm 32, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var cycPtr, Arg.var p.fst, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var cBv, Arg.imm 32, ()) } fun p1 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var cycPtr, Arg.var p1.fst, ()) } fun p2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p2.fst, Arg.imm 20, ()) } fun p3 =>
           Expr.load i32 (Arg.var p3.fst) fun ld =>
           Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                       args := (Arg.var ld, Arg.imm 2, ()) } fun p4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p.fst, Arg.imm 20, ()) } fun p =>
           Expr.store (t := i32) (Arg.var p4.fst) (Arg.var p.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var nunbBv, Arg.imm 1, ()) } fun p =>
             Expr.jump Jbf (Arg.var p.fst, ()))))) mlC := by
  let c1 := { cycC[cBv.toNat]'hcC with faceId := 0 }
  let c2 := { c1 with enclosedFace := 0 }
  let c3 := { c2 with flags := c2.flags ||| dcel2dCycUnboundedFlag }
  apply vkSsi_wp_addr_rec32_0 hCLtCap hCycCap
  apply vkSsi_wp_store_cyc_fld0 cycPtr c1 hcC ⟨by dsimp [c1]; decide, hInC.2⟩ (by rfl)
    (fperm% [VkSsiBindPack] hInvC); intro m1 hm1
  apply vkSsi_wp_store_cyc_idx cycPtr (fld := 4) c2 rfl (by decide) (by simp [hcC])
    ⟨by dsimp [c2, c1]; decide, hInC.2.1, hInC.2.2.1, hInC.2.2.2.1,
     by dsimp [c2]; decide, hInC.2.2.2.2.2⟩ (by rw [List.getElem_set_self]; rfl) hm1
  intro m2 hm2; rw [List.set_set] at hm2
  apply vkSsi_wp_addr_rec32_0 hCLtCap hCycCap
  apply vkSsi_wp_load_cyc_fld cycPtr (fld := 5) rfl (by decide) (by simp [hcC]) hm2
  apply vkSsi_wp_or32
  apply vkSsi_wp_store_cyc_fld cycPtr (fld := 5) c3 rfl (by decide) (by simp [hcC])
    ⟨by dsimp [c3, c2, c1]; decide, hInC.2.1, hInC.2.2.1, hInC.2.2.2.1,
     by dsimp [c3, c2]; decide, hInC.2.2.2.2.2⟩
    (by rw [List.getElem_set_self]
        simp only [Arg.val, vkSsiDcelCycU32s, List.getElem_cons_succ, List.getElem_cons_zero,
          List.set_cons_succ, List.set_cons_zero, c3, c2, c1, dcel2dCycUnboundedFlag]; rfl) hm2
  intro m3 hm3; rw [List.set_set] at hm3
  apply vkSsi_wp_add64; apply vkSsi_wp_jump
  exact hJbf m3 (by simpa [c3, c2, c1] using fperm% [VkSsiBindPack] hm3)

/-- 23b. [Tier 1, EXPORT] `brep_vkssi_dcel_bind_holes` exact vertical-ray hole binding & Euler
finalizer WP. -/
public theorem brep_vkssi_dcel_bind_holes_wp (Γ : Env)
    (hClimb : Γ.Has "brep_vkssi_dcel_ray_climb_cw" brepVkSsiDcelRayClimbCwSpec) :
    ∀ xs m Q X, brepVkSsiDcelBindHolesSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_bind_holes.body xs m Q X := by
  dsimp [brep_vkssi_dcel_bind_holes]
  rintro ⟨aPtr, naBv, nheBv, nccwBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨haNe, houtNe, hscrNe, euPtr, hesPtr, cycPtr, starsPtr, facPtr,
      degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv, heCap, cycCap, faceCap, vCap, hCap,
      eu0, arcs, hes0, cyc0, heCyc, R,
      heuNe, hhesNe, hcycNe, hfacNe, hhcNe, hPre, hm0, hRoR, hQ⟩)
  · unfold Func.wp brep_vkssi_dcel_bind_holes_body
    apply dc2_wp_cmp_guard hQ3; intro h1; apply dc2_wp_cmp_guard hQ3; intro h2
    apply dc2_wp_cmp_guard hQ3; intro h3; exfalso
    rcases hNull with rfl | rfl | rfl
    · exact dc2_eq_f h1 rfl
    · exact dc2_eq_f h2 rfl
    · exact dc2_eq_f h3 rfl
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hPack0 : VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr
        hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hes0 cyc0 heCyc mR m :=
      fperm% [VkSsiBindPack] (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : (_ ⋆ Eq mR) m)
    obtain ⟨hHeCap, hCycCap, hFacCap, hLdOut⟩ :=
      vkSsi_dcel_outHdr_loads (fperm% [VkSsiBindPack] hPack0)
    obtain ⟨hVCap, hHCap, hLdScr⟩ := vkSsi_dcel_scrHdr_loads (fperm% [VkSsiBindPack] hPack0)
    obtain ⟨hEu0In, hLdEu0⟩ := vkSsiDcelEulerAt_loads (fperm% [VkSsiBindPack] hPack0)
    have hFail : ∀ rc eu hes cyc ml, vkSsiStatusOk rc → rc ≠ 1#64 →
        VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
          cmPtr surfBv heCap cycCap faceCap vCap hCap eu hes cyc heCyc mR ml → Q (rc, ()) ml :=
      fun rc _ _ _ ml hrc hne hI => hQ rc ml hrc (fun h1 => absurd h1 hne)
        (fun _ => vkSsi_sep_eq_to_pred hRm (vkSsi_bind_pack_to_slots hI))
    have hF3_0 := hFail 3#64 _ _ _ m (Or.inr (Or.inl rfl)) (by decide) hPack0
    have hF5_0 := hFail 5#64 _ _ _ m (Or.inr (Or.inr (Or.inl rfl))) (by decide) hPack0
    unfold Func.wp brep_vkssi_dcel_bind_holes_body
    -- 8 null checks
    apply dc2_wp_cmp_guard hF3_0; intro _; apply dc2_wp_cmp_guard hF3_0; intro _
    apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_load64 hLdOut.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.2.1; apply dc2_wp_cmp_guard hF3_0
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdScr.2.2.1; apply dc2_wp_cmp_guard hF3_0; intro _
    -- Bounds checks: 1 <= na <= MAX_ARCS, n_he == 2 * na
    apply dc2_wp_cmp_guard hF3_0; intro hna0
    have hnaLo : 1 ≤ naBv.toNat := Nat.pos_of_ne_zero fun h0 =>
      dc2_eq_f hna0 (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; exact h0)
    apply dc2_wp_cmp_guard hF3_0; intro hnaMax
    have hnaHi : naBv.toNat ≤ vkSsiMaxArcs := by
      have h := dc2_ugt_f hnaMax; dsimp only [Arg.val] at h
      rw [show (8192 : BitVec 64).toNat = 8192 from rfl] at h; exact h
    have hNa2 : (naBv * (2 : BitVec 64)).toNat = 2 * naBv.toNat := by
      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]; omega
    apply vkSsi_wp_mul64; apply dc2_wp_cmp_guard hF3_0; intro hnheEq
    have hnhe2 : nheBv.toNat = 2 * naBv.toNat := by
      have h := congrArg BitVec.toNat (dc2_ne_f hnheEq); dsimp only [Arg.val] at h
      rwa [hNa2] at h
    -- Load n_cyc, n_verts, n_comp from out->eu and check capacities
    apply vkSsi_wp_load64 hLdOut.1; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdEu0.2.2.2.1
    apply vkSsi_wp_load64 hLdOut.1; apply vkSsi_wp_load64 hLdEu0.1
    apply vkSsi_wp_load64 hLdOut.1; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdEu0.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.2.2.1
    apply dc2_wp_cmp_guard hF5_0; intro hHeOk
    have hHeLe : nheBv.toNat ≤ heCap := by
      have h := dc2_ugt_f hHeOk; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdScr.2.2.2.2.2.2.1
    apply dc2_wp_cmp_guard hF5_0; intro hHOk
    have hHLe : nheBv.toNat ≤ hCap := by
      have h := dc2_ugt_f hHOk; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.2.2.2.1
    apply dc2_wp_cmp_guard hF5_0; intro hCycOk
    have hCycLe : eu0.nCycles ≤ cycCap := by
      have h := dc2_ugt_f hCycOk; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hEu0In.2.2.2.1,
        vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.2.2.2.2
    apply dc2_wp_cmp_guard hF5_0; intro hFacOk
    have hFacLt : nccwBv.toNat < faceCap := by
      have h := dc2_uge_f hFacOk; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    -- Unlock Stage-3 invariant & read-only arcs!
    obtain ⟨harcsL, hhes0L, hEuHe, hcyc0L, hhcL, hArcMid, hSt3⟩ :=
      hPre ⟨hnaLo, hnaHi, hnhe2, hHeLe, hHLe, hCycLe, hFacLt⟩
    have hSt3' := hSt3
    rcases hSt3' with ⟨_, _, _, _, _, _, _, _, _, _, _, hWired0, _, _, _, hSt3He, hSt3Per, _, _⟩
    have hRoA := hRoR mR hRm hnaHi harcsL
    have hNfacAdd : (nccwBv + (1 : BitVec 64)).toNat = nccwBv.toNat + 1 := by
      rw [show (1 : BitVec 64) = 1#64 from rfl,
        vkSsi_bv64_add1_toNat (by unfold vkAlgMaxCount at *; omega)]
    have hNcycTo : (BitVec.ofNat 64 eu0.nCycles).toNat = eu0.nCycles :=
      vkSsi_bv64_ofNat_toNat hEu0In.2.2.2.1
    have hNvTo : (BitVec.ofNat 64 eu0.nVerts).toNat = eu0.nVerts :=
      vkSsi_bv64_ofNat_toNat hEu0In.1
    have hNcmpTo : (BitVec.ofNat 64 eu0.nComponents).toNat = eu0.nComponents :=
      vkSsi_bv64_ofNat_toNat hEu0In.2.2.2.2.1
    apply vkSsi_wp_add64
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.1
    -- Loop 1: bind every CW cycle c = 0 .. n_cyc - 1
    floop_inv
      (inv := fun (ncwBv, nunbBv, cBv, ()) ml =>
        cBv.toNat ≤ cyc0.length ∧ ncwBv.toNat ≤ cBv.toNat ∧ nunbBv.toNat ≤ ncwBv.toNat ∧
        ∃ (hes : List Dcel2DHeModel) (cyc : List Dcel2DCycleModel),
          VkSsiBindLoopInv arcs hes0 cyc0 heCyc eu0.nVerts nccwBv.toNat eu0.nComponents
            cBv.toNat ncwBv.toNat nunbBv.toNat hes cyc ∧
          VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
            cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hes cyc heCyc mR ml)
      (μ := fun (_, _, cBv, ()) => cyc0.length - cBv.toNat)
    · fjump
      refine ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, hes0, cyc0,
        ⟨rfl, rfl, by simp [dcel2dCountOrient], by simp [dcel2dCountUnbCycles],
         fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWired0,
         fun e he => let ⟨hcE, hF, _⟩ := hSt3He e he; ⟨hcE, hF⟩,
         fun i hi0 _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
           fun hlt => by simp at hlt, (hSt3Per i hi0).2.2.2.2.2.2.1⟩⟩,
        hPack0⟩
    rename_i ncwBv nunbBv cBv mlC ihC hcLe hncwLe hnunbLe hesC cycC hBindInv hInvC
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hcLt
      have hc : cBv.toNat < cyc0.length := by
        have h := dc2_ult_t hcLt; dsimp only [Arg.val] at h; rwa [hNcycTo, ← hcyc0L] at h
      have hC1 := vkSsi_bv64_add1_toNat (x := cBv) (by unfold vkAlgMaxCount at *; omega)
      have hcC : cBv.toNat < cycC.length := by rw [hBindInv.2.1]; exact hc
      apply wp_join_group (ts := [i64, i64]) (P := fun (ncw', nunb', ()) ml =>
        ncw'.toNat ≤ cBv.toNat + 1 ∧ nunb'.toNat ≤ ncw'.toNat ∧
        ∃ (hes : List Dcel2DHeModel) (cyc : List Dcel2DCycleModel),
          VkSsiBindLoopInv arcs hes0 cyc0 heCyc eu0.nVerts nccwBv.toNat eu0.nComponents
            (cBv.toNat + 1) ncw'.toNat nunb'.toNat hes cyc ∧
          VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
            cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hes cyc heCyc mR ml)
      · rintro _ ⟨ncw', nunb', ⟨⟩⟩ ml' hNext; apply vkSsi_wp_blk
        apply vkSsi_wp_add64; apply vkSsi_wp_jump
        refine ihC (ncw', nunb', cBv + 1#64, ()) ml' (by dsimp only; omega) ?_
        dsimp only; rw [hC1]; exact ⟨by omega, hNext⟩
      · intro Jc hJc
        have hInC := (vkSsiDcelCycArray_load_fld (fld := 0) hcC (by decide)
          (fperm% [VkSsiBindPack] hInvC)).1
        apply vkSsi_wp_load_cyc_fld cycPtr (fld := 3) rfl (by decide) hcC
          (fperm% [VkSsiBindPack] hInvC)
        apply vkSsi_wp_cmp32; apply vkSsi_wp_jnz
        · intro hOri0Eq
          have hOri0 : (cycC[cBv.toNat]'hcC).orient = 0 := by
            simp only [CmpOp.evalBits, Arg.val, vkSsiDcelCycU32s, List.getElem_cons_succ,
              List.getElem_cons_zero] at hOri0Eq
            have h := congrArg BitVec.toNat (of_decide_eq_true hOri0Eq)
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hInC.2.2.2.1] at h; exact h
          have hNcw1 := vkSsi_bv64_add1_toNat (x := ncwBv) (by unfold vkAlgMaxCount at *; omega)
          apply vkSsi_wp_add64
          apply vkSsi_wp_add64
          apply vkSsi_wp_load64 (vkSsi_dcel_scrHdr_loads (fperm% [VkSsiBindPack] hInvC)).2.2.2.2.1
          -- Call brep_vkssi_dcel_ray_climb_cw
          apply wp_call_of_spec; apply hClimb
          dsimp only [vals, Arg.val, brepVkSsiDcelRayClimbCwSpec]
          refine ⟨arcs, cycC, heCyc, cycCap, hCap, _, by omega, by omega,
            by rw [harcsL, BitVec.ofNat_toNat, BitVec.setWidth_eq], by rw [hBindInv.2.1, hcyc0L],
            by omega, hArcMid, fperm% [VkSsiBindPack] hInvC,
            fun _ hmR' => dc2_ro_arc_lift (fperm% hmR') hRoA, ?_⟩
          let climbRes := vkSsiRayClimbCwRef arcs cBv.toNat cycC heCyc
          have hFC := hFail 3#64 _ _ _ mlC (Or.inr (Or.inl rfl)) (by decide) hInvC
          apply dc2_wp_cmp_guard hFC; intro hNotErr
          have hNotNone : climbRes ≠ none := fun hN => by
            dsimp only [climbRes] at hN; rw [hN] at hNotErr; exact dc2_eq_f hNotErr rfl
          obtain ⟨boundFid, hClimbSome⟩ : ∃ b, climbRes = some b := by
            cases hR : climbRes with
            | none => exact absurd hR hNotNone
            | some b => exact ⟨b, rfl⟩
          have hBndLt : boundFid < nccwBv.toNat + 1 := by
            rcases vkSsiRayClimbCwRef_sound arcs cBv.toNat cycC heCyc boundFid hClimbSome with
              rfl | ⟨cUp, hUp, hUpO1, hUpF⟩
            · omega
            · have hpUp := hBindInv.2.2.2.2.2.2.2 cUp (by rw [← hBindInv.2.1]; exact hUp) hUp
              have hEq0 := hpUp.2.2.2.2.2.2.1 hUpO1
              have hSt3Up := (hSt3Per cUp (by rw [← hBindInv.2.1]; exact hUp)).2.2.2.2.1
                (by rw [← hpUp.2.2.1]; exact hUpO1)
              rw [← hUpF, hEq0]; omega
          have hBnd32 : boundFid < 2 ^ 32 := by unfold vkAlgMaxCount at *; omega
          have hBndTo : (BitVec.ofNat 64 boundFid).toNat = boundFid :=
            vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)
          have hTrBnd : BitVec.setWidth 32 (BitVec.ofNat 64 boundFid) = BitVec.ofNat 32 boundFid :=
            vkSsi_dcel_trunc_ofNat64_small hBnd32
          -- Branch on bound_fid == 0 vs > 0, update cycles[c], then paint hes along orbit!
          apply wp_join_group (ts := [i64]) (P := fun (nunb1, ()) ml =>
            nunb1.toNat = (if boundFid = 0 then nunbBv.toNat + 1 else nunbBv.toNat) ∧
            ∃ (enclFid : Nat) (unbFlag : BitVec 32),
              ((boundFid = 0 ∧ enclFid = 0 ∧
                unbFlag = (cycC[cBv.toNat]'hcC).flags ||| dcel2dCycUnboundedFlag) ∨
               (1 ≤ boundFid ∧ 1 ≤ enclFid ∧ enclFid ≠ boundFid ∧ enclFid < nccwBv.toNat + 1 ∧
                unbFlag = (cycC[cBv.toNat]'hcC).flags ∧
                ∃ (hrep : (cycC[cBv.toNat]'hcC).repHe < hesC.length)
                  (htw : (hesC[(cycC[cBv.toNat]'hcC).repHe]'hrep).twin < hesC.length),
                  (hesC[(hesC[(cycC[cBv.toNat]'hcC).repHe]'hrep).twin]'htw).faceId = enclFid)) ∧
              VkSsiBindPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
                ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap eu0 hesC
                (cycC.set cBv.toNat { cycC[cBv.toNat]'hcC with
                  faceId := boundFid, enclosedFace := enclFid, flags := unbFlag }) heCyc mR ml)
          · rintro _ ⟨nunb1, ⟨⟩⟩ mCyc ⟨hnunb1Eq, enclFid, unbFlag, hBranch, hInvCyc⟩
            apply vkSsi_wp_blk
            let newC := { cycC[cBv.toNat]'hcC with
              faceId := boundFid, enclosedFace := enclFid, flags := unbFlag }
            let cycNext := cycC.set cBv.toNat newC
            have hcNext : cBv.toNat < cycNext.length := by simp [cycNext]; exact hcC
            have hGetNext : cycNext[cBv.toNat]'hcNext = newC := by simp [cycNext]
            have hRep32 : newC.repHe < 2 ^ 32 := hInC.2.1
            have hCl32 : newC.cycleLen < 2 ^ 32 := hInC.2.2.1
            have hOneC := (hBindInv.2.2.2.2.2.2.2 cBv.toNat hc hcC).2.2.2.2.2.2.2.2.2
            apply vkSsi_wp_load_cyc_fld cycPtr (fld := 1) rfl (by decide) hcNext
              (fperm% [VkSsiBindPack] hInvCyc); apply vkSsi_wp_zext32
            apply vkSsi_wp_load_cyc_fld cycPtr (fld := 2) rfl (by decide) hcNext
              (fperm% [VkSsiBindPack] hInvCyc); apply vkSsi_wp_zext32
            have hRepZ : BitVec.setWidth 64 ((vkSsiDcelCycU32s (cycNext[cBv.toNat]'hcNext))[1]'
                (by simp only [vkSsiDcelCycU32s, List.length_cons, List.length_nil]; decide)) =
                BitVec.ofNat 64 newC.repHe := by
              rw [hGetNext]; simp only [vkSsiDcelCycU32s, List.getElem_cons_succ,
                List.getElem_cons_zero, vkSsi_dcel_zext_ofNat32 hRep32]
            have hClZ : BitVec.setWidth 64 ((vkSsiDcelCycU32s (cycNext[cBv.toNat]'hcNext))[2]'
                (by simp only [vkSsiDcelCycU32s, List.length_cons, List.length_nil]; decide)) =
                BitVec.ofNat 64 newC.cycleLen := by
              rw [hGetNext]; simp only [vkSsiDcelCycU32s, List.getElem_cons_succ,
                List.getElem_cons_zero, vkSsi_dcel_zext_ofNat32 hCl32]
            have hRepTo : (BitVec.ofNat 64 newC.repHe).toNat = newC.repHe :=
              vkSsi_bv64_ofNat_toNat (by have := hOneC.1; unfold vkSsiMaxArcs at *; omega)
            have hClTo : (BitVec.ofNat 64 newC.cycleLen).toNat = newC.cycleLen :=
              vkSsi_bv64_ofNat_toNat (by have := hOneC.2.2.1; unfold vkSsiMaxArcs at *; omega)
            apply dc2_wp_cmp_guard (hFail 3#64 _ _ _ mCyc (Or.inr (Or.inl rfl)) (by decide) hInvCyc)
            intro _
            -- Inner paint loop via `vkSsi_wp_bind_paint_cw`
            apply vkSsi_wp_bind_paint_cw hSt3 hBindInv hc hcC hhes0L hHeCap hBnd32 hRepZ hClZ
              (fun hesP ml hP => hFail 3#64 _ _ _ ml (Or.inr (Or.inl rfl)) (by decide) hP) hInvCyc
            intro hesP mlP hhesPL hPaintFull hInvP
            have hStep := vkSsi_bind_cw_step_inv hSt3 hBindInv hcC hOri0 hClimbSome hBndLt
              hBranch hhesPL hPaintFull
            apply vkSsi_wp_jump
            exact hJc (ncwBv + 1#64, nunb1, ()) mlP
              ⟨by rw [hNcw1]; omega, by rw [hnunb1Eq, hNcw1]; split <;> omega,
               hesP, cycNext, by rw [hNcw1, hnunb1Eq]; exact hStep, hInvP⟩
          · intro Jbf hJbf
            -- if (bound_fid == 0) ... else ...
            dsimp only [climbRes] at hClimbSome
            rw [hClimbSome]
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hB0
              have hb0 : boundFid = 0 := by
                have h := congrArg BitVec.toNat (dc2_eq_t hB0); dsimp only [Arg.val] at h
                rwa [hBndTo] at h
              have hNunb1 := vkSsi_bv64_add1_toNat (x := nunbBv)
                (by unfold vkAlgMaxCount at *; omega)
              apply vkSsi_wp_bind_cw_eq0 hcC (by omega) hCycCap hInC hInvC
              intro m3 hm3
              exact hJbf (nunbBv + 1#64, ()) m3
                ⟨by simp [hb0, hNunb1], 0, (cycC[cBv.toNat]'hcC).flags ||| dcel2dCycUnboundedFlag,
                 Or.inl ⟨hb0, rfl, rfl⟩, by simpa [hb0] using hm3⟩
            · intro hBNe0
              have hbPos : 1 ≤ boundFid := Nat.pos_of_ne_zero fun h0 =>
                dc2_eq_f hBNe0 (by dsimp only [Arg.val]; rw [h0]; rfl)
              have h32_64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
              have hRep32 := hInC.2.1
              let repBv := BitVec.setWidth 64 ((vkSsiDcelCycU32s (cycC[cBv.toNat]'hcC))[1]'
                (by simp only [vkSsiDcelCycU32s, List.length_cons, List.length_nil]; decide))
              have hRepZ : repBv = BitVec.ofNat 64 (cycC[cBv.toNat]'hcC).repHe := by
                simp only [repBv, vkSsiDcelCycU32s, List.getElem_cons_succ, List.getElem_cons_zero,
                  vkSsi_dcel_zext_ofNat32 hRep32]
              have hRepTo : (BitVec.ofNat 64 (cycC[cBv.toNat]'hcC).repHe).toNat =
                  (cycC[cBv.toNat]'hcC).repHe := vkSsi_bv64_ofNat_toNat (by omega)
              apply vkSsi_wp_load_cyc_fld cycPtr (fld := 1) rfl (by decide) hcC
                (fperm% [VkSsiBindPack] hInvC); apply vkSsi_wp_zext32
              apply dc2_wp_cmp_guard hFC; intro hRepOk
              have hRepLt : (cycC[cBv.toNat]'hcC).repHe < hesC.length := by
                have h := dc2_uge_f hRepOk; dsimp only [Arg.val] at h
                change repBv.toNat < nheBv.toNat at h
                rw [hRepZ, hRepTo] at h; rw [hBindInv.1, hhes0L]; exact h
              have hInRep := (vkSsiDcelHeArray_load_fld (fld := 0) hRepLt (by decide)
                (fperm% [VkSsiBindPack] hInvC)).1
              have hTw32 := hInRep.2.2.1
              have hRepBvLt : repBv.toNat < hesC.length := by rw [hRepZ, hRepTo]; exact hRepLt
              apply vkSsi_wp_load_he_fld hesPtr (fld := 2) rfl (by decide) hRepBvLt
                (fperm% [VkSsiBindPack] hInvC); apply vkSsi_wp_zext32
              let twBv := BitVec.setWidth 64 ((vkSsiDcelHeU32s (hesC[repBv.toNat]'hRepBvLt))[2]'
                (by simp only [vkSsiDcelHeU32s, List.length_cons, List.length_nil]; decide))
              have hTwZ :
                  twBv = BitVec.ofNat 64 (hesC[(cycC[cBv.toNat]'hcC).repHe]'hRepLt).twin := by
                simp only [twBv, hRepZ, hRepTo, vkSsiDcelHeU32s, List.getElem_cons_succ,
                  List.getElem_cons_zero, vkSsi_dcel_zext_ofNat32 hTw32]
              have hTwTo : (BitVec.ofNat 64 (hesC[(cycC[cBv.toNat]'hcC).repHe]'hRepLt).twin).toNat =
                  (hesC[(cycC[cBv.toNat]'hcC).repHe]'hRepLt).twin :=
                vkSsi_bv64_ofNat_toNat (by omega)
              apply dc2_wp_cmp_guard hFC; intro hTwOk
              have hTwLt : (hesC[(cycC[cBv.toNat]'hcC).repHe]'hRepLt).twin < hesC.length := by
                have h := dc2_uge_f hTwOk; dsimp only [Arg.val] at h
                change twBv.toNat < nheBv.toNat at h
                rw [hTwZ, hTwTo] at h; rw [hBindInv.1, hhes0L]; exact h
              have hInTw := (vkSsiDcelHeArray_load_fld (fld := 0) hTwLt (by decide)
                (fperm% [VkSsiBindPack] hInvC)).1
              have hFin32 := hInTw.2.2.2.2.2.1
              have hTwBvLt : twBv.toNat < hesC.length := by rw [hTwZ, hTwTo]; exact hTwLt
              apply vkSsi_wp_load_he_fld hesPtr (fld := 5) rfl (by decide) hTwBvLt
                (fperm% [VkSsiBindPack] hInvC); apply vkSsi_wp_zext32
              let fIn := (hesC[(hesC[(cycC[cBv.toNat]'hcC).repHe]'hRepLt).twin]'hTwLt).faceId
              let finBv := BitVec.setWidth 64 ((vkSsiDcelHeU32s (hesC[twBv.toNat]'hTwBvLt))[5]'
                (by simp only [vkSsiDcelHeU32s, List.length_cons, List.length_nil]; decide))
              have hFinZ : finBv = BitVec.ofNat 64 fIn := by
                simp only [finBv, hTwZ, hTwTo, vkSsiDcelHeU32s, List.getElem_cons_succ,
                  List.getElem_cons_zero, vkSsi_dcel_zext_ofNat32 hFin32, fIn]
              have hFinTo : (BitVec.ofNat 64 fIn).toNat = fIn := vkSsi_bv64_ofNat_toNat (by omega)
              apply dc2_wp_cmp_guard hFC; intro hFinNe0
              have hFinPos : 1 ≤ fIn := Nat.pos_of_ne_zero fun h0 =>
                dc2_eq_f hFinNe0 (by dsimp only [Arg.val]; change finBv = 0#64; rw [hFinZ, h0])
              apply dc2_wp_cmp_guard hFC; intro hFinNeBnd
              have hFinNeB : fIn ≠ boundFid := fun heq =>
                dc2_eq_f hFinNeBnd (by dsimp only [Arg.val]; change finBv = _; rw [hFinZ, heq])
              apply dc2_wp_cmp_guard hFC; intro hFinLtN
              have hFinLt : fIn < nccwBv.toNat + 1 := by
                have h := dc2_uge_f hFinLtN; dsimp only [Arg.val] at h
                change finBv.toNat < (nccwBv + (1 : BitVec 64)).toNat at h
                rwa [hFinZ, hFinTo, hNfacAdd] at h
              let c1 := { cycC[cBv.toNat]'hcC with faceId := boundFid }
              let c2 := { c1 with enclosedFace := fIn }
              apply vkSsi_wp_addr_rec32_0 (by omega) hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_cyc_fld0 cycPtr c1 hcC ⟨hBnd32, hInC.2⟩
                (by simp only [Arg.val, vkSsiDcelCycU32s, c1, hTrBnd]; rfl)
                (fperm% [VkSsiBindPack] hInvC); intro m1 hm1
              apply vkSsi_wp_addr_rec32_0 (by omega) hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_cyc_fld cycPtr (fld := 4) c2 rfl (by decide) (by simp [hcC])
                ⟨hBnd32, hInC.2.1, hInC.2.2.1, hInC.2.2.2.1, hFin32, hInC.2.2.2.2.2⟩
                (by rw [List.getElem_set_self]
                    simp only [Arg.val, vkSsiDcelCycU32s, c2, c1]
                    change (vkSsiDcelCycU32s c1).set 4 (BitVec.setWidth 32 finBv) =
                      vkSsiDcelCycU32s c2
                    rw [hFinZ, vkSsi_dcel_trunc_ofNat64_small hFin32]
                    simp only [vkSsiDcelCycU32s, List.set_cons_succ, List.set_cons_zero, c2, c1]
                    rfl) hm1
              intro m2 hm2; rw [List.set_set] at hm2
              apply vkSsi_wp_jump
              exact hJbf (nunbBv, ()) m2
                ⟨by simp [show boundFid ≠ 0 by omega], fIn, (cycC[cBv.toNat]'hcC).flags,
                 Or.inr ⟨hbPos, hFinPos, hFinNeB, hFinLt, rfl, hRepLt, hTwLt, rfl⟩,
                 fperm% [VkSsiBindPack] hm2⟩
        · intro hOriNe0
          have hOri1 : (cycC[cBv.toNat]'hcC).orient = 1 := by
            simp only [CmpOp.evalBits, Arg.val, vkSsiDcelCycU32s, List.getElem_cons_succ,
              List.getElem_cons_zero] at hOriNe0
            have hne : (cycC[cBv.toNat]'hcC).orient ≠ 0 := fun h0 =>
              of_decide_eq_false hOriNe0 (by rw [h0]; rfl)
            have hle := (hSt3Per cBv.toNat hc).1
            rw [← (hBindInv.2.2.2.2.2.2.2 cBv.toNat hc hcC).2.2.1] at hle; omega
          apply vkSsi_wp_jump
          exact hJc (ncwBv, nunbBv, ()) mlC ⟨by omega, hnunbLe, hesC, cycC,
            vkSsi_bind_ori1_step_inv hSt3 hBindInv hc hcC hOri1, hInvC⟩
    -- Exit cycle loop -> Euler checks, store eu.nFaces, write faces[0..n_faces-1]
    intro hcGe
    have hcEq : cBv.toNat = cyc0.length := by
      have h := dc2_ult_f hcGe; dsimp only [Arg.val] at h; rw [hNcycTo, ← hcyc0L] at h; omega
    have hFCx := hFail 3#64 _ _ _ mlC (Or.inr (Or.inl rfl)) (by decide) hInvC
    apply dc2_wp_cmp_guard hFCx; intro hCwOk
    have hCwEq : ncwBv.toNat = eu0.nComponents := by
      have h := congrArg BitVec.toNat (dc2_ne_f hCwOk); dsimp only [Arg.val] at h
      rwa [hNcmpTo] at h
    apply dc2_wp_cmp_guard hFCx; intro hUnbOk
    have hUnbPos : 0 < nunbBv.toNat := Nat.pos_of_ne_zero fun h0 =>
      dc2_eq_f hUnbOk (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; exact h0)
    apply vkSsi_wp_add64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
    apply dc2_wp_cmp_guard hFCx; intro hEulOk
    have hEuler : eu0.nVerts + (nccwBv.toNat + 1) = 1 + eu0.nComponents + arcs.length := by
      have h := congrArg BitVec.toNat (dc2_ne_f hEulOk); dsimp only [Arg.val] at h
      have h1 : (BitVec.ofNat 64 eu0.nVerts + (nccwBv + (1 : BitVec 64))).toNat =
          eu0.nVerts + (nccwBv.toNat + 1) := by
        rw [BitVec.toNat_add, hNvTo, hNfacAdd,
          Nat.mod_eq_of_lt (by have := hSt3.2.1; unfold vkSsiMaxVerts vkAlgMaxCount at *; omega)]
      have h2 : ((1 : BitVec 64) + BitVec.ofNat 64 eu0.nComponents + naBv).toNat =
          1 + eu0.nComponents + arcs.length := by
        rw [BitVec.toNat_add, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, hNcmpTo,
          Nat.mod_eq_of_lt (by
            have := hSt3.2.1; have := hSt3.2.2.2.2.2.2.2.2.2.1
            unfold vkSsiMaxVerts at *; omega),
          Nat.mod_eq_of_lt (by
            have := hSt3.2.1; have := hSt3.2.2.2.2.2.2.2.2.2.1
            unfold vkSsiMaxVerts vkSsiMaxArcs at *; omega)]
        omega
      rw [h1, h2] at h; exact h
    apply vkSsi_wp_sub64; apply vkSsi_wp_add64; apply dc2_wp_cmp_guard hFCx; intro hCycCntOk
    have hCycCnt : cyc0.length = nccwBv.toNat + eu0.nComponents := by
      have h := congrArg BitVec.toNat (dc2_ne_f hCycCntOk); dsimp only [Arg.val] at h
      have hSub : (nccwBv + (1 : BitVec 64) - (1 : BitVec 64)).toNat = nccwBv.toNat := by
        rw [BitVec.toNat_sub, hNfacAdd, show (1 : BitVec 64).toNat = 1 from rfl]; omega
      have hAdd : (nccwBv + (1 : BitVec 64) - (1 : BitVec 64) +
          BitVec.ofNat 64 eu0.nComponents).toNat = nccwBv.toNat + eu0.nComponents := by
        rw [BitVec.toNat_add, hSub, hNcmpTo,
          Nat.mod_eq_of_lt (by
            have := hSt3.2.1; have := hSt3.2.2.2.2.2.2.2.2.2.1
            unfold vkSsiMaxVerts vkAlgMaxCount at *; omega)]
      rw [hNcycTo, hAdd] at h; omega
    let eu' : Dcel2DEulerModel := { eu0 with nFaces := nccwBv.toNat + 1 }
    have hLdOC := vkSsi_dcel_outHdr_loads (fperm% [VkSsiBindPack] hInvC)
    apply vkSsi_wp_load64 hLdOC.2.2.2.1; apply vkSsi_wp_add64
    apply vkSsi_wp_store_euler_fld euPtr (i := 2) eu' (by decide) rfl
      ⟨hEu0In.1, hEu0In.2.1, by dsimp only [eu']; unfold vkAlgMaxCount at *; omega, hEu0In.2.2.2⟩
      (by simp only [Arg.val, vkSsiDcelEulerWords, List.set_cons_succ, List.set_cons_zero, eu',
            ← hNfacAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq])
      (fperm% [VkSsiBindPack] hInvC); intro mF0 hmF0
    have hLdOF0 := vkSsi_dcel_outHdr_loads (fperm% hmF0)
    have hLdSF0 := vkSsi_dcel_scrHdr_loads (fperm% hmF0)
    have hmFac0 := vkSsiDcelFaceArray_init_nil (base := facPtr) hFacCap (fperm% hmF0)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOF0.2.2.2.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdSF0.2.2.2.2.2.2.2.2.2; apply vkSsi_wp_trunc64
    let sidBv := BitVec.setWidth 32 surfBv
    have hSidTo : sidBv.toNat = surfBv.toNat % 2 ^ 32 := by simp [sidBv]
    floop_inv
      (inv := fun (fBv, ()) ml =>
        fBv.toNat ≤ nccwBv.toNat + 1 ∧
        (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
         VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
         VkSsiDcelEulerAt euPtr eu' ⋆ VkSsiDcelHeArrayAt hesPtr hesC heCap ⋆
         VkSsiDcelCycArrayAt cycPtr cycC cycCap ⋆
         VkSsiDcelFaceArrayAt facPtr (vkSsiArrangeFaces (surfBv.toNat % 2 ^ 32) fBv.toNat) faceCap ⋆
         VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ Eq mR) ml)
      (μ := fun (fBv, ()) => (nccwBv.toNat + 1) - fBv.toNat)
    · fjump; exact ⟨Nat.zero_le _, by simpa [vkSsiArrangeFaces] using fperm% hmFac0⟩
    rename_i fBv mlF ihF hfLe hInvF
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hfLt
      have hf : fBv.toNat < nccwBv.toNat + 1 := by
        have h := dc2_ult_t hfLt; dsimp only [Arg.val] at h; rwa [hNfacAdd] at h
      have hF1 := vkSsi_bv64_add1_toNat (x := fBv) (by unfold vkAlgMaxCount at *; omega)
      apply vkSsi_wp_bind_write_face8 facPtr (by rw [dc2_arrangeFaces_length])
        (by rw [dc2_arrangeFaces_length]; omega)
        (by dsimp only [Arg.val]; unfold vkAlgMaxCount at *; omega) (fperm% hInvF)
      intro mF1 hmF1
      have hAppFac : vkSsiArrangeFaces (surfBv.toNat % 2 ^ 32) fBv.toNat ++
          [vkSsiArrangeFaceEntry sidBv.toNat fBv.toNat] =
          vkSsiArrangeFaces (surfBv.toNat % 2 ^ 32) (fBv.toNat + 1) := by
        unfold vkSsiArrangeFaces; rw [List.range_succ, List.map_append, List.map_singleton, hSidTo]
      dsimp only [Arg.val] at hmF1; rw [hAppFac] at hmF1
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ihF (fBv + 1#64, ()) mF1 (by dsimp only; omega)
        ⟨by dsimp only; omega, by dsimp only; rw [hF1]; exact fperm% hmF1⟩
    intro hfGe
    have hfEq : fBv.toNat = nccwBv.toNat + 1 := by
      have h := dc2_ult_f hfGe; dsimp only [Arg.val] at h; rw [hNfacAdd] at h; omega
    rw [hfEq] at hInvF
    have hFin := vkSsi_bind_stage4_finish (sid := surfBv.toNat % 2 ^ 32) hSt3
      (by rw [← hcEq]; exact hBindInv) (by rw [hhes0L, hEuHe]) hcyc0L
      (by omega) hCwEq hUnbPos hEuler hCycCnt
    apply vkSsi_wp_ret1; exact hQ 1#64 mlF (Or.inl rfl)
      (fun _ => ⟨hesC, cycC, hBindInv.1, hBindInv.2.1, hBindInv.2.2.2.2.1,
        fun c hc hc' => let h := hBindInv.2.2.2.2.2.2.2 c hc hc'
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩,
        hFin.1, hFin.2.1, hFin.2.2.1, hFin.2.2.2.1, hFin.2.2.2.2.1, hFin.2.2.2.2.2,
        vkSsi_sep_eq_to_pred hRm (fperm% hInvF)⟩) (fun hc => absurd rfl hc)

/-! ## 3. `brep_vkssi_arrange_uv_dcel` Tier-1 WP Proof (fn 24, EXPORT) -/

private theorem dc2_cycleIsCcwAux_congr {hes1 hes2 : List Dcel2DHeModel}
    {arcs : List VkSsiArcModel} {vMin nHe1 nHe2 : Nat}
    (hN : nHe1 = nHe2) (hL : hes2.length = hes1.length)
    (hEq : ∀ (e : Nat) (h1 : e < hes1.length) (h2 : e < hes2.length),
      (hes2[e]'h2).vFrom = (hes1[e]'h1).vFrom ∧ (hes2[e]'h2).twin = (hes1[e]'h1).twin ∧
      (hes2[e]'h2).next = (hes1[e]'h1).next ∧ (hes2[e]'h2).prev = (hes1[e]'h1).prev) :
    ∀ steps cur acc,
      vkSsiCycleIsCcwAux hes1 arcs vMin nHe1 steps cur acc =
      vkSsiCycleIsCcwAux hes2 arcs vMin nHe2 steps cur acc
  | 0, _, _ => rfl
  | k + 1, cur, acc => by
    subst hN; unfold vkSsiCycleIsCcwAux; dsimp only
    split
    · rfl
    · have hGetEq : ∀ x, x < hes1.length →
          let a := hes1.getD x default; let b := hes2.getD x default
          b.vFrom = a.vFrom ∧ b.twin = a.twin ∧ b.next = a.next ∧ b.prev = a.prev := by
        intro x hx; rw [dc2_getD_eq hes1 hx, dc2_getD_eq hes2 (by omega)]; exact hEq x hx (by omega)
      by_cases hc : cur < hes1.length
      · have h1 := hGetEq cur hc
        rw [h1.1, h1.2.2.1, h1.2.2.2]
        split
        · split
          · rfl
          · by_cases hpr : (hes1.getD cur default).prev < hes1.length
            · rw [(hGetEq _ hpr).2.1]; split
              · rfl
              · exact dc2_cycleIsCcwAux_congr rfl hL hEq k _ _
            · have hpr1 : hes1.getD (hes1.getD cur default).prev default = default := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              have hpr2 : hes2.getD (hes1.getD cur default).prev default = default := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              rw [hpr1, hpr2]; split
              · rfl
              · exact dc2_cycleIsCcwAux_congr rfl hL hEq k _ _
        · exact dc2_cycleIsCcwAux_congr rfl hL hEq k _ _
      · have h1 : hes1.getD cur default = default := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have h2 : hes2.getD cur default = default := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [h1, h2]
        split
        · split
          · rfl
          · by_cases hpr : (default : Dcel2DHeModel).prev < hes1.length
            · rw [(hGetEq _ hpr).2.1]; split
              · rfl
              · exact dc2_cycleIsCcwAux_congr rfl hL hEq k _ _
            · have hpr1 : hes1.getD (default : Dcel2DHeModel).prev default = default := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              have hpr2 : hes2.getD (default : Dcel2DHeModel).prev default = default := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              rw [hpr1, hpr2]; split
              · rfl
              · exact dc2_cycleIsCcwAux_congr rfl hL hEq k _ _
        · exact dc2_cycleIsCcwAux_congr rfl hL hEq k _ _

private theorem vkSsi_arrange_constructed_to_all_ok
    {eu4 : Dcel2DEulerModel} {hes4 : List Dcel2DHeModel} {cyc4 : List Dcel2DCycleModel}
    {stars2 : List Dcel2DStarEntryModel} {sid : Nat}
    (hHes4L : hes4.length = eu4.nHe) (hSt2L : stars2.length = eu4.nHe)
    (hWired : VkSsiStarWiredTwinsOk hes4 eu4.nVerts eu4.nFaces)
    (hCycles : Dcel2DCyclesOk hes4 cyc4 eu4.nFaces eu4.nComponents)
    (hEuler : Dcel2DEulerOk eu4 cyc4)
    (hPart4 : VkSsiStarPartitionFrom hes4 stars2 eu4.nVerts hes4.length 0 0)
    (hMerge : Dcel2DCoplanarMergeOk (vkSsiArrangeFaces sid eu4.nFaces) hes4 0)
    (hFC : Dcel2DFaceCyclesOk cyc4 (vkSsiArrangeFaces sid eu4.nFaces)) :
    let faces' := vkSsiArrangeFaces sid eu4.nFaces
    Dcel2DAllOk eu4 hes4 cyc4 stars2 faces' 0 ∧
    planarEulerHolds eu4.nVerts (eu4.nHe / 2) eu4.nFaces eu4.nComponents ∧
    planarCycleCountHolds eu4.nCycles eu4.nFaces eu4.nComponents := by
  have hCon : VkSsiConstructedOk ⟨eu4, hes4, cyc4, stars2, vkSsiArrangeFaces sid eu4.nFaces, 0⟩ :=
    ⟨by dsimp only; omega, hEuler.1, hEuler.2.1, hEuler.2.2.1, hEuler.2.2.2.1, hEuler.2.2.2.2.1,
     hEuler.2.2.2.2.2.1, hEuler.2.2.2.2.2.2.1, hEuler.2.2.2.2.2.2.2.1, hEuler.2.2.2.2.2.2.2.2.1,
     hHes4L, hSt2L, hEuler.2.2.2.2.2.2.2.2.2.1, dc2_arrangeFaces_length sid eu4.nFaces,
     hEuler.2.2.2.2.2.2.2.2.2.2.1, hEuler.2.2.2.2.2.2.2.2.2.2.2.1,
     hWired, hCycles, hPart4, hMerge, hFC,
     hEuler.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEuler.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hAll := vkSsi_arrange_uv_dcel_all_ok _ hCon
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1⟩

/-- 24. [Tier 1, EXPORT] `brep_vkssi_arrange_uv_dcel` end-to-end 2D algebraic DCEL arrangement
producer WP certifying `Dcel2DAllOk`, `planarEulerHolds`, `planarCycleCountHolds`, and
`vkSsiRayClimbCwRef`. -/
public theorem brep_vkssi_arrange_uv_dcel_wp (Γ : Env)
    (hBuild : Γ.Has "brep_vkssi_dcel_build_twins_stars" brepVkSsiDcelBuildTwinsStarsSpec)
    (hSort : Γ.Has "brep_vkssi_dcel_sort_wire_stars" brepVkSsiDcelSortWireStarsSpec)
    (hExt : Γ.Has "brep_vkssi_dcel_extract_cycles" brepVkSsiDcelExtractCyclesSpec)
    (hBind : Γ.Has "brep_vkssi_dcel_bind_holes" brepVkSsiDcelBindHolesSpec) :
    ∀ xs m Q X, brepVkSsiArrangeUvDcelSpec xs m Q X →
      Func.wp Γ brep_vkssi_arrange_uv_dcel.body xs m Q X := by
  dsimp [brep_vkssi_arrange_uv_dcel]
  rintro ⟨vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨hvNe, haNe, houtNe, hscrNe, euPtr, hesPtr, cycPtr, starsPtr, facPtr,
      degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv, heCap, cycCap, faceCap, vCap, hCap,
      verts, arcs, R, heuNe, hhesNe, hcycNe, hstNe, hfacNe, hdegNe, hoffNe, hhcNe, hufNe, hcmNe,
      hm0, hRoR, hQ⟩)
  · unfold Func.wp brep_vkssi_arrange_uv_dcel_body
    apply dc2_wp_cmp_guard hQ3; intro h1; apply dc2_wp_cmp_guard hQ3; intro h2
    apply dc2_wp_cmp_guard hQ3; intro h3; apply dc2_wp_cmp_guard hQ3; intro h4; exfalso
    rcases hNull with rfl | rfl | rfl | rfl
    · exact dc2_eq_f h1 rfl
    · exact dc2_eq_f h2 rfl
    · exact dc2_eq_f h3 rfl
    · exact dc2_eq_f h4 rfl
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq :
        (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
         VkSsiWordSlots euPtr 8 ⋆ VkSsiU32Slots hesPtr (8 * heCap) ⋆
         VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
         VkSsiU32Slots facPtr (8 * faceCap) ⋆
         VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
         Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : (_ ⋆ Eq mR) m)
    have hmOpen := vkSsi_dcel_scrPtrs_to_hdr (fperm% hmEq)
    obtain ⟨hHeCap, hCycCap, hFacCap, hLdOut⟩ := vkSsi_dcel_outHdr_loads (fperm% hmOpen)
    obtain ⟨hVCap, hHCap, hLdScr⟩ := vkSsi_dcel_scrHdr_loads (fperm% hmOpen)
    have hF3_0 : Q (3#64, ()) m :=
      hQ 3#64 m (Or.inr (Or.inl rfl)) (fun hc => by cases hc) (fun _ => hm0)
    have hF5_0 : Q (5#64, ()) m :=
      hQ 5#64 m (Or.inr (Or.inr (Or.inl rfl))) (fun hc => by cases hc) (fun _ => hm0)
    unfold Func.wp brep_vkssi_arrange_uv_dcel_body
    -- 14 null checks
    apply dc2_wp_cmp_guard hF3_0; intro _; apply dc2_wp_cmp_guard hF3_0; intro _
    apply dc2_wp_cmp_guard hF3_0; intro _; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_load64 hLdOut.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.1; apply dc2_wp_cmp_guard hF3_0
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.2.1; apply dc2_wp_cmp_guard hF3_0
    intro _
    apply vkSsi_wp_load64 hLdScr.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdScr.2.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdScr.2.2.1; apply dc2_wp_cmp_guard hF3_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdScr.2.2.2.1; apply dc2_wp_cmp_guard hF3_0
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdScr.2.2.2.2.1; apply dc2_wp_cmp_guard hF3_0
    intro _
    -- 4 bounds checks
    apply dc2_wp_cmp_guard hF3_0; intro hnvLoG
    have hnvLo : 2 ≤ nvBv.toNat := by have h := dc2_ult_f hnvLoG; dsimp only [Arg.val] at h; exact h
    apply dc2_wp_cmp_guard hF3_0; intro hnvHiG
    have hnvHi : nvBv.toNat ≤ vkSsiMaxVerts := by
      have h := dc2_ugt_f hnvHiG; dsimp only [Arg.val] at h
      rw [show (4096 : BitVec 64).toNat = 4096 from rfl] at h; exact h
    apply dc2_wp_cmp_guard hF3_0; intro hnaLoG
    have hnaLo : 2 ≤ naBv.toNat := by have h := dc2_ult_f hnaLoG; dsimp only [Arg.val] at h; exact h
    apply dc2_wp_cmp_guard hF3_0; intro hnaHiG
    have hnaHi : naBv.toNat ≤ vkSsiMaxArcs := by
      have h := dc2_ugt_f hnaHiG; dsimp only [Arg.val] at h
      rw [show (8192 : BitVec 64).toNat = 8192 from rfl] at h; exact h
    obtain ⟨hRo1, hRo2⟩ := hRoR mR hRm
    obtain ⟨hVertsL, hRoV⟩ := hRo1 hnvHi
    obtain ⟨hArcsL, hRoA⟩ := hRo2 hnaHi
    -- n_he = n_arcs * 2 and 5 capacity checks
    have hNhe2 : (naBv * (2 : BitVec 64)).toNat = 2 * arcs.length := by
      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, ← hArcsL,
        Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]; omega
    have hNheEq : naBv * (2 : BitVec 64) = BitVec.ofNat 64 (2 * arcs.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [hNhe2, vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)]
    apply vkSsi_wp_mul64
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.2.2.1
    apply dc2_wp_cmp_guard hF5_0; intro hHeCapOk
    have hHeLe : 2 * arcs.length ≤ heCap := by
      have h := dc2_ult_f hHeCapOk; dsimp only [Arg.val] at h
      rwa [hNhe2, vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdScr.2.2.2.2.2.2.1
    apply dc2_wp_cmp_guard hF5_0; intro hHCapOk
    have hHLe : 2 * arcs.length ≤ hCap := by
      have h := dc2_ult_f hHCapOk; dsimp only [Arg.val] at h
      rwa [hNhe2, vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdScr.2.2.2.2.2.1
    apply dc2_wp_cmp_guard hF5_0; intro hVCapOk
    have hVLe : verts.length ≤ vCap := by
      have h := dc2_ult_f hVCapOk; dsimp only [Arg.val] at h
      rwa [← hVertsL, vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.2.2.2.1
    apply dc2_wp_cmp_guard hF5_0; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOut.2.2.2.2.2.2.2
    apply dc2_wp_cmp_guard hF5_0; intro _
    -- Stage 1: brep_vkssi_dcel_build_twins_stars
    apply wp_call_of_spec; apply hBuild
    dsimp only [vals, Arg.val, brepVkSsiDcelBuildTwinsStarsSpec]
    refine ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
      heCap, cycCap, faceCap, vCap, hCap, verts, arcs, _,
      by rw [hVertsL, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      by rw [hArcsL, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      by omega, by omega, by omega, by omega, hHeLe, hVLe, fperm% hmOpen,
      fun _ hmR' => ⟨dc2_ro_vert_lift (fperm% hmR') hRoV, dc2_ro_arc_lift (fperm% hmR') hRoA⟩,
      fun rc1 m1 hrc1 hOk1 hErr1 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hNe1
      have hne : rc1 ≠ 1#64 := by have h := dc2_ne_t hNe1; dsimp only [Arg.val] at h; exact h
      apply vkSsi_wp_ret1
      exact hQ rc1 m1 hrc1 (fun h1 => absurd h1 hne) (fun _ =>
        vkSsi_sep_eq_to_pred hRm (fperm% (vkSsi_dcel_scrPtrs_of_hdr (fperm% (hErr1 hne)))))
    intro hEq1
    have h1 : rc1 = 1#64 := by have h := dc2_ne_f hEq1; dsimp only [Arg.val] at h; exact h
    obtain ⟨eu1, stars1, deg, off, compMap, hAllV, hAllA, hEu1V, hEu1He, hCmpLo, hCmpHi,
      hPad0, hPad1, hPad2, hUnw1, hPre1, hJets1, hCmL, hCmBnd, hCmEq1, hNcEq1, _, _, _, hm1⟩ :=
      hOk1 h1
    have hLdO1 := vkSsi_dcel_outHdr_loads (fperm% hm1)
    have hLdS1 := vkSsi_dcel_scrHdr_loads (fperm% hm1)
    -- Stage 2: brep_vkssi_dcel_sort_wire_stars
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdO1.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdO1.2.2.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS1.2.2.2.1
    apply vkSsi_wp_load64 hLdS1.2.2.1
    apply wp_call_of_spec; apply hSort
    dsimp only [vals, Arg.val, brepVkSsiDcelSortWireStarsSpec]
    have hOffL : off.length = verts.length := hPre1.2.2.2.2.2.2.1
    refine ⟨vkSsiInitHes arcs, stars1, off, deg, heCap, vCap, _,
      by rw [hOffL, hVertsL, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      by rw [vkSsiInitHes_length, hNheEq], by rw [hOffL]; exact hUnw1,
      by rw [hOffL]; exact hPre1, fperm% hm1, fun rc2 m2 hrc2 hOk2 hErr2 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hNe2
      have hne : rc2 ≠ 1#64 := by have h := dc2_ne_t hNe2; dsimp only [Arg.val] at h; exact h
      apply vkSsi_wp_ret1
      have hE := hErr2 hne
      have hE1 := vkSsiDcelEulerAt_to_slots (fperm% hE)
      have hE2 := vkSsiU64CapArray_to_slots (base := degPtr) (fperm% hE1)
      have hE3 := vkSsiU64CapArray_to_slots (base := offPtr) (fperm% hE2)
      have hE4 := vkSsiU64CapArray_to_slots (base := cmPtr) (fperm% hE3)
      exact hQ rc2 m2 hrc2 (fun h1 => absurd h1 hne) (fun _ =>
        vkSsi_sep_eq_to_pred hRm (fperm% (vkSsi_dcel_scrPtrs_of_hdr (fperm% hE4))))
    intro hEq2
    have h2 : rc2 = 1#64 := by have h := dc2_ne_f hEq2; dsimp only [Arg.val] at h; exact h
    obtain ⟨hes2, stars2, hhes2L, hst2L, hPres12, hStPres12, hWired2, hFl2, hPart2, hm2⟩ := hOk2 h2
    rw [vkSsiInitHes_length] at hhes2L hst2L
    rw [hOffL] at hWired2 hPart2
    have hLdO2 := vkSsi_dcel_outHdr_loads (fperm% hm2)
    -- Stage 3: brep_vkssi_dcel_extract_cycles
    apply vkSsi_wp_load64 hLdO2.2.2.2.1; apply vkSsi_wp_add64
    apply wp_call_of_spec; apply hExt
    dsimp only [vals, Arg.val, brepVkSsiDcelExtractCyclesSpec]
    refine ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
      heCap, cycCap, faceCap, vCap, hCap, eu1, hes2, verts, arcs, compMap, _, rfl,
      by omega, by omega, by omega, by omega, hhes2L, by rw [hhes2L, hNheEq], by omega,
      hEu1V, by omega, hCmpLo, hCmpHi, hAllV, hAllA, hWired2, hFl2, hCmL, hCmBnd, fperm% hm2,
      fun _ hmR' => ⟨dc2_ro_vert_lift (fperm% hmR') hRoV, dc2_ro_arc_lift (fperm% hmR') hRoA⟩,
      fun rc3 m3 hrc3 hOk3 hErr3 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hNe3
      have hne : rc3 ≠ 1#64 := by have h := dc2_ne_t hNe3; dsimp only [Arg.val] at h; exact h
      apply vkSsi_wp_ret1
      have hE := hErr3 hne
      have hE1 := vkSsiDcelStarArray_to_slots (fperm% hE)
      have hE2 := vkSsiU64CapArray_to_slots (base := degPtr) (fperm% hE1)
      have hE3 := vkSsiU64CapArray_to_slots (base := offPtr) (fperm% hE2)
      have hE4 := vkSsiU64CapArray_to_slots (base := cmPtr) (fperm% hE3)
      exact hQ rc3 m3 hrc3 (fun h1 => absurd h1 hne) (fun _ =>
        vkSsi_sep_eq_to_pred hRm (fperm% (vkSsi_dcel_scrPtrs_of_hdr (fperm% hE4))))
    intro hEq3
    have h3 : rc3 = 1#64 := by have h := dc2_ne_f hEq3; dsimp only [Arg.val] at h; exact h
    obtain ⟨hes3, cyc3, heCyc3, nCcw, hhes3L, hPres23, hSt3, hCyc3Min, hm3⟩ := hOk3 h3
    let eu3 : Dcel2DEulerModel := { eu1 with nCycles := cyc3.length, pad0 := nCcw }
    let eu3' : Dcel2DEulerModel := { eu1 with nCycles := cyc3.length, pad0 := 0 }
    have hLdO3 := vkSsi_dcel_outHdr_loads (fperm% hm3)
    obtain ⟨hEu3In, hLdEu3⟩ := vkSsiDcelEulerAt_loads (fperm% hm3)
    -- u64 n_ccw = out->eu->pad0; out->eu->pad0 = 0ULL;
    apply vkSsi_wp_load64 hLdO3.2.2.2.1; apply vkSsi_wp_add64
    apply vkSsi_wp_load64 hLdEu3.2.2.2.2.2
    apply vkSsi_wp_load64 hLdO3.2.2.2.1; apply vkSsi_wp_add64
    apply vkSsi_wp_store_euler_fld euPtr (i := 5) eu3' (by decide) rfl
      ⟨hEu3In.1, hEu3In.2.1, hEu3In.2.2.1, hEu3In.2.2.2.1, hEu3In.2.2.2.2.1,
       by dsimp only [eu3']; decide, hEu3In.2.2.2.2.2.2⟩
      (by simp only [Arg.val, vkSsiDcelEulerWords, List.set_cons_succ, List.set_cons_zero,
            eu3']; rfl) (fperm% hm3)
    intro m3' hm3'
    -- Stage 4: return brep_vkssi_dcel_bind_holes(arcs, n_arcs, n_he, n_ccw, out, scr);
    apply wp_call_of_spec; apply hBind
    dsimp only [vals, Arg.val, brepVkSsiDcelBindHolesSpec]
    right
    refine ⟨haNe, houtNe, hscrNe, euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr,
      ufPtr, cmPtr, surfBv, heCap, cycCap, faceCap, vCap, hCap, eu3', arcs, hes3, cyc3, heCyc3, _,
      heuNe, hhesNe, hcycNe, hfacNe, hhcNe, ?_, fperm% hm3',
      fun _ hmR' _ _ => dc2_ro_arc_lift (fperm% hmR') hRoA, fun rc4 m4 hrc4 hOk4 hErr4 => ?_⟩
    · intro _
      have hNccwTo : (BitVec.ofNat 64 nCcw).toNat = nCcw :=
        vkSsi_bv64_ofNat_toNat hEu3In.2.2.2.2.2.1
      refine ⟨hArcsL, by rw [hhes3L, hhes2L, ← hNhe2],
        by dsimp only [eu3']; rw [hEu1He, ← hNhe2],
        rfl, by rw [hSt3.2.2.2.2.2.1, hhes3L, hhes2L, ← hNhe2], fun a ha hnv => ?_,
        by dsimp [eu3']; rw [hEu1V, hNccwTo]; exact hSt3⟩
      obtain ⟨_, _, h1, h2, h3⟩ := (hAllA a ha).2.2.2.2.2.2.1 hnv; exact ⟨h1, h2, h3⟩
    · apply vkSsi_wp_ret1
      refine hQ rc4 m4 hrc4 (fun h4 => ?_) (fun hne4 => ?_)
      · obtain ⟨hes4, cyc4, hhes4L, hcyc4L, hPres34, hCycPres34, hWired4, hCycles4, hEuler4,
          hMerge4, hFC4, hClimb4, hm4⟩ := hOk4 h4
        have hNccwTo : (BitVec.ofNat 64 nCcw).toNat = nCcw :=
          vkSsi_bv64_ofNat_toNat hEu3In.2.2.2.2.2.1
        let eu4 : Dcel2DEulerModel := { eu3' with nFaces := (BitVec.ofNat 64 nCcw).toNat + 1 }
        have hPart3 : VkSsiStarPartitionFrom hes3 stars2 verts.length hes3.length 0 0 := by
          rw [hhes3L]
          exact vkSsi_starPartition_preserve hhes3L (fun e h1 h2 =>
            let h := hPres23 e h1 h2; ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩) hes2.length 0 0 hPart2
        have hPart4 : VkSsiStarPartitionFrom hes4 stars2 eu4.nVerts hes4.length 0 0 := by
          dsimp only [eu4, eu3']; rw [hEu1V, hhes4L]
          exact vkSsi_starPartition_preserve hhes4L (fun e h1 h2 =>
            let h := hPres34 e h1 h2; ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩) hes3.length 0 0 hPart3
        obtain ⟨hAllOk, hPlEul, hPlCyc⟩ := vkSsi_arrange_constructed_to_all_ok
          (sid := surfBv.toNat % 2 ^ 32) (by dsimp [eu4, eu3']; omega)
          (by dsimp [eu4, eu3']; omega) hWired4 hCycles4 hEuler4 hPart4 hMerge4 hFC4
        have hInitPres : ∀ (e : Nat) (he : e < (vkSsiInitHes arcs).length) (he' : e < hes4.length),
            let h0 := (vkSsiInitHes arcs)[e]'he; let h' := hes4[e]'he'
            h'.vFrom = h0.vFrom ∧ h'.vTo = h0.vTo ∧ h'.twin = h0.twin ∧
            h'.curveId = h0.curveId ∧ (h'.flags &&& 3#32) = (h0.flags &&& 3#32) := by
          intro e he he'
          have h12 := hPres12 e he (by rw [hhes2L, ← vkSsiInitHes_length]; exact he)
          have h23 := hPres23 e (by rw [hhes2L, ← vkSsiInitHes_length]; exact he)
            (by rw [hhes3L, hhes2L, ← vkSsiInitHes_length]; exact he)
          have h34 := hPres34 e (by rw [hhes3L, hhes2L, ← vkSsiInitHes_length]; exact he) he'
          exact ⟨h34.1.trans (h23.1.trans h12.1), h34.2.1.trans (h23.2.1.trans h12.2.1),
            h34.2.2.1.trans (h23.2.2.1.trans h12.2.2.1),
            h34.2.2.2.2.2.1.trans (h23.2.2.2.2.2.1.trans h12.2.2.2.1),
            by rw [h34.2.2.2.2.2.2, h23.2.2.2.2.2.2, h12.2.2.2.2]⟩
        have hJets2 : VkSsiStarsMatchArcJets arcs stars2 := fun i hi =>
          let ⟨j, hj, hEq⟩ := hStPres12 i hi; by rw [hEq]; exact hJets1 j hj
        have hSt3Per := hSt3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hNx34 : ∀ (c : Nat) (hc3 : c < cyc3.length) (hc4 : c < cyc4.length) (s : Nat),
            s < (cyc4[c]'hc4).cycleLen →
            dcel2dNextIter hes4 s (cyc4[c]'hc4).repHe =
              dcel2dNextIter hes3 s (cyc3[c]'hc3).repHe := fun c hc3 hc4 s hs => by
          have hcp := hCycPres34 c hc3 hc4
          rw [hcp.1]
          exact dc2_nextIter_congr hhes4L (fun e h1 h2 => (hPres34 e h1 h2).2.2.2.1) s _
            (fun j hj => ((hSt3Per c hc3).2.2.2.2.2.2.1.2.2.2.2.1 j
              (by rw [← hcp.2.1]; omega)).1)
        have hCyc4Min : ∀ (c : Nat) (hc : c < cyc4.length),
            let cyc := cyc4[c]'hc
            ∃ vMin, vMin < verts.length ∧
              (∃ s < cyc.cycleLen,
                (hes4.getD (dcel2dNextIter hes4 s cyc.repHe) default).vFrom = vMin) ∧
              cyc.compId = (vkSsiCompMapOfArcs verts.length arcs).1.getD vMin 0 ∧
              cyc.orient = vkSsiCycleIsCcwRef hes4 arcs cyc.repHe cyc.cycleLen vMin hes4.length ∧
              ∀ s, s < cyc.cycleLen →
                let vc := (hes4.getD (dcel2dNextIter hes4 s cyc.repHe) default).vFrom
                vc < verts.length ∧
                (vc ≠ vMin →
                  ¬ vkSsiVertLexLt (verts.getD vc default) (verts.getD vMin default)) := by
          intro c hc4
          have hc3 : c < cyc3.length := by omega
          have hcp := hCycPres34 c hc3 hc4
          obtain ⟨vMin, hvmLt, ⟨s0, hs0, hEq0⟩, hCm0, hCcw0, hMin0⟩ := hCyc3Min c hc3
          refine ⟨vMin, hvmLt, ?_, by rw [hcp.2.2.2, hCm0, hCmEq1], ?_, fun s hs => ?_⟩
          · have hs0' : s0 < (cyc4[c]'hc4).cycleLen := by rw [hcp.2.1]; exact hs0
            have hIt := hNx34 c hc3 hc4 s0 hs0'
            have hBnd := ((hSt3Per c hc3).2.2.2.2.2.2.1.2.2.2.2.1 s0 hs0).1
            exact ⟨s0, hs0', by
              rw [hIt, dc2_getD_eq hes4 (by omega), (hPres34 _ hBnd (by omega)).1,
                ← dc2_getD_eq hes3 hBnd]; exact hEq0⟩
          · rw [hcp.2.2.1, hCcw0, hcp.1, hcp.2.1]
            exact dc2_cycleIsCcwAux_congr hhes4L.symm hhes4L (fun e h1 h2 =>
              let h := hPres34 e h1 h2; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) _ _ _
          · have hs3 : s < (cyc3[c]'hc3).cycleLen := by rw [← hcp.2.1]; exact hs
            have hIt := hNx34 c hc3 hc4 s hs
            have hBnd := ((hSt3Per c hc3).2.2.2.2.2.2.1.2.2.2.2.1 s hs3).1
            rw [hIt, dc2_getD_eq hes4 (by omega), (hPres34 _ hBnd (by omega)).1,
              ← dc2_getD_eq hes3 hBnd]; exact hMin0 s hs3
        have hHeCycHoist : ∃ heCyc : List Nat, heCyc.length = hes4.length ∧
            (∀ (c' : Nat) (hc' : c' < cyc4.length), ∀ s < (cyc4[c']'hc').cycleLen,
              heCyc.getD (dcel2dNextIter hes4 s (cyc4[c']'hc').repHe) cyc4.length = c') ∧
            (∀ (c : Nat) (hc : c < cyc4.length), (cyc4[c]'hc).orient = 0 →
              vkSsiRayClimbCwRef arcs c cyc4 heCyc = some (cyc4[c]'hc).faceId) :=
          ⟨heCyc3, by rw [hhes4L]; exact hSt3.2.2.2.2.2.1, fun c' hc4 s hs => by
            have hc3 : c' < cyc3.length := by omega
            have hcp := hCycPres34 c' hc3 hc4
            rw [hNx34 c' hc3 hc4 s hs, hcyc4L]
            exact (hSt3Per c' hc3).2.2.2.2.2.2.2 s (by rw [← hcp.2.1]; exact hs),
           fun c hc ho0 => (hClimb4 c hc ho0).2⟩
        have hm4a := vkSsiU64CapArray_to_slots (base := degPtr) (fperm% hm4)
        have hm4b := vkSsiU64CapArray_to_slots (base := offPtr) (fperm% hm4a)
        have hm4c := vkSsiU64CapArray_to_slots (base := hcPtr) (fperm% hm4b)
        have hm4d := vkSsiU64CapArray_to_slots (base := cmPtr) (fperm% hm4c)
        exact ⟨eu4, hes4, cyc4, stars2, by omega, by omega, by omega, by omega, hAllV, hAllA,
          hEu1V, hEu1He, hNcEq1, hInitPres, hJets2, hAllOk, hPlEul, hPlCyc, hCyc4Min,
          hHeCycHoist,
          vkSsi_sep_eq_to_pred hRm (fperm% (vkSsi_dcel_scrPtrs_of_hdr (fperm% hm4d)))⟩
      · have hE := hErr4 hne4
        have hE1 := vkSsiDcelStarArray_to_slots (fperm% hE)
        have hE2 := vkSsiU64CapArray_to_slots (base := degPtr) (fperm% hE1)
        have hE3 := vkSsiU64CapArray_to_slots (base := offPtr) (fperm% hE2)
        have hE4 := vkSsiU64CapArray_to_slots (base := cmPtr) (fperm% hE3)
        exact vkSsi_sep_eq_to_pred hRm (fperm% (vkSsi_dcel_scrPtrs_of_hdr (fperm% hE4)))

#assert_std3 brep_vkssi_dcel_bind_holes_wp
#assert_std3 brep_vkssi_arrange_uv_dcel_wp

end LeanQbe.T.Examples.BRep.Proofs
