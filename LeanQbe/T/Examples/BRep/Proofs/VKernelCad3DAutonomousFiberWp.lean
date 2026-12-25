/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCollectYWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# VKernelCad3DAutonomousFiberWp — Tier-1 WP Proof for Function `27` (`build_autonomous_fibers`)

100% Tier-1 full functional `Γ`-parametric FrameCalc V2.10 (`framecalc.check true`,
`framecalc.foldPk true`, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
WP proof for `27. brep_vkcad3d_build_autonomous_fibers` (`vkCad3d_build_autonomous_fibers_wp`),
including fail-closed `BREP_ERR_DEGENERATE (3)` propagation on tori or tilted cones.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. `AutoCtxHdr` & `AutoFibersPack` Separation-Logic Helpers -/

private theorem af_yTotal_append (a b : List VkCad3dFiber2DInModel) :
    vkCad3dFibersYTotal (a ++ b) = vkCad3dFibersYTotal a + vkCad3dFibersYTotal b := by
  have hG : ∀ (l : List VkCad3dFiber2DInModel) (init : Nat),
      l.foldl (fun acc fi => acc + fi.yVals.length) init =
        init + l.foldl (fun acc fi => acc + fi.yVals.length) 0 := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x r ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih (init + x.yVals.length), ih (0 + x.yVals.length)]; omega
  unfold vkCad3dFibersYTotal; rw [List.foldl_append, hG]

private theorem af_yTotal_snoc (fs : List VkCad3dFiber2DInModel) (fi : VkCad3dFiber2DInModel) :
    vkCad3dFibersYTotal (fs ++ [fi]) = vkCad3dFibersYTotal fs + fi.yVals.length := by
  rw [af_yTotal_append]; simp [vkCad3dFibersYTotal]

private theorem af_pack_snoc (fPtr yPtr : BitVec 64) (fs : List VkCad3dFiber2DInModel)
    (fi : VkCad3dFiber2DInModel) :
    VkCad3dAutoFibersPackAt fPtr yPtr (fs ++ [fi]) =
      (VkCad3dAutoFibersPackAt fPtr yPtr fs ⋆
       VkCad3dFiber2DAt (fPtr + BitVec.ofNat 64 (32 * fs.length))
         (yPtr + BitVec.ofNat 64 (8 * vkCad3dFibersYTotal fs)) fi.sxQ fi.dimX fi.yVals.length ⋆
       VkCad3dI64ArrayAt (yPtr + BitVec.ofNat 64 (8 * vkCad3dFibersYTotal fs)) fi.yVals) := by
  induction fs generalizing fPtr yPtr with
  | nil =>
    funext m
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkCad3dAutoFibersPackAt, vkCad3dFibersYTotal, List.foldl_nil]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons a r ih =>
    funext m
    simp only [List.cons_append, List.length_cons, VkCad3dAutoFibersPackAt]
    rw [ih (fPtr + 32#64) (yPtr + BitVec.ofNat 64 (8 * a.yVals.length))]
    have hPf : fPtr + 32#64 + BitVec.ofNat 64 (32 * r.length) =
        fPtr + BitVec.ofNat 64 (32 * (r.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
    have hTot : vkCad3dFibersYTotal (a :: r) = a.yVals.length + vkCad3dFibersYTotal r := by
      have := af_yTotal_append [a] r; simpa [vkCad3dFibersYTotal] using this
    have hPy : yPtr + BitVec.ofNat 64 (8 * a.yVals.length) +
        BitVec.ofNat 64 (8 * vkCad3dFibersYTotal r) =
        yPtr + BitVec.ofNat 64 (8 * vkCad3dFibersYTotal (a :: r)) := by
      rw [hTot, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    rw [hPf, hPy]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem af_fiber2d_to_slot (p yPtr : BitVec 64) (sxQ : Int) (dimX ny : Nat)
    (m : Mem 64) (h : VkCad3dFiber2DAt p yPtr sxQ dimX ny m) : VkCad3dWord64Slots p 4 m := by
  have h4 : VkCad3dWord64Slots p 4 =
      ((fun mx => ∃ w, cell64 p w mx) ⋆ (fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 24#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
    funext mx; exact propext ⟨fun h' => by fperm h', fun h' => by fperm h'⟩
  rw [h4]; rcases h with ⟨_, _, _, hC⟩
  obtain ⟨m0, r0, u0, d0, c0, hr0⟩ := sep_iff.mp (fperm% hC : (cell64 p _ ⋆ _) m)
  obtain ⟨m1, r1, u1, d1, c1, hr1⟩ := sep_iff.mp (fperm% hr0 : (cell64 (p + 8#64) _ ⋆ _) r0)
  obtain ⟨m2, m3, u2, d2, c2, c3⟩ := sep_iff.mp hr1
  have hOut : ((fun mx => ∃ w, cell64 p w mx) ⋆ ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
      ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 24#64) w mx)))) m :=
    sep_iff.mpr ⟨m0, r0, u0, d0, ⟨_, c0⟩,
      sep_iff.mpr ⟨m1, r1, u1, d1, ⟨_, c1⟩,
        sep_iff.mpr ⟨m2, m3, u2, d2, ⟨_, c2⟩, ⟨_, c3⟩⟩⟩⟩
  fperm hOut

private def afFibersHdrsAt (fPtr yPtr : BitVec 64) : List VkCad3dFiber2DInModel → Mem 64 → Prop
  | [] => emp
  | fi :: rest =>
      VkCad3dFiber2DAt fPtr yPtr fi.sxQ fi.dimX fi.yVals.length ⋆
      afFibersHdrsAt (fPtr + 32#64) (yPtr + BitVec.ofNat 64 (8 * fi.yVals.length)) rest

private theorem af_flatMap_y_len (fs : List VkCad3dFiber2DInModel) :
    (fs.flatMap (·.yVals)).length = vkCad3dFibersYTotal fs := by
  induction fs with
  | nil => rfl
  | cons a r ih =>
    have hTot : vkCad3dFibersYTotal (a :: r) = a.yVals.length + vkCad3dFibersYTotal r := by
      have := af_yTotal_append [a] r; simpa [vkCad3dFibersYTotal] using this
    rw [List.flatMap_cons, List.length_append, ih, hTot]

private theorem af_pack_eq_hdrs_y (fPtr yPtr : BitVec 64) (fs : List VkCad3dFiber2DInModel) :
    VkCad3dAutoFibersPackAt fPtr yPtr fs =
      (afFibersHdrsAt fPtr yPtr fs ⋆ VkCad3dI64ArrayAt yPtr (fs.flatMap (·.yVals))) := by
  induction fs generalizing fPtr yPtr with
  | nil =>
    funext m
    simp only [VkCad3dAutoFibersPackAt, afFibersHdrsAt, List.flatMap_nil, VkCad3dI64ArrayAt]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons a r ih =>
    funext m
    simp only [VkCad3dAutoFibersPackAt, afFibersHdrsAt, List.flatMap_cons]
    rw [vkCad3d_i64Arr_append, ih (fPtr + 32#64) (yPtr + BitVec.ofNat 64 (8 * a.yVals.length))]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem af_hdrs_to_slots {fPtr yPtr : BitVec 64} {fs : List VkCad3dFiber2DInModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (afFibersHdrsAt fPtr yPtr fs ⋆ R) m) :
    (VkCad3dFiber2DSlots fPtr fs.length ⋆ R) m := by
  induction fs generalizing fPtr yPtr m R with
  | nil => simpa [afFibersHdrsAt, VkCad3dFiber2DSlots] using hm
  | cons a r ih =>
    simp only [afFibersHdrsAt, List.length_cons, VkCad3dFiber2DSlots] at hm ⊢
    have h1 := ih (R := VkCad3dFiber2DAt fPtr yPtr a.sxQ a.dimX a.yVals.length ⋆ R) (by fperm hm)
    obtain ⟨m1, m2, hu, hdj, hAt, hRest⟩ := sep_iff.mp (fperm% h1 :
      (VkCad3dFiber2DAt fPtr yPtr a.sxQ a.dimX a.yVals.length ⋆ _) m)
    have hSl : (VkCad3dWord64Slots fPtr 4 ⋆ _) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, af_fiber2d_to_slot _ _ _ _ _ _ hAt, hRest⟩
    fperm hSl

private theorem af_pack_to_slots {fPtr yPtr : BitVec 64} {fs : List VkCad3dFiber2DInModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dAutoFibersPackAt fPtr yPtr fs ⋆ R) m) :
    (VkCad3dFiber2DSlots fPtr fs.length ⋆
     VkCad3dWord64Slots yPtr (vkCad3dFibersYTotal fs) ⋆ R) m := by
  induction fs generalizing fPtr yPtr m R with
  | nil =>
    simp only [VkCad3dAutoFibersPackAt, List.length_nil, VkCad3dFiber2DSlots,
      vkCad3dFibersYTotal, List.foldl_nil, VkCad3dWord64Slots] at hm ⊢
    fperm hm
  | cons a r ih =>
    simp only [VkCad3dAutoFibersPackAt, List.length_cons, VkCad3dFiber2DSlots] at hm ⊢
    have hTot : vkCad3dFibersYTotal (a :: r) = a.yVals.length + vkCad3dFibersYTotal r := by
      have := af_yTotal_append [a] r; simpa [vkCad3dFibersYTotal] using this
    rw [hTot, vkCad3d_word64Slots_append]
    have h1 := ih (R := VkCad3dFiber2DAt fPtr yPtr a.sxQ a.dimX a.yVals.length ⋆
      VkCad3dI64ArrayAt yPtr a.yVals ⋆ R) (by fperm hm)
    have h2 := vkCad3d_i64Arr_to_slots (fperm% h1 : (VkCad3dI64ArrayAt yPtr a.yVals ⋆ _) m)
    obtain ⟨m1, m2, hu, hdj, hFAt, hRest⟩ := sep_iff.mp (fperm% h2 :
      (VkCad3dFiber2DAt fPtr yPtr a.sxQ a.dimX a.yVals.length ⋆ _) m)
    have hSl : (VkCad3dWord64Slots fPtr 4 ⋆ _) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, af_fiber2d_to_slot _ _ _ _ _ _ hFAt, hRest⟩
    fperm hSl

private theorem af_fiberSlots_add (base : BitVec 64) (a b : Nat) :
    VkCad3dFiber2DSlots base (a + b) =
      (VkCad3dFiber2DSlots base a ⋆
       VkCad3dFiber2DSlots (base + BitVec.ofNat 64 (32 * a)) b) :=
  vkCad3d_gen_slots_add (s := 32) (fun _ => rfl) (fun _ _ => rfl) a b

private theorem af_actx_loads {p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr : BitVec 64}
    {fCap yCap yU zsCap zCap zU xCap nx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dAutoCtxHdrAt p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
      fCap yCap yU zsCap zCap zU xCap nx ⋆ R) m) :
    fCap < 2 ^ 64 ∧ yCap < 2 ^ 64 ∧ xCap < 2 ^ 64 ∧
    loadVal m i64 (p + 8#64) = some fBufPtr ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 fCap) ∧
    loadVal m i64 (p + 24#64) = some yPoolPtr ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 yCap) ∧
    loadVal m i64 (p + 88#64) = some xIntsPtr ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 xCap) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hfC, hyC, _, _, _, _, hxC, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hfC, hyC, hxC,
    loadVal_cell64 (fperm% hF : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 88#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 96#64) _ ⋆ _) m)⟩

private theorem af_actx_store_nx {p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr : BitVec 64}
    {fCap yCap yU zsCap zCap zU xCap nx : Nat} (nx' : Nat) (hnx' : nx' < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dAutoCtxHdrAt p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
      fCap yCap yU zsCap zCap zU xCap nx ⋆ R) m) :
    storeOk m i64 (p + 104#64) ∧
    (VkCad3dAutoCtxHdrAt p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
      fCap yCap yU zsCap zCap zU xCap nx' ⋆ R)
      (storeMem m i64 (p + 104#64) (BitVec.ofNat 64 nx')) := by
  obtain ⟨m1, m2, hu, hdj, ⟨a1, a2, a3, a4, a5, a6, a7, _, hC⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨sOk, hSt⟩ := store_cell64 (BitVec.ofNat 64 nx')
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩) : (cell64 (p + 104#64) _ ⋆ _) m)
  refine ⟨sOk, ?_⟩
  obtain ⟨ma, mb, hua, hdja, hCa, hRa⟩ := sep_iff.mp (fperm% hSt :
    ((cell64 p pctxPtr ⋆ cell64 (p + 8#64) fBufPtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 fCap) ⋆
      cell64 (p + 24#64) yPoolPtr ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 yCap) ⋆
      cell64 (p + 40#64) (BitVec.ofNat 64 yU) ⋆ cell64 (p + 48#64) zsBufPtr ⋆
      cell64 (p + 56#64) (BitVec.ofNat 64 zsCap) ⋆ cell64 (p + 64#64) zPoolPtr ⋆
      cell64 (p + 72#64) (BitVec.ofNat 64 zCap) ⋆ cell64 (p + 80#64) (BitVec.ofNat 64 zU) ⋆
      cell64 (p + 88#64) xIntsPtr ⋆ cell64 (p + 96#64) (BitVec.ofNat 64 xCap) ⋆
      cell64 (p + 104#64) (BitVec.ofNat 64 nx')) ⋆ R) _)
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨a1, a2, a3, a4, a5, a6, a7, hnx', hCa⟩, hRa⟩

private theorem af_actx_store_yused
    {p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr : BitVec 64}
    {fCap yCap yU zsCap zCap zU xCap nx : Nat} (yU' : Nat) (hyU' : yU' < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dAutoCtxHdrAt p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
      fCap yCap yU zsCap zCap zU xCap nx ⋆ R) m) :
    storeOk m i64 (p + 40#64) ∧
    (VkCad3dAutoCtxHdrAt p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
      fCap yCap yU' zsCap zCap zU xCap nx ⋆ R)
      (storeMem m i64 (p + 40#64) (BitVec.ofNat 64 yU')) := by
  obtain ⟨m1, m2, hu, hdj, ⟨a1, a2, _, a4, a5, a6, a7, a8, hC⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨sOk, hSt⟩ := store_cell64 (BitVec.ofNat 64 yU')
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩) : (cell64 (p + 40#64) _ ⋆ _) m)
  refine ⟨sOk, ?_⟩
  obtain ⟨ma, mb, hua, hdja, hCa, hRa⟩ := sep_iff.mp (fperm% hSt :
    ((cell64 p pctxPtr ⋆ cell64 (p + 8#64) fBufPtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 fCap) ⋆
      cell64 (p + 24#64) yPoolPtr ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 yCap) ⋆
      cell64 (p + 40#64) (BitVec.ofNat 64 yU') ⋆ cell64 (p + 48#64) zsBufPtr ⋆
      cell64 (p + 56#64) (BitVec.ofNat 64 zsCap) ⋆ cell64 (p + 64#64) zPoolPtr ⋆
      cell64 (p + 72#64) (BitVec.ofNat 64 zCap) ⋆ cell64 (p + 80#64) (BitVec.ofNat 64 zU) ⋆
      cell64 (p + 88#64) xIntsPtr ⋆ cell64 (p + 96#64) (BitVec.ofNat 64 xCap) ⋆
      cell64 (p + 104#64) (BitVec.ofNat 64 nx)) ⋆ R) _)
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨a1, a2, hyU', a4, a5, a6, a7, a8, hCa⟩, hRa⟩

private theorem af_extract_in_zroot (evs : List VkCad3dRatEventModel) :
    ∀ x ∈ vkCad3dExtractXInts evs, -vkCad3dZRootBound ≤ x ∧ x ≤ vkCad3dZRootBound := by
  intro x hx; obtain ⟨e, _, hxe⟩ := List.mem_flatMap.mp hx; dsimp only at hxe
  have hP : ∀ v, x ∈ vkCad3dPushIfInZRoot v → -vkCad3dZRootBound ≤ x ∧ x ≤ vkCad3dZRootBound := by
    intro v hv; unfold vkCad3dPushIfInZRoot at hv; split at hv
    · simp only [List.mem_singleton] at hv; subst hv; exact ‹_›
    · simp at hv
  split at hxe
  · simp at hxe
  · split at hxe
    · exact hP _ hxe
    · rcases List.mem_append.mp hxe with h1 | h2
      · exact hP _ h1
      · split at h2
        · exact hP _ h2
        · simp at h2

private theorem af_toNat_2 : (2 : BitVec 64).toNat = 2 := rfl
private theorem af_toNat_64 : (64 : BitVec 64).toNat = 64 := rfl
private theorem af_toNat_256 : (256 : BitVec 64).toNat = 256 := rfl
private theorem af_toNat_2048 : (2048 : BitVec 64).toNat = 2048 := rfl
private theorem af_toNat_max :
    (18446744073709551615 : BitVec 64).toNat = 18446744073709551615 :=
  vkCad3d_bv64_ofNat_toNat (n := 18446744073709551615) (by omega)
private theorem af_toNat_unsup :
    (18446744073709551614 : BitVec 64).toNat = 18446744073709551614 :=
  vkCad3d_bv64_ofNat_toNat (n := 18446744073709551614) (by omega)

private theorem af_num_shift_eq :
    (2 : BitVec 64).toNat * (1099511627776 : BitVec 64).toNat % 2 ^ 64 =
      (BitVec.ofNat 64 (2 * 1099511627776)).toNat := by
  have h1 : (1099511627776 : BitVec 64).toNat = 1099511627776 :=
    vkCad3d_bv64_ofNat_toNat (by decide)
  rw [show (2 : BitVec 64).toNat = 2 from rfl, h1,
    vkCad3d_bv64_ofNat_toNat (by decide), Nat.mod_eq_of_lt (by decide)]

private theorem af_num_shift_fail {v : Int} (hv : vkCad3dInI64 v)
    (h : (2 : BitVec 64).toNat * (1099511627776 : BitVec 64).toNat % 2 ^ 64 <
      ((BitVec.ofInt 64 v).toNat + (1099511627776 : BitVec 64).toNat) % 2 ^ 64) :
    ¬ (-(1099511627776 : Int) ≤ v ∧ v ≤ 1099511627776) := by
  rw [af_num_shift_eq] at h
  exact vkCad3d_bv64_shift_fail hv (B := 1099511627776) (by decide) h

private theorem af_sx_bnd {xInts : List Int} {f : Nat}
    (hmPos : 0 < xInts.length) (hfLt : f < 2 * xInts.length + 1)
    (hXInZ : ∀ k (hk : k < xInts.length),
      -vkCad3dZRootBound ≤ xInts[k]'hk ∧ xInts[k]'hk ≤ vkCad3dZRootBound) :
    -(32768 : Int) ≤ vkCad3dAutoFiberSxQ xInts f ∧ vkCad3dAutoFiberSxQ xInts f ≤ 32768 := by
  unfold vkCad3dAutoFiberSxQ; simp only [show xInts.length ≠ 0 by omega, ↓reduceIte]
  by_cases h0 : f = 0
  · simp only [h0, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmPos,
      Option.getD_some]
    have := hXInZ 0 hmPos; unfold vkCad3dZRootBound at this; omega
  · by_cases hL : f + 1 = 2 * xInts.length + 1
    · simp only [h0, hL, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : xInts.length - 1 < xInts.length), Option.getD_some]
      have := hXInZ (xInts.length - 1) (by omega); unfold vkCad3dZRootBound at this; omega
    · by_cases ho : f % 2 = 1
      · simp only [h0, hL, ho, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : f / 2 < xInts.length), Option.getD_some]
        have := hXInZ (f / 2) (by omega); unfold vkCad3dZRootBound at this; omega
      · simp only [h0, hL, ho, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : f / 2 - 1 < xInts.length),
          List.getElem?_eq_getElem (by omega : f / 2 < xInts.length), Option.getD_some]
        have h1 := hXInZ (f / 2 - 1) (by omega); have h2 := hXInZ (f / 2) (by omega)
        unfold vkCad3dZRootBound at h1 h2; omega

private theorem af_fail_pack_slots {fBufPtr yPoolPtr : BitVec 64}
    {fibers : List VkCad3dFiber2DInModel} {f fCap yU yCap : Nat}
    {RS : Mem 64 → Prop} {m : Mem 64}
    (hfLe : f ≤ fibers.length) (hfCap : f ≤ fCap)
    (hYuEq : yU = vkCad3dFibersYTotal (fibers.take f)) (hYuLe : yU ≤ yCap)
    (hm : (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take f) ⋆
           VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * f)) (fCap - f) ⋆
           VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * yU)) (yCap - yU) ⋆ RS) m) :
    (VkCad3dFiber2DSlots fBufPtr fCap ⋆ VkCad3dWord64Slots yPoolPtr yCap ⋆ RS) m := by
  have hmP := af_pack_to_slots (fperm% hm :
    (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take f) ⋆ _) m)
  rw [List.length_take_of_le hfLe, ← hYuEq] at hmP
  have hFJ := af_fiberSlots_add fBufPtr f (fCap - f); rw [Nat.add_sub_of_le hfCap] at hFJ
  have hYJ := vkCad3d_word64Slots_append yPoolPtr yU (yCap - yU)
  rw [Nat.add_sub_of_le hYuLe] at hYJ
  rw [hFJ, hYJ]; fperm hmP

private theorem af_fail_hdr_slots {fBufPtr yPoolPtr : BitVec 64}
    {fibers : List VkCad3dFiber2DInModel} {f fCap yCap : Nat}
    {RS : Mem 64 → Prop} {m : Mem 64}
    (hfLe : f ≤ fibers.length) (hfCap : f ≤ fCap)
    (hm : (VkCad3dWord64Slots yPoolPtr yCap ⋆
           (afFibersHdrsAt fBufPtr yPoolPtr (fibers.take f) ⋆
            VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * f)) (fCap - f) ⋆ RS)) m) :
    (VkCad3dFiber2DSlots fBufPtr fCap ⋆ VkCad3dWord64Slots yPoolPtr yCap ⋆ RS) m := by
  have hH := af_hdrs_to_slots (fperm% hm :
    (afFibersHdrsAt fBufPtr yPoolPtr (fibers.take f) ⋆ _) m)
  rw [List.length_take_of_le hfLe] at hH
  have hFJ := af_fiberSlots_add fBufPtr f (fCap - f); rw [Nat.add_sub_of_le hfCap] at hFJ
  rw [hFJ]; fperm hH

private theorem af_sort_y_repack {fBufPtr yPoolPtr : BitVec 64}
    {fibers : List VkCad3dFiber2DInModel} {f fCap yU yCap : Nat}
    {ysA ysB ySorted : List Int} {RS : Mem 64 → Prop} {m : Mem 64}
    (hYuEq : yU = vkCad3dFibersYTotal (fibers.take f))
    (hLeS : ySorted.length ≤ (ysA ++ ysB).length)
    (hLeB : yU + ysA.length + ysB.length ≤ yCap)
    (hm : (VkCad3dI64ArrayAt (yPoolPtr + BitVec.ofNat 64 (8 * yU)) ySorted ⋆
           VkCad3dWord64Slots
             (yPoolPtr + BitVec.ofNat 64 (8 * yU) + BitVec.ofNat 64 (8 * ySorted.length))
             ((ysA ++ ysB).length - ySorted.length) ⋆
           (VkCad3dI64ArrayAt yPoolPtr ((fibers.take f).flatMap (·.yVals)) ⋆
            VkCad3dWord64Slots
              (yPoolPtr + BitVec.ofNat 64 (8 * (((fibers.take f).flatMap (·.yVals)).length +
                ysA.length + ysB.length)))
              (yCap - (((fibers.take f).flatMap (·.yVals)).length + ysA.length + ysB.length)) ⋆
            (afFibersHdrsAt fBufPtr yPoolPtr (fibers.take f) ⋆
             VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * f)) (fCap - f) ⋆ RS))) m) :
    (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take f) ⋆
     VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * f)) (fCap - f) ⋆
     VkCad3dI64ArrayAt (yPoolPtr + BitVec.ofNat 64 (8 * yU)) ySorted ⋆
     VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * (yU + ySorted.length)))
       (yCap - (yU + ySorted.length)) ⋆ RS) m := by
  have hPrefLen : ((fibers.take f).flatMap (·.yVals)).length = yU := by
    rw [af_flatMap_y_len, hYuEq]
  have hPtr1 : yPoolPtr + BitVec.ofNat 64 (8 * yU) + BitVec.ofNat 64 (8 * ySorted.length) =
      yPoolPtr + BitVec.ofNat 64 (8 * (yU + ySorted.length)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  have hPtr2 : yPoolPtr + BitVec.ofNat 64 (8 * (yU + ySorted.length)) +
      BitVec.ofNat 64 (8 * ((ysA ++ ysB).length - ySorted.length)) =
      yPoolPtr + BitVec.ofNat 64 (8 * (yU + ysA.length + ysB.length)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    rw [List.length_append] at hLeS ⊢; congr 1; congr 1; omega
  have hJoinY := vkCad3d_word64Slots_append
    (yPoolPtr + BitVec.ofNat 64 (8 * (yU + ySorted.length)))
    ((ysA ++ ysB).length - ySorted.length) (yCap - (yU + ysA.length + ysB.length))
  rw [hPtr2, show (ysA ++ ysB).length - ySorted.length + (yCap - (yU + ysA.length + ysB.length)) =
      yCap - (yU + ySorted.length) by rw [List.length_append] at hLeS ⊢; omega] at hJoinY
  rw [hPrefLen, hPtr1] at hm; rw [af_pack_eq_hdrs_y, hJoinY]; fperm hm

private theorem af_y_arr_back {fBufPtr yPoolPtr : BitVec 64}
    {fibers : List VkCad3dFiber2DInModel} {f fCap yU yCap : Nat}
    {yVals : List Int} {RS : Mem 64 → Prop} {m : Mem 64}
    (hLe : yU + yVals.length ≤ yCap)
    (hm : (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take f) ⋆
           VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * f)) (fCap - f) ⋆
           VkCad3dI64ArrayAt (yPoolPtr + BitVec.ofNat 64 (8 * yU)) yVals ⋆
           VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * (yU + yVals.length)))
             (yCap - (yU + yVals.length)) ⋆ RS) m) :
    (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take f) ⋆
     VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * f)) (fCap - f) ⋆
     VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * yU)) (yCap - yU) ⋆ RS) m := by
  have hPtrS : yPoolPtr + BitVec.ofNat 64 (8 * (yU + yVals.length)) =
      yPoolPtr + BitVec.ofNat 64 (8 * yU) + BitVec.ofNat 64 (8 * yVals.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  rw [hPtrS] at hm
  have hJ0 := vkCad3d_i64Arr_slots_join (fperm% hm :
    (VkCad3dI64ArrayAt (yPoolPtr + BitVec.ofNat 64 (8 * yU)) yVals ⋆
     VkCad3dWord64Slots
       (yPoolPtr + BitVec.ofNat 64 (8 * yU) + BitVec.ofNat 64 (8 * yVals.length))
       (yCap - (yU + yVals.length)) ⋆ _) m)
  rw [show yVals.length + (yCap - (yU + yVals.length)) = yCap - yU by omega] at hJ0
  fperm hJ0

private theorem af_store_fiber_step {fBufPtr yPoolPtr fBv yUsedBv : BitVec 64}
    {fibers : List VkCad3dFiber2DInModel} {fCap yCap : Nat}
    {RS : Mem 64 → Prop} {m : Mem 64}
    (hfLt : fBv.toNat < fibers.length) (hfCap : fBv.toNat < fCap)
    (hYuEq : yUsedBv.toNat = vkCad3dFibersYTotal (fibers.take fBv.toNat))
    (hSxRg : vkCad3dInI64 (fibers[fBv.toNat]'hfLt).sxQ)
    (hDimLe : (fibers[fBv.toNat]'hfLt).dimX ≤ 1)
    (hNy64 : (fibers[fBv.toNat]'hfLt).yVals.length < 2 ^ 64)
    (hm : (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
           VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat)) (fCap - fBv.toNat) ⋆
           VkCad3dI64ArrayAt (yPoolPtr + BitVec.ofNat 64 (8 * yUsedBv.toNat))
             (fibers[fBv.toNat]'hfLt).yVals ⋆
           VkCad3dWord64Slots
             (yPoolPtr + BitVec.ofNat 64 (8 * (yUsedBv.toNat +
               (fibers[fBv.toNat]'hfLt).yVals.length)))
             (yCap - (yUsedBv.toNat + (fibers[fBv.toNat]'hfLt).yVals.length)) ⋆ RS) m) :
    let fi := fibers[fBv.toNat]'hfLt
    let p := fBufPtr + fBv * 32#64
    let m0 := storeMem m i64 p (BitVec.ofInt 64 fi.sxQ)
    let m1 := storeMem m0 i64 (p + 8#64) (BitVec.ofNat 64 fi.dimX)
    let m2 := storeMem m1 i64 (p + 16#64) (yPoolPtr + yUsedBv * 8#64)
    let m3 := storeMem m2 i64 (p + 24#64) (BitVec.ofNat 64 fi.yVals.length)
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    storeOk m1 i64 (p + 16#64) ∧ storeOk m2 i64 (p + 24#64) ∧
    (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take (fBv.toNat + 1)) ⋆
     VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * (fBv.toNat + 1)))
       (fCap - (fBv.toNat + 1)) ⋆
     VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * (yUsedBv.toNat + fi.yVals.length)))
       (yCap - (yUsedBv.toNat + fi.yVals.length)) ⋆ RS) m3 := by
  dsimp only
  let fi := fibers[fBv.toNat]'hfLt
  rw [vkCad3d_gen_slots_uncons (s := 32) (Sl := fun p => VkCad3dWord64Slots p 4)
    (S := VkCad3dFiber2DSlots) (fun _ _ => rfl) hfCap] at hm
  have hPF := vkCad3d_bv64_mul_off fBufPtr fBv 32
  have hPY := vkCad3d_bv64_mul_off yPoolPtr yUsedBv 8
  rw [← hPF] at hm
  obtain ⟨s0, s1, s2, s3, _, _, _, hm3⟩ := vkCad3d_word4_store
    (v0 := BitVec.ofInt 64 fi.sxQ) (v1 := BitVec.ofNat 64 fi.dimX)
    (v2 := yPoolPtr + yUsedBv * 8#64) (v3 := BitVec.ofNat 64 fi.yVals.length)
    (fperm% hm : (VkCad3dWord64Slots (fBufPtr + fBv * 32#64) 4 ⋆ _) m)
  refine ⟨s0, s1, s2, s3, ?_⟩
  rw [List.take_succ_eq_append_getElem hfLt, af_pack_snoc,
    List.length_take_of_le (by omega), ← hYuEq]
  obtain ⟨ma, mb, hua, hdja, hCa, hRa⟩ := sep_iff.mp (fperm% hm3 :
    ((cell64 (fBufPtr + fBv * 32#64) (BitVec.ofInt 64 fi.sxQ) ⋆
      cell64 (fBufPtr + fBv * 32#64 + 8#64) (BitVec.ofNat 64 fi.dimX) ⋆
      cell64 (fBufPtr + fBv * 32#64 + 16#64) (yPoolPtr + yUsedBv * 8#64) ⋆
      cell64 (fBufPtr + fBv * 32#64 + 24#64) (BitVec.ofNat 64 fi.yVals.length)) ⋆ _) _)
  rw [hPF, hPY] at hCa
  have hFAt : VkCad3dFiber2DAt (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat))
      (yPoolPtr + BitVec.ofNat 64 (8 * yUsedBv.toNat)) fi.sxQ fi.dimX fi.yVals.length ma :=
    ⟨hSxRg, Nat.lt_of_le_of_lt hDimLe (by omega), hNy64, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hFAt, hRa⟩
  fperm hOut

/-! ## 2. Reusable C0 Sub-Expression WP Helpers (Event Extract, Fiber `sx`, `collect_fiber_y`) -/

private def afEvExtractExpr (numBv denBv xIntsPtr xCapBv nxBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var denBv, .imm 1, ()) } fun p1 =>
    .jnz (.var p1.1)
      (vkCad3dPushI64Expr numBv xIntsPtr xCapBv nxBv 5#64 fun c => .jump Js.1 (.var c.1, ()))
      (.call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
         (.var numBv, .var denBv, ()) fun q =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var q.1, .var denBv, ()) } fun qd =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.var numBv, .var qd.1, ()) } fun rem =>
       vkCad3dPushI64Expr q.1 xIntsPtr xCapBv nxBv 5#64 fun nx1 =>
         .group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.1 (.var p.1, ()))
           Blocks.nil) fun Jr =>
           .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                   args := (.var rem.1, .imm 0, ()) } fun p2 =>
           .jnz (.var p2.1)
             (.let_ { sig := [i64, i64], code := .add i64,
                      args := (.var q.1, .imm 1, ()) } fun q1 =>
              vkCad3dPushI64Expr q1.1 xIntsPtr xCapBv nx1.1 5#64 fun nx2 =>
                .jump Jr.1 (.var nx2.1, ()))
             (.jump Jr.1 (.var nx1.1, ())))

private theorem af_ev_extract_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    {xIntsPtr xCapBv nxBv : Val i64} {ev : VkCad3dRatEventModel}
    {acc : List Int} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hEvV : vkCad3dRatEventValid ev) (hNumRg : vkCad3dInI64 ev.num) (hDen64 : ev.den < 2 ^ 64)
    (hNx : nxBv.toNat = acc.length) (hAccLe : acc.length ≤ xCapBv.toNat)
    (hCap60 : xCapBv.toNat < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt xIntsPtr acc ⋆
           VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * acc.length))
             (xCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ (cur : List Int) (mC : Mem 64) (extra : List Int),
      cur ++ extra = acc ++ vkCad3dExtractXInts [ev] →
      0 < extra.length → cur.length = xCapBv.toNat →
      (VkCad3dI64ArrayAt xIntsPtr cur ⋆
       VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * cur.length))
         (xCapBv.toNat - cur.length) ⋆ R) mC → Q (5#64, ()) mC)
    (hCont : ∀ (nx' : Val i64) (m' : Mem 64),
      nx'.toNat = (acc ++ vkCad3dExtractXInts [ev]).length →
      (acc ++ vkCad3dExtractXInts [ev]).length ≤ xCapBv.toNat →
      (VkCad3dI64ArrayAt xIntsPtr (acc ++ vkCad3dExtractXInts [ev]) ⋆
       VkCad3dWord64Slots
         (xIntsPtr + BitVec.ofNat 64 (8 * (acc ++ vkCad3dExtractXInts [ev]).length))
         (xCapBv.toNat - (acc ++ vkCad3dExtractXInts [ev]).length) ⋆ R) m' →
      wp Γ Q X (k (nx', ())) m') :
    wp Γ Q X (afEvExtractExpr (BitVec.ofInt 64 ev.num) (BitVec.ofNat 64 ev.den)
      xIntsPtr xCapBv nxBv k) m := by
  unfold vkCad3dRatEventValid vkCad3dMaxDen vkCad3dMaxNum at hEvV
  dsimp only [afEvExtractExpr]
  apply wp_join_group (ts := [i64]) (P := fun (nx', ()) m' =>
    let acc' := acc ++ vkCad3dExtractXInts [ev]
    nx'.toNat = acc'.length ∧ acc'.length ≤ xCapBv.toNat ∧
    (VkCad3dI64ArrayAt xIntsPtr acc' ⋆
     VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * acc'.length))
       (xCapBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨nx', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont nx' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    · have hDen1 : ev.den = 1 := by
        have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat hDen64] at this; exact this
      have hExt1 : vkCad3dExtractXInts [ev] = vkCad3dPushIfInZRoot ev.num := by
        unfold vkCad3dExtractXInts; simp [hDen1]
      exact vkCad3d_push_i64_wp hNumRg hNx hAccLe hCap60 hm
        (fun hIn hFull => by
          have hP : vkCad3dExtractXInts [ev] = [ev.num] := by
            rw [hExt1]; unfold vkCad3dPushIfInZRoot; simp only [hIn, and_self, ↓reduceIte]
          exact hOvf acc m [ev.num] (by rw [hP]) (by simp) hFull hm)
        (fun c' m' hC' hL' hm' => by
          c0_hfast_nogrp; exact hJ (c', ()) m' (by rw [hExt1]; exact ⟨hC', hL', hm'⟩))
    · have hDenNe1 : ev.den ≠ 1 := fun h1 => hc (by rw [h1]; rfl)
      have hFdCall : vkCad3dFloorDivSpec (BitVec.ofInt 64 ev.num, BitVec.ofNat 64 ev.den, ()) m
          (fun (qBv, ()) m1 => m = m1 ∧ qBv = BitVec.ofInt 64 (vkCad3dFloorDiv ev.num ev.den))
          (fun _ _ _ _ => False) := by
        refine ⟨by rw [vkCad3d_bv64_ofInt_toInt hNumRg]; omega,
          by rw [vkCad3d_bv64_ofInt_toInt hNumRg]; omega, rfl, ?_⟩
        rw [vkCad3d_bv64_ofInt_toInt hNumRg, vkCad3d_bv64_ofNat_toNat hDen64]
      refine ⟨_, (fun _ _ _ _ => False),
        hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact hFdCall),
        ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨qBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      let q := vkCad3dFloorDiv ev.num ev.den
      let rem := ev.num - q * (ev.den : Int)
      have hQB := vkCad3d_floorDiv_abs_le ev.num (den := ev.den) (by omega) (by omega) (by omega)
      have hQRg : vkCad3dInI64 q := by unfold vkCad3dInI64; dsimp only [q]; omega
      have hQ1Rg : vkCad3dInI64 (q + 1) := by unfold vkCad3dInI64; dsimp only [q]; omega
      have hRemB : (0 : Int) ≤ rem ∧ rem < (ev.den : Int) := by
        have hf := vkCad3d_floor_div_exact ev.num (by omega : 0 < ev.den)
        have h1 : (vkCad3dFloorDiv ev.num ev.den + 1) * (ev.den : Int) =
            vkCad3dFloorDiv ev.num ev.den * (ev.den : Int) + (ev.den : Int) := by
          rw [Int.add_mul, Int.one_mul]
        have := hf.2.1; have := hf.2.2; dsimp only [rem, q]; omega
      have hRemRg : vkCad3dInI64 rem := by unfold vkCad3dInI64; omega
      have hRemBv : BitVec.ofInt 64 ev.num - BitVec.ofInt 64 q * BitVec.ofNat 64 ev.den =
          BitVec.ofInt 64 rem := by
        rw [← BitVec.ofInt_natCast 64 ev.den, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
      have hExtD : vkCad3dExtractXInts [ev] =
          vkCad3dPushIfInZRoot q ++ (if rem ≠ 0 then vkCad3dPushIfInZRoot (q + 1) else []) := by
        unfold vkCad3dExtractXInts
        simp only [show ev.den ≠ 0 by omega, hDenNe1, ↓reduceIte, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]; rfl
      c0_hfast_nogrp
      exact vkCad3d_push_i64_wp hQRg hNx hAccLe hCap60 hm
        (fun hIn0 hFull => by
          have hP0 : vkCad3dPushIfInZRoot q = [q] := by
            unfold vkCad3dPushIfInZRoot; exact ite_eq_left_iff.mpr fun h => absurd hIn0 h
          exact hOvf acc m ([q] ++ (if rem ≠ 0 then vkCad3dPushIfInZRoot (q + 1) else []))
            (by rw [hExtD, hP0]) (by simp) hFull hm)
        (fun nx1 m2 hNx1 hLe1 hm2 => by
          apply wp_join_group (ts := [i64]) (P := fun (nx', ()) m' =>
            let acc' := acc ++ vkCad3dExtractXInts [ev]
            nx'.toNat = acc'.length ∧ acc'.length ≤ xCapBv.toNat ∧
            (VkCad3dI64ArrayAt xIntsPtr acc' ⋆
             VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * acc'.length))
               (xCapBv.toNat - acc'.length) ⋆ R) m')
          · rintro _J' ⟨nx', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (nx', ()) m' hP
          intro _J hJ; c0_hfast_nogrp
          · rw [show vkCad3dFloorDiv ev.num ev.den = q from rfl, hRemBv] at hc
            have hRemNe : rem ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
            have hQ1Bv : BitVec.ofInt 64 (vkCad3dFloorDiv ev.num ev.den) + 1 =
                BitVec.ofInt 64 (q + 1) := by
              rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl, vkCad3d_bv64_ofInt_add]
            rw [hQ1Bv]
            exact vkCad3d_push_i64_wp hQ1Rg hNx1 hLe1 hCap60 hm2
              (fun hIn1 hFull => by
                have hP1 : vkCad3dPushIfInZRoot (q + 1) = [q + 1] := by
                  unfold vkCad3dPushIfInZRoot; exact ite_eq_left_iff.mpr fun h => absurd hIn1 h
                exact hOvf (acc ++ vkCad3dPushIfInZRoot q) m2 [q + 1]
                  (by rw [hExtD, ite_eq_left_iff.mpr (fun h => absurd hRemNe h), hP1,
                    List.append_assoc]) (by simp) hFull hm2)
              (fun nx2 m3 hNx2 hLe2 hm3 => by
                c0_hfast_nogrp
                exact hJ (nx2, ()) m3 (by
                  rw [hExtD, ite_eq_left_iff.mpr (fun h => absurd hRemNe h), ← List.append_assoc]
                  exact ⟨hNx2, hLe2, hm3⟩))
          · rw [show vkCad3dFloorDiv ev.num ev.den = q from rfl, hRemBv] at hc
            have hRem0 : rem = 0 :=
              (vkCad3d_bv64_ofInt_eq_iff hRemRg (by unfold vkCad3dInI64; omega)).mp hc
            have hExt0 : vkCad3dExtractXInts [ev] = vkCad3dPushIfInZRoot q := by
              rw [hExtD]; split
              · exact absurd hRem0 ‹_›
              · exact List.append_nil _
            exact hJ (nx1, ()) m2 ⟨by rw [hExt0]; exact hNx1,
              by rw [hExt0]; exact hLe1, by rw [hExt0]; exact hm2⟩)

private def afFiberSxExpr (xIntsPtr mBv nfBv fBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var fBv, .imm 0, ()) } fun p1 =>
    .jnz (.var p1.1)
      (.let_ { sig := [i64, i64], code := .mul i64, args := (.imm 0, .imm 8, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (.var xIntsPtr, .var p2.1, ()) } fun p3 =>
       .load i64 (.var p3.1) fun ld =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var ld, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.var p4.1, .imm 2, ()) } fun p5 =>
       .jump Js.1 (.var p5.1, ()))
      (.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.1 (.var p.1, ()))
         Blocks.nil) fun Js2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var fBv, .imm 1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
               args := (.var p2.1, .var nfBv, ()) } fun p3 =>
       .jnz (.var p3.1)
         (.let_ { sig := [i64, i64], code := .sub i64, args := (.var mBv, .imm 1, ()) } fun p4 =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.var p4.1, .imm 8, ()) } fun p5 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var xIntsPtr, .var p5.1, ()) } fun p6 =>
          .load i64 (.var p6.1) fun ld =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var ld, ()) } fun p7 =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var p7.1, .imm 2, ()) } fun p8 =>
          .jump Js2.1 (.var p8.1, ()))
         (.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js2.1 (.var p.1, ()))
            Blocks.nil) fun Js3 =>
          .let_ { sig := [i64, i64], code := .and i64, args := (.var fBv, .imm 1, ()) } fun p4 =>
          .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
                  args := (.var p4.1, .imm 1, ()) } fun p5 =>
          .jnz (.var p5.1)
            (.let_ { sig := [i64, i64], code := .lshr i64,
                     args := (.var fBv, .imm 1, ()) } fun p6 =>
             .let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p6.1, .imm 8, ()) } fun p7 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var xIntsPtr, .var p7.1, ()) } fun p8 =>
             .load i64 (.var p8.1) fun ld =>
             .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var ld, ()) } fun p9 =>
             .jump Js3.1 (.var p9.1, ()))
            (.let_ { sig := [i64, i64], code := .lshr i64,
                     args := (.var fBv, .imm 1, ()) } fun p6 =>
             .let_ { sig := [i64, i64], code := .sub i64,
                     args := (.var p6.1, .imm 1, ()) } fun p7 =>
             .let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p7.1, .imm 8, ()) } fun p8 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var xIntsPtr, .var p8.1, ()) } fun p9 =>
             .load i64 (.var p9.1) fun ld1 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var p7.1, .imm 1, ()) } fun p10 =>
             .let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p10.1, .imm 8, ()) } fun p11 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var xIntsPtr, .var p11.1, ()) } fun p12 =>
             .load i64 (.var p12.1) fun ld2 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var ld1, .var ld2, ()) } fun p13 =>
             .jump Js3.1 (.var p13.1, ()))))

private theorem af_fiber_sx_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {xIntsPtr fBv : Val i64} {xInts : List Int} {nf : Nat}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hmPos : 0 < xInts.length) (hm64 : xInts.length < 2 ^ 64)
    (hNfEq : nf = 2 * xInts.length + 1) (hNf64 : nf < 2 ^ 64) (hfLt : fBv.toNat < nf)
    (hXAt : ∀ (idx : Nat) (hi : idx < xInts.length),
      vkCad3dInI64 (xInts[idx]'hi) ∧
      loadVal m i64 (xIntsPtr + BitVec.ofNat 64 (8 * idx)) =
        some (BitVec.ofInt 64 (xInts[idx]'hi)))
    (hK : wp Γ Q X (k (BitVec.ofInt 64 (vkCad3dAutoFiberSxQ xInts fBv.toNat), ())) m) :
    wp Γ Q X (afFiberSxExpr xIntsPtr (BitVec.ofNat 64 xInts.length)
      (BitVec.ofNat 64 nf) fBv k) m := by
  have hf1 := vkCad3d_bv64_add1_toNat (x := fBv) (by omega)
  dsimp only [afFiberSxExpr]
  apply wp_join_group (ts := [i64]) (P := fun (sxBv, ()) m1 =>
    m = m1 ∧ sxBv = BitVec.ofInt 64 (vkCad3dAutoFiberSxQ xInts fBv.toNat))
  · rintro _J ⟨sxBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; exact hK
  · intro _J hJ; c0_hfast_nogrp
    · have hf0 : fBv.toNat = 0 := by rw [hc]; rfl
      obtain ⟨_, lX0⟩ := hXAt 0 hmPos
      rw [show xIntsPtr + BitVec.ofNat 64 (8 * 0) = xIntsPtr + 0 * 8 from rfl] at lX0
      apply vkCad3d_wp_load64 lX0; c0_hfast_nogrp
      refine hJ _ m ⟨rfl, ?_⟩; rw [hf0]; unfold vkCad3dAutoFiberSxQ
      simp only [show xInts.length ≠ 0 by omega, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmPos, Option.getD_some]
      rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
        vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
    · have hfNe0 : fBv.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq h0)
      apply wp_join_group (ts := [i64])
        (P := fun (sxBv, ()) m1 =>
          m = m1 ∧ sxBv = BitVec.ofInt 64 (vkCad3dAutoFiberSxQ xInts fBv.toNat))
      · rintro _J' ⟨sxBv, ⟨⟩⟩ m1 hP; dsimp only [Blocks.get_here]; exact hJ (sxBv, ()) m1 hP
      intro _J hJ; c0_hfast_nogrp
      · have hfL : fBv.toNat + 1 = 2 * xInts.length + 1 := by
          have := congrArg BitVec.toNat hc
          rw [hf1, vkCad3d_bv64_ofNat_toNat hNf64, hNfEq] at this; exact this
        have hmSub1 : (BitVec.ofNat 64 xInts.length - 1#64).toNat = xInts.length - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
            (by rw [vkCad3d_bv64_ofNat_toNat hm64]; exact hmPos)),
            vkCad3d_bv64_ofNat_toNat hm64]; rfl
        obtain ⟨_, lXL⟩ := hXAt (xInts.length - 1) (by omega)
        rw [show xIntsPtr + BitVec.ofNat 64 (8 * (xInts.length - 1)) =
            xIntsPtr + (BitVec.ofNat 64 xInts.length - 1#64) * 8#64 by
          rw [vkCad3d_bv64_mul_off, hmSub1]] at lXL
        apply vkCad3d_wp_load64 lXL; c0_hfast_nogrp
        refine hJ _ m ⟨rfl, ?_⟩; unfold vkCad3dAutoFiberSxQ
        simp only [show xInts.length ≠ 0 by omega, hfNe0, hfL, ↓reduceIte,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : xInts.length - 1 < xInts.length), Option.getD_some]
        rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
          vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
      · have hfNeL : fBv.toNat + 1 ≠ 2 * xInts.length + 1 := fun hL =>
          hc (BitVec.eq_of_toNat_eq (by rw [hf1, vkCad3d_bv64_ofNat_toNat hNf64, hNfEq]; exact hL))
        have hAnd : (fBv &&& 1).toNat = fBv.toNat % 2 := by
          rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        have hShr : (fBv >>> (1 : Nat)).toNat = fBv.toNat / 2 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        apply wp_join_group (ts := [i64])
          (P := fun (sxBv, ()) m1 =>
            m = m1 ∧ sxBv = BitVec.ofInt 64 (vkCad3dAutoFiberSxQ xInts fBv.toNat))
        · rintro _J' ⟨sxBv, ⟨⟩⟩ m1 hP; dsimp only [Blocks.get_here]; exact hJ (sxBv, ()) m1 hP
        intro _J hJ; c0_hfast_nogrp
        · have hfOdd : fBv.toNat % 2 = 1 := by
            have := congrArg BitVec.toNat hc; rw [hAnd] at this; exact this
          obtain ⟨_, lXk⟩ := hXAt (fBv.toNat / 2) (by omega)
          rw [show xIntsPtr + BitVec.ofNat 64 (8 * (fBv.toNat / 2)) =
              xIntsPtr + (fBv >>> (1 : Nat)) * 8#64 by rw [vkCad3d_bv64_mul_off, hShr]] at lXk
          apply vkCad3d_wp_load64 lXk; c0_hfast_nogrp
          refine hJ _ m ⟨rfl, ?_⟩; unfold vkCad3dAutoFiberSxQ
          simp only [show xInts.length ≠ 0 by omega, hfNe0, hfNeL, hfOdd, ↓reduceIte,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : fBv.toNat / 2 < xInts.length), Option.getD_some]
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul]
        · have hfEv : fBv.toNat % 2 ≠ 1 := fun ho =>
            hc (BitVec.eq_of_toNat_eq (by rw [hAnd, ho]; rfl))
          have hIdxSub : ((fBv >>> (1 : Nat)) - 1).toNat = fBv.toNat / 2 - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
              (by rw [hShr, show (1 : BitVec 64).toNat = 1 from rfl]; omega)), hShr]; rfl
          have hIdxAdd : (((fBv >>> (1 : Nat)) - 1) + 1).toNat = fBv.toNat / 2 := by
            rw [BitVec.toNat_add, hIdxSub, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          obtain ⟨_, lX1⟩ := hXAt (fBv.toNat / 2 - 1) (by omega)
          obtain ⟨_, lX2⟩ := hXAt (fBv.toNat / 2) (by omega)
          rw [show xIntsPtr + BitVec.ofNat 64 (8 * (fBv.toNat / 2 - 1)) =
              xIntsPtr + ((fBv >>> (1 : Nat)) - 1) * 8#64 by
            rw [vkCad3d_bv64_mul_off, hIdxSub]] at lX1
          rw [show xIntsPtr + BitVec.ofNat 64 (8 * (fBv.toNat / 2)) =
              xIntsPtr + (((fBv >>> (1 : Nat)) - 1) + 1) * 8#64 by
            rw [vkCad3d_bv64_mul_off, hIdxAdd]] at lX2
          apply vkCad3d_wp_load64 lX1; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lX2; c0_hfast_nogrp
          refine hJ _ m ⟨rfl, ?_⟩; unfold vkCad3dAutoFiberSxQ
          simp only [show xInts.length ≠ 0 by omega, hfNe0, hfNeL, hfEv, ↓reduceIte,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : fBv.toNat / 2 - 1 < xInts.length),
            List.getElem?_eq_getElem (by omega : fBv.toNat / 2 < xInts.length), Option.getD_some]
          rw [vkCad3d_bv64_ofInt_add]

private theorem af_decode_col {sol : VkabSolidDescModel} {sx : Int} {yCap : Nat}
    {yPoolPtr c : BitVec 64} {pref : List Int} {RFib : Mem 64 → Prop} {m m1 : Mem 64}
    (hCap60 : yCap < 2 ^ 60)
    (hU : vkCad3dAutoSolidSupported sol ≠ true → c = 18446744073709551614#64 ∧ m1 = m)
    (hOk : vkCad3dAutoSolidSupported sol = true →
      pref.length + (vkCad3dCollectFiberY sol sx).length ≤ yCap →
      c = BitVec.ofNat 64 (pref.length + (vkCad3dCollectFiberY sol sx).length) ∧
      (VkCad3dI64ArrayAt yPoolPtr (pref ++ vkCad3dCollectFiberY sol sx) ⋆
       VkCad3dWord64Slots
         (yPoolPtr + BitVec.ofNat 64 (8 * (pref.length + (vkCad3dCollectFiberY sol sx).length)))
         (yCap - (pref.length + (vkCad3dCollectFiberY sol sx).length)) ⋆ RFib) m1)
    (hOvf : vkCad3dAutoSolidSupported sol = true →
      yCap < pref.length + (vkCad3dCollectFiberY sol sx).length →
      c = 18446744073709551615#64 ∧ (VkCad3dWord64Slots yPoolPtr yCap ⋆ RFib) m1) :
    (c = 18446744073709551614#64 → vkCad3dAutoSolidSupported sol ≠ true ∧ m1 = m) ∧
    (c = 18446744073709551615#64 →
      vkCad3dAutoSolidSupported sol = true ∧
      yCap < pref.length + (vkCad3dCollectFiberY sol sx).length ∧
      (VkCad3dWord64Slots yPoolPtr yCap ⋆ RFib) m1) ∧
    (c ≠ 18446744073709551614#64 → c ≠ 18446744073709551615#64 →
      vkCad3dAutoSolidSupported sol = true ∧
      pref.length + (vkCad3dCollectFiberY sol sx).length ≤ yCap ∧
      c = BitVec.ofNat 64 (pref.length + (vkCad3dCollectFiberY sol sx).length) ∧
      (VkCad3dI64ArrayAt yPoolPtr (pref ++ vkCad3dCollectFiberY sol sx) ⋆
       VkCad3dWord64Slots
         (yPoolPtr + BitVec.ofNat 64 (8 * (pref.length + (vkCad3dCollectFiberY sol sx).length)))
         (yCap - (pref.length + (vkCad3dCollectFiberY sol sx).length)) ⋆ RFib) m1) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun h1 h2 => ?_⟩
  · by_cases hs : vkCad3dAutoSolidSupported sol = true
    · exfalso
      by_cases hle : pref.length + (vkCad3dCollectFiberY sol sx).length ≤ yCap
      · have hEq := (hOk hs hle).1; rw [hEq] at hc
        have := congrArg BitVec.toNat hc
        rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
        change _ = 18446744073709551614 at this; omega
      · have hEq := (hOvf hs (by omega)).1; rw [hEq] at hc; exact absurd hc (by decide)
    · exact ⟨hs, (hU hs).2⟩
  · have hs : vkCad3dAutoSolidSupported sol = true :=
      Classical.byContradiction fun hns => absurd ((hU hns).1.symm.trans hc) (by decide)
    have hgt : yCap < pref.length + (vkCad3dCollectFiberY sol sx).length :=
      Classical.byContradiction fun hle => by
        have hEq := (hOk hs (by omega)).1; rw [hEq] at hc
        have := congrArg BitVec.toNat hc
        rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
        change _ = 18446744073709551615 at this; omega
    exact ⟨hs, hgt, (hOvf hs hgt).2⟩
  · have hs : vkCad3dAutoSolidSupported sol = true :=
      Classical.byContradiction fun hns => h1 (hU hns).1
    have hle : pref.length + (vkCad3dCollectFiberY sol sx).length ≤ yCap :=
      Classical.byContradiction fun hgt => h2 (hOvf hs (by omega)).1
    exact ⟨hs, hle, hOk hs hle⟩

private theorem af_col_spec {solPtr yPoolPtr curNBv : BitVec 64}
    {sol : VkabSolidDescModel} {sx : Int} {pref : List Int} {yCap : Nat}
    {RFib : Mem 64 → Prop} {m : Mem 64}
    (hNsM : sol.surfs.length ≤ vkCad3dMaxSurfsProj) (hNnM : sol.nodes.length ≤ vkabMaxNodes)
    (hSurfs : ∀ s ∈ sol.surfs, VkabSurfValid s)
    (hSlabs : ∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hSxRg : vkCad3dInI64 sx) (hSxLo : -(32768 : Int) ≤ sx) (hSxHi : sx ≤ 32768)
    (hCurN : curNBv.toNat = pref.length) (hPrefLe : pref.length ≤ yCap) (hCap60 : yCap < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt yPoolPtr pref ⋆
           VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * pref.length))
             (yCap - pref.length) ⋆ RFib) m)
    (hRo : ∀ m1 P, (P ⋆ RFib) m1 → VkCad3dSolidDescRoAt solPtr sol m1) :
    let ys := vkCad3dCollectFiberY sol sx
    vkCad3dCollectFiberYSpec
      (solPtr, BitVec.ofInt 64 sx, yPoolPtr, BitVec.ofNat 64 yCap, curNBv, ()) m
      (fun (c, ()) m1 =>
        (vkCad3dAutoSolidSupported sol ≠ true → c = 18446744073709551614#64 ∧ m1 = m) ∧
        (vkCad3dAutoSolidSupported sol = true → pref.length + ys.length ≤ yCap →
          c = BitVec.ofNat 64 (pref.length + ys.length) ∧
          (VkCad3dI64ArrayAt yPoolPtr (pref ++ ys) ⋆
           VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * (pref.length + ys.length)))
             (yCap - (pref.length + ys.length)) ⋆ RFib) m1) ∧
        (vkCad3dAutoSolidSupported sol = true → yCap < pref.length + ys.length →
          c = 18446744073709551615#64 ∧ (VkCad3dWord64Slots yPoolPtr yCap ⋆ RFib) m1))
      (fun _ _ _ _ => False) := by
  have hyC64 : yCap < 2 ^ 64 := by omega
  refine ⟨sol, pref, RFib, hNsM, hNnM, hSurfs, hSlabs,
    by rw [vkCad3d_bv64_ofInt_toInt hSxRg]; exact hSxLo,
    by rw [vkCad3d_bv64_ofInt_toInt hSxRg]; exact hSxHi,
    hCurN, by rw [vkCad3d_bv64_ofNat_toNat hyC64]; exact hPrefLe,
    by rw [vkCad3d_bv64_ofNat_toNat hyC64]; exact hCap60,
    by rw [vkCad3d_bv64_ofNat_toNat hyC64]; exact hm, hRo, ?_⟩
  dsimp only; rw [vkCad3d_bv64_ofInt_toInt hSxRg, vkCad3d_bv64_ofNat_toNat hyC64]
  intro rc m1
  exact ⟨fun hns hrc hm1 => ⟨fun _ => ⟨hrc, hm1⟩, fun hs => absurd hs hns, fun hs => absurd hs hns⟩,
    fun hs hle hrc hm1 => ⟨fun hns => absurd hs hns, fun _ _ => ⟨hrc, hm1⟩, fun _ hgt => by omega⟩,
    fun hs hgt hrc hm1 => ⟨fun hns => absurd hs hns, fun _ hle => by omega, fun _ _ => ⟨hrc, hm1⟩⟩⟩

private def afEvenFiberExpr (dxBv saPtr sbPtr sxBv yPoolPtr yCapBv yUsedBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var dxBv, .imm 1, ()) } fun p1 =>
    .jnz (.var p1.1)
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkcad3d_collect_fiber_y"
         (.var saPtr, .var sxBv, .var yPoolPtr, .var yCapBv, .var yUsedBv, ()) fun c1 =>
       .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
               args := (.var c1.1, .imm 18446744073709551614, ()) } fun p2 =>
       .jnz (.var p2.1) (.ret (.imm 3, ()))
         (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
                  args := (.var c1.1, .imm 18446744073709551615, ()) } fun p3 =>
          .jnz (.var p3.1) (.ret (.imm 5, ()))
            (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkcad3d_collect_fiber_y"
               (.var sbPtr, .var sxBv, .var yPoolPtr, .var yCapBv, .var c1.1, ()) fun c2 =>
             .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
                     args := (.var c2.1, .imm 18446744073709551614, ()) } fun p4 =>
             .jnz (.var p4.1) (.ret (.imm 3, ()))
               (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
                        args := (.var c2.1, .imm 18446744073709551615, ()) } fun p5 =>
                .jnz (.var p5.1) (.ret (.imm 5, ()))
                  (.let_ { sig := [i64, i64], code := .sub i64,
                           args := (.var c2.1, .var yUsedBv, ()) } fun rawNy =>
                   .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var yUsedBv, .imm 8, ()) } fun off =>
                   .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var yPoolPtr, .var off.1, ()) } fun ySlice =>
                   .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_sort_dedup_i64"
                     (.var ySlice.1, .var rawNy.1, ()) fun ny =>
                   .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool hc,
                           args := (.var ny.1, .imm 256, ()) } fun p6 =>
                   .jnz (.var p6.1) (.ret (.imm 5, ())) (.jump Js.1 (.var ny.1, ())))))))
      (.jump Js.1 (.imm 0, ()))

private theorem af_even_fiber_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hSort : Γ.Has "brep_vkcad3d_sort_dedup_i64" vkCad3dSortDedupI64Spec)
    (hColY : Γ.Has "brep_vkcad3d_collect_fiber_y" vkCad3dCollectFiberYSpec)
    {saPtr sbPtr fBufPtr yPoolPtr fBv yUsedBv : Val i64}
    {solA solB : VkabSolidDescModel} {fibers : List VkCad3dFiber2DInModel}
    {fCap yCap : Nat} {RStatic : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hNsAM : solA.surfs.length ≤ vkCad3dMaxSurfsProj) (hNnAM : solA.nodes.length ≤ vkabMaxNodes)
    (hNsBM : solB.surfs.length ≤ vkCad3dMaxSurfsProj) (hNnBM : solB.nodes.length ≤ vkabMaxNodes)
    (hSurfsA : ∀ s ∈ solA.surfs, VkabSurfValid s) (hSurfsB : ∀ s ∈ solB.surfs, VkabSurfValid s)
    (hSlabsA : ∀ nd ∈ solA.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hSlabsB : ∀ nd ∈ solB.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hfLt : fBv.toNat < fibers.length) (hfCap : fBv.toNat ≤ fCap)
    (hDimEq : (fibers[fBv.toNat]'hfLt).dimX = 1 - fBv.toNat % 2)
    (hYDef : (fibers[fBv.toNat]'hfLt).yVals =
      if fBv.toNat % 2 = 1 then [] else vkCad3dSortDedupI64
        (vkCad3dCollectFiberY solA (fibers[fBv.toNat]'hfLt).sxQ ++
         vkCad3dCollectFiberY solB (fibers[fBv.toNat]'hfLt).sxQ))
    (hSxBnd : -(32768 : Int) ≤ (fibers[fBv.toNat]'hfLt).sxQ ∧
      (fibers[fBv.toNat]'hfLt).sxQ ≤ 32768)
    (hYuEq : yUsedBv.toNat = vkCad3dFibersYTotal (fibers.take fBv.toNat))
    (hYuLe : yUsedBv.toNat ≤ yCap) (hyCap60 : yCap < 2 ^ 60)
    (hSuppPrev : 0 < fBv.toNat →
      vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true)
    (hm : (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
           VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat)) (fCap - fBv.toNat) ⋆
           VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * yUsedBv.toNat))
             (yCap - yUsedBv.toNat) ⋆ RStatic) m)
    (hRo : ∀ mx P, (P ⋆ RStatic) mx →
      VkCad3dSolidDescRoAt saPtr solA mx ∧ VkCad3dSolidDescRoAt sbPtr solB mx)
    (hFail : ∀ (rc : BitVec 64) (mF : Mem 64), (rc = 3#64 ∨ rc = 5#64) →
      ¬ ((vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true) ∧
         (fBv.toNat % 2 = 0 →
           vkCad3dFibersYTotal (fibers.take fBv.toNat) +
             (vkCad3dCollectFiberY solA (fibers[fBv.toNat]'hfLt).sxQ).length +
             (vkCad3dCollectFiberY solB (fibers[fBv.toNat]'hfLt).sxQ).length ≤ yCap ∧
           (fibers[fBv.toNat]'hfLt).yVals.length ≤ vkCad3dMaxYPerFiber)) →
      (VkCad3dFiber2DSlots fBufPtr fCap ⋆ VkCad3dWord64Slots yPoolPtr yCap ⋆ RStatic) mF →
      Q (rc, ()) mF)
    (hCont : ∀ (m2 : Mem 64),
      yUsedBv.toNat + (fibers[fBv.toNat]'hfLt).yVals.length ≤ yCap →
      (vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true) →
      (fBv.toNat % 2 = 0 →
        vkCad3dFibersYTotal (fibers.take fBv.toNat) +
          (vkCad3dCollectFiberY solA (fibers[fBv.toNat]'hfLt).sxQ).length +
          (vkCad3dCollectFiberY solB (fibers[fBv.toNat]'hfLt).sxQ).length ≤ yCap ∧
        (fibers[fBv.toNat]'hfLt).yVals.length ≤ vkCad3dMaxYPerFiber) →
      (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
       VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat)) (fCap - fBv.toNat) ⋆
       VkCad3dI64ArrayAt (yPoolPtr + BitVec.ofNat 64 (8 * yUsedBv.toNat))
         (fibers[fBv.toNat]'hfLt).yVals ⋆
       VkCad3dWord64Slots
         (yPoolPtr + BitVec.ofNat 64 (8 * (yUsedBv.toNat + (fibers[fBv.toNat]'hfLt).yVals.length)))
         (yCap - (yUsedBv.toNat + (fibers[fBv.toNat]'hfLt).yVals.length)) ⋆ RStatic) m2 →
      wp Γ Q X (k (BitVec.ofNat 64 (fibers[fBv.toNat]'hfLt).yVals.length, ())) m2) :
    wp Γ Q X (afEvenFiberExpr (BitVec.ofNat 64 (fibers[fBv.toNat]'hfLt).dimX)
      saPtr sbPtr (BitVec.ofInt 64 (fibers[fBv.toNat]'hfLt).sxQ) yPoolPtr
      (BitVec.ofNat 64 yCap) yUsedBv k) m := by
  let fi := fibers[fBv.toNat]'hfLt
  have hSxBnd' : -(32768 : Int) ≤ fi.sxQ ∧ fi.sxQ ≤ 32768 := hSxBnd
  have hSxRg : vkCad3dInI64 fi.sxQ := by unfold vkCad3dInI64; omega
  dsimp only [afEvenFiberExpr]
  apply wp_join_group (ts := [i64]) (P := fun (nyBv, ()) m2 =>
    nyBv = BitVec.ofNat 64 fi.yVals.length ∧ yUsedBv.toNat + fi.yVals.length ≤ yCap ∧
    (vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true) ∧
    (fBv.toNat % 2 = 0 →
      vkCad3dFibersYTotal (fibers.take fBv.toNat) +
        (vkCad3dCollectFiberY solA fi.sxQ).length +
        (vkCad3dCollectFiberY solB fi.sxQ).length ≤ yCap ∧
      fi.yVals.length ≤ vkCad3dMaxYPerFiber) ∧
    (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
     VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat)) (fCap - fBv.toNat) ⋆
     VkCad3dI64ArrayAt (yPoolPtr + BitVec.ofNat 64 (8 * yUsedBv.toNat)) fi.yVals ⋆
     VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * (yUsedBv.toNat + fi.yVals.length)))
       (yCap - (yUsedBv.toNat + fi.yVals.length)) ⋆ RStatic) m2)
  · rintro _J ⟨nyBv, ⟨⟩⟩ m2 ⟨rfl, hLe, hS, hEv, hm2⟩
    dsimp only [Blocks.get_here]; exact hCont m2 hLe hS hEv hm2
  · intro _J hJ; c0_hfast_nogrp
    · have hfEven : fBv.toNat % 2 = 0 := by
        have h1 := congrArg BitVec.toNat hc
        rw [hDimEq, vkCad3d_bv64_ofNat_toNat (by omega),
          show (1 : BitVec 64).toNat = 1 from rfl] at h1; omega
      let ysA := vkCad3dCollectFiberY solA fi.sxQ; let ysB := vkCad3dCollectFiberY solB fi.sxQ
      let prefY := (fibers.take fBv.toNat).flatMap (·.yVals)
      have hPrefYLen : prefY.length = yUsedBv.toNat := by rw [af_flatMap_y_len, hYuEq]
      have hFiY : fi.yVals = vkCad3dSortDedupI64 (ysA ++ ysB) := by
        rw [hYDef]; simp only [show ¬ fBv.toNat % 2 = 1 by omega, ↓reduceIte]; rfl
      have hYStrict := vkCad3d_sort_dedup_i64_strict (ysA ++ ysB)
      let RFib := afFibersHdrsAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
        VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat))
          (fCap - fBv.toNat) ⋆ RStatic
      have hmSplit : (VkCad3dI64ArrayAt yPoolPtr prefY ⋆
          VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * prefY.length))
            (yCap - prefY.length) ⋆ RFib) m := by
        rw [af_pack_eq_hdrs_y] at hm; rw [hPrefYLen]; dsimp only [RFib]; fperm hm
      have hRoRFib : ∀ mx P, (P ⋆ RFib) mx →
          VkCad3dSolidDescRoAt saPtr solA mx ∧ VkCad3dSolidDescRoAt sbPtr solB mx :=
        fun mx P hP => hRo mx
          (P ⋆ afFibersHdrsAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
           VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat)) (fCap - fBv.toNat))
          (by dsimp only [RFib] at hP; fperm hP)
      have hCol1 := af_col_spec hNsAM hNnAM hSurfsA hSlabsA hSxRg hSxBnd.1 hSxBnd.2
        hPrefYLen.symm (by omega) hyCap60 hmSplit (fun mx P hP => (hRoRFib mx P hP).1)
      refine ⟨_, (fun _ _ _ _ => False),
        hColY _ _ _ _ (by dsimp only [vals, Arg.val]; exact hCol1),
        ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨c1, ⟨⟩⟩ m1 ⟨hU1, hOk1, hOvf1⟩
      have hD1 := af_decode_col hyCap60 hU1 hOk1 hOvf1; c0_hfast_nogrp
      · obtain ⟨hNotSuppA, hm1Eq⟩ := hD1.1 hc
        exact hFail 3#64 m1 (Or.inl rfl) (fun h => hNotSuppA h.1.1)
          (af_fail_pack_slots (by omega) hfCap hYuEq hYuLe (hm1Eq ▸ hm))
      · obtain ⟨_, hOvfA, hm1F⟩ := hD1.2.1 hc
        exact hFail 5#64 m1 (Or.inr rfl) (fun h => by
          have hF := (h.2 hfEven).1
          dsimp only [ysA, fi] at hOvfA; rw [← hYuEq, ← hPrefYLen] at hF; omega)
          (af_fail_hdr_slots (by omega) hfCap hm1F)
      · rename_i hcA2
        obtain ⟨hSuppA, hLeA, hc1Eq, hm1⟩ := hD1.2.2 hcA2 hc
        have hCol2 := af_col_spec (pref := prefY ++ ysA) (curNBv := c1)
          hNsBM hNnBM hSurfsB hSlabsB hSxRg hSxBnd.1 hSxBnd.2
          (by rw [hc1Eq, vkCad3d_bv64_ofNat_toNat (by omega), List.length_append])
          (by rw [List.length_append]; exact hLeA) hyCap60
          (by rw [List.length_append]; exact hm1) (fun mx P hP => (hRoRFib mx P hP).2)
        refine ⟨_, (fun _ _ _ _ => False),
          hColY _ _ _ _ (by dsimp only [vals, Arg.val]; exact hCol2),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨c2, ⟨⟩⟩ m2 ⟨hU2, hOk2, hOvf2⟩
        have hD2 := af_decode_col hyCap60 hU2 hOk2 hOvf2; c0_hfast_nogrp
        · obtain ⟨hNotSuppB, hm2Eq⟩ := hD2.1 hc
          rw [← List.length_append] at hm1
          have hmF2 := vkCad3d_i64Arr_slots_join (hm2Eq ▸ hm1)
          rw [List.length_append, Nat.add_sub_of_le hLeA] at hmF2
          exact hFail 3#64 m2 (Or.inl rfl) (fun h => hNotSuppB h.1.2)
            (af_fail_hdr_slots (by omega) hfCap hmF2)
        · obtain ⟨_, hOvfB, hm2F⟩ := hD2.2.1 hc
          exact hFail 5#64 m2 (Or.inr rfl) (fun h => by
            have hF := (h.2 hfEven).1; rw [List.length_append] at hOvfB
            dsimp only [ysA, ysB, fi] at hOvfB; rw [← hYuEq, ← hPrefYLen] at hF; omega)
            (af_fail_hdr_slots (by omega) hfCap hm2F)
        · rename_i hcB2
          obtain ⟨hSuppB, hLeB', hc2Eq, hm2⟩ := hD2.2.2 hcB2 hc
          rw [List.length_append] at hLeB' hc2Eq hm2
          have hLeB : prefY.length + ysA.length + ysB.length ≤ yCap := hLeB'
          have hRawNy : (c2 - yUsedBv).toNat = (ysA ++ ysB).length := by
            rw [hc2Eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
              (by rw [vkCad3d_bv64_ofNat_toNat (by omega), ← hPrefYLen]; omega)),
              vkCad3d_bv64_ofNat_toNat (by omega), ← hPrefYLen, List.length_append]
            dsimp only [ysA, ysB] at *; omega
          have hPY := vkCad3d_bv64_mul_off yPoolPtr yUsedBv 8
          rw [List.append_assoc, vkCad3d_i64Arr_append] at hm2
          have hSortY : vkCad3dSortDedupI64Spec
              (yPoolPtr + yUsedBv * 8#64, c2 - yUsedBv, ()) m2
              (fun (nyBv, ()) m3 => nyBv = BitVec.ofNat 64 fi.yVals.length ∧
                (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
                 VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat))
                   (fCap - fBv.toNat) ⋆
                 VkCad3dI64ArrayAt (yPoolPtr + BitVec.ofNat 64 (8 * yUsedBv.toNat)) fi.yVals ⋆
                 VkCad3dWord64Slots
                   (yPoolPtr + BitVec.ofNat 64 (8 * (yUsedBv.toNat + fi.yVals.length)))
                   (yCap - (yUsedBv.toNat + fi.yVals.length)) ⋆ RStatic) m3)
              (fun _ _ _ _ => False) := by
            refine ⟨ysA ++ ysB, VkCad3dI64ArrayAt yPoolPtr prefY ⋆
              VkCad3dWord64Slots
                (yPoolPtr + BitVec.ofNat 64 (8 * (prefY.length + ysA.length + ysB.length)))
                (yCap - (prefY.length + ysA.length + ysB.length)) ⋆ RFib,
              hRawNy, by rw [List.length_append]; omega,
              by rw [hPY, ← hPrefYLen]; fperm hm2, fun m3 hm3 => ⟨by rw [hFiY], ?_⟩⟩
            rw [hPY, ← hFiY] at hm3
            exact af_sort_y_repack hYuEq (by rw [hFiY]; exact hYStrict.1)
              (by rw [← hPrefYLen]; exact hLeB') hm3
          refine ⟨_, (fun _ _ _ _ => False),
            hSort _ _ _ _ (by dsimp only [vals, Arg.val]; exact hSortY),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨nyBv, ⟨⟩⟩ m3 ⟨rfl, hm3⟩
          have hFiYLeRaw : fi.yVals.length ≤ ysA.length + ysB.length := by
            rw [hFiY, ← List.length_append]; exact hYStrict.1
          c0_hfast_nogrp
          · have hGtMax : vkCad3dMaxYPerFiber < fi.yVals.length := by
              rw [Nat.mod_eq_of_lt (by omega : fi.yVals.length < 2 ^ 64), af_toNat_256] at hc
              unfold vkCad3dMaxYPerFiber; exact hc
            exact hFail 5#64 m3 (Or.inr rfl) (fun h => by
              have h2 := (h.2 hfEven).2; dsimp only [fi] at hGtMax; omega)
              (af_fail_pack_slots (by omega) hfCap hYuEq hYuLe (af_y_arr_back (by omega) hm3))
          · have hLeMax : fi.yVals.length ≤ vkCad3dMaxYPerFiber := by
              rw [Nat.mod_eq_of_lt (by omega : fi.yVals.length < 2 ^ 64), af_toNat_256] at hc
              unfold vkCad3dMaxYPerFiber; omega
            exact hJ (BitVec.ofNat 64 fi.yVals.length, ()) m3
              ⟨rfl, by omega, ⟨hSuppA, hSuppB⟩,
               fun _ => ⟨by rw [← hYuEq, ← hPrefYLen]; exact hLeB', hLeMax⟩, hm3⟩
    · have hfOdd : fBv.toNat % 2 = 1 := by
        have h1 : fi.dimX ≠ 1 := fun h => hc (by rw [h]; rfl)
        rw [hDimEq] at h1; omega
      have hFiY0 : fi.yVals = [] := by rw [hYDef]; simp [hfOdd]
      refine hJ (0#64, ()) m ⟨by rw [hFiY0]; rfl, by rw [hFiY0]; simpa using hYuLe,
        hSuppPrev (by omega), fun he => by omega, ?_⟩
      rw [hFiY0]; simp only [VkCad3dI64ArrayAt, List.length_nil, Nat.add_zero]; fperm hm

/-! ## 3. Function `27`: `vkCad3d_build_autonomous_fibers_wp` -/

/-- 27. `brep_vkcad3d_build_autonomous_fibers`: total-correctness autonomous Stage-2 builder,
with fail-closed `BREP_ERR_DEGENERATE (3)` on unsupported tori or tilted cones. -/
public theorem vkCad3d_build_autonomous_fibers_wp (Γ : Env)
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    (hSort : Γ.Has "brep_vkcad3d_sort_dedup_i64" vkCad3dSortDedupI64Spec)
    (hColY : Γ.Has "brep_vkcad3d_collect_fiber_y" vkCad3dCollectFiberYSpec) :
    ∀ xs m Q X, vkCad3dBuildAutonomousFibersSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_build_autonomous_fibers.body xs m Q X := by
  dsimp only [brep_vkcad3d_build_autonomous_fibers, vkCad3dBuildAutonomousFibersSpec]
  rintro ⟨saPtr, sbPtr, evBufPtr, actxPtr, outNfPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ |
     ⟨hSaNe, hSbNe, hEvNe, hAcNe, hOutNe, solA, solB, evs, evArrPtr, ptmpPtr, pctxPtr,
      fBufPtr, yPoolPtr, zsBufPtr, zPoolPtr, xIntsPtr, evCap, fCap, yCap, yUsed0, zsCap,
      zCap, zUsed0, xCap, nxOut0, R, hFBNe, hYPNe, hXINe, hEvANe,
      hNsA0, hNsAM, hNsB0, hNsBM, hNnA0, hNnAM, hNnB0, hNnBM, hSurfsA, hSurfsB,
      hSlabsA, hSlabsB, hEv0, hEvM, hEvVal, hfCapM, hxCapM, hyCap60, hm0, hRo, hQ⟩)
  · dsimp only at hNull hQ3
    unfold Func.wp brep_vkcad3d_build_autonomous_fibers_body; c0_hfast_nogrp
    · exact hQ3
    · exact hQ3
    · exact hQ3
    · exact hQ3
    · exact hQ3
    · rcases hNull with rfl | rfl | rfl | rfl | rfl <;> exact absurd rfl ‹_›
  · dsimp only at hSaNe hSbNe hEvNe hAcNe hOutNe hRo hQ
    let supp := vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true
    let rawX := vkCad3dExtractXInts evs; let xInts := vkCad3dSortDedupI64 rawX
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let yNeed := vkCad3dFibersYTotal fibers
    let maxRawYOk := ∀ (f : Nat) (hf : f < fibers.length), f % 2 = 0 →
      vkCad3dFibersYTotal (fibers.take f) +
        (vkCad3dCollectFiberY solA (fibers[f]'hf).sxQ).length +
        (vkCad3dCollectFiberY solB (fibers[f]'hf).sxQ).length ≤ yCap ∧
      (fibers[f]'hf).yVals.length ≤ vkCad3dMaxYPerFiber
    have hQ' : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
        (rc = 1#64 ↔ supp ∧ 0 < rawX.length ∧ rawX.length ≤ xCap ∧
          fibers.length ≤ vkCad3dMaxFibers ∧ fibers.length ≤ fCap ∧ maxRawYOk) →
        (rc = 1#64 →
          (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
             fCap yCap yNeed zsCap zCap zUsed0 xCap xInts.length ⋆
           VkCad3dAutoFibersPackAt fBufPtr yPoolPtr fibers ⋆
           VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fibers.length))
             (fCap - fibers.length) ⋆
           VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * yNeed)) (yCap - yNeed) ⋆
           VkCad3dI64ArrayAt xIntsPtr xInts ⋆
           VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
             (xCap - xInts.length) ⋆
           cell64 outNfPtr (BitVec.ofNat 64 fibers.length) ⋆ R) m') →
        (rc ≠ 1#64 → ∃ yU' nx',
          (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
             fCap yCap yU' zsCap zCap zUsed0 xCap nx' ⋆
           VkCad3dFiber2DSlots fBufPtr fCap ⋆ VkCad3dWord64Slots yPoolPtr yCap ⋆
           VkCad3dWord64Slots xIntsPtr xCap ⋆ VkCad3dWord64Slots outNfPtr 1 ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    obtain ⟨hfC64, hyC64, hxC64, lFB, lFC, lYP, lYC, lXI, lXC⟩ :=
      af_actx_loads (fperm% hm0 : (VkCad3dAutoCtxHdrAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
    obtain ⟨hRoA, hRoB, lEvA, _, lNev, _, _⟩ := hRo m _ (fperm% hm0 : (_ ⋆ R) m)
    obtain ⟨sPA, nPA, hsPANe, hnPANe, _, _, lSPA, lNsA, lNPA, lNnA, _, _⟩ := hRoA
    obtain ⟨sPB, nPB, hsPBNe, hnPBNe, _, _, lSPB, lNsB, lNPB, lNnB, _, _⟩ := hRoB
    have hNev64 : evs.length < 2 ^ 64 := by unfold vkCad3dMaxEvents at hEvM; omega
    unfold Func.wp brep_vkcad3d_build_autonomous_fibers_body; c0_hfast_nogrp
    · exact absurd hc hSaNe
    · exact absurd hc hSbNe
    · exact absurd hc hEvNe
    · exact absurd hc hAcNe
    · exact absurd hc hOutNe
    apply vkCad3d_wp_load64 lSPA; c0_hfast_nogrp; · exact absurd hc hsPANe
    apply vkCad3d_wp_load64 lNPA; c0_hfast_nogrp; · exact absurd hc hnPANe
    apply vkCad3d_wp_load64 lSPB; c0_hfast_nogrp; · exact absurd hc hsPBNe
    apply vkCad3d_wp_load64 lNPB; c0_hfast_nogrp; · exact absurd hc hnPBNe
    apply vkCad3d_wp_load64 lEvA; c0_hfast_nogrp; · exact absurd hc hEvANe
    apply vkCad3d_wp_load64 lFB; c0_hfast_nogrp; · exact absurd hc hFBNe
    apply vkCad3d_wp_load64 lYP; c0_hfast_nogrp; · exact absurd hc hYPNe
    apply vkCad3d_wp_load64 lXI; c0_hfast_nogrp; · exact absurd hc hXINe
    apply vkCad3d_wp_load64 lNev; c0_hfast_nogrp
    · exact absurd (by have := congrArg BitVec.toNat hc
                       rw [vkCad3d_bv64_ofNat_toNat hNev64] at this; exact this) (Nat.ne_of_gt hEv0)
    · rw [Nat.mod_eq_of_lt hNev64, af_toNat_2048] at hc; unfold vkCad3dMaxEvents at hEvM; omega
    apply vkCad3d_wp_load64 lNsA; c0_hfast_nogrp
    · exact absurd (by have := congrArg BitVec.toNat hc
                       rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this; exact this)
        (Nat.ne_of_gt hNsA0)
    apply vkCad3d_wp_load64 lNsA; c0_hfast_nogrp
    · rw [Nat.mod_eq_of_lt (by omega : solA.surfs.length < 2 ^ 64), af_toNat_64] at hc
      unfold vkCad3dMaxSurfsProj at hNsAM; omega
    apply vkCad3d_wp_load64 lNsB; c0_hfast_nogrp
    · exact absurd (by have := congrArg BitVec.toNat hc
                       rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this; exact this)
        (Nat.ne_of_gt hNsB0)
    apply vkCad3d_wp_load64 lNsB; c0_hfast_nogrp
    · rw [Nat.mod_eq_of_lt (by omega : solB.surfs.length < 2 ^ 64), af_toNat_64] at hc
      unfold vkCad3dMaxSurfsProj at hNsBM; omega
    apply vkCad3d_wp_load64 lNnA; c0_hfast_nogrp
    · exact absurd (by have := congrArg BitVec.toNat hc
                       rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this; exact this)
        (Nat.ne_of_gt hNnA0)
    apply vkCad3d_wp_load64 lNnA; c0_hfast_nogrp
    · rw [Nat.mod_eq_of_lt (by omega : solA.nodes.length < 2 ^ 64), af_toNat_256] at hc
      unfold vkabMaxNodes at hNnAM; omega
    apply vkCad3d_wp_load64 lNnB; c0_hfast_nogrp
    · exact absurd (by have := congrArg BitVec.toNat hc
                       rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this; exact this)
        (Nat.ne_of_gt hNnB0)
    apply vkCad3d_wp_load64 lNnB; c0_hfast_nogrp
    · rw [Nat.mod_eq_of_lt (by omega : solB.nodes.length < 2 ^ 64), af_toNat_256] at hc
      unfold vkabMaxNodes at hNnBM; omega
    apply vkCad3d_wp_load64 lFC; c0_hfast_nogrp
    · rw [Nat.mod_eq_of_lt hfC64, af_toNat_2048] at hc; unfold vkCad3dMaxFibers at hfCapM; omega
    apply vkCad3d_wp_load64 lXC; c0_hfast_nogrp
    · rw [Nat.mod_eq_of_lt hxC64, af_toNat_2, af_toNat_2048] at hc
      unfold vkCad3dMaxEvents at hxCapM; omega
    apply vkCad3d_wp_load64 lEvA; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lXI; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lXC; c0_hfast_nogrp
    let RBase := VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
      fCap yCap yUsed0 zsCap zCap zUsed0 xCap nxOut0 ⋆
      VkCad3dFiber2DSlots fBufPtr fCap ⋆ VkCad3dWord64Slots yPoolPtr yCap ⋆
      VkCad3dWord64Slots outNfPtr 1 ⋆ R
    have hFailX : ∀ (acc : List Int) (mX : Mem 64), acc.length ≤ xCap → xCap < rawX.length →
        (VkCad3dI64ArrayAt xIntsPtr acc ⋆
         VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * acc.length)) (xCap - acc.length) ⋆
         RBase) mX → Q (5#64, ()) mX := fun acc mX hle hgt hmX => by
      have hmS := vkCad3d_i64Arr_slots_join hmX; rw [Nat.add_sub_of_le hle] at hmS
      exact hQ'.val 5#64 mX (Or.inr (Or.inr rfl))
        (vkCad3d_fail_iff (by decide) (by decide) (fun h => by omega))
        (fun h => absurd h (by decide))
        (fun _ => ⟨yUsed0, nxOut0, by dsimp only [RBase] at hmS; fperm hmS⟩)
    floop_inv
      (inv := fun (nxBv, eBv, ()) mE =>
        eBv.toNat ≤ evs.length ∧
        VkCad3dHold (∃ acc : List Int,
          nxBv.toNat = acc.length ∧ acc.length ≤ xCap ∧
          acc ++ vkCad3dExtractXInts (evs.drop eBv.toNat) = rawX ∧
          (VkCad3dI64ArrayAt xIntsPtr acc ⋆
           VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * acc.length))
             (xCap - acc.length) ⋆ RBase) mE))
      (μ := fun (_, eBv, ()) => evs.length - eBv.toNat)
    · fjump; refine ⟨Nat.zero_le _, ⟨[], rfl, Nat.zero_le _, rfl, ?_⟩⟩
      simp only [VkCad3dI64ArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      dsimp only [RBase]; fperm hm0
    · rename_i mE ihE heLe hHoldE
      rcases hHoldE.val with ⟨acc, hNx, hAccLe, hAccEq, hmE⟩; c0_hfast_nogrp
      · have heLt : eBv.toNat < evs.length := by rw [Nat.mod_eq_of_lt hNev64] at hc; exact hc
        have he1 := vkCad3d_bv64_add1_toNat (x := eBv) (by omega)
        let ev := evs[eBv.toNat]'heLt
        have hEvV := hEvVal ev (List.getElem_mem heLt)
        have hEvRo : VkCad3dRatEventRoAt (evArrPtr + BitVec.ofNat 64 (32 * eBv.toNat)) ev mE :=
          (hRo mE _ (by dsimp only [RBase] at hmE; fperm hmE : (_ ⋆ R) mE)).2.2.2.2.2.2
            eBv.toNat heLt
        obtain ⟨hNumRg, hDen64, _, _, lNum, lDen, _, _⟩ := hEvRo
        rw [← vkCad3d_bv64_mul_off evArrPtr eBv 32] at lNum lDen
        have hAccStep : acc ++ vkCad3dExtractXInts [ev] ++
            vkCad3dExtractXInts (evs.drop (eBv.toNat + 1)) = rawX := by
          rw [List.append_assoc]; unfold vkCad3dExtractXInts at hAccEq ⊢
          rw [List.drop_eq_getElem_cons heLt, List.flatMap_cons] at hAccEq
          simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hAccEq
        apply vkCad3d_wp_load64 lNum; c0_hfast_nogrp
        have hEvV' := hEvV; unfold vkCad3dRatEventValid vkCad3dMaxDen vkCad3dMaxNum at hEvV'
        have hDenN := vkCad3d_bv64_ofNat_toNat hDen64
        have hDenMaxN : (1048576 : BitVec 64).toNat = 1048576 :=
          vkCad3d_bv64_ofNat_toNat (by decide)
        have hDenM : ev.den % 2 ^ 64 = ev.den := Nat.mod_eq_of_lt hDen64
        have hNumOk : ¬ (2 : BitVec 64).toNat * (1099511627776 : BitVec 64).toNat % 2 ^ 64 <
            ((BitVec.ofInt 64 ev.num).toNat + (1099511627776 : BitVec 64).toNat) % 2 ^ 64 :=
          fun h => af_num_shift_fail hNumRg h ⟨hEvV'.2.2.1, hEvV'.2.2.2⟩
        apply vkCad3d_wp_load64 lDen; sym => fsteps_nogrp; ftactic =>
        clear hc hDenN hDenMaxN hDenM hNumOk hEvV'
        dsimp only
        apply af_ev_extract_wp hFdiv hEvV hNumRg hDen64 hNx
          (by rw [vkCad3d_bv64_ofNat_toNat hxC64]; exact hAccLe)
          (by rw [vkCad3d_bv64_ofNat_toNat hxC64]; omega)
          (by rw [vkCad3d_bv64_ofNat_toNat hxC64]; exact hmE)
        · intro cur mC extra hEq hPos hFull hmC
          rw [vkCad3d_bv64_ofNat_toNat hxC64] at hFull hmC
          have hOvf : xCap < rawX.length := by
            have h1 : (cur ++ extra ++ vkCad3dExtractXInts (evs.drop (eBv.toNat + 1))).length =
                rawX.length := congrArg List.length (by rw [hEq]; exact hAccStep)
            simp at h1; omega
          exact hFailX cur mC (by omega) hOvf hmC
        · intro nx' m' hNx' hLe' hm'
          rw [vkCad3d_bv64_ofNat_toNat hxC64] at hLe' hm'
          dsimp only; c0_hfast_nogrp
          apply ihE _ _ (by dsimp only; rw [he1]; omega); dsimp only
          rw [he1]; exact ⟨by omega, ⟨_, hNx', hLe', hAccStep, hm'⟩⟩
      · rename_i hcExit
        have heEq : eBv.toNat = evs.length := by rw [Nat.mod_eq_of_lt hNev64] at hcExit; omega
        rw [heEq, List.drop_length] at hAccEq
        have hAccRaw : acc = rawX := by simpa [vkCad3dExtractXInts] using hAccEq
        subst hAccRaw
        have hRaw0 : rawX.length = 0 := by rw [← hNx, hc]; rfl
        have hmS := vkCad3d_i64Arr_slots_join hmE; rw [Nat.add_sub_of_le hAccLe] at hmS
        exact hQ'.val 3#64 mE (Or.inr (Or.inl rfl))
          (vkCad3d_fail_iff (by decide) (by decide) (fun h => by omega))
          (fun h => absurd h (by decide))
          (fun _ => ⟨yUsed0, nxOut0, by dsimp only [RBase] at hmS; fperm hmS⟩)
      · rename_i hcExit
        have heEq : eBv.toNat = evs.length := by rw [Nat.mod_eq_of_lt hNev64] at hcExit; omega
        rw [heEq, List.drop_length] at hAccEq
        have hAccRaw : acc = rawX := by simpa [vkCad3dExtractXInts] using hAccEq
        subst hAccRaw
        have hRawPos : 0 < rawX.length := Nat.pos_of_ne_zero fun h0 =>
          hc (BitVec.eq_of_toNat_eq (by rw [hNx, h0]; rfl))
        have hXStrict := vkCad3d_sort_dedup_i64_strict rawX
        have hXLe : xInts.length ≤ rawX.length := hXStrict.1
        have hmPos : 0 < xInts.length := hXStrict.2.1 (List.ne_nil_of_length_pos hRawPos)
        have hXne : xInts.isEmpty = false := by
          cases hx : xInts with | nil => rw [hx] at hmPos; simp at hmPos | cons _ _ => rfl
        have hFibDef : fibers = (List.range (2 * xInts.length + 1)).map fun f =>
            ({ sxQ := vkCad3dAutoFiberSxQ xInts f, dimX := 1 - f % 2,
               yVals := if f % 2 = 1 then [] else vkCad3dSortDedupI64
                 (vkCad3dCollectFiberY solA (vkCad3dAutoFiberSxQ xInts f) ++
                  vkCad3dCollectFiberY solB (vkCad3dAutoFiberSxQ xInts f)) } :
               VkCad3dFiber2DInModel) := by
          unfold fibers vkCad3dBuildAutonomousFibers; dsimp only; rw [hXne]; rfl
        have hFibLen : fibers.length = 2 * xInts.length + 1 := by rw [hFibDef]; simp
        have hSortCall : vkCad3dSortDedupI64Spec (xIntsPtr, nxBv, ()) mE
            (fun (mBv, ()) m1 => mBv = BitVec.ofNat 64 xInts.length ∧
              (VkCad3dI64ArrayAt xIntsPtr xInts ⋆
               VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
                 (xCap - xInts.length) ⋆ RBase) m1) (fun _ _ _ _ => False) := by
          refine ⟨rawX, VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * rawX.length))
            (xCap - rawX.length) ⋆ RBase, hNx, by unfold vkCad3dMaxEvents at hxCapM; omega,
            by fperm hmE, fun m1 hm1 => ⟨rfl, ?_⟩⟩
          have hJoin := vkCad3d_word64Slots_append
            (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
            (rawX.length - xInts.length) (xCap - rawX.length)
          have hPtrR : xIntsPtr + BitVec.ofNat 64 (8 * xInts.length) +
              BitVec.ofNat 64 (8 * (rawX.length - xInts.length)) =
              xIntsPtr + BitVec.ofNat 64 (8 * rawX.length) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_of_le hXLe]
          rw [hPtrR, show rawX.length - xInts.length + (xCap - rawX.length) =
              xCap - xInts.length by omega] at hJoin
          rw [hJoin]; fperm hm1
        refine ⟨_, (fun _ _ _ _ => False),
          hSort _ _ _ _ (by dsimp only [vals, Arg.val]; exact hSortCall),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨mBv, ⟨⟩⟩ m1 ⟨rfl, hm1⟩
        have hm64 : xInts.length < 2 ^ 64 := by unfold vkCad3dMaxEvents at hxCapM; omega
        have hNf64 : fibers.length < 2 ^ 64 := by unfold vkCad3dMaxEvents at hxCapM; omega
        obtain ⟨sNx, hm2⟩ := af_actx_store_nx xInts.length hm64
          (fperm% hm1 : (VkCad3dAutoCtxHdrAt actxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m1)
        have hFailX2 : ∀ (rc : BitVec 64) (mF : Mem 64), (rc = 3#64 ∨ rc = 5#64) →
            ¬ (supp ∧ fibers.length ≤ vkCad3dMaxFibers ∧ fibers.length ≤ fCap ∧ maxRawYOk) →
            (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
               fCap yCap yUsed0 zsCap zCap zUsed0 xCap xInts.length ⋆
             VkCad3dFiber2DSlots fBufPtr fCap ⋆ VkCad3dWord64Slots yPoolPtr yCap ⋆
             VkCad3dI64ArrayAt xIntsPtr xInts ⋆
             VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
               (xCap - xInts.length) ⋆ VkCad3dWord64Slots outNfPtr 1 ⋆ R) mF →
            Q (rc, ()) mF := fun rc mF hrc hNot hmF => by
          have hmS := vkCad3d_i64Arr_slots_join (fperm% hmF :
            (VkCad3dI64ArrayAt xIntsPtr xInts ⋆
             VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
               (xCap - xInts.length) ⋆ _) mF)
          rw [Nat.add_sub_of_le (by omega)] at hmS
          have hrcNe : rc ≠ 1#64 := by rcases hrc with rfl | rfl <;> decide
          exact hQ'.val rc mF (Or.inr hrc)
            ⟨fun h => absurd h hrcNe,
             fun h => absurd ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩ hNot⟩
            (fun h => absurd h hrcNe) (fun _ => ⟨yUsed0, xInts.length, by fperm hmS⟩)
        obtain ⟨_, _, _, lFB2, lFC2, lYP2, lYC2, _, _⟩ := af_actx_loads hm2
        have hNfToNat : ((2 : BitVec 64).toNat * (xInts.length % 2 ^ 64) +
            (1 : BitVec 64).toNat) % 2 ^ 64 = fibers.length := by
          rw [Nat.mod_eq_of_lt hm64, show (2 : BitVec 64).toNat = 2 from rfl,
            show (1 : BitVec 64).toNat = 1 from rfl, ← hFibLen, Nat.mod_eq_of_lt hNf64]
        have hNfVal : (2 * BitVec.ofNat 64 xInts.length + 1) = BitVec.ofNat 64 fibers.length :=
          BitVec.eq_of_toNat_eq (by
            rw [hFibLen, BitVec.toNat_add, BitVec.toNat_mul, vkCad3d_bv64_ofNat_toNat hm64,
              show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by unfold vkCad3dMaxEvents at hxCapM; omega),
              Nat.mod_eq_of_lt (by unfold vkCad3dMaxEvents at hxCapM; omega),
              vkCad3d_bv64_ofNat_toNat (by unfold vkCad3dMaxEvents at hxCapM; omega)])
        apply vkCad3d_wp_store64 sNx; c0_hfast_nogrp
        · have hGt : vkCad3dMaxFibers < fibers.length := by
            rw [hNfToNat, af_toNat_2048] at hc; unfold vkCad3dMaxFibers; exact hc
          exact hFailX2 5#64 _ (Or.inr rfl) (fun h => by omega) (by fperm hm2)
        have hNfLeMax : fibers.length ≤ vkCad3dMaxFibers := by
          rw [hNfToNat, af_toNat_2048] at hc; unfold vkCad3dMaxFibers; omega
        apply vkCad3d_wp_load64 lFC2; c0_hfast_nogrp
        · have hGt : fCap < fibers.length := by
            rw [hNfToNat, Nat.mod_eq_of_lt hfC64] at hc; exact hc
          exact hFailX2 5#64 _ (Or.inr rfl) (fun h => by omega) (by fperm hm2)
        have hNfLeCap : fibers.length ≤ fCap := by
          rw [hNfToNat, Nat.mod_eq_of_lt hfC64] at hc; omega
        rw [hNfVal]
        apply vkCad3d_wp_load64 lFB2; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lYP2; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lYC2; c0_hfast_nogrp
        let RStatic := VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr
          xIntsPtr fCap yCap yUsed0 zsCap zCap zUsed0 xCap xInts.length ⋆
          VkCad3dI64ArrayAt xIntsPtr xInts ⋆
          VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
            (xCap - xInts.length) ⋆ VkCad3dWord64Slots outNfPtr 1 ⋆ R
        have hXInZ : ∀ k (hk : k < xInts.length),
            -vkCad3dZRootBound ≤ xInts[k]'hk ∧ xInts[k]'hk ≤ vkCad3dZRootBound := fun k hk =>
          af_extract_in_zroot evs _ ((hXStrict.2.2.1 _).mp (List.getElem_mem hk))
        floop_inv
          (inv := fun (yUsedBv, fBv, ()) mF =>
            fBv.toNat ≤ fibers.length ∧
            yUsedBv.toNat = vkCad3dFibersYTotal (fibers.take fBv.toNat) ∧
            yUsedBv.toNat ≤ yCap ∧ (0 < fBv.toNat → supp) ∧
            (∀ g (hg : g < fBv.toNat) (hgF : g < fibers.length), g % 2 = 0 →
              vkCad3dFibersYTotal (fibers.take g) +
                (vkCad3dCollectFiberY solA (fibers[g]'hgF).sxQ).length +
                (vkCad3dCollectFiberY solB (fibers[g]'hgF).sxQ).length ≤ yCap ∧
              (fibers[g]'hgF).yVals.length ≤ vkCad3dMaxYPerFiber) ∧
            (VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
             VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat))
               (fCap - fBv.toNat) ⋆
             VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * yUsedBv.toNat))
               (yCap - yUsedBv.toNat) ⋆ RStatic) mF)
          (μ := fun (_, fBv, ()) => fibers.length - fBv.toNat)
        · fjump
          refine ⟨Nat.zero_le _, rfl, Nat.zero_le _,
            fun h0 => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at h0; omega,
            fun _ hg _ _ => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hg; omega, ?_⟩
          rw [show (0 : BitVec 64).toNat = 0 from rfl]
          simp only [List.take_zero, VkCad3dAutoFibersPackAt, Nat.mul_zero, BitVec.add_zero,
            Nat.sub_zero]; dsimp only [RStatic]; fperm hm2
        · rename_i mF ihF hfLe hYuEq hYuLe hSuppPrev hPrevOk hmF; c0_hfast_nogrp
          · have hfLt : fBv.toNat < fibers.length := by rw [Nat.mod_eq_of_lt hNf64] at hc; exact hc
            have hf1 := vkCad3d_bv64_add1_toNat (x := fBv) (by omega)
            let fi := fibers[fBv.toNat]'hfLt
            have hFiDef : fi =
                ({ sxQ := vkCad3dAutoFiberSxQ xInts fBv.toNat, dimX := 1 - fBv.toNat % 2,
                   yVals := if fBv.toNat % 2 = 1 then [] else vkCad3dSortDedupI64
                     (vkCad3dCollectFiberY solA (vkCad3dAutoFiberSxQ xInts fBv.toNat) ++
                      vkCad3dCollectFiberY solB (vkCad3dAutoFiberSxQ xInts fBv.toNat)) } :
                   VkCad3dFiber2DInModel) := by
              simp only [fi, hFibDef, List.getElem_map, List.getElem_range]
            have hFiSx : fi.sxQ = vkCad3dAutoFiberSxQ xInts fBv.toNat := by rw [hFiDef]
            have hSxBnd : -(32768 : Int) ≤ fi.sxQ ∧ fi.sxQ ≤ 32768 := by
              rw [hFiSx]; exact af_sx_bnd hmPos (by omega) hXInZ
            have hSxRg : vkCad3dInI64 fi.sxQ := by unfold vkCad3dInI64; omega
            have hDxBv : 1 - (fBv &&& 1) = BitVec.ofNat 64 fi.dimX := by
              have hAnd : (fBv &&& 1).toNat = fBv.toNat % 2 := by
                rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
              apply BitVec.eq_of_toNat_eq; rw [hFiDef]; dsimp only
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                (by rw [hAnd, show (1 : BitVec 64).toNat = 1 from rfl]; omega)),
                hAnd, show (1 : BitVec 64).toNat = 1 from rfl, vkCad3d_bv64_ofNat_toNat (by omega)]
            dsimp only
            apply af_fiber_sx_wp hmPos hm64 hFibLen hNf64 hfLt
              (fun idx hi => vkCad3d_i64Arr_load hi
                (R := VkCad3dAutoFibersPackAt fBufPtr yPoolPtr (fibers.take fBv.toNat) ⋆
                  VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fBv.toNat))
                    (fCap - fBv.toNat) ⋆
                  VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * yUsedBv.toNat))
                    (yCap - yUsedBv.toNat) ⋆
                  VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr
                    xIntsPtr fCap yCap yUsed0 zsCap zCap zUsed0 xCap xInts.length ⋆
                  VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
                    (xCap - xInts.length) ⋆ VkCad3dWord64Slots outNfPtr 1 ⋆ R)
                (by dsimp only [RStatic] at hmF; fperm hmF))
            dsimp only; rw [← hFiSx, hDxBv]
            apply af_even_fiber_wp hSort hColY hNsAM hNnAM hNsBM hNnBM hSurfsA hSurfsB
              hSlabsA hSlabsB hfLt (by omega)
              (by change fi.dimX = _; rw [hFiDef])
              (by change fi.yVals = if fBv.toNat % 2 = 1 then [] else vkCad3dSortDedupI64
                    (vkCad3dCollectFiberY solA fi.sxQ ++ vkCad3dCollectFiberY solB fi.sxQ)
                  rw [hFiSx, hFiDef])
              hSxBnd hYuEq hYuLe hyCap60 hSuppPrev hmF
              (fun mx P hP =>
                let h := hRo mx
                  (P ⋆ VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr
                    xIntsPtr fCap yCap yUsed0 zsCap zCap zUsed0 xCap xInts.length ⋆
                   VkCad3dI64ArrayAt xIntsPtr xInts ⋆
                   VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
                     (xCap - xInts.length) ⋆ VkCad3dWord64Slots outNfPtr 1)
                  (by dsimp only [RStatic] at hP; fperm hP)
                ⟨h.1, h.2.1⟩)
              (fun rc mFail hrc hNot hmFail => hFailX2 rc mFail hrc
                (fun h => hNot ⟨h.1, fun he => h.2.2.2 fBv.toNat hfLt he⟩)
                (by dsimp only [RStatic] at hmFail; fperm hmFail))
            intro m2 hYuNextLe hSuppNow hCurOk hm2
            dsimp only; c0_hfast_nogrp
            have hYuNextLe' : yUsedBv.toNat + fi.yVals.length ≤ yCap := hYuNextLe
            obtain ⟨s0, s1, s2, s3, hm3⟩ := af_store_fiber_step hfLt (by omega) hYuEq hSxRg
              (show fi.dimX ≤ 1 by rw [hFiDef]; dsimp only; omega)
              (show fi.yVals.length < 2 ^ 64 by omega) hm2
            apply vkCad3d_wp_store64 s0; c0_hfast_nogrp
            apply vkCad3d_wp_store64 s1; c0_hfast_nogrp
            apply vkCad3d_wp_store64 s2; c0_hfast_nogrp
            apply vkCad3d_wp_store64 s3; c0_hfast_nogrp
            have hYuAdd : (yUsedBv + BitVec.ofNat 64 fi.yVals.length).toNat =
                yUsedBv.toNat + fi.yVals.length := by
              rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat (by omega),
                Nat.mod_eq_of_lt (by omega)]
            apply ihF _ _ (by dsimp only; rw [hf1]; omega); dsimp only
            rw [hf1, hYuAdd, List.take_succ_eq_append_getElem hfLt, af_yTotal_snoc, ← hYuEq]
            refine ⟨by omega, rfl, hYuNextLe, fun _ => hSuppNow, fun g hg hgF hge => ?_, ?_⟩
            · by_cases hlt : g < fBv.toNat
              · exact hPrevOk g hlt hgF hge
              · have hEqg : g = fBv.toNat := by omega
                subst hEqg; exact hCurOk hge
            · rw [← List.take_succ_eq_append_getElem hfLt]; exact hm3
          · have hfEq : fBv.toNat = fibers.length := by rw [Nat.mod_eq_of_lt hNf64] at hc; omega
            rw [hfEq, List.take_length] at hYuEq hmF
            have hYuBv : yUsedBv = BitVec.ofNat 64 yNeed :=
              BitVec.eq_of_toNat_eq (by rw [hYuEq, vkCad3d_bv64_ofNat_toNat (by omega)])
            obtain ⟨sYu, hmF1⟩ := af_actx_store_yused yNeed (by omega)
              (fperm% hmF : (VkCad3dAutoCtxHdrAt actxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) mF)
            obtain ⟨sNf, hmF2⟩ := vkCad3d_word64Slots_one_store (BitVec.ofNat 64 fibers.length)
              (fperm% hmF1 : (VkCad3dWord64Slots outNfPtr 1 ⋆ _) _)
            rw [hYuBv]; apply vkCad3d_wp_store64 sYu; apply vkCad3d_wp_store64 sNf; c0_hfast_nogrp
            refine hQ'.val 1#64 _ (Or.inl rfl)
              ⟨fun _ => ⟨hSuppPrev (by omega), hRawPos, hAccLe, hNfLeMax, hNfLeCap,
                fun g hg hge => hPrevOk g (by omega) hg hge⟩, fun _ => rfl⟩
              (fun _ => by rw [hYuEq] at hmF2; fperm hmF2) (fun hne => absurd rfl hne)

#assert_std3 vkCad3d_build_autonomous_fibers_wp

end LeanQbe.T.Examples.BRep.Proofs
