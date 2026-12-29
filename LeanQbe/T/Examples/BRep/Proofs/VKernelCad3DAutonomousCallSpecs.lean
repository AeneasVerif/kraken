/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DUnit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousMath
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Arch-Free Machine-Code `QbeCallSpec` & Total-Correctness `nativeSpec` Bridges for
  Autonomous 3D Collins CAD (`NativeBRepVKernelCad3D`, `37` fns / `22` exports)

Zero ISA imports, `<= std3`, `0 sorry`, `100% #assert_std3`:
1. Pure-register `QbeCallSpec`s ready for `Real.lift (by decide)` to `CodeImage.Spec byteSem` on
   both `Amd64` and `Arm64`:
   * `vkCad3dIsqrt64_callSpec` (`brep_vkcad3d_isqrt64`): exact `r^2 ≤ n < (r + 1)^2` for all `u64`
   * `vkCad3dFloorDiv_callSpec` (`brep_vkcad3d_floor_div`): exact `q * den ≤ num < (q + 1) * den`
2. Full pointer-graph total-correctness `nativeSpec` bridges for closed host-free `ByteSteps`:
   * `vkCad3dSortDedupI64_nativeSpec` (`brep_vkcad3d_sort_dedup_i64`)
   * `vkCad3dBuildAutonomousFibers_nativeSpec` (`brep_vkcad3d_build_autonomous_fibers`)
   * `vkCad3dSolveZStackAuto_nativeSpec` (`brep_vkcad3d_solve_z_stack_autonomous`)
   * **`vkCad3dBuildAutonomousTotal_nativeSpec`** (`brep_vkcad3d_build_autonomous`):
     **UNCONDITIONAL TOTAL CORRECTNESS** — given `VkCad3dAutoPlanarPairValid solA solB`, `op ≤ 2`,
     and sufficient caller workspace capacities `VkCad3dAutoCapsOk L solA solB` (with ZERO
     caller-supplied fibers or z-root tables!), guarantees `rc = 1#64` (NEVER fails), writes exact
     `VkCad3dRegOutHdrAt` & `VkCad3dBndFaceArrayAt`, proves exact Requicha `SetEq3` with
     `RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)`, and proves exact
     2-chain boundary flux conservation across all separating sheets!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Pure-Register `QbeCallSpec`s (`isqrt64`, `floor_div`) -/

@[expose] public section

def vkCad3dIsqrt64Abi (n : UInt64) : NativeAbi := NativeAbi.imms #[n]
def vkCad3dIsqrt64Dom (n : UInt64) : NativeDom :=
  nativeArenaDom (vkCad3dIsqrt64Abi n) maxNativeArenaBytes
def vkCad3dIsqrt64Post (n : UInt64) : NativePost := fun _ obs =>
  let r := vkCad3dIsqrt64 n.toNat
  obs.rc = BitVec.ofNat 64 r ∧ r * r ≤ n.toNat ∧ n.toNat < (r + 1) * (r + 1)

def vkCad3dFloorDivAbi (num den : UInt64) : NativeAbi := NativeAbi.imms #[num, den]
def vkCad3dFloorDivDom (num den : UInt64) : NativeDom :=
  (vkCad3dFloorDivAbi num den).guardDom fun ins =>
    nativeArenaDom (vkCad3dFloorDivAbi num den) maxNativeArenaBytes ins &&
    decide (-(2 ^ 62 : Int) < num.toBitVec.toInt ∧ num.toBitVec.toInt < 2 ^ 62 ∧ 0 < den.toNat)
def vkCad3dFloorDivPost (num den : UInt64) : NativePost := fun _ obs =>
  let q := vkCad3dFloorDiv num.toBitVec.toInt den.toNat
  obs.rc = BitVec.ofInt 64 q ∧
  q * (den.toNat : Int) ≤ num.toBitVec.toInt ∧ num.toBitVec.toInt < (q + 1) * (den.toNat : Int)

def vkCad3dSortDedupI64NativeArgs : List NativeArg := [.ptr 0, .imm 0]

def vkCad3dBuildAutoFibersNativeArgs : List NativeArg :=
  [.ptr 0, .ptr 1, .ptr 2, .ptr 3, .ptr 4]

def vkCad3dSolveZStackAutoNativeArgs : List NativeArg :=
  [.ptr 0, .ptr 1, .ptr 2, .ptr 3, .imm 0, .ptr 4]

def vkCad3dBuildAutonomousNativeArgs : List NativeArg := [.ptr 0]

end

private theorem auto_specs_nodup : (vkCad3dSpecs.map SpecEntry.name).Nodup := by
  simp [vkCad3dSpecs]

private theorem auto_env_has {e : SpecEntry} (hmem : e ∈ vkCad3dSpecs)
    (hnoex : e.noExit = false) : brepVKernelCad3DEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self auto_specs_nodup).has_of_noExit_false hmem hnoex

private theorem auto_fn_wp {f : Fn} (hf : f ∈ brepVKernelCad3DMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelCad3DEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelCad3DEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelCad3DMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

public section

/-- 1. Arch-free `QbeCallSpec` for `brep_vkcad3d_isqrt64` (total correctness for ALL `u64`). -/
theorem vkCad3dIsqrt64_callSpec (n : UInt64) :
    QbeCallSpec brepVKernelCad3DUnit "brep_vkcad3d_isqrt64"
      (vkCad3dIsqrt64Abi n) (vkCad3dIsqrt64Dom n) (vkCad3dIsqrt64Post n) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkcad3d_isqrt64, by
        simp [brepVKernelCad3DUnit, brepVKernelCad3DMod, brepVKernelCad3D_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec :=
    auto_env_has (e := ⟨"brep_vkcad3d_isqrt64", [i64], [i64], vkCad3dIsqrt64Spec, false⟩)
      (by simp [vkCad3dSpecs]) rfl
  have hEx := vkCad3d_isqrt64_exact (n := n.toNat) (by exact n.toBitVec.isLt)
  exact hHas (n.toBitVec, ()) m _ _ ⟨#[], ArenaReadsOuts.empty, rfl, hEx.1, hEx.2.1⟩

/-- 2. Arch-free `QbeCallSpec` for `brep_vkcad3d_floor_div` (`|num| < 2^62`). -/
theorem vkCad3dFloorDiv_callSpec (num den : UInt64) :
    QbeCallSpec brepVKernelCad3DUnit "brep_vkcad3d_floor_div"
      (vkCad3dFloorDivAbi num den) (vkCad3dFloorDivDom num den) (vkCad3dFloorDivPost num den) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkcad3d_floor_div, by
        simp [brepVKernelCad3DUnit, brepVKernelCad3DMod, brepVKernelCad3D_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs _ _ _ _ m _
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have ⟨hLo, hHi, hDenPos⟩ := of_decide_eq_true hex.2
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec :=
    auto_env_has (e := ⟨"brep_vkcad3d_floor_div", [i64, i64], [i64], vkCad3dFloorDivSpec, false⟩)
      (by simp [vkCad3dSpecs]) rfl
  have hEx := vkCad3d_floor_div_exact num.toBitVec.toInt hDenPos
  exact hHas (num.toBitVec, den.toBitVec, ()) m _ _
    ⟨hLo, hHi, #[], ArenaReadsOuts.empty, rfl, hEx.2.1, hEx.2.2⟩

/-- 3. Pointer-graph total-correctness `nativeSpec` for `brep_vkcad3d_sort_dedup_i64`. -/
theorem vkCad3dSortDedupI64_nativeSpec {arrPtr nBv : BitVec 64} {xs : List Int}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hN : nBv.toNat = xs.length) (hLt : xs.length < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt arrPtr xs ⋆ R) m) :
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_sort_dedup_i64"
      vkCad3dSortDedupI64NativeArgs (arrPtr, nBv, ()) m
      (fun rets m' =>
        let res := vkCad3dSortDedupI64 xs
        rets.1 = BitVec.ofNat 64 res.length ∧
        (∀ i j (hi : i < res.length) (hj : j < res.length), i < j → res[i]'hi < res[j]'hj) ∧
        (∀ x, x ∈ res ↔ x ∈ xs) ∧
        (VkCad3dI64ArrayAt arrPtr res ⋆
         VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * res.length))
           (xs.length - res.length) ⋆ R) m') X := by
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_sort_dedup_i64" vkCad3dSortDedupI64Spec :=
    auto_env_has (e := ⟨"brep_vkcad3d_sort_dedup_i64", [i64, i64], [i64],
      vkCad3dSortDedupI64Spec, false⟩) (by simp [vkCad3dSpecs]) rfl
  have hMem : brep_vkcad3d_sort_dedup_i64 ∈ brepVKernelCad3DMod.fns := by
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  refine ⟨brep_vkcad3d_sort_dedup_i64.body, hMem, auto_fn_wp hMem ?_⟩
  change brepVKernelCad3DEnv "brep_vkcad3d_sort_dedup_i64" [i64, i64] [i64] (arrPtr, nBv, ()) m _ _
  have hS := vkCad3d_sort_dedup_i64_strict xs
  exact hHas (arrPtr, nBv, ()) m _ _
    ⟨xs, R, hN, hLt, hm, fun m' hm' => ⟨rfl, hS.2.2.2, hS.2.2.1, hm'⟩⟩

/-- 4. Pointer-graph biconditional total-correctness `nativeSpec` for
`brep_vkcad3d_build_autonomous_fibers`. -/
theorem vkCad3dBuildAutonomousFibers_nativeSpec
    {saPtr sbPtr evBufPtr actxPtr outNfPtr evArrPtr ptmpPtr pctxPtr fBufPtr yPoolPtr
     zsBufPtr zPoolPtr xIntsPtr : BitVec 64}
    {solA solB : VkabSolidDescModel} {evs : List VkCad3dRatEventModel}
    {evCap fCap yCap yUsed0 zsCap zCap zUsed0 xCap nxOut0 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hSaNe : saPtr ≠ 0#64) (hSbNe : sbPtr ≠ 0#64) (hEvNe : evBufPtr ≠ 0#64)
    (hAxNe : actxPtr ≠ 0#64) (hNfNe : outNfPtr ≠ 0#64)
    (hFbNe : fBufPtr ≠ 0#64) (hYpNe : yPoolPtr ≠ 0#64)
    (hXiNe : xIntsPtr ≠ 0#64) (hEaNe : evArrPtr ≠ 0#64)
    (hSa1 : 0 < solA.surfs.length) (hSaM : solA.surfs.length ≤ vkCad3dMaxSurfsProj)
    (hSb1 : 0 < solB.surfs.length) (hSbM : solB.surfs.length ≤ vkCad3dMaxSurfsProj)
    (hNa1 : 0 < solA.nodes.length) (hNaM : solA.nodes.length ≤ vkabMaxNodes)
    (hNb1 : 0 < solB.nodes.length) (hNbM : solB.nodes.length ≤ vkabMaxNodes)
    (hSvA : ∀ s ∈ solA.surfs, VkabSurfValid s) (hSvB : ∀ s ∈ solB.surfs, VkabSurfValid s)
    (hSlA : ∀ nd ∈ solA.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hSlB : ∀ nd ∈ solB.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hEv1 : 0 < evs.length) (hEvM : evs.length ≤ vkCad3dMaxEvents)
    (hEvV : ∀ e ∈ evs, vkCad3dRatEventValid e)
    (hFCap : fCap ≤ vkCad3dMaxFibers) (hXCap : xCap ≤ 2 * vkCad3dMaxEvents)
    (hYCap : yCap < 2 ^ 60)
    (hm : (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
             fCap yCap yUsed0 zsCap zCap zUsed0 xCap nxOut0 ⋆
           VkCad3dFiber2DSlots fBufPtr fCap ⋆
           VkCad3dWord64Slots yPoolPtr yCap ⋆
           VkCad3dWord64Slots xIntsPtr xCap ⋆
           VkCad3dWord64Slots outNfPtr 1 ⋆ R) m)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt saPtr solA m1 ∧ VkCad3dSolidDescRoAt sbPtr solB m1 ∧
      loadVal m1 i64 evBufPtr = some evArrPtr ∧
      loadVal m1 i64 (evBufPtr + 8#64) = some (BitVec.ofNat 64 evCap) ∧
      loadVal m1 i64 (evBufPtr + 16#64) = some (BitVec.ofNat 64 evs.length) ∧
      loadVal m1 i64 (evBufPtr + 24#64) = some ptmpPtr ∧
      ∀ (k : Nat) (hk : k < evs.length),
        VkCad3dRatEventRoAt (evArrPtr + BitVec.ofNat 64 (32 * k)) (evs[k]'hk) m1) :
    let rawX := vkCad3dExtractXInts evs
    let xInts := vkCad3dSortDedupI64 rawX
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let yNeed := vkCad3dFibersYTotal fibers
    let supp := vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true
    let capOk := supp ∧ 0 < rawX.length ∧ rawX.length ≤ xCap ∧
      fibers.length ≤ vkCad3dMaxFibers ∧ fibers.length ≤ fCap ∧
      ∀ (f : Nat) (hf : f < fibers.length), f % 2 = 0 →
        vkCad3dFibersYTotal (fibers.take f) +
          (vkCad3dCollectFiberY solA (fibers[f]'hf).sxQ).length +
          (vkCad3dCollectFiberY solB (fibers[f]'hf).sxQ).length ≤ yCap ∧
        (fibers[f]'hf).yVals.length ≤ vkCad3dMaxYPerFiber
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_build_autonomous_fibers"
      vkCad3dBuildAutoFibersNativeArgs
      (saPtr, sbPtr, evBufPtr, actxPtr, outNfPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = 3#64 ∨ rets.1 = 5#64) ∧
        (rets.1 = 1#64 ↔ capOk) ∧
        (rets.1 = 1#64 →
          (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
             fCap yCap yNeed zsCap zCap zUsed0 xCap xInts.length ⋆
           VkCad3dAutoFibersPackAt fBufPtr yPoolPtr fibers ⋆
           VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fibers.length))
             (fCap - fibers.length) ⋆
           VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * yNeed)) (yCap - yNeed) ⋆
           VkCad3dI64ArrayAt xIntsPtr xInts ⋆
           VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
             (xCap - xInts.length) ⋆
           cell64 outNfPtr (BitVec.ofNat 64 fibers.length) ⋆ R) m')) X := by
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_build_autonomous_fibers"
      vkCad3dBuildAutonomousFibersSpec :=
    auto_env_has (e := ⟨"brep_vkcad3d_build_autonomous_fibers", [i64, i64, i64, i64, i64], [i64],
      vkCad3dBuildAutonomousFibersSpec, false⟩) (by simp [vkCad3dSpecs]) rfl
  have hMem : brep_vkcad3d_build_autonomous_fibers ∈ brepVKernelCad3DMod.fns := by
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  refine ⟨brep_vkcad3d_build_autonomous_fibers.body, hMem, auto_fn_wp hMem ?_⟩
  change brepVKernelCad3DEnv "brep_vkcad3d_build_autonomous_fibers"
    [i64, i64, i64, i64, i64] [i64] (saPtr, sbPtr, evBufPtr, actxPtr, outNfPtr, ()) m _ _
  exact hHas (saPtr, sbPtr, evBufPtr, actxPtr, outNfPtr, ()) m _ _
    (Or.inr ⟨hSaNe, hSbNe, hEvNe, hAxNe, hNfNe, solA, solB, evs, evArrPtr, ptmpPtr, pctxPtr,
      fBufPtr, yPoolPtr, zsBufPtr, zPoolPtr, xIntsPtr, evCap, fCap, yCap, yUsed0, zsCap, zCap,
      zUsed0, xCap, nxOut0, R, hFbNe, hYpNe, hXiNe, hEaNe, hSa1, hSaM, hSb1, hSbM, hNa1, hNaM,
      hNb1, hNbM, hSvA, hSvB, hSlA, hSlB, hEv1, hEvM, hEvV, hFCap, hXCap, hYCap, hm, hRo,
      fun rc m' hRng hIff hOk _ => ⟨hRng, hIff, hOk⟩⟩)

/-- 5. Pointer-graph biconditional total-correctness `nativeSpec` for
`brep_vkcad3d_solve_z_stack_autonomous`. -/
theorem vkCad3dSolveZStackAuto_nativeSpec
    {saPtr sbPtr sampPtr zOutPtr zCapBv outNrPtr : BitVec 64}
    {solA solB : VkabSolidDescModel} {sm : VkCad3dBaseSample2DModel}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hSaNe : saPtr ≠ 0#64) (hSbNe : sbPtr ≠ 0#64) (hSmNe : sampPtr ≠ 0#64)
    (hNrNe : outNrPtr ≠ 0#64) (hZoNe : 0 < zCapBv.toNat → zOutPtr ≠ 0#64)
    (hZCapLt : zCapBv.toNat < 2 ^ 59)
    (hSa1 : 0 < solA.surfs.length) (hSaM : solA.surfs.length ≤ vkCad3dMaxSurfsProj)
    (hSb1 : 0 < solB.surfs.length) (hSbM : solB.surfs.length ≤ vkCad3dMaxSurfsProj)
    (hNa1 : 0 < solA.nodes.length) (hNaM : solA.nodes.length ≤ vkabMaxNodes)
    (hNb1 : 0 < solB.nodes.length) (hNbM : solB.nodes.length ≤ vkabMaxNodes)
    (hSvA : ∀ s ∈ solA.surfs, VkabSurfValid s ∧ s.surfId < 2 ^ 32)
    (hSvB : ∀ s ∈ solB.surfs, VkabSurfValid s ∧ s.surfId < 2 ^ 32)
    (hSlA : ∀ nd ∈ solA.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hSlB : ∀ nd ∈ solB.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hQ2 : sm.q = 2) (hSxLo : -(32768 : Int) ≤ sm.sxQ) (hSxHi : sm.sxQ ≤ 32768)
    (hSyLo : -(32768 : Int) ≤ sm.syQ) (hSyHi : sm.syQ ≤ 32768)
    (hm : (VkCad3dZRootSlots zOutPtr zCapBv.toNat ⋆ VkCad3dWord64Slots outNrPtr 1 ⋆ R) m)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt saPtr solA m1 ∧ VkCad3dSolidDescRoAt sbPtr solB m1 ∧
      VkCad3dBaseSample2DRoAt sampPtr sm m1) :
    let supp := vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true
    let rawZ := if sm.dim2 < 2 then []
      else vkCad3dCollectCellZ solA sm.sxQ sm.syQ ++ vkCad3dCollectCellZ solB sm.sxQ sm.syQ
    let res := vkCad3dSolveZStackAuto solA solB sm
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_solve_z_stack_autonomous"
      vkCad3dSolveZStackAutoNativeArgs
      (saPtr, sbPtr, sampPtr, zOutPtr, zCapBv, outNrPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = 3#64 ∨ rets.1 = 5#64) ∧
        (rets.1 = 1#64 ↔
          (sm.dim2 < 2 ∨ supp) ∧ rawZ.length ≤ zCapBv.toNat ∧
          res.roots.length ≤ vkCad3dMaxZRoots) ∧
        (¬ (sm.dim2 < 2) → ¬ supp →
          (vkCad3dAutoSolidSupported solA = true →
            (vkCad3dCollectCellZ solA sm.sxQ sm.syQ).length ≤ zCapBv.toNat) →
          rets.1 = 3#64) ∧
        (rets.1 = 1#64 →
          (VkCad3dZRootArrayAt zOutPtr res.roots ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * res.roots.length))
             (zCapBv.toNat - res.roots.length) ⋆
           cell64 outNrPtr (BitVec.ofNat 64 res.roots.length) ⋆ R) m')) X := by
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_solve_z_stack_autonomous"
      vkCad3dSolveZStackAutoSpec :=
    auto_env_has (e := ⟨"brep_vkcad3d_solve_z_stack_autonomous",
      [i64, i64, i64, i64, i64, i64], [i64], vkCad3dSolveZStackAutoSpec, false⟩)
      (by simp [vkCad3dSpecs]) rfl
  have hMem : brep_vkcad3d_solve_z_stack_autonomous ∈ brepVKernelCad3DMod.fns := by
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  refine ⟨brep_vkcad3d_solve_z_stack_autonomous.body, hMem, auto_fn_wp hMem ?_⟩
  change brepVKernelCad3DEnv "brep_vkcad3d_solve_z_stack_autonomous"
    [i64, i64, i64, i64, i64, i64] [i64]
    (saPtr, sbPtr, sampPtr, zOutPtr, zCapBv, outNrPtr, ()) m _ _
  exact hHas (saPtr, sbPtr, sampPtr, zOutPtr, zCapBv, outNrPtr, ()) m _ _
    (Or.inr ⟨hSaNe, hSbNe, hSmNe, hNrNe, solA, solB, sm, R, hZoNe, hZCapLt, hSa1, hSaM, hSb1,
      hSbM, hNa1, hNaM, hNb1, hNbM, hSvA, hSvB, hSlA, hSlB, hQ2, hSxLo, hSxHi, hSyLo, hSyHi,
      hm, hRo, fun rc m' hRng hIff hUnsup hOk _ => ⟨hRng, hIff, hUnsup, hOk⟩⟩)

end

/-! ## 2. Self-Contained Autonomous Pipeline Layout & Total-Correctness `nativeSpec` -/

@[expose] public section

/-- Complete workspace pointer & capacity descriptor for `brep_vkcad3d_build_autonomous`.
Notice there are ZERO caller-supplied fiber or z-root tables — ONLY empty caller workspace
buffers with capacities, plus read-only solid descriptors `(saPtr, sbPtr)`! -/
structure VkCad3dAutoLayout where
  actxPtr   : BitVec 64
  pctxPtr   : BitVec 64
  fBufPtr   : BitVec 64
  yPoolPtr  : BitVec 64
  zsBufPtr  : BitVec 64
  zPoolPtr  : BitVec 64
  xIntsPtr  : BitVec 64
  lPtr      : BitVec 64
  asPtr     : BitVec 64
  riPtr     : BitVec 64
  roPtr     : BitVec 64
  smPtr     : BitVec 64
  evPtr     : BitVec 64
  evArrPtr  : BitVec 64
  projPtr   : BitVec 64
  exPtr     : BitVec 64
  saPtr     : BitVec 64
  sbPtr     : BitVec 64
  basePtr   : BitVec 64
  c3Ptr     : BitVec 64
  scrPtr    : BitVec 64
  ptPtr     : BitVec 64
  sgnPtr    : BitVec 64
  adPtr     : BitVec 64
  shPtr     : BitVec 64
  eaPtr     : BitVec 64
  esPtr     : BitVec 64
  brPtr     : BitVec 64
  scPtr     : BitVec 64
  vtPtr     : BitVec 64
  inPtr     : BitVec 64
  bfPtr     : BitVec 64
  twPtr     : BitVec 64
  evCap     : Nat
  fCap      : Nat
  yCap      : Nat
  zsCap     : Nat
  zCap      : Nat
  xCap      : Nat
  bCap      : Nat
  cCap      : Nat
  sCap      : Nat
  aCap      : Nat
  shCap     : Nat
  bCapOut   : Nat
  tCapOut   : Nat

/-- Exact sum of `z`-roots across the first `k` stacks. -/
def vkCad3dZStacksTotal (zStacks : List VkCad3dZStackInModel) : Nat :=
  zStacks.foldl (fun acc zs => acc + zs.roots.length) 0

/-- Exact pointer validity and sufficient-capacity predicate for unconditional totality of
`brep_vkcad3d_build_autonomous` on `(solA, solB)`. -/
def VkCad3dAutoCapsOk (L : VkCad3dAutoLayout) (solA solB : VkabSolidDescModel) : Prop :=
  L.actxPtr ≠ 0#64 ∧ L.pctxPtr ≠ 0#64 ∧ L.pctxPtr + 8#64 ≠ 0#64 ∧ L.pctxPtr + 64#64 ≠ 0#64 ∧
  L.lPtr ≠ 0#64 ∧ L.asPtr ≠ 0#64 ∧ L.riPtr ≠ 0#64 ∧ L.roPtr ≠ 0#64 ∧
  L.smPtr ≠ 0#64 ∧ L.evPtr ≠ 0#64 ∧ L.evArrPtr ≠ 0#64 ∧ L.projPtr ≠ 0#64 ∧
  L.fBufPtr ≠ 0#64 ∧ L.yPoolPtr ≠ 0#64 ∧ L.zsBufPtr ≠ 0#64 ∧ L.zPoolPtr ≠ 0#64 ∧
  L.xIntsPtr ≠ 0#64 ∧ L.saPtr ≠ 0#64 ∧ L.sbPtr ≠ 0#64 ∧ L.basePtr ≠ 0#64 ∧
  L.c3Ptr ≠ 0#64 ∧ L.scrPtr ≠ 0#64 ∧ L.ptPtr ≠ 0#64 ∧ L.sgnPtr ≠ 0#64 ∧
  L.sgnPtr + 8#64 ≠ 0#64 ∧ L.adPtr ≠ 0#64 ∧ L.shPtr ≠ 0#64 ∧ L.bfPtr ≠ 0#64 ∧
  L.twPtr ≠ 0#64 ∧
  L.evArrPtr.toNat + 32 * L.evCap < 2 ^ 64 ∧
  let rawEvs := vkCad3dCollectXEvents solA solB []
  let evs := vkCad3dSortDedupEvents rawEvs
  let rawX := vkCad3dExtractXInts evs
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  let rawYLen := (vkCad3dCollectFiberY solA 0).length + (vkCad3dCollectFiberY solB 0).length
  let rawZLen := (vkCad3dCollectCellZ solA 0 0).length + (vkCad3dCollectCellZ solB 0 0).length
  rawEvs.length ≤ L.evCap ∧ L.evCap ≤ vkCad3dMaxEvents ∧
  rawX.length ≤ L.xCap ∧ L.xCap ≤ 2 * vkCad3dMaxEvents ∧
  fibers.length ≤ L.fCap ∧ L.fCap ≤ vkCad3dMaxFibers ∧
  vkCad3dFibersYTotal fibers + rawYLen ≤ L.yCap ∧ L.yCap < 2 ^ 60 ∧
  base0.length ≤ L.bCap ∧ L.bCap ≤ vkCad3dMaxBase ∧
  base0.length ≤ L.zsCap ∧ L.zsCap < 2 ^ 58 ∧
  vkCad3dZStacksTotal zStacks + rawZLen ≤ L.zCap ∧ L.zCap < 2 ^ 59 ∧
  (∀ cx, vkCad3dBuildComplexAuto solA solB [] = some cx →
    cx.cells3.length ≤ L.cCap ∧ cx.adjs.length ≤ L.aCap ∧ cx.sheets.length ≤ L.shCap ∧
    cx.sheets.length ≤ L.bCapOut) ∧
  L.cCap ≤ vkCad3dMaxCells ∧
  solA.nodes.length ≤ L.sCap ∧ solB.nodes.length ≤ L.sCap ∧ L.sCap < 2 ^ 64 ∧
  L.aCap ≤ vkCad3dMaxAdjs ∧ L.shCap ≤ vkCad3dMaxSheets ∧
  L.bCapOut ≤ vkCad3dMaxSheets ∧ L.tCapOut ≤ vkCad3dMaxBranches ∧
  (∀ (b : Nat), b < base0.length →
    L.smPtr + BitVec.ofNat 64 (48 * b) ≠ 0#64 ∧
    L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64 ≠ 0#64) ∧
  (∀ (u : Nat), u ≤ L.yCap → L.yPoolPtr + BitVec.ofNat 64 (8 * u) ≠ 0#64) ∧
  (∀ (u : Nat), u ≤ L.zCap → L.zPoolPtr + BitVec.ofNat 64 (16 * u) ≠ 0#64)

/-- Zero-initialized `n` 16-byte `BrepVkcad3dZStackIn` header slots (`n_roots = 0`, matching
zeroed workspace buffers in C so `VkCad3dZStackRoAt` holds with `roots = []`). -/
def VkCad3dZStackZeroSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
      (fun m => ∃ rPtr : BitVec 64, (cell64 base rPtr ⋆ cell64 (base + 8#64) 0#64) m) ⋆
      VkCad3dZStackZeroSlots (base + 16#64) n

/-- Owned mutable workspace heap precondition for `brep_vkcad3d_build_autonomous`:
all workspace scratch/output buffers are empty slots (with `z_stacks_buf` zero-initialized),
with ZERO pre-populated fibers or z-root tables! -/
def VkCad3dAutoMutPre (L : VkCad3dAutoLayout) (op : Nat) (m : Mem 64) : Prop :=
  ∃ (yU0 zU0 nx0 : Nat) (fPtr0 : BitVec 64) (nF0 nbOut0 ncOut0 padP : Nat)
    (evCnt0 evP0 evP1 : Nat) (sm0 zs0 : BitVec 64) (nbL llL padL : Nat)
    (na0 ns0 asP0 asP1 : Nat) (nbO ntO nkO padR : Nat),
    (VkCad3dAutoCtxHdrAt L.actxPtr L.pctxPtr L.fBufPtr L.yPoolPtr L.zsBufPtr L.zPoolPtr L.xIntsPtr
       L.fCap L.yCap yU0 L.zsCap L.zCap zU0 L.xCap nx0 ⋆
     VkCad3dPipelineCtxHdrAt L.pctxPtr fPtr0 L.lPtr L.asPtr L.riPtr L.roPtr L.smPtr L.evPtr L.exPtr
       nF0 L.bCap nbOut0 ncOut0 op 0 vkCad3dCtxActive padP ⋆
     VkCad3dEventBufAt L.evPtr L.evArrPtr L.projPtr L.evCap evCnt0 evP0 evP1 ⋆
     VkCad3dRatEventSlots L.evArrPtr L.evCap ⋆ VkCad3dProjInfoSlot L.projPtr ⋆
     VkCad3dFiber2DSlots L.fBufPtr L.fCap ⋆ VkCad3dWord64Slots L.yPoolPtr L.yCap ⋆
     VkCad3dWord64Slots L.xIntsPtr L.xCap ⋆ VkCad3dBaseCell2DSlots L.basePtr L.bCap ⋆
     VkCad3dBaseSample2DSlots L.smPtr L.bCap ⋆
     VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr sm0 zs0 L.c3Ptr L.scrPtr L.ptPtr
       L.sgnPtr nbL L.cCap L.sCap llL padL ⋆
     VkCad3dZStackZeroSlots L.zsBufPtr L.zsCap ⋆ VkCad3dZRootSlots L.zPoolPtr L.zCap ⋆
     VkCad3dCell3Slots L.c3Ptr L.cCap ⋆ VkCad3dWord64Slots L.scrPtr L.sCap ⋆
     VkCad3dRatPt3Slot L.ptPtr ⋆ VkCad3dWord64Slots L.sgnPtr 2 ⋆
     VkCad3dAdjSheetOutHdrAt L.asPtr L.adPtr L.shPtr L.eaPtr L.esPtr
       L.aCap na0 L.shCap ns0 0 0 asP0 asP1 ⋆
     VkCad3dAdjSlots L.adPtr L.aCap ⋆ VkCad3dU32x8Slots L.shPtr L.shCap ⋆
     VkCad3dWord64Slots L.riPtr 4 ⋆
     cell64 (L.riPtr + 32#64) L.brPtr ⋆ cell64 (L.riPtr + 40#64) 0#64 ⋆
     cell64 (L.riPtr + 48#64) L.scPtr ⋆ cell64 (L.riPtr + 56#64) 0#64 ⋆
     cell64 (L.riPtr + 64#64) L.vtPtr ⋆ cell64 (L.riPtr + 72#64) 0#64 ⋆
     cell64 (L.riPtr + 80#64) L.inPtr ⋆ cell64 (L.riPtr + 88#64) 0#64 ⋆
     VkCad3dWord64Slots (L.riPtr + 96#64) 1 ⋆
     VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut nbO L.tCapOut ntO nkO padR ⋆
     VkCad3dU32x8Slots L.bfPtr L.bCapOut ⋆ VkCad3dU32x8Slots L.twPtr L.tCapOut) m

end

/-! ## 3. Private Memory-Bridge & List Helpers -/

private theorem auto_word1_of_cell {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkCad3dWord64Slots p 1 ⋆ R) m := by
  simp only [VkCad3dWord64Slots]
  have h1 : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m := sep_mono (fun _ h => ⟨v, h⟩) hm
  fperm h1

private theorem auto_word3_of_cells {p v0 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ R) m) :
    (VkCad3dWord64Slots p 3 ⋆ R) m := by
  have h3 : VkCad3dWord64Slots p 3 =
      ((fun mx => ∃ w, cell64 p w mx) ⋆ (fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (p + 16#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h3]
  have h0 : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m :=
    sep_mono (fun _ h => ⟨v0, h⟩) (fperm% hm : (cell64 p v0 ⋆ _) m)
  have h1 : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m :=
    sep_mono (fun _ h => ⟨v1, h⟩) (fperm% h0 : (cell64 (p + 8#64) v1 ⋆ _) m)
  have h2 : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m :=
    sep_mono (fun _ h => ⟨v2, h⟩) (fperm% h1 : (cell64 (p + 16#64) v2 ⋆ _) m)
  fperm h2

private theorem auto_array32_load_i {p : BitVec 64} {ws : List (BitVec 32)} {i : Nat}
    (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) p ws ⋆ R) m) :
    loadVal m i32 (p + BitVec.ofNat 64 (4 * i)) = some (ws[i]'hi) := by
  induction ws generalizing p i R m with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [array] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact loadVal_cell (by decide) (fperm% hm : (cell (t := i32) p w ⋆ _) m)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : p + 4#64 + BitVec.ofNat 64 (4 * j) = p + BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simpa [hA] using ih hj (fperm% hm : (array (t := i32) (p + 4#64) rest ⋆ _) m)

private theorem auto_list_elem_ro {α : Type} (stride : Nat)
    (At : BitVec 64 → α → Mem 64 → Prop) (Ro : BitVec 64 → α → Mem 64 → Prop)
    (Arr : BitVec 64 → List α → Mem 64 → Prop)
    (hCons : ∀ q a rest, Arr q (a :: rest) = (At q a ⋆ Arr (q + BitVec.ofNat 64 stride) rest))
    (hElem : ∀ q a R m, (At q a ⋆ R) m → Ro q a m)
    (p : BitVec 64) (xs : List α) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Arr p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length), Ro (p + BitVec.ofNat 64 (stride * i)) (xs[i]'hi) m := by
  induction xs generalizing p R m with
  | nil => intro _ hi; simp at hi
  | cons a rest ih =>
    rw [hCons] at hm
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact hElem p a _ m (fperm% hm)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * j) =
          p + BitVec.ofNat 64 (stride * (j + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      simpa [hA] using ih (p + BitVec.ofNat 64 stride) (fperm% hm) j hj

private theorem auto_ratEvArr_ro {p : BitVec 64} {evs : List VkCad3dRatEventModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dRatEventArrayAt p evs ⋆ R) m) :
    ∀ (k : Nat) (hk : k < evs.length),
      VkCad3dRatEventRoAt (p + BitVec.ofNat 64 (32 * k)) (evs[k]'hk) m :=
  auto_list_elem_ro 32 VkCad3dRatEventAt VkCad3dRatEventRoAt VkCad3dRatEventArrayAt
    (fun _ _ _ => rfl) (fun q e Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨h1, h2, h3, h4, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      exact ⟨h1, h2, h3, h4, loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA),
        loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA)⟩) p evs hm

private theorem auto_fibersYTotal_add (a : Nat) (fs : List VkCad3dFiber2DInModel) :
    fs.foldl (fun acc fi => acc + fi.yVals.length) a = a + vkCad3dFibersYTotal fs := by
  induction fs generalizing a with
  | nil => simp [vkCad3dFibersYTotal]
  | cons fi rest ih =>
    unfold vkCad3dFibersYTotal
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + fi.yVals.length), ih fi.yVals.length]; omega

private theorem auto_fibersPack_ro {fPtr yPtr : BitVec 64} {fs : List VkCad3dFiber2DInModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hYLt : ∀ fi ∈ fs, fi.yVals.length < 2 ^ 60)
    (hYNN : ∀ (u : Nat), u ≤ vkCad3dFibersYTotal fs → yPtr + BitVec.ofNat 64 (8 * u) ≠ 0#64)
    (hm : (VkCad3dAutoFibersPackAt fPtr yPtr fs ⋆ R) m) :
    ∀ (f : Nat) (hf : f < fs.length),
      VkCad3dFiber2DRoAt (fPtr + BitVec.ofNat 64 (32 * f)) (fs[f]'hf) m := by
  induction fs generalizing fPtr yPtr R m with
  | nil => intro _ hf; simp at hf
  | cons fi rest ih =>
    simp only [VkCad3dAutoFibersPackAt] at hm
    have hTot : vkCad3dFibersYTotal (fi :: rest) = fi.yVals.length + vkCad3dFibersYTotal rest := by
      unfold vkCad3dFibersYTotal; simp only [List.foldl_cons, Nat.zero_add]
      exact auto_fibersYTotal_add fi.yVals.length rest
    intro f hf
    cases f with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      obtain ⟨ma, mb, ua, da, ⟨hsx, hdx, _, hFC⟩, hRest⟩ := sep_iff.mp
        (fperm% hm : (VkCad3dFiber2DAt fPtr yPtr fi.sxQ fi.dimX fi.yVals.length ⋆ _) m)
      have hF := sep_iff.mpr ⟨ma, mb, ua, da, hFC, hRest⟩
      have hY0 : yPtr ≠ 0#64 := by have h := hYNN 0 (Nat.zero_le _); simpa using h
      refine ⟨yPtr, hsx, hdx, hYLt fi (List.mem_cons_self ..), fun _ => hY0,
        loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF),
        loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF), fun j hj => ?_⟩
      exact vkCad3d_i64Arr_load hj (fperm% hm : (VkCad3dI64ArrayAt yPtr fi.yVals ⋆ _) m)
    | succ g =>
      have hg : g < rest.length := by simp at hf; omega
      have hA : fPtr + 32#64 + BitVec.ofNat 64 (32 * g) =
          fPtr + BitVec.ofNat 64 (32 * (g + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have hNN' : ∀ (u : Nat), u ≤ vkCad3dFibersYTotal rest →
          yPtr + BitVec.ofNat 64 (8 * fi.yVals.length) + BitVec.ofNat 64 (8 * u) ≠ 0#64 := by
        intro u hu
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
        exact hYNN (fi.yVals.length + u) (by omega)
      simpa [hA] using ih (fun x hx => hYLt x (List.mem_cons_of_mem fi hx)) hNN' (fperm% hm :
        (VkCad3dAutoFibersPackAt (fPtr + 32#64)
          (yPtr + BitVec.ofNat 64 (8 * fi.yVals.length)) rest ⋆ _) m) g hg

private theorem auto_baseArr_ro {p : BitVec 64} {xs : List AtotalBaseCell2DModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dBaseCell2DArrayAt p xs ⋆ R) m) :
    ∀ (b : Nat) (hb : b < xs.length),
      VkCad3dBaseCell2DRoAt (p + BitVec.ofNat 64 (32 * b)) (xs[b]'hb) m :=
  auto_list_elem_ro 32 VkCad3dBaseCell2DAt VkCad3dBaseCell2DRoAt VkCad3dBaseCell2DArrayAt
    (fun _ _ _ => rfl) (fun q bc Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨h1, h2, h3, h4, h5, h6, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      have hA1 : (array (t := i32) q _ ⋆ _) m1 := fperm% hA
      have hL := fun i hi => auto_array32_load_i (i := i) hi hA1
      exact ⟨h1, h2, h3, h4, h5, h6, by simpa using hL 0 (by simp),
        by simpa using hL 1 (by simp), by simpa using hL 2 (by simp),
        by simpa using hL 3 (by simp), by simpa using hL 4 (by simp),
        by simpa using hL 5 (by simp), loadVal_cell64 (fperm% hA)⟩) p xs hm

private theorem auto_sampArr_ro {p : BitVec 64} {xs : List VkCad3dBaseSample2DModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dBaseSample2DArrayAt p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      VkCad3dBaseSample2DRoAt (p + BitVec.ofNat 64 (48 * i)) (xs[i]'hi) m :=
  auto_list_elem_ro 48 VkCad3dBaseSample2DAt VkCad3dBaseSample2DRoAt VkCad3dBaseSample2DArrayAt
    (fun _ _ _ => rfl) (fun q sm Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨h1, h2, h3, h4, h5, h6, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      exact ⟨h1, h2, h3, h4, h5, h6, loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA),
        loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA),
        loadVal_cell64 (fperm% hA)⟩) p xs hm

private theorem auto_cell3Arr_ro {p : BitVec 64} {xs : List AtotalCadCell3Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dCell3ArrayAt p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      VkCad3dCell3RoAt (p + BitVec.ofNat 64 (64 * i)) (xs[i]'hi) m :=
  auto_list_elem_ro 64 VkCad3dCell3At VkCad3dCell3RoAt VkCad3dCell3ArrayAt
    (fun _ _ _ => rfl) (fun q c Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨hRng, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      have hA1 : (array (t := i32) q _ ⋆ _) m1 := fperm% hA
      have hA2 : (array (t := i32) (q + 48#64) _ ⋆ _) m1 := fperm% hA
      have hOff : ∀ k, q + 48#64 + BitVec.ofNat 64 (4 * k) = q + BitVec.ofNat 64 (48 + 4 * k) :=
        fun k => by rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]
      have h1 := fun i hi => auto_array32_load_i (i := i) hi hA1
      have h2 := fun i hi => auto_array32_load_i (i := i) hi hA2
      exact ⟨hRng, by simpa using h1 0 (by simp), by simpa using h1 1 (by simp),
        by simpa using h1 2 (by simp), by simpa using h1 3 (by simp),
        by simpa using h1 4 (by simp), by simpa using h1 5 (by simp),
        by simpa using h1 6 (by simp), by simpa using h1 7 (by simp),
        loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA),
        by simpa [hOff 0] using h2 0 (by simp), by simpa [hOff 1] using h2 1 (by simp),
        by simpa [hOff 2] using h2 2 (by simp), by simpa [hOff 3] using h2 3 (by simp)⟩)
    p xs hm

private theorem auto_adjArr_ro {p : BitVec 64} {xs : List AtotalCadAdjModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dAdjArrayAt p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      VkCad3dAdjRoAt (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m :=
  auto_list_elem_ro 32 VkCad3dAdjAt VkCad3dAdjRoAt VkCad3dAdjArrayAt
    (fun _ _ _ => rfl) (fun q a Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨x1, x2, x3, x4, x5, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      have hA1 : (array (t := i32) q _ ⋆ _) m1 := fperm% hA
      have h1 := fun i hi => auto_array32_load_i (i := i) hi hA1
      exact ⟨x1, x2, x3, x4, x5, by simpa using h1 0 (by simp), by simpa using h1 1 (by simp),
        by simpa using h1 2 (by simp), by simpa using h1 3 (by simp),
        loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA)⟩) p xs hm

private theorem auto_sheetArr_ro {p : BitVec 64} {xs : List AtotalSheetModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dSheetArrayAt p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      VkCad3dSheetRoAt (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m :=
  auto_list_elem_ro 32 VkCad3dSheetAt VkCad3dSheetRoAt VkCad3dSheetArrayAt
    (fun _ _ _ => rfl) (fun q s Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨x1, x2, x3, x4, x5, x6, x7, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      have h1 := fun i hi => auto_array32_load_i (i := i) hi hA
      exact ⟨x1, x2, x3, x4, x5, x6, x7, by simpa using h1 0 (by simp),
        by simpa using h1 1 (by simp), by simpa using h1 2 (by simp),
        by simpa using h1 3 (by simp), by simpa using h1 4 (by simp),
        by simpa using h1 5 (by simp), by simpa using h1 6 (by simp),
        by simpa using h1 7 (by simp)⟩) p xs hm

private theorem auto_cell3Arr_append (p : BitVec 64) (a b : List AtotalCadCell3Model) :
    VkCad3dCell3ArrayAt p (a ++ b) =
      (VkCad3dCell3ArrayAt p a ⋆ VkCad3dCell3ArrayAt (p + BitVec.ofNat 64 (64 * a.length)) b) := by
  induction a generalizing p with
  | nil =>
    simp only [List.nil_append, VkCad3dCell3ArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, VkCad3dCell3ArrayAt, List.length_cons]
    rw [ih (p + 64#64)]
    have hA : p + 64#64 + BitVec.ofNat 64 (64 * rest.length) =
        p + BitVec.ofNat 64 (64 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hA]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem auto_liftHdr_loads {p a b base sm z c3 scr pt sgn : BitVec 64}
    {nb cCap sCap ll pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dLiftCtxHdrAt p a b base sm z c3 scr pt sgn nb cCap sCap ll pad ⋆ R) m) :
    loadVal m i64 p = some a ∧ loadVal m i64 (p + 8#64) = some b ∧
    loadVal m i64 (p + 16#64) = some base ∧ loadVal m i64 (p + 48#64) = some c3 ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 ll) := by
  obtain ⟨m1, m2, u1, d1, ⟨_, _, _, _, _, hC⟩, h2⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, u1, d1, hC, h2⟩
  exact ⟨loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF),
    loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF)⟩

private theorem auto_asHdr_loads {p ad sh ea es : BitVec 64}
    {aCap nA shCap nS nEa nEs p0 p1 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dAdjSheetOutHdrAt p ad sh ea es aCap nA shCap nS nEa nEs p0 p1 ⋆ R) m) :
    loadVal m i64 p = some ad ∧ loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nA) ∧
    loadVal m i64 (p + 24#64) = some sh ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 nS) := by
  obtain ⟨m1, m2, u1, d1, ⟨_, _, _, _, _, _, _, _, hC⟩, h2⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, u1, d1, hC, h2⟩
  exact ⟨loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF),
    loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF)⟩

/-- Packed prefix of solved `z`-stacks (`zsBufPtr[0..zs.length)` + `zPoolPtr[0..total)`). -/
private def AutoZStacksPackAt (zsPtr zpPtr : BitVec 64) :
    List VkCad3dZStackInModel → Mem 64 → Prop
  | [] => emp
  | zs :: rest =>
      VkCad3dZStackHdrAt zsPtr zpPtr zs.roots.length ⋆
      VkCad3dZRootArrayAt zpPtr zs.roots ⋆
      AutoZStacksPackAt (zsPtr + 16#64) (zpPtr + BitVec.ofNat 64 (16 * zs.roots.length)) rest

private theorem auto_zStacksTotal_add (a : Nat) (zs : List VkCad3dZStackInModel) :
    zs.foldl (fun acc z => acc + z.roots.length) a = a + vkCad3dZStacksTotal zs := by
  induction zs generalizing a with
  | nil => simp [vkCad3dZStacksTotal]
  | cons z rest ih =>
    unfold vkCad3dZStacksTotal
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + z.roots.length), ih z.roots.length]; omega

private theorem auto_zStacksTotal_append (a b : List VkCad3dZStackInModel) :
    vkCad3dZStacksTotal (a ++ b) = vkCad3dZStacksTotal a + vkCad3dZStacksTotal b := by
  unfold vkCad3dZStacksTotal; rw [List.foldl_append, auto_zStacksTotal_add]; rfl

private theorem auto_zStacksTotal_take_le (zs : List VkCad3dZStackInModel) (k : Nat) :
    vkCad3dZStacksTotal (zs.take k) ≤ vkCad3dZStacksTotal zs := by
  have h := congrArg vkCad3dZStacksTotal (List.take_append_drop k zs)
  rw [auto_zStacksTotal_append] at h; omega

private theorem auto_fibersYTotal_append (a b : List VkCad3dFiber2DInModel) :
    vkCad3dFibersYTotal (a ++ b) = vkCad3dFibersYTotal a + vkCad3dFibersYTotal b := by
  unfold vkCad3dFibersYTotal; rw [List.foldl_append, auto_fibersYTotal_add]; rfl

private theorem auto_fibersYTotal_take_le (fs : List VkCad3dFiber2DInModel) (k : Nat) :
    vkCad3dFibersYTotal (fs.take k) ≤ vkCad3dFibersYTotal fs := by
  have h := congrArg vkCad3dFibersYTotal (List.take_append_drop k fs)
  rw [auto_fibersYTotal_append] at h; omega

private theorem auto_zStacksPack_snoc (zsPtr zpPtr : BitVec 64)
    (pref : List VkCad3dZStackInModel) (z : VkCad3dZStackInModel) :
    AutoZStacksPackAt zsPtr zpPtr (pref ++ [z]) =
      (AutoZStacksPackAt zsPtr zpPtr pref ⋆
       VkCad3dZStackHdrAt (zsPtr + BitVec.ofNat 64 (16 * pref.length))
         (zpPtr + BitVec.ofNat 64 (16 * vkCad3dZStacksTotal pref)) z.roots.length ⋆
       VkCad3dZRootArrayAt (zpPtr + BitVec.ofNat 64 (16 * vkCad3dZStacksTotal pref)) z.roots) := by
  induction pref generalizing zsPtr zpPtr with
  | nil =>
    simp only [List.nil_append, AutoZStacksPackAt, List.length_nil, vkCad3dZStacksTotal,
      List.foldl_nil, Nat.mul_zero, BitVec.add_zero]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, AutoZStacksPackAt, List.length_cons]
    rw [ih (zsPtr + 16#64) (zpPtr + BitVec.ofNat 64 (16 * x.roots.length))]
    have hZ : zsPtr + 16#64 + BitVec.ofNat 64 (16 * rest.length) =
        zsPtr + BitVec.ofNat 64 (16 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hTot : vkCad3dZStacksTotal (x :: rest) = x.roots.length + vkCad3dZStacksTotal rest := by
      unfold vkCad3dZStacksTotal; simp only [List.foldl_cons, Nat.zero_add]
      exact auto_zStacksTotal_add x.roots.length rest
    have hP : zpPtr + BitVec.ofNat 64 (16 * x.roots.length) +
        BitVec.ofNat 64 (16 * vkCad3dZStacksTotal rest) =
        zpPtr + BitVec.ofNat 64 (16 * vkCad3dZStacksTotal (x :: rest)) := by
      rw [hTot, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hZ, hP]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem auto_zStacksPack_ro {zsPtr zpPtr : BitVec 64}
    {zs : List VkCad3dZStackInModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hZLt : ∀ z ∈ zs, z.roots.length < 2 ^ 59)
    (hNonNull : ∀ (u : Nat), u ≤ vkCad3dZStacksTotal zs →
      zpPtr + BitVec.ofNat 64 (16 * u) ≠ 0#64)
    (hm : (AutoZStacksPackAt zsPtr zpPtr zs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < zs.length),
      VkCad3dZStackRoAt (zsPtr + BitVec.ofNat 64 (16 * i)) (zs[i]'hi) m := by
  induction zs generalizing zsPtr zpPtr R m with
  | nil => intro _ hi; simp at hi
  | cons z rest ih =>
    simp only [AutoZStacksPackAt] at hm
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      obtain ⟨ma, mb, ua, da, ⟨_, hHC⟩, hRest⟩ := sep_iff.mp
        (fperm% hm : (VkCad3dZStackHdrAt zsPtr zpPtr z.roots.length ⋆ _) m)
      have hF := sep_iff.mpr ⟨ma, mb, ua, da, hHC, hRest⟩
      have hZp0 : zpPtr ≠ 0#64 := by
        have h := hNonNull 0 (Nat.zero_le _); simpa using h
      refine ⟨zpPtr, hZLt z (List.mem_cons_self ..), fun _ => hZp0,
        loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF), fun k hk => ?_⟩
      exact vkCad3d_zArr_load hk (fperm% hm : (VkCad3dZRootArrayAt zpPtr z.roots ⋆ _) m)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : zsPtr + 16#64 + BitVec.ofNat 64 (16 * j) =
          zsPtr + BitVec.ofNat 64 (16 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have hTot : vkCad3dZStacksTotal (z :: rest) = z.roots.length + vkCad3dZStacksTotal rest := by
        unfold vkCad3dZStacksTotal; simp only [List.foldl_cons, Nat.zero_add]
        exact auto_zStacksTotal_add z.roots.length rest
      have hNN : ∀ (u : Nat), u ≤ vkCad3dZStacksTotal rest →
          (zpPtr + BitVec.ofNat 64 (16 * z.roots.length)) + BitVec.ofNat 64 (16 * u) ≠ 0#64 := by
        intro u hu
        have hEq : zpPtr + BitVec.ofNat 64 (16 * z.roots.length) + BitVec.ofNat 64 (16 * u) =
            zpPtr + BitVec.ofNat 64 (16 * (z.roots.length + u)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        rw [hEq]; exact hNonNull (z.roots.length + u) (by omega)
      simpa [hA] using ih (fun x hx => hZLt x (List.mem_cons_of_mem z hx)) hNN (fperm% hm :
        (AutoZStacksPackAt (zsPtr + 16#64) (zpPtr + BitVec.ofNat 64 (16 * z.roots.length))
          rest ⋆ _) m) j hj

private theorem auto_zStackZeroSlots_split {p : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hn : 0 < n) (hm : (VkCad3dZStackZeroSlots p n ⋆ R) m) :
    (VkCad3dWord64Slots p 1 ⋆ VkCad3dWord64Slots (p + 8#64) 1 ⋆
     VkCad3dZStackZeroSlots (p + 16#64) (n - 1) ⋆ R) m := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [VkCad3dZStackZeroSlots, VkCad3dWord64Slots, Nat.add_sub_cancel] at hm ⊢
    obtain ⟨m1, m2, u1, d1, ⟨rPtr, hc⟩, hr⟩ := sep_iff.mp
      (fperm% hm : ((fun mx => ∃ rPtr, (cell64 p rPtr ⋆ cell64 (p + 8#64) 0#64) mx) ⋆ _) m)
    have h1 : (cell64 p rPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
        (VkCad3dZStackZeroSlots (p + 16#64) k ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, u1, d1, hc, hr⟩
    have h2 : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m :=
      sep_mono (fun _ h => ⟨rPtr, h⟩) (fperm% h1 : (cell64 p rPtr ⋆ _) m)
    have h3 : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m :=
      sep_mono (fun _ h => ⟨0#64, h⟩) (fperm% h2 : (cell64 (p + 8#64) 0#64 ⋆ _) m)
    fperm h3

private theorem auto_zStackZeroSlots_ro {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dZStackZeroSlots p n ⋆ R) m) :
    ∀ (i : Nat), i < n → VkCad3dZStackRoAt (p + BitVec.ofNat 64 (16 * i)) ⟨[]⟩ m := by
  induction n generalizing p R m with
  | zero => intro _ hi; omega
  | succ k ih =>
    simp only [VkCad3dZStackZeroSlots] at hm
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero]
      obtain ⟨m1, m2, u1, d1, ⟨rPtr, hc⟩, hr⟩ := sep_iff.mp
        (fperm% hm : ((fun mx => ∃ rPtr, (cell64 p rPtr ⋆ cell64 (p + 8#64) 0#64) mx) ⋆ _) m)
      have h1 := sep_iff.mpr ⟨m1, m2, u1, d1, hc, hr⟩
      exact ⟨rPtr, by decide, fun h => by simp at h,
        loadVal_cell64 (fperm% h1), loadVal_cell64 (fperm% h1), fun _ hk => by simp at hk⟩
    | succ j =>
      have hj : j < k := by omega
      have hA : p + 16#64 + BitVec.ofNat 64 (16 * j) = p + BitVec.ofNat 64 (16 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simpa [hA] using ih (fperm% hm : (VkCad3dZStackZeroSlots (p + 16#64) k ⋆ _) m) j hj

private theorem auto_planar_supp {sol : VkabSolidDescModel}
    (hPl : ∀ s ∈ sol.surfs, VkCad3dAxisPlane s) : vkCad3dAutoSolidSupported sol = true := by
  unfold vkCad3dAutoSolidSupported; rw [List.all_eq_true]
  intro s hs; unfold vkCad3dAutoSurfSupported
  simp [(hPl s hs).2.1, vkabSurfPlane, vkabSurfTorus, vkabSurfCone]

private theorem auto_planar_rawEvs_valid {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    let rawEvs := vkCad3dCollectXEvents solA solB []
    0 < rawEvs.length ∧ (∀ e ∈ rawEvs, vkCad3dRatEventValid e) := by
  obtain ⟨hSolA, hSolB, _, _, hPlA, hPlB, _, _, hxPos, _, _, _, _, _, _, _, _, _, _, _⟩ := hPair
  have hVal : ∀ e ∈ vkCad3dCollectXEvents solA solB [], vkCad3dRatEventValid e := by
    intro e he; unfold vkCad3dCollectXEvents at he; rw [List.append_nil] at he
    obtain ⟨sa, hsa, h1⟩ := List.mem_flatMap.mp he
    obtain ⟨sb, hsb, h2⟩ := List.mem_flatMap.mp h1
    have hAxA := hPlA sa hsa; have hAxB := hPlB sb hsb
    unfold vkCad3dProjectZPairEvents vkCad3dPairRadPlane vkCad3dProjectSurfEvents at h2
    simp only [hAxA.2.1, hAxB.2.1, show vkabSurfPlane ≠ vkabSurfSphere by decide,
      show vkabSurfPlane ≠ vkabSurfCylinder by decide,
      show vkabSurfPlane ≠ vkabSurfTorus by decide, false_or, false_and, ↓reduceIte] at h2
    simp only [List.mem_append, List.mem_singleton] at h2
    rcases h2 with rfl | rfl
    · have h1 := hAxA.2.2.2.1; have h2 := hAxA.2.2.2.2.1
      unfold vkCad3dZRootBound at h1 h2
      exact ⟨Nat.le_refl _, by dsimp only; unfold vkCad3dMaxDen; omega,
        by dsimp only; unfold vkCad3dMaxNum; omega, by dsimp only; unfold vkCad3dMaxNum; omega⟩
    · have h1 := hAxB.2.2.2.1; have h2 := hAxB.2.2.2.2.1
      unfold vkCad3dZRootBound at h1 h2
      exact ⟨Nat.le_refl _, by dsimp only; unfold vkCad3dMaxDen; omega,
        by dsimp only; unfold vkCad3dMaxNum; omega, by dsimp only; unfold vkCad3dMaxNum; omega⟩
  have hNe : 0 < (vkCad3dCollectXEvents solA solB []).length := by
    cases h : vkCad3dCollectXEvents solA solB [] with
    | nil =>
      have : (vkCad3dSortDedupI64 (vkCad3dExtractXInts (vkCad3dSortDedupEvents []))).length = 0 :=
        by decide
      rw [h] at hxPos; omega
    | cons _ _ => simp
  exact ⟨hNe, hVal⟩

private theorem auto_liftAllStacks_step_some {solA solB : VkabSolidDescModel}
    {base0 : List AtotalBaseCell2DModel} {samps : List VkCad3dBaseSample2DModel}
    {zStacks : List VkCad3dZStackInModel} {bsFull : List AtotalBaseCell2DModel}
    {csFull : List AtotalCadCell3Model}
    (hFull : vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (bsFull, csFull))
    {b : Nat} (hb : b < base0.length) {bsDone : List AtotalBaseCell2DModel}
    {csDone : List AtotalCadCell3Model}
    (hPrev : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks 0 0 b = some (bsDone, csDone)) :
    (vkCad3dLiftOneStack solA solB (samps.getD b default)
      (zStacks.getD b default) b csDone.length).isSome ∧
    csDone.length + (2 * (zStacks.getD b default).roots.length + 1) ≤ csFull.length := by
  have hSplit : ∀ (k r b0 c0 : Nat) (bs1 bs2 : List AtotalBaseCell2DModel)
      (cs1 cs2 : List AtotalCadCell3Model),
      vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b0 c0 (k + r) = some (bs2, cs2) →
      vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b0 c0 k = some (bs1, cs1) →
      ∃ bsTail csTail,
        vkCad3dLiftAllStacksAux solA solB base0 samps zStacks (b0 + k) (c0 + cs1.length) r =
          some (bsTail, csTail) ∧ cs2 = cs1 ++ csTail := by
    intro k; induction k with
    | zero =>
      intro r b0 c0 bs1 bs2 cs1 cs2 hTot hP
      simp only [vkCad3dLiftAllStacksAux, Option.some.injEq, Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      simp only [Nat.zero_add, Nat.add_zero, List.length_nil, List.nil_append] at hTot ⊢
      exact ⟨bs2, cs2, hTot, rfl⟩
    | succ k ih =>
      intro r b0 c0 bs1 bs2 cs1 cs2 hTot hP
      rw [Nat.succ_add] at hTot
      unfold vkCad3dLiftAllStacksAux at hTot hP; dsimp only at hTot hP
      cases h1 : vkCad3dLiftOneStack solA solB (samps.getD b0 default)
          (zStacks.getD b0 default) b0 c0 with
      | none => rw [h1] at hP; cases hP
      | some cs0 =>
        rw [h1] at hTot hP; dsimp only at hTot hP
        cases h2 : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks
            (b0 + 1) (c0 + cs0.length) k with
        | none => rw [h2] at hP; cases hP
        | some p1 =>
          rw [h2] at hP; simp only [Option.some.injEq, Prod.mk.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          cases h3 : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks
              (b0 + 1) (c0 + cs0.length) (k + r) with
          | none => rw [h3] at hTot; cases hTot
          | some p2 =>
            rw [h3] at hTot; simp only [Option.some.injEq, Prod.mk.injEq] at hTot
            obtain ⟨rfl, rfl⟩ := hTot
            obtain ⟨bsTail, csTail, hTail, hCsEq⟩ := ih r (b0 + 1) (c0 + cs0.length)
              p1.1 p2.1 p1.2 p2.2 h3 h2
            refine ⟨bsTail, csTail, ?_, by rw [hCsEq, List.append_assoc]⟩
            rw [List.length_append, show b0 + (k + 1) = b0 + 1 + k by omega,
              show c0 + (cs0.length + p1.2.length) = c0 + cs0.length + p1.2.length by omega]
            exact hTail
  have hSum : b + ((base0.length - b - 1) + 1) = base0.length := by omega
  have hF' : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks 0 0
      (b + ((base0.length - b - 1) + 1)) = some (bsFull, csFull) := by
    rw [hSum]; exact hFull
  obtain ⟨bsTail, csTail, hTail, hCsEq⟩ := hSplit b ((base0.length - b - 1) + 1) 0 0
    bsDone bsFull csDone csFull hF' hPrev
  rw [Nat.zero_add, Nat.zero_add] at hTail
  unfold vkCad3dLiftAllStacksAux at hTail; dsimp only at hTail
  cases h1 : vkCad3dLiftOneStack solA solB (samps.getD b default)
      (zStacks.getD b default) b csDone.length with
  | none => rw [h1] at hTail; cases hTail
  | some cs1 =>
    rw [h1] at hTail; dsimp only at hTail
    cases h2 : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks
        (b + 1) (csDone.length + cs1.length) (base0.length - b - 1) with
    | none => rw [h2] at hTail; cases hTail
    | some p2 =>
      rw [h2] at hTail; simp only [Option.some.injEq, Prod.mk.injEq] at hTail
      obtain ⟨_, rfl⟩ := hTail
      have hLen1 : cs1.length = 2 * (zStacks.getD b default).roots.length + 1 := by
        have hAux : ∀ (rem k : Nat) (cs : List AtotalCadCell3Model),
            vkCad3dLiftOneStackAux solA solB (samps.getD b default)
              (zStacks.getD b default).roots b csDone.length k rem = some cs →
            cs.length = rem := by
          intro rem; induction rem with
          | zero => intro _ _ h; simp [vkCad3dLiftOneStackAux] at h; subst h; rfl
          | succ r ih =>
            intro k cs h; unfold vkCad3dLiftOneStackAux at h
            cases hc : vkCad3dLiftOneCell solA solB (samps.getD b default)
                (zStacks.getD b default).roots b csDone.length k with
            | none => rw [hc] at h; cases h
            | some c =>
              rw [hc] at h
              cases hr : vkCad3dLiftOneStackAux solA solB (samps.getD b default)
                  (zStacks.getD b default).roots b csDone.length (k + 1) r with
              | none => rw [hr] at h; cases h
              | some rest =>
                rw [hr] at h; simp only [Option.some.injEq] at h; subst h
                simp [ih (k + 1) rest hr]
        exact hAux _ 0 cs1 h1
      refine ⟨by simp, ?_⟩
      rw [hCsEq, List.length_append, List.length_append, hLen1]; omega

private theorem auto_liftAll_snoc (solA solB : VkabSolidDescModel)
    (base0 : List AtotalBaseCell2DModel) (samps : List VkCad3dBaseSample2DModel)
    (zStacks : List VkCad3dZStackInModel) :
    ∀ (k b0 c0 : Nat) (bs : List AtotalBaseCell2DModel) (cs cs1 : List AtotalCadCell3Model),
      vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b0 c0 k = some (bs, cs) →
      vkCad3dLiftOneStack solA solB (samps.getD (b0 + k) default)
        (zStacks.getD (b0 + k) default) (b0 + k) (c0 + cs.length) = some cs1 →
      vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b0 c0 (k + 1) =
        some (bs ++ [{ base0.getD (b0 + k) default with
                       stackFirst := c0 + cs.length, stackLen := cs1.length }], cs ++ cs1) := by
  intro k; induction k with
  | zero =>
    intro b0 c0 bs cs cs1 hPrev hOne
    simp only [vkCad3dLiftAllStacksAux, Option.some.injEq, Prod.mk.injEq] at hPrev
    obtain ⟨rfl, rfl⟩ := hPrev
    simp only [Nat.add_zero, List.length_nil, List.nil_append] at hOne ⊢
    simp only [vkCad3dLiftAllStacksAux, hOne, List.append_nil]
  | succ k ih =>
    intro b0 c0 bs cs cs1 hPrev hOne
    unfold vkCad3dLiftAllStacksAux at hPrev; dsimp only at hPrev
    conv => lhs; unfold vkCad3dLiftAllStacksAux
    dsimp only
    cases h0 : vkCad3dLiftOneStack solA solB (samps.getD b0 default)
        (zStacks.getD b0 default) b0 c0 with
    | none => rw [h0] at hPrev; cases hPrev
    | some cs0 =>
      rw [h0] at hPrev; dsimp only at hPrev ⊢
      cases hRest : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks
          (b0 + 1) (c0 + cs0.length) k with
      | none => rw [hRest] at hPrev; cases hPrev
      | some p =>
        rw [hRest] at hPrev; simp only [Option.some.injEq, Prod.mk.injEq] at hPrev
        obtain ⟨rfl, rfl⟩ := hPrev
        have hOne' : vkCad3dLiftOneStack solA solB (samps.getD (b0 + 1 + k) default)
            (zStacks.getD (b0 + 1 + k) default) (b0 + 1 + k)
            (c0 + cs0.length + p.2.length) = some cs1 := by
          rw [show b0 + 1 + k = b0 + (k + 1) by omega,
              show c0 + cs0.length + p.2.length = c0 + (cs0 ++ p.2).length by
                rw [List.length_append]; omega]
          exact hOne
        have hRec := ih (b0 + 1) (c0 + cs0.length) p.1 p.2 cs1 hRest hOne'
        rw [hRec]; dsimp only
        rw [show b0 + 1 + k = b0 + (k + 1) by omega,
            show c0 + cs0.length + p.2.length = c0 + (cs0 ++ p.2).length by
              rw [List.length_append]; omega]
        simp [List.append_assoc]

private theorem auto_base2d_len_eq (fs : List VkCad3dFiber2DInModel) :
    (vkCad3dBuildBase2D fs).1.length = (vkCad3dBuildBase2D fs).2.length := by
  have hAux : ∀ (l : List VkCad3dFiber2DInModel) (f nb : Nat),
      (vkCad3dBuildBase2DAux l f nb).1.length = (vkCad3dBuildBase2DAux l f nb).2.length := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons fi rest ih =>
      intro f nb; unfold vkCad3dBuildBase2DAux; dsimp only
      simp only [List.length_append, List.length_map, List.length_range, ih]
  exact hAux fs 0 0

private theorem auto_base2d_samp_q2_bounds {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    ∀ (b : Nat) (hb : b < samps.length),
      let sm := samps[b]'hb
      sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
      -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 := by
  have hFibV := (vkCad3d_autonomous_fibers_valid_and_complete hPair).1
  have hAll : ∀ (l : List VkCad3dFiber2DInModel) (f0 nb : Nat),
      (∀ (i : Nat) (hi : i < l.length),
        let fi := l[i]'hi
        (-(32768 : Int) ≤ fi.sxQ) ∧ fi.sxQ ≤ 32768 ∧
        ∀ (j : Nat) (hj : j < fi.yVals.length), vkCad3dInZRoot (fi.yVals[j]'hj)) →
      ∀ sm ∈ (vkCad3dBuildBase2DAux l f0 nb).2,
        sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
        -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 := by
    intro l; induction l with
    | nil => intro _ _ _ _ h; simp [vkCad3dBuildBase2DAux] at h
    | cons fi rest ih =>
      intro f0 nb hF sm hsm
      unfold vkCad3dBuildBase2DAux at hsm; dsimp only at hsm
      rcases List.mem_append.mp hsm with h1 | h2
      · have hFi := hF 0 (by simp)
        simp only [List.getElem_cons_zero] at hFi
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
        rw [List.mem_range] at hk
        refine ⟨rfl, hFi.1, hFi.2.1, ?_⟩
        unfold vkCad3dFiberSampleY; dsimp only
        by_cases hny0 : fi.yVals.length = 0
        · simp only [hny0, ↓reduceIte]; omega
        · simp only [hny0, ↓reduceIte]
          have hIn := fun (j : Nat) (hj : j < fi.yVals.length) => by
            have h := hFi.2.2 j hj; unfold vkCad3dInZRoot vkCad3dZRootBound at h; exact h
          have hGD : ∀ (j : Nat) (hj : j < fi.yVals.length),
              fi.yVals.getD j 0 = fi.yVals[j]'hj := fun j hj => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]; rw [hGD 0 (by omega)]; have := hIn 0 (by omega); omega
          · by_cases hkL : k + 1 = 2 * fi.yVals.length + 1
            · simp only [hk0, hkL, ↓reduceIte]; rw [hGD (fi.yVals.length - 1) (by omega)]
              have := hIn (fi.yVals.length - 1) (by omega); omega
            · by_cases hodd : k % 2 = 1
              · simp only [hk0, hkL, hodd, ↓reduceIte]; rw [hGD (k / 2) (by omega)]
                have := hIn (k / 2) (by omega); omega
              · simp only [hk0, hkL, hodd, ↓reduceIte]
                rw [hGD (k / 2 - 1) (by omega), hGD (k / 2) (by omega)]
                have := hIn (k / 2 - 1) (by omega); have := hIn (k / 2) (by omega); omega
      · exact ih (f0 + 1) (nb + (2 * fi.yVals.length + 1)) (fun i hi => by
          have := hF (i + 1) (by simp; omega); simpa using this) sm h2
  dsimp only
  intro b hb
  exact hAll _ 0 0 (fun i hi => by
    have hFi := hFibV.2.2.2.2 i hi
    exact ⟨hFi.1, hFi.2.1, fun j hj => (hFi.2.2.2.2.2 j hj).1⟩) _ (List.getElem_mem hb)

private theorem auto_planar_zstacks_valid {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb) := by
  obtain ⟨_, _, _, _, hPlA, hPlB, hNoSlA, hNoSlB, _, _, _, _, _, hMaxZ, _, _, _, _, _, _⟩ := hPair
  let zRoots := vkCad3dSortDedupZRoots
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  have hZStrict := vkCad3d_sort_dedup_zroots_strict
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  dsimp only
  intro b hb
  simp only [List.getElem_map]
  unfold vkCad3dSolveZStackAuto; split
  · exact ⟨Nat.zero_le _, fun _ hi => by simp at hi⟩
  · rw [vkCad3d_collect_cell_z_indep hPlA hNoSlA _ _ 0 0,
        vkCad3d_collect_cell_z_indep hPlB hNoSlB _ _ 0 0]
    refine ⟨hMaxZ, fun i hi => ?_⟩
    have hProps : vkCad3dInZRoot (zRoots[i]'hi).zVal ∧ (zRoots[i]'hi).surfId < 2 ^ 32 :=
      (List.mem_append.mp (hZStrict.2.1 (zRoots[i]'hi) (List.getElem_mem hi))).elim
        (vkCad3d_collect_cell_z_props hPlA hNoSlA 0 0 _)
        (vkCad3d_collect_cell_z_props hPlB hNoSlB 0 0 _)
    exact ⟨hProps.1, hProps.2, fun hp =>
      hZStrict.2.2.2 (i - 1) i (Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hi) hi
        (Nat.sub_lt hp Nat.zero_lt_one)⟩

private theorem auto_sort_dedup_events_len_le (xs : List VkCad3dRatEventModel) :
    (vkCad3dSortDedupEvents xs).length ≤ xs.length := by
  have hSwapL : ∀ (u : List VkCad3dRatEventModel) (i j : Nat),
      (vkCad3dSwapEv u i j).length = u.length := by
    intro u i j; unfold vkCad3dSwapEv; simp
  have hInsL : ∀ (l : List VkCad3dRatEventModel) (j : Nat),
      (vkCad3dInsertDownEv l j).length = l.length := by
    intro l j; induction j generalizing l with
    | zero => rfl
    | succ k ih =>
      unfold vkCad3dInsertDownEv; dsimp only; split
      · rw [ih, hSwapL]
      · rfl
  have hSortL : ∀ (l : List VkCad3dRatEventModel) (i rem : Nat),
      (vkCad3dSortEventsAux l i rem).length = l.length := by
    intro l i rem; induction rem generalizing l i with
    | zero => rfl
    | succ r ih => unfold vkCad3dSortEventsAux; rw [ih, hInsL]
  have hDedL : ∀ (acc rest : List VkCad3dRatEventModel),
      (vkCad3dDedupEventsAux acc rest).length ≤ acc.length + rest.length := by
    intro acc rest; induction rest generalizing acc with
    | nil => simp [vkCad3dDedupEventsAux]
    | cons a r ih =>
      unfold vkCad3dDedupEventsAux; cases acc.getLast? with
      | none => have := ih [a]; simp at this ⊢; omega
      | some last =>
        dsimp only; split
        · have := ih (acc.dropLast ++ [{ last with srcMask := last.srcMask ||| a.srcMask }])
          simp at this ⊢; omega
        · have := ih (acc ++ [a]); simp at this ⊢; omega
  have h1 := hDedL [] (vkCad3dSortEvents xs)
  simp only [List.length_nil, Nat.zero_add] at h1
  exact Nat.le_trans h1 (by
    unfold vkCad3dSortEvents; split
    · exact Nat.le_refl _
    · rw [hSortL]; exact Nat.le_refl _)

private theorem auto_sort_dedup_events_valid (xs : List VkCad3dRatEventModel)
    (hxs : ∀ x ∈ xs, vkCad3dRatEventValid x) :
    ∀ x ∈ vkCad3dSortDedupEvents xs, vkCad3dRatEventValid x := by
  have hSort : ∀ x ∈ vkCad3dSortEvents xs, vkCad3dRatEventValid x := by
    have hSwapL : ∀ (u : List VkCad3dRatEventModel) (i j : Nat),
        (vkCad3dSwapEv u i j).length = u.length := by
      intro u i j; unfold vkCad3dSwapEv; simp
    have hMemSet : ∀ {u : List VkCad3dRatEventModel} {idx : Nat} {v : VkCad3dRatEventModel},
        (∀ w ∈ u, vkCad3dRatEventValid w) → vkCad3dRatEventValid v →
        ∀ w ∈ u.set idx v, vkCad3dRatEventValid w := by
      intro u; induction u with
      | nil => intro _ _ _ _ _ hw; simp at hw
      | cons a t iht =>
        intro idx v hu hv w hw; cases idx with
        | zero =>
          simp only [List.set_cons_zero, List.mem_cons] at hw
          exact hw.elim (fun h => h ▸ hv) (fun h => hu w (List.mem_cons_of_mem a h))
        | succ j =>
          simp only [List.set_cons_succ, List.mem_cons] at hw
          exact hw.elim (fun h => h ▸ hu a (List.mem_cons_self ..))
            (fun h => iht (fun z hz => hu z (List.mem_cons_of_mem a hz)) hv w h)
    have hI : ∀ (l : List VkCad3dRatEventModel) (j : Nat), j < l.length →
        (∀ x ∈ l, vkCad3dRatEventValid x) →
        (vkCad3dInsertDownEv l j).length = l.length ∧
        ∀ x ∈ vkCad3dInsertDownEv l j, vkCad3dRatEventValid x := by
      intro l j; induction j generalizing l with
      | zero => intro _ hl; exact ⟨rfl, hl⟩
      | succ k ih =>
        intro hj hl; unfold vkCad3dInsertDownEv; dsimp only; split
        · have hGetV : ∀ idx, idx < l.length → vkCad3dRatEventValid (l.getD idx default) := by
            intro idx hidx; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
            exact hl _ (List.getElem_mem hidx)
          have hSwVal : ∀ y ∈ vkCad3dSwapEv l k (k + 1), vkCad3dRatEventValid y := by
            intro y hy; unfold vkCad3dSwapEv at hy; dsimp only at hy
            exact hMemSet (hMemSet hl (hGetV (k + 1) hj)) (hGetV k (by omega)) y hy
          have hRec := ih (vkCad3dSwapEv l k (k + 1)) (by rw [hSwapL]; omega) hSwVal
          exact ⟨by rw [hRec.1, hSwapL], hRec.2⟩
        · exact ⟨rfl, hl⟩
    have hLoop : ∀ (l : List VkCad3dRatEventModel) (i rem : Nat), i + rem ≤ l.length →
        (∀ x ∈ l, vkCad3dRatEventValid x) →
        ∀ x ∈ vkCad3dSortEventsAux l i rem, vkCad3dRatEventValid x := by
      intro l i rem; induction rem generalizing l i with
      | zero => intro _ hl x hx; exact hl x hx
      | succ r ih =>
        intro hle hl x hx; unfold vkCad3dSortEventsAux at hx
        have h1 := hI l i (by omega) hl
        exact ih _ (i + 1) (by rw [h1.1]; omega) h1.2 x hx
    unfold vkCad3dSortEvents; split
    · exact hxs
    · exact hLoop xs 1 (xs.length - 1) (by omega) hxs
  have hDed : ∀ (acc rest : List VkCad3dRatEventModel),
      (∀ x ∈ acc, vkCad3dRatEventValid x) → (∀ x ∈ rest, vkCad3dRatEventValid x) →
      ∀ x ∈ vkCad3dDedupEventsAux acc rest, vkCad3dRatEventValid x := by
    intro acc rest; induction rest generalizing acc with
    | nil => intro ha _ x hx; exact ha x hx
    | cons a r ih =>
      intro ha hr x hx; unfold vkCad3dDedupEventsAux at hx
      have hVa := hr a (List.mem_cons_self ..)
      have hVr : ∀ y ∈ r, vkCad3dRatEventValid y := fun y hy => hr y (List.mem_cons_of_mem a hy)
      cases hL : acc.getLast? with
      | none =>
        rw [hL] at hx
        exact ih [a] (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hVa)
          hVr x hx
      | some last =>
        rw [hL] at hx; dsimp only at hx
        have hLastM : last ∈ acc := by
          cases acc with
          | nil => simp at hL
          | cons h t =>
            rw [List.getLast?_eq_some_getLast (by simp)] at hL
            simp only [Option.some.injEq] at hL; subst hL
            exact List.getLast_mem (by simp)
        have hLastV := ha last hLastM
        split at hx
        · refine ih _ (fun y hy => ?_) hVr x hx
          rcases List.mem_append.mp hy with h1 | h2
          · exact ha y (List.dropLast_subset _ h1)
          · simp only [List.mem_singleton] at h2; subst h2; exact hLastV
        · refine ih _ (fun y hy => ?_) hVr x hx
          rcases List.mem_append.mp hy with h1 | h2
          · exact ha y h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hVa
  exact hDed [] _ (fun _ h => by simp at h) hSort

/-- Opaque Stage-4 untouched heap bundle (packed once before Stage 1, unpacked at Stage 3 exit). -/
private def AutoStage4Tail (L : VkCad3dAutoLayout) (na0 ns0 asP0 asP1 nbO ntO nkO padR : Nat) :
    Mem 64 → Prop :=
  VkCad3dAdjSheetOutHdrAt L.asPtr L.adPtr L.shPtr L.eaPtr L.esPtr
    L.aCap na0 L.shCap ns0 0 0 asP0 asP1 ⋆
  VkCad3dAdjSlots L.adPtr L.aCap ⋆
  VkCad3dU32x8Slots L.shPtr L.shCap ⋆
  VkCad3dWord64Slots L.riPtr 4 ⋆
  cell64 (L.riPtr + 32#64) L.brPtr ⋆ cell64 (L.riPtr + 40#64) 0#64 ⋆
  cell64 (L.riPtr + 48#64) L.scPtr ⋆ cell64 (L.riPtr + 56#64) 0#64 ⋆
  cell64 (L.riPtr + 64#64) L.vtPtr ⋆ cell64 (L.riPtr + 72#64) 0#64 ⋆
  cell64 (L.riPtr + 80#64) L.inPtr ⋆ cell64 (L.riPtr + 88#64) 0#64 ⋆
  VkCad3dWord64Slots (L.riPtr + 96#64) 1 ⋆
  VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut nbO L.tCapOut ntO nkO padR ⋆
  VkCad3dU32x8Slots L.bfPtr L.bCapOut ⋆
  VkCad3dU32x8Slots L.twPtr L.tCapOut

/-- Stage 3 loop invariant (only 13 `⋆`-atoms so every `fperm%` runs in milliseconds!). -/
private def AutoStage3Inv (L : VkCad3dAutoLayout) (solA solB : VkabSolidDescModel)
    (base0 : List AtotalBaseCell2DModel) (samps : List VkCad3dBaseSample2DModel)
    (zStacks : List VkCad3dZStackInModel)
    (padL zU0 ncOut0 op na0 ns0 asP0 asP1 nbO ntO nkO padR : Nat)
    (HasR : Mem 64 → Prop) (b zu cur : Nat) (mS : Mem 64) : Prop :=
  b ≤ base0.length ∧ zu = vkCad3dZStacksTotal (zStacks.take b) ∧ cur ≤ L.cCap ∧
  ∃ (bsDone : List AtotalBaseCell2DModel) (csDone : List AtotalCadCell3Model) (ll : Nat),
    bsDone.length = b ∧ csDone.length = cur ∧
    vkCad3dLiftAllStacksAux solA solB base0 samps zStacks 0 0 b = some (bsDone, csDone) ∧
    (VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr L.smPtr L.zsBufPtr L.c3Ptr L.scrPtr
       L.ptPtr L.sgnPtr base0.length L.cCap L.sCap ll padL ⋆
     VkCad3dBaseCell2DArrayAt L.basePtr (bsDone ++ base0.drop b) ⋆
     VkCad3dCell3ArrayAt L.c3Ptr csDone ⋆
     VkCad3dCell3Slots (L.c3Ptr + BitVec.ofNat 64 (64 * cur)) (L.cCap - cur) ⋆
     VkCad3dWord64Slots L.scrPtr L.sCap ⋆ VkCad3dRatPt3Slot L.ptPtr ⋆
     VkCad3dWord64Slots L.sgnPtr 2 ⋆ VkCad3dBaseSample2DArrayAt L.smPtr samps ⋆
     AutoZStacksPackAt L.zsBufPtr L.zPoolPtr (zStacks.take b) ⋆
     VkCad3dZStackZeroSlots (L.zsBufPtr + BitVec.ofNat 64 (16 * b)) (L.zsCap - b) ⋆
     VkCad3dZRootSlots (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) (L.zCap - zu) ⋆
     cell64 (L.actxPtr + 80#64) (BitVec.ofNat 64 zU0) ⋆
     cell64 (L.pctxPtr + 24#64) L.asPtr ⋆ cell64 (L.pctxPtr + 32#64) L.riPtr ⋆
     cell64 (L.pctxPtr + 40#64) L.roPtr ⋆ cell64 (L.pctxPtr + 48#64) L.smPtr ⋆
     cell64 (L.pctxPtr + 72#64) (BitVec.ofNat 64 ncOut0) ⋆
     cell64 (L.pctxPtr + 80#64) (BitVec.ofNat 64 op) ⋆
     AutoStage4Tail L na0 ns0 asP0 asP1 nbO ntO nkO padR ⋆
     HasR) mS

private theorem auto_basePartitionOk_of_wf {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel}
    (hWf : AtotalCadWf base cells adjs)
    (hBMax : base.length ≤ vkCad3dMaxBase) (hCMax : cells.length ≤ vkCad3dMaxCells) :
    VkCad3dBasePartitionOk base cells.length :=
  ⟨hWf.1, hBMax, hWf.2.2.1, hCMax,
    fun b hb =>
      let h := hWf.2.2.2.2.2.1 b hb
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
    hWf.2.2.2.2.2.2.1⟩

/-- Second half of Stage 3 loop step (`lift_one_stack` at base cell `b`), fully parametric in
`(base0, samps, zStacks)` so `whnf` never unfolds Stage 1–2 definitions. -/
private theorem auto_stage3_lift_one
    {L : VkCad3dAutoLayout} {solA solB : VkabSolidDescModel}
    {base0 : List AtotalBaseCell2DModel} {samps : List VkCad3dBaseSample2DModel}
    {zStacks : List VkCad3dZStackInModel} {cxMath : VkCad3dComplexModel}
    {padL zU0 ncOut0 op na0 ns0 asP0 asP1 nbO ntO nkO padR : Nat}
    {R : Mem 64 → Prop} {Q : Post [i64]}
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    (hLNe : L.lPtr ≠ 0#64) (hSaNe : L.saPtr ≠ 0#64) (hSbNe : L.sbPtr ≠ 0#64)
    (hBaseNe : L.basePtr ≠ 0#64) (hSmNe : L.smPtr ≠ 0#64) (hZsBufNe : L.zsBufPtr ≠ 0#64)
    (hC3Ne : L.c3Ptr ≠ 0#64) (hScrNe : L.scrPtr ≠ 0#64) (hPtNe : L.ptPtr ≠ 0#64)
    (hSgnNe : L.sgnPtr ≠ 0#64) (hSgn8Ne : L.sgnPtr + 8#64 ≠ 0#64)
    (hBaseMax : base0.length ≤ vkCad3dMaxBase) (hZsLe : base0.length ≤ L.zsCap)
    (hZCapOk : vkCad3dZStacksTotal zStacks ≤ L.zCap)
    (hCxC3Le : cxMath.cells3.length ≤ L.cCap) (hCCapM : L.cCap ≤ vkCad3dMaxCells)
    (hSaNLe : solA.nodes.length ≤ L.sCap) (hSbNLe : solB.nodes.length ≤ L.sCap)
    (hZpOffNe : ∀ u ≤ L.zCap, L.zPoolPtr + BitVec.ofNat 64 (16 * u) ≠ 0#64)
    (hLenBS : samps.length = base0.length) (hZLen : zStacks.length = base0.length)
    (hSampBounds : ∀ (b : Nat) (hb : b < samps.length),
      let sm := samps[b]'hb
      sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
      -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768)
    (hZValAll : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb))
    (hLiftFull : vkCad3dLiftAllStacks solA solB base0 samps zStacks =
      some (cxMath.base, cxMath.cells3))
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt L.saPtr solA m1 ∧ VkCad3dSolidDescRoAt L.sbPtr solB m1)
    {b zu cur ll : Nat} {bsDone : List AtotalBaseCell2DModel}
    {csDone : List AtotalCadCell3Model} {mS2 : Mem 64}
    (hbLt : b < base0.length)
    (hBsLen : bsDone.length = b) (hCsLen : csDone.length = cur) (hCurLe : cur ≤ L.cCap)
    (hLiftPrev : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks 0 0 b =
      some (bsDone, csDone))
    (hZuNext : zu = vkCad3dZStacksTotal (zStacks.take (b + 1)))
    (hPackNext :
      (VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr L.smPtr L.zsBufPtr L.c3Ptr L.scrPtr
         L.ptPtr L.sgnPtr base0.length L.cCap L.sCap ll padL ⋆
       VkCad3dBaseCell2DArrayAt L.basePtr (bsDone ++ base0.drop b) ⋆
       VkCad3dCell3ArrayAt L.c3Ptr csDone ⋆
       VkCad3dCell3Slots (L.c3Ptr + BitVec.ofNat 64 (64 * cur)) (L.cCap - cur) ⋆
       VkCad3dWord64Slots L.scrPtr L.sCap ⋆ VkCad3dRatPt3Slot L.ptPtr ⋆
       VkCad3dWord64Slots L.sgnPtr 2 ⋆ VkCad3dBaseSample2DArrayAt L.smPtr samps ⋆
       AutoZStacksPackAt L.zsBufPtr L.zPoolPtr (zStacks.take (b + 1)) ⋆
       VkCad3dZStackZeroSlots (L.zsBufPtr + BitVec.ofNat 64 (16 * (b + 1))) (L.zsCap - (b + 1)) ⋆
       VkCad3dZRootSlots (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) (L.zCap - zu) ⋆
       cell64 (L.actxPtr + 80#64) (BitVec.ofNat 64 zU0) ⋆
       cell64 (L.pctxPtr + 24#64) L.asPtr ⋆ cell64 (L.pctxPtr + 32#64) L.riPtr ⋆
       cell64 (L.pctxPtr + 40#64) L.roPtr ⋆ cell64 (L.pctxPtr + 48#64) L.smPtr ⋆
       cell64 (L.pctxPtr + 72#64) (BitVec.ofNat 64 ncOut0) ⋆
       cell64 (L.pctxPtr + 80#64) (BitVec.ofNat 64 op) ⋆
       AutoStage4Tail L na0 ns0 asP0 asP1 nbO ntO nkO padR ⋆
       (fun mx => ∃ Rest, (Rest ⋆ R) mx)) mS2) :
    vkCad3dLiftOneStackSpec (L.lPtr, BitVec.ofNat 64 b, BitVec.ofNat 64 cur, ()) mS2
      (fun (rcl, ()) mS3 =>
        if rcl = 1#64 then
          ∃ sl : Nat,
            sl < 2 ^ 64 ∧ cur + sl < 2 ^ 64 ∧
            loadVal mS3 i64 (L.lPtr + 96#64) = some (BitVec.ofNat 64 sl) ∧
            AutoStage3Inv L solA solB base0 samps zStacks
              padL zU0 ncOut0 op na0 ns0 asP0 asP1 nbO ntO nkO padR
              (fun mx => ∃ Rest, (Rest ⋆ R) mx) (b + 1) zu (cur + sl) mS3
        else Q (rcl, ()) mS3)
      (fun _ _ _ _ => False) := by
  have hbs : b < samps.length := by omega
  have hbz : b < zStacks.length := by omega
  have hSmB := hSampBounds b hbs
  have hZValB := hZValAll b hbz
  have hZuLeCap : zu ≤ L.zCap := by
    have := auto_zStacksTotal_take_le zStacks (b + 1); omega
  let HasR : Mem 64 → Prop := fun mx => ∃ Rest, (Rest ⋆ R) mx
  have hRoOfHasR : ∀ (mx : Mem 64) (P : Mem 64 → Prop), (HasR ⋆ P) mx →
      VkCad3dSolidDescRoAt L.saPtr solA mx ∧ VkCad3dSolidDescRoAt L.sbPtr solB mx := by
    intro mx P h
    obtain ⟨ma, mb, ua, da, ⟨Rest, hRR⟩, hb⟩ := sep_iff.mp h
    exact hRo mx _ (fperm% (sep_iff.mpr ⟨ma, mb, ua, da, hRR, rfl⟩ :
      ((Rest ⋆ R) ⋆ Eq mb) mx) : (_ ⋆ R) mx)
  let zStacksCur := zStacks.take (b + 1) ++ List.replicate (base0.length - (b + 1)) ⟨[]⟩
  have hZCurLen : zStacksCur.length = base0.length := by simp [zStacksCur]; omega
  have hZCurGetB : zStacksCur.getD b default = zStacks.getD b default := by
    have h1 : b < (zStacks.take (b + 1)).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h1, List.getElem?_take_of_lt (by omega)]
  have hBBv : (BitVec.ofNat 64 b).toNat = b := by
    unfold vkCad3dMaxBase at hBaseMax
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hCurBv : (BitVec.ofNat 64 cur).toNat = cur := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold vkCad3dMaxCells at hCCapM; omega)]
  have hCurLen : (bsDone ++ base0.drop b).length = base0.length := by simp [hBsLen]; omega
  have hStepSome := auto_liftAllStacks_step_some hLiftFull hbLt hLiftPrev
  let R_lift : Mem 64 → Prop :=
    VkCad3dCell3ArrayAt L.c3Ptr csDone ⋆ VkCad3dBaseSample2DArrayAt L.smPtr samps ⋆
    AutoZStacksPackAt L.zsBufPtr L.zPoolPtr (zStacks.take (b + 1)) ⋆
    VkCad3dZStackZeroSlots (L.zsBufPtr + BitVec.ofNat 64 (16 * (b + 1))) (L.zsCap - (b + 1)) ⋆
    VkCad3dZRootSlots (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) (L.zCap - zu) ⋆
    cell64 (L.actxPtr + 80#64) (BitVec.ofNat 64 zU0) ⋆
    cell64 (L.pctxPtr + 24#64) L.asPtr ⋆ cell64 (L.pctxPtr + 32#64) L.riPtr ⋆
    cell64 (L.pctxPtr + 40#64) L.roPtr ⋆ cell64 (L.pctxPtr + 48#64) L.smPtr ⋆
    cell64 (L.pctxPtr + 72#64) (BitVec.ofNat 64 ncOut0) ⋆
    cell64 (L.pctxPtr + 80#64) (BitVec.ofNat 64 op) ⋆
    AutoStage4Tail L na0 ns0 asP0 asP1 nbO ntO nkO padR ⋆ HasR
  have hPackL : (VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr L.smPtr L.zsBufPtr L.c3Ptr
       L.scrPtr L.ptPtr L.sgnPtr base0.length L.cCap L.sCap ll padL ⋆
     VkCad3dBaseCell2DArrayAt L.basePtr (bsDone ++ base0.drop b) ⋆
     VkCad3dCell3Slots (L.c3Ptr + BitVec.ofNat 64 (64 * cur)) (L.cCap - cur) ⋆
     VkCad3dWord64Slots L.scrPtr L.sCap ⋆ VkCad3dRatPt3Slot L.ptPtr ⋆
     VkCad3dWord64Slots L.sgnPtr 2 ⋆ R_lift) mS2 := by
    dsimp only [R_lift]; fperm hPackNext
  refine Or.inr ⟨hLNe, L.saPtr, L.sbPtr, L.basePtr, L.smPtr, L.zsBufPtr, L.c3Ptr,
    L.scrPtr, L.ptPtr, L.sgnPtr, solA, solB, bsDone ++ base0.drop b, samps, zStacksCur, L.cCap,
    L.sCap, ll, padL, R_lift, hSaNe, hSbNe, hBaseNe, hSmNe, hZsBufNe, hC3Ne, hScrNe, hPtNe, hSgnNe,
    hSgn8Ne, by rw [hCurLen, hLenBS], by rw [hCurLen, hZCurLen],
    by unfold vkCad3dMaxCells at hCCapM; omega, by rw [hCurBv]; exact hCurLe,
    by rw [hCurLen, hCurBv]; exact hPackL,
    fun m1' P h1' => by
      dsimp only [R_lift] at h1'
      have hRo1 := hRoOfHasR m1' _ (fperm% h1')
      refine ⟨hRo1.1, hRo1.2, auto_sampArr_ro (fperm% h1'), fun i hi => ?_⟩
      by_cases hib : i < (zStacks.take (b + 1)).length
      · have hEqI : zStacksCur[i]'hi = (zStacks.take (b + 1))[i]'hib :=
          List.getElem_append_left hib
        rw [hEqI]
        exact auto_zStacksPack_ro
          (fun z hz => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
            have hj' : j < zStacks.length := by simp at hj; omega
            have hEq := List.getElem_take (i := j) (xs := zStacks) (h := hj)
            rw [hEq]; have hV := (hZValAll j hj').1; unfold vkCad3dMaxZRoots at hV; omega)
          (fun u hu => hZpOffNe u (by rw [← hZuNext] at hu; omega))
          (fperm% h1') i hib
      · have hTlen : (zStacks.take (b + 1)).length = b + 1 := by simp; omega
        have hEqI : zStacksCur[i]'hi = ⟨[]⟩ := by
          rw [List.getElem_append_right (by omega)]; simp [List.getElem_replicate]
        rw [hEqI]
        have hZero := auto_zStackZeroSlots_ro (fperm% h1' :
          (VkCad3dZStackZeroSlots (L.zsBufPtr + BitVec.ofNat 64 (16 * (b + 1)))
            (L.zsCap - (b + 1)) ⋆ _) m1') (i - (b + 1)) (by rw [hZCurLen] at hi; omega)
        have hPtrI : L.zsBufPtr + BitVec.ofNat 64 (16 * (b + 1)) +
            BitVec.ofNat 64 (16 * (i - (b + 1))) = L.zsBufPtr + BitVec.ofNat 64 (16 * i) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        rwa [hPtrI] at hZero,
    fun rcl mS3 _ hIffL hOkL _ => ?_⟩
  have hPreOkL : 1 ≤ (bsDone ++ base0.drop b).length ∧
      (bsDone ++ base0.drop b).length ≤ vkCad3dMaxBase ∧
      (BitVec.ofNat 64 b).toNat < (bsDone ++ base0.drop b).length ∧
      L.cCap ≤ vkCad3dMaxCells ∧
      (samps.getD (BitVec.ofNat 64 b).toNat default).q = 2 ∧
      (-32768 : Int) ≤ (samps.getD (BitVec.ofNat 64 b).toNat default).sxQ ∧
      (samps.getD (BitVec.ofNat 64 b).toNat default).sxQ ≤ 32768 ∧
      (-32768 : Int) ≤ (samps.getD (BitVec.ofNat 64 b).toNat default).syQ ∧
      (samps.getD (BitVec.ofNat 64 b).toNat default).syQ ≤ 32768 ∧
      VkCad3dZStackValid (zStacksCur.getD (BitVec.ofNat 64 b).toNat default) ∧
      (BitVec.ofNat 64 cur).toNat +
        (2 * (zStacksCur.getD (BitVec.ofNat 64 b).toNat default).roots.length + 1) ≤ L.cCap ∧
      ((zStacksCur.getD (BitVec.ofNat 64 b).toNat default).roots.length > 0 →
        VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
        solA.nodes.length ≤ L.sCap ∧ solB.nodes.length ≤ L.sCap) := by
    rw [hCurLen, hBBv, hCurBv, hZCurGetB]
    have hSmGD : samps.getD b default = samps[b]'hbs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbs]; rfl
    have hZsGD : zStacks.getD b default = zStacks[b]'hbz := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbz]; rfl
    rw [hSmGD]
    refine ⟨by omega, hBaseMax, hbLt, hCCapM,
      hSmB.1, hSmB.2.1, hSmB.2.2.1, hSmB.2.2.2.1, hSmB.2.2.2.2,
      by rw [hZsGD]; exact hZValB,
      by have h1 := hStepSome.2; rw [hCsLen] at h1; omega,
      fun _ => ⟨hSolA, hSolB, hSaNLe, hSbNLe⟩⟩
  have hOkLP : rcl = 1#64 := hIffL.mpr ⟨hPreOkL, by
    rw [hBBv, hCurBv, hZCurGetB, ← hCsLen]; exact hStepSome.1⟩
  simp only [hOkLP, ↓reduceIte]
  obtain ⟨cs, hLift1, hCsEq, hMemS3⟩ := hOkL hOkLP
  rw [hBBv, hZCurGetB] at hCsEq
  rw [hBBv, hCurBv, hZCurGetB] at hLift1 hMemS3
  have hSlLe : cur + cs.length ≤ L.cCap := by
    have h1 := hStepSome.2; rw [hCsLen, ← hCsEq] at h1; omega
  have hSl64 : cs.length < 2 ^ 64 := by unfold vkCad3dMaxCells at hCCapM; omega
  have hSum64 : cur + cs.length < 2 ^ 64 := by unfold vkCad3dMaxCells at hCCapM; omega
  have hBaseGet : (bsDone ++ base0.drop b).getD b default = base0.getD b default := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hBsLen, Nat.sub_self, List.getElem?_drop,
      Nat.add_zero]
  have hBaseSet : (bsDone ++ base0.drop b).set b
      { (bsDone ++ base0.drop b).getD b default with
        stackFirst := cur, stackLen := cs.length } =
      (bsDone ++ [{ base0.getD b default with
                    stackFirst := cur, stackLen := cs.length }]) ++ base0.drop (b + 1) := by
    rw [hBaseGet]
    have hDrop : base0.drop b = base0[b]'hbLt :: base0.drop (b + 1) :=
      List.drop_eq_getElem_cons hbLt
    have hSetMid : ∀ (pre suf : List AtotalBaseCell2DModel) (x y : AtotalBaseCell2DModel),
        (pre ++ x :: suf).set pre.length y = (pre ++ [y]) ++ suf := fun pre suf x y => by
      induction pre with | nil => rfl | cons a t ih => simp [ih]
    rw [hDrop]
    have hS := hSetMid bsDone (base0.drop (b + 1)) (base0[b]'hbLt)
      { base0.getD b default with stackFirst := cur, stackLen := cs.length }
    rwa [hBsLen] at hS
  have hLiftNext : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks 0 0 (b + 1) =
      some (bsDone ++ [{ base0.getD b default with
                         stackFirst := cur, stackLen := cs.length }], csDone ++ cs) := by
    have := auto_liftAll_snoc solA solB base0 samps zStacks b 0 0 bsDone csDone cs hLiftPrev
      (by simpa [hCsLen] using hLift1)
    simpa [hCsLen] using this
  dsimp only [R_lift] at hMemS3
  rw [← hCsEq, hBaseSet, hCurLen] at hMemS3
  have hLSl : loadVal mS3 i64 (L.lPtr + 96#64) = some (BitVec.ofNat 64 cs.length) :=
    (auto_liftHdr_loads (fperm% hMemS3)).2.2.2.2
  refine ⟨cs.length, hSl64, hSum64, hLSl, by omega, hZuNext, hSlLe,
    bsDone ++ [{ base0.getD b default with stackFirst := cur, stackLen := cs.length }],
    csDone ++ cs, cs.length, by simp [hBsLen], by simp [hCsLen], hLiftNext, ?_⟩
  rw [auto_cell3Arr_append, hCsLen]; fperm hMemS3

/-- Stage 3 loop step (`b < base0.length`), fully parametric in `(base0, samps, zStacks)` so
`whnf` never unfolds Stage 1–2 definitions. -/
private theorem auto_stage3_step
    {L : VkCad3dAutoLayout} {solA solB : VkabSolidDescModel}
    {base0 : List AtotalBaseCell2DModel} {samps : List VkCad3dBaseSample2DModel}
    {zStacks : List VkCad3dZStackInModel} {cxMath : VkCad3dComplexModel}
    {padL zU0 ncOut0 op na0 ns0 asP0 asP1 nbO ntO nkO padR : Nat}
    {R : Mem 64 → Prop} {Q : Post [i64]}
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    (hSaM : solA.surfs.length ≤ vkCad3dMaxSurfsProj)
    (hSbM : solB.surfs.length ≤ vkCad3dMaxSurfsProj)
    (hPlA : ∀ s ∈ solA.surfs, VkCad3dAxisPlane s)
    (hPlB : ∀ s ∈ solB.surfs, VkCad3dAxisPlane s)
    (hNoSlA : ∀ nd ∈ solA.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0)
    (hNoSlB : ∀ nd ∈ solB.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0)
    (hLNe : L.lPtr ≠ 0#64) (hSaNe : L.saPtr ≠ 0#64) (hSbNe : L.sbPtr ≠ 0#64)
    (hBaseNe : L.basePtr ≠ 0#64) (hSmNe : L.smPtr ≠ 0#64) (hZsBufNe : L.zsBufPtr ≠ 0#64)
    (hC3Ne : L.c3Ptr ≠ 0#64) (hScrNe : L.scrPtr ≠ 0#64) (hPtNe : L.ptPtr ≠ 0#64)
    (hSgnNe : L.sgnPtr ≠ 0#64) (hSgn8Ne : L.sgnPtr + 8#64 ≠ 0#64)
    (hBaseMax : base0.length ≤ vkCad3dMaxBase) (hZsLe : base0.length ≤ L.zsCap)
    (hZCapOk : vkCad3dZStacksTotal zStacks +
      ((vkCad3dCollectCellZ solA 0 0).length + (vkCad3dCollectCellZ solB 0 0).length) ≤ L.zCap)
    (hZCapLt : L.zCap < 2 ^ 59)
    (hCxC3Le : cxMath.cells3.length ≤ L.cCap) (hCCapM : L.cCap ≤ vkCad3dMaxCells)
    (hSaNLe : solA.nodes.length ≤ L.sCap) (hSbNLe : solB.nodes.length ≤ L.sCap)
    (hZsOffNe : ∀ b < base0.length,
      L.smPtr + BitVec.ofNat 64 (48 * b) ≠ 0#64 ∧
      L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64 ≠ 0#64)
    (hZpOffNe : ∀ u ≤ L.zCap, L.zPoolPtr + BitVec.ofNat 64 (16 * u) ≠ 0#64)
    (hLenBS : samps.length = base0.length)
    (hZMap : zStacks = samps.map (vkCad3dSolveZStackAuto solA solB))
    (hSampBounds : ∀ (b : Nat) (hb : b < samps.length),
      let sm := samps[b]'hb
      sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
      -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768)
    (hZValAll : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb))
    (hLiftFull : vkCad3dLiftAllStacks solA solB base0 samps zStacks =
      some (cxMath.base, cxMath.cells3))
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt L.saPtr solA m1 ∧ VkCad3dSolidDescRoAt L.sbPtr solB m1)
    {b zu cur : Nat} {mS : Mem 64}
    (hInv : AutoStage3Inv L solA solB base0 samps zStacks
      padL zU0 ncOut0 op na0 ns0 asP0 asP1 nbO ntO nkO padR
      (fun mx => ∃ Rest, (Rest ⋆ R) mx) b zu cur mS)
    (hbLt : b < base0.length) :
    zu ≤ L.zCap ∧
    loadVal mS i64 L.lPtr = some L.saPtr ∧
    loadVal mS i64 (L.lPtr + 8#64) = some L.sbPtr ∧
    loadVal mS i64 (L.pctxPtr + 48#64) = some L.smPtr ∧
    vkCad3dSolveZStackAutoSpec
      (L.saPtr, L.sbPtr, L.smPtr + BitVec.ofNat 64 (48 * b),
       L.zPoolPtr + BitVec.ofNat 64 (16 * zu), BitVec.ofNat 64 (L.zCap - zu),
       L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64, ()) mS
      (fun (rcz, ()) mS1 =>
        if rcz = 1#64 then
          ∃ (nr : Nat) (RS : Mem 64 → Prop),
            nr < 2 ^ 64 ∧ zu + nr ≤ L.zCap ∧
            (VkCad3dWord64Slots (L.zsBufPtr + BitVec.ofNat 64 (16 * b)) 1 ⋆ RS) mS1 ∧
            ∀ mS2,
              (cell64 (L.zsBufPtr + BitVec.ofNat 64 (16 * b))
                (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) ⋆ RS) mS2 →
              loadVal mS2 i64 (L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64) =
                some (BitVec.ofNat 64 nr) ∧
              vkCad3dLiftOneStackSpec (L.lPtr, BitVec.ofNat 64 b, BitVec.ofNat 64 cur, ()) mS2
                (fun (rcl, ()) mS3 =>
                  if rcl = 1#64 then
                    ∃ sl : Nat,
                      sl < 2 ^ 64 ∧ cur + sl < 2 ^ 64 ∧
                      loadVal mS3 i64 (L.lPtr + 96#64) = some (BitVec.ofNat 64 sl) ∧
                      AutoStage3Inv L solA solB base0 samps zStacks
                        padL zU0 ncOut0 op na0 ns0 asP0 asP1 nbO ntO nkO padR
                        (fun mx => ∃ Rest, (Rest ⋆ R) mx) (b + 1) (zu + nr) (cur + sl) mS3
                  else Q (rcl, ()) mS3)
                (fun _ _ _ _ => False)
        else Q (rcz, ()) mS1)
      (fun _ _ _ _ => False) := by
  have hZLen : zStacks.length = base0.length := by rw [hZMap, List.length_map, hLenBS]
  let HasR : Mem 64 → Prop := fun mx => ∃ Rest, (Rest ⋆ R) mx
  have hRoOfHasR : ∀ (mx : Mem 64) (P : Mem 64 → Prop), (HasR ⋆ P) mx →
      VkCad3dSolidDescRoAt L.saPtr solA mx ∧ VkCad3dSolidDescRoAt L.sbPtr solB mx := by
    intro mx P h
    obtain ⟨ma, mb, ua, da, ⟨Rest, hRR⟩, hb⟩ := sep_iff.mp h
    exact hRo mx _ (fperm% (sep_iff.mpr ⟨ma, mb, ua, da, hRR, rfl⟩ :
      ((Rest ⋆ R) ⋆ Eq mb) mx) : (_ ⋆ R) mx)
  obtain ⟨hbLe, hZuEq, hCurLe, bsDone, csDone, ll, hBsLen, hCsLen, hLiftPrev, hMemS⟩ := hInv
  have hZuLeTot : zu ≤ vkCad3dZStacksTotal zStacks := by
    rw [hZuEq]; exact auto_zStacksTotal_take_le zStacks b
  have hZuLeCap : zu ≤ L.zCap := by omega
  have hLMS := auto_liftHdr_loads (fperm% hMemS)
  have hbs : b < samps.length := by omega
  have hbz : b < zStacks.length := by omega
  have hSmB := hSampBounds b hbs
  have hZValB := hZValAll b hbz
  have hZsB : zStacks[b]'hbz = vkCad3dSolveZStackAuto solA solB (samps[b]'hbs) := by
    subst hZMap; simp
  have hSplitHdr := auto_zStackZeroSlots_split (by omega : 0 < L.zsCap - b)
    (fperm% hMemS : (VkCad3dZStackZeroSlots (L.zsBufPtr + BitVec.ofNat 64 (16 * b))
      (L.zsCap - b) ⋆ _) mS)
  have hRemCapBv : (BitVec.ofNat 64 (L.zCap - zu)).toNat = L.zCap - zu := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hSmOffNe : L.smPtr + BitVec.ofNat 64 (48 * b) ≠ 0#64 := (hZsOffNe b hbLt).1
  have hZsNrNe : L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64 ≠ 0#64 := (hZsOffNe b hbLt).2
  let R_slv : Mem 64 → Prop :=
    VkCad3dWord64Slots (L.zsBufPtr + BitVec.ofNat 64 (16 * b)) 1 ⋆
    VkCad3dZStackZeroSlots (L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 16#64) (L.zsCap - b - 1) ⋆
    VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr L.smPtr L.zsBufPtr L.c3Ptr L.scrPtr
      L.ptPtr L.sgnPtr base0.length L.cCap L.sCap ll padL ⋆
    VkCad3dBaseCell2DArrayAt L.basePtr (bsDone ++ base0.drop b) ⋆
    VkCad3dCell3ArrayAt L.c3Ptr csDone ⋆
    VkCad3dCell3Slots (L.c3Ptr + BitVec.ofNat 64 (64 * cur)) (L.cCap - cur) ⋆
    VkCad3dWord64Slots L.scrPtr L.sCap ⋆ VkCad3dRatPt3Slot L.ptPtr ⋆
    VkCad3dWord64Slots L.sgnPtr 2 ⋆ VkCad3dBaseSample2DArrayAt L.smPtr samps ⋆
    AutoZStacksPackAt L.zsBufPtr L.zPoolPtr (zStacks.take b) ⋆
    cell64 (L.actxPtr + 80#64) (BitVec.ofNat 64 zU0) ⋆
    cell64 (L.pctxPtr + 24#64) L.asPtr ⋆ cell64 (L.pctxPtr + 32#64) L.riPtr ⋆
    cell64 (L.pctxPtr + 40#64) L.roPtr ⋆ cell64 (L.pctxPtr + 48#64) L.smPtr ⋆
    cell64 (L.pctxPtr + 72#64) (BitVec.ofNat 64 ncOut0) ⋆
    cell64 (L.pctxPtr + 80#64) (BitVec.ofNat 64 op) ⋆
    AutoStage4Tail L na0 ns0 asP0 asP1 nbO ntO nkO padR ⋆ HasR
  have hSlvMem : (VkCad3dZRootSlots (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) (L.zCap - zu) ⋆
     VkCad3dWord64Slots (L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64) 1 ⋆ R_slv) mS := by
    dsimp only [R_slv]; fperm hSplitHdr
  refine ⟨hZuLeCap, hLMS.1, hLMS.2.1, loadVal_cell64 (fperm% hMemS),
    Or.inr ⟨hSaNe, hSbNe, hSmOffNe, hZsNrNe, solA, solB, samps[b]'hbs, R_slv,
      fun _ => hZpOffNe zu hZuLeCap, by rw [hRemCapBv]; omega,
      hSolA.1, hSaM, hSolB.1, hSbM, hSolA.2.2.1, hSolA.2.2.2.1, hSolB.2.2.1, hSolB.2.2.2.1,
      fun s hs => ⟨(hPlA s hs).1, (hPlA s hs).2.2.1⟩,
      fun s hs => ⟨(hPlB s hs).1, (hPlB s hs).2.2.1⟩,
      fun nd hnd hop' h1 => by exfalso; have := hNoSlA nd hnd hop'; omega,
      fun nd hnd hop' h1 => by exfalso; have := hNoSlB nd hnd hop'; omega,
      hSmB.1, hSmB.2.1, hSmB.2.2.1, hSmB.2.2.2.1, hSmB.2.2.2.2,
      by rw [hRemCapBv]; exact hSlvMem,
      fun m1' P h1' => by
        dsimp only [R_slv] at h1'
        have hRo1 := hRoOfHasR m1' _ (fperm% h1')
        exact ⟨hRo1.1, hRo1.2, auto_sampArr_ro (fperm% h1') b hbs⟩,
      fun rcz mS1 _ hIffZ _ hOkZ _ => ?_⟩⟩
  have hRawZLe : (if (samps[b]'hbs).dim2 < 2 then ([] : List VkCad3dZRootModel)
      else vkCad3dCollectCellZ solA (samps[b]'hbs).sxQ (samps[b]'hbs).syQ ++
        vkCad3dCollectCellZ solB (samps[b]'hbs).sxQ (samps[b]'hbs).syQ).length ≤
      (BitVec.ofNat 64 (L.zCap - zu)).toNat := by
    rw [hRemCapBv]; split
    · simp
    · rw [List.length_append, vkCad3d_collect_cell_z_indep hPlA hNoSlA _ _ 0 0,
        vkCad3d_collect_cell_z_indep hPlB hNoSlB _ _ 0 0]; omega
  have hOkZP : rcz = 1#64 := hIffZ.mpr
    ⟨Or.inr ⟨auto_planar_supp hPlA, auto_planar_supp hPlB⟩, hRawZLe, by rw [← hZsB]; exact hZValB.1⟩
  simp only [hOkZP, ↓reduceIte]
  have hMS1 := hOkZ hOkZP
  dsimp only [R_slv] at hMS1
  rw [hRemCapBv] at hMS1
  let zsB := vkCad3dSolveZStackAuto solA solB (samps[b]'hbs)
  have hNrLeMax : zsB.roots.length ≤ vkCad3dMaxZRoots := by
    dsimp only [zsB]; rw [← hZsB]; exact hZValB.1
  have hNr64 : zsB.roots.length < 2 ^ 64 := by unfold vkCad3dMaxZRoots at hNrLeMax; omega
  have hTakeSnoc : zStacks.take (b + 1) = zStacks.take b ++ [zsB] := by
    rw [List.take_succ_eq_append_getElem hbz, hZsB]
  have hZuNext : zu + zsB.roots.length = vkCad3dZStacksTotal (zStacks.take (b + 1)) := by
    rw [hTakeSnoc, auto_zStacksTotal_append, ← hZuEq]; simp [vkCad3dZStacksTotal]
  have hZuNextLe : zu + zsB.roots.length ≤ L.zCap := by
    have := auto_zStacksTotal_take_le zStacks (b + 1); omega
  refine ⟨zsB.roots.length, _, hNr64, hZuNextLe, fperm% hMS1, fun mS2 hmS2 => ?_⟩
  obtain ⟨maP, mbP, uaP, daP, hcaP, hcbP⟩ := sep_iff.mp (fperm% hmS2 :
    ((cell64 (L.zsBufPtr + BitVec.ofNat 64 (16 * b))
        (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) ⋆
      cell64 (L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64)
        (BitVec.ofNat 64 zsB.roots.length)) ⋆ _) mS2)
  have hHdrAt : (VkCad3dZStackHdrAt (L.zsBufPtr + BitVec.ofNat 64 (16 * b))
      (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) zsB.roots.length ⋆
      Eq mbP) mS2 := sep_iff.mpr ⟨maP, mbP, uaP, daP, ⟨hNr64, hcaP⟩, rfl⟩
  have hHdrAt' := sep_mono (fun _ h => h ▸ hcbP)
    (by fperm hHdrAt : (Eq mbP ⋆ VkCad3dZStackHdrAt (L.zsBufPtr + BitVec.ofNat 64 (16 * b))
      (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) zsB.roots.length) mS2)
  have hTakeLen : (zStacks.take b).length = b := by simp; omega
  have hPack0 := (fperm% hHdrAt' :
    ((AutoZStacksPackAt L.zsBufPtr L.zPoolPtr (zStacks.take b) ⋆
      VkCad3dZStackHdrAt (L.zsBufPtr + BitVec.ofNat 64 (16 * b))
        (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) zsB.roots.length ⋆
      VkCad3dZRootArrayAt (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) zsB.roots) ⋆ _) mS2)
  have hPackEq : (AutoZStacksPackAt L.zsBufPtr L.zPoolPtr (zStacks.take b) ⋆
      VkCad3dZStackHdrAt (L.zsBufPtr + BitVec.ofNat 64 (16 * b))
        (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) zsB.roots.length ⋆
      VkCad3dZRootArrayAt (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) zsB.roots) =
      AutoZStacksPackAt L.zsBufPtr L.zPoolPtr (zStacks.take (b + 1)) := by
    rw [hTakeSnoc, auto_zStacksPack_snoc, hTakeLen, ← hZuEq]
  rw [hPackEq] at hPack0
  have hZPtrShift : L.zPoolPtr + BitVec.ofNat 64 (16 * zu) +
      BitVec.ofNat 64 (16 * zsB.roots.length) =
      L.zPoolPtr + BitVec.ofNat 64 (16 * (zu + zsB.roots.length)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hZsPtrShift : L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 16#64 =
      L.zsBufPtr + BitVec.ofNat 64 (16 * (b + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hSubZ : L.zCap - zu - zsB.roots.length = L.zCap - (zu + zsB.roots.length) := by omega
  have hSubZs : L.zsCap - b - 1 = L.zsCap - (b + 1) := by omega
  rw [hZPtrShift, hZsPtrShift, hSubZ, hSubZs] at hPack0
  have hNrLoad : loadVal mS2 i64 (L.zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64) =
      some (BitVec.ofNat 64 zsB.roots.length) := loadVal_cell64 (fperm% hmS2)
  exact ⟨hNrLoad, auto_stage3_lift_one (Q := Q) hSolA hSolB hLNe hSaNe hSbNe hBaseNe hSmNe
    hZsBufNe hC3Ne hScrNe hPtNe hSgnNe hSgn8Ne hBaseMax hZsLe (by omega) hCxC3Le hCCapM hSaNLe
    hSbNLe hZpOffNe hLenBS hZLen hSampBounds hZValAll hLiftFull hRo hbLt hBsLen hCsLen hCurLe
    hLiftPrev hZuNext (fperm% hPack0)⟩

/-- Stage 3 exit + Stage 3b + Stage 4a + Stage 4b extracted for heartbeat budget. -/
private theorem auto_stage4_exit
    {L : VkCad3dAutoLayout} {solA solB : VkabSolidDescModel} {op : Nat}
    {cxMath : VkCad3dComplexModel} {resMath : AtotalPipelineResult}
    {padL zU0 ncOut0 na0 ns0 asP0 asP1 nbO ntO nkO padR : Nat}
    {R : Mem 64 → Prop}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) (hop : op ≤ 2)
    (hCaps : VkCad3dAutoCapsOk L solA solB)
    (hAutoCx : vkCad3dBuildComplexAuto solA solB [] = some cxMath)
    (hAutoRes : vkCad3dBuildAutonomous solA solB [] op = some resMath)
    (hCadWf : AtotalCadWf cxMath.base cxMath.cells3 cxMath.adjs)
    (wMath : VkCad3dFiberGeomWitness solA solB
      (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))
      ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.map
        (vkCad3dSolveZStackAuto solA solB)))
    (hSetEq : SetEq3 (atotalKeptSolidSet3 cxMath.base resMath.cells3
        (vkCad3dCellRegion wMath.xEv wMath.ySec wMath.zSec cxMath))
      (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)))
    (hFlux : ∀ fluxFn : Nat → CReal,
      atotalTotalCellsFlux resMath.cells3 fluxFn cxMath.sheets =
        atotalTotalBoundaryFlux fluxFn resMath.bndFaces)
    (hBuildCx : vkCad3dBuildComplex solA solB
      (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))
      ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.map
        (vkCad3dSolveZStackAuto solA solB)) [] [] = some cxMath)
    (hLiftFull : vkCad3dLiftAllStacks solA solB
      (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).1
      (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2
      ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.map
        (vkCad3dSolveZStackAuto solA solB)) = some (cxMath.base, cxMath.cells3) ∧
      vkCad3dBuildAdjsAndSheets cxMath.base cxMath.cells3 [] [] = (cxMath.adjs, cxMath.sheets))
    (hResEq : resMath.cells3 = atotalRegularizeBool3D cxMath.base cxMath.cells3 cxMath.adjs op ∧
      resMath.bndFaces = atotalExtractRegBoundary resMath.cells3 cxMath.sheets)
    {b zu cur : Nat} {mS : Mem 64}
    (hInv : AutoStage3Inv L solA solB
      (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).1
      (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2
      ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.map
        (vkCad3dSolveZStackAuto solA solB))
      padL zU0 ncOut0 op na0 ns0 asP0 asP1 nbO ntO nkO padR
      (fun mx => ∃ Rest, (Rest ⋆ R) mx) b zu cur mS)
    (hbEq : b = (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
      (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).1.length) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let base0 := (vkCad3dBuildBase2D fibers).1
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    let Q : Post [i64] := fun rets m' =>
      rets.1 = 1#64 ∧
      ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
        (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
        vkCad3dBuildComplexAuto solA solB [] = some cx ∧
        vkCad3dBuildAutonomous solA solB [] op = some res ∧
        AtotalCadWf cx.base cx.cells3 cx.adjs ∧
        SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
          (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
        (∀ fluxFn : Nat → CReal,
          atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
            atotalTotalBoundaryFlux fluxFn res.bndFaces) ∧
        ∃ (padOut : Nat) (MutRest : Mem 64 → Prop),
          (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut res.bndFaces.length L.tCapOut
             0 (vkCad3dCountKilledLow cx.base res.cells3) padOut ⋆
           VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces ⋆ MutRest ⋆ R) m'
    ∃ (c3Ptr baseP' : BitVec 64) (R5 : Mem 64 → Prop),
      zu < 2 ^ 64 ∧ cur < 2 ^ 64 ∧
      (VkCad3dWord64Slots (L.actxPtr + 80#64) 1 ⋆
       VkCad3dWord64Slots (L.pctxPtr + 72#64) 1 ⋆ R5) mS ∧
      ∀ m6,
        (cell64 (L.actxPtr + 80#64) (BitVec.ofNat 64 zu) ⋆
         cell64 (L.pctxPtr + 72#64) (BitVec.ofNat 64 cur) ⋆ R5) m6 →
        loadVal m6 i64 (L.lPtr + 16#64) = some baseP' ∧
        loadVal m6 i64 (L.lPtr + 48#64) = some c3Ptr ∧
        loadVal m6 i64 (L.pctxPtr + 24#64) = some L.asPtr ∧
        vkCad3dBuildAdjsAndSheetsSpec
          (baseP', BitVec.ofNat 64 base0.length, c3Ptr, BitVec.ofNat 64 cur, L.asPtr, ()) m6
          (fun (rc4, ()) m7 =>
            if rc4 = 1#64 then
              ∃ (adP shP : BitVec 64) (naV nsV : Nat) (R6 : Mem 64 → Prop),
                naV < 2 ^ 64 ∧ nsV < 2 ^ 64 ∧
                (VkCad3dWord64Slots L.riPtr 4 ⋆ VkCad3dWord64Slots (L.riPtr + 96#64) 1 ⋆ R6) m7 ∧
                (∀ mx P, (P ⋆ R6) mx →
                  loadVal mx i64 (L.pctxPtr + 24#64) = some L.asPtr ∧
                  loadVal mx i64 (L.pctxPtr + 32#64) = some L.riPtr ∧
                  loadVal mx i64 (L.pctxPtr + 80#64) = some (BitVec.ofNat 64 op) ∧
                  loadVal mx i64 L.asPtr = some adP ∧
                  loadVal mx i64 (L.asPtr + 16#64) = some (BitVec.ofNat 64 naV) ∧
                  loadVal mx i64 (L.asPtr + 24#64) = some shP ∧
                  loadVal mx i64 (L.asPtr + 40#64) = some (BitVec.ofNat 64 nsV)) ∧
                ∀ m8,
                  (cell64 L.riPtr adP ⋆
                   cell64 (L.riPtr + 8#64) (BitVec.ofNat 64 naV) ⋆
                   cell64 (L.riPtr + 16#64) shP ⋆
                   cell64 (L.riPtr + 24#64) (BitVec.ofNat 64 nsV) ⋆
                   cell64 (L.riPtr + 96#64) (BitVec.ofNat 64 op) ⋆ R6) m8 →
                  loadVal m8 i64 (L.lPtr + 16#64) = some baseP' ∧
                  loadVal m8 i64 (L.lPtr + 48#64) = some c3Ptr ∧
                  loadVal m8 i64 (L.pctxPtr + 32#64) = some L.riPtr ∧
                  loadVal m8 i64 (L.pctxPtr + 40#64) = some L.roPtr ∧
                  vkCad3dRegularizeAndExtractSpec
                    (baseP', BitVec.ofNat 64 base0.length, c3Ptr, BitVec.ofNat 64 cur,
                     L.riPtr, L.roPtr, ()) m8
                    (fun (rc5, ()) m9 =>
                      if rc5 = 1#64 then
                        loadVal m9 i64 (L.lPtr + 48#64) = some c3Ptr ∧
                        loadVal m9 i64 (L.pctxPtr + 32#64) = some L.riPtr ∧
                        loadVal m9 i64 (L.pctxPtr + 40#64) = some L.roPtr ∧
                        vkCad3dVerifyPinchAndStarsSpec
                          (c3Ptr, BitVec.ofNat 64 cur, L.riPtr, L.roPtr, ()) m9 Q
                          (fun _ _ _ _ => False)
                      else Q (rc5, ()) m9)
                    (fun _ _ _ _ => False)
            else Q (rc4, ()) m7)
          (fun _ _ _ _ => False) := by
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  have hZValAll := auto_planar_zstacks_valid hPair
  obtain ⟨hSolA, hSolB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hPair
  obtain ⟨_, _, _, _, _, hAsNe, hRiNe, hRoNe, _, _, _, _, _, _, _, _, _, _, _, hBaseNe,
    hC3Ne, _, _, _, _, hAdNe, hShNe, hBfNe, hTwNe, _, _, _, _, _, _, _, _, _, hBaseLe, hBCapM,
    _, _, hZCapOk, hZCapLt, hCxCaps, hCCapM, _, _, _, hACapM, hShCapM, hBOutM, hTOutM, _, _,
    _⟩ := hCaps
  have hBaseLe' : base0.length ≤ L.bCap := hBaseLe
  have hZCapOk' : vkCad3dZStacksTotal zStacks +
      ((vkCad3dCollectCellZ solA 0 0).length + (vkCad3dCollectCellZ solB 0 0).length) ≤ L.zCap :=
    hZCapOk
  have hCxCaps' := hCxCaps cxMath hAutoCx
  have hLenBS : samps.length = base0.length := (auto_base2d_len_eq fibers).symm
  have hZLen : zStacks.length = base0.length := by simp [zStacks, hLenBS]
  have hNbLt : base0.length < 2 ^ 64 := by
    have : base0.length ≤ vkCad3dMaxBase := Nat.le_trans hBaseLe' hBCapM
    unfold vkCad3dMaxBase at this; omega
  obtain ⟨_, hZuEq, hCurLe, bsDone, csDone, ll, hBsLen, hCsLen, hLiftAll, hMemS⟩ := hInv
  have hbEq' : b = base0.length := hbEq
  subst hbEq'
  have hLiftDone : vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (bsDone, csDone) :=
    hLiftAll
  rw [hLiftFull.1] at hLiftDone
  simp only [Option.some.injEq, Prod.mk.injEq] at hLiftDone
  obtain ⟨rfl, rfl⟩ := hLiftDone
  have hDropNil : cxMath.base ++ base0.drop base0.length = cxMath.base := by
    rw [List.drop_length, List.append_nil]
  have hMemS' : (VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr L.smPtr L.zsBufPtr L.c3Ptr
       L.scrPtr L.ptPtr L.sgnPtr base0.length L.cCap L.sCap ll padL ⋆
     VkCad3dBaseCell2DArrayAt L.basePtr cxMath.base ⋆
     VkCad3dCell3ArrayAt L.c3Ptr cxMath.cells3 ⋆
     VkCad3dCell3Slots (L.c3Ptr + BitVec.ofNat 64 (64 * cur)) (L.cCap - cur) ⋆
     VkCad3dWord64Slots L.scrPtr L.sCap ⋆ VkCad3dRatPt3Slot L.ptPtr ⋆
     VkCad3dWord64Slots L.sgnPtr 2 ⋆ VkCad3dBaseSample2DArrayAt L.smPtr samps ⋆
     AutoZStacksPackAt L.zsBufPtr L.zPoolPtr (zStacks.take base0.length) ⋆
     VkCad3dZStackZeroSlots (L.zsBufPtr + BitVec.ofNat 64 (16 * base0.length))
       (L.zsCap - base0.length) ⋆
     VkCad3dZRootSlots (L.zPoolPtr + BitVec.ofNat 64 (16 * zu)) (L.zCap - zu) ⋆
     cell64 (L.actxPtr + 80#64) (BitVec.ofNat 64 zU0) ⋆
     cell64 (L.pctxPtr + 24#64) L.asPtr ⋆ cell64 (L.pctxPtr + 32#64) L.riPtr ⋆
     cell64 (L.pctxPtr + 40#64) L.roPtr ⋆ cell64 (L.pctxPtr + 48#64) L.smPtr ⋆
     cell64 (L.pctxPtr + 72#64) (BitVec.ofNat 64 ncOut0) ⋆
     cell64 (L.pctxPtr + 80#64) (BitVec.ofNat 64 op) ⋆
     AutoStage4Tail L na0 ns0 asP0 asP1 nbO ntO nkO padR ⋆
     (fun mx => ∃ Rest, (Rest ⋆ R) mx)) mS := by
    rw [← hDropNil]; exact hMemS
  unfold AutoStage4Tail at hMemS'
  have hZuEq' : zu = vkCad3dZStacksTotal (zStacks.take base0.length) := hZuEq
  have hZu64 : zu < 2 ^ 64 := by
    have h1 := auto_zStacksTotal_take_le zStacks base0.length
    rw [hZuEq']; omega
  have hCur64 : cur < 2 ^ 64 := by unfold vkCad3dMaxCells at hCCapM; omega
  have hSlot1 := auto_word1_of_cell (fperm% hMemS' : (cell64 (L.actxPtr + 80#64) _ ⋆ _) mS)
  have hSlot2 := auto_word1_of_cell (fperm% hSlot1 : (cell64 (L.pctxPtr + 72#64) _ ⋆ _) mS)
  refine ⟨L.c3Ptr, L.basePtr, _, hZu64, hCur64, by fperm hSlot2, fun m6 hm6 => ?_⟩
  have hLM6 := auto_liftHdr_loads (fperm% hm6)
  refine ⟨hLM6.2.2.1, hLM6.2.2.2.1, loadVal_cell64 (fperm% hm6),
    Or.inr ⟨hBaseNe, hC3Ne, hAsNe, cxMath.base, cxMath.cells3, [], [], L.adPtr, L.shPtr,
      L.eaPtr, L.esPtr, L.aCap, na0, L.shCap, ns0, asP0, asP1, _,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNbLt, hBsLen],
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCur64, hCsLen],
      by unfold vkCad3dMaxAdjs at hACapM; omega, by unfold vkCad3dMaxSheets at hShCapM; omega,
      fun h => by simp at h, fun h => by simp at h, fun _ => hAdNe, fun _ => hShNe,
      fperm% hm6,
      fun m1' P h1' => ⟨auto_baseArr_ro (fperm% h1'), auto_cell3Arr_ro (fperm% h1'),
        fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩,
      fun rc4 m7 _ hIff4 hOk4 _ => ?_⟩⟩
  have hPartOk : VkCad3dBasePartitionOk cxMath.base cxMath.cells3.length :=
    auto_basePartitionOk_of_wf hCadWf
      (by rw [hBsLen]; exact Nat.le_trans hBaseLe' hBCapM)
      (Nat.le_trans hCxCaps'.1 hCCapM)
  have hOk4P : rc4 = 1#64 := hIff4.mpr ⟨hPartOk,
    ⟨by simp, fun _ ha => by simp at ha⟩, fun _ ha => by simp at ha,
    ⟨by simp, fun _ hs => by simp at hs⟩, hACapM, hShCapM,
    by rw [hLiftFull.2]; exact hCxCaps'.2.1, by rw [hLiftFull.2]; exact hCxCaps'.2.2.1⟩
  simp only [hOk4P, ↓reduceIte]
  have hM7 := hOk4 hOk4P
  rw [hLiftFull.2] at hM7
  have hALt : cxMath.adjs.length < 2 ^ 64 := by
    have := Nat.le_trans hCxCaps'.2.1 hACapM; unfold vkCad3dMaxAdjs at this; omega
  have hSLt : cxMath.sheets.length < 2 ^ 64 := by
    have := Nat.le_trans hCxCaps'.2.2.1 hShCapM; unfold vkCad3dMaxSheets at this; omega
  refine ⟨L.adPtr, L.shPtr, cxMath.adjs.length, cxMath.sheets.length, _, hALt, hSLt,
    fperm% hM7,
    fun mx P hP => by
      have hA := auto_asHdr_loads (fperm% hP)
      exact ⟨loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
        loadVal_cell64 (fperm% hP), hA.1, hA.2.1, hA.2.2.1, hA.2.2.2⟩,
    fun m8 hm8 => ?_⟩
  have hLM8 := auto_liftHdr_loads (fperm% hm8)
  have hRegInRo : ∀ (mx : Mem 64) (P : Mem 64 → Prop),
      (P ⋆ cell64 L.riPtr L.adPtr ⋆
        cell64 (L.riPtr + 8#64) (BitVec.ofNat 64 cxMath.adjs.length) ⋆
        cell64 (L.riPtr + 16#64) L.shPtr ⋆
        cell64 (L.riPtr + 24#64) (BitVec.ofNat 64 cxMath.sheets.length) ⋆
        cell64 (L.riPtr + 32#64) L.brPtr ⋆ cell64 (L.riPtr + 40#64) 0#64 ⋆
        cell64 (L.riPtr + 48#64) L.scPtr ⋆ cell64 (L.riPtr + 56#64) 0#64 ⋆
        cell64 (L.riPtr + 64#64) L.vtPtr ⋆ cell64 (L.riPtr + 72#64) 0#64 ⋆
        cell64 (L.riPtr + 80#64) L.inPtr ⋆ cell64 (L.riPtr + 88#64) 0#64 ⋆
        cell64 (L.riPtr + 96#64) (BitVec.ofNat 64 op) ⋆
        VkCad3dAdjArrayAt L.adPtr cxMath.adjs ⋆
        VkCad3dSheetArrayAt L.shPtr cxMath.sheets) mx →
      VkCad3dRegInRoAt L.riPtr cxMath.adjs cxMath.sheets [] [] [] [] op mx := by
    intro mx P hP
    exact ⟨L.adPtr, L.shPtr, L.brPtr, L.scPtr, L.vtPtr, L.inPtr,
      fun _ => hAdNe, fun _ => hShNe,
      fun h => by simp at h, fun h => by simp at h,
      fun h => by simp at h, fun h => by simp at h,
      by have := Nat.le_trans hCxCaps'.2.1 hACapM; unfold vkCad3dMaxAdjs at this; omega,
      by have := Nat.le_trans hCxCaps'.2.2.1 hShCapM; unfold vkCad3dMaxSheets at this; omega,
      by decide, by decide, by decide, by decide, by omega,
      loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
      loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
      loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
      loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
      loadVal_cell64 (fperm% hP), auto_adjArr_ro (fperm% hP), auto_sheetArr_ro (fperm% hP),
      fun _ hi => by simp at hi, fun _ hi => by simp at hi,
      fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
  refine ⟨hLM8.2.2.1, hLM8.2.2.2.1, loadVal_cell64 (fperm% hm8), loadVal_cell64 (fperm% hm8),
    Or.inr ⟨hBaseNe, hC3Ne, hRiNe, hRoNe, cxMath.base, cxMath.cells3, cxMath.adjs, cxMath.sheets,
      [], [], [], [], L.bfPtr, L.twPtr, op, L.bCapOut, nbO, L.tCapOut, ntO, nkO, padR, _,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNbLt, hBsLen],
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCur64, hCsLen],
      by unfold vkCad3dMaxSheets at hBOutM; omega, fun _ => hBfNe, fperm% hm8,
      fun m1' P h1' => ⟨auto_baseArr_ro (fperm% h1'), hRegInRo m1' _ (fperm% h1')⟩,
      fun rc5 m9 _ hIff5 hOk5 _ => ?_⟩⟩
  have hWfFull := vkCad3d_build_complex_wf hFibAll.1 hZLen hZValAll hSolA hSolB hBuildCx
    (Nat.le_trans hCxCaps'.1 hCCapM) (Nat.le_trans hCxCaps'.2.1 hACapM)
    (Nat.le_trans hCxCaps'.2.2.1 hShCapM)
    ⟨by simp, fun _ ha => by simp at ha⟩ ⟨by simp, fun _ hs => by simp at hs⟩
  have hRegLen : resMath.cells3.length = cxMath.cells3.length := by
    have hP : ∀ (cs : List AtotalCadCell3Model) (ads : List AtotalCadAdjModel),
        (atotalPropagateClosure cs ads).length = cs.length := by
      intro cs ads; induction ads generalizing cs with
      | nil => rfl
      | cons ad rest ih =>
        unfold atotalPropagateClosure at ih ⊢; simp only [List.foldl_cons]; rw [ih]
        unfold atotalPropAdjStep; split <;> simp
    rw [hResEq.1]; unfold atotalRegularizeBool3D atotalClassifyOpenCells
    rw [hP, List.length_map]
  have hBndLeSh : resMath.bndFaces.length ≤ cxMath.sheets.length := by
    have hAux : ∀ (shs : List AtotalSheetModel) (idx : Nat),
        (atotalExtractRegBoundaryAux resMath.cells3 shs idx).length ≤ shs.length := by
      intro shs; induction shs with
      | nil => intro _; exact Nat.le_refl _
      | cons sh rest ih =>
        intro idx; unfold atotalExtractRegBoundaryAux; dsimp only; split
        · simp only [List.length_cons]; have := ih (idx + 1); omega
        · simp only [List.length_cons]; have := ih idx; omega
    rw [hResEq.2]; exact hAux cxMath.sheets 0
  have hCellInBounds : ∀ (c : Nat) (hc : c < cxMath.cells3.length),
      (cxMath.cells3[c]'hc).baseId < cxMath.base.length ∧
      (cxMath.cells3[c]'hc).inA ≤ 1 ∧ (cxMath.cells3[c]'hc).inB ≤ 1 := by
    intro c hc
    have hFindB : ∀ (n : Nat), n ≤ cxMath.base.length →
        c < atotalStackPrefixSum cxMath.base n →
        ∃ (b : Nat) (hb : b < cxMath.base.length),
          (cxMath.base[b]'hb).stackFirst ≤ c ∧
          c < (cxMath.base[b]'hb).stackFirst + (cxMath.base[b]'hb).stackLen := by
      intro n; induction n with
      | zero => intro _ hlt; simp [atotalStackPrefixSum] at hlt
      | succ k ih =>
        intro hle hlt
        have hk : k < cxMath.base.length := by omega
        have hStep : atotalStackPrefixSum cxMath.base (k + 1) =
            atotalStackPrefixSum cxMath.base k + (cxMath.base[k]'hk).stackLen := by
          simp [atotalStackPrefixSum, List.getElem?_eq_getElem hk]
        by_cases hcK : c < atotalStackPrefixSum cxMath.base k
        · exact ih (by omega) hcK
        · have hSf := (hCadWf.2.2.2.2.2.1 k hk).2.2.2.1
          exact ⟨k, hk, by omega, by omega⟩
    obtain ⟨b, hb, hLo, hHi⟩ := hFindB cxMath.base.length (Nat.le_refl _)
      (by rw [hCadWf.2.2.2.2.2.2.1]; exact hc)
    let bc := cxMath.base[b]'hb
    have hStWf := (hCadWf.2.2.2.2.2.1 b hb).2.2.2.2.2.2.2
    have hLo' : bc.stackFirst ≤ c := hLo
    have hHi' : c < bc.stackFirst + bc.stackLen := hHi
    have hkLt : c - bc.stackFirst < bc.stackLen := by omega
    have hIdxEq : bc.stackFirst + (c - bc.stackFirst) = c := by omega
    have hCl := hStWf.2.2.2.2 (c - bc.stackFirst) hkLt (by rw [hIdxEq]; exact hc)
    have hGetEq : cxMath.cells3[bc.stackFirst + (c - bc.stackFirst)]'(by rw [hIdxEq]; exact hc) =
        cxMath.cells3[c]'hc := by congr 1
    rw [hGetEq] at hCl
    refine ⟨by rw [hCl.2.1]; exact hb, ?_⟩
    by_cases hEnd : c - bc.stackFirst = 0 ∨ (c - bc.stackFirst) + 1 = bc.stackLen
    · have hE := hCl.2.2.2.2.2.2.2.2.2.1 hEnd; omega
    · have hNe0 : c - bc.stackFirst ≠ 0 := fun h => hEnd (Or.inl h)
      have hNeL : (c - bc.stackFirst) + 1 ≠ bc.stackLen := fun h => hEnd (Or.inr h)
      by_cases hSec : (cxMath.cells3[c]'hc).isSection = 0
      · have hkPos : 0 < c - bc.stackFirst := by omega
        have hkMid : (c - bc.stackFirst) + 1 < bc.stackLen := by omega
        have hO := hCl.2.2.2.2.2.2.2.2.2.2.1 ⟨hkPos, hkMid, hSec⟩
        rcases hO.2.1 with hA | hA <;> rcases hO.2.2.1 with hB | hB <;>
          simp [hO.2.2.2.1, hO.2.2.2.2, hA, hB]
      · have hS1 : (cxMath.cells3[c]'hc).isSection = 1 := by
          have := hCl.2.2.2.1; omega
        have hS := hCl.2.2.2.2.2.2.2.2.2.2.2 hS1
        exact ⟨hS.2.2.2.1, hS.2.2.2.2⟩
  have hOk5P : rc5 = 1#64 := hIff5.mpr ⟨hop, hCadWf.1,
    by rw [hBsLen]; exact Nat.le_trans hBaseLe' hBCapM, hCadWf.2.2.1,
    Nat.le_trans hCxCaps'.1 hCCapM, Nat.le_trans hCxCaps'.2.1 hACapM,
    Nat.le_trans hCxCaps'.2.2.1 hShCapM, hBOutM,
    hCellInBounds,
    fun a ha => ⟨(hCadWf.2.2.2.2.2.2.2 a ha).1, (hCadWf.2.2.2.2.2.2.2 a ha).2.1⟩,
    hWfFull.2.1 op,
    by rw [← hResEq.1, ← hResEq.2]; exact Nat.le_trans hBndLeSh hCxCaps'.2.2.2⟩
  simp only [hOk5P, ↓reduceIte]
  have hM9 := hOk5 hOk5P
  rw [← hResEq.1, ← hResEq.2] at hM9
  have hLM9 := auto_liftHdr_loads (fperm% hM9)
  refine ⟨hLM9.2.2.2.1, loadVal_cell64 (fperm% hM9), loadVal_cell64 (fperm% hM9),
    Or.inr ⟨hC3Ne, hRiNe, hRoNe, resMath.cells3, cxMath.adjs, cxMath.sheets, [], [], [], [],
      L.bfPtr, L.twPtr, op, L.bCapOut, resMath.bndFaces.length, L.tCapOut, ntO,
      vkCad3dCountKilledLow cxMath.base resMath.cells3, padR, _,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCur64, hRegLen, hCsLen],
      by unfold vkCad3dMaxBranches at hTOutM; omega, fun _ => hTwNe, fperm% hM9,
      fun m1' P h1' => ⟨auto_cell3Arr_ro (fperm% h1'), hRegInRo m1' _ (fperm% h1')⟩,
      fun rc6 m10 _ hIff6 hOk6 _ => ?_⟩⟩
  have hOk6P : rc6 = 1#64 := hIff6.mpr ⟨by rw [hRegLen]; exact hCadWf.2.2.1,
    by rw [hRegLen]; exact Nat.le_trans hCxCaps'.1 hCCapM,
    ⟨by simp, by simp, by simp, fun _ hb => by simp at hb, rfl⟩,
    ⟨by rw [hRegLen]; exact hCadWf.2.2.1, by rw [hRegLen]; exact Nat.le_trans hCxCaps'.1 hCCapM,
     by simp, by simp, fun _ hb => by simp at hb, rfl⟩,
    ⟨by rw [hRegLen]; exact hCadWf.2.2.1, by rw [hRegLen]; exact Nat.le_trans hCxCaps'.1 hCCapM,
     Nat.le_trans hCxCaps'.2.2.1 hShCapM, by simp, by simp, by simp,
     fun _ hv => by simp at hv, rfl⟩,
    by unfold vkCad3dMaxBranches at hTOutM; unfold vkCad3dMaxSectors; omega,
    by simp [atotalDecomposeAllPinches]⟩
  have hM10 := hOk6 hOk6P
  simp only [atotalDecomposeAllPinches, List.flatMap_nil, List.length_nil] at hM10
  obtain ⟨ma, mb, ua, da, hOutBufs, hRest10⟩ := sep_iff.mp (fperm% hM10 :
    ((VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut resMath.bndFaces.length L.tCapOut
        0 (vkCad3dCountKilledLow cxMath.base resMath.cells3) padR ⋆
      VkCad3dBndFaceArrayAt L.bfPtr resMath.bndFaces) ⋆
     ((fun mx => ∃ Rest, (Rest ⋆ R) mx) ⋆ _)) m10)
  obtain ⟨mc, md, uc, dc, ⟨Rest, hRR⟩, _⟩ := sep_iff.mp hRest10
  exact ⟨hOk6P, cxMath, resMath, wMath, hAutoCx, hAutoRes, hCadWf, hSetEq, hFlux,
    padR, Eq md ⋆ Rest, by
      have h1' : ((VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut resMath.bndFaces.length
            L.tCapOut 0 (vkCad3dCountKilledLow cxMath.base resMath.cells3) padR ⋆
          VkCad3dBndFaceArrayAt L.bfPtr resMath.bndFaces) ⋆
        ((Rest ⋆ R) ⋆ Eq md)) m10 :=
        sep_iff.mpr ⟨ma, mb, ua, da, hOutBufs, sep_iff.mpr ⟨mc, md, uc, dc, hRR, rfl⟩⟩
      fperm h1'⟩

/-! ## 4. Top-Level Unconditional Total-Correctness `nativeSpec` (`build_autonomous`) -/

public section

/-- **FLAGSHIP ARCH-FREE UNCONDITIONAL TOTAL-CORRECTNESS & `SetEq3` `nativeSpec`
(`vkCad3dBuildAutonomousTotal_nativeSpec`)**:
Given ANY valid autonomous solid pair `(solA, solB)` (`VkCad3dAutoPlanarPairValid`), ANY Boolean
op `op ≤ 2`, and sufficient caller workspace buffer capacities `VkCad3dAutoCapsOk L solA solB`
(with ZERO caller-supplied fibers or z-root tables!), executing `brep_vkcad3d_build_autonomous`:
1. **UNCONDITIONALLY SUCCEEDS** (`rc = 1#64` — NEVER fails or returns capacity/cert error!),
2. Produces the exact autonomous complex `cx` & regularized result `res` (`vkCad3dBuildAutonomous`),
3. Writes `VkCad3dRegOutHdrAt` and exact `VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces` into memory
   while framing caller memory `R` untouched,
4. Certifies exact Requicha `SetEq3` with
   `RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)`, AND
5. Certifies exact 2-chain boundary flux conservation across all separating sheets! -/
theorem vkCad3dBuildAutonomousTotal_nativeSpec
    {L : VkCad3dAutoLayout} {solA solB : VkabSolidDescModel} {op : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) (hop : op ≤ 2)
    (hCaps : VkCad3dAutoCapsOk L solA solB)
    (hMut : (VkCad3dAutoMutPre L op ⋆ R) m)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt L.saPtr solA m1 ∧ VkCad3dSolidDescRoAt L.sbPtr solB m1) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_build_autonomous"
      vkCad3dBuildAutonomousNativeArgs (L.actxPtr, ()) m
      (fun rets m' =>
        rets.1 = 1#64 ∧
        ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
          (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
          vkCad3dBuildComplexAuto solA solB [] = some cx ∧
          vkCad3dBuildAutonomous solA solB [] op = some res ∧
          AtotalCadWf cx.base cx.cells3 cx.adjs ∧
          SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
            (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
          (∀ fluxFn : Nat → CReal,
            atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
              atotalTotalBoundaryFlux fluxFn res.bndFaces) ∧
          ∃ (padOut : Nat) (MutRest : Mem 64 → Prop),
            (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut res.bndFaces.length L.tCapOut
               0 (vkCad3dCountKilledLow cx.base res.cells3) padOut ⋆
             VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces ⋆ MutRest ⋆ R) m') X := by
  -- Pre-compute all mathematical totality facts from `vkCad3d_autonomous_pipeline_total_and_sound`
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_build_autonomous"
      vkCad3dBuildAutonomousSpec :=
    auto_env_has (e := ⟨"brep_vkcad3d_build_autonomous", [i64], [i64],
      vkCad3dBuildAutonomousSpec, false⟩) (by simp [vkCad3dSpecs]) rfl
  have hMem : brep_vkcad3d_build_autonomous ∈ brepVKernelCad3DMod.fns := by
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  refine ⟨brep_vkcad3d_build_autonomous.body, hMem, auto_fn_wp hMem ?_⟩
  change brepVKernelCad3DEnv "brep_vkcad3d_build_autonomous" [i64] [i64] (L.actxPtr, ()) m _ _
  apply hHas (L.actxPtr, ()) m _ _
  have hMath := vkCad3d_autonomous_pipeline_total_and_sound hPair hop
  obtain ⟨cxMath, resMath, wMath, hAutoCx, hAutoRes, hCadWf, hSetEq, hFlux⟩ := hMath
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  have hRawEv := auto_planar_rawEvs_valid hPair
  have hZValAll := auto_planar_zstacks_valid hPair
  have hSampBounds := auto_base2d_samp_q2_bounds hPair
  let rawEvs := vkCad3dCollectXEvents solA solB []
  let evs := vkCad3dSortDedupEvents rawEvs
  let rawX := vkCad3dExtractXInts evs
  let xInts := vkCad3dSortDedupI64 rawX
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  have hPair0 := hPair
  have hCaps0 := hCaps
  obtain ⟨hSolA, hSolB, hSaM, hSbM, hPlA, hPlB, hNoSlA, hNoSlB, hxPos, _, _, hMaxF, hMaxY, hMaxZ,
    _, _, _, _, _, _⟩ := hPair
  obtain ⟨hActxNe, hPctxNe, hPctx8Ne, hPctx64Ne, hLNe, hAsNe, hRiNe, hRoNe, hSmNe, hEvNe, hEvArrNe,
    hProjNe, hFBufNe, hYPoolNe, hZsBufNe, hZPoolNe, hXIntsNe, hSaNe, hSbNe, hBaseNe, hC3Ne, hScrNe,
    hPtNe, hSgnNe, hSgn8Ne, hAdNe, hShNe, hBfNe, hTwNe, hEvWrap, hEvLenLe, hEvCapM, hRawXLe,
    hXCapM, hFibLe, hFCapM, hYCapOk, hYCapLt, hBaseLe, hBCapM, hZsLe, hZsCapLt, hZCapOk, hZCapLt,
    hCxCaps, hCCapM, hSaNLe, hSbNLe, hSCapLt, hACapM, hShCapM, hBOutM, hTOutM, hZsOffNe,
    hYpOffNe, hZpOffNe⟩ := hCaps
  have hEvLenLe' : rawEvs.length ≤ L.evCap := hEvLenLe
  have hRawXLe' : rawX.length ≤ L.xCap := hRawXLe
  have hFibLe' : fibers.length ≤ L.fCap := hFibLe
  have hYCapOk' : vkCad3dFibersYTotal fibers +
      ((vkCad3dCollectFiberY solA 0).length + (vkCad3dCollectFiberY solB 0).length) ≤ L.yCap :=
    hYCapOk
  have hBaseLe' : base0.length ≤ L.bCap := hBaseLe
  have hZsLe' : base0.length ≤ L.zsCap := hZsLe
  have hZCapOk' : vkCad3dZStacksTotal zStacks +
      ((vkCad3dCollectCellZ solA 0 0).length + (vkCad3dCollectCellZ solB 0 0).length) ≤ L.zCap :=
    hZCapOk
  have hCxCaps' := hCxCaps cxMath hAutoCx
  have hFibNe : fibers.isEmpty = false := by
    have hFL : fibers.length = 2 * xInts.length + 1 := hFibAll.2.1
    cases hf : fibers with | nil => rw [hf] at hFL; simp at hFL | cons _ _ => rfl
  have hBuildCx : vkCad3dBuildComplex solA solB fibers zStacks [] [] = some cxMath := by
    unfold vkCad3dBuildComplexAuto at hAutoCx
    have hSA := auto_planar_supp hPlA; have hSB := auto_planar_supp hPlB
    dsimp only [evs, fibers, samps, zStacks] at hAutoCx hFibNe ⊢
    rw [hSA, hSB, hFibNe] at hAutoCx; simpa using hAutoCx
  have hLiftFull : vkCad3dLiftAllStacks solA solB base0 samps zStacks =
      some (cxMath.base, cxMath.cells3) ∧
      vkCad3dBuildAdjsAndSheets cxMath.base cxMath.cells3 [] [] =
        (cxMath.adjs, cxMath.sheets) := by
    unfold vkCad3dBuildComplex at hBuildCx; dsimp only [base0, samps] at hBuildCx ⊢
    cases hL : vkCad3dLiftAllStacks solA solB base0 samps zStacks with
    | none => rw [hL] at hBuildCx; cases hBuildCx
    | some p =>
      rw [hL] at hBuildCx; dsimp only at hBuildCx
      simp only [Option.some.injEq] at hBuildCx
      cases hBuildCx; exact ⟨rfl, rfl⟩
  have hResEq : resMath.cells3 = atotalRegularizeBool3D cxMath.base cxMath.cells3 cxMath.adjs op ∧
      resMath.bndFaces = atotalExtractRegBoundary resMath.cells3 cxMath.sheets := by
    unfold vkCad3dBuildAutonomous at hAutoRes; rw [hAutoCx] at hAutoRes
    unfold atotalRunPipeline at hAutoRes
    simp only [atotalSortAllBranchesAux, Option.some.injEq] at hAutoRes
    subst hAutoRes; exact ⟨rfl, rfl⟩
  -- Unpack mutable workspace heap and fold Stage-4 untouched buffers into `AutoStage4Tail`
  obtain ⟨mMut, mR, huM, hdjM, ⟨yU0, zU0, nx0, fPtr0, nF0, nbOut0, ncOut0, padP,
    evCnt0, evP0, evP1, sm0, zs0, nbL, llL, padL, na0, ns0, asP0, asP1, nbO, ntO, nkO, padR,
    hAll⟩, hmR⟩ := sep_iff.mp hMut
  have hM00 : (_ ⋆ R) m := sep_iff.mpr ⟨mMut, mR, huM, hdjM, hAll, hmR⟩
  have hM : (VkCad3dAutoCtxHdrAt L.actxPtr L.pctxPtr L.fBufPtr L.yPoolPtr L.zsBufPtr L.zPoolPtr
      L.xIntsPtr L.fCap L.yCap yU0 L.zsCap L.zCap zU0 L.xCap nx0 ⋆
    VkCad3dPipelineCtxHdrAt L.pctxPtr fPtr0 L.lPtr L.asPtr L.riPtr L.roPtr L.smPtr L.evPtr L.exPtr
      nF0 L.bCap nbOut0 ncOut0 op 0 vkCad3dCtxActive padP ⋆
    VkCad3dEventBufAt L.evPtr L.evArrPtr L.projPtr L.evCap evCnt0 evP0 evP1 ⋆
    VkCad3dRatEventSlots L.evArrPtr L.evCap ⋆ VkCad3dProjInfoSlot L.projPtr ⋆
    VkCad3dFiber2DSlots L.fBufPtr L.fCap ⋆
    VkCad3dWord64Slots L.yPoolPtr L.yCap ⋆
    VkCad3dWord64Slots L.xIntsPtr L.xCap ⋆
    VkCad3dBaseCell2DSlots L.basePtr L.bCap ⋆
    VkCad3dBaseSample2DSlots L.smPtr L.bCap ⋆
    VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr sm0 zs0 L.c3Ptr L.scrPtr L.ptPtr
      L.sgnPtr nbL L.cCap L.sCap llL padL ⋆
    VkCad3dZStackZeroSlots L.zsBufPtr L.zsCap ⋆
    VkCad3dZRootSlots L.zPoolPtr L.zCap ⋆
    VkCad3dCell3Slots L.c3Ptr L.cCap ⋆
    VkCad3dWord64Slots L.scrPtr L.sCap ⋆
    VkCad3dRatPt3Slot L.ptPtr ⋆
    VkCad3dWord64Slots L.sgnPtr 2 ⋆
    AutoStage4Tail L na0 ns0 asP0 asP1 nbO ntO nkO padR ⋆ R) m := by
    unfold AutoStage4Tail; fperm hM00
  have hLM0 := auto_liftHdr_loads (fperm% hM)
  -- Enter `vkCad3dBuildAutonomousSpec` non-null active branch
  refine Or.inr ⟨hActxNe, L.pctxPtr, L.fBufPtr, L.yPoolPtr, L.zsBufPtr, L.zPoolPtr, L.xIntsPtr,
    L.fCap, L.yCap, yU0, L.zsCap, L.zCap, zU0, L.xCap, nx0, _, fperm% hM,
    Or.inr ⟨hPctxNe, fPtr0, L.lPtr, L.asPtr, L.riPtr, L.roPtr, L.smPtr, L.evPtr, L.exPtr,
      nF0, L.bCap, nbOut0, ncOut0, op, 0, vkCad3dCtxActive, padP, _, hPctx8Ne, hPctx64Ne,
      fperm% hM, Or.inr ⟨rfl, hop, Or.inr ⟨hLNe, hAsNe, hRiNe, hRoNe, hSmNe, hEvNe, hFBufNe,
        hYPoolNe, hZsBufNe, hZPoolNe, hXIntsNe, L.saPtr, L.sbPtr, L.basePtr,
        hLM0.1, hLM0.2.1, hLM0.2.2.1, Or.inr ⟨hBaseNe, hSaNe, hSbNe, ?_⟩⟩⟩⟩⟩
  -- STAGE 1a: `brep_vkcad3d_collect_x_events` (GUARANTEED `rc0 = 1#64`!)
  refine Or.inr ⟨hSaNe, hSbNe, hEvNe, solA, solB, [], L.evArrPtr, L.projPtr, L.evCap, evCnt0,
    evP0, evP1, _, hEvArrNe, hProjNe, fun h => by simp at h, rfl,
    by unfold vkCad3dMaxEvents at hEvCapM; omega, hEvWrap, fperm% hM,
    fun m1 P h1 => ⟨(hRo m1 _ (fperm% h1)).1, (hRo m1 _ (fperm% h1)).2, fun _ hk => by simp at hk⟩,
    fun rc0 m0 _ hIff0 hOk0 _ => ?_⟩
  have hOk0P : rc0 = 1#64 := hIff0.mpr
    ⟨hSolA.1, hSaM, hSolB.1, hSbM, by simp, hEvCapM,
      fun s hs => (hPlA s hs).1, fun s hs => (hPlB s hs).1, fun _ he => by simp at he, hEvLenLe⟩
  simp only [hOk0P, ↓reduceIte]
  have hM0 := hOk0 hOk0P
  obtain ⟨mP0, mPR0, uP0, dP0, ⟨_, _, _, _, _, _, _, _, hPC0⟩, hPR0⟩ :=
    sep_iff.mp (fperm% hM0 : (VkCad3dPipelineCtxHdrAt L.pctxPtr fPtr0 L.lPtr L.asPtr L.riPtr
      L.roPtr L.smPtr L.evPtr L.exPtr nF0 L.bCap nbOut0 ncOut0 op 0 vkCad3dCtxActive padP ⋆ _) m0)
  have hPM0 := sep_iff.mpr ⟨mP0, mPR0, uP0, dP0, hPC0, hPR0⟩
  -- STAGE 1b: `brep_vkcad3d_sort_dedup_events` (GUARANTEED `rc1 = 1#64`!)
  refine ⟨loadVal_cell64 (fperm% hPM0),
    Or.inr ⟨hEvNe, L.evArrPtr, L.projPtr, rawEvs, L.evCap, evP0, evP1, _, hEvArrNe, hEvLenLe,
      by unfold vkCad3dMaxEvents at hEvCapM; omega, fperm% hM0,
      fun rc1 m1 _ hIff1 hOk1 _ => ?_⟩⟩
  have hOk1P : rc1 = 1#64 := hIff1.mpr ⟨hRawEv.1, hEvCapM, hRawEv.2⟩
  simp only [hOk1P, ↓reduceIte]
  have hM1 := hOk1 hOk1P
  have hLM1 := auto_liftHdr_loads (fperm% hM1)
  obtain ⟨mP1, mPR1, uP1, dP1, ⟨hnF1, hbC1, hnb1, hnc1, hop1, hnEx1, hfl1, hpad1, hPC1⟩, hPR1⟩ :=
    sep_iff.mp (fperm% hM1 : (VkCad3dPipelineCtxHdrAt L.pctxPtr fPtr0 L.lPtr L.asPtr L.riPtr
      L.roPtr L.smPtr L.evPtr L.exPtr nF0 L.bCap nbOut0 ncOut0 op 0 vkCad3dCtxActive padP ⋆ _) m1)
  have hPM1 := sep_iff.mpr ⟨mP1, mPR1, uP1, dP1, hPC1, hPR1⟩
  have hEvDedLe : evs.length ≤ rawEvs.length := auto_sort_dedup_events_len_le rawEvs
  have hEvPos : 0 < evs.length := by
    cases h : evs with
    | nil =>
      have : (vkCad3dSortDedupI64 (vkCad3dExtractXInts [])).length = 0 := by decide
      change 0 < (vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)).length at hxPos
      rw [h] at hxPos; omega
    | cons _ _ => simp
  have hEvLenLeM : evs.length ≤ vkCad3dMaxEvents :=
    Nat.le_trans hEvDedLe (Nat.le_trans hEvLenLe' hEvCapM)
  have hEvVal : ∀ e ∈ evs, vkCad3dRatEventValid e := auto_sort_dedup_events_valid rawEvs hRawEv.2
  have hRawXPos : 0 < rawX.length := by
    cases h : rawX with
    | nil =>
      have : (vkCad3dSortDedupI64 []).length = 0 := rfl
      change 0 < (vkCad3dSortDedupI64 rawX).length at hxPos
      rw [h] at hxPos; omega
    | cons _ _ => simp
  -- STAGE 2a: `brep_vkcad3d_build_autonomous_fibers` (GUARANTEED `rc2 = 1#64`!)
  have hEvBufLoads : ∀ (mx : Mem 64) (P : Mem 64 → Prop),
      (P ⋆ VkCad3dEventBufAt L.evPtr L.evArrPtr L.projPtr L.evCap evs.length evP0 evP1) mx →
      loadVal mx i64 L.evPtr = some L.evArrPtr ∧
      loadVal mx i64 (L.evPtr + 8#64) = some (BitVec.ofNat 64 L.evCap) ∧
      loadVal mx i64 (L.evPtr + 16#64) = some (BitVec.ofNat 64 evs.length) ∧
      loadVal mx i64 (L.evPtr + 24#64) = some L.projPtr := by
    intro mx P h
    obtain ⟨ma, mb, ua, da, hPa, ⟨_, _, _, _, hEC⟩⟩ := sep_iff.mp h
    have hF := sep_iff.mpr ⟨ma, mb, ua, da, hPa, hEC⟩
    exact ⟨loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF),
      loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF)⟩
  have hW1 := auto_word1_of_cell (fperm% hPM1 : (cell64 (L.pctxPtr + 8#64) _ ⋆ _) m1)
  refine ⟨hLM1.1, hLM1.2.1, loadVal_cell64 (fperm% hPM1),
    Or.inr ⟨hSaNe, hSbNe, hEvNe, hActxNe, hPctx8Ne, solA, solB, evs, L.evArrPtr, L.projPtr,
      L.pctxPtr, L.fBufPtr, L.yPoolPtr, L.zsBufPtr, L.zPoolPtr, L.xIntsPtr, L.evCap, L.fCap,
      L.yCap, yU0, L.zsCap, L.zCap, zU0, L.xCap, nx0, _, hFBufNe, hYPoolNe, hXIntsNe, hEvArrNe,
      hSolA.1, hSaM, hSolB.1, hSbM, hSolA.2.2.1, hSolA.2.2.2.1, hSolB.2.2.1, hSolB.2.2.2.1,
      fun s hs => (hPlA s hs).1, fun s hs => (hPlB s hs).1,
      fun nd hnd hop' h1 => by exfalso; have := hNoSlA nd hnd hop'; omega,
      fun nd hnd hop' h1 => by exfalso; have := hNoSlB nd hnd hop'; omega,
      hEvPos, hEvLenLeM, hEvVal, hFCapM, hXCapM, hYCapLt, by fperm hW1,
      fun m1' P h1' => by
        have hEB := hEvBufLoads m1' _ (fperm% h1')
        exact ⟨(hRo m1' _ (fperm% h1')).1, (hRo m1' _ (fperm% h1')).2,
          hEB.1, hEB.2.1, hEB.2.2.1, hEB.2.2.2, auto_ratEvArr_ro (fperm% h1')⟩,
      fun rc2 m2 _ hIff2 hOk2 _ => ?_⟩⟩
  have hOk2P : rc2 = 1#64 := hIff2.mpr ⟨⟨auto_planar_supp hPlA, auto_planar_supp hPlB⟩,
    hRawXPos, hRawXLe,
    by rw [hFibAll.2.1]; exact hMaxF, hFibLe, fun f hf hEvF => by
      have hTakeLe : vkCad3dFibersYTotal (fibers.take f) ≤ vkCad3dFibersYTotal fibers :=
        auto_fibersYTotal_take_le fibers f
      have hYCap' : vkCad3dFibersYTotal fibers +
          ((vkCad3dCollectFiberY solA 0).length + (vkCad3dCollectFiberY solB 0).length) ≤ L.yCap :=
        hYCapOk'
      have hAInd := vkCad3d_collect_fiber_y_indep hPlA hNoSlA (fibers[f]'hf).sxQ 0
      have hBInd := vkCad3d_collect_fiber_y_indep hPlB hNoSlB (fibers[f]'hf).sxQ 0
      have hYAt := hFibAll.2.2.2.1 f hf
      have hNe1 : f % 2 ≠ 1 := by omega
      simp only [hNe1, ↓reduceIte] at hYAt
      exact ⟨by
        change vkCad3dFibersYTotal (fibers.take f) +
          (vkCad3dCollectFiberY solA (fibers[f]'hf).sxQ).length +
          (vkCad3dCollectFiberY solB (fibers[f]'hf).sxQ).length ≤ L.yCap
        rw [hAInd, hBInd]; omega, by rw [hYAt]; exact hMaxY⟩⟩
  simp only [hOk2P, ↓reduceIte]
  have hM2 := hOk2 hOk2P
  have hNf64 : fibers.length < 2 ^ 64 := by
    have : fibers.length ≤ vkCad3dMaxFibers := by rw [hFibAll.2.1]; exact hMaxF
    unfold vkCad3dMaxFibers at this; omega
  have hFSlot : (VkCad3dWord64Slots L.pctxPtr 1 ⋆ _) m2 :=
    auto_word1_of_cell (fperm% hM2 : (cell64 L.pctxPtr fPtr0 ⋆ _) m2)
  have hACtxLoads : ∀ (mx : Mem 64) (P : Mem 64 → Prop),
      (P ⋆ VkCad3dAutoCtxHdrAt L.actxPtr L.pctxPtr L.fBufPtr L.yPoolPtr L.zsBufPtr L.zPoolPtr
        L.xIntsPtr L.fCap L.yCap (vkCad3dFibersYTotal fibers) L.zsCap L.zCap zU0 L.xCap
        xInts.length) mx →
      loadVal mx i64 (L.actxPtr + 8#64) = some L.fBufPtr ∧
      loadVal mx i64 (L.actxPtr + 48#64) = some L.zsBufPtr ∧
      loadVal mx i64 (L.actxPtr + 56#64) = some (BitVec.ofNat 64 L.zsCap) ∧
      loadVal mx i64 (L.actxPtr + 64#64) = some L.zPoolPtr ∧
      loadVal mx i64 (L.actxPtr + 72#64) = some (BitVec.ofNat 64 L.zCap) := by
    intro mx P h
    obtain ⟨ma, mb, ua, da, hPa, ⟨_, _, _, _, _, _, _, _, hAC⟩⟩ := sep_iff.mp h
    have hF := sep_iff.mpr ⟨ma, mb, ua, da, hPa, hAC⟩
    exact ⟨loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF),
      loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF)⟩
  -- STAGE 2b: `brep_vkcad3d_build_base_2d` (GUARANTEED `rc3 = 1#64`!)
  refine ⟨fibers.length, _, hNf64, hFSlot,
    fun mx P h => (hACtxLoads mx _ (fperm% h)).1, fun m3 hm3 => ?_⟩
  have hLM3 := auto_liftHdr_loads (fperm% hm3)
  have hBCapEq : (BitVec.ofNat 64 L.bCap).toNat = L.bCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold vkCad3dMaxBase at hBCapM; omega)]
  have hSt2bMem0 := auto_word1_of_cell (fperm% hm3 : (cell64 (L.pctxPtr + 64#64) _ ⋆ _) m3)
  obtain ⟨ma2b, mb2b, ua2b, da2b, hc2b, hr2b⟩ := sep_iff.mp (fperm% hSt2bMem0 :
    ((VkCad3dBaseCell2DSlots L.basePtr L.bCap ⋆ VkCad3dBaseSample2DSlots L.smPtr L.bCap ⋆
      VkCad3dWord64Slots (L.pctxPtr + 64#64) 1) ⋆ _) m3)
  rw [← hBCapEq] at hc2b
  have hSt2bMem := sep_iff.mpr ⟨ma2b, mb2b, ua2b, da2b, hc2b, hr2b⟩
  refine ⟨(hACtxLoads m3 _ (fperm% hm3)).1, loadVal_cell64 (fperm% hm3), hLM3.2.2.1,
    loadVal_cell64 (fperm% hm3), loadVal_cell64 (fperm% hm3),
    Or.inr ⟨hFBufNe, hBaseNe, hSmNe, hPctx64Ne, fibers, _,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNf64],
      by rw [hBCapEq]; unfold vkCad3dMaxBase at hBCapM; omega,
      hSt2bMem, fun m1' P h1' => auto_fibersPack_ro
        (fun fi hfi => by
          obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hfi
          have hYLe : (fibers[f]'hf).yVals.length ≤ vkCad3dMaxYPerFiber :=
            (hFibAll.1.2.2.2.2 f hf).2.2.2.2.1
          unfold vkCad3dMaxYPerFiber at hYLe; omega)
        (fun u hu => hYpOffNe u (by omega))
        (fperm% h1'),
      fun rc3 m4 _ hIff3 hOk3 _ => ?_⟩⟩
  have hOk3P : rc3 = 1#64 := hIff3.mpr ⟨hFibAll.1, by rw [hBCapEq]; exact hBCapM,
    by rw [hBCapEq]; exact hBaseLe'⟩
  simp only [hOk3P, ↓reduceIte]
  have hM4 := hOk3 hOk3P
  have hNbLt : base0.length < 2 ^ 64 := by
    have : base0.length ≤ vkCad3dMaxBase := Nat.le_trans hBaseLe' hBCapM
    unfold vkCad3dMaxBase at this; omega
  have hLenBS : samps.length = base0.length := (auto_base2d_len_eq fibers).symm
  have hZLen : zStacks.length = base0.length := by simp [zStacks, hLenBS]
  -- Prepare 3-slot update on `lift_ctx.{samples, n_base, z_stacks}`
  obtain ⟨mL4, mLR4, uL4, dL4, ⟨_, hcCL, hsCL, hllL, hpadLL, hLC4⟩, hLR4⟩ :=
    sep_iff.mp (fperm% hM4 : (VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr sm0 zs0
      L.c3Ptr L.scrPtr L.ptPtr L.sgnPtr nbL L.cCap L.sCap llL padL ⋆ _) m4)
  have hLM4 := sep_iff.mpr ⟨mL4, mLR4, uL4, dL4, hLC4, hLR4⟩
  obtain ⟨ma4, mb4, ua4, da4, hc4, hr4⟩ := sep_iff.mp (fperm% hLM4 :
    ((cell64 (L.lPtr + 24#64) sm0 ⋆ cell64 (L.lPtr + 32#64) (BitVec.ofNat 64 nbL) ⋆
      cell64 (L.lPtr + 40#64) zs0) ⋆ _) m4)
  rw [show L.lPtr + 32#64 = L.lPtr + 24#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      show L.lPtr + 40#64 = L.lPtr + 24#64 + 16#64 by rw [BitVec.add_assoc]; rfl] at hc4
  have hL3Slots := auto_word3_of_cells (sep_iff.mpr ⟨ma4, mb4, ua4, da4, hc4, hr4⟩)
  refine ⟨base0.length, hNbLt, loadVal_cell64 (fperm% hM4), (hACtxLoads m4 _ (fperm% hM4)).2.2.1,
    Or.inr ⟨hZsLe, _, hL3Slots,
      fun mx P h => ⟨loadVal_cell64 (fperm% h), (hACtxLoads mx _ (fperm% h)).2.1⟩,
      fun m5 hm5 => ?_⟩⟩
  have hAC5 := hACtxLoads m5 _ (fperm% hm5)
  refine ⟨hAC5.2.1, hAC5.2.2.2.1, hAC5.2.2.2.2, ?_⟩
  -- STAGE 3 & 4: dispatch cleanly via `AutoStage3Inv`, `auto_stage3_step`, `auto_stage4_exit`!
  let HasR : Mem 64 → Prop := fun mx => ∃ Rest, (Rest ⋆ R) mx
  let inv := AutoStage3Inv L solA solB base0 samps zStacks
    padL zU0 ncOut0 op na0 ns0 asP0 asP1 nbO ntO nkO padR HasR
  let Q : Post [i64] := fun rets m' =>
    rets.1 = 1#64 ∧
    ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
      (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
      vkCad3dBuildComplexAuto solA solB [] = some cx ∧
      vkCad3dBuildAutonomous solA solB [] op = some res ∧
      AtotalCadWf cx.base cx.cells3 cx.adjs ∧
      SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
        (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
      (∀ fluxFn : Nat → CReal,
        atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
          atotalTotalBoundaryFlux fluxFn res.bndFaces) ∧
      ∃ (padOut : Nat) (MutRest : Mem 64 → Prop),
        (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut res.bndFaces.length L.tCapOut
           0 (vkCad3dCountKilledLow cx.base res.cells3) padOut ⋆
         VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces ⋆ MutRest ⋆ R) m'
  refine ⟨inv, ?_, fun b zu cur mS hInv =>
    ⟨fun hbLt => auto_stage3_step (Q := Q) hSolA hSolB hSaM hSbM hPlA hPlB hNoSlA hNoSlB hLNe
       hSaNe hSbNe hBaseNe hSmNe hZsBufNe hC3Ne hScrNe hPtNe hSgnNe hSgn8Ne
       (Nat.le_trans hBaseLe' hBCapM) hZsLe' hZCapOk' hZCapLt hCxCaps'.1 hCCapM hSaNLe hSbNLe
       hZsOffNe hZpOffNe hLenBS rfl hSampBounds hZValAll hLiftFull.1 hRo hInv hbLt,
     fun hbEq => auto_stage4_exit hPair0 hop hCaps0 hAutoCx hAutoRes hCadWf wMath hSetEq hFlux
       hBuildCx hLiftFull hResEq hInv hbEq⟩⟩
  -- Loop init (`b = 0, zu = 0, cur = 0`)
  refine ⟨Nat.zero_le _, rfl, Nat.zero_le _, [], [], llL, rfl, rfl, rfl, ?_⟩
  obtain ⟨ma, mb, ua, da, hca, hcb⟩ := sep_iff.mp (fperm% hm5 :
    ((cell64 L.lPtr L.saPtr ⋆ cell64 (L.lPtr + 8#64) L.sbPtr ⋆
      cell64 (L.lPtr + 16#64) L.basePtr ⋆ cell64 (L.lPtr + 24#64) L.smPtr ⋆
      cell64 (L.lPtr + 32#64) (BitVec.ofNat 64 base0.length) ⋆
      cell64 (L.lPtr + 40#64) L.zsBufPtr ⋆ cell64 (L.lPtr + 48#64) L.c3Ptr ⋆
      cell64 (L.lPtr + 56#64) (BitVec.ofNat 64 L.cCap) ⋆
      cell64 (L.lPtr + 64#64) L.scrPtr ⋆ cell64 (L.lPtr + 72#64) (BitVec.ofNat 64 L.sCap) ⋆
      cell64 (L.lPtr + 80#64) L.ptPtr ⋆ cell64 (L.lPtr + 88#64) L.sgnPtr ⋆
      cell64 (L.lPtr + 96#64) (BitVec.ofNat 64 llL) ⋆
      cell64 (L.lPtr + 104#64) (BitVec.ofNat 64 padL)) ⋆ _) m5)
  have hLH : (VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr L.smPtr L.zsBufPtr L.c3Ptr
      L.scrPtr L.ptPtr L.sgnPtr base0.length L.cCap L.sCap llL padL ⋆ _) m5 :=
    sep_iff.mpr ⟨ma, mb, ua, da, ⟨hNbLt, hcCL, hsCL, hllL, hpadLL, hca⟩, hcb⟩
  obtain ⟨mA5, mAR5, uA5, dA5, ⟨_, _, _, _, _, _, _, _, hAC5'⟩, hAR5⟩ :=
    sep_iff.mp (fperm% hLH : (VkCad3dAutoCtxHdrAt L.actxPtr L.pctxPtr L.fBufPtr L.yPoolPtr
      L.zsBufPtr L.zPoolPtr L.xIntsPtr L.fCap L.yCap (vkCad3dFibersYTotal fibers)
      L.zsCap L.zCap zU0 L.xCap xInts.length ⋆ _) m5)
  have hAM5 := sep_iff.mpr ⟨mA5, mAR5, uA5, dA5, hAC5', hAR5⟩
  simp only [List.nil_append, List.drop_zero, List.take_zero, VkCad3dCell3ArrayAt,
    AutoZStacksPackAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
  obtain ⟨ma', mb', ua', da', hca', hcb'⟩ := sep_iff.mp (fperm% hAM5 :
    ((VkCad3dLiftCtxHdrAt L.lPtr L.saPtr L.sbPtr L.basePtr L.smPtr L.zsBufPtr L.c3Ptr L.scrPtr
        L.ptPtr L.sgnPtr base0.length L.cCap L.sCap llL padL ⋆
      VkCad3dBaseCell2DArrayAt L.basePtr base0 ⋆ emp ⋆
      VkCad3dCell3Slots L.c3Ptr L.cCap ⋆
      VkCad3dWord64Slots L.scrPtr L.sCap ⋆ VkCad3dRatPt3Slot L.ptPtr ⋆
      VkCad3dWord64Slots L.sgnPtr 2 ⋆ VkCad3dBaseSample2DArrayAt L.smPtr samps ⋆ emp ⋆
      VkCad3dZStackZeroSlots L.zsBufPtr L.zsCap ⋆ VkCad3dZRootSlots L.zPoolPtr L.zCap ⋆
      cell64 (L.actxPtr + 80#64) (BitVec.ofNat 64 zU0) ⋆
      cell64 (L.pctxPtr + 24#64) L.asPtr ⋆ cell64 (L.pctxPtr + 32#64) L.riPtr ⋆
      cell64 (L.pctxPtr + 40#64) L.roPtr ⋆ cell64 (L.pctxPtr + 48#64) L.smPtr ⋆
      cell64 (L.pctxPtr + 72#64) (BitVec.ofNat 64 ncOut0) ⋆
      cell64 (L.pctxPtr + 80#64) (BitVec.ofNat 64 op) ⋆
      AutoStage4Tail L na0 ns0 asP0 asP1 nbO ntO nkO padR) ⋆
      (_ ⋆ R)) m5)
  exact sep_iff.mpr ⟨ma', mb', ua', da', hca', (⟨_, hcb'⟩ : HasR mb')⟩

/-! ## 5. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 vkCad3dIsqrt64_callSpec
#assert_std3 vkCad3dFloorDiv_callSpec
#assert_std3 vkCad3dSortDedupI64_nativeSpec
#assert_std3 vkCad3dBuildAutonomousFibers_nativeSpec
#assert_std3 vkCad3dSolveZStackAuto_nativeSpec
#assert_std3 vkCad3dBuildAutonomousTotal_nativeSpec

end

end LeanQbe.T.Examples.BRep.Proofs
