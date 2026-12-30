/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DPromoteBspWp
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
# FrameCalc V2.10 Function `20` (`brep_vkcad3d_promote_poly_to_pbt`) WP Proof (100% Tier-1)
  (`BRep/Proofs/VKernelCad3DPromoteWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines, `<= 100` cols).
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

local macro "p2_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "p2_s64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store64 $h; c0_hfast_nogrp))
local macro "p2_s64a " h:term : tactic =>
  `(tactic| (apply vkCad3d_wp_store64_arg $h; c0_hfast_nogrp))

/-! ## 1. Reusable Pure & Separation Helpers for Function `20` -/

private abbrev Pr2BaseOk (hdr : VkCad3dPolyHdrModel) (bspNodes : List VkCad3dBspNodeModel)
    (vCap sCap fCap lCap hCap solidId pnCap ppCap : Nat) : Prop :=
  1 ≤ bspNodes.length ∧ bspNodes.length ≤ vkCad3dMaxPoly ∧
  1 ≤ hdr.nFaces ∧ hdr.nFaces ≤ vkCad3dMaxPoly ∧
  hdr.nVerts ≤ vCap ∧ hdr.nSurfs ≤ sCap ∧ hdr.nFaces ≤ fCap ∧
  hdr.nLoops ≤ lCap ∧ hdr.nHes ≤ hCap ∧ solidId ≤ 1 ∧
  bspNodes.length ≤ pnCap ∧ hdr.nFaces ≤ ppCap

private abbrev Pr2FullOk (hdr : VkCad3dPolyHdrModel) (verts : List VkCad3dPolyVertModel)
    (surfs : List VkCad3dPolySurfModel) (faces : List VkCad3dPolyFaceModel)
    (loops : List VkCad3dPolyLoopModel) (hes : List VkCad3dPolyHeModel)
    (bspNodes : List VkCad3dBspNodeModel) (vCap sCap fCap lCap hCap solidId : Nat)
    (initLimbs : List Nat) (limCap : Nat) (initVerts : List VkCad3dPbtHomPtModel)
    (pvCap : Nat) (initPlanes : List VkCad3dPbtPlaneModel) (plCap pnCap ppCap : Nat) : Prop :=
  Pr2BaseOk hdr bspNodes vCap sCap fCap lCap hCap solidId pnCap ppCap ∧
  ∃ res : VkCad3dPromoteRes,
    vkCad3dPromotePolyToPbt verts surfs faces loops hes bspNodes solidId
      initLimbs initVerts initPlanes = some res ∧
    res.limbs.length ≤ limCap ∧ res.verts.length ≤ pvCap ∧ res.planes.length ≤ plCap

private abbrev Pr2Core (outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr
    ppPtr : BitVec 64) (limCap pvCap eCap plCap pnCap ppCap padC padO : Nat)
    (ls : List Nat) (vs : List VkCad3dPbtHomPtModel) (pls : List VkCad3dPbtPlaneModel)
    (pns : List VkCad3dPbtBspNodeModel) (pps : List VkCad3dPbtPolyModel)
    (nplHdr npHdr : Nat) : Mem 64 → Prop :=
  cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
  cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
  cell64 (outPtr + 24#64) (BitVec.ofNat 64 nplHdr) ⋆
  cell64 (outPtr + 32#64) pndPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆
  cell64 (outPtr + 48#64) ppPtr ⋆ cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
  cell64 (outPtr + 64#64) (BitVec.ofNat 64 npHdr) ⋆
  cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆
  cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
  cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
  cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
  cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
  cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆
  VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
  VkCad3dPbtHomPtArrayAt vPtr vs ⋆
  VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
  VkCad3dPbtPlaneArrayAt plPtr pls ⋆
  VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * pls.length)) (plCap - pls.length) ⋆
  VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
  VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (pnCap - pns.length) ⋆
  VkCad3dPbtPolyArrayAt ppPtr pps ⋆
  VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (ppCap - pps.length)

private abbrev Pr2RunMem (outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr
    ppPtr : BitVec 64) (limCap pvCap eCap plCap pnCap ppCap padC padO : Nat) (mR : Mem 64)
    (ls : List Nat) (vs : List VkCad3dPbtHomPtModel) (pls : List VkCad3dPbtPlaneModel)
    (pns : List VkCad3dPbtBspNodeModel) (pps : List VkCad3dPbtPolyModel)
    (nplHdr npHdr : Nat) : Mem 64 → Prop :=
  Pr2Core outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
    limCap pvCap eCap plCap pnCap ppCap padC padO ls vs pls pns pps nplHdr npHdr ⋆ Eq mR

private theorem pr2_nodes_err_not_ok {hdr : VkCad3dPolyHdrModel}
    {verts : List VkCad3dPolyVertModel} {surfs : List VkCad3dPolySurfModel}
    {faces : List VkCad3dPolyFaceModel} {loops : List VkCad3dPolyLoopModel}
    {hes : List VkCad3dPolyHeModel} {bspNodes : List VkCad3dBspNodeModel}
    {vCap sCap fCap lCap hCap solidId limCap pvCap plCap pnCap ppCap : Nat}
    {initLimbs : List Nat} {initVerts : List VkCad3dPbtHomPtModel}
    {initPlanes : List VkCad3dPbtPlaneModel} {rc1 : BitVec 64}
    (hc : rc1 ≠ 1#64)
    (hIff1 : rc1 = 1#64 ↔ Pr2BaseOk hdr bspNodes vCap sCap fCap lCap hCap solidId pnCap ppCap ∧
      ∃ l1 pl1 pns1, vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes = some (l1, pl1, pns1) ∧
        l1.length ≤ limCap ∧ pl1.length ≤ plCap) :
    ¬ Pr2FullOk hdr verts surfs faces loops hes bspNodes vCap sCap fCap lCap hCap solidId
      initLimbs limCap initVerts pvCap initPlanes plCap pnCap ppCap :=
  fun ⟨hB, res, hM, hLL, _, hPL⟩ => by
  unfold vkCad3dPromotePolyToPbt at hM
  cases hN : vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes with
  | none => rw [hN] at hM; cases hM
  | some r1 =>
      rcases r1 with ⟨l1, pl1, pns1⟩; rw [hN] at hM; dsimp only at hM
      cases hF : vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
          l1 initVerts pl1 0 faces.length with
      | none => rw [hF] at hM; cases hM
      | some r2 =>
          rcases r2 with ⟨l2, v2, pl2, ps2⟩
          rw [hF] at hM; simp only [Option.some.injEq] at hM; subst hM
          dsimp only at hLL hPL; have hMf := pr_faces_aux_mono hF
          exact absurd (hIff1.mpr ⟨hB, l1, pl1, pns1, hN, by omega, by omega⟩) hc

private theorem pr2_fail_of_hold {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr : BitVec 64}
    {limCap pvCap eCap plCap pnCap ppCap initNp padC padO : Nat}
    {pl1 : List VkCad3dPbtPlaneModel} {R : Mem 64 → Prop} {mR : Mem 64} {Q : Post [i64]}
    {fullOk : Prop}
    {mRes : Option VkCad3dPromoteRes}
    (hvPNe : vPtr ≠ 0#64) (hctxNe : ctxPtr ≠ 0#64) (harNe : arPtr ≠ 0#64)
    (hplNe : plPtr ≠ 0#64) (hpndNe : pndPtr ≠ 0#64) (hppNe : ppPtr ≠ 0#64)
    (hvCap56 : pvCap < 2 ^ 56) (heCap64 : eCap < 2 ^ 64)
    (hPl1Le : pl1.length ≤ plCap) (hplCap56 : plCap < 2 ^ 56)
    (hpnCap57 : pnCap < 2 ^ 57) (hppCap57 : ppCap < 2 ^ 57)
    (hiNp64 : initNp < 2 ^ 64) (hpadC64 : padC < 2 ^ 64) (hpadO64 : padO < 2 ^ 64)
    (hRm : R mR)
    (hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ fullOk) →
      (rc = 1#64 → ∃ res : VkCad3dPromoteRes, mRes = some res ∧
        (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
           plPtr pndPtr ppPtr res.limbs limCap res.verts pvCap eCap res.planes plCap
           res.pbtNodes pnCap res.pbtPolys ppCap res.pbtPolys.length padC padO ⋆ R) m') →
      (rc ≠ 1#64 → ∃ ls' vs' pls' pns' pps' np',
        (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
           plPtr pndPtr ppPtr ls' limCap vs' pvCap eCap pls' plCap
           pns' pnCap pps' ppCap np' padC padO ⋆ R) m') → Q (rc, ()) m')) :
    VkCad3dHold (∀ (rc : BitVec 64) (ls : List Nat) (vs : List VkCad3dPbtHomPtModel)
      (exPls : List VkCad3dPbtPlaneModel) (pns : List VkCad3dPbtBspNodeModel)
      (pps : List VkCad3dPbtPolyModel) (mx : Mem 64),
      (rc = 5#64 ∨ rc = 6#64) → ¬ fullOk → vs.length ≤ pvCap → pl1.length + exPls.length ≤ plCap →
      pns.length ≤ pnCap → pps.length ≤ ppCap →
      Pr2RunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
        limCap pvCap eCap plCap pnCap ppCap padC padO mR ls vs (pl1 ++ exPls) pns pps
        pl1.length initNp mx → Q (rc, ()) mx) :=
  ⟨fun rc ls vs exPls pns pps mx hRc hNotOk hvL hplL hpnL hppL hRm' => by
    dsimp only [Pr2RunMem, Pr2Core] at hRm'; rw [List.length_append] at hRm'
    have h1 := pr_planes_drop_to_slots hplL (fperm% hRm' :
      (VkCad3dPbtPlaneArrayAt plPtr (pl1 ++ exPls) ⋆
       VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * (pl1.length + exPls.length)))
         (plCap - (pl1.length + exPls.length)) ⋆ _) mx)
    have h2 := pr_pbtNodes_to_slots hpnL (fperm% h1 :
      (VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
       VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (pnCap - pns.length) ⋆ _) mx)
    have h3 := pr_pbtPolys_to_slots hppL (fperm% h2 :
      (VkCad3dPbtPolyArrayAt ppPtr pps ⋆
       VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (ppCap - pps.length) ⋆ _) mx)
    obtain ⟨ma, mb, hu, hdj, hCore, hEq⟩ := sep_iff.mp (fperm% h3 :
      ((cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
        cell64 (outPtr + 24#64) (BitVec.ofNat 64 pl1.length) ⋆
        cell64 (outPtr + 32#64) pndPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆
        cell64 (outPtr + 48#64) ppPtr ⋆ cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 initNp) ⋆
        cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆
        cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
        cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
        cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆
        VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
        VkCad3dPbtHomPtArrayAt vPtr vs ⋆
        VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
        VkCad3dPbtPlaneArrayAt plPtr pl1 ⋆
        VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * pl1.length)) (plCap - pl1.length) ⋆
        VkCad3dU64x8Slots pndPtr pnCap ⋆ VkCad3dU64x8Slots ppPtr ppCap) ⋆ Eq mR) mx)
    have hCore' : Pr2Core outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr
        ppPtr limCap pvCap eCap plCap pnCap ppCap padC padO ls vs pl1 [] [] pl1.length initNp
        ma := by
      dsimp only [Pr2Core]; simp only [VkCad3dPbtBspNodeArrayAt, VkCad3dPbtPolyArrayAt,
        List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hCore
    have hSt : VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
        plPtr pndPtr ppPtr ls limCap vs pvCap eCap pl1 plCap [] pnCap [] ppCap initNp padC padO
        ma :=
      ⟨hvPNe, hctxNe, harNe, hplNe, hpndNe, hppNe, hvL, hvCap56, heCap64, hPl1Le, hplCap56,
       Nat.zero_le _, hpnCap57, Nat.zero_le _, hppCap57, hiNp64, hpadC64, hpadO64, hCore'⟩
    have hW := vkCad3d_sep_eq_weaken (sep_iff.mpr ⟨ma, mb, hu, hdj, hSt, hEq⟩) hRm
    have hRc4 : rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64 :=
      hRc.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))
    have hNe1 : rc ≠ 1#64 := hRc.elim (fun h => by rw [h]; decide) (fun h => by rw [h]; decide)
    exact hHold.val rc mx hRc4 ⟨fun h => absurd h hNe1, fun h => absurd h hNotOk⟩
      (fun h => absurd h hNe1) (fun _ => ⟨ls, vs, pl1, [], [], initNp, hW⟩)⟩

private theorem pr2_find_plane_lt {initLimbs : List Nat}
    {initPlanes pl1 : List VkCad3dPbtPlaneModel}
    {bspNodes : List VkCad3dBspNodeModel} {pns1 : List VkCad3dPbtBspNodeModel}
    {pa pb pc pd : Int} {id : Nat} {ls1 : List Nat}
    (hAux1 : vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes = some (ls1, pl1, pns1))
    (hFd : vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length = some id) :
    id < pl1.length := by
  have hSub : ∀ (k : Nat) (hk : k ≤ bspNodes.length),
      vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd k = some id →
      ∃ (t : Nat) (ht : t < bspNodes.length), (bspNodes[t]'ht).isLeaf = 0 ∧
        (pns1.getD t default).planeId = id := by
    intro k; induction k with
    | zero => intro _ h; cases h
    | succ m ih =>
        intro hk h; unfold vkCad3dFindPlaneInBsp at h; dsimp only at h
        split at h
        · rename_i hCond; simp only [Option.some.injEq] at h
          have ht : bspNodes.length - (m + 1) < bspNodes.length := by omega
          rw [pr_getD_eq ht] at hCond; exact ⟨bspNodes.length - (m + 1), ht, hCond.1, h⟩
        · exact ih (by omega) h
  obtain ⟨t, ht, htLf0, hTid⟩ := hSub bspNodes.length (Nat.le_refl _) hFd
  have hAllLt : ∀ (ls : List Nat) (pls : List VkCad3dPbtPlaneModel)
      (xs : List VkCad3dBspNodeModel) (l' : List Nat) (p' : List VkCad3dPbtPlaneModel)
      (ns' : List VkCad3dPbtBspNodeModel),
      vkCad3dPromoteNodesAux ls pls xs = some (l', p', ns') →
      ∀ (idx : Nat) (hIdx : idx < xs.length), (xs[idx]'hIdx).isLeaf = 0 →
        (ns'.getD idx default).planeId < p'.length := by
    intro ls pls xs; induction xs generalizing ls pls with
    | nil => intro _ _ _ _ _ hIdx; simp at hIdx
    | cons x r ih =>
        intro l' p' ns' h idx hIdx hLf0'
        simp only [vkCad3dPromoteNodesAux] at h
        by_cases h1 : x.isLeaf = 1
        · simp only [h1, ↓reduceIte] at h
          by_cases hS : x.solid ≤ 1
          · simp only [hS, ↓reduceIte] at h
            cases hR : vkCad3dPromoteNodesAux ls pls r with
            | none => rw [hR] at h; cases h
            | some rr =>
                rw [hR] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                cases idx with
                | zero => simp at hLf0'; omega
                | succ j => exact ih _ _ _ _ _ hR j (by simp at hIdx; omega) hLf0'
          · simp only [hS, ↓reduceIte] at h; cases h
        · simp only [h1, ↓reduceIte] at h
          by_cases h0 : x.isLeaf = 0
          · simp only [h0, ↓reduceIte] at h
            cases hR : vkCad3dPromoteNodesAux _ _ r with
            | none => rw [hR] at h; cases h
            | some rr =>
                rw [hR] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                cases idx with
                | zero =>
                    have hM := pr_nodes_aux_mono hR
                    simp only [List.getD, List.getElem?_cons_zero, Option.getD]
                    simp only [List.length_append, List.length_singleton] at hM; omega
                | succ j => exact ih _ _ _ _ _ hR j (by simp at hIdx; omega) hLf0'
          · simp only [h0, ↓reduceIte] at h; cases h
  have hLt1 := hAllLt _ _ _ _ _ _ hAux1 t ht htLf0; rw [hTid] at hLt1; exact hLt1

private abbrev pr2PlTrip (bspNodes : List VkCad3dBspNodeModel)
    (pns1 : List VkCad3dPbtBspNodeModel) (ls2 : List Nat) (pl1 exPls2 : List VkCad3dPbtPlaneModel)
    (pa pb pc pd : Int) : Nat × List Nat × List VkCad3dPbtPlaneModel :=
  match vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length with
  | some id => (id, ls2, exPls2)
  | none =>
      let p1 := vkCad3dPbtPushI64 ls2 pa; let p2 := vkCad3dPbtPushI64 p1.1 pb
      let p3 := vkCad3dPbtPushI64 p2.1 pc; let p4 := vkCad3dPbtPushI64 p3.1 pd
      (pl1.length + exPls2.length, p4.1,
       exPls2 ++ [{ a := p1.2, b := p2.2, c := p3.2, d := p4.2 }])

private theorem pr2_face_unfold {verts : List VkCad3dPolyVertModel}
    {surfs : List VkCad3dPolySurfModel} {faces : List VkCad3dPolyFaceModel}
    {loops : List VkCad3dPolyLoopModel} {hes : List VkCad3dPolyHeModel}
    {bspNodes : List VkCad3dBspNodeModel} {pns1 : List VkCad3dPbtBspNodeModel}
    {solidId fi : Nat} {ls2 : List Nat} {vs2 : List VkCad3dPbtHomPtModel}
    {pl1 exPls2 : List VkCad3dPbtPlaneModel} (hfLt : fi < faces.length)
    (hSidLt : (faces[fi]'hfLt).surfId < surfs.length)
    (hFlpLt : (faces[fi]'hfLt).firstLoop < loops.length)
    (hNlpPos : 0 < (faces[fi]'hfLt).nLoops)
    (hOriNe0 : (surfs[(faces[fi]'hfLt).surfId]'hSidLt).orient ≠ 0)
    (hNoIm : let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
      ¬ (sf.orient < 0 ∧ (sf.p0 = -(2 ^ 63 : Int) ∨ sf.p1 = -(2 ^ 63 : Int) ∨
        sf.p2 = -(2 ^ 63 : Int) ∨ sf.p3 = -(2 ^ 63 : Int)))) :
    let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
    let pa := if sf.orient < 0 then -sf.p0 else sf.p0
    let pb := if sf.orient < 0 then -sf.p1 else sf.p1
    let pc := if sf.orient < 0 then -sf.p2 else sf.p2
    let pd := if sf.orient < 0 then -sf.p3 else sf.p3
    let tr := pr2PlTrip bspNodes pns1 ls2 pl1 exPls2 pa pb pc pd
    let lpM := loops[(faces[fi]'hfLt).firstLoop]'hFlpLt
    vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
      ls2 vs2 (pl1 ++ exPls2) fi (faces.length - fi) =
    if 3 ≤ lpM.nHes ∧ lpM.nHes ≤ vkCad3dMaxPoly then
      match vkCad3dPromoteLoopVerts verts hes tr.2.1 vs2 lpM.firstHe lpM.nHes with
      | none => none
      | some (lB, vB) =>
          match vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
              lB vB (pl1 ++ tr.2.2) (fi + 1) (faces.length - (fi + 1)) with
          | none => none
          | some (l', v', pl', ps') =>
              some (l', v', pl',
                { planeId := tr.1, vStart := vs2.length, vCount := lpM.nHes,
                  srcSolid := solidId, faceId := fi, flipped := 0 } :: ps')
    else none := by
  have hRemS : faces.length - fi = (faces.length - (fi + 1)) + 1 := by omega
  rw [hRemS, vkCad3dPromoteFacesAux.eq_2, pr_getD_eq hfLt]; dsimp only
  rw [pr_getD_eq hSidLt, pr_getD_eq hFlpLt]
  simp only [hSidLt, hFlpLt, hNlpPos, hOriNe0, hNoIm, or_self, and_self, ↓reduceIte]
  dsimp only [pr2PlTrip]
  cases vkCad3dFindPlaneInBsp bspNodes pns1
      (if (surfs[(faces[fi]'hfLt).surfId]'hSidLt).orient < 0 then
        -(surfs[(faces[fi]'hfLt).surfId]'hSidLt).p0 else (surfs[(faces[fi]'hfLt).surfId]'hSidLt).p0)
      (if (surfs[(faces[fi]'hfLt).surfId]'hSidLt).orient < 0 then
        -(surfs[(faces[fi]'hfLt).surfId]'hSidLt).p1 else (surfs[(faces[fi]'hfLt).surfId]'hSidLt).p1)
      (if (surfs[(faces[fi]'hfLt).surfId]'hSidLt).orient < 0 then
        -(surfs[(faces[fi]'hfLt).surfId]'hSidLt).p2 else (surfs[(faces[fi]'hfLt).surfId]'hSidLt).p2)
      (if (surfs[(faces[fi]'hfLt).surfId]'hSidLt).orient < 0 then
        -(surfs[(faces[fi]'hfLt).surfId]'hSidLt).p3 else (surfs[(faces[fi]'hfLt).surfId]'hSidLt).p3)
      bspNodes.length with
  | some _ => rfl
  | none => simp only [List.length_append, List.append_assoc]; rfl

private theorem pr2_step1_eq {verts : List VkCad3dPolyVertModel}
    {surfs : List VkCad3dPolySurfModel} {faces : List VkCad3dPolyFaceModel}
    {loops : List VkCad3dPolyLoopModel} {hes : List VkCad3dPolyHeModel}
    {bspNodes : List VkCad3dBspNodeModel} {pns1 : List VkCad3dPbtBspNodeModel}
    {solidId fi : Nat} {ls1 ls2 lsK : List Nat}
    {initVerts vs2 vsK : List VkCad3dPbtHomPtModel}
    {pl1 exPls2 : List VkCad3dPbtPlaneModel} {pps2 : List VkCad3dPbtPolyModel}
    (hfLt : fi < faces.length) (hSidLt : (faces[fi]'hfLt).surfId < surfs.length)
    (hFlpLt : (faces[fi]'hfLt).firstLoop < loops.length)
    (hNlpPos : 0 < (faces[fi]'hfLt).nLoops)
    (hOriNe0 : (surfs[(faces[fi]'hfLt).surfId]'hSidLt).orient ≠ 0)
    (hNoIm : let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
      ¬ (sf.orient < 0 ∧ (sf.p0 = -(2 ^ 63 : Int) ∨ sf.p1 = -(2 ^ 63 : Int) ∨
        sf.p2 = -(2 ^ 63 : Int) ∨ sf.p3 = -(2 ^ 63 : Int))))
    (hAux2 : vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
      ls1 initVerts pl1 0 fi = some (ls2, vs2, pl1 ++ exPls2, pps2))
    (hNhe3 : 3 ≤ (loops[(faces[fi]'hfLt).firstLoop]'hFlpLt).nHes)
    (hNheMax : (loops[(faces[fi]'hfLt).firstLoop]'hFlpLt).nHes ≤ vkCad3dMaxPoly)
    (hLvEq : let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
      let tr := pr2PlTrip bspNodes pns1 ls2 pl1 exPls2
        (if sf.orient < 0 then -sf.p0 else sf.p0) (if sf.orient < 0 then -sf.p1 else sf.p1)
        (if sf.orient < 0 then -sf.p2 else sf.p2) (if sf.orient < 0 then -sf.p3 else sf.p3)
      let lpM := loops[(faces[fi]'hfLt).firstLoop]'hFlpLt
      vkCad3dPromoteLoopVerts verts hes tr.2.1 vs2 lpM.firstHe lpM.nHes = some (lsK, vsK)) :
    let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
    let tr := pr2PlTrip bspNodes pns1 ls2 pl1 exPls2
      (if sf.orient < 0 then -sf.p0 else sf.p0) (if sf.orient < 0 then -sf.p1 else sf.p1)
      (if sf.orient < 0 then -sf.p2 else sf.p2) (if sf.orient < 0 then -sf.p3 else sf.p3)
    let lpM := loops[(faces[fi]'hfLt).firstLoop]'hFlpLt
    vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
      ls1 initVerts pl1 0 (fi + 1) =
    some (lsK, vsK, pl1 ++ tr.2.2, pps2 ++ [
      { planeId := tr.1, vStart := vs2.length, vCount := lpM.nHes,
        srcSolid := solidId, faceId := fi, flipped := 0 }]) := by
  rw [pr_faces_aux_split verts surfs faces loops hes bspNodes pns1 solidId 0 fi 1 ls1 initVerts
    pl1, Nat.zero_add, hAux2]
  let sf' := surfs[(faces[fi]'hfLt).surfId]'hSidLt
  let tr' := pr2PlTrip bspNodes pns1 ls2 pl1 exPls2
    (if sf'.orient < 0 then -sf'.p0 else sf'.p0) (if sf'.orient < 0 then -sf'.p1 else sf'.p1)
    (if sf'.orient < 0 then -sf'.p2 else sf'.p2) (if sf'.orient < 0 then -sf'.p3 else sf'.p3)
  let lpM' := loops[(faces[fi]'hfLt).firstLoop]'hFlpLt
  have h1 : vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
      ls2 vs2 (pl1 ++ exPls2) fi 1 =
      some (lsK, vsK, pl1 ++ tr'.2.2,
        [{ planeId := tr'.1, vStart := vs2.length, vCount := lpM'.nHes,
           srcSolid := solidId, faceId := fi, flipped := 0 }]) := by
    rw [vkCad3dPromoteFacesAux.eq_2, pr_getD_eq hfLt]; dsimp only
    rw [pr_getD_eq hSidLt, pr_getD_eq hFlpLt]
    simp only [hSidLt, hFlpLt, hNlpPos, hOriNe0, hNoIm, or_self, and_self, ↓reduceIte]
    dsimp only [tr', pr2PlTrip] at hLvEq ⊢
    cases hFd : vkCad3dFindPlaneInBsp bspNodes pns1
        (if sf'.orient < 0 then -sf'.p0 else sf'.p0) (if sf'.orient < 0 then -sf'.p1 else sf'.p1)
        (if sf'.orient < 0 then -sf'.p2 else sf'.p2) (if sf'.orient < 0 then -sf'.p3 else sf'.p3)
        bspNodes.length with
    | some id =>
        rw [hFd] at hLvEq
        simp only [hNhe3, hNheMax, and_self, ↓reduceIte, hLvEq, vkCad3dPromoteFacesAux.eq_1]; rfl
    | none =>
        rw [hFd] at hLvEq
        simp only [hNhe3, hNheMax, and_self, ↓reduceIte, vkCad3dPromoteFacesAux.eq_1,
          List.length_append, List.append_assoc]; rw [hLvEq]
  dsimp only; rw [h1]

private theorem pr2_pl_none_not_ok {hdr : VkCad3dPolyHdrModel}
    {verts : List VkCad3dPolyVertModel} {surfs : List VkCad3dPolySurfModel}
    {faces : List VkCad3dPolyFaceModel} {loops : List VkCad3dPolyLoopModel}
    {hes : List VkCad3dPolyHeModel} {bspNodes : List VkCad3dBspNodeModel}
    {pns1 : List VkCad3dPbtBspNodeModel}
    {vCap sCap fCap lCap hCap solidId limCap pvCap plCap pnCap ppCap fi : Nat}
    {initLimbs ls1 ls2 : List Nat} {initVerts vs2 : List VkCad3dPbtHomPtModel}
    {initPlanes pl1 exPls2 : List VkCad3dPbtPlaneModel} {pps2 : List VkCad3dPbtPolyModel}
    (hfLt : fi < faces.length) (hSidLt : (faces[fi]'hfLt).surfId < surfs.length)
    (hFlpLt : (faces[fi]'hfLt).firstLoop < loops.length)
    (hNlpPos : 0 < (faces[fi]'hfLt).nLoops)
    (hOriNe0 : (surfs[(faces[fi]'hfLt).surfId]'hSidLt).orient ≠ 0)
    (hNoIm : let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
      ¬ (sf.orient < 0 ∧ (sf.p0 = -(2 ^ 63 : Int) ∨ sf.p1 = -(2 ^ 63 : Int) ∨
        sf.p2 = -(2 ^ 63 : Int) ∨ sf.p3 = -(2 ^ 63 : Int))))
    (hAux1 : vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes = some (ls1, pl1, pns1))
    (hAux2 : vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
      ls1 initVerts pl1 0 fi = some (ls2, vs2, pl1 ++ exPls2, pps2))
    (hNone : let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
      vkCad3dFindPlaneInBsp bspNodes pns1
        (if sf.orient < 0 then -sf.p0 else sf.p0) (if sf.orient < 0 then -sf.p1 else sf.p1)
        (if sf.orient < 0 then -sf.p2 else sf.p2) (if sf.orient < 0 then -sf.p3 else sf.p3)
        bspNodes.length = none)
    (hCapBad : plCap ≤ pl1.length + exPls2.length ∨
      let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
      let p1 := vkCad3dPbtPushI64 ls2 (if sf.orient < 0 then -sf.p0 else sf.p0)
      let p2 := vkCad3dPbtPushI64 p1.1 (if sf.orient < 0 then -sf.p1 else sf.p1)
      let p3 := vkCad3dPbtPushI64 p2.1 (if sf.orient < 0 then -sf.p2 else sf.p2)
      let p4 := vkCad3dPbtPushI64 p3.1 (if sf.orient < 0 then -sf.p3 else sf.p3)
      limCap < p4.1.length) :
    ¬ Pr2FullOk hdr verts surfs faces loops hes bspNodes vCap sCap fCap lCap hCap solidId
      initLimbs limCap initVerts pvCap initPlanes plCap pnCap ppCap := fun h => by
  rcases h.2 with ⟨res, hM, hLimOk, _, hPlCapOk⟩
  unfold vkCad3dPromotePolyToPbt at hM; rw [hAux1] at hM; dsimp only at hM
  have hSp := pr_faces_aux_split verts surfs faces loops hes bspNodes pns1 solidId 0 fi
    (faces.length - fi) ls1 initVerts pl1
  rw [show fi + (faces.length - fi) = faces.length by omega, Nat.zero_add, hAux2] at hSp
  dsimp only at hSp
  rw [hSp, pr2_face_unfold hfLt hSidLt hFlpLt hNlpPos hOriNe0 hNoIm] at hM
  dsimp only [pr2PlTrip] at hM; rw [hNone] at hM; dsimp only at hM
  by_cases hNheOk : 3 ≤ (loops[(faces[fi]'hfLt).firstLoop]'hFlpLt).nHes ∧
      (loops[(faces[fi]'hfLt).firstLoop]'hFlpLt).nHes ≤ vkCad3dMaxPoly
  · simp only [hNheOk, and_self, ↓reduceIte] at hM
    cases hLv : vkCad3dPromoteLoopVerts _ _ _ _ _ _ with
    | none => rw [hLv] at hM; cases hM
    | some rv =>
        rw [hLv] at hM; dsimp only at hM
        cases hRf : vkCad3dPromoteFacesAux _ _ _ _ _ _ _ _ _ _ _ _ _ with
        | none => rw [hRf] at hM; cases hM
        | some rf =>
            rcases rf with ⟨l', v', pl', ps'⟩
            rw [hRf] at hM; simp only [Option.some.injEq] at hM; subst hM
            dsimp only at hLimOk hPlCapOk
            have hMv := pr_loopVerts_mono hLv; have hMf := pr_faces_aux_mono hRf
            simp only [List.length_append, List.length_singleton] at hMf
            rcases hCapBad with hC | hC <;> omega
  · simp only [hNheOk, ↓reduceIte] at hM; cases hM

private theorem pr2_pbtNum_weaken {p : BitVec 64} {n : VkCad3dPbtNumModel} {P : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkCad3dPbtNumAt p n ⋆ P) m) : (VkCad3dWord64Slots p 4 ⋆ P) m := by
  obtain ⟨m1, r1, u1, d1, h1, hr1⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, r1, u1, d1, pr_pbtNum_to_word4 h1, hr1⟩

private theorem pr2_finish_prep {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr npl2 : BitVec 64}
    {limCap pvCap eCap plCap pnCap ppCap initNp padC padO : Nat}
    {ls2 : List Nat} {vs2 : List VkCad3dPbtHomPtModel}
    {pl1 exPls2 : List VkCad3dPbtPlaneModel} {pns1 : List VkCad3dPbtBspNodeModel}
    {pps2 : List VkCad3dPbtPolyModel} {R : Mem 64 → Prop} {mR ml2 : Mem 64}
    (hvPNe : vPtr ≠ 0#64) (hctxNe : ctxPtr ≠ 0#64) (harNe : arPtr ≠ 0#64)
    (hplNe : plPtr ≠ 0#64) (hpndNe : pndPtr ≠ 0#64) (hppNe : ppPtr ≠ 0#64)
    (hVs2Le : vs2.length ≤ pvCap) (hvCap56 : pvCap < 2 ^ 56) (heCap64 : eCap < 2 ^ 64)
    (hPl2Le : pl1.length + exPls2.length ≤ plCap) (hplCap56 : plCap < 2 ^ 56)
    (hPnsLe : pns1.length ≤ pnCap) (hpnCap57 : pnCap < 2 ^ 57)
    (hPpsLe : pps2.length ≤ ppCap) (hppCap57 : ppCap < 2 ^ 57)
    (hpadC64 : padC < 2 ^ 64) (hpadO64 : padO < 2 ^ 64)
    (hNpl2 : npl2.toNat = pl1.length + exPls2.length) (hRm : R mR)
    (hm2 : Pr2RunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO mR ls2 vs2 (pl1 ++ exPls2) pns1 pps2
      pl1.length initNp ml2) :
    let m1 := storeMem ml2 i64 (outPtr + 24#64) npl2
    let m2 := storeMem m1 i64 (outPtr + 64#64) (BitVec.ofNat 64 pps2.length)
    storeOk ml2 i64 (outPtr + 24#64) ∧ storeOk m1 i64 (outPtr + 64#64) ∧ ls2.length ≤ limCap ∧
    (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr
       pndPtr ppPtr ls2 limCap vs2 pvCap eCap (pl1 ++ exPls2) plCap pns1 pnCap pps2 ppCap
       pps2.length padC padO ⋆ R) m2 := by
  have hNplEq : npl2 = BitVec.ofNat 64 (pl1 ++ exPls2).length := BitVec.eq_of_toNat_eq (by
    rw [hNpl2, List.length_append, vkCad3d_bv64_ofNat_toNat (by omega)])
  dsimp only [Pr2RunMem, Pr2Core] at hm2
  obtain ⟨stNpl, hmS1⟩ := store_cell64 (BitVec.ofNat 64 (pl1 ++ exPls2).length)
    (fperm% hm2 : (cell64 (outPtr + 24#64) _ ⋆ _) ml2)
  obtain ⟨stNp, hmS2⟩ := store_cell64 (BitVec.ofNat 64 pps2.length)
    (fperm% hmS1 : (cell64 (outPtr + 64#64) _ ⋆ _) _)
  obtain ⟨_, _, _, _, ⟨hLs2Le, _, _, _⟩, _⟩ := sep_iff.mp (fperm% hmS2 :
    (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls2 limCap ⋆ _) _)
  obtain ⟨ma, mb, hu, hdj, hCore, hEq⟩ := sep_iff.mp (fperm% hmS2 :
    (Pr2Core outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO ls2 vs2 (pl1 ++ exPls2) pns1 pps2
      (pl1 ++ exPls2).length pps2.length ⋆ Eq mR) _)
  have hSt : VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
      plPtr pndPtr ppPtr ls2 limCap vs2 pvCap eCap (pl1 ++ exPls2) plCap pns1 pnCap pps2 ppCap
      pps2.length padC padO ma :=
    ⟨hvPNe, hctxNe, harNe, hplNe, hpndNe, hppNe, hVs2Le, hvCap56, heCap64,
     by rw [List.length_append]; exact hPl2Le, hplCap56, hPnsLe, hpnCap57, hPpsLe, hppCap57,
     by omega, hpadC64, hpadO64, hCore⟩
  have hW := vkCad3d_sep_eq_weaken (sep_iff.mpr ⟨ma, mb, hu, hdj, hSt, hEq⟩) hRm
  rw [← hNplEq] at stNp hW
  exact ⟨stNpl, stNp, hLs2Le, hW⟩

private theorem pr2_loop_bad_not_ok {hdr : VkCad3dPolyHdrModel}
    {verts : List VkCad3dPolyVertModel} {surfs : List VkCad3dPolySurfModel}
    {faces : List VkCad3dPolyFaceModel} {loops : List VkCad3dPolyLoopModel}
    {hes : List VkCad3dPolyHeModel} {bspNodes : List VkCad3dBspNodeModel}
    {pns1 : List VkCad3dPbtBspNodeModel}
    {vCap sCap fCap lCap hCap solidId limCap pvCap plCap pnCap ppCap fi : Nat}
    {initLimbs ls1 ls2 : List Nat} {initVerts vs2 : List VkCad3dPbtHomPtModel}
    {initPlanes pl1 exPls2 : List VkCad3dPbtPlaneModel} {pps2 : List VkCad3dPbtPolyModel}
    {rc2 : BitVec 64} (hfLt : fi < faces.length)
    (hSidLt : (faces[fi]'hfLt).surfId < surfs.length)
    (hFlpLt : (faces[fi]'hfLt).firstLoop < loops.length)
    (hNlpPos : 0 < (faces[fi]'hfLt).nLoops)
    (hOriNe0 : (surfs[(faces[fi]'hfLt).surfId]'hSidLt).orient ≠ 0)
    (hNoIm : let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
      ¬ (sf.orient < 0 ∧ (sf.p0 = -(2 ^ 63 : Int) ∨ sf.p1 = -(2 ^ 63 : Int) ∨
        sf.p2 = -(2 ^ 63 : Int) ∨ sf.p3 = -(2 ^ 63 : Int))))
    (hAux1 : vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes = some (ls1, pl1, pns1))
    (hAux2 : vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
      ls1 initVerts pl1 0 fi = some (ls2, vs2, pl1 ++ exPls2, pps2))
    (hc : rc2 ≠ 1#64)
    (hIff2 : let sf := surfs[(faces[fi]'hfLt).surfId]'hSidLt
      let tr := pr2PlTrip bspNodes pns1 ls2 pl1 exPls2
        (if sf.orient < 0 then -sf.p0 else sf.p0) (if sf.orient < 0 then -sf.p1 else sf.p1)
        (if sf.orient < 0 then -sf.p2 else sf.p2) (if sf.orient < 0 then -sf.p3 else sf.p3)
      let lpM := loops[(faces[fi]'hfLt).firstLoop]'hFlpLt
      rc2 = 1#64 ↔ 3 ≤ lpM.nHes ∧ lpM.nHes ≤ vkCad3dMaxPoly ∧
        ∃ ls' vs', vkCad3dPromoteLoopVerts verts hes tr.2.1 vs2 lpM.firstHe lpM.nHes =
          some (ls', vs') ∧ ls'.length ≤ limCap ∧ vs'.length ≤ pvCap) :
    ¬ Pr2FullOk hdr verts surfs faces loops hes bspNodes vCap sCap fCap lCap hCap solidId
      initLimbs limCap initVerts pvCap initPlanes plCap pnCap ppCap := fun hFull => by
  rcases hFull.2 with ⟨res, hM, hLimOk, hVCapOk, _⟩
  unfold vkCad3dPromotePolyToPbt at hM; rw [hAux1] at hM; dsimp only at hM
  have hSp := pr_faces_aux_split verts surfs faces loops hes bspNodes pns1 solidId 0 fi
    (faces.length - fi) ls1 initVerts pl1
  rw [show fi + (faces.length - fi) = faces.length by omega, Nat.zero_add, hAux2] at hSp
  dsimp only at hSp
  rw [hSp, pr2_face_unfold hfLt hSidLt hFlpLt hNlpPos hOriNe0 hNoIm] at hM
  by_cases hNheOk : 3 ≤ (loops[(faces[fi]'hfLt).firstLoop]'hFlpLt).nHes ∧
      (loops[(faces[fi]'hfLt).firstLoop]'hFlpLt).nHes ≤ vkCad3dMaxPoly
  · simp only [hNheOk, and_self, ↓reduceIte] at hM
    cases hLv : vkCad3dPromoteLoopVerts verts hes _ vs2
        (loops[(faces[fi]'hfLt).firstLoop]'hFlpLt).firstHe
        (loops[(faces[fi]'hfLt).firstLoop]'hFlpLt).nHes with
    | none => rw [hLv] at hM; cases hM
    | some rv =>
        rcases rv with ⟨lB, vB⟩; rw [hLv] at hM; dsimp only at hM
        cases hRf : vkCad3dPromoteFacesAux _ _ _ _ _ _ _ _ _ _ _ _ _ with
        | none => rw [hRf] at hM; cases hM
        | some rf =>
            rcases rf with ⟨l', v', pl', ps'⟩
            rw [hRf] at hM; simp only [Option.some.injEq] at hM; subst hM
            dsimp only at hLimOk hVCapOk; have hMf := pr_faces_aux_mono hRf
            exact hc (hIff2.mpr ⟨hNheOk.1, hNheOk.2, lB, vB, hLv, by omega, by omega⟩)
  · simp only [hNheOk, ↓reduceIte] at hM; cases hM

private theorem pr2_neg_ok {sf : VkCad3dPolySurfModel}
    (hp0R : vkCad3dInI64 sf.p0) (hp1R : vkCad3dInI64 sf.p1)
    (hp2R : vkCad3dInI64 sf.p2) (hp3R : vkCad3dInI64 sf.p3) (hOriNeg : sf.orient < 0)
    (hN0 : ¬ BitVec.ofInt 64 sf.p0 = (9223372036854775808 : BitVec 64))
    (hN1 : ¬ BitVec.ofInt 64 sf.p1 = (9223372036854775808 : BitVec 64))
    (hN2 : ¬ BitVec.ofInt 64 sf.p2 = (9223372036854775808 : BitVec 64))
    (hN3 : ¬ BitVec.ofInt 64 sf.p3 = (9223372036854775808 : BitVec 64)) :
    let pa := if sf.orient < 0 then -sf.p0 else sf.p0
    let pb := if sf.orient < 0 then -sf.p1 else sf.p1
    let pc := if sf.orient < 0 then -sf.p2 else sf.p2
    let pd := if sf.orient < 0 then -sf.p3 else sf.p3
    (0 : BitVec 64) - BitVec.ofInt 64 sf.p0 = BitVec.ofInt 64 pa ∧
    (0 : BitVec 64) - BitVec.ofInt 64 sf.p1 = BitVec.ofInt 64 pb ∧
    (0 : BitVec 64) - BitVec.ofInt 64 sf.p2 = BitVec.ofInt 64 pc ∧
    (0 : BitVec 64) - BitVec.ofInt 64 sf.p3 = BitVec.ofInt 64 pd ∧
    vkCad3dInI64 pa ∧ vkCad3dInI64 pb ∧ vkCad3dInI64 pc ∧ vkCad3dInI64 pd ∧
    ¬ (sf.orient < 0 ∧ (sf.p0 = -(2 ^ 63 : Int) ∨ sf.p1 = -(2 ^ 63 : Int) ∨
       sf.p2 = -(2 ^ 63 : Int) ∨ sf.p3 = -(2 ^ 63 : Int))) := by
  have hNegIn : ∀ x : Int, vkCad3dInI64 x → x ≠ -(2 ^ 63 : Int) → vkCad3dInI64 (-x) :=
    fun x hx hne => by unfold vkCad3dInI64 at hx ⊢; exact ⟨by omega, by omega⟩
  have hNeg : ∀ x : Int, (0 : BitVec 64) - BitVec.ofInt 64 x = BitVec.ofInt 64 (-x) := fun x => by
    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, vkCad3d_bv64_ofInt_sub, Int.zero_sub]
  have hNe0 : sf.p0 ≠ -(2 ^ 63 : Int) := fun h => hN0 ((pr_pbt_neg_imin _ hp0R).mpr h)
  have hNe1 : sf.p1 ≠ -(2 ^ 63 : Int) := fun h => hN1 ((pr_pbt_neg_imin _ hp1R).mpr h)
  have hNe2 : sf.p2 ≠ -(2 ^ 63 : Int) := fun h => hN2 ((pr_pbt_neg_imin _ hp2R).mpr h)
  have hNe3 : sf.p3 ≠ -(2 ^ 63 : Int) := fun h => hN3 ((pr_pbt_neg_imin _ hp3R).mpr h)
  dsimp only; simp only [hOriNeg, ↓reduceIte]
  exact ⟨hNeg _, hNeg _, hNeg _, hNeg _, hNegIn _ hp0R hNe0, hNegIn _ hp1R hNe1, hNegIn _ hp2R hNe2,
    hNegIn _ hp3R hNe3, fun h => by rcases h.2 with h | h | h | h <;> contradiction⟩

private theorem pr2_loop_ro {bPtr vp hp : BitVec 64} {verts : List VkCad3dPolyVertModel}
    {hes : List VkCad3dPolyHeModel} {P : Mem 64 → Prop} {mR mx : Mem 64}
    (hvNe : vp ≠ 0#64) (hheNe : hp ≠ 0#64)
    (hNv58 : verts.length < 2 ^ 58) (hNh57 : hes.length < 2 ^ 57)
    (lVp : loadVal mR i64 bPtr = some vp) (lHp : loadVal mR i64 (bPtr + 64#64) = some hp)
    (hVertsR : ∀ (i : Nat) (hi : i < verts.length),
      let v := verts[i]'hi
      vkCad3dInI64 v.x ∧ vkCad3dInI64 v.y ∧ vkCad3dInI64 v.z ∧ vkCad3dInI64 v.w ∧
      loadVal mR i64 (vp + BitVec.ofNat 64 (32 * i)) = some (BitVec.ofInt 64 v.x) ∧
      loadVal mR i64 (vp + BitVec.ofNat 64 (32 * i) + 8#64) = some (BitVec.ofInt 64 v.y) ∧
      loadVal mR i64 (vp + BitVec.ofNat 64 (32 * i) + 16#64) = some (BitVec.ofInt 64 v.z) ∧
      loadVal mR i64 (vp + BitVec.ofNat 64 (32 * i) + 24#64) = some (BitVec.ofInt 64 v.w))
    (hHesR : ∀ (i : Nat) (hi : i < hes.length),
      let h := hes[i]'hi
      h.v0 < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
      loadVal mR i64 (hp + BitVec.ofNat 64 (48 * i)) = some (BitVec.ofNat 64 h.v0) ∧
      loadVal mR i64 (hp + BitVec.ofNat 64 (48 * i) + 24#64) = some (BitVec.ofNat 64 h.next))
    (hFrX : (Eq mR ⋆ P) mx) :
    VkCad3dPromoteLoopBufsRoAt bPtr verts hes mx :=
  ⟨vp, hp, hvNe, hheNe, hNv58, hNh57, loadVal_frame hFrX lVp, loadVal_frame hFrX lHp,
   fun i hi => let t := hVertsR i hi; ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1,
     loadVal_frame hFrX t.2.2.2.2.1, loadVal_frame hFrX t.2.2.2.2.2.1,
     loadVal_frame hFrX t.2.2.2.2.2.2.1, loadVal_frame hFrX t.2.2.2.2.2.2.2⟩,
   fun i hi => let t := hHesR i hi; ⟨t.1, t.2.1,
     loadVal_frame hFrX t.2.2.1, loadVal_frame hFrX t.2.2.2⟩⟩

private abbrev Pr2PlRest (outPtr ctxPtr arPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr : BitVec 64)
    (pvCap eCap plCap pnCap ppCap padC padO nplHdr npHdr : Nat)
    (vs : List VkCad3dPbtHomPtModel) (pl1 exPls : List VkCad3dPbtPlaneModel)
    (pns : List VkCad3dPbtBspNodeModel) (pps : List VkCad3dPbtPolyModel) (mR : Mem 64) :
    Mem 64 → Prop :=
  cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
  cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
  cell64 (outPtr + 24#64) (BitVec.ofNat 64 nplHdr) ⋆
  cell64 (outPtr + 32#64) pndPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆
  cell64 (outPtr + 48#64) ppPtr ⋆ cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
  cell64 (outPtr + 64#64) (BitVec.ofNat 64 npHdr) ⋆
  cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆
  cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
  cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
  cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
  cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
  cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆
  VkCad3dPbtHomPtArrayAt vPtr vs ⋆
  VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
  VkCad3dPbtPlaneArrayAt plPtr (pl1 ++ exPls) ⋆
  VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * (pl1.length + exPls.length + 1)))
    (plCap - (pl1.length + exPls.length + 1)) ⋆
  VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
  VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (pnCap - pns.length) ⋆
  VkCad3dPbtPolyArrayAt ppPtr pps ⋆
  VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (ppCap - pps.length) ⋆ Eq mR

private theorem pr2_plane_push_pack {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr : BitVec 64}
    {limCap pvCap eCap plCap pnCap ppCap padC padO nplHdr npHdr : Nat}
    {ls : List Nat} {vs : List VkCad3dPbtHomPtModel} {pl1 exPls : List VkCad3dPbtPlaneModel}
    {pns : List VkCad3dPbtBspNodeModel} {pps : List VkCad3dPbtPolyModel}
    {a b c d : VkCad3dPbtNumModel} {mR mD : Mem 64}
    (hmD : let pPl := plPtr + BitVec.ofNat 64 (128 * (pl1.length + exPls.length))
      (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
       VkCad3dPbtNumAt pPl a ⋆ VkCad3dPbtNumAt (pPl + 32#64) b ⋆
       VkCad3dPbtNumAt (pPl + 64#64) c ⋆ VkCad3dPbtNumAt (pPl + 96#64) d ⋆
       Pr2PlRest outPtr ctxPtr arPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
         pvCap eCap plCap pnCap ppCap padC padO nplHdr npHdr vs pl1 exPls pns pps mR) mD) :
    Pr2RunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO mR ls vs
      (pl1 ++ (exPls ++ [{ a := a, b := b, c := c, d := d }])) pns pps nplHdr npHdr mD := by
  let pPl := plPtr + BitVec.ofNat 64 (128 * (pl1.length + exPls.length))
  let plNew : VkCad3dPbtPlaneModel := { a := a, b := b, c := c, d := d }
  dsimp only [Pr2RunMem, Pr2Core]
  rw [← List.append_assoc, pr_plane_snoc, List.length_append, List.length_append,
    List.length_singleton]
  dsimp only at hmD
  obtain ⟨ma, mb, hu, hdj, hPlAt, hRb⟩ := sep_iff.mp (fperm% hmD :
    ((VkCad3dPbtNumAt pPl a ⋆ VkCad3dPbtNumAt (pPl + 32#64) b ⋆
      VkCad3dPbtNumAt (pPl + 64#64) c ⋆ VkCad3dPbtNumAt (pPl + 96#64) d) ⋆ _) mD)
  have hPlAt' : VkCad3dPbtPlaneAt pPl plNew ma := hPlAt
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hPlAt', hRb⟩
  dsimp only [pPl] at hOut; simp only [List.length_append, Nat.add_assoc] at hOut ⊢; fperm hOut

/-! ## 2. Function `20`: `vkCad3d_promote_poly_to_pbt_wp` -/

/-- 20. `brep_vkcad3d_promote_poly_to_pbt`: exact verified `VkPolyShell`+`Bsp3D`→`PbtArena`. -/
public theorem vkCad3d_promote_poly_to_pbt_wp (Γ : Env)
    (hPush : Γ.Has "brep_vkcad3d_pbt_push_i64" vkCad3dPbtPushI64Spec)
    (hNodes : Γ.Has "brep_vkcad3d_promote_bsp_nodes" vkCad3dPromoteBspNodesSpec)
    (hLoop : Γ.Has "brep_vkcad3d_promote_loop_verts" vkCad3dPromoteLoopVertsSpec) :
    ∀ xs m Q X, vkCad3dPromotePolyToPbtSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_promote_poly_to_pbt.body xs m Q X := by
  dsimp only [brep_vkcad3d_promote_poly_to_pbt, vkCad3dPromotePolyToPbtSpec]
  rintro ⟨inpPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hInNe, hOutNe, hdr, verts, surfs, faces, loops, hes, bspNodes, vCap, sCap, fCap, lCap, hCap,
      solidId, ctxPtr, arPtr, limbsPtr, tmpPtr, vPtr, evalPtr, ptmpPtr, plPtr, pndPtr, ppPtr,
      initLimbs, limCap, initVerts, pvCap, eCap, initPlanes, plCap, pnCap, ppCap, initNp, padC,
      padO, R, hMem, hRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_promote_poly_to_pbt_body
    apply wp_call_of_spec; apply hNodes; dsimp only [vals, Arg.val, vkCad3dPromoteBspNodesSpec]
    refine Or.inl ⟨hNull, ?_⟩
    c0_hfast_nogrp <;> first | exact hQ0 | exact absurd hc (by decide)
  · dsimp only at hInNe hOutNe hMem hRo hQ
    let fullOk := Pr2FullOk hdr verts surfs faces loops hes bspNodes vCap sCap fCap lCap hCap
      solidId initLimbs limCap initVerts pvCap initPlanes plCap pnCap ppCap
    have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
    unfold Func.wp brep_vkcad3d_promote_poly_to_pbt_body
    apply wp_call_of_spec; apply hNodes; dsimp only [vals, Arg.val, vkCad3dPromoteBspNodesSpec]
    refine Or.inr ⟨hInNe, hOutNe, hdr, verts, surfs, faces, loops, hes, bspNodes, vCap, sCap,
      fCap, lCap, hCap, solidId, ctxPtr, arPtr, limbsPtr, tmpPtr, vPtr, evalPtr, ptmpPtr, plPtr,
      pndPtr, ppPtr, initLimbs, limCap, initVerts, pvCap, eCap, initPlanes, plCap, pnCap, ppCap,
      initNp, padC, padO, R, hMem, hRo, fun rc1 m1 hrc1 hIff1 hOk1 hErr1 => ?_⟩
    c0_hfast_nogrp
    · exact hHold.val rc1 m1 hrc1
        ⟨fun h => absurd h hc, fun hF => absurd hF (pr2_nodes_err_not_ok hc hIff1)⟩
        (fun h => absurd h hc) (fun _ => hErr1 hc)
    obtain ⟨hBaseOk, _, _, _, _, _, _⟩ := hIff1.mp hc
    obtain ⟨ls1, pl1, pns1, hAux1, hm1St⟩ := hOk1 hc
    have hPns1L : pns1.length = bspNodes.length := (pr_nodes_aux_mono hAux1).2.2
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp hm1St
    rcases hRo mR emp (by fperm hRm) with ⟨hPtr, bPtr, bnPtr, vp, sp, fp, lp, hp,
      hhNe, hbNe, hbnNe, hvNe, hsNe, hfNe, hlNe, hheNe, hVlen, hSlen, hFlen, hLlen, hHlen,
      hvC64, hsC64, hfC64, hlC64, hhC64, hNv58, hNs57, hNf58, hNl58, hNh57, hNn57, hSid64,
      lHptr, lBptr, lBnptr, lNn, lSid, lNv, lNs, lNf, lNl, lNh,
      lVp, lVc, lSp, lSc, lFp, lFc, lLp, lLc, lHp, lHc,
      hVertsR, hSurfsR, hFacesR, hLoopsR, hHesR, hBspR⟩
    rcases hWm with ⟨hvPNe, hctxNe, harNe, hplNe, hpndNe, hppNe, hiVle, hvCap56, heCap64, hPl1Le,
      hplCap56, _, hpnCap57, _, hppCap57, hiNp64, hpadC64, hpadO64, hOutC⟩
    have hNnMax := hBaseOk.2.1; have hNfMax : faces.length ≤ vkCad3dMaxPoly := by
      rw [hFlen]; exact hBaseOk.2.2.2.1
    have hPnFit := hBaseOk.2.2.2.2.2.2.2.2.2.2.1
    have hPpFit : faces.length ≤ ppCap := by rw [hFlen]; exact hBaseOk.2.2.2.2.2.2.2.2.2.2.2
    have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
    have hNs64 : surfs.length < 2 ^ 64 := by rw [hSlen]; exact Nat.lt_trans hNs57 (by decide)
    have hNl64 : loops.length < 2 ^ 64 := by rw [hLlen]; exact Nat.lt_trans hNl58 (by decide)
    have hPlCap64 : plCap < 2 ^ 64 := Nat.lt_trans hplCap56 (by decide)
    have hNpl1 := vkCad3d_bv64_ofNat_toNat (by omega : pl1.length < 2 ^ 64)
    let RM := Pr2RunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr
      ppPtr limCap pvCap eCap plCap pnCap ppCap padC padO mR
    have hm1 : RM ls1 initVerts pl1 pns1 [] pl1.length initNp m1 := by
      dsimp only [RM, Pr2RunMem, Pr2Core]; fperm (sep_iff.mpr ⟨mW, mR, huW, hdjW, hOutC, rfl⟩)
    have hFail := pr2_fail_of_hold (pl1 := pl1) (fullOk := fullOk) hvPNe hctxNe harNe hplNe hpndNe
      hppNe hvCap56 heCap64 hPl1Le hplCap56 hpnCap57 hppCap57 hiNp64 hpadC64 hpadO64 hRm hHold
    have hFrInit := (fperm% hm1 : (Eq mR ⋆ _) m1)
    clear hNodes hMem hRo hrc1 hIff1 hOk1 hErr1 hc hm1St hOutC
    apply vkCad3d_wp_load64 (loadVal_cell64 (fperm% hm1 : (cell64 outPtr _ ⋆ _) m1))
    p2_l64 (loadVal_frame hFrInit lHptr); p2_l64 (loadVal_frame hFrInit lBptr)
    p2_l64 (loadVal_frame hFrInit lNn); apply vkCad3d_wp_load64 (loadVal_frame hFrInit lNf)
    p2_l64 (loadVal_frame hFrInit lNv); p2_l64 (loadVal_frame hFrInit lNs)
    p2_l64 (loadVal_frame hFrInit lNl); apply vkCad3d_wp_load64 (loadVal_frame hFrInit lNh)
    p2_l64 (loadVal_cell64 (fperm% hm1 : (cell64 ctxPtr _ ⋆ _) m1))
    p2_l64 (loadVal_cell64 (fperm% hm1 : (cell64 (outPtr + 8#64) _ ⋆ _) m1))
    p2_l64 (loadVal_cell64 (fperm% hm1 : (cell64 (outPtr + 32#64) _ ⋆ _) m1))
    p2_l64 (loadVal_cell64 (fperm% hm1 : (cell64 (outPtr + 24#64) _ ⋆ _) m1))
    floop_inv
      (inv := fun (npl2, f, ()) ml2 => f.toNat ≤ faces.length ∧
        ∃ ls2 vs2 exPls2 pps2,
          vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
            ls1 initVerts pl1 0 f.toNat = some (ls2, vs2, pl1 ++ exPls2, pps2) ∧
          npl2.toNat = pl1.length + exPls2.length ∧ pl1.length + exPls2.length ≤ plCap ∧
          vs2.length ≤ pvCap ∧ pps2.length = f.toNat ∧
          RM ls2 vs2 (pl1 ++ exPls2) pns1 pps2 pl1.length initNp ml2)
      (μ := fun (_, f, ()) => faces.length - f.toNat)
    · fjump; refine ⟨Nat.zero_le _, ls1, initVerts, [], [], by simp [vkCad3dPromoteFacesAux],
        by simp [hNpl1], by simp [hPl1Le], hiVle, rfl, by simpa using hm1⟩
    · rename_i ml2 ih2 hfLe ls2 vs2 exPls2 pps2 hAux2 hNpl2 hPl2Le hVs2Le hPps2L hm2; c0_hfast_nogrp
      · have hfLt : f.toNat < faces.length := by omega
        have hf1 := vkCad3d_bv64_add1_toNat (x := f) (by unfold vkCad3dMaxPoly at hNfMax; omega)
        let fc := faces[f.toNat]'hfLt; have hFr2 := (fperm% hm2 : (Eq mR ⋆ _) ml2)
        obtain ⟨hfsid64, hfflp64, hfnlp64, lfsid, lfflp, lfnlp⟩ := hFacesR f.toNat hfLt
        rw [← vkCad3d_bv64_mul_off fp f 32] at lfsid lfflp lfnlp
        have hAux2Split := pr_faces_aux_split verts surfs faces loops hes bspNodes pns1 solidId
          0 f.toNat (faces.length - f.toNat) ls1 initVerts pl1
        rw [show f.toNat + (faces.length - f.toNat) = faces.length by omega, Nat.zero_add, hAux2]
          at hAux2Split; dsimp only at hAux2Split
        have hRemS : faces.length - f.toNat = (faces.length - (f.toNat + 1)) + 1 := by omega
        have hFaceBad : (vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pns1 solidId
            ls2 vs2 (pl1 ++ exPls2) f.toNat (faces.length - f.toNat) = none) → ¬ fullOk :=
          fun hNone h => by
            rcases h.2 with ⟨res, hM, _⟩; unfold vkCad3dPromotePolyToPbt at hM
            rw [hAux1] at hM; dsimp only at hM; rw [hAux2Split, hNone] at hM; cases hM
        p2_l64 (loadVal_frame hFr2 lFp); p2_l64 (loadVal_frame hFr2 lfsid)
        p2_l64 (loadVal_frame hFr2 lFp); p2_l64 (loadVal_frame hFr2 lfflp)
        · exact hFail.val 6#64 ls2 vs2 exPls2 pns1 pps2 ml2 (Or.inr rfl) (hFaceBad (by
            rw [hRemS]; unfold vkCad3dPromoteFacesAux; rw [pr_getD_eq hfLt]
            have hBad : ¬ (faces[f.toNat]'hfLt).surfId < surfs.length := by
              rw [Nat.mod_eq_of_lt hfsid64, ← hSlen, Nat.mod_eq_of_lt hNs64] at hc; omega
            simp only [hBad, false_and, ↓reduceIte])) hVs2Le hPl2Le (by omega) (by omega) hm2
        · exact hFail.val 6#64 ls2 vs2 exPls2 pns1 pps2 ml2 (Or.inr rfl) (hFaceBad (by
            rw [hRemS]; unfold vkCad3dPromoteFacesAux; rw [pr_getD_eq hfLt]
            have hBad : ¬ (faces[f.toNat]'hfLt).firstLoop < loops.length := by
              rw [Nat.mod_eq_of_lt hfflp64, ← hLlen, Nat.mod_eq_of_lt hNl64] at hc; omega
            simp only [hBad, false_and, and_false, ↓reduceIte]))
            hVs2Le hPl2Le (by omega) (by omega) hm2
        p2_l64 (loadVal_frame hFr2 lFp); p2_l64 (loadVal_frame hFr2 lfnlp)
        · exact hFail.val 6#64 ls2 vs2 exPls2 pns1 pps2 ml2 (Or.inr rfl) (hFaceBad (by
            rw [hRemS]; unfold vkCad3dPromoteFacesAux; rw [pr_getD_eq hfLt]
            have h0 : (faces[f.toNat]'hfLt).nLoops = 0 := by
              have := congrArg BitVec.toNat hc
              rw [vkCad3d_bv64_ofNat_toNat hfnlp64, h0N] at this; exact this
            simp only [h0, Nat.lt_irrefl, and_false, ↓reduceIte]))
            hVs2Le hPl2Le (by omega) (by omega) hm2
        rename_i hSidLt0 hFlpLt0
        have hSidLt : fc.surfId < surfs.length := by
          dsimp only [fc]; rw [Nat.mod_eq_of_lt hfsid64, ← hSlen, Nat.mod_eq_of_lt hNs64] at hSidLt0
          omega
        have hFlpLt : fc.firstLoop < loops.length := by
          dsimp only [fc]; rw [Nat.mod_eq_of_lt hfflp64, ← hLlen, Nat.mod_eq_of_lt hNl64] at hFlpLt0
          omega
        have hNlpPos : 0 < fc.nLoops := Nat.pos_of_ne_zero fun h0 => hc (by rw [h0]; rfl)
        let sf := surfs[fc.surfId]'hSidLt
        obtain ⟨hp0R, hp1R, hp2R, hp3R, horiR, lp0, lp1, lp2, lp3, lori⟩ := hSurfsR fc.surfId hSidLt
        rw [← show sp + BitVec.ofNat 64 fc.surfId * 64#64 = sp + BitVec.ofNat 64 (64 * fc.surfId)
          by rw [vkCad3d_bv64_mul_off, vkCad3d_bv64_ofNat_toNat hfsid64]] at lp0 lp1 lp2 lp3 lori
        p2_l64 (loadVal_frame hFr2 lSp); p2_l64 (loadVal_frame hFr2 lp0)
        p2_l64 (loadVal_frame hFr2 lSp); p2_l64 (loadVal_frame hFr2 lp1)
        p2_l64 (loadVal_frame hFr2 lSp); p2_l64 (loadVal_frame hFr2 lp2)
        p2_l64 (loadVal_frame hFr2 lSp); p2_l64 (loadVal_frame hFr2 lp3)
        p2_l64 (loadVal_frame hFr2 lSp); p2_l64 (loadVal_frame hFr2 lori)
        · have hOri0 := (vkCad3d_bv64_ofInt_eq_iff horiR h0R).mp hc
          exact hFail.val 6#64 ls2 vs2 exPls2 pns1 pps2 ml2 (Or.inr rfl) (hFaceBad (by
            rw [hRemS]; unfold vkCad3dPromoteFacesAux; rw [pr_getD_eq hfLt]; dsimp only
            dsimp only [fc, sf] at hSidLt hFlpLt hNlpPos hOri0 ⊢; rw [pr_getD_eq hSidLt]
            simp only [hSidLt, hFlpLt, hNlpPos, hOri0, true_or, and_self, ↓reduceIte]))
            hVs2Le hPl2Le (by omega) (by omega) hm2
        have hOriNe0 : sf.orient ≠ 0 := fun h0 => hc ((vkCad3d_bv64_ofInt_eq_iff horiR h0R).mpr h0)
        let pa := if sf.orient < 0 then -sf.p0 else sf.p0
        let pb := if sf.orient < 0 then -sf.p1 else sf.p1
        let pc := if sf.orient < 0 then -sf.p2 else sf.p2
        let pd := if sf.orient < 0 then -sf.p3 else sf.p3
        apply wp_join_group (ts := [i64, i64, i64, i64]) (P := fun (aB, bB, cB, dB, ()) ml =>
          ml2 = ml ∧ aB = BitVec.ofInt 64 pa ∧ bB = BitVec.ofInt 64 pb ∧
          cB = BitVec.ofInt 64 pc ∧ dB = BitVec.ofInt 64 pd ∧
          vkCad3dInI64 pa ∧ vkCad3dInI64 pb ∧ vkCad3dInI64 pc ∧ vkCad3dInI64 pd ∧
          ¬ (sf.orient < 0 ∧ (sf.p0 = -(2 ^ 63 : Int) ∨ sf.p1 = -(2 ^ 63 : Int) ∨
             sf.p2 = -(2 ^ 63 : Int) ∨ sf.p3 = -(2 ^ 63 : Int))))
        · rintro _Jneg ⟨_, _, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl, rfl, hpaR, hpbR, hpcR, hpdR, hNoIm⟩
          dsimp only [Blocks.get_here]; c0_hfast_nogrp
          floop_inv
            (inv := fun (pidBv, j, ()) mlJ => mlJ = ml2 ∧ j.toNat ≤ bspNodes.length ∧
              ((j.toNat = bspNodes.length ∧
                match vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length with
                | some id => pidBv = BitVec.ofNat 64 id ∧ id < 2 ^ 64
                | none => pidBv = npl2) ∨
               (pidBv = npl2 ∧
                vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length =
                  vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd (bspNodes.length - j.toNat))))
            (μ := fun (_, j, ()) => bspNodes.length - j.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, Or.inr ⟨rfl, by simp⟩⟩
          · rename_i ihJ hjLe hInvJ; c0_hfast_nogrp
            · have hjLt : j.toNat < bspNodes.length := by omega
              have hj1 := vkCad3d_bv64_add1_toNat (x := j)
                (by unfold vkCad3dMaxPoly at hNnMax; omega)
              have hInvR := hInvJ.resolve_left (fun h => by omega)
              let bnj := bspNodes[j.toNat]'hjLt
              obtain ⟨hjaR, hjbR, hjcR, hjdR, hjlf64, _, _, _,
                lja, ljb, ljc, ljd, ljlf, _, _, _⟩ := hBspR j.toNat hjLt
              rw [← vkCad3d_bv64_mul_off bnPtr j 64] at lja ljb ljc ljd ljlf
              have hStepF := pr_findPlane_step (bspNodes := bspNodes) (pbtNodes := pns1)
                (pa := pa) (pb := pb) (pc := pc) (pd := pd) hjLt
              apply wp_join_group (ts := [i64, i64]) (P := fun (pN, jN, ()) mlN =>
                mlN = ml2 ∧ jN.toNat ≤ bspNodes.length ∧
                bspNodes.length - jN.toNat < bspNodes.length - j.toNat ∧
                ((jN.toNat = bspNodes.length ∧
                  match vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length with
                  | some id => pN = BitVec.ofNat 64 id ∧ id < 2 ^ 64
                  | none => pN = npl2) ∨
                 (pN = npl2 ∧
                  vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length =
                    vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd (bspNodes.length - jN.toNat))))
              · rintro _Jsr ⟨_, _, ⟨⟩⟩ _ ⟨rfl, hLe', hDec, hInv'⟩
                dsimp only [Blocks.get_here]; c0_hfast_nogrp; exact ihJ _ _ hDec ⟨rfl, hLe', hInv'⟩
              · intro _Jsr hJsr
                apply wp_join_group (ts := []) (P := fun () ml => ml = ml2 ∧
                  ¬ (bnj.isLeaf = 0 ∧ bnj.a = pa ∧ bnj.b = pb ∧ bnj.c = pc ∧ bnj.d = pd))
                · rintro _Jmiss ⟨⟩ _ ⟨rfl, hMiss⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  apply hJsr; refine ⟨rfl, by omega, by omega, Or.inr ⟨hInvR.1, by
                    rw [hInvR.2, hStepF, hj1]; dsimp only [bnj] at hMiss
                    simp only [hMiss, ↓reduceIte]⟩⟩
                · intro _Jmiss hJmiss; c0_hfast_nogrp
                  p2_l64 (loadVal_frame hFr2 lBnptr); p2_l64 (loadVal_frame hFr2 ljlf)
                  · have hLf0 : bnj.isLeaf = 0 := by
                      have := congrArg BitVec.toNat hc
                      rw [vkCad3d_bv64_ofNat_toNat hjlf64, h0N] at this; exact this
                    p2_l64 (loadVal_frame hFr2 lBnptr); p2_l64 (loadVal_frame hFr2 lja)
                    · have hEqA := (vkCad3d_bv64_ofInt_eq_iff hjaR hpaR).mp hc
                      p2_l64 (loadVal_frame hFr2 lBnptr); p2_l64 (loadVal_frame hFr2 ljb)
                      · have hEqB := (vkCad3d_bv64_ofInt_eq_iff hjbR hpbR).mp hc
                        p2_l64 (loadVal_frame hFr2 lBnptr); p2_l64 (loadVal_frame hFr2 ljc)
                        · have hEqC := (vkCad3d_bv64_ofInt_eq_iff hjcR hpcR).mp hc
                          p2_l64 (loadVal_frame hFr2 lBnptr); p2_l64 (loadVal_frame hFr2 ljd)
                          · have hEqD := (vkCad3d_bv64_ofInt_eq_iff hjdR hpdR).mp hc
                            have hLPid := pr_pbtNode_load_planeId (j := j.toNat) (by omega)
                              (fperm% hm2 : (VkCad3dPbtBspNodeArrayAt pndPtr pns1 ⋆ _) ml2)
                            rw [← vkCad3d_bv64_mul_off pndPtr j 64] at hLPid; p2_l64 hLPid
                            have hFound : vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd
                                bspNodes.length = some (pns1[j.toNat]'(by omega)).planeId := by
                              rw [hInvR.2, hStepF]; dsimp only [bnj] at hLf0 hEqA hEqB hEqC hEqD
                              simp only [hLf0, hEqA, hEqB, hEqC, hEqD, and_self, ↓reduceIte,
                                pr_getD_eq (by omega : j.toNat < pns1.length)]
                            have hPid64 := pr_pbtNode_planeId_lt (j := j.toNat) (by omega)
                              (fperm% hm2 : (VkCad3dPbtBspNodeArrayAt pndPtr pns1 ⋆ _) ml2)
                            have hNnN := vkCad3d_bv64_ofNat_toNat
                              (Nat.lt_trans hNn57 (by decide) : bspNodes.length < 2 ^ 64)
                            exact hJsr _ _ ⟨rfl, by rw [hNnN]; exact Nat.le_refl _,
                              by rw [hNnN]; omega,
                              Or.inl ⟨hNnN, by rw [hFound]; exact ⟨rfl, hPid64⟩⟩⟩
                          · exact hJmiss _ _ ⟨rfl, fun h =>
                              hc ((vkCad3d_bv64_ofInt_eq_iff hjdR hpdR).mpr h.2.2.2.2)⟩
                        · exact hJmiss _ _ ⟨rfl, fun h =>
                            hc ((vkCad3d_bv64_ofInt_eq_iff hjcR hpcR).mpr h.2.2.2.1)⟩
                      · exact hJmiss _ _ ⟨rfl, fun h =>
                          hc ((vkCad3d_bv64_ofInt_eq_iff hjbR hpbR).mpr h.2.2.1)⟩
                    · exact hJmiss _ _ ⟨rfl, fun h =>
                        hc ((vkCad3d_bv64_ofInt_eq_iff hjaR hpaR).mpr h.2.1)⟩
                  · exact hJmiss _ _ ⟨rfl, fun h => hc (by rw [h.1]; rfl)⟩
            · have hjEq : j.toNat = bspNodes.length := by omega
              have hFindMatch : match vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd
                  bspNodes.length with
                  | some id => pidBv = BitVec.ofNat 64 id ∧ id < 2 ^ 64
                  | none => pidBv = npl2 := by
                rcases hInvJ with ⟨_, hM⟩ | ⟨hP, hF⟩
                · exact hM
                · rw [hjEq, Nat.sub_self, vkCad3dFindPlaneInBsp] at hF; rw [hF]; exact hP
              let plTrip := pr2PlTrip bspNodes pns1 ls2 pl1 exPls2 pa pb pc pd
              apply wp_join_group (ts := [i64]) (P := fun (nplA, ()) mlA =>
                nplA.toNat = pl1.length + plTrip.2.2.length ∧
                pl1.length + plTrip.2.2.length ≤ plCap ∧
                pidBv = BitVec.ofNat 64 plTrip.1 ∧ plTrip.1 < 2 ^ 64 ∧
                RM plTrip.2.1 vs2 (pl1 ++ plTrip.2.2) pns1 pps2 pl1.length initNp mlA)
              · rintro _Jpl ⟨nplA, ⟨⟩⟩ mlA ⟨hNplA, hPlALe, hPidEq, hPid64, hmA⟩
                dsimp only [Blocks.get_here]; c0_hfast_nogrp
                have hFrA := (fperm% hmA : (Eq mR ⋆ _) mlA)
                let lpM := loops[fc.firstLoop]'hFlpLt
                obtain ⟨hFhe64, hNhe64, lFhe, lNhe⟩ := hLoopsR fc.firstLoop hFlpLt
                rw [← show lp + BitVec.ofNat 64 fc.firstLoop * 32#64 =
                  lp + BitVec.ofNat 64 (32 * fc.firstLoop) by
                    rw [vkCad3d_bv64_mul_off, vkCad3d_bv64_ofNat_toNat hfflp64]] at lFhe lNhe
                have lCtxVlA := loadVal_cell64 (fperm% hmA : (cell64 (ctxPtr + 16#64) _ ⋆ _) mlA)
                p2_l64 (loadVal_frame hFrA lLp); p2_l64 (loadVal_frame hFrA lNhe)
                p2_l64 (loadVal_frame hFrA lLp); p2_l64 (loadVal_frame hFrA lFhe); p2_l64 lCtxVlA
                apply wp_call_of_spec; apply hLoop
                dsimp only [vals, Arg.val, vkCad3dPromoteLoopVertsSpec]
                refine ⟨verts, hes, arPtr, limbsPtr, tmpPtr, vPtr, plTrip.2.1, limCap, vs2, pvCap,
                  _, by rw [← hVlen, vkCad3d_bv64_ofNat_toNat (by rw [hVlen]; omega)],
                  by rw [← hHlen, vkCad3d_bv64_ofNat_toNat (by rw [hHlen]; omega)], hVs2Le, hvCap56,
                  by dsimp only [RM, Pr2RunMem, Pr2Core] at hmA; fperm hmA,
                  fun _ _ hPx => by
                    exact pr2_loop_ro hvNe hheNe (by rw [hVlen]; exact hNv58)
                      (by rw [hHlen]; exact hNh57) lVp lHp hVertsR hHesR
                      (fperm% hPx : (Eq mR ⋆ _) _),
                  fun rc2 mlK hrc2 hIff2 hOk2 hBad2 => ?_⟩
                rw [vkCad3d_bv64_ofNat_toNat hNhe64, vkCad3d_bv64_ofNat_toNat hFhe64] at hIff2 hOk2
                c0_hfast_nogrp
                · obtain ⟨ls', vs', hVs'Le, hmBad⟩ := hBad2 hc
                  exact hFail.val rc2 ls' vs' plTrip.2.2 pns1 pps2 mlK
                    (hrc2.resolve_left fun h => absurd h hc)
                    (pr2_loop_bad_not_ok hfLt hSidLt hFlpLt hNlpPos hOriNe0 hNoIm hAux1 hAux2 hc
                      hIff2) hVs'Le hPlALe (by omega) (by omega)
                    (by dsimp only [RM, Pr2RunMem, Pr2Core]; fperm hmBad)
                · obtain ⟨hNhe3, hNheMax, _, _, hLv', _, hVLe'⟩ := hIff2.mp hc
                  obtain ⟨lsK, vsK, hLvEq, hmK0⟩ := hOk2 hc
                  have hVsKLe : vsK.length ≤ pvCap := by
                    rw [hLvEq] at hLv'; cases hLv'; exact hVLe'
                  have hmK : RM lsK vsK (pl1 ++ plTrip.2.2) pns1 pps2 pl1.length initNp mlK := by
                    dsimp only [RM, Pr2RunMem, Pr2Core]; fperm hmK0
                  dsimp only [RM, Pr2RunMem, Pr2Core] at hmK
                  let poNew : VkCad3dPbtPolyModel :=
                    { planeId := plTrip.1, vStart := vs2.length, vCount := lpM.nHes,
                      srcSolid := solidId, faceId := f.toNat, flipped := 0 }
                  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, hP0⟩, ⟨_, hP1⟩, ⟨_, hP2⟩,
                    ⟨_, hP3⟩, ⟨_, hP4⟩, ⟨_, hP5⟩, ⟨_, hP6⟩, hmPo⟩ :=
                    pr_pbtPoly_write_at (ppPtr := ppPtr) (idxBv := f) (acc := pps2) (cap := ppCap)
                      poNew (by omega) (by omega) ⟨hPid64, by dsimp only [poNew]; omega,
                       by dsimp only [poNew]; unfold vkCad3dMaxPoly at hNheMax; omega, hSid64,
                       by dsimp only [poNew]; omega, by dsimp only [poNew]; omega⟩
                      (by fperm hmK)
                  have lPp := fun {m'} {P} (h : (cell64 (outPtr + 48#64) ppPtr ⋆ P) m') =>
                    loadVal_cell64 h
                  p2_l64 (lPp (fperm% hmK)); rw [hPidEq]; p2_s64 s0
                  p2_l64 (lPp (fperm% hP0)); p2_s64 s1; p2_l64 (lPp (fperm% hP1)); p2_s64 s2
                  p2_l64 (lPp (fperm% hP2))
                  p2_l64 (loadVal_frame (fperm% hP2 : (Eq mR ⋆ _) _) lSid); p2_s64 s3
                  p2_l64 (lPp (fperm% hP3))
                  have hfe : BitVec.ofNat 64 poNew.faceId = f :=
                    BitVec.eq_of_toNat_eq (vkCad3d_bv64_ofNat_toNat f.isLt)
                  rw [hfe] at hP4 s5 hP5 s6 hP6 s7 hmPo; p2_s64 s4
                  p2_l64 (lPp (fperm% hP4)); p2_s64a s5; p2_l64 (lPp (fperm% hP5)); p2_s64a s6
                  p2_l64 (lPp (fperm% hP6)); p2_s64a s7
                  apply ih2 (nplA, f + 1, ()) _ (by dsimp only; rw [hf1]; omega); dsimp only
                  rw [hf1]
                  refine ⟨by omega, lsK, vsK, plTrip.2.2, pps2 ++ [poNew],
                    pr2_step1_eq hfLt hSidLt hFlpLt hNlpPos hOriNe0 hNoIm hAux2 hNhe3 hNheMax hLvEq,
                    hNplA, hPlALe, hVsKLe, by simp [hPps2L], ?_⟩
                  dsimp only [RM, Pr2RunMem, Pr2Core, Arg.val]
                  simp only [List.length_append, List.length_singleton] at hmPo ⊢; fperm hmPo
              · intro _Jpl hJpl; c0_hfast_nogrp
                · have hNone : vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length =
                      none := by
                    cases hF : vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length with
                    | none => rfl
                    | some id =>
                        rw [hF] at hFindMatch; have hLt := pr2_find_plane_lt hAux1 hF
                        have hEq := congrArg BitVec.toNat (hFindMatch.1.symm.trans hc)
                        rw [vkCad3d_bv64_ofNat_toNat hFindMatch.2] at hEq; omega
                  p2_l64 (loadVal_cell64 (fperm% hm2 : (cell64 (outPtr + 16#64) _ ⋆ _) ml2))
                  · exact hFail.val 5#64 ls2 vs2 exPls2 pns1 pps2 ml2 (Or.inl rfl)
                      (pr2_pl_none_not_ok hfLt hSidLt hFlpLt hNlpPos hOriNe0 hNoIm hAux1 hAux2
                        hNone (Or.inl (by rw [Nat.mod_eq_of_lt hPlCap64] at hc; omega)))
                      hVs2Le hPl2Le (by omega) (by omega) hm2
                  have hPlLt : pl1.length + exPls2.length < plCap := by
                    rw [Nat.mod_eq_of_lt hPlCap64] at hc; omega
                  have hNpl2_add := vkCad3d_bv64_add1_toNat (x := npl2) (by omega)
                  let pPl := plPtr + BitVec.ofNat 64 (128 * (pl1.length + exPls2.length))
                  have hPlAddr : plPtr + npl2 * 128 = pPl := by
                    rw [show (128 : BitVec 64) = 128#64 from rfl, vkCad3d_bv64_mul_off, hNpl2]
                  let Ppl := Pr2PlRest outPtr ctxPtr arPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
                    pvCap eCap plCap pnCap ppCap padC padO pl1.length initNp
                    vs2 pl1 exPls2 pns1 pps2 mR
                  have hmUn : (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls2 limCap ⋆
                      VkCad3dWord64Slots pPl 4 ⋆ VkCad3dWord64Slots (pPl + 32#64) 4 ⋆
                      VkCad3dWord64Slots (pPl + 64#64) 4 ⋆ VkCad3dWord64Slots (pPl + 96#64) 4 ⋆
                      Ppl) ml2 := by
                    dsimp only [RM, Pr2RunMem, Pr2Core, Ppl, Pr2PlRest] at hm2 ⊢
                    rw [List.length_append, pr_plane_slots_uncons hPlLt] at hm2; fperm hm2
                  let pA := vkCad3dPbtPushI64 ls2 pa; let pB := vkCad3dPbtPushI64 pA.1 pb
                  let pC := vkCad3dPbtPushI64 pB.1 pc; let pD := vkCad3dPbtPushI64 pC.1 pd
                  let plNew : VkCad3dPbtPlaneModel := { a := pA.2, b := pB.2, c := pC.2, d := pD.2 }
                  have hMonoAD : pA.1.length ≤ pD.1.length ∧ pB.1.length ≤ pD.1.length ∧
                      pC.1.length ≤ pD.1.length := by
                    have := pr_pbt_push_len_le pA.1 pb; have := pr_pbt_push_len_le pB.1 pc
                    have := pr_pbt_push_len_le pC.1 pd
                    dsimp only [pB, pC, pD] at *; exact ⟨by omega, by omega, by omega⟩
                  have hF2 := fun {ls' : List Nat} {mx} (hLt : limCap < pD.1.length)
                      (hW : (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls' limCap ⋆
                        VkCad3dWord64Slots pPl 4 ⋆ VkCad3dWord64Slots (pPl + 32#64) 4 ⋆
                        VkCad3dWord64Slots (pPl + 64#64) 4 ⋆ VkCad3dWord64Slots (pPl + 96#64) 4 ⋆
                        Ppl) mx) =>
                    hFail.val 5#64 ls' vs2 exPls2 pns1 pps2 mx (Or.inl rfl)
                      (pr2_pl_none_not_ok hfLt hSidLt hFlpLt hNlpPos hOriNe0 hNoIm hAux1 hAux2
                        hNone (Or.inr hLt)) hVs2Le hPl2Le (by omega) (by omega)
                      (by dsimp only [RM, Pr2RunMem, Pr2Core, Ppl, Pr2PlRest] at hW ⊢
                          rw [List.length_append, pr_plane_slots_uncons hPlLt]; fperm hW)
                  have hWk := fun (p1 : BitVec 64) {m1} {n1} {R1}
                      (h : (VkCad3dPbtNumAt p1 n1 ⋆ R1) m1) => pr2_pbtNum_weaken h
                  rw [hPlAddr]; apply wp_call_of_spec; apply hPush
                  dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
                  refine ⟨limbsPtr, tmpPtr, ls2, limCap, _, fperm% hmUn,
                    fun _ mA _ hIffA hOkA hBadA => ?_⟩
                  rw [vkCad3d_bv64_ofInt_toInt hpaR] at hIffA hOkA; c0_hfast_nogrp
                  · rw [hBadA hc]
                    exact hF2 (by have := mt hIffA.mpr hc; dsimp only [pA] at *; omega) hmUn
                  have hmA := hOkA hc; rw [hPlAddr]; apply wp_call_of_spec; apply hPush
                  dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
                  refine ⟨limbsPtr, tmpPtr, pA.1, limCap, _, fperm% hmA,
                    fun _ mB _ hIffB hOkB hBadB => ?_⟩
                  rw [vkCad3d_bv64_ofInt_toInt hpbR] at hIffB hOkB; c0_hfast_nogrp
                  · rw [hBadB hc]; have t1 := hWk pPl (fperm% hmA)
                    exact hF2 (by have := mt hIffB.mpr hc; dsimp only [pB] at *; omega)
                      (by fperm t1)
                  have hmB := hOkB hc; rw [hPlAddr]; apply wp_call_of_spec; apply hPush
                  dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
                  refine ⟨limbsPtr, tmpPtr, pB.1, limCap, _, fperm% hmB,
                    fun _ mC _ hIffC hOkC hBadC => ?_⟩
                  rw [vkCad3d_bv64_ofInt_toInt hpcR] at hIffC hOkC; c0_hfast_nogrp
                  · rw [hBadC hc]; have t2 := hWk (pPl + 32#64) (fperm% (hWk pPl (fperm% hmB)))
                    exact hF2 (by have := mt hIffC.mpr hc; dsimp only [pC] at *; omega)
                      (by fperm t2)
                  have hmC := hOkC hc; rw [hPlAddr]; apply wp_call_of_spec; apply hPush
                  dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
                  refine ⟨limbsPtr, tmpPtr, pC.1, limCap, _, fperm% hmC,
                    fun _ mD _ hIffD hOkD hBadD => ?_⟩
                  rw [vkCad3d_bv64_ofInt_toInt hpdR] at hIffD hOkD; c0_hfast_nogrp
                  · rw [hBadD hc]
                    have t3 := hWk (pPl + 64#64) (fperm% (hWk (pPl + 32#64)
                      (fperm% (hWk pPl (fperm% hmC)))))
                    exact hF2 (by have := mt hIffD.mpr hc; dsimp only [pD] at *; omega)
                      (by fperm t3)
                  have hmD := hOkD hc; apply hJpl
                  rw [show plTrip = (pl1.length + exPls2.length, pD.1, exPls2 ++ [plNew]) by
                    dsimp only [plTrip, pr2PlTrip]; rw [hNone]]
                  exact ⟨by rw [hNpl2_add, hNpl2]; simp; omega, by simp; omega,
                    BitVec.eq_of_toNat_eq (by rw [hNone] at hFindMatch; rw [hFindMatch, hNpl2,
                      vkCad3d_bv64_ofNat_toNat (by omega)]),
                    by omega, pr2_plane_push_pack (by dsimp only; fperm hmD)⟩
                · cases hF : vkCad3dFindPlaneInBsp bspNodes pns1 pa pb pc pd bspNodes.length with
                  | none => rw [hF] at hFindMatch; exact absurd hFindMatch hc
                  | some id =>
                      rw [hF] at hFindMatch; apply hJpl; dsimp only [plTrip, pr2PlTrip]; rw [hF]
                      exact ⟨hNpl2, hPl2Le, hFindMatch.1, hFindMatch.2, hm2⟩
        · intro _Jneg hJneg
          have hImF := fun (hOrN : sf.orient < 0) (hOr : sf.p0 = -(2 ^ 63 : Int) ∨
              sf.p1 = -(2 ^ 63 : Int) ∨ sf.p2 = -(2 ^ 63 : Int) ∨ sf.p3 = -(2 ^ 63 : Int)) =>
            hFail.val 6#64 ls2 vs2 exPls2 pns1 pps2 ml2 (Or.inr rfl) (hFaceBad (by
              rw [hRemS]; unfold vkCad3dPromoteFacesAux; rw [pr_getD_eq hfLt]; dsimp only
              dsimp only [fc, sf] at hSidLt hFlpLt hNlpPos hOrN hOr ⊢; rw [pr_getD_eq hSidLt]
              simp only [hSidLt, hFlpLt, hNlpPos, hOrN, hOr, or_true, and_self,
                ↓reduceIte])) hVs2Le hPl2Le (by omega) (by omega) hm2
          c0_hfast_nogrp
          · rename_i hN; exact hImF ((vkCad3d_bv64_slt_iff horiR h0R).mp hN)
              (Or.inl ((pr_pbt_neg_imin sf.p0 hp0R).mp hc))
          · rename_i hN _; exact hImF ((vkCad3d_bv64_slt_iff horiR h0R).mp hN)
              (Or.inr (Or.inl ((pr_pbt_neg_imin sf.p1 hp1R).mp hc)))
          · rename_i hN _ _; exact hImF ((vkCad3d_bv64_slt_iff horiR h0R).mp hN)
              (Or.inr (Or.inr (Or.inl ((pr_pbt_neg_imin sf.p2 hp2R).mp hc))))
          · rename_i hN _ _ _; exact hImF ((vkCad3d_bv64_slt_iff horiR h0R).mp hN)
              (Or.inr (Or.inr (Or.inr ((pr_pbt_neg_imin sf.p3 hp3R).mp hc))))
          · rename_i hOrNeg hN0 hN1 hN2
            exact hJneg _ _ ⟨rfl, pr2_neg_ok hp0R hp1R hp2R hp3R
              ((vkCad3d_bv64_slt_iff horiR h0R).mp hOrNeg) hN0 hN1 hN2 hc⟩
          · have hNotNeg : ¬ sf.orient < 0 := by
              have := vkCad3d_bv64_slt_false horiR h0R hc; omega
            have hIf {α : Type} (a b : α) : (if sf.orient < 0 then a else b) = b :=
              ite_eq_right_iff.mpr fun h => absurd h hNotNeg
            refine hJneg _ _ ?_; dsimp only [pa, pb, pc, pd]; rw [hIf, hIf, hIf, hIf]
            exact ⟨rfl, rfl, rfl, rfl, rfl, hp0R, hp1R, hp2R, hp3R, fun h => hNotNeg h.1⟩
      · have hfEq : f.toNat = faces.length := by omega
        rw [hfEq] at hAux2 hPps2L
        let finRes : VkCad3dPromoteRes :=
          { limbs := ls2, verts := vs2, planes := pl1 ++ exPls2,
            pbtNodes := pns1, pbtPolys := pps2 }
        have hMRes : vkCad3dPromotePolyToPbt verts surfs faces loops hes bspNodes solidId
            initLimbs initVerts initPlanes = some finRes := by
          unfold vkCad3dPromotePolyToPbt; rw [hAux1]; dsimp only; rw [hAux2]
        obtain ⟨stNpl, stNp, hLs2Le, hW⟩ := pr2_finish_prep hvPNe hctxNe harNe hplNe hpndNe hppNe
          hVs2Le hvCap56 heCap64 hPl2Le hplCap56 (by omega) hpnCap57 (by omega) hppCap57 hpadC64
          hpadO64 hNpl2 hRm hm2
        p2_s64 stNpl
        rw [show BitVec.ofNat 64 hdr.nFaces = BitVec.ofNat 64 pps2.length by rw [hPps2L, hFlen]]
        p2_s64 stNp
        exact hHold.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hBaseOk, finRes, hMRes, hLs2Le, hVs2Le,
          by rw [List.length_append]; exact hPl2Le⟩, fun _ => rfl⟩
          (fun _ => ⟨finRes, hMRes, hW⟩) (fun h => absurd rfl h)

#assert_std3 vkCad3d_promote_poly_to_pbt_wp

end LeanQbe.T.Examples.BRep.Proofs
