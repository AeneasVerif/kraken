/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrVisWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrProdWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2Wp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2SilhWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2OccWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 End-to-End HLR Producer WP Proof & Closed `brepVKernelHlrUnit`
  (`BRep/Proofs/VKernelHlrWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) WP proof for function `17`
(`brep_vkhlr_run_hlr_wp`) plus closed `brepVKernelHlrEnv`, `brepVKernelHlrSegCert`,
`brepVKernelHlrMod_checkAcyclic`, `brepVKernelHlr_allFns_wf`, `brepVKernelHlrSpecs_sigs`,
`brepVKernelHlrMod_ok`, and `brepVKernelHlrUnit : QbeUnit` (`17` pure-GPR fns, `0` externs,
`0` exits) ready for dual-arch `Realization byteSem`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. End-to-End HLR Producer Memory & Soundness Helpers -/

private theorem vkHlr_sep_eq_weaken {P R : Mem 64 → Prop} {mR m' : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m') : (P ⋆ R) m' := by
  obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hRm⟩

private theorem vkHlr_load_from_eq {P : Mem 64 → Prop} {mR m' : Mem 64} {q v : BitVec 64}
    (hm : (P ⋆ Eq mR) m') (hl : loadVal mR i64 q = some v) : loadVal m' i64 q = some v :=
  loadVal_frame (by fperm hm : (Eq mR ⋆ P) m') hl

private theorem vkHlr_load_from_sep_eq {A B : Mem 64 → Prop} {mR m' : Mem 64} {q v : BitVec 64}
    (hm : (A ⋆ (B ⋆ Eq mR)) m') (hl : loadVal mR i64 q = some v) : loadVal m' i64 q = some v :=
  loadVal_frame (by fperm hm : (Eq mR ⋆ (A ⋆ B)) m') hl

private theorem vkHlr_tri3RoArrayAt_eq {P : Mem 64 → Prop} {mR m' : Mem 64}
    {base : BitVec 64} {ts : List VkHlrTri3Model}
    (hm : (P ⋆ Eq mR) m') (hRo : VkHlrTri3RoArrayAt base ts mR) :
    VkHlrTri3RoArrayAt base ts m' := by
  have hEq : (Eq mR ⋆ P) m' := by fperm hm
  refine ⟨hRo.1, fun i hi => ?_⟩
  rcases hRo.2 i hi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11⟩

private theorem vkHlr_polyEdgeRoArrayAt_eq {P : Mem 64 → Prop} {mR m' : Mem 64}
    {base : BitVec 64} {es : List VkHlrPolyEdgeModel}
    (hm : (P ⋆ Eq mR) m') (hRo : VkHlrPolyEdgeRoArrayAt base es mR) :
    VkHlrPolyEdgeRoArrayAt base es m' := by
  have hEq : (Eq mR ⋆ P) m' := by fperm hm
  refine ⟨hRo.1, fun i hi => ?_⟩
  rcases hRo.2 i hi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11⟩

private theorem vkHlr_runHlr_fail_post {Ok1 : Mem 64 → Prop} {FailM : Mem 64 → Prop}
    {Q : Cont [i64]} {m' : Mem 64} (rc : BitVec 64) (hRc : rc = 5#64 ∨ rc = 6#64)
    (hFail : FailM m')
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 → Ok1 m') → (rc ≠ 1#64 → FailM m') → Q (rc, ()) m')) : Q (rc, ()) m' := by
  have hNe1 : rc ≠ 1#64 := by rcases hRc with rfl | rfl <;> decide
  exact hQ.val rc m' (Or.inr hRc) (fun h => absurd h hNe1) (fun _ => hFail)

private theorem vkHlr_runHlr_visCount_snoc (segs : List VkHlrOutSegModel)
    (seg : VkHlrOutSegModel) :
    ((segs ++ [seg]).filter (fun s => s.visFlag == vkHlrVisVisible)).length =
      (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length +
        if seg.visFlag = vkHlrVisVisible then 1 else 0 := by
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : seg.visFlag = vkHlrVisVisible
  · simp [h]
  · have hb : (seg.visFlag == vkHlrVisVisible) = false := beq_false_of_ne h
    simp [h, hb]

private theorem vkHlr_runHlr_visCount_le (segs : List VkHlrOutSegModel) :
    (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length ≤ segs.length :=
  List.length_filter_le _ _

/-- Static header + unused tri/edge slots + `Eq mR` held invariant across the HLR loops. -/
private def VkHlrRunStatic (wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64)
    (capT capE eP0 capS wP0 capG : Nat)
    (ft : List VkHlrProjTriModel) (pe : List VkHlrProjEdgeModel) (mR : Mem 64) :
    Mem 64 → Prop :=
  cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
  cell64 (wsPtr + 16#64) (BitVec.ofNat 64 ft.length) ⋆
  cell64 (wsPtr + 32#64) ePtr ⋆ cell64 (wsPtr + 40#64) (BitVec.ofNat 64 capE) ⋆
  cell64 (wsPtr + 48#64) (BitVec.ofNat 64 pe.length) ⋆
  cell64 (wsPtr + 56#64) (BitVec.ofNat 64 eP0) ⋆
  cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
  cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP0) ⋆
  cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
  VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆
  VkHlrProjEdgeSlots (ePtr + BitVec.ofNat 64 (64 * pe.length)) (capE - pe.length) ⋆ Eq mR

private theorem vkHlr_runHlr_pack_ws_out {wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64}
    {capT nF sN capE nE eP capS sO wP capG nS nV : Nat} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hCapT : capT < 2 ^ 64) (hnF : nF < 2 ^ 64) (hsN : sN < 2 ^ 64) (hCapE : capE < 2 ^ 64)
    (hnE : nE < 2 ^ 64) (heP : eP < 2 ^ 64) (hCapS : capS < 2 ^ 64) (hsO : sO < 2 ^ 64)
    (hwP : wP < 2 ^ 64) (hCapG : capG < 2 ^ 64) (hnS : nS < 2 ^ 64) (hnV : nV < 2 ^ 64)
    (hm : (cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
      cell64 (wsPtr + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN) ⋆
      cell64 (wsPtr + 32#64) ePtr ⋆ cell64 (wsPtr + 40#64) (BitVec.ofNat 64 capE) ⋆
      cell64 (wsPtr + 48#64) (BitVec.ofNat 64 nE) ⋆ cell64 (wsPtr + 56#64) (BitVec.ofNat 64 eP) ⋆
      cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
      cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP) ⋆
      cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS) ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV) ⋆
      Rest) m) :
    (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF sN capE nE eP capS sO wP ⋆
     VkHlrOutBufAt outPtr gPtr capG nS nV ⋆ Rest) m := by
  have ha40 : wsPtr + 32#64 + 8#64 = wsPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha48 : wsPtr + 32#64 + 16#64 = wsPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha56 : wsPtr + 32#64 + 24#64 = wsPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have h1 : ((cell64 (wsPtr + 32#64) ePtr ⋆ cell64 (wsPtr + 32#64 + 8#64) (BitVec.ofNat 64 capE) ⋆
      cell64 (wsPtr + 32#64 + 16#64) (BitVec.ofNat 64 nE) ⋆
      cell64 (wsPtr + 32#64 + 24#64) (BitVec.ofNat 64 eP)) ⋆
      (cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
       cell64 (wsPtr + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN) ⋆
       cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
       cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP) ⋆
       cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS) ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV) ⋆ Rest)) m := by
    rw [ha40, ha48, ha56]; fperm hm
  obtain ⟨ma, mb, hu1, hdj1, hEB, hRest1⟩ := sep_iff.mp h1
  have h2 : ((cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
      cell64 (wsPtr + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN) ⋆
      VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE eP ⋆
      cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
      cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP)) ⋆
      ((cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS) ⋆
        cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV)) ⋆ Rest)) m := by
    have h1' : (VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE eP ⋆ _) m :=
      sep_iff.mpr ⟨ma, mb, hu1, hdj1, vkHlr_edgeBufAt_fold hCapE hnE heP hEB, hRest1⟩
    fperm h1'
  obtain ⟨mw, mRest2, hu2, hdj2, hWs, hRest2⟩ := sep_iff.mp h2
  obtain ⟨mo, mR, hu3, hdj3, hOut, hR⟩ := sep_iff.mp hRest2
  have h3 : (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF sN capE nE eP capS sO wP ⋆
      (VkHlrOutBufAt outPtr gPtr capG nS nV ⋆ Rest)) m :=
    sep_iff.mpr ⟨mw, mRest2, hu2, hdj2,
      vkHlr_workspaceAt_fold hCapT hnF hsN hCapE hnE heP hCapS hsO hwP hWs,
      sep_iff.mpr ⟨mo, mR, hu3, hdj3, vkHlr_outBufAt_fold hCapG hnS hnV hOut, hR⟩⟩
  fperm h3

private theorem vkHlr_runHlr_pack_ws_eb {wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64}
    {capT nF sN capE nE eP capS sO wP capG nS nV : Nat} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hCapT : capT < 2 ^ 64) (hnF : nF < 2 ^ 64) (hsN : sN < 2 ^ 64) (hCapE : capE < 2 ^ 64)
    (hnE : nE < 2 ^ 64) (heP : eP < 2 ^ 64) (hCapS : capS < 2 ^ 64) (hsO : sO < 2 ^ 64)
    (hwP : wP < 2 ^ 64) (hCapG : capG < 2 ^ 64) (hnS : nS < 2 ^ 64) (hnV : nV < 2 ^ 64)
    (hm : (cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
      cell64 (wsPtr + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN) ⋆
      VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE eP ⋆
      cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
      cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP) ⋆
      cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS) ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV) ⋆
      Rest) m) :
    (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF sN capE nE eP capS sO wP ⋆
     VkHlrOutBufAt outPtr gPtr capG nS nV ⋆ Rest) m := by
  have h1 : ((cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
      cell64 (wsPtr + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN) ⋆
      VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE eP ⋆
      cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
      cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP)) ⋆
      ((cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS) ⋆
        cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV)) ⋆ Rest)) m := by fperm hm
  obtain ⟨mw, mRest2, hu2, hdj2, hWs, hRest2⟩ := sep_iff.mp h1
  obtain ⟨mo, mR, hu3, hdj3, hOut, hR⟩ := sep_iff.mp hRest2
  have h3 : (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF sN capE nE eP capS sO wP ⋆
      (VkHlrOutBufAt outPtr gPtr capG nS nV ⋆ Rest)) m :=
    sep_iff.mpr ⟨mw, mRest2, hu2, hdj2,
      vkHlr_workspaceAt_fold hCapT hnF hsN hCapE hnE heP hCapS hsO hwP hWs,
      sep_iff.mpr ⟨mo, mR, hu3, hdj3, vkHlr_outBufAt_fold hCapG hnS hnV hOut, hR⟩⟩
  fperm h3

private theorem vkHlr_runHlr_weaken_static {wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64}
    {capT sN capE eP0 capS sO wP0 capG nS nV : Nat}
    {ft : List VkHlrProjTriModel} {pe : List VkHlrProjEdgeModel}
    {segs : List VkHlrOutSegModel} {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hCapT : capT < 2 ^ 64) (hFt : ft.length < 2 ^ 64) (hsN : sN < 2 ^ 64)
    (hCapE : capE < 2 ^ 64) (hPe : pe.length < 2 ^ 64) (heP : eP0 < 2 ^ 64)
    (hCapS : capS < 2 ^ 64) (hsO : sO < 2 ^ 64) (hwP : wP0 < 2 ^ 64) (hCapG : capG < 2 ^ 64)
    (hnS : nS < 2 ^ 64) (hnV : nV < 2 ^ 64)
    (hftLe : ft.length ≤ capT) (hpeLe : pe.length ≤ capE) (hsegLe : segs.length ≤ capG)
    (hm : (VkHlrRunStatic wsPtr outPtr tPtr ePtr sPtr gPtr capT capE eP0 capS wP0 capG ft pe mR ⋆
      cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN) ⋆ cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS) ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV) ⋆
      VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutSegArrayAt gPtr segs ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length)) m) :
    ∃ (nF1 sN1 nE1 sO1 nS1 nV1 : Nat),
      (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF1 sN1 capE nE1 eP0 capS sO1 wP0 ⋆
       VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
       VkHlrOutBufAt outPtr gPtr capG nS1 nV1 ⋆ VkHlrOutSegSlots gPtr capG ⋆ R) m := by
  unfold VkHlrRunStatic at hm
  have h1 := vkHlr_runHlr_pack_ws_out hCapT hFt hsN hCapE hPe heP hCapS hsO hwP hCapG hnS hnV
    (Rest := VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆
      VkHlrProjEdgeSlots (ePtr + BitVec.ofNat 64 (64 * pe.length)) (capE - pe.length) ⋆
      VkHlrSplitSlots sPtr capS ⋆ VkHlrOutSegArrayAt gPtr segs ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length) ⋆ Eq mR)
    (by fperm hm)
  have h2 := vkHlr_projTriArrayAt_weaken_frame (by fperm h1 :
    (VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆ _) m)
  rw [Nat.add_sub_cancel' hftLe] at h2
  have h3 := vkHlr_projEdgeArrayAt_weaken_frame (by fperm h2 :
    (VkHlrProjEdgeArrayAt ePtr pe ⋆
      VkHlrProjEdgeSlots (ePtr + BitVec.ofNat 64 (64 * pe.length)) (capE - pe.length) ⋆ _) m)
  rw [Nat.add_sub_cancel' hpeLe] at h3
  have h4 := vkHlr_outSegArrayAt_weaken_frame (by fperm h3 :
    (VkHlrOutSegArrayAt gPtr segs ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length) ⋆ _) m)
  rw [Nat.add_sub_cancel' hsegLe] at h4
  have h5 := vkHlr_sep_eq_weaken hRm (by fperm h4 :
    ((VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT ft.length sN capE pe.length eP0 capS sO wP0 ⋆
      VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutBufAt outPtr gPtr capG nS nV ⋆ VkHlrOutSegSlots gPtr capG) ⋆ Eq mR) m)
  exact ⟨ft.length, sN, pe.length, sO, nS, nV, by fperm h5⟩

private theorem vkHlr_runHlr_pack_ok {wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64}
    {capT sN capE eP0 capS sO wP0 capG : Nat}
    {ft : List VkHlrProjTriModel} {pe : List VkHlrProjEdgeModel}
    {segs : List VkHlrOutSegModel} {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hCapT : capT < 2 ^ 64) (hFt : ft.length < 2 ^ 64) (hsN : sN < 2 ^ 64)
    (hCapE : capE < 2 ^ 64) (hPe : pe.length < 2 ^ 64) (heP : eP0 < 2 ^ 64)
    (hCapS : capS < 2 ^ 64) (hsO : sO < 2 ^ 64) (hwP : wP0 < 2 ^ 64) (hCapG : capG < 2 ^ 64)
    (hSeg : segs.length < 2 ^ 64)
    (hVis : (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length < 2 ^ 64)
    (hm : (VkHlrRunStatic wsPtr outPtr tPtr ePtr sPtr gPtr capT capE eP0 capS wP0 capG ft pe mR ⋆
      cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN) ⋆ cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 segs.length) ⋆
      cell64 (outPtr + 24#64)
        (BitVec.ofNat 64 (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length) ⋆
      VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutSegArrayAt gPtr segs ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length)) m) :
    (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT ft.length sN capE pe.length eP0 capS sO wP0 ⋆
     VkHlrProjTriArrayAt tPtr ft ⋆
     VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆
     VkHlrProjEdgeArrayAt ePtr pe ⋆
     VkHlrProjEdgeSlots (ePtr + BitVec.ofNat 64 (64 * pe.length)) (capE - pe.length) ⋆
     VkHlrSplitSlots sPtr capS ⋆
     VkHlrOutBufAt outPtr gPtr capG segs.length
       (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length ⋆
     VkHlrOutSegArrayAt gPtr segs ⋆
     VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length) ⋆ R) m := by
  unfold VkHlrRunStatic at hm
  have h1 := vkHlr_runHlr_pack_ws_out hCapT hFt hsN hCapE hPe heP hCapS hsO hwP hCapG hSeg hVis
    (Rest := VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆
      VkHlrProjEdgeSlots (ePtr + BitVec.ofNat 64 (64 * pe.length)) (capE - pe.length) ⋆
      VkHlrSplitSlots sPtr capS ⋆ VkHlrOutSegArrayAt gPtr segs ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length) ⋆ Eq mR)
    (by fperm hm)
  have h2 := vkHlr_sep_eq_weaken hRm (by fperm h1 :
    ((VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT ft.length sN capE pe.length eP0 capS sO wP0 ⋆
      VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆
      VkHlrProjEdgeSlots (ePtr + BitVec.ofNat 64 (64 * pe.length)) (capE - pe.length) ⋆
      VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutBufAt outPtr gPtr capG segs.length
        (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length ⋆
      VkHlrOutSegArrayAt gPtr segs ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length)) ⋆
     Eq mR) m)
  fperm h2

private theorem vkHlr_runHlr_unpack_init {wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64}
    {capT nF0 sN0 capE nE0 eP0 capS sO0 wP0 capG nS0 nV0 : Nat} {mR m : Mem 64}
    (hm : (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF0 sN0 capE nE0 eP0 capS sO0 wP0 ⋆
      VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutBufAt outPtr gPtr capG nS0 nV0 ⋆ VkHlrOutSegSlots gPtr capG ⋆ Eq mR) m) :
    capT < 2 ^ 64 ∧ nF0 < 2 ^ 64 ∧ sN0 < 2 ^ 64 ∧ capE < 2 ^ 64 ∧ nE0 < 2 ^ 64 ∧
    eP0 < 2 ^ 64 ∧ capS < 2 ^ 64 ∧ sO0 < 2 ^ 64 ∧ wP0 < 2 ^ 64 ∧ capG < 2 ^ 64 ∧
    nS0 < 2 ^ 64 ∧ nV0 < 2 ^ 64 ∧
    (cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
     cell64 (wsPtr + 16#64) (BitVec.ofNat 64 nF0) ⋆ cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN0) ⋆
     VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE0 eP0 ⋆
     cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
     cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO0) ⋆ cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP0) ⋆
     VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
     cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
     cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆ VkHlrOutSegSlots gPtr capG ⋆ Eq mR) m := by
  obtain ⟨mW, mRest1, hu1, hdj1, hWs, hRest1⟩ := sep_iff.mp (by
    show (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF0 sN0 capE nE0 eP0 capS sO0 wP0 ⋆
      (VkHlrOutBufAt outPtr gPtr capG nS0 nV0 ⋆
       (VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
        VkHlrOutSegSlots gPtr capG ⋆ Eq mR))) m; fperm hm)
  obtain ⟨mO, mRest2, hu2, hdj2, hOut, hRest2⟩ := sep_iff.mp hRest1
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hWsC⟩ := vkHlr_workspaceAt_unfold hWs
  obtain ⟨h9, h10, h11, hOutC⟩ := vkHlr_outBufAt_unfold hOut
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  have hAll := sep_iff.mpr ⟨mW, mRest1, hu1, hdj1, hWsC,
    sep_iff.mpr ⟨mO, mRest2, hu2, hdj2, hOutC, hRest2⟩⟩
  fperm hAll

private theorem vkHlr_runHlr_unpack_eb {wsPtr ePtr : BitVec 64} {capE nE eP : Nat}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE eP ⋆ Rest) m) :
    (cell64 (wsPtr + 32#64) ePtr ⋆ cell64 (wsPtr + 40#64) (BitVec.ofNat 64 capE) ⋆
     cell64 (wsPtr + 48#64) (BitVec.ofNat 64 nE) ⋆ cell64 (wsPtr + 56#64) (BitVec.ofNat 64 eP) ⋆
     Rest) m := by
  obtain ⟨m1, m2, hu, hdj, hEB, hR⟩ := sep_iff.mp hm
  have hC := (vkHlr_edgeBufAt_unfold hEB).2.2.2
  have ha40 : wsPtr + 32#64 + 8#64 = wsPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha48 : wsPtr + 32#64 + 16#64 = wsPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha56 : wsPtr + 32#64 + 24#64 = wsPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha40, ha48, ha56] at hC
  have hS := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  fperm hS

private theorem vkHlr_runHlr_split_segSlot {gPtr : BitVec 64} {capG : Nat}
    {segs : List VkHlrOutSegModel} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hLt : segs.length < capG)
    (hm : (VkHlrOutSegArrayAt gPtr segs ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length) ⋆
      Rest) m) :
    (VkHlrOutSegSlot (gPtr + BitVec.ofNat 64 (96 * segs.length)) ⋆
      (VkHlrOutSegArrayAt gPtr segs ⋆
       VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length) + 96#64)
         (capG - (segs.length + 1)) ⋆ Rest)) m := by
  have hSplit1 : capG - segs.length = 1 + (capG - (segs.length + 1)) := by omega
  rw [hSplit1, vkHlr_outSegSlots_split_add] at hm
  simp only [VkHlrOutSegSlots] at hm
  have h96 : (96 * 1 : Nat) = 96 := rfl
  rw [h96] at hm; fperm hm

private theorem vkHlr_runHlr_append_segMem {gPtr : BitVec 64} {capG : Nat}
    {segs : List VkHlrOutSegModel} {seg : VkHlrOutSegModel} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hmS : (VkHlrOutSegAt (gPtr + BitVec.ofNat 64 (96 * segs.length)) seg ⋆
      (VkHlrOutSegArrayAt gPtr segs ⋆
       VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length) + 96#64)
         (capG - (segs.length + 1)) ⋆ Rest)) m) :
    (VkHlrOutSegArrayAt gPtr (segs ++ [seg]) ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * (segs ++ [seg]).length))
        (capG - (segs ++ [seg]).length) ⋆ Rest) m := by
  have hPtrNext : gPtr + BitVec.ofNat 64 (96 * segs.length) + 96#64 =
      gPtr + BitVec.ofNat 64 (96 * (segs ++ [seg]).length) := by
    rw [List.length_append, List.length_singleton, BitVec.add_assoc,
      show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
      vkHlr_bv64_ofNat_add, ← Nat.mul_succ]
  rw [vkHlr_outSegArrayAt_append]; simp only [VkHlrOutSegArrayAt]
  rw [← hPtrNext, List.length_append, List.length_singleton]; fperm hmS

private theorem vkHlr_ro_edge_of_te {tPtr ePtr : BitVec 64} {ft : List VkHlrProjTriModel}
    {pe : List VkHlrProjEdgeModel} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest) m)
    {k : Nat} (hk : k < pe.length) :
    VkHlrProjEdgeRoAt (ePtr + BitVec.ofNat 64 (64 * k)) (pe[k]'hk) m :=
  vkHlr_projEdgeArrayAt_roAt (by fperm hm :
    (VkHlrProjEdgeArrayAt ePtr pe ⋆ (VkHlrProjTriArrayAt tPtr ft ⋆ Rest)) m) hk

private theorem vkHlr_ro_tri_of_te {tPtr ePtr : BitVec 64} {ft : List VkHlrProjTriModel}
    {pe : List VkHlrProjEdgeModel} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hLen : ft.length < 2 ^ 56)
    (hm : (VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest) m) :
    VkHlrProjTriRoArrayAt tPtr ft m :=
  vkHlr_projTriArrayAt_to_roArray hLen (by fperm hm :
    (VkHlrProjTriArrayAt tPtr ft ⋆ (VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest)) m)

private theorem vkHlr_ro_split_of_tes {tPtr ePtr sPtr : BitVec 64} {ft : List VkHlrProjTriModel}
    {pe : List VkHlrProjEdgeModel} {ys : List VkHlrSplitModel} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest) m) {k : Nat} (hk : k < ys.length) :
    VkHlrSplitRoAt (sPtr + BitVec.ofNat 64 (16 * k)) (ys[k]'hk) m :=
  vkHlr_splitArrayAt_ro (by fperm hm :
    (VkHlrSplitArrayAt sPtr ys ⋆ (VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest)) m) hk

private theorem vkHlr_ro_edge_of_tes {tPtr ePtr sPtr : BitVec 64} {ft : List VkHlrProjTriModel}
    {pe : List VkHlrProjEdgeModel} {ys : List VkHlrSplitModel} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest) m) {k : Nat} (hk : k < pe.length) :
    VkHlrProjEdgeRoAt (ePtr + BitVec.ofNat 64 (64 * k)) (pe[k]'hk) m :=
  vkHlr_projEdgeArrayAt_roAt (by fperm hm :
    (VkHlrProjEdgeArrayAt ePtr pe ⋆ (VkHlrSplitArrayAt sPtr ys ⋆
      VkHlrProjTriArrayAt tPtr ft ⋆ Rest)) m) hk

private theorem vkHlr_ro_tri_of_tes {tPtr ePtr sPtr : BitVec 64} {ft : List VkHlrProjTriModel}
    {pe : List VkHlrProjEdgeModel} {ys : List VkHlrSplitModel} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hLen : ft.length < 2 ^ 56)
    (hm : (VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest) m) :
    VkHlrProjTriRoArrayAt tPtr ft m :=
  vkHlr_projTriArrayAt_to_roArray hLen (by fperm hm :
    (VkHlrProjTriArrayAt tPtr ft ⋆ (VkHlrSplitArrayAt sPtr ys ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest)) m)

private theorem vkHlr_ro_occ_of_tes {wsPtr tPtr ePtr sPtr : BitVec 64} {occId : Nat}
    {ft : List VkHlrProjTriModel} {pe : List VkHlrProjEdgeModel} {ys : List VkHlrSplitModel}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆ VkHlrSplitArrayAt sPtr ys ⋆
      VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest) m) :
    loadVal m i64 (wsPtr + 80#64) = some (BitVec.ofNat 64 occId) :=
  loadVal_cell64 (by fperm hm : (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆
    (VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
     VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest)) m)

private theorem vkHlr_runHlr_occ_extract {wsPtr tPtr ePtr sPtr : BitVec 64}
    {ft : List VkHlrProjTriModel} {pe : List VkHlrProjEdgeModel} {ys : List VkHlrSplitModel}
    {Rest : Mem 64 → Prop} {mV : Mem 64} {vis : BitVec 64} {ei ki : Nat}
    (hei : ei < pe.length) (hki : ki < ys.length) (hk1 : ki + 1 < ys.length)
    (hFt56 : ft.length < 2 ^ 56) (hVisRc : vis = 0#64 ∨ vis = 1#64 ∨ vis = 6#64)
    (hAllPre : VkHlrProjEdgeWf (pe[ei]'hei) ∧ VkHlrSplitWf (ys[ki]'hki) ∧
      VkHlrSplitWf (ys[ki + 1]'hk1) ∧ VkHlrSplitLt (ys[ki]'hki) (ys[ki + 1]'hk1) ∧
      ft.length ≤ vkHlrMaxCount ∧ ∀ j (hj : j < ft.length), VkHlrProjTriWf (ft[j]'hj))
    (hVis1 : vis = 1#64 → VkHlrProjEdgeWf (pe[ei]'hei) ∧ VkHlrSplitWf (ys[ki]'hki) ∧
      VkHlrSplitWf (ys[ki + 1]'hk1) ∧ VkHlrSplitLt (ys[ki]'hki) (ys[ki + 1]'hk1) ∧
      ft.length ≤ vkHlrMaxCount ∧
      (∀ j (hj : j < ft.length), VkHlrProjTriWf (ft[j]'hj) ∧
        vkHlrRayHitsTriFront (pe[ei]'hei)
          (vkHlrInteriorWitness (ys[ki]'hki) (ys[ki + 1]'hk1)).p
          (vkHlrInteriorWitness (ys[ki]'hki) (ys[ki + 1]'hk1)).q (ft[j]'hj) = false) ∧
      (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 vkHlrNoOccluder) ⋆
        (VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
         VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest)) mV)
    (hVis0 : vis = 0#64 → VkHlrProjEdgeWf (pe[ei]'hei) ∧ VkHlrSplitWf (ys[ki]'hki) ∧
      VkHlrSplitWf (ys[ki + 1]'hk1) ∧ VkHlrSplitLt (ys[ki]'hki) (ys[ki + 1]'hk1) ∧
      ft.length ≤ vkHlrMaxCount ∧
      ∃ (j : Nat) (hj : j < ft.length), VkHlrProjTriWf (ft[j]'hj) ∧
        vkHlrRayHitsTriFront (pe[ei]'hei)
          (vkHlrInteriorWitness (ys[ki]'hki) (ys[ki + 1]'hk1)).p
          (vkHlrInteriorWitness (ys[ki]'hki) (ys[ki + 1]'hk1)).q (ft[j]'hj) = true ∧
        (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 (ft[j]'hj).faceId) ⋆
          (VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
           VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest)) mV)
    (hVis6 : vis = 6#64 → ¬ (VkHlrProjEdgeWf (pe[ei]'hei) ∧ VkHlrSplitWf (ys[ki]'hki) ∧
      VkHlrSplitWf (ys[ki + 1]'hk1) ∧ VkHlrSplitLt (ys[ki]'hki) (ys[ki + 1]'hk1) ∧
      ft.length ≤ vkHlrMaxCount ∧ ∀ j (hj : j < ft.length), VkHlrProjTriWf (ft[j]'hj)) ∧
      True) :
    vis ≠ 6#64 ∧ ∃ occId : Nat, occId < 2 ^ 64 ∧
      (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆ VkHlrSplitArrayAt sPtr ys ⋆
        VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ Rest) mV ∧
      VkHlrOutSegSound pe ft
        { u0 := (pe[ei]'hei).u0, v0 := (pe[ei]'hei).v0
          u1 := (pe[ei]'hei).u1, v1 := (pe[ei]'hei).v1
          p0 := (ys[ki]'hki).p, q0 := (ys[ki]'hki).q
          p1 := (ys[ki + 1]'hk1).p, q1 := (ys[ki + 1]'hk1).q
          visFlag := vis.toNat, edgeKind := (pe[ei]'hei).edgeKind
          occluderId := occId, srcEdgeId := (pe[ei]'hei).srcEdgeId } := by
  have hNe6 : vis ≠ 6#64 := fun h6 => (hVis6 h6).1 hAllPre
  refine ⟨hNe6, ?_⟩
  rcases hVisRc with rfl | rfl | rfl
  · obtain ⟨_, _, _, _, _, j, hj, _, hHit, hmV⟩ := hVis0 rfl
    have hF64 : (ft[j]'hj).faceId < 2 ^ 64 :=
      ((vkHlr_ro_tri_of_tes hFt56 (by fperm hmV :
        (VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
         VkHlrProjEdgeArrayAt ePtr pe ⋆
         (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 (ft[j]'hj).faceId) ⋆ Rest)) mV)).2
        j hj).2.2.2.2.2.2.2.2.2.2.1
    exact ⟨(ft[j]'hj).faceId, hF64, by fperm hmV,
      ⟨ei, hei, rfl, rfl, rfl, rfl, rfl, rfl, hAllPre.2.1, hAllPre.2.2.1, hAllPre.2.2.2.1,
       Or.inr ⟨rfl, j, hj, hHit, rfl⟩⟩⟩
  · obtain ⟨_, _, _, _, _, hNoHit, hmV⟩ := hVis1 rfl
    exact ⟨vkHlrNoOccluder, by decide, by fperm hmV,
      ⟨ei, hei, rfl, rfl, rfl, rfl, rfl, rfl, hAllPre.2.1, hAllPre.2.2.1, hAllPre.2.2.2.1,
       Or.inl ⟨rfl, rfl, fun j hj => (hNoHit j hj).2⟩⟩⟩
  · exact absurd rfl hNe6

private def VkHlrRunOuterInv (wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64)
    (capT capE eP0 capS wP0 capG nS0 nV0 : Nat)
    (ft : List VkHlrProjTriModel) (pe : List VkHlrProjEdgeModel) (mR : Mem 64)
    (nSegsBv nVisBv iBv : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (segs : List VkHlrOutSegModel) (sN sO : Nat),
    iBv.toNat ≤ pe.length ∧ segs.length ≤ capG ∧ sN < 2 ^ 64 ∧ sO < 2 ^ 64 ∧
    nSegsBv = BitVec.ofNat 64 segs.length ∧
    nVisBv = BitVec.ofNat 64 (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length ∧
    (∀ (r : Nat) (hr : r < segs.length), VkHlrOutSegSound pe ft (segs[r]'hr)) ∧
    (VkHlrRunStatic wsPtr outPtr tPtr ePtr sPtr gPtr capT capE eP0 capS wP0 capG ft pe mR ⋆
     cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN) ⋆ cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
     cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
     VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ VkHlrSplitSlots sPtr capS ⋆
     VkHlrOutSegArrayAt gPtr segs ⋆
     VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length)) ml

private def VkHlrRunInnerInv (wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64)
    (capT capE eP0 capS wP0 capG nS0 nV0 : Nat)
    (ft : List VkHlrProjTriModel) (pe : List VkHlrProjEdgeModel)
    (ys : List VkHlrSplitModel) (mR : Mem 64)
    (nSegsBv nVisBv kBv : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (segs : List VkHlrOutSegModel) (sO : Nat),
    kBv.toNat < ys.length ∧ segs.length ≤ capG ∧ sO < 2 ^ 64 ∧
    nSegsBv = BitVec.ofNat 64 segs.length ∧
    nVisBv = BitVec.ofNat 64 (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length ∧
    (∀ (r : Nat) (hr : r < segs.length), VkHlrOutSegSound pe ft (segs[r]'hr)) ∧
    (VkHlrRunStatic wsPtr outPtr tPtr ePtr sPtr gPtr capT capE eP0 capS wP0 capG ft pe mR ⋆
     cell64 (wsPtr + 24#64) (BitVec.ofNat 64 ys.length) ⋆
     cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
     cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
     VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ VkHlrSplitArrayAt sPtr ys ⋆
     VkHlrSplitSlots (sPtr + BitVec.ofNat 64 (16 * ys.length)) (capS - ys.length) ⋆
     VkHlrOutSegArrayAt gPtr segs ⋆
     VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length)) (capG - segs.length)) ml

private theorem vkHlr_runHlr_weaken_split_in {sPtr : BitVec 64} {capS : Nat}
    {ys : List VkHlrSplitModel} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hCap : ys.length ≤ capS)
    (hm : (VkHlrSplitArrayAt sPtr ys ⋆
      VkHlrSplitSlots (sPtr + BitVec.ofNat 64 (16 * ys.length)) (capS - ys.length) ⋆ Rest) m) :
    (VkHlrSplitSlots sPtr capS ⋆ Rest) m := by
  have h := vkHlr_splitArrayAt_weaken_frame hm
  rwa [Nat.add_sub_cancel' hCap] at h

private theorem vkHlr_runHlr_seg_snd_snoc {pe : List VkHlrProjEdgeModel}
    {ft : List VkHlrProjTriModel} {segs : List VkHlrOutSegModel} {seg : VkHlrOutSegModel}
    (hPrev : ∀ r (hr : r < segs.length), VkHlrOutSegSound pe ft (segs[r]'hr))
    (hNew : VkHlrOutSegSound pe ft seg) :
    ∀ r (hr : r < (segs ++ [seg]).length), VkHlrOutSegSound pe ft ((segs ++ [seg])[r]'hr) := by
  intro r hr
  by_cases hlt : r < segs.length
  · rw [List.getElem_append_left hlt]; exact hPrev r hlt
  · have hrE : r = segs.length := by simp at hr; omega
    subst hrE; simpa using hNew

private theorem vkHlr_runHlr_visCount_inc_bv {segs : List VkHlrOutSegModel} {seg : VkHlrOutSegModel}
    (h : seg.visFlag = vkHlrVisVisible) :
    BitVec.ofNat 64 (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length + 1 =
      BitVec.ofNat 64 ((segs ++ [seg]).filter (fun s => s.visFlag == vkHlrVisVisible)).length := by
  rw [vkHlr_runHlr_visCount_snoc, show (if seg.visFlag = vkHlrVisVisible then 1 else 0) = 1
    from by simp [h], show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, vkHlr_bv64_ofNat_add]

private theorem vkHlr_runHlr_visCount_same_bv {segs : List VkHlrOutSegModel}
    {seg : VkHlrOutSegModel} (h : seg.visFlag ≠ vkHlrVisVisible) :
    BitVec.ofNat 64 (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length =
      BitVec.ofNat 64 ((segs ++ [seg]).filter (fun s => s.visFlag == vkHlrVisVisible)).length := by
  rw [vkHlr_runHlr_visCount_snoc, show (if seg.visFlag = vkHlrVisVisible then 1 else 0) = 0
    from by simp [h], Nat.add_zero]

private theorem vkHlr_runHlr_seg_frame_ro {wsPtr tPtr ePtr sPtr gPtr iBv kBv : BitVec 64}
    {capG occId : Nat} {ft : List VkHlrProjTriModel} {pe : List VkHlrProjEdgeModel}
    {ys : List VkHlrSplitModel} {segsK : List VkHlrOutSegModel} {RInBase : Mem 64 → Prop}
    {m0 : Mem 64} (hiLt : iBv.toNat < pe.length) (hkLt : kBv.toNat < ys.length)
    (hkSuccLt : kBv.toNat + 1 < ys.length)
    (hGPtr : gPtr + BitVec.ofNat 64 segsK.length * (96 : BitVec 64) =
      gPtr + BitVec.ofNat 64 (96 * segsK.length))
    (h0 : (VkHlrOutSegArrayAt gPtr segsK ⋆
      VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 segsK.length * 96 + 96#64)
        (capG - (segsK.length + 1)) ⋆
      (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆ VkHlrSplitArrayAt sPtr ys ⋆
       VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ RInBase)) m0) :
    VkHlrProjEdgeRoAt (ePtr + BitVec.ofNat 64 (64 * iBv.toNat)) (pe[iBv.toNat]'hiLt) m0 ∧
    VkHlrSplitRoAt (sPtr + BitVec.ofNat 64 (16 * kBv.toNat)) (ys[kBv.toNat]'hkLt) m0 ∧
    VkHlrSplitRoAt (sPtr + BitVec.ofNat 64 (16 * (kBv.toNat + 1)))
      (ys[kBv.toNat + 1]'hkSuccLt) m0 ∧
    loadVal m0 i64 (wsPtr + 80#64) = some (BitVec.ofNat 64 occId) := by
  rw [hGPtr] at h0
  let SegFrame := VkHlrOutSegArrayAt gPtr segsK ⋆
    VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segsK.length) + 96#64)
      (capG - (segsK.length + 1))
  have h1 : (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆ VkHlrSplitArrayAt sPtr ys ⋆
      VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆
      (SegFrame ⋆ RInBase)) m0 := by dsimp only [SegFrame]; fperm h0
  have h2 : (VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
      VkHlrProjEdgeArrayAt ePtr pe ⋆
      (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆ SegFrame ⋆ RInBase)) m0 := by fperm h1
  exact ⟨vkHlr_ro_edge_of_tes h2 hiLt, vkHlr_ro_split_of_tes h2 hkLt,
    vkHlr_ro_split_of_tes h2 hkSuccLt, vkHlr_ro_occ_of_tes h1⟩

private theorem vkHlr_runHlr_fail_projT {wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64}
    {capT nF0 sN0 capE nE0 eP0 capS sO0 wP0 capG nS0 nV0 : Nat} {R : Mem 64 → Prop}
    {mR mT : Mem 64} (hRm : R mR) (hCapT64 : capT < 2 ^ 64) (hnF064 : nF0 < 2 ^ 64)
    (hsN064 : sN0 < 2 ^ 64) (hCapE64 : capE < 2 ^ 64) (hnE064 : nE0 < 2 ^ 64)
    (heP064 : eP0 < 2 ^ 64) (hCapS64 : capS < 2 ^ 64) (hsO064 : sO0 < 2 ^ 64)
    (hwP064 : wP0 < 2 ^ 64) (hCapG64 : capG < 2 ^ 64) (hnS064 : nS0 < 2 ^ 64)
    (hnV064 : nV0 < 2 ^ 64)
    (hmF : (VkHlrProjTriSlots tPtr capT ⋆ cell64 (wsPtr + 16#64) (BitVec.ofNat 64 nF0) ⋆
      (cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
       cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN0) ⋆
       VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE0 eP0 ⋆
       cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
       cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO0) ⋆ cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP0) ⋆
       VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
       cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
       VkHlrOutSegSlots gPtr capG ⋆ Eq mR)) mT) :
    ∃ (nF1 sN1 nE1 sO1 nS1 nV1 : Nat),
      (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF1 sN1 capE nE1 eP0 capS sO1 wP0 ⋆
       VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
       VkHlrOutBufAt outPtr gPtr capG nS1 nV1 ⋆ VkHlrOutSegSlots gPtr capG ⋆ R) mT := by
  have hPk := vkHlr_runHlr_pack_ws_eb hCapT64 hnF064 hsN064 hCapE64 hnE064 heP064
    hCapS64 hsO064 hwP064 hCapG64 hnS064 hnV064 (by fperm hmF)
  have hW := vkHlr_sep_eq_weaken hRm (by fperm hPk :
    ((VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF0 sN0 capE nE0 eP0 capS sO0 wP0 ⋆
      VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutBufAt outPtr gPtr capG nS0 nV0 ⋆ VkHlrOutSegSlots gPtr capG) ⋆ Eq mR) mT)
  exact ⟨nF0, sN0, nE0, sO0, nS0, nV0, by fperm hW⟩

private theorem vkHlr_runHlr_fail_emitE {wsPtr outPtr tPtr ePtr sPtr gPtr : BitVec 64}
    {capT sN0 capE nE0 eP0 capS sO0 wP0 capG nS0 nV0 : Nat} {ft : List VkHlrProjTriModel}
    {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR) (hCapT64 : capT < 2 ^ 64)
    (hFt64 : ft.length < 2 ^ 64) (hsN064 : sN0 < 2 ^ 64) (hCapE64 : capE < 2 ^ 64)
    (hnE064 : nE0 < 2 ^ 64) (heP064 : eP0 < 2 ^ 64) (hCapS64 : capS < 2 ^ 64)
    (hsO064 : sO0 < 2 ^ 64) (hwP064 : wP0 < 2 ^ 64) (hCapG64 : capG < 2 ^ 64)
    (hnS064 : nS0 < 2 ^ 64) (hnV064 : nV0 < 2 ^ 64) (hFtCap : ft.length ≤ capT)
    (hmF : (VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE0 eP0 ⋆ VkHlrProjEdgeSlots ePtr capE ⋆
      (cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
       cell64 (wsPtr + 16#64) (BitVec.ofNat 64 ft.length) ⋆
       cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN0) ⋆
       cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
       cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO0) ⋆ cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP0) ⋆
       VkHlrProjTriArrayAt tPtr ft ⋆
       VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆
       VkHlrSplitSlots sPtr capS ⋆ cell64 outPtr gPtr ⋆
       cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
       VkHlrOutSegSlots gPtr capG ⋆ Eq mR)) mE) :
    ∃ (nF1 sN1 nE1 sO1 nS1 nV1 : Nat),
      (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF1 sN1 capE nE1 eP0 capS sO1 wP0 ⋆
       VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
       VkHlrOutBufAt outPtr gPtr capG nS1 nV1 ⋆ VkHlrOutSegSlots gPtr capG ⋆ R) mE := by
  have hPk := vkHlr_runHlr_pack_ws_eb hCapT64 hFt64 hsN064 hCapE64 hnE064 heP064
    hCapS64 hsO064 hwP064 hCapG64 hnS064 hnV064 (by fperm hmF)
  have hW1 := vkHlr_projTriArrayAt_weaken_frame (by fperm hPk :
    (VkHlrProjTriArrayAt tPtr ft ⋆
     VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆ _) mE)
  rw [Nat.add_sub_cancel' hFtCap] at hW1
  have hW2 := vkHlr_sep_eq_weaken hRm (by fperm hW1 :
    ((VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT ft.length sN0 capE nE0 eP0 capS sO0 wP0 ⋆
      VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutBufAt outPtr gPtr capG nS0 nV0 ⋆ VkHlrOutSegSlots gPtr capG) ⋆ Eq mR) mE)
  exact ⟨ft.length, sN0, nE0, sO0, nS0, nV0, by fperm hW2⟩

private def vkHlrMkOutSeg (e : VkHlrProjEdgeModel) (s0 s1 : VkHlrSplitModel)
    (vis occId : Nat) : VkHlrOutSegModel :=
  { u0 := e.u0, v0 := e.v0, u1 := e.u1, v1 := e.v1
    p0 := s0.p, q0 := s0.q, p1 := s1.p, q1 := s1.q
    visFlag := vis, edgeKind := e.edgeKind, occluderId := occId, srcEdgeId := e.srcEdgeId }

private theorem vkHlr_runHlr_outSeg_loads {wsPtr tPtr ePtr sPtr gPtr iBv kBv : BitVec 64}
    {capG occId vis : Nat} {ft : List VkHlrProjTriModel} {pe : List VkHlrProjEdgeModel}
    {ys : List VkHlrSplitModel} {segsK : List VkHlrOutSegModel} {RInBase : Mem 64 → Prop}
    {mV m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Mem 64}
    (hiLt : iBv.toNat < pe.length) (hkLt : kBv.toNat < ys.length)
    (hkSuccLt : kBv.toNat + 1 < ys.length)
    (hPeAddr : ePtr + iBv * (64 : BitVec 64) = ePtr + BitVec.ofNat 64 (64 * iBv.toNat))
    (hSplAddr0 : sPtr + kBv * (16 : BitVec 64) = sPtr + BitVec.ofNat 64 (16 * kBv.toNat))
    (hSplAddr1 : sPtr + (kBv + 1) * (16 : BitVec 64) =
      sPtr + BitVec.ofNat 64 (16 * (kBv.toNat + 1)))
    (hGPtr : gPtr + BitVec.ofNat 64 segsK.length * (96 : BitVec 64) =
      gPtr + BitVec.ofNat 64 (96 * segsK.length))
    (hPeRo : VkHlrProjEdgeRoAt (ePtr + BitVec.ofNat 64 (64 * iBv.toNat)) (pe[iBv.toNat]'hiLt) mV)
    (hLdAll : ∀ q v, (∀ m0, (VkHlrOutSegArrayAt gPtr segsK ⋆
        VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 segsK.length * 96 + 96#64)
          (capG - (segsK.length + 1)) ⋆
        (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆ VkHlrSplitArrayAt sPtr ys ⋆
         VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ RInBase)) m0 →
        loadVal m0 i64 q = some v) →
      loadVal m1 i64 q = some v ∧ loadVal m2 i64 q = some v ∧ loadVal m3 i64 q = some v ∧
      loadVal m4 i64 q = some v ∧ loadVal m5 i64 q = some v ∧ loadVal m6 i64 q = some v ∧
      loadVal m7 i64 q = some v ∧ loadVal m8 i64 q = some v ∧ loadVal m9 i64 q = some v ∧
      loadVal m10 i64 q = some v ∧ loadVal m11 i64 q = some v) :
    let seg := vkHlrMkOutSeg (pe[iBv.toNat]'hiLt) (ys[kBv.toNat]'hkLt)
      (ys[kBv.toNat + 1]'hkSuccLt) vis occId
    loadVal mV i64 (ePtr + iBv * (64 : BitVec 64)) = some (BitVec.ofInt 64 seg.u0) ∧
    loadVal m1 i64 (ePtr + iBv * (64 : BitVec 64) + 8#64) = some (BitVec.ofInt 64 seg.v0) ∧
    loadVal m2 i64 (ePtr + iBv * (64 : BitVec 64) + 24#64) = some (BitVec.ofInt 64 seg.u1) ∧
    loadVal m3 i64 (ePtr + iBv * (64 : BitVec 64) + 32#64) = some (BitVec.ofInt 64 seg.v1) ∧
    loadVal m4 i64 (sPtr + kBv * (16 : BitVec 64)) = some (BitVec.ofNat 64 seg.p0) ∧
    loadVal m5 i64 (sPtr + kBv * (16 : BitVec 64) + 8#64) = some (BitVec.ofNat 64 seg.q0) ∧
    loadVal m6 i64 (sPtr + (kBv + 1) * (16 : BitVec 64)) = some (BitVec.ofNat 64 seg.p1) ∧
    loadVal m7 i64 (sPtr + (kBv + 1) * (16 : BitVec 64) + 8#64) = some (BitVec.ofNat 64 seg.q1) ∧
    loadVal m9 i64 (ePtr + iBv * (64 : BitVec 64) + 48#64) = some (BitVec.ofNat 64 seg.edgeKind) ∧
    loadVal m10 i64 (wsPtr + 80#64) = some (BitVec.ofNat 64 seg.occluderId) ∧
    loadVal m11 i64 (ePtr + iBv * (64 : BitVec 64) + 56#64) =
      some (BitVec.ofNat 64 seg.srcEdgeId) := by
  refine ⟨by rw [hPeAddr]; exact hPeRo.2.2.2.2.2.2.2.2.1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hPeAddr]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0).1.2.2.2.2.2.2.2.2.2.1).1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hPeAddr]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0).1.2.2.2.2.2.2.2.2.2.2.2.1).2.1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hPeAddr]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0
        ).1.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2.1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hSplAddr0]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0).2.1.2.2.1).2.2.2.1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hSplAddr0]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0).2.1.2.2.2).2.2.2.2.1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hSplAddr1]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0).2.2.1.2.2.1).2.2.2.2.2.1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hSplAddr1]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0).2.2.1.2.2.2).2.2.2.2.2.2.1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hPeAddr]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0
        ).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.2.1,
    (hLdAll _ _ fun m0 h0 =>
      (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0).2.2.2).2.2.2.2.2.2.2.2.2.1,
    (hLdAll _ _ fun m0 h0 => by
      rw [hPeAddr]
      exact (vkHlr_runHlr_seg_frame_ro hiLt hkLt hkSuccLt hGPtr h0
        ).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2.2.2.2.2.2.2.2.2.2⟩

/-! ## 2. WP Proof `17`: `brep_vkhlr_run_hlr` -/

/-- 17. End-to-end WP proof for `brep_vkhlr_run_hlr`. -/
public theorem brep_vkhlr_run_hlr_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec)
    (hProjT : Γ.Has "brep_vkhlr_project_front_tris" brepVkHlrProjectFrontTrisSpec)
    (hEmitE : Γ.Has "brep_vkhlr_emit_poly_silh_edges" brepVkHlrEmitPolySilhEdgesSpec)
    (hSplit : Γ.Has "brep_vkhlr_split_edge_by_occluders" brepVkHlrSplitEdgeByOccludersSpec)
    (hCls : Γ.Has "brep_vkhlr_classify_segment_vis" brepVkHlrClassifySegmentVisSpec) :
    ∀ xs m Q X, brepVkHlrRunHlrSpec xs m Q X →
      Func.wp Γ brep_vkhlr_run_hlr.body xs m Q X := by
  dsimp only [brep_vkhlr_run_hlr]
  rintro ⟨camPtr, scenePtr, wsPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨cam, tris, edges, inclC, inclH, tPtr, ePtr, sPtr, gPtr,
     capT, nF0, sN0, capE, nE0, eP0, capS, sO0, wP0, capG, nS0, nV0, R,
     hCapT, hCapE, hCapS, hCapG, hm0, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  obtain ⟨mP, mR, hu0, hdj0, hPm0, hRm⟩ := sep_iff.mp (by
    show ((VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF0 sN0 capE nE0 eP0 capS sO0 wP0 ⋆
      VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutBufAt outPtr gPtr capG nS0 nV0 ⋆ VkHlrOutSegSlots gPtr capG) ⋆ R) m; fperm hm0)
  have hm : (VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF0 sN0 capE nE0 eP0 capS sO0 wP0 ⋆
      VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutBufAt outPtr gPtr capG nS0 nV0 ⋆ VkHlrOutSegSlots gPtr capG ⋆ Eq mR) m := by
    have hS := sep_iff.mpr ⟨mP, mR, hu0, hdj0, hPm0, rfl⟩; fperm hS
  obtain ⟨hCamR, hScR⟩ := hRoR mR hRm
  obtain ⟨tInPtr, eInPtr, _, _, hInclC64, hInclH64, _, _, lTIn, lNTIn, lEIn, lNEIn, lIC, lIH,
    _, _, hTRoR, hERoR⟩ := hScR
  obtain ⟨hCapT64, hnF064, hsN064, hCapE64, hnE064, heP064, hCapS64, hsO064, hwP064,
    hCapG64, hnS064, hnV064, hmU⟩ := vkHlr_runHlr_unpack_init hm
  have hRoC := vkHlr_cameraRoAt_frame
    (P := VkHlrWorkspaceAt wsPtr tPtr ePtr sPtr capT nF0 sN0 capE nE0 eP0 capS sO0 wP0 ⋆
      VkHlrProjTriSlots tPtr capT ⋆ VkHlrProjEdgeSlots ePtr capE ⋆ VkHlrSplitSlots sPtr capS ⋆
      VkHlrOutBufAt outPtr gPtr capG nS0 nV0 ⋆ VkHlrOutSegSlots gPtr capG)
    hm (fun _ h => h ▸ hCamR)
  dsimp only [Func.wp, brep_vkhlr_run_hlr_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRoC, fun rcC hRcC hIffC => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact vkHlr_runHlr_fail_post 6#64 (Or.inr rfl) ⟨nF0, sN0, nE0, sO0, nS0, nV0, hm0⟩ hQ
    ftactic =>
    have hCamOk : VkHlrCameraOk cam := hIffC.mp hc
    clear hRoC hRcC hIffC hc hm0 hRoR mP hu0 hdj0 hPm0
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 (vkHlr_load_from_eq hm lTIn)
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 (vkHlr_load_from_eq hm lNTIn)
      fsteps_nogrp
      ftactic =>
      apply wp_call_of_spec; apply hProjT
      dsimp only [vals, Arg.val, brepVkHlrProjectFrontTrisSpec]
      refine ⟨cam, tris, BitVec.ofNat 64 nF0,
        cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
        cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN0) ⋆
        VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE nE0 eP0 ⋆ cell64 (wsPtr + 64#64) sPtr ⋆
        cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
        cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO0) ⋆
        cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP0) ⋆ VkHlrProjEdgeSlots ePtr capE ⋆
        VkHlrSplitSlots sPtr capS ⋆ cell64 outPtr gPtr ⋆
        cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
        cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆ VkHlrOutSegSlots gPtr capG ⋆ Eq mR,
        rfl, by rw [vkHlr_bv64_ofNat_toNat hCapT64]; exact hCapT,
        by rw [vkHlr_bv64_ofNat_toNat hCapT64]; fperm hmU,
        fun m0 h0 => ⟨vkHlr_cameraRoAt_frame h0 (fun _ h => h ▸ hCamR),
          vkHlr_tri3RoArrayAt_eq h0 hTRoR⟩,
        fun rcT mT hRcT hIffT hOkT hFailT => ?_⟩
      rw [vkHlr_bv64_ofNat_toNat hCapT64] at hIffT hOkT hFailT
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hRc56 : rcT = 5#64 ∨ rcT = 6#64 := hRcT.elim (fun h => absurd h hc) id
            exact vkHlr_runHlr_fail_post rcT hRc56
              (vkHlr_runHlr_fail_projT hRm hCapT64 hnF064 hsN064 hCapE64 hnE064 heP064
                hCapS64 hsO064 hwP064 hCapG64 hnS064 hnV064 (hFailT hc)) hQ
        ftactic =>
        obtain ⟨_, hTMax, hTWf, hFtCap⟩ := hIffT.mp hc
        have hmT := hOkT hc
        let ft := vkHlrProjectFrontTris cam tris
        have hFt64 : ft.length < 2 ^ 64 := Nat.lt_of_le_of_lt hFtCap hCapT64
        have hFtMax : ft.length ≤ vkHlrMaxCount :=
          Nat.le_trans (vkHlr_projectFrontTris_length_le cam tris) hTMax
        have hFtWf : ∀ r (hr : r < ft.length), VkHlrProjTriWf (ft[r]'hr) :=
          vkHlr_projectFrontTris_all_wf tris hTWf
        have lEIn' := vkHlr_load_from_sep_eq hmT lEIn
        have lNEIn' := vkHlr_load_from_sep_eq hmT lNEIn
        have lIC' := vkHlr_load_from_sep_eq hmT lIC
        clear hRcT hIffT hOkT hFailT hc hm hmU lTIn lNTIn hTRoR
        sym =>
          fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lEIn'
          fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lNEIn'
          fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lIC'
          fsteps_nogrp
          ftactic =>
          clear lEIn' lNEIn' lIC' lEIn lNEIn lIC
          apply wp_call_of_spec; apply hEmitE
          dsimp only [vals, Arg.val, brepVkHlrEmitPolySilhEdgesSpec]
          refine ⟨cam, edges, ePtr, capE, nE0, eP0,
            cell64 wsPtr tPtr ⋆ cell64 (wsPtr + 8#64) (BitVec.ofNat 64 capT) ⋆
            cell64 (wsPtr + 16#64) (BitVec.ofNat 64 ft.length) ⋆
            cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN0) ⋆
            cell64 (wsPtr + 64#64) sPtr ⋆ cell64 (wsPtr + 72#64) (BitVec.ofNat 64 capS) ⋆
            cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO0) ⋆
            cell64 (wsPtr + 88#64) (BitVec.ofNat 64 wP0) ⋆
            VkHlrProjTriArrayAt tPtr ft ⋆
            VkHlrProjTriSlots (tPtr + BitVec.ofNat 64 (96 * ft.length)) (capT - ft.length) ⋆
            VkHlrSplitSlots sPtr capS ⋆
            cell64 outPtr gPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 capG) ⋆
            cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
            cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
            VkHlrOutSegSlots gPtr capG ⋆ Eq mR,
            rfl, hCapE, by fperm hmT,
            fun m0 h0 =>
              ⟨vkHlr_cameraRoAt_frame h0 (fun _ h => h ▸ hCamR),
               vkHlr_polyEdgeRoArrayAt_eq h0 hERoR⟩,
            fun rcE mE hRcE hIffE hOkE hFailE => ?_⟩
          rw [vkHlr_bv64_ofNat_toNat hInclC64] at hIffE hOkE
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hRc56 : rcE = 5#64 ∨ rcE = 6#64 := hRcE.elim (fun h => absurd h hc) id
                exact vkHlr_runHlr_fail_post rcE hRc56
                  (vkHlr_runHlr_fail_emitE hRm hCapT64 hFt64 hsN064 hCapE64 hnE064 heP064
                    hCapS64 hsO064 hwP064 hCapG64 hnS064 hnV064 hFtCap (hFailE hc)) hQ
            ftactic =>
            obtain ⟨_, hEMax, hEWf, hPeCap⟩ := hIffE.mp hc
            have hmE := vkHlr_runHlr_unpack_eb (by fperm (hOkE hc) :
              (VkHlrEdgeBufAt (wsPtr + 32#64) ePtr capE _ eP0 ⋆ _) mE)
            let pe := vkHlrEmitPolySilhEdges cam inclC edges
            have hPe64 : pe.length < 2 ^ 64 := Nat.lt_of_le_of_lt hPeCap hCapE64
            have hPeWf : ∀ r (hr : r < pe.length), VkHlrProjEdgeWf (pe[r]'hr) :=
              vkHlr_emitPolySilhEdgesAux_all_wf 0 edges hEWf
            have hModPe := Nat.mod_eq_of_lt hPe64
            have hModG := Nat.mod_eq_of_lt hCapG64
            have lIH' := vkHlr_load_from_sep_eq (hOkE hc) lIH
            clear hRcE hIffE hOkE hFailE hc hmT hCamR hERoR lIH
            sym =>
              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lIH'
              fsteps_nogrp
              ftactic =>
              clear lIH'
              let St := VkHlrRunStatic wsPtr outPtr tPtr ePtr sPtr gPtr
                capT capE eP0 capS wP0 capG ft pe mR
              have hmESt : (St ⋆ cell64 (wsPtr + 24#64) (BitVec.ofNat 64 sN0) ⋆
                  cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO0) ⋆
                  cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
                  cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
                  VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆
                  VkHlrSplitSlots sPtr capS ⋆ VkHlrOutSegSlots gPtr capG) mE := by
                dsimp only [St, VkHlrRunStatic]; fperm hmE
              clear hmE
              floop_inv
                (inv := fun (nSegsBv, nVisBv, iBv, ()) ml =>
                  VkHlrRunOuterInv wsPtr outPtr tPtr ePtr sPtr gPtr
                    capT capE eP0 capS wP0 capG nS0 nV0 ft pe mR nSegsBv nVisBv iBv ml)
                (μ := fun (_, _, iBv, ()) => pe.length - iBv.toNat)
              · fjump
                refine ⟨[], sN0, sO0, Nat.zero_le _, Nat.zero_le _, hsN064, hsO064,
                  rfl, rfl, fun _ hr => False.elim (Nat.not_lt_zero _ hr), ?_⟩
                simp only [VkHlrOutSegArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
                  Nat.sub_zero]
                dsimp only [St] at hmESt; fperm hmESt
              · rename_i ml hOutInv ihOut
                rcases hOutInv with ⟨segs, sN, sO, hiLe, hSegCap, hsN64, hsO64, rfl, rfl,
                  hSegSnd, hmOut⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hiLt : iBv.toNat < pe.length := by rwa [hModPe] at hc
                      have hi1 := vkHlr_bv64_inc hiLt hPe64
                      have hPeAddr : ePtr + iBv * (64 : BitVec 64) =
                          ePtr + BitVec.ofNat 64 (64 * iBv.toNat) := vkHlr_bv64_mul64 ePtr iBv
                      let ROut := St ⋆ cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sO) ⋆
                        cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
                        cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
                        VkHlrOutSegArrayAt gPtr segs ⋆
                        VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segs.length))
                          (capG - segs.length)
                      apply wp_call_of_spec; apply hSplit
                      dsimp only [vals, Arg.val, brepVkHlrSplitEdgeByOccludersSpec]
                      refine ⟨pe[iBv.toNat]'hiLt, ft, BitVec.ofNat 64 sN,
                        VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆ ROut,
                        rfl, by rw [vkHlr_bv64_ofNat_toNat hCapS64]; exact hCapS,
                        by rw [vkHlr_bv64_ofNat_toNat hCapS64]; dsimp only [ROut, St]; fperm hmOut,
                        fun m0 h0 =>
                          ⟨by rw [hPeAddr]; exact vkHlr_ro_edge_of_te h0 hiLt,
                           vkHlr_ro_tri_of_te (Nat.lt_of_le_of_lt hFtCap hCapT) h0⟩,
                        fun rcS mS hRcS hOkS hFailS => ?_⟩
                      rw [vkHlr_bv64_ofNat_toNat hCapS64] at hOkS hFailS
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hRc56 : rcS = 5#64 ∨ rcS = 6#64 :=
                              hRcS.elim (fun h => absurd h hc) id
                            have hF := hFailS hc; dsimp only [ROut, St] at hF
                            exact vkHlr_runHlr_fail_post rcS hRc56
                              (vkHlr_runHlr_weaken_static hRm hCapT64 hFt64 hsN64 hCapE64 hPe64
                                heP064 hCapS64 hsO64 hwP064 hCapG64 hnS064 hnV064 hFtCap hPeCap
                                hSegCap (by fperm hF)) hQ
                        ftactic =>
                        obtain ⟨_, _, _, _, _, ys, hYsCap, hYsCov, _, hmS⟩ := hOkS hc
                        dsimp only [ROut, St] at hmS
                        have hYs64 : ys.length < 2 ^ 64 := Nat.lt_of_le_of_lt hYsCap hCapS64
                        have hModYs := Nat.mod_eq_of_lt hYs64
                        have hYs2 : 2 ≤ ys.length := hYsCov.1
                        clear hRcS hOkS hFailS hc ROut hmOut
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                          floop_inv
                            (inv := fun (nSegsK, nVisK, kBv, ()) mK =>
                              VkHlrRunInnerInv wsPtr outPtr tPtr ePtr sPtr gPtr
                                capT capE eP0 capS wP0 capG nS0 nV0 ft pe ys mR nSegsK nVisK kBv mK)
                            (μ := fun (_, _, kBv, ()) => ys.length - kBv.toNat)
                          · fjump
                            refine ⟨segs, sO,
                              by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega,
                              hSegCap, hsO64, rfl, rfl, hSegSnd, by fperm hmS⟩
                          · rename_i mK hInInv ihIn
                            rcases hInInv with ⟨segsK, sOK, hkLt, hSegKCap, hsOK64, rfl, rfl,
                              hSegKSnd, hmK⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk1 : (kBv + 1).toNat = kBv.toNat + 1 :=
                                    vkHlr_bv64_inc hkLt hYs64
                                  have hkSuccLt : kBv.toNat + 1 < ys.length := by
                                    rw [hModYs] at hc
                                    have h1 : (kBv + 1).toNat < ys.length := hc
                                    omega
                                  have hSplAddr0 : sPtr + kBv * (16 : BitVec 64) =
                                      sPtr + BitVec.ofNat 64 (16 * kBv.toNat) :=
                                    vkHlr_bv64_mul16 sPtr kBv
                                  have hSplAddr1 : sPtr + (kBv + 1) * (16 : BitVec 64) =
                                      sPtr + BitVec.ofNat 64 (16 * (kBv.toNat + 1)) := by
                                    rw [vkHlr_bv64_mul16, hk1]
                                  let RInBase := St ⋆
                                    cell64 (wsPtr + 24#64) (BitVec.ofNat 64 ys.length) ⋆
                                    cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
                                    cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
                                    VkHlrSplitSlots (sPtr + BitVec.ofNat 64 (16 * ys.length))
                                      (capS - ys.length)
                                  let RIn := RInBase ⋆ VkHlrOutSegArrayAt gPtr segsK ⋆
                                    VkHlrOutSegSlots (gPtr + BitVec.ofNat 64 (96 * segsK.length))
                                      (capG - segsK.length)
                                  apply wp_call_of_spec; apply hCls
                                  dsimp only [vals, Arg.val, brepVkHlrClassifySegmentVisSpec]
                                  refine ⟨pe[iBv.toNat]'hiLt, ys[kBv.toNat]'hkLt,
                                    ys[kBv.toNat + 1]'hkSuccLt, ft, BitVec.ofNat 64 sOK,
                                    VkHlrSplitArrayAt sPtr ys ⋆ VkHlrProjTriArrayAt tPtr ft ⋆
                                    VkHlrProjEdgeArrayAt ePtr pe ⋆ RIn,
                                    rfl, by dsimp only [RIn, RInBase, St]; fperm hmK,
                                    fun m0 h0 =>
                                      ⟨by rw [hPeAddr]; exact vkHlr_ro_edge_of_tes h0 hiLt,
                                       by rw [hSplAddr0]; exact vkHlr_ro_split_of_tes h0 hkLt,
                                       by rw [hSplAddr1]; exact vkHlr_ro_split_of_tes h0 hkSuccLt,
                                       vkHlr_ro_tri_of_tes (Nat.lt_of_le_of_lt hFtCap hCapT) h0⟩,
                                    fun vis mV hVisRc hVis1 hVis0 hVis6 => ?_⟩
                                  obtain ⟨hVisNe6, occId, hOcc64, hmV, hSegNewSnd⟩ :=
                                    vkHlr_runHlr_occ_extract hiLt hkLt hkSuccLt
                                      (Nat.lt_of_le_of_lt hFtCap hCapT) hVisRc
                                      ⟨hPeWf iBv.toNat hiLt, hYsCov.2.1.1 kBv.toNat hkLt,
                                       hYsCov.2.1.1 (kBv.toNat + 1) hkSuccLt,
                                       hYsCov.2.1.2 kBv.toNat hkSuccLt, hFtMax, hFtWf⟩
                                      hVis1 hVis0 (fun h6 => ⟨(hVis6 h6).1, trivial⟩)
                                  let segNew := vkHlrMkOutSeg (pe[iBv.toNat]'hiLt)
                                    (ys[kBv.toNat]'hkLt) (ys[kBv.toNat + 1]'hkSuccLt)
                                    vis.toNat occId
                                  clear hVisRc hVis1 hVis0 hVis6 hmK
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                    apply wp_join_group (ts := [i64, i64])
                                      (P := fun (ns', nv', ()) mNext =>
                                        VkHlrRunInnerInv wsPtr outPtr tPtr ePtr sPtr gPtr
                                          capT capE eP0 capS wP0 capG nS0 nV0 ft pe ys mR
                                          ns' nv' (kBv + 1) mNext)
                                    · rintro _Jk ⟨ns', nv', ⟨⟩⟩ mNext hInvN
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact vkHlr_loop_dec hkLt hk1
                                        · ftactic => exact hInvN
                                    · intro _Jk _hJk
                                      apply wp_join_group (ts := []) (P := fun () mT => mT = mV)
                                      · rintro _Jt ⟨⟩ mT hmT; subst mT
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hmSpW := vkHlr_runHlr_weaken_split_in hYsCap
                                                (Rest := St ⋆ cell64 (wsPtr + 24#64)
                                                    (BitVec.ofNat 64 ys.length) ⋆
                                                  cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆
                                                  cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
                                                  cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
                                                  VkHlrProjTriArrayAt tPtr ft ⋆
                                                  VkHlrProjEdgeArrayAt ePtr pe ⋆
                                                  VkHlrOutSegArrayAt gPtr segsK ⋆
                                                  VkHlrOutSegSlots (gPtr + BitVec.ofNat 64
                                                    (96 * segsK.length)) (capG - segsK.length))
                                                (by dsimp only [RIn, RInBase] at hmV; fperm hmV)
                                              exact vkHlr_runHlr_fail_post 5#64 (Or.inl rfl)
                                                (vkHlr_runHlr_weaken_static hRm hCapT64 hFt64 hYs64
                                                  hCapE64 hPe64 heP064 hCapS64 hOcc64 hwP064
                                                  hCapG64 hnS064 hnV064 hFtCap hPeCap hSegKCap
                                                  (by dsimp only [St] at hmSpW; fperm hmSpW)) hQ
                                          ftactic =>
                                          have hSegK64 := Nat.lt_of_le_of_lt hSegKCap hCapG64
                                          rw [Nat.mod_eq_of_lt hSegK64, hModG] at hc
                                          have hSegKLt : segsK.length < capG := Nat.lt_of_not_ge hc
                                          have hGPtr : gPtr + BitVec.ofNat 64 segsK.length *
                                              (96 : BitVec 64) =
                                              gPtr + BitVec.ofNat 64 (96 * segsK.length) := by
                                            rw [vkHlr_bv64_mul96, vkHlr_bv64_ofNat_toNat hSegK64]
                                          have hmV' : (VkHlrSplitArrayAt sPtr ys ⋆
                                              VkHlrProjTriArrayAt tPtr ft ⋆
                                              VkHlrProjEdgeArrayAt ePtr pe ⋆
                                              (cell64 (wsPtr + 80#64) (BitVec.ofNat 64 occId) ⋆
                                               RIn)) mV := by fperm hmV
                                          have hPeRo := vkHlr_ro_edge_of_tes hmV' hiLt
                                          have hSp0Ro := vkHlr_ro_split_of_tes hmV' hkLt
                                          have hSp1Ro := vkHlr_ro_split_of_tes hmV' hkSuccLt
                                          let TesR := cell64 (wsPtr + 80#64)
                                              (BitVec.ofNat 64 occId) ⋆ VkHlrSplitArrayAt sPtr ys ⋆
                                            VkHlrProjTriArrayAt tPtr ft ⋆
                                            VkHlrProjEdgeArrayAt ePtr pe ⋆ RInBase
                                          have hmSlot := vkHlr_runHlr_split_segSlot hSegKLt
                                            (Rest := TesR)
                                            (by dsimp only [RIn, TesR] at hmV ⊢; fperm hmV)
                                          obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8,
                                            ok9, ok10, ok11, hLdAll, hmS'⟩ :=
                                            vkHlr_store_outSegSlot segNew hPeRo.1 hPeRo.2.1
                                              hPeRo.2.2.2.1 hPeRo.2.2.2.2.1 hSp0Ro.1 hSp0Ro.2.1
                                              hSp1Ro.1 hSp1Ro.2.1 vis.isLt hPeRo.2.2.2.2.2.2.1
                                              hOcc64 hPeRo.2.2.2.2.2.2.2.1 hmSlot
                                          have hmS0 := hmS'
                                          rw [← hGPtr] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7
                                          rw [← hGPtr] at ok8 ok9 ok10 ok11 hLdAll
                                          have hVisBvEq : vis = BitVec.ofNat 64 vis.toNat :=
                                            BitVec.eq_of_toNat_eq
                                              (vkHlr_bv64_ofNat_toNat vis.isLt).symm
                                          obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l9, l10, l11⟩ :=
                                            vkHlr_runHlr_outSeg_loads (vis := vis.toNat) hiLt hkLt
                                              hkSuccLt hPeAddr hSplAddr0 hSplAddr1 hGPtr hPeRo
                                              hLdAll
                                          clear hLdAll hPeRo hSp0Ro hSp1Ro hmV' hmSlot hmV
                                          sym =>
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l0
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok0
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l1
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok1
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l2
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok2
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l3
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok3
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l4
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok4
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l5
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok5
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l6
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok6
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l7
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok7
                                            fsteps_nogrp; ftactic =>
                                              apply vkHlr_wp_store64_eq hVisBvEq ok8
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l9
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok9
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l10
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok10
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 l11
                                            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok11
                                            fsteps_nogrp
                                            ftactic =>
                                            clear l0 l1 l2 l3 l4 l5 l6 l7 l9 l10 l11
                                              ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 ok8 ok9 ok10 ok11
                                            have hAddNS : BitVec.ofNat 64 segsK.length + 1#64 =
                                                BitVec.ofNat 64 (segsK ++ [segNew]).length := by
                                              rw [List.length_append, List.length_singleton,
                                                show (1#64 : BitVec 64) = BitVec.ofNat 64 1
                                                  from rfl, vkHlr_bv64_ofNat_add]
                                            have hmNextSeg := vkHlr_runHlr_append_segMem hmS0
                                            apply wp_join_group (ts := [i64])
                                              (P := fun (nv', ()) mF =>
                                                (VkHlrOutSegArrayAt gPtr (segsK ++ [segNew]) ⋆
                                                 VkHlrOutSegSlots (gPtr + BitVec.ofNat 64
                                                     (96 * (segsK ++ [segNew]).length))
                                                   (capG - (segsK ++ [segNew]).length) ⋆ TesR) mF ∧
                                                nv' = BitVec.ofNat 64 ((segsK ++ [segNew]).filter
                                                  (fun s => s.visFlag == vkHlrVisVisible)).length)
                                            · rintro _Jv ⟨nv', ⟨⟩⟩ mF ⟨hmF, rfl⟩
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                refine ⟨segsK ++ [segNew], occId, by omega,
                                                  by simp; omega, hOcc64, hAddNS, rfl,
                                                  vkHlr_runHlr_seg_snd_snoc hSegKSnd hSegNewSnd,
                                                  by dsimp only [TesR, RInBase, St] at hmF
                                                     fperm hmF⟩
                                            · intro _Jv _hJv
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    exact ⟨by rw [hGPtr]; exact hmNextSeg,
                                                      vkHlr_runHlr_visCount_inc_bv
                                                        (by dsimp only [segNew]; rw [hc]; rfl)⟩
                                                · ftactic =>
                                                    exact ⟨by rw [hGPtr]; exact hmNextSeg,
                                                      vkHlr_runHlr_visCount_same_bv
                                                        (fun h1 => hc (BitVec.eq_of_toNat_eq h1))⟩
                                      · intro _Jt _hJt
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => rfl
                                          · ftactic => rfl
                                          · ftactic =>
                                              refine ⟨segsK, occId, by omega, hSegKCap, hOcc64,
                                                rfl, rfl, hSegKSnd,
                                                by dsimp only [RIn, RInBase, St] at hmV; fperm hmV⟩
                              · ftactic => exact vkHlr_loop_dec hiLt hi1
                              · ftactic =>
                                  have hmSpW := vkHlr_runHlr_weaken_split_in hYsCap
                                    (Rest := St ⋆
                                      cell64 (wsPtr + 24#64) (BitVec.ofNat 64 ys.length) ⋆
                                      cell64 (wsPtr + 80#64) (BitVec.ofNat 64 sOK) ⋆
                                      cell64 (outPtr + 16#64) (BitVec.ofNat 64 nS0) ⋆
                                      cell64 (outPtr + 24#64) (BitVec.ofNat 64 nV0) ⋆
                                      VkHlrProjTriArrayAt tPtr ft ⋆ VkHlrProjEdgeArrayAt ePtr pe ⋆
                                      VkHlrOutSegArrayAt gPtr segsK ⋆ VkHlrOutSegSlots
                                        (gPtr + BitVec.ofNat 64 (96 * segsK.length))
                                        (capG - segsK.length))
                                    (by dsimp only [St]; fperm hmK)
                                  unfold VkHlrRunOuterInv; rw [hi1]
                                  exact ⟨segsK, ys.length, sOK, Nat.succ_le_of_lt hiLt, hSegKCap,
                                    hYs64, hsOK64, rfl, rfl, hSegKSnd,
                                    by dsimp only [St] at hmSpW; fperm hmSpW⟩
                  · ftactic =>
                      rename_i mFin hmFin
                      have hSeg64 : segs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hSegCap hCapG64
                      have hVis64 : (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length <
                          2 ^ 64 := Nat.lt_of_le_of_lt (vkHlr_runHlr_visCount_le segs) hSeg64
                      exact hQ.val 1#64 mFin (Or.inl rfl)
                        (fun _ => ⟨hCamOk, hTMax, hEMax, hTWf, hEWf, hFtCap, hPeCap,
                          segs, sN, sO, hSegCap, hSegSnd,
                          vkHlr_runHlr_pack_ok hRm hCapT64 hFt64 hsN64 hCapE64 hPe64 heP064
                            hCapS64 hsO64 hwP064 hCapG64 hSeg64 hVis64 (by fperm hmFin)⟩)
                        (fun h => absurd rfl h)

/-! ## 3. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepVKernelHlrUnit`) -/

@[expose] public def brepVKernelHlrEnv : Env :=
  Env.ofTable brepVKernelHlrSpecs

public theorem brepVKernelHlrSegCert :
    SegCert [] brepVKernelHlr_fns brepVKernelHlrSpecs := by
  intro Γ _ hOwn
  have hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec :=
    hOwn.has (e := ⟨"brep_vkhlr_cmp_mul_u64", [i64, i64, i64, i64], [i64],
      brepVkHlrCmpMulU64Spec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hSign : Γ.Has "brep_vkhlr_sign_lin2" brepVkHlrSignLin2Spec :=
    hOwn.has (e := ⟨"brep_vkhlr_sign_lin2", [i64, i64, i64, i64], [i64],
      brepVkHlrSignLin2Spec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_check_camera", [i64], [i64],
      brepVkHlrCheckCameraSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hProjT : Γ.Has "brep_vkhlr_project_front_tris" brepVkHlrProjectFrontTrisSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_project_front_tris", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkHlrProjectFrontTrisSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hEmitE : Γ.Has "brep_vkhlr_emit_poly_silh_edges" brepVkHlrEmitPolySilhEdgesSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_emit_poly_silh_edges", [i64, i64, i64, i64, i64], [i64],
      brepVkHlrEmitPolySilhEdgesSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hCross : Γ.Has "brep_vkhlr_seg_cross_param" brepVkHlrSegCrossParamSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_seg_cross_param", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkHlrSegCrossParamSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hSort : Γ.Has "brep_vkhlr_sort_splits" brepVkHlrSortSplitsSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_sort_splits", [i64, i64], [i64],
      brepVkHlrSortSplitsSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hSplit : Γ.Has "brep_vkhlr_split_edge_by_occluders" brepVkHlrSplitEdgeByOccludersSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_split_edge_by_occluders", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkHlrSplitEdgeByOccludersSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hRay : Γ.Has "brep_vkhlr_ray_hits_tri_front" brepVkHlrRayHitsTriFrontSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_ray_hits_tri_front", [i64, i64, i64, i64], [i64],
      brepVkHlrRayHitsTriFrontSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hCls : Γ.Has "brep_vkhlr_classify_segment_vis" brepVkHlrClassifySegmentVisSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_classify_segment_vis", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkHlrClassifySegmentVisSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hMulHi : Γ.Has "brep_vkhlr_mul_i64_u64_hi" brepVkHlrMulI64U64HiSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_mul_i64_u64_hi", [i64, i64], [i64],
      brepVkHlrMulI64U64HiSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hSignQ : Γ.Has "brep_vkhlr_sign_quad_rat" brepVkHlrSignQuadRatSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_sign_quad_rat", [i64, i64, i64, i64, i64], [i64],
      brepVkHlrSignQuadRatSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hQrc : Γ.Has "brep_vkhlr_quad_root_count" brepVkHlrQuadRootCountSpec :=
    hOwn.has (e := ⟨"brep_vkhlr_quad_root_count", [i64, i64, i64, i64, i64], [i64],
      brepVkHlrQuadRootCountSpec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  have hSurfV2 : Γ.Has "brep_vkhlr_check_surf_v2" brepVkHlrCheckSurfV2Spec :=
    hOwn.has (e := ⟨"brep_vkhlr_check_surf_v2", [i64], [i64],
      brepVkHlrCheckSurfV2Spec, false⟩) (by simp [brepVKernelHlrSpecs]) (by xfree)
  simp only [TableImpl, brepVKernelHlr_fns, brepVKernelHlrSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_cmp_mul_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_sign_lin2_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_check_camera_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_classify_face_wp Γ hCam⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_project_pt_wp Γ hCam⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_project_edge_seg_wp Γ hCam⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_project_front_tris_wp Γ hCam⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_emit_poly_silh_edges_wp Γ hCam⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_emit_cyl_silh_wp Γ hCam⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_emit_sphere_silh_wp Γ hCam⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_emit_cone_silh_wp Γ hCam hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_seg_cross_param_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_sort_splits_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_split_edge_by_occluders_wp Γ hCross hSort⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_ray_hits_tri_front_wp Γ hSign⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_classify_segment_vis_wp Γ hCmp hRay⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_run_hlr_wp Γ hCam hProjT hEmitE hSplit hCls⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_mul_i64_u64_hi_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_sign_quad_rat_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_quad_root_count_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_check_surf_v2_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_curved_silhouette_wp Γ hSurfV2 hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vkhlr_ray_quadric_occlude_wp Γ hCmp hSignQ hQrc hSurfV2⟩,
    trivial⟩

public theorem brepVKernelHlrMod_checkAcyclic : brepVKernelHlrMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelHlr_allFns_wf : AllFns Fn.Wf brepVKernelHlrMod.fns := by
  simp only [AllFns, brepVKernelHlrMod, brepVKernelHlr_fns]
  exact ⟨brep_vkhlr_cmp_mul_u64_wf, brep_vkhlr_sign_lin2_wf,
    brep_vkhlr_check_camera_wf, brep_vkhlr_classify_face_wf,
    brep_vkhlr_project_pt_wf, brep_vkhlr_project_edge_seg_wf,
    brep_vkhlr_project_front_tris_wf, brep_vkhlr_emit_poly_silh_edges_wf,
    brep_vkhlr_emit_cyl_silh_wf, brep_vkhlr_emit_sphere_silh_wf,
    brep_vkhlr_emit_cone_silh_wf, brep_vkhlr_seg_cross_param_wf,
    brep_vkhlr_sort_splits_wf, brep_vkhlr_split_edge_by_occluders_wf,
    brep_vkhlr_ray_hits_tri_front_wf, brep_vkhlr_classify_segment_vis_wf,
    brep_vkhlr_run_hlr_wf, brep_vkhlr_mul_i64_u64_hi_wf,
    brep_vkhlr_sign_quad_rat_wf, brep_vkhlr_quad_root_count_wf,
    brep_vkhlr_check_surf_v2_wf, brep_vkhlr_curved_silhouette_wf,
    brep_vkhlr_ray_quadric_occlude_wf, trivial⟩

public theorem brepVKernelHlrSpecs_sigs :
    brepVKernelHlrSpecs.map SpecEntry.sig = brepVKernelHlrMod.fns.map Fn.sig := rfl

public theorem brepVKernelHlrMod_ok :
    ModuleOk brepVKernelHlrEnv brepVKernelHlrMod :=
  ModuleOk.ofCanonicalSigs brepVKernelHlrMod_checkAcyclic brepVKernelHlr_allFns_wf
    brepVKernelHlrSpecs_sigs fun Γ hSat => brepVKernelHlrSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepVKernelHlrUnit : QbeUnit :=
  ⟨brepVKernelHlrMod, brepVKernelHlrEnv, brepVKernelHlrMod_ok⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards (100% of Public Declarations) -/

#assert_std3 brep_vkhlr_run_hlr_wp
#assert_std3 brepVKernelHlrEnv
#assert_std3 brepVKernelHlrSegCert
#assert_std3 brepVKernelHlrMod_checkAcyclic
#assert_std3 brepVKernelHlr_allFns_wf
#assert_std3 brepVKernelHlrSpecs_sigs
#assert_std3 brepVKernelHlrMod_ok
#assert_std3 brepVKernelHlrUnit

end LeanQbe.T.Examples.BRep.Proofs
