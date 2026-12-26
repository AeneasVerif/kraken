/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelCallSpecs
public import LeanQbe.T.Examples.BRep.Proofs.VKernelTotalSoundness
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3CoreWp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Validate1Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Validate2Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Validate3Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Emit1Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Emit2Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Emit3Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Arch-Free Unconditional Total-Correctness `nativeSpec` Bridges for Grand V2
  (`BRep/Proofs/VKernelGrandV2CallSpecs.lean`)

Zero ISA imports, `<= std3`, `0 sorry`, `100% #assert_std3`:
1. `vkAbPackStepV3DescTotal_nativeSpec`: unconditional total correctness (`rc = 1#64`) for
   `brep_vkab_pack_step_v3_desc`, guaranteeing `VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat`
   and `StepV3SceneLiveAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat)`.
2. `vkStepV3ExportTotal_nativeSpec`: unconditional total correctness (`rc = 1#64`, ruling out ALL
   error codes `5#64` and `6#64` with ZERO post-state `StepV3ScenePtrsOk` hypothesis!) for
   `brep_stepv3_export` from `StepV3SceneLiveAt descPtr sc`, `StepV3SceneValid sc`, and sufficient
   output buffer capacity `(stepV3ExportBytes sc).length ≤ capBv.toNat ≤ stepV3MaxCap`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

private theorem gv2_stepV3_specs_nodup : (brepStepExportV3Specs.map SpecEntry.name).Nodup := by
  simp [brepStepExportV3Specs]

private theorem gv2_stepV3_env_has {e : SpecEntry} (hmem : e ∈ brepStepExportV3Specs)
    (hnoex : e.noExit = false) : brepStepExportV3Env.Has e.name e.spec :=
  (Env.Sat.ofTable_self gv2_stepV3_specs_nodup).has_of_noExit_false hmem hnoex

private theorem gv2_stepV3_ap242_bv_eq {flags : Nat} (hFl : flags ≤ stepV3MaxFlags) :
    decide (((BitVec.ofNat 64 flags &&& (1 : BitVec 64)).toNat) ≠ 0) = stepV3IsAp242 flags := by
  have hM : stepV3MaxFlags = 3 := rfl
  rcases (by omega : flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3) with rfl | rfl | rfl | rfl <;>
    decide

private theorem gv2_stepV3_export_bytes_concat (sc : StepV3SceneModel) :
    [] ++ stepV3HeaderBytes (stepV3IsAp242 sc.flags) ++ stepV3VertsPtsBytes sc ++
      stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
      stepV3FacesShellsBytes sc ++ stepV3SolidsAbsrBytes sc ++ stepV3FooterBytes =
    stepV3ExportBytes sc := by
  unfold stepV3ExportBytes stepV3FacesShellsSolidsBytes stepV3FacesShellsBytes stepV3SolidsAbsrBytes
  simp only [List.nil_append, List.append_assoc]

private theorem gv2_stepV3_wp_call_emit_header_ap {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aBuf aCap aPos aAp : Arg Val i64} {buf cap pos : BitVec 64} {flags : Nat}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_header" brepStepV3EmitHeaderSpec)
    (hFl : flags ≤ stepV3MaxFlags)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hAp : aAp.val = BitVec.ofNat 64 flags &&& (1 : BitVec 64) := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3HeaderBytes (stepV3IsAp242 flags)) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_header" (aBuf, aCap, aPos, aAp, PUnit.unit) k) m := by
  refine stepV3_wp_call_emit_header hHas hm hBuf hCap hPos hAp fun p' m' h' => ?_
  rw [gv2_stepV3_ap242_bv_eq hFl] at h'; exact hk p' m' h'

public section

/-- **1. Unconditional Total-Correctness `nativeSpec` for `brep_vkab_pack_step_v3_desc`:**
Given a watertight cone-valid `VkabShellModel sh` with fitting source/target capacities and
`stepFlags.toNat ≤ vkabStepMaxFlags`, `brep_vkab_pack_step_v3_desc` UNCONDITIONALLY returns
`1#64` and writes `VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat`, which directly implies
`StepV3SceneLiveAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat)`! -/
theorem vkAbPackStepV3DescTotal_nativeSpec
    {hdrPtr bufsPtr sbPtr stepFlags descPtr : BitVec 64}
    {sh : VkabShellModel} {srcCaps dstCaps : VkabShellCaps} {R : Mem 64 → Prop}
    {m : Mem 64} {X : XPost}
    (hhNe : hdrPtr ≠ 0#64) (hbNe : bufsPtr ≠ 0#64) (hsbNe : sbPtr ≠ 0#64) (hdNe : descPtr ≠ 0#64)
    (hFl : stepFlags.toNat ≤ vkabStepMaxFlags)
    (hWt : VkabShellWatertight sh) (hSrc : VkabShellCapsFit sh.hdr srcCaps)
    (hDst : VkabStepV3BufCapsFit sh.hdr dstCaps) (hCones : VkabShellConesOk sh stepFlags.toNat)
    (hVertId : ∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).geomVertId = i)
    (hHdr : VkabShellHdrRoAt hdrPtr sh.hdr m) (hBufs : VkabShellBufsRoAt bufsPtr sh srcCaps m)
    (hRRo : ∀ mR, R mR →
      VkabShellHdrRoAt hdrPtr sh.hdr mR ∧ VkabShellBufsRoAt bufsPtr sh srcCaps mR)
    (hTgt : VkabStepV3TargetRegion sbPtr descPtr sh.hdr dstCaps R m) :
    brepVKernelAnalyticBoolUnit.nativeSpec "brep_vkab_pack_step_v3_desc"
      vkAbPackStepV3DescNativeArgs (hdrPtr, bufsPtr, sbPtr, stepFlags, descPtr, ()) m
      (fun rets m' =>
        rets.1 = 1#64 ∧
        (VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat ⋆ R) m' ∧
        (StepV3SceneLiveAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆ R) m') X := by
  obtain ⟨body, hmem, hwp⟩ :=
    vkAbPackStepV3Desc_nativeSpec (X := X) hhNe hbNe hsbNe hdNe hHdr hBufs hRRo hTgt
  refine ⟨body, hmem, wp_mono (fun rets m' ⟨_, hIff, hPack⟩ => ?_) (fun _ _ _ _ h => h) _ _ hwp⟩
  have hOk : rets.1 = 1#64 := hIff.mpr ⟨hFl, hWt, hSrc, hDst, hCones⟩
  have hP := hPack hOk
  exact ⟨hOk, hP, sep_mono (fun _ h =>
    vkab_packed_desc_implies_stepV3SceneLiveAt hWt hFl hVertId h) hP⟩

/-- **2. Unconditional Total-Correctness `nativeSpec` for `brep_stepv3_export`:**
Given `StepV3SceneValid sc`, live non-NULL packed scene `StepV3SceneLiveAt descPtr sc`, and
sufficient output capacity `(stepV3ExportBytes sc).length ≤ capBv.toNat ≤ stepV3MaxCap`,
`brep_stepv3_export` UNCONDITIONALLY returns **`1#64`** (ruling out ALL failure codes `5#64`/`6#64`
with ZERO post-state pointer assumptions!) and writes exact ISO 10303-21 `stepV3ExportBytes sc`
into `bufPtr`! -/
theorem vkStepV3ExportTotal_nativeSpec
    {descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sc : StepV3SceneModel} {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hOutNe : outLenPtr ≠ 0#64) (hDescNe : descPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hValid : StepV3SceneValid sc)
    (hCapLe : capBv.toNat ≤ stepV3MaxCap)
    (hFit : (stepV3ExportBytes sc).length ≤ capBv.toNat)
    (hm : (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
      StepV3SceneLiveAt descPtr sc ⋆ R) m) :
    brepStepExportV3Unit.nativeSpec "brep_stepv3_export" vkStepV3ExportNativeArgs
      (descPtr, bufPtr, capBv, outLenPtr, ()) m
      (fun rets m' =>
        rets.1 = 1#64 ∧
        (bytes bufPtr (stepV3ExportBytes sc) ⋆
          region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
            (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m') X := by
  have hMem : brep_stepv3_export ∈ brepStepExportV3Mod.fns := by
    simp [brepStepExportV3Mod, brepStepExportV3_fns]
  refine ⟨brep_stepv3_export.body, hMem, ?_⟩
  have hValCV : brepStepExportV3Env.Has "brep_stepv3_validate_counts_verts"
      brepStepV3ValidateCountsVertsSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_validate_counts_verts", [i64], [i64],
      brepStepV3ValidateCountsVertsSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hValEP : brepStepExportV3Env.Has "brep_stepv3_validate_edges_pcurves"
      brepStepV3ValidateEdgesPcurvesSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_validate_edges_pcurves", [i64], [i64],
      brepStepV3ValidateEdgesPcurvesSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hValF : brepStepExportV3Env.Has "brep_stepv3_validate_faces"
      brepStepV3ValidateFacesSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_validate_faces", [i64], [i64],
      brepStepV3ValidateFacesSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hValSS : brepStepExportV3Env.Has "brep_stepv3_validate_shells_solids"
      brepStepV3ValidateShellsSolidsSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_validate_shells_solids", [i64], [i64],
      brepStepV3ValidateShellsSolidsSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hValLp : brepStepExportV3Env.Has "brep_stepv3_validate_loops"
      brepStepV3ValidateLoopsSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_validate_loops", [i64], [i64],
      brepStepV3ValidateLoopsSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hValTw : brepStepExportV3Env.Has "brep_stepv3_validate_twins"
      brepStepV3ValidateTwinsSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_validate_twins", [i64], [i64],
      brepStepV3ValidateTwinsSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hHdr : brepStepExportV3Env.Has "brep_stepv3_emit_header" brepStepV3EmitHeaderSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_emit_header", [i64, i64, i64, i64], [i64],
      brepStepV3EmitHeaderSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hRootsB : brepStepExportV3Env.Has "brep_stepv3_emit_roots_b" brepStepV3EmitRootsBSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_emit_roots_b", [i64, i64, i64, i64], [i64],
      brepStepV3EmitRootsBSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hVP : brepStepExportV3Env.Has "brep_stepv3_emit_verts_pts" brepStepV3EmitVertsPtsSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_emit_verts_pts", [i64, i64, i64, i64], [i64],
      brepStepV3EmitVertsPtsSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hPC : brepStepExportV3Env.Has "brep_stepv3_emit_pcurves" brepStepV3EmitPcurvesSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_emit_pcurves", [i64, i64, i64, i64], [i64],
      brepStepV3EmitPcurvesSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hEHL : brepStepExportV3Env.Has "brep_stepv3_emit_edges_hes_loops"
      brepStepV3EmitEdgesHesLoopsSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_emit_edges_hes_loops", [i64, i64, i64, i64], [i64],
      brepStepV3EmitEdgesHesLoopsSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hFS : brepStepExportV3Env.Has "brep_stepv3_emit_faces_shells"
      brepStepV3EmitFacesShellsSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_emit_faces_shells", [i64, i64, i64, i64], [i64],
      brepStepV3EmitFacesShellsSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hSA : brepStepExportV3Env.Has "brep_stepv3_emit_solids_absr"
      brepStepV3EmitSolidsAbsrSpec :=
    gv2_stepV3_env_has (e := ⟨"brep_stepv3_emit_solids_absr", [i64, i64, i64, i64], [i64],
      brepStepV3EmitSolidsAbsrSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  dsimp only [brep_stepv3_export, Func.wp, brep_stepv3_export_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exfalso; have hGt : (0x0FFFFFFFFFFFFFFF : BitVec 64).toNat < capBv.toNat := by assumption
        have hEq : (0x0FFFFFFFFFFFFFFF : BitVec 64).toNat = stepV3MaxCap := rfl
        omega
    · ftactic =>
        rename_i _ m1 hm1R _ _
        have hmLive1 : (StepV3SceneLiveAt descPtr sc ⋆
            (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m1 := by fperm hm1R
        have hmAt1 : (StepV3SceneAt descPtr sc ⋆
            (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m1 :=
          stepV3SceneLiveAt_to_sceneAt hmLive1
        apply stepV3_wp_call_validate_counts_verts hValCV hmAt1
        intro rc1 hD1 hO1 hF1
        sym =>
          fsteps_nogrp
          · ftactic =>
              exfalso
              have h6 : rc1 = 6#64 := by
                rcases hD1 with rfl | rfl
                · exact absurd rfl (by assumption)
                · rfl
              exact hF1 h6 ⟨⟨hValid.1.1.1, hValid.1.1.2.1⟩, hmLive1⟩
          · ftactic =>
              have hCV : StepV3CountsVertsValid sc := ⟨hValid.1.1.1, hValid.1.1.2.1⟩
              clear hD1 hO1 hF1 hmAt1
              apply stepV3_wp_call_validate_edges_pcurves hValEP hCV hmLive1
              intro rc2 hD2 hO2 hF2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exfalso
                    have h6 : rc2 = 6#64 := by
                      rcases hD2 with rfl | rfl
                      · exact absurd rfl (by assumption)
                      · rfl
                    exact hF2 h6 hValid.1.1
                · ftactic =>
                    have hVE : StepV3VertsEdgesValid sc := hValid.1.1
                    clear hD2 hO2 hF2 hCV
                    apply stepV3_wp_call_validate_faces hValF hVE hmLive1
                    intro rc3 hD3 hO3 hF3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exfalso
                          have h6 : rc3 = 6#64 := by
                            rcases hD3 with rfl | rfl
                            · exact absurd rfl (by assumption)
                            · rfl
                          exact hF3 h6 ⟨hValid.1.1, hValid.1.2.1⟩
                      · ftactic =>
                          have hFO : StepV3FacesOnlyValid sc := ⟨hValid.1.1, hValid.1.2.1⟩
                          clear hD3 hO3 hF3 hVE
                          apply stepV3_wp_call_validate_shells_solids hValSS hFO hmLive1
                          intro rc4 hD4 hO4 hF4
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exfalso
                                have h6 : rc4 = 6#64 := by
                                  rcases hD4 with rfl | rfl
                                  · exact absurd rfl (by assumption)
                                  · rfl
                                exact hF4 h6 hValid.1
                            · ftactic =>
                                have hFSV : StepV3FacesShellsValid sc := hValid.1
                                clear hD4 hO4 hF4 hFO
                                apply stepV3_wp_call_validate_loops hValLp hFSV hmLive1
                                intro rc5 hD5 hO5 hF5
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exfalso
                                      have h6 : rc5 = 6#64 := by
                                        rcases hD5 with rfl | rfl
                                        · exact absurd rfl (by assumption)
                                        · rfl
                                      exact hF5 h6 hValid.2
                                  · ftactic =>
                                      have hLO := hO5 (by assumption)
                                      clear hD5 hO5 hF5
                                      apply stepV3_wp_call_validate_twins hValTw hFSV hLO hmLive1
                                      intro rc6 hD6 hO6 hF6
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exfalso
                                            have h6 : rc6 = 6#64 := by
                                              rcases hD6 with rfl | rfl
                                              · exact absurd rfl (by assumption)
                                              · rfl
                                            exact hF6 h6 hValid.2
                                        · ftactic =>
                                            have hFlMax : sc.flags ≤ stepV3MaxFlags := hFSV.1.1.1
                                            clear hD6 hO6 hF6 hLO hFSV
                                            have lfl : loadVal m1 i64 (descPtr + 176#64) =
                                                some (BitVec.ofNat 64 sc.flags) := by
                                              have hScIn := stepV3SceneLiveAt_in_frame hmLive1
                                              rcases hScIn.1 with
                                                ⟨_, _, _, _, _, _, _, _, _, _, _, _,
                                                 _, _, _, _, _, _, _, _, _, _, _,
                                                 _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                                                 _, _, _, _, _, _, _, _, lfl0,
                                                 _, _, _, _, _, _, _, _, _, _, _⟩
                                              exact lfl0
                                            have hmB0 : (StepV3BufState bufPtr capBv.toNat 0#64 [] ⋆
                                                (StepV3SceneLiveAt descPtr sc ⋆
                                                  (cell64 outLenPtr 0#64 ⋆ R))) m1 := by
                                              have hReg : (region bufPtr capBv.toNat ⋆
                                                  (StepV3SceneLiveAt descPtr sc ⋆
                                                    (cell64 outLenPtr 0#64 ⋆ R))) m1 := by
                                                fperm hmLive1
                                              exact stepV3BufState_init hCapLe hReg
                                            clear hmLive1
                                            apply stepV3_wp_load64 lfl
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                clear lfl
                                                apply gv2_stepV3_wp_call_emit_header_ap hHdr
                                                  hFlMax hmB0
                                                intro p1 m2 h2
                                                have h2' : (StepV3BufState bufPtr capBv.toNat p1
                                                    ([] ++ stepV3HeaderBytes
                                                      (stepV3IsAp242 sc.flags)) ⋆
                                                    StepV3SceneLiveAt descPtr sc ⋆
                                                    (cell64 outLenPtr 0#64 ⋆ R)) m2 := by fperm h2
                                                apply stepV3_wp_call_emit_verts_pts hVP hValid h2'
                                                intro p2 m3 h3
                                                apply stepV3_wp_call_emit_pcurves hPC hValid h3
                                                intro p3 m4 h4
                                                apply stepV3_wp_call_emit_edges_hes_loops
                                                  hEHL hValid h4
                                                intro p4 m5 h5
                                                apply stepV3_wp_call_emit_faces_shells hFS hValid h5
                                                intro p5 m6 h6
                                                apply stepV3_wp_call_emit_solids_absr hSA hValid h6
                                                intro p6 m7 h7
                                                have h7' : (StepV3BufState bufPtr capBv.toNat p6
                                                    ([] ++ stepV3HeaderBytes
                                                      (stepV3IsAp242 sc.flags) ++
                                                      stepV3VertsPtsBytes sc ++
                                                      stepV3PcurvesBytes sc ++
                                                      stepV3EdgesHesLoopsBytes sc ++
                                                      stepV3FacesShellsBytes sc ++
                                                      stepV3SolidsAbsrBytes sc) ⋆
                                                    (StepV3SceneLiveAt descPtr sc ⋆
                                                      (cell64 outLenPtr 0#64 ⋆ R))) m7 := by
                                                  fperm h7
                                                apply stepV3_wp_call_emit_roots_b hRootsB h7'
                                                  (mode := 1#64)
                                                intro p7 m8 h8
                                                have h1ne0 : (1#64 : BitVec 64).toNat ≠ 0 := by
                                                  decide
                                                rw [ite_eq_right h1ne0,
                                                  gv2_stepV3_export_bytes_concat] at h8
                                                clear hmB0 h2 h2' h3 h4 h5 h6 h7 h7' h1ne0
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exfalso
                                                      have hOvf : p7 = stepV3Ovf := by assumption
                                                      subst hOvf
                                                      obtain ⟨hLt, _⟩ :=
                                                        stepV3BufState_extract_ovf h8
                                                      omega
                                                  · ftactic =>
                                                      rename_i m9 hm9
                                                      have hNeOvf : p7 ≠ stepV3Ovf := by assumption
                                                      obtain ⟨_, _, hPosEq, hAct⟩ :=
                                                        stepV3BufState_active_elim hNeOvf hm9
                                                      rw [hPosEq] at hAct
                                                      exact ⟨rfl, by fperm hAct⟩

#assert_std3 vkAbPackStepV3DescTotal_nativeSpec
#assert_std3 vkStepV3ExportTotal_nativeSpec

end

end LeanQbe.T.Examples.BRep.Proofs
