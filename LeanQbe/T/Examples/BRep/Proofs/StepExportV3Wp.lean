/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Math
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
# Top-Level `brep_stepv3_export` WP, Full `33`-Fn `SegCert` & End-to-End Theorems
  (`BRep/Proofs/StepExportV3Wp.lean`)

Closes the Stage V4b Dual-Arch Verified Pure-GPR Canonical AP214 Ed.3 / AP242 STEP Exporter v3
(`<= std3`, `0 sorry`, `100%` `#assert_std3`, FrameCalc V2.10 — zero `bv_omega`, zero `sep_ac`):
* `brep_stepv3_export_wp` (`33`): fail-closed NULL guards, overflow-safe capacity checks
  (`BREP_ERR_CAPACITY = 5`), upfront watertightness + 5-surface + 5-curve validation, and exact
  byte-for-byte correspondence with `stepV3ExportBytes sc`.
* `brepStepExportV3SegCert`: complete unconditional `33`-function
  `SegCert [] brepStepExportV3_fns brepStepExportV3Specs`.
* `brep_stepv3_export_soundness`: end-to-end semantic theorem combining valid AP214/AP242 framing,
  `stepV3_complex_entities_sorted`, `stepV3_ids_unique_and_disjoint`,
  `stepV3_wr5_void_shells_valid` (AIC 514 `WR5`), and `stepV3_validate_shell_watertight_sound`
  (including unconditional `CReal` cone bound `0 < ang < cPi / 2` and non-spindle torus).
* `brep_stepv3_export_complete`: anti-stub completeness theorem.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.Flint.Ref
open scoped LeanQbe.T.FC

/-! ## 1. Helper Lemmas & Function `33`: `brep_stepv3_export_wp` -/

private theorem stepV3_ap242_bv_eq {flags : Nat} (hFl : flags ≤ stepV3MaxFlags) :
    decide (((BitVec.ofNat 64 flags &&& (1 : BitVec 64)).toNat) ≠ 0) = stepV3IsAp242 flags := by
  have hM : stepV3MaxFlags = 3 := rfl
  rcases (by omega : flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3) with rfl | rfl | rfl | rfl <;>
    decide

private theorem stepV3_wp_store64_cell {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {a v0 v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (cell64 a v0 ⋆ R) m)
    (hk : ∀ m', (cell64 a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  have hst := store_cell (t := i64) (a := a) (v0 := v0) (v := v) (by decide) hm
  exact ⟨hst.1, hk _ hst.2⟩

private theorem stepV3_wp_store64_cell_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {a v0 : BitVec 64} {imm : Int} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (cell64 a v0 ⋆ R) m)
    (hk : ∀ m', (cell64 a (BitVec.ofInt 64 imm) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm imm) (Arg.var a) k) m := by
  have hst := store_cell (t := i64) (a := a) (v0 := v0) (v := BitVec.ofInt 64 imm) (by decide) hm
  exact ⟨hst.1, hk _ hst.2⟩

private theorem stepV3_export_bytes_concat (sc : StepV3SceneModel) :
    [] ++ stepV3HeaderBytes (stepV3IsAp242 sc.flags) ++ stepV3VertsPtsBytes sc ++
      stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
      stepV3FacesShellsBytes sc ++ stepV3SolidsAbsrBytes sc ++ stepV3FooterBytes =
    stepV3ExportBytes sc := by
  unfold stepV3ExportBytes stepV3FacesShellsSolidsBytes stepV3FacesShellsBytes stepV3SolidsAbsrBytes
  simp only [List.nil_append, List.append_assoc]

private theorem stepV3_not_live_of_not_ptrs {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hNo : ¬ StepV3ScenePtrsOk descPtr sc m) :
    ¬ (StepV3SceneLiveAt descPtr sc ⋆ R) m :=
  fun hL => hNo (stepV3SceneLiveAt_in_frame hL).2

private theorem stepV3_not_scene_of_not_cv {sc : StepV3SceneModel}
    (h : ¬ StepV3CountsVertsValid sc) : ¬ StepV3SceneValid sc :=
  fun hV => h ⟨hV.1.1.1, hV.1.1.2.1⟩

private theorem stepV3_not_scene_of_not_ve {sc : StepV3SceneModel}
    (h : ¬ StepV3VertsEdgesValid sc) : ¬ StepV3SceneValid sc :=
  fun hV => h hV.1.1

private theorem stepV3_not_scene_of_not_fo {sc : StepV3SceneModel}
    (h : ¬ StepV3FacesOnlyValid sc) : ¬ StepV3SceneValid sc :=
  fun hV => h ⟨hV.1.1, hV.1.2.1⟩

private theorem stepV3_not_scene_of_not_fs {sc : StepV3SceneModel}
    (h : ¬ StepV3FacesShellsValid sc) : ¬ StepV3SceneValid sc :=
  fun hV => h hV.1

private theorem stepV3_not_scene_of_not_lt {sc : StepV3SceneModel}
    (h : ¬ StepV3LoopsTwinsValid sc) : ¬ StepV3SceneValid sc :=
  fun hV => h hV.2

private theorem stepV3_cap_gt_max {capBv : BitVec 64}
    (h : (0x0FFFFFFFFFFFFFFF : BitVec 64).toNat < capBv.toNat) : stepV3MaxCap < capBv.toNat := h

private theorem stepV3_cap_le_max {capBv : BitVec 64}
    (h : ¬ (0x0FFFFFFFFFFFFFFF : BitVec 64).toNat < capBv.toNat) : capBv.toNat ≤ stepV3MaxCap :=
  Nat.le_of_not_lt h

private theorem stepV3_wp_call_emit_header_ap {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aAp : Arg Val i64} {buf cap pos : BitVec 64} {flags : Nat}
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
  rw [stepV3_ap242_bv_eq hFl] at h'; exact hk p' m' h'

/-- 33. `brep_stepv3_export_wp` (top-level verified AP214 Ed.3 / AP242 STEP v3 serializer). -/
public theorem brep_stepv3_export_wp (Γ : Env)
    (hValCV : Γ.Has "brep_stepv3_validate_counts_verts" brepStepV3ValidateCountsVertsSpec)
    (hValEP : Γ.Has "brep_stepv3_validate_edges_pcurves" brepStepV3ValidateEdgesPcurvesSpec)
    (hValF : Γ.Has "brep_stepv3_validate_faces" brepStepV3ValidateFacesSpec)
    (hValSS : Γ.Has "brep_stepv3_validate_shells_solids" brepStepV3ValidateShellsSolidsSpec)
    (hValLp : Γ.Has "brep_stepv3_validate_loops" brepStepV3ValidateLoopsSpec)
    (hValTw : Γ.Has "brep_stepv3_validate_twins" brepStepV3ValidateTwinsSpec)
    (hHdr : Γ.Has "brep_stepv3_emit_header" brepStepV3EmitHeaderSpec)
    (hRootsB : Γ.Has "brep_stepv3_emit_roots_b" brepStepV3EmitRootsBSpec)
    (hVP : Γ.Has "brep_stepv3_emit_verts_pts" brepStepV3EmitVertsPtsSpec)
    (hPC : Γ.Has "brep_stepv3_emit_pcurves" brepStepV3EmitPcurvesSpec)
    (hEHL : Γ.Has "brep_stepv3_emit_edges_hes_loops" brepStepV3EmitEdgesHesLoopsSpec)
    (hFS : Γ.Has "brep_stepv3_emit_faces_shells" brepStepV3EmitFacesShellsSpec)
    (hSA : Γ.Has "brep_stepv3_emit_solids_absr" brepStepV3EmitSolidsAbsrSpec) :
    ∀ xs m Q X, brepStepV3ExportSpec xs m Q X →
      Func.wp Γ brep_stepv3_export.body xs m Q X := by
  dsimp [brep_stepv3_export]
  rintro ⟨descPtr, bufPtr, capBv, outLenPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, brep_stepv3_export_body]
  rcases hPre with ⟨hNull, hQ⟩ | ⟨hOutNz, hNullDB, oldLen, R, hm, hQ⟩ |
    ⟨hOutNz, hDescNz, hBufNz, sc, oldLen, R, hm, hQ⟩
  · sym => fsteps_nogrp
  · rcases hNullDB with rfl | rfl
    · sym =>
        fsteps_nogrp
        ftactic => assumption
    · sym =>
        fsteps_nogrp
        · ftactic => assumption
        · ftactic => assumption
  · have hHold : StepV3HoldQ (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          StepV3SceneValid sc ∧ capBv.toNat ≤ stepV3MaxCap ∧
          (stepV3ExportBytes sc).length ≤ capBv.toNat ∧
          (bytes bufPtr (stepV3ExportBytes sc) ⋆
            region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
              (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
            StepV3SceneLiveAt descPtr sc ⋆ R) m') →
        (rc = 5#64 →
          (stepV3MaxCap < capBv.toNat ∨
            (StepV3SceneValid sc ∧ capBv.toNat < (stepV3ExportBytes sc).length)) ∧
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
            StepV3SceneAt descPtr sc ⋆ R) m') →
        (rc = 6#64 →
          capBv.toNat ≤ stepV3MaxCap ∧
          (¬ StepV3SceneValid sc ∨
            ¬ (StepV3SceneLiveAt descPtr sc ⋆
                (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m') ∧
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
            StepV3SceneAt descPtr sc ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i _ m1 hm1R _ _
          exact hHold.val 5#64 m1 (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))
            (fun _ => ⟨Or.inl (stepV3_cap_gt_max (by assumption)), by fperm hm1R⟩)
            (fun h => absurd h (by decide))
      · ftactic =>
                rename_i _ m1 hm1R _ _
                have hm1 : (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
                    StepV3SceneAt descPtr sc ⋆ R) m1 := by fperm hm1R
                have hCapLe := stepV3_cap_le_max (by assumption)
                have hmSc1 : (StepV3SceneAt descPtr sc ⋆
                    (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m1 := by fperm hm1
                apply stepV3_wp_call_validate_counts_verts hValCV hmSc1
                intro rc1 hD1 hO1 hF1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h6 : rc1 = 6#64 := by
                        rcases hD1 with rfl | rfl
                        · exact absurd rfl (by assumption)
                        · rfl
                      have hFail1 := hF1 h6
                      exact hHold.val 6#64 _ (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
                        (fun h => absurd h (by decide))
                        (fun _ => ⟨hCapLe, by
                          by_cases hV : StepV3SceneValid sc
                          · exact Or.inr fun hL => hFail1 ⟨⟨hV.1.1.1, hV.1.1.2.1⟩, hL⟩
                          · exact Or.inl hV, by fperm hm1⟩)
                  · ftactic =>
                      have h1 : rc1 = 1#64 := by assumption
                      obtain ⟨hCV, hmLive1⟩ := hO1 h1
                      clear hD1 hO1 hF1 h1 hmSc1 hm1
                      apply stepV3_wp_call_validate_edges_pcurves hValEP hCV hmLive1
                      intro rc2 hD2 hO2 hF2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h6 : rc2 = 6#64 := by
                              rcases hD2 with rfl | rfl
                              · exact absurd rfl (by assumption)
                              · rfl
                            exact hHold.val 6#64 _ (Or.inr (Or.inr rfl))
                              (fun h => absurd h (by decide))
                              (fun h => absurd h (by decide))
                              (fun _ => ⟨hCapLe, Or.inl (stepV3_not_scene_of_not_ve (hF2 h6)),
                                by have hAt := stepV3SceneLiveAt_to_sceneAt hmLive1; fperm hAt⟩)
                        · ftactic =>
                            have hVE := hO2 (by assumption)
                            clear hD2 hO2 hF2 hCV
                            apply stepV3_wp_call_validate_faces hValF hVE hmLive1
                            intro rc3 hD3 hO3 hF3
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have h6 : rc3 = 6#64 := by
                                    rcases hD3 with rfl | rfl
                                    · exact absurd rfl (by assumption)
                                    · rfl
                                  exact hHold.val 6#64 _ (Or.inr (Or.inr rfl))
                                    (fun h => absurd h (by decide))
                                    (fun h => absurd h (by decide))
                                    (fun _ => ⟨hCapLe,
                                      Or.inl (stepV3_not_scene_of_not_fo (hF3 h6)),
                                      by have hAt := stepV3SceneLiveAt_to_sceneAt hmLive1
                                         fperm hAt⟩)
                              · ftactic =>
                                  have hFO := hO3 (by assumption)
                                  clear hD3 hO3 hF3 hVE
                                  apply stepV3_wp_call_validate_shells_solids hValSS hFO hmLive1
                                  intro rc4 hD4 hO4 hF4
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have h6 : rc4 = 6#64 := by
                                          rcases hD4 with rfl | rfl
                                          · exact absurd rfl (by assumption)
                                          · rfl
                                        exact hHold.val 6#64 _ (Or.inr (Or.inr rfl))
                                          (fun h => absurd h (by decide))
                                          (fun h => absurd h (by decide))
                                          (fun _ => ⟨hCapLe,
                                            Or.inl (stepV3_not_scene_of_not_fs (hF4 h6)),
                                            by have hAt := stepV3SceneLiveAt_to_sceneAt hmLive1
                                               fperm hAt⟩)
                                    · ftactic =>
                                        have hFSV := hO4 (by assumption)
                                        clear hD4 hO4 hF4 hFO
                                        apply stepV3_wp_call_validate_loops hValLp hFSV hmLive1
                                        intro rc5 hD5 hO5 hF5
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have h6 : rc5 = 6#64 := by
                                                rcases hD5 with rfl | rfl
                                                · exact absurd rfl (by assumption)
                                                · rfl
                                              exact hHold.val 6#64 _ (Or.inr (Or.inr rfl))
                                                (fun h => absurd h (by decide))
                                                (fun h => absurd h (by decide))
                                                (fun _ => ⟨hCapLe,
                                                  Or.inl (stepV3_not_scene_of_not_lt (hF5 h6)),
                                                  by have hAt :=
                                                       stepV3SceneLiveAt_to_sceneAt hmLive1
                                                     fperm hAt⟩)
                                          · ftactic =>
                                              have hLO := hO5 (by assumption)
                                              clear hD5 hO5 hF5
                                              apply stepV3_wp_call_validate_twins hValTw hFSV hLO
                                                hmLive1
                                              intro rc6 hD6 hO6 hF6
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have h6 : rc6 = 6#64 := by
                                                      rcases hD6 with rfl | rfl
                                                      · exact absurd rfl (by assumption)
                                                      · rfl
                                                    exact hHold.val 6#64 _ (Or.inr (Or.inr rfl))
                                                      (fun h => absurd h (by decide))
                                                      (fun h => absurd h (by decide))
                                                      (fun _ => ⟨hCapLe,
                                                        Or.inl
                                                          (stepV3_not_scene_of_not_lt (hF6 h6)),
                                                        by have hAt :=
                                                             stepV3SceneLiveAt_to_sceneAt hmLive1
                                                           fperm hAt⟩)
                                                · ftactic =>
                                                    have hLT := hO6 (by assumption)
                                                    have hValid : StepV3SceneValid sc :=
                                                      ⟨hFSV, hLT⟩
                                                    have hFlMax : sc.flags ≤ stepV3MaxFlags :=
                                                      hFSV.1.1.1
                                                    clear hD6 hO6 hF6 hLO hFSV hLT
                                                    have lfl : loadVal m1 i64 (descPtr + 176#64) =
                                                        some (BitVec.ofNat 64 sc.flags) := by
                                                      have hScIn :=
                                                        stepV3SceneLiveAt_in_frame hmLive1
                                                      rcases hScIn.1 with
                                                        ⟨_, _, _, _, _, _, _, _, _, _, _, _,
                                                         _, _, _, _, _, _, _, _, _, _, _,
                                                         _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                                                         _, _, _, _, _, _, _, _, lfl0,
                                                         _, _, _, _, _, _, _, _, _, _, _⟩
                                                      exact lfl0
                                                    have hmB0 : (StepV3BufState bufPtr capBv.toNat
                                                        0#64 [] ⋆ StepV3SceneLiveAt descPtr sc ⋆
                                                        (cell64 outLenPtr 0#64 ⋆ R)) m1 := by
                                                      have hReg : (region bufPtr capBv.toNat ⋆
                                                          (StepV3SceneLiveAt descPtr sc ⋆
                                                            (cell64 outLenPtr 0#64 ⋆ R))) m1 := by
                                                        fperm hmLive1
                                                      have hInit := stepV3BufState_init hCapLe hReg
                                                      fperm hInit
                                                    clear hmLive1
                                                    apply stepV3_wp_load64 lfl
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        clear lfl
                                                        have hmB0' : (StepV3BufState bufPtr
                                                            capBv.toNat 0#64 [] ⋆
                                                            (StepV3SceneLiveAt descPtr sc ⋆
                                                              (cell64 outLenPtr 0#64 ⋆ R))) m1 := by
                                                          fperm hmB0
                                                        apply stepV3_wp_call_emit_header_ap hHdr
                                                          hFlMax hmB0'
                                                        intro p1 m2 h2
                                                        have h2' : (StepV3BufState bufPtr
                                                            capBv.toNat p1
                                                            ([] ++ stepV3HeaderBytes
                                                              (stepV3IsAp242 sc.flags)) ⋆
                                                            StepV3SceneLiveAt descPtr sc ⋆
                                                            (cell64 outLenPtr 0#64 ⋆ R)) m2 := by
                                                          fperm h2
                                                        apply stepV3_wp_call_emit_verts_pts hVP
                                                          hValid h2'
                                                        intro p2 m3 h3
                                                        apply stepV3_wp_call_emit_pcurves hPC
                                                          hValid h3
                                                        intro p3 m4 h4
                                                        apply stepV3_wp_call_emit_edges_hes_loops
                                                          hEHL hValid h4
                                                        intro p4 m5 h5
                                                        apply stepV3_wp_call_emit_faces_shells hFS
                                                          hValid h5
                                                        intro p5 m6 h6
                                                        apply stepV3_wp_call_emit_solids_absr hSA
                                                          hValid h6
                                                        intro p6 m7 h7
                                                        have h7' : (StepV3BufState bufPtr
                                                            capBv.toNat p6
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
                                                        apply stepV3_wp_call_emit_roots_b hRootsB
                                                          h7' (mode := 1#64)
                                                        intro p7 m8 h8
                                                        have h1ne0 : (1#64 : BitVec 64).toNat ≠ 0 :=
                                                          by decide
                                                        rw [ite_eq_right h1ne0,
                                                          stepV3_export_bytes_concat] at h8
                                                        clear hmB0 hmB0' h2 h2' h3 h4 h5 h6 h7 h7'
                                                          h1ne0
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              have hOvf : p7 = stepV3Ovf := by
                                                                assumption
                                                              subst hOvf
                                                              obtain ⟨hLt, hReg⟩ :=
                                                                stepV3BufState_extract_ovf h8
                                                              have hAt : (StepV3SceneAt descPtr sc ⋆
                                                                  (region bufPtr capBv.toNat ⋆
                                                                    cell64 outLenPtr 0#64 ⋆ R)) m8
                                                                  := stepV3SceneLiveAt_to_sceneAt
                                                                    (by fperm hReg)
                                                              exact hHold.val 5#64 m8
                                                                (Or.inr (Or.inl rfl))
                                                                (fun h => absurd h (by decide))
                                                                (fun _ => ⟨Or.inr ⟨hValid, hLt⟩,
                                                                  by fperm hAt⟩)
                                                                (fun h => absurd h (by decide))
                                                          · ftactic =>
                                                              rename_i m9 hm9
                                                              have hNeOvf : p7 ≠ stepV3Ovf := by
                                                                assumption
                                                              obtain ⟨_, hLenLe, hPosEq, hAct⟩ :=
                                                                stepV3BufState_active_elim hNeOvf
                                                                  hm9
                                                              rw [hPosEq] at hAct
                                                              exact hHold.val 1#64 m9 (Or.inl rfl)
                                                                (fun _ => ⟨hValid, hCapLe, hLenLe,
                                                                  by fperm hAct⟩)
                                                                (fun h => absurd h (by decide))
                                                                (fun h => absurd h (by decide))

/-! ## 2. Complete `33`-Function `SegCert` (`brepStepExportV3SegCert`) -/

private theorem has_of_own_v3 {Γ : Env} (hOwn : Env.Sat Γ brepStepExportV3Specs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ brepStepExportV3Specs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `33`-function `SegCert` for the Stage V4b verified canonical AP214 Ed.3
/ AP242 STEP Exporter v3 (`0` externs, `0` exits, `0` rodata, `<= std3`, `0 sorry`). -/
public theorem brepStepExportV3SegCert :
    SegCert [] brepStepExportV3_fns brepStepExportV3Specs := by
  intro Γ _ hOwn
  have hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hDecLen : Γ.Has "brep_stepv3_dec_len" brepStepV3DecLenSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hZpad : Γ.Has "brep_stepv3_put_u64_zpad" brepStepV3PutU64ZpadSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hU64Fix : Γ.Has "brep_stepv3_put_u64_fixed" brepStepV3PutU64FixedSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hFix : Γ.Has "brep_stepv3_put_fixed" brepStepV3PutFixedSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hBool : Γ.Has "brep_stepv3_put_bool" brepStepV3PutBoolSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hVec3 : Γ.Has "brep_stepv3_put_vec3" brepStepV3PutVec3Spec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hAx2 : Γ.Has "brep_stepv3_emit_ax2" brepStepV3EmitAx2Spec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hRootsA : Γ.Has "brep_stepv3_emit_roots_a" brepStepV3EmitRootsASpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hRootsB : Γ.Has "brep_stepv3_emit_roots_b" brepStepV3EmitRootsBSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hHdr : Γ.Has "brep_stepv3_emit_header" brepStepV3EmitHeaderSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hChkAx2 : Γ.Has "brep_stepv3_check_ax2" brepStepV3CheckAx2Spec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hValBsp : Γ.Has "brep_stepv3_validate_bspline" brepStepV3ValidateBSplineSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hValCV : Γ.Has "brep_stepv3_validate_counts_verts" brepStepV3ValidateCountsVertsSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hValEP : Γ.Has "brep_stepv3_validate_edges_pcurves" brepStepV3ValidateEdgesPcurvesSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hValF : Γ.Has "brep_stepv3_validate_faces" brepStepV3ValidateFacesSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hValSS : Γ.Has "brep_stepv3_validate_shells_solids" brepStepV3ValidateShellsSolidsSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hValLp : Γ.Has "brep_stepv3_validate_loops" brepStepV3ValidateLoopsSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hValTw : Γ.Has "brep_stepv3_validate_twins" brepStepV3ValidateTwinsSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hVP : Γ.Has "brep_stepv3_emit_verts_pts" brepStepV3EmitVertsPtsSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hPC : Γ.Has "brep_stepv3_emit_pcurves" brepStepV3EmitPcurvesSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hEBS : Γ.Has "brep_stepv3_emit_edge_bspline" brepStepV3EmitEdgeBSplineSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hERat : Γ.Has "brep_stepv3_emit_edge_rat_bspline" brepStepV3EmitEdgeRatBSplineSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hEOne : Γ.Has "brep_stepv3_emit_edge_one" brepStepV3EmitEdgeOneSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hEHL : Γ.Has "brep_stepv3_emit_edges_hes_loops" brepStepV3EmitEdgesHesLoopsSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hFSurf : Γ.Has "brep_stepv3_emit_face_surf" brepStepV3EmitFaceSurfSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hFOne : Γ.Has "brep_stepv3_emit_face_one" brepStepV3EmitFaceOneSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hFS : Γ.Has "brep_stepv3_emit_faces_shells" brepStepV3EmitFacesShellsSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  have hSA : Γ.Has "brep_stepv3_emit_solids_absr" brepStepV3EmitSolidsAbsrSpec :=
    has_of_own_v3 hOwn (by simp [brepStepExportV3Specs]) (by xfree)
  simp only [TableImpl, brepStepExportV3_fns, brepStepExportV3Specs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_chunk_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_str16_wp Γ hChunk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_dec_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_u64_wp Γ hDecLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_u64_zpad_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_u64_fixed_wp Γ hChunk hU64 hZpad⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_fixed_wp Γ hChunk hU64Fix⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_ref_wp Γ hChunk hU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_bool_wp Γ hChunk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_put_vec3_wp Γ hChunk hFix⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_ax2_wp Γ hChunk hStr16 hRef hVec3⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_roots_a_wp Γ hChunk hStr16⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_roots_b_wp Γ hChunk hStr16⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_header_wp Γ hChunk hStr16 hRootsA hRootsB⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_check_ax2_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_validate_bspline_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_validate_counts_verts_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_validate_edges_pcurves_wp Γ hChkAx2 hValBsp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_validate_faces_wp Γ hChkAx2⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_validate_shells_solids_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_validate_loops_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_validate_twins_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_verts_pts_wp Γ hChunk hStr16 hU64 hFix hRef hVec3⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_pcurves_wp Γ hChunk hStr16 hU64 hFix hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_edge_bspline_wp Γ hChunk hStr16 hU64 hFix hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_edge_rat_bspline_wp Γ hChunk hStr16 hU64 hU64Fix hFix hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_edge_one_wp Γ hChunk hStr16 hU64 hU64Fix hRef hVec3 hAx2
      hEBS hERat⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_edges_hes_loops_wp Γ hChunk hStr16 hRef hBool hEOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_face_surf_wp Γ hChunk hStr16 hU64 hU64Fix hRef hAx2⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_face_one_wp Γ hChunk hStr16 hU64 hRef hBool hFSurf⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_faces_shells_wp Γ hChunk hStr16 hU64 hRef hFOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_emit_solids_absr_wp Γ hChunk hStr16 hU64 hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv3_export_wp Γ hValCV hValEP hValF hValSS hValLp hValTw hHdr hRootsB
      hVP hPC hEHL hFS hSA⟩,
    trivial⟩

/-! ## 3. End-to-End Semantic Soundness & Completeness Theorems (`<= std3`) -/

/-- Whenever `brep_stepv3_export` returns `1#64` (`BREP_OK`), the emitted STEP v3 byte stream
`stepV3ExportBytes sc` simultaneously satisfies:
1. Valid ISO-10303-21 / AP214 Ed.3 (`flags % 2 = 0`) or AP242 (`flags % 2 = 1`) header, schema,
   `ABSR`/`SDR`, and `ENDSEC;\nEND-ISO-10303-21;\n` footer framing;
2. Strict Part 21 ASCII ordering (`StepComplexSorted`) on all 6 complex entity records (`#9`, `#10`,
   `#11`, `#13`, `#18`, and `RATIONAL_B_SPLINE_CURVE`);
3. Overflow-free `< 2^31` disjoint 10-tier `#id`s (`stepV3SdrId_lt_2_31`);
4. AIC 514 `WR5` hollow cavity soundness (`StepV3Wr5Valid` + literal `BREP_WITH_VOIDS` and
   `ORIENTED_CLOSED_SHELL('',*,#c,.F.)` byte emission);
5. Complete watertightness & analytic geometry soundness (`stepV3_validate_shell_watertight_sound`:
   exact partition count sums, fixed-point-free opposite-sense twin involution, single-cycle loop
   closure, exact degree-2 edge pairing per closed shell, analytic face parameters including
   `CReal` cone semi-angle `0 < ang < cPi / 2` and non-spindle torus `0 < r < R`, and edge curve
   parameters including `ELLIPSE` `0 < b ≤ a` and positive `RATIONAL_B_SPLINE_CURVE` weights). -/
public theorem brep_stepv3_export_soundness {sc : StepV3SceneModel} (hV : StepV3SceneValid sc) :
    let out := stepV3ExportBytes sc
    ((∃ suf, out = stepV3AsciiBytes "ISO-10303-21;\nHEADER;\n" ++ suf) ∧
     (∃ pre, out = pre ++ stepV3AsciiBytes "ENDSEC;\nEND-ISO-10303-21;\n") ∧
     (stepV3IsAp242 sc.flags = false →
       ∃ pre suf,
         out = pre ++ stepV3AsciiBytes "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }" ++ suf) ∧
     (stepV3IsAp242 sc.flags = true →
       ∃ pre suf,
         out = pre ++
           stepV3AsciiBytes
             "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ++ suf) ∧
     (∃ pre suf, out = pre ++ stepV3AbsrSdrBytes sc ++ suf)) ∧
    (StepComplexSorted ["LENGTH_UNIT", "NAMED_UNIT", "SI_UNIT"] ∧
     StepComplexSorted ["NAMED_UNIT", "PLANE_ANGLE_UNIT", "SI_UNIT"] ∧
     StepComplexSorted ["NAMED_UNIT", "SI_UNIT", "SOLID_ANGLE_UNIT"] ∧
     StepComplexSorted
       ["GEOMETRIC_REPRESENTATION_CONTEXT", "GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT",
        "GLOBAL_UNIT_ASSIGNED_CONTEXT", "REPRESENTATION_CONTEXT"] ∧
     StepComplexSorted
       ["GEOMETRIC_REPRESENTATION_CONTEXT", "PARAMETRIC_REPRESENTATION_CONTEXT",
        "REPRESENTATION_CONTEXT"] ∧
     StepComplexSorted
       ["BOUNDED_CURVE", "B_SPLINE_CURVE", "B_SPLINE_CURVE_WITH_KNOTS", "CURVE",
        "GEOMETRIC_REPRESENTATION_ITEM", "RATIONAL_B_SPLINE_CURVE", "REPRESENTATION_ITEM"]) ∧
    stepV3SdrId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
      sc.edges.length sc.hes.length sc.loops.length sc.faces.length sc.shells.length
      sc.solids.length < 2 ^ 31 ∧
    (StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) ∧
     ∀ (sol : Nat) (hsol : sol < sc.solids.length),
       let so := sc.solids[sol]'hsol
       2 ≤ so.shellCnt →
       (∃ pre suf, out = pre ++ stepV3SolidOneBytes sc sol ++ suf) ∧
       ∀ v, v < so.shellCnt - 1 →
         let sh := so.shellStart + 1 + v
         let csId := stepV3CsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
           sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length sh
         let ocsId := stepV3OcsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
           sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length sh
         ∃ pre suf,
           out =
             pre ++
               (stepV3RefBytes ocsId ++ stepV3AsciiBytes "=ORIENTED_CLOSED_SHELL('',*," ++
                 stepV3RefBytes csId ++ stepV3AsciiBytes ",.F.);\n") ++
             suf) ∧
    ((stepV3SumSolidShells sc.solids sc.solids.length = sc.shells.length ∧
      stepV3SumShellFaces sc.shells sc.shells.length = sc.faces.length ∧
      stepV3SumFaceLoops sc.faces sc.faces.length = sc.loops.length ∧
      stepV3SumLoopHes sc.loops sc.loops.length = sc.hes.length ∧
      sc.hes.length = 2 * sc.edges.length) ∧
     (∀ h (hh : h < sc.hes.length),
       let he := sc.hes[h]'hh
       he.twin < sc.hes.length ∧ he.twin ≠ h ∧
       (sc.hes.getD he.twin default).twin = h ∧
       (sc.hes.getD he.twin default).sense = 1 - he.sense ∧
       (sc.hes.getD he.twin default).geomEdgeId = he.geomEdgeId ∧
       (sc.hes.getD he.twin default).shellId = he.shellId) ∧
     (∀ l (hl : l < sc.loops.length),
       let lp := sc.loops[l]'hl
       1 ≤ lp.heCnt ∧
       ∀ k, k < lp.heCnt →
         let h := lp.heStart + k
         let hNext := lp.heStart + (if k + 1 < lp.heCnt then k + 1 else 0)
         (sc.hes.getD h default).next = hNext ∧
         stepV3VpId (stepV3HeEndVert sc h) = stepV3VpId (stepV3HeStartVert sc hNext)) ∧
     (∀ e (he : e < sc.edges.length),
       let ed := sc.edges[e]'he
       ed.hePos < sc.hes.length ∧ ed.heNeg < sc.hes.length ∧ ed.hePos ≠ ed.heNeg ∧
       (sc.hes.getD ed.hePos default).shellId = (sc.hes.getD ed.heNeg default).shellId ∧
       (∀ h (hh : h < sc.hes.length),
         (sc.hes[h]'hh).geomEdgeId = e →
         ((sc.hes[h]'hh).sense = 1 → h = ed.hePos) ∧
         ((sc.hes[h]'hh).sense = 0 → h = ed.heNeg))) ∧
     (∀ f (hf : f < sc.faces.length),
       let fc := sc.faces[f]'hf
       StepV3FrameValid fc.frame ∧
       (fc.surfKind = stepV3SurfCylinder ∨ fc.surfKind = stepV3SurfSphere →
         (0 : Rat) < stepV3NatRat sc.flags fc.rMajorS) ∧
       (fc.surfKind = stepV3SurfCone →
         (0 : CReal) < stepV3NatCReal sc.flags fc.rMinorS ∧
         stepV3NatCReal sc.flags fc.rMinorS < cPi / (2 : CReal)) ∧
       (fc.surfKind = stepV3SurfTorus →
         (0 : Rat) < stepV3NatRat sc.flags fc.rMinorS ∧
         stepV3NatRat sc.flags fc.rMinorS < stepV3NatRat sc.flags fc.rMajorS)) ∧
     (∀ e (he : e < sc.edges.length),
       let ed := sc.edges[e]'he
       (ed.curveKind = stepV3CurveEllipse →
         (0 : Rat) < stepV3NatRat sc.flags ed.param1S ∧
         stepV3NatRat sc.flags ed.param1S ≤ stepV3NatRat sc.flags ed.param0S) ∧
       (ed.curveKind = stepV3CurveRatBSpline →
         ∀ k, k < ed.bsCtrlCnt →
           (0 : Rat) < stepV3NatRat sc.flags (sc.ctrlPts.getD (ed.bsCtrlSt + k) default).wS))) :=
  ⟨⟨stepV3ExportBytes_starts_with_iso sc,
    stepV3ExportBytes_ends_with_end_iso sc,
    stepV3ExportBytes_contains_ap214_schema sc,
    stepV3ExportBytes_contains_ap242_schema sc,
    stepV3ExportBytes_contains_absr_sdr sc⟩,
   stepV3_complex_entities_sorted,
   stepV3SdrId_lt_2_31 hV.1.1.1,
   stepV3_wr5_void_shells_valid hV,
   stepV3_validate_shell_watertight_sound hV⟩

/-- Anti-stub completeness theorem for `brepStepV3ExportSpec`: for any live non-NULL scene with
valid pointers, return code `rc ∈ {1, 5, 6}` is uniquely determined by
`(StepV3SceneValid sc, cap, (stepV3ExportBytes sc).length)`. -/
public theorem brep_stepv3_export_complete {sc : StepV3SceneModel} {cap : Nat} {rc : BitVec 64}
    (hRange : rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64)
    (hOk : rc = 1#64 → StepV3SceneValid sc ∧ cap ≤ stepV3MaxCap ∧
      (stepV3ExportBytes sc).length ≤ cap)
    (hCap : rc = 5#64 → stepV3MaxCap < cap ∨
      (StepV3SceneValid sc ∧ cap < (stepV3ExportBytes sc).length))
    (hFail : rc = 6#64 → cap ≤ stepV3MaxCap ∧ ¬ StepV3SceneValid sc) :
    (rc = 1#64 ↔ StepV3SceneValid sc ∧ cap ≤ stepV3MaxCap ∧
      (stepV3ExportBytes sc).length ≤ cap) ∧
    (rc = 6#64 ↔ cap ≤ stepV3MaxCap ∧ ¬ StepV3SceneValid sc) ∧
    (StepV3SceneValid sc ∧ cap ≤ stepV3MaxCap →
      rc ≠ 6#64 ∧
      (rc = 1#64 ↔ (stepV3ExportBytes sc).length ≤ cap) ∧
      (rc = 5#64 ↔ cap < (stepV3ExportBytes sc).length)) := by
  have h1 : rc = 1#64 ↔
      StepV3SceneValid sc ∧ cap ≤ stepV3MaxCap ∧ (stepV3ExportBytes sc).length ≤ cap := by
    refine ⟨hOk, fun ⟨hV, hC, hL⟩ => ?_⟩
    rcases hRange with rfl | rfl | rfl
    · rfl
    · exfalso; rcases hCap rfl with hGt | ⟨_, hLt⟩ <;> omega
    · exact absurd hV (hFail rfl).2
  have h6 : rc = 6#64 ↔ cap ≤ stepV3MaxCap ∧ ¬ StepV3SceneValid sc := by
    refine ⟨hFail, fun ⟨hC, hNV⟩ => ?_⟩
    rcases hRange with rfl | rfl | rfl
    · exact absurd (hOk rfl).1 hNV
    · exfalso; rcases hCap rfl with hGt | ⟨hV, _⟩
      · omega
      · exact hNV hV
    · rfl
  refine ⟨h1, h6, fun ⟨hV, hC⟩ => ⟨fun hEq => (h6.mp hEq).2 hV, ?_, ?_⟩⟩
  · exact ⟨fun hEq => (h1.mp hEq).2.2, fun hLe => h1.mpr ⟨hV, hC, hLe⟩⟩
  · refine ⟨fun hEq => ?_, fun hLt => ?_⟩
    · rcases hCap hEq with hGt | ⟨_, hLt⟩
      · omega
      · exact hLt
    · rcases hRange with rfl | rfl | rfl
      · have := (h1.mp rfl).2.2; omega
      · rfl
      · exact absurd hV (h6.mp rfl).2

#assert_std3 brep_stepv3_export_wp
#assert_std3 brepStepExportV3SegCert
#assert_std3 brep_stepv3_export_soundness
#assert_std3 brep_stepv3_export_complete

end LeanQbe.T.Examples.BRep.Proofs
