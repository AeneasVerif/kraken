/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.StepImportUnit
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Total-Correctness `nativeSpec` Bridges & Concrete Non-Vacuity Witnesses (`StepImportCallSpecs`)

Arch-independent (`0` Amd64/Arm64 imports), `<= std3`, `0 sorry`, `100% #assert_std3`:
1. Unconditional total-correctness `nativeSpec` bridges for ALL `7` exported symbols of
   `brepStepImportUnit` proving **`ValidInput ∧ SufficientBuffers → rc = 1#64 ∧ ExactOutput ∧
   MathTheorem`** (NO `rc = 1#64` hypothesis!):
   * `stepImpParseFixedS6_nativeSpec` (Export 1: `brep_stepimp_parse_fixed_s6`)
   * `stepImpIndexEntities_nativeSpec` (Export 2: `brep_stepimp_index_entities` +
     `StepImpIndexValid` + biconditional lookup)
   * `stepImpParsePoint3_nativeSpec` (Export 3: `brep_stepimp_parse_point3`)
   * `stepImpParseAx2_nativeSpec` (Export 4: `brep_stepimp_parse_ax2`)
   * `stepImpParseSurface_nativeSpec` (Export 5: `brep_stepimp_parse_surface`)
   * `stepImpParseEdgeCurve_nativeSpec` (Export 6: `brep_stepimp_parse_edge_curve`)
   * `stepImpExtractScene_nativeSpec` (Export 7: `brep_stepimp_extract_scene` +
     `StepImpSceneValid`)
2. Concrete non-vacuity witness payloads for dual-arch `ByteSteps` execution:
   * `witStepImpParseFixed_nativeSpec_ok`: parses `"-1.250000e1"` → `rc = 1#64`,
     `val = -12500000` (`-12.5` mm in `S6`), `end = 11`.
   * `witStepImpIndexCanon_nativeSpec_ok`: indexes the 103-byte 1-entity `CARTESIAN_POINT`
     ISO 10303-21 STEP file (`witStepImpCanonBytes`) → `rc = 1#64`, `count = 1`,
     `StepImpIndexValid`, and exact sorted lookup.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec

private theorem stepImp_specs_nodup : (brepStepImportSpecs.map SpecEntry.name).Nodup := by
  have h1 : brepStepImportSpecs.map SpecEntry.name = brepStepImportMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepStepImportSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepStepImportMod_ok.nodup).1

private theorem stepImp_env_has {e : SpecEntry} (hmem : e ∈ brepStepImportSpecs)
    (hnoex : e.noExit = false) :
    brepStepImportEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self stepImp_specs_nodup).has_of_noExit_false hmem hnoex

private theorem stepImp_fn_wp {f : Fn} (hf : f ∈ brepStepImportMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepStepImportEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepStepImportEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepStepImportMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

@[expose] public section

def siArgs2 : List NativeArg := [.ptr 0, .ptr 1]
def siArgs3 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]
def siArgs4 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .ptr 3]
def siArgs5 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .ptr 3, .ptr 4]

/-! ## 1. Total-Correctness `nativeSpec` Bridges (All `7` Exports) -/

/-- **[EXPORT 1 Total Correctness]** Valid ISO 10303-21 real literal → `rc = 1#64`, exact signed
`S6` value in `out_val`, and exact end offset in `out_end`. -/
theorem stepImpParseFixedS6_nativeSpec
    {bufPtr lenBv posBv outValPtr outEndPtr : BitVec 64}
    {raw : List UInt8} {v : Int} {en : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hBufNe : bufPtr ≠ 0#64) (hValNe : outValPtr ≠ 0#64) (hEndNe : outEndPtr ≠ 0#64)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hPosLt : posBv.toNat < raw.length)
    (hOk : stepImpParseFixedS6Core raw posBv.toNat = some (v, en))
    (hMem : (stepImpSlot64 outValPtr ⋆ stepImpSlot64 outEndPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR) :
    brepStepImportUnit.nativeSpec "brep_stepimp_parse_fixed_s6" siArgs5
      (bufPtr, lenBv, posBv, outValPtr, outEndPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (cell64 outValPtr (BitVec.ofInt 64 v) ⋆
         cell64 outEndPtr (BitVec.ofNat 64 en) ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hHas : brepStepImportEnv.Has "brep_stepimp_parse_fixed_s6" brepStepimpParseFixedS6Spec :=
    stepImp_env_has (e := ⟨"brep_stepimp_parse_fixed_s6", [i64, i64, i64, i64, i64], [i64],
      brepStepimpParseFixedS6Spec, false⟩) (by simp [brepStepImportSpecs]) rfl
  have hMemFn : brep_stepimp_parse_fixed_s6 ∈ brepStepImportMod.fns := by
    simp [brepStepImportMod, brepStepImport_fns]
  refine ⟨brep_stepimp_parse_fixed_s6.body, hMemFn, ?_⟩
  exact stepImp_fn_wp hMemFn (hHas (bufPtr, lenBv, posBv, outValPtr, outEndPtr, ()) m _ _
    (Or.inr ⟨raw, R, hBufNe, hValNe, hEndNe, hLen, hMax, hPosLt, hMem, hRo, by
      rw [hOk]; exact fun m' hm' => ⟨rfl, hm'⟩⟩))

/-- **[EXPORT 2 Total Correctness]** Valid ISO 10303-21 STEP buffer with sufficient entity capacity
→ `rc = 1#64`, exact sorted entity array & count in memory, `StepImpIndexValid`, and exact
biconditional entity lookup. -/
theorem stepImpIndexEntities_nativeSpec
    {bufPtr lenBv entsPtr capBv outCntPtr : BitVec 64}
    {raw : List UInt8} {ws : List (BitVec 32)} {ents : List StepImpEntModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hBufNe : bufPtr ≠ 0#64) (hOutNe : outCntPtr ≠ 0#64)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hCapMax : capBv.toNat ≤ stepImpMaxEnts) (hEntsNe : capBv.toNat > 0 → entsPtr ≠ 0#64)
    (hWsLen : ws.length = 4 * capBv.toNat)
    (hOk : stepImpIndexEntitiesPure raw capBv.toNat = .ok ents)
    (hMem : (stepImpSlot64 outCntPtr ⋆ array (t := i32) entsPtr ws ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR) :
    brepStepImportUnit.nativeSpec "brep_stepimp_index_entities" siArgs5
      (bufPtr, lenBv, entsPtr, capBv, outCntPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (∃ ws', ws'.length = 4 * capBv.toNat ∧ stepImpEntsOfWords ws' ents.length = ents ∧
          (cell64 outCntPtr (BitVec.ofNat 64 ents.length) ⋆
           array (t := i32) entsPtr ws' ⋆ R) m') ∧
        StepImpIndexValid raw ents ∧ ents.length ≤ capBv.toNat ∧
        (∀ id i, stepImpFindEntity ents id = some i ↔
          i < ents.length ∧ (ents.getD i default).entityId = id))
      (fun _ _ _ _ => False) := by
  have hMath := stepImp_index_entities_sound_and_total hOk
  have hHas : brepStepImportEnv.Has "brep_stepimp_index_entities" brepStepimpIndexEntitiesSpec :=
    stepImp_env_has (e := ⟨"brep_stepimp_index_entities", [i64, i64, i64, i64, i64], [i64],
      brepStepimpIndexEntitiesSpec, false⟩) (by simp [brepStepImportSpecs]) rfl
  have hMemFn : brep_stepimp_index_entities ∈ brepStepImportMod.fns := by
    simp [brepStepImportMod, brepStepImport_fns]
  refine ⟨brep_stepimp_index_entities.body, hMemFn, ?_⟩
  exact stepImp_fn_wp hMemFn (hHas (bufPtr, lenBv, entsPtr, capBv, outCntPtr, ()) m _ _
    (Or.inr (Or.inr ⟨raw, ws, R, hBufNe, hOutNe, hLen, hMax, hCapMax, hEntsNe, hWsLen, hMem, hRo,
      by rw [hOk]; exact fun ws' m' hWL hEW hm' =>
        ⟨rfl, ⟨ws', hWL, hEW, hm'⟩, hMath.1, hMath.2.1, hMath.2.2⟩⟩)))

/-- **[EXPORT 3 Total Correctness]** Valid `CARTESIAN_POINT`/`DIRECTION` → `rc = 1#64` and exact
24-byte `StepImpVec3At outPtr v` in memory. -/
theorem stepImpParsePoint3_nativeSpec
    {bufPtr lenBv offBv outPtr : BitVec 64}
    {raw : List UInt8} {v : StepImpVec3Model} {R : Mem 64 → Prop} {m : Mem 64}
    (hBufNe : bufPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hOffLt : offBv.toNat < raw.length)
    (hOk : stepImpParsePoint3Pure raw offBv.toNat = some v)
    (hMem : (region outPtr 24 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR) :
    brepStepImportUnit.nativeSpec "brep_stepimp_parse_point3" siArgs4
      (bufPtr, lenBv, offBv, outPtr, ()) m
      (fun (rc, ()) m' => rc = 1#64 ∧ (StepImpVec3At outPtr v ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hHas : brepStepImportEnv.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec :=
    stepImp_env_has (e := ⟨"brep_stepimp_parse_point3", [i64, i64, i64, i64], [i64],
      brepStepimpParsePoint3Spec, false⟩) (by simp [brepStepImportSpecs]) rfl
  have hMemFn : brep_stepimp_parse_point3 ∈ brepStepImportMod.fns := by
    simp [brepStepImportMod, brepStepImport_fns]
  refine ⟨brep_stepimp_parse_point3.body, hMemFn, ?_⟩
  exact stepImp_fn_wp hMemFn (hHas (bufPtr, lenBv, offBv, outPtr, ()) m _ _
    (Or.inr ⟨raw, R, hBufNe, hOutNe, hLen, hMax, hOffLt, hMem, hRo, by
      rw [hOk]; exact fun m' hm' => ⟨rfl, hm'⟩⟩))

/-- **[EXPORT 4 Total Correctness]** Valid `AXIS2_PLACEMENT_3D` entity → `rc = 1#64` and exact
72-byte `StepImpAx2At outPtr ax` in memory. -/
theorem stepImpParseAx2_nativeSpec
    {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {ax : StepImpAx2Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hWrap : outPtr.toNat + 72 < 2 ^ 64)
    (hOk : stepImpParseAx2Pure raw ents eidBv.toNat = some ax)
    (hMem : (region outPtr 72 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    brepStepImportUnit.nativeSpec "brep_stepimp_parse_ax2" siArgs3
      (idxPtr, eidBv, outPtr, ()) m
      (fun (rc, ()) m' => rc = 1#64 ∧ (StepImpAx2At outPtr ax ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hHas : brepStepImportEnv.Has "brep_stepimp_parse_ax2" brepStepimpParseAx2Spec :=
    stepImp_env_has (e := ⟨"brep_stepimp_parse_ax2", [i64, i64, i64], [i64],
      brepStepimpParseAx2Spec, false⟩) (by simp [brepStepImportSpecs]) rfl
  have hMemFn : brep_stepimp_parse_ax2 ∈ brepStepImportMod.fns := by
    simp [brepStepImportMod, brepStepImport_fns]
  refine ⟨brep_stepimp_parse_ax2.body, hMemFn, ?_⟩
  exact stepImp_fn_wp hMemFn (hHas (idxPtr, eidBv, outPtr, ()) m _ _
    (Or.inr ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hWrap, hMem, hRo, by
      rw [hOk]; exact fun m' hm' => ⟨rfl, hm'⟩⟩))

/-- **[EXPORT 5 Total Correctness]** Valid surface entity (`PLANE`, `CYLINDRICAL_SURFACE`,
`CONICAL_SURFACE`, `SPHERICAL_SURFACE`, `TOROIDAL_SURFACE`, `B_SPLINE_SURFACE_WITH_KNOTS`) →
`rc = 1#64` and exact 104-byte `StepImpSurfAt outPtr surf` in memory. -/
theorem stepImpParseSurface_nativeSpec
    {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {surf : StepImpSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hWrap : outPtr.toNat + 104 < 2 ^ 64)
    (hOk : stepImpParseSurfPure raw ents eidBv.toNat = some surf)
    (hMem : (region outPtr 104 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    brepStepImportUnit.nativeSpec "brep_stepimp_parse_surface" siArgs3
      (idxPtr, eidBv, outPtr, ()) m
      (fun (rc, ()) m' => rc = 1#64 ∧ (StepImpSurfAt outPtr surf ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hHas : brepStepImportEnv.Has "brep_stepimp_parse_surface" brepStepimpParseSurfaceSpec :=
    stepImp_env_has (e := ⟨"brep_stepimp_parse_surface", [i64, i64, i64], [i64],
      brepStepimpParseSurfaceSpec, false⟩) (by simp [brepStepImportSpecs]) rfl
  have hMemFn : brep_stepimp_parse_surface ∈ brepStepImportMod.fns := by
    simp [brepStepImportMod, brepStepImport_fns]
  refine ⟨brep_stepimp_parse_surface.body, hMemFn, ?_⟩
  exact stepImp_fn_wp hMemFn (hHas (idxPtr, eidBv, outPtr, ()) m _ _
    (Or.inr ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hWrap, hMem, hRo, by
      rw [hOk]; exact fun m' hm' => ⟨rfl, hm'⟩⟩))

/-- **[EXPORT 6 Total Correctness]** Valid `EDGE_CURVE` entity (including transparent
`SURFACE_CURVE` unwrapping) → `rc = 1#64` and exact 160-byte `StepImpEdgeAt outPtr ed` in memory. -/
theorem stepImpParseEdgeCurve_nativeSpec
    {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {ed : StepImpEdgeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hWrap : outPtr.toNat + 160 < 2 ^ 64)
    (hOk : stepImpParseEdgeCurvePure raw ents eidBv.toNat = some ed)
    (hMem : (region outPtr 160 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    brepStepImportUnit.nativeSpec "brep_stepimp_parse_edge_curve" siArgs3
      (idxPtr, eidBv, outPtr, ()) m
      (fun (rc, ()) m' => rc = 1#64 ∧ (StepImpEdgeAt outPtr ed ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hHas : brepStepImportEnv.Has "brep_stepimp_parse_edge_curve"
      brepStepimpParseEdgeCurveSpec :=
    stepImp_env_has (e := ⟨"brep_stepimp_parse_edge_curve", [i64, i64, i64], [i64],
      brepStepimpParseEdgeCurveSpec, false⟩) (by simp [brepStepImportSpecs]) rfl
  have hMemFn : brep_stepimp_parse_edge_curve ∈ brepStepImportMod.fns := by
    simp [brepStepImportMod, brepStepImport_fns]
  refine ⟨brep_stepimp_parse_edge_curve.body, hMemFn, ?_⟩
  exact stepImp_fn_wp hMemFn (hHas (idxPtr, eidBv, outPtr, ()) m _ _
    (Or.inr ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hWrap, hMem, hRo, by
      rw [hOk]; exact fun m' hm' => ⟨rfl, hm'⟩⟩))

/-- **[EXPORT 7 Total Correctness]** Valid indexed STEP scene + sufficient output buffer capacities
→ `rc = 1#64`, exact populated `StepImpSceneOutAt outPtr ptrs caps st'` in memory, and full
semantic graph soundness `StepImpSceneValid raw ents st'`. -/
theorem stepImpExtractScene_nativeSpec
    {idxPtr outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps} {st' : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : StepImpIndexValid raw ents)
    (hOk : stepImpExtractScenePure raw ents caps = .ok st')
    (hMem : (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    brepStepImportUnit.nativeSpec "brep_stepimp_extract_scene" siArgs2
      (idxPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' ∧
        StepImpSceneValid raw ents st')
      (fun _ _ _ _ => False) := by
  have hValid := stepImp_extract_scene_total_and_sound hIdx hOk
  have hHas : brepStepImportEnv.Has "brep_stepimp_extract_scene" brepStepimpExtractSceneSpec :=
    stepImp_env_has (e := ⟨"brep_stepimp_extract_scene", [i64, i64], [i64],
      brepStepimpExtractSceneSpec, false⟩) (by simp [brepStepImportSpecs]) rfl
  have hMemFn : brep_stepimp_extract_scene ∈ brepStepImportMod.fns := by
    simp [brepStepImportMod, brepStepImport_fns]
  refine ⟨brep_stepimp_extract_scene.body, hMemFn, ?_⟩
  exact stepImp_fn_wp hMemFn (hHas (idxPtr, outPtr, ()) m _ _
    (Or.inr ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, R, hMem, hRo, by
      rw [hOk]; exact fun m' hm' => ⟨rfl, hm', hValid⟩⟩))

/-! ## 2. Concrete Non-Vacuity Witnesses for Dual-Arch `ByteSteps` Execution -/

/-- Concrete scientific-notation STEP real `"-1.250000e1"` (`-12.5` mm = `-12500000` in `S6`). -/
def witStepImpRealBytes : List UInt8 :=
  stepV3AsciiBytes "-1.250000e1"

/-- Flat `32`-byte arena payload: `[0..11)` ASCII `"-1.250000e1"`, `[11..16)` zero pad,
`[16..24)` `out_val` slot, `[24..32)` `out_end` slot. -/
def witStepImpParseFixedPayload : List UInt8 :=
  witStepImpRealBytes ++ List.replicate 5 0 ++ List.replicate 16 0

theorem witStepImpParseFixedPayload_length : witStepImpParseFixedPayload.length = 32 := by
  decide

theorem witStepImpRealBytes_core_ok :
    stepImpParseFixedS6Core witStepImpRealBytes 0 = some (-12500000, 11) := by
  decide +kernel

/-- Concrete valid ISO 10303-21 STEP file for dual-arch `brep_stepimp_index_entities` witness. -/
def witStepImpCanonBytes : List UInt8 :=
  stepV3AsciiBytes
    ("ISO-10303-21;\nHEADER;\nENDSEC;\nDATA;\n" ++
     "#1=CARTESIAN_POINT('',(1.25,-2.5,3.75));\n" ++
     "ENDSEC;\nEND-ISO-10303-21;\n")

theorem witStepImpCanonBytes_length : witStepImpCanonBytes.length = 103 := by
  decide

/-- Flat `192`-byte arena payload for ISO 10303-21 indexing witness:
`[0..103)` STEP text, `[103..120)` zero pad, `[120..128)` `out_count` slot,
`[128..192)` `ents[4]` (`16` `u32` words). -/
def witStepImpIndexCanonPayload : List UInt8 :=
  witStepImpCanonBytes ++ List.replicate 17 (0 : UInt8) ++
    List.replicate 8 (0 : UInt8) ++ List.replicate 64 (0 : UInt8)

theorem witStepImpIndexCanonPayload_length : witStepImpIndexCanonPayload.length = 192 := by
  simp [witStepImpIndexCanonPayload, witStepImpCanonBytes_length]

theorem witStepImpCanon_index_ok :
    ∃ ents : List StepImpEntModel,
      stepImpIndexEntitiesPure witStepImpCanonBytes 4 = .ok ents ∧ ents.length = 1 := by
  have hChk : (match stepImpIndexEntitiesPure witStepImpCanonBytes 4 with
      | .ok es => es.length == 1 | _ => false) = true := by decide +kernel
  cases hI : stepImpIndexEntitiesPure witStepImpCanonBytes 4 with
  | errCap => rw [hI] at hChk; cases hChk
  | errSyntax => rw [hI] at hChk; cases hChk
  | ok es => rw [hI] at hChk; exact ⟨es, rfl, by simpa using hChk⟩

end

private theorem si_at_append (a b : List UInt8) (base : BitVec 64)
    (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 a.length))) ((a ++ b).At base) := by
  have h0 : Eq ((a ++ b).At base) ((a ++ b).At base) := rfl
  exact (Mem.At_append_sep a b base hfit) ▸ h0

private theorem si_rep_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem si_rep8_to_slot64 (p : BitVec 64) :
    stepImpSlot64 p ((List.replicate 8 (0 : UInt8)).At p) := by
  refine ⟨0#64, ?_⟩
  change ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At p) = ((List.replicate 8 (0 : UInt8)).At p)
  have h : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := by decide
  rw [h]

private theorem si_rep4_to_cell32 (p : BitVec 64) :
    cell (t := i32) p 0#32 ((List.replicate 4 (0 : UInt8)).At p) := by
  change ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At p) = ((List.replicate 4 (0 : UInt8)).At p)
  have h : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) := by decide
  rw [h]

private theorem si_rep_to_array32 : ∀ (k : Nat) (p : BitVec 64),
    4 * k < 2 ^ 64 →
    array (t := i32) p (List.replicate k 0#32) ((List.replicate (4 * k) (0 : UInt8)).At p)
  | 0, p, _ => by
    simp only [Nat.mul_zero, List.replicate_zero, array]
    change emp (([] : List UInt8).At p)
    rw [eq_nil_At p]
  | k + 1, p, hlt => by
    have hSp : List.replicate (4 * (k + 1)) (0 : UInt8) =
        List.replicate 4 (0 : UInt8) ++ List.replicate (4 * k) (0 : UInt8) := by
      rw [← si_rep_add]; congr 1; omega
    rw [hSp]
    have hA := si_at_append (List.replicate 4 (0 : UInt8)) (List.replicate (4 * k) (0 : UInt8)) p
      (by simp; omega)
    simp only [List.length_replicate] at hA
    have ih := si_rep_to_array32 k (p + 4#64) (by omega)
    have hL : (cell (t := i32) p 0#32 ⋆ array (t := i32) (p + 4#64) (List.replicate k 0#32))
        ((List.replicate 4 (0 : UInt8) ++ List.replicate (4 * k) (0 : UInt8)).At p) :=
      sep_mono (fun _ he => he ▸ si_rep4_to_cell32 p)
        (sep_mono_r (fun _ he => he ▸ ih) hA)
    rw [List.replicate_succ]; exact hL

private theorem si_loadVal8_at (raw : List UInt8) (base : BitVec 64)
    (hMax : raw.length ≤ stepImpMaxLen) :
    StepImpBufAt base raw (raw.At base) := by
  refine ⟨hMax, fun i hi => ?_⟩
  let b : UInt8 := raw[i]'hi
  have hSplit : raw = raw.take i ++ ([b] ++ raw.drop (i + 1)) := by
    have h1 := (List.take_append_drop i raw).symm
    have h2 : raw.drop i = b :: raw.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1; exact h1
  have hFit : raw.length < 2 ^ 64 := by unfold stepImpMaxLen at hMax; omega
  have hTakeLen : (raw.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hA := si_at_append (raw.take i) ([b] ++ raw.drop (i + 1)) base
    (by simp [List.length_take, List.length_drop]; omega)
  rw [hTakeLen] at hA
  have hB := si_at_append [b] (raw.drop (i + 1)) (base + BitVec.ofNat 64 i)
    (by simp [List.length_drop]; omega)
  have hByte : cell (t := i8) (base + BitVec.ofNat 64 i) b.toBitVec
      ([b].At (base + BitVec.ofNat 64 i)) := by
    change ((Int.toBytes 1 b.toBitVec.toInt).At _) = _
    have hb : ∀ n : Fin 256,
        Int.toBytes 1 (UInt8.ofNat n.val).toBitVec.toInt = [UInt8.ofNat n.val] := by decide +kernel
    have hEq : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    have := hb ⟨b.toNat, b.toBitVec.isLt⟩
    rw [hEq] at this; rw [this]
  have hCell : (cell (t := i8) (base + BitVec.ofNat 64 i) b.toBitVec ⋆
      (Eq ((raw.take i).At base) ⋆
       Eq ((raw.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1#64))))
      ((raw.take i ++ ([b] ++ raw.drop (i + 1))).At base) := by
    have h1 : (Eq ((raw.take i).At base) ⋆
        (cell (t := i8) (base + BitVec.ofNat 64 i) b.toBitVec ⋆
         Eq ((raw.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1#64))))
        ((raw.take i ++ ([b] ++ raw.drop (i + 1))).At base) :=
      sep_mono_r (fun _ he => he ▸ (sep_mono (fun _ he2 => he2 ▸ hByte) hB)) hA
    fperm h1
  have hAtEq : raw.At base = (raw.take i ++ ([b] ++ raw.drop (i + 1))).At base :=
    congrArg (fun xs => xs.At base) hSplit
  rw [hAtEq]
  exact loadVal_cell (by decide) hCell

private theorem si_stepImpBufAt_frame {bufPtr : BitVec 64} {raw : List UInt8}
    {P Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hP : ∀ mP, P mP → StepImpBufAt bufPtr raw mP) :
    StepImpBufAt bufPtr raw m := by
  obtain ⟨mP, mQ, hu, hd, hmP, _⟩ := sep_iff.mp h
  have ⟨hMax, hL⟩ := hP mP hmP
  have hEq : (Eq mP ⋆ Eq mQ) m := sep_iff.mpr ⟨mP, mQ, hu, hd, rfl, rfl⟩
  exact ⟨hMax, fun i hi => loadVal_frame hEq (hL i hi)⟩

public section

/-- Concrete `nativeSpec` instantiation for `brep_stepimp_parse_fixed_s6` on `"-1.250000e1"`
at `base ∈ {0x20010, 0x20000}` (used directly by both Amd64 & Arm64 `ByteSteps` witnesses!). -/
theorem witStepImpParseFixed_nativeSpec_ok (base : BitVec 64)
    (hBase : base = 0x20010#64 ∨ base = 0x20000#64) :
    brepStepImportUnit.nativeSpec "brep_stepimp_parse_fixed_s6" siArgs5
      (base, 11#64, 0#64, base + 16#64, base + 24#64, ())
      (witStepImpParseFixedPayload.At base)
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (cell64 (base + 16#64) (BitVec.ofInt 64 (-12500000)) ⋆
         cell64 (base + 24#64) 11#64 ⋆
         Eq ((witStepImpRealBytes ++ List.replicate 5 (0 : UInt8)).At base)) m')
      (fun _ _ _ _ => False) := by
  have hNe : base ≠ 0#64 ∧ base + 16#64 ≠ 0#64 ∧ base + 24#64 ≠ 0#64 := by
    rcases hBase with rfl | rfl <;> decide
  let ro : List UInt8 := witStepImpRealBytes ++ List.replicate 5 (0 : UInt8)
  have hRoLen : ro.length = 16 := by decide
  have hP1 : (Eq (ro.At base) ⋆ Eq ((List.replicate 16 (0 : UInt8)).At (base + 16#64)))
      (witStepImpParseFixedPayload.At base) := by
    have hsp := si_at_append ro (List.replicate 16 (0 : UInt8)) base (by rw [hRoLen]; decide)
    rw [hRoLen] at hsp; exact hsp
  have h16 : (stepImpSlot64 (base + 16#64) ⋆ stepImpSlot64 (base + 24#64))
      ((List.replicate 16 (0 : UInt8)).At (base + 16#64)) := by
    have hEq : List.replicate 16 (0 : UInt8) =
        List.replicate 8 (0 : UInt8) ++ List.replicate 8 (0 : UInt8) := rfl
    rw [hEq]
    have hsp := si_at_append (List.replicate 8 (0 : UInt8)) (List.replicate 8 (0 : UInt8))
      (base + 16#64) (by decide)
    simp only [List.length_replicate] at hsp
    rw [show base + 16#64 + 8#64 = base + 24#64 by bv_omega] at hsp
    exact sep_mono (fun _ he => he ▸ si_rep8_to_slot64 _)
      (sep_mono_r (fun _ he => he ▸ si_rep8_to_slot64 _) hsp)
  have hMem : (stepImpSlot64 (base + 16#64) ⋆ stepImpSlot64 (base + 24#64) ⋆ Eq (ro.At base))
      (witStepImpParseFixedPayload.At base) := by
    have h1 := sep_mono_r (fun _ he => he ▸ h16) hP1
    fperm h1
  have hRo : ∀ mR, Eq (ro.At base) mR → StepImpBufAt base witStepImpRealBytes mR := by
    intro mR hmR; subst hmR
    have hsp := si_at_append witStepImpRealBytes (List.replicate 5 (0 : UInt8)) base (by decide)
    exact si_stepImpBufAt_frame hsp fun _ he => he ▸ si_loadVal8_at _ base (by decide)
  exact stepImpParseFixedS6_nativeSpec hNe.1 hNe.2.1 hNe.2.2
    (by decide) (by decide) (by decide) witStepImpRealBytes_core_ok hMem hRo

/-- Concrete `nativeSpec` instantiation for `brep_stepimp_index_entities` on `witStepImpCanonBytes`
at `base ∈ {0x20010, 0x20000}`! -/
theorem witStepImpIndexCanon_nativeSpec_ok (base : BitVec 64)
    (hBase : base = 0x20010#64 ∨ base = 0x20000#64) :
    ∃ ents : List StepImpEntModel,
      ents.length = 1 ∧
      StepImpIndexValid witStepImpCanonBytes ents ∧
      brepStepImportUnit.nativeSpec "brep_stepimp_index_entities" siArgs5
        (base, 103#64, base + 128#64, 4#64, base + 120#64, ())
        (witStepImpIndexCanonPayload.At base)
        (fun (rc, ()) m' =>
          rc = 1#64 ∧
          (∃ ws', ws'.length = 16 ∧ stepImpEntsOfWords ws' 1 = ents ∧
            (cell64 (base + 120#64) 1#64 ⋆
             array (t := i32) (base + 128#64) ws' ⋆
             Eq ((witStepImpCanonBytes ++ List.replicate 17 (0 : UInt8)).At base)) m') ∧
          StepImpIndexValid witStepImpCanonBytes ents ∧ ents.length ≤ 4 ∧
          (∀ id i, stepImpFindEntity ents id = some i ↔
            i < ents.length ∧ (ents.getD i default).entityId = id))
        (fun _ _ _ _ => False) := by
  obtain ⟨ents, hIdxOk, hEntLen⟩ := witStepImpCanon_index_ok
  have hIV := (stepImp_index_entities_sound_and_total hIdxOk).1
  refine ⟨ents, hEntLen, hIV, ?_⟩
  have hNe : base ≠ 0#64 ∧ base + 120#64 ≠ 0#64 ∧ base + 128#64 ≠ 0#64 := by
    rcases hBase with rfl | rfl <;> decide
  let ro : List UInt8 := witStepImpCanonBytes ++ List.replicate 17 (0 : UInt8)
  have hRoLen : ro.length = 120 := by decide
  have hTailEq : witStepImpIndexCanonPayload =
      ro ++ (List.replicate 8 (0 : UInt8) ++ List.replicate 64 (0 : UInt8)) := by
    unfold witStepImpIndexCanonPayload; simp only [ro, List.append_assoc]
  have hP1 : (Eq (ro.At base) ⋆
      Eq ((List.replicate 8 (0 : UInt8) ++ List.replicate 64 (0 : UInt8)).At (base + 120#64)))
      (witStepImpIndexCanonPayload.At base) := by
    rw [hTailEq]
    have hsp := si_at_append ro (List.replicate 8 (0 : UInt8) ++ List.replicate 64 (0 : UInt8))
      base (by rw [hRoLen]; decide)
    rw [hRoLen] at hsp; exact hsp
  have hTail : (stepImpSlot64 (base + 120#64) ⋆
      array (t := i32) (base + 128#64) (List.replicate 16 0#32))
      ((List.replicate 8 (0 : UInt8) ++ List.replicate 64 (0 : UInt8)).At (base + 120#64)) := by
    have hsp := si_at_append (List.replicate 8 (0 : UInt8)) (List.replicate 64 (0 : UInt8))
      (base + 120#64) (by decide)
    simp only [List.length_replicate] at hsp
    rw [show base + 120#64 + 8#64 = base + 128#64 by bv_omega] at hsp
    exact sep_mono (fun _ he => he ▸ si_rep8_to_slot64 _)
      (sep_mono_r (fun _ he => he ▸ si_rep_to_array32 16 _ (by decide)) hsp)
  have hMem : (stepImpSlot64 (base + 120#64) ⋆
      array (t := i32) (base + 128#64) (List.replicate 16 0#32) ⋆ Eq (ro.At base))
      (witStepImpIndexCanonPayload.At base) := by
    have h1 := sep_mono_r (fun _ he => he ▸ hTail) hP1
    fperm h1
  have hRo : ∀ mR, Eq (ro.At base) mR → StepImpBufAt base witStepImpCanonBytes mR := by
    intro mR hmR; subst hmR
    have hsp := si_at_append witStepImpCanonBytes (List.replicate 17 (0 : UInt8)) base (by decide)
    exact si_stepImpBufAt_frame hsp fun _ he => he ▸ si_loadVal8_at _ base (by decide)
  have hSpec := stepImpIndexEntities_nativeSpec (capBv := 4#64) (lenBv := 103#64) hNe.1 hNe.2.1
    (by decide) (by decide) (by decide) (fun _ => hNe.2.2) (by decide) hIdxOk hMem hRo
  dsimp only [ro] at hSpec
  have h1 : BitVec.ofNat 64 ents.length = 1#64 := by rw [hEntLen]
  rw [h1, hEntLen, show (4#64 : BitVec 64).toNat = 4 from rfl] at hSpec
  rw [hEntLen]
  exact hSpec

end

#assert_std3 stepImpParseFixedS6_nativeSpec
#assert_std3 stepImpIndexEntities_nativeSpec
#assert_std3 stepImpParsePoint3_nativeSpec
#assert_std3 stepImpParseAx2_nativeSpec
#assert_std3 stepImpParseSurface_nativeSpec
#assert_std3 stepImpParseEdgeCurve_nativeSpec
#assert_std3 stepImpExtractScene_nativeSpec
#assert_std3 witStepImpParseFixedPayload_length
#assert_std3 witStepImpRealBytes_core_ok
#assert_std3 witStepImpCanonBytes_length
#assert_std3 witStepImpIndexCanonPayload_length
#assert_std3 witStepImpCanon_index_ok
#assert_std3 witStepImpParseFixed_nativeSpec_ok
#assert_std3 witStepImpIndexCanon_nativeSpec_ok

end LeanQbe.T.Examples.BRep.Proofs
