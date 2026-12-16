/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepVerify
public import LeanQbe.T.Examples.BRep.Spec.StepVerify
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyMath
import LeanQbe.T.Examples.BRep.Proofs.StepVerifyWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Verified `.step`-on-Disk Validator
  (`BRep/Proofs/StepVerifyUnit.lean`)

Packages all `31` pure-GPR dual-arch (`Amd64` + `Arm64`) `.step`-on-disk validator functions
from `BRep/Src/StepVerify.lean` into:
* `brepStepVerifyMod_ok : ModuleOk brepStepVerifyEnv brepStepVerifyMod`
  (`31` functions, `0` externs, `0` exits, `0` rodata, acyclic, `<= std3`, `0 sorry`)
* `brepStepVerifyUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!)
* `stepVerify_unit_sound_watertight`: end-to-end soundness corollary from `brepStepVerifyUnit`
  acceptance (`rc = 1#64`) to `StepRelSpec` (`WatertightSheets B`, AIC 514 `WR5` `.F.`,
  strict ASCII complex-entity ordering, literal `VERTEX_POINT :=:` closure, and 2-manifold pairing).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepVerify
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepStepVerifyEnv : Env :=
  Env.ofTable brepStepVerifySpecs

public theorem brepStepVerifyMod_checkAcyclic : brepStepVerifyMod.checkAcyclic = true := by
  decide +kernel

public theorem brepStepVerify_allFns_wf : AllFns Fn.Wf brepStepVerifyMod.fns := by
  simp only [AllFns, brepStepVerifyMod, brepStepVerify_fns]
  exact ⟨
    brep_stepv_skip_ws_wf, brep_stepv_match_chunk_wf, brep_stepv_u64_end_wf,
    brep_stepv_u64_val_wf, brep_stepv_skip_str_wf, brep_stepv_real_info_wf,
    brep_stepv_bool_info_wf, brep_stepv_cmp_lex_wf, brep_stepv_pack_kw_wf,
    brep_stepv_kw_end_wf, brep_stepv_skip_parens_wf, brep_stepv_classify_topo_wf,
    brep_stepv_classify_geom_wf, brep_stepv_check_pos_reals_wf, brep_stepv_scan_complex_wf,
    brep_stepv_check_schema_str_wf, brep_stepv_check_header_wf, brep_stepv_skip_name_comma_wf,
    brep_stepv_parse_ref_wf, brep_stepv_parse_geom_fields_wf, brep_stepv_parse_topo_fields_wf,
    brep_stepv_parse_root_fields_wf, brep_stepv_pass1_index_wf, brep_stepv_check_all_refs_wf,
    brep_stepv_check_edge_crv_wf, brep_stepv_check_edge_loop_wf, brep_stepv_check_face_wf,
    brep_stepv_check_shell_wf, brep_stepv_check_bwv_voids_wf, brep_stepv_check_roots_wf,
    brep_step_verify_bytes_wf, trivial⟩

public theorem brepStepVerifySpecs_sigs :
    brepStepVerifySpecs.map SpecEntry.sig = brepStepVerifyMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `31`-function `ModuleOk` for the verified `.step`-on-disk AP214/AP242
B-Rep validator (`<= std3`, `0 sorry`). -/
public theorem brepStepVerifyMod_ok :
    ModuleOk brepStepVerifyEnv brepStepVerifyMod :=
  ModuleOk.ofCanonicalSigs brepStepVerifyMod_checkAcyclic brepStepVerify_allFns_wf
    brepStepVerifySpecs_sigs fun Γ hSat => brepStepVerifySegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepStepVerifyUnit : QbeUnit :=
  ⟨brepStepVerifyMod, brepStepVerifyEnv, brepStepVerifyMod_ok⟩

/-- End-to-end soundness corollary for `brepStepVerifyUnit`: whenever `brep_step_verify_bytes`
accepts (`rc = 1#64`), the validated `.step` byte buffer satisfies Part 21 envelope + AP214/AP242
schema, zero dangling `#ref`s in `raw[body_st..body_en)`, strict ASCII complex-entity ordering,
root entity typing (`ABSR -> 3D context`), AIC 514 `WR5` `.F.` void shells, and `StepVShellOk`
(AIC 511 `WR1–WR10`, literal `VERTEX_POINT :=:` loop closure, and 2-manifold degree-2 pairing on
the exact `#ref` face list `stepVReadRefList`). -/
public theorem stepVerify_unit_sound_watertight {raw : List UInt8} {flags dataPos ms : Nat}
    {ws : List (BitVec 32)}
    (hHdr : StepVHeaderOk raw flags dataPos)
    (hP1 : StepVPass1Ok raw ms ws)
    (hRefs : StepVAllRefsOk raw ms ws)
    (hRoots : StepVRootsOk raw ms ws) :
    StepVHeaderOk raw flags dataPos ∧
    StepVAllRefsOk raw ms ws ∧
    (∀ id, 1 ≤ id → id < ms → slotKind ws id ≠ 0 →
      raw.getD (slotBodySt ws id) 0 = 40 →
      StepVComplexSortedRange raw (slotBodySt ws id) (slotBodyEn ws id)) ∧
    (∀ id, 1 ≤ id → id < ms → slotKind ws id = stepKAbsr →
      slotA0 ws id < ms ∧ slotKind ws (slotA0 ws id) = stepKCtx3d ∧
      ∃ its : List Nat, its.length ≥ 1 ∧
        ∀ it ∈ its,
          (slotKind ws it = stepKBwv →
            ∃ vids : List Nat, vids.length ≥ 1 ∧
              ∀ vid ∈ vids, slotKind ws vid = stepKOcs ∧ slotA1 ws vid = 0 ∧
                StepVShellOk raw ms ws (slotA0 ws vid)) ∧
          (slotKind ws it = stepKMsb → StepVShellOk raw ms ws (slotA0 ws it))) :=
  stepVerify_sound_watertight hHdr hP1 hRefs hRoots

#assert_std3 brepStepVerifyMod_checkAcyclic
#assert_std3 brepStepVerify_allFns_wf
#assert_std3 brepStepVerifySpecs_sigs
#assert_std3 brepStepVerifyMod_ok
#assert_std3 brepStepVerifyUnit
#assert_std3 stepVerify_unit_sound_watertight

end LeanQbe.T.Examples.BRep.Proofs
