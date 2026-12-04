/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_expected_mask
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_clear_marks
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_export_vin1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_base_recs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_clause_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_bin_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_deriv_steps
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_verify_vxg1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_commit_vxg1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm_fuel
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `XorGaussWasm` (`Vibesat.Spec.XorGaussWasm`)

Re-exports all `18` per-function `XorGaussWasm` contracts and provides `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `: Spec` defs in hub, `0` `Proof.*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open LeanQbe.T

/-- Canonical `18`-row `SpecEntry` table matching `Vibesat.Src.XorGaussWasm.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vg_rd32",                    [i64, i64],                [i32],
      vgRd32Spec,                  true⟩
  , ⟨"vg_wr32",                    [i64, i64, i32],           [],
      vgWr32Spec,                  true⟩
  , ⟨"vg_rd16",                    [i64, i64],                [i32],
      vgRd16Spec,                  true⟩
  , ⟨"vg_wr16",                    [i64, i64, i32],           [],
      vgWr16Spec,                  true⟩
  , ⟨"vg_rd8",                     [i64, i64],                [i32],
      vgRd8Spec,                   true⟩
  , ⟨"vg_wr8",                     [i64, i64, i32],           [],
      vgWr8Spec,                   true⟩
  , ⟨"vg_popcnt32",                [i32],                     [i32],
      vgPopcnt32Spec,              true⟩
  , ⟨"vg_expected_mask",           [i32, i32],                [i32],
      vgExpectedMaskSpec,          true⟩
  , ⟨"vg_clear_marks",             [i64, i64, i64],           [],
      vgClearMarksSpec,            true⟩
  , ⟨"vibesat_export_vin1",        [i64, i64, i64],           [.bool, i32, i32],
      vibesatExportVin1Spec,       true⟩
  , ⟨"vg_check_base_recs",         [i64, i64, i64, i64, i64], [.bool],
      vgCheckBaseRecsSpec,         true⟩
  , ⟨"vg_check_clause_evs",        [i64, i64, i64, i64],      [.bool],
      vgCheckClauseEvsSpec,        true⟩
  , ⟨"vg_check_bin_evs",           [i64, i64, i64, i64],      [.bool],
      vgCheckBinEvsSpec,           true⟩
  , ⟨"vg_check_deriv_steps",       [i64, i64, i64, i64],      [i32],
      vgCheckDerivStepsSpec,       true⟩
  , ⟨"vibesat_verify_vxg1",        [i64, i64, i64, i64, i32], [i32, i64, i32],
      vibesatVerifyVxg1Spec,       true⟩
  , ⟨"vibesat_commit_vxg1",        [i64, i64, i64, i32, i32], [i64],
      vibesatCommitVxg1Spec,       true⟩
  , ⟨"vibesat_xorgauss_wasm_fuel", [i64, i64, i64],           [i64],
      vibesatXorgaussWasmFuelSpec, true⟩
  , ⟨"vibesat_xorgauss_wasm",      [i64, i64],                [i64],
      vibesatXorgaussWasmSpec,     true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vgRd32Spec_xfree
  · exact vgWr32Spec_xfree
  · exact vgRd16Spec_xfree
  · exact vgWr16Spec_xfree
  · exact vgRd8Spec_xfree
  · exact vgWr8Spec_xfree
  · exact vgPopcnt32Spec_xfree
  · exact vgExpectedMaskSpec_xfree
  · exact vgClearMarksSpec_xfree
  · exact vibesatExportVin1Spec_xfree
  · exact vgCheckBaseRecsSpec_xfree
  · exact vgCheckClauseEvsSpec_xfree
  · exact vgCheckBinEvsSpec_xfree
  · exact vgCheckDerivStepsSpec_xfree
  · exact vibesatVerifyVxg1Spec_xfree
  · exact vibesatCommitVxg1Spec_xfree
  · exact vibesatXorgaussWasmFuelSpec_xfree
  · exact vibesatXorgaussWasmSpec_xfree

theorem mem_vg_rd32 :
    ⟨"vg_rd32", [i64, i64], [i32], vgRd32Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_wr32 :
    ⟨"vg_wr32", [i64, i64, i32], [], vgWr32Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_rd16 :
    ⟨"vg_rd16", [i64, i64], [i32], vgRd16Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_wr16 :
    ⟨"vg_wr16", [i64, i64, i32], [], vgWr16Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_rd8 :
    ⟨"vg_rd8", [i64, i64], [i32], vgRd8Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_wr8 :
    ⟨"vg_wr8", [i64, i64, i32], [], vgWr8Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_popcnt32 :
    ⟨"vg_popcnt32", [i32], [i32], vgPopcnt32Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_expected_mask :
    ⟨"vg_expected_mask", [i32, i32], [i32], vgExpectedMaskSpec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_clear_marks :
    ⟨"vg_clear_marks", [i64, i64, i64], [], vgClearMarksSpec, true⟩ ∈ specs := by simp [specs]
theorem mem_vibesat_export_vin1 :
    ⟨"vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32],
      vibesatExportVin1Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_check_base_recs :
    ⟨"vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool],
      vgCheckBaseRecsSpec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_check_clause_evs :
    ⟨"vg_check_clause_evs", [i64, i64, i64, i64], [.bool],
      vgCheckClauseEvsSpec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_check_bin_evs :
    ⟨"vg_check_bin_evs", [i64, i64, i64, i64], [.bool],
      vgCheckBinEvsSpec, true⟩ ∈ specs := by simp [specs]
theorem mem_vg_check_deriv_steps :
    ⟨"vg_check_deriv_steps", [i64, i64, i64, i64], [i32],
      vgCheckDerivStepsSpec, true⟩ ∈ specs := by simp [specs]
theorem mem_vibesat_verify_vxg1 :
    ⟨"vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32],
      vibesatVerifyVxg1Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vibesat_commit_vxg1 :
    ⟨"vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64],
      vibesatCommitVxg1Spec, true⟩ ∈ specs := by simp [specs]
theorem mem_vibesat_xorgauss_wasm_fuel :
    ⟨"vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64],
      vibesatXorgaussWasmFuelSpec, true⟩ ∈ specs := by simp [specs]
theorem mem_vibesat_xorgauss_wasm :
    ⟨"vibesat_xorgauss_wasm", [i64, i64], [i64],
      vibesatXorgaussWasmSpec, true⟩ ∈ specs := by simp [specs]

theorem has_vg_rd32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "vg_rd32" vgRd32Spec :=
  Env.Sat.has h mem_vg_rd32 vgRd32Spec_xfree
theorem has_vg_wr32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "vg_wr32" vgWr32Spec :=
  Env.Sat.has h mem_vg_wr32 vgWr32Spec_xfree
theorem has_vg_rd16 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "vg_rd16" vgRd16Spec :=
  Env.Sat.has h mem_vg_rd16 vgRd16Spec_xfree
theorem has_vg_wr16 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "vg_wr16" vgWr16Spec :=
  Env.Sat.has h mem_vg_wr16 vgWr16Spec_xfree
theorem has_vg_rd8 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "vg_rd8" vgRd8Spec :=
  Env.Sat.has h mem_vg_rd8 vgRd8Spec_xfree
theorem has_vg_wr8 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "vg_wr8" vgWr8Spec :=
  Env.Sat.has h mem_vg_wr8 vgWr8Spec_xfree
theorem has_vg_popcnt32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "vg_popcnt32" vgPopcnt32Spec :=
  Env.Sat.has h mem_vg_popcnt32 vgPopcnt32Spec_xfree
theorem has_vg_expected_mask {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vg_expected_mask" vgExpectedMaskSpec :=
  Env.Sat.has h mem_vg_expected_mask vgExpectedMaskSpec_xfree
theorem has_vg_clear_marks {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vg_clear_marks" vgClearMarksSpec :=
  Env.Sat.has h mem_vg_clear_marks vgClearMarksSpec_xfree
theorem has_vibesat_export_vin1 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_export_vin1" vibesatExportVin1Spec :=
  Env.Sat.has h mem_vibesat_export_vin1 vibesatExportVin1Spec_xfree
theorem has_vg_check_base_recs {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vg_check_base_recs" vgCheckBaseRecsSpec :=
  Env.Sat.has h mem_vg_check_base_recs vgCheckBaseRecsSpec_xfree
theorem has_vg_check_clause_evs {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vg_check_clause_evs" vgCheckClauseEvsSpec :=
  Env.Sat.has h mem_vg_check_clause_evs vgCheckClauseEvsSpec_xfree
theorem has_vg_check_bin_evs {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vg_check_bin_evs" vgCheckBinEvsSpec :=
  Env.Sat.has h mem_vg_check_bin_evs vgCheckBinEvsSpec_xfree
theorem has_vg_check_deriv_steps {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vg_check_deriv_steps" vgCheckDerivStepsSpec :=
  Env.Sat.has h mem_vg_check_deriv_steps vgCheckDerivStepsSpec_xfree
theorem has_vibesat_verify_vxg1 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_verify_vxg1" vibesatVerifyVxg1Spec :=
  Env.Sat.has h mem_vibesat_verify_vxg1 vibesatVerifyVxg1Spec_xfree
theorem has_vibesat_commit_vxg1 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_commit_vxg1" vibesatCommitVxg1Spec :=
  Env.Sat.has h mem_vibesat_commit_vxg1 vibesatCommitVxg1Spec_xfree
theorem has_vibesat_xorgauss_wasm_fuel {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_xorgauss_wasm_fuel" vibesatXorgaussWasmFuelSpec :=
  Env.Sat.has h mem_vibesat_xorgauss_wasm_fuel vibesatXorgaussWasmFuelSpec_xfree
theorem has_vibesat_xorgauss_wasm {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_xorgauss_wasm" vibesatXorgaussWasmSpec :=
  Env.Sat.has h mem_vibesat_xorgauss_wasm vibesatXorgaussWasmSpec_xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
