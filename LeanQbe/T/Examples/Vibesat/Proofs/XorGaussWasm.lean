/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_rd32
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_wr32
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_rd16
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_wr16
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_rd8
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_wr8
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_popcnt32
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_expected_mask
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_clear_marks
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_export_vin1
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_check_base_recs
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_check_clause_evs
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_check_bin_evs
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vg_check_deriv_steps
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_verify_vxg1
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_commit_vxg1
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_xorgauss_wasm_fuel
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_xorgauss_wasm

/-!
# Canonical Upward-Only Certificate Hub for `XorGaussWasm` (`Vibesat.Proofs.XorGaussWasm`)

Assembles `SegCert deps Vibesat.Src.XorGaussWasm.fns Vibesat.Spec.XorGaussWasm.specs` from the
`18` per-function FrameCalc WP proofs (`set_option framecalc.check true`, `0` legacy `Kissat` Proof
imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src

/-- Canonical `SpecEntry` row for the single Wasm extern `vibesat_wasm_xorgauss`. -/
@[expose] public def vibesatWasmExternRow : SpecEntry :=
  ⟨ XorGaussWasm.vibesat_wasm_extern.name
  , XorGaussWasm.vibesat_wasm_extern.as
  , XorGaussWasm.vibesat_wasm_extern.rs
  , vibesatWasmExternSpec
  , true ⟩

/-- External host + Wasm callee table required by `Vibesat.Src.XorGaussWasm` (`wasmExternRow` +
`Arena`, `Clause`, `kissat_search_propagate`, and `Watch`). -/
@[expose] public def deps : List SpecEntry :=
  [vibesatWasmExternRow] ++ Kissat.Spec.Arena.specs ++ Kissat.Spec.Clause.specs ++
    [⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩] ++
    Kissat.Spec.Watch.specs

public theorem specs_sigs :
    Spec.XorGaussWasm.specs.map SpecEntry.sig = XorGaussWasm.fns.map Fn.sig := by
  decide

public theorem specs_nodup : (Spec.XorGaussWasm.specs.map SpecEntry.name).Nodup :=
  Spec.XorGaussWasm.specs_nodup

public theorem specs_noExit : Spec.XorGaussWasm.specs.all SpecEntry.noExit = true :=
  Spec.XorGaussWasm.specs_noExit

public theorem specs_xfree : ∀ e ∈ Spec.XorGaussWasm.specs, Spec.XFree e.spec :=
  Spec.XorGaussWasm.specs_xfree

private theorem has_wasm {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "vibesat_wasm_xorgauss" vibesatWasmExternSpec :=
  h.left.left.left.left.has (e := vibesatWasmExternRow) (by simp [vibesatWasmExternRow])
    vibesatWasmExternSpec_xfree

private theorem has_arenaNext {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_arena_next" Kissat.Spec.Arena.arenaNextSpec :=
  Kissat.Spec.Arena.has_kissat_arena_next h.left.left.left.right

private theorem has_assignUnit {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_assign_unit" Kissat.Spec.Clause.assignUnitSpec :=
  h.left.left.right.has
    (e := ⟨"kissat_assign_unit", [i64, i32], [.bool],
      Kissat.Spec.Clause.assignUnitSpec, true⟩)
    (by simp [Kissat.Spec.Clause.specs]) (by unfold Kissat.Spec.Clause.assignUnitSpec; xfree)

private theorem has_addBinTop {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_new_binary_clause" Kissat.Spec.Clause.addBinTopSpec :=
  h.left.left.right.has
    (e := ⟨"kissat_new_binary_clause", [i64, i32, i32], [i64],
      Kissat.Spec.Clause.addBinTopSpec, true⟩)
    (by simp [Kissat.Spec.Clause.specs]) (by unfold Kissat.Spec.Clause.addBinTopSpec; xfree)

private theorem has_newClause {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_new_clause" Kissat.Spec.Clause.newClauseSpec :=
  h.left.left.right.has
    (e := ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64],
      Kissat.Spec.Clause.newClauseSpec, true⟩)
    (by simp [Kissat.Spec.Clause.specs]) (by unfold Kissat.Spec.Clause.newClauseSpec; xfree)

private theorem has_searchPropagate {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_search_propagate" searchPropagateSpec :=
  h.left.right.has (e := ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩)
    (by simp) (by unfold searchPropagateSpec; xfree)

private theorem has_hasBinary {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_has_binary" Kissat.Spec.Watch.hasBinarySpec :=
  h.right.has
    (e := ⟨"kissat_has_binary", [i64, i32, i32], [.bool],
      Kissat.Spec.Watch.hasBinarySpec, true⟩)
    (by simp [Kissat.Spec.Watch.specs]) (by unfold Kissat.Spec.Watch.hasBinarySpec; xfree)

private theorem has_hasTernary {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_has_ternary" Kissat.Spec.Watch.hasTernarySpec :=
  h.right.has
    (e := ⟨"kissat_has_ternary", [i64, i32, i32, i32], [.bool],
      Kissat.Spec.Watch.hasTernarySpec, true⟩)
    (by simp [Kissat.Spec.Watch.specs]) (by unfold Kissat.Spec.Watch.hasTernarySpec; xfree)

/-- Convenience entry for `Claims.Core.VibesatGf2`: `vibesat_verify_vxg1` WP from `deps` +
`Spec.XorGaussWasm.specs`. -/
public theorem verify_vxg1_wp_of_deps (Γ : Env) (_hDeps : Γ.Sat deps)
    (hOwn : Γ.Sat Spec.XorGaussWasm.specs) (a : Tup Val [i64, i64, i64, i64, i32]) (m : Mem 64)
    (Q : Post [i32, i64, i32]) (X : XPost) (hPre : vibesatVerifyVxg1Spec a m Q X) :
    Func.wp Γ XorGaussWasm.Part2.vibesat_verify_vxg1_body a m Q X :=
  vibesat_verify_vxg1_wp Γ (has_vg_rd32 hOwn) (has_vg_rd8 hOwn) (has_vg_expected_mask hOwn)
    (has_vg_check_base_recs hOwn) (has_vg_check_clause_evs hOwn) (has_vg_check_bin_evs hOwn)
    (has_vg_check_deriv_steps hOwn) a m Q X hPre

/-- Top-level segmented soundness certificate for `Vibesat.Src.XorGaussWasm` (`18` functions). -/
public theorem cert : SegCert deps XorGaussWasm.fns Spec.XorGaussWasm.specs := by
  intro Γ hDeps hOwn
  have hWasm := has_wasm hDeps
  have hNext := has_arenaNext hDeps
  have hAddU := has_assignUnit hDeps
  have hAddB := has_addBinTop hDeps
  have hAddC := has_newClause hDeps
  have hProp := has_searchPropagate hDeps
  have hBin := has_hasBinary hDeps
  have hTern := has_hasTernary hDeps
  have hRd32 := has_vg_rd32 hOwn
  have hWr32 := has_vg_wr32 hOwn
  have hRd16 := has_vg_rd16 hOwn
  have hWr16 := has_vg_wr16 hOwn
  have hRd8 := has_vg_rd8 hOwn
  have hWr8 := has_vg_wr8 hOwn
  have hPop := has_vg_popcnt32 hOwn
  have hExp := has_vg_expected_mask hOwn
  have hClr := has_vg_clear_marks hOwn
  have hVin := has_vibesat_export_vin1 hOwn
  have hBase := has_vg_check_base_recs hOwn
  have hCev := has_vg_check_clause_evs hOwn
  have hBev := has_vg_check_bin_evs hOwn
  have hDeriv := has_vg_check_deriv_steps hOwn
  have hVer := has_vibesat_verify_vxg1 hOwn
  have hCom := has_vibesat_commit_vxg1 hOwn
  have hFuel := has_vibesat_xorgauss_wasm_fuel hOwn
  simp only [XorGaussWasm.fns, XorGaussWasm.Part1.fns, XorGaussWasm.Part2.fns,
    Spec.XorGaussWasm.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_rd32_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_wr32_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_rd16_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_wr16_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_rd8_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_wr8_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_popcnt32_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_expected_mask_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_clear_marks_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_export_vin1_wp Γ hNext hWr32 hWr16⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_check_base_recs_wp Γ hRd8 hRd32⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_check_clause_evs_wp Γ hRd32 hRd16 hRd8 hPop hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_check_bin_evs_wp Γ hRd32 hRd16 hRd8 hPop hBin⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vg_check_deriv_steps_wp Γ hRd32 hRd8 hClr⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_verify_vxg1_wp Γ hRd32 hRd8 hExp hBase hCev hBev hDeriv⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      vibesat_commit_vxg1_wp Γ hAddU hBin hAddB hTern hAddC hPop hProp⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_xorgauss_wasm_fuel_wp Γ hVin hWasm hVer hCom⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_xorgauss_wasm_wp Γ hFuel⟩

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
