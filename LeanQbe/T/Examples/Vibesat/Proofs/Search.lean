/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.Search
public import LeanQbe.T.Examples.Vibesat.Spec.Search
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.vibesat_card_refute
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Proofs.Search
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_preprocess_m6
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_simplify_m6
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_search_m6
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_solve_bytes_wasm
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_solve_bytes

/-!
# Canonical Upward-Only Certificate Hub for `Vibesat.Src.Search` (`Vibesat.Proofs.Search`)

Assembles `SegCert deps Vibesat.Src.Search.fns Vibesat.Spec.Search.specs` from the `5` per-function
FrameCalc dual SAT+UNSAT WP proofs under `Vibesat.Proofs.Search.*` (`set_option framecalc.check
true`, `0` legacy `Kissat` Proof imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality

/-- Combined upstream dependency table for `Vibesat.Src.Search`: Kissat's `24` `Search.deps` plus
`kissat_fixed_bytes` and `vibesat_xorgauss_wasm`. -/
@[expose] public def deps : List SpecEntry :=
  Kissat.Proofs.Search.deps ++
    [ ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩
    , ⟨"vibesat_xorgauss_wasm", [i64, i64], [i64], vibesatXorgaussWasmSpec, true⟩
    , ⟨"vibesat_card_refute", [i64], [i64], vibesatCardRefuteSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Search.specs.map SpecEntry.sig = Vibesat.Src.Search.fns.map Fn.sig := by
  decide

public theorem specs_nodup : (Spec.Search.specs.map SpecEntry.name).Nodup :=
  Spec.Search.specs_nodup

public theorem specs_noExit : Spec.Search.specs.all SpecEntry.noExit = true :=
  Spec.Search.specs_noExit

public theorem specs_xfree : ∀ e ∈ Spec.Search.specs, Spec.XFree e.spec :=
  Spec.Search.specs_xfree

private theorem searchCallees_sat {Γ : Env} (hDeps : Γ.Sat deps) :
    Γ.Sat Kissat.Proofs.Search.deps :=
  hDeps.left

private theorem has_fixedBytes {Γ : Env} (hDeps : Γ.Sat deps) :
    Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
  hDeps.right.has (e := ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩)
    (by simp) kissatFixedBytesSpec_xfree

private theorem has_xorgaussWasm {Γ : Env} (hDeps : Γ.Sat deps) :
    Γ.Has "vibesat_xorgauss_wasm" vibesatXorgaussWasmSpec :=
  hDeps.right.has (e := ⟨"vibesat_xorgauss_wasm", [i64, i64], [i64], vibesatXorgaussWasmSpec,
    true⟩) (by simp) vibesatXorgaussWasmSpec_xfree

private theorem has_cardRefute {Γ : Env} (hDeps : Γ.Sat deps) :
    Γ.Has "vibesat_card_refute" vibesatCardRefuteSpec :=
  hDeps.right.has (e := ⟨"vibesat_card_refute", [i64], [i64], vibesatCardRefuteSpec,
    true⟩) (by simp) vibesatCardRefuteSpec_xfree

/-- Top-level segmented dual SAT+UNSAT soundness certificate for `Vibesat.Src.Search` (`5` fns). -/
public theorem cert : SegCert deps Vibesat.Src.Search.fns Spec.Search.specs := by
  intro Γ hDeps hOwn
  have hK := searchCallees_sat hDeps
  have hLucky := Kissat.Spec.Lucky.has_kissat_lucky fun _ he =>
    hK _ (by
      simp only [Kissat.Proofs.Search.deps, List.mem_append]; exact .inl (.inl (.inl (.inl he))))
  have hCompact := Kissat.Spec.Compact.has_kissat_compact fun _ he =>
    hK _ (by
      simp only [Kissat.Proofs.Search.deps, List.mem_append]; exact .inl (.inl (.inl (.inr he))))
  have hExtend := Kissat.Spec.Extend.has_kissat_extend fun _ he =>
    hK _ (by simp only [Kissat.Proofs.Search.deps, List.mem_append]; exact .inl (.inl (.inr he)))
  have hCheck := Kissat.Spec.Dimacs.has_kissat_check_model fun _ he =>
    hK _ (by simp only [Kissat.Proofs.Search.deps, List.mem_append]; exact .inl (.inr he))
  have hParseHdr := Kissat.Spec.Dimacs.has_kissat_parse_header fun _ he =>
    hK _ (by simp only [Kissat.Proofs.Search.deps, List.mem_append]; exact .inl (.inr he))
  have hAnalyze := hK.has (e := ⟨"kissat_analyze", [i64], [i64],
    Kissat.Spec.Analyze.analyzeSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) Kissat.Spec.Analyze.analyzeSpec_xfree
  have hReduce := hK.has (e := ⟨"kissat_reduce", [i64, .bool], [i64],
    Kissat.Spec.Reduce.reduceSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) Kissat.Spec.Reduce.reduceSpec_xfree
  have hFlush := hK.has (e := ⟨"kissat_flush_trail", [i64], [i64],
    Kissat.Spec.PropSearch.flushTrailSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) Kissat.Spec.PropSearch.flushTrailSpec_xfree
  have hHasElim := hK.has (e := ⟨"kissat_has_elim_candidates", [i64], [.bool],
    Kissat.Spec.Eliminate.hasElimCandidatesSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) Kissat.Spec.Eliminate.hasElimCandidatesSpec_xfree
  have hProp := hK.has (e := ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec,
    true⟩) (by simp [Kissat.Proofs.Search.deps]) (by unfold searchPropagateSpec; xfree)
  have hSparse := hK.has (e := ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold sparseCollectSpec; xfree)
  have hScale := hK.has (e := ⟨"kissat_scale_delta_probe", [i64, i64], [i64], scaleDeltaProbeSpec,
    true⟩) (by simp [Kissat.Proofs.Search.deps]) (by unfold scaleDeltaProbeSpec; xfree)
  have hProbe := hK.has (e := ⟨"kissat_probe", [i64, .bool], [i64], probeSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold probeSpec; xfree)
  have hBack := hK.has (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold backtrackSpec; xfree)
  have hElim := hK.has (e := ⟨"kissat_eliminate", [i64, .bool], [i64], eliminateSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold eliminateSpec; xfree)
  have hClassify := hK.has (e := ⟨"kissat_classify", [i64], [], m6ScalarUpdateSpec [], true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold m6ScalarUpdateSpec; xfree)
  have hSetWm := hK.has (e := ⟨"kissat_set_watermark", [i64, i64, i64], [],
    m6ScalarUpdateSpec [i64, i64], true⟩) (by simp [Kissat.Proofs.Search.deps])
    (by unfold m6ScalarUpdateSpec; xfree)
  have hSwitch := hK.has (e := ⟨"kissat_switch_search_mode", [i64], [],
    searchM6ScalarSpecWith [] empHdrFrame, true⟩) (by simp [Kissat.Proofs.Search.deps])
    (by unfold searchM6ScalarSpecWith; xfree)
  have hRestarting := hK.has (e := ⟨"kissat_restarting", [i64], [i64], restartingSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold restartingSpec; xfree)
  have hRestart := hK.has (e := ⟨"kissat_restart", [i64], [], restartSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold restartSpec; xfree)
  have hReorder := hK.has (e := ⟨"kissat_reorder", [i64, i64], [i64], reorderSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold reorderSpec; xfree)
  have hRephase := hK.has (e := ⟨"kissat_rephase", [i64], [], rephaseSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold rephaseSpec; xfree)
  have hDec := hK.has (e := ⟨"kissat_decide", [i64], [i64], decideSpec, true⟩)
    (by simp [Kissat.Proofs.Search.deps]) (by unfold decideSpec; xfree)
  have hInit := hK.has (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
    initWorkspaceSpec, true⟩) (by simp [Kissat.Proofs.Search.deps])
    (by unfold initWorkspaceSpec; xfree)
  have hParseBody := hK.has (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
    parseDimacsBodySpec, true⟩) (by simp [Kissat.Proofs.Search.deps])
    (by unfold parseDimacsBodySpec; xfree)
  have hFixed := has_fixedBytes hDeps
  have hXg := has_xorgaussWasm hDeps
  have hCard := has_cardRefute hDeps
  have hPrep := has_vibesat_preprocess_m6 hOwn
  have hSimp := has_vibesat_simplify_m6 hOwn
  have hSearch := has_vibesat_search_m6 hOwn
  have hWasm := has_vibesat_solve_bytes_wasm hOwn
  simp only [Vibesat.Src.Search.fns, Spec.Search.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      vibesat_preprocess_m6_wp Γ hLucky hProp hSparse hCompact hXg hCard hScale hProbe⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      vibesat_simplify_m6_wp Γ hBack hProbe hHasElim hElim⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_search_m6_wp Γ hFlush hLucky hClassify hSetWm hProp hAnalyze
      hReduce hSwitch hRestarting hRestart hReorder hRephase hHasElim hSimp hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      vibesat_solve_bytes_wasm_wp Γ hInit hParseBody hPrep hSearch hExtend hCheck⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_solve_bytes_wp Γ hParseHdr hFixed hWasm⟩

end LeanQbe.T.Examples.Vibesat.Proofs.Search
