/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_preprocess
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_simplify
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_search
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_solve_bytes_seeded
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_solve_bytes

/-!
# Canonical Upward-Only Certificate Hub for `Search` (`Proofs.Search`)

Assembles `SegCert deps Src.Search.fns Spec.Search.specs` from the `5` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Search.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Search
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Small-footprint upstream specification table covering all `23` external callees of
`Src.Search`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Lucky.specs ++ Spec.Compact.specs ++ Spec.Extend.specs ++ Spec.Dimacs.specs ++
    [ ⟨"kissat_analyze", [i64], [i64], Spec.Analyze.analyzeSpec, true⟩
    , ⟨"kissat_reduce", [i64, .bool], [i64], Spec.Reduce.reduceSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩
    , ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩
    , ⟨"kissat_scale_delta_probe", [i64, i64], [i64], scaleDeltaProbeSpec, true⟩
    , ⟨"kissat_probe", [i64, .bool], [i64], probeSpec, true⟩
    , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩
    , ⟨"kissat_eliminate", [i64, .bool], [i64], eliminateSpec, true⟩
    , ⟨"kissat_classify", [i64], [], m6ScalarUpdateSpec [], true⟩
    , ⟨"kissat_set_watermark", [i64, i64, i64], [], m6ScalarUpdateSpec [i64, i64], true⟩
    , ⟨"kissat_switch_search_mode", [i64], [], m6ScalarUpdateSpec [], true⟩
    , ⟨"kissat_restarting", [i64], [i64], restartingSpec, true⟩
    , ⟨"kissat_restart", [i64], [], restartSpec, true⟩
    , ⟨"kissat_reorder", [i64, i64], [i64], reorderSpec, true⟩
    , ⟨"kissat_rephase", [i64], [], rephaseSpec, true⟩
    , ⟨"kissat_decide", [i64], [i64], decideSpec, true⟩
    , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], initWorkspaceSpec, true⟩
    , ⟨"kissat_parse_dimacs_body", [i64, i64], [i64], parseDimacsBodySpec, true⟩ ]

public theorem specs_sigs :
    Spec.Search.specs.map SpecEntry.sig = Src.Search.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Search.specs.map SpecEntry.name).Nodup :=
  Spec.Search.specs_nodup

public theorem specs_noExit :
    Spec.Search.specs.all SpecEntry.noExit = true :=
  Spec.Search.specs_noExit

public theorem specs_xfree : ∀ e ∈ Spec.Search.specs, Spec.XFree e.spec :=
  Spec.Search.specs_xfree

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.Search` (`5` functions, `23` deps). -/
public theorem cert : SegCert deps Src.Search.fns Spec.Search.specs := by
  intro Γ hDeps hOwn
  have hLuckySat : Γ.Sat Spec.Lucky.specs := fun _ he =>
    hDeps _ (by simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl he))))
  have hCompactSat : Γ.Sat Spec.Compact.specs := fun _ he =>
    hDeps _ (by simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr he))))
  have hExtendSat : Γ.Sat Spec.Extend.specs := fun _ he =>
    hDeps _ (by simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inr he)))
  have hDimacsSat : Γ.Sat Spec.Dimacs.specs := fun _ he =>
    hDeps _ (by simp only [deps, List.mem_append]; exact Or.inl (Or.inr he))
  have hLucky := has_kissat_lucky hLuckySat
  have hCompacting := has_kissat_compacting hCompactSat
  have hCompact := has_kissat_compact hCompactSat
  have hExtend := has_kissat_extend hExtendSat
  have hCheck := has_kissat_check_model hDimacsSat
  have hAnalyze : Γ.Has "kissat_analyze" Spec.Analyze.analyzeSpec :=
    hDeps.has (e := ⟨"kissat_analyze", [i64], [i64], Spec.Analyze.analyzeSpec, true⟩)
      (by simp [deps]) Spec.Analyze.analyzeSpec_xfree
  have hReduce : Γ.Has "kissat_reduce" Spec.Reduce.reduceSpec :=
    hDeps.has (e := ⟨"kissat_reduce", [i64, .bool], [i64], Spec.Reduce.reduceSpec, true⟩)
      (by simp [deps]) Spec.Reduce.reduceSpec_xfree
  have hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec :=
    hDeps.has (e := ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩)
      (by simp [deps]) (by unfold searchPropagateSpec; xfree)
  have hSparse : Γ.Has "kissat_sparse_collect" sparseCollectSpec :=
    hDeps.has (e := ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩)
      (by simp [deps]) (by unfold sparseCollectSpec; xfree)
  have hScale : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec :=
    hDeps.has (e := ⟨"kissat_scale_delta_probe", [i64, i64], [i64],
        scaleDeltaProbeSpec, true⟩)
      (by simp [deps]) (by unfold scaleDeltaProbeSpec; xfree)
  have hProbe : Γ.Has "kissat_probe" probeSpec :=
    hDeps.has (e := ⟨"kissat_probe", [i64, .bool], [i64], probeSpec, true⟩)
      (by simp [deps]) (by unfold probeSpec; xfree)
  have hBack : Γ.Has "kissat_backtrack" backtrackSpec :=
    hDeps.has (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩)
      (by simp [deps]) (by unfold backtrackSpec; xfree)
  have hElim : Γ.Has "kissat_eliminate" eliminateSpec :=
    hDeps.has (e := ⟨"kissat_eliminate", [i64, .bool], [i64], eliminateSpec, true⟩)
      (by simp [deps]) (by unfold eliminateSpec; xfree)
  have hClassify : Γ.Has "kissat_classify" (m6ScalarUpdateSpec []) :=
    hDeps.has (e := ⟨"kissat_classify", [i64], [], m6ScalarUpdateSpec [], true⟩)
      (by simp [deps]) (by unfold m6ScalarUpdateSpec; xfree)
  have hSetWm : Γ.Has "kissat_set_watermark" (m6ScalarUpdateSpec [i64, i64]) :=
    hDeps.has (e := ⟨"kissat_set_watermark", [i64, i64, i64], [],
        m6ScalarUpdateSpec [i64, i64], true⟩)
      (by simp [deps]) (by unfold m6ScalarUpdateSpec; xfree)
  have hSwitch : Γ.Has "kissat_switch_search_mode" (m6ScalarUpdateSpec []) :=
    hDeps.has (e := ⟨"kissat_switch_search_mode", [i64], [], m6ScalarUpdateSpec [], true⟩)
      (by simp [deps]) (by unfold m6ScalarUpdateSpec; xfree)
  have hRestarting : Γ.Has "kissat_restarting" restartingSpec :=
    hDeps.has (e := ⟨"kissat_restarting", [i64], [i64], restartingSpec, true⟩)
      (by simp [deps]) (by unfold restartingSpec; xfree)
  have hRestart : Γ.Has "kissat_restart" restartSpec :=
    hDeps.has (e := ⟨"kissat_restart", [i64], [], restartSpec, true⟩)
      (by simp [deps]) (by unfold restartSpec; xfree)
  have hReorder : Γ.Has "kissat_reorder" reorderSpec :=
    hDeps.has (e := ⟨"kissat_reorder", [i64, i64], [i64], reorderSpec, true⟩)
      (by simp [deps]) (by unfold reorderSpec; xfree)
  have hRephase : Γ.Has "kissat_rephase" rephaseSpec :=
    hDeps.has (e := ⟨"kissat_rephase", [i64], [], rephaseSpec, true⟩)
      (by simp [deps]) (by unfold rephaseSpec; xfree)
  have hDec : Γ.Has "kissat_decide" decideSpec :=
    hDeps.has (e := ⟨"kissat_decide", [i64], [i64], decideSpec, true⟩)
      (by simp [deps]) (by unfold decideSpec; xfree)
  have hInit : Γ.Has "kissat_init_workspace" initWorkspaceSpec :=
    hDeps.has (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        initWorkspaceSpec, true⟩)
      (by simp [deps]) (by unfold initWorkspaceSpec; xfree)
  have hParseBody : Γ.Has "kissat_parse_dimacs_body" parseDimacsBodySpec :=
    hDeps.has (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
        parseDimacsBodySpec, true⟩)
      (by simp [deps]) (by unfold parseDimacsBodySpec; xfree)
  have hPrep := has_kissat_preprocess hOwn
  have hSimp := has_kissat_simplify hOwn
  have hSearch := has_kissat_search hOwn
  have hSeeded := has_kissat_solve_bytes_seeded hOwn
  simp only [Src.Search.fns, Spec.Search.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_preprocess_wp Γ hLucky hProp hSparse hCompact hScale hProbe hCompacting⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_simplify_wp Γ hBack hProbe hElim hCompacting hCompact⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_search_wp Γ hLucky hClassify hSetWm hProp hAnalyze hReduce hSwitch hRestarting
        hRestart hReorder hRephase hSimp hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_solve_bytes_seeded_wp Γ hInit hParseBody hPrep hSearch hExtend hCheck⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_solve_bytes_wp Γ hSeeded⟩

end LeanQbe.T.Examples.Kissat.Proofs.Search
