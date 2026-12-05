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
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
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

/-- Small-footprint upstream specification table covering all `24` external callees of
`Src.Search`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Lucky.specs ++ Spec.Compact.specs ++ Spec.Extend.specs ++ Spec.Dimacs.specs ++
    [ ⟨"kissat_analyze", [i64], [i64], Spec.Analyze.analyzeSpec, true⟩
    , ⟨"kissat_reduce", [i64, .bool], [i64], Spec.Reduce.reduceSpec, true⟩
    , ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩
    , ⟨"kissat_has_elim_candidates", [i64], [.bool], Spec.Eliminate.hasElimCandidatesSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩
    , ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩
    , ⟨"kissat_scale_delta_probe", [i64, i64], [i64], scaleDeltaProbeSpec, true⟩
    , ⟨"kissat_probe", [i64, .bool], [i64], probeSpec, true⟩
    , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩
    , ⟨"kissat_eliminate", [i64, .bool], [i64], eliminateSpec, true⟩
    , ⟨"kissat_classify", [i64], [], m6ScalarUpdateSpec [], true⟩
    , ⟨"kissat_set_watermark", [i64, i64, i64], [], m6ScalarUpdateSpec [i64, i64], true⟩
    , ⟨"kissat_switch_search_mode", [i64], [], searchM6ScalarSpecWith [] empHdrFrame, true⟩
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

public theorem dualSpecs_sigs :
    Spec.Search.dualSpecs.map SpecEntry.sig = Src.Search.fns.map Fn.sig := by
  decide

public theorem dualSpecs_nodup :
    (Spec.Search.dualSpecs.map SpecEntry.name).Nodup :=
  Spec.Search.dualSpecs_nodup

public theorem dualSpecs_noExit :
    Spec.Search.dualSpecs.all SpecEntry.noExit = true :=
  Spec.Search.dualSpecs_noExit

public theorem dualSpecs_xfree : ∀ e ∈ Spec.Search.dualSpecs, Spec.XFree e.spec :=
  Spec.Search.dualSpecs_xfree

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

private structure SearchCallees (Γ : Env) : Prop where
  hLucky : Γ.Has "kissat_lucky" luckySpec
  hCompact : Γ.Has "kissat_compact" compactSpec
  hExtend : Γ.Has "kissat_extend" extendSpec
  hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec
  hAnalyze : Γ.Has "kissat_analyze" Spec.Analyze.analyzeSpec
  hReduce : Γ.Has "kissat_reduce" Spec.Reduce.reduceSpec
  hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec
  hHasElim : Γ.Has "kissat_has_elim_candidates" Spec.Eliminate.hasElimCandidatesSpec
  hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec
  hSparse : Γ.Has "kissat_sparse_collect" sparseCollectSpec
  hScale : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec
  hProbe : Γ.Has "kissat_probe" probeSpec
  hBack : Γ.Has "kissat_backtrack" backtrackSpec
  hElim : Γ.Has "kissat_eliminate" eliminateSpec
  hClassify : Γ.Has "kissat_classify" (m6ScalarUpdateSpec [])
  hSetWm : Γ.Has "kissat_set_watermark" (m6ScalarUpdateSpec [i64, i64])
  hSwitch : Γ.Has "kissat_switch_search_mode" (searchM6ScalarSpecWith [] empHdrFrame)
  hRestarting : Γ.Has "kissat_restarting" restartingSpec
  hRestart : Γ.Has "kissat_restart" restartSpec
  hReorder : Γ.Has "kissat_reorder" reorderSpec
  hRephase : Γ.Has "kissat_rephase" rephaseSpec
  hDec : Γ.Has "kissat_decide" decideSpec
  hInit : Γ.Has "kissat_init_workspace" initWorkspaceSpec
  hParseBody : Γ.Has "kissat_parse_dimacs_body" parseDimacsBodySpec

private theorem searchCallees {Γ : Env} (hDeps : Γ.Sat deps) : SearchCallees Γ where
  hLucky := has_kissat_lucky fun _ he =>
    hDeps _ (by simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl he))))
  hCompact := has_kissat_compact fun _ he =>
    hDeps _ (by simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr he))))
  hExtend := has_kissat_extend fun _ he =>
    hDeps _ (by simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inr he)))
  hCheck := has_kissat_check_model fun _ he =>
    hDeps _ (by simp only [deps, List.mem_append]; exact Or.inl (Or.inr he))
  hAnalyze := hDeps.has (e := ⟨"kissat_analyze", [i64], [i64], Spec.Analyze.analyzeSpec, true⟩)
    (by simp [deps]) Spec.Analyze.analyzeSpec_xfree
  hReduce := hDeps.has (e := ⟨"kissat_reduce", [i64, .bool], [i64], Spec.Reduce.reduceSpec, true⟩)
    (by simp [deps]) Spec.Reduce.reduceSpec_xfree
  hFlush := hDeps.has
    (e := ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩)
    (by simp [deps]) Spec.PropSearch.flushTrailSpec_xfree
  hHasElim := hDeps.has
    (e := ⟨"kissat_has_elim_candidates", [i64], [.bool], Spec.Eliminate.hasElimCandidatesSpec,
      true⟩)
    (by simp [deps]) Spec.Eliminate.hasElimCandidatesSpec_xfree
  hProp := hDeps.has (e := ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩)
    (by simp [deps]) (by unfold searchPropagateSpec; xfree)
  hSparse := hDeps.has (e := ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩)
    (by simp [deps]) (by unfold sparseCollectSpec; xfree)
  hScale := hDeps.has
    (e := ⟨"kissat_scale_delta_probe", [i64, i64], [i64], scaleDeltaProbeSpec, true⟩)
    (by simp [deps]) (by unfold scaleDeltaProbeSpec; xfree)
  hProbe := hDeps.has (e := ⟨"kissat_probe", [i64, .bool], [i64], probeSpec, true⟩)
    (by simp [deps]) (by unfold probeSpec; xfree)
  hBack := hDeps.has (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩)
    (by simp [deps]) (by unfold backtrackSpec; xfree)
  hElim := hDeps.has (e := ⟨"kissat_eliminate", [i64, .bool], [i64], eliminateSpec, true⟩)
    (by simp [deps]) (by unfold eliminateSpec; xfree)
  hClassify := hDeps.has (e := ⟨"kissat_classify", [i64], [], m6ScalarUpdateSpec [], true⟩)
    (by simp [deps]) (by unfold m6ScalarUpdateSpec; xfree)
  hSetWm := hDeps.has
    (e := ⟨"kissat_set_watermark", [i64, i64, i64], [], m6ScalarUpdateSpec [i64, i64], true⟩)
    (by simp [deps]) (by unfold m6ScalarUpdateSpec; xfree)
  hSwitch := hDeps.has
    (e := ⟨"kissat_switch_search_mode", [i64], [],
      searchM6ScalarSpecWith [] empHdrFrame, true⟩)
    (by simp [deps]) (by unfold searchM6ScalarSpecWith; xfree)
  hRestarting := hDeps.has (e := ⟨"kissat_restarting", [i64], [i64], restartingSpec, true⟩)
    (by simp [deps]) (by unfold restartingSpec; xfree)
  hRestart := hDeps.has (e := ⟨"kissat_restart", [i64], [], restartSpec, true⟩)
    (by simp [deps]) (by unfold restartSpec; xfree)
  hReorder := hDeps.has (e := ⟨"kissat_reorder", [i64, i64], [i64], reorderSpec, true⟩)
    (by simp [deps]) (by unfold reorderSpec; xfree)
  hRephase := hDeps.has (e := ⟨"kissat_rephase", [i64], [], rephaseSpec, true⟩)
    (by simp [deps]) (by unfold rephaseSpec; xfree)
  hDec := hDeps.has (e := ⟨"kissat_decide", [i64], [i64], decideSpec, true⟩)
    (by simp [deps]) (by unfold decideSpec; xfree)
  hInit := hDeps.has
    (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], initWorkspaceSpec, true⟩)
    (by simp [deps]) (by unfold initWorkspaceSpec; xfree)
  hParseBody := hDeps.has
    (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64], parseDimacsBodySpec, true⟩)
    (by simp [deps]) (by unfold parseDimacsBodySpec; xfree)

/-- Top-level segmented soundness certificate for `Src.Search` (`5` functions, `24` deps). -/
public theorem cert : SegCert deps Src.Search.fns Spec.Search.specs := by
  intro Γ hDeps hOwn
  let c := searchCallees hDeps
  have hPrep := has_kissat_preprocess hOwn
  have hSimp := has_kissat_simplify hOwn
  have hSearch := has_kissat_search hOwn
  have hSeeded := has_kissat_solve_bytes_seeded hOwn
  simp only [Src.Search.fns, Spec.Search.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_preprocess_wp Γ c.hLucky c.hProp c.hSparse c.hCompact
      c.hScale c.hProbe⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_simplify_wp Γ c.hBack c.hProbe c.hHasElim c.hElim⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_search_wp Γ c.hFlush c.hLucky c.hClassify c.hSetWm c.hProp
      c.hAnalyze c.hReduce c.hSwitch c.hRestarting c.hRestart c.hReorder c.hRephase c.hHasElim
      hSimp c.hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_solve_bytes_seeded_wp Γ c.hInit c.hParseBody hPrep hSearch c.hExtend c.hCheck⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_solve_bytes_wp Γ hSeeded⟩

/-- Dual SAT+UNSAT top-level segmented certificate for `Src.Search` (`5` functions, `24` deps). -/
public theorem dualCert : SegCert deps Src.Search.fns Spec.Search.dualSpecs := by
  intro Γ hDeps hOwn
  let c := searchCallees hDeps
  have hPrep := has_kissat_preprocess_dual hOwn
  have hSimp := has_kissat_simplify_dual hOwn
  have hSearch := has_kissat_search_dual hOwn
  have hSeededDual := has_kissat_solve_bytes_seeded_dual hOwn
  simp only [Src.Search.fns, Spec.Search.dualSpecs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_preprocess_wp Γ c.hLucky c.hProp c.hSparse c.hCompact
      c.hScale c.hProbe⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_simplify_wp Γ c.hBack c.hProbe c.hHasElim c.hElim⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_search_wp Γ c.hFlush c.hLucky c.hClassify c.hSetWm c.hProp
      c.hAnalyze c.hReduce c.hSwitch c.hRestarting c.hRestart c.hReorder c.hRephase c.hHasElim
      hSimp c.hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_solve_bytes_seeded_dual_wp Γ c.hInit c.hParseBody hPrep hSearch c.hExtend c.hCheck⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_solve_bytes_dual_wp Γ hSeededDual⟩

end LeanQbe.T.Examples.Kissat.Proofs.Search
