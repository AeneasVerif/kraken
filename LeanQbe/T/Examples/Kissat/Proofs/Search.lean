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
public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Spec.Reduce
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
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
open LeanQbe.T.Examples.Kissat.Proofs.Lib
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
    (Spec.Search.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Search.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Search.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Search.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> exact fun _ _ _ _ _ h => h

public theorem dualSpecs_sigs :
    Spec.Search.dualSpecs.map SpecEntry.sig = Src.Search.fns.map Fn.sig := by
  decide

public theorem dualSpecs_nodup :
    (Spec.Search.dualSpecs.map SpecEntry.name).Nodup := by
  decide

public theorem dualSpecs_noExit :
    Spec.Search.dualSpecs.all SpecEntry.noExit = true := rfl

public theorem dualSpecs_xfree : ∀ e ∈ Spec.Search.dualSpecs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Search.dualSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> exact fun _ _ _ _ _ h => h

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
  hLucky := SpecTable.has_at hDeps.left.left.left.left 3 rfl (fun _ _ _ _ _ h => h)
  hCompact := SpecTable.has_at hDeps.left.left.left.right 10 rfl (fun _ _ _ _ _ h => h)
  hExtend := SpecTable.has_at hDeps.left.left.right 4 rfl (fun _ _ _ _ _ h => h)
  hCheck := SpecTable.has_at hDeps.left.right 7 rfl (fun _ _ _ _ _ h => h)
  hAnalyze := SpecTable.has_at hDeps.right 0 rfl (fun _ _ _ _ _ h => h)
  hReduce := SpecTable.has_at hDeps.right 1 rfl (fun _ _ _ _ _ h => h)
  hFlush := SpecTable.has_at hDeps.right 2 rfl (fun _ _ _ _ _ h => h)
  hHasElim := SpecTable.has_at hDeps.right 3 rfl (fun _ _ _ _ _ h => h)
  hProp := SpecTable.has_at hDeps.right 4 rfl (by unfold searchPropagateSpec; xfree)
  hSparse := SpecTable.has_at hDeps.right 5 rfl (by unfold sparseCollectSpec; xfree)
  hScale := SpecTable.has_at hDeps.right 6 rfl (by unfold scaleDeltaProbeSpec; xfree)
  hProbe := SpecTable.has_at hDeps.right 7 rfl (by unfold probeSpec; xfree)
  hBack := SpecTable.has_at hDeps.right 8 rfl (by unfold backtrackSpec; xfree)
  hElim := SpecTable.has_at hDeps.right 9 rfl (by unfold eliminateSpec; xfree)
  hClassify := SpecTable.has_at hDeps.right 10 rfl (by unfold m6ScalarUpdateSpec; xfree)
  hSetWm := SpecTable.has_at hDeps.right 11 rfl (by unfold m6ScalarUpdateSpec; xfree)
  hSwitch := SpecTable.has_at hDeps.right 12 rfl (by unfold searchM6ScalarSpecWith; xfree)
  hRestarting := SpecTable.has_at hDeps.right 13 rfl (by unfold restartingSpec; xfree)
  hRestart := SpecTable.has_at hDeps.right 14 rfl (by unfold restartSpec; xfree)
  hReorder := SpecTable.has_at hDeps.right 15 rfl (by unfold reorderSpec; xfree)
  hRephase := SpecTable.has_at hDeps.right 16 rfl (by unfold rephaseSpec; xfree)
  hDec := SpecTable.has_at hDeps.right 17 rfl (by unfold decideSpec; xfree)
  hInit := SpecTable.has_at hDeps.right 18 rfl (by unfold initWorkspaceSpec; xfree)
  hParseBody := SpecTable.has_at hDeps.right 19 rfl (by unfold parseDimacsBodySpec; xfree)

/-- Top-level segmented soundness certificate for `Src.Search` (`5` functions, `24` deps). -/
public theorem cert : SegCert deps Src.Search.fns Spec.Search.specs := by
  intro Γ hDeps hOwn
  let c := searchCallees hDeps
  have hPrep := SpecTable.has_at hOwn 0 rfl (fun _ _ _ _ _ h => h)
  have hSimp := SpecTable.has_at hOwn 1 rfl (fun _ _ _ _ _ h => h)
  have hSearch := SpecTable.has_at hOwn 2 rfl (fun _ _ _ _ _ h => h)
  have hSeeded := SpecTable.has_at hOwn 3 rfl (fun _ _ _ _ _ h => h)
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
  have hPrep := SpecTable.has_at hOwn 0 rfl (fun _ _ _ _ _ h => h)
  have hSimp := SpecTable.has_at hOwn 1 rfl (fun _ _ _ _ _ h => h)
  have hSearch := SpecTable.has_at hOwn 2 rfl (fun _ _ _ _ _ h => h)
  have hSeededDual := SpecTable.has_at hOwn 3 rfl (fun _ _ _ _ _ h => h)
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

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Search.fns, Spec.Search.specs, deps, specs_sigs, specs_noExit, cert⟩

@[expose] public def dualSubsysCert : SubsystemCert :=
  ⟨Src.Search.fns, Spec.Search.dualSpecs, deps, dualSpecs_sigs, dualSpecs_noExit, dualCert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Search
