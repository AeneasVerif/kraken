/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Reduce
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Reduce
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.kissat_reducible_less
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.kissat_reducible_sift
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.kissat_sort_reducibles
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.kissat_reduce
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.kissat_reduce_purge

/-!
# Canonical Upward-Only Certificate Hub for `Reduce` (`Proofs.Reduce`)

Assembles `SegCert deps Src.Reduce.fns Spec.Reduce.specs` from the `5` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Reduce.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-- Small-footprint upstream specification table covering all `19` external callees of
`Src.Reduce`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Compact.specs ++
    [ ⟨"kissat_mark_reason_clauses", [i64, .bool], [], Spec.Collect.markReasonsSpec, true⟩
    , ⟨"kissat_set_watermark", [i64, i64, i64], [], Spec.Tiers.wmSetSpec, true⟩
    , ⟨"kissat_dec_clause_count", [i64, i32], [], decClauseCountSpec, true⟩
    , ⟨"kissat_isqrt", [i64], [i64], pure1Spec, true⟩
    , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩
    , ⟨"kissat_compute_and_set_tier_limits", [i64], [], tierLimitsSpec, true⟩
    , ⟨"f64u_log10_u64", [i64], [i64], pure1Spec, true⟩
    , ⟨"f64u_sub", [i64, i64], [i64], pure2Spec, true⟩
    , ⟨"f64u_div", [i64, i64], [i64], pure2Spec, true⟩
    , ⟨"f64u_to_u64", [i64], [i64], pure1Spec, true⟩
    , ⟨"f64u_mul", [i64, i64], [i64], pure2Spec, true⟩
    , ⟨"f64u_from_u64", [i64], [i64], pure1Spec, true⟩
    , ⟨"kissat_sparse_collect_reduce", [i64, .bool], [i64], sparseCollectReduceSpec, true⟩
    , ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩
    , ⟨"kissat_classify", [i64], [], classifySpec, true⟩ ]

public theorem specs_sigs :
    Spec.Reduce.specs.map SpecEntry.sig = Src.Reduce.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Reduce.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Reduce.specs.all SpecEntry.noExit = true := rfl

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.Reduce` (`5` functions, `17` deps). -/
public theorem cert : SegCert deps Src.Reduce.fns Spec.Reduce.specs := by
  intro Γ hDeps hOwn
  have hArena : Γ.Sat Spec.Arena.specs := hDeps.left.left
  have hCompact : Γ.Sat Spec.Compact.specs := hDeps.left.right
  have hExt := hDeps.right
  have hNext := SpecTable.has_at hArena 0 rfl (fun _ _ _ _ _ h => h)
  have hCmpNeed : Γ.Has "kissat_compacting" Spec.Compact.compactNeededSpec :=
    SpecTable.has_at hCompact 0 rfl (by xfree)
  have hCmp := SpecTable.has_at hCompact 10 rfl (fun _ _ _ _ _ h => h)
  have hMark : Γ.Has "kissat_mark_reason_clauses" Spec.Collect.markReasonsSpec :=
    SpecTable.has_at hExt 0 rfl (by xfree)
  have hSetWm : Γ.Has "kissat_set_watermark" Spec.Tiers.wmSetSpec :=
    SpecTable.has_at hExt 1 rfl (by unfold Spec.Tiers.wmSetSpec; xfree)
  have hIsqrt : Γ.Has "kissat_isqrt" pure1Spec :=
    SpecTable.has_at hExt 3 rfl pure1Spec_xfree
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    SpecTable.has_at hExt 4 rfl (by unfold backtrackSpec; xfree)
  have hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec :=
    SpecTable.has_at hExt 5 rfl (by unfold searchPropagateSpec; xfree)
  have hTier : Γ.Has "kissat_compute_and_set_tier_limits" tierLimitsSpec :=
    SpecTable.has_at hExt 6 rfl (by unfold tierLimitsSpec; xfree)
  have hLog10 : Γ.Has "f64u_log10_u64" pure1Spec :=
    SpecTable.has_at hExt 7 rfl pure1Spec_xfree
  have hSub : Γ.Has "f64u_sub" pure2Spec :=
    SpecTable.has_at hExt 8 rfl pure2Spec_xfree
  have hDiv : Γ.Has "f64u_div" pure2Spec :=
    SpecTable.has_at hExt 9 rfl pure2Spec_xfree
  have hToU : Γ.Has "f64u_to_u64" pure1Spec :=
    SpecTable.has_at hExt 10 rfl pure1Spec_xfree
  have hMul : Γ.Has "f64u_mul" pure2Spec :=
    SpecTable.has_at hExt 11 rfl pure2Spec_xfree
  have hFromU : Γ.Has "f64u_from_u64" pure1Spec :=
    SpecTable.has_at hExt 12 rfl pure1Spec_xfree
  have hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec :=
    SpecTable.has_at hExt 2 rfl (by unfold decClauseCountSpec; xfree)
  have hSweepReduce : Γ.Has "kissat_sparse_collect_reduce" sparseCollectReduceSpec :=
    SpecTable.has_at hExt 13 rfl (by unfold sparseCollectReduceSpec; xfree)
  have hSweep : Γ.Has "kissat_sparse_collect" sparseCollectSpec :=
    SpecTable.has_at hExt 14 rfl (by unfold sparseCollectSpec; xfree)
  have hCls : Γ.Has "kissat_classify" classifySpec :=
    SpecTable.has_at hExt 15 rfl (by unfold classifySpec; xfree)
  have hLess : Γ.Has "kissat_reducible_less" reducibleLessSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hSift : Γ.Has "kissat_reducible_sift" reducibleSiftSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hSort : Γ.Has "kissat_sort_reducibles" sortReduciblesSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  simp only [Src.Reduce.fns, Spec.Reduce.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_reducible_less_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_reducible_sift_wp Γ hLess⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sort_reducibles_wp Γ hSift⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_reduce_wp Γ hIsqrt hBt hProp hCmpNeed hTier hMark
      hNext hSort hLog10 hDiv hSub hFromU hMul hToU hSweepReduce hCmp hSetWm hCls⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_reduce_purge_wp Γ hBt hProp hMark hSweep hNext hDec⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Reduce.fns, Spec.Reduce.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
