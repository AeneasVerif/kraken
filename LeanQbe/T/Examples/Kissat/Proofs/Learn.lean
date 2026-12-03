/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Spec.Learn
public import LeanQbe.T.Examples.Kissat.Spec.Reduce
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Learn.kissat_determine_new_level
import LeanQbe.T.Examples.Kissat.Proofs.Learn.kissat_one_literal_on_conflict_level
import LeanQbe.T.Examples.Kissat.Proofs.Learn.kissat_eagerly_subsume_last_learned
import LeanQbe.T.Examples.Kissat.Proofs.Learn.kissat_learn_clause

/-!
# Canonical Upward-Only Certificate Hub for `Learn` (`Proofs.Learn`)

Assembles `SegCert deps Src.Learn.fns Spec.Learn.specs` from the `4` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Learn.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Learn
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-- Small-footprint upstream specification table covering `Spec.Reduce.specs` and the `6` other
external callees of `Src.Learn`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Reduce.specs ++
    [ ⟨"kissat_backtrack_after_conflict", [i64, i64], [], backtrackAfterConflictSpec, true⟩
    , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩
    , ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩
    , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
    , ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩
    , ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64], newClauseSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Learn.specs.map SpecEntry.sig = Src.Learn.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Learn.specs.map SpecEntry.name).Nodup :=
  Spec.Learn.specs_nodup

public theorem specs_noExit :
    Spec.Learn.specs.all SpecEntry.noExit = true :=
  Spec.Learn.specs_noExit

public theorem specs_xfree : ∀ e ∈ Spec.Learn.specs, Spec.XFree e.spec :=
  Spec.Learn.specs_xfree

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.Learn` (`4` functions, `8` deps). -/
public theorem cert : SegCert deps Src.Learn.fns Spec.Learn.specs := by
  intro Γ hDeps hOwn
  have hReduce : Γ.Sat Spec.Reduce.specs := fun e he => hDeps e (by simp [deps, he])
  have hRed : Γ.Has "kissat_reduce" Spec.Reduce.reduceSpec :=
    Spec.Reduce.has_kissat_reduce hReduce
  have hRedPurge : Γ.Has "kissat_reduce_purge" Spec.Reduce.reducePurgeSpec :=
    Spec.Reduce.has_kissat_reduce_purge hReduce
  have hBt : Γ.Has "kissat_backtrack_after_conflict" backtrackAfterConflictSpec :=
    hDeps.has (e := ⟨"kissat_backtrack_after_conflict", [i64, i64], [],
        backtrackAfterConflictSpec, true⟩)
      (by simp [deps]) backtrackAfterConflictSpec_xfree
  have hAsgn : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    hDeps.has (e := ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [],
        assignAtLevelSpec, true⟩)
      (by simp [deps]) assignAtLevelSpec_xfree
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    hDeps.has (e := ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩)
      (by simp [deps]) defragVectorsSpec_xfree
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    hDeps.has (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool],
        pushWatchSpec, true⟩)
      (by simp [deps]) pushWatchSpec_xfree
  have hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec :=
    hDeps.has (e := ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩)
      (by simp [deps]) unwatchLargeSpec_xfree
  have hAddCl : Γ.Has "kissat_new_clause" newClauseSpec :=
    hDeps.has (e := ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64], newClauseSpec, true⟩)
      (by simp [deps]) newClauseSpec_xfree
  have hDnl := has_kissat_determine_new_level hOwn
  have hEsub := has_kissat_eagerly_subsume_last_learned hOwn
  simp only [Src.Learn.fns, Spec.Learn.specs]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_determine_new_level_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_one_literal_on_conflict_level_wp Γ hDefrag hDnl hBt hAsgn hUnw hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_eagerly_subsume_last_learned_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_learn_clause_wp Γ hBt hAsgn hDnl hDefrag hRed hRedPurge hAddCl hEsub⟩

end LeanQbe.T.Examples.Kissat.Proofs.Learn
