/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Transitive
public import LeanQbe.T.Examples.Kissat.Spec.Transitive
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_reduce_literal
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_less
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_sort_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_reduction

/-!
# Canonical Upward-Only Certificate Hub for `Transitive` (`Proofs.Transitive`)

Assembles `SegCert deps Src.Transitive.fns Spec.Transitive.specs` from the `4` per-function
FrameCalc WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Transitive.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Transitive
open LeanQbe.T.Examples.Kissat.Spec.Transitive

/-- Small-footprint upstream specification table covering all `8` external callees of
`Src.Transitive`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_add_ticks", [i64, i64], [], Spec.Tiers.addTicksSpec, true⟩
  , ⟨"kissat_remove_binary_watch", [i64, i32, i32], [],
      removeBinWatchCtxSpec EmpCtx, true⟩
  , ⟨"kissat_assign_unit", [i64, i32], [.bool], assignUnitCtxSpec EmpCtx, true⟩
  , ⟨"kissat_backtrack", [i64, i64], [], backtrackCtxSpec EmpCtx, true⟩
  , ⟨"kissat_prioritize_binaries", [i64], [.bool], prioritizeBinariesCapCtxSpec EmpCtx, true⟩
  , ⟨"kissat_search_propagate", [i64], [i64], searchPropagateCtxSpec EmpCtx, true⟩
  , ⟨"kissat_defrag_vectors", [i64], [], defragVectorsCtxSpec EmpCtx, true⟩
  , ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Transitive.specs.map SpecEntry.sig = Src.Transitive.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Transitive.specs.map SpecEntry.name).Nodup :=
  Spec.Transitive.specs_nodup

public theorem specs_noExit :
    Spec.Transitive.specs.all SpecEntry.noExit = true :=
  Spec.Transitive.specs_noExit

public theorem specs_xfree : ∀ e ∈ Spec.Transitive.specs, Spec.XFree e.spec :=
  Spec.Transitive.specs_xfree

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

public theorem deps_xfree : ∀ e ∈ deps, Spec.XFree e.spec := by
  intro e he
  simp only [deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Spec.Tiers.addTicksSpec_xfree
  · unfold removeBinWatchCtxSpec; xfree
  · unfold assignUnitCtxSpec; xfree
  · unfold backtrackCtxSpec; xfree
  · unfold prioritizeBinariesCapCtxSpec; xfree
  · unfold searchPropagateCtxSpec; xfree
  · unfold defragVectorsCtxSpec; xfree
  · exact Spec.PropSearch.flushTrailSpec_xfree

/-- Top-level segmented soundness certificate for `Src.Transitive` (`4` functions, `8` deps). -/
public theorem cert : SegCert deps Src.Transitive.fns Spec.Transitive.specs := by
  intro Γ hDeps hOwn
  have hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec :=
    hDeps.has (e := ⟨"kissat_add_ticks", [i64, i64], [], Spec.Tiers.addTicksSpec, true⟩)
      (by simp [deps]) Spec.Tiers.addTicksSpec_xfree
  have hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec EmpCtx) :=
    hDeps.has (e := ⟨"kissat_remove_binary_watch", [i64, i32, i32], [],
        removeBinWatchCtxSpec EmpCtx, true⟩)
      (by simp [deps]) (by unfold removeBinWatchCtxSpec; xfree)
  have hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec EmpCtx) :=
    hDeps.has (e := ⟨"kissat_assign_unit", [i64, i32], [.bool],
        assignUnitCtxSpec EmpCtx, true⟩)
      (by simp [deps]) (by unfold assignUnitCtxSpec; xfree)
  have hBt : Γ.Has "kissat_backtrack" (backtrackCtxSpec EmpCtx) :=
    hDeps.has (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackCtxSpec EmpCtx, true⟩)
      (by simp [deps]) (by unfold backtrackCtxSpec; xfree)
  have hPri : Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCapCtxSpec EmpCtx) :=
    hDeps.has (e := ⟨"kissat_prioritize_binaries", [i64], [.bool],
        prioritizeBinariesCapCtxSpec EmpCtx, true⟩)
      (by simp [deps]) (by unfold prioritizeBinariesCapCtxSpec; xfree)
  have hProp : Γ.Has "kissat_search_propagate" (searchPropagateCtxSpec EmpCtx) :=
    hDeps.has (e := ⟨"kissat_search_propagate", [i64], [i64],
        searchPropagateCtxSpec EmpCtx, true⟩)
      (by simp [deps]) (by unfold searchPropagateCtxSpec; xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec EmpCtx) :=
    hDeps.has (e := ⟨"kissat_defrag_vectors", [i64], [], defragVectorsCtxSpec EmpCtx, true⟩)
      (by simp [deps]) (by unfold defragVectorsCtxSpec; xfree)
  have hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    hDeps.has (e := ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩)
      (by simp [deps]) Spec.PropSearch.flushTrailSpec_xfree
  have hLess := has_kissat_transitive_less hOwn
  have hSort := has_kissat_transitive_sort_candidates hOwn
  have hLit := has_kissat_transitive_reduce_literal hOwn
  simp only [Src.Transitive.fns, Spec.Transitive.specs]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_transitive_reduce_literal_wp Γ hTicks hDel hAu⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_transitive_less_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_transitive_sort_candidates_wp Γ hLess⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_transitive_reduction_wp Γ hBt hPri hSort hLit hProp hDefrag hFlush⟩

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
