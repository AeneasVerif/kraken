/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_assign_unit
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Certificate Hub for `Clause` (`Proofs.Clause`)

Assembles `SegCert deps Src.Clause.fns Spec.Clause.specs` from the `4` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Clause.*` (`set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Clause
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Limits

/-- Small-footprint upstream specification table covering all external callees of `Src.Clause`. -/
@[expose] public def deps : List SpecEntry :=
  Arena.specs ++
  [ ⟨"kissat_has_binary", [i64, i32, i32], [.bool], hasBinSpec, true⟩
  , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
  , ⟨"kissat_pop_watch", [i64, i32, i32], [], popWatchSpec, true⟩
  , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩
  , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩
  , ⟨"kissat_mark_added_literal", [i64, i32], [], markAddedLiteralSpec, true⟩ ]

public theorem specs_sigs :
    Clause.specs.map SpecEntry.sig = fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Clause.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Clause.specs.all SpecEntry.noExit = true := rfl

/-- Canonical upward-only segment certificate for `Kissat.Src.Clause`. -/
public theorem cert : SegCert deps fns Clause.specs := by
  intro Γ hDeps hRows
  have hAlloc : Γ.Has "kissat_allocate_clause" allocClauseSpec :=
    hDeps.has (e := ⟨"kissat_allocate_clause", [i64, i32, i32, .bool], [i64],
      allocClauseSpec, true⟩) (by simp [deps, Arena.specs]) (by xfree)
  have hHasBin : Γ.Has "kissat_has_binary" hasBinSpec :=
    hDeps.has (e := ⟨"kissat_has_binary", [i64, i32, i32], [.bool], hasBinSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    hDeps.has (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool],
      pushWatchSpec, true⟩) (by simp [deps]) (by xfree)
  have hPop : Γ.Has "kissat_pop_watch" popWatchSpec :=
    hDeps.has (e := ⟨"kissat_pop_watch", [i64, i32, i32], [], popWatchSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    hDeps.has (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hAss : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    hDeps.has (e := ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [],
      assignAtLevelSpec, true⟩) (by simp [deps]) (by xfree)
  have hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec :=
    hDeps.has (e := ⟨"kissat_mark_added_literal", [i64, i32], [],
      markAddedLiteralSpec, true⟩) (by simp [deps]) (by xfree)
  have hImpl : Γ.Has "kissat_new_binary_clause_impl" addBinSpec :=
    hRows.has (e := ⟨"kissat_new_binary_clause_impl", [i64, i32, i32], [i64],
      addBinSpec, true⟩) (by simp [Clause.specs]) (by xfree)
  unfold fns Clause.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_new_clause_wp Γ hAlloc hPush hPop hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_impl_wp Γ hHasBin hPush hAss hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_raw_wp Γ hPush hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_wp Γ hImpl)
  · exact SpecEntry.Impl.of (kissat_assign_unit_wp Γ hBt hAss)

end LeanQbe.T.Examples.Kissat.Proofs.Clause
