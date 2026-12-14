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
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_clause
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause_impl
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause_raw
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_assign_unit

/-!
# Canonical Upward-Only Certificate Hub for `Clause` (`Proofs.Clause`)

Assembles `SegCert deps Src.Clause.fns Spec.Clause.specs` from the `5` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Clause.*` (`set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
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
  have hAlloc : Γ.Has "kissat_allocate_clause" Arena.allocClauseSpec :=
    SpecTable.has_at hDeps.left 1 rfl (by xfree)
  have hExt := hDeps.right
  have hHasBin : Γ.Has "kissat_has_binary" hasBinSpec :=
    SpecTable.has_at hExt 0 rfl (by xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hExt 1 rfl (by xfree)
  have hPop : Γ.Has "kissat_pop_watch" popWatchSpec :=
    SpecTable.has_at hExt 2 rfl (by xfree)
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    SpecTable.has_at hExt 3 rfl (by xfree)
  have hAss : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    SpecTable.has_at hExt 4 rfl (by xfree)
  have hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec :=
    SpecTable.has_at hExt 5 rfl (by xfree)
  have hImpl : Γ.Has "kissat_new_binary_clause_impl" addBinSpec :=
    SpecTable.has_at hRows 1 rfl (by xfree)
  unfold fns Clause.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_new_clause_wp Γ hAlloc hPush hPop hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_impl_wp Γ hHasBin hPush hAss hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_raw_wp Γ hPush hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_wp Γ hImpl)
  · exact SpecEntry.Impl.of (kissat_assign_unit_wp Γ hBt hAss)

@[expose] public def subsysCert : SubsystemCert :=
  ⟨fns, Clause.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Clause
