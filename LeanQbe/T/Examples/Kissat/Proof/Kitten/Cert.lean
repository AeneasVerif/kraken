/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpLeaf
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpInit
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpAddClause
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpBtFlip
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpAddLive
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpPropagate
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpAnaClause
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpAnalyze
import LeanQbe.T.Examples.Kissat.Proof.Kitten.WpSolve

/-!
# Canonical Segment Certificate for `Kissat.Src.Kitten` (`Kissat.Proof.Kitten.Cert`)

Proves `cert : SegCert Spec.deps Src.Kitten.fns Spec.specs` (`14` C0 functions, `0` externs)
against `Kissat.Src.Kitten.fns` via `Spec.has_full_*` and `SpecEntry.Impl.of`.
Zero legacy `Full*` imports; zero `@[expose]` on theorems/lemmas; `<= 100` cols.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec

/-- Canonical segment certificate for `LeanQbe.T.Examples.Kissat.Src.Kitten`
    (`14` fns, `0` externs). -/
theorem cert : SegCert Spec.deps Src.Kitten.fns Spec.specs := by
  intro Γ _ hrows
  have hMaxV := has_kitten_max_vars hrows
  have hAddTicks := has_kitten_add_ticks hrows
  have hWatch := has_kitten_watch_clause hrows
  have hAssign := has_kitten_assign hrows
  have hMtf := has_kitten_move_to_front hrows
  have hBt := has_kitten_backtrack hrows
  have hProp := has_kitten_propagate hrows
  have hAnaCl := has_kitten_analyze_clause hrows
  have hAna := has_kitten_analyze hrows
  exact
    ⟨ SpecEntry.Impl.of (kitten_max_vars_wp Γ)
    , SpecEntry.Impl.of (kitten_add_ticks_wp Γ)
    , SpecEntry.Impl.of (kitten_init_wp Γ hMaxV)
    , SpecEntry.Impl.of (kitten_watch_clause_wp Γ)
    , SpecEntry.Impl.of (kitten_assign_wp Γ)
    , SpecEntry.Impl.of (kitten_add_clause_wp Γ hMaxV hAssign hAddTicks hWatch)
    , SpecEntry.Impl.of (kitten_move_to_front_wp Γ)
    , SpecEntry.Impl.of (kitten_backtrack_wp Γ)
    , SpecEntry.Impl.of (kitten_propagate_wp Γ)
    , SpecEntry.Impl.of (kitten_analyze_clause_wp Γ)
    , SpecEntry.Impl.of (kitten_analyze_wp Γ hAnaCl hBt hMtf hWatch hAssign)
    , SpecEntry.Impl.of (kitten_solve_wp Γ hMaxV hBt hAssign hProp hAna)
    , SpecEntry.Impl.of (kitten_flip_literal_wp Γ hMaxV hAddTicks)
    , SpecEntry.Impl.of (kitten_add_live_clause_wp Γ hMaxV hBt hAssign hWatch hProp)
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Kitten
end
