/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7a
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7b
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa1
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa2
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFb
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFc

/-!
# Canonical Segment Certificate for `Kissat.Src.Definition` (`Proof.Definition.Cert`)

Proves `cert : SegCert Spec.deps Src.Definition.fns Spec.specs` (`26` C0 functions, `0` externs)
against `Src.Definition.fns` via the `6` shard compatibility shims (`Shim{M7a,M7b,Fa1,Fa2,Fb,Fc}`)
and `SpecEntry.Impl.of`. Zero legacy `Full*` imports; `<= 100` cols.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec

/-- Canonical segment certificate for `LeanQbe.T.Examples.Kissat.Src.Definition`
    (`26` fns, `0` externs). -/
theorem cert : SegCert Spec.deps Src.Definition.fns Spec.specs := by
  intro Γ hdeps hrows
  have hBt : Γ.Sat Proof.Backtrack.Spec.specs := hdeps.left.left
  have hGates : Γ.Sat Proof.Gates.specs := hdeps.left.right
  have hKit : Γ.Sat Proof.Kitten.Spec.specs := hdeps.right
  have gate := fun (k : Nat) (hk : k < Proof.Gates.specs.length)
      (hx : Proof.Gates.specs[k].spec.XFree) =>
    Env.Sat.has hGates (List.getElem_mem hk) hx
  have hEqM7 := gate 0 (by decide) Proof.Gates.fullBveFindEquivM7Spec_xfree
  have hAndM7 := gate 1 (by decide) Proof.Gates.fullBveFindAndM7Spec_xfree
  have hIteM7 := gate 5 (by decide) Proof.Gates.fullBveFindIteM7Spec_xfree
  have hXorM7 := gate 7 (by decide) Proof.Gates.fullBveFindXorM7Spec_xfree
  have hEqM8 := gate 8 (by decide) Proof.Gates.m8BveFindEquivSpec_xfree
  have hAndM8 := gate 9 (by decide) Proof.Gates.m8BveFindAndSpec_xfree
  have hIteM8 := gate 12 (by decide) Proof.Gates.m8BveFindIteSpec_xfree
  exact
    ⟨ SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_watch_fallback_impl Γ)
    , SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_assign_fallback_impl Γ)
    , SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_mtf_fallback_impl Γ)
    , SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_backtrack_fallback_impl Γ)
    , SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_propagate_fallback_impl Γ hrows)
    , SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_analyze_clause_fallback_impl Γ)
    , SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_analyze_fallback_impl Γ hrows)
    , SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_solve_fallback_impl Γ hrows)
    , SpecEntry.Impl.of (ShimM7a.kissat_def_kitten_core_fallback_impl Γ)
    , SpecEntry.Impl.of
        (ShimFb.kissat_def_certify_unit_impl Γ
          (Proof.Kitten.Spec.has_kitten_max_vars hKit)
          (Proof.Kitten.Spec.has_kitten_init hKit)
          (Proof.Kitten.Spec.has_kitten_add_clause hKit)
          (Proof.Kitten.Spec.has_kitten_solve hKit)
          (Proof.Backtrack.Spec.has_kissat_assign_at_level hBt))
    , SpecEntry.Impl.of
        (ShimM7b.kissat_find_definition_fallback_impl Γ
          (has_kissat_def_kitten_watch_fallback hrows)
          (has_kissat_def_kitten_solve_fallback hrows)
          (has_kissat_def_kitten_core_fallback hrows)
          (has_kissat_def_certify_unit hrows))
    , SpecEntry.Impl.of
        (ShimM7b.kissat_find_gates_fallback_impl Γ hEqM7 hAndM7 hIteM7 hXorM7
          (has_kissat_find_definition_fallback hrows))
    , SpecEntry.Impl.of (ShimFa1.kissat_def_kitten_max_vars_impl Γ)
    , SpecEntry.Impl.of (ShimFa1.kissat_def_kitten_add_ticks_impl Γ)
    , SpecEntry.Impl.of (ShimFa1.kissat_def_kitten_watch_impl Γ)
    , SpecEntry.Impl.of (ShimFa1.kissat_def_kitten_assign_impl Γ)
    , SpecEntry.Impl.of (ShimFa1.kissat_def_kitten_mtf_impl Γ)
    , SpecEntry.Impl.of (ShimFa1.kissat_def_kitten_backtrack_impl Γ)
    , SpecEntry.Impl.of
        (ShimFa1.kissat_def_kitten_propagate_impl Γ (has_kissat_def_kitten_add_ticks hrows)
          (has_kissat_def_kitten_assign hrows))
    , SpecEntry.Impl.of (ShimFa1.kissat_def_kitten_analyze_clause_impl Γ)
    , SpecEntry.Impl.of
        (ShimFa1.kissat_def_kitten_analyze_impl Γ
          (has_kissat_def_kitten_analyze_clause hrows) (has_kissat_def_kitten_backtrack hrows)
          (has_kissat_def_kitten_mtf hrows) (has_kissat_def_kitten_watch hrows)
          (has_kissat_def_kitten_assign hrows))
    , SpecEntry.Impl.of
        (ShimFa2.kissat_def_kitten_solve_impl Γ
          (has_kissat_def_kitten_backtrack hrows) (has_kissat_def_kitten_assign hrows)
          (has_kissat_def_kitten_propagate hrows) (has_kissat_def_kitten_analyze hrows))
    , SpecEntry.Impl.of (ShimFa2.kissat_def_kitten_core_impl Γ)
    , SpecEntry.Impl.of
        (ShimFc.kissat_def_kitten_extract_and_solve_impl Γ
          (has_kissat_def_kitten_max_vars hrows) (has_kissat_def_kitten_watch hrows)
          (has_kissat_def_kitten_solve hrows) (has_kissat_def_kitten_core hrows))
    , SpecEntry.Impl.of
        (ShimFc.kissat_find_definition_impl Γ
          (has_kissat_def_kitten_max_vars hrows)
          (has_kissat_def_kitten_extract_and_solve hrows)
          (has_kissat_def_certify_unit hrows))
    , SpecEntry.Impl.of
        (ShimFc.kissat_find_gates_impl Γ hEqM8 hAndM8 hIteM8
          (has_kissat_find_definition hrows))
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Definition
