/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Parse
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Examples.Arisca.Spec.Parse
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_pnum
import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_pch
import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_pvarint
import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_parse_aig
import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_parse_art_header_and_tables

/-!
# Segment Certificate Hub for `Arisca.Src.Parse` (`Arisca.Proofs.Parse`)

Upward-only hub establishing `specs_sigs` and
`SegCert Spec.Header.specs Src.Parse.fns Spec.Parse.specs` from the `5` per-function leaf WP
proofs under `Proofs/Parse/*.lean` (`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca

/-- Signature list of `Spec.Parse.specs` matches `Src.Parse.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Parse.specs.map SpecEntry.sig = Src.Parse.fns.map Fn.sig := rfl

private theorem has_at {Γ : T.Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {e : SpecEntry} (he : ts[i]? = some e) (hx : e.spec.XFree := by xfree) :
    Γ.Has e.name e.spec :=
  T.Env.Sat.has h (List.mem_of_getElem? he) hx

/-- Canonical segment certificate for `Arisca.Src.Parse` (`5` functions,
`deps = Spec.Header.specs`). -/
public theorem cert :
    SegCert Spec.Header.specs Src.Parse.fns Spec.Parse.specs := by
  intro Γ hHdr hSat
  have hNW := has_at hHdr 1 rfl
  have hAlloc := has_at hHdr 2 rfl
  have hPnum := has_at hSat 0 rfl
  have hPch := has_at hSat 1 rfl
  have hPvar := has_at hSat 2 rfl
  simp only [TableImpl, Src.Parse.fns, Src.Parse.arisca_parse_fns, Spec.Parse.specs]
  exact
    ⟨ SpecEntry.Impl.of (ar_pnum_wp Γ)
    , SpecEntry.Impl.of (ar_pch_wp Γ)
    , SpecEntry.Impl.of (ar_pvarint_wp Γ)
    , SpecEntry.Impl.of (ar_parse_aig_wp Γ hPnum hPch hPvar hAlloc)
    , SpecEntry.Impl.of (ar_parse_art_header_and_tables_wp Γ hNW hAlloc)
    , trivial
    ⟩

end LeanQbe.T.Examples.Arisca.Proofs.Parse
