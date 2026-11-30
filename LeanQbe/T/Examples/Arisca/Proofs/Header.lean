/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Header
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_rd32
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_next_word
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_aalloc
import LeanQbe.T.Examples.Arisca.Proofs.Header.u64_mul128
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cmul
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cadd
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_csub
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cneg
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cfrom_small
import LeanQbe.T.Examples.Arisca.Proofs.Header.ar_cpow2

/-!
# Segment Certificate Hub for `Arisca.Src.Header` (`Arisca.Proofs.Header`)

Upward-only hub establishing `specs_sigs` and `SegCert [] Src.Header.fns Spec.Header.specs`
from the `10` per-function leaf WP proofs under `Proofs/Header/*.lean` (`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Src.Header
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- Signature list of `Spec.Header.specs` matches `Src.Header.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Header.specs.map SpecEntry.sig = Src.Header.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Arisca.Src.Header` (`10` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Header.fns Spec.Header.specs := by
  intro Γ _ hSat
  have hRd := Spec.Header.has_ar_rd32 hSat
  have hMul := Spec.Header.has_u64_mul128 hSat
  simp only [TableImpl, Src.Header.fns, Src.Header.arisca_hdr_fns, Spec.Header.specs]
  exact
    ⟨ SpecEntry.Impl.of (ar_rd32_wp Γ)
    , SpecEntry.Impl.of (ar_next_word_wp Γ hRd)
    , SpecEntry.Impl.of (ar_aalloc_wp Γ)
    , SpecEntry.Impl.of (u64_mul128_wp Γ)
    , SpecEntry.Impl.of (ar_cmul_wp Γ hMul)
    , SpecEntry.Impl.of (ar_cadd_wp Γ)
    , SpecEntry.Impl.of (ar_csub_wp Γ)
    , SpecEntry.Impl.of (ar_cneg_wp Γ)
    , SpecEntry.Impl.of (ar_cfrom_small_wp Γ)
    , SpecEntry.Impl.of (ar_cpow2_wp Γ)
    , trivial
    ⟩

end LeanQbe.T.Examples.Arisca.Proofs.Header
