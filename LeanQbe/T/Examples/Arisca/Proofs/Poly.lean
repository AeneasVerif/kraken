/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Poly
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_mcmp
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_mhas_from
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_sigbit
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_msig
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_mvanish
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_munion
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_compact
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_sort_combine
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_gallop
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_merge_products
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_apply
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_add_q
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_build_sp0
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_load_rule
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_store_rule
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_build_R

/-!
# Segment Certificate Hub for `Arisca.Src.Poly` (`Arisca.Proofs.Poly`)

Upward-only hub establishing `specs_sigs` and
`SegCert Spec.Header.specs Src.Poly.fns Spec.Poly.specs` from the `16` per-function leaf WP
proofs under `Proofs/Poly/*.lean` (`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca

/-- Imported specification dependencies required by `Src.Poly.fns`. -/
@[expose] public def deps : List SpecEntry := Spec.Header.specs

/-- Signature list of `Spec.Poly.specs` matches `Src.Poly.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Poly.specs.map SpecEntry.sig = Src.Poly.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Arisca.Src.Poly` (`16` functions,
`deps = Spec.Header.specs`). -/
public theorem cert :
    SegCert Spec.Header.specs Src.Poly.fns Spec.Poly.specs := by
  intro Γ hHdr hSat
  have hCmul := Spec.Header.has_ar_cmul hHdr
  have hCadd := Spec.Header.has_ar_cadd hHdr
  have hCneg := Spec.Header.has_ar_cneg hHdr
  have hCpow2 := Spec.Header.has_ar_cpow2 hHdr
  have hMcmpComb := Spec.Poly.has_ar_mcmp hSat
  have hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => Spec.Poly.arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X :=
    fun ⟨_, _, ⟨⟩⟩ _ _ _ h => hMcmpComb _ _ _ _ (Or.inl h)
  have hMhas := Spec.Poly.has_ar_mhas_from hSat
  have hSigbit := Spec.Poly.has_ar_sigbit hSat
  have hMsig := Spec.Poly.has_ar_msig hSat
  have hMvan := Spec.Poly.has_ar_mvanish hSat
  have hMun := Spec.Poly.has_ar_munion hSat
  have hComp := Spec.Poly.has_ar_compact hSat
  have hSort := Spec.Poly.has_ar_sort_combine hSat
  have hGallop := Spec.Poly.has_ar_gallop hSat
  have hMerge := Spec.Poly.has_ar_merge_products hSat
  have hAddQ := Spec.Poly.has_ar_add_q hSat
  simp only [TableImpl, Src.Poly.fns, Src.Poly.arisca_poly_fns, Spec.Poly.specs]
  exact
    ⟨ SpecEntry.Impl.of (ar_mcmp_wp Γ)
    , SpecEntry.Impl.of (ar_mhas_from_wp Γ)
    , SpecEntry.Impl.of (ar_sigbit_wp Γ)
    , SpecEntry.Impl.of (ar_msig_wp Γ hSigbit)
    , SpecEntry.Impl.of (ar_mvanish_wp Γ hMhas)
    , SpecEntry.Impl.of (ar_munion_wp Γ hSigbit)
    , SpecEntry.Impl.of (ar_compact_wp Γ)
    , SpecEntry.Impl.of (ar_sort_combine_wp Γ hMcmp hCadd)
    , SpecEntry.Impl.of (ar_gallop_wp Γ hMcmp)
    , SpecEntry.Impl.of (ar_merge_products_wp Γ hSort hGallop hMcmp hCadd)
    , SpecEntry.Impl.of (ar_apply_wp Γ hMhas hSigbit hComp hMvan hMun hCmul hMerge)
    , SpecEntry.Impl.of (ar_add_q_wp Γ hMvan hMsig)
    , SpecEntry.Impl.of (ar_build_sp0_wp Γ hAddQ hMerge hCneg hCpow2)
    , SpecEntry.Impl.of (ar_load_rule_wp Γ hMsig)
    , SpecEntry.Impl.of (ar_store_rule_wp Γ)
    , SpecEntry.Impl.of (ar_build_R_wp Γ hMcmp hCneg hCadd)
    , trivial
    ⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
