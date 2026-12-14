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

private theorem has_at {Γ : T.Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {e : SpecEntry} (he : ts[i]? = some e) (hx : e.spec.XFree := by xfree) :
    Γ.Has e.name e.spec :=
  T.Env.Sat.has h (List.mem_of_getElem? he) hx

/-- Canonical segment certificate for `Arisca.Src.Poly` (`16` functions,
`deps = Spec.Header.specs`). -/
public theorem cert :
    SegCert Spec.Header.specs Src.Poly.fns Spec.Poly.specs := by
  intro Γ hHdr hSat
  have hCmul := has_at hHdr 4 rfl
  have hCadd := has_at hHdr 5 rfl
  have hCneg := has_at hHdr 7 rfl
  have hCpow2 := has_at hHdr 9 rfl
  have hMcmpComb := has_at hSat 0 rfl
  have hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => Spec.Poly.arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X :=
    fun ⟨_, _, ⟨⟩⟩ _ _ _ h => hMcmpComb _ _ _ _ (Or.inl h)
  have hMhas := has_at hSat 1 rfl
  have hSigbit := has_at hSat 2 rfl
  have hMsig := has_at hSat 3 rfl
  have hMvan := has_at hSat 4 rfl
  have hMun := has_at hSat 5 rfl
  have hComp := has_at hSat 6 rfl
  have hSort := has_at hSat 7 rfl
  have hGallop := has_at hSat 8 rfl
  have hMerge := has_at hSat 9 rfl
  have hAddQ := has_at hSat 11 rfl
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
