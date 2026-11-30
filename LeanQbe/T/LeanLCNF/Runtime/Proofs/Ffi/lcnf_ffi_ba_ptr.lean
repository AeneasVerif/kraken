/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_ptr
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `lcnf_ffi_ba_ptr` (`Runtime.Proofs.Ffi.lcnf_ffi_ba_ptr`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_ptr`. -/
public theorem lcnf_ffi_ba_ptr_wp (Γ : Env) :
    ∀ xs m Q X, ffiBaPtrSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_ptr_body xs m Q X := by
  intro ⟨ba, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lcnf_ffi_ba_ptr_body, ffiBaPtrSpec] at hQ ⊢
  try change LeanQbe.T.wp _ _ _ _ _
  c0_hsteps
  exact hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
