/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_len
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# WP Soundness Proof for `lcnf_ffi_ba_len` (`Runtime.Proofs.Ffi.lcnf_ffi_ba_len`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_len`. -/
public theorem lcnf_ffi_ba_len_wp (Γ : Env) :
    ∀ xs m Q X, ffiBaLenSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_len_body xs m Q X := by
  intro ⟨ba, ⟨⟩⟩ m Q X ⟨baObj, R, haddr, hcanon, hm, hQ⟩
  subst haddr
  dsimp only [Func.wp, lcnf_ffi_ba_len_body]
  try change LeanQbe.T.wp _ _ _ _ _
  try c0_hstraight
  refine FC.Head.head_wp_load rfl (ffi_load_ba_len hcanon hm) ?_
  c0_hstraight
  exact hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
