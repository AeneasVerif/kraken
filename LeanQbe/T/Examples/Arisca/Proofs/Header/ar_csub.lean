/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_csub
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Header.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr

/-!
# WP Soundness Proof for `ar_csub` (`Arisca.Proofs.Header.ar_csub`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

/-- WP soundness proof for `ar_csub` against `arCsubSpec`. -/
public theorem ar_csub_wp (Γ : Env) :
    ∀ xs m Q X, arCsubSpec xs m Q X → Func.wp Γ ar_csub_body xs m Q X := by
  rintro ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  ar_hsteps
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks]
    apply bv_eq_sub_of_add_eq
    rw [coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    bv_omega
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks]
    apply bv_eq_sub_of_add_eq
    rw [coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    bv_omega

end LeanQbe.T.Examples.Arisca.Proofs.Header
