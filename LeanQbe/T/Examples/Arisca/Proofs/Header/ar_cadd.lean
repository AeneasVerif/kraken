/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Header.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr

/-!
# WP Soundness Proof for `ar_cadd` (`Arisca.Proofs.Header.ar_cadd`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

/-- WP soundness proof for `ar_cadd` against `arCaddSpec`. -/
public theorem ar_cadd_wp (Γ : Env) :
    ∀ xs m Q X, arCaddSpec xs m Q X → Func.wp Γ ar_cadd_body xs m Q X := by
  rintro ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  ar_hsteps
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks, coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    bv_omega
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks, coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    bv_omega

end LeanQbe.T.Examples.Arisca.Proofs.Header
