/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Poly
public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Examples.Arisca.Proof.Arena
public import LeanQbe.T.Examples.Arisca.Proof.Arith
public import LeanQbe.T.Examples.Arisca.Proof.Sem
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_mhas_from
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_sigbit
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_msig
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_mvanish

/-! ## Arisca Poly0Base Compatibility Shell -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proof

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Src.Poly

public section
export LeanQbe.T.Examples.Arisca.Spec.Poly
  (monoTotalWords arMhasFromSpec arSigbitSpec arMsigSpec
   arMvanishSpec arMunionSpec arCompactSpec)

export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (bv32_eq_of_ult_false arr32_elem_addr arr32_idx_addr loadVal_arr32_at wp_load_arr32
   wp_load_arr32_idx wp_load_arr32_abs wp_store_arr32_idx wp_store_arr32_abs wp_load_arr32_0
   getD_eq_getElem getD_set_eq monoTotalWords_zero monoTotalWords_succ symListAt_set_zero
   polyEval_congr_symListAt or_and_sigBit_ne_zero and_sigBit_or_left mhas_not_found_of_lo1
   ar_mhas_from_wp ar_sigbit_wp ar_msig_wp ar_mvanish_wp)

@[expose] def arMcmpSpec : Spec [i64, i64] [i32] :=
  fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ =>
    LeanQbe.T.Examples.Arisca.Spec.Poly.arMcmpSharedPre aPtr bPtr m Q

theorem ar_mcmp_wp (Γ : T.Env) :
    ∀ xs m Q X, arMcmpSpec xs m Q X → Func.wp Γ ar_mcmp_body xs m Q X :=
  fun ⟨a, b, ⟨⟩⟩ m Q X h => Proofs.Poly.ar_mcmp_wp Γ (a, b, ⟨⟩) m Q X (Or.inl h)
end

end LeanQbe.T.Examples.Arisca.Proof
