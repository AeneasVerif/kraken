/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `r2b_utf8_len` (`Runtime.Proofs.Strings.r2b_utf8_len`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `Γ`-parametric WP soundness proof for `r2b_utf8_len` against `r2bUtf8LenSpec`. -/
public theorem r2b_utf8_len_wp (Γ : Env) :
    ∀ xs m Q X, r2bUtf8LenSpec xs m Q X → Func.wp Γ r2b_utf8_len_body xs m Q X := by
  intro ⟨cp, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_utf8_len_body, r2bUtf8LenSpec, utf8LenNat] at hPre ⊢
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps
    all_goals tactic =>
      first
      | (have h1 : cp.toNat ≤ 127 := by bv_omega
         rw [ite_eq_left h1] at hPre; exact hPre)
      | (have h1 : ¬ cp.toNat ≤ 127 := by bv_omega
         have h2 : cp.toNat ≤ 2047 := by bv_omega
         rw [ite_eq_right h1, ite_eq_left h2] at hPre; exact hPre)
      | (have h1 : ¬ cp.toNat ≤ 127 := by bv_omega
         have h2 : ¬ cp.toNat ≤ 2047 := by bv_omega
         have h3 : cp.toNat ≤ 65535 := by bv_omega
         rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hPre; exact hPre)
      | (have h1 : ¬ cp.toNat ≤ 127 := by bv_omega
         have h2 : ¬ cp.toNat ≤ 2047 := by bv_omega
         have h3 : ¬ cp.toNat ≤ 65535 := by bv_omega
         rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hPre; exact hPre)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
