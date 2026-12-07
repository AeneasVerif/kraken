/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics

/-!
# WP Soundness Proof for `r2b_utf8_len` (`Runtime.Proofs.Strings.r2b_utf8_len`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

local macro "r2b_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; lc_hsteps))

/-- `Γ`-parametric WP soundness proof for `r2b_utf8_len` against `r2bUtf8LenSpec`. -/
public theorem r2b_utf8_len_wp (Γ : Env) :
    ∀ xs m Q X, r2bUtf8LenSpec xs m Q X → Func.wp Γ r2b_utf8_len_body xs m Q X := by
  intro ⟨cp, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_utf8_len_body, r2bUtf8LenSpec, utf8LenNat] at hPre ⊢
  r2b_steps
  all_goals first
    | (have h1 : cp.toNat ≤ 127 := by simpa using (by assumption : cp.toNat ≤ (127#64).toNat)
       rw [ite_eq_left h1] at hPre; exact hPre)
    | (have h1 : ¬ cp.toNat ≤ 127 := by simpa using (by assumption : ¬ cp.toNat ≤ (127#64).toNat)
       have h2 : cp.toNat ≤ 2047 := by simpa using (by assumption : cp.toNat ≤ (2047#64).toNat)
       rw [ite_eq_right h1, ite_eq_left h2] at hPre; exact hPre)
    | (have h1 : ¬ cp.toNat ≤ 127 := by simpa using (by assumption : ¬ cp.toNat ≤ (127#64).toNat)
       have h2 : ¬ cp.toNat ≤ 2047 := by
         simpa using (by assumption : ¬ cp.toNat ≤ (2047#64).toNat)
       have h3 : cp.toNat ≤ 65535 := by simpa using (by assumption : cp.toNat ≤ (65535#64).toNat)
       rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hPre; exact hPre)
    | (have h1 : ¬ cp.toNat ≤ 127 := by simpa using (by assumption : ¬ cp.toNat ≤ (127#64).toNat)
       have h2 : ¬ cp.toNat ≤ 2047 := by
         simpa using (by assumption : ¬ cp.toNat ≤ (2047#64).toNat)
       have h3 : ¬ cp.toNat ≤ 65535 := by
         simpa using (by assumption : ¬ cp.toNat ≤ (65535#64).toNat)
       rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hPre; exact hPre)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
