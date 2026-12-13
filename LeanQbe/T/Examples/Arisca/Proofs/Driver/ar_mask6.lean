/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_mask6
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_mask6` (`Arisca.Proofs.Driver.ar_mask6`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

/-- WP soundness proof for `ar_mask6` against `arMask6Spec`. -/
public theorem ar_mask6_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arMask6Spec xs m Q X → Func.wp Γ ar_mask6_body xs m Q X := by
  rintro ⟨j, ⟨⟩⟩ m Q X ⟨hj, hQ⟩
  unfold Func.wp ar_mask6_body
  sym =>
    fsteps
    all_goals tactic =>
      first
      | (subst hc; exact hQ)
      | (have hj5 : j = 5#32 := BitVec.eq_of_toNat_eq (by wnf_omega)
         subst hj5; exact hQ)

end LeanQbe.T.Examples.Arisca.Proofs.Driver
