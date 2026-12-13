/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cneg
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Header.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `ar_cneg` (`Arisca.Proofs.Header.ar_cneg`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

private theorem not64_eq_sub (x : BitVec 64) : ~~~x = 0xFFFFFFFFFFFFFFFF#64 - x :=
  BitVec.eq_of_toNat_eq <| by
    have := x.isLt
    rw [BitVec.toNat_not, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by show x.toNat ≤ 2 ^ 64 - 1; omega))]; rfl

/-- WP soundness proof for `ar_cneg` against `arCnegSpec`. -/
public theorem ar_cneg_wp (Γ : Env) :
    ∀ xs m Q X, arCnegSpec xs m Q X → Func.wp Γ ar_cneg_body xs m Q X := by
  rintro ⟨cx, al, ah, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    all_goals ftactic =>
      rw [coeff128_mask hmasks]
      apply bv_eq_neg_of_add_eq_zero
      rw [coeff128_add_of_nat]
      apply coeff128_eq_of_mod128 hmasks.2.1
      rw [not64_eq_sub al, not64_eq_sub ah] at *
      wnf_omega

end LeanQbe.T.Examples.Arisca.Proofs.Header
