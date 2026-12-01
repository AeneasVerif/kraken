/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_sigbit
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `ar_sigbit` (`Arisca.Proofs.Poly.ar_sigbit`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-- WP soundness proof for `ar_sigbit` against `arSigbitSpec`. -/
public theorem ar_sigbit_wp (Γ : T.Env) :
    ∀ xs m Q X, arSigbitSpec xs m Q X → Func.wp Γ ar_sigbit_body xs m Q X := by
  rintro ⟨sym, ⟨⟩⟩ m Q X hQ
  unfold Func.wp ar_sigbit_body
  sym =>
    fsteps
    tactic =>
      apply BitVec.eq_of_toNat_eq
      unfold sigBit
      have hlt : BitVec.toNat (sym * 0x9E3779B1#32) / 2 ^ 26 < 64 := by
        have := (sym * 0x9E3779B1#32).isLt; omega
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
        show (1#64 : BitVec 64).toNat = 1 from rfl, show (1 : BitVec 64).toNat = 1 from rfl]
      congr 2
      rw [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
        BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      change (BitVec.toNat (sym * 0x9E3779B1#32) / 2 ^ 26) % 64 =
        BitVec.toNat (sym * 0x9E3779B1#32) / 2 ^ 26
      exact Nat.mod_eq_of_lt hlt

end LeanQbe.T.Examples.Arisca.Proofs.Poly
