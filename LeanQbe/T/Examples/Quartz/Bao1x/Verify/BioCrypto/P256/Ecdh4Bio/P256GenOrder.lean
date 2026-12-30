/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.PointMath

/-!
# Constructive Kernel Proof that NIST P-256 Generator `G` Has Order `n256` (`Ecdh4Bio.P256GenOrder`)

Zero-Kraken-TCB constructive proof that `affMulNat n256 (.pt Gx Gy) = .inf` via direct kernel
evaluation of the 256-step Jacobian scalar multiplication loop (`< 1s` kernel reduction).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc

private theorem affMulNat_eq_inf_of_jacLoop_Z0 {k x y : Nat}
    (hk : k < 2 ^ 256) (hOn : (AffPt.pt x y).onCurve)
    (hZ0 : (jacScalarMulLoop k ⟨x, y, 1⟩ 256 JacPt.inf).Z % p256 = 0) :
    affMulNat k (.pt x y) = .inf := by
  have hLoop := jacRep_scalarMulLoop (k := k) hOn (jacRep_ofAff hOn.1 hOn.2.1) 256 JacPt.inf 0
    jacRep_inf
  simp only [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hk] at hLoop
  cases hR : affMulNat k (.pt x y) with
  | inf => rfl
  | pt _ _ => rw [hR] at hLoop; exact absurd hZ0 hLoop.1

@[expose] public section

/-- Constructive kernel proof that `n256 · G = O` on NIST P-256
(`affMulNat n256 (.pt Gx Gy) = .inf`). -/
theorem p256G_mul_n256_eq_inf : affMulNat n256 (.pt Gx Gy) = .inf :=
  affMulNat_eq_inf_of_jacLoop_Z0 (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
