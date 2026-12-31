/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath

/-!
# NIST P-256 BIO Mathematical Verification Foundations (Aggregator)

Re-exports the three modular NIST P-256 Baochip-1x BIO mathematical proof libraries
(`<= std3`, zero `sorry`, zero Kraken TCB types):
- `P256FieldMath`: `8×32` lazy `[0, 2^256)` Montgomery field arithmetic, 2×4-limb CIOS
  No-Double-Wrap & `LimbGrind.mont_cancel_mod`, `feCnegP`, exact 8-limb `feFreeze` bit-predicate,
  8-step 32-bit CIOS mod `n256`, and `online_s` 16-mul sparse Barrett `< 2.664 * n256 < 3 * n256`.
- `P256SafeGcdMath`: Pocklington primality certificates (`p256_isPrime`, `n256_isPrime`),
  unconditional 600-step `divstep2` convergence for all odd moduli `< 2^256`, exact two-fold
  `sg_update_de` range & congruence bounds, `sg_limb0` mod `2^32`, direct `ZZ⁻¹` via
  `2⁻³⁴⁴ mod p256`, and all three ECDSA scalar-`s` pipelines (`4-core`, `3-core`, `1-core`).
- `P256CurveMath`: XYZZ (`a = -3`, 0-halve `7M+2S` dbl, `3M+2S` dbl-xzz, `8M+2S` madd,
  `4M+2S` mmadd, `12M+2S` add) affine equivalence & Montgomery commutation, odd-adjusted
  signed `2×4` comb reconstruction across `4c`/`3c`/`1c`, complete Theorem 2.1 2-adic valuation
  exception freedom (including 1-core `j = 0, lo(0)` bit-193 borrow contradiction), and Section 2.4
  unique root-merge doubling collision & parallel guard completeness.
-/
