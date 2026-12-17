/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
public import LeanQbe.T.Examples.Crypto.Sha384.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
meta import LeanQbe.T.Examples.Crypto.Sha256.Spec
meta import LeanQbe.T.Examples.Crypto.Sha384.Spec
meta import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-!
# Pure Mathematical & KAT Proofs for `Ref.RsaPss` (`Proofs.Ref.RsaPss`)

Zero-axiom (`<= std3`, `0` sorry, `0` `public section`, `#assert_std3`) pure soundness proofs for
`Ref.RsaPss`:
1. Branchless 32-bit-split `mul64Split_spec`: `lo + hi * 2^64 = a * b`.
2. 5-iteration Newton-Hensel `montN0_spec`: `n0 * n ≡ -1 (mod 2^64)` for every odd `n : UInt64`.
3. Multi-limb comparison, subtraction, modular doubling, and `montR2ModN_eq`:
   `evalLimbs (montR2ModN n) = (2^(64*k))^2 % evalLimbs n`.
4. Parametric CIOS Montgomery multiplication `montMulLimbs_spec` (exact modular congruence
   `evalLimbs out * 2^(64*k) ≡ evalLimbs a * evalLimbs b (mod evalLimbs n)` and `< evalLimbs n`).
5. Modular exponentiation `rsaModExp_eq_pow_mod` and `montModExp_eq_pow_mod` (both `e = 65537`
   fast path and general odd `3 ≤ e ≤ 2^32 - 1`).
6. EMSA-PSS encode/verify roundtrip & negative rejection soundness (`emsaPssVerify_emsaPssEncode`,
   wrong `0xbc`, non-zero leading bits, strict DER key validity).
7. Kernel-verified concrete KAT theorems (`#assert_std3`) for SHA-256/384/512 MGF1, EMSA-PSS,
   multi-limb `montModExp`, and real Wycheproof 2048-bit RSA-PSS SHA-256 SPKI + verify.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ref.RsaPss

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.Crypto

/-! ## 1. Branchless 32-Bit-Split `64×64 → 128` Multiply -/

private theorem u64_and_mask32 (x : UInt64) :
    (x &&& (0xffffffff : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  have hlt : 0xffffffff < 2 ^ 64 := by decide
  rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr32 (x : UInt64) :
    (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.shiftRight_eq_div_pow]

private theorem u64_shl32 (x : UInt64) :
    (x <<< (32 : UInt64)).toNat = (x.toNat * 2 ^ 32) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]

private theorem u64_or_lo32_hi32 (lo32 hi32 : UInt64) (hlo : lo32.toNat < 2 ^ 32) :
    (lo32 ||| (hi32 <<< (32 : UInt64))).toNat = lo32.toNat + (hi32.toNat % 2 ^ 32) * 2 ^ 32 := by
  rw [UInt64.toNat_or, u64_shl32]
  have hmod : (hi32.toNat * 2 ^ 32) % 2 ^ 64 = (hi32.toNat % 2 ^ 32) * 2 ^ 32 := by
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mul_mod_mul_right]
  rw [hmod]
  have hsh : (hi32.toNat % 2 ^ 32) * 2 ^ 32 = (hi32.toNat % 2 ^ 32) <<< 32 :=
    (Nat.shiftLeft_eq _ 32).symm
  rw [hsh, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.add_comm]

private theorem add_reassoc7 (u0 u1 v0 v1 w0 w1 z : Nat) :
    u0 + (u1 + v0 + w0) + (z + v1 + w1) = (u0 + u1) + (v0 + v1) + (w0 + w1) + z := by
  omega

/-- Branchless 32-bit-split `mul64Split a b = (lo, hi)` computes the exact 128-bit product
`lo + hi * 2^64 = a * b` without overflow or division. -/
public theorem mul64Split_spec (a b : UInt64) :
    let p := mul64Split a b
    p.1.toNat + p.2.toNat * 2 ^ 64 = a.toNat * b.toNat := by
  dsimp only [mul64Split]
  let mask : UInt64 := 0xffffffff
  let a0v := a &&& mask
  let a1v := a >>> (32 : UInt64)
  let b0v := b &&& mask
  let b1v := b >>> (32 : UInt64)
  let p00 := a0v * b0v
  let p01 := a0v * b1v
  let p10 := a1v * b0v
  let p11 := a1v * b1v
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& mask) + (p10 &&& mask)
  let lo := (p00 &&& mask) ||| (mid <<< (32 : UInt64))
  let hi := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
  change lo.toNat + hi.toNat * 2 ^ 64 = a.toNat * b.toNat
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  let a0 := a.toNat % 2 ^ 32
  let a1 := a.toNat / 2 ^ 32
  let b0 := b.toNat % 2 ^ 32
  let b1 := b.toNat / 2 ^ 32
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 2 ^ 32 := by omega
  have hb0 : b0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 2 ^ 32 := by omega
  have haEq : a.toNat = a0 + a1 * 2 ^ 32 := by omega
  have hbEq : b.toNat = b0 + b1 * 2 ^ 32 := by omega
  have h232 : (2 ^ 32 : Nat) = 4294967296 := rfl
  have h264 : (2 ^ 64 : Nat) = 4294967296 * 4294967296 := by decide
  have hprodLt : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := fun x y hx hy => by
    have h1 : x * y < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hx hy
    simpa [← h232, ← h264] using h1
  have hp00 : p00.toNat = a0 * b0 := by
    dsimp only [p00, a0v, b0v, mask]
    rw [UInt64.toNat_mul, u64_and_mask32, u64_and_mask32, Nat.mod_eq_of_lt (hprodLt a0 b0 ha0 hb0)]
  have hp01 : p01.toNat = a0 * b1 := by
    dsimp only [p01, a0v, b1v, mask]
    rw [UInt64.toNat_mul, u64_and_mask32, u64_shr32, Nat.mod_eq_of_lt (hprodLt a0 b1 ha0 hb1)]
  have hp10 : p10.toNat = a1 * b0 := by
    dsimp only [p10, a1v, b0v, mask]
    rw [UInt64.toNat_mul, u64_shr32, u64_and_mask32, Nat.mod_eq_of_lt (hprodLt a1 b0 ha1 hb0)]
  have hp11 : p11.toNat = a1 * b1 := by
    dsimp only [p11, a1v, b1v]
    rw [UInt64.toNat_mul, u64_shr32, u64_shr32, Nat.mod_eq_of_lt (hprodLt a1 b1 ha1 hb1)]
  have hp00Div : a0 * b0 / 2 ^ 32 ≤ 2 ^ 32 - 1 := by
    have := hprodLt a0 b0 ha0 hb0; omega
  have hp01Div : a0 * b1 / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
    have hle : a0 * b1 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt ha0) (Nat.le_sub_one_of_lt hb1)
    omega
  have hp10Div : a1 * b0 / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
    have hle : a1 * b0 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt ha1) (Nat.le_sub_one_of_lt hb0)
    omega
  have hp11Le : a1 * b1 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ha1) (Nat.le_sub_one_of_lt hb1)
  let midNat := a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32
  have hmidLt : midNat < 3 * 2 ^ 32 := by
    have hm1 : a0 * b1 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hm2 : a1 * b0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hmid : mid.toNat = midNat := by
    dsimp only [mid, mask]
    rw [UInt64.toNat_add, UInt64.toNat_add, u64_shr32, u64_and_mask32, u64_and_mask32,
      hp00, hp01, hp10]
    have h1 : a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : midNat < 2 ^ 64)]
  have hlo : lo.toNat = a0 * b0 % 2 ^ 32 + (midNat % 2 ^ 32) * 2 ^ 32 := by
    dsimp only [lo, mask]
    have hlt32 : (p00 &&& (0xffffffff : UInt64)).toNat < 2 ^ 32 := by
      rw [u64_and_mask32]; exact Nat.mod_lt _ (by decide)
    rw [u64_or_lo32_hi32 _ _ hlt32, u64_and_mask32, hp00, hmid]
  have hhi : hi.toNat = a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midNat / 2 ^ 32 := by
    dsimp only [hi]
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
      hp11, u64_shr32, hp01, u64_shr32, hp10, u64_shr32, hmid]
    have hmd : midNat / 2 ^ 32 ≤ 2 := by omega
    have h1 : a1 * b1 + a0 * b1 / 2 ^ 32 < 2 ^ 64 := by omega
    have h2 : a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 < 2 ^ 64 := by omega
    have h3 : a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midNat / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  rw [hlo, hhi, haEq, hbEq]
  have hmidSplit : midNat = midNat % 2 ^ 32 + (midNat / 2 ^ 32) * 2 ^ 32 := by omega
  have h00Split : a0 * b0 = a0 * b0 % 2 ^ 32 + (a0 * b0 / 2 ^ 32) * 2 ^ 32 := by omega
  have h01Split : a0 * b1 = a0 * b1 % 2 ^ 32 + (a0 * b1 / 2 ^ 32) * 2 ^ 32 := by omega
  have h10Split : a1 * b0 = a1 * b0 % 2 ^ 32 + (a1 * b0 / 2 ^ 32) * 2 ^ 32 := by omega
  have hexp : (a0 + a1 * 2 ^ 32) * (b0 + b1 * 2 ^ 32) =
      a0 * b0 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a1 * b1 * 2 ^ 64 := by
    have hpow : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have h1 : (a0 + a1 * 2 ^ 32) * (b0 + b1 * 2 ^ 32) =
        a0 * b0 + a0 * (b1 * 2 ^ 32) + (a1 * 2 ^ 32 * b0 + a1 * 2 ^ 32 * (b1 * 2 ^ 32)) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h2 : a0 * (b1 * 2 ^ 32) = a0 * b1 * 2 ^ 32 := (Nat.mul_assoc _ _ _).symm
    have h3 : a1 * 2 ^ 32 * b0 = a1 * b0 * 2 ^ 32 := by rw [Nat.mul_right_comm]
    have h4 : a1 * 2 ^ 32 * (b1 * 2 ^ 32) = a1 * b1 * 2 ^ 64 := by
      rw [← hpow, Nat.mul_assoc a1, Nat.mul_left_comm (2 ^ 32) b1, ← Nat.mul_assoc a1 b1,
        Nat.mul_assoc]
    rw [h1, h2, h3, h4, Nat.add_mul]; omega
  rw [hexp]
  have hmulMid : (midNat % 2 ^ 32) * 2 ^ 32 + (midNat / 2 ^ 32) * 2 ^ 64 = midNat * 2 ^ 32 := by
    have hpow : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have h1 : (midNat / 2 ^ 32) * 2 ^ 64 = (midNat / 2 ^ 32) * 2 ^ 32 * 2 ^ 32 := by
      rw [← hpow, Nat.mul_assoc]
    rw [h1, ← Nat.add_mul, ← hmidSplit]
  have hrhs1 : a0 * b0 % 2 ^ 32 + (midNat % 2 ^ 32) * 2 ^ 32 +
      (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midNat / 2 ^ 32) * 2 ^ 64 =
      a0 * b0 % 2 ^ 32 + midNat * 2 ^ 32 +
      (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 := by
    rw [Nat.add_mul (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) (midNat / 2 ^ 32)]; omega
  rw [hrhs1]
  have hmidExp : midNat * 2 ^ 32 =
      (a0 * b0 / 2 ^ 32) * 2 ^ 32 + (a0 * b1 % 2 ^ 32) * 2 ^ 32 +
      (a1 * b0 % 2 ^ 32) * 2 ^ 32 := by
    dsimp only [midNat]; rw [Nat.add_mul, Nat.add_mul]
  have hpow : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have h01m : (a0 * b1 % 2 ^ 32) * 2 ^ 32 + (a0 * b1 / 2 ^ 32) * 2 ^ 64 = (a0 * b1) * 2 ^ 32 := by
    have h1 : (a0 * b1 / 2 ^ 32) * 2 ^ 64 = (a0 * b1 / 2 ^ 32) * 2 ^ 32 * 2 ^ 32 := by
      rw [← hpow, Nat.mul_assoc]
    rw [h1, ← Nat.add_mul, ← h01Split]
  have h10m : (a1 * b0 % 2 ^ 32) * 2 ^ 32 + (a1 * b0 / 2 ^ 32) * 2 ^ 64 = (a1 * b0) * 2 ^ 32 := by
    have h1 : (a1 * b0 / 2 ^ 32) * 2 ^ 64 = (a1 * b0 / 2 ^ 32) * 2 ^ 32 * 2 ^ 32 := by
      rw [← hpow, Nat.mul_assoc]
    rw [h1, ← Nat.add_mul, ← h10Split]
  rw [hmidExp, Nat.add_mul (a1 * b1 + a0 * b1 / 2 ^ 32), Nat.add_mul (a1 * b1),
    Nat.add_mul (a0 * b1) (a1 * b0)]
  have hL : a0 * b0 % 2 ^ 32 +
      ((a0 * b0 / 2 ^ 32) * 2 ^ 32 + (a0 * b1 % 2 ^ 32) * 2 ^ 32 + (a1 * b0 % 2 ^ 32) * 2 ^ 32) +
      (a1 * b1 * 2 ^ 64 + (a0 * b1 / 2 ^ 32) * 2 ^ 64 + (a1 * b0 / 2 ^ 32) * 2 ^ 64) =
      (a0 * b0 % 2 ^ 32 + (a0 * b0 / 2 ^ 32) * 2 ^ 32) +
      ((a0 * b1 % 2 ^ 32) * 2 ^ 32 + (a0 * b1 / 2 ^ 32) * 2 ^ 64) +
      ((a1 * b0 % 2 ^ 32) * 2 ^ 32 + (a1 * b0 / 2 ^ 32) * 2 ^ 64) + a1 * b1 * 2 ^ 64 :=
    add_reassoc7 _ _ _ _ _ _ _
  rw [hL, ← h00Split, h01m, h10m, Nat.add_assoc (a0 * b0)]

/-! ## 2. 5-Iteration Newton-Hensel `montN0` Correctness -/

private theorem odd_sq_mod8 (n : Nat) (hodd : n % 2 = 1) : (n * n) % 8 = 1 := by
  have hr : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases hr with h | h | h | h <;> rw [h] <;> decide

private theorem hensel_step_mod_pow {n y : UInt64} {k : Nat} (hk : k ≤ 64)
    (hinv : (n.toNat * y.toNat) % 2 ^ k = 1) :
    (n.toNat * (y * (2 - n * y)).toNat) % 2 ^ (min (2 * k) 64) = 1 := by
  let M := 2 ^ min (2 * k) 64
  have hM_dvd64 : M ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
  have h2k_dvd : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add, Nat.two_mul]
  have hM_dvd2k : M ∣ 2 ^ (2 * k) := Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)
  have hprod : (n.toNat * y.toNat) = 1 + (n.toNat * y.toNat / 2 ^ k) * 2 ^ k := by
    have h := Nat.div_add_mod (n.toNat * y.toNat) (2 ^ k)
    rw [Nat.mul_comm (2 ^ k)] at h; omega
  have hmod_step : (y * (2 - n * y)).toNat % M =
      (y.toNat * ((2 + 2 ^ 64 - (n.toNat * y.toNat) % 2 ^ 64) % 2 ^ 64)) % M := by
    rw [UInt64.toNat_mul, UInt64.toNat_sub, UInt64.toNat_mul,
      show (2 : UInt64).toNat = 2 from rfl, Nat.mod_mod_of_dvd _ hM_dvd64]
    have hlt : (n.toNat * y.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hsub : (2 ^ 64 - (n.toNat * y.toNat) % 2 ^ 64 + 2) % 2 ^ 64 =
        (2 + 2 ^ 64 - (n.toNat * y.toNat) % 2 ^ 64) % 2 ^ 64 := by omega
    rw [hsub]
  -- Work modulo M in Nat directly: n*y*(2 - n*y) ≡ (1 + q*2^k)*(1 - q*2^k) ≡ 1 (mod M)
  have hstep_nat : ∀ a : Nat, a = n.toNat * y.toNat →
      (a * ((2 + 2 ^ 64 - a % 2 ^ 64) % 2 ^ 64)) % M = 1 := by
    intro a ha
    have ha_mod : a % 2 ^ k = 1 := ha ▸ hinv
    let q := a / 2 ^ k
    have haEq : a = 1 + q * 2 ^ k := by
      have h := Nat.div_add_mod a (2 ^ k)
      rw [Nat.mul_comm (2 ^ k), ha_mod, Nat.add_comm] at h
      exact h.symm
    have hlt64 : a % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    -- Show (a * (2 + 2^64 - a % 2^64)) ≡ 1 (mod M)
    have hcong : (a * ((2 + 2 ^ 64 - a % 2 ^ 64) % 2 ^ 64)) % M =
        (a * (2 + 2 ^ 64 - a % 2 ^ 64)) % M := by
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hM_dvd64, ← Nat.mul_mod]
    rw [hcong]
    -- Rewrite (a * (2 + 2^64 - a % 2^64)) + a * (a % 2^64) = a * (2 + 2^64)
    -- Even better: show a * (2 + 2^64 - a % 2^64) + (q * 2^k)^2 ≡ 1 + (q * 2^k)^2 (mod M)
    have hdiv64 : a % 2 ^ 64 + (a / 2 ^ 64) * 2 ^ 64 = a := by
      have h := Nat.div_add_mod a (2 ^ 64); rw [Nat.mul_comm (2 ^ 64)] at h; omega
    have h1 : a * (2 + 2 ^ 64 - a % 2 ^ 64) + a * a =
        a * (2 + 2 ^ 64) + a * ((a / 2 ^ 64) * 2 ^ 64) := by
      have hsub : (2 + 2 ^ 64 - a % 2 ^ 64) + a % 2 ^ 64 = 2 + 2 ^ 64 := by omega
      calc a * (2 + 2 ^ 64 - a % 2 ^ 64) + a * a
          = a * (2 + 2 ^ 64 - a % 2 ^ 64) + a * (a % 2 ^ 64 + (a / 2 ^ 64) * 2 ^ 64) := by
            rw [hdiv64]
        _ = a * ((2 + 2 ^ 64 - a % 2 ^ 64) + a % 2 ^ 64) + a * ((a / 2 ^ 64) * 2 ^ 64) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
        _ = a * (2 + 2 ^ 64) + a * ((a / 2 ^ 64) * 2 ^ 64) := by rw [hsub]
    have h2 : a * a + 1 = 2 * a + q * q * 2 ^ (2 * k) := by
      rw [haEq, ← h2k_dvd]
      have : (1 + q * 2 ^ k) * (1 + q * 2 ^ k) =
          1 + 2 * (q * 2 ^ k) + (q * 2 ^ k) * (q * 2 ^ k) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [this]
      have hmul : (q * 2 ^ k) * (q * 2 ^ k) = q * q * (2 ^ k * 2 ^ k) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hmul]; omega
    have h3 : a * (2 + 2 ^ 64 - a % 2 ^ 64) + q * q * 2 ^ (2 * k) =
        1 + a * 2 ^ 64 + a * (a / 2 ^ 64) * 2 ^ 64 := by
      have hm1 : a * (2 + 2 ^ 64) = 2 * a + a * 2 ^ 64 := by
        rw [Nat.mul_add, Nat.mul_comm a 2]
      have hm2 : a * ((a / 2 ^ 64) * 2 ^ 64) = a * (a / 2 ^ 64) * 2 ^ 64 := by
        rw [Nat.mul_assoc]
      omega
    have hM_gt1 : 1 < M := by
      by_cases hk0 : k = 0
      · subst hk0; rw [Nat.pow_zero, Nat.mod_one] at ha_mod; cases ha_mod
      · have hpos : 1 ≤ min (2 * k) 64 := by omega
        exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hpos)
    have hmod_lhs : (a * (2 + 2 ^ 64 - a % 2 ^ 64) + q * q * 2 ^ (2 * k)) % M =
        (a * (2 + 2 ^ 64 - a % 2 ^ 64)) % M := by
      obtain ⟨c, hc⟩ := hM_dvd2k
      rw [hc, show q * q * (M * c) = (q * q * c) * M by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm], Nat.add_mul_mod_self_right]
    have hmod_rhs : (1 + a * 2 ^ 64 + a * (a / 2 ^ 64) * 2 ^ 64) % M = 1 := by
      let t := a / 2 ^ 64
      have hfac : 1 + a * 2 ^ 64 + a * t * 2 ^ 64 = 1 + (a + a * t) * 2 ^ 64 := by
        rw [Nat.add_mul, Nat.add_assoc]
      change (1 + a * 2 ^ 64 + a * t * 2 ^ 64) % M = 1
      obtain ⟨d, hd⟩ := hM_dvd64
      rw [hfac, hd, show (a + a * t) * (M * d) = ((a + a * t) * d) * M by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm],
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hM_gt1]
    rw [← hmod_lhs, h3, hmod_rhs]
  rw [Nat.mul_mod, hmod_step, ← Nat.mul_mod, ← Nat.mul_assoc]
  exact hstep_nat (n.toNat * y.toNat) rfl

/-- Exact 5-iteration Newton-Hensel inverse: for every odd `n : UInt64`,
`montN0 n * n ≡ -1 (mod 2^64)`. -/
public theorem montN0_spec (n : UInt64) (hodd : n.toNat % 2 = 1) :
    ((montN0 n).toNat * n.toNat) % 2 ^ 64 = 2 ^ 64 - 1 := by
  dsimp only [montN0]
  have h0 : (n.toNat * n.toNat) % 2 ^ 3 = 1 := odd_sq_mod8 n.toNat hodd
  have h1 := hensel_step_mod_pow (n := n) (y := n) (k := 3) (by decide) h0
  have h2 := hensel_step_mod_pow (n := n) (k := 6) (by decide) h1
  have h3 := hensel_step_mod_pow (n := n) (k := 12) (by decide) h2
  have h4 := hensel_step_mod_pow (n := n) (k := 24) (by decide) h3
  have h5 := hensel_step_mod_pow (n := n) (k := 48) (by decide) h4
  have h5' : (n.toNat * (let step := fun y : UInt64 => y * (2 - n * y)
      step (step (step (step (step n))))).toNat) % 2 ^ 64 = 1 := by
    simpa [min] using h5
  let y5 : UInt64 :=
    let step := fun y : UInt64 => y * (2 - n * y)
    step (step (step (step (step n))))
  have hy5_ne : y5.toNat ≠ 0 := by
    intro hz; rw [hz, Nat.mul_zero, Nat.zero_mod] at h5'; cases h5'
  have hy5_lt : y5.toNat < 2 ^ 64 := y5.toBitVec.isLt
  have hneg : ((0 : UInt64) - y5).toNat = 2 ^ 64 - y5.toNat := by
    rw [UInt64.toNat_sub, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega)]
  change (((0 : UInt64) - y5).toNat * n.toNat) % 2 ^ 64 = 2 ^ 64 - 1
  rw [hneg]
  have hsum : (2 ^ 64 - y5.toNat) * n.toNat + n.toNat * y5.toNat = n.toNat * 2 ^ 64 := by
    have h1 : (2 ^ 64 - y5.toNat) * n.toNat + y5.toNat * n.toNat = 2 ^ 64 * n.toNat := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hy5_lt)]
    rw [Nat.mul_comm n.toNat y5.toNat, Nat.mul_comm n.toNat (2 ^ 64)]; exact h1
  have hmod0 : ((2 ^ 64 - y5.toNat) * n.toNat + n.toNat * y5.toNat) % 2 ^ 64 = 0 := by
    rw [hsum, Nat.mul_mod_left]
  rw [Nat.add_mod, h5'] at hmod0
  have hlt : ((2 ^ 64 - y5.toNat) * n.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  omega

/-- Equivalent Montgomery reduction form: `(montN0 n * n + 1) % 2^64 = 0`. -/
public theorem montN0_mul_add_one (n : UInt64) (hodd : n.toNat % 2 = 1) :
    ((montN0 n).toNat * n.toNat + 1) % 2 ^ 64 = 0 := by
  rw [Nat.add_mod, montN0_spec n hodd]

/-! ## 3. Multi-Limb Evaluation, Comparison, Subtraction & Modular Doubling -/

public theorem evalLimbs_append (xs ys : List UInt64) :
    evalLimbs (xs ++ ys) = evalLimbs xs + (2 ^ 64) ^ xs.length * evalLimbs ys := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x rest ih =>
    simp only [List.cons_append, evalLimbs, ih, List.length_cons]
    rw [Nat.pow_succ (2 ^ 64) rest.length, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_comm (2 ^ 64) ((2 ^ 64) ^ rest.length), Nat.add_assoc]

public theorem evalLimbs_replicate_zero (k : Nat) :
    evalLimbs (List.replicate k (0 : UInt64)) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, evalLimbs, ih]

public theorem evalLimbs_lt (xs : List UInt64) :
    evalLimbs xs < (2 ^ 64) ^ xs.length := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x rest ih =>
    simp only [evalLimbs, List.length_cons]; rw [Nat.pow_succ (2 ^ 64) rest.length]
    have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    have hmul : 2 ^ 64 * (evalLimbs rest + 1) ≤ 2 ^ 64 * (2 ^ 64) ^ rest.length :=
      Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ 64) _] at hmul
    omega

private theorem evalLimbs_take_succ (xs : List UInt64) (i : Nat) :
    evalLimbs (xs.take (i + 1)) =
      evalLimbs (xs.take i) + (2 ^ 64) ^ i * (xs.getD i 0).toNat := by
  by_cases hi : i < xs.length
  · rw [List.take_succ_eq_append_getElem hi, evalLimbs_append,
      List.length_take_of_le (Nat.le_of_lt hi)]
    simp [evalLimbs, List.getD, List.getElem?_eq_getElem hi]
  · have hge : xs.length ≤ i := Nat.le_of_not_lt hi
    rw [List.take_of_length_le hge, List.take_of_length_le (by omega),
      List.getD, List.getElem?_eq_none hge]; simp

private theorem limbsGeAux_iff : ∀ (i : Nat) (a b : List UInt64),
    (limbsGeAux i a b = true ↔ evalLimbs (b.take i) ≤ evalLimbs (a.take i))
  | 0, a, b => by simp [limbsGeAux, evalLimbs]
  | i + 1, a, b => by
    have ih := limbsGeAux_iff i a b
    have ha := evalLimbs_take_succ a i
    have hb := evalLimbs_take_succ b i
    have hla : evalLimbs (a.take i) < (2 ^ 64) ^ i := by
      have h := evalLimbs_lt (a.take i)
      exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (List.length_take_le i a))
    have hlb : evalLimbs (b.take i) < (2 ^ 64) ^ i := by
      have h := evalLimbs_lt (b.take i)
      exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (List.length_take_le i b))
    dsimp only [limbsGeAux]
    let ai := a.getD i 0
    let bi := b.getD i 0
    change (if ai > bi then true else if ai < bi then false else limbsGeAux i a b) = true ↔
      evalLimbs (b.take (i + 1)) ≤ evalLimbs (a.take (i + 1))
    rw [ha, hb]
    change (if ai > bi then true else if ai < bi then false else limbsGeAux i a b) = true ↔
      evalLimbs (b.take i) + (2 ^ 64) ^ i * bi.toNat ≤
        evalLimbs (a.take i) + (2 ^ 64) ^ i * ai.toNat
    have hgt : (ai > bi) ↔ bi.toNat < ai.toNat := Iff.rfl
    have hlt : (ai < bi) ↔ ai.toNat < bi.toNat := Iff.rfl
    by_cases h1 : ai > bi
    · simp only [h1, ↓reduceIte, true_iff]
      have h1' : bi.toNat + 1 ≤ ai.toNat := hgt.mp h1
      have hm : (2 ^ 64) ^ i * (bi.toNat + 1) ≤ (2 ^ 64) ^ i * ai.toNat :=
        Nat.mul_le_mul_left _ h1'
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    · by_cases h2 : ai < bi
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, false_iff]
        have h2' : ai.toNat + 1 ≤ bi.toNat := hlt.mp h2
        have hm : (2 ^ 64) ^ i * (ai.toNat + 1) ≤ (2 ^ 64) ^ i * bi.toNat :=
          Nat.mul_le_mul_left _ h2'
        rw [Nat.mul_add, Nat.mul_one] at hm; omega
      · simp only [h1, h2, ↓reduceIte]
        have heq : ai.toNat = bi.toNat := by
          have := mt hgt.mpr h1; have := mt hlt.mpr h2; omega
        rw [heq, ih]
        exact ⟨fun h => Nat.add_le_add_right h _, fun h => Nat.le_of_add_le_add_right h⟩

/-- `limbsGe a b = true` iff `evalLimbs b ≤ evalLimbs a`. -/
public theorem limbsGe_iff (a b : List UInt64) :
    limbsGe a b = true ↔ evalLimbs b ≤ evalLimbs a := by
  dsimp only [limbsGe]
  rw [limbsGeAux_iff, List.take_of_length_le (Nat.le_max_left _ _),
    List.take_of_length_le (Nat.le_max_right _ _)]

private theorem u64_sub_step (ai bi bw : UInt64) (hbw : bw = 0 ∨ bw = 1) :
    let d1 := ai - bi
    let b1 : UInt64 := if ai < bi then 1 else 0
    let d2 := d1 - bw
    let b2 : UInt64 := if d1 < bw then 1 else 0
    (b1 ||| b2 = 0 ∨ b1 ||| b2 = 1) ∧
    d2.toNat + bi.toNat + bw.toNat = ai.toNat + (b1 ||| b2).toNat * 2 ^ 64 := by
  have hai : ai.toNat < 2 ^ 64 := ai.toBitVec.isLt
  have hbi : bi.toNat < 2 ^ 64 := bi.toBitVec.isLt
  have hlt : ∀ x y : UInt64, (x < y) ↔ x.toNat < y.toNat := fun _ _ => Iff.rfl
  dsimp only
  rcases hbw with rfl | rfl
  · have hbw0 : (0 : UInt64).toNat = 0 := rfl
    have hnot : ¬ (ai - bi < (0 : UInt64)) := by rw [hlt]; omega
    simp only [hnot, ↓reduceIte, UInt64.sub_zero, UInt64.or_zero]
    by_cases h1 : ai < bi
    · simp only [h1, ↓reduceIte]
      refine ⟨by decide, ?_⟩
      have h1' : ai.toNat < bi.toNat := (hlt ai bi).mp h1
      rw [UInt64.toNat_sub, show (1 : UInt64).toNat = 1 from rfl, hbw0]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [h1, ↓reduceIte]
      refine ⟨by decide, ?_⟩
      have h1' : bi.toNat ≤ ai.toNat := Nat.le_of_not_lt (mt (hlt ai bi).mpr h1)
      rw [UInt64.toNat_sub, hbw0, show (2 ^ 64 - bi.toNat + ai.toNat) % 2 ^ 64 =
        ai.toNat - bi.toNat by omega]; omega
  · have hbw1 : (1 : UInt64).toNat = 1 := rfl
    by_cases h1 : ai < bi
    · have h1' : ai.toNat < bi.toNat := (hlt ai bi).mp h1
      have hd1 : (ai - bi).toNat = 2 ^ 64 - bi.toNat + ai.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hnot2 : ¬ (ai - bi < (1 : UInt64)) := by rw [hlt, hd1, hbw1]; omega
      simp only [h1, hnot2, ↓reduceIte, UInt64.or_zero]
      refine ⟨by decide, ?_⟩
      rw [UInt64.toNat_sub, hd1, hbw1,
        show (2 ^ 64 - 1 + (2 ^ 64 - bi.toNat + ai.toNat)) % 2 ^ 64 =
          2 ^ 64 - bi.toNat + ai.toNat - 1 by omega]
      omega
    · have h1' : bi.toNat ≤ ai.toNat := Nat.le_of_not_lt (mt (hlt ai bi).mpr h1)
      have hd1 : (ai - bi).toNat = ai.toNat - bi.toNat := by
        rw [UInt64.toNat_sub, show (2 ^ 64 - bi.toNat + ai.toNat) % 2 ^ 64 =
          ai.toNat - bi.toNat by omega]
      by_cases h2 : ai - bi < 1
      · have h2' : ai.toNat = bi.toNat := by rw [hlt, hd1, hbw1] at h2; omega
        simp only [h1, h2, ↓reduceIte, UInt64.zero_or]
        refine ⟨by decide, ?_⟩
        rw [UInt64.toNat_sub, hd1, hbw1, h2', Nat.sub_self, Nat.add_zero,
          Nat.mod_eq_of_lt (by decide)]; omega
      · have h2' : 1 ≤ ai.toNat - bi.toNat := by rw [hlt, hd1, hbw1] at h2; omega
        simp only [h1, h2, ↓reduceIte, UInt64.zero_or]
        refine ⟨by decide, ?_⟩
        rw [UInt64.toNat_sub, hd1, hbw1, show (0 : UInt64).toNat = 0 from rfl,
          show (2 ^ 64 - 1 + (ai.toNat - bi.toNat)) % 2 ^ 64 = ai.toNat - bi.toNat - 1 by omega]
        omega

private theorem limbsSubRawAux_spec :
    ∀ (a b : List UInt64) (bw : UInt64), a.length = b.length → (bw = 0 ∨ bw = 1) →
      let r := limbsSubRawAux a b bw
      r.1.length = a.length ∧ (r.2 = 0 ∨ r.2 = 1) ∧
      evalLimbs r.1 + evalLimbs b + bw.toNat = evalLimbs a + r.2.toNat * (2 ^ 64) ^ a.length
  | [], [], bw, _, hbw => by simp [limbsSubRawAux, evalLimbs, hbw]
  | ai :: as, bi :: bs, bw, hlen, hbw => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    obtain ⟨hbw', hstep⟩ := u64_sub_step ai bi bw hbw
    let b1 : UInt64 := if ai < bi then 1 else 0
    let b2 : UInt64 := if ai - bi < bw then 1 else 0
    have ih := limbsSubRawAux_spec as bs (b1 ||| b2) hlen' hbw'
    unfold limbsSubRawAux
    rcases hrec : limbsSubRawAux as bs (b1 ||| b2) with ⟨rest, bout⟩
    rw [hrec] at ih
    dsimp only; rw [hrec]
    rcases ih with ⟨hl, hb, heq⟩
    dsimp only at hl hb heq
    refine ⟨by simp only [List.length_cons, hl], hb, ?_⟩
    simp only [evalLimbs, List.length_cons]; rw [Nat.pow_succ (2 ^ 64) as.length]
    have hm := congrArg (2 ^ 64 * ·) heq
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_comm (2 ^ 64) bout.toNat, Nat.mul_assoc bout.toNat,
      Nat.mul_comm (2 ^ 64) ((2 ^ 64) ^ as.length)] at hm
    have hstep' : (ai - bi - bw).toNat + bi.toNat + bw.toNat =
        ai.toNat + (b1 ||| b2).toNat * 2 ^ 64 := hstep
    rw [Nat.mul_comm (2 ^ 64) (b1 ||| b2).toNat] at hm
    omega

/-- Multi-limb subtraction `limbsSubRaw a b = (d, bw)` satisfies
`evalLimbs d + evalLimbs b = evalLimbs a + bw * (2^64)^k`. -/
public theorem limbsSubRaw_spec (a b : List UInt64) (hlen : a.length = b.length) :
    let r := limbsSubRaw a b
    r.1.length = a.length ∧ (r.2 = 0 ∨ r.2 = 1) ∧
    evalLimbs r.1 + evalLimbs b = evalLimbs a + r.2.toNat * (2 ^ 64) ^ a.length := by
  simpa [limbsSubRaw] using limbsSubRawAux_spec a b 0 hlen (Or.inl rfl)

private theorem limbsShl1Aux_spec :
    ∀ (r : List UInt64) (c : UInt64), (c = 0 ∨ c = 1) →
      let res := limbsShl1Aux r c
      res.1.length = r.length ∧ (res.2 = 0 ∨ res.2 = 1) ∧
      evalLimbs res.1 + res.2.toNat * (2 ^ 64) ^ r.length = 2 * evalLimbs r + c.toNat
  | [], c, hc => by simp [limbsShl1Aux, evalLimbs, hc]
  | v :: vs, c, hc => by
    have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
    have hnc_val : (v >>> (63 : UInt64)).toNat = v.toNat / 2 ^ 63 := by
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 from rfl,
        Nat.shiftRight_eq_div_pow]
    have hnc : v >>> (63 : UInt64) = 0 ∨ v >>> (63 : UInt64) = 1 := by
      have hle : v.toNat / 2 ^ 63 ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · left; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hnc_val.trans h0))
      · right; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hnc_val.trans h1))
    have hnv : ((v <<< (1 : UInt64)) ||| c).toNat + (v >>> (63 : UInt64)).toNat * 2 ^ 64 =
        2 * v.toNat + c.toNat := by
      have hsh1 : (v <<< (1 : UInt64)).toNat = (v.toNat * 2) % 2 ^ 64 := by
        rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq]
      have hcLt : c.toNat < 2 := by rcases hc with rfl | rfl <;> decide
      have hor : ((v <<< (1 : UInt64)) ||| c).toNat = (v <<< (1 : UInt64)).toNat + c.toNat := by
        rw [UInt64.toNat_or, hsh1]
        have heven : ((v.toNat * 2) % 2 ^ 64) = ((v.toNat % 2 ^ 63) <<< 1) := by
          rw [Nat.shiftLeft_eq]; omega
        rw [heven, ← Nat.shiftLeft_add_eq_or_of_lt hcLt]
      rw [hor, hsh1, hnc_val]; omega
    have ih := limbsShl1Aux_spec vs (v >>> 63) hnc
    unfold limbsShl1Aux
    rcases hrec : limbsShl1Aux vs (v >>> 63) with ⟨rest, cout⟩
    rw [hrec] at ih
    dsimp only; rw [hrec]
    rcases ih with ⟨hl, hb, heq⟩
    dsimp only at hl hb heq
    refine ⟨by simp only [List.length_cons, hl], hb, ?_⟩
    simp only [evalLimbs, List.length_cons]; rw [Nat.pow_succ (2 ^ 64) vs.length]
    have hm := congrArg (2 ^ 64 * ·) heq
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_comm (2 ^ 64) cout.toNat, Nat.mul_assoc cout.toNat,
      Nat.mul_comm (2 ^ 64) ((2 ^ 64) ^ vs.length),
      ← Nat.mul_assoc (2 ^ 64) 2, Nat.mul_comm (2 ^ 64) 2, Nat.mul_assoc 2,
      Nat.mul_comm (2 ^ 64) (v >>> (63 : UInt64)).toNat] at hm
    rw [Nat.mul_add 2]
    omega

/-- Modular doubling `limbsDoubleMod r n` preserves limb width and computes `(2 * r) % n`. -/
public theorem limbsDoubleMod_spec (r n : List UInt64) (hlen : r.length = n.length)
    (hlt : evalLimbs r < evalLimbs n) :
    (limbsDoubleMod r n).length = n.length ∧
    evalLimbs (limbsDoubleMod r n) = (2 * evalLimbs r) % evalLimbs n := by
  dsimp only [limbsDoubleMod]
  have hsh0 := limbsShl1Aux_spec r 0 (Or.inl rfl)
  rcases hpair : limbsShl1Aux r 0 with ⟨sh, carry⟩
  rw [hpair] at hsh0
  rcases hsh0 with ⟨hl, hc, hsh⟩
  simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hsh
  have hnLt : evalLimbs n < (2 ^ 64) ^ n.length := evalLimbs_lt n
  have hshLt : evalLimbs sh < (2 ^ 64) ^ r.length := by rw [← hl]; exact evalLimbs_lt sh
  by_cases hcond : (carry != 0 || limbsGe sh n) = true
  · simp only [hcond, ↓reduceIte]
    have hge2 : evalLimbs n ≤ 2 * evalLimbs r := by
      simp only [Bool.or_eq_true, bne_iff_ne, limbsGe_iff] at hcond
      rcases hcond with hcn | hge
      · have hc1 : carry = 1 := hc.resolve_left hcn
        rw [hc1, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul, hlen] at hsh; omega
      · omega
    obtain ⟨hdl, hbw, hsub⟩ := limbsSubRaw_spec sh n (hl.trans hlen)
    refine ⟨hdl.trans (hl.trans hlen), ?_⟩
    have hbwEq : (limbsSubRaw sh n).2.toNat = carry.toNat := by
      have hdLt : evalLimbs (limbsSubRaw sh n).1 < (2 ^ 64) ^ r.length := by
        rw [← hl, ← hdl]; exact evalLimbs_lt _
      rcases hc with rfl | rfl <;> rcases hbw with hbw0 | hbw1
      · rw [hbw0]
      · rw [hbw1, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul, hl] at hsub
        simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hsh
        omega
      · rw [hbw0, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hsub
        rw [show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul] at hsh
        rw [hlen] at hshLt hsh; omega
      · rw [hbw1]
    have hval : evalLimbs (limbsSubRaw sh n).1 = 2 * evalLimbs r - evalLimbs n := by
      rw [hbwEq, hl] at hsub; omega
    rw [hval]
    have hmod : (2 * evalLimbs r) % evalLimbs n = 2 * evalLimbs r - evalLimbs n := by
      rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
    exact hmod.symm
  · have hcondF : (carry != 0 || limbsGe sh n) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, bne_iff_ne, limbsGe_iff, not_or] at hcond
    rcases hcond with ⟨hc0, hltSh⟩
    have hcEq0 : carry = 0 := Classical.not_not.mp hc0
    have hltSh' : evalLimbs sh < evalLimbs n := Nat.lt_of_not_le hltSh
    rw [hcEq0, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hsh
    refine ⟨hl.trans hlen, ?_⟩
    rw [hsh, Nat.mod_eq_of_lt (by omega)]

private theorem limbsDoubleModN_spec :
    ∀ (s : Nat) (r n : List UInt64), r.length = n.length → evalLimbs r < evalLimbs n →
      (limbsDoubleModN s r n).length = n.length ∧
      evalLimbs (limbsDoubleModN s r n) = (2 ^ s * evalLimbs r) % evalLimbs n
  | 0, r, n, hlen, hlt => by
    simp [limbsDoubleModN, hlen, Nat.mod_eq_of_lt hlt]
  | s + 1, r, n, hlen, hlt => by
    dsimp only [limbsDoubleModN]
    obtain ⟨hl1, hv1⟩ := limbsDoubleMod_spec r n hlen hlt
    have hlt1 : evalLimbs (limbsDoubleMod r n) < evalLimbs n :=
      hv1 ▸ Nat.mod_lt _ (by omega)
    obtain ⟨hl2, hv2⟩ := limbsDoubleModN_spec s (limbsDoubleMod r n) n hl1 hlt1
    refine ⟨hl2, ?_⟩
    rw [hv2, hv1, Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_assoc]

/-- `montR2ModN n` computes exact `R² mod n = (2^(64*k))^2 % evalLimbs n` for any `n > 1`. -/
public theorem montR2ModN_eq (n : List UInt64) (hk : 0 < n.length) (hn : 1 < evalLimbs n) :
    (montR2ModN n).length = n.length ∧
    evalLimbs (montR2ModN n) = (2 ^ (64 * n.length)) ^ 2 % evalLimbs n := by
  dsimp only [montR2ModN]
  have hne : (n.length == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  let init : List UInt64 := (1 : UInt64) :: List.replicate (n.length - 1) 0
  have hlen : init.length = n.length := by simp [init]; omega
  have hev : evalLimbs init = 1 := by
    simp [init, evalLimbs, evalLimbs_replicate_zero]
  obtain ⟨hl, hv⟩ := limbsDoubleModN_spec (128 * n.length) init n hlen (by omega)
  refine ⟨hl, ?_⟩
  rw [hv, hev, Nat.mul_one, ← Nat.pow_mul, show 64 * n.length * 2 = 128 * n.length by omega]

/-! ## 4. Parametric CIOS Montgomery Multiplication `montMulLimbs` -/

private theorem u64_add_carry (a b : UInt64) :
    let s := a + b
    let c : UInt64 := if s < a then 1 else 0
    s.toNat + c.toNat * 2 ^ 64 = a.toNat + b.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hlt : ∀ x y : UInt64, (x < y) ↔ x.toNat < y.toNat := fun _ _ => Iff.rfl
  dsimp only
  by_cases hsum : a.toNat + b.toNat < 2 ^ 64
  · have hmod : (a + b).toNat = a.toNat + b.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
    have hnot : ¬ (a + b < a) := by rw [hlt, hmod]; omega
    simp only [hnot, ↓reduceIte, show (0 : UInt64).toNat = 0 from rfl, hmod]; omega
  · have hge : 2 ^ 64 ≤ a.toNat + b.toNat := Nat.le_of_not_lt hsum
    have hmod : (a + b).toNat = a.toNat + b.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add]; omega
    have hlt1 : a + b < a := by rw [hlt, hmod]; omega
    simp only [hlt1, ↓reduceIte, show (1 : UInt64).toNat = 1 from rfl, hmod]; omega

private theorem sq_mac_bound (B : Nat) (hB : 1 ≤ B) (a b c d : Nat)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) : a + b * c + d < B * B := by
  have ha1 : a ≤ B - 1 := Nat.le_sub_one_of_lt ha
  have hb1 : b ≤ B - 1 := Nat.le_sub_one_of_lt hb
  have hc1 : c ≤ B - 1 := Nat.le_sub_one_of_lt hc
  have hd1 : d ≤ B - 1 := Nat.le_sub_one_of_lt hd
  have hbc : b * c ≤ (B - 1) * (B - 1) := Nat.mul_le_mul hb1 hc1
  have h1 : (B - 1) * (B - 1) + (B - 1) = (B - 1) * B := by
    rw [← Nat.mul_succ, show (B - 1).succ = B by omega]
  have h2 : (B - 1) * B + B = B * B := by
    rw [← Nat.succ_mul, show (B - 1).succ = B by omega]
  omega

private theorem u64_mac_bound (a b c d : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) : a + b * c + d < 2 ^ 64 * 2 ^ 64 :=
  sq_mac_bound (2 ^ 64) (by decide) a b c d ha hb hc hd

private theorem mac_combine (B s2 hi c1 c2 tj lo s1 c : Nat)
    (h1 : s1 + c1 * B = tj + lo) (h2 : s2 + c2 * B = s1 + c) :
    s2 + (hi + c1 + c2) * B = tj + (lo + hi * B) + c := by
  rw [Nat.add_mul (hi + c1), Nat.add_mul hi]; omega

private theorem red0_combine (B hi0 c0 t0 lo0 : Nat) (h1 : c0 * B = t0 + lo0) :
    (hi0 + c0) * B = t0 + (lo0 + hi0 * B) := by
  rw [Nat.add_mul]; omega

private theorem u64_mac_step (tj ai bj c : UInt64) :
    let (lo, hi) := mul64Split ai bj
    let s1 := tj + lo
    let c1 : UInt64 := if s1 < tj then 1 else 0
    let s2 := s1 + c
    let c2 : UInt64 := if s2 < s1 then 1 else 0
    s2.toNat + (hi + c1 + c2).toNat * 2 ^ 64 =
      tj.toNat + ai.toNat * bj.toNat + c.toNat := by
  have hmul := mul64Split_spec ai bj
  let lo := (mul64Split ai bj).1
  let hi := (mul64Split ai bj).2
  have htj : tj.toNat < 2 ^ 64 := tj.toBitVec.isLt
  have hai : ai.toNat < 2 ^ 64 := ai.toBitVec.isLt
  have hbj : bj.toNat < 2 ^ 64 := bj.toBitVec.isLt
  have hc : c.toNat < 2 ^ 64 := c.toBitVec.isLt
  let s1 := tj + lo
  let c1 : UInt64 := if s1 < tj then 1 else 0
  let s2 := s1 + c
  let c2 : UInt64 := if s2 < s1 then 1 else 0
  have hs1 : s1.toNat + c1.toNat * 2 ^ 64 = tj.toNat + lo.toNat := u64_add_carry tj lo
  have hs2 : s2.toNat + c2.toNat * 2 ^ 64 = s1.toNat + c.toNat := u64_add_carry s1 c
  have hsum : s2.toNat + (hi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 =
      tj.toNat + ai.toNat * bj.toNat + c.toNat := by
    rw [← hmul]
    exact mac_combine (2 ^ 64) s2.toNat hi.toNat c1.toNat c2.toNat tj.toNat lo.toNat s1.toNat
      c.toNat hs1 hs2
  have hmax : tj.toNat + ai.toNat * bj.toNat + c.toNat < 2 ^ 64 * 2 ^ 64 :=
    u64_mac_bound tj.toNat ai.toNat bj.toNat c.toNat htj hai hbj hc
  have hcNoOvf : hi.toNat + c1.toNat + c2.toNat < 2 ^ 64 := by
    have hmulLt : (hi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (hsum.symm ▸ hmax)
    exact Nat.lt_of_mul_lt_mul_right hmulLt
  have hcarryEq : (hi + c1 + c2).toNat = hi.toNat + c1.toNat + c2.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add,
      Nat.mod_eq_of_lt (by omega : hi.toNat + c1.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hcNoOvf]
  change s2.toNat + (hi + c1 + c2).toNat * 2 ^ 64 = tj.toNat + ai.toNat * bj.toNat + c.toNat
  rw [hcarryEq]; exact hsum

private theorem ciosMulAddLoop_spec :
    ∀ (ts bs : List UInt64) (ai c : UInt64), ts.length = bs.length →
      let r := ciosMulAddLoop ts bs ai c
      r.1.length = ts.length ∧
      evalLimbs r.1 + r.2.toNat * (2 ^ 64) ^ ts.length =
        evalLimbs ts + ai.toNat * evalLimbs bs + c.toNat
  | [], [], _, c, _ => by simp [ciosMulAddLoop, evalLimbs]
  | tj :: ts, bj :: bs, ai, c, hlen => by
    have hlen' : ts.length = bs.length := Nat.succ.inj hlen
    have hstep := u64_mac_step tj ai bj c
    dsimp only at hstep
    let lo := (mul64Split ai bj).1
    let hi := (mul64Split ai bj).2
    let s1 := tj + lo
    let c1 : UInt64 := if s1 < tj then 1 else 0
    let s2 := s1 + c
    let c2 : UInt64 := if s2 < s1 then 1 else 0
    have ih := ciosMulAddLoop_spec ts bs ai (hi + c1 + c2) hlen'
    unfold ciosMulAddLoop
    rcases hrec : ciosMulAddLoop ts bs ai (hi + c1 + c2) with ⟨rest, cout⟩
    rw [hrec] at ih
    dsimp only; rw [hrec]
    rcases ih with ⟨hl, heq⟩
    dsimp only at hl heq
    refine ⟨by simp only [List.length_cons, hl], ?_⟩
    simp only [evalLimbs, List.length_cons]; rw [Nat.pow_succ (2 ^ 64) ts.length]
    have hm := congrArg (2 ^ 64 * ·) heq
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_comm (2 ^ 64) cout.toNat, Nat.mul_assoc cout.toNat,
      Nat.mul_comm (2 ^ 64) ((2 ^ 64) ^ ts.length),
      Nat.mul_comm (2 ^ 64) (hi + c1 + c2).toNat] at hm
    have hdistrib : ai.toNat * (bj.toNat + 2 ^ 64 * evalLimbs bs) =
        ai.toNat * bj.toNat + 2 ^ 64 * (ai.toNat * evalLimbs bs) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm ai.toNat (2 ^ 64), Nat.mul_assoc]
    have hstep' : s2.toNat + (hi + c1 + c2).toNat * 2 ^ 64 =
        tj.toNat + ai.toNat * bj.toNat + c.toNat := hstep
    change s2.toNat + 2 ^ 64 * evalLimbs rest + cout.toNat * ((2 ^ 64) ^ ts.length * 2 ^ 64) =
      tj.toNat + 2 ^ 64 * evalLimbs ts + ai.toNat * (bj.toNat + 2 ^ 64 * evalLimbs bs) + c.toNat
    rw [hdistrib]; omega

private theorem ciosRedLoop_eq_mulAddLoop (ts ns : List UInt64) (m c : UInt64) :
    ciosRedLoop ts ns m c = ciosMulAddLoop ts ns m c := by
  induction ts generalizing ns c with
  | nil => cases ns <;> rfl
  | cons t ts ih =>
    cases ns with
    | nil => rfl
    | cons n ns => simp only [ciosRedLoop, ciosMulAddLoop, ih]

private theorem evalLimbs_split_top2 (t : List UInt64) (k : Nat) (ht : t.length = k + 2) :
    evalLimbs t = evalLimbs (t.take k) +
      (2 ^ 64) ^ k * (t.getD k 0).toNat + (2 ^ 64) ^ (k + 1) * (t.getD (k + 1) 0).toNat := by
  have h1 := evalLimbs_take_succ t k
  have h2 := evalLimbs_take_succ t (k + 1)
  have hfull : t.take (k + 2) = t := List.take_of_length_le (by omega)
  rw [hfull] at h2; omega

private theorem ciosMulAdd_spec (t b : List UInt64) (ai : UInt64)
    (ht : t.length = b.length + 2) (htop : t.getD (b.length + 1) 0 = 0) :
    let t1 := ciosMulAdd t b ai
    t1.length = b.length + 2 ∧
    t1.getD (b.length + 1) 0 ≤ 1 ∧
    evalLimbs t1 = evalLimbs t + ai.toNat * evalLimbs b := by
  let k := b.length
  dsimp only [ciosMulAdd]
  have htake : (t.take k).length = k := List.length_take_of_le (by omega)
  have hloop := ciosMulAddLoop_spec (t.take k) b ai 0 htake
  rcases hpair : ciosMulAddLoop (t.take k) b ai 0 with ⟨low, c⟩
  rw [hpair, htake] at hloop
  rcases hloop with ⟨hl, heq⟩
  simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at heq
  let tk := t.getD k 0
  let sk := tk + c
  let ck : UInt64 := if sk < tk then 1 else 0
  have hsk : sk.toNat + ck.toNat * 2 ^ 64 = tk.toNat + c.toNat := u64_add_carry tk c
  have htk1_val : (t.getD (k + 1) 0 + ck).toNat = ck.toNat := by
    rw [htop, UInt64.zero_add]
  have hckLe : ck ≤ 1 := by
    dsimp only [ck]; split <;> decide
  have hlenOut : (low ++ [sk, t.getD (k + 1) 0 + ck]).length = k + 2 := by
    rw [List.length_append, hl]; rfl
  have htopOut : (low ++ [sk, t.getD (k + 1) 0 + ck]).getD (k + 1) 0 ≤ 1 := by
    have hle : low.length ≤ k + 1 := by rw [hl]; exact Nat.le_succ k
    rw [List.getD, List.getElem?_append_right hle, hl, show k + 1 - k = 1 from by omega]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [show t.getD (k + 1) 0 = 0 from htop, UInt64.zero_add]; exact hckLe
  refine ⟨hlenOut, htopOut, ?_⟩
  rw [evalLimbs_append, hl, evalLimbs_split_top2 t k ht, show t.getD (k + 1) 0 = 0 from htop]
  simp only [evalLimbs, show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero,
    UInt64.zero_add]
  have hm := congrArg ((2 ^ 64) ^ k * ·) hsk
  rw [Nat.mul_add, Nat.mul_add] at hm
  have hcomm : (2 ^ 64) ^ k * (ck.toNat * 2 ^ 64) = (2 ^ 64) ^ k * (2 ^ 64 * ck.toNat) := by
    rw [Nat.mul_comm ck.toNat (2 ^ 64)]
  have hcommC : c.toNat * (2 ^ 64) ^ k = (2 ^ 64) ^ k * c.toNat := Nat.mul_comm _ _
  have hcommK : (2 ^ 64) ^ k * (sk.toNat + 2 ^ 64 * ck.toNat) =
      (2 ^ 64) ^ k * sk.toNat + (2 ^ 64) ^ k * (2 ^ 64 * ck.toNat) := Nat.mul_add _ _ _
  change evalLimbs low + (2 ^ 64) ^ k * (sk.toNat + 2 ^ 64 * ck.toNat) =
    evalLimbs (t.take k) + (2 ^ 64) ^ k * tk.toNat + ai.toNat * evalLimbs b
  omega

private theorem ciosReduceStep_spec (t n : List UInt64) (n0 : UInt64)
    (hk : 0 < n.length) (ht : t.length = n.length + 2)
    (hn0 : (n0.toNat * (n.getD 0 0).toNat + 1) % 2 ^ 64 = 0)
    (hbound : evalLimbs t + (2 ^ 64 - 1) * evalLimbs n < 2 * 2 ^ 64 * (2 ^ 64) ^ n.length) :
    let t2 := ciosReduceStep t n n0
    let m := (t.getD 0 0 * n0).toNat
    t2.length = n.length + 2 ∧
    t2.getD (n.length + 1) 0 = 0 ∧
    2 ^ 64 * evalLimbs t2 = evalLimbs t + m * evalLimbs n := by
  let k := n.length
  dsimp only [ciosReduceStep]
  rw [ciosRedLoop_eq_mulAddLoop]
  let t0 := t.getD 0 0
  let m := t0 * n0
  let n_0 := n.getD 0 0
  let lo0 := (mul64Split m n_0).1
  let hi0 := (mul64Split m n_0).2
  let s0 := t0 + lo0
  let c0 : UInt64 := if s0 < t0 then 1 else 0
  -- Key Montgomery cancellation: s0 == 0!
  have hs0_zero : s0.toNat = 0 := by
    have hmul0 := mul64Split_spec m n_0
    have hloMod : lo0.toNat = (m.toNat * n_0.toNat) % 2 ^ 64 := by
      have hloLt : lo0.toNat < 2 ^ 64 := lo0.toBitVec.isLt
      have := congrArg (· % 2 ^ 64) hmul0
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hloLt] using this
    have hmMod : (t0.toNat + m.toNat * n_0.toNat) % 2 ^ 64 = 0 := by
      have hmEq : m.toNat = (t0.toNat * n0.toNat) % 2 ^ 64 := UInt64.toNat_mul t0 n0
      calc (t0.toNat + m.toNat * n_0.toNat) % 2 ^ 64
          = (t0.toNat + (t0.toNat * n0.toNat) * n_0.toNat) % 2 ^ 64 := by
            rw [hmEq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        _ = (t0.toNat * (n0.toNat * n_0.toNat + 1)) % 2 ^ 64 := by
            congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.add_comm]
        _ = 0 := by rw [Nat.mul_mod, hn0, Nat.mul_zero, Nat.zero_mod]
    change (t0 + lo0).toNat = 0
    rw [UInt64.toNat_add, hloMod, Nat.add_mod_mod]
    exact hmMod
  have hstep0 : (hi0 + c0).toNat * 2 ^ 64 = t0.toNat + m.toNat * n_0.toNat := by
    have hadd0 : s0.toNat + c0.toNat * 2 ^ 64 = t0.toNat + lo0.toNat := u64_add_carry t0 lo0
    have hmul0 : lo0.toNat + hi0.toNat * 2 ^ 64 = m.toNat * n_0.toNat := mul64Split_spec m n_0
    have hsum : (hi0.toNat + c0.toNat) * 2 ^ 64 = t0.toNat + m.toNat * n_0.toNat := by
      rw [hs0_zero, Nat.zero_add] at hadd0
      rw [← hmul0]
      exact red0_combine (2 ^ 64) hi0.toNat c0.toNat t0.toNat lo0.toNat hadd0
    have hmax : t0.toNat + m.toNat * n_0.toNat < 2 ^ 64 * 2 ^ 64 := by
      have h0 := u64_mac_bound t0.toNat m.toNat n_0.toNat 0 t0.toBitVec.isLt m.toBitVec.isLt
        n_0.toBitVec.isLt (by decide)
      simpa only [Nat.add_zero] using h0
    have hnoOvf : hi0.toNat + c0.toNat < 2 ^ 64 :=
      Nat.lt_of_mul_lt_mul_right (hsum.symm ▸ hmax)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hnoOvf]; exact hsum
  have hlenDrop : ((t.drop 1).take (k - 1)).length = (n.drop 1).length := by
    rw [List.length_take_of_le (by simp [ht]; omega), List.length_drop]
  have hloopM := ciosMulAddLoop_spec ((t.drop 1).take (k - 1)) (n.drop 1) m (hi0 + c0) hlenDrop
  rcases hpairM : ciosMulAddLoop ((t.drop 1).take (k - 1)) (n.drop 1) m (hi0 + c0) with ⟨mid, c⟩
  rw [hpairM, List.length_take_of_le (by simp [ht]; omega)] at hloopM
  rcases hloopM with ⟨hlMid, heqMid⟩
  let tk := t.getD k 0
  let sk := tk + c
  let ck : UInt64 := if sk < tk then 1 else 0
  have hsk : sk.toNat + ck.toNat * 2 ^ 64 = tk.toNat + c.toNat := u64_add_carry tk c
  -- Relate evalLimbs t and evalLimbs n to their head + tail
  have htCons : evalLimbs (t.take k) = t0.toNat + 2 ^ 64 * evalLimbs ((t.drop 1).take (k - 1)) := by
    cases t with
    | nil => simp at ht
    | cons x xs =>
      cases hkEq : k with
      | zero => omega
      | succ k' =>
        simp only [t0, List.getD, List.getElem?_cons_zero, Option.getD_some,
          List.take_succ_cons, List.drop_succ_cons, List.drop_zero, evalLimbs,
          Nat.add_sub_cancel]
  have hnCons : evalLimbs n = n_0.toNat + 2 ^ 64 * evalLimbs (n.drop 1) := by
    cases n with
    | nil => simp at hk
    | cons x xs => simp [n_0, evalLimbs]
  -- Total algebraic identity BEFORE proving tk1 + ck doesn't overflow u64
  have htot : 2 ^ 64 * (evalLimbs mid + (2 ^ 64) ^ (k - 1) * sk.toNat +
      (2 ^ 64) ^ k * ((t.getD (k + 1) 0).toNat + ck.toNat)) =
      evalLimbs t + m.toNat * evalLimbs n := by
    rw [evalLimbs_split_top2 t k ht, htCons, hnCons]
    have hpowK : (2 ^ 64) ^ k = 2 ^ 64 * (2 ^ 64) ^ (k - 1) := by
      cases hkEq : k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ (2 ^ 64) k', Nat.mul_comm]
    have hpowK1 : (2 ^ 64) ^ (k + 1) = 2 ^ 64 * (2 ^ 64) ^ k := by
      rw [Nat.pow_succ (2 ^ 64) k, Nat.mul_comm]
    have h1 := congrArg (2 ^ 64 * ·) heqMid
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h1
    have h2 : 2 ^ 64 * ((hi0 + c0).toNat) = t0.toNat + m.toNat * n_0.toNat := by
      rw [Nat.mul_comm]; exact hstep0
    have h3 : 2 ^ 64 * (m.toNat * evalLimbs (n.drop 1)) =
        m.toNat * (2 ^ 64 * evalLimbs (n.drop 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 64) m.toNat, Nat.mul_assoc]
    have h4 := congrArg ((2 ^ 64) ^ k * ·) hsk
    rw [Nat.mul_add, Nat.mul_add] at h4
    have h5 : (2 ^ 64) ^ k * (ck.toNat * 2 ^ 64) = 2 ^ 64 * ((2 ^ 64) ^ k * ck.toNat) := by
      rw [Nat.mul_comm ck.toNat (2 ^ 64), ← Nat.mul_assoc,
        Nat.mul_comm ((2 ^ 64) ^ k) (2 ^ 64), Nat.mul_assoc]
    have h6 : 2 ^ 64 * ((2 ^ 64) ^ (k - 1) * sk.toNat) = (2 ^ 64) ^ k * sk.toNat := by
      rw [← Nat.mul_assoc, ← hpowK]
    have h7 : 2 ^ 64 * (c.toNat * (2 ^ 64) ^ (k - 1)) = (2 ^ 64) ^ k * c.toNat := by
      rw [Nat.mul_comm c.toNat, ← Nat.mul_assoc, ← hpowK]
    have h8 : 2 ^ 64 * ((2 ^ 64) ^ k * ((t.getD (k + 1) 0).toNat + ck.toNat)) =
        2 ^ 64 * ((2 ^ 64) ^ k * (t.getD (k + 1) 0).toNat) +
        2 ^ 64 * ((2 ^ 64) ^ k * ck.toNat) := by
      rw [Nat.mul_add, Nat.mul_add]
    have h9 : (2 ^ 64) ^ k * (t.getD (k + 1) 0).toNat * 2 ^ 64 =
        2 ^ 64 * ((2 ^ 64) ^ k * (t.getD (k + 1) 0).toNat) := Nat.mul_comm _ _
    rw [Nat.mul_add, Nat.mul_add, h6, h8, hpowK1, Nat.mul_add m.toNat, Nat.mul_assoc (2 ^ 64)]
    have hcommC : c.toNat * (2 ^ 64) ^ (k - 1) = (2 ^ 64) ^ (k - 1) * c.toNat := Nat.mul_comm _ _
    change 2 ^ 64 * evalLimbs mid + (2 ^ 64) ^ k * sk.toNat +
        (2 ^ 64 * ((2 ^ 64) ^ k * (t.getD (k + 1) 0).toNat) +
          2 ^ 64 * ((2 ^ 64) ^ k * ck.toNat)) =
      t0.toNat + 2 ^ 64 * evalLimbs ((t.drop 1).take (k - 1)) + (2 ^ 64) ^ k * tk.toNat +
        2 ^ 64 * ((2 ^ 64) ^ k * (t.getD (k + 1) 0).toNat) +
        (m.toNat * n_0.toNat + m.toNat * (2 ^ 64 * evalLimbs (n.drop 1)))
    have h1' : 2 ^ 64 * evalLimbs mid + 2 ^ 64 * (c.toNat * (2 ^ 64) ^ (k - 1)) =
        2 ^ 64 * evalLimbs ((t.drop 1).take (k - 1)) +
        2 ^ 64 * (m.toNat * evalLimbs (n.drop 1)) + 2 ^ 64 * (hi0 + c0).toNat := h1
    omega
  have hmLe : m.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt m.toBitVec.isLt
  have hsumLt : evalLimbs t + m.toNat * evalLimbs n < 2 * 2 ^ 64 * (2 ^ 64) ^ k := by
    have hm := Nat.mul_le_mul_right (evalLimbs n) hmLe
    have hbd : evalLimbs t + (2 ^ 64 - 1) * evalLimbs n < 2 * 2 ^ 64 * (2 ^ 64) ^ k := hbound
    omega
  have htk1NoOvf : (t.getD (k + 1) 0).toNat + ck.toNat < 2 ^ 64 := by
    have h1 : 2 ^ 64 * ((2 ^ 64) ^ k * ((t.getD (k + 1) 0).toNat + ck.toNat)) <
        2 * 2 ^ 64 * (2 ^ 64) ^ k := by
      rw [Nat.mul_add, Nat.mul_add] at htot; omega
    have hlt2 : (t.getD (k + 1) 0).toNat + ck.toNat < 2 := by
      by_cases hlt' : (t.getD (k + 1) 0).toNat + ck.toNat < 2
      · exact hlt'
      · exfalso
        have hge' := Nat.le_of_not_lt hlt'
        have hmul : 2 * (2 ^ 64 * (2 ^ 64) ^ k) ≤
            ((t.getD (k + 1) 0).toNat + ck.toNat) * (2 ^ 64 * (2 ^ 64) ^ k) :=
          Nat.mul_le_mul_right _ hge'
        have hcomm : 2 ^ 64 * ((2 ^ 64) ^ k * ((t.getD (k + 1) 0).toNat + ck.toNat)) =
            ((t.getD (k + 1) 0).toNat + ck.toNat) * (2 ^ 64 * (2 ^ 64) ^ k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm]
        rw [Nat.mul_assoc 2] at h1
        omega
    omega
  have htk1Eq : (t.getD (k + 1) 0 + ck).toNat = (t.getD (k + 1) 0).toNat + ck.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt htk1NoOvf]
  have hlenOut : (mid ++ [sk, t.getD (k + 1) 0 + ck, 0]).length = k + 2 := by
    rw [List.length_append, hlMid]; change k - 1 + 3 = k + 2; omega
  have htopZero : (mid ++ [sk, t.getD (k + 1) 0 + ck, 0]).getD (k + 1) 0 = 0 := by
    have hle : mid.length ≤ k + 1 := by rw [hlMid]; omega
    rw [List.getD, List.getElem?_append_right hle, hlMid,
      show k + 1 - (k - 1) = 2 from by omega]; rfl
  refine ⟨hlenOut, htopZero, ?_⟩
  rw [evalLimbs_append, hlMid]
  simp only [evalLimbs, show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  rw [htk1Eq]
  have hpowK : (2 ^ 64) ^ (k - 1) * (2 ^ 64 * ((t.getD (k + 1) 0).toNat + ck.toNat)) =
      (2 ^ 64) ^ k * ((t.getD (k + 1) 0).toNat + ck.toNat) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ (2 ^ 64) (k - 1), show (k - 1).succ = k by omega]
  rw [Nat.mul_add ((2 ^ 64) ^ (k - 1)), hpowK, ← Nat.add_assoc]; exact htot

private theorem mul_shift_distrib (B x y z : Nat) :
    (x + y * z) * B = B * x + (B * y) * z := by
  rw [Nat.add_mul, Nat.mul_comm x B, Nat.mul_comm (y * z) B, Nat.mul_assoc]

private theorem montMulLoop_spec (b n : List UInt64) (n0 : UInt64)
    (hk : 0 < n.length) (hbLen : b.length = n.length)
    (hn0 : (n0.toNat * (n.getD 0 0).toNat + 1) % 2 ^ 64 = 0)
    (hbLt : evalLimbs b < evalLimbs n) :
    ∀ (as t : List UInt64),
      t.length = n.length + 2 → t.getD (n.length + 1) 0 = 0 →
      evalLimbs t < 2 * evalLimbs n →
      let tf := montMulLoop b n n0 as t
      tf.length = n.length + 2 ∧
      tf.getD (n.length + 1) 0 = 0 ∧
      evalLimbs tf < 2 * evalLimbs n ∧
      (evalLimbs tf * (2 ^ 64) ^ as.length) % evalLimbs n =
        (evalLimbs t + evalLimbs as * evalLimbs b) % evalLimbs n
  | [], t, htLen, htTop, htLt => by
    simp only [montMulLoop, evalLimbs, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.zero_mul,
      Nat.add_zero]
    exact ⟨htLen, htTop, htLt, trivial⟩
  | ai :: rest, t, htLen, htTop, htLt => by
    dsimp only [montMulLoop]
    have htLenB : t.length = b.length + 2 := hbLen ▸ htLen
    have htTopB : t.getD (b.length + 1) 0 = 0 := hbLen ▸ htTop
    obtain ⟨h1Len, _, h1Eq⟩ := ciosMulAdd_spec t b ai htLenB htTopB
    let t1 := ciosMulAdd t b ai
    have hnLtR : evalLimbs n < (2 ^ 64) ^ n.length := evalLimbs_lt n
    have haiLe : ai.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt ai.toBitVec.isLt
    have ht1Bound : evalLimbs t1 + (2 ^ 64 - 1) * evalLimbs n <
        2 * 2 ^ 64 * (2 ^ 64) ^ n.length := by
      have hm1 : ai.toNat * evalLimbs b ≤ (2 ^ 64 - 1) * evalLimbs n :=
        Nat.mul_le_mul haiLe (Nat.le_of_lt hbLt)
      have hm2 : 2 * 2 ^ 64 * evalLimbs n < 2 * 2 ^ 64 * (2 ^ 64) ^ n.length :=
        Nat.mul_lt_mul_of_pos_left hnLtR (by decide)
      have hsub : (2 ^ 64 - 1) * evalLimbs n + evalLimbs n = 2 ^ 64 * evalLimbs n :=
        (Nat.succ_mul (2 ^ 64 - 1) (evalLimbs n)).symm
      have h2m : 2 * evalLimbs n + (2 ^ 64 - 1) * evalLimbs n + (2 ^ 64 - 1) * evalLimbs n =
          2 * 2 ^ 64 * evalLimbs n := by
        rw [Nat.mul_assoc 2 (2 ^ 64)]; omega
      have h1Eq' : evalLimbs t1 = evalLimbs t + ai.toNat * evalLimbs b := h1Eq
      omega
    obtain ⟨h2Len, h2Top, h2Eq⟩ :=
      ciosReduceStep_spec t1 n n0 hk (hbLen ▸ h1Len) hn0 ht1Bound
    let t2 := ciosReduceStep t1 n n0
    have ht2Lt : evalLimbs t2 < 2 * evalLimbs n := by
      have hmLe : (t1.getD 0 0 * n0).toNat ≤ 2 ^ 64 - 1 :=
        Nat.le_sub_one_of_lt (t1.getD 0 0 * n0).toBitVec.isLt
      have hm1 : ai.toNat * evalLimbs b ≤ (2 ^ 64 - 1) * evalLimbs n :=
        Nat.mul_le_mul haiLe (Nat.le_of_lt hbLt)
      have hm2 : (t1.getD 0 0 * n0).toNat * evalLimbs n ≤ (2 ^ 64 - 1) * evalLimbs n :=
        Nat.mul_le_mul_right _ hmLe
      have hsub : (2 ^ 64 - 1) * evalLimbs n + evalLimbs n = 2 ^ 64 * evalLimbs n :=
        (Nat.succ_mul (2 ^ 64 - 1) (evalLimbs n)).symm
      have h2m : 2 * evalLimbs n + (2 ^ 64 - 1) * evalLimbs n + (2 ^ 64 - 1) * evalLimbs n =
          2 ^ 64 * (2 * evalLimbs n) := by
        rw [Nat.mul_left_comm (2 ^ 64) 2]; omega
      have h1Eq' : evalLimbs t1 = evalLimbs t + ai.toNat * evalLimbs b := h1Eq
      have h2Eq' : 2 ^ 64 * evalLimbs t2 = evalLimbs t1 + (t1.getD 0 0 * n0).toNat * evalLimbs n :=
        h2Eq
      have htot : 2 ^ 64 * evalLimbs t2 < 2 ^ 64 * (2 * evalLimbs n) := by omega
      exact Nat.lt_of_mul_lt_mul_left htot
    obtain ⟨hfLen, hfTop, hfLt, hfCong⟩ :=
      montMulLoop_spec b n n0 hk hbLen hn0 hbLt rest t2 h2Len h2Top ht2Lt
    refine ⟨hfLen, hfTop, hfLt, ?_⟩
    let tf := montMulLoop b n n0 rest t2
    have hstepMod : (2 ^ 64 * evalLimbs t2) % evalLimbs n =
        (evalLimbs t + ai.toNat * evalLimbs b) % evalLimbs n := by
      have h1Eq' : evalLimbs t1 = evalLimbs t + ai.toNat * evalLimbs b := h1Eq
      have h2Eq' : 2 ^ 64 * evalLimbs t2 = evalLimbs t1 + (t1.getD 0 0 * n0).toNat * evalLimbs n :=
        h2Eq
      rw [h2Eq', h1Eq', Nat.add_mul_mod_self_right]
    simp only [List.length_cons, evalLimbs]; rw [Nat.pow_succ (2 ^ 64) rest.length]
    change (evalLimbs tf * ((2 ^ 64) ^ rest.length * 2 ^ 64)) % evalLimbs n =
      (evalLimbs t + (ai.toNat + 2 ^ 64 * evalLimbs rest) * evalLimbs b) % evalLimbs n
    calc (evalLimbs tf * ((2 ^ 64) ^ rest.length * 2 ^ 64)) % evalLimbs n
        = ((evalLimbs tf * (2 ^ 64) ^ rest.length) * 2 ^ 64) % evalLimbs n := by
          rw [Nat.mul_assoc]
      _ = ((evalLimbs t2 + evalLimbs rest * evalLimbs b) * 2 ^ 64) % evalLimbs n := by
          rw [Nat.mul_mod, hfCong, ← Nat.mul_mod]
      _ = (2 ^ 64 * evalLimbs t2 + (2 ^ 64 * evalLimbs rest) * evalLimbs b) % evalLimbs n :=
          congrArg (· % evalLimbs n) (mul_shift_distrib (2 ^ 64) _ _ _)
      _ = (evalLimbs t + ai.toNat * evalLimbs b +
            (2 ^ 64 * evalLimbs rest) * evalLimbs b) % evalLimbs n := by
          rw [Nat.add_mod, hstepMod, ← Nat.add_mod]
      _ = (evalLimbs t + (ai.toNat + 2 ^ 64 * evalLimbs rest) * evalLimbs b) % evalLimbs n := by
          congr 1; rw [Nat.add_mul, Nat.add_assoc]

/-- Parametric CIOS Montgomery multiplication soundness (`k = n.length` arbitrary `> 0`):
returns canonical `out < n` satisfying `out * 2^(64*k) ≡ a * b (mod n)`. -/
public theorem montMulLimbs_spec (a b n : List UInt64) (n0 : UInt64)
    (hk : 0 < n.length) (haLen : a.length = n.length) (hbLen : b.length = n.length)
    (hn0 : (n0.toNat * (n.getD 0 0).toNat + 1) % 2 ^ 64 = 0)
    (_haLt : evalLimbs a < evalLimbs n) (hbLt : evalLimbs b < evalLimbs n) :
    let out := montMulLimbs a b n n0
    out.length = n.length ∧
    evalLimbs out < evalLimbs n ∧
    (evalLimbs out * 2 ^ (64 * n.length)) % evalLimbs n =
      (evalLimbs a * evalLimbs b) % evalLimbs n := by
  dsimp only [montMulLimbs]
  let k := n.length
  let t0 := List.replicate (k + 2) (0 : UInt64)
  have ht0Len : t0.length = k + 2 := List.length_replicate
  have ht0Top : t0.getD (k + 1) 0 = 0 := by
    simp [t0, List.getD]
  have ht0Val : evalLimbs t0 = 0 := evalLimbs_replicate_zero (k + 2)
  have hnPos : 0 < evalLimbs n := by omega
  obtain ⟨hfLen, hfTop, hfLt, hfCong⟩ :=
    montMulLoop_spec b n n0 hk hbLen hn0 hbLt a t0 ht0Len ht0Top (by omega)
  rw [ht0Val, Nat.zero_add, haLen] at hfCong
  let tf := montMulLoop b n n0 a t0
  let tLow := tf.take k
  let tk := tf.getD k 0
  have htfSplit : evalLimbs tf = evalLimbs tLow + (2 ^ 64) ^ k * tk.toNat := by
    have h := evalLimbs_split_top2 tf k hfLen
    rw [hfTop, show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at h
    exact h
  have hlowLen : tLow.length = k :=
    List.length_take_of_le (by rw [hfLen]; exact Nat.le_add_right k 2)
  have hlowLtR : evalLimbs tLow < (2 ^ 64) ^ k := by rw [← hlowLen]; exact evalLimbs_lt tLow
  have hnLtR : evalLimbs n < (2 ^ 64) ^ k := evalLimbs_lt n
  have hpowEq : (2 ^ 64) ^ k = 2 ^ (64 * k) := (Nat.pow_mul 2 64 k).symm
  have htkLe1 : tk.toNat ≤ 1 := by
    by_cases hle1 : tk.toNat ≤ 1
    · exact hle1
    · exfalso
      have hge' : 2 ≤ tk.toNat := by omega
      have hmul : 2 * (2 ^ 64) ^ k ≤ (2 ^ 64) ^ k * tk.toNat := by
        rw [Nat.mul_comm ((2 ^ 64) ^ k)]; exact Nat.mul_le_mul_right _ hge'
      have htfLt' : evalLimbs tf < 2 * evalLimbs n := hfLt
      omega
  change (if (tk != 0 || limbsGe tLow n) = true then (limbsSubRaw tLow n).1 else tLow).length = k ∧
    evalLimbs (if (tk != 0 || limbsGe tLow n) = true then (limbsSubRaw tLow n).1 else tLow) <
      evalLimbs n ∧
    (evalLimbs (if (tk != 0 || limbsGe tLow n) = true then (limbsSubRaw tLow n).1 else tLow) *
      2 ^ (64 * k)) % evalLimbs n = (evalLimbs a * evalLimbs b) % evalLimbs n
  by_cases hcond : (tk != 0 || limbsGe tLow n) = true
  · simp only [hcond, ↓reduceIte]
    have htfGe : evalLimbs n ≤ evalLimbs tf := by
      simp only [Bool.or_eq_true, bne_iff_ne, limbsGe_iff] at hcond
      rcases hcond with htkNe | hge
      · have htk1 : tk.toNat = 1 := by
          have : tk.toNat ≠ 0 := fun h => htkNe (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          omega
        rw [htfSplit, htk1, Nat.mul_one]; omega
      · omega
    obtain ⟨hdl, hbw, hsub⟩ := limbsSubRaw_spec tLow n hlowLen
    have hdLtR : evalLimbs (limbsSubRaw tLow n).1 < (2 ^ 64) ^ k := by
      rw [← hlowLen, ← hdl]; exact evalLimbs_lt _
    have hbwEq : (limbsSubRaw tLow n).2.toNat = tk.toNat := by
      have htfLt' : evalLimbs tf < 2 * evalLimbs n := hfLt
      rcases hbw with hbw0 | hbw1
      · rw [hbw0, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hsub
        by_cases htk0 : tk.toNat = 0
        · rw [hbw0, htk0]; rfl
        · have htk1 : tk.toNat = 1 := by omega
          rw [htk1, Nat.mul_one] at htfSplit; omega
      · rw [hbw1, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul, hlowLen] at hsub
        by_cases htk0 : tk.toNat = 0
        · rw [htk0, Nat.mul_zero, Nat.add_zero] at htfSplit; omega
        · have htk1 : tk.toNat = 1 := by omega
          rw [hbw1, htk1]; rfl
    have hdEq : evalLimbs (limbsSubRaw tLow n).1 = evalLimbs tf - evalLimbs n := by
      rw [hbwEq, hlowLen] at hsub
      have hcomm : tk.toNat * (2 ^ 64) ^ k = (2 ^ 64) ^ k * tk.toNat := Nat.mul_comm _ _
      omega
    have htfLt' : evalLimbs tf < 2 * evalLimbs n := hfLt
    refine ⟨hdl.trans hlowLen, by omega, ?_⟩
    rw [hdEq, ← hpowEq]
    have hmodEq : (evalLimbs tf - evalLimbs n) % evalLimbs n = evalLimbs tf % evalLimbs n :=
      (Nat.mod_eq_sub_mod htfGe).symm
    rw [Nat.mul_mod, hmodEq, ← Nat.mul_mod]
    exact hfCong
  · have hcondF : (tk != 0 || limbsGe tLow n) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, bne_iff_ne, limbsGe_iff, not_or] at hcond
    rcases hcond with ⟨htk0, hltLow⟩
    have htkEq0 : tk = 0 := Classical.not_not.mp htk0
    have hltLow' : evalLimbs tLow < evalLimbs n := Nat.lt_of_not_le hltLow
    rw [htkEq0, show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at htfSplit
    refine ⟨hlowLen, hltLow', ?_⟩
    rw [← htfSplit, ← hpowEq]
    exact hfCong

/-! ## 5. Modular Exponentiation: `rsaModExp` & `montModExp` -/

private theorem rsaModExpAux_spec :
    ∀ (fuel base exp mod acc : Nat), 1 < mod → acc < mod → exp < fuel →
      rsaModExpAux fuel base exp mod acc = (acc * base ^ exp) % mod
  | 0, _, exp, _, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, base, exp, mod, acc, hmod, hacc, hlt => by
    dsimp only [rsaModExpAux]
    by_cases he : exp = 0
    · subst he; simp [Nat.mod_eq_of_lt hacc]
    · have hne : (exp == 0) = false := beq_eq_false_iff_ne.mpr he
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hhalf : exp / 2 < fuel := by omega
      have hdiv : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      have hsq : ((base * base) % mod) ^ (exp / 2) % mod = (base ^ (2 * (exp / 2))) % mod := by
        rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have hacc' : (acc * base) % mod < mod := Nat.mod_lt _ (by omega)
        rw [rsaModExpAux_spec fuel ((base * base) % mod) (exp / 2) mod ((acc * base) % mod)
          hmod hacc' hhalf]
        rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod, Nat.mul_assoc]
        have hpow : base * base ^ (2 * (exp / 2)) = base ^ exp := by
          rw [← Nat.pow_succ', show (2 * (exp / 2)).succ = exp by omega]
        rw [hpow]
      · have hev : exp % 2 = 0 := by omega
        have hne1 : (exp % 2 == 1) = false := by rw [hev]; rfl
        simp only [hne1, Bool.false_eq_true, ↓reduceIte]
        rw [rsaModExpAux_spec fuel ((base * base) % mod) (exp / 2) mod acc hmod hacc hhalf]
        rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
        have hpow : base ^ (2 * (exp / 2)) = base ^ exp := by
          rw [show 2 * (exp / 2) = exp by omega]
        rw [hpow]

/-- Exact soundness of binary modular exponentiation `rsaModExp`. -/
public theorem rsaModExp_eq_pow_mod (base exp mod : Nat) (hmod : 1 < mod) :
    rsaModExp base exp mod = (base ^ exp) % mod := by
  dsimp only [rsaModExp]
  have hnot : ¬ (mod ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  rw [rsaModExpAux_spec (exp + 1) (base % mod) exp mod 1 hmod hmod (Nat.lt_succ_self _),
    Nat.one_mul, ← Nat.pow_mod]

private theorem coprime_two_pow_of_odd {m : Nat} (e : Nat) (hodd : m % 2 = 1) :
    Nat.Coprime (2 ^ e) m := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hodd]
  rfl

private theorem dvd_sub_of_mod_eq {a b m : Nat} (hle : b ≤ a) (h : a % m = b % m) :
    m ∣ (a - b) := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hq : b / m ≤ a / m := Nat.div_le_div_right hle
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub]; omega

private theorem mod_eq_of_dvd_sub {a b m : Nat} (hle : b ≤ a) (h : m ∣ (a - b)) :
    a % m = b % m := by
  obtain ⟨k, hk⟩ := h
  have ha : a = b + m * k := by omega
  rw [ha, Nat.add_mul_mod_self_left]

private theorem mod_eq_of_mul_coprime {a b r m : Nat} (hcop : Nat.Coprime r m)
    (h : (a * r) % m = (b * r) % m) : a % m = b % m := by
  by_cases hab : b ≤ a
  · have hge : b * r ≤ a * r := Nat.mul_le_mul_right r hab
    have hdvd : m ∣ (a - b) * r := by
      rw [Nat.sub_mul]; exact dvd_sub_of_mod_eq hge h
    have hd : m ∣ a - b := (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm) hdvd
    exact mod_eq_of_dvd_sub hab hd
  · have hle : a ≤ b := Nat.le_of_not_le hab
    have hge : a * r ≤ b * r := Nat.mul_le_mul_right r hle
    have hdvd : m ∣ (b - a) * r := by
      rw [Nat.sub_mul]; exact dvd_sub_of_mod_eq hge h.symm
    have hd : m ∣ b - a := (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm) hdvd
    exact (mod_eq_of_dvd_sub hle hd).symm

private theorem montMulLimbs_montDomain {a b n : List UInt64} {n0 : UInt64} {xa xb : Nat}
    (hk : 0 < n.length) (haLen : a.length = n.length) (hbLen : b.length = n.length)
    (hodd : evalLimbs n % 2 = 1)
    (hn0 : (n0.toNat * (n.getD 0 0).toNat + 1) % 2 ^ 64 = 0)
    (haLt : evalLimbs a < evalLimbs n) (hbLt : evalLimbs b < evalLimbs n)
    (haRep : evalLimbs a = (xa * 2 ^ (64 * n.length)) % evalLimbs n)
    (hbRep : evalLimbs b = (xb * 2 ^ (64 * n.length)) % evalLimbs n) :
    let out := montMulLimbs a b n n0
    out.length = n.length ∧
    evalLimbs out < evalLimbs n ∧
    evalLimbs out = (xa * xb * 2 ^ (64 * n.length)) % evalLimbs n := by
  obtain ⟨hl, hlt, hcong⟩ := montMulLimbs_spec a b n n0 hk haLen hbLen hn0 haLt hbLt
  refine ⟨hl, hlt, ?_⟩
  let R := 2 ^ (64 * n.length)
  let N := evalLimbs n
  have hcop : Nat.Coprime R N := coprime_two_pow_of_odd (64 * n.length) hodd
  have hrhs : (evalLimbs a * evalLimbs b) % N = ((xa * xb * R) * R) % N := by
    rw [haRep, hbRep, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    rw [Nat.mul_assoc xa R, Nat.mul_left_comm R xb R, ← Nat.mul_assoc xa xb, ← Nat.mul_assoc]
  rw [hrhs] at hcong
  have hmod := mod_eq_of_mul_coprime hcop hcong
  rwa [Nat.mod_eq_of_lt hlt] at hmod

private theorem evalLimbs_odd_iff (n : List UInt64) (hk : 0 < n.length) :
    evalLimbs n % 2 = (n.getD 0 0).toNat % 2 := by
  cases n with
  | nil => simp at hk
  | cons x xs =>
    simp only [evalLimbs, List.getD, List.getElem?_cons_zero, Option.getD_some]
    have h2 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    rw [h2, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem montSqrN_spec (n : List UInt64) (n0 : UInt64)
    (hk : 0 < n.length) (hodd : evalLimbs n % 2 = 1)
    (hn0 : (n0.toNat * (n.getD 0 0).toNat + 1) % 2 ^ 64 = 0) :
    ∀ (s : Nat) (acc : List UInt64) (x : Nat),
      acc.length = n.length → evalLimbs acc < evalLimbs n →
      evalLimbs acc = (x * 2 ^ (64 * n.length)) % evalLimbs n →
      let res := montSqrN n n0 s acc
      res.length = n.length ∧
      evalLimbs res < evalLimbs n ∧
      evalLimbs res = (x ^ (2 ^ s) * 2 ^ (64 * n.length)) % evalLimbs n
  | 0, acc, x, hl, hlt, hrep => by
    simp only [montSqrN, Nat.pow_zero, Nat.pow_one]
    exact ⟨hl, hlt, hrep⟩
  | s + 1, acc, x, hl, hlt, hrep => by
    dsimp only [montSqrN]
    obtain ⟨hl1, hlt1, hrep1⟩ :=
      montMulLimbs_montDomain hk hl hl hodd hn0 hlt hlt hrep hrep
    obtain ⟨hl2, hlt2, hrep2⟩ :=
      montSqrN_spec n n0 hk hodd hn0 s (montMulLimbs acc acc n n0) (x * x) hl1 hlt1 hrep1
    refine ⟨hl2, hlt2, ?_⟩
    rw [hrep2, ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ']

private theorem montExpBits_spec (baseM n : List UInt64) (n0 e : UInt64) (x : Nat)
    (hk : 0 < n.length) (hodd : evalLimbs n % 2 = 1)
    (hn0 : (n0.toNat * (n.getD 0 0).toNat + 1) % 2 ^ 64 = 0)
    (hbLen : baseM.length = n.length) (hbLt : evalLimbs baseM < evalLimbs n)
    (hbRep : evalLimbs baseM = (x * 2 ^ (64 * n.length)) % evalLimbs n) :
    ∀ (bits : Nat) (acc : List UInt64) (p : Nat),
      bits ≤ 32 →
      acc.length = n.length → evalLimbs acc < evalLimbs n →
      evalLimbs acc = (x ^ p * 2 ^ (64 * n.length)) % evalLimbs n →
      let res := montExpBits baseM n n0 e bits acc
      res.length = n.length ∧
      evalLimbs res < evalLimbs n ∧
      evalLimbs res =
        (x ^ (p * 2 ^ bits + e.toNat % 2 ^ bits) * 2 ^ (64 * n.length)) % evalLimbs n
  | 0, acc, p, _, hl, hlt, hrep => by
    simp only [montExpBits, Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero]
    exact ⟨hl, hlt, hrep⟩
  | bit + 1, acc, p, hle, hl, hlt, hrep => by
    dsimp only [montExpBits]
    obtain ⟨hlSq, hltSq, hrepSq⟩ :=
      montMulLimbs_montDomain hk hl hl hodd hn0 hlt hlt hrep hrep
    have hrepSq' : evalLimbs (montMulLimbs acc acc n n0) =
        (x ^ (p * 2) * 2 ^ (64 * n.length)) % evalLimbs n := by
      rw [hrepSq, ← Nat.pow_add, Nat.mul_two]
    have hbitVal : ((e >>> UInt64.ofNat bit) &&& 1).toNat = (e.toNat / 2 ^ bit) % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight,
        show (UInt64.ofNat bit).toNat % 64 = bit by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : bit < 2 ^ 64)]; omega,
        show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hmodSplit : e.toNat % 2 ^ (bit + 1) =
        ((e.toNat / 2 ^ bit) % 2) * 2 ^ bit + e.toNat % 2 ^ bit := by
      have h1 := Nat.div_add_mod e.toNat (2 ^ bit)
      have h2 := Nat.div_add_mod (e.toNat / 2 ^ bit) 2
      have hlt1 : e.toNat % 2 ^ bit < 2 ^ bit := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hlt2 : (e.toNat / 2 ^ bit) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hpow : 2 ^ (bit + 1) = 2 ^ bit * 2 := Nat.pow_succ 2 bit
      have hdecomp : e.toNat =
          (2 ^ bit * 2) * ((e.toNat / 2 ^ bit) / 2) +
          (((e.toNat / 2 ^ bit) % 2) * 2 ^ bit + e.toNat % 2 ^ bit) := by
        have hm := congrArg (2 ^ bit * ·) h2
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ bit) ((e.toNat / 2 ^ bit) % 2)] at hm
        omega
      have hremLt : ((e.toNat / 2 ^ bit) % 2) * 2 ^ bit + e.toNat % 2 ^ bit < 2 ^ bit * 2 := by
        have hle1 : (e.toNat / 2 ^ bit) % 2 ≤ 1 := by omega
        have hm := Nat.mul_le_mul_right (2 ^ bit) hle1
        rw [Nat.one_mul] at hm; omega
      have hlhs : e.toNat % (2 ^ bit * 2) =
          ((e.toNat / 2 ^ bit) % 2) * 2 ^ bit + e.toNat % 2 ^ bit := by
        have hstep : e.toNat % (2 ^ bit * 2) =
            ((2 ^ bit * 2) * ((e.toNat / 2 ^ bit) / 2) +
              (((e.toNat / 2 ^ bit) % 2) * 2 ^ bit + e.toNat % 2 ^ bit)) % (2 ^ bit * 2) :=
          congrArg (· % (2 ^ bit * 2)) hdecomp
        rw [hstep, Nat.mul_add_mod, Nat.mod_eq_of_lt hremLt]
      rw [hpow]; exact hlhs
    by_cases hset : (((e >>> UInt64.ofNat bit) &&& 1) != 0) = true
    · simp only [hset, ↓reduceIte]
      have hbit1 : (e.toNat / 2 ^ bit) % 2 = 1 := by
        rw [bne_iff_ne] at hset
        have : ((e >>> UInt64.ofNat bit) &&& 1).toNat ≠ 0 :=
          fun h => hset (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        omega
      obtain ⟨hlM, hltM, hrepM⟩ :=
        montMulLimbs_montDomain hk hlSq hbLen hodd hn0 hltSq hbLt hrepSq' hbRep
      have hrepM' : evalLimbs (montMulLimbs (montMulLimbs acc acc n n0) baseM n n0) =
          (x ^ (p * 2 + 1) * 2 ^ (64 * n.length)) % evalLimbs n := by
        rw [hrepM, ← Nat.pow_succ]
      obtain ⟨hlF, hltF, hrepF⟩ :=
        montExpBits_spec baseM n n0 e x hk hodd hn0 hbLen hbLt hbRep
          bit _ (p * 2 + 1) (by omega) hlM hltM hrepM'
      refine ⟨hlF, hltF, ?_⟩
      rw [hrepF, hmodSplit, hbit1, Nat.one_mul]
      have hexp : (p * 2 + 1) * 2 ^ bit + e.toNat % 2 ^ bit =
          p * 2 ^ (bit + 1) + (2 ^ bit + e.toNat % 2 ^ bit) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc]; omega
      rw [hexp]
    · have hsetF : (((e >>> UInt64.ofNat bit) &&& 1) != 0) = false := Bool.eq_false_iff.mpr hset
      simp only [hsetF, Bool.false_eq_true, ↓reduceIte]
      have hbit0 : (e.toNat / 2 ^ bit) % 2 = 0 := by
        rw [bne_eq_false_iff_eq] at hsetF
        have h0 : ((e >>> UInt64.ofNat bit) &&& 1).toNat = 0 := congrArg UInt64.toNat hsetF
        omega
      obtain ⟨hlF, hltF, hrepF⟩ :=
        montExpBits_spec baseM n n0 e x hk hodd hn0 hbLen hbLt hbRep
          bit _ (p * 2) (by omega) hlSq hltSq hrepSq'
      refine ⟨hlF, hltF, ?_⟩
      rw [hrepF, hmodSplit, hbit0, Nat.zero_mul, Nat.zero_add]
      have hexp : p * 2 * 2 ^ bit = p * 2 ^ (bit + 1) := by
        rw [Nat.pow_succ', Nat.mul_assoc]
      rw [hexp]

private theorem highestBit32Aux_spec :
    ∀ (b : Nat) (e : UInt64), b ≤ 31 → 0 < e.toNat → e.toNat < 2 ^ (b + 1) →
      let top := highestBit32Aux b e
      top ≤ b ∧ 2 ^ top ≤ e.toNat ∧ e.toNat < 2 ^ (top + 1)
  | 0, e, _, hpos, hlt => by simp [highestBit32Aux]; omega
  | b + 1, e, hle, hpos, hlt => by
    dsimp only [highestBit32Aux]
    have hbitVal : ((e >>> UInt64.ofNat (b + 1)) &&& 1).toNat = (e.toNat / 2 ^ (b + 1)) % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight,
        show (UInt64.ofNat (b + 1)).toNat % 64 = b + 1 by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : b + 1 < 2 ^ 64)]; omega,
        show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hdivLt : e.toNat / 2 ^ (b + 1) < 2 := by
      rw [Nat.pow_succ] at hlt
      exact Nat.div_lt_of_lt_mul (by omega)
    by_cases hset : (((e >>> UInt64.ofNat (b + 1)) &&& 1) != 0) = true
    · simp only [hset, ↓reduceIte]
      have hq1 : e.toNat / 2 ^ (b + 1) = 1 := by
        rw [bne_iff_ne] at hset
        have hnz : ((e >>> UInt64.ofNat (b + 1)) &&& 1).toNat ≠ 0 :=
          fun h => hset (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        rw [hbitVal] at hnz
        generalize e.toNat / 2 ^ (b + 1) = q at hdivLt hnz ⊢; omega
      have hge : 2 ^ (b + 1) ≤ e.toNat := by
        have h := Nat.div_add_mod e.toNat (2 ^ (b + 1))
        rw [hq1, Nat.mul_one] at h; omega
      exact ⟨Nat.le_refl _, hge, hlt⟩
    · have hsetF : (((e >>> UInt64.ofNat (b + 1)) &&& 1) != 0) = false :=
        Bool.eq_false_iff.mpr hset
      simp only [hsetF, Bool.false_eq_true, ↓reduceIte]
      have hq0 : e.toNat / 2 ^ (b + 1) = 0 := by
        rw [bne_eq_false_iff_eq] at hsetF
        have h0 : ((e >>> UInt64.ofNat (b + 1)) &&& 1).toNat = 0 := congrArg UInt64.toNat hsetF
        rw [hbitVal] at h0
        generalize e.toNat / 2 ^ (b + 1) = q at hdivLt h0 ⊢; omega
      have hlt' : e.toNat < 2 ^ (b + 1) := by
        have h := Nat.div_add_mod e.toNat (2 ^ (b + 1))
        have hmod := Nat.mod_lt e.toNat (Nat.pow_pos (by decide : 0 < 2) (n := b + 1))
        rw [hq0, Nat.mul_zero, Nat.zero_add] at h; omega
      obtain ⟨h1, h2, h3⟩ := highestBit32Aux_spec b e (by omega) hpos hlt'
      exact ⟨Nat.le_succ_of_le h1, h2, h3⟩

private theorem pow_eq_of_eq_succ {x n m : Nat} (h : n = m + 1) : x ^ n = x ^ m * x := by
  rw [h, Nat.pow_succ]

/-- Full multi-limb Montgomery modular exponentiation soundness: `montModExp base n e` computes
exact `(evalLimbs base ^ e.toNat) % evalLimbs n` for both `e = 65537` and general odd
`3 ≤ e ≤ 2^32 - 1`. -/
public theorem montModExp_eq_pow_mod (base n : List UInt64) (e : UInt64)
    (hk : 0 < n.length) (hbLen : base.length = n.length)
    (hnGt1 : 1 < evalLimbs n) (hodd : (n.getD 0 0).toNat % 2 = 1)
    (heGe : 3 ≤ e.toNat) (heLe : e.toNat ≤ 0xffffffff) (heOdd : e.toNat % 2 = 1)
    (hbLt : evalLimbs base < evalLimbs n) :
    ∃ out, montModExp base n e = some out ∧
      out.length = n.length ∧
      evalLimbs out = (evalLimbs base ^ e.toNat) % evalLimbs n := by
  dsimp only [montModExp]
  have hk0 : (n.length == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hbl : (base.length != n.length) = false := by simp [hbLen]
  have hn0Bit : ((n.getD 0 0 &&& 1) == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h0 := congrArg UInt64.toNat h
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one, show (0 : UInt64).toNat = 0 from rfl] at h0
    omega
  have heLt3 : ¬ (e < 3) := by change ¬ (e.toNat < 3); omega
  have heBit : ((e &&& 1) == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h0 := congrArg UInt64.toNat h
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one, show (0 : UInt64).toNat = 0 from rfl] at h0
    omega
  have heGt : ¬ (e > 0xffffffff) := by
    change ¬ ((0xffffffff : UInt64).toNat < e.toNat); exact Nat.not_lt.mpr heLe
  have hge : limbsGe base n = false := by
    by_cases h : limbsGe base n = true
    · exact absurd ((limbsGe_iff base n).mp h) (Nat.not_le_of_lt hbLt)
    · exact Bool.eq_false_iff.mpr h
  simp only [hk0, hbl, hn0Bit, heLt3, heBit, heGt, hge, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, decide_false]
  refine ⟨_, rfl, ?_⟩
  let N := evalLimbs n
  let R := 2 ^ (64 * n.length)
  let n0 := montN0 (n.getD 0 0)
  have hoddN : N % 2 = 1 := (evalLimbs_odd_iff n hk).trans hodd
  have hn0Spec : (n0.toNat * (n.getD 0 0).toNat + 1) % 2 ^ 64 = 0 :=
    montN0_mul_add_one (n.getD 0 0) hodd
  obtain ⟨hrrLen, hrrVal⟩ := montR2ModN_eq n hk hnGt1
  let rr := montR2ModN n
  have hrrLt : evalLimbs rr < N := hrrVal ▸ Nat.mod_lt _ (by omega)
  obtain ⟨hbmLen, hbmLt, hbmCong⟩ :=
    montMulLimbs_spec base rr n n0 hk hbLen hrrLen hn0Spec hbLt hrrLt
  let baseM := montMulLimbs base rr n n0
  have hbmRep : evalLimbs baseM = (evalLimbs base * R) % N := by
    have hcop : Nat.Coprime R N := coprime_two_pow_of_odd (64 * n.length) hoddN
    have hrhs : (evalLimbs base * evalLimbs rr) % N = ((evalLimbs base * R) * R) % N := by
      rw [hrrVal, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; rw [Nat.pow_two, Nat.mul_assoc]
    rw [hrhs] at hbmCong
    have hmod := mod_eq_of_mul_coprime hcop hbmCong
    rwa [Nat.mod_eq_of_lt hbmLt] at hmod
  -- Show the exponentiation accumulator `acc` represents `(base ^ e) * R mod N`
  let acc :=
    if e == 65537 then montMulLimbs (montSqrN n n0 16 baseM) baseM n n0
    else montExpBits baseM n n0 e (highestBit32Aux 31 e) baseM
  have hacc : acc.length = n.length ∧ evalLimbs acc < N ∧
      evalLimbs acc = (evalLimbs base ^ e.toNat * R) % N := by
    dsimp only [acc]
    by_cases h65537 : e = 65537
    · have hbeq : (e == 65537) = true := beq_iff_eq.mpr h65537
      simp only [hbeq, ↓reduceIte]
      obtain ⟨hsLen, hsLt, hsRep⟩ :=
        montSqrN_spec n n0 hk hoddN hn0Spec 16 baseM (evalLimbs base) hbmLen hbmLt hbmRep
      obtain ⟨haLen, haLt, haRep⟩ :=
        montMulLimbs_montDomain hk hsLen hbmLen hoddN hn0Spec hsLt hbmLt hsRep hbmRep
      refine ⟨haLen, haLt, ?_⟩
      have heVal : e.toNat = 2 ^ 16 + 1 := by rw [h65537]; decide
      dsimp only [R, N]
      rw [pow_eq_of_eq_succ heVal]
      exact haRep
    · have hne : (e == 65537) = false := beq_eq_false_iff_ne.mpr h65537
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have heLt32 : e.toNat < 2 ^ (31 + 1) := by
        have : 0xffffffff < 2 ^ 32 := by decide
        omega
      obtain ⟨htopLe, htopGe, htopLt⟩ := highestBit32Aux_spec 31 e (by decide) (by omega) heLt32
      let top := highestBit32Aux 31 e
      have hbmRep1 : evalLimbs baseM = (evalLimbs base ^ 1 * R) % N := by
        simpa [Nat.pow_one] using hbmRep
      obtain ⟨haLen, haLt, haRep⟩ :=
        montExpBits_spec baseM n n0 e (evalLimbs base) hk hoddN hn0Spec
          hbmLen hbmLt hbmRep top baseM 1 (by omega) hbmLen hbmLt hbmRep1
      refine ⟨haLen, haLt, ?_⟩
      have heRecon : 1 * 2 ^ top + e.toNat % 2 ^ top = e.toNat := by
        have hq : e.toNat / 2 ^ top = 1 := by
          rw [Nat.pow_succ] at htopLt
          have h1 : 1 ≤ e.toNat / 2 ^ top := Nat.div_pos htopGe (Nat.pow_pos (by decide))
          have h2 : e.toNat / 2 ^ top < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have := Nat.div_add_mod e.toNat (2 ^ top)
        rw [hq, Nat.mul_one] at this; omega
      rwa [heRecon] at haRep
  -- Final Montgomery conversion: montMulLimbs acc one n n0 = (base ^ e) % N
  let one : List UInt64 := (1 : UInt64) :: List.replicate (n.length - 1) 0
  have honeLen : one.length = n.length := by simp [one]; omega
  have honeVal : evalLimbs one = 1 := by simp [one, evalLimbs, evalLimbs_replicate_zero]
  obtain ⟨hfLen, hfLt, hfCong⟩ :=
    montMulLimbs_spec acc one n n0 hk hacc.1 honeLen hn0Spec hacc.2.1 (by omega)
  refine ⟨hfLen, ?_⟩
  rw [hacc.2.2, honeVal, Nat.mul_one, Nat.mod_mod] at hfCong
  have hcop : Nat.Coprime R N := coprime_two_pow_of_odd (64 * n.length) hoddN
  have hmod := mod_eq_of_mul_coprime hcop hfCong
  rwa [Nat.mod_eq_of_lt hfLt] at hmod

/-! ## 6. EMSA-PSS Roundtrip, Soundness & Strict DER Key Validity -/

private theorem xorBytes_length : ∀ (a b : List UInt8),
    (xorBytes a b).length = min a.length b.length
  | [], _ => by simp [xorBytes]
  | _ :: _, [] => by simp [xorBytes]
  | _ :: as, _ :: bs => by simp [xorBytes, xorBytes_length as bs, Nat.succ_min_succ]

private theorem xorBytes_cancel : ∀ (a b : List UInt8), a.length = b.length →
    xorBytes (xorBytes a b) b = a
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [xorBytes, List.cons.injEq]
    refine ⟨?_, xorBytes_cancel xs ys (Nat.succ.inj h)⟩
    apply UInt8.eq_of_toBitVec_eq; simp [BitVec.xor_assoc]

private theorem maskTopByte_length (msBits : Nat) (bs : List UInt8) :
    (maskTopByte msBits bs).length = bs.length := by
  cases bs with
  | nil => rfl
  | cons b rest => dsimp only [maskTopByte]; split <;> rfl

private theorem maskTopByte_xor_idem (msBits : Nat) (db mask : List UInt8)
    (hlen : db.length = mask.length)
    (hzero : db.isEmpty = false → msBits ≠ 0 →
      (db.getD 0 0 &&& UInt8.ofNat (0xff / 2 ^ (8 - msBits))) = db.getD 0 0) :
    maskTopByte msBits (xorBytes (maskTopByte msBits (xorBytes db mask)) mask) = db := by
  cases db with
  | nil => cases mask with | nil => rfl | cons _ _ => simp at hlen
  | cons d0 ds =>
    cases mask with
    | nil => simp at hlen
    | cons m0 ms =>
      have hlen' : ds.length = ms.length := Nat.succ.inj hlen
      dsimp only [maskTopByte, xorBytes]
      by_cases h0 : msBits = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, xorBytes, List.cons.injEq]
        exact ⟨by apply UInt8.eq_of_toBitVec_eq; simp [BitVec.xor_assoc],
          xorBytes_cancel ds ms hlen'⟩
      · have hne : (msBits == 0) = false := beq_eq_false_iff_ne.mpr h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte, xorBytes, List.cons.injEq]
        refine ⟨?_, xorBytes_cancel ds ms hlen'⟩
        let km := UInt8.ofNat (0xff / 2 ^ (8 - msBits))
        have hd0 : (d0 &&& km) = d0 := hzero rfl h0
        apply UInt8.eq_of_toBitVec_eq
        have hd0' : d0.toBitVec &&& km.toBitVec = d0.toBitVec := congrArg UInt8.toBitVec hd0
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hbi := congrArg (·.getLsbD i) hd0'
        simp only [BitVec.getLsbD_and] at hbi
        change ((((d0.toBitVec ^^^ m0.toBitVec) &&& km.toBitVec) ^^^ m0.toBitVec) &&&
          km.toBitVec).getLsbD i = d0.toBitVec.getLsbD i
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
        cases hd : d0.toBitVec.getLsbD i <;> cases hm : m0.toBitVec.getLsbD i <;>
          cases hk : km.toBitVec.getLsbD i <;> simp_all

private theorem mgf1Aux_length (hash : List UInt8 → List UInt8) (hLen : Nat)
    (hHash : ∀ x, (hash x).length = hLen) (seed : List UInt8) :
    ∀ (blocks ctr : Nat), (mgf1Aux hash seed blocks ctr).length = blocks * hLen
  | 0, _ => by simp [mgf1Aux]
  | blocks + 1, ctr => by
    simp only [mgf1Aux, List.length_append, hHash, mgf1Aux_length hash hLen hHash seed blocks,
      Nat.succ_mul, Nat.add_comm]

public theorem mgf1_length (hash : List UInt8 → List UInt8) (hLen : Nat)
    (hHash : ∀ x, (hash x).length = hLen) (seed : List UInt8) (maskLen : Nat)
    (hh : 0 < hLen) :
    (mgf1 hash hLen seed maskLen).length = maskLen := by
  dsimp only [mgf1]
  by_cases hm : maskLen = 0
  · subst hm; simp
  · have h1 : (hLen == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h2 : (maskLen == 0) = false := beq_eq_false_iff_ne.mpr hm
    simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      List.length_take, mgf1Aux_length hash hLen hHash]
    have hge : maskLen ≤ (maskLen + hLen - 1) / hLen * hLen := by
      have hdiv := Nat.div_add_mod (maskLen + hLen - 1) hLen
      have hmod := Nat.mod_lt (maskLen + hLen - 1) hh
      rw [Nat.mul_comm] at hdiv; omega
    exact Nat.min_eq_left hge

private theorem maskTopByte_clears_topBits (msBits : Nat) (bs : List UInt8)
    (hms : 1 ≤ msBits ∧ msBits ≤ 7) :
    let topMask := UInt8.ofNat ((0xff * 2 ^ msBits) % 256)
    ((maskTopByte msBits bs).getD 0 0 &&& topMask) = 0 := by
  cases bs with
  | nil => simp [maskTopByte]
  | cons b0 rest =>
    have hne : (msBits == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    dsimp only [maskTopByte]; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, List.getD,
      List.getElem?_cons_zero, Option.getD_some]
    have hdisj : (UInt8.ofNat (0xff / 2 ^ (8 - msBits))).toBitVec &&&
        (UInt8.ofNat ((0xff * 2 ^ msBits) % 256)).toBitVec = 0#8 := by
      have hcases : msBits = 1 ∨ msBits = 2 ∨ msBits = 3 ∨ msBits = 4 ∨
          msBits = 5 ∨ msBits = 6 ∨ msBits = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    apply UInt8.eq_of_toBitVec_eq
    change (b0.toBitVec &&& (UInt8.ofNat (0xff / 2 ^ (8 - msBits))).toBitVec) &&&
        (UInt8.ofNat ((0xff * 2 ^ msBits) % 256)).toBitVec = 0#8
    rw [BitVec.and_assoc, hdisj, BitVec.and_zero]

/-- RFC 8017 §9.1.1 / §9.1.2 roundtrip: any encoded message produced by `emsaPssEncode`
is accepted by `emsaPssVerify` when `hash` has constant output length `hLen` and `psLen ≥ 1`
(which holds whenever `modBits ≥ 2048` and `sLen = hLen ≤ 64`). -/
public theorem emsaPssVerify_emsaPssEncode_roundtrip
    (hash : List UInt8 → List UInt8) (hLen : Nat) (hHash : ∀ x, (hash x).length = hLen)
    (mHash salt em : List UInt8) (modBits : Nat)
    (hps : 1 ≤ ((if (modBits - 1) % 8 == 0 then (modBits + 7) / 8 - 1 else (modBits + 7) / 8)
      - hLen - 1) - salt.length - 1)
    (henc : emsaPssEncode hash hLen mHash salt modBits = some em) :
    emsaPssVerify hash hLen mHash em modBits salt.length = true := by
  unfold emsaPssEncode at henc
  by_cases hbounds : (decide (modBits < rsaMinBits) || decide (modBits > rsaMaxBits) ||
      (hLen == 0)) = true
  · rw [ite_eq_left hbounds] at henc; cases henc
  rw [ite_eq_right hbounds] at henc
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbounds
  rcases hbounds with ⟨⟨hmin, hmax⟩, hh0⟩
  have hmin' : rsaMinBits ≤ modBits := Nat.le_of_not_lt hmin
  have hmax' : modBits ≤ rsaMaxBits := Nat.le_of_not_lt hmax
  have hhPos : 0 < hLen := Nat.pos_of_ne_zero hh0
  by_cases hmhLen : (mHash.length != hLen) = true
  · rw [ite_eq_left hmhLen] at henc; cases henc
  rw [ite_eq_right hmhLen] at henc
  have hmhEq : mHash.length = hLen := by simpa using hmhLen
  dsimp only at henc
  let sLen := salt.length
  let modBytes := (modBits + 7) / 8
  let msBits := (modBits - 1) % 8
  let emLen := if msBits == 0 then modBytes - 1 else modBytes
  by_cases hemLenOk : emLen < hLen + sLen + 2
  · rw [ite_eq_left hemLenOk] at henc; cases henc
  rw [ite_eq_right hemLenOk] at henc
  have hemLenGe : hLen + sLen + 2 ≤ emLen := Nat.le_of_not_lt hemLenOk
  let h := hash (kRsaPssZeroes ++ mHash ++ salt)
  have hhLen : h.length = hLen := hHash _
  have hhNe : ((hash (kRsaPssZeroes ++ mHash ++ salt)).length != hLen) = false := by
    simp [hHash]
  rw [show ((hash (kRsaPssZeroes ++ mHash ++ salt)).length != hLen) = false from hhNe] at henc
  simp only [Bool.false_eq_true, ↓reduceIte] at henc
  let maskedDbLen := emLen - hLen - 1
  let psLen := maskedDbLen - sLen - 1
  let db := List.replicate psLen (0 : UInt8) ++ [0x01] ++ salt
  let dbMask := mgf1 hash hLen h maskedDbLen
  let maskedDb := maskTopByte msBits (xorBytes db dbMask)
  let emCore := maskedDb ++ h ++ [0xbc]
  have hdbLen : db.length = maskedDbLen := by simp [db, psLen]; omega
  have hmaskLen : dbMask.length = maskedDbLen := mgf1_length hash hLen hHash h maskedDbLen hhPos
  have hmdbLen : maskedDb.length = maskedDbLen := by
    rw [maskTopByte_length, xorBytes_length, hdbLen, hmaskLen, Nat.min_self]
  have hcoreLen : emCore.length = emLen := by simp [emCore, hmdbLen, hhLen, maskedDbLen]; omega
  have hmbPos : 1 ≤ modBytes := by simp [modBytes, rsaMinBits] at hmin' ⊢; omega
  have hemTotalLen : em.length = modBytes ∧ (if msBits == 0 then em.drop 1 else em) = emCore ∧
      (em.getD 0 0 &&& UInt8.ofNat ((0xff * 2 ^ msBits) % 256)) = 0 := by
    have henc' : (if msBits == 0 then some ((0 : UInt8) :: emCore) else some emCore) = some em :=
      henc
    by_cases hms0 : msBits = 0
    · have hmsT : (msBits == 0) = true := beq_iff_eq.mpr hms0
      simp only [hmsT, ↓reduceIte, Option.some.injEq] at henc'
      subst henc'
      have hel : emLen = modBytes - 1 := by simp [emLen, hmsT]
      refine ⟨by simp [hcoreLen, hel]; omega, by simp [hmsT], ?_⟩
      simp [hms0]
    · have hmsF : (msBits == 0) = false := beq_eq_false_iff_ne.mpr hms0
      simp only [hmsF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at henc'
      subst henc'
      have hel : emLen = modBytes := by simp [emLen, hmsF]
      have hmsRange : 1 ≤ msBits ∧ msBits ≤ 7 := by dsimp only [msBits]; omega
      have hmdbPos : 0 < maskedDb.length := by rw [hmdbLen]; omega
      have hget0 : emCore.getD 0 0 = maskedDb.getD 0 0 := by
        cases hmd : maskedDb with
        | nil => rw [hmd] at hmdbPos; simp at hmdbPos
        | cons x xs => simp [emCore, hmd]
      refine ⟨by rw [hcoreLen, hel], by simp [hmsF], ?_⟩
      rw [hget0]
      exact maskTopByte_clears_topBits msBits (xorBytes db dbMask) hmsRange
  rcases hemTotalLen with ⟨hemLenEq, hemDropEq, htopZero⟩
  unfold emsaPssVerify
  have hchk1 : (decide (modBits < rsaMinBits) || decide (modBits > rsaMaxBits) ||
      (hLen == 0)) = false := by
    simp [Nat.not_lt.mpr hmin', Nat.not_lt.mpr hmax', hh0]
  have hlast : emCore.getD (emLen - 1) 0 = 0xbc := by
    have hidx : (maskedDb ++ h).length = emLen - 1 := by simp [hmdbLen, hhLen, maskedDbLen]; omega
    have hleIdx : (maskedDb ++ h).length ≤ emLen - 1 := by omega
    simp only [emCore, List.getD, List.getElem?_append_right hleIdx,
      hidx, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  change (if (decide (modBits < rsaMinBits) || decide (modBits > rsaMaxBits) ||
      (hLen == 0)) = true then false
    else if (mHash.length != hLen) = true then false
    else if (em.length != modBytes) = true then false
    else if ((em.getD 0 0 &&& UInt8.ofNat ((0xff * 2 ^ msBits) % 256)) != 0) = true then false
    else
      let em' := if msBits == 0 then em.drop 1 else em
      let emLen' := em'.length
      if emLen' < hLen + sLen + 2 then false
      else if (em'.getD (emLen' - 1) 0 != 0xbc) = true then false
      else
        let maskedDbLen' := emLen' - hLen - 1
        let maskedDb' := em'.take maskedDbLen'
        let h' := (em'.drop maskedDbLen').take hLen
        let dbMask' := mgf1 hash hLen h' maskedDbLen'
        let db' := maskTopByte msBits (xorBytes maskedDb' dbMask')
        let psLen' := maskedDbLen' - sLen - 1
        let ps' := db'.take psLen'
        let sep' := db'.getD psLen' 0
        let salt' := (db'.drop (psLen' + 1)).take sLen
        if (!(ps'.all (· == 0)) || sep' != 0x01) = true then false
        else (hash (kRsaPssZeroes ++ mHash ++ salt') == h')) = true
  simp only [hchk1, Bool.false_eq_true, ↓reduceIte, hmhEq, bne_self_eq_false, hemLenEq,
    htopZero, hemDropEq, hcoreLen,
    show ¬ (emLen < hLen + sLen + 2) from Nat.not_lt.mpr hemLenGe, hlast]
  have htakeMdb : emCore.take maskedDbLen = maskedDb := by
    simp only [emCore, List.append_assoc, List.take_left' hmdbLen]
  have hdropH : (emCore.drop maskedDbLen).take hLen = h := by
    simp only [emCore, List.append_assoc, List.drop_left' hmdbLen, List.take_left' hhLen]
  rw [htakeMdb, hdropH]
  have hdbZero0 : db.isEmpty = false → msBits ≠ 0 →
      (db.getD 0 0 &&& UInt8.ofNat (0xff / 2 ^ (8 - msBits))) = db.getD 0 0 := by
    intro _ _
    have hpsPos : 1 ≤ psLen := hps
    have hd0 : db.getD 0 0 = 0 := by
      cases hpsEq : psLen with
      | zero => omega
      | succ p' =>
        dsimp only [db]; rw [hpsEq, List.replicate_succ]; rfl
    rw [hd0]; exact UInt8.zero_and
  have hdbRec : maskTopByte msBits (xorBytes maskedDb dbMask) = db :=
    maskTopByte_xor_idem msBits db dbMask (hdbLen.trans hmaskLen.symm) hdbZero0
  rw [hdbRec]
  have hpsAll : (db.take psLen).all (· == 0) = true := by
    have htake : db.take psLen = List.replicate psLen (0 : UInt8) := by
      simp only [db, List.append_assoc, List.take_left' (List.length_replicate)]
    rw [htake]; simp
  have hsep : db.getD psLen 0 = 0x01 := by
    have hle : (List.replicate psLen (0 : UInt8)).length ≤ psLen := by simp
    simp only [db, List.append_assoc, List.singleton_append, List.getD,
      List.getElem?_append_right hle, List.length_replicate, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  have hsaltRec : (db.drop (psLen + 1)).take sLen = salt := by
    have hpre : (List.replicate psLen (0 : UInt8) ++ [0x01]).length = psLen + 1 := by simp
    change ((List.replicate psLen (0 : UInt8) ++ [0x01] ++ salt).drop (psLen + 1)).take
      salt.length = salt
    rw [List.drop_left' hpre, List.take_length]
  change (if (!(db.take psLen).all (· == 0) || db.getD psLen 0 != 0x01) = true then false
    else (hash (kRsaPssZeroes ++ mHash ++ (db.drop (psLen + 1)).take sLen) == h)) = true
  simp only [hpsAll, hsep, Bool.not_true, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hsaltRec]
  exact beq_self_eq_true h

/-- `emsaPssVerify` unconditionally rejects any `EM` whose final trailer byte is not `0xbc`. -/
public theorem emsaPssVerify_rejects_bad_trailer (hash : List UInt8 → List UInt8)
    (hLen modBits sLen : Nat) (mHash em : List UInt8)
    (hbad : (if (modBits - 1) % 8 == 0 then em.drop 1 else em).getD
      ((if (modBits - 1) % 8 == 0 then em.drop 1 else em).length - 1) 0 ≠ 0xbc) :
    emsaPssVerify hash hLen mHash em modBits sLen = false := by
  unfold emsaPssVerify
  repeat (first | split | rfl)
  simp_all

/-- `emsaPssVerify` unconditionally rejects any `EM` with non-zero leading bits. -/
public theorem emsaPssVerify_rejects_bad_leading_bits (hash : List UInt8 → List UInt8)
    (hLen modBits sLen : Nat) (mHash em : List UInt8)
    (hbad : (em.getD 0 0 &&& UInt8.ofNat ((0xff * 2 ^ ((modBits - 1) % 8)) % 256)) ≠ 0) :
    emsaPssVerify hash hLen mHash em modBits sLen = false := by
  unfold emsaPssVerify
  have hne : ((em.getD 0 0 &&& UInt8.ofNat ((0xff * 2 ^ ((modBits - 1) % 8)) % 256)) != 0) =
      true := bne_iff_ne.mpr hbad
  dsimp only
  by_cases h1 : (decide (modBits < rsaMinBits) || decide (modBits > rsaMaxBits) ||
      (hLen == 0)) = true
  · simp [h1]
  · by_cases h2 : (mHash.length != hLen) = true
    · simp [h1, h2]
    · by_cases h3 : (em.length != (modBits + 7) / 8) = true
      · simp [h1, h2, h3]
      · simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2,
          Bool.eq_false_iff.mpr h3, hne]; rfl

/-- Every key accepted by `parseRsaPublicKeyDer` satisfies `rsaPubKeyValid`. -/
public theorem parseRsaPublicKeyDer_valid {der : List UInt8} {pub : RsaPubKey}
    (h : parseRsaPublicKeyDer der = some pub) : rsaPubKeyValid pub = true := by
  unfold parseRsaPublicKeyDer at h
  repeat (first | (split at h <;> try cases h))
  dsimp only at h
  split at h
  · rename_i hvalid
    have hpub : pub = _ := (Option.some.inj h).symm
    subst hpub; exact hvalid
  · cases h

/-- Every key accepted by `parseRsaSpkiDer` satisfies `rsaPubKeyValid`. -/
public theorem parseRsaSpkiDer_valid {spki : List UInt8} {pub : RsaPubKey}
    (h : parseRsaSpkiDer spki = some pub) : rsaPubKeyValid pub = true := by
  unfold parseRsaSpkiDer at h
  repeat (first | (split at h <;> try cases h))
  exact parseRsaPublicKeyDer_valid h

/-! ## 7. Kernel-Verified Concrete KAT Theorems (`<= std3`, `#assert_std3`) -/

/-- Concrete `mul64Split` edge-case KATs verifying exact 128-bit product. -/
public theorem kat_mul64Split_examples :
    mul64Split 0xffffffffffffffff 0xffffffffffffffff = (0x0000000000000001, 0xfffffffffffffffe) ∧
    mul64Split 0xdeadbeefcafebabe 0x0123456789abcdef = (0x7eb689f4ea447d62, 0x00fd5bdeeeb2a01d) ∧
    mul64Split 0x8000000000000000 0x8000000000000000 =
      (0x0000000000000000, 0x4000000000000000) := by
  decide

/-- Concrete `montN0` KATs verifying `n0 * n ≡ -1 (mod 2^64)`. -/
public theorem kat_montN0_examples :
    montN0 1 * 1 = 0xffffffffffffffff ∧
    montN0 3 * 3 = 0xffffffffffffffff ∧
    montN0 65537 * 65537 = 0xffffffffffffffff ∧
    montN0 0xd5b942f7830282cf * 0xd5b942f7830282cf = 0xffffffffffffffff := by
  decide

/-- Concrete CIOS `montMulLimbs` and `rsaModExp` kernel-verified KATs (`<= std3`). -/
public theorem kat_cios_montMul_and_rsaModExp :
    let n : List UInt64 := [0xd5b942f7830282cf, 0xa2b451a07d0aa5f9]
    let n0 := montN0 0xd5b942f7830282cf
    let a : List UInt64 := [0x0102030405060708, 0x3132333435363738]
    let b : List UInt64 := [0x1112131415161718, 0x2122232425262728]
    let out := montMulLimbs a b n n0
    (evalLimbs out * 2 ^ 128) % evalLimbs n = (evalLimbs a * evalLimbs b) % evalLimbs n ∧
    evalLimbs out < evalLimbs n ∧
    rsaModExp 123456789 17 0xa2b451a07d0aa5f9d5b942f7830282cf =
      (123456789 ^ 17) % 0xa2b451a07d0aa5f9d5b942f7830282cf ∧
    rsaModExp 123456789 3 0xa2b451a07d0aa5f9d5b942f7830282cf =
      (123456789 ^ 3) % 0xa2b451a07d0aa5f9d5b942f7830282cf := by
  decide

/-- Concrete `mgf1`, strict DER `parseDerUintBytes` (accept + negative/non-minimal reject),
and TLS 1.3 RSA-PSS signature scheme mapping KATs (`<= std3`). -/
public theorem kat_der_mgf1_tls13_cv :
    parseDerUintBytes [0x02, 0x03, 0x01, 0x00, 0x01] = some ([0x01, 0x00, 0x01], []) ∧
    parseDerUintBytes [0x02, 0x02, 0x00, 0x80] = some ([0x80], []) ∧
    parseDerUintBytes [0x02, 0x02, 0x00, 0x7f] = none ∧
    parseDerUintBytes [0x02, 0x01, 0x80] = none ∧
    (mgf1 (fun xs => [xs.getD 0 0, xs.getD 4 0]) 2 [0xab] 5) =
      [0xab, 0x00, 0xab, 0x01, 0xab] ∧
    rsaPssHashAlgOfTlsScheme 0x0804 = some .sha256 ∧
    rsaPssHashAlgOfTlsScheme 0x0805 = some .sha384 ∧
    rsaPssHashAlgOfTlsScheme 0x0806 = some .sha512 ∧
    rsaPssHashAlgOfTlsScheme 0x0401 = none := by
  decide

/-- Concrete `emsaPssVerify` negative rejection KATs (bad length, out-of-range `modBits`,
bad `mHash` length) on 2048-bit & 1024-bit keys (`<= std3`). -/
public theorem kat_emsa_pss_negative_guards :
    let mHash := List.replicate 32 (0x42 : UInt8)
    let badLen := List.replicate 16 (0x00 : UInt8)
    emsaPssVerify (fun _ => mHash) 32 mHash badLen 2048 32 = false ∧
    emsaPssVerify (fun _ => mHash) 32 mHash badLen 1024 32 = false ∧
    emsaPssVerify (fun _ => mHash) 32 mHash badLen 4097 32 = false ∧
    emsaPssVerify (fun _ => mHash) 32 [0x00] badLen 2048 32 = false := by
  decide

-- Compiled `#guard` end-to-end Wycheproof 2048-bit RSA-PSS SHA-256 KAT (SPKI DER + full verify +
-- tampered sig + wrong msg + 2-limb montModExp `e = 65537`/`17`/`3` + FIPS 180-4 MGF1)
#guard
  let spki := Sha512.Spec.hexToBytes (
    "30820122300d06092a864886f70d01010105000382010f003082010a0282010100" ++
    "a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224e6" ++
    "37f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac8845097" ++
    "b5ab393189db92512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c98e" ++
    "254a2fe9765313a03eff8f17e1a029397a1fa26a8dce26f490ed81299615d981" ++
    "4c22da610428e09c7d9658594266f5c021d0fceca08d945a12be82de4d1ece6b" ++
    "4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a19" ++
    "69816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1a4" ++
    "5d12569a62807d3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9d5" ++
    "0203010001")
  let sig := Sha512.Spec.hexToBytes (
    "4f01e0c12b08625ecac89a69231906edf826380f37c959a96690d046316d68ff" ++
    "ce9d5c471694fcebfc6b45534864689256e4fc81c78e583f675d0c94b4496474" ++
    "51e81beff01a11a516d5e5ce3f1a910437cb8a3a5096b19fb15f4524a35b23d8" ++
    "9cdba12cf5b71aac1047b28c562df7c5542c34ce23a182cf7e0e231934b17294" ++
    "799d44877a1d68ef1b8f073619b7618e6b7c22db20030d98cf591ffc3d4da5f5" ++
    "8613ecd5ecfc3b40a1d02f40891ca43695cd4c088b05a8054c89c595a47e2748" ++
    "16f35384226f74459ee63e25a1bfc03c360490552ec38343f8ace502f065303b" ++
    "00bc0ec320711b211fde92e57feb9013c3609342495ec0d7cabdec21e54acc38")
  match parseRsaSpkiDer spki with
  | none => false
  | some pub =>
    pub.nBits == 2048 && pub.e == 65537 &&
    parseRsaSpkiDer (spki ++ [0x00]) == none &&
    rsaPssVerify Sha256.sha256Digest 32 pub [] sig &&
    !rsaPssVerify Sha256.sha256Digest 32 pub [] (sig.set 0 (sig.getD 0 0 ^^^ 1)) &&
    !rsaPssVerify Sha256.sha256Digest 32 pub [0x00] sig &&
    (mgf1 Sha256.sha256Digest 32 [0x01, 0x02] 40).length == 40 &&
    (mgf1 Sha384.Spec.sha384 48 [0x01, 0x02] 60).length == 60 &&
    (mgf1 Sha512.Spec.sha512 64 [0x01, 0x02] 80).length == 80

#guard
  let n : List UInt64 := [0xd5b942f7830282cf, 0x123456789abcdef1,
                          0xfedcba9876543211, 0xa2b451a07d0aa5f9]
  let s : List UInt64 := [0x0102030405060708, 0x1112131415161718,
                          0x2122232425262728, 0x3132333435363738]
  (montModExp s n 65537).map evalLimbs == some (rsaModExp (evalLimbs s) 65537 (evalLimbs n)) &&
  (montModExp s n 17).map evalLimbs == some (rsaModExp (evalLimbs s) 17 (evalLimbs n)) &&
  (montModExp s n 3).map evalLimbs == some (rsaModExp (evalLimbs s) 3 (evalLimbs n))

#assert_std3 mul64Split_spec
#assert_std3 montN0_spec
#assert_std3 montN0_mul_add_one
#assert_std3 limbsGe_iff
#assert_std3 limbsSubRaw_spec
#assert_std3 limbsDoubleMod_spec
#assert_std3 montR2ModN_eq
#assert_std3 montMulLimbs_spec
#assert_std3 rsaModExp_eq_pow_mod
#assert_std3 montModExp_eq_pow_mod
#assert_std3 mgf1_length
#assert_std3 emsaPssVerify_emsaPssEncode_roundtrip
#assert_std3 emsaPssVerify_rejects_bad_trailer
#assert_std3 emsaPssVerify_rejects_bad_leading_bits
#assert_std3 parseRsaPublicKeyDer_valid
#assert_std3 parseRsaSpkiDer_valid
#assert_std3 kat_mul64Split_examples
#assert_std3 kat_montN0_examples
#assert_std3 kat_cios_montMul_and_rsaModExp
#assert_std3 kat_der_mgf1_tls13_cv
#assert_std3 kat_emsa_pss_negative_guards

end LeanQbe.T.Examples.BoringSsl.Proofs.Ref.RsaPss
