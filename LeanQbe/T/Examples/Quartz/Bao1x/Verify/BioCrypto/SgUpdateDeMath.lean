/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-!
# `b30`-Centered Single-Pass `sg_update_de` Arithmetic Foundations
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## `b30`-Centered Single-Pass `sg_update_de` -/

/-- Self-preserving SafeGCD `de` bound (`< 7 * 2^253 < 2^256`, strictly above `p25519 = 2^255 - 19`
and `3 * 2^254 + 19 * 2^31`). -/
def sgDeBound (x : Nat) : Prop := x < 7 * 2 ^ 253

/-- `b30`-centered limb-7 adjustment intermediate `(a', q)` of `sg_update_de`
(`x25519_3core_safegcd.inc:257-269`):
- `S = u * d + v * e`
- `q0 = S / 2^255` (Euclidean/floor quotient, matching `(t0 << 1) | b31`)
- `r  = S % 2^255` (`0 ≤ r < 2^255`)
- `b30 = r / 2^254 ∈ {0, 1}`, `add_p = 1 - b30 ∈ {0, 1}`
- `a' = r + add_p * 2^255 ∈ [2^254, 3 * 2^254)`
- `q  = q0 - add_p`. -/
def sgUpdateDeCenter (u v : Int) (d e : Nat) : Int × Int :=
  let S : Int := u * (d : Int) + v * (e : Int)
  let q0 : Int := S / (2 ^ 255 : Int)
  let r : Int := S % (2 ^ 255 : Int)
  let b30 : Int := r / (2 ^ 254 : Int)
  let addP : Int := 1 - b30
  let a' : Int := r + addP * (2 ^ 255 : Int)
  let q : Int := q0 - addP
  (a', q)

/-- Exact single-pass `b30`-centered `sg_update_de` result `a' + 19 * q`. -/
def sgUpdateDe (u v : Int) (d e : Nat) : Int :=
  let (a', q) := sgUpdateDeCenter u v d e
  a' + 19 * q

/-- Unconditional centering guarantee: `a' ∈ [2^254, 3 * 2^254)` for all inputs. -/
theorem sgUpdateDe_centered_interval (u v : Int) (d e : Nat) :
    let (a', _) := sgUpdateDeCenter u v d e
    (2 ^ 254 : Int) ≤ a' ∧ a' < 3 * (2 ^ 254 : Int) := by
  unfold sgUpdateDeCenter
  dsimp only
  omega

private theorem int_mul_abs_le (x : Int) (y B : Nat) (hy : y ≤ B) :
    -((x.natAbs : Int) * (B : Int)) ≤ x * (y : Int) ∧
    x * (y : Int) ≤ (x.natAbs : Int) * (B : Int) := by
  have h1 := Int.mul_le_mul_of_nonneg_right (a := x) (b := (x.natAbs : Int))
    (by omega) (Int.natCast_nonneg y)
  have h2 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hy)
    (Int.natCast_nonneg x.natAbs)
  have h3 := Int.mul_le_mul_of_nonneg_right (a := -(x.natAbs : Int)) (b := x)
    (by omega) (Int.natCast_nonneg y)
  rw [Int.neg_mul] at h3
  omega

/-- Exact signed 32-bit quotient bound: given `d, e < 7 * 2^253` and `|u| + |v| ≤ 2^30`,
`q = q0 - add_p` satisfies `-2^31 < -7 * 2^28 - 1 ≤ q < 7 * 2^28 < 2^31` (zero `s32` overflow). -/
theorem sgUpdateDe_q_s32_bounds (u v : Int) (d e : Nat)
    (hd : sgDeBound d) (he : sgDeBound e) (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    let (_, q) := sgUpdateDeCenter u v d e
    (-(7 * 2 ^ 28 : Int) - 1 ≤ q ∧ q < (7 * 2 ^ 28 : Int) ∧
      -(2 ^ 31 : Int) ≤ q ∧ q < (2 ^ 31 : Int)) := by
  unfold sgUpdateDeCenter sgDeBound at *
  dsimp only
  let B : Nat := 7 * 2 ^ 253 - 1
  have ⟨_, _⟩ := int_mul_abs_le u d B (by omega)
  have ⟨_, _⟩ := int_mul_abs_le v e B (by omega)
  have hsum := Int.mul_le_mul_of_nonneg_right
    (a := (u.natAbs : Int) + (v.natAbs : Int)) (b := (2 ^ 30 : Int))
    (by omega) (Int.natCast_nonneg B)
  have hdist : (u.natAbs : Int) * (B : Int) + (v.natAbs : Int) * (B : Int) =
      ((u.natAbs : Int) + (v.natAbs : Int)) * (B : Int) := (Int.add_mul ..).symm
  have hB_lt : (2 ^ 30 : Int) * (B : Int) < (7 * 2 ^ 283 : Int) := by decide
  omega

/-- Exact single-pass no-overflow / no-underflow & invariant preservation theorem:
`0 < sgUpdateDe u v d e < 7 * 2^253 < 2^256`. -/
theorem sgUpdateDe_no_overflow_and_preserves_bound (u v : Int) (d e : Nat)
    (hd : sgDeBound d) (he : sgDeBound e) (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    0 < sgUpdateDe u v d e ∧
    sgUpdateDe u v d e < (7 * 2 ^ 253 : Int) ∧
    sgDeBound (sgUpdateDe u v d e).toNat := by
  have ha := sgUpdateDe_centered_interval u v d e
  have hq := sgUpdateDe_q_s32_bounds u v d e hd he huv
  unfold sgUpdateDe sgDeBound at *
  rcases hc : sgUpdateDeCenter u v d e with ⟨a', q⟩
  rw [hc] at ha hq
  dsimp only at ha hq ⊢
  omega

/-- Exact identity for `sg_update_de`: `sgUpdateDe u v d e = (u * d + v * e) - p25519 * q`. -/
theorem sgUpdateDe_eq_sub_mul_p (u v : Int) (d e : Nat) :
    let (_, q) := sgUpdateDeCenter u v d e
    sgUpdateDe u v d e = u * (d : Int) + v * (e : Int) - (p25519 : Int) * q := by
  unfold sgUpdateDe sgUpdateDeCenter
  dsimp only
  have hp : (p25519 : Int) = (2 ^ 255 : Int) - 19 := by
    unfold p25519
    omega
  rw [hp]
  omega

/-- Modular congruence modulo `p25519` of `sg_update_de`. -/
theorem sgUpdateDe_mod_p25519 (u v : Int) (d e : Nat) :
    sgUpdateDe u v d e % (p25519 : Int) = (u * (d : Int) + v * (e : Int)) % (p25519 : Int) := by
  have h := sgUpdateDe_eq_sub_mul_p u v d e
  rcases hc : sgUpdateDeCenter u v d e with ⟨a', q⟩
  rw [hc] at h
  dsimp only at h
  rw [h, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]

/-- Single-pass 256-bit two's-complement addition exactness (`.Lde_addm`):
adding `(19 * q) mod 2^256` to `a'` modulo `2^256` equals `sgUpdateDe u v d e` with zero
extra carry/borrow correction. -/
theorem sgUpdateDe_twos_comp_256 (u v : Int) (d e : Nat)
    (hd : sgDeBound d) (he : sgDeBound e) (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    let (a', q) := sgUpdateDeCenter u v d e
    ((a' + (19 * q) % (2 ^ 256 : Int)) % (2 ^ 256 : Int)) = sgUpdateDe u v d e := by
  have hb := sgUpdateDe_no_overflow_and_preserves_bound u v d e hd he huv
  unfold sgUpdateDe at hb ⊢
  rcases hc : sgUpdateDeCenter u v d e with ⟨a', q⟩
  rw [hc] at hb
  dsimp only at hb ⊢
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Firmware pre-scaled SafeGCD initial constant `e_0 = 2^(-590) mod p25519`
(`const_inv2_590` in `ed25519_4core_tables.inc` and `x25519_tput_1core_sg.S`). -/
def constInv2_590 : Nat :=
  0x276508b2417706156c6c893805ac5242a8c68f3f1d132595a0f99e2375022099

/-- Exact inverse specification of `constInv2_590` and initial `sgDeBound` membership. -/
theorem constInv2_590_spec :
    constInv2_590 < p25519 ∧ sgDeBound constInv2_590 ∧
    (constInv2_590 * 2 ^ 590) % p25519 = 1 := by
  have hp : 2 ^ 255 = p25519 + 19 := by
    unfold p25519
    omega
  have h19 : 19 < p25519 := by
    unfold p25519
    omega
  have h255 : 2 ^ 255 % p25519 = 19 := by
    rw [hp, Nat.add_mod_left, Nat.mod_eq_of_lt h19]
  refine ⟨?_, ?_, ?_⟩
  · unfold constInv2_590 p25519
    omega
  · unfold sgDeBound constInv2_590
    omega
  · rw [show (590 : Nat) = 255 + 255 + 80 from rfl, Nat.pow_add, Nat.pow_add,
      Nat.mul_mod, Nat.mul_mod (2 ^ 255 * 2 ^ 255), Nat.mul_mod (2 ^ 255), h255]
    have hprod : constInv2_590 % p25519 *
        (19 * 19 % p25519 * (2 ^ 80 % p25519) % p25519) =
        134318021326656957252880923 * p25519 + 1 := by
      unfold constInv2_590 p25519
      omega
    rw [hprod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- SafeGCD `d, e` loop invariant step: if `d * z ≡ 2^s * f (mod p)`, `e * z ≡ 2^s * g (mod p)`,
and `2^k * f' = u * f + v * g`, then `sgUpdateDe u v d e * z ≡ 2^(s + k) * f' (mod p)`. -/
theorem safegcd_de_invariant_step (u v f g f' z : Int) (d e : Nat) (s k : Nat)
    (hdz : ((d : Int) * z) % (p25519 : Int) = ((2 ^ s : Int) * f) % (p25519 : Int))
    (hez : ((e : Int) * z) % (p25519 : Int) = ((2 ^ s : Int) * g) % (p25519 : Int))
    (hfg : (2 ^ k : Int) * f' = u * f + v * g) :
    (sgUpdateDe u v d e * z) % (p25519 : Int) =
      ((2 ^ (s + k) : Int) * f') % (p25519 : Int) := by
  have hre : (u * (d : Int) + v * (e : Int)) * z =
      u * ((d : Int) * z) + v * ((e : Int) * z) := by grind
  rw [Int.mul_emod, sgUpdateDe_mod_p25519, ← Int.mul_emod, hre, Int.add_emod,
    Int.mul_emod u, Int.mul_emod v, hdz, hez, ← Int.mul_emod u, ← Int.mul_emod v, ← Int.add_emod]
  congr 1
  rw [Int.pow_add]
  grind

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
