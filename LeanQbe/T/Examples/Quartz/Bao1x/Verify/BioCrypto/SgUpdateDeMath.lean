/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-! # `b30`-Centered Single-Pass `sg_update_de` Arithmetic Foundations -/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## `b30`-Centered Single-Pass `sg_update_de` -/

/-- Self-preserving SafeGCD `de` bound (`< 7 * 2^253 < 2^256`). -/
def sgDeBound (x : Nat) : Prop := x < 7 * 2 ^ 253

/-- `b30`-centered limb-7 adjustment intermediate `(a', q)` of `sg_update_de`. -/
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

section
variable (u v : Int) (d e : Nat)

theorem sgUpdateDe_centered_interval :
    let (a', _) := sgUpdateDeCenter u v d e
    (2 ^ 254 : Int) ≤ a' ∧ a' < 3 * (2 ^ 254 : Int) := by
  grind [sgUpdateDeCenter]

theorem sgUpdateDe_q_s32_bounds
    (hd : sgDeBound d) (he : sgDeBound e) (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    let (_, q) := sgUpdateDeCenter u v d e
    (-(7 * 2 ^ 28 : Int) - 1 ≤ q ∧ q < (7 * 2 ^ 28 : Int) ∧
      -(2 ^ 31 : Int) ≤ q ∧ q < (2 ^ 31 : Int)) := by
  have := Nat.mul_le_mul_left u.natAbs (Nat.le_sub_one_of_lt hd)
  have := Nat.mul_le_mul_left v.natAbs (Nat.le_sub_one_of_lt he)
  have := Nat.mul_le_mul_right (7 * 2 ^ 253 - 1) huv
  have := Int.natAbs_mul u d
  have := Int.natAbs_mul v e
  grind [sgUpdateDeCenter]

theorem sgUpdateDe_no_overflow_and_preserves_bound
    (hd : sgDeBound d) (he : sgDeBound e) (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    0 < sgUpdateDe u v d e ∧
    sgUpdateDe u v d e < (7 * 2 ^ 253 : Int) ∧
    sgDeBound (sgUpdateDe u v d e).toNat := by
  have := sgUpdateDe_centered_interval u v d e
  have := sgUpdateDe_q_s32_bounds u v d e hd he huv
  grind [sgUpdateDe, sgDeBound]

theorem sgUpdateDe_eq_sub_mul_p :
    let (_, q) := sgUpdateDeCenter u v d e
    sgUpdateDe u v d e = u * (d : Int) + v * (e : Int) - (p25519 : Int) * q := by
  grind [sgUpdateDe, sgUpdateDeCenter, p25519]

theorem sgUpdateDe_mod_p25519 :
    sgUpdateDe u v d e % (p25519 : Int) = (u * (d : Int) + v * (e : Int)) % (p25519 : Int) := by
  rw [sgUpdateDe_eq_sub_mul_p, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]

theorem sgUpdateDe_twos_comp_256
    (hd : sgDeBound d) (he : sgDeBound e) (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    let (a', q) := sgUpdateDeCenter u v d e
    ((a' + (19 * q) % (2 ^ 256 : Int)) % (2 ^ 256 : Int)) = sgUpdateDe u v d e := by
  have := sgUpdateDe_no_overflow_and_preserves_bound u v d e hd he huv
  grind [sgUpdateDe]

end

/-- Firmware pre-scaled SafeGCD initial constant `e_0 = 2^(-590) mod p25519`. -/
def constInv2_590 : Nat :=
  0x276508b2417706156c6c893805ac5242a8c68f3f1d132595a0f99e2375022099

theorem constInv2_590_spec :
    constInv2_590 < p25519 ∧ sgDeBound constInv2_590 ∧
    (constInv2_590 * 2 ^ 590) % p25519 = 1 := by
  have h255 : 2 ^ 255 % p25519 = 19 := by grind [p25519]
  refine ⟨by grind [constInv2_590, p25519], by grind [sgDeBound, constInv2_590], ?_⟩
  rw [show 590 = 255 + 255 + 80 from rfl, Nat.pow_add, Nat.pow_add,
    Nat.mul_mod, Nat.mul_mod (2 ^ 255 * 2 ^ 255), Nat.mul_mod (2 ^ 255), h255]
  grind [constInv2_590, p25519]

theorem safegcd_de_invariant_step (u v f g f' z : Int) (d e : Nat) (s k : Nat)
    (hdz : ((d : Int) * z) % (p25519 : Int) = ((2 ^ s : Int) * f) % (p25519 : Int))
    (hez : ((e : Int) * z) % (p25519 : Int) = ((2 ^ s : Int) * g) % (p25519 : Int))
    (hfg : (2 ^ k : Int) * f' = u * f + v * g) :
    (sgUpdateDe u v d e * z) % (p25519 : Int) =
      ((2 ^ (s + k) : Int) * f') % (p25519 : Int) := by
  rw [Int.mul_emod, sgUpdateDe_mod_p25519, ← Int.mul_emod, Int.add_mul,
    Int.mul_assoc, Int.mul_assoc, Int.add_emod, Int.mul_emod u, Int.mul_emod v,
    hdz, hez, ← Int.mul_emod u, ← Int.mul_emod v, ← Int.add_emod]
  congr 1
  rw [Int.pow_add]
  grind

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
