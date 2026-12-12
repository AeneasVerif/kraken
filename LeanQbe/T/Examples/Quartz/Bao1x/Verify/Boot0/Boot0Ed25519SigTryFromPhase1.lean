/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarProof

/-!
# Phase-2B Tier 2D (Part 1): `InternalSignature::try_from` Algebra, `Scalar29` Unpacking,
& Inline `montgomery_mul(s, R)` Phase 1 (`0x6001_1cf6..0x6001_207a`, `265` insns)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromPhase1`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, 100% self-contained over `Boot0Ed25519ScalarProof`:
1. Constant `scalarR = 2^261 mod edL` (`scalarR_val`, `scalarR_lt_29`), 8-word-to-9-limb unpacking
   (`unpackWords8ToScalar29`, `unpackWords8ToScalar29_val`), exact reduction identity
   `scalar_mont_mul_R_eq_mod_L`, and RFC 8032 canonical biconditional `canonical_bytes_iff_lt_edL`.
2. Shift-multiplication identities for `R_5=R_6=R_7=2^29-1` & `R_8=2^20-1` (`u64_mul_m29_lo`,
   `u64_mul_m20_lo`, `shl29_unpack_eq`, `shl20_unpack_eq`) + `montP0_hi_eq_zero`.
3. Phase 1 of inline `montgomery_mul(s, R)` (`0x6001_1cf6..0x6001_207a`, `265` branchless RV32IMAC
   insns in 4 `<= 67`-insn sub-traces) → `sigTryFrom_phase1_correct`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Pure Algebraic Specs: `scalarR = 2^261 mod edL`, Unpacking, & Canonical Biconditional -/

/-- Radix-`2^29` Montgomery constant `R = 2^261 mod edL` in `InternalSignature::try_from`. -/
@[expose] def scalarR (i : Fin 9) : BitVec 32 :=
  match i.val with
  | 0 => 0x114df9ed#32
  | 1 => 0x1a617303#32
  | 2 => 0x0f7c098c#32
  | 3 => 0x16793167#32
  | 4 => 0x1ffd656e#32
  | 5 => 0x1fffffff#32
  | 6 => 0x1fffffff#32
  | 7 => 0x1fffffff#32
  | _ => 0x000fffff#32

theorem scalarR_lt_29 (i : Fin 9) : (scalarR i).toNat < 2 ^ 29 :=
  (show ∀ k : Fin 9, (scalarR k).toNat < 2 ^ 29 by decide) i

theorem scalarR_val : scalar29Val scalarR = 2 ^ 261 % edL := by decide

/-- Exact bit-level unpacking of 8 little-endian `u32` words into 9 radix-`2^29` `Scalar29` limbs,
matching instructions `0x6001_1cf6..0x6001_1e4c` verbatim. -/
@[expose] def unpackWords8ToScalar29 (w : Fin 8 → BitVec 32) (i : Fin 9) : BitVec 32 :=
  match i.val with
  | 0 => w ⟨0, by decide⟩ &&& SCALAR_M29
  | 1 => ((w ⟨1, by decide⟩ <<< 3) ||| (w ⟨0, by decide⟩).ushiftRight 29) &&& SCALAR_M29
  | 2 => ((w ⟨2, by decide⟩ <<< 6) ||| (w ⟨1, by decide⟩).ushiftRight 26) &&& SCALAR_M29
  | 3 => ((w ⟨3, by decide⟩ <<< 9) ||| (w ⟨2, by decide⟩).ushiftRight 23) &&& SCALAR_M29
  | 4 => ((w ⟨4, by decide⟩ <<< 12) ||| (w ⟨3, by decide⟩).ushiftRight 20) &&& SCALAR_M29
  | 5 => ((w ⟨5, by decide⟩ <<< 15) ||| (w ⟨4, by decide⟩).ushiftRight 17) &&& SCALAR_M29
  | 6 => ((w ⟨6, by decide⟩ <<< 18) ||| (w ⟨5, by decide⟩).ushiftRight 14) &&& SCALAR_M29
  | 7 => ((w ⟨7, by decide⟩ <<< 21) ||| (w ⟨6, by decide⟩).ushiftRight 11) &&& SCALAR_M29
  | _ => (w ⟨7, by decide⟩).ushiftRight 8

private theorem bv32_and_m29_toNat (x : BitVec 32) :
    (x &&& SCALAR_M29).toNat = x.toNat % 2 ^ 29 := by
  have hm : SCALAR_M29 = BitVec.ofNat 32 (2 ^ 29 - 1) := rfl
  rw [hm, BitVec.toNat_and, show (BitVec.ofNat 32 (2 ^ 29 - 1)).toNat = 2 ^ 29 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_shr_toNat_stf (x : BitVec 32) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = x.toNat / 2 ^ k
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem unpackWords8ToScalar29_lt_29 (w : Fin 8 → BitVec 32) (i : Fin 9) :
    (unpackWords8ToScalar29 w i).toNat < 2 ^ 29 := by
  have hAnd : ∀ x : BitVec 32, (x &&& SCALAR_M29).toNat < 2 ^ 29 := fun x => by
    rw [bv32_and_m29_toNat]; exact Nat.mod_lt _ (by decide)
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact hAnd _
  | 8, _ =>
    change ((w ⟨7, by decide⟩).ushiftRight 8).toNat < 2 ^ 29
    rw [bv32_shr_toNat_stf]
    have h8 := Nat.div_lt_of_lt_mul
      (Nat.lt_of_lt_of_le (w ⟨7, by decide⟩).isLt (by decide : 2 ^ 32 ≤ 2 ^ 8 * 2 ^ 24))
    exact Nat.lt_trans h8 (by decide)
  | _ + 9, h => exact absurd h (by omega)

theorem unpackWords8ToScalar29_lt_24_8 (w : Fin 8 → BitVec 32) :
    (unpackWords8ToScalar29 w (f9 8)).toNat < 2 ^ 24 := by
  change ((w ⟨7, by decide⟩).ushiftRight 8).toNat < 2 ^ 24
  rw [bv32_shr_toNat_stf]
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (w ⟨7, by decide⟩).isLt (by decide))

private theorem unpack_limb_toNat (wHi wLo : BitVec 32) (k : Nat) (hk : 1 ≤ k) (hk21 : k ≤ 21) :
    (((wHi <<< k) ||| (wLo.ushiftRight (32 - k))) &&& SCALAR_M29).toNat =
      (wLo.toNat / 2 ^ (32 - k)) + (wHi.toNat % 2 ^ (29 - k)) * 2 ^ k := by
  have hMod : (((wHi <<< k) ||| (wLo.ushiftRight (32 - k))) &&& SCALAR_M29).toNat =
      ((wHi <<< k) ||| (wLo.ushiftRight (32 - k))).toNat % 2 ^ 29 := bv32_and_m29_toNat _
  have hDisj : (wHi <<< k) &&& (wLo.ushiftRight (32 - k)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_zero]
    change ((wHi <<< k) &&& (wLo >>> (32 - k))).getLsbD i = false
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hlt : i < k
    · simp [hlt]
    · have hge : 32 ≤ (32 - k) + i := by omega
      have hPow : wLo.toNat < 2 ^ ((32 - k) + i) :=
        Nat.lt_of_lt_of_le wLo.isLt (Nat.pow_le_pow_right (by decide) hge)
      have hf : wLo.getLsbD ((32 - k) + i) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hPow]; rfl
      simp [hf]
  have hOr : ((wHi <<< k) ||| (wLo.ushiftRight (32 - k))).toNat =
      (wHi <<< k).toNat + (wLo.ushiftRight (32 - k)).toNat := by
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hDisj, BitVec.toNat_add]
    have hShrLt : (wLo.ushiftRight (32 - k)).toNat < 2 ^ k := by
      rw [bv32_shr_toNat_stf]
      refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le wLo.isLt ?_)
      rw [← Nat.pow_add, show (32 - k) + k = 32 by omega]; exact Nat.le_refl _
    have hShlMul : (wHi <<< k).toNat = (wHi.toNat % 2 ^ (32 - k)) * 2 ^ k := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have h32 : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by
        rw [← Nat.pow_add, show (32 - k) + k = 32 by omega]
      rw [h32, Nat.mul_mod_mul_right]
    have hLt32 : (wHi <<< k).toNat + (wLo.ushiftRight (32 - k)).toNat < 2 ^ 32 := by
      rw [hShlMul]
      have hq : wHi.toNat % 2 ^ (32 - k) + 1 ≤ 2 ^ (32 - k) :=
        Nat.mod_lt _ (Nat.two_pow_pos _)
      have h1 := Nat.mul_le_mul_right (2 ^ k) hq
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show (32 - k) + k = 32 by omega] at h1
      omega
    exact Nat.mod_eq_of_lt hLt32
  rw [hMod, hOr, bv32_shr_toNat_stf, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h29 : 2 ^ 29 = 2 ^ (29 - k) * 2 ^ k := by
    rw [← Nat.pow_add, show (29 - k) + k = 29 by omega]
  have hDvd : 2 ^ 29 ∣ 2 ^ 32 := ⟨2 ^ 3, by decide⟩
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hDvd, h29, Nat.mul_mod_mul_right]
  have hShrLt : wLo.toNat / 2 ^ (32 - k) < 2 ^ k := by
    refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le wLo.isLt ?_)
    rw [← Nat.pow_add, show (32 - k) + k = 32 by omega]; exact Nat.le_refl _
  have h29ge : 2 ^ k ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hShrLt (by rw [← h29]; exact h29ge))]
  have hSumLt : wHi.toNat % 2 ^ (29 - k) * 2 ^ k + wLo.toNat / 2 ^ (32 - k) <
      2 ^ (29 - k) * 2 ^ k := by
    have hq : wHi.toNat % 2 ^ (29 - k) + 1 ≤ 2 ^ (29 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h1 := Nat.mul_le_mul_right (2 ^ k) hq
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  rw [Nat.mod_eq_of_lt hSumLt, Nat.add_comm]

/-- **Exact Integer Value of `unpackWords8ToScalar29`:** Equals the 256-bit little-endian integer
value of the 8 `u32` words! -/
theorem unpackWords8ToScalar29_val (w : Fin 8 → BitVec 32) :
    scalar29Val (unpackWords8ToScalar29 w) =
      (w ⟨0, by decide⟩).toNat + (w ⟨1, by decide⟩).toNat * 2 ^ 32 +
      (w ⟨2, by decide⟩).toNat * 2 ^ 64 + (w ⟨3, by decide⟩).toNat * 2 ^ 96 +
      (w ⟨4, by decide⟩).toNat * 2 ^ 128 + (w ⟨5, by decide⟩).toNat * 2 ^ 160 +
      (w ⟨6, by decide⟩).toNat * 2 ^ 192 + (w ⟨7, by decide⟩).toNat * 2 ^ 224 := by
  unfold scalar29Val
  have e0 : (unpackWords8ToScalar29 w (f9 0)).toNat = (w ⟨0, by decide⟩).toNat % 2 ^ 29 :=
    bv32_and_m29_toNat _
  have e1 : (unpackWords8ToScalar29 w (f9 1)).toNat =
      (w ⟨0, by decide⟩).toNat / 2 ^ 29 + (w ⟨1, by decide⟩).toNat % 2 ^ 26 * 2 ^ 3 :=
    unpack_limb_toNat (w ⟨1, by decide⟩) (w ⟨0, by decide⟩) 3 (by decide) (by decide)
  have e2 : (unpackWords8ToScalar29 w (f9 2)).toNat =
      (w ⟨1, by decide⟩).toNat / 2 ^ 26 + (w ⟨2, by decide⟩).toNat % 2 ^ 23 * 2 ^ 6 :=
    unpack_limb_toNat (w ⟨2, by decide⟩) (w ⟨1, by decide⟩) 6 (by decide) (by decide)
  have e3 : (unpackWords8ToScalar29 w (f9 3)).toNat =
      (w ⟨2, by decide⟩).toNat / 2 ^ 23 + (w ⟨3, by decide⟩).toNat % 2 ^ 20 * 2 ^ 9 :=
    unpack_limb_toNat (w ⟨3, by decide⟩) (w ⟨2, by decide⟩) 9 (by decide) (by decide)
  have e4 : (unpackWords8ToScalar29 w (f9 4)).toNat =
      (w ⟨3, by decide⟩).toNat / 2 ^ 20 + (w ⟨4, by decide⟩).toNat % 2 ^ 17 * 2 ^ 12 :=
    unpack_limb_toNat (w ⟨4, by decide⟩) (w ⟨3, by decide⟩) 12 (by decide) (by decide)
  have e5 : (unpackWords8ToScalar29 w (f9 5)).toNat =
      (w ⟨4, by decide⟩).toNat / 2 ^ 17 + (w ⟨5, by decide⟩).toNat % 2 ^ 14 * 2 ^ 15 :=
    unpack_limb_toNat (w ⟨5, by decide⟩) (w ⟨4, by decide⟩) 15 (by decide) (by decide)
  have e6 : (unpackWords8ToScalar29 w (f9 6)).toNat =
      (w ⟨5, by decide⟩).toNat / 2 ^ 14 + (w ⟨6, by decide⟩).toNat % 2 ^ 11 * 2 ^ 18 :=
    unpack_limb_toNat (w ⟨6, by decide⟩) (w ⟨5, by decide⟩) 18 (by decide) (by decide)
  have e7 : (unpackWords8ToScalar29 w (f9 7)).toNat =
      (w ⟨6, by decide⟩).toNat / 2 ^ 11 + (w ⟨7, by decide⟩).toNat % 2 ^ 8 * 2 ^ 21 :=
    unpack_limb_toNat (w ⟨7, by decide⟩) (w ⟨6, by decide⟩) 21 (by decide) (by decide)
  have e8 : (unpackWords8ToScalar29 w (f9 8)).toNat = (w ⟨7, by decide⟩).toNat / 2 ^ 8 :=
    bv32_shr_toNat_stf _ 8
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  have hd : ∀ (x k : Nat), x % 2 ^ k + x / 2 ^ k * 2 ^ k = x := fun x k => by
    rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod x (2 ^ k)
  have st : ∀ (A B x d p q : Nat), p + d = q →
      (A + (x % 2 ^ d) * 2 ^ p) + (x / 2 ^ d + B) * 2 ^ q = A + x * 2 ^ p + B * 2 ^ q := by
    intro A B x d p q hpq; subst hpq
    rw [Nat.add_mul, Nat.pow_add, ← Nat.mul_assoc (x / 2 ^ d) (2 ^ p) (2 ^ d),
        Nat.mul_right_comm (x / 2 ^ d) (2 ^ p) (2 ^ d), ← Nat.add_assoc,
        Nat.add_assoc A, ← Nat.add_mul, hd]
  have s0 : (w ⟨0, by decide⟩).toNat % 2 ^ 29 +
      ((w ⟨0, by decide⟩).toNat / 2 ^ 29 + (w ⟨1, by decide⟩).toNat % 2 ^ 26 * 2 ^ 3) * 2 ^ 29 =
      (w ⟨0, by decide⟩).toNat + (w ⟨1, by decide⟩).toNat % 2 ^ 26 * 2 ^ 32 := by
    rw [Nat.add_mul, ← Nat.add_assoc, hd, Nat.mul_assoc, ← Nat.pow_add]
  have s1 : ∀ (A x d p q : Nat), p + d = q →
      (A + (x % 2 ^ d) * 2 ^ p) + (x / 2 ^ d) * 2 ^ q = A + x * 2 ^ p := by
    intro A x d p q hpq; subst hpq
    rw [Nat.pow_add, ← Nat.mul_assoc (x / 2 ^ d) (2 ^ p) (2 ^ d),
        Nat.mul_right_comm (x / 2 ^ d) (2 ^ p) (2 ^ d), Nat.add_assoc A, ← Nat.add_mul, hd]
  rw [s0]
  have t1 : ∀ (A : Nat), A + (w ⟨1, by decide⟩).toNat % 2 ^ 26 * 2 ^ 32 +
      ((w ⟨1, by decide⟩).toNat / 2 ^ 26 + (w ⟨2, by decide⟩).toNat % 2 ^ 23 * 2 ^ 6) * 2 ^ 58 =
      A + (w ⟨1, by decide⟩).toNat * 2 ^ 32 +
        (w ⟨2, by decide⟩).toNat % 2 ^ 23 * 2 ^ 64 := fun A => by
    rw [st A _ _ 26 32 58 rfl, Nat.mul_assoc, ← Nat.pow_add]
  have t2 : ∀ (A : Nat), A + (w ⟨2, by decide⟩).toNat % 2 ^ 23 * 2 ^ 64 +
      ((w ⟨2, by decide⟩).toNat / 2 ^ 23 + (w ⟨3, by decide⟩).toNat % 2 ^ 20 * 2 ^ 9) * 2 ^ 87 =
      A + (w ⟨2, by decide⟩).toNat * 2 ^ 64 +
        (w ⟨3, by decide⟩).toNat % 2 ^ 20 * 2 ^ 96 := fun A => by
    rw [st A _ _ 23 64 87 rfl, Nat.mul_assoc, ← Nat.pow_add]
  have t3 : ∀ (A : Nat), A + (w ⟨3, by decide⟩).toNat % 2 ^ 20 * 2 ^ 96 +
      ((w ⟨3, by decide⟩).toNat / 2 ^ 20 + (w ⟨4, by decide⟩).toNat % 2 ^ 17 * 2 ^ 12) * 2 ^ 116 =
      A + (w ⟨3, by decide⟩).toNat * 2 ^ 96 +
        (w ⟨4, by decide⟩).toNat % 2 ^ 17 * 2 ^ 128 := fun A => by
    rw [st A _ _ 20 96 116 rfl, Nat.mul_assoc, ← Nat.pow_add]
  have t4 : ∀ (A : Nat), A + (w ⟨4, by decide⟩).toNat % 2 ^ 17 * 2 ^ 128 +
      ((w ⟨4, by decide⟩).toNat / 2 ^ 17 + (w ⟨5, by decide⟩).toNat % 2 ^ 14 * 2 ^ 15) * 2 ^ 145 =
      A + (w ⟨4, by decide⟩).toNat * 2 ^ 128 +
        (w ⟨5, by decide⟩).toNat % 2 ^ 14 * 2 ^ 160 := fun A => by
    rw [st A _ _ 17 128 145 rfl, Nat.mul_assoc, ← Nat.pow_add]
  have t5 : ∀ (A : Nat), A + (w ⟨5, by decide⟩).toNat % 2 ^ 14 * 2 ^ 160 +
      ((w ⟨5, by decide⟩).toNat / 2 ^ 14 + (w ⟨6, by decide⟩).toNat % 2 ^ 11 * 2 ^ 18) * 2 ^ 174 =
      A + (w ⟨5, by decide⟩).toNat * 2 ^ 160 +
        (w ⟨6, by decide⟩).toNat % 2 ^ 11 * 2 ^ 192 := fun A => by
    rw [st A _ _ 14 160 174 rfl, Nat.mul_assoc, ← Nat.pow_add]
  have t6 : ∀ (A : Nat), A + (w ⟨6, by decide⟩).toNat % 2 ^ 11 * 2 ^ 192 +
      ((w ⟨6, by decide⟩).toNat / 2 ^ 11 + (w ⟨7, by decide⟩).toNat % 2 ^ 8 * 2 ^ 21) * 2 ^ 203 =
      A + (w ⟨6, by decide⟩).toNat * 2 ^ 192 +
        (w ⟨7, by decide⟩).toNat % 2 ^ 8 * 2 ^ 224 := fun A => by
    rw [st A _ _ 11 192 203 rfl, Nat.mul_assoc, ← Nat.pow_add]
  rw [t1, t2, t3, t4, t5, t6, s1 _ _ 8 224 232 rfl]

private theorem scalar29Val_lt_256 (s : Fin 9 → BitVec 32)
    (hS : ∀ i : Fin 9, (s i).toNat < 2 ^ 29) (hS8 : (s (f9 8)).toNat < 2 ^ 24) :
    scalar29Val s < 2 ^ 256 := by
  unfold scalar29Val
  have step : ∀ {acc v p : Nat}, acc < 2 ^ p → v < 2 ^ 29 → acc + v * 2 ^ p < 2 ^ (p + 29) := by
    intro acc v p ha hv
    have h1 := Nat.mul_le_mul_right (2 ^ p) (show v + 1 ≤ 2 ^ 29 from hv)
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm 29 p] at h1; omega
  have b1 := step (hS (f9 0)) (hS (f9 1))
  have b2 := step b1 (hS (f9 2)); have b3 := step b2 (hS (f9 3)); have b4 := step b3 (hS (f9 4))
  have b5 := step b4 (hS (f9 5)); have b6 := step b5 (hS (f9 6)); have b7 := step b6 (hS (f9 7))
  have h8 := Nat.mul_le_mul_right (2 ^ 232) (show (s (f9 8)).toNat + 1 ≤ 2 ^ 24 from hS8)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show 24 + 232 = 256 by decide] at h8
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right b7 _) (by rw [Nat.add_comm] at h8; exact h8)

/-- **Exact Modular Reduction Identity (`scalar_mont_mul_R_eq_mod_L`, `<= std3`):**
For ANY 256-bit `Scalar29` `s` (`limbs 0..7 < 2^29`, `limb 8 < 2^24`),
`dalekScalarMontMulSpec s scalarR` equals `scalar29Val s % edL` with all limbs `< 2^29` and
top limb `< 2^24`! -/
theorem scalar_mont_mul_R_eq_mod_L (s : Fin 9 → BitVec 32)
    (hS : ∀ i : Fin 9, (s i).toNat < 2 ^ 29) (hS8 : (s (f9 8)).toNat < 2 ^ 24) :
    let out := dalekScalarMontMulSpec s scalarR
    (∀ i : Fin 9, (out i).toNat < 2 ^ 29) ∧
    (out (f9 8)).toNat < 2 ^ 24 ∧
    scalar29Val out = scalar29Val s % edL := by
  intro out
  have hS261 : scalar29Val s < 2 ^ 261 :=
    Nat.lt_trans (scalar29Val_lt_256 s hS hS8) (by decide)
  have hRLt : scalar29Val scalarR < edL := by rw [scalarR_val]; exact Nat.mod_lt _ (by decide)
  have hProd : scalar29Val s * scalar29Val scalarR < edL * 2 ^ 261 := by
    rw [Nat.mul_comm edL (2 ^ 261)]
    exact Nat.mul_lt_mul_of_lt_of_lt hS261 hRLt
  obtain ⟨hOutLt, hOutCan, hOutMod⟩ :=
    dalekScalarMontMulSpec_mod_L s scalarR hS scalarR_lt_29 hProd
  have hInv : (0x64edb637937f48c1b0a73aa1c7fd1b5fd934be6d1d6d67ac7421b8f04c727e2 * 2 ^ 261) % edL =
      1 := by decide
  have hModEq : scalar29Val out % edL = scalar29Val s % edL := by
    have h1 : (2 ^ 261 * scalar29Val out) % edL = (2 ^ 261 * scalar29Val s) % edL := by
      rw [hOutMod, scalarR_val, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]
    let inv := 0x64edb637937f48c1b0a73aa1c7fd1b5fd934be6d1d6d67ac7421b8f04c727e2
    have hMul := congrArg (fun u => (inv * u) % edL) h1
    have hCan : ∀ x : Nat, (inv * ((2 ^ 261 * x) % edL)) % edL = x % edL := fun x => by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (inv * 2 ^ 261) x, hInv, Nat.one_mul, Nat.mod_mod]
    rw [hCan, hCan] at hMul; exact hMul
  have hOutEq : scalar29Val out = scalar29Val s % edL :=
    (Nat.mod_eq_of_lt hOutCan).symm.trans hModEq
  have hOut8 : (out (f9 8)).toNat < 2 ^ 24 := by
    have h1 : (out (f9 8)).toNat * 2 ^ 232 ≤ scalar29Val out := Nat.le_add_left _ _
    have h2 : edL < 2 ^ 24 * 2 ^ 232 := by decide
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans (Nat.lt_of_le_of_lt h1 hOutCan) h2)
  exact ⟨hOutLt, hOut8, hOutEq⟩

private theorem leBytesToNat_cons_eq (b : UInt8) (bs : List UInt8) :
    leBytesToNat (b :: bs) = b.toNat + 256 * leBytesToNat bs := rfl

private theorem leBytesToNat_inj_list : ∀ (l1 l2 : List UInt8),
    l1.length = l2.length → leBytesToNat l1 = leBytesToNat l2 → l1 = l2
  | [], [], _, _ => rfl
  | a :: t1, b :: t2, hLen, hVal => by
    rw [leBytesToNat_cons_eq, leBytesToNat_cons_eq] at hVal
    have ha := a.toNat_lt; have hb := b.toNat_lt
    have hNat : a.toNat = b.toNat := by omega
    have hAb : a = b := by cases a; cases b; congr 1; exact BitVec.eq_of_toNat_eq hNat
    have hT : leBytesToNat t1 = leBytesToNat t2 := by omega
    have hTl : t1 = t2 := leBytesToNat_inj_list t1 t2 (by simp at hLen; exact hLen) hT
    rw [hAb, hTl]

theorem leBytesToNat_inj_32 (a b : Nat → UInt8) :
    (∀ i < 32, a i = b i) ↔
      leBytesToNat ((List.range 32).map a) = leBytesToNat ((List.range 32).map b) := by
  constructor
  · intro h; congr 1; apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi; exact h i hi
  · intro h i hi
    have hL := leBytesToNat_inj_list ((List.range 32).map a) ((List.range 32).map b)
      (by simp) h
    have hE := congrArg (fun l => l.getD i 0) hL
    have hG : ∀ f : Nat → UInt8, ((List.range 32).map f).getD i 0 = f i := fun f => by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hG a, hG b] at hE; exact hE

/-- **RFC 8032 Canonical Check Biconditional (`canonical_bytes_iff_lt_edL`, `<= std3`):**
Comparing `outB` (whose LE integer value equals `leBytesToNat sB % edL`) byte-for-byte against
`sB` AND checking `sB 31 < 128` succeeds **if and only if** `leBytesToNat sB < edL`! -/
theorem canonical_bytes_iff_lt_edL (sB outB : Nat → UInt8)
    (hOut : leBytesToNat ((List.range 32).map outB) =
      leBytesToNat ((List.range 32).map sB) % edL) :
    ((∀ i < 32, outB i = sB i) ∧ (sB 31).toNat < 128) ↔
      leBytesToNat ((List.range 32).map sB) < edL := by
  constructor
  · rintro ⟨hEq, _⟩
    have hV := (leBytesToNat_inj_32 outB sB).mp hEq
    rw [← hV, hOut]; exact Nat.mod_lt _ (by decide)
  · intro hLt
    have hV : leBytesToNat ((List.range 32).map outB) = leBytesToNat ((List.range 32).map sB) :=
      hOut.trans (Nat.mod_eq_of_lt hLt)
    refine ⟨(leBytesToNat_inj_32 outB sB).mpr hV, ?_⟩
    have h31 : (sB 31).toNat * 2 ^ 248 ≤ leBytesToNat ((List.range 32).map sB) := by
      have hR : List.range 32 = List.range 31 ++ [31] := by decide
      rw [hR, List.map_append, List.map_cons, List.map_nil]
      have hApp : ∀ (l : List UInt8) (x : UInt8),
          x.toNat * 2 ^ (8 * l.length) ≤ leBytesToNat (l ++ [x]) := by
        intro l; induction l with
        | nil => intro x; simp [leBytesToNat]
        | cons h t ih =>
          intro x; simp only [List.cons_append, List.length_cons, leBytesToNat_cons_eq]
          have h1 := Nat.mul_le_mul_left 256 (ih x)
          rw [show 8 * (t.length + 1) = 8 + 8 * t.length by omega, Nat.pow_add,
              show 2 ^ 8 = 256 by decide, ← Nat.mul_assoc, Nat.mul_comm x.toNat 256,
              Nat.mul_assoc]
          exact Nat.le_trans h1 (Nat.le_add_left _ _)
      have h31' := hApp ((List.range 31).map sB) (sB 31)
      simp only [List.length_map, List.length_range] at h31'
      exact h31'
    have hEd : edL < 128 * 2 ^ 248 := by decide
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans (Nat.lt_of_le_of_lt h31 hLt) hEd)

/-! ## 2. Shift-Mul Identities (`R_5..R_8`) & `montP0_hi_eq_zero` -/

theorem montP0_hi_eq_zero (z : Fin 17 → BitVec 64) (h0 : (z (f17 0)).toNat < 2 ^ 58) :
    s64Hi (montP0 z).1 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have hn : (montP0 z).2.toNat < 2 ^ 29 := by
    change ((s64Lo (z (f17 0)) * SCALAR_LFACTOR) &&& SCALAR_M29).toNat < 2 ^ 29
    rw [bv32_and_m29_toNat]; exact Nat.mod_lt _ (by decide)
  have hL0 : (edL29 (f9 0)).toNat < 2 ^ 29 := by decide
  have hm : (mL64 (montP0 z).2 (f9 0)).toNat < 2 ^ 58 := by
    change ((montP0 z).2.zeroExtend 64 * (edL29 (f9 0)).zeroExtend 64).toNat < 2 ^ 58
    have hz1 : ((montP0 z).2.zeroExtend 64).toNat = (montP0 z).2.toNat := by
      change ((montP0 z).2.setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (montP0 z).2.isLt (by decide))]
    have hz2 : ((edL29 (f9 0)).zeroExtend 64).toNat = (edL29 (f9 0)).toNat := by decide
    have hlt64 : (montP0 z).2.toNat * (edL29 (f9 0)).toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hn hL0) (by decide)
    rw [BitVec.toNat_mul, hz1, hz2, Nat.mod_eq_of_lt hlt64]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hn hL0) (by decide)
  have hSum : (z (f17 0) + mL64 (montP0 z).2 (f9 0)).toNat < 2 ^ 59 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hShr : ((montP0 z).1).toNat < 2 ^ 32 := by
    change ((z (f17 0) + mL64 (montP0 z).2 (f9 0)) >>> 29).toNat < 2 ^ 32
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.lt_trans hSum (by decide))
  change (((montP0 z).1).extractLsb' 32 32).toNat = 0
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hShr]

theorem u64_mul_m29_lo (x : BitVec 32) :
    (x <<< 29) - x = s64Lo (x.zeroExtend 64 * (0x1fffffff#32 : BitVec 32).zeroExtend 64) := by
  rw [← u64_mul_lo_s]
  have hm : (0x1fffffff#32 : BitVec 32) = (1#32 <<< 29) - 1#32 := rfl
  have hsh : x * (1#32 <<< 29) = x <<< 29 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (1#32 <<< 29 : BitVec 32).toNat = 2 ^ 29 from rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hm, BitVec.mul_sub, BitVec.mul_one, hsh]

theorem u64_mul_m20_lo (x : BitVec 32) :
    (x <<< 20) - x = s64Lo (x.zeroExtend 64 * (0x000fffff#32 : BitVec 32).zeroExtend 64) := by
  rw [← u64_mul_lo_s]
  have hm : (0x000fffff#32 : BitVec 32) = (1#32 <<< 20) - 1#32 := rfl
  have hsh : x * (1#32 <<< 20) = x <<< 20 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (1#32 <<< 20 : BitVec 32).toNat = 2 ^ 20 from rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hm, BitVec.mul_sub, BitVec.mul_one, hsh]

theorem shl29_unpack_eq (wHi wLo : BitVec 32) (sh1 sh2 : Nat) (hsh : 3 ≤ sh1) :
    (wLo.ushiftRight sh2) <<< 29 =
      (((wHi <<< sh1) ||| (wLo.ushiftRight sh2)) &&& SCALAR_M29) <<< 29 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_or, hi, decide_true,
             Bool.true_and]
  by_cases h29 : i < 29
  · simp [h29]
  · have hlt3 : i - 29 < 3 := by omega
    have hM : (SCALAR_M29 : BitVec 32).getLsbD (i - 29) = true := by
      match h : i - 29 with | 0 | 1 | 2 => rfl | _ + 3 => omega
    have hHi : ¬(sh1 ≤ i - 29) := by omega
    simp [h29, hM, hHi]

theorem shl20_unpack_eq (wHi wLo : BitVec 32) (sh1 sh2 : Nat) (hsh : 12 ≤ sh1) :
    (wLo.ushiftRight sh2) <<< 20 =
      (((wHi <<< sh1) ||| (wLo.ushiftRight sh2)) &&& SCALAR_M29) <<< 20 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_or, hi, decide_true,
             Bool.true_and]
  by_cases h20 : i < 20
  · simp [h20]
  · have hlt12 : i - 20 < 12 := by omega
    have hM : (SCALAR_M29 : BitVec 32).getLsbD (i - 20) = true := by
      match h : i - 20 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl | _ + 12 => omega
    have hHi : ¬(sh1 ≤ i - 20) := by omega
    simp [h20, hM, hHi]

/-! ## 3. Phase 1 of Inline `montgomery_mul(s, R)` (`0x6001_1cf6..0x6001_207a`, `265` insns) -/

private noncomputable def tr_stf_p1_1 : List (BitVec 32 × Nat × Operation) := [
  (0x60011cf6#32, 4, .LUI .t0 (.int64 0x20000)), (0x60011cfa#32, 4, .LW .a0 ⟨.sp, (.int64 360)⟩),
  (0x60011cfe#32, 4, .LW .s5 ⟨.sp, (.int64 364)⟩), (0x60011d02#32, 4, .LW .t5 ⟨.sp, (.int64 368)⟩),
  (0x60011d06#32, 4, .LW .t1 ⟨.sp, (.int64 372)⟩), (0x60011d0a#32, 4, .LW .t6 ⟨.sp, (.int64 376)⟩),
  (0x60011d0e#32, 4, .LW .s2 ⟨.sp, (.int64 380)⟩), (0x60011d12#32, 4, .LW .a1 ⟨.sp, (.int64 384)⟩),
  (0x60011d16#32, 4, .SW .a1 ⟨.sp, (.int64 352)⟩), (0x60011d1a#32, 4, .LW .a1 ⟨.sp, (.int64 388)⟩),
  (0x60011d1e#32, 4, .SW .a1 ⟨.sp, (.int64 344)⟩), (0x60011d22#32, 4, .LUI .a6 (.int64 0x114e0)),
  (0x60011d26#32, 4, .LUI .a7 (.int64 0x1a617)), (0x60011d2a#32, 4, .LUI .t2 (.int64 0xf7c1)),
  (0x60011d2e#32, 4, .LUI .t3 (.int64 0x16793)), (0x60011d32#32, 4, .LUI .t4 (.int64 0x1ffd6)),
  (0x60011d36#32, 4, .LUI .a2 (.int64 0x314e0)), (0x60011d3a#32, 4, .LUI .a3 (.int64 0x3a617)),
  (0x60011d3e#32, 4, .LUI .a4 (.int64 0x2f7c1)), (0x60011d42#32, 4, .LUI .s1 (.int64 0x16893)),
  (0x60011d46#32, 4, .ADDI .s8 .t0 (.int64 (-1))),
  (0x60011d4a#32, 4, .ADDI .a5 .a6 (.int64 (-1555))),
  (0x60011d4e#32, 4, .ADDI .t0 .a7 (.int64 771)),
  (0x60011d52#32, 4, .ADDI .a6 .t2 (.int64 (-1652))),
  (0x60011d56#32, 4, .ADDI .a7 .t3 (.int64 359)), (0x60011d5a#32, 4, .ADDI .s10 .t4 (.int64 1390)),
  (0x60011d5e#32, 4, .ADDI .s4 .a2 (.int64 (-1556))),
  (0x60011d62#32, 4, .ADDI .s9 .a3 (.int64 770)),
  (0x60011d66#32, 4, .ADDI .s3 .a4 (.int64 (-1653))),
  (0x60011d6a#32, 4, .ADDI .s11 .s1 (.int64 358)), (0x60011d6e#32, 4, .AND .a4 .a0 .s8),
  (0x60011d72#32, 4, .SRLI .t2 .a0 29), (0x60011d76#32, 4, .SLLI .t3 .s5 3),
  (0x60011d7a#32, 4, .SRLI .t4 .s5 26), (0x60011d7e#32, 4, .SLLI .a1 .t5 6),
  (0x60011d82#32, 4, .SRLI .s0 .t5 23), (0x60011d86#32, 4, .SLLI .a0 .t1 9),
  (0x60011d8a#32, 4, .SRLI .a2 .t1 20), (0x60011d8e#32, 4, .SLLI .a3 .t6 12),
  (0x60011d92#32, 4, .SRLI .t1 .t6 17), (0x60011d96#32, 2, .SW .t1 ⟨.sp, (.int64 104)⟩),
  (0x60011d98#32, 4, .SLLI .s6 .s2 15), (0x60011d9c#32, 4, .SRLI .ra .s2 14),
  (0x60011da0#32, 4, .SW .ra ⟨.sp, (.int64 320)⟩), (0x60011da4#32, 4, .OR .s1 .t3 .t2),
  (0x60011da8#32, 4, .OR .a1 .a1 .t4), (0x60011dac#32, 2, .OR .a0 .a0 .s0),
  (0x60011dae#32, 4, .OR .s0 .a3 .a2), (0x60011db2#32, 4, .MULHU .t2 .a4 .t0),
  (0x60011db6#32, 4, .MULHU .s5 .a4 .a6), (0x60011dba#32, 4, .MULHU .s2 .a4 .a7),
  (0x60011dbe#32, 4, .MULHU .t6 .a4 .s10), (0x60011dc2#32, 4, .AND .a3 .s1 .s8),
  (0x60011dc6#32, 4, .AND .a2 .a1 .s8), (0x60011dca#32, 4, .AND .a1 .a0 .s8),
  (0x60011dce#32, 4, .AND .a0 .s0 .s8), (0x60011dd2#32, 4, .MULHU .s1 .a3 .a5),
  (0x60011dd6#32, 4, .MULHU .s0 .a3 .t0), (0x60011dda#32, 4, .MULHU .t3 .a3 .a6),
  (0x60011dde#32, 4, .MULHU .t4 .a3 .a7), (0x60011de2#32, 2, .ADD .t2 .t2 .s1),
  (0x60011de4#32, 4, .SW .t2 ⟨.sp, (.int64 332)⟩), (0x60011de8#32, 4, .MULHU .t2 .a3 .s10),
  (0x60011dec#32, 2, .ADD .s0 .s0 .s5), (0x60011dee#32, 2, .SW .s0 ⟨.sp, (.int64 24)⟩),
  (0x60011df0#32, 4, .MULHU .s0 .a2 .a7), (0x60011df4#32, 4, .ADD .s5 .t3 .s2)
] -- 67 insns

private noncomputable def tr_stf_p1_2 : List (BitVec 32 × Nat × Operation) := [
  (0x60011df8#32, 4, .MULHU .t5 .a2 .s10), (0x60011dfc#32, 4, .ADD .s2 .t4 .t6),
  (0x60011e00#32, 4, .MULHU .s1 .a1 .a7), (0x60011e04#32, 4, .ADD .t4 .s0 .t2),
  (0x60011e08#32, 4, .MULHU .t2 .a1 .s10), (0x60011e0c#32, 4, .ADD .t6 .s1 .t5),
  (0x60011e10#32, 4, .MULHU .s1 .a0 .a7), (0x60011e14#32, 2, .ADD .t2 .t2 .s1),
  (0x60011e16#32, 4, .SW .t2 ⟨.sp, (.int64 356)⟩), (0x60011e1a#32, 4, .LW .s1 ⟨.sp, (.int64 352)⟩),
  (0x60011e1e#32, 4, .SLLI .t2 .s1 18), (0x60011e22#32, 2, .SRLI .s1 .s1 11),
  (0x60011e24#32, 4, .SW .s1 ⟨.sp, (.int64 348)⟩), (0x60011e28#32, 4, .LW .s0 ⟨.sp, (.int64 344)⟩),
  (0x60011e2c#32, 4, .SLLI .t3 .s0 21), (0x60011e30#32, 2, .SRLI .s0 .s0 8),
  (0x60011e32#32, 2, .SW .s0 ⟨.sp, (.int64 88)⟩), (0x60011e34#32, 4, .OR .s6 .s6 .t1),
  (0x60011e38#32, 4, .OR .t1 .t2 .ra), (0x60011e3c#32, 4, .OR .t2 .t3 .s1),
  (0x60011e40#32, 4, .AND .ra .s6 .s8), (0x60011e44#32, 4, .AND .t1 .t1 .s8),
  (0x60011e48#32, 4, .AND .s6 .t2 .s8), (0x60011e4c#32, 2, .SW .s6 ⟨.sp, (.int64 96)⟩),
  (0x60011e4e#32, 4, .MUL .s1 .a4 .a5), (0x60011e52#32, 2, .SW .s1 ⟨.sp, (.int64 152)⟩),
  (0x60011e54#32, 4, .MULHU .s1 .a4 .a5), (0x60011e58#32, 2, .SW .s1 ⟨.sp, (.int64 160)⟩),
  (0x60011e5a#32, 4, .MUL .s1 .a3 .a5), (0x60011e5e#32, 2, .SW .s1 ⟨.sp, (.int64 80)⟩),
  (0x60011e60#32, 4, .MULHU .t5 .a2 .a5), (0x60011e64#32, 4, .MUL .s1 .a2 .a5),
  (0x60011e68#32, 4, .SW .s1 ⟨.sp, (.int64 316)⟩), (0x60011e6c#32, 4, .MUL .s1 .a1 .a5),
  (0x60011e70#32, 4, .SW .s1 ⟨.sp, (.int64 336)⟩), (0x60011e74#32, 4, .MULHU .s1 .a1 .a5),
  (0x60011e78#32, 4, .SW .s1 ⟨.sp, (.int64 328)⟩), (0x60011e7c#32, 4, .MUL .s1 .a0 .a5),
  (0x60011e80#32, 4, .SW .s1 ⟨.sp, (.int64 284)⟩), (0x60011e84#32, 4, .MULHU .a5 .a0 .a5),
  (0x60011e88#32, 4, .SW .a5 ⟨.sp, (.int64 340)⟩), (0x60011e8c#32, 4, .MUL .a5 .a4 .t0),
  (0x60011e90#32, 2, .SW .a5 ⟨.sp, (.int64 68)⟩), (0x60011e92#32, 4, .MUL .a5 .a3 .t0),
  (0x60011e96#32, 2, .SW .a5 ⟨.sp, (.int64 76)⟩), (0x60011e98#32, 4, .MULHU .t3 .a2 .t0),
  (0x60011e9c#32, 4, .MUL .a5 .a2 .t0), (0x60011ea0#32, 2, .SW .a5 ⟨.sp, (.int64 128)⟩),
  (0x60011ea2#32, 4, .MUL .a5 .a1 .t0), (0x60011ea6#32, 2, .SW .a5 ⟨.sp, (.int64 180)⟩),
  (0x60011ea8#32, 4, .MULHU .a5 .a1 .t0), (0x60011eac#32, 2, .SW .a5 ⟨.sp, (.int64 164)⟩),
  (0x60011eae#32, 4, .MUL .a5 .a0 .t0), (0x60011eb2#32, 4, .SW .a5 ⟨.sp, (.int64 324)⟩),
  (0x60011eb6#32, 4, .MULHU .a5 .a0 .t0), (0x60011eba#32, 2, .SW .a5 ⟨.sp, (.int64 176)⟩),
  (0x60011ebc#32, 4, .MUL .a5 .a4 .a6), (0x60011ec0#32, 2, .SW .a5 ⟨.sp, (.int64 56)⟩),
  (0x60011ec2#32, 4, .MUL .a5 .a3 .a6), (0x60011ec6#32, 2, .SW .a5 ⟨.sp, (.int64 64)⟩),
  (0x60011ec8#32, 4, .MULHU .t2 .a2 .a6), (0x60011ecc#32, 4, .MUL .a5 .a2 .a6),
  (0x60011ed0#32, 2, .SW .a5 ⟨.sp, (.int64 120)⟩), (0x60011ed2#32, 4, .MULHU .t0 .a1 .a6),
  (0x60011ed6#32, 4, .MUL .a5 .a1 .a6), (0x60011eda#32, 2, .SW .a5 ⟨.sp, (.int64 124)⟩)
] -- 66 insns

private noncomputable def tr_stf_p1_3 : List (BitVec 32 × Nat × Operation) := [
  (0x60011edc#32, 4, .MULHU .a5 .a0 .a6), (0x60011ee0#32, 4, .MUL .s1 .a0 .a6),
  (0x60011ee4#32, 4, .SW .s1 ⟨.sp, (.int64 344)⟩), (0x60011ee8#32, 4, .MUL .s1 .a4 .a7),
  (0x60011eec#32, 2, .SW .s1 ⟨.sp, (.int64 40)⟩), (0x60011eee#32, 4, .MUL .s1 .a3 .a7),
  (0x60011ef2#32, 2, .SW .s1 ⟨.sp, (.int64 44)⟩), (0x60011ef4#32, 4, .MUL .s1 .a2 .a7),
  (0x60011ef8#32, 2, .SW .s1 ⟨.sp, (.int64 52)⟩), (0x60011efa#32, 4, .MUL .s1 .a1 .a7),
  (0x60011efe#32, 2, .SW .s1 ⟨.sp, (.int64 60)⟩), (0x60011f00#32, 4, .MUL .s1 .a0 .a7),
  (0x60011f04#32, 2, .SW .s1 ⟨.sp, (.int64 84)⟩), (0x60011f06#32, 4, .MUL .s1 .a4 .s10),
  (0x60011f0a#32, 2, .SW .s1 ⟨.sp, (.int64 28)⟩), (0x60011f0c#32, 2, .ADD .a4 .a4 .ra),
  (0x60011f0e#32, 4, .MUL .a7 .a3 .s10), (0x60011f12#32, 2, .ADD .a3 .a3 .t1),
  (0x60011f14#32, 4, .MUL .s1 .a2 .s10), (0x60011f18#32, 2, .SW .s1 ⟨.sp, (.int64 36)⟩),
  (0x60011f1a#32, 2, .ADD .a2 .a2 .s6), (0x60011f1c#32, 4, .MUL .s1 .a1 .s10),
  (0x60011f20#32, 2, .SW .s1 ⟨.sp, (.int64 72)⟩), (0x60011f22#32, 2, .ADD .a1 .a1 .s0),
  (0x60011f24#32, 4, .MUL .s1 .a0 .s10), (0x60011f28#32, 2, .SW .s1 ⟨.sp, (.int64 168)⟩),
  (0x60011f2a#32, 4, .MULHU .s1 .a0 .s10), (0x60011f2e#32, 2, .SW .s1 ⟨.sp, (.int64 172)⟩),
  (0x60011f30#32, 4, .MUL .s1 .a0 .s4), (0x60011f34#32, 2, .SW .s1 ⟨.sp, (.int64 200)⟩),
  (0x60011f36#32, 4, .MULHU .s1 .a0 .s4), (0x60011f3a#32, 2, .SW .s1 ⟨.sp, (.int64 204)⟩),
  (0x60011f3c#32, 4, .MUL .s1 .a0 .s9), (0x60011f40#32, 2, .SW .s1 ⟨.sp, (.int64 136)⟩),
  (0x60011f42#32, 4, .MULHU .s1 .a0 .s9), (0x60011f46#32, 2, .SW .s1 ⟨.sp, (.int64 196)⟩),
  (0x60011f48#32, 4, .MULHU .s0 .a0 .s3), (0x60011f4c#32, 4, .MUL .s1 .a0 .s3),
  (0x60011f50#32, 2, .SW .s1 ⟨.sp, (.int64 116)⟩), (0x60011f52#32, 4, .MUL .s1 .a0 .s11),
  (0x60011f56#32, 2, .SW .s1 ⟨.sp, (.int64 100)⟩), (0x60011f58#32, 4, .MULHU .a0 .a0 .s11),
  (0x60011f5c#32, 4, .MUL .s1 .a4 .s4), (0x60011f60#32, 4, .SW .s1 ⟨.sp, (.int64 272)⟩),
  (0x60011f64#32, 4, .MULHU .s1 .a4 .s4), (0x60011f68#32, 2, .SW .s1 ⟨.sp, (.int64 192)⟩),
  (0x60011f6a#32, 4, .MULHU .s1 .a3 .s4), (0x60011f6e#32, 2, .SW .s1 ⟨.sp, (.int64 132)⟩),
  (0x60011f70#32, 4, .MUL .s1 .a3 .s4), (0x60011f74#32, 2, .SW .s1 ⟨.sp, (.int64 148)⟩),
  (0x60011f76#32, 4, .MUL .s1 .a2 .s4), (0x60011f7a#32, 2, .SW .s1 ⟨.sp, (.int64 216)⟩),
  (0x60011f7c#32, 4, .MULHU .s1 .a2 .s4), (0x60011f80#32, 2, .SW .s1 ⟨.sp, (.int64 156)⟩),
  (0x60011f82#32, 4, .MUL .s1 .a1 .s4), (0x60011f86#32, 4, .SW .s1 ⟨.sp, (.int64 304)⟩),
  (0x60011f8a#32, 4, .MULHU .s1 .a1 .s4), (0x60011f8e#32, 4, .SW .s1 ⟨.sp, (.int64 292)⟩),
  (0x60011f92#32, 4, .MULHU .s1 .a4 .s9), (0x60011f96#32, 2, .SW .s1 ⟨.sp, (.int64 48)⟩),
  (0x60011f98#32, 4, .MUL .s1 .a4 .s9), (0x60011f9c#32, 4, .SW .s1 ⟨.sp, (.int64 352)⟩),
  (0x60011fa0#32, 4, .MUL .s1 .a4 .s3), (0x60011fa4#32, 2, .SW .s1 ⟨.sp, (.int64 108)⟩),
  (0x60011fa6#32, 4, .MULHU .s1 .a4 .s3), (0x60011faa#32, 2, .SW .s1 ⟨.sp, (.int64 112)⟩)
] -- 66 insns

private noncomputable def tr_stf_p1_4 : List (BitVec 32 × Nat × Operation) := [
  (0x60011fac#32, 4, .MUL .s1 .a4 .s11), (0x60011fb0#32, 2, .SW .s1 ⟨.sp, (.int64 236)⟩),
  (0x60011fb2#32, 4, .MULHU .s1 .a4 .s11), (0x60011fb6#32, 2, .SW .s1 ⟨.sp, (.int64 212)⟩),
  (0x60011fb8#32, 4, .MUL .s1 .a4 .s10), (0x60011fbc#32, 2, .SW .s1 ⟨.sp, (.int64 240)⟩),
  (0x60011fbe#32, 4, .MULHU .a4 .a4 .s10), (0x60011fc2#32, 2, .SW .a4 ⟨.sp, (.int64 208)⟩),
  (0x60011fc4#32, 4, .MULHU .a4 .a3 .s9), (0x60011fc8#32, 2, .SW .a4 ⟨.sp, (.int64 144)⟩),
  (0x60011fca#32, 4, .MUL .a4 .a3 .s9), (0x60011fce#32, 2, .SW .a4 ⟨.sp, (.int64 140)⟩),
  (0x60011fd0#32, 4, .MUL .a4 .a2 .s9), (0x60011fd4#32, 4, .SW .a4 ⟨.sp, (.int64 280)⟩),
  (0x60011fd8#32, 4, .MULHU .a4 .a2 .s9), (0x60011fdc#32, 4, .SW .a4 ⟨.sp, (.int64 268)⟩),
  (0x60011fe0#32, 4, .MUL .a4 .a1 .s9), (0x60011fe4#32, 4, .SW .a4 ⟨.sp, (.int64 300)⟩),
  (0x60011fe8#32, 4, .MULHU .a4 .a1 .s9), (0x60011fec#32, 4, .SW .a4 ⟨.sp, (.int64 288)⟩),
  (0x60011ff0#32, 4, .MULHU .a4 .a3 .s3), (0x60011ff4#32, 2, .SW .a4 ⟨.sp, (.int64 224)⟩),
  (0x60011ff6#32, 4, .MUL .a4 .a3 .s3), (0x60011ffa#32, 4, .SW .a4 ⟨.sp, (.int64 256)⟩),
  (0x60011ffe#32, 4, .MULHU .a4 .a3 .s11), (0x60012002#32, 2, .SW .a4 ⟨.sp, (.int64 228)⟩),
  (0x60012004#32, 4, .MUL .a4 .a3 .s11), (0x60012008#32, 4, .SW .a4 ⟨.sp, (.int64 264)⟩),
  (0x6001200c#32, 4, .MUL .a4 .a3 .s10), (0x60012010#32, 2, .SW .a4 ⟨.sp, (.int64 232)⟩),
  (0x60012012#32, 4, .MULHU .a3 .a3 .s10), (0x60012016#32, 2, .SW .a3 ⟨.sp, (.int64 188)⟩),
  (0x60012018#32, 4, .MUL .a3 .a2 .s3), (0x6001201c#32, 4, .SW .a3 ⟨.sp, (.int64 276)⟩),
  (0x60012020#32, 4, .MULHU .a3 .a2 .s3), (0x60012024#32, 2, .SW .a3 ⟨.sp, (.int64 252)⟩),
  (0x60012026#32, 4, .MUL .a3 .a1 .s3), (0x6001202a#32, 4, .SW .a3 ⟨.sp, (.int64 296)⟩),
  (0x6001202e#32, 4, .MULHU .a3 .a1 .s3), (0x60012032#32, 4, .SW .a3 ⟨.sp, (.int64 260)⟩),
  (0x60012036#32, 4, .MULHU .a3 .a2 .s11), (0x6001203a#32, 2, .SW .a3 ⟨.sp, (.int64 220)⟩),
  (0x6001203c#32, 4, .MUL .a3 .a2 .s11), (0x60012040#32, 2, .SW .a3 ⟨.sp, (.int64 248)⟩),
  (0x60012042#32, 4, .MULHU .s9 .a2 .s10), (0x60012046#32, 4, .MUL .a2 .a2 .s10),
  (0x6001204a#32, 2, .SW .a2 ⟨.sp, (.int64 92)⟩), (0x6001204c#32, 4, .MUL .a2 .a1 .s11),
  (0x60012050#32, 2, .SW .a2 ⟨.sp, (.int64 244)⟩), (0x60012052#32, 4, .MULHU .a2 .a1 .s11),
  (0x60012056#32, 2, .SW .a2 ⟨.sp, (.int64 184)⟩), (0x60012058#32, 4, .MUL .a2 .a1 .s10),
  (0x6001205c#32, 2, .SW .a2 ⟨.sp, (.int64 32)⟩), (0x6001205e#32, 4, .MULHU .a1 .a1 .s10),
  (0x60012062#32, 2, .LW .s10 ⟨.sp, (.int64 24)⟩), (0x60012064#32, 2, .ADD .s10 .s10 .t5),
  (0x60012066#32, 2, .ADD .t3 .t3 .s5), (0x60012068#32, 2, .ADD .t2 .t2 .s2),
  (0x6001206a#32, 2, .ADD .t4 .t4 .t0), (0x6001206c#32, 2, .ADD .a5 .a5 .t6),
  (0x6001206e#32, 2, .ADD .a0 .a0 .a1), (0x60012070#32, 2, .SW .a0 ⟨.sp, (.int64 24)⟩),
  (0x60012072#32, 2, .ADD .s0 .s0 .s9), (0x60012074#32, 2, .SW .s0 ⟨.sp, (.int64 16)⟩),
  (0x60012076#32, 2, .LW .a0 ⟨.sp, (.int64 80)⟩), (0x60012078#32, 2, .LW .a1 ⟨.sp, (.int64 68)⟩)
] -- 66 insns

private theorem chk_stf_p1_1 : boot0CheckTrace tr_stf_p1_1 := by decide
private theorem chk_stf_p1_2 : boot0CheckTrace tr_stf_p1_2 := by decide
private theorem chk_stf_p1_3 : boot0CheckTrace tr_stf_p1_3 := by decide
private theorem chk_stf_p1_4 : boot0CheckTrace tr_stf_p1_4 := by decide

private noncomputable def runStfP1_4 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_stf_p1_1 cs0 with
  | none => none
  | some cs1 =>
    match cryptoSymTraceV2 tr_stf_p1_2 cs1 with
    | none => none
    | some cs2 =>
      match cryptoSymTraceV2 tr_stf_p1_3 cs2 with
      | none => none
      | some cs3 => cryptoSymTraceV2 tr_stf_p1_4 cs3

private theorem runStfP1_4_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runStfP1_4 cs0).map summary = some exp) :
    ∃ (cs4 : CryptoSymStateV2) (st4 : MmioState 32),
      Boot0Steps env 265 st0 st4 ∧ st4.mmioLog = st0.mmioLog ∧
      cs4.Matches frame st4 ∧ summary cs4 = exp := by
  obtain ⟨cs4, hR, hEq⟩ := option_map_some_exists hRun
  unfold runStfP1_4 at hR
  cases h1 : cryptoSymTraceV2 tr_stf_p1_1 cs0 with
  | none => rw [h1] at hR; cases hR
  | some cs1 =>
    rw [h1] at hR; dsimp only at hR
    cases h2 : cryptoSymTraceV2 tr_stf_p1_2 cs1 with
    | none => rw [h2] at hR; cases hR
    | some cs2 =>
      rw [h2] at hR; dsimp only at hR
      cases h3 : cryptoSymTraceV2 tr_stf_p1_3 cs2 with
      | none => rw [h3] at hR; cases hR
      | some cs3 =>
        rw [h3] at hR; dsimp only at hR
        obtain ⟨st1, hB1, hL1, hM1⟩ :=
          cryptoSymTraceV2_sound env tr_stf_p1_1 chk_stf_p1_1 hMatch h1
        obtain ⟨st2, hB2, hL2, hM2⟩ :=
          cryptoSymTraceV2_sound env tr_stf_p1_2 chk_stf_p1_2 hM1 h2
        obtain ⟨st3, hB3, hL3, hM3⟩ :=
          cryptoSymTraceV2_sound env tr_stf_p1_3 chk_stf_p1_3 hM2 h3
        obtain ⟨st4, hB4, hL4, hM4⟩ :=
          cryptoSymTraceV2_sound env tr_stf_p1_4 chk_stf_p1_4 hM3 hR
        exact ⟨cs4, st4, ((hB1.trans hB2).trans hB3).trans hB4,
          by rw [hL4, hL3, hL2, hL1], hM4, hEq⟩

private noncomputable def stfRawLo (s : Fin 9 → BitVec 32) (k : Fin 65) : BitVec 32 :=
  match k.val with
  |  0 => s (f9 0) * scalarR (f9 0)
  |  1 => s (f9 0) * scalarR (f9 1)
  |  2 => s (f9 0) * scalarR (f9 2)
  |  3 => s (f9 0) * scalarR (f9 3)
  |  4 => s (f9 0) * scalarR (f9 4)
  |  5 => s (f9 1) * scalarR (f9 0)
  |  6 => s (f9 1) * scalarR (f9 1)
  |  7 => s (f9 1) * scalarR (f9 2)
  |  8 => s (f9 1) * scalarR (f9 3)
  |  9 => s (f9 1) * scalarR (f9 4)
  | 10 => s (f9 2) * scalarR (f9 0)
  | 11 => s (f9 2) * scalarR (f9 1)
  | 12 => s (f9 2) * scalarR (f9 2)
  | 13 => s (f9 2) * scalarR (f9 3)
  | 14 => s (f9 2) * scalarR (f9 4)
  | 15 => s (f9 3) * scalarR (f9 0)
  | 16 => s (f9 3) * scalarR (f9 1)
  | 17 => s (f9 3) * scalarR (f9 2)
  | 18 => s (f9 3) * scalarR (f9 3)
  | 19 => s (f9 3) * scalarR (f9 4)
  | 20 => s (f9 4) * scalarR (f9 0)
  | 21 => s (f9 4) * scalarR (f9 1)
  | 22 => s (f9 4) * scalarR (f9 2)
  | 23 => s (f9 4) * scalarR (f9 3)
  | 24 => s (f9 4) * scalarR (f9 4)
  | 25 => s (f9 5) * scalarR (f9 5)
  | 26 => s (f9 5) * scalarR (f9 6)
  | 27 => s (f9 5) * scalarR (f9 7)
  | 28 => s (f9 5) * scalarR (f9 8)
  | 29 => s (f9 6) * scalarR (f9 5)
  | 30 => s (f9 6) * scalarR (f9 6)
  | 31 => s (f9 6) * scalarR (f9 7)
  | 32 => s (f9 6) * scalarR (f9 8)
  | 33 => s (f9 7) * scalarR (f9 5)
  | 34 => s (f9 7) * scalarR (f9 6)
  | 35 => s (f9 7) * scalarR (f9 7)
  | 36 => s (f9 7) * scalarR (f9 8)
  | 37 => s (f9 8) * scalarR (f9 5)
  | 38 => s (f9 8) * scalarR (f9 6)
  | 39 => s (f9 8) * scalarR (f9 7)
  | 40 => s (f9 8) * scalarR (f9 8)
  | 41 => (s (f9 0) + s (f9 5)) * (scalarR (f9 0) + scalarR (f9 5))
  | 42 => (s (f9 0) + s (f9 5)) * (scalarR (f9 1) + scalarR (f9 6))
  | 43 => (s (f9 0) + s (f9 5)) * (scalarR (f9 2) + scalarR (f9 7))
  | 44 => (s (f9 0) + s (f9 5)) * (scalarR (f9 3) + scalarR (f9 8))
  | 45 => (s (f9 0) + s (f9 5)) * scalarR (f9 4)
  | 46 => (s (f9 1) + s (f9 6)) * (scalarR (f9 0) + scalarR (f9 5))
  | 47 => (s (f9 1) + s (f9 6)) * (scalarR (f9 1) + scalarR (f9 6))
  | 48 => (s (f9 1) + s (f9 6)) * (scalarR (f9 2) + scalarR (f9 7))
  | 49 => (s (f9 1) + s (f9 6)) * (scalarR (f9 3) + scalarR (f9 8))
  | 50 => (s (f9 1) + s (f9 6)) * scalarR (f9 4)
  | 51 => (s (f9 2) + s (f9 7)) * (scalarR (f9 0) + scalarR (f9 5))
  | 52 => (s (f9 2) + s (f9 7)) * (scalarR (f9 1) + scalarR (f9 6))
  | 53 => (s (f9 2) + s (f9 7)) * (scalarR (f9 2) + scalarR (f9 7))
  | 54 => (s (f9 2) + s (f9 7)) * (scalarR (f9 3) + scalarR (f9 8))
  | 55 => (s (f9 2) + s (f9 7)) * scalarR (f9 4)
  | 56 => (s (f9 3) + s (f9 8)) * (scalarR (f9 0) + scalarR (f9 5))
  | 57 => (s (f9 3) + s (f9 8)) * (scalarR (f9 1) + scalarR (f9 6))
  | 58 => (s (f9 3) + s (f9 8)) * (scalarR (f9 2) + scalarR (f9 7))
  | 59 => (s (f9 3) + s (f9 8)) * (scalarR (f9 3) + scalarR (f9 8))
  | 60 => (s (f9 3) + s (f9 8)) * scalarR (f9 4)
  | 61 => s (f9 4) * (scalarR (f9 0) + scalarR (f9 5))
  | 62 => s (f9 4) * (scalarR (f9 1) + scalarR (f9 6))
  | 63 => s (f9 4) * (scalarR (f9 2) + scalarR (f9 7))
  | _  => s (f9 4) * (scalarR (f9 3) + scalarR (f9 8))

private noncomputable def stfRawHi (s : Fin 9 → BitVec 32) (k : Fin 65) : BitVec 32 :=
  match k.val with
  |  0 => rvMulhu (s (f9 0)) (scalarR (f9 0))
  |  1 => rvMulhu (s (f9 0)) (scalarR (f9 1))
  |  2 => rvMulhu (s (f9 0)) (scalarR (f9 2))
  |  3 => rvMulhu (s (f9 0)) (scalarR (f9 3))
  |  4 => rvMulhu (s (f9 0)) (scalarR (f9 4))
  |  5 => rvMulhu (s (f9 1)) (scalarR (f9 0))
  |  6 => rvMulhu (s (f9 1)) (scalarR (f9 1))
  |  7 => rvMulhu (s (f9 1)) (scalarR (f9 2))
  |  8 => rvMulhu (s (f9 1)) (scalarR (f9 3))
  |  9 => rvMulhu (s (f9 1)) (scalarR (f9 4))
  | 10 => rvMulhu (s (f9 2)) (scalarR (f9 0))
  | 11 => rvMulhu (s (f9 2)) (scalarR (f9 1))
  | 12 => rvMulhu (s (f9 2)) (scalarR (f9 2))
  | 13 => rvMulhu (s (f9 2)) (scalarR (f9 3))
  | 14 => rvMulhu (s (f9 2)) (scalarR (f9 4))
  | 15 => rvMulhu (s (f9 3)) (scalarR (f9 0))
  | 16 => rvMulhu (s (f9 3)) (scalarR (f9 1))
  | 17 => rvMulhu (s (f9 3)) (scalarR (f9 2))
  | 18 => rvMulhu (s (f9 3)) (scalarR (f9 3))
  | 19 => rvMulhu (s (f9 3)) (scalarR (f9 4))
  | 20 => rvMulhu (s (f9 4)) (scalarR (f9 0))
  | 21 => rvMulhu (s (f9 4)) (scalarR (f9 1))
  | 22 => rvMulhu (s (f9 4)) (scalarR (f9 2))
  | 23 => rvMulhu (s (f9 4)) (scalarR (f9 3))
  | 24 => rvMulhu (s (f9 4)) (scalarR (f9 4))
  | 25 => rvMulhu (s (f9 5)) (scalarR (f9 5))
  | 26 => rvMulhu (s (f9 5)) (scalarR (f9 6))
  | 27 => rvMulhu (s (f9 5)) (scalarR (f9 7))
  | 28 => rvMulhu (s (f9 5)) (scalarR (f9 8))
  | 29 => rvMulhu (s (f9 6)) (scalarR (f9 5))
  | 30 => rvMulhu (s (f9 6)) (scalarR (f9 6))
  | 31 => rvMulhu (s (f9 6)) (scalarR (f9 7))
  | 32 => rvMulhu (s (f9 6)) (scalarR (f9 8))
  | 33 => rvMulhu (s (f9 7)) (scalarR (f9 5))
  | 34 => rvMulhu (s (f9 7)) (scalarR (f9 6))
  | 35 => rvMulhu (s (f9 7)) (scalarR (f9 7))
  | 36 => rvMulhu (s (f9 7)) (scalarR (f9 8))
  | 37 => rvMulhu (s (f9 8)) (scalarR (f9 5))
  | 38 => rvMulhu (s (f9 8)) (scalarR (f9 6))
  | 39 => rvMulhu (s (f9 8)) (scalarR (f9 7))
  | 40 => rvMulhu (s (f9 8)) (scalarR (f9 8))
  | 41 => rvMulhu ((s (f9 0) + s (f9 5))) ((scalarR (f9 0) + scalarR (f9 5)))
  | 42 => rvMulhu ((s (f9 0) + s (f9 5))) ((scalarR (f9 1) + scalarR (f9 6)))
  | 43 => rvMulhu ((s (f9 0) + s (f9 5))) ((scalarR (f9 2) + scalarR (f9 7)))
  | 44 => rvMulhu ((s (f9 0) + s (f9 5))) ((scalarR (f9 3) + scalarR (f9 8)))
  | 45 => rvMulhu ((s (f9 0) + s (f9 5))) (scalarR (f9 4))
  | 46 => rvMulhu ((s (f9 1) + s (f9 6))) ((scalarR (f9 0) + scalarR (f9 5)))
  | 47 => rvMulhu ((s (f9 1) + s (f9 6))) ((scalarR (f9 1) + scalarR (f9 6)))
  | 48 => rvMulhu ((s (f9 1) + s (f9 6))) ((scalarR (f9 2) + scalarR (f9 7)))
  | 49 => rvMulhu ((s (f9 1) + s (f9 6))) ((scalarR (f9 3) + scalarR (f9 8)))
  | 50 => rvMulhu ((s (f9 1) + s (f9 6))) (scalarR (f9 4))
  | 51 => rvMulhu ((s (f9 2) + s (f9 7))) ((scalarR (f9 0) + scalarR (f9 5)))
  | 52 => rvMulhu ((s (f9 2) + s (f9 7))) ((scalarR (f9 1) + scalarR (f9 6)))
  | 53 => rvMulhu ((s (f9 2) + s (f9 7))) ((scalarR (f9 2) + scalarR (f9 7)))
  | 54 => rvMulhu ((s (f9 2) + s (f9 7))) ((scalarR (f9 3) + scalarR (f9 8)))
  | 55 => rvMulhu ((s (f9 2) + s (f9 7))) (scalarR (f9 4))
  | 56 => rvMulhu ((s (f9 3) + s (f9 8))) ((scalarR (f9 0) + scalarR (f9 5)))
  | 57 => rvMulhu ((s (f9 3) + s (f9 8))) ((scalarR (f9 1) + scalarR (f9 6)))
  | 58 => rvMulhu ((s (f9 3) + s (f9 8))) ((scalarR (f9 2) + scalarR (f9 7)))
  | 59 => rvMulhu ((s (f9 3) + s (f9 8))) ((scalarR (f9 3) + scalarR (f9 8)))
  | 60 => rvMulhu ((s (f9 3) + s (f9 8))) (scalarR (f9 4))
  | 61 => rvMulhu (s (f9 4)) ((scalarR (f9 0) + scalarR (f9 5)))
  | 62 => rvMulhu (s (f9 4)) ((scalarR (f9 1) + scalarR (f9 6)))
  | 63 => rvMulhu (s (f9 4)) ((scalarR (f9 2) + scalarR (f9 7)))
  | _  => rvMulhu (s (f9 4)) ((scalarR (f9 3) + scalarR (f9 8)))

private theorem stfRawLo_eq (s : Fin 9 → BitVec 32) (k : Fin 65) :
    stfRawLo s k = s64Lo (scalarKaratsubaProd65 s scalarR k) := by
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ |
    13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
    24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ |
    35, _ | 36, _ | 37, _ | 38, _ | 39, _ | 40, _ | 41, _ | 42, _ | 43, _ | 44, _ | 45, _ |
    46, _ | 47, _ | 48, _ | 49, _ | 50, _ | 51, _ | 52, _ | 53, _ | 54, _ | 55, _ | 56, _ |
    57, _ | 58, _ | 59, _ | 60, _ | 61, _ | 62, _ | 63, _ | 64, _ =>
    exact u64_mul_lo_s _ _
  | _ + 65, h => exact absurd h (by omega)

private theorem stfRawHi_eq (s : Fin 9 → BitVec 32) (k : Fin 65) :
    stfRawHi s k = s64Hi (scalarKaratsubaProd65 s scalarR k) := by
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ |
    13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
    24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ |
    35, _ | 36, _ | 37, _ | 38, _ | 39, _ | 40, _ | 41, _ | 42, _ | 43, _ | 44, _ | 45, _ |
    46, _ | 47, _ | 48, _ | 49, _ | 50, _ | 51, _ | 52, _ | 53, _ | 54, _ | 55, _ | 56, _ |
    57, _ | 58, _ | 59, _ | 60, _ | 61, _ | 62, _ | 63, _ | 64, _ =>
    exact u64_mul_hi_s _ _
  | _ + 65, h => exact absurd h (by omega)

@[expose] def sigTree319_0 (w : Nat → BitVec 32) (s : Fin 9 → BitVec 32) (lo : Fin 65 → BitVec 32)
    (hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (w 0)) (.leaf (lo (f65 48))) (.leaf (w 128)) (.leaf (w 192)))
      (.node (.leaf (lo (f65 7))) (.leaf ((w 95).ushiftRight 14)) (.leaf (w 144)) (.leaf (w 208)))
      (.node (.leaf (lo (f65 11))) (.leaf (w 96)) (.leaf (w 160)) (.leaf (w 224)))
      (.node (.leaf (hi (f65 41))) (.leaf (w 112)) (.leaf (w 176)) (.leaf (w 240)))
    )
    (.node
      (.node (.leaf ((hi (f65 63) + hi (f65 55)))) (.leaf (lo (f65 41)))
        (.leaf (w 132)) (.leaf (w 196)))
      (.node (.leaf (lo (f65 5))) (.leaf (lo (f65 15))) (.leaf (w 148)) (.leaf (w 212)))
      (.node (.leaf (hi (f65 47))) (.leaf (w 100)) (.leaf (w 164)) (.leaf (w 228)))
      (.node (.leaf (hi (f65 45))) (.leaf (w 116)) (.leaf (w 180)) (.leaf (w 244)))
    )
    (.node
      (.node (.leaf (lo (f65 60))) (.leaf (hi (f65 57))) (.leaf (w 136)) (.leaf (w 200)))
      (.node (.leaf (s (f9 7))) (.leaf (lo (f65 42))) (.leaf (w 152)) (.leaf (w 216)))
      (.node (.leaf (hi (f65 0))) (.leaf (w 104)) (.leaf (w 168)) (.leaf (w 232)))
      (.node (.leaf (hi (f65 48))) (.leaf (w 120)) (.leaf (w 184)) (.leaf (w 248)))
    )
    (.node
      (.node (.leaf (hi (f65 42))) (.leaf (lo (f65 56))) (.leaf (w 140)) (.leaf (w 204)))
      (.node (.leaf (hi (f65 43))) (.leaf (w 92)) (.leaf (w 156)) (.leaf (w 220)))
      (.node (.leaf (hi (f65 21))) (.leaf (w 108)) (.leaf (w 172)) (.leaf (w 236)))
      (.node (.leaf (lo (f65 45))) (.leaf (w 124)) (.leaf (w 188)) (.leaf (w 252)))
    )

@[expose] def sigTree319_1 (w : Nat → BitVec 32) (lo : Fin 65 → BitVec 32)
    (hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (w 1)) (.leaf (hi (f65 58))) (.leaf (w 129)) (.leaf (w 193)))
      (.node (.leaf (lo (f65 1))) (.leaf (lo (f65 21))) (.leaf (w 145)) (.leaf (w 209)))
      (.node (.leaf (hi (f65 46))) (.leaf (w 97)) (.leaf (w 161)) (.leaf (w 225)))
      (.node (.leaf (hi (f65 62))) (.leaf (w 113)) (.leaf (w 177)) (.leaf (w 241)))
    )
    (.node
      (.node (.leaf (w 5)) (.leaf (lo (f65 53))) (.leaf (w 133)) (.leaf (w 197)))
      (.node (.leaf (lo (f65 23))) (.leaf (hi (f65 20))) (.leaf (w 149)) (.leaf (w 213)))
      (.node (.leaf (lo (f65 46))) (.leaf (w 101)) (.leaf (w 165)) (.leaf (w 229)))
      (.node (.leaf (hi (f65 44))) (.leaf (w 117)) (.leaf (w 181)) (.leaf (w 245)))
    )
    (.node
      (.node (.leaf (lo (f65 14))) (.leaf (hi (f65 56))) (.leaf (w 137)) (.leaf (w 201)))
      (.node (.leaf (lo (f65 64))) (.leaf ((hi (f65 19) + hi (f65 23))))
        (.leaf (w 153)) (.leaf (w 217)))
      (.node (.leaf (hi (f65 16))) (.leaf (w 105)) (.leaf (w 169)) (.leaf (w 233)))
      (.node (.leaf (hi (f65 49))) (.leaf (w 121)) (.leaf (w 185)) (.leaf (w 249)))
    )
    (.node
      (.node (.leaf (lo (f65 13))) (.leaf (w 77)) (.leaf (w 141)) (.leaf (w 205)))
      (.node (.leaf (lo (f65 63))) (.leaf (w 93)) (.leaf (w 157)) (.leaf (w 221)))
      (.node (.leaf (lo (f65 16))) (.leaf (w 109)) (.leaf (w 173)) (.leaf (w 237)))
      (.node (.leaf (lo (f65 59))) (.leaf (w 125)) (.leaf (w 189)) (.leaf (w 253)))
    )

@[expose] def sigTree319_2 (w : Nat → BitVec 32) (s : Fin 9 → BitVec 32) (lo : Fin 65 → BitVec 32)
    (hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (w 2)) (.leaf (lo (f65 49))) (.leaf (w 130)) (.leaf (w 194)))
      (.node (.leaf (lo (f65 19))) (.leaf (hi (f65 15))) (.leaf (w 146)) (.leaf (w 210)))
      (.node (.leaf (lo (f65 62))) (.leaf (w 98)) (.leaf (w 162)) (.leaf (w 226)))
      (.node (.leaf (lo (f65 61))) (.leaf (w 114)) (.leaf (w 178)) (.leaf (w 242)))
    )
    (.node
      (.node (.leaf ((hi (f65 64) + hi (f65 60)))) (.leaf (lo (f65 52)))
        (.leaf (w 134)) (.leaf (w 198)))
      (.node (.leaf (s (f9 8))) (.leaf (lo (f65 22))) (.leaf (w 150)) (.leaf (w 214)))
      (.node (.leaf (lo (f65 0))) (.leaf (w 102)) (.leaf (w 166)) (.leaf (w 230)))
      (.node (.leaf (lo (f65 51))) (.leaf (w 118)) (.leaf (w 182)) (.leaf (w 246)))
    )
    (.node
      (.node (.leaf (lo (f65 3))) (.leaf (lo (f65 58))) (.leaf (w 138)) (.leaf (w 202)))
      (.node (.leaf ((w 94).ushiftRight 17)) (.leaf (w 90)) (.leaf (w 154)) (.leaf (w 218)))
      (.node (.leaf (lo (f65 24))) (.leaf (w 106)) (.leaf (w 170)) (.leaf (w 234)))
      (.node (.leaf (lo (f65 50))) (.leaf (w 122)) (.leaf (w 186)) (.leaf (w 250)))
    )
    (.node
      (.node (.leaf (lo (f65 2))) (.leaf (w 78)) (.leaf (w 142)) (.leaf (w 206)))
      (.node (.leaf (lo (f65 12))) (.leaf (w 94)) (.leaf (w 158)) (.leaf (w 222)))
      (.node (.leaf (hi (f65 59))) (.leaf (w 110)) (.leaf (w 174)) (.leaf (w 238)))
      (.node (.leaf (lo (f65 54))) (.leaf (w 126)) (.leaf (w 190)) (.leaf (w 254)))
    )

@[expose] def sigTree319_3 (w : Nat → BitVec 32) (lo : Fin 65 → BitVec 32)
    (hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (w 3)) (.leaf (hi (f65 52))) (.leaf (w 131)) (.leaf (w 195)))
      (.node (.leaf (lo (f65 6))) (.leaf ((hi (f65 1) + hi (f65 5))))
        (.leaf (w 147)) (.leaf (w 211)))
      (.node (.leaf (lo (f65 47))) (.leaf (w 99)) (.leaf (w 163)) (.leaf (w 227)))
      (.node (.leaf (hi (f65 61))) (.leaf (w 115)) (.leaf (w 179)) (.leaf (w 243)))
    )
    (.node
      (.node (.leaf (lo (f65 4))) (.leaf (lo (f65 20))) (.leaf (w 135)) (.leaf (w 199)))
      (.node (.leaf (lo (f65 55))) (.leaf ((w 96).ushiftRight 11)) (.leaf (w 151)) (.leaf (w 215)))
      (.node (.leaf (hi (f65 51))) (.leaf (w 103)) (.leaf (w 167)) (.leaf (w 231)))
      (.node (.leaf (hi (f65 54))) (.leaf (w 119)) (.leaf (w 183)) (.leaf (w 247)))
    )
    (.node
      (.node (.leaf (lo (f65 8))) (.leaf (lo (f65 57))) (.leaf (w 139)) (.leaf (w 203)))
      (.node (.leaf (lo (f65 43))) (.leaf (w 91)) (.leaf (w 155)) (.leaf (w 219)))
      (.node (.leaf (hi (f65 24))) (.leaf (w 107)) (.leaf (w 171)) (.leaf (w 235)))
      (.node (.leaf (lo (f65 44))) (.leaf (w 123)) (.leaf (w 187)) (.leaf (w 251)))
    )
    (.node
      (.node (.leaf (lo (f65 18))) (.leaf (lo (f65 10))) (.leaf (w 143)) (.leaf (w 207)))
      (.node (.leaf (lo (f65 17))) (.leaf (w 95)) (.leaf (w 159)) (.leaf (w 223)))
      (.node (.leaf (hi (f65 50))) (.leaf (w 111)) (.leaf (w 175)) (.leaf (w 239)))
      (.node (.leaf (hi (f65 53))) (.leaf (w 127)) (.leaf (w 191)) (.leaf (w 255)))
    )

@[expose] def sigTree319 (w : Nat → BitVec 32) (s : Fin 9 → BitVec 32)
    (lo hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node (sigTree319_0 w s lo hi)
        (sigTree319_1 w lo hi)
        (sigTree319_2 w s lo hi)
        (sigTree319_3 w lo hi)

private structure SigP1Regs where
  pc : BitVec 32
  sp : BitVec 32
  s7 : BitVec 32
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a5 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s10 : BitVec 32
  r_s8 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32

private structure SigP1Ckpt where
  regs : SigP1Regs
  mem : CryptoMemV2

private noncomputable def sigP1Summary (cs : CryptoSymStateV2) : SigP1Ckpt where
  regs := {
    pc := cs.pc,
    sp := (cs.regs.get .sp).eval,
    s7 := (cs.regs.get .s7).eval,
    r_a0 := (cs.regs.get .a0).eval,
    r_a1 := (cs.regs.get .a1).eval,
    r_a5 := (cs.regs.get .a5).eval,
    r_a7 := (cs.regs.get .a7).eval,
    r_ra := (cs.regs.get .ra).eval,
    r_s10 := (cs.regs.get .s10).eval,
    r_s8 := (cs.regs.get .s8).eval,
    r_t1 := (cs.regs.get .t1).eval,
    r_t2 := (cs.regs.get .t2).eval,
    r_t3 := (cs.regs.get .t3).eval,
    r_t4 := (cs.regs.get .t4).eval
  }
  mem := cs.mem

private noncomputable def sigP1Exp (mulSp s7v : BitVec 32) (w : Nat → BitVec 32)
    (s : Fin 9 → BitVec 32) (lo hi : Fin 65 → BitVec 32) : SigP1Ckpt where
  regs := {
    pc := 0x6001207a#32,
    sp := mulSp + 0#32,
    s7 := s7v,
    r_a0 := lo (f65 5),
    r_a1 := lo (f65 1),
    r_a5 := (hi (f65 22) + (hi (f65 18) + hi (f65 14))),
    r_a7 := lo (f65 9),
    r_ra := s (f9 5),
    r_s10 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)),
    r_s8 := 0x1fffffff#32,
    r_t1 := s (f9 6),
    r_t2 := (hi (f65 12) + (hi (f65 8) + hi (f65 4))),
    r_t3 := (hi (f65 11) + (hi (f65 7) + hi (f65 3))),
    r_t4 := ((hi (f65 13) + hi (f65 9)) + hi (f65 17))
  }
  mem := CryptoMemV2.mk (.wordTree mulSp 4 99 (sigTree319 w s lo hi))
    .empty .empty .empty .empty .empty

@[expose] def sigRegsOvs319 (mulSp : BitVec 32) (s : Fin 9 → BitVec 32)
    (lo hi : Fin 65 → BitVec 32) : List (Reg × RVal) :=
  [ (.sp, .ptr 0 mulSp 0#32)
  , (.a0, .val (lo (f65 5)))
  , (.a1, .val (lo (f65 1)))
  , (.a5, .val ((hi (f65 22) + (hi (f65 18) + hi (f65 14)))))
  , (.a7, .val (lo (f65 9)))
  , (.ra, .val (s (f9 5)))
  , (.s10, .val (((hi (f65 6) + hi (f65 2)) + hi (f65 10))))
  , (.s8, .val (0x1fffffff#32))
  , (.t1, .val (s (f9 6)))
  , (.t2, .val ((hi (f65 12) + (hi (f65 8) + hi (f65 4)))))
  , (.t3, .val ((hi (f65 11) + (hi (f65 7) + hi (f65 3)))))
  , (.t4, .val (((hi (f65 13) + hi (f65 9)) + hi (f65 17))))
  ]

/-- **Phase 1 Machine-Code Theorem (`sigTryFrom_phase1_correct`, `265` `Boot0Steps`, `<= std3`):**
Executes `0x6001_1cf6..0x6001_207a` directly on `bao1x-boot0.img`, unpacking `w[90..97]` into
`s := unpackWords8ToScalar29 (fun i => w (90 + i.val))` and spilling all 49 `lo`+`mid` Karatsuba
products of `scalarKaratsubaProd65 s scalarR` into the 99-word depth-4 `WordTree4` stack! -/
theorem sigTryFrom_phase1_correct (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 0x6001_1cf6#32)
    (hSp : st.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame) :
    let s : Fin 9 → BitVec 32 := unpackWords8ToScalar29 (fun i => w (90 + i.val))
    let lo : Fin 65 → BitVec 32 := fun k => s64Lo (scalarKaratsubaProd65 s scalarR k)
    let hi : Fin 65 → BitVec 32 := fun k => s64Hi (scalarKaratsubaProd65 s scalarR k)
    ∃ st319 : MmioState 32,
      Boot0Steps env 265 st st319 ∧ st319.mmioLog = st.mmioLog ∧
      st319.mach.data.regs.get .s7 = st.mach.data.regs.get .s7 ∧
      (CryptoSymStateV2.mk 0x6001_207a#32
        (mkCryptoRegsV2 st319.mach.data.regs (sigRegsOvs319 mulSp s lo hi))
        (CryptoMemV2.mk (.wordTree mulSp 4 99 (sigTree319 w s lo hi))
          .empty .empty .empty .empty .empty)).Matches frame st319 := by
  intro s lo hi
  let t0 : WordTree4 := WordTree4.ofFn 4 w
  have hTV : (CryptoRegionV2.wordTree mulSp 4 99 t0).Valid :=
    ⟨hWV.1, hWV.2, by decide, WordTree4.wf_ofFn 4 w⟩
  have hTSep : (CryptoRegionV2.word mulSp 99 w).asSep =
      (CryptoRegionV2.wordTree mulSp 4 99 t0).asSep :=
    wordRegionV2_eq_wordTree mulSp 4 99 w (by decide)
  let m0 : CryptoMemV2 := ⟨.wordTree mulSp 4 99 t0, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(.sp, .ptr 0 mulSp 0#32)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
  let cs0 : CryptoSymStateV2 := ⟨0x6001_1cf6#32, r0, m0⟩
  let exp := sigP1Exp mulSp (st.mach.data.regs.get .s7) w s (stfRawLo s) (stfRawHi s)
  have hRun : (runStfP1_4 cs0).map sigP1Summary = some exp := rfl
  obtain ⟨cs4, st4, hB4, hL4, ⟨hPc4, hAg, hMem4⟩, hEq⟩ :=
    runStfP1_4_sound env cs0 frame st sigP1Summary exp
      ⟨hPc, hAg0, cryptoMemV2_mk1_matches hTV (hTSep ▸ hMem)⟩ hRun
  have hLoEq : stfRawLo s = lo := funext (stfRawLo_eq s)
  have hHiEq : stfRawHi s = hi := funext (stfRawHi_eq s)
  have hExpEq : exp = sigP1Exp mulSp (st.mach.data.regs.get .s7) w s lo hi := by
    dsimp only [exp]; rw [hLoEq, hHiEq]
  rw [hExpEq] at hEq
  have hMEq : cs4.mem = CryptoMemV2.mk (.wordTree mulSp 4 99 (sigTree319 w s lo hi))
      .empty .empty .empty .empty .empty := congrArg SigP1Ckpt.mem hEq
  rw [hMEq] at hMem4
  refine ⟨st4, hB4, hL4, (hAg .s7).1.trans (congrArg (fun x => x.regs.s7) hEq),
    hPc4.trans (congrArg pc64 (congrArg (fun x => x.regs.pc) hEq)), ?_, hMem4⟩
  apply mkCryptoRegsV2_agrees; intro p hp
  simp only [sigRegsOvs319, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp, (hAg .sp).1.trans (congrArg (fun x => x.regs.sp) hEq), rfl⟩
  · exact ⟨by simp, (hAg .a0).1.trans (congrArg (fun x => x.regs.r_a0) hEq), trivial⟩
  · exact ⟨by simp, (hAg .a1).1.trans (congrArg (fun x => x.regs.r_a1) hEq), trivial⟩
  · exact ⟨by simp, (hAg .a5).1.trans (congrArg (fun x => x.regs.r_a5) hEq), trivial⟩
  · exact ⟨by simp, (hAg .a7).1.trans (congrArg (fun x => x.regs.r_a7) hEq), trivial⟩
  · exact ⟨by simp, (hAg .ra).1.trans (congrArg (fun x => x.regs.r_ra) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s10).1.trans (congrArg (fun x => x.regs.r_s10) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s8).1.trans (congrArg (fun x => x.regs.r_s8) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t1).1.trans (congrArg (fun x => x.regs.r_t1) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t2).1.trans (congrArg (fun x => x.regs.r_t2) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t3).1.trans (congrArg (fun x => x.regs.r_t3) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t4).1.trans (congrArg (fun x => x.regs.r_t4) hEq), trivial⟩

/-! ## 5. Stage `319..405` (`86` insns, Materializing All 16 High Products) & Karatsuba Lemmas -/

structure HiProds16 where
  lo25 : BitVec 32
  lo28 : BitVec 32
  lo29 : BitVec 32
  lo32 : BitVec 32
  lo33 : BitVec 32
  lo36 : BitVec 32
  lo37 : BitVec 32
  lo40 : BitVec 32
  hi25 : BitVec 32
  hi28 : BitVec 32
  hi29 : BitVec 32
  hi32 : BitVec 32
  hi33 : BitVec 32
  hi36 : BitVec 32
  hi37 : BitVec 32
  hi40 : BitVec 32

@[expose] def hiProds16Raw (w : Nat → BitVec 32) (s : Fin 9 → BitVec 32) : HiProds16 :=
  { lo25 := (((w 94).ushiftRight 17 <<< 29) - s (f9 5)),
    lo28 := (((w 94).ushiftRight 17 <<< 20) - (0#32 + s (f9 5))),
    lo29 := (((w 95).ushiftRight 14 <<< 29) - s (f9 6)),
    lo32 := (((w 95).ushiftRight 14 <<< 20) - (0#32 + s (f9 6))),
    lo33 := (((w 96).ushiftRight 11 <<< 29) - s (f9 7)),
    lo36 := (((w 96).ushiftRight 11 <<< 20) - s (f9 7)), lo37 := ((s (f9 8) <<< 29) - s (f9 8)),
    lo40 := ((s (f9 8) <<< 20) - s (f9 8)), hi25 := rvMulhu (s (f9 5)) (0x1fffffff#32),
    hi28 := rvMulhu ((0#32 + s (f9 5))) (0x000fffff#32), hi29 := rvMulhu (s (f9 6)) (0x1fffffff#32),
    hi32 := rvMulhu ((0#32 + s (f9 6))) (0x000fffff#32), hi33 := rvMulhu (s (f9 7)) (0x1fffffff#32),
    hi36 := rvMulhu (s (f9 7)) (0x000fffff#32), hi37 := rvMulhu (s (f9 8)) (0x1fffffff#32),
    hi40 := rvMulhu (s (f9 8)) (0x000fffff#32) }

@[expose] def hiProds16Canon (lo hi : Fin 65 → BitVec 32) : HiProds16 :=
  { lo25 := lo (f65 25), lo28 := lo (f65 28), lo29 := lo (f65 29), lo32 := lo (f65 32),
    lo33 := lo (f65 33), lo36 := lo (f65 36), lo37 := lo (f65 37), lo40 := lo (f65 40),
    hi25 := hi (f65 25), hi28 := hi (f65 28), hi29 := hi (f65 29), hi32 := hi (f65 32),
    hi33 := hi (f65 33), hi36 := hi (f65 36), hi37 := hi (f65 37), hi40 := hi (f65 40) }

theorem hiProds16Raw_eq_canon (w : Nat → BitVec 32) :
    let s := unpackWords8ToScalar29 (fun i => w (90 + i.val))
    let P := scalarKaratsubaProd65 s scalarR
    hiProds16Raw w s = hiProds16Canon (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) := by
  intro s P
  have hs5 : (((w 95 <<< 15) ||| (w 94).ushiftRight 17) &&& SCALAR_M29) = s (f9 5) := rfl
  have hs6 : (((w 96 <<< 18) ||| (w 95).ushiftRight 14) &&& SCALAR_M29) = s (f9 6) := rfl
  have hs7 : (((w 97 <<< 21) ||| (w 96).ushiftRight 11) &&& SCALAR_M29) = s (f9 7) := rfl
  dsimp only [hiProds16Raw, hiProds16Canon]
  simp only [BitVec.zero_add]
  have h25 : ((w 94).ushiftRight 17 <<< 29) - s (f9 5) = s64Lo (P (f65 25)) := by
    rw [shl29_unpack_eq (w 95) (w 94) 15 17 (by decide), hs5]; exact u64_mul_m29_lo _
  have h28 : ((w 94).ushiftRight 17 <<< 20) - s (f9 5) = s64Lo (P (f65 28)) := by
    rw [shl20_unpack_eq (w 95) (w 94) 15 17 (by decide), hs5]; exact u64_mul_m20_lo _
  have h29 : ((w 95).ushiftRight 14 <<< 29) - s (f9 6) = s64Lo (P (f65 29)) := by
    rw [shl29_unpack_eq (w 96) (w 95) 18 14 (by decide), hs6]; exact u64_mul_m29_lo _
  have h32 : ((w 95).ushiftRight 14 <<< 20) - s (f9 6) = s64Lo (P (f65 32)) := by
    rw [shl20_unpack_eq (w 96) (w 95) 18 14 (by decide), hs6]; exact u64_mul_m20_lo _
  have h33 : ((w 96).ushiftRight 11 <<< 29) - s (f9 7) = s64Lo (P (f65 33)) := by
    rw [shl29_unpack_eq (w 97) (w 96) 21 11 (by decide), hs7]; exact u64_mul_m29_lo _
  have h36 : ((w 96).ushiftRight 11 <<< 20) - s (f9 7) = s64Lo (P (f65 36)) := by
    rw [shl20_unpack_eq (w 97) (w 96) 21 11 (by decide), hs7]; exact u64_mul_m20_lo _
  have h37 : (s (f9 8) <<< 29) - s (f9 8) = s64Lo (P (f65 37)) := u64_mul_m29_lo _
  have h40 : (s (f9 8) <<< 20) - s (f9 8) = s64Lo (P (f65 40)) := u64_mul_m20_lo _
  have hm25 : rvMulhu (s (f9 5)) 0x1fffffff#32 = s64Hi (P (f65 25)) := u64_mul_hi_s _ _
  have hm28 : rvMulhu (s (f9 5)) 0x000fffff#32 = s64Hi (P (f65 28)) := u64_mul_hi_s _ _
  have hm29 : rvMulhu (s (f9 6)) 0x1fffffff#32 = s64Hi (P (f65 29)) := u64_mul_hi_s _ _
  have hm32 : rvMulhu (s (f9 6)) 0x000fffff#32 = s64Hi (P (f65 32)) := u64_mul_hi_s _ _
  have hm33 : rvMulhu (s (f9 7)) 0x1fffffff#32 = s64Hi (P (f65 33)) := u64_mul_hi_s _ _
  have hm36 : rvMulhu (s (f9 7)) 0x000fffff#32 = s64Hi (P (f65 36)) := u64_mul_hi_s _ _
  have hm37 : rvMulhu (s (f9 8)) 0x1fffffff#32 = s64Hi (P (f65 37)) := u64_mul_hi_s _ _
  have hm40 : rvMulhu (s (f9 8)) 0x000fffff#32 = s64Hi (P (f65 40)) := u64_mul_hi_s _ _
  rw [h25, h28, h29, h32, h33, h36, h37, h40, hm25, hm28, hm29, hm32, hm33, hm36, hm37, hm40]

@[expose] def sigTree405_0 (w : Nat → BitVec 32) (s : Fin 9 → BitVec 32)
    (lo hi : Fin 65 → BitVec 32) (hp : HiProds16) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (w 0)) (.leaf (lo (f65 48))) (.leaf (w 128)) (.leaf (w 192)))
      (.node (.leaf (((if ((lo (f65 3) + lo (f65 7))).ult (lo (f65 7)) then 1#32 else 0#32) + (hi
        (f65 11) + (hi (f65 7) + hi (f65 3)))))) (.leaf ((w 95).ushiftRight 14)) (.leaf (w 144))
        (.leaf (w 208)))
      (.node (.leaf (lo (f65 11))) (.leaf (w 96)) (.leaf (w 160)) (.leaf (w 224)))
      (.node (.leaf (hi (f65 41))) (.leaf (w 112)) (.leaf (w 176)) (.leaf (w 240)))
    )
    (.node
      (.node (.leaf ((hi (f65 63) + hi (f65 55)))) (.leaf (lo (f65 41))) (.leaf (w 132)) (.leaf (w
        196)))
      (.node (.leaf (hp.lo29)) (.leaf (lo (f65 15))) (.leaf (w 148)) (.leaf (w 212)))
      (.node (.leaf (hi (f65 47))) (.leaf (w 100)) (.leaf (w 164)) (.leaf (w 228)))
      (.node (.leaf (hi (f65 45))) (.leaf (w 116)) (.leaf (w 180)) (.leaf (w 244)))
    )
    (.node
      (.node (.leaf (lo (f65 60))) (.leaf (hi (f65 57))) (.leaf (w 136)) (.leaf (w 200)))
      (.node (.leaf (s (f9 7))) (.leaf (lo (f65 42))) (.leaf (w 152)) (.leaf (w 216)))
      (.node (.leaf (hi (f65 0))) (.leaf (w 104)) (.leaf (w 168)) (.leaf (w 232)))
      (.node (.leaf (hi (f65 48))) (.leaf (w 120)) (.leaf (w 184)) (.leaf (w 248)))
    )
    (.node
      (.node (.leaf (hi (f65 42))) (.leaf (lo (f65 56))) (.leaf (w 140)) (.leaf (w 204)))
      (.node (.leaf (hi (f65 43))) (.leaf (w 92)) (.leaf (w 156)) (.leaf (w 220)))
      (.node (.leaf (hi (f65 21))) (.leaf (w 108)) (.leaf (w 172)) (.leaf (w 236)))
      (.node (.leaf (lo (f65 45))) (.leaf (w 124)) (.leaf (w 188)) (.leaf (w 252)))
    )

@[expose] def sigTree405_1 (w : Nat → BitVec 32) (_s : Fin 9 → BitVec 32)
    (lo hi : Fin 65 → BitVec 32) (hp : HiProds16) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (w 1)) (.leaf (hi (f65 58))) (.leaf (w 129)) (.leaf (w 193)))
      (.node (.leaf (((hi (f65 1) + hi (f65 5)) + (if ((lo (f65 5) + lo (f65 1))).ult (lo (f65 5))
        then 1#32 else 0#32)))) (.leaf (lo (f65 21))) (.leaf (w 145)) (.leaf (w 209)))
      (.node (.leaf (hi (f65 46))) (.leaf (w 97)) (.leaf (w 161)) (.leaf (w 225)))
      (.node (.leaf (hi (f65 62))) (.leaf (w 113)) (.leaf (w 177)) (.leaf (w 241)))
    )
    (.node
      (.node (.leaf (0x1fffffff#32)) (.leaf (lo (f65 53))) (.leaf (w 133)) (.leaf (w 197)))
      (.node (.leaf (((hi (f65 19) + hi (f65 23)) + (if ((lo (f65 19) + lo (f65 23))).ult (lo (f65
        23)) then 1#32 else 0#32)))) (.leaf (hi (f65 20))) (.leaf (w 149)) (.leaf (w 213)))
      (.node (.leaf (lo (f65 46))) (.leaf (w 101)) (.leaf (w 165)) (.leaf (w 229)))
      (.node (.leaf (hi (f65 44))) (.leaf (w 117)) (.leaf (w 181)) (.leaf (w 245)))
    )
    (.node
      (.node (.leaf (lo (f65 14))) (.leaf (hi (f65 56))) (.leaf (w 137)) (.leaf (w 201)))
      (.node (.leaf (lo (f65 64))) (.leaf (hp.lo40)) (.leaf (w 153)) (.leaf (w 217)))
      (.node (.leaf (hi (f65 16))) (.leaf (w 105)) (.leaf (w 169)) (.leaf (w 233)))
      (.node (.leaf (hi (f65 49))) (.leaf (w 121)) (.leaf (w 185)) (.leaf (w 249)))
    )
    (.node
      (.node (.leaf ((((hi (f65 13) + hi (f65 9)) + hi (f65 17)) + (if ((lo (f65 9) + lo (f65
        13))).ult (lo (f65 13)) then 1#32 else 0#32)))) (.leaf (w 77)) (.leaf (w 141)) (.leaf (w
        205)))
      (.node (.leaf (lo (f65 63))) (.leaf (w 93)) (.leaf (w 157)) (.leaf (w 221)))
      (.node (.leaf (lo (f65 16))) (.leaf (w 109)) (.leaf (w 173)) (.leaf (w 237)))
      (.node (.leaf (lo (f65 59))) (.leaf (w 125)) (.leaf (w 189)) (.leaf (w 253)))
    )

@[expose] def sigTree405_2 (w : Nat → BitVec 32) (_s : Fin 9 → BitVec 32)
    (lo hi : Fin 65 → BitVec 32) (hp : HiProds16) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (w 2)) (.leaf (lo (f65 49))) (.leaf (w 130)) (.leaf (w 194)))
      (.node (.leaf (lo (f65 19))) (.leaf (hi (f65 15))) (.leaf (w 146)) (.leaf (w 210)))
      (.node (.leaf (lo (f65 62))) (.leaf (w 98)) (.leaf (w 162)) (.leaf (w 226)))
      (.node (.leaf (lo (f65 61))) (.leaf (w 114)) (.leaf (w 178)) (.leaf (w 242)))
    )
    (.node
      (.node (.leaf ((hi (f65 64) + hi (f65 60)))) (.leaf (lo (f65 52))) (.leaf (w 134)) (.leaf (w
        198)))
      (.node (.leaf (hp.lo32)) (.leaf (lo (f65 22))) (.leaf (w 150)) (.leaf (w 214)))
      (.node (.leaf (lo (f65 0))) (.leaf (w 102)) (.leaf (w 166)) (.leaf (w 230)))
      (.node (.leaf (lo (f65 51))) (.leaf (w 118)) (.leaf (w 182)) (.leaf (w 246)))
    )
    (.node
      (.node (.leaf (lo (f65 3))) (.leaf (lo (f65 58))) (.leaf (w 138)) (.leaf (w 202)))
      (.node (.leaf ((w 94).ushiftRight 17)) (.leaf (w 90)) (.leaf (w 154)) (.leaf (w 218)))
      (.node (.leaf (lo (f65 24))) (.leaf (w 106)) (.leaf (w 170)) (.leaf (w 234)))
      (.node (.leaf (lo (f65 50))) (.leaf (w 122)) (.leaf (w 186)) (.leaf (w 250)))
    )
    (.node
      (.node (.leaf (((hi (f65 12) + (hi (f65 8) + hi (f65 4))) + (if ((lo (f65 4) + lo (f65
        8))).ult (lo (f65 8)) then 1#32 else 0#32)))) (.leaf (w 78)) (.leaf (w 142)) (.leaf (w
        206)))
      (.node (.leaf (lo (f65 12))) (.leaf (w 94)) (.leaf (w 158)) (.leaf (w 222)))
      (.node (.leaf (hi (f65 59))) (.leaf (w 110)) (.leaf (w 174)) (.leaf (w 238)))
      (.node (.leaf (lo (f65 54))) (.leaf (w 126)) (.leaf (w 190)) (.leaf (w 254)))
    )

@[expose] def sigTree405_3 (w : Nat → BitVec 32) (_s : Fin 9 → BitVec 32)
    (lo hi : Fin 65 → BitVec 32) (hp : HiProds16) : WordTree4 :=
  .node
    (.node
      (.node (.leaf ((lo (f65 5) + lo (f65 1)))) (.leaf (hi (f65 52))) (.leaf (w 131)) (.leaf (w
        195)))
      (.node (.leaf (hp.hi25)) (.leaf ((hi (f65 1) + hi (f65 5)))) (.leaf (w 147)) (.leaf (w 211)))
      (.node (.leaf (lo (f65 47))) (.leaf (w 99)) (.leaf (w 163)) (.leaf (w 227)))
      (.node (.leaf (hi (f65 61))) (.leaf (w 115)) (.leaf (w 179)) (.leaf (w 243)))
    )
    (.node
      (.node (.leaf (lo (f65 4))) (.leaf (lo (f65 20))) (.leaf (w 135)) (.leaf (w 199)))
      (.node (.leaf (lo (f65 55))) (.leaf (hp.hi40)) (.leaf (w 151)) (.leaf (w 215)))
      (.node (.leaf (hi (f65 51))) (.leaf (w 103)) (.leaf (w 167)) (.leaf (w 231)))
      (.node (.leaf (hi (f65 54))) (.leaf (w 119)) (.leaf (w 183)) (.leaf (w 247)))
    )
    (.node
      (.node (.leaf (hp.hi32)) (.leaf (lo (f65 57))) (.leaf (w 139)) (.leaf (w 203)))
      (.node (.leaf (lo (f65 43))) (.leaf (w 91)) (.leaf (w 155)) (.leaf (w 219)))
      (.node (.leaf (hi (f65 24))) (.leaf (w 107)) (.leaf (w 171)) (.leaf (w 235)))
      (.node (.leaf (lo (f65 44))) (.leaf (w 123)) (.leaf (w 187)) (.leaf (w 251)))
    )
    (.node
      (.node (.leaf (lo (f65 18))) (.leaf (lo (f65 10))) (.leaf (w 143)) (.leaf (w 207)))
      (.node (.leaf (lo (f65 17))) (.leaf (w 95)) (.leaf (w 159)) (.leaf (w 223)))
      (.node (.leaf (hi (f65 50))) (.leaf (w 111)) (.leaf (w 175)) (.leaf (w 239)))
      (.node (.leaf (hi (f65 53))) (.leaf (w 127)) (.leaf (w 191)) (.leaf (w 255)))
    )

@[expose] def sigTree405_gen (w : Nat → BitVec 32) (s : Fin 9 → BitVec 32)
    (lo hi : Fin 65 → BitVec 32) (hp : HiProds16) : WordTree4 :=
  .node (sigTree405_0 w s lo hi hp) (sigTree405_1 w s lo hi hp)
        (sigTree405_2 w s lo hi hp) (sigTree405_3 w s lo hi hp)

@[expose] def sigRegsOvs405_gen (mulSp : BitVec 32) (lo hi : Fin 65 → BitVec 32)
    (hp : HiProds16) : List (Reg × RVal) :=
  [ (.sp, .ptr 0 mulSp 0#32)
  , (.a0, .val (hp.lo33))
  , (.a1, .val (hp.lo36))
  , (.a2, .val (hp.hi36))
  , (.a5, .val ((lo (f65 19) + lo (f65 23))))
  , (.a6, .val ((lo (f65 4) + lo (f65 8))))
  , (.a7, .val ((lo (f65 9) + lo (f65 13))))
  , (.ra, .val (hp.hi37))
  , (.s0, .val ((hp.lo29 + hp.lo25)))
  , (.s10, .val (hp.hi28))
  , (.s11, .val ((lo (f65 3) + lo (f65 7))))
  , (.s2, .val ((lo (f65 14) + lo (f65 18))))
  , (.s3, .val ((lo (f65 5) + lo (f65 1))))
  , (.s4, .val (hp.hi33))
  , (.s5, .val (((if ((lo (f65 14) + lo (f65 18))).ult (lo (f65 18)) then 1#32 else 0#32) + (hi (f65
      22) + (hi (f65 18) + hi (f65 14))))))
  , (.s6, .val ((((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + (if ((lo (f65 2) + lo (f65 6))).ult (lo
      (f65 6)) then 1#32 else 0#32))))
  , (.s8, .val (hp.lo37))
  , (.s9, .val (hp.lo28))
  , (.t0, .val ((lo (f65 2) + lo (f65 6))))
  , (.t3, .val (0x1fffffff#32))
  , (.t4, .val (hp.lo25))
  , (.t5, .val (((hp.hi25 + hp.hi29) + (if ((hp.lo29 + hp.lo25)).ult (hp.lo29) then 1#32 else
      0#32))))
  , (.t6, .val (hp.hi29))
  ]

private noncomputable def tr_stf_405a : List (BitVec 32 × Nat × Operation) := [
  (0x6001207a#32, 4, .ADD .s3 .a0 .a1), (0x6001207e#32, 4, .SLTU .t6 .s3 .a0),
  (0x60012082#32, 2, .SW .s3 ⟨.sp, (.int64 12)⟩), (0x60012084#32, 4, .LW .a0 ⟨.sp, (.int64 332)⟩),
  (0x60012088#32, 2, .ADD .a0 .a0 .t6), (0x6001208a#32, 2, .SW .a0 ⟨.sp, (.int64 68)⟩),
  (0x6001208c#32, 2, .LW .a0 ⟨.sp, (.int64 76)⟩), (0x6001208e#32, 2, .LW .t0 ⟨.sp, (.int64 56)⟩),
  (0x60012090#32, 2, .ADD .t0 .t0 .a0), (0x60012092#32, 4, .SLTU .a6 .t0 .a0),
  (0x60012096#32, 4, .ADD .s6 .s10 .a6), (0x6001209a#32, 2, .LW .a0 ⟨.sp, (.int64 64)⟩),
  (0x6001209c#32, 2, .LW .s11 ⟨.sp, (.int64 40)⟩), (0x6001209e#32, 2, .ADD .s11 .s11 .a0),
  (0x600120a0#32, 4, .SLTU .a0 .s11 .a0), (0x600120a4#32, 2, .ADD .a0 .a0 .t3),
  (0x600120a6#32, 2, .SW .a0 ⟨.sp, (.int64 64)⟩), (0x600120a8#32, 2, .LW .a0 ⟨.sp, (.int64 44)⟩),
  (0x600120aa#32, 2, .LW .a6 ⟨.sp, (.int64 28)⟩), (0x600120ac#32, 2, .ADD .a6 .a6 .a0),
  (0x600120ae#32, 4, .SLTU .s10 .a6 .a0), (0x600120b2#32, 2, .ADD .t2 .t2 .s10),
  (0x600120b4#32, 2, .SW .t2 ⟨.sp, (.int64 56)⟩), (0x600120b6#32, 2, .LW .a0 ⟨.sp, (.int64 52)⟩),
  (0x600120b8#32, 2, .ADD .a7 .a7 .a0), (0x600120ba#32, 4, .SLTU .s9 .a7 .a0),
  (0x600120be#32, 2, .ADD .t4 .t4 .s9), (0x600120c0#32, 2, .SW .t4 ⟨.sp, (.int64 52)⟩),
  (0x600120c2#32, 2, .LW .a0 ⟨.sp, (.int64 60)⟩), (0x600120c4#32, 2, .LW .s2 ⟨.sp, (.int64 36)⟩),
  (0x600120c6#32, 2, .ADD .s2 .s2 .a0), (0x600120c8#32, 4, .SLTU .s5 .s2 .a0),
  (0x600120cc#32, 2, .ADD .s5 .s5 .a5), (0x600120ce#32, 2, .LW .t2 ⟨.sp, (.int64 104)⟩),
  (0x600120d0#32, 4, .SLLI .a0 .t2 29), (0x600120d4#32, 4, .SUB .t4 .a0 .ra),
  (0x600120d8#32, 4, .LW .a1 ⟨.sp, (.int64 320)⟩), (0x600120dc#32, 4, .SLLI .a0 .a1 29),
  (0x600120e0#32, 4, .SUB .a4 .a0 .t1), (0x600120e4#32, 4, .MULHU .a5 .ra .s8),
  (0x600120e8#32, 2, .SW .a5 ⟨.sp, (.int64 76)⟩), (0x600120ea#32, 2, .ADD .a2 .x0 .ra),
  (0x600120ec#32, 4, .MULHU .t6 .t1 .s8)
] -- 43 insns

private noncomputable def tr_stf_405b : List (BitVec 32 × Nat × Operation) := [
  (0x600120f0#32, 2, .ADD .s4 .x0 .t1), (0x600120f2#32, 2, .ADD .a3 .x0 .s8),
  (0x600120f4#32, 2, .ADD .a5 .a5 .t6), (0x600120f6#32, 2, .SW .a4 ⟨.sp, (.int64 80)⟩),
  (0x600120f8#32, 4, .ADD .s0 .a4 .t4), (0x600120fc#32, 4, .SLTU .a0 .s0 .a4),
  (0x60012100#32, 4, .ADD .t5 .a5 .a0), (0x60012104#32, 2, .LW .a0 ⟨.sp, (.int64 84)⟩),
  (0x60012106#32, 2, .LW .a5 ⟨.sp, (.int64 72)⟩), (0x60012108#32, 2, .ADD .a5 .a5 .a0),
  (0x6001210a#32, 4, .SLTU .t1 .a5 .a0), (0x6001210e#32, 4, .LW .a0 ⟨.sp, (.int64 356)⟩),
  (0x60012112#32, 2, .ADD .a0 .a0 .t1), (0x60012114#32, 2, .SW .a0 ⟨.sp, (.int64 84)⟩),
  (0x60012116#32, 4, .LUI .s1 (.int64 0x100)), (0x6001211a#32, 2, .ADDI .s1 .s1 (.int64 (-1))),
  (0x6001211c#32, 2, .SLLI .t2 .t2 20), (0x6001211e#32, 4, .SLLI .t3 .a1 20),
  (0x60012122#32, 4, .LW .t1 ⟨.sp, (.int64 348)⟩), (0x60012126#32, 4, .SLLI .a0 .t1 29),
  (0x6001212a#32, 2, .SLLI .t1 .t1 20), (0x6001212c#32, 2, .LW .a1 ⟨.sp, (.int64 88)⟩),
  (0x6001212e#32, 4, .SLLI .s8 .a1 29), (0x60012132#32, 4, .SUB .s8 .s8 .a1),
  (0x60012136#32, 4, .SLLI .ra .a1 20), (0x6001213a#32, 4, .SUB .a4 .ra .a1),
  (0x6001213e#32, 4, .SW .a4 ⟨.sp, (.int64 356)⟩), (0x60012142#32, 4, .MULHU .ra .a1 .a3),
  (0x60012146#32, 4, .MULHU .a1 .a1 .s1), (0x6001214a#32, 4, .SW .a1 ⟨.sp, (.int64 348)⟩),
  (0x6001214e#32, 2, .LW .a4 ⟨.sp, (.int64 96)⟩), (0x60012150#32, 2, .SUB .a0 .a0 .a4),
  (0x60012152#32, 4, .SUB .s9 .t2 .a2), (0x60012156#32, 4, .MULHU .s10 .a2 .s1),
  (0x6001215a#32, 4, .SUB .a1 .t3 .s4), (0x6001215e#32, 2, .SW .a1 ⟨.sp, (.int64 88)⟩),
  (0x60012160#32, 4, .MULHU .a1 .s4 .s1), (0x60012164#32, 2, .SW .a1 ⟨.sp, (.int64 44)⟩),
  (0x60012166#32, 4, .SUB .a1 .t1 .a4), (0x6001216a#32, 4, .MULHU .a2 .a4 .s1),
  (0x6001216e#32, 4, .MULHU .s4 .a4 .a3), (0x60012172#32, 2, .ADD .t3 .x0 .a3),
  (0x60012174#32, 2, .SW .a3 ⟨.sp, (.int64 20)⟩)
] -- 43 insns

private theorem chk_stf_405a : boot0CheckTrace tr_stf_405a := by decide
private theorem chk_stf_405b : boot0CheckTrace tr_stf_405b := by decide

private noncomputable def runStf405 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_stf_405a cs0 with
  | none => none
  | some cs1 => cryptoSymTraceV2 tr_stf_405b cs1

private theorem runStf405_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runStf405 cs0).map summary = some exp) :
    ∃ (cs2 : CryptoSymStateV2) (st2 : MmioState 32),
      Boot0Steps env 86 st0 st2 ∧ st2.mmioLog = st0.mmioLog ∧
      cs2.Matches frame st2 ∧ summary cs2 = exp := by
  obtain ⟨cs2, hR, hEq⟩ := option_map_some_exists hRun
  unfold runStf405 at hR
  cases h1 : cryptoSymTraceV2 tr_stf_405a cs0 with | none => rw [h1] at hR; cases hR | some cs1 =>
  rw [h1] at hR; dsimp only at hR
  obtain ⟨st1, hB1, hL1, hM1⟩ := cryptoSymTraceV2_sound env tr_stf_405a chk_stf_405a hMatch h1
  obtain ⟨st2, hB2, hL2, hM2⟩ := cryptoSymTraceV2_sound env tr_stf_405b chk_stf_405b hM1 hR
  exact ⟨cs2, st2, hB1.trans hB2, by rw [hL2, hL1], hM2, hEq⟩

private structure Sig405RA where
  pc : BitVec 32
  sp : BitVec 32
  s7 : BitVec 32
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a2 : BitVec 32
  r_a5 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32

private structure Sig405RB where
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private structure Sig405Ckpt where
  ra : Sig405RA
  rb : Sig405RB
  mem : CryptoMemV2

private noncomputable def sig405Summary (cs : CryptoSymStateV2) : Sig405Ckpt :=
  let ra : Sig405RA :=
    { pc := cs.pc, sp := (cs.regs.get .sp).eval, s7 := (cs.regs.get .s7).eval,
      r_a0 := (cs.regs.get .a0).eval, r_a1 := (cs.regs.get .a1).eval,
      r_a2 := (cs.regs.get .a2).eval, r_a5 := (cs.regs.get .a5).eval,
      r_a6 := (cs.regs.get .a6).eval, r_a7 := (cs.regs.get .a7).eval,
      r_ra := (cs.regs.get .ra).eval, r_s0 := (cs.regs.get .s0).eval,
      r_s10 := (cs.regs.get .s10).eval, r_s11 := (cs.regs.get .s11).eval,
      r_s2 := (cs.regs.get .s2).eval }
  let rb : Sig405RB :=
    { r_s3 := (cs.regs.get .s3).eval, r_s4 := (cs.regs.get .s4).eval,
      r_s5 := (cs.regs.get .s5).eval, r_s6 := (cs.regs.get .s6).eval,
      r_s8 := (cs.regs.get .s8).eval, r_s9 := (cs.regs.get .s9).eval,
      r_t0 := (cs.regs.get .t0).eval, r_t3 := (cs.regs.get .t3).eval,
      r_t4 := (cs.regs.get .t4).eval, r_t5 := (cs.regs.get .t5).eval,
      r_t6 := (cs.regs.get .t6).eval }
  ⟨ra, rb, cs.mem⟩

private noncomputable def sig405Exp (mulSp s7v : BitVec 32) (w : Nat → BitVec 32)
    (s : Fin 9 → BitVec 32) (lo hi : Fin 65 → BitVec 32) (hp : HiProds16) : Sig405Ckpt :=
  let ra : Sig405RA :=
    { pc := 0x60012176#32, sp := mulSp + 0#32, s7 := s7v, r_a0 := hp.lo33, r_a1 := hp.lo36,
      r_a2 := hp.hi36, r_a5 := (lo (f65 19) + lo (f65 23)), r_a6 := (lo (f65 4) + lo (f65 8)),
      r_a7 := (lo (f65 9) + lo (f65 13)), r_ra := hp.hi37, r_s0 := (hp.lo29 + hp.lo25),
      r_s10 := hp.hi28, r_s11 := (lo (f65 3) + lo (f65 7)), r_s2 := (lo (f65 14) + lo (f65 18)) }
  let rb : Sig405RB :=
    { r_s3 := (lo (f65 5) + lo (f65 1)), r_s4 := hp.hi33,
      r_s5 := ((if ((lo (f65 14) + lo (f65 18))).ult (lo (f65 18)) then 1#32 else 0#32) + (hi (f65
        22) + (hi (f65 18) + hi (f65 14)))),
      r_s6 := (((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + (if ((lo (f65 2) + lo (f65 6))).ult (lo
        (f65 6)) then 1#32 else 0#32)),
      r_s8 := hp.lo37, r_s9 := hp.lo28, r_t0 := (lo (f65 2) + lo (f65 6)), r_t3 := 0x1fffffff#32,
      r_t4 := hp.lo25,
      r_t5 := ((hp.hi25 + hp.hi29) + (if ((hp.lo29 + hp.lo25)).ult (hp.lo29) then 1#32 else 0#32)),
      r_t6 := hp.hi29 }
  ⟨ra, rb, ⟨.wordTree mulSp 4 99 (sigTree405_gen w s lo hi hp), .empty, .empty, .empty, .empty,
    .empty⟩⟩

theorem sigTryFrom_to405_correct (env : MmioEnv 32) (st319 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32)
    (hMatch :
      let s := unpackWords8ToScalar29 (fun i => w (90 + i.val))
      let lo : Fin 65 → BitVec 32 := fun k => s64Lo (scalarKaratsubaProd65 s scalarR k)
      let hi : Fin 65 → BitVec 32 := fun k => s64Hi (scalarKaratsubaProd65 s scalarR k)
      (CryptoSymStateV2.mk 0x6001_207a#32
        (mkCryptoRegsV2 st319.mach.data.regs (sigRegsOvs319 mulSp s lo hi))
        (CryptoMemV2.mk (.wordTree mulSp 4 99 (sigTree319 w s lo hi))
          .empty .empty .empty .empty .empty)).Matches frame st319) :
    let s := unpackWords8ToScalar29 (fun i => w (90 + i.val))
    let lo : Fin 65 → BitVec 32 := fun k => s64Lo (scalarKaratsubaProd65 s scalarR k)
    let hi : Fin 65 → BitVec 32 := fun k => s64Hi (scalarKaratsubaProd65 s scalarR k)
    let hp := hiProds16Canon lo hi
    ∃ st405 : MmioState 32,
      Boot0Steps env 86 st319 st405 ∧ st405.mmioLog = st319.mmioLog ∧
      st405.mach.data.regs.get .s7 = st319.mach.data.regs.get .s7 ∧
      (CryptoSymStateV2.mk 0x60012176#32
        (mkCryptoRegsV2 st405.mach.data.regs (sigRegsOvs405_gen mulSp lo hi hp))
        (CryptoMemV2.mk (.wordTree mulSp 4 99 (sigTree405_gen w s lo hi hp))
          .empty .empty .empty .empty .empty)).Matches frame st405 := by
  intro s lo hi hp
  let cs0 : CryptoSymStateV2 :=
    ⟨0x6001_207a#32, mkCryptoRegsV2 st319.mach.data.regs (sigRegsOvs319 mulSp s lo hi),
     ⟨.wordTree mulSp 4 99 (sigTree319 w s lo hi), .empty, .empty, .empty, .empty, .empty⟩⟩
  let exp := sig405Exp mulSp (st319.mach.data.regs.get .s7) w s lo hi (hiProds16Raw w s)
  have hRun : (runStf405 cs0).map sig405Summary = some exp := rfl
  obtain ⟨cs2, st2, hB2, hL2, ⟨hPc2, hAg, hMem2⟩, hEq⟩ :=
    runStf405_sound env cs0 frame st319 sig405Summary exp hMatch hRun
  have hHpEq : hiProds16Raw w s = hp := hiProds16Raw_eq_canon w
  have hExpEq : exp = sig405Exp mulSp (st319.mach.data.regs.get .s7) w s lo hi hp := by
    dsimp only [exp]; rw [hHpEq]
  rw [hExpEq] at hEq
  have hMEq : cs2.mem = CryptoMemV2.mk (.wordTree mulSp 4 99 (sigTree405_gen w s lo hi hp))
      .empty .empty .empty .empty .empty := congrArg Sig405Ckpt.mem hEq
  rw [hMEq] at hMem2
  refine ⟨st2, hB2, hL2, (hAg .s7).1.trans (congrArg (fun x => x.ra.s7) hEq),
    hPc2.trans (congrArg pc64 (congrArg (fun x => x.ra.pc) hEq)), ?_, hMem2⟩
  apply mkCryptoRegsV2_agrees; intro p hp_
  simp only [sigRegsOvs405_gen, List.mem_cons, List.not_mem_nil, or_false] at hp_
  rcases hp_ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp, ((hAg .sp).1.trans (congrArg (fun x => x.ra.sp) hEq)), rfl⟩
  · exact ⟨by simp, (hAg .a0).1.trans (congrArg (fun x => x.ra.r_a0) hEq), trivial⟩
  · exact ⟨by simp, (hAg .a1).1.trans (congrArg (fun x => x.ra.r_a1) hEq), trivial⟩
  · exact ⟨by simp, (hAg .a2).1.trans (congrArg (fun x => x.ra.r_a2) hEq), trivial⟩
  · exact ⟨by simp, (hAg .a5).1.trans (congrArg (fun x => x.ra.r_a5) hEq), trivial⟩
  · exact ⟨by simp, (hAg .a6).1.trans (congrArg (fun x => x.ra.r_a6) hEq), trivial⟩
  · exact ⟨by simp, (hAg .a7).1.trans (congrArg (fun x => x.ra.r_a7) hEq), trivial⟩
  · exact ⟨by simp, (hAg .ra).1.trans (congrArg (fun x => x.ra.r_ra) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s0).1.trans (congrArg (fun x => x.ra.r_s0) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s10).1.trans (congrArg (fun x => x.ra.r_s10) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s11).1.trans (congrArg (fun x => x.ra.r_s11) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s2).1.trans (congrArg (fun x => x.ra.r_s2) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s3).1.trans (congrArg (fun x => x.rb.r_s3) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s4).1.trans (congrArg (fun x => x.rb.r_s4) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s5).1.trans (congrArg (fun x => x.rb.r_s5) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s6).1.trans (congrArg (fun x => x.rb.r_s6) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s8).1.trans (congrArg (fun x => x.rb.r_s8) hEq), trivial⟩
  · exact ⟨by simp, (hAg .s9).1.trans (congrArg (fun x => x.rb.r_s9) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t0).1.trans (congrArg (fun x => x.rb.r_t0) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t3).1.trans (congrArg (fun x => x.rb.r_t3) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t4).1.trans (congrArg (fun x => x.rb.r_t4) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t5).1.trans (congrArg (fun x => x.rb.r_t5) hEq), trivial⟩
  · exact ⟨by simp, (hAg .t6).1.trans (congrArg (fun x => x.rb.r_t6) hEq), trivial⟩

structure ZKaratsubaOk (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) : Prop where
  z0 : z (f17 0) = P (f65 0)
  z1 : z (f17 1) = (P (f65 1) + P (f65 5))
  z2 : z (f17 2) = ((P (f65 2) + P (f65 6)) + P (f65 10))
  z3 : z (f17 3) = (((P (f65 3) + P (f65 7)) + P (f65 11)) + P (f65 15))
  z4 : z (f17 4) = ((((P (f65 4) + P (f65 8)) + P (f65 12)) + P (f65 16)) + P (f65 20))
  z5 : z (f17 5) = ((((P (f65 9) + P (f65 13)) + P (f65 17)) + P (f65 21)) + ((P (f65 41) - P (f65
    0)) - P (f65 25)))
  z6 : z (f17 6) = (((P (f65 14) + P (f65 18)) + P (f65 22)) + (((P (f65 42) + P (f65 46)) - (P (f65
    1) + P (f65 5))) - (P (f65 25) + P (f65 29))))
  z7 : z (f17 7) = ((P (f65 19) + P (f65 23)) + ((((P (f65 43) + P (f65 47)) + P (f65 51)) - ((P
    (f65 2) + P (f65 6)) + P (f65 10))) - ((P (f65 25) + P (f65 29)) + P (f65 33))))
  z8 : z (f17 8) = (P (f65 24) + (((((P (f65 44) + P (f65 48)) + P (f65 52)) + P (f65 56)) - (((P
    (f65 3) + P (f65 7)) + P (f65 11)) + P (f65 15))) - (((P (f65 28) + P (f65 29)) + P (f65 33)) +
    P (f65 37))))
  z9 : z (f17 9) = ((((((P (f65 45) + P (f65 49)) + P (f65 53)) + P (f65 57)) + P (f65 61)) - ((((P
    (f65 4) + P (f65 8)) + P (f65 12)) + P (f65 16)) + P (f65 20))) - ((P (f65 32) + P (f65 33)) + P
    (f65 37)))
  z10 : z (f17 10) = (P (f65 25) + (((((P (f65 50) + P (f65 54)) + P (f65 58)) + P (f65 62)) - (((P
    (f65 9) + P (f65 13)) + P (f65 17)) + P (f65 21))) - (P (f65 36) + P (f65 37))))
  z11 : z (f17 11) = ((P (f65 25) + P (f65 29)) + ((((P (f65 55) + P (f65 59)) + P (f65 63)) - ((P
    (f65 14) + P (f65 18)) + P (f65 22))) - P (f65 40)))
  z12 : z (f17 12) = (((P (f65 25) + P (f65 29)) + P (f65 33)) + ((P (f65 60) + P (f65 64)) - (P
    (f65 19) + P (f65 23))))
  z13 : z (f17 13) = (((P (f65 28) + P (f65 29)) + P (f65 33)) + P (f65 37))
  z14 : z (f17 14) = ((P (f65 32) + P (f65 33)) + P (f65 37))
  z15 : z (f17 15) = (P (f65 36) + P (f65 37))
  z16 : z (f17 16) = P (f65 40)
  c0hi : s64Hi (montP0 z).1 = 0#32

private theorem zKaratsubaOk_gen (P : Fin 65 → BitVec 64)
    (h26 : P (f65 26) = P (f65 25)) (h27 : P (f65 27) = P (f65 25))
    (h30 : P (f65 30) = P (f65 29)) (h31 : P (f65 31) = P (f65 29))
    (h34 : P (f65 34) = P (f65 33)) (h35 : P (f65 35) = P (f65 33))
    (h38 : P (f65 38) = P (f65 37)) (h39 : P (f65 39) = P (f65 37))
    (hC0 : s64Hi (montP0 (scalarKaratsubaRecombine P)).1 = 0#32) :
    ZKaratsubaOk P (scalarKaratsubaRecombine P) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   by change P (f65 14) + P (f65 18) + P (f65 22) + (P (f65 42) + P (f65 46) - (P (f65 1) + P (f65
     5)) - (P (f65 26) + P (f65 29))) = _; rw [h26],
   by change P (f65 19) + P (f65 23) + (P (f65 43) + P (f65 47) + P (f65 51) - (P (f65 2) + P (f65
     6) + P (f65 10)) - (P (f65 27) + P (f65 30) + P (f65 33))) = _; rw [h27, h30],
   by change P (f65 24) + (P (f65 44) + P (f65 48) + P (f65 52) + P (f65 56) - (P (f65 3) + P (f65
     7) + P (f65 11) + P (f65 15)) - (P (f65 28) + P (f65 31) + P (f65 34) + P (f65 37))) = _; rw
     [h31, h34],
   by change P (f65 45) + P (f65 49) + P (f65 53) + P (f65 57) + P (f65 61) - (P (f65 4) + P (f65 8)
     + P (f65 12) + P (f65 16) + P (f65 20)) - (P (f65 32) + P (f65 35) + P (f65 38)) = _; rw [h35,
     h38],
   by change P (f65 25) + (P (f65 50) + P (f65 54) + P (f65 58) + P (f65 62) - (P (f65 9) + P (f65
     13) + P (f65 17) + P (f65 21)) - (P (f65 36) + P (f65 39))) = _; rw [h39],
   by change P (f65 26) + P (f65 29) + (P (f65 55) + P (f65 59) + P (f65 63) - (P (f65 14) + P (f65
     18) + P (f65 22)) - P (f65 40)) = _; rw [h26],
   by change P (f65 27) + P (f65 30) + P (f65 33) + (P (f65 60) + P (f65 64) - (P (f65 19) + P (f65
     23))) = _; rw [h27, h30],
   by change P (f65 28) + P (f65 31) + P (f65 34) + P (f65 37) = _; rw [h31, h34],
   by change P (f65 32) + P (f65 35) + P (f65 38) = _; rw [h35, h38],
   by change P (f65 36) + P (f65 39) = _; rw [h39],
   rfl, hC0⟩

theorem zKaratsubaOk_proof (w : Nat → BitVec 32) :
    let s := unpackWords8ToScalar29 (fun i => w (90 + i.val))
    let P := scalarKaratsubaProd65 s scalarR
    ZKaratsubaOk P (scalarKaratsubaRecombine P) := by
  intro s P
  have h0 : (scalarKaratsubaRecombine P (f17 0)).toNat < 2 ^ 58 := by
    change ((s (f9 0)).zeroExtend 64 * (scalarR (f9 0)).zeroExtend 64).toNat < 2 ^ 58
    have hz1 : ((s (f9 0)).zeroExtend 64).toNat = (s (f9 0)).toNat := by
      change ((s (f9 0)).setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (s (f9 0)).isLt (by decide))]
    have hz2 : ((scalarR (f9 0)).zeroExtend 64).toNat = (scalarR (f9 0)).toNat := by decide
    have hlt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
      (unpackWords8ToScalar29_lt_29 (fun i => w (90 + i.val)) (f9 0)) (scalarR_lt_29 (f9 0)))
      (by decide : 2 ^ 29 * 2 ^ 29 ≤ 2 ^ 58)
    rw [BitVec.toNat_mul, hz1, hz2, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]; exact hlt
  exact zKaratsubaOk_gen P rfl rfl rfl rfl rfl rfl rfl rfl (montP0_hi_eq_zero _ h0)

@[expose] noncomputable def stf0_z16 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  (lo (f65 40), hi (f65 40))

theorem stf0_z16_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z16 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 16)), s64Hi (z (f17 16))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x60 := P (f65 40)
  change (lo (f65 40), hi (f65 40)) = _
  refine Prod.ext ?_ ?_
  · have heq : x60 = (z (f17 16)) := by
      rw [hZ.z16]
    exact congrArg s64Lo heq
  · have heq : x60 = (z (f17 16)) := by
      rw [hZ.z16]
    exact congrArg s64Hi heq
@[expose] noncomputable def stf0_z15 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v25 := hi (f65 36) + hi (f65 37); let v38 := lo (f65 36) + lo (f65 37)
  let v39 := if (v38).ult (lo (f65 37)) then 1#32 else 0#32; let v40 := v39 + v25
  (v38, v40)

theorem stf0_z15_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z15 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 15)), s64Hi (z (f17 15))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x59 := P (f65 37); let x64 := P (f65 36); let x70 := (x64 + x59)
  let v25 := hi (f65 36) + hi (f65 37); let v38 := lo (f65 36) + lo (f65 37)
  let v39 := if (v38).ult (lo (f65 37)) then 1#32 else 0#32; let v40 := v39 + v25
  have h_v25 := hi_add_to v25 ((s64Hi x59 + s64Hi x64)) rfl rfl rfl (bv_expr_eq (bvEnv [s64Hi x59,
    s64Hi x64]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v38 := lo_add v38 x70 rfl rfl rfl rfl
  have h_v39 := sltu_hi v39 x70 x59 x64 rfl h_v38 rfl (bv64_add_sub_right x64 x59)
  have h_v40 := hi_add_to v40 (s64Hi x70) rfl h_v39 h_v25 (bv_expr_eq (bvEnv [s64Hi x59, s64Hi x64,
    s64Hi x70]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  change (v38, v40) = _
  refine Prod.ext ?_ ?_
  · have heq : x70 = (z (f17 15)) := by
      rw [hZ.z15]
    exact h_v38.trans (congrArg s64Lo heq)
  · have heq : x70 = (z (f17 15)) := by
      rw [hZ.z15]
    exact h_v40.trans (congrArg s64Hi heq)
@[expose] noncomputable def stf0_z14 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v26 := hi (f65 37) + hi (f65 33); let v35 := lo (f65 37) + lo (f65 33)
  let v36 := if (v35).ult (lo (f65 37)) then 1#32 else 0#32; let v37 := v26 + v36
  let v67 := hi (f65 32) + v37; let v97 := lo (f65 32) + v35
  let v98 := if (v97).ult (v35) then 1#32 else 0#32; let v99 := v98 + v67
  (v97, v99)

theorem stf0_z14_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z14 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 14)), s64Hi (z (f17 14))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x59 := P (f65 37); let x61 := P (f65 33); let x63 := P (f65 32); let x69 := (x59 + x61)
  let x86 := (x63 + x69)
  let v26 := hi (f65 37) + hi (f65 33); let v35 := lo (f65 37) + lo (f65 33)
  let v36 := if (v35).ult (lo (f65 37)) then 1#32 else 0#32; let v37 := v26 + v36
  let v67 := hi (f65 32) + v37; let v97 := lo (f65 32) + v35
  let v98 := if (v97).ult (v35) then 1#32 else 0#32; let v99 := v98 + v67
  have h_v26 := hi_add v26 rfl rfl rfl; have h_v35 := lo_add v35 x69 rfl rfl rfl rfl
  have h_v36 := sltu_hi v36 x69 x59 x61 rfl h_v35 rfl (bv64_add_sub_left x59 x61)
  have h_v37 := hi_add_to v37 (s64Hi x69) rfl h_v26 h_v36 (bv_expr_eq (bvEnv [s64Hi x59, s64Hi x61,
    s64Hi x69]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v67 := hi_add v67 rfl rfl h_v37; have h_v97 := lo_add v97 x86 rfl rfl h_v35 rfl
  have h_v98 := sltu_hi v98 x86 x69 x63 rfl h_v97 h_v35 (bv64_add_sub_right x63 x69)
  have h_v99 := hi_add_to v99 (s64Hi x86) rfl h_v98 h_v67 (bv_expr_eq (bvEnv [s64Hi x63, s64Hi x69,
    s64Hi x86]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  change (v97, v99) = _
  refine Prod.ext ?_ ?_
  · have heq : x86 = (z (f17 14)) := by
      rw [hZ.z14]; exact bv_expr_eq (bvEnv [P (f65 32), P (f65 33), P (f65 37)]) (.p (.a 0) (.p (.a
        2) (.a 1))) (.p (.p (.a 0) (.a 1)) (.a 2)) rfl
    exact h_v97.trans (congrArg s64Lo heq)
  · have heq : x86 = (z (f17 14)) := by
      rw [hZ.z14]; exact bv_expr_eq (bvEnv [P (f65 32), P (f65 33), P (f65 37)]) (.p (.a 0) (.p (.a
        2) (.a 1))) (.p (.p (.a 0) (.a 1)) (.a 2)) rfl
    exact h_v99.trans (congrArg s64Hi heq)
@[expose] noncomputable def stf0_z13 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v26 := hi (f65 37) + hi (f65 33); let v35 := lo (f65 37) + lo (f65 33)
  let v36 := if (v35).ult (lo (f65 37)) then 1#32 else 0#32; let v37 := v26 + v36
  let v63 := v35 + lo (f65 28); let v64 := if (v63).ult (v35) then 1#32 else 0#32
  let v65 := v64 + hi (f65 29); let v66 := hi (f65 28) + v37; let v96 := v66 + v65
  let v123 := lo (f65 29) + v63; let v124 := if (v123).ult (v63) then 1#32 else 0#32
  let v125 := v124 + v96
  (v123, v125)

theorem stf0_z13_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z13 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 13)), s64Hi (z (f17 13))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x56 := P (f65 29); let x59 := P (f65 37); let x61 := P (f65 33); let x62 := P (f65 28)
  let x69 := (x59 + x61); let x78 := (x69 + x62); let x94 := (x56 + x78)
  let v26 := hi (f65 37) + hi (f65 33); let v35 := lo (f65 37) + lo (f65 33)
  let v36 := if (v35).ult (lo (f65 37)) then 1#32 else 0#32; let v37 := v26 + v36
  let v63 := v35 + lo (f65 28); let v64 := if (v63).ult (v35) then 1#32 else 0#32
  let v65 := v64 + hi (f65 29); let v66 := hi (f65 28) + v37; let v96 := v66 + v65
  let v123 := lo (f65 29) + v63; let v124 := if (v123).ult (v63) then 1#32 else 0#32
  let v125 := v124 + v96
  have h_v26 := hi_add v26 rfl rfl rfl; have h_v35 := lo_add v35 x69 rfl rfl rfl rfl
  have h_v36 := sltu_hi v36 x69 x59 x61 rfl h_v35 rfl (bv64_add_sub_left x59 x61)
  have h_v37 := hi_add_to v37 (s64Hi x69) rfl h_v26 h_v36 (bv_expr_eq (bvEnv [s64Hi x59, s64Hi x61,
    s64Hi x69]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v63 := lo_add v63 x78 rfl h_v35 rfl rfl
  have h_v64 := sltu_hi v64 x78 x69 x62 rfl h_v63 h_v35 (bv64_add_sub_left x69 x62)
  have h_v65 := hi_add_to v65 ((((s64Hi x56 + s64Hi x78) - s64Hi x62) - s64Hi x69)) rfl h_v64 rfl
    (bv_expr_eq (bvEnv [s64Hi x56, s64Hi x62, s64Hi x69, s64Hi x78]) (.p (.m (.m (.a 3) (.a 2)) (.a
    1)) (.a 0)) (.m (.m (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) rfl)
  have h_v66 := hi_add v66 rfl rfl h_v37
  have h_v96 := hi_add_to v96 ((s64Hi x56 + s64Hi x78)) rfl h_v66 h_v65 (bv_expr_eq (bvEnv [s64Hi
    x56, s64Hi x62, s64Hi x69, s64Hi x78]) (.p (.p (.a 1) (.a 2)) (.m (.m (.p (.a 0) (.a 3)) (.a 1))
    (.a 2))) (.p (.a 0) (.a 3)) rfl)
  have h_v123 := lo_add v123 x94 rfl rfl h_v63 rfl
  have h_v124 := sltu_hi v124 x94 x78 x56 rfl h_v123 h_v63 (bv64_add_sub_right x56 x78)
  have h_v125 := hi_add_to v125 (s64Hi x94) rfl h_v124 h_v96 (bv_expr_eq (bvEnv [s64Hi x56, s64Hi
    x78, s64Hi x94]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  change (v123, v125) = _
  refine Prod.ext ?_ ?_
  · have heq : x94 = (z (f17 13)) := by
      rw [hZ.z13]; exact bv_expr_eq (bvEnv [P (f65 28), P (f65 29), P (f65 33), P (f65 37)]) (.p (.a
        1) (.p (.p (.a 3) (.a 2)) (.a 0))) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) rfl
    exact h_v123.trans (congrArg s64Lo heq)
  · have heq : x94 = (z (f17 13)) := by
      rw [hZ.z13]; exact bv_expr_eq (bvEnv [P (f65 28), P (f65 29), P (f65 33), P (f65 37)]) (.p (.a
        1) (.p (.p (.a 3) (.a 2)) (.a 0))) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) rfl
    exact h_v125.trans (congrArg s64Hi heq)
@[expose] noncomputable def stf0_z12 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v18 := hi (f65 25) + hi (f65 29); let v19 := lo (f65 29) + lo (f65 25)
  let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32; let v21 := v18 + v20
  let v22 := lo (f65 19) + lo (f65 23); let v23 := if (v22).ult (lo (f65 23)) then 1#32 else 0#32
  let v24 := (hi (f65 19) + hi (f65 23)) + v23; let v31 := v19 + lo (f65 33)
  let v32 := if (v22).ult (v31) then 1#32 else 0#32; let v33 := v22 - v31
  let v34 := if (v31).ult (lo (f65 33)) then 1#32 else 0#32; let v61 := v21 + hi (f65 33)
  let v62 := v24 - v32; let v68 := lo (f65 60) + lo (f65 64)
  let v69 := if (v68).ult (lo (f65 60)) then 1#32 else 0#32
  let v70 := (hi (f65 64) + hi (f65 60)) + v69; let v95 := v34 + v61
  let v100 := if (v68).ult (v33) then 1#32 else 0#32; let v101 := v70 - v100; let v122 := v62 - v95
  let v176 := v101 - v122; let v211 := v68 - v33
  (v211, v176)

theorem stf0_z12_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z12 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 12)), s64Hi (z (f17 12))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x19 := P (f65 64); let x20 := P (f65 60); let x22 := P (f65 19); let x23 := P (f65 23)
  let x55 := P (f65 25); let x56 := P (f65 29); let x57 := (x56 + x55); let x58 := (x22 + x23)
  let x61 := P (f65 33); let x67 := (x57 + x61); let x68 := (x58 - x67); let x79 := (x20 + x19)
  let x87 := (x79 - x68)
  let v18 := hi (f65 25) + hi (f65 29); let v19 := lo (f65 29) + lo (f65 25)
  let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32; let v21 := v18 + v20
  let v22 := lo (f65 19) + lo (f65 23); let v23 := if (v22).ult (lo (f65 23)) then 1#32 else 0#32
  let v24 := (hi (f65 19) + hi (f65 23)) + v23; let v31 := v19 + lo (f65 33)
  let v32 := if (v22).ult (v31) then 1#32 else 0#32; let v33 := v22 - v31
  let v34 := if (v31).ult (lo (f65 33)) then 1#32 else 0#32; let v61 := v21 + hi (f65 33)
  let v62 := v24 - v32; let v68 := lo (f65 60) + lo (f65 64)
  let v69 := if (v68).ult (lo (f65 60)) then 1#32 else 0#32
  let v70 := (hi (f65 64) + hi (f65 60)) + v69; let v95 := v34 + v61
  let v100 := if (v68).ult (v33) then 1#32 else 0#32; let v101 := v70 - v100; let v122 := v62 - v95
  let v176 := v101 - v122; let v211 := v68 - v33
  have h_v18 := hi_add v18 rfl rfl rfl; have h_v19 := lo_add v19 x57 rfl rfl rfl rfl
  have h_v20 := sltu_hi v20 x57 x56 x55 rfl h_v19 rfl (bv64_add_sub_left x56 x55)
  have h_v21 := hi_add_to v21 (s64Hi x57) rfl h_v18 h_v20 (bv_expr_eq (bvEnv [s64Hi x55, s64Hi x56,
    s64Hi x57]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v22 := lo_add v22 x58 rfl rfl rfl rfl
  have h_v23 := sltu_hi v23 x58 x23 x22 rfl h_v22 rfl (bv64_add_sub_right x22 x23)
  have h_v24 := hi_add_to v24 (s64Hi x58) rfl rfl h_v23 (bv_expr_eq (bvEnv [s64Hi x22, s64Hi x23,
    s64Hi x58]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v31 := lo_add v31 x67 rfl h_v19 rfl rfl
  have h_v32 := sltu_hi v32 x58 x67 x68 rfl h_v22 h_v31 rfl
  have h_v33 := lo_sub v33 x68 rfl h_v22 h_v31 (show (x58 - x67) = x68 from rfl)
  have h_v34 := sltu_hi v34 x67 x61 x57 rfl h_v31 rfl (bv64_add_sub_right x57 x61)
  have h_v61 := hi_add v61 rfl h_v21 rfl
  have h_v62 := hi_sub_to v62 ((s64Hi x67 + s64Hi x68)) rfl h_v24 h_v32 (bv_expr_eq (bvEnv [s64Hi
    x58, s64Hi x67, s64Hi x68]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v68 := lo_add v68 x79 rfl rfl rfl rfl
  have h_v69 := sltu_hi v69 x79 x20 x19 rfl h_v68 rfl (bv64_add_sub_left x20 x19)
  have h_v70 := hi_add_to v70 (s64Hi x79) rfl rfl h_v69 (bv_expr_eq (bvEnv [s64Hi x19, s64Hi x20,
    s64Hi x79]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v95 := hi_add_to v95 (s64Hi x67) rfl h_v34 h_v61 (bv_expr_eq (bvEnv [s64Hi x57, s64Hi x61,
    s64Hi x67]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v100 := sltu_hi v100 x79 x68 x87 rfl h_v68 h_v33 rfl
  have h_v101 := hi_sub_to v101 ((s64Hi x68 + s64Hi x87)) rfl h_v70 h_v100 (bv_expr_eq (bvEnv [s64Hi
    x68, s64Hi x79, s64Hi x87]) (.m (.a 1) (.m (.m (.a 1) (.a 0)) (.a 2))) (.p (.a 0) (.a 2)) rfl)
  have h_v122 := hi_sub_to v122 (s64Hi x68) rfl h_v62 h_v95 (bv_expr_eq (bvEnv [s64Hi x67, s64Hi
    x68]) (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v176 := hi_sub_to v176 (s64Hi x87) rfl h_v101 h_v122 (bv_expr_eq (bvEnv [s64Hi x68, s64Hi
    x87]) (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v211 := lo_sub v211 x87 rfl h_v68 h_v33 (show (x79 - x68) = x87 from rfl)
  change (v211, v176) = _
  refine Prod.ext ?_ ?_
  · have heq : x87 = (z (f17 12)) := by
      rw [hZ.z12]; exact bv_expr_eq (bvEnv [P (f65 19), P (f65 23), P (f65 25), P (f65 29), P (f65
        33), P (f65 60), P (f65 64)]) (.m (.p (.a 5) (.a 6)) (.m (.p (.a 0) (.a 1)) (.p (.p (.a 3)
        (.a 2)) (.a 4)))) (.p (.p (.p (.a 2) (.a 3)) (.a 4)) (.m (.p (.a 5) (.a 6)) (.p (.a 0) (.a
        1)))) rfl
    exact h_v211.trans (congrArg s64Lo heq)
  · have heq : x87 = (z (f17 12)) := by
      rw [hZ.z12]; exact bv_expr_eq (bvEnv [P (f65 19), P (f65 23), P (f65 25), P (f65 29), P (f65
        33), P (f65 60), P (f65 64)]) (.m (.p (.a 5) (.a 6)) (.m (.p (.a 0) (.a 1)) (.p (.p (.a 3)
        (.a 2)) (.a 4)))) (.p (.p (.p (.a 2) (.a 3)) (.a 4)) (.m (.p (.a 5) (.a 6)) (.p (.a 0) (.a
        1)))) rfl
    exact h_v176.trans (congrArg s64Hi heq)
@[expose] noncomputable def stf0_z11 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v15 := lo (f65 14) + lo (f65 18); let v16 := if (v15).ult (lo (f65 18)) then 1#32 else 0#32
  let v17 := v16 + (hi (f65 22) + (hi (f65 18) + hi (f65 14))); let v18 := hi (f65 25) + hi (f65 29)
  let v19 := lo (f65 29) + lo (f65 25); let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32
  let v21 := v18 + v20; let v27 := lo (f65 22) + v15
  let v28 := if (v27).ult (v15) then 1#32 else 0#32
  let v29 := if (v27).ult (v19) then 1#32 else 0#32; let v30 := v27 - v19; let v55 := v28 + v17
  let v60 := v29 + v21; let v84 := lo (f65 55) + lo (f65 63)
  let v85 := if (v84).ult (lo (f65 55)) then 1#32 else 0#32
  let v86 := (hi (f65 63) + hi (f65 55)) + v85; let v94 := v55 - v60; let v154 := lo (f65 40) + v30
  let v155 := if (v84).ult (v154) then 1#32 else 0#32; let v156 := v86 - v155
  let v167 := v84 - v154; let v168 := if (v154).ult (v30) then 1#32 else 0#32
  let v186 := hi (f65 40) + v94; let v187 := v168 + v186; let v188 := v156 + hi (f65 59)
  let v204 := v188 - v187; let v227 := lo (f65 59) + v167
  let v228 := if (v227).ult (v167) then 1#32 else 0#32; let v229 := v228 + v204
  (v227, v229)

theorem stf0_z11_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z11 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 11)), s64Hi (z (f17 11))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x2 := P (f65 22); let x3 := P (f65 18); let x4 := P (f65 14); let x17 := P (f65 63)
  let x18 := P (f65 55); let x33 := P (f65 59); let x54 := (x4 + x3); let x55 := P (f65 25)
  let x56 := P (f65 29); let x57 := (x56 + x55); let x60 := P (f65 40); let x65 := (x2 + x54)
  let x66 := (x65 - x57); let x84 := (x18 + x17); let x104 := (x60 + x66); let x105 := (x84 - x104)
  let x120 := (x33 + x105)
  let v15 := lo (f65 14) + lo (f65 18); let v16 := if (v15).ult (lo (f65 18)) then 1#32 else 0#32
  let v17 := v16 + (hi (f65 22) + (hi (f65 18) + hi (f65 14))); let v18 := hi (f65 25) + hi (f65 29)
  let v19 := lo (f65 29) + lo (f65 25); let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32
  let v21 := v18 + v20; let v27 := lo (f65 22) + v15
  let v28 := if (v27).ult (v15) then 1#32 else 0#32
  let v29 := if (v27).ult (v19) then 1#32 else 0#32; let v30 := v27 - v19; let v55 := v28 + v17
  let v60 := v29 + v21; let v84 := lo (f65 55) + lo (f65 63)
  let v85 := if (v84).ult (lo (f65 55)) then 1#32 else 0#32
  let v86 := (hi (f65 63) + hi (f65 55)) + v85; let v94 := v55 - v60; let v154 := lo (f65 40) + v30
  let v155 := if (v84).ult (v154) then 1#32 else 0#32; let v156 := v86 - v155
  let v167 := v84 - v154; let v168 := if (v154).ult (v30) then 1#32 else 0#32
  let v186 := hi (f65 40) + v94; let v187 := v168 + v186; let v188 := v156 + hi (f65 59)
  let v204 := v188 - v187; let v227 := lo (f65 59) + v167
  let v228 := if (v227).ult (v167) then 1#32 else 0#32; let v229 := v228 + v204
  have h_v15 := lo_add v15 x54 rfl rfl rfl rfl
  have h_v16 := sltu_hi v16 x54 x3 x4 rfl h_v15 rfl (bv64_add_sub_right x4 x3)
  have h_v17 := hi_add_to v17 ((s64Hi x2 + s64Hi x54)) rfl h_v16 rfl (bv_expr_eq (bvEnv [s64Hi x2,
    s64Hi x3, s64Hi x4, s64Hi x54]) (.p (.m (.m (.a 3) (.a 1)) (.a 2)) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.p (.a 0) (.a 3)) rfl)
  have h_v18 := hi_add v18 rfl rfl rfl; have h_v19 := lo_add v19 x57 rfl rfl rfl rfl
  have h_v20 := sltu_hi v20 x57 x56 x55 rfl h_v19 rfl (bv64_add_sub_left x56 x55)
  have h_v21 := hi_add_to v21 (s64Hi x57) rfl h_v18 h_v20 (bv_expr_eq (bvEnv [s64Hi x55, s64Hi x56,
    s64Hi x57]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v27 := lo_add v27 x65 rfl rfl h_v15 rfl
  have h_v28 := sltu_hi v28 x65 x54 x2 rfl h_v27 h_v15 (bv64_add_sub_right x2 x54)
  have h_v29 := sltu_hi v29 x65 x57 x66 rfl h_v27 h_v19 rfl
  have h_v30 := lo_sub v30 x66 rfl h_v27 h_v19 (show (x65 - x57) = x66 from rfl)
  have h_v55 := hi_add_to v55 (s64Hi x65) rfl h_v28 h_v17 (bv_expr_eq (bvEnv [s64Hi x2, s64Hi x54,
    s64Hi x65]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v60 := hi_add_to v60 ((s64Hi x65 - s64Hi x66)) rfl h_v29 h_v21 (bv_expr_eq (bvEnv [s64Hi
    x57, s64Hi x65, s64Hi x66]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.a 0)) (.m (.a 1) (.a 2)) rfl)
  have h_v84 := lo_add v84 x84 rfl rfl rfl rfl
  have h_v85 := sltu_hi v85 x84 x18 x17 rfl h_v84 rfl (bv64_add_sub_left x18 x17)
  have h_v86 := hi_add_to v86 (s64Hi x84) rfl rfl h_v85 (bv_expr_eq (bvEnv [s64Hi x17, s64Hi x18,
    s64Hi x84]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v94 := hi_sub_to v94 (s64Hi x66) rfl h_v55 h_v60 (bv_expr_eq (bvEnv [s64Hi x65, s64Hi x66])
    (.m (.a 0) (.m (.a 0) (.a 1))) (.a 1) rfl)
  have h_v154 := lo_add v154 x104 rfl rfl h_v30 rfl
  have h_v155 := sltu_hi v155 x84 x104 x105 rfl h_v84 h_v154 rfl
  have h_v156 := hi_sub_to v156 ((s64Hi x104 + s64Hi x105)) rfl h_v86 h_v155 (bv_expr_eq (bvEnv
    [s64Hi x104, s64Hi x105, s64Hi x84]) (.m (.a 2) (.m (.m (.a 2) (.a 0)) (.a 1))) (.p (.a 0) (.a
    1)) rfl)
  have h_v167 := lo_sub v167 x105 rfl h_v84 h_v154 (show (x84 - x104) = x105 from rfl)
  have h_v168 := sltu_hi v168 x104 x66 x60 rfl h_v154 h_v30 (bv64_add_sub_right x60 x66)
  have h_v186 := hi_add v186 rfl rfl h_v94
  have h_v187 := hi_add_to v187 (s64Hi x104) rfl h_v168 h_v186 (bv_expr_eq (bvEnv [s64Hi x104, s64Hi
    x60, s64Hi x66]) (.p (.m (.m (.a 0) (.a 2)) (.a 1)) (.p (.a 1) (.a 2))) (.a 0) rfl)
  have h_v188 := hi_add v188 rfl h_v156 rfl
  have h_v204 := hi_sub_to v204 ((s64Hi x105 + s64Hi x33)) rfl h_v188 h_v187 (bv_expr_eq (bvEnv
    [s64Hi x104, s64Hi x105, s64Hi x33]) (.m (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 0)) (.p (.a 1) (.a
    2)) rfl)
  have h_v227 := lo_add v227 x120 rfl rfl h_v167 rfl
  have h_v228 := sltu_hi v228 x120 x105 x33 rfl h_v227 h_v167 (bv64_add_sub_right x33 x105)
  have h_v229 := hi_add_to v229 (s64Hi x120) rfl h_v228 h_v204 (bv_expr_eq (bvEnv [s64Hi x105, s64Hi
    x120, s64Hi x33]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  change (v227, v229) = _
  refine Prod.ext ?_ ?_
  · have heq : x120 = (z (f17 11)) := by
      rw [hZ.z11]; exact bv_expr_eq (bvEnv [P (f65 14), P (f65 18), P (f65 22), P (f65 25), P (f65
        29), P (f65 40), P (f65 55), P (f65 59), P (f65 63)]) (.p (.a 7) (.m (.p (.a 6) (.a 8)) (.p
        (.a 5) (.m (.p (.a 2) (.p (.a 0) (.a 1))) (.p (.a 4) (.a 3)))))) (.p (.p (.a 3) (.a 4)) (.m
        (.m (.p (.p (.a 6) (.a 7)) (.a 8)) (.p (.p (.a 0) (.a 1)) (.a 2))) (.a 5))) rfl
    exact h_v227.trans (congrArg s64Lo heq)
  · have heq : x120 = (z (f17 11)) := by
      rw [hZ.z11]; exact bv_expr_eq (bvEnv [P (f65 14), P (f65 18), P (f65 22), P (f65 25), P (f65
        29), P (f65 40), P (f65 55), P (f65 59), P (f65 63)]) (.p (.a 7) (.m (.p (.a 6) (.a 8)) (.p
        (.a 5) (.m (.p (.a 2) (.p (.a 0) (.a 1))) (.p (.a 4) (.a 3)))))) (.p (.p (.a 3) (.a 4)) (.m
        (.m (.p (.p (.a 6) (.a 7)) (.a 8)) (.p (.p (.a 0) (.a 1)) (.a 2))) (.a 5))) rfl
    exact h_v229.trans (congrArg s64Hi heq)
@[expose] noncomputable def stf0_z10 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v12 := lo (f65 9) + lo (f65 13); let v13 := if (v12).ult (lo (f65 13)) then 1#32 else 0#32
  let v14 := ((hi (f65 13) + hi (f65 9)) + hi (f65 17)) + v13; let v25 := hi (f65 36) + hi (f65 37)
  let v38 := lo (f65 36) + lo (f65 37); let v39 := if (v38).ult (lo (f65 37)) then 1#32 else 0#32
  let v40 := v39 + v25; let v52 := lo (f65 17) + v12
  let v53 := if (v52).ult (v12) then 1#32 else 0#32; let v54 := v14 + v53
  let v56 := lo (f65 21) + v52; let v57 := if (v56).ult (v52) then 1#32 else 0#32
  let v58 := if (v56).ult (lo (f65 25)) then 1#32 else 0#32; let v59 := v56 - lo (f65 25)
  let v92 := v54 + hi (f65 21); let v93 := v57 - hi (f65 25)
  let v116 := if (lo (f65 62)).ult (v59) then 1#32 else 0#32; let v117 := lo (f65 62) - v59
  let v121 := v92 + v93; let v153 := hi (f65 62) - v116; let v159 := v121 - v58
  let v185 := v153 + hi (f65 50); let v200 := v185 - v159; let v201 := lo (f65 50) + v117
  let v202 := if (v201).ult (v117) then 1#32 else 0#32; let v203 := v202 + hi (f65 54)
  let v223 := v203 + v200; let v224 := lo (f65 54) + v201
  let v225 := if (v224).ult (v201) then 1#32 else 0#32; let v226 := v225 + hi (f65 58)
  let v238 := v223 + v226; let v257 := lo (f65 58) + v224
  let v258 := if (v257).ult (v224) then 1#32 else 0#32; let v259 := v258 - v40
  let v260 := v259 + v238; let v268 := if (v257).ult (v38) then 1#32 else 0#32
  let v269 := v260 - v268
  (v257, v269)

theorem stf0_z10_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z10 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 10) + z (f17 15))), s64Hi (z (f17 10))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x5 := P (f65 9); let x15 := P (f65 13); let x16 := P (f65 17); let x26 := P (f65 62)
  let x32 := P (f65 21); let x34 := P (f65 50); let x39 := P (f65 54); let x43 := P (f65 58)
  let x53 := (x5 + x15); let x55 := P (f65 25); let x59 := P (f65 37); let x64 := P (f65 36)
  let x70 := (x64 + x59); let x75 := (x16 + x53); let x76 := (x32 + x75); let x77 := (x76 - x55)
  let x93 := (x26 - x77); let x113 := (x34 + x93); let x119 := (x39 + x113)
  let x131 := (x43 + x119); let x133 := (x131 - x70)
  let v12 := lo (f65 9) + lo (f65 13); let v13 := if (v12).ult (lo (f65 13)) then 1#32 else 0#32
  let v14 := ((hi (f65 13) + hi (f65 9)) + hi (f65 17)) + v13; let v25 := hi (f65 36) + hi (f65 37)
  let v38 := lo (f65 36) + lo (f65 37); let v39 := if (v38).ult (lo (f65 37)) then 1#32 else 0#32
  let v40 := v39 + v25; let v52 := lo (f65 17) + v12
  let v53 := if (v52).ult (v12) then 1#32 else 0#32; let v54 := v14 + v53
  let v56 := lo (f65 21) + v52; let v57 := if (v56).ult (v52) then 1#32 else 0#32
  let v58 := if (v56).ult (lo (f65 25)) then 1#32 else 0#32; let v59 := v56 - lo (f65 25)
  let v92 := v54 + hi (f65 21); let v93 := v57 - hi (f65 25)
  let v116 := if (lo (f65 62)).ult (v59) then 1#32 else 0#32; let v117 := lo (f65 62) - v59
  let v121 := v92 + v93; let v153 := hi (f65 62) - v116; let v159 := v121 - v58
  let v185 := v153 + hi (f65 50); let v200 := v185 - v159; let v201 := lo (f65 50) + v117
  let v202 := if (v201).ult (v117) then 1#32 else 0#32; let v203 := v202 + hi (f65 54)
  let v223 := v203 + v200; let v224 := lo (f65 54) + v201
  let v225 := if (v224).ult (v201) then 1#32 else 0#32; let v226 := v225 + hi (f65 58)
  let v238 := v223 + v226; let v257 := lo (f65 58) + v224
  let v258 := if (v257).ult (v224) then 1#32 else 0#32; let v259 := v258 - v40
  let v260 := v259 + v238; let v268 := if (v257).ult (v38) then 1#32 else 0#32
  let v269 := v260 - v268
  have h_v12 := lo_add v12 x53 rfl rfl rfl rfl
  have h_v13 := sltu_hi v13 x53 x15 x5 rfl h_v12 rfl (bv64_add_sub_right x5 x15)
  have h_v14 := hi_add_to v14 ((s64Hi x16 + s64Hi x53)) rfl rfl h_v13 (bv_expr_eq (bvEnv [s64Hi x15,
    s64Hi x16, s64Hi x5, s64Hi x53]) (.p (.p (.p (.a 0) (.a 2)) (.a 1)) (.m (.m (.a 3) (.a 0)) (.a
    2))) (.p (.a 1) (.a 3)) rfl)
  have h_v25 := hi_add_to v25 ((s64Hi x59 + s64Hi x64)) rfl rfl rfl (bv_expr_eq (bvEnv [s64Hi x59,
    s64Hi x64]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v38 := lo_add v38 x70 rfl rfl rfl rfl
  have h_v39 := sltu_hi v39 x70 x59 x64 rfl h_v38 rfl (bv64_add_sub_right x64 x59)
  have h_v40 := hi_add_to v40 (s64Hi x70) rfl h_v39 h_v25 (bv_expr_eq (bvEnv [s64Hi x59, s64Hi x64,
    s64Hi x70]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v52 := lo_add v52 x75 rfl rfl h_v12 rfl
  have h_v53 := sltu_hi v53 x75 x53 x16 rfl h_v52 h_v12 (bv64_add_sub_right x16 x53)
  have h_v54 := hi_add_to v54 (s64Hi x75) rfl h_v14 h_v53 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x53,
    s64Hi x75]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v56 := lo_add v56 x76 rfl rfl h_v52 rfl
  have h_v57 := sltu_hi v57 x76 x75 x32 rfl h_v56 h_v52 (bv64_add_sub_right x32 x75)
  have h_v58 := sltu_hi v58 x76 x55 x77 rfl h_v56 rfl rfl
  have h_v59 := lo_sub v59 x77 rfl h_v56 rfl (show (x76 - x55) = x77 from rfl)
  have h_v92 := hi_add_to v92 ((s64Hi x32 + s64Hi x75)) rfl h_v54 rfl (bv_expr_eq (bvEnv [s64Hi x32,
    s64Hi x75]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v93 := hi_sub_to v93 ((((s64Hi x76 - s64Hi x32) - s64Hi x55) - s64Hi x75)) rfl h_v57 rfl
    (bv_expr_eq (bvEnv [s64Hi x32, s64Hi x55, s64Hi x75, s64Hi x76]) (.m (.m (.m (.a 3) (.a 2)) (.a
    0)) (.a 1)) (.m (.m (.m (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl)
  have h_v116 := sltu_hi v116 x26 x77 x93 rfl rfl h_v59 rfl
  have h_v117 := lo_sub v117 x93 rfl rfl h_v59 (show (x26 - x77) = x93 from rfl)
  have h_v121 := hi_add_to v121 ((s64Hi x76 - s64Hi x55)) rfl h_v92 h_v93 (bv_expr_eq (bvEnv [s64Hi
    x32, s64Hi x55, s64Hi x75, s64Hi x76]) (.p (.p (.a 0) (.a 2)) (.m (.m (.m (.a 3) (.a 0)) (.a 1))
    (.a 2))) (.m (.a 3) (.a 1)) rfl)
  have h_v153 := hi_sub_to v153 ((s64Hi x77 + s64Hi x93)) rfl rfl h_v116 (bv_expr_eq (bvEnv [s64Hi
    x26, s64Hi x77, s64Hi x93]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v159 := hi_sub_to v159 (s64Hi x77) rfl h_v121 h_v58 (bv_expr_eq (bvEnv [s64Hi x55, s64Hi
    x76, s64Hi x77]) (.m (.m (.a 1) (.a 0)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 2) rfl)
  have h_v185 := hi_add_to v185 (((s64Hi x34 + s64Hi x77) + s64Hi x93)) rfl h_v153 rfl (bv_expr_eq
    (bvEnv [s64Hi x34, s64Hi x77, s64Hi x93]) (.p (.p (.a 1) (.a 2)) (.a 0)) (.p (.p (.a 0) (.a 1))
    (.a 2)) rfl)
  have h_v200 := hi_sub_to v200 ((s64Hi x34 + s64Hi x93)) rfl h_v185 h_v159 (bv_expr_eq (bvEnv
    [s64Hi x34, s64Hi x77, s64Hi x93]) (.m (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 1)) (.p (.a 0) (.a 2))
    rfl)
  have h_v201 := lo_add v201 x113 rfl rfl h_v117 rfl
  have h_v202 := sltu_hi v202 x113 x93 x34 rfl h_v201 h_v117 (bv64_add_sub_right x34 x93)
  have h_v203 := hi_add_to v203 ((((s64Hi x113 + s64Hi x39) - s64Hi x34) - s64Hi x93)) rfl h_v202
    rfl (bv_expr_eq (bvEnv [s64Hi x113, s64Hi x34, s64Hi x39, s64Hi x93]) (.p (.m (.m (.a 0) (.a 3))
    (.a 1)) (.a 2)) (.m (.m (.p (.a 0) (.a 2)) (.a 1)) (.a 3)) rfl)
  have h_v223 := hi_add_to v223 ((s64Hi x113 + s64Hi x39)) rfl h_v203 h_v200 (bv_expr_eq (bvEnv
    [s64Hi x113, s64Hi x34, s64Hi x39, s64Hi x93]) (.p (.m (.m (.p (.a 0) (.a 2)) (.a 1)) (.a 3))
    (.p (.a 1) (.a 3))) (.p (.a 0) (.a 2)) rfl)
  have h_v224 := lo_add v224 x119 rfl rfl h_v201 rfl
  have h_v225 := sltu_hi v225 x119 x113 x39 rfl h_v224 h_v201 (bv64_add_sub_right x39 x113)
  have h_v226 := hi_add_to v226 ((((s64Hi x119 + s64Hi x43) - s64Hi x113) - s64Hi x39)) rfl h_v225
    rfl (bv_expr_eq (bvEnv [s64Hi x113, s64Hi x119, s64Hi x39, s64Hi x43]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v238 := hi_add_to v238 ((s64Hi x119 + s64Hi x43)) rfl h_v223 h_v226 (bv_expr_eq (bvEnv
    [s64Hi x113, s64Hi x119, s64Hi x39, s64Hi x43]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v257 := lo_add v257 x131 rfl rfl h_v224 rfl
  have h_v258 := sltu_hi v258 x131 x119 x43 rfl h_v257 h_v224 (bv64_add_sub_right x43 x119)
  have h_v259 := hi_sub v259 rfl h_v258 h_v40
  have h_v260 := hi_add_to v260 ((s64Hi x131 - s64Hi x70)) rfl h_v259 h_v238 (bv_expr_eq (bvEnv
    [s64Hi x119, s64Hi x131, s64Hi x43, s64Hi x70]) (.p (.m (.m (.m (.a 1) (.a 0)) (.a 2)) (.a 3))
    (.p (.a 0) (.a 2))) (.m (.a 1) (.a 3)) rfl)
  have h_v268 := sltu_hi v268 x131 x70 x133 rfl h_v257 h_v38 rfl
  have h_v269 := hi_sub_to v269 (s64Hi x133) rfl h_v260 h_v268 (bv_expr_eq (bvEnv [s64Hi x131, s64Hi
    x133, s64Hi x70]) (.m (.m (.a 0) (.a 2)) (.m (.m (.a 0) (.a 2)) (.a 1))) (.a 1) rfl)
  change (v257, v269) = _
  refine Prod.ext ?_ ?_
  · have heq : x131 = ((z (f17 10) + z (f17 15))) := by
      rw [hZ.z10, hZ.z15]; exact bv_expr_eq (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65 21), P
        (f65 25), P (f65 36), P (f65 37), P (f65 50), P (f65 54), P (f65 58), P (f65 62)]) (.p (.a
        9) (.p (.a 8) (.p (.a 7) (.m (.a 10) (.m (.p (.a 3) (.p (.a 2) (.p (.a 0) (.a 1)))) (.a
        4)))))) (.p (.p (.a 4) (.m (.m (.p (.p (.p (.a 7) (.a 8)) (.a 9)) (.a 10)) (.p (.p (.p (.a
        0) (.a 1)) (.a 2)) (.a 3))) (.p (.a 5) (.a 6)))) (.p (.a 5) (.a 6))) rfl
    exact h_v257.trans (congrArg s64Lo heq)
  · have heq : x133 = (z (f17 10)) := by
      rw [hZ.z10]; exact bv_expr_eq (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65 21), P (f65
        25), P (f65 36), P (f65 37), P (f65 50), P (f65 54), P (f65 58), P (f65 62)]) (.m (.p (.a 9)
        (.p (.a 8) (.p (.a 7) (.m (.a 10) (.m (.p (.a 3) (.p (.a 2) (.p (.a 0) (.a 1)))) (.a 4))))))
        (.p (.a 5) (.a 6))) (.p (.a 4) (.m (.m (.p (.p (.p (.a 7) (.a 8)) (.a 9)) (.a 10)) (.p (.p
        (.p (.a 0) (.a 1)) (.a 2)) (.a 3))) (.p (.a 5) (.a 6)))) rfl
    exact h_v269.trans (congrArg s64Hi heq)
@[expose] noncomputable def stf0_z7 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v3 := lo (f65 2) + lo (f65 6); let v4 := if (v3).ult (lo (f65 6)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v18 := hi (f65 25) + hi (f65 29)
  let v19 := lo (f65 29) + lo (f65 25); let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32
  let v21 := v18 + v20; let v22 := lo (f65 19) + lo (f65 23)
  let v23 := if (v22).ult (lo (f65 23)) then 1#32 else 0#32
  let v24 := (hi (f65 19) + hi (f65 23)) + v23; let v31 := v19 + lo (f65 33)
  let v32 := if (v22).ult (v31) then 1#32 else 0#32; let v33 := v22 - v31
  let v34 := if (v31).ult (lo (f65 33)) then 1#32 else 0#32; let v43 := lo (f65 10) + v3
  let v44 := if (v43).ult (v3) then 1#32 else 0#32; let v45 := v44 + v5
  let v61 := v21 + hi (f65 33); let v62 := v24 - v32
  let v82 := if (lo (f65 43)).ult (v43) then 1#32 else 0#32; let v83 := hi (f65 43) - v82
  let v95 := v34 + v61; let v110 := v83 - v45; let v122 := v62 - v95; let v130 := lo (f65 43) - v43
  let v144 := v110 + hi (f65 47); let v145 := lo (f65 47) + v130
  let v146 := if (v145).ult (v130) then 1#32 else 0#32; let v147 := hi (f65 51) + v146
  let v173 := v147 + v144; let v174 := lo (f65 51) + v145
  let v175 := if (v174).ult (v145) then 1#32 else 0#32; let v177 := v122 + v175
  let v189 := v173 + v177; let v212 := v33 + v174
  let v213 := if (v212).ult (v174) then 1#32 else 0#32; let v214 := v213 + v189
  (v212, v214)

theorem stf0_z7_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z7 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 7)), s64Hi (z (f17 7))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x6 := P (f65 6); let x7 := P (f65 2); let x8 := P (f65 10); let x22 := P (f65 19)
  let x23 := P (f65 23); let x24 := P (f65 43); let x27 := P (f65 47); let x29 := P (f65 51)
  let x50 := (x7 + x6); let x55 := P (f65 25); let x56 := P (f65 29); let x57 := (x56 + x55)
  let x58 := (x22 + x23); let x61 := P (f65 33); let x67 := (x57 + x61); let x68 := (x58 - x67)
  let x72 := (x8 + x50); let x83 := (x24 - x72); let x100 := (x27 + x83); let x109 := (x29 + x100)
  let x116 := (x68 + x109)
  let v3 := lo (f65 2) + lo (f65 6); let v4 := if (v3).ult (lo (f65 6)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v18 := hi (f65 25) + hi (f65 29)
  let v19 := lo (f65 29) + lo (f65 25); let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32
  let v21 := v18 + v20; let v22 := lo (f65 19) + lo (f65 23)
  let v23 := if (v22).ult (lo (f65 23)) then 1#32 else 0#32
  let v24 := (hi (f65 19) + hi (f65 23)) + v23; let v31 := v19 + lo (f65 33)
  let v32 := if (v22).ult (v31) then 1#32 else 0#32; let v33 := v22 - v31
  let v34 := if (v31).ult (lo (f65 33)) then 1#32 else 0#32; let v43 := lo (f65 10) + v3
  let v44 := if (v43).ult (v3) then 1#32 else 0#32; let v45 := v44 + v5
  let v61 := v21 + hi (f65 33); let v62 := v24 - v32
  let v82 := if (lo (f65 43)).ult (v43) then 1#32 else 0#32; let v83 := hi (f65 43) - v82
  let v95 := v34 + v61; let v110 := v83 - v45; let v122 := v62 - v95; let v130 := lo (f65 43) - v43
  let v144 := v110 + hi (f65 47); let v145 := lo (f65 47) + v130
  let v146 := if (v145).ult (v130) then 1#32 else 0#32; let v147 := hi (f65 51) + v146
  let v173 := v147 + v144; let v174 := lo (f65 51) + v145
  let v175 := if (v174).ult (v145) then 1#32 else 0#32; let v177 := v122 + v175
  let v189 := v173 + v177; let v212 := v33 + v174
  let v213 := if (v212).ult (v174) then 1#32 else 0#32; let v214 := v213 + v189
  have h_v3 := lo_add v3 x50 rfl rfl rfl rfl
  have h_v4 := sltu_hi v4 x50 x6 x7 rfl h_v3 rfl (bv64_add_sub_right x7 x6)
  have h_v5 := hi_add_to v5 ((s64Hi x50 + s64Hi x8)) rfl rfl h_v4 (bv_expr_eq (bvEnv [s64Hi x50,
    s64Hi x6, s64Hi x7, s64Hi x8]) (.p (.p (.p (.a 1) (.a 2)) (.a 3)) (.m (.m (.a 0) (.a 1)) (.a
    2))) (.p (.a 0) (.a 3)) rfl)
  have h_v18 := hi_add v18 rfl rfl rfl; have h_v19 := lo_add v19 x57 rfl rfl rfl rfl
  have h_v20 := sltu_hi v20 x57 x56 x55 rfl h_v19 rfl (bv64_add_sub_left x56 x55)
  have h_v21 := hi_add_to v21 (s64Hi x57) rfl h_v18 h_v20 (bv_expr_eq (bvEnv [s64Hi x55, s64Hi x56,
    s64Hi x57]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v22 := lo_add v22 x58 rfl rfl rfl rfl
  have h_v23 := sltu_hi v23 x58 x23 x22 rfl h_v22 rfl (bv64_add_sub_right x22 x23)
  have h_v24 := hi_add_to v24 (s64Hi x58) rfl rfl h_v23 (bv_expr_eq (bvEnv [s64Hi x22, s64Hi x23,
    s64Hi x58]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v31 := lo_add v31 x67 rfl h_v19 rfl rfl
  have h_v32 := sltu_hi v32 x58 x67 x68 rfl h_v22 h_v31 rfl
  have h_v33 := lo_sub v33 x68 rfl h_v22 h_v31 (show (x58 - x67) = x68 from rfl)
  have h_v34 := sltu_hi v34 x67 x61 x57 rfl h_v31 rfl (bv64_add_sub_right x57 x61)
  have h_v43 := lo_add v43 x72 rfl rfl h_v3 rfl
  have h_v44 := sltu_hi v44 x72 x50 x8 rfl h_v43 h_v3 (bv64_add_sub_right x8 x50)
  have h_v45 := hi_add_to v45 (s64Hi x72) rfl h_v44 h_v5 (bv_expr_eq (bvEnv [s64Hi x50, s64Hi x72,
    s64Hi x8]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v61 := hi_add v61 rfl h_v21 rfl
  have h_v62 := hi_sub_to v62 ((s64Hi x67 + s64Hi x68)) rfl h_v24 h_v32 (bv_expr_eq (bvEnv [s64Hi
    x58, s64Hi x67, s64Hi x68]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v82 := sltu_hi v82 x24 x72 x83 rfl rfl h_v43 rfl
  have h_v83 := hi_sub_to v83 ((s64Hi x72 + s64Hi x83)) rfl rfl h_v82 (bv_expr_eq (bvEnv [s64Hi x24,
    s64Hi x72, s64Hi x83]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v95 := hi_add_to v95 (s64Hi x67) rfl h_v34 h_v61 (bv_expr_eq (bvEnv [s64Hi x57, s64Hi x61,
    s64Hi x67]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v110 := hi_sub_to v110 (s64Hi x83) rfl h_v83 h_v45 (bv_expr_eq (bvEnv [s64Hi x72, s64Hi
    x83]) (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v122 := hi_sub_to v122 (s64Hi x68) rfl h_v62 h_v95 (bv_expr_eq (bvEnv [s64Hi x67, s64Hi
    x68]) (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v130 := lo_sub v130 x83 rfl rfl h_v43 (show (x24 - x72) = x83 from rfl)
  have h_v144 := hi_add_to v144 ((s64Hi x27 + s64Hi x83)) rfl h_v110 rfl (bv_expr_eq (bvEnv [s64Hi
    x27, s64Hi x83]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v145 := lo_add v145 x100 rfl rfl h_v130 rfl
  have h_v146 := sltu_hi v146 x100 x83 x27 rfl h_v145 h_v130 (bv64_add_sub_right x27 x83)
  have h_v147 := hi_add_to v147 ((((s64Hi x100 + s64Hi x29) - s64Hi x27) - s64Hi x83)) rfl rfl
    h_v146 (bv_expr_eq (bvEnv [s64Hi x100, s64Hi x27, s64Hi x29, s64Hi x83]) (.p (.a 2) (.m (.m (.a
    0) (.a 3)) (.a 1))) (.m (.m (.p (.a 0) (.a 2)) (.a 1)) (.a 3)) rfl)
  have h_v173 := hi_add_to v173 ((s64Hi x100 + s64Hi x29)) rfl h_v147 h_v144 (bv_expr_eq (bvEnv
    [s64Hi x100, s64Hi x27, s64Hi x29, s64Hi x83]) (.p (.m (.m (.p (.a 0) (.a 2)) (.a 1)) (.a 3))
    (.p (.a 1) (.a 3))) (.p (.a 0) (.a 2)) rfl)
  have h_v174 := lo_add v174 x109 rfl rfl h_v145 rfl
  have h_v175 := sltu_hi v175 x109 x100 x29 rfl h_v174 h_v145 (bv64_add_sub_right x29 x100)
  have h_v177 := hi_add_to v177 ((((s64Hi x109 + s64Hi x68) - s64Hi x100) - s64Hi x29)) rfl h_v122
    h_v175 (bv_expr_eq (bvEnv [s64Hi x100, s64Hi x109, s64Hi x29, s64Hi x68]) (.p (.a 3) (.m (.m (.a
    1) (.a 0)) (.a 2))) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v189 := hi_add_to v189 ((s64Hi x109 + s64Hi x68)) rfl h_v173 h_v177 (bv_expr_eq (bvEnv
    [s64Hi x100, s64Hi x109, s64Hi x29, s64Hi x68]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v212 := lo_add v212 x116 rfl h_v33 h_v174 rfl
  have h_v213 := sltu_hi v213 x116 x109 x68 rfl h_v212 h_v174 (bv64_add_sub_right x68 x109)
  have h_v214 := hi_add_to v214 (s64Hi x116) rfl h_v213 h_v189 (bv_expr_eq (bvEnv [s64Hi x109, s64Hi
    x116, s64Hi x68]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  change (v212, v214) = _
  refine Prod.ext ?_ ?_
  · have heq : x116 = (z (f17 7)) := by
      rw [hZ.z7]; exact bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), P (f65 19), P (f65 23),
        P (f65 25), P (f65 29), P (f65 33), P (f65 43), P (f65 47), P (f65 51)]) (.p (.m (.p (.a 3)
        (.a 4)) (.p (.p (.a 6) (.a 5)) (.a 7))) (.p (.a 10) (.p (.a 9) (.m (.a 8) (.p (.a 2) (.p (.a
        0) (.a 1))))))) (.p (.p (.a 3) (.a 4)) (.m (.m (.p (.p (.a 8) (.a 9)) (.a 10)) (.p (.p (.a
        0) (.a 1)) (.a 2))) (.p (.p (.a 5) (.a 6)) (.a 7)))) rfl
    exact h_v212.trans (congrArg s64Lo heq)
  · have heq : x116 = (z (f17 7)) := by
      rw [hZ.z7]; exact bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), P (f65 19), P (f65 23),
        P (f65 25), P (f65 29), P (f65 33), P (f65 43), P (f65 47), P (f65 51)]) (.p (.m (.p (.a 3)
        (.a 4)) (.p (.p (.a 6) (.a 5)) (.a 7))) (.p (.a 10) (.p (.a 9) (.m (.a 8) (.p (.a 2) (.p (.a
        0) (.a 1))))))) (.p (.p (.a 3) (.a 4)) (.m (.m (.p (.p (.a 8) (.a 9)) (.a 10)) (.p (.p (.a
        0) (.a 1)) (.a 2))) (.p (.p (.a 5) (.a 6)) (.a 7)))) rfl
    exact h_v214.trans (congrArg s64Hi heq)
@[expose] noncomputable def stf0_z6 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v15 := lo (f65 14) + lo (f65 18)
  let v16 := if (v15).ult (lo (f65 18)) then 1#32 else 0#32
  let v17 := v16 + (hi (f65 22) + (hi (f65 18) + hi (f65 14))); let v18 := hi (f65 25) + hi (f65 29)
  let v19 := lo (f65 29) + lo (f65 25); let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32
  let v21 := v18 + v20; let v27 := lo (f65 22) + v15
  let v28 := if (v27).ult (v15) then 1#32 else 0#32
  let v29 := if (v27).ult (v19) then 1#32 else 0#32; let v30 := v27 - v19
  let v41 := if (lo (f65 42)).ult (v0) then 1#32 else 0#32; let v42 := hi (f65 42) - v41
  let v55 := v28 + v17; let v60 := v29 + v21; let v81 := v42 - v2; let v94 := v55 - v60
  let v102 := lo (f65 42) - v0; let v107 := v81 + hi (f65 46); let v141 := lo (f65 46) + v102
  let v142 := if (v141).ult (v102) then 1#32 else 0#32; let v143 := v107 + v142
  let v169 := v141 + v30; let v170 := if (v169).ult (v141) then 1#32 else 0#32
  let v171 := v170 + v94; let v172 := v171 + v143
  (v169, v172)

theorem stf0_z6_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z) :
    stf0_z6 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 6)), s64Hi (z (f17 6))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x0 := P (f65 5); let x1 := P (f65 1); let x2 := P (f65 22); let x3 := P (f65 18)
  let x4 := P (f65 14); let x21 := P (f65 42); let x25 := P (f65 46); let x49 := (x0 + x1)
  let x54 := (x4 + x3); let x55 := P (f65 25); let x56 := P (f65 29); let x57 := (x56 + x55)
  let x65 := (x2 + x54); let x66 := (x65 - x57); let x71 := (x21 - x49); let x99 := (x25 + x71)
  let x108 := (x99 + x66)
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v15 := lo (f65 14) + lo (f65 18)
  let v16 := if (v15).ult (lo (f65 18)) then 1#32 else 0#32
  let v17 := v16 + (hi (f65 22) + (hi (f65 18) + hi (f65 14))); let v18 := hi (f65 25) + hi (f65 29)
  let v19 := lo (f65 29) + lo (f65 25); let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32
  let v21 := v18 + v20; let v27 := lo (f65 22) + v15
  let v28 := if (v27).ult (v15) then 1#32 else 0#32
  let v29 := if (v27).ult (v19) then 1#32 else 0#32; let v30 := v27 - v19
  let v41 := if (lo (f65 42)).ult (v0) then 1#32 else 0#32; let v42 := hi (f65 42) - v41
  let v55 := v28 + v17; let v60 := v29 + v21; let v81 := v42 - v2; let v94 := v55 - v60
  let v102 := lo (f65 42) - v0; let v107 := v81 + hi (f65 46); let v141 := lo (f65 46) + v102
  let v142 := if (v141).ult (v102) then 1#32 else 0#32; let v143 := v107 + v142
  let v169 := v141 + v30; let v170 := if (v169).ult (v141) then 1#32 else 0#32
  let v171 := v170 + v94; let v172 := v171 + v143
  have h_v0 := lo_add v0 x49 rfl rfl rfl rfl
  have h_v1 := sltu_hi v1 x49 x0 x1 rfl h_v0 rfl (bv64_add_sub_left x0 x1)
  have h_v2 := hi_add_to v2 (s64Hi x49) rfl rfl h_v1 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x1, s64Hi
    x49]) (.p (.p (.a 1) (.a 0)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v15 := lo_add v15 x54 rfl rfl rfl rfl
  have h_v16 := sltu_hi v16 x54 x3 x4 rfl h_v15 rfl (bv64_add_sub_right x4 x3)
  have h_v17 := hi_add_to v17 ((s64Hi x2 + s64Hi x54)) rfl h_v16 rfl (bv_expr_eq (bvEnv [s64Hi x2,
    s64Hi x3, s64Hi x4, s64Hi x54]) (.p (.m (.m (.a 3) (.a 1)) (.a 2)) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.p (.a 0) (.a 3)) rfl)
  have h_v18 := hi_add v18 rfl rfl rfl; have h_v19 := lo_add v19 x57 rfl rfl rfl rfl
  have h_v20 := sltu_hi v20 x57 x56 x55 rfl h_v19 rfl (bv64_add_sub_left x56 x55)
  have h_v21 := hi_add_to v21 (s64Hi x57) rfl h_v18 h_v20 (bv_expr_eq (bvEnv [s64Hi x55, s64Hi x56,
    s64Hi x57]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v27 := lo_add v27 x65 rfl rfl h_v15 rfl
  have h_v28 := sltu_hi v28 x65 x54 x2 rfl h_v27 h_v15 (bv64_add_sub_right x2 x54)
  have h_v29 := sltu_hi v29 x65 x57 x66 rfl h_v27 h_v19 rfl
  have h_v30 := lo_sub v30 x66 rfl h_v27 h_v19 (show (x65 - x57) = x66 from rfl)
  have h_v41 := sltu_hi v41 x21 x49 x71 rfl rfl h_v0 rfl
  have h_v42 := hi_sub_to v42 ((s64Hi x49 + s64Hi x71)) rfl rfl h_v41 (bv_expr_eq (bvEnv [s64Hi x21,
    s64Hi x49, s64Hi x71]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v55 := hi_add_to v55 (s64Hi x65) rfl h_v28 h_v17 (bv_expr_eq (bvEnv [s64Hi x2, s64Hi x54,
    s64Hi x65]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v60 := hi_add_to v60 ((s64Hi x65 - s64Hi x66)) rfl h_v29 h_v21 (bv_expr_eq (bvEnv [s64Hi
    x57, s64Hi x65, s64Hi x66]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.a 0)) (.m (.a 1) (.a 2)) rfl)
  have h_v81 := hi_sub_to v81 (s64Hi x71) rfl h_v42 h_v2 (bv_expr_eq (bvEnv [s64Hi x49, s64Hi x71])
    (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v94 := hi_sub_to v94 (s64Hi x66) rfl h_v55 h_v60 (bv_expr_eq (bvEnv [s64Hi x65, s64Hi x66])
    (.m (.a 0) (.m (.a 0) (.a 1))) (.a 1) rfl)
  have h_v102 := lo_sub v102 x71 rfl rfl h_v0 (show (x21 - x49) = x71 from rfl)
  have h_v107 := hi_add_to v107 ((s64Hi x25 + s64Hi x71)) rfl h_v81 rfl (bv_expr_eq (bvEnv [s64Hi
    x25, s64Hi x71]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v141 := lo_add v141 x99 rfl rfl h_v102 rfl
  have h_v142 := sltu_hi v142 x99 x71 x25 rfl h_v141 h_v102 (bv64_add_sub_right x25 x71)
  have h_v143 := hi_add_to v143 (s64Hi x99) rfl h_v107 h_v142 (bv_expr_eq (bvEnv [s64Hi x25, s64Hi
    x71, s64Hi x99]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v169 := lo_add v169 x108 rfl h_v141 h_v30 rfl
  have h_v170 := sltu_hi v170 x108 x99 x66 rfl h_v169 h_v141 (bv64_add_sub_left x99 x66)
  have h_v171 := hi_add_to v171 ((s64Hi x108 - s64Hi x99)) rfl h_v170 h_v94 (bv_expr_eq (bvEnv
    [s64Hi x108, s64Hi x66, s64Hi x99]) (.p (.m (.m (.a 0) (.a 2)) (.a 1)) (.a 1)) (.m (.a 0) (.a
    2)) rfl)
  have h_v172 := hi_add_to v172 (s64Hi x108) rfl h_v171 h_v143 (bv_expr_eq (bvEnv [s64Hi x108, s64Hi
    x99]) (.p (.m (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  change (v169, v172) = _
  refine Prod.ext ?_ ?_
  · have heq : x108 = (z (f17 6)) := by
      rw [hZ.z6]; exact bv_expr_eq (bvEnv [P (f65 1), P (f65 5), P (f65 14), P (f65 18), P (f65 22),
        P (f65 25), P (f65 29), P (f65 42), P (f65 46)]) (.p (.p (.a 8) (.m (.a 7) (.p (.a 1) (.a
        0)))) (.m (.p (.a 4) (.p (.a 2) (.a 3))) (.p (.a 6) (.a 5)))) (.p (.p (.p (.a 2) (.a 3)) (.a
        4)) (.m (.m (.p (.a 7) (.a 8)) (.p (.a 0) (.a 1))) (.p (.a 5) (.a 6)))) rfl
    exact h_v169.trans (congrArg s64Lo heq)
  · have heq : x108 = (z (f17 6)) := by
      rw [hZ.z6]; exact bv_expr_eq (bvEnv [P (f65 1), P (f65 5), P (f65 14), P (f65 18), P (f65 22),
        P (f65 25), P (f65 29), P (f65 42), P (f65 46)]) (.p (.p (.a 8) (.m (.a 7) (.p (.a 1) (.a
        0)))) (.m (.p (.a 4) (.p (.a 2) (.a 3))) (.p (.a 6) (.a 5)))) (.p (.p (.p (.a 2) (.a 3)) (.a
        4)) (.m (.m (.p (.a 7) (.a 8)) (.p (.a 0) (.a 1))) (.p (.a 5) (.a 6)))) rfl
    exact h_v172.trans (congrArg s64Hi heq)

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.canonical_bytes_iff_lt_edL'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms canonical_bytes_iff_lt_edL

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sigTryFrom_phase1_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sigTryFrom_phase1_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
