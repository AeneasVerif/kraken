/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CodeProof

/-!
# Phase-2B Tier 2A: Formal Verification of `FieldElement2625::square_internal` (`0x6001_05d2`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SqProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom universal RV32IMAC machine-code proof
directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. **Pure Spec & Radix-`25.5` Polynomial Algebra (`dalekSqInternalSpec`,
   `dalekSqInternalSpec_mod_p25519`, `dalekSqInternalSpec_tight_mod_p25519`):**
   - For all 10-limb inputs with `(a i).toNat < 2 ^ 27`, proves exact `mod p25519` squaring
     congruence (`fe2625Val64 (dalekSqInternalSpec a) % p25519 = (fe2625Val a * fe2625Val a) %
     p25519`) via `Boot0CryptoSymV2.fe2625_shift_mul` (zero 255-bit `omega`!).
   - Under `Fe2625TightBound` (`even < 2 ^ 26`, `odd < 3 * 2 ^ 24`), proves every 64-bit output
     limb satisfies `(L i).toNat < 2 ^ 60` (exact precondition of
     `bao1xBoot0_fe2625_reduce_mod_p25519`).
2. **Universal 579-Step Machine-Code Correctness (`bao1xBoot0_fe2625_square_internal_correct`,
   `bao1xBoot0_fe2625_square_internal_tight`):**
   - Executes all `579` strictly branchless RV32IMAC leaf instructions (`0x6001_05d2..0x6001_0c22`,
     `60 mul`, `55 mulhu`, `272`-byte depth-4 `WordTree4` stack) via `Boot0CryptoSymV2`.
   - Proves exact output limbs `outW (2*i) = u64Lo (dalekSqInternalSpec a i)` and
     `outW (2*i+1) = u64Hi (dalekSqInternalSpec a i)`, exact `mod p25519` squaring, zero MMIO,
     and full RV32I callee-saved register (`s0..s11`) & `sp` restoration.
3. **End-to-End Reduced Squaring (`bao1xBoot0_fe2625_square_mod_p25519`):**
   - Composes `square_internal` (`579` steps) + `fe2625_reduce` (`178` steps) into canonical
     `< 2 ^ 26` reduced limbs equal to `(a * a) mod p25519`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Pure `dalekSqInternalSpec`, Tight Bounds, & Mod-`p25519` Algebra -/

/-- Tight radix-`25.5` limb bound (`even < 2 ^ 26`, `odd < 3 * 2 ^ 24`), guaranteeing every 64-bit
output limb of `square_internal` fits strictly `< 2 ^ 60` (precondition of `fe2625_reduce`). -/
@[expose] def Fe2625TightBound (a : Fin 10 → BitVec 32) : Prop :=
  ∀ i : Fin 10, (a i).toNat < if i.val % 2 = 0 then 2 ^ 26 else 3 * 2 ^ 24

/-- Pure 64-bit specification of `curve25519-dalek` `FieldElement2625::square_internal`
(`0x6001_05d2`) on 10 radix-`25.5` limbs `a 0 .. a 9`. -/
@[expose] def dalekSqInternalSpec (a : Fin 10 → BitVec 32) : Fin 10 → BitVec 64 :=
  let a0 := a ⟨0, by decide⟩; let a1 := a ⟨1, by decide⟩; let a2 := a ⟨2, by decide⟩
  let a3 := a ⟨3, by decide⟩; let a4 := a ⟨4, by decide⟩; let a5 := a ⟨5, by decide⟩
  let a6 := a ⟨6, by decide⟩; let a7 := a ⟨7, by decide⟩; let a8 := a ⟨8, by decide⟩
  let a9 := a ⟨9, by decide⟩
  let a0_2 := a0 <<< 1; let a1_2 := a1 <<< 1; let a2_2 := a2 <<< 1; let a3_2 := a3 <<< 1
  let a4_2 := a4 <<< 1; let a5_2 := a5 <<< 1; let a6_2 := a6 <<< 1; let a7_2 := a7 <<< 1
  let a5_19 := a5 * 19#32; let a6_19 := a6 * 19#32; let a7_19 := a7 * 19#32
  let a8_19 := a8 * 19#32; let a9_19 := a9 * 19#32
  let m (x y : BitVec 32) : BitVec 64 := x.zeroExtend 64 * y.zeroExtend 64
  let l0 := (((m a5_19 a5 + m a7_19 a3_2) + m a9_19 a1_2) <<< 1) +
            (m a8_19 a2_2 + (m a6_19 a4_2 + m a0 a0))
  let l1 := ((m a7_19 a4 + m a9_19 a2) <<< 1) +
            (m a8_19 a3_2 + (m a6_19 a5_2 + m a0_2 a1))
  let l2 := (m a8_19 a4_2 + (m a6_19 a6 + (m a2 a0_2 + m a1_2 a1))) +
            ((m a7_19 a5_2 + m a9_19 a3_2) <<< 1)
  let l3 := ((m a7_19 a6 + m a9_19 a4) <<< 1) +
            (m a8_19 a5_2 + (m a1_2 a2 + m a3 a0_2))
  let l4 := (m a8_19 a6_2 + ((m a3_2 a1_2 + m a2 a2) + m a4 a0_2)) +
            ((m a7_19 a7 + m a9_19 a5_2) <<< 1)
  let l5 := (m a6 a9_19 <<< 1) +
            (m a8_19 a7_2 + (m a5 a0_2 + (m a2_2 a3 + m a4 a1_2)))
  let l6 := (m a7_2 a9_19 <<< 1) +
            (m a8_19 a8 + (m a6 a0_2 + (m a5_2 a1_2 + (m a4 a2_2 + m a3_2 a3))))
  let l7 := (m a8 a9_19 <<< 1) +
            (m a7 a0_2 + ((m a3_2 a4 + m a5 a2_2) + m a6 a1_2))
  let l8 := (m a9 a9_19 <<< 1) +
            (m a8 a0_2 + (m a7_2 a1_2 + (m a5_2 a3_2 + (m a4 a4 + m a6 a2_2))))
  let l9 := m a9 a0_2 + (m a8 a1_2 + ((m a6 a3_2 + m a4_2 a5) + m a7 a2_2))
  fun i => match i.val with
  | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4
  | 5 => l5 | 6 => l6 | 7 => l7 | 8 => l8 | _ => l9

private theorem bv32_shl1_toNat {x : BitVec 32} (h : x.toNat < 2 ^ 31) :
    (x <<< 1).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]

private theorem bv32_mul19_toNat {x : BitVec 32} (h : x.toNat < 2 ^ 27) :
    (x * 19#32).toNat = 19 * x.toNat := by
  have h19 : (19#32 : BitVec 32).toNat = 19 := rfl
  rw [BitVec.toNat_mul, h19, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_mul_zext_toNat (x y : BitVec 32) :
    (x.zeroExtend 64 * y.zeroExtend 64).toNat = x.toNat * y.toNat := by
  have hx : (x.zeroExtend 64).toNat = x.toNat := by
    change (x.setWidth 64).toNat = x.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
  have hy : (y.zeroExtend 64).toNat = y.toNat := by
    change (y.setWidth 64).toNat = y.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans y.isLt (by decide))
  have hLt : x.toNat * y.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt) (by decide)
  rw [BitVec.toNat_mul, hx, hy, Nat.mod_eq_of_lt hLt]

private theorem bv64_add_of {x y : BitVec 64} {nx ny mx my : Nat}
    (hx : x.toNat = nx ∧ nx < mx) (hy : y.toNat = ny ∧ ny < my) (hM : mx + my ≤ 2 ^ 64) :
    (x + y).toNat = nx + ny ∧ nx + ny < mx + my :=
  ⟨by rw [BitVec.toNat_add, hx.1, hy.1,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add hx.2 hy.2) hM)],
   Nat.add_lt_add hx.2 hy.2⟩

private theorem bv64_shl1_of {x : BitVec 64} {nx mx : Nat}
    (hx : x.toNat = nx ∧ nx < mx) (hM : 2 * mx ≤ 2 ^ 64) :
    (x <<< 1).toNat = 2 * nx ∧ 2 * nx < 2 * mx :=
  ⟨by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, hx.1, Nat.mul_comm,
          Nat.mod_eq_of_lt
            (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx.2 (by decide)) hM)],
   Nat.mul_lt_mul_of_pos_left hx.2 (by decide)⟩

private theorem mul_prod_27 {x y : Nat} (hx : x < 2 ^ 27) (hy : y < 2 ^ 27) :
    x * y < 2 ^ 54 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)

private theorem cmul_lt {c a m : Nat} (hc : 0 < c) (ha : a < m) : c * a < c * m :=
  Nat.mul_lt_mul_of_pos_left ha hc

private theorem mul_00_toNat {x y : BitVec 32} (hx : x.toNat < 2 ^ 27) (hy : y.toNat < 2 ^ 27) :
    (x.zeroExtend 64 * y.zeroExtend 64).toNat = x.toNat * y.toNat ∧
    x.toNat * y.toNat < 2 ^ 54 :=
  ⟨bv64_mul_zext_toNat x y, mul_prod_27 hx hy⟩

private theorem mul_0s_toNat {x y : BitVec 32} (hx : x.toNat < 2 ^ 27) (hy : y.toNat < 2 ^ 27) :
    (x.zeroExtend 64 * (y <<< 1).zeroExtend 64).toNat = 2 * (x.toNat * y.toNat) ∧
    2 * (x.toNat * y.toNat) < 2 * 2 ^ 54 :=
  ⟨by rw [bv64_mul_zext_toNat, bv32_shl1_toNat (by omega)]; ac_rfl,
   cmul_lt (by decide) (mul_prod_27 hx hy)⟩

private theorem mul_s0_toNat {x y : BitVec 32} (hx : x.toNat < 2 ^ 27) (hy : y.toNat < 2 ^ 27) :
    ((x <<< 1).zeroExtend 64 * y.zeroExtend 64).toNat = 2 * (x.toNat * y.toNat) ∧
    2 * (x.toNat * y.toNat) < 2 * 2 ^ 54 :=
  ⟨by rw [bv64_mul_zext_toNat, bv32_shl1_toNat (by omega), Nat.mul_assoc],
   cmul_lt (by decide) (mul_prod_27 hx hy)⟩

private theorem mul_ss_toNat {x y : BitVec 32} (hx : x.toNat < 2 ^ 27) (hy : y.toNat < 2 ^ 27) :
    ((x <<< 1).zeroExtend 64 * (y <<< 1).zeroExtend 64).toNat = 4 * (x.toNat * y.toNat) ∧
    4 * (x.toNat * y.toNat) < 4 * 2 ^ 54 :=
  ⟨by rw [bv64_mul_zext_toNat, bv32_shl1_toNat (by omega), bv32_shl1_toNat (by omega)]
      calc 2 * x.toNat * (2 * y.toNat) = (2 * 2) * (x.toNat * y.toNat) := by ac_rfl
        _ = 4 * (x.toNat * y.toNat) := rfl,
   cmul_lt (by decide) (mul_prod_27 hx hy)⟩

private theorem mul_m0_toNat {x y : BitVec 32} (hx : x.toNat < 2 ^ 27) (hy : y.toNat < 2 ^ 27) :
    ((x * 19#32).zeroExtend 64 * y.zeroExtend 64).toNat = 19 * (x.toNat * y.toNat) ∧
    19 * (x.toNat * y.toNat) < 19 * 2 ^ 54 :=
  ⟨by rw [bv64_mul_zext_toNat, bv32_mul19_toNat hx, Nat.mul_assoc],
   cmul_lt (by decide) (mul_prod_27 hx hy)⟩

private theorem mul_0m_toNat {x y : BitVec 32} (hx : x.toNat < 2 ^ 27) (hy : y.toNat < 2 ^ 27) :
    (x.zeroExtend 64 * (y * 19#32).zeroExtend 64).toNat = 19 * (x.toNat * y.toNat) ∧
    19 * (x.toNat * y.toNat) < 19 * 2 ^ 54 :=
  ⟨by rw [bv64_mul_zext_toNat, bv32_mul19_toNat hy]; ac_rfl,
   cmul_lt (by decide) (mul_prod_27 hx hy)⟩

private theorem mul_ms_toNat {x y : BitVec 32} (hx : x.toNat < 2 ^ 27) (hy : y.toNat < 2 ^ 27) :
    ((x * 19#32).zeroExtend 64 * (y <<< 1).zeroExtend 64).toNat = 38 * (x.toNat * y.toNat) ∧
    38 * (x.toNat * y.toNat) < 38 * 2 ^ 54 :=
  ⟨by rw [bv64_mul_zext_toNat, bv32_mul19_toNat hx, bv32_shl1_toNat (by omega)]
      calc 19 * x.toNat * (2 * y.toNat) = (19 * 2) * (x.toNat * y.toNat) := by ac_rfl
        _ = 38 * (x.toNat * y.toNat) := rfl,
   cmul_lt (by decide) (mul_prod_27 hx hy)⟩

private theorem mul_sm_toNat {x y : BitVec 32} (hx : x.toNat < 2 ^ 27) (hy : y.toNat < 2 ^ 27) :
    ((x <<< 1).zeroExtend 64 * (y * 19#32).zeroExtend 64).toNat = 38 * (x.toNat * y.toNat) ∧
    38 * (x.toNat * y.toNat) < 38 * 2 ^ 54 :=
  ⟨by rw [bv64_mul_zext_toNat, bv32_shl1_toNat (by omega), bv32_mul19_toNat hy]
      calc 2 * x.toNat * (19 * y.toNat) = (2 * 19) * (x.toNat * y.toNat) := by ac_rfl
        _ = 38 * (x.toNat * y.toNat) := rfl,
   cmul_lt (by decide) (mul_prod_27 hx hy)⟩

private theorem mul_ee {x y : Nat} (hx : x < 2 ^ 26) (hy : y < 2 ^ 26) : x * y < 2 ^ 52 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)

private theorem mul_eo {x y : Nat} (hx : x < 2 ^ 26) (hy : y < 3 * 2 ^ 24) :
    x * y < 3 * 2 ^ 50 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)

private theorem mul_oe {x y : Nat} (hx : x < 3 * 2 ^ 24) (hy : y < 2 ^ 26) :
    x * y < 3 * 2 ^ 50 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)

private theorem mul_oo {x y : Nat} (hx : x < 3 * 2 ^ 24) (hy : y < 3 * 2 ^ 24) :
    x * y < 9 * 2 ^ 48 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)

private theorem dalekSqInternalSpec_toNat_all (a : Fin 10 → BitVec 32)
    (hBnd : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) :
    let n0 := (a ⟨0, by decide⟩).toNat; let n1 := (a ⟨1, by decide⟩).toNat
    let n2 := (a ⟨2, by decide⟩).toNat; let n3 := (a ⟨3, by decide⟩).toNat
    let n4 := (a ⟨4, by decide⟩).toNat; let n5 := (a ⟨5, by decide⟩).toNat
    let n6 := (a ⟨6, by decide⟩).toNat; let n7 := (a ⟨7, by decide⟩).toNat
    let n8 := (a ⟨8, by decide⟩).toNat; let n9 := (a ⟨9, by decide⟩).toNat
    ((dalekSqInternalSpec a ⟨0, by decide⟩).toNat =
      2 * (19 * (n5 * n5) + 38 * (n7 * n3) + 38 * (n9 * n1)) +
      (38 * (n8 * n2) + (38 * (n6 * n4) + n0 * n0)) ∧
      (dalekSqInternalSpec a ⟨0, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨1, by decide⟩).toNat =
      2 * (19 * (n7 * n4) + 19 * (n9 * n2)) +
      (38 * (n8 * n3) + (38 * (n6 * n5) + 2 * (n0 * n1))) ∧
      (dalekSqInternalSpec a ⟨1, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨2, by decide⟩).toNat =
      (38 * (n8 * n4) + (19 * (n6 * n6) + (2 * (n2 * n0) + 2 * (n1 * n1)))) +
      2 * (38 * (n7 * n5) + 38 * (n9 * n3)) ∧
      (dalekSqInternalSpec a ⟨2, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨3, by decide⟩).toNat =
      2 * (19 * (n7 * n6) + 19 * (n9 * n4)) +
      (38 * (n8 * n5) + (2 * (n1 * n2) + 2 * (n3 * n0))) ∧
      (dalekSqInternalSpec a ⟨3, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨4, by decide⟩).toNat =
      (38 * (n8 * n6) + ((4 * (n3 * n1) + n2 * n2) + 2 * (n4 * n0))) +
      2 * (19 * (n7 * n7) + 38 * (n9 * n5)) ∧
      (dalekSqInternalSpec a ⟨4, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨5, by decide⟩).toNat =
      2 * (19 * (n6 * n9)) +
      (38 * (n8 * n7) + (2 * (n5 * n0) + (2 * (n2 * n3) + 2 * (n4 * n1)))) ∧
      (dalekSqInternalSpec a ⟨5, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨6, by decide⟩).toNat =
      2 * (38 * (n7 * n9)) +
      (19 * (n8 * n8) + (2 * (n6 * n0) + (4 * (n5 * n1) + (2 * (n4 * n2) + 2 * (n3 * n3))))) ∧
      (dalekSqInternalSpec a ⟨6, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨7, by decide⟩).toNat =
      2 * (19 * (n8 * n9)) +
      (2 * (n7 * n0) + ((2 * (n3 * n4) + 2 * (n5 * n2)) + 2 * (n6 * n1))) ∧
      (dalekSqInternalSpec a ⟨7, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨8, by decide⟩).toNat =
      2 * (19 * (n9 * n9)) +
      (2 * (n8 * n0) + (4 * (n7 * n1) + (4 * (n5 * n3) + (n4 * n4 + 2 * (n6 * n2))))) ∧
      (dalekSqInternalSpec a ⟨8, by decide⟩).toNat < 2 ^ 63) ∧
    ((dalekSqInternalSpec a ⟨9, by decide⟩).toNat =
      2 * (n9 * n0) + (2 * (n8 * n1) + ((2 * (n6 * n3) + 2 * (n4 * n5)) + 2 * (n7 * n2))) ∧
      (dalekSqInternalSpec a ⟨9, by decide⟩).toNat < 2 ^ 63) := by
  have b0 := hBnd ⟨0, by decide⟩; have b1 := hBnd ⟨1, by decide⟩
  have b2 := hBnd ⟨2, by decide⟩; have b3 := hBnd ⟨3, by decide⟩
  have b4 := hBnd ⟨4, by decide⟩; have b5 := hBnd ⟨5, by decide⟩
  have b6 := hBnd ⟨6, by decide⟩; have b7 := hBnd ⟨7, by decide⟩
  have b8 := hBnd ⟨8, by decide⟩; have b9 := hBnd ⟨9, by decide⟩
  have fin63 : ∀ {x : BitVec 64} {n m : Nat}, (x.toNat = n ∧ n < m) → m ≤ 2 ^ 63 →
      x.toNat = n ∧ x.toNat < 2 ^ 63 :=
    fun h hm => ⟨h.1, by rw [h.1]; exact Nat.lt_of_lt_of_le h.2 hm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fin63 (bv64_add_of
      (bv64_shl1_of
        (bv64_add_of
          (bv64_add_of (mul_m0_toNat b5 b5) (mul_ms_toNat b7 b3) (by decide))
          (mul_ms_toNat b9 b1) (by decide)) (by decide))
      (bv64_add_of (mul_ms_toNat b8 b2)
        (bv64_add_of (mul_ms_toNat b6 b4) (mul_00_toNat b0 b0) (by decide)) (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of
      (bv64_shl1_of
        (bv64_add_of (mul_m0_toNat b7 b4) (mul_m0_toNat b9 b2) (by decide)) (by decide))
      (bv64_add_of (mul_ms_toNat b8 b3)
        (bv64_add_of (mul_ms_toNat b6 b5) (mul_s0_toNat b0 b1) (by decide)) (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of
      (bv64_add_of (mul_ms_toNat b8 b4)
        (bv64_add_of (mul_m0_toNat b6 b6)
          (bv64_add_of (mul_0s_toNat b2 b0) (mul_s0_toNat b1 b1) (by decide)) (by decide))
        (by decide))
      (bv64_shl1_of
        (bv64_add_of (mul_ms_toNat b7 b5) (mul_ms_toNat b9 b3) (by decide)) (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of
      (bv64_shl1_of
        (bv64_add_of (mul_m0_toNat b7 b6) (mul_m0_toNat b9 b4) (by decide)) (by decide))
      (bv64_add_of (mul_ms_toNat b8 b5)
        (bv64_add_of (mul_s0_toNat b1 b2) (mul_0s_toNat b3 b0) (by decide)) (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of
      (bv64_add_of (mul_ms_toNat b8 b6)
        (bv64_add_of
          (bv64_add_of (mul_ss_toNat b3 b1) (mul_00_toNat b2 b2) (by decide))
          (mul_0s_toNat b4 b0) (by decide)) (by decide))
      (bv64_shl1_of
        (bv64_add_of (mul_m0_toNat b7 b7) (mul_ms_toNat b9 b5) (by decide)) (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of
      (bv64_shl1_of (mul_0m_toNat b6 b9) (by decide))
      (bv64_add_of (mul_ms_toNat b8 b7)
        (bv64_add_of (mul_0s_toNat b5 b0)
          (bv64_add_of (mul_s0_toNat b2 b3) (mul_0s_toNat b4 b1) (by decide)) (by decide))
        (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of
      (bv64_shl1_of (mul_sm_toNat b7 b9) (by decide))
      (bv64_add_of (mul_m0_toNat b8 b8)
        (bv64_add_of (mul_0s_toNat b6 b0)
          (bv64_add_of (mul_ss_toNat b5 b1)
            (bv64_add_of (mul_0s_toNat b4 b2) (mul_s0_toNat b3 b3) (by decide)) (by decide))
          (by decide)) (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of
      (bv64_shl1_of (mul_0m_toNat b8 b9) (by decide))
      (bv64_add_of (mul_0s_toNat b7 b0)
        (bv64_add_of
          (bv64_add_of (mul_s0_toNat b3 b4) (mul_0s_toNat b5 b2) (by decide))
          (mul_0s_toNat b6 b1) (by decide)) (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of
      (bv64_shl1_of (mul_0m_toNat b9 b9) (by decide))
      (bv64_add_of (mul_0s_toNat b8 b0)
        (bv64_add_of (mul_ss_toNat b7 b1)
          (bv64_add_of (mul_ss_toNat b5 b3)
            (bv64_add_of (mul_00_toNat b4 b4) (mul_0s_toNat b6 b2) (by decide)) (by decide))
          (by decide)) (by decide))
      (by decide)) (by decide)
  · exact fin63 (bv64_add_of (mul_0s_toNat b9 b0)
      (bv64_add_of (mul_0s_toNat b8 b1)
        (bv64_add_of
          (bv64_add_of (mul_0s_toNat b6 b3) (mul_s0_toNat b4 b5) (by decide))
          (mul_0s_toNat b7 b2) (by decide)) (by decide))
      (by decide)) (by decide)

private def ModP (x y : Nat) : Prop := x % p25519 = y % p25519

private theorem ModP.add {a b c d : Nat} (h1 : ModP a b) (h2 : ModP c d) :
    ModP (a + c) (b + d) := by
  unfold ModP at *; rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

private theorem ModP.mul_left {a b : Nat} (k : Nat) (h : ModP a b) :
    ModP (k * a) (k * b) := by
  unfold ModP at *; rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem feTerm_mul_mod (x y : Nat) (i j : Fin 10) :
    ModP ((x * 2 ^ feShift i) * (y * 2 ^ feShift j))
      ((x * y * ((if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1) *
        (if i.val + j.val < 10 then 1 else 19))) *
        2 ^ feShift ⟨(i.val + j.val) % 10, Nat.mod_lt _ (by decide)⟩) := by
  unfold ModP
  have h1 : (x * 2 ^ feShift i) * (y * 2 ^ feShift j) =
      (x * y) * (2 ^ feShift i * 2 ^ feShift j) := by ac_rfl
  rw [h1, Nat.mul_mod (x * y), fe2625_shift_mul i j, ← Nat.mul_mod, ← Nat.mul_assoc]

private theorem fePair_mul_mod (x y c2 : Nat) (i j k : Fin 10)
    (hc : 2 * ((if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1) *
          (if i.val + j.val < 10 then 1 else 19)) = c2)
    (hk : ⟨(i.val + j.val) % 10, Nat.mod_lt _ (by decide)⟩ = k) :
    ModP ((x * 2 ^ feShift i) * (y * 2 ^ feShift j) + (y * 2 ^ feShift j) * (x * 2 ^ feShift i))
      ((c2 * (x * y)) * 2 ^ feShift k) := by
  have h1 := feTerm_mul_mod x y i j
  rw [hk] at h1
  have hEq : (x * 2 ^ feShift i) * (y * 2 ^ feShift j) +
      (y * 2 ^ feShift j) * (x * 2 ^ feShift i) =
      2 * ((x * 2 ^ feShift i) * (y * 2 ^ feShift j)) := by
    rw [Nat.mul_comm (y * 2 ^ feShift j), Nat.two_mul]
  have hR : 2 * ((x * y * ((if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1) *
      (if i.val + j.val < 10 then 1 else 19))) * 2 ^ feShift k) =
      (c2 * (x * y)) * 2 ^ feShift k := by
    rw [← hc]; ac_rfl
  rw [hEq, ← hR]; exact h1.mul_left 2

private theorem mul2_19 (x : Nat) : 2 * (19 * x) = 38 * x := by rw [← Nat.mul_assoc]
private theorem mul2_38 (x : Nat) : 2 * (38 * x) = 76 * x := by rw [← Nat.mul_assoc]

private theorem feDiag_mul_mod (x c : Nat) (i k : Fin 10)
    (hc : (if i.val % 2 = 1 ∧ i.val % 2 = 1 then 2 else 1) *
          (if i.val + i.val < 10 then 1 else 19) = c)
    (hk : ⟨(i.val + i.val) % 10, Nat.mod_lt _ (by decide)⟩ = k) :
    ModP ((x * 2 ^ feShift i) * (x * 2 ^ feShift i)) ((c * (x * x)) * 2 ^ feShift k) := by
  have h1 := feTerm_mul_mod x x i i
  rw [hc, hk] at h1
  have hR : (x * x * c) * 2 ^ feShift k = (c * (x * x)) * 2 ^ feShift k := by ac_rfl
  rwa [hR] at h1

private theorem sum10_sq_group (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) :
    (t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9) *
    (t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9) =
    (t0*t0 + (t1*t9 + t9*t1) + (t2*t8 + t8*t2) + (t3*t7 + t7*t3) + (t4*t6 + t6*t4) + t5*t5) +
    ((t0*t1 + t1*t0) + (t2*t9 + t9*t2) + (t3*t8 + t8*t3) + (t4*t7 + t7*t4) + (t5*t6 + t6*t5)) +
    ((t0*t2 + t2*t0) + t1*t1 + (t3*t9 + t9*t3) + (t4*t8 + t8*t4) + (t5*t7 + t7*t5) + t6*t6) +
    ((t0*t3 + t3*t0) + (t1*t2 + t2*t1) + (t4*t9 + t9*t4) + (t5*t8 + t8*t5) + (t6*t7 + t7*t6)) +
    ((t0*t4 + t4*t0) + (t1*t3 + t3*t1) + t2*t2 + (t5*t9 + t9*t5) + (t6*t8 + t8*t6) + t7*t7) +
    ((t0*t5 + t5*t0) + (t1*t4 + t4*t1) + (t2*t3 + t3*t2) + (t6*t9 + t9*t6) + (t7*t8 + t8*t7)) +
    ((t0*t6 + t6*t0) + (t1*t5 + t5*t1) + (t2*t4 + t4*t2) + t3*t3 + (t7*t9 + t9*t7) + t8*t8) +
    ((t0*t7 + t7*t0) + (t1*t6 + t6*t1) + (t2*t5 + t5*t2) + (t3*t4 + t4*t3) + (t8*t9 + t9*t8)) +
    ((t0*t8 + t8*t0) + (t1*t7 + t7*t1) + (t2*t6 + t6*t2) + (t3*t5 + t5*t3) + t4*t4 + t9*t9) +
    ((t0*t9 + t9*t0) + (t1*t8 + t8*t1) + (t2*t7 + t7*t2) + (t3*t6 + t6*t3) + (t4*t5 + t5*t4)) := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- **Pure Algebraic Soundness of `dalekSqInternalSpec` (`<= std3`, zero 255-bit `omega`):**
For ALL 10-limb inputs with `∀ i, (a i).toNat < 2 ^ 27`, proves exact `mod p25519` squaring
congruence and `< 2 ^ 63` output limb bounds. -/
theorem dalekSqInternalSpec_mod_p25519 (a : Fin 10 → BitVec 32)
    (hBnd : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) :
    fe2625Val64 (dalekSqInternalSpec a) % p25519 = (fe2625Val a * fe2625Val a) % p25519 ∧
    ∀ i : Fin 10, (dalekSqInternalSpec a i).toNat < 2 ^ 63 := by
  obtain ⟨⟨hL0, hB0⟩, ⟨hL1, hB1⟩, ⟨hL2, hB2⟩, ⟨hL3, hB3⟩, ⟨hL4, hB4⟩,
          ⟨hL5, hB5⟩, ⟨hL6, hB6⟩, ⟨hL7, hB7⟩, ⟨hL8, hB8⟩, ⟨hL9, hB9⟩⟩ :=
    dalekSqInternalSpec_toNat_all a hBnd
  let n0 := (a ⟨0, by decide⟩).toNat; let n1 := (a ⟨1, by decide⟩).toNat
  let n2 := (a ⟨2, by decide⟩).toNat; let n3 := (a ⟨3, by decide⟩).toNat
  let n4 := (a ⟨4, by decide⟩).toNat; let n5 := (a ⟨5, by decide⟩).toNat
  let n6 := (a ⟨6, by decide⟩).toNat; let n7 := (a ⟨7, by decide⟩).toNat
  let n8 := (a ⟨8, by decide⟩).toNat; let n9 := (a ⟨9, by decide⟩).toNat
  have hBnd63 : ∀ i : Fin 10, (dalekSqInternalSpec a i).toNat < 2 ^ 63 := fun ⟨k, hk⟩ =>
    match k with
    | 0 => hB0 | 1 => hB1 | 2 => hB2 | 3 => hB3 | 4 => hB4
    | 5 => hB5 | 6 => hB6 | 7 => hB7 | 8 => hB8 | 9 => hB9
  refine ⟨?_, hBnd63⟩
  let t0 := n0 * 2 ^ feShift ⟨0, by decide⟩; let t1 := n1 * 2 ^ feShift ⟨1, by decide⟩
  let t2 := n2 * 2 ^ feShift ⟨2, by decide⟩; let t3 := n3 * 2 ^ feShift ⟨3, by decide⟩
  let t4 := n4 * 2 ^ feShift ⟨4, by decide⟩; let t5 := n5 * 2 ^ feShift ⟨5, by decide⟩
  let t6 := n6 * 2 ^ feShift ⟨6, by decide⟩; let t7 := n7 * 2 ^ feShift ⟨7, by decide⟩
  let t8 := n8 * 2 ^ feShift ⟨8, by decide⟩; let t9 := n9 * 2 ^ feShift ⟨9, by decide⟩
  have hVal : fe2625Val a = t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 := by
    unfold fe2625Val; dsimp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, feShift]
    rw [Nat.pow_zero, Nat.mul_one]
  have hVal64 : fe2625Val64 (dalekSqInternalSpec a) =
      (dalekSqInternalSpec a ⟨0, by decide⟩).toNat * 2 ^ feShift ⟨0, by decide⟩ +
      (dalekSqInternalSpec a ⟨1, by decide⟩).toNat * 2 ^ feShift ⟨1, by decide⟩ +
      (dalekSqInternalSpec a ⟨2, by decide⟩).toNat * 2 ^ feShift ⟨2, by decide⟩ +
      (dalekSqInternalSpec a ⟨3, by decide⟩).toNat * 2 ^ feShift ⟨3, by decide⟩ +
      (dalekSqInternalSpec a ⟨4, by decide⟩).toNat * 2 ^ feShift ⟨4, by decide⟩ +
      (dalekSqInternalSpec a ⟨5, by decide⟩).toNat * 2 ^ feShift ⟨5, by decide⟩ +
      (dalekSqInternalSpec a ⟨6, by decide⟩).toNat * 2 ^ feShift ⟨6, by decide⟩ +
      (dalekSqInternalSpec a ⟨7, by decide⟩).toNat * 2 ^ feShift ⟨7, by decide⟩ +
      (dalekSqInternalSpec a ⟨8, by decide⟩).toNat * 2 ^ feShift ⟨8, by decide⟩ +
      (dalekSqInternalSpec a ⟨9, by decide⟩).toNat * 2 ^ feShift ⟨9, by decide⟩ := by
    unfold fe2625Val64; dsimp only [feShift]; rw [Nat.pow_zero, Nat.mul_one]
  have g0 : ModP (t0*t0 + (t1*t9 + t9*t1) + (t2*t8 + t8*t2) + (t3*t7 + t7*t3) +
      (t4*t6 + t6*t4) + t5*t5)
      ((dalekSqInternalSpec a ⟨0, by decide⟩).toNat * 2 ^ feShift ⟨0, by decide⟩) := by
    have m := (((((feDiag_mul_mod n0 1 ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl).add
      (fePair_mul_mod n1 n9 76 ⟨1, by decide⟩ ⟨9, by decide⟩ ⟨0, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n2 n8 38 ⟨2, by decide⟩ ⟨8, by decide⟩ ⟨0, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n3 n7 76 ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n4 n6 38 ⟨4, by decide⟩ ⟨6, by decide⟩ ⟨0, by decide⟩ rfl rfl)).add
      (feDiag_mul_mod n5 38 ⟨5, by decide⟩ ⟨0, by decide⟩ rfl rfl)
    have hCoef : 1 * (n0 * n0) + 76 * (n1 * n9) + 38 * (n2 * n8) + 76 * (n3 * n7) +
        38 * (n4 * n6) + 38 * (n5 * n5) = (dalekSqInternalSpec a ⟨0, by decide⟩).toNat := by
      rw [hL0]; simp only [Nat.mul_add, mul2_19, mul2_38, Nat.one_mul]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g1 : ModP ((t0*t1 + t1*t0) + (t2*t9 + t9*t2) + (t3*t8 + t8*t3) + (t4*t7 + t7*t4) +
      (t5*t6 + t6*t5))
      ((dalekSqInternalSpec a ⟨1, by decide⟩).toNat * 2 ^ feShift ⟨1, by decide⟩) := by
    have m := ((((fePair_mul_mod n0 n1 2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ rfl rfl).add
      (fePair_mul_mod n2 n9 38 ⟨2, by decide⟩ ⟨9, by decide⟩ ⟨1, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n3 n8 38 ⟨3, by decide⟩ ⟨8, by decide⟩ ⟨1, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n4 n7 38 ⟨4, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n5 n6 38 ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨1, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n1) + 38 * (n2 * n9) + 38 * (n3 * n8) + 38 * (n4 * n7) +
        38 * (n5 * n6) = (dalekSqInternalSpec a ⟨1, by decide⟩).toNat := by
      rw [hL1]; simp only [Nat.mul_add, mul2_19]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g2 : ModP ((t0*t2 + t2*t0) + t1*t1 + (t3*t9 + t9*t3) + (t4*t8 + t8*t4) +
      (t5*t7 + t7*t5) + t6*t6)
      ((dalekSqInternalSpec a ⟨2, by decide⟩).toNat * 2 ^ feShift ⟨2, by decide⟩) := by
    have m := (((((fePair_mul_mod n0 n2 2 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ rfl rfl).add
      (feDiag_mul_mod n1 2 ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n3 n9 76 ⟨3, by decide⟩ ⟨9, by decide⟩ ⟨2, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n4 n8 38 ⟨4, by decide⟩ ⟨8, by decide⟩ ⟨2, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n5 n7 76 ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨2, by decide⟩ rfl rfl)).add
      (feDiag_mul_mod n6 19 ⟨6, by decide⟩ ⟨2, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n2) + 2 * (n1 * n1) + 76 * (n3 * n9) + 38 * (n4 * n8) +
        76 * (n5 * n7) + 19 * (n6 * n6) = (dalekSqInternalSpec a ⟨2, by decide⟩).toNat := by
      rw [hL2]; simp only [Nat.mul_add, mul2_38]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g3 : ModP ((t0*t3 + t3*t0) + (t1*t2 + t2*t1) + (t4*t9 + t9*t4) + (t5*t8 + t8*t5) +
      (t6*t7 + t7*t6))
      ((dalekSqInternalSpec a ⟨3, by decide⟩).toNat * 2 ^ feShift ⟨3, by decide⟩) := by
    have m := ((((fePair_mul_mod n0 n3 2 ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ rfl rfl).add
      (fePair_mul_mod n1 n2 2 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n4 n9 38 ⟨4, by decide⟩ ⟨9, by decide⟩ ⟨3, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n5 n8 38 ⟨5, by decide⟩ ⟨8, by decide⟩ ⟨3, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n6 n7 38 ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨3, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n3) + 2 * (n1 * n2) + 38 * (n4 * n9) + 38 * (n5 * n8) +
        38 * (n6 * n7) = (dalekSqInternalSpec a ⟨3, by decide⟩).toNat := by
      rw [hL3]; simp only [Nat.mul_add, mul2_19]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g4 : ModP ((t0*t4 + t4*t0) + (t1*t3 + t3*t1) + t2*t2 + (t5*t9 + t9*t5) +
      (t6*t8 + t8*t6) + t7*t7)
      ((dalekSqInternalSpec a ⟨4, by decide⟩).toNat * 2 ^ feShift ⟨4, by decide⟩) := by
    have m := (((((fePair_mul_mod n0 n4 2 ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨4, by decide⟩ rfl rfl).add
      (fePair_mul_mod n1 n3 4 ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ rfl rfl)).add
      (feDiag_mul_mod n2 1 ⟨2, by decide⟩ ⟨4, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n5 n9 76 ⟨5, by decide⟩ ⟨9, by decide⟩ ⟨4, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n6 n8 38 ⟨6, by decide⟩ ⟨8, by decide⟩ ⟨4, by decide⟩ rfl rfl)).add
      (feDiag_mul_mod n7 38 ⟨7, by decide⟩ ⟨4, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n4) + 4 * (n1 * n3) + 1 * (n2 * n2) + 76 * (n5 * n9) +
        38 * (n6 * n8) + 38 * (n7 * n7) = (dalekSqInternalSpec a ⟨4, by decide⟩).toNat := by
      rw [hL4]; simp only [Nat.mul_add, mul2_19, mul2_38, Nat.one_mul]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g5 : ModP ((t0*t5 + t5*t0) + (t1*t4 + t4*t1) + (t2*t3 + t3*t2) + (t6*t9 + t9*t6) +
      (t7*t8 + t8*t7))
      ((dalekSqInternalSpec a ⟨5, by decide⟩).toNat * 2 ^ feShift ⟨5, by decide⟩) := by
    have m := ((((fePair_mul_mod n0 n5 2 ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨5, by decide⟩ rfl rfl).add
      (fePair_mul_mod n1 n4 2 ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n2 n3 2 ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n6 n9 38 ⟨6, by decide⟩ ⟨9, by decide⟩ ⟨5, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n7 n8 38 ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨5, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n5) + 2 * (n1 * n4) + 2 * (n2 * n3) + 38 * (n6 * n9) +
        38 * (n7 * n8) = (dalekSqInternalSpec a ⟨5, by decide⟩).toNat := by
      rw [hL5]; simp only [mul2_19]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g6 : ModP ((t0*t6 + t6*t0) + (t1*t5 + t5*t1) + (t2*t4 + t4*t2) + t3*t3 +
      (t7*t9 + t9*t7) + t8*t8)
      ((dalekSqInternalSpec a ⟨6, by decide⟩).toNat * 2 ^ feShift ⟨6, by decide⟩) := by
    have m := (((((fePair_mul_mod n0 n6 2 ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨6, by decide⟩ rfl rfl).add
      (fePair_mul_mod n1 n5 4 ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n2 n4 2 ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩ rfl rfl)).add
      (feDiag_mul_mod n3 2 ⟨3, by decide⟩ ⟨6, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n7 n9 76 ⟨7, by decide⟩ ⟨9, by decide⟩ ⟨6, by decide⟩ rfl rfl)).add
      (feDiag_mul_mod n8 19 ⟨8, by decide⟩ ⟨6, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n6) + 4 * (n1 * n5) + 2 * (n2 * n4) + 2 * (n3 * n3) +
        76 * (n7 * n9) + 19 * (n8 * n8) = (dalekSqInternalSpec a ⟨6, by decide⟩).toNat := by
      rw [hL6]; simp only [mul2_38]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g7 : ModP ((t0*t7 + t7*t0) + (t1*t6 + t6*t1) + (t2*t5 + t5*t2) + (t3*t4 + t4*t3) +
      (t8*t9 + t9*t8))
      ((dalekSqInternalSpec a ⟨7, by decide⟩).toNat * 2 ^ feShift ⟨7, by decide⟩) := by
    have m := ((((fePair_mul_mod n0 n7 2 ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨7, by decide⟩ rfl rfl).add
      (fePair_mul_mod n1 n6 2 ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n2 n5 2 ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n3 n4 2 ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n8 n9 38 ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨7, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n7) + 2 * (n1 * n6) + 2 * (n2 * n5) + 2 * (n3 * n4) +
        38 * (n8 * n9) = (dalekSqInternalSpec a ⟨7, by decide⟩).toNat := by
      rw [hL7]; simp only [mul2_19]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g8 : ModP ((t0*t8 + t8*t0) + (t1*t7 + t7*t1) + (t2*t6 + t6*t2) + (t3*t5 + t5*t3) +
      t4*t4 + t9*t9)
      ((dalekSqInternalSpec a ⟨8, by decide⟩).toNat * 2 ^ feShift ⟨8, by decide⟩) := by
    have m := (((((fePair_mul_mod n0 n8 2 ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨8, by decide⟩ rfl rfl).add
      (fePair_mul_mod n1 n7 4 ⟨1, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n2 n6 2 ⟨2, by decide⟩ ⟨6, by decide⟩ ⟨8, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n3 n5 4 ⟨3, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩ rfl rfl)).add
      (feDiag_mul_mod n4 1 ⟨4, by decide⟩ ⟨8, by decide⟩ rfl rfl)).add
      (feDiag_mul_mod n9 38 ⟨9, by decide⟩ ⟨8, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n8) + 4 * (n1 * n7) + 2 * (n2 * n6) + 4 * (n3 * n5) +
        1 * (n4 * n4) + 38 * (n9 * n9) = (dalekSqInternalSpec a ⟨8, by decide⟩).toNat := by
      rw [hL8]; simp only [mul2_19, Nat.one_mul]
      dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have g9 : ModP ((t0*t9 + t9*t0) + (t1*t8 + t8*t1) + (t2*t7 + t7*t2) + (t3*t6 + t6*t3) +
      (t4*t5 + t5*t4))
      ((dalekSqInternalSpec a ⟨9, by decide⟩).toNat * 2 ^ feShift ⟨9, by decide⟩) := by
    have m := ((((fePair_mul_mod n0 n9 2 ⟨0, by decide⟩ ⟨9, by decide⟩ ⟨9, by decide⟩ rfl rfl).add
      (fePair_mul_mod n1 n8 2 ⟨1, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n2 n7 2 ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨9, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n3 n6 2 ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨9, by decide⟩ rfl rfl)).add
      (fePair_mul_mod n4 n5 2 ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨9, by decide⟩ rfl rfl)
    have hCoef : 2 * (n0 * n9) + 2 * (n1 * n8) + 2 * (n2 * n7) + 2 * (n3 * n6) +
        2 * (n4 * n5) = (dalekSqInternalSpec a ⟨9, by decide⟩).toNat := by
      rw [hL9]; dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]; ac_rfl
    simp only [← Nat.add_mul] at m; rwa [hCoef] at m
  have hAll := ((((((((g0.add g1).add g2).add g3).add g4).add g5).add g6).add g7).add g8).add g9
  unfold ModP at hAll
  rw [← sum10_sq_group, ← hVal, ← hVal64] at hAll
  exact hAll.symm

private theorem tight_even {a : Fin 10 → BitVec 32} (h : Fe2625TightBound a)
    (i : Fin 10) (he : i.val % 2 = 0) : (a i).toNat < 2 ^ 26 := by
  have hi := h i; split at hi
  · exact hi
  · contradiction

private theorem tight_odd {a : Fin 10 → BitVec 32} (h : Fe2625TightBound a)
    (i : Fin 10) (ho : i.val % 2 ≠ 0) : (a i).toNat < 3 * 2 ^ 24 := by
  have hi := h i; split at hi
  · contradiction
  · exact hi

/-- Tight-bound corollary: under `Fe2625TightBound a` (`even < 2 ^ 26`, `odd < 3 * 2 ^ 24`),
every 64-bit output limb of `dalekSqInternalSpec a` fits strictly `< 2 ^ 60` (matching the exact
precondition of `bao1xBoot0_fe2625_reduce_mod_p25519`!). -/
theorem dalekSqInternalSpec_tight_mod_p25519 (a : Fin 10 → BitVec 32)
    (hTight : Fe2625TightBound a) :
    fe2625Val64 (dalekSqInternalSpec a) % p25519 = (fe2625Val a * fe2625Val a) % p25519 ∧
    ∀ i : Fin 10, (dalekSqInternalSpec a i).toNat < 2 ^ 60 := by
  have h27 : ∀ i : Fin 10, (a i).toNat < 2 ^ 27 := fun i => by
    have h := hTight i; split at h <;> omega
  have hMod := (dalekSqInternalSpec_mod_p25519 a h27).1
  obtain ⟨⟨hL0, _⟩, ⟨hL1, _⟩, ⟨hL2, _⟩, ⟨hL3, _⟩, ⟨hL4, _⟩,
          ⟨hL5, _⟩, ⟨hL6, _⟩, ⟨hL7, _⟩, ⟨hL8, _⟩, ⟨hL9, _⟩⟩ :=
    dalekSqInternalSpec_toNat_all a h27
  have e0 := tight_even hTight ⟨0, by decide⟩ rfl
  have o1 := tight_odd hTight ⟨1, by decide⟩ (by decide)
  have e2 := tight_even hTight ⟨2, by decide⟩ rfl
  have o3 := tight_odd hTight ⟨3, by decide⟩ (by decide)
  have e4 := tight_even hTight ⟨4, by decide⟩ rfl
  have o5 := tight_odd hTight ⟨5, by decide⟩ (by decide)
  have e6 := tight_even hTight ⟨6, by decide⟩ rfl
  have o7 := tight_odd hTight ⟨7, by decide⟩ (by decide)
  have e8 := tight_even hTight ⟨8, by decide⟩ rfl
  have o9 := tight_odd hTight ⟨9, by decide⟩ (by decide)
  have cLt : ∀ {c x m : Nat}, 0 < c → x < m → c * x < c * m := fun hc hx => cmul_lt hc hx
  have aLt : ∀ {x y mx my : Nat}, x < mx → y < my → x + y < mx + my := fun hx hy =>
    Nat.add_lt_add hx hy
  have f60 : ∀ {x m : Nat}, x < m → m ≤ 2 ^ 60 → x < 2 ^ 60 := fun hx hm =>
    Nat.lt_of_lt_of_le hx hm
  refine ⟨hMod, fun ⟨k, hk⟩ => ?_⟩
  match k with
  | 0 =>
    rw [hL0]
    exact f60 (aLt
      (cLt (by decide) (aLt (aLt (cLt (by decide) (mul_oo o5 o5)) (cLt (by decide) (mul_oo o7 o3)))
        (cLt (by decide) (mul_oo o9 o1))))
      (aLt (cLt (by decide) (mul_ee e8 e2))
        (aLt (cLt (by decide) (mul_ee e6 e4)) (mul_ee e0 e0)))) (by decide)
  | 1 =>
    rw [hL1]
    exact f60 (aLt
      (cLt (by decide) (aLt (cLt (by decide) (mul_oe o7 e4)) (cLt (by decide) (mul_oe o9 e2))))
      (aLt (cLt (by decide) (mul_eo e8 o3))
        (aLt (cLt (by decide) (mul_eo e6 o5)) (cLt (by decide) (mul_eo e0 o1))))) (by decide)
  | 2 =>
    rw [hL2]
    exact f60 (aLt
      (aLt (cLt (by decide) (mul_ee e8 e4))
        (aLt (cLt (by decide) (mul_ee e6 e6))
          (aLt (cLt (by decide) (mul_ee e2 e0)) (cLt (by decide) (mul_oo o1 o1)))))
      (cLt (by decide) (aLt (cLt (by decide) (mul_oo o7 o5))
        (cLt (by decide) (mul_oo o9 o3))))) (by decide)
  | 3 =>
    rw [hL3]
    exact f60 (aLt
      (cLt (by decide) (aLt (cLt (by decide) (mul_oe o7 e6)) (cLt (by decide) (mul_oe o9 e4))))
      (aLt (cLt (by decide) (mul_eo e8 o5))
        (aLt (cLt (by decide) (mul_oe o1 e2)) (cLt (by decide) (mul_oe o3 e0))))) (by decide)
  | 4 =>
    rw [hL4]
    exact f60 (aLt
      (aLt (cLt (by decide) (mul_ee e8 e6))
        (aLt (aLt (cLt (by decide) (mul_oo o3 o1)) (mul_ee e2 e2))
          (cLt (by decide) (mul_ee e4 e0))))
      (cLt (by decide) (aLt (cLt (by decide) (mul_oo o7 o7))
        (cLt (by decide) (mul_oo o9 o5))))) (by decide)
  | 5 =>
    rw [hL5]
    exact f60 (aLt
      (cLt (by decide) (cLt (by decide) (mul_eo e6 o9)))
      (aLt (cLt (by decide) (mul_eo e8 o7))
        (aLt (cLt (by decide) (mul_oe o5 e0))
          (aLt (cLt (by decide) (mul_eo e2 o3)) (cLt (by decide) (mul_eo e4 o1)))))) (by decide)
  | 6 =>
    rw [hL6]
    exact f60 (aLt
      (cLt (by decide) (cLt (by decide) (mul_oo o7 o9)))
      (aLt (cLt (by decide) (mul_ee e8 e8))
        (aLt (cLt (by decide) (mul_ee e6 e0))
          (aLt (cLt (by decide) (mul_oo o5 o1))
            (aLt (cLt (by decide) (mul_ee e4 e2))
              (cLt (by decide) (mul_oo o3 o3))))))) (by decide)
  | 7 =>
    rw [hL7]
    exact f60 (aLt
      (cLt (by decide) (cLt (by decide) (mul_eo e8 o9)))
      (aLt (cLt (by decide) (mul_oe o7 e0))
        (aLt (aLt (cLt (by decide) (mul_oe o3 e4)) (cLt (by decide) (mul_oe o5 e2)))
          (cLt (by decide) (mul_eo e6 o1))))) (by decide)
  | 8 =>
    rw [hL8]
    exact f60 (aLt
      (cLt (by decide) (cLt (by decide) (mul_oo o9 o9)))
      (aLt (cLt (by decide) (mul_ee e8 e0))
        (aLt (cLt (by decide) (mul_oo o7 o1))
          (aLt (cLt (by decide) (mul_oo o5 o3))
            (aLt (mul_ee e4 e4) (cLt (by decide) (mul_ee e6 e2))))))) (by decide)
  | 9 =>
    rw [hL9]
    exact f60 (aLt (cLt (by decide) (mul_oe o9 e0))
      (aLt (cLt (by decide) (mul_eo e8 o1))
        (aLt (aLt (cLt (by decide) (mul_eo e6 o3)) (cLt (by decide) (mul_eo e4 o5)))
          (cLt (by decide) (mul_oe o7 e2))))) (by decide)

/-! ## 2. 64-Bit Carry-Telescoping & Shift-By-1 Helpers (`<= std3`) -/

private theorem u64_shl1_lo (x : BitVec 64) : u64Lo x <<< 1 = u64Lo (x <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold u64Lo
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
             show i < 64 by omega, Nat.zero_add]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [show i - 1 < 32 by omega, show i - 1 < 64 by omega]

private theorem u64_shl1_hi (x : BitVec 64) :
    (u64Hi x <<< 1) ||| (u64Lo x).ushiftRight 31 = u64Hi (x <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold u64Lo u64Hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi,
             decide_true, Bool.true_and, show 32 + i < 64 by omega]
  by_cases h0 : i = 0
  · subst h0; simp
  · have hgt : ¬(31 + i < 32) := by omega
    simp [hgt, h0, show i - 1 < 32 by omega, show 32 + (i - 1) = 32 + i - 1 by omega]

private theorem u64_shl1_hi_comm (x : BitVec 64) :
    (u64Lo x).ushiftRight 31 ||| (u64Hi x <<< 1) = u64Hi (x <<< 1) := by
  rw [BitVec.or_comm]; exact u64_shl1_hi x

private theorem u64_carry_l (x y : BitVec 64) :
    (if (u64Lo (x + y)).ult (u64Lo x) then 1#32 else 0#32) =
      u64Hi (x + y) - u64Hi x - u64Hi y := by
  have hlo : u64Lo x + u64Lo y = u64Lo (x + y) := u64_add_lo_v2 x y
  rw [← hlo]
  have h := u64_add_hi_v2 x y
  change (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi x + u64Hi y) =
    u64Hi (x + y) at h
  rw [BitVec.add_comm (u64Hi x) (u64Hi y)] at h
  rw [← h, ← BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_sub_cancel]

private theorem u64_carry_r (x y : BitVec 64) :
    (if (u64Lo (x + y)).ult (u64Lo y) then 1#32 else 0#32) =
      u64Hi (x + y) - u64Hi x - u64Hi y := by
  have h := u64_carry_l y x
  rw [BitVec.add_comm y x] at h
  rw [h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_comm (-u64Hi y), ← BitVec.add_assoc]

private theorem bv32_sub_add_assoc (a b c : BitVec 32) : (a - b) + c = (a + c) - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl

private theorem bv32_add_sub_assoc (a b c : BitVec 32) : a + (b - c) = (a + b) - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv32_sub_sub_add (a b c : BitVec 32) : (a - b) - c = a - (b + c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv32_sub_eq_of_eq_add {a b c : BitVec 32} (h : a = c + b) : a - b = c := by
  rw [h, BitVec.add_sub_cancel]

private theorem u64_sum2_hi_a (x y : BitVec 64) :
    (u64Hi (x + y) - u64Hi x - u64Hi y) + (u64Hi y + u64Hi x) = u64Hi (x + y) := by
  simp only [bv32_sub_add_assoc, bv32_sub_sub_add]
  apply bv32_sub_eq_of_eq_add; ac_rfl

private theorem u64_sum2_hi_b (x y : BitVec 64) :
    (u64Hi x + u64Hi y) + (u64Hi (x + y) - u64Hi x - u64Hi y) = u64Hi (x + y) := by
  simp only [bv32_add_sub_assoc, bv32_sub_sub_add]
  apply bv32_sub_eq_of_eq_add; ac_rfl

private theorem u64_sum3_hi_a (x y z : BitVec 64) :
    ((u64Hi (x + y) - u64Hi x - u64Hi y) + ((u64Hi x + u64Hi y) + u64Hi z)) +
    (u64Hi ((x + y) + z) - u64Hi (x + y) - u64Hi z) = u64Hi ((x + y) + z) := by
  simp only [bv32_sub_add_assoc, bv32_add_sub_assoc, bv32_sub_sub_add]
  apply bv32_sub_eq_of_eq_add; ac_rfl

/-! ## 3. Exact 579-Instruction Machine-Code Trace & `Boot0CryptoSymV2` Execution -/

private noncomputable def tr_sq_1 : List (BitVec 32 × Nat × Operation) := [
  (0x600105d2#32, 2, .ADDI .sp .sp (.int64 (-272))),
  (0x600105d4#32, 4, .SW .ra ⟨.sp, (.int64 268)⟩), (0x600105d8#32, 4, .SW .s0 ⟨.sp, (.int64 264)⟩),
  (0x600105dc#32, 4, .SW .s1 ⟨.sp, (.int64 260)⟩), (0x600105e0#32, 4, .SW .s2 ⟨.sp, (.int64 256)⟩),
  (0x600105e4#32, 2, .SW .s3 ⟨.sp, (.int64 252)⟩), (0x600105e6#32, 2, .SW .s4 ⟨.sp, (.int64 248)⟩),
  (0x600105e8#32, 2, .SW .s5 ⟨.sp, (.int64 244)⟩), (0x600105ea#32, 2, .SW .s6 ⟨.sp, (.int64 240)⟩),
  (0x600105ec#32, 2, .SW .s7 ⟨.sp, (.int64 236)⟩), (0x600105ee#32, 2, .SW .s8 ⟨.sp, (.int64 232)⟩),
  (0x600105f0#32, 2, .SW .s9 ⟨.sp, (.int64 228)⟩), (0x600105f2#32, 2, .SW .s10 ⟨.sp, (.int64 224)⟩),
  (0x600105f4#32, 2, .SW .s11 ⟨.sp, (.int64 220)⟩), (0x600105f6#32, 2, .SW .a0 ⟨.sp, (.int64 212)⟩),
  (0x600105f8#32, 2, .LW .a3 ⟨.a1, (.int64 0)⟩), (0x600105fa#32, 2, .SW .a3 ⟨.sp, (.int64 208)⟩),
  (0x600105fc#32, 4, .LW .a6 ⟨.a1, (.int64 4)⟩), (0x60010600#32, 4, .LW .t2 ⟨.a1, (.int64 8)⟩),
  (0x60010604#32, 4, .LW .a7 ⟨.a1, (.int64 12)⟩), (0x60010608#32, 4, .LW .t0 ⟨.a1, (.int64 16)⟩),
  (0x6001060c#32, 4, .LW .s3 ⟨.a1, (.int64 20)⟩), (0x60010610#32, 4, .LW .s6 ⟨.a1, (.int64 24)⟩),
  (0x60010614#32, 4, .LW .s2 ⟨.a1, (.int64 28)⟩), (0x60010618#32, 2, .ADDI .s9 .x0 (.int64 19)),
  (0x6001061a#32, 2, .LW .a4 ⟨.a1, (.int64 36)⟩), (0x6001061c#32, 2, .SW .a4 ⟨.sp, (.int64 216)⟩),
  (0x6001061e#32, 4, .SLLI .s10 .a3 1), (0x60010622#32, 4, .SLLI .s5 .a6 1),
  (0x60010626#32, 4, .SLLI .s7 .a7 1), (0x6001062a#32, 4, .SLLI .t4 .t0 1),
  (0x6001062e#32, 4, .SLLI .t5 .s3 1), (0x60010632#32, 4, .MUL .a5 .s3 .s9),
  (0x60010636#32, 2, .SW .a5 ⟨.sp, (.int64 204)⟩), (0x60010638#32, 4, .MUL .s1 .s6 .s9),
  (0x6001063c#32, 4, .MUL .s8 .s2 .s9), (0x60010640#32, 4, .MUL .s0 .a4 .s9),
  (0x60010644#32, 4, .MULHU .t6 .a3 .a3), (0x60010648#32, 4, .MULHU .t1 .s1 .t4),
  (0x6001064c#32, 2, .SW .s1 ⟨.sp, (.int64 160)⟩), (0x6001064e#32, 4, .MULHU .a3 .s8 .s7),
  (0x60010652#32, 4, .MULHU .a4 .a5 .s3), (0x60010656#32, 2, .ADD .a2 .x0 .a6),
  (0x60010658#32, 2, .SW .a6 ⟨.sp, (.int64 196)⟩), (0x6001065a#32, 4, .MULHU .t3 .s10 .a6),
  (0x6001065e#32, 4, .MULHU .a5 .s1 .t5), (0x60010662#32, 4, .MULHU .a0 .s0 .t2),
  (0x60010666#32, 2, .ADD .a4 .a4 .a3), (0x60010668#32, 2, .SW .a4 ⟨.sp, (.int64 184)⟩),
  (0x6001066a#32, 4, .MULHU .a4 .s8 .t0), (0x6001066e#32, 4, .ADD .a3 .t1 .t6),
  (0x60010672#32, 2, .SW .a3 ⟨.sp, (.int64 180)⟩), (0x60010674#32, 4, .MULHU .a6 .t2 .s10),
  (0x60010678#32, 2, .ADD .a0 .a0 .a4), (0x6001067a#32, 2, .SW .a0 ⟨.sp, (.int64 200)⟩),
  (0x6001067c#32, 4, .MULHU .a0 .s5 .a2), (0x60010680#32, 2, .ADD .t3 .t3 .a5),
  (0x60010682#32, 2, .SW .t3 ⟨.sp, (.int64 172)⟩), (0x60010684#32, 4, .MULHU .a3 .s0 .s7),
  (0x60010688#32, 2, .ADD .a0 .a0 .a6), (0x6001068a#32, 2, .SW .a0 ⟨.sp, (.int64 168)⟩),
  (0x6001068c#32, 4, .MULHU .a0 .s8 .t5), (0x60010690#32, 2, .ADD .a0 .a0 .a3),
  (0x60010692#32, 2, .SW .a0 ⟨.sp, (.int64 192)⟩), (0x60010694#32, 4, .MULHU .t1 .a7 .s10),
  (0x60010698#32, 4, .MULHU .a0 .s5 .t2), (0x6001069c#32, 2, .ADD .a0 .a0 .t1),
  (0x6001069e#32, 2, .SW .a0 ⟨.sp, (.int64 164)⟩), (0x600106a0#32, 4, .MULHU .a0 .s0 .t0),
  (0x600106a4#32, 4, .MULHU .a3 .s8 .s6), (0x600106a8#32, 2, .ADD .a0 .a0 .a3),
  (0x600106aa#32, 2, .SW .a0 ⟨.sp, (.int64 188)⟩), (0x600106ac#32, 4, .MULHU .a0 .s0 .t5),
  (0x600106b0#32, 4, .MULHU .a3 .s8 .s2), (0x600106b4#32, 2, .ADD .a0 .a0 .a3),
  (0x600106b6#32, 2, .SW .a0 ⟨.sp, (.int64 176)⟩), (0x600106b8#32, 2, .SW .t2 ⟨.sp, (.int64 152)⟩),
  (0x600106ba#32, 4, .MULHU .s11 .t2 .t2), (0x600106be#32, 4, .MULHU .a0 .s7 .s5),
  (0x600106c2#32, 4, .ADD .a2 .a0 .s11), (0x600106c6#32, 4, .SLLI .s1 .t2 1),
  (0x600106ca#32, 4, .MULHU .ra .t0 .s5), (0x600106ce#32, 2, .SW .a7 ⟨.sp, (.int64 140)⟩),
  (0x600106d0#32, 4, .MULHU .a0 .s1 .a7), (0x600106d4#32, 2, .ADD .ra .ra .a0),
  (0x600106d6#32, 4, .MULHU .t2 .t0 .s1), (0x600106da#32, 4, .MULHU .a0 .s7 .a7),
  (0x600106de#32, 4, .ADD .s4 .a0 .t2), (0x600106e2#32, 4, .MULHU .a7 .s3 .s1),
  (0x600106e6#32, 4, .MULHU .a0 .s7 .t0), (0x600106ea#32, 4, .ADD .t2 .a7 .a0)
]

private noncomputable def tr_sq_2 : List (BitVec 32 × Nat × Operation) := [
  (0x600106ee#32, 4, .MULHU .a5 .t0 .t0), (0x600106f2#32, 4, .MULHU .a0 .s6 .s1),
  (0x600106f6#32, 4, .ADD .t6 .a0 .a5), (0x600106fa#32, 4, .LW .t3 ⟨.a1, (.int64 32)⟩),
  (0x600106fe#32, 4, .MULHU .a0 .s6 .s7), (0x60010702#32, 2, .SW .t4 ⟨.sp, (.int64 64)⟩),
  (0x60010704#32, 2, .ADD .a1 .x0 .s3), (0x60010706#32, 4, .MULHU .a3 .t4 .s3),
  (0x6001070a#32, 2, .ADD .a3 .a3 .a0), (0x6001070c#32, 4, .MULHU .a0 .s0 .s5),
  (0x60010710#32, 2, .LW .t1 ⟨.sp, (.int64 184)⟩), (0x60010712#32, 2, .ADD .t1 .t1 .a0),
  (0x60010714#32, 4, .MUL .a0 .t3 .s9), (0x60010718#32, 4, .MULHU .a4 .a0 .s1),
  (0x6001071c#32, 2, .LW .a5 ⟨.sp, (.int64 180)⟩), (0x6001071e#32, 2, .ADD .a4 .a4 .a5),
  (0x60010720#32, 4, .MULHU .s9 .a0 .s7), (0x60010724#32, 2, .LW .a6 ⟨.sp, (.int64 172)⟩),
  (0x60010726#32, 4, .ADD .a7 .a6 .s9), (0x6001072a#32, 2, .LW .a6 ⟨.sp, (.int64 160)⟩),
  (0x6001072c#32, 4, .MULHU .a5 .a6 .s6), (0x60010730#32, 2, .LW .s3 ⟨.sp, (.int64 168)⟩),
  (0x60010732#32, 2, .ADD .s3 .s3 .a5), (0x60010734#32, 4, .MULHU .a5 .a0 .t5),
  (0x60010738#32, 2, .LW .s11 ⟨.sp, (.int64 164)⟩), (0x6001073a#32, 2, .ADD .s11 .s11 .a5),
  (0x6001073c#32, 4, .MULHU .a5 .t0 .s10), (0x60010740#32, 2, .ADD .a2 .a2 .a5),
  (0x60010742#32, 2, .SW .a2 ⟨.sp, (.int64 88)⟩), (0x60010744#32, 4, .MULHU .a5 .s6 .s0),
  (0x60010748#32, 4, .SLLI .s9 .a5 1), (0x6001074c#32, 4, .MUL .a2 .s6 .s0),
  (0x60010750#32, 2, .SW .a2 ⟨.sp, (.int64 180)⟩), (0x60010752#32, 2, .SRLI .a2 .a2 31),
  (0x60010754#32, 4, .OR .a2 .s9 .a2), (0x60010758#32, 2, .SW .a2 ⟨.sp, (.int64 148)⟩),
  (0x6001075a#32, 4, .MULHU .a2 .a1 .s10), (0x6001075e#32, 2, .ADD .s9 .x0 .a1),
  (0x60010760#32, 2, .ADD .a2 .a2 .ra), (0x60010762#32, 2, .SW .a2 ⟨.sp, (.int64 80)⟩),
  (0x60010764#32, 2, .ADD .ra .x0 .s2), (0x60010766#32, 2, .SLLI .s2 .s2 1),
  (0x60010768#32, 4, .MULHU .a2 .s2 .s0), (0x6001076c#32, 2, .SLLI .a2 .a2 1),
  (0x6001076e#32, 4, .MUL .a5 .s2 .s0), (0x60010772#32, 2, .SW .a5 ⟨.sp, (.int64 184)⟩),
  (0x60010774#32, 2, .SRLI .a5 .a5 31), (0x60010776#32, 2, .OR .a2 .a2 .a5),
  (0x60010778#32, 2, .SW .a2 ⟨.sp, (.int64 164)⟩), (0x6001077a#32, 2, .ADD .a1 .x0 .t5),
  (0x6001077c#32, 4, .MULHU .a2 .t5 .s5), (0x60010780#32, 2, .ADD .a2 .a2 .s4),
  (0x60010782#32, 2, .SW .a2 ⟨.sp, (.int64 76)⟩), (0x60010784#32, 4, .MULHU .a2 .t3 .s0),
  (0x60010788#32, 4, .SLLI .t5 .a2 1), (0x6001078c#32, 4, .MUL .a5 .t3 .s0),
  (0x60010790#32, 2, .SW .a5 ⟨.sp, (.int64 168)⟩), (0x60010792#32, 2, .SRLI .a5 .a5 31),
  (0x60010794#32, 4, .OR .a2 .t5 .a5), (0x60010798#32, 2, .SW .a2 ⟨.sp, (.int64 144)⟩),
  (0x6001079a#32, 4, .MULHU .a2 .s6 .s5), (0x6001079e#32, 2, .ADD .a2 .a2 .t2),
  (0x600107a0#32, 2, .SW .a2 ⟨.sp, (.int64 68)⟩), (0x600107a2#32, 2, .LW .a5 ⟨.sp, (.int64 216)⟩),
  (0x600107a4#32, 4, .MULHU .a2 .a5 .s0), (0x600107a8#32, 4, .SLLI .t2 .a2 1),
  (0x600107ac#32, 4, .MUL .a5 .a5 .s0), (0x600107b0#32, 2, .SW .a5 ⟨.sp, (.int64 172)⟩),
  (0x600107b2#32, 2, .SRLI .a5 .a5 31), (0x600107b4#32, 4, .OR .a2 .t2 .a5),
  (0x600107b8#32, 2, .SW .a2 ⟨.sp, (.int64 156)⟩), (0x600107ba#32, 4, .MULHU .a2 .a1 .s7),
  (0x600107be#32, 2, .ADD .t5 .x0 .a1), (0x600107c0#32, 2, .ADD .a2 .a2 .t6),
  (0x600107c2#32, 2, .SW .a2 ⟨.sp, (.int64 112)⟩), (0x600107c4#32, 4, .MULHU .a2 .ra .s1),
  (0x600107c8#32, 2, .ADD .a2 .a2 .a3), (0x600107ca#32, 2, .SW .a2 ⟨.sp, (.int64 108)⟩),
  (0x600107cc#32, 2, .LW .a1 ⟨.sp, (.int64 204)⟩), (0x600107ce#32, 4, .MUL .t6 .a1 .s9),
  (0x600107d2#32, 4, .MUL .a2 .s8 .s7), (0x600107d6#32, 2, .ADD .t6 .t6 .a2),
  (0x600107d8#32, 2, .SW .t6 ⟨.sp, (.int64 72)⟩), (0x600107da#32, 4, .SLTU .a2 .t6 .a2),
  (0x600107de#32, 2, .ADD .a2 .a2 .t1), (0x600107e0#32, 2, .SW .a2 ⟨.sp, (.int64 104)⟩),
  (0x600107e2#32, 2, .LW .a1 ⟨.sp, (.int64 208)⟩), (0x600107e4#32, 4, .MUL .t2 .a1 .a1),
  (0x600107e8#32, 2, .ADD .a1 .x0 .a6), (0x600107ea#32, 4, .MUL .a2 .a6 .t4)
]

private noncomputable def tr_sq_3 : List (BitVec 32 × Nat × Operation) := [
  (0x600107ee#32, 4, .ADD .t6 .a2 .t2), (0x600107f2#32, 4, .SLTU .a2 .t6 .a2),
  (0x600107f6#32, 2, .ADD .a2 .a2 .a4), (0x600107f8#32, 2, .SW .a2 ⟨.sp, (.int64 100)⟩),
  (0x600107fa#32, 2, .LW .a6 ⟨.sp, (.int64 152)⟩), (0x600107fc#32, 4, .MUL .a2 .s0 .a6),
  (0x60010800#32, 4, .MUL .s4 .s8 .t0), (0x60010804#32, 2, .ADD .s4 .s4 .a2),
  (0x60010806#32, 2, .SW .s4 ⟨.sp, (.int64 136)⟩), (0x60010808#32, 4, .SLTU .a2 .s4 .a2),
  (0x6001080c#32, 2, .LW .a3 ⟨.sp, (.int64 200)⟩), (0x6001080e#32, 2, .ADD .a2 .a2 .a3),
  (0x60010810#32, 2, .SW .a2 ⟨.sp, (.int64 132)⟩), (0x60010812#32, 2, .LW .a5 ⟨.sp, (.int64 196)⟩),
  (0x60010814#32, 4, .MUL .t1 .s10 .a5), (0x60010818#32, 2, .ADD .t4 .x0 .t5),
  (0x6001081a#32, 4, .MUL .a2 .a1 .t5), (0x6001081e#32, 2, .ADD .t5 .x0 .a1),
  (0x60010820#32, 4, .ADD .t2 .a2 .t1), (0x60010824#32, 4, .SLTU .a2 .t2 .a2),
  (0x60010828#32, 2, .ADD .a2 .a2 .a7), (0x6001082a#32, 2, .SW .a2 ⟨.sp, (.int64 96)⟩),
  (0x6001082c#32, 4, .MUL .a2 .s0 .s7), (0x60010830#32, 4, .MUL .a3 .s8 .t4),
  (0x60010834#32, 2, .ADD .a3 .a3 .a2), (0x60010836#32, 2, .SW .a3 ⟨.sp, (.int64 128)⟩),
  (0x60010838#32, 4, .SLTU .a2 .a3 .a2), (0x6001083c#32, 2, .LW .a1 ⟨.sp, (.int64 192)⟩),
  (0x6001083e#32, 2, .ADD .a1 .a1 .a2), (0x60010840#32, 2, .SW .a1 ⟨.sp, (.int64 192)⟩),
  (0x60010842#32, 4, .MUL .a7 .s5 .a5), (0x60010846#32, 2, .ADD .a3 .x0 .a6),
  (0x60010848#32, 4, .MUL .a2 .a6 .s10), (0x6001084c#32, 4, .ADD .t1 .a2 .a7),
  (0x60010850#32, 4, .SLTU .a2 .t1 .a2), (0x60010854#32, 2, .ADD .a2 .a2 .s3),
  (0x60010856#32, 2, .SW .a2 ⟨.sp, (.int64 92)⟩), (0x60010858#32, 2, .LW .a7 ⟨.sp, (.int64 140)⟩),
  (0x6001085a#32, 4, .MUL .a2 .a7 .s10), (0x6001085e#32, 4, .MUL .a6 .s5 .a6),
  (0x60010862#32, 2, .ADD .a6 .a6 .a2), (0x60010864#32, 4, .SLTU .a2 .a6 .a2),
  (0x60010868#32, 2, .ADD .a2 .a2 .s11), (0x6001086a#32, 2, .SW .a2 ⟨.sp, (.int64 84)⟩),
  (0x6001086c#32, 4, .MUL .a2 .s0 .t0), (0x60010870#32, 4, .MUL .s3 .s8 .s6),
  (0x60010874#32, 2, .ADD .s3 .s3 .a2), (0x60010876#32, 2, .SW .s3 ⟨.sp, (.int64 120)⟩),
  (0x60010878#32, 4, .SLTU .a2 .s3 .a2), (0x6001087c#32, 2, .LW .a4 ⟨.sp, (.int64 188)⟩),
  (0x6001087e#32, 2, .ADD .a2 .a2 .a4), (0x60010880#32, 2, .SW .a2 ⟨.sp, (.int64 116)⟩),
  (0x60010882#32, 4, .MUL .s8 .s8 .ra), (0x60010886#32, 4, .MUL .a2 .s0 .t4),
  (0x6001088a#32, 2, .ADD .s8 .s8 .a2), (0x6001088c#32, 2, .SW .s8 ⟨.sp, (.int64 124)⟩),
  (0x6001088e#32, 4, .SLTU .a2 .s8 .a2), (0x60010892#32, 2, .LW .a4 ⟨.sp, (.int64 176)⟩),
  (0x60010894#32, 2, .ADD .a2 .a2 .a4), (0x60010896#32, 2, .SW .a2 ⟨.sp, (.int64 176)⟩),
  (0x60010898#32, 4, .MUL .a5 .a3 .a3), (0x6001089c#32, 4, .MUL .a2 .s7 .s5),
  (0x600108a0#32, 4, .ADD .s3 .a2 .a5), (0x600108a4#32, 4, .SLTU .a2 .s3 .a2),
  (0x600108a8#32, 2, .LW .a3 ⟨.sp, (.int64 88)⟩), (0x600108aa#32, 2, .ADD .a2 .a2 .a3),
  (0x600108ac#32, 2, .SW .a2 ⟨.sp, (.int64 32)⟩), (0x600108ae#32, 4, .MUL .a2 .t0 .s5),
  (0x600108b2#32, 4, .MUL .a4 .s1 .a7), (0x600108b6#32, 2, .ADD .a4 .a4 .a2),
  (0x600108b8#32, 4, .SLTU .a2 .a4 .a2), (0x600108bc#32, 2, .LW .a5 ⟨.sp, (.int64 80)⟩),
  (0x600108be#32, 2, .ADD .a2 .a2 .a5), (0x600108c0#32, 2, .SW .a2 ⟨.sp, (.int64 28)⟩),
  (0x600108c2#32, 4, .MUL .a2 .s7 .a7), (0x600108c6#32, 4, .MUL .a3 .t0 .s1),
  (0x600108ca#32, 2, .ADD .a3 .a3 .a2), (0x600108cc#32, 4, .SLTU .s11 .a3 .a2),
  (0x600108d0#32, 2, .LW .a2 ⟨.sp, (.int64 76)⟩), (0x600108d2#32, 2, .ADD .a2 .a2 .s11),
  (0x600108d4#32, 2, .SW .a2 ⟨.sp, (.int64 24)⟩), (0x600108d6#32, 2, .ADD .a7 .x0 .s9),
  (0x600108d8#32, 4, .MUL .s9 .s9 .s1), (0x600108dc#32, 4, .MUL .a2 .s7 .t0),
  (0x600108e0#32, 2, .ADD .a1 .x0 .t0), (0x600108e2#32, 2, .ADD .a2 .a2 .s9),
  (0x600108e4#32, 4, .SLTU .s9 .a2 .s9), (0x600108e8#32, 2, .LW .a5 ⟨.sp, (.int64 68)⟩),
  (0x600108ea#32, 2, .ADD .a5 .a5 .s9), (0x600108ec#32, 2, .SW .a5 ⟨.sp, (.int64 20)⟩)
]

private noncomputable def tr_sq_4 : List (BitVec 32 × Nat × Operation) := [
  (0x600108ee#32, 4, .MUL .s4 .s0 .s5), (0x600108f2#32, 4, .MUL .s11 .t5 .s6),
  (0x600108f6#32, 4, .SLLI .t0 .s6 1), (0x600108fa#32, 4, .MULHU .a5 .a0 .t0),
  (0x600108fe#32, 2, .SW .a5 ⟨.sp, (.int64 160)⟩), (0x60010900#32, 4, .MUL .s0 .a0 .t0),
  (0x60010904#32, 2, .SW .s0 ⟨.sp, (.int64 204)⟩), (0x60010906#32, 2, .LW .s0 ⟨.sp, (.int64 64)⟩),
  (0x60010908#32, 4, .MUL .a5 .a0 .s0), (0x6001090c#32, 2, .SW .a5 ⟨.sp, (.int64 196)⟩),
  (0x6001090e#32, 4, .MULHU .a5 .a0 .s0), (0x60010912#32, 2, .SW .a5 ⟨.sp, (.int64 44)⟩),
  (0x60010914#32, 2, .ADD .t0 .x0 .a7), (0x60010916#32, 4, .MUL .a7 .s0 .a7),
  (0x6001091a#32, 4, .MUL .a5 .t0 .s10), (0x6001091e#32, 2, .SW .a5 ⟨.sp, (.int64 16)⟩),
  (0x60010920#32, 4, .MUL .t0 .a0 .s1), (0x60010924#32, 4, .MUL .t5 .a0 .s7),
  (0x60010928#32, 4, .MUL .s8 .a0 .t4), (0x6001092c#32, 4, .MUL .a5 .a0 .s2),
  (0x60010930#32, 2, .SW .a5 ⟨.sp, (.int64 80)⟩), (0x60010932#32, 4, .MULHU .a5 .a0 .s2),
  (0x60010936#32, 2, .SW .a5 ⟨.sp, (.int64 68)⟩), (0x60010938#32, 4, .MUL .s0 .a0 .t3),
  (0x6001093c#32, 2, .SW .s0 ⟨.sp, (.int64 200)⟩), (0x6001093e#32, 4, .MULHU .a0 .a0 .t3),
  (0x60010942#32, 2, .SW .a0 ⟨.sp, (.int64 140)⟩), (0x60010944#32, 4, .MUL .a5 .ra .s10),
  (0x60010948#32, 2, .SW .a5 ⟨.sp, (.int64 152)⟩), (0x6001094a#32, 4, .MULHU .a5 .ra .s10),
  (0x6001094e#32, 2, .SW .a5 ⟨.sp, (.int64 88)⟩), (0x60010950#32, 4, .MUL .ra .ra .s1),
  (0x60010954#32, 4, .MUL .s1 .s6 .s1), (0x60010958#32, 4, .MUL .s9 .t4 .s5),
  (0x6001095c#32, 4, .MUL .a0 .t4 .s7), (0x60010960#32, 2, .SW .a0 ⟨.sp, (.int64 12)⟩),
  (0x60010962#32, 4, .MUL .a0 .s6 .s7), (0x60010966#32, 4, .MUL .a5 .s6 .s10),
  (0x6001096a#32, 2, .SW .a5 ⟨.sp, (.int64 40)⟩), (0x6001096c#32, 4, .MULHU .a5 .s6 .s10),
  (0x60010970#32, 2, .SW .a5 ⟨.sp, (.int64 36)⟩), (0x60010972#32, 4, .MUL .s7 .s6 .s5),
  (0x60010976#32, 4, .MULHU .a5 .s2 .s5), (0x6001097a#32, 2, .SW .a5 ⟨.sp, (.int64 60)⟩),
  (0x6001097c#32, 4, .MUL .a5 .s2 .s5), (0x60010980#32, 2, .SW .a5 ⟨.sp, (.int64 56)⟩),
  (0x60010982#32, 4, .MUL .a5 .t3 .s5), (0x60010986#32, 2, .SW .a5 ⟨.sp, (.int64 76)⟩),
  (0x60010988#32, 4, .MULHU .a5 .t3 .s5), (0x6001098c#32, 2, .SW .a5 ⟨.sp, (.int64 64)⟩),
  (0x6001098e#32, 4, .MUL .a5 .t3 .s10), (0x60010992#32, 2, .SW .a5 ⟨.sp, (.int64 188)⟩),
  (0x60010994#32, 4, .MULHU .a5 .t3 .s10), (0x60010998#32, 2, .SW .a5 ⟨.sp, (.int64 48)⟩),
  (0x6001099a#32, 2, .LW .a5 ⟨.sp, (.int64 216)⟩), (0x6001099c#32, 4, .MUL .s0 .a5 .s10),
  (0x600109a0#32, 2, .SW .s0 ⟨.sp, (.int64 208)⟩), (0x600109a2#32, 4, .MULHU .a5 .a5 .s10),
  (0x600109a6#32, 2, .SW .a5 ⟨.sp, (.int64 52)⟩), (0x600109a8#32, 4, .MUL .t3 .a1 .s10),
  (0x600109ac#32, 4, .MUL .s0 .a1 .a1), (0x600109b0#32, 2, .ADD .s0 .s0 .s1),
  (0x600109b2#32, 4, .SLTU .s1 .s0 .s1), (0x600109b6#32, 2, .LW .s6 ⟨.sp, (.int64 112)⟩),
  (0x600109b8#32, 2, .ADD .s6 .s6 .s1), (0x600109ba#32, 4, .ADD .s1 .a0 .a7),
  (0x600109be#32, 4, .SLTU .a0 .s1 .a0), (0x600109c2#32, 2, .LW .s10 ⟨.sp, (.int64 108)⟩),
  (0x600109c4#32, 2, .ADD .s10 .s10 .a0), (0x600109c6#32, 2, .LW .a0 ⟨.sp, (.int64 72)⟩),
  (0x600109c8#32, 4, .ADD .t4 .a0 .s4), (0x600109cc#32, 4, .SLTU .s4 .t4 .a0),
  (0x600109d0#32, 2, .LW .a0 ⟨.sp, (.int64 104)⟩), (0x600109d2#32, 2, .ADD .a0 .a0 .s4),
  (0x600109d4#32, 2, .SW .a0 ⟨.sp, (.int64 108)⟩), (0x600109d6#32, 2, .ADD .t0 .t0 .t6),
  (0x600109d8#32, 4, .SLTU .a7 .t0 .t6), (0x600109dc#32, 2, .LW .a0 ⟨.sp, (.int64 100)⟩),
  (0x600109de#32, 2, .ADD .a0 .a0 .a7), (0x600109e0#32, 2, .SW .a0 ⟨.sp, (.int64 112)⟩),
  (0x600109e2#32, 2, .ADD .t5 .t5 .t2), (0x600109e4#32, 4, .SLTU .a0 .t5 .t2),
  (0x600109e8#32, 2, .LW .t2 ⟨.sp, (.int64 96)⟩), (0x600109ea#32, 2, .ADD .t2 .t2 .a0),
  (0x600109ec#32, 2, .ADD .s11 .s11 .t1), (0x600109ee#32, 4, .SLTU .a0 .s11 .t1),
  (0x600109f2#32, 2, .LW .t1 ⟨.sp, (.int64 92)⟩), (0x600109f4#32, 2, .ADD .t1 .t1 .a0),
  (0x600109f6#32, 2, .ADD .s8 .s8 .a6), (0x600109f8#32, 4, .SLTU .a0 .s8 .a6)
]

private noncomputable def tr_sq_5 : List (BitVec 32 × Nat × Operation) := [
  (0x600109fc#32, 2, .LW .a6 ⟨.sp, (.int64 84)⟩), (0x600109fe#32, 2, .ADD .a6 .a6 .a0),
  (0x60010a00#32, 4, .ADD .a7 .s3 .t3), (0x60010a04#32, 4, .SLTU .a1 .a7 .s3),
  (0x60010a08#32, 2, .LW .t6 ⟨.sp, (.int64 32)⟩), (0x60010a0a#32, 2, .ADD .t6 .t6 .a1),
  (0x60010a0c#32, 2, .LW .a5 ⟨.sp, (.int64 16)⟩), (0x60010a0e#32, 2, .ADD .a5 .a5 .a4),
  (0x60010a10#32, 4, .SLTU .a4 .a5 .a4), (0x60010a14#32, 2, .LW .a0 ⟨.sp, (.int64 28)⟩),
  (0x60010a16#32, 2, .ADD .a4 .a4 .a0), (0x60010a18#32, 2, .ADD .s9 .s9 .a3),
  (0x60010a1a#32, 4, .SLTU .a3 .s9 .a3), (0x60010a1e#32, 2, .LW .a0 ⟨.sp, (.int64 24)⟩),
  (0x60010a20#32, 2, .ADD .a3 .a3 .a0), (0x60010a22#32, 4, .ADD .s3 .a2 .s7),
  (0x60010a26#32, 4, .SLTU .a2 .s3 .a2), (0x60010a2a#32, 2, .LW .s2 ⟨.sp, (.int64 20)⟩),
  (0x60010a2c#32, 2, .ADD .s2 .s2 .a2), (0x60010a2e#32, 2, .LW .a1 ⟨.sp, (.int64 12)⟩),
  (0x60010a30#32, 2, .ADD .a1 .a1 .s0), (0x60010a32#32, 4, .SLTU .s0 .a1 .s0),
  (0x60010a36#32, 2, .ADD .s6 .s6 .s0), (0x60010a38#32, 4, .ADD .s0 .s1 .ra),
  (0x60010a3c#32, 4, .SLTU .s1 .s0 .s1), (0x60010a40#32, 4, .ADD .ra .s10 .s1),
  (0x60010a44#32, 2, .LW .s1 ⟨.sp, (.int64 132)⟩), (0x60010a46#32, 2, .SLLI .s1 .s1 1),
  (0x60010a48#32, 2, .LW .s10 ⟨.sp, (.int64 136)⟩), (0x60010a4a#32, 4, .SRLI .a2 .s10 31),
  (0x60010a4e#32, 2, .OR .a2 .a2 .s1), (0x60010a50#32, 2, .SW .a2 ⟨.sp, (.int64 132)⟩),
  (0x60010a52#32, 2, .SLLI .s10 .s10 1), (0x60010a54#32, 2, .ADD .s10 .s10 .t5),
  (0x60010a56#32, 2, .SW .s10 ⟨.sp, (.int64 216)⟩), (0x60010a58#32, 4, .SLTU .s1 .s10 .t5),
  (0x60010a5c#32, 2, .ADD .t2 .t2 .s1), (0x60010a5e#32, 2, .SW .t2 ⟨.sp, (.int64 104)⟩),
  (0x60010a60#32, 2, .LW .s1 ⟨.sp, (.int64 192)⟩), (0x60010a62#32, 2, .SLLI .s1 .s1 1),
  (0x60010a64#32, 2, .LW .s5 ⟨.sp, (.int64 128)⟩), (0x60010a66#32, 4, .SRLI .a2 .s5 31),
  (0x60010a6a#32, 2, .OR .a2 .a2 .s1), (0x60010a6c#32, 2, .SW .a2 ⟨.sp, (.int64 136)⟩),
  (0x60010a6e#32, 2, .LW .s7 ⟨.sp, (.int64 44)⟩), (0x60010a70#32, 2, .ADD .s7 .s7 .t1),
  (0x60010a72#32, 2, .LW .a0 ⟨.sp, (.int64 116)⟩), (0x60010a74#32, 2, .SLLI .a0 .a0 1),
  (0x60010a76#32, 2, .LW .a2 ⟨.sp, (.int64 120)⟩), (0x60010a78#32, 4, .SRLI .s1 .a2 31),
  (0x60010a7c#32, 2, .OR .a0 .a0 .s1), (0x60010a7e#32, 2, .SW .a0 ⟨.sp, (.int64 116)⟩),
  (0x60010a80#32, 2, .SLLI .a2 .a2 1), (0x60010a82#32, 2, .ADD .a2 .a2 .s8),
  (0x60010a84#32, 2, .SW .a2 ⟨.sp, (.int64 192)⟩), (0x60010a86#32, 4, .SLTU .a2 .a2 .s8),
  (0x60010a8a#32, 4, .ADD .s8 .a6 .a2), (0x60010a8e#32, 2, .LW .a2 ⟨.sp, (.int64 176)⟩),
  (0x60010a90#32, 2, .SLLI .a2 .a2 1), (0x60010a92#32, 2, .LW .a6 ⟨.sp, (.int64 124)⟩),
  (0x60010a94#32, 4, .SRLI .s1 .a6 31), (0x60010a98#32, 2, .OR .a2 .a2 .s1),
  (0x60010a9a#32, 2, .SW .a2 ⟨.sp, (.int64 120)⟩), (0x60010a9c#32, 2, .LW .a0 ⟨.sp, (.int64 160)⟩),
  (0x60010a9e#32, 2, .ADD .t6 .t6 .a0), (0x60010aa0#32, 2, .LW .a0 ⟨.sp, (.int64 68)⟩),
  (0x60010aa2#32, 2, .ADD .a0 .a0 .a4), (0x60010aa4#32, 2, .SW .a0 ⟨.sp, (.int64 160)⟩),
  (0x60010aa6#32, 2, .LW .a4 ⟨.sp, (.int64 80)⟩), (0x60010aa8#32, 2, .ADD .a4 .a4 .a5),
  (0x60010aaa#32, 4, .SLTU .a5 .a4 .a5), (0x60010aae#32, 2, .LW .t3 ⟨.sp, (.int64 148)⟩),
  (0x60010ab0#32, 2, .ADD .t3 .t3 .a5), (0x60010ab2#32, 2, .LW .s4 ⟨.sp, (.int64 36)⟩),
  (0x60010ab4#32, 2, .ADD .s4 .s4 .a3), (0x60010ab6#32, 2, .LW .a3 ⟨.sp, (.int64 40)⟩),
  (0x60010ab8#32, 2, .ADD .a3 .a3 .s9), (0x60010aba#32, 4, .SLTU .s1 .a3 .s9),
  (0x60010abe#32, 2, .LW .s9 ⟨.sp, (.int64 140)⟩), (0x60010ac0#32, 2, .ADD .s9 .s9 .s1),
  (0x60010ac2#32, 2, .LW .t5 ⟨.sp, (.int64 88)⟩), (0x60010ac4#32, 2, .ADD .t5 .t5 .s2),
  (0x60010ac6#32, 2, .LW .s1 ⟨.sp, (.int64 152)⟩), (0x60010ac8#32, 2, .ADD .s1 .s1 .s3),
  (0x60010aca#32, 4, .SLTU .a0 .s1 .s3), (0x60010ace#32, 2, .LW .s3 ⟨.sp, (.int64 144)⟩),
  (0x60010ad0#32, 2, .ADD .s3 .s3 .a0), (0x60010ad2#32, 2, .LW .a0 ⟨.sp, (.int64 60)⟩),
  (0x60010ad4#32, 2, .ADD .s6 .s6 .a0), (0x60010ad6#32, 2, .LW .a2 ⟨.sp, (.int64 56)⟩)
]

private noncomputable def tr_sq_6 : List (BitVec 32 × Nat × Operation) := [
  (0x60010ad8#32, 2, .ADD .a2 .a2 .a1), (0x60010ada#32, 4, .SLTU .a1 .a2 .a1),
  (0x60010ade#32, 2, .LW .t2 ⟨.sp, (.int64 48)⟩), (0x60010ae0#32, 2, .ADD .t2 .t2 .a1),
  (0x60010ae2#32, 2, .LW .a0 ⟨.sp, (.int64 64)⟩), (0x60010ae4#32, 2, .ADD .ra .ra .a0),
  (0x60010ae6#32, 2, .LW .a1 ⟨.sp, (.int64 76)⟩), (0x60010ae8#32, 2, .ADD .a1 .a1 .s0),
  (0x60010aea#32, 4, .SLTU .s0 .a1 .s0), (0x60010aee#32, 2, .LW .t1 ⟨.sp, (.int64 52)⟩),
  (0x60010af0#32, 2, .ADD .t1 .t1 .s0), (0x60010af2#32, 2, .LW .a0 ⟨.sp, (.int64 108)⟩),
  (0x60010af4#32, 2, .SLLI .a0 .a0 1), (0x60010af6#32, 4, .SRLI .s10 .t4 31),
  (0x60010afa#32, 4, .OR .s10 .a0 .s10), (0x60010afe#32, 2, .SLLI .t4 .t4 1),
  (0x60010b00#32, 2, .ADD .t4 .t4 .t0), (0x60010b02#32, 4, .SLTU .a5 .t4 .t0),
  (0x60010b06#32, 2, .LW .t0 ⟨.sp, (.int64 112)⟩), (0x60010b08#32, 2, .ADD .t0 .t0 .a5),
  (0x60010b0a#32, 2, .LW .a0 ⟨.sp, (.int64 132)⟩), (0x60010b0c#32, 2, .LW .a5 ⟨.sp, (.int64 104)⟩),
  (0x60010b0e#32, 2, .ADD .a0 .a0 .a5), (0x60010b10#32, 2, .SW .a0 ⟨.sp, (.int64 176)⟩),
  (0x60010b12#32, 2, .LW .a0 ⟨.sp, (.int64 196)⟩), (0x60010b14#32, 2, .ADD .a0 .a0 .s11),
  (0x60010b16#32, 4, .SLTU .s0 .a0 .s11), (0x60010b1a#32, 4, .ADD .s11 .s7 .s0),
  (0x60010b1e#32, 4, .SLLI .a5 .s5 1), (0x60010b22#32, 4, .ADD .s7 .a0 .a5),
  (0x60010b26#32, 4, .SLTU .a0 .s7 .a0), (0x60010b2a#32, 2, .LW .s5 ⟨.sp, (.int64 136)⟩),
  (0x60010b2c#32, 2, .ADD .s5 .s5 .a0), (0x60010b2e#32, 2, .LW .s2 ⟨.sp, (.int64 116)⟩),
  (0x60010b30#32, 2, .ADD .s2 .s2 .s8), (0x60010b32#32, 2, .LW .a5 ⟨.sp, (.int64 204)⟩),
  (0x60010b34#32, 2, .ADD .a5 .a5 .a7), (0x60010b36#32, 4, .SLTU .s0 .a5 .a7),
  (0x60010b3a#32, 2, .ADD .t6 .t6 .s0), (0x60010b3c#32, 4, .SLLI .s0 .a6 1),
  (0x60010b40#32, 4, .ADD .a6 .a5 .s0), (0x60010b44#32, 4, .SLTU .a5 .a6 .a5),
  (0x60010b48#32, 2, .LW .a0 ⟨.sp, (.int64 120)⟩), (0x60010b4a#32, 2, .ADD .a5 .a5 .a0),
  (0x60010b4c#32, 2, .LW .a0 ⟨.sp, (.int64 160)⟩), (0x60010b4e#32, 2, .ADD .t3 .t3 .a0),
  (0x60010b50#32, 2, .ADD .s4 .s4 .s9), (0x60010b52#32, 2, .LW .s0 ⟨.sp, (.int64 200)⟩),
  (0x60010b54#32, 2, .ADD .s0 .s0 .a3), (0x60010b56#32, 4, .SLTU .a3 .s0 .a3),
  (0x60010b5a#32, 2, .LW .s8 ⟨.sp, (.int64 164)⟩), (0x60010b5c#32, 2, .ADD .s8 .s8 .a3),
  (0x60010b5e#32, 2, .ADD .t5 .t5 .s3), (0x60010b60#32, 2, .ADD .t2 .t2 .s6),
  (0x60010b62#32, 2, .LW .a3 ⟨.sp, (.int64 188)⟩), (0x60010b64#32, 2, .ADD .a3 .a3 .a2),
  (0x60010b66#32, 4, .SLTU .a2 .a3 .a2), (0x60010b6a#32, 2, .LW .a0 ⟨.sp, (.int64 156)⟩),
  (0x60010b6c#32, 2, .ADD .a2 .a2 .a0), (0x60010b6e#32, 2, .ADD .t1 .t1 .ra),
  (0x60010b70#32, 4, .ADD .a7 .t0 .s10), (0x60010b74#32, 2, .ADD .s11 .s11 .s5),
  (0x60010b76#32, 2, .ADD .t6 .t6 .a5), (0x60010b78#32, 2, .LW .a5 ⟨.sp, (.int64 180)⟩),
  (0x60010b7a#32, 2, .SLLI .a5 .a5 1), (0x60010b7c#32, 2, .ADD .a5 .a5 .a4),
  (0x60010b7e#32, 4, .SLTU .a4 .a5 .a4), (0x60010b82#32, 2, .ADD .t3 .t3 .a4),
  (0x60010b84#32, 2, .ADD .s4 .s4 .s8), (0x60010b86#32, 2, .LW .a4 ⟨.sp, (.int64 168)⟩),
  (0x60010b88#32, 2, .SLLI .a4 .a4 1), (0x60010b8a#32, 2, .ADD .a4 .a4 .s1),
  (0x60010b8c#32, 4, .SLTU .s1 .a4 .s1), (0x60010b90#32, 2, .ADD .t5 .t5 .s1),
  (0x60010b92#32, 2, .ADD .a2 .a2 .t2), (0x60010b94#32, 2, .LW .s1 ⟨.sp, (.int64 208)⟩),
  (0x60010b96#32, 2, .ADD .s1 .s1 .a1), (0x60010b98#32, 4, .SLTU .a1 .s1 .a1),
  (0x60010b9c#32, 2, .ADD .t1 .t1 .a1), (0x60010b9e#32, 2, .LW .a0 ⟨.sp, (.int64 184)⟩),
  (0x60010ba0#32, 2, .SLLI .a0 .a0 1), (0x60010ba2#32, 2, .ADD .a0 .a0 .s0),
  (0x60010ba4#32, 4, .SLTU .s0 .a0 .s0), (0x60010ba8#32, 2, .ADD .s0 .s0 .s4),
  (0x60010baa#32, 2, .LW .a1 ⟨.sp, (.int64 172)⟩), (0x60010bac#32, 2, .SLLI .a1 .a1 1),
  (0x60010bae#32, 2, .ADD .a1 .a1 .a3), (0x60010bb0#32, 4, .SLTU .a3 .a1 .a3),
  (0x60010bb4#32, 4, .ADD .t0 .a2 .a3), (0x60010bb8#32, 2, .LW .a3 ⟨.sp, (.int64 212)⟩)
]

private noncomputable def tr_sq_7 : List (BitVec 32 × Nat × Operation) := [
  (0x60010bba#32, 4, .SW .t4 ⟨.a3, (.int64 0)⟩), (0x60010bbe#32, 4, .SW .a7 ⟨.a3, (.int64 4)⟩),
  (0x60010bc2#32, 2, .LW .a2 ⟨.sp, (.int64 216)⟩), (0x60010bc4#32, 2, .SW .a2 ⟨.a3, (.int64 8)⟩),
  (0x60010bc6#32, 2, .LW .a2 ⟨.sp, (.int64 176)⟩), (0x60010bc8#32, 2, .SW .a2 ⟨.a3, (.int64 12)⟩),
  (0x60010bca#32, 4, .SW .s7 ⟨.a3, (.int64 16)⟩), (0x60010bce#32, 4, .SW .s11 ⟨.a3, (.int64 20)⟩),
  (0x60010bd2#32, 2, .LW .a2 ⟨.sp, (.int64 192)⟩), (0x60010bd4#32, 2, .SW .a2 ⟨.a3, (.int64 24)⟩),
  (0x60010bd6#32, 4, .SW .s2 ⟨.a3, (.int64 28)⟩), (0x60010bda#32, 4, .SW .a6 ⟨.a3, (.int64 32)⟩),
  (0x60010bde#32, 4, .SW .t6 ⟨.a3, (.int64 36)⟩), (0x60010be2#32, 2, .SW .a5 ⟨.a3, (.int64 40)⟩),
  (0x60010be4#32, 4, .SW .t3 ⟨.a3, (.int64 44)⟩), (0x60010be8#32, 2, .SW .a0 ⟨.a3, (.int64 48)⟩),
  (0x60010bea#32, 2, .SW .s0 ⟨.a3, (.int64 52)⟩), (0x60010bec#32, 2, .SW .a4 ⟨.a3, (.int64 56)⟩),
  (0x60010bee#32, 4, .SW .t5 ⟨.a3, (.int64 60)⟩), (0x60010bf2#32, 2, .SW .a1 ⟨.a3, (.int64 64)⟩),
  (0x60010bf4#32, 4, .SW .t0 ⟨.a3, (.int64 68)⟩), (0x60010bf8#32, 2, .SW .s1 ⟨.a3, (.int64 72)⟩),
  (0x60010bfa#32, 4, .SW .t1 ⟨.a3, (.int64 76)⟩), (0x60010bfe#32, 4, .LW .ra ⟨.sp, (.int64 268)⟩),
  (0x60010c02#32, 4, .LW .s0 ⟨.sp, (.int64 264)⟩), (0x60010c06#32, 4, .LW .s1 ⟨.sp, (.int64 260)⟩),
  (0x60010c0a#32, 4, .LW .s2 ⟨.sp, (.int64 256)⟩), (0x60010c0e#32, 2, .LW .s3 ⟨.sp, (.int64 252)⟩),
  (0x60010c10#32, 2, .LW .s4 ⟨.sp, (.int64 248)⟩), (0x60010c12#32, 2, .LW .s5 ⟨.sp, (.int64 244)⟩),
  (0x60010c14#32, 2, .LW .s6 ⟨.sp, (.int64 240)⟩), (0x60010c16#32, 2, .LW .s7 ⟨.sp, (.int64 236)⟩),
  (0x60010c18#32, 2, .LW .s8 ⟨.sp, (.int64 232)⟩), (0x60010c1a#32, 2, .LW .s9 ⟨.sp, (.int64 228)⟩),
  (0x60010c1c#32, 2, .LW .s10 ⟨.sp, (.int64 224)⟩),
  (0x60010c1e#32, 2, .LW .s11 ⟨.sp, (.int64 220)⟩), (0x60010c20#32, 2, .ADDI .sp .sp (.int64 272))
]

private theorem chk_sq_1 : boot0CheckTrace tr_sq_1 := by decide
private theorem chk_sq_2 : boot0CheckTrace tr_sq_2 := by decide
private theorem chk_sq_3 : boot0CheckTrace tr_sq_3 := by decide
private theorem chk_sq_4 : boot0CheckTrace tr_sq_4 := by decide
private theorem chk_sq_5 : boot0CheckTrace tr_sq_5 := by decide
private theorem chk_sq_6 : boot0CheckTrace tr_sq_6 := by decide
private theorem chk_sq_7 : boot0CheckTrace tr_sq_7 := by decide

private theorem boot0_sq_ret :
    boot0FetchDecode 0x6001_0c22#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private noncomputable def runSqA (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_sq_1 cs0 with
  | none => none
  | some cs1 =>
    match cryptoSymTraceV2 tr_sq_2 cs1 with
    | none => none
    | some cs2 =>
      match cryptoSymTraceV2 tr_sq_3 cs2 with
      | none => none
      | some cs3 =>
        match cryptoSymTraceV2 tr_sq_4 cs3 with
        | none => none
        | some cs4 =>
          match cryptoSymTraceV2 tr_sq_5 cs4 with
          | none => none
          | some cs5 => cryptoSymTraceV2 tr_sq_6 cs5

private theorem runSqA_sound (env : MmioEnv 32) (cs0 cs6 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32)
    (hMatch : cs0.Matches frame st0) (hRun : runSqA cs0 = some cs6) :
    ∃ st6 : MmioState 32,
      Boot0Steps env 541 st0 st6 ∧ st6.mmioLog = st0.mmioLog ∧ cs6.Matches frame st6 := by
  unfold runSqA at hRun
  cases h1 : cryptoSymTraceV2 tr_sq_1 cs0 with
  | none => rw [h1] at hRun; cases hRun
  | some cs1 =>
    rw [h1] at hRun; dsimp only at hRun
    cases h2 : cryptoSymTraceV2 tr_sq_2 cs1 with
    | none => rw [h2] at hRun; cases hRun
    | some cs2 =>
      rw [h2] at hRun; dsimp only at hRun
      cases h3 : cryptoSymTraceV2 tr_sq_3 cs2 with
      | none => rw [h3] at hRun; cases hRun
      | some cs3 =>
        rw [h3] at hRun; dsimp only at hRun
        cases h4 : cryptoSymTraceV2 tr_sq_4 cs3 with
        | none => rw [h4] at hRun; cases hRun
        | some cs4 =>
          rw [h4] at hRun; dsimp only at hRun
          cases h5 : cryptoSymTraceV2 tr_sq_5 cs4 with
          | none => rw [h5] at hRun; cases hRun
          | some cs5 =>
            rw [h5] at hRun; dsimp only at hRun
            obtain ⟨st1, hB1, hL1, hM1⟩ := cryptoSymTraceV2_sound env tr_sq_1 chk_sq_1 hMatch h1
            obtain ⟨st2, hB2, hL2, hM2⟩ := cryptoSymTraceV2_sound env tr_sq_2 chk_sq_2 hM1 h2
            obtain ⟨st3, hB3, hL3, hM3⟩ := cryptoSymTraceV2_sound env tr_sq_3 chk_sq_3 hM2 h3
            obtain ⟨st4, hB4, hL4, hM4⟩ := cryptoSymTraceV2_sound env tr_sq_4 chk_sq_4 hM3 h4
            obtain ⟨st5, hB5, hL5, hM5⟩ := cryptoSymTraceV2_sound env tr_sq_5 chk_sq_5 hM4 h5
            obtain ⟨st6, hB6, hL6, hM6⟩ := cryptoSymTraceV2_sound env tr_sq_6 chk_sq_6 hM5 hRun
            exact ⟨st6, ((((hB1.trans hB2).trans hB3).trans hB4).trans hB5).trans hB6,
              by rw [hL6, hL5, hL4, hL3, hL2, hL1], hM6⟩

private theorem regs_withSet_a3_eq {α : Type} (cr : CryptoRegsV2) (v : RVal)
    (k : CryptoRegsV2 → α) : cr.withSet .a3 v k = k (cr.set .a3 v) := by
  cases cr with
  | mk lo hi =>
    cases lo with
    | mk q0 q1 q2 q3 =>
      cases q3; rfl

private noncomputable def runSq7 {α : Type} (pOut : BitVec 32) (summary : CryptoSymStateV2 → α)
    (cs0 : CryptoSymStateV2) : Option (BitVec 32 × BitVec 32 × α) :=
  match runSqA cs0 with
  | none => none
  | some ⟨pc6, regs6, mem6⟩ =>
    regs6.withSet .a3 (.ptr 1 pOut 0#32) fun regs6b =>
      match cryptoSymTraceV2 tr_sq_7 ⟨pc6, regs6b, mem6⟩ with
      | none => none
      | some cs7 => some ((regs6.get .a3).eval, mem6.baseOf 1, summary cs7)

private theorem runSq7_sound {α : Type} (env : MmioEnv 32) (pOut : BitVec 32)
    (cs0 : CryptoSymStateV2) (frame : Mem 32 → Prop) (st0 : MmioState 32)
    (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0)
    (hRun : runSq7 pOut summary cs0 = some (pOut + 0#32, pOut, exp)) :
    ∃ (cs7 : CryptoSymStateV2) (st7 : MmioState 32),
      Boot0Steps env 578 st0 st7 ∧ st7.mmioLog = st0.mmioLog ∧
      cs7.Matches frame st7 ∧ summary cs7 = exp := by
  unfold runSq7 at hRun
  cases hA : runSqA cs0 with
  | none => rw [hA] at hRun; cases hRun
  | some cs6 =>
    cases cs6 with
    | mk pc6 regs6 mem6 =>
      rw [hA] at hRun; dsimp only at hRun
      rw [regs_withSet_a3_eq] at hRun
      cases h7 : cryptoSymTraceV2 tr_sq_7 ⟨pc6, regs6.set .a3 (.ptr 1 pOut 0#32), mem6⟩ with
      | none => rw [h7] at hRun; cases hRun
      | some cs7 =>
        rw [h7] at hRun; dsimp only at hRun
        injection hRun with hTup
        have hA3v : (regs6.get .a3).eval = pOut + 0#32 := congrArg Prod.fst hTup
        have hB1v : mem6.baseOf 1 = pOut := congrArg (fun x => x.2.1) hTup
        have hSum : summary cs7 = exp := congrArg (fun x => x.2.2) hTup
        obtain ⟨st6, hBA, hLogA, ⟨hPc6, hRegs6, hMem6⟩⟩ :=
          runSqA_sound env cs0 ⟨pc6, regs6, mem6⟩ frame st0 hMatch hA
        have hRetag : (CryptoSymStateV2.mk pc6 (regs6.set .a3 (.ptr 1 pOut 0#32))
            mem6).Matches frame st6 := by
          refine ⟨hPc6, ?_, hMem6⟩
          have hSet := CryptoRegsV2.set_agrees hRegs6 .a3 (.ptr 1 pOut 0#32) hB1v.symm
          have hRfEq : st6.mach.data.regs.set .a3 (RVal.ptr 1 pOut 0#32).eval =
              st6.mach.data.regs := by
            apply RegFile.ext; intro r'
            rw [RegFile.get_set]
            by_cases hr : Reg.a3 = r'
            · subst hr
              have hne : Reg.a3 ≠ .x0 := by decide
              split
              · rw [(hRegs6 .a3).1, hA3v]; rfl
              · rename_i hnc; exact absurd ⟨rfl, hne⟩ hnc
            · split
              · rename_i hc; exact absurd hc.1 hr
              · rfl
          rwa [hRfEq] at hSet
        obtain ⟨st7, hB7, hLog7, hM7⟩ := cryptoSymTraceV2_sound env tr_sq_7 chk_sq_7 hRetag h7
        exact ⟨cs7, st7, hBA.trans hB7, hLog7.trans hLogA, hM7, hSum⟩

private structure SqCal12 where
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32

private structure SqLimbs10 where
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  w8 : BitVec 32
  w9 : BitVec 32

private structure SqCkpt where
  pc : BitVec 32
  sp : BitVec 32
  ra : BitVec 32
  cal : SqCal12
  outLo : SqLimbs10
  outHi : SqLimbs10
  r0Base : BitVec 32
  r0Sz : Nat
  r0Depth : Nat
  r1Base : BitVec 32
  r1Sz : Nat
  r1IsWord : Bool
  r2 : CryptoRegionV2
  r3 : CryptoRegionV2
  r4 : CryptoRegionV2
  r5 : CryptoRegionV2

private noncomputable def sqExpPair (inW : Nat → BitVec 32) : SqLimbs10 × SqLimbs10 :=
  let e0 : BitVec 32 := ((inW 5) * 19#32)
  let e1 : BitVec 32 := (0#32 + (inW 5))
  let e2 : BitVec 32 := (0#32 + e1)
  let e3 : BitVec 32 := ((inW 7) * 19#32)
  let e4 : BitVec 32 := ((inW 3) <<< 1)
  let e5 : BitVec 32 := (e3 * e4)
  let e6 : BitVec 32 := ((e0 * e2) + e5)
  let e7 : BitVec 32 := ((inW 9) * 19#32)
  let e8 : BitVec 32 := ((inW 1) <<< 1)
  let e9 : BitVec 32 := (e6 + (e7 * e8))
  let e10 : BitVec 32 := ((inW 8) * 19#32)
  let e11 : BitVec 32 := ((inW 2) <<< 1)
  let e12 : BitVec 32 := ((inW 6) * 19#32)
  let e13 : BitVec 32 := ((inW 4) <<< 1)
  let e14 : BitVec 32 := (e12 * e13)
  let e15 : BitVec 32 := (e14 + ((inW 0) * (inW 0)))
  let e16 : BitVec 32 := ((e10 * e11) + e15)
  let e17 : BitVec 32 := ((e9 <<< 1) + e16)
  let e18 : BitVec 32 := (e7 * (inW 2))
  let e19 : BitVec 32 := ((e3 * (inW 4)) + e18)
  let e20 : BitVec 32 := (0#32 + e12)
  let e21 : BitVec 32 := ((inW 5) <<< 1)
  let e22 : BitVec 32 := (0#32 + e21)
  let e23 : BitVec 32 := (0#32 + e22)
  let e24 : BitVec 32 := (e20 * e23)
  let e25 : BitVec 32 := ((inW 0) <<< 1)
  let e26 : BitVec 32 := (e24 + (e25 * (inW 1)))
  let e27 : BitVec 32 := ((e10 * e4) + e26)
  let e28 : BitVec 32 := ((e19 <<< 1) + e27)
  let e29 : BitVec 32 := ((inW 2) * e25)
  let e30 : BitVec 32 := (e29 + (e8 * (inW 1)))
  let e31 : BitVec 32 := (((0#32 + e20) * (inW 6)) + e30)
  let e32 : BitVec 32 := ((e10 * e13) + e31)
  let e33 : BitVec 32 := (0#32 + e23)
  let e34 : BitVec 32 := (e7 * e4)
  let e35 : BitVec 32 := ((e3 * e33) + e34)
  let e36 : BitVec 32 := (e32 + (e35 <<< 1))
  let e37 : BitVec 32 := (e7 * (inW 4))
  let e38 : BitVec 32 := ((e3 * (inW 6)) + e37)
  let e39 : BitVec 32 := ((inW 3) * e25)
  let e40 : BitVec 32 := ((e8 * (inW 2)) + e39)
  let e41 : BitVec 32 := ((e10 * e33) + e40)
  let e42 : BitVec 32 := ((e38 <<< 1) + e41)
  let e43 : BitVec 32 := ((inW 6) <<< 1)
  let e44 : BitVec 32 := (e4 * e8)
  let e45 : BitVec 32 := (0#32 + (inW 2))
  let e46 : BitVec 32 := (e44 + (e45 * e45))
  let e47 : BitVec 32 := (0#32 + (inW 4))
  let e48 : BitVec 32 := (e46 + (e47 * e25))
  let e49 : BitVec 32 := ((e10 * e43) + e48)
  let e50 : BitVec 32 := (0#32 + (inW 7))
  let e51 : BitVec 32 := (e7 * e33)
  let e52 : BitVec 32 := ((e3 * e50) + e51)
  let e53 : BitVec 32 := (e49 + (e52 <<< 1))
  let e54 : BitVec 32 := ((inW 6) * e7)
  let e55 : BitVec 32 := ((inW 7) <<< 1)
  let e56 : BitVec 32 := (0#32 + e2)
  let e57 : BitVec 32 := ((inW 4) * e8)
  let e58 : BitVec 32 := ((e11 * (inW 3)) + e57)
  let e59 : BitVec 32 := (((0#32 + e56) * e25) + e58)
  let e60 : BitVec 32 := ((e10 * e55) + e59)
  let e61 : BitVec 32 := ((e54 <<< 1) + e60)
  let e62 : BitVec 32 := (e55 * e7)
  let e63 : BitVec 32 := (e4 * (inW 3))
  let e64 : BitVec 32 := (((inW 4) * e11) + e63)
  let e65 : BitVec 32 := ((e33 * e8) + e64)
  let e66 : BitVec 32 := (((inW 6) * e25) + e65)
  let e67 : BitVec 32 := ((e10 * (inW 8)) + e66)
  let e68 : BitVec 32 := ((e62 <<< 1) + e67)
  let e69 : BitVec 32 := ((inW 8) * e7)
  let e70 : BitVec 32 := (e2 * e11)
  let e71 : BitVec 32 := ((e4 * (inW 4)) + e70)
  let e72 : BitVec 32 := (e71 + ((inW 6) * e8))
  let e73 : BitVec 32 := ((e50 * e25) + e72)
  let e74 : BitVec 32 := ((e69 <<< 1) + e73)
  let e75 : BitVec 32 := ((inW 9) * e7)
  let e76 : BitVec 32 := ((inW 6) * e11)
  let e77 : BitVec 32 := ((e47 * e47) + e76)
  let e78 : BitVec 32 := ((e33 * e4) + e77)
  let e79 : BitVec 32 := ((e55 * e8) + e78)
  let e80 : BitVec 32 := (((inW 8) * e25) + e79)
  let e81 : BitVec 32 := ((e75 <<< 1) + e80)
  let e82 : BitVec 32 := ((inW 6) * e4)
  let e83 : BitVec 32 := (e82 + (e13 * e56))
  let e84 : BitVec 32 := (e83 + (e50 * e11))
  let e85 : BitVec 32 := (((inW 8) * e8) + e84)
  let e86 : BitVec 32 := (((inW 9) * e25) + e85)
  ({
     w0 := e17,
     w1 := e28,
     w2 := e36,
     w3 := e42,
     w4 := e53,
     w5 := e61,
     w6 := e68,
     w7 := e74,
     w8 := e81,
     w9 := e86
   }, {
     w0 :=  (((((if (e15).ult e14 then 1#32 else 0#32) + ((rvMulhu e10 e11) + ((rvMulhu e12 e13) +
       (rvMulhu (inW 0) (inW 0))))) + (if (e16).ult e15 then 1#32 else 0#32)) + (if (e17).ult e16
       then 1#32 else 0#32)) + (((((if (e6).ult e5 then 1#32 else 0#32) + (((rvMulhu e0 (inW 5)) +
       (rvMulhu e3 e4)) + (rvMulhu e7 e8))) + (if (e9).ult e6 then 1#32 else 0#32)) <<< 1) |||
       ((e9).ushiftRight 31))),
     w1 :=  ((((e19).ushiftRight 31) ||| (((if (e19).ult e18 then 1#32 else 0#32) + ((rvMulhu e7
       (inW 2)) + (rvMulhu e3 (inW 4)))) <<< 1)) + ((((if (e26).ult e24 then 1#32 else 0#32) +
       (((rvMulhu e25 (inW 1)) + (rvMulhu e12 e21)) + (rvMulhu e10 e4))) + (if (e27).ult e26 then
       1#32 else 0#32)) + (if (e28).ult e27 then 1#32 else 0#32))),
     w2 :=  ((((rvMulhu e10 e13) + (((if (e30).ult e29 then 1#32 else 0#32) + (((rvMulhu e8 (0#32 +
       (inW 1))) + (rvMulhu (inW 2) e25)) + (rvMulhu e12 (inW 6)))) + (if (e31).ult e30 then 1#32
       else 0#32))) + (if (e32).ult e31 then 1#32 else 0#32)) + ((((e35).ushiftRight 31) |||
       ((((rvMulhu e3 e21) + (rvMulhu e7 e4)) + (if (e35).ult e34 then 1#32 else 0#32)) <<< 1)) +
       (if (e36).ult e32 then 1#32 else 0#32))),
     w3 :=  (((((if (e38).ult e37 then 1#32 else 0#32) + ((rvMulhu e7 (inW 4)) + (rvMulhu e3 (inW
       6)))) <<< 1) ||| ((e38).ushiftRight 31)) + ((((if (e40).ult e39 then 1#32 else 0#32) +
       (((rvMulhu e8 (inW 2)) + (rvMulhu (inW 3) e25)) + (rvMulhu e10 e21))) + (if (e41).ult e40
       then 1#32 else 0#32)) + (if (e42).ult e41 then 1#32 else 0#32))),
     w4 :=  ((((((if (e46).ult e44 then 1#32 else 0#32) + (((rvMulhu e4 e8) + (rvMulhu (inW 2) (inW
       2))) + (rvMulhu (inW 4) e25))) + (if (e48).ult e46 then 1#32 else 0#32)) + (rvMulhu e10 e43))
       + (if (e49).ult e48 then 1#32 else 0#32)) + ((if (e53).ult e49 then 1#32 else 0#32) + ((((if
       (e52).ult e51 then 1#32 else 0#32) + ((rvMulhu e7 e21) + (rvMulhu e3 (inW 7)))) <<< 1) |||
       ((e52).ushiftRight 31)))),
     w5 :=  ((((((rvMulhu (inW 6) e7) <<< 1) ||| ((e54).ushiftRight 31)) + (if (e60).ult e59 then
       1#32 else 0#32)) + ((rvMulhu e10 e55) + ((if (e59).ult e58 then 1#32 else 0#32) + ((if
       (e58).ult e57 then 1#32 else 0#32) + ((rvMulhu e1 e25) + ((rvMulhu (inW 4) e8) + (rvMulhu e11
       (inW 3)))))))) + (if (e61).ult e60 then 1#32 else 0#32)),
     w6 :=  ((if (e68).ult e67 then 1#32 else 0#32) + ((((rvMulhu (inW 6) e25) + ((if (e65).ult e64
       then 1#32 else 0#32) + (((rvMulhu e21 e8) + ((rvMulhu e4 (inW 3)) + (rvMulhu (inW 4) e11))) +
       (if (e64).ult e63 then 1#32 else 0#32)))) + ((rvMulhu e10 (inW 8)) + (if (e66).ult e65 then
       1#32 else 0#32))) + ((((rvMulhu e55 e7) <<< 1) ||| ((e62).ushiftRight 31)) + (if (e67).ult
       e66 then 1#32 else 0#32)))),
     w7 :=  ((((rvMulhu e50 e25) + ((((rvMulhu (inW 6) e8) + ((rvMulhu (inW 5) e11) + (rvMulhu e4
       (inW 4)))) + (if (e71).ult e70 then 1#32 else 0#32)) + (if (e72).ult e71 then 1#32 else
       0#32))) + ((((rvMulhu (inW 8) e7) <<< 1) ||| ((e69).ushiftRight 31)) + (if (e73).ult e72 then
       1#32 else 0#32))) + (if (e74).ult e73 then 1#32 else 0#32)),
     w8 :=  ((((if (e80).ult e79 then 1#32 else 0#32) + (((rvMulhu (inW 9) e7) <<< 1) |||
       ((e75).ushiftRight 31))) + (((rvMulhu (inW 8) e25) + (if (e79).ult e78 then 1#32 else 0#32))
       + (((((rvMulhu e22 e4) + ((rvMulhu (inW 6) e11) + (rvMulhu (inW 4) (inW 4)))) + (if (e77).ult
       e76 then 1#32 else 0#32)) + (if (e78).ult e77 then 1#32 else 0#32)) + (rvMulhu e55 e8)))) +
       (if (e81).ult e80 then 1#32 else 0#32)),
     w9 :=  ((((rvMulhu (inW 9) e25) + (if (e85).ult e84 then 1#32 else 0#32)) + (((((rvMulhu e50
       e11) + ((rvMulhu e13 (inW 5)) + (rvMulhu (inW 6) e4))) + (if (e83).ult e82 then 1#32 else
       0#32)) + (if (e84).ult e83 then 1#32 else 0#32)) + (rvMulhu (inW 8) e8))) + (if (e86).ult e85
       then 1#32 else 0#32))
   })

private theorem sq_limb_collapse (inW : Nat → BitVec 32) :
    let a : Fin 10 → BitVec 32 := fun i => inW i.val
    let p := sqExpPair inW
    p.1.w0 = u64Lo (dalekSqInternalSpec a ⟨0, by decide⟩) ∧
    p.2.w0 = u64Hi (dalekSqInternalSpec a ⟨0, by decide⟩) ∧
    p.1.w1 = u64Lo (dalekSqInternalSpec a ⟨1, by decide⟩) ∧
    p.2.w1 = u64Hi (dalekSqInternalSpec a ⟨1, by decide⟩) ∧
    p.1.w2 = u64Lo (dalekSqInternalSpec a ⟨2, by decide⟩) ∧
    p.2.w2 = u64Hi (dalekSqInternalSpec a ⟨2, by decide⟩) ∧
    p.1.w3 = u64Lo (dalekSqInternalSpec a ⟨3, by decide⟩) ∧
    p.2.w3 = u64Hi (dalekSqInternalSpec a ⟨3, by decide⟩) ∧
    p.1.w4 = u64Lo (dalekSqInternalSpec a ⟨4, by decide⟩) ∧
    p.2.w4 = u64Hi (dalekSqInternalSpec a ⟨4, by decide⟩) ∧
    p.1.w5 = u64Lo (dalekSqInternalSpec a ⟨5, by decide⟩) ∧
    p.2.w5 = u64Hi (dalekSqInternalSpec a ⟨5, by decide⟩) ∧
    p.1.w6 = u64Lo (dalekSqInternalSpec a ⟨6, by decide⟩) ∧
    p.2.w6 = u64Hi (dalekSqInternalSpec a ⟨6, by decide⟩) ∧
    p.1.w7 = u64Lo (dalekSqInternalSpec a ⟨7, by decide⟩) ∧
    p.2.w7 = u64Hi (dalekSqInternalSpec a ⟨7, by decide⟩) ∧
    p.1.w8 = u64Lo (dalekSqInternalSpec a ⟨8, by decide⟩) ∧
    p.2.w8 = u64Hi (dalekSqInternalSpec a ⟨8, by decide⟩) ∧
    p.1.w9 = u64Lo (dalekSqInternalSpec a ⟨9, by decide⟩) ∧
    p.2.w9 = u64Hi (dalekSqInternalSpec a ⟨9, by decide⟩) := by
  dsimp only [sqExpPair, dalekSqInternalSpec]
  simp only [BitVec.zero_add]
  have hml : ∀ x y : BitVec 32, x * y = u64Lo (x.zeroExtend 64 * y.zeroExtend 64) :=
    fun x y => u32_mul_lo x y
  have hmh : ∀ x y : BitVec 32, rvMulhu x y = u64Hi (x.zeroExtend 64 * y.zeroExtend 64) :=
    fun x y => u32_mul_hi x y
  have hal : ∀ x y : BitVec 64, u64Lo x + u64Lo y = u64Lo (x + y) :=
    fun x y => u64_add_lo_v2 x y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (simp only [hml, hal, u64_shl1_lo]; done)
    | (simp only [hml, hmh, hal, u64_shl1_lo, u64_carry_l, u64_carry_r,
                  u64_sum2_hi_a, u64_sum2_hi_b, u64_sum3_hi_a, u64_shl1_hi, u64_shl1_hi_comm];
       try (simp only [bv32_sub_add_assoc, bv32_add_sub_assoc, bv32_sub_sub_add];
            apply bv32_sub_eq_of_eq_add; ac_rfl))

/-! ## 4. Headline Machine-Code Theorems (`square_internal` & Composed `square`) -/

/-- **Universal 579-Step Machine-Code Correctness of `FieldElement2625::square_internal`
(`0x6001_05d2`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`, for ANY valid 272-byte (`68`-word) stack,
80-byte (`20`-word) 64-bit output buffer, and 40-byte (`10`-word) input buffer with
`∀ i < 10, (inW i).toNat < 2 ^ 27`, executes all `579` strictly branchless RV32IMAC instructions
with ZERO MMIO events, restores `sp` and all 12 callee-saved registers `s0..s11`, writes the exact
10 64-bit limbs `dalekSqInternalSpec (fun i => inW i.val)`, and satisfies
`fe2625Val64 L % p25519 = (fe2625Val a * fe2625Val a) % p25519`! -/
theorem bao1xBoot0_fe2625_square_internal_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6001_05d2#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 272#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut)
    (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 68 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 20 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hBnd : ∀ i < 10, (inW i).toNat < 2 ^ 27)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 68 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 20 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) :
    let a : Fin 10 → BitVec 32 := fun i => inW i.val
    let L : Fin 10 → BitVec 64 := dalekSqInternalSpec a
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 579 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 272#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 68 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 20 outW).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW (2 * i.val) = u64Lo (L i)) ∧
      (∀ i : Fin 10, outW (2 * i.val + 1) = u64Hi (L i)) ∧
      (∀ i : Fin 10, (L i).toNat < 2 ^ 63) ∧
      fe2625Val64 L % p25519 = (fe2625Val a * fe2625Val a) % p25519 := by
  let t0 := WordTree4.ofFn 4 stackW
  let m0 : CryptoMemV2 :=
    ⟨.wordTree spBase 4 68 t0, .word pOut 20 outInit, .word pIn 10 inW, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 spBase 272#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32),
     (.ra, .val ra)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, by rw [hA0]; simp [RVal.eval], rfl⟩
    · exact ⟨by simp, by rw [hA1]; simp [RVal.eval], rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  have hMem0 : m0.Matches frame st.mach.data.dmem := by
    apply cryptoMemV2_mk3_matches
      (r0 := .wordTree spBase 4 68 t0) (r1 := .word pOut 20 outInit) (r2 := .word pIn 10 inW)
      ⟨hV0.1, hV0.2, by decide, WordTree4.wf_ofFn 4 stackW⟩ hV1 hV2
    rw [← wordRegionV2_eq_wordTree spBase 4 68 stackW (by decide)]
    exact hMem
  let summary (s : CryptoSymStateV2) : SqCkpt :=
    match s with
    | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
      let w1 := match r1 with | .word _ _ w => w | _ => outInit
      { pc := pc,
        sp := (regs.get .sp).eval,
        ra := (regs.get .ra).eval,
        cal := {
          s0 := (regs.get .s0).eval, s1 := (regs.get .s1).eval,
          s2 := (regs.get .s2).eval, s3 := (regs.get .s3).eval,
          s4 := (regs.get .s4).eval, s5 := (regs.get .s5).eval,
          s6 := (regs.get .s6).eval, s7 := (regs.get .s7).eval,
          s8 := (regs.get .s8).eval, s9 := (regs.get .s9).eval,
          s10 := (regs.get .s10).eval, s11 := (regs.get .s11).eval },
        outLo := { w0 := w1 0, w1 := w1 2, w2 := w1 4, w3 := w1 6, w4 := w1 8,
                   w5 := w1 10, w6 := w1 12, w7 := w1 14, w8 := w1 16, w9 := w1 18 },
        outHi := { w0 := w1 1, w1 := w1 3, w2 := w1 5, w3 := w1 7, w4 := w1 9,
                   w5 := w1 11, w6 := w1 13, w7 := w1 15, w8 := w1 17, w9 := w1 19 },
        r0Base := r0.base, r0Sz := r0.size,
        r0Depth := match r0 with | .wordTree _ d _ _ => d | _ => 0,
        r1Base := r1.base, r1Sz := r1.size,
        r1IsWord := match r1 with | .word _ _ _ => true | _ => false,
        r2 := r2, r3 := r3, r4 := r4, r5 := r5 }
  let ep := sqExpPair inW
  let exp : SqCkpt := {
    pc := 0x6001_0c22#32,
    sp := spBase + 272#32,
    ra := ra,
    cal := {
      s0 := st.mach.data.regs.X8, s1 := st.mach.data.regs.X9,
      s2 := st.mach.data.regs.X18, s3 := st.mach.data.regs.X19,
      s4 := st.mach.data.regs.X20, s5 := st.mach.data.regs.X21,
      s6 := st.mach.data.regs.X22, s7 := st.mach.data.regs.X23,
      s8 := st.mach.data.regs.X24, s9 := st.mach.data.regs.X25,
      s10 := st.mach.data.regs.X26, s11 := st.mach.data.regs.X27 },
    outLo := ep.1,
    outHi := ep.2,
    r0Base := spBase, r0Sz := 272, r0Depth := 4,
    r1Base := pOut, r1Sz := 80, r1IsWord := true,
    r2 := .word pIn 10 inW, r3 := .empty, r4 := .empty, r5 := .empty }
  have hRun : runSq7 pOut summary ⟨0x6001_05d2#32, r0, m0⟩ = some (pOut + 0#32, pOut, exp) := rfl
  obtain ⟨⟨pc1, regs1, ⟨r0_1, r1_1, r2_1, r3_1, r4_1, r5_1⟩⟩,
          st1, hB1, hLog1, ⟨hPc1, hRegs1, hMem1⟩, hCk⟩ :=
    runSq7_sound env pOut ⟨0x6001_05d2#32, r0, m0⟩ frame st summary exp ⟨hPc, hAg0, hMem0⟩ hRun
  have hPc1Eq : st1.mach.pc = pc64 0x6001_0c22#32 :=
    hPc1.trans (congrArg pc64 (congrArg SqCkpt.pc hCk))
  have hRa1Eq : st1.mach.data.regs.get .ra = ra :=
    (hRegs1 .ra).1.trans (congrArg SqCkpt.ra hCk)
  obtain ⟨st2, hRet, hLog2, hPc2, hRegs2, hDmem2⟩ :=
    boot0Step_ret env hPc1Eq hRa1Eq hRaAl boot0_sq_ret
  have hSp2 : st2.mach.data.regs.get .sp = spBase + 272#32 := by
    rw [hRegs2]; exact (hRegs1 .sp).1.trans (congrArg SqCkpt.sp hCk)
  have hCal2 : ∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      st2.mach.data.regs.get r = st.mach.data.regs.get r := by
    have hCalEq := congrArg SqCkpt.cal hCk
    intro r hr; rw [hRegs2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hRegs1 .s0).1.trans (congrArg SqCal12.s0 hCalEq)
    · exact (hRegs1 .s1).1.trans (congrArg SqCal12.s1 hCalEq)
    · exact (hRegs1 .s2).1.trans (congrArg SqCal12.s2 hCalEq)
    · exact (hRegs1 .s3).1.trans (congrArg SqCal12.s3 hCalEq)
    · exact (hRegs1 .s4).1.trans (congrArg SqCal12.s4 hCalEq)
    · exact (hRegs1 .s5).1.trans (congrArg SqCal12.s5 hCalEq)
    · exact (hRegs1 .s6).1.trans (congrArg SqCal12.s6 hCalEq)
    · exact (hRegs1 .s7).1.trans (congrArg SqCal12.s7 hCalEq)
    · exact (hRegs1 .s8).1.trans (congrArg SqCal12.s8 hCalEq)
    · exact (hRegs1 .s9).1.trans (congrArg SqCal12.s9 hCalEq)
    · exact (hRegs1 .s10).1.trans (congrArg SqCal12.s10 hCalEq)
    · exact (hRegs1 .s11).1.trans (congrArg SqCal12.s11 hCalEq)
  have hR0D := congrArg SqCkpt.r0Depth hCk
  have hR0B := congrArg SqCkpt.r0Base hCk
  have hR0S := congrArg SqCkpt.r0Sz hCk
  have hR1W := congrArg SqCkpt.r1IsWord hCk
  have hR1B := congrArg SqCkpt.r1Base hCk
  have hR1S := congrArg SqCkpt.r1Sz hCk
  have hR2E := congrArg SqCkpt.r2 hCk
  have hR3E := congrArg SqCkpt.r3 hCk
  have hR4E := congrArg SqCkpt.r4 hCk
  have hR5E := congrArg SqCkpt.r5 hCk
  have hOutLo := congrArg SqCkpt.outLo hCk
  have hOutHi := congrArg SqCkpt.outHi hCk
  dsimp only [summary, exp] at hR0D hR0B hR0S hR1W hR1B hR1S hR2E hR3E hR4E hR5E hOutLo hOutHi
  cases r0_1 with
  | empty | word _ _ _ | byte _ _ _ | rodata _ _ => cases hR0D
  | wordTree b0 d0 n0 tr0 =>
    dsimp only [CryptoRegionV2.base, CryptoRegionV2.size] at hR0D hR0B hR0S
    subst d0; subst b0; have hn0 : n0 = 68 := by omega
    subst hn0
    cases r1_1 with
    | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ => cases hR1W
    | word b1 n1 outW =>
      dsimp only [CryptoRegionV2.base, CryptoRegionV2.size] at hR1B hR1S hOutLo hOutHi
      subst b1; have hn1 : n1 = 20 := by omega
      subst hn1
      have hMemOut : st2.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 68 (fun i => tr0.get 4 i)).asSep ⋆
          (CryptoRegionV2.word pOut 20 outW).asSep ⋆
          (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame := by
        rw [hDmem2]
        rcases hMem1 with ⟨_, _, _, _, _, _, hSep⟩
        unfold CryptoMemV2.asSep at hSep
        rw [hR2E, hR3E, hR4E, hR5E] at hSep
        dsimp only [CryptoRegionV2.asSep] at hSep
        simp only [Std.ExtHashMap.sep_emp] at hSep
        exact hSep
      obtain ⟨hL0, hH0, hL1, hH1, hL2, hH2, hL3, hH3, hL4, hH4,
              hL5, hH5, hL6, hH6, hL7, hH7, hL8, hH8, hL9, hH9⟩ := sq_limb_collapse inW
      have hOutLoEq : ∀ i : Fin 10,
          outW (2 * i.val) = u64Lo (dalekSqInternalSpec (fun j => inW j.val) i) := by
        intro ⟨k, hk⟩
        match k with
        | 0 => exact (congrArg SqLimbs10.w0 hOutLo).trans hL0
        | 1 => exact (congrArg SqLimbs10.w1 hOutLo).trans hL1
        | 2 => exact (congrArg SqLimbs10.w2 hOutLo).trans hL2
        | 3 => exact (congrArg SqLimbs10.w3 hOutLo).trans hL3
        | 4 => exact (congrArg SqLimbs10.w4 hOutLo).trans hL4
        | 5 => exact (congrArg SqLimbs10.w5 hOutLo).trans hL5
        | 6 => exact (congrArg SqLimbs10.w6 hOutLo).trans hL6
        | 7 => exact (congrArg SqLimbs10.w7 hOutLo).trans hL7
        | 8 => exact (congrArg SqLimbs10.w8 hOutLo).trans hL8
        | 9 => exact (congrArg SqLimbs10.w9 hOutLo).trans hL9
      have hOutHiEq : ∀ i : Fin 10,
          outW (2 * i.val + 1) = u64Hi (dalekSqInternalSpec (fun j => inW j.val) i) := by
        intro ⟨k, hk⟩
        match k with
        | 0 => exact (congrArg SqLimbs10.w0 hOutHi).trans hH0
        | 1 => exact (congrArg SqLimbs10.w1 hOutHi).trans hH1
        | 2 => exact (congrArg SqLimbs10.w2 hOutHi).trans hH2
        | 3 => exact (congrArg SqLimbs10.w3 hOutHi).trans hH3
        | 4 => exact (congrArg SqLimbs10.w4 hOutHi).trans hH4
        | 5 => exact (congrArg SqLimbs10.w5 hOutHi).trans hH5
        | 6 => exact (congrArg SqLimbs10.w6 hOutHi).trans hH6
        | 7 => exact (congrArg SqLimbs10.w7 hOutHi).trans hH7
        | 8 => exact (congrArg SqLimbs10.w8 hOutHi).trans hH8
        | 9 => exact (congrArg SqLimbs10.w9 hOutHi).trans hH9
      obtain ⟨hMod, hBnd63⟩ :=
        dalekSqInternalSpec_mod_p25519 (fun j => inW j.val) (fun i => hBnd i.val i.isLt)
      exact ⟨st2, fun i => tr0.get 4 i, outW,
        hB1.trans (.step hRet (.refl (cfg := bao1xCfg) st2)),
        hLog2.trans hLog1, hPc2, hSp2, hCal2, hMemOut, hOutLoEq, hOutHiEq, hBnd63, hMod⟩

/-- Tight-bound wrapper of `bao1xBoot0_fe2625_square_internal_correct` yielding the exact
`< 2 ^ 60` output limb bound required by `bao1xBoot0_fe2625_reduce_mod_p25519`. -/
theorem bao1xBoot0_fe2625_square_internal_tight (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6001_05d2#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 272#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut)
    (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 68 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 20 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hTight : Fe2625TightBound (fun i => inW i.val))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 68 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 20 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) :
    let a : Fin 10 → BitVec 32 := fun i => inW i.val
    let L : Fin 10 → BitVec 64 := dalekSqInternalSpec a
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 579 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 272#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 68 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 20 outW).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW (2 * i.val) = u64Lo (L i)) ∧
      (∀ i : Fin 10, outW (2 * i.val + 1) = u64Hi (L i)) ∧
      (∀ i : Fin 10, (L i).toNat < 2 ^ 60) ∧
      fe2625Val64 L % p25519 = (fe2625Val a * fe2625Val a) % p25519 := by
  have h27 : ∀ i < 10, (inW i).toNat < 2 ^ 27 := fun i hi => by
    have h := hTight ⟨i, hi⟩; dsimp only at h; split at h <;> omega
  obtain ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hLo, hHi, _, hMod⟩ :=
    bao1xBoot0_fe2625_square_internal_correct env st frame spBase pOut pIn stackW outInit inW ra
      hPc hSp hA0 hA1 hRa hRaAl hV0 hV1 hV2 h27 hMem
  exact ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hLo, hHi,
    (dalekSqInternalSpec_tight_mod_p25519 (fun i => inW i.val) hTight).2, hMod⟩

/-- **Composed `square_internal` + `fe2625_reduce` (`Boot0Steps`, `<= std3`):**
Composes `bao1xBoot0_fe2625_square_internal_tight` (`579` steps) with
`bao1xBoot0_fe2625_reduce_mod_p25519` (`178` steps) into a complete framed end-to-end field
squaring transition: ties `outW` directly to `stDone.mach.data.dmem` at `pOut`, preserves `sp`,
all 12 callee-saved registers `s0..s11`, `mmioLog`, and arbitrary `frameRed`, and proves exact
`(fe2625Val a * fe2625Val a) % p25519` with `Fe2625TightBound` (and `< 2 ^ 26`) limbs! -/
theorem bao1xBoot0_fe2625_square_mod_p25519 (env : MmioEnv 32)
    (stSq stRed : MmioState 32) (frame frameRed : Mem 32 → Prop)
    (spSq spRed pTmp64 pOut pIn : BitVec 32)
    (stackSqW stackRedW tmpInit outInit inW : Nat → BitVec 32)
    (raSq raRed : BitVec 32)
    (hPcSq : stSq.mach.pc = pc64 0x6001_05d2#32)
    (hSpSq : stSq.mach.data.regs.get .sp = spSq + 272#32)
    (hA0Sq : stSq.mach.data.regs.get .a0 = pTmp64)
    (hA1Sq : stSq.mach.data.regs.get .a1 = pIn)
    (hRaSq : stSq.mach.data.regs.get .ra = raSq)
    (hRaSqAl : raSq.toNat % 2 = 0)
    (hVSq : (CryptoRegionV2.word spSq 68 stackSqW).Valid)
    (hVTmp : (CryptoRegionV2.word pTmp64 20 tmpInit).Valid)
    (hVIn : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hVRed : (CryptoRegionV2.word spRed 8 stackRedW).Valid)
    (hVOut : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hTight : Fe2625TightBound (fun i => inW i.val))
    (hMemSq : stSq.mach.data.dmem =⋆
      (CryptoRegionV2.word spSq 68 stackSqW).asSep ⋆
      (CryptoRegionV2.word pTmp64 20 tmpInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)
    (hPcRed : stRed.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSpRed : stRed.mach.data.regs.get .sp = spRed + 32#32)
    (hA0Red : stRed.mach.data.regs.get .a0 = pOut)
    (hA1Red : stRed.mach.data.regs.get .a1 = pTmp64)
    (hRaRed : stRed.mach.data.regs.get .ra = raRed)
    (hRaRedAl : raRed.toNat % 2 = 0)
    (hBridge : ∀ (stSq' : MmioState 32) (stackSqW' tmpW : Nat → BitVec 32),
      Boot0Steps env 579 stSq stSq' →
      stSq'.mach.pc = pc64 raSq → stSq'.mach.data.regs.get .sp = spSq + 272#32 →
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        stSq'.mach.data.regs.get r = stSq.mach.data.regs.get r) →
      (stSq'.mach.data.dmem =⋆
        (CryptoRegionV2.word spSq 68 stackSqW').asSep ⋆
        (CryptoRegionV2.word pTmp64 20 tmpW).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) →
      (∀ i : Fin 10, tmpW (2 * i.val) = u64Lo (dalekSqInternalSpec (fun j => inW j.val) i)) →
      (∀ i : Fin 10, tmpW (2 * i.val + 1) = u64Hi (dalekSqInternalSpec (fun j => inW j.val) i)) →
      ∃ nMid : Nat,
        Boot0Steps env nMid stSq' stRed ∧ stRed.mmioLog = stSq'.mmioLog ∧
        (stRed.mach.data.dmem =⋆
          (CryptoRegionV2.word spRed 8 stackRedW).asSep ⋆
          (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
          (CryptoRegionV2.word pTmp64 20 tmpW).asSep ⋆ frameRed)) :
    ∃ (N : Nat) (stDone : MmioState 32) (stackRedW' outW tmpW' : Nat → BitVec 32),
      Boot0Steps env N stSq stDone ∧ stDone.mmioLog = stSq.mmioLog ∧
      stDone.mach.pc = pc64 raRed ∧ stDone.mach.data.regs.get .sp = spRed + 32#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        stDone.mach.data.regs.get r = stRed.mach.data.regs.get r) ∧
      (stDone.mach.data.dmem =⋆
        (CryptoRegionV2.word spRed 8 stackRedW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pTmp64 20 tmpW').asSep ⋆ frameRed) ∧
      (∀ i : Fin 10, outW i.val = dalekReduceSpec (dalekSqInternalSpec (fun j => inW j.val)) i) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => inW i.val) * fe2625Val (fun i => inW i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) := by
  obtain ⟨stSq', stackSqW', tmpW, hBSq, hLogSq, hPcSq', hSpSq', hCalSq', hMemSq',
          hLo, hHi, hBnd60, hModSq⟩ :=
    bao1xBoot0_fe2625_square_internal_tight env stSq frame spSq pTmp64 pIn stackSqW tmpInit inW raSq
      hPcSq hSpSq hA0Sq hA1Sq hRaSq hRaSqAl hVSq hVTmp hVIn hTight hMemSq
  obtain ⟨nMid, hBMid, hLogMid, hMemRedV2⟩ :=
    hBridge stSq' stackSqW' tmpW hBSq hPcSq' hSpSq' hCalSq' hMemSq' hLo hHi
  have hVTmp' : (CryptoRegionV2.word pTmp64 20 tmpW).Valid := hVTmp
  have hMemRedV1 :=
    cryptoMemV2_eq_v1_word3.mpr (cryptoMemV2_mk3_matches hVRed hVOut hVTmp' hMemRedV2)
  obtain ⟨stDone, stackRedW', outW, tmpW', hBRed, hLogRed, hPcDone, hSpDone, hCalDone, hMemDoneV1,
          hOutSpec, hModRed, hBnd26⟩ :=
    bao1xBoot0_fe2625_reduce_mod_p25519 env stRed frameRed spRed pOut pTmp64
      stackRedW outInit tmpW (dalekSqInternalSpec (fun j => inW j.val)) raRed
      hPcRed hSpRed hA0Red hA1Red hRaRed hRaRedAl hLo hHi hBnd60 hMemRedV1
  have hMemDoneV2 := (cryptoMemV2_mk3_unmatch (cryptoMemV2_eq_v1_word3.mp hMemDoneV1)).2.2.2
  have hTightOut : Fe2625TightBound (fun i => outW i.val) := fun i => by
    dsimp only; rw [hOutSpec i]; exact dalekReduceSpec_tight _ i
  exact ⟨579 + nMid + 178, stDone, stackRedW', outW, tmpW', (hBSq.trans hBMid).trans hBRed,
    by rw [hLogRed, hLogMid, hLogSq], hPcDone, hSpDone, hCalDone, hMemDoneV2,
    hOutSpec, hModRed.trans hModSq, hTightOut, hBnd26⟩

end

/-! ## 5. Strictly `<= std3` Axiom Guards -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.dalekSqInternalSpec_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dalekSqInternalSpec_mod_p25519

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_square_internal_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_square_internal_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_square_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_square_mod_p25519

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
