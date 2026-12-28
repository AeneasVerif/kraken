/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.Divsteps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.UpdateFg
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified SafeGCD `.Lde_mac8` & `sg_update_de_n` (`P256.PhaseB.SafeGcdDe`)

Native `byteStepCTPure` (`CtProfile.bao1x`) + `SeparationMem` (`wordsAt`) machine-code proofs
directly over `phaseBTextImg`:
1. `de_mac8_spec` (`0x05f4..0x076a`): 8-limb signed MAC `out + 2^256 * Q0 = u*d + v*e`,
   parameterized by `inplace : Bool` to handle BOTH disjoint `d_out := u*d + v*e` AND
   in-place `e := q*d + r*e` without proof duplication.
2. `sg_update_de_n_spec` (`0x076c..0x095c`): exact 2-fold Barrett-style reduction mod `n256`
   matching `P256SafeGcdMath.sgUpdateDe2Fold kN` and `P256SafeGcdMath.sgUpdateDeN_spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Arithmetic & Carry Primitives -/

theorem sshiftRight31_toInt (c : BitVec 32) :
    (c.sshiftRight 31).toInt = if c.toInt < 0 then -1 else 0 := by
  have := c.le_toInt
  have := c.toInt_lt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split <;> omega

theorem bv32_toInt_add_exact (a b : BitVec 32)
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod_def]
  omega

private theorem signed_add1_exact (x c : BitVec 32) (_hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let lo := x + c
    let cout := c.sshiftRight 31 + (if lo.ult c then 1#32 else 0#32)
    (lo.toNat : Int) + (2 ^ 32 : Int) * cout.toInt = (x.toNat : Int) + c.toInt ∧
    cout.toInt.natAbs ≤ 1 := by
  dsimp only
  have hadd := u32_add_carry_spec c x
  rw [BitVec.add_comm c x] at hadd
  have hs := sshiftRight31_toInt c
  have hlo := (x + c).isLt
  have hx := x.isLt
  have hcCond := BitVec.toInt_eq_toNat_cond c
  have hcLt := c.isLt
  have hcarB : (if (x + c).ult c then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hcout : (c.sshiftRight 31 + (if (x + c).ult c then 1#32 else 0#32)).toInt =
      (c.sshiftRight 31).toInt + ((if (x + c).ult c then 1#32 else 0#32).toNat : Int) := by
    split
    · rw [BitVec.toInt_add]
      have h1 : (1#32 : BitVec 32).toInt = 1 := rfl
      have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [h1, h1n]
      have hs0 : (c.sshiftRight 31).toInt = 0 ∨ (c.sshiftRight 31).toInt = -1 := by
        split at hs <;> omega
      rcases hs0 with h0 | hm1
      · rw [h0]
        decide
      · rw [hm1]
        decide
    · rw [BitVec.add_zero]
      simp
  rw [hcout]
  split at hs <;> split at hcCond <;> omega

private theorem signed_mac1_u_exact (q k x c : BitVec 32)
    (hq : q.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let p := q * k
    let hi := rvMulhsu q k
    let lo1 := x + p
    let c1 : BitVec 32 := if lo1.ult p then 1#32 else 0#32
    let lo2 := lo1 + c
    let c2 : BitVec 32 := if lo2.ult c then 1#32 else 0#32
    let cout := c.sshiftRight 31 + hi + c1 + c2
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      (x.toNat : Int) + q.toInt * (k.toNat : Int) + c.toInt ∧
    cout.toInt.natAbs ≤ 2 ^ 30 := by
  dsimp only
  rw [rvMulhsu_eq_extract]
  have hm := bv32_mul_mulhsu_exact q k
  have ha1 := u32_add_carry_spec (q * k) x
  rw [BitVec.add_comm (q * k) x] at ha1
  have ha2 := u32_add_carry_spec c (x + q * k)
  rw [BitVec.add_comm c (x + q * k)] at ha2
  have hs := sshiftRight31_toInt c
  have hcCond := BitVec.toInt_eq_toNat_cond c
  have hqB : -(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30 := by omega
  have hkLt := k.isLt
  have hxLt := x.isLt
  have hcLt := c.isLt
  have hpLt := (q * k).isLt
  have hhiB : -((2 ^ 30 : Int) + 1) ≤ ((q.signExtend 64 * k.zeroExtend 64).extractLsb' 32 32).toInt
    ∧
      ((q.signExtend 64 * k.zeroExtend 64).extractLsb' 32 32).toInt ≤ 2 ^ 30 := by
    have hmulLo : -(2 ^ 30 : Int) * (2 ^ 32 : Int) ≤ q.toInt * (k.toNat : Int) := by
      have h1 : -(2 ^ 30 : Int) * (k.toNat : Int) ≤ q.toInt * (k.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right hqB.1 (Int.natCast_nonneg _)
      have h2 : -(2 ^ 30 : Int) * (2 ^ 32 : Int) ≤ -(2 ^ 30 : Int) * (k.toNat : Int) :=
        Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      exact Int.le_trans h2 h1
    have hmulHi : q.toInt * (k.toNat : Int) ≤ (2 ^ 30 : Int) * ((2 ^ 32 : Int) - 1) := by
      have h1 : q.toInt * (k.toNat : Int) ≤ (2 ^ 30 : Int) * (k.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right hqB.2 (Int.natCast_nonneg _)
      have h2 : (2 ^ 30 : Int) * (k.toNat : Int) ≤ (2 ^ 30 : Int) * ((2 ^ 32 : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      exact Int.le_trans h1 h2
    omega
  have hc1N : (if (x + q * k).ult (q * k) then 1#32 else 0#32).toInt =
      ((if (x + q * k).ult (q * k) then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hc2N : (if (x + q * k + c).ult c then 1#32 else 0#32).toInt =
      ((if (x + q * k + c).ult c then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hc1B : (if (x + q * k).ult (q * k) then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hc2B : (if (x + q * k + c).ult c then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hsumInt :
      (c.sshiftRight 31 + (q.signExtend 64 * k.zeroExtend 64).extractLsb' 32 32 +
        (if (x + q * k).ult (q * k) then 1#32 else 0#32) +
        (if (x + q * k + c).ult c then 1#32 else 0#32)).toInt =
      (c.sshiftRight 31).toInt +
        ((q.signExtend 64 * k.zeroExtend 64).extractLsb' 32 32).toInt +
        ((if (x + q * k).ult (q * k) then 1#32 else 0#32).toNat : Int) +
        ((if (x + q * k + c).ult c then 1#32 else 0#32).toNat : Int) := by
    have h1 := bv32_toInt_add_exact (c.sshiftRight 31)
      ((q.signExtend 64 * k.zeroExtend 64).extractLsb' 32 32)
      (by split at hs <;> omega) (by split at hs <;> omega)
    have h2 := bv32_toInt_add_exact
      (c.sshiftRight 31 + (q.signExtend 64 * k.zeroExtend 64).extractLsb' 32 32)
      (if (x + q * k).ult (q * k) then 1#32 else 0#32)
      (by
        rw [h1, hc1N]
        split at hs <;> omega) (by
          rw [h1, hc1N]
          split at hs <;> omega)
    have h3 := bv32_toInt_add_exact
      (c.sshiftRight 31 + (q.signExtend 64 * k.zeroExtend 64).extractLsb' 32 32 +
        (if (x + q * k).ult (q * k) then 1#32 else 0#32))
      (if (x + q * k + c).ult c then 1#32 else 0#32)
      (by
        rw [h2, h1, hc1N, hc2N]
        split at hs <;> omega)
      (by
        rw [h2, h1, hc1N, hc2N]
        split at hs <;> omega)
    rw [h3, h2, h1, hc1N, hc2N]
  have hEq : ((x + q * k + c).toNat : Int) + (2 ^ 32 : Int) *
      (c.sshiftRight 31 + (q.signExtend 64 * k.zeroExtend 64).extractLsb' 32 32 +
        (if (x + q * k).ult (q * k) then 1#32 else 0#32) +
        (if (x + q * k + c).ult c then 1#32 else 0#32)).toInt =
      (x.toNat : Int) + q.toInt * (k.toNat : Int) + c.toInt := by
    rw [hsumInt]
    split at hs <;> split at hcCond <;> omega
  refine ⟨hEq, ?_⟩
  have hlo2Lt := (x + q * k + c).isLt
  have hmulLo : -(2 ^ 30 : Int) * ((2 ^ 32 : Int) - 1) ≤ q.toInt * (k.toNat : Int) := by
    have h1 : -(2 ^ 30 : Int) * (k.toNat : Int) ≤ q.toInt * (k.toNat : Int) :=
      Int.mul_le_mul_of_nonneg_right hqB.1 (Int.natCast_nonneg _)
    have h2 : -(2 ^ 30 : Int) * ((2 ^ 32 : Int) - 1) ≤ -(2 ^ 30 : Int) * (k.toNat : Int) :=
      Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
    exact Int.le_trans h2 h1
  have hmulHi : q.toInt * (k.toNat : Int) ≤ (2 ^ 30 : Int) * ((2 ^ 32 : Int) - 1) := by
    have h1 : q.toInt * (k.toNat : Int) ≤ (2 ^ 30 : Int) * (k.toNat : Int) :=
      Int.mul_le_mul_of_nonneg_right hqB.2 (Int.natCast_nonneg _)
    have h2 : (2 ^ 30 : Int) * (k.toNat : Int) ≤ (2 ^ 30 : Int) * ((2 ^ 32 : Int) - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact Int.le_trans h1 h2
  omega

private theorem signed_mac1_limb0_exact (q k x : BitVec 32) (hq : q.toInt.natAbs ≤ 2 ^ 30) :
    let p := q * k
    let hi := rvMulhsu q k
    let lo := x + p
    let c1 : BitVec 32 := if lo.ult p then 1#32 else 0#32
    let cout := hi + c1
    (lo.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      (x.toNat : Int) + q.toInt * (k.toNat : Int) ∧
    cout.toInt.natAbs ≤ 2 ^ 30 := by
  have hm := signed_mac1_u_exact q k x 0#32 hq (by decide)
  dsimp only at hm ⊢
  have h0s : (0#32 : BitVec 32).sshiftRight 31 = 0#32 := by decide
  have h0u : ∀ w : BitVec 32, w.ult 0#32 = false := fun w => by simp [BitVec.ult]
  simp only [h0s, BitVec.zero_add, BitVec.add_zero, h0u, Bool.false_eq_true, ↓reduceIte,
    show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at hm
  exact hm

private theorem signed_add2_exact (x c a : BitVec 32)
    (hc : c.toInt.natAbs ≤ 2) (_ha : a.toInt.natAbs ≤ 2 ^ 30) :
    let lo1 := x + c
    let c1 : BitVec 32 := if lo1.ult c then 1#32 else 0#32
    let acc1 := c.sshiftRight 31 + c1
    let lo2 := lo1 + a
    let c2 : BitVec 32 := if lo2.ult a then 1#32 else 0#32
    let cout := acc1 + a.sshiftRight 31 + c2
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      (x.toNat : Int) + c.toInt + a.toInt ∧
    cout.toInt.natAbs ≤ 2 := by
  dsimp only
  have h1 := signed_add1_exact x c (by omega)
  dsimp only at h1
  have ha2 := u32_add_carry_spec a (x + c)
  rw [BitVec.add_comm a (x + c)] at ha2
  have hsa := sshiftRight31_toInt a
  have haCond := BitVec.toInt_eq_toNat_cond a
  have haLt := a.isLt
  have hxLt := x.isLt
  have hlo2Lt := (x + c + a).isLt
  have hc2N : (if (x + c + a).ult a then 1#32 else 0#32).toInt =
      ((if (x + c + a).ult a then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hc2B : (if (x + c + a).ult a then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hsum1 := bv32_toInt_add_exact
    (c.sshiftRight 31 + (if (x + c).ult c then 1#32 else 0#32)) (a.sshiftRight 31)
    (by split at hsa <;> omega) (by split at hsa <;> omega)
  have hsum2 := bv32_toInt_add_exact
    (c.sshiftRight 31 + (if (x + c).ult c then 1#32 else 0#32) + a.sshiftRight 31)
    (if (x + c + a).ult a then 1#32 else 0#32)
    (by
      rw [hsum1, hc2N]
      split at hsa <;> omega)
    (by
      rw [hsum1, hc2N]
      split at hsa <;> omega)
  have hEq : ((x + c + a).toNat : Int) + (2 ^ 32 : Int) *
      (c.sshiftRight 31 + (if (x + c).ult c then 1#32 else 0#32) + a.sshiftRight 31 +
        (if (x + c + a).ult a then 1#32 else 0#32)).toInt =
      (x.toNat : Int) + c.toInt + a.toInt := by
    rw [hsum2, hsum1, hc2N]
    split at hsa <;> split at haCond <;> omega
  exact ⟨hEq, by omega⟩

private theorem unsigned_add_carry_exact (x y c : BitVec 32) (hc : c.toNat ≤ 1) :
    let s1 := x + y
    let c1 : BitVec 32 := if s1.ult y then 1#32 else 0#32
    let s2 := s1 + c
    let c2 : BitVec 32 := if s2.ult c then 1#32 else 0#32
    let cout := c2 + c1
    s2.toNat + 2 ^ 32 * cout.toNat = x.toNat + y.toNat + c.toNat ∧
    cout.toNat ≤ 1 := by
  dsimp only
  have h1 := u32_add_carry_spec y x
  rw [BitVec.add_comm y x] at h1
  have h2 := u32_add_carry_spec c (x + y)
  rw [BitVec.add_comm c (x + y)] at h2
  have hc1B : (if (x + y).ult y then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hc2B : (if (x + y + c).ult c then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hxLt := x.isLt
  have hyLt := y.isLt
  have hs2Lt := (x + y + c).isLt
  have hsum : (if (x + y + c).ult c then 1#32 else 0#32).toNat +
      (if (x + y).ult y then 1#32 else 0#32).toNat ≤ 1 := by omega
  have hadd : ((if (x + y + c).ult c then 1#32 else 0#32) +
      (if (x + y).ult y then 1#32 else 0#32)).toNat =
      (if (x + y + c).ult c then 1#32 else 0#32).toNat +
      (if (x + y).ult y then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [hadd]
  omega

private theorem bv32_neg_toInt_of_abs (q : BitVec 32) (hq : q.toInt.natAbs ≤ 2 ^ 30) :
    (0#32 - q).toInt = -q.toInt := by
  have hqLt := q.isLt
  have hqC := BitVec.toInt_eq_toNat_cond q
  have hsub : (0#32 - q).toNat = (2 ^ 32 - q.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]
    simp
  have hsubC := BitVec.toInt_eq_toNat_cond (0#32 - q)
  rw [hsub] at hsubC
  split at hqC <;> split at hsubC <;> omega

private theorem kN_words_identity :
    ((phaseBKnWords[0]'(by decide)).toNat : Int) +
    (2 ^ 32 : Int) * ((phaseBKnWords[1]'(by decide)).toNat : Int) +
    (2 ^ 64 : Int) * ((phaseBKnWords[2]'(by decide)).toNat : Int) +
    (2 ^ 96 : Int) * ((phaseBKnWords[3]'(by decide)).toNat : Int) -
    (2 ^ 192 : Int) + (2 ^ 224 : Int) = (kN : Int) := by decide

private theorem fold2_kn_mod256 (q1 : BitVec 32) (hq1 : -1 ≤ q1.toInt ∧ q1.toInt ≤ 1) :
    let m3 := q1.sshiftRight 31
    let m4 := ((0#32 - q1) ||| q1).sshiftRight 31
    let c0 := m3 &&& 1#32
    let w0 := ((phaseBKnWords[0]'(by decide)) &&& m4) ^^^ m3
    let w1 := ((phaseBKnWords[1]'(by decide)) &&& m4) ^^^ m3
    let w2 := ((phaseBKnWords[2]'(by decide)) &&& m4) ^^^ m3
    let w3 := ((phaseBKnWords[3]'(by decide)) &&& m4) ^^^ m3
    let w6 := m4 ^^^ m3
    ((evalWords32 [w0, w1, w2, w3, m3, m3, w6, m3] + c0.toNat : Nat) : Int) % (2 ^ 256 : Int) =
      (q1.toInt * (kN : Int)) % (2 ^ 256 : Int) ∧
    c0.toNat ≤ 1 := by
  have hq : q1 = 0#32 ∨ q1 = 1#32 ∨ q1 = 0xffffffff#32 := by
    have hC := BitVec.toInt_eq_toNat_cond q1
    have hLt := q1.isLt
    rcases (by omega : q1.toNat = 0 ∨ q1.toNat = 1 ∨ q1.toNat = 2 ^ 32 - 1) with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
  rcases hq with rfl | rfl | rfl <;> decide

/-! ## 2. `.Lde_mac8` (`0x05f4..0x076a`) -/

/-- Unified memory predicate for `.Lde_mac8` and `sg_update_de_n`:
- `inplace = false`: 3 disjoint 8-word buffers (`outPtr`, `dPtr`, `ePtr`);
- `inplace = true`: 2 disjoint 8-word buffers (`dPtr`, `outPtr = ePtr`). -/
noncomputable def deMem (inplace : Bool) (outPtr dPtr ePtr : BitVec 32)
    (outWs dWs eWs : List (BitVec 32)) : Mem 32 → Prop :=
  if inplace then wordsAt dPtr dWs ⋆ wordsAt outPtr outWs
  else wordsAt outPtr outWs ⋆ wordsAt dPtr dWs ⋆ wordsAt ePtr eWs

noncomputable def deMac0A : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x8 .x13⟩),
  (4, ⟨.MULHSU .x3 .x8 .x13⟩),
  (4, ⟨.MUL .x13 .x9 .x14⟩),
  (4, ⟨.MULHSU .x4 .x9 .x14⟩),
  (2, ⟨.ADD .x15 .x15 .x13⟩),
  (2, ⟨.ADD .x3 .x3 .x4⟩)
]

noncomputable def deMac0B : List (Nat × Instr) := [
  (2, ⟨.ADD .x3 .x3 .x13⟩),
  (4, ⟨.ADDI .x5 .x3 (.int64 0)⟩)
]

noncomputable def deMacStepA : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x8 .x13⟩),
  (4, ⟨.MULHSU .x3 .x8 .x13⟩),
  (4, ⟨.MUL .x13 .x9 .x14⟩),
  (4, ⟨.MULHSU .x4 .x9 .x14⟩),
  (2, ⟨.ADD .x15 .x15 .x13⟩),
  (2, ⟨.ADD .x3 .x3 .x4⟩)
]

noncomputable def deMacStepB : List (Nat × Instr) := [
  (4, ⟨.SLTU .x13 .x15 .x13⟩),
  (4, ⟨.SRAI .x4 .x5 31⟩),
  (2, ⟨.ADD .x15 .x15 .x5⟩),
  (2, ⟨.ADD .x3 .x3 .x13⟩),
  (4, ⟨.SLTU .x14 .x15 .x5⟩),
  (4, ⟨.ADD .x5 .x4 .x3⟩)
]

noncomputable def deMacStepLeak (outPtr dPtr ePtr : BitVec 32) (i : Nat) : LeakTrace 32 :=
  let off := 0x0618 + 0x30 * (i - 1)
  [.fetch (BitVec.ofNat 32 off) 2, .load (dPtr + BitVec.ofNat 32 (4 * i)) .W32,
   .fetch (BitVec.ofNat 32 (off + 2)) 2, .load (ePtr + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 4) deMacStepA ++ aluBlockLeak (off + 0x18) deMacStepB ++
  [.fetch (BitVec.ofNat 32 (off + 0x2c)) 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32,
   .fetch (BitVec.ofNat 32 (off + 0x2e)) 2]

/-- Public-only CT leak trace of `.Lde_mac8` (`0x05f4..0x076a`). -/
noncomputable def deMac8Leak (outPtr dPtr ePtr retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x05f4#32 2, .load (dPtr + 0#32) .W32,
   .fetch 0x05f6#32 2, .load (ePtr + 0#32) .W32] ++
  aluBlockLeak 0x05f8 deMac0A ++ [.fetch 0x060c#32 4,
   .fetch 0x0610#32 2, .store (outPtr + 0#32) .W32] ++
  aluBlockLeak 0x0612 deMac0B ++
  deMacStepLeak outPtr dPtr ePtr 1 ++ deMacStepLeak outPtr dPtr ePtr 2 ++
  deMacStepLeak outPtr dPtr ePtr 3 ++ deMacStepLeak outPtr dPtr ePtr 4 ++
  deMacStepLeak outPtr dPtr ePtr 5 ++ deMacStepLeak outPtr dPtr ePtr 6 ++
  deMacStepLeak outPtr dPtr ePtr 7 ++
  [.fetch 0x0768#32 2, .jalr retPc]

private def deMacStepAPost (rf rf' : RegFile 32) : Prop :=
  let u := rf.get .x8
  let v := rf.get .x9
  let x := rf.get .x13
  let y := rf.get .x14
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x3 = rvMulhsu u x + rvMulhsu v y ∧
  rf'.get .x5 = rf.get .x5 ∧
  rf'.get .x8 = u ∧ rf'.get .x9 = v ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x11 = rf.get .x11 ∧ rf'.get .x12 = rf.get .x12 ∧
  rf'.get .x13 = v * y ∧ rf'.get .x15 = u * x + v * y ∧
  rf'.get .x26 = rf.get .x26

private theorem deMacStepA_eval (pc : Nat) (rf : RegFile 32) :
    deMacStepAPost rf (evalAluBlock pc deMacStepA rf) := by
  dsimp only [deMacStepAPost, deMacStepA]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rf_norm

private def deMacStepBPost (rf rf' : RegFile 32) : Prop :=
  let c := rf.get .x5
  let hi := rf.get .x3
  let lo1 := rf.get .x15
  let p2 := rf.get .x13
  let c1 : BitVec 32 := if lo1.ult p2 then 1#32 else 0#32
  let lo2 := lo1 + c
  let c2 : BitVec 32 := if lo2.ult c then 1#32 else 0#32
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x5 = c.sshiftRight 31 + (hi + c1) ∧
  rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x11 = rf.get .x11 ∧ rf'.get .x12 = rf.get .x12 ∧
  rf'.get .x14 = c2 ∧ rf'.get .x15 = lo2 ∧
  rf'.get .x26 = rf.get .x26

private theorem deMacStepB_eval (pc : Nat) (rf : RegFile 32) :
    deMacStepBPost rf (evalAluBlock pc deMacStepB rf) := by
  dsimp only [deMacStepBPost, deMacStepB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rf_norm

private theorem de_mac_step {i : Nat} {inplace : Bool}
    {outPtr dPtr ePtr u v : BitVec 32} {outWs dWs eWs : List (BitVec 32)}
    {R : Mem 32 → Prop} {d : MachineData 32} {tr : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hi1 : 1 ≤ i) (hi7 : i ≤ 7)
    (hoL : outWs.length = 8) (hdL : dWs.length = 8) (heL : eWs.length = 8)
    (hinp : inplace = true → outPtr = ePtr ∧ ∀ k (hk : k < 8), i ≤ k → outWs[k]'(by omega) =
      eWs[k]'(by omega))
    (hoAl : outPtr.toNat % 4 = 0) (hdAl : dPtr.toNat % 4 = 0) (heAl : ePtr.toNat % 4 = 0)
    (h10 : d.regs.get .x10 = outPtr) (h11 : d.regs.get .x11 = dPtr) (h12 : d.regs.get .x12 = ePtr)
    (h8 : d.regs.get .x8 = u) (h9 : d.regs.get .x9 = v)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcB : (d.regs.get .x5).toInt.natAbs ≤ 2 ^ 30)
    (hInv : (evalWords32 (outWs.take i) : Int) + (2 ^ (32 * i) : Int) * (d.regs.get .x5).toInt =
      u.toInt * (evalWords32 (dWs.take i) : Int) + v.toInt * (evalWords32 (eWs.take i) : Int))
    (hmem : d.dmem =⋆ deMem inplace outPtr dPtr ePtr outWs dWs eWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (hfdD : phaseBFetchDecodeFast (0x0618 + 0x30 * (i - 1)) =
      some (2, ⟨.LW .x13 ⟨.x11, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpD : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0618 + 0x30 * (i - 1))) = true)
    (hfdE : phaseBFetchDecodeFast (0x0618 + 0x30 * (i - 1) + 2) =
      some (2, ⟨.LW .x14 ⟨.x12, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpE : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0618 + 0x30 * (i - 1) + 2)) = true)
    (hblkA : checkPhaseBAluBlock (0x0618 + 0x30 * (i - 1) + 4) deMacStepA = true)
    (hblkB : checkPhaseBAluBlock (0x0618 + 0x30 * (i - 1) + 0x18) deMacStepB = true)
    (hfdS : phaseBFetchDecodeFast (0x0618 + 0x30 * (i - 1) + 0x2c) =
      some (2, ⟨.SW .x15 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpS : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0618 + 0x30 * (i - 1) + 0x2c)) = true)
    (hblkC : checkPhaseBAluBlock (0x0618 + 0x30 * (i - 1) + 0x2e) [(2, ⟨.ADD .x5 .x5 .x14⟩)] = true)
    (hcont : ∀ (d' : MachineData 32) (w : BitVec 32),
      d'.regs.get .x1 = d.regs.get .x1 → d'.regs.get .x2 = d.regs.get .x2 →
      d'.regs.get .x26 = d.regs.get .x26 →
      d'.regs.get .x8 = u → d'.regs.get .x9 = v →
      d'.regs.get .x10 = outPtr → d'.regs.get .x11 = dPtr → d'.regs.get .x12 = ePtr →
      (d'.regs.get .x5).toInt.natAbs ≤ 2 ^ 30 →
      (evalWords32 ((outWs.set i w).take (i + 1)) : Int) +
        (2 ^ (32 * (i + 1)) : Int) * (d'.regs.get .x5).toInt =
        u.toInt * (evalWords32 (dWs.take (i + 1)) : Int) +
          v.toInt * (evalWords32 (eWs.take (i + 1)) : Int) →
      (d'.dmem =⋆ deMem inplace outPtr dPtr ePtr (outWs.set i w) dWs eWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure Q
        ⟨⟨d', Int64.ofNat (0x0618 + 0x30 * i)⟩, tr ++ deMacStepLeak outPtr dPtr ePtr i⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat (0x0618 + 0x30 * (i - 1))⟩, tr⟩ := by
  let off := 0x0618 + 0x30 * (i - 1)
  have hro : RodataInv d.dmem :=
    ⟨deMem inplace outPtr dPtr ePtr outWs dWs eWs ⋆ R, fperm% hmem⟩
  have h4i : (Int64.ofNat (4 * i)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i) :=
    int64_ofNat_setWidth32 (by omega)
  have hdAlI : isAligned .W32 (dPtr + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have heAlI : isAligned .W32 (ePtr + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hmemD : d.dmem =⋆ wordsAt dPtr dWs ⋆
      ((if inplace then wordsAt outPtr outWs else wordsAt outPtr outWs ⋆ wordsAt ePtr eWs) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
    cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hmem ⊢ <;>
      fperm hmem
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := Int64.ofNat (4 * i))
    (base := dPtr) (ws := dWs) (i := i) (by omega) hro hfdD hpD (by rw [h11, h4i])
    (by omega) (by omega) hdAlI hmemD ?_
  -- Load `e[i]` (unified across `inplace = false` and `inplace = true`)
  have hstepE : ∀ (eVal : BitVec 32), eVal = eWs[i]'(by omega) →
      Eventually byteStepCTPure Q
        ⟨⟨{ d with regs := (d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal },
          Int64.ofNat (off + 2 + 2)⟩,
          tr ++ [.fetch (BitVec.ofNat 32 off) 2, .load (dPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
            [.fetch (BitVec.ofNat 32 (off + 2)) 2, .load (ePtr + BitVec.ofNat 32
              (4 * i)) .W32]⟩ := by
    intro eVal heVal
    rw [show off + 2 + 2 = off + 4 by omega]
    refine aluBlockPure_bind (block := deMacStepA) hro hblkA (P := deMacStepAPost _)
      (deMacStepA_eval _ _) fun rfA eA => ?_
    rw [show blockBytes deMacStepA = 20 by decide, show off + 4 + 20 = off + 0x18 by omega]
    refine aluBlockPure_bind (block := deMacStepB) hro hblkB (P := deMacStepBPost _)
      (deMacStepB_eval _ _) fun rfB eB => ?_
    rw [show blockBytes deMacStepB = 20 by decide, show off + 0x18 + 20 = off + 0x2c by omega]
    rcases eA with ⟨eA1, eA2, eA3, eA5, eA8, eA9, eA10, eA11, eA12, eA13, eA15, eA26⟩
    rcases eB with ⟨eB1, eB2, eB5, eB8, eB9, eB10, eB11, eB12, eB14, eB15, eB26⟩
    dsimp only at eA1 eA2 eA3 eA5 eA8 eA9 eA10 eA11 eA12 eA13 eA15 eA26
    dsimp only at eB1 eB2 eB5 eB8 eB9 eB10 eB11 eB12 eB14 eB15 eB26
    have hIn :
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x1 = d.regs.get .x1 ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x2 = d.regs.get .x2 ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x5 = d.regs.get .x5 ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x8 = u ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x9 = v ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x10 = outPtr ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x11 = dPtr ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x12 = ePtr ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x13 = dWs[i]'(by omega) ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x14 = eWs[i]'(by omega) ∧
        ((d.regs.set .x13 (dWs[i]'(by omega))).set .x14 eVal).get .x26 = d.regs.get .x26 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rf_norm
         try (first | exact heVal | assumption | rfl))
    simp only [hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
      hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2.2.2.1,
      hIn.2.2.2.2.2.2.2.2.2.2] at eA1 eA2 eA3 eA5 eA8 eA9 eA10 eA11 eA12 eA13 eA15 eA26
    simp only [eA1, eA2, eA3, eA5, eA8, eA9, eA10, eA11, eA12, eA13, eA15,
      eA26] at eB1 eB2 eB5 eB8 eB9 eB10 eB11 eB12 eB14 eB15 eB26
    have hmemO : d.dmem =⋆ wordsAt outPtr outWs ⋆
        ((if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
      cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hmem ⊢ <;>
        fperm hmem
    refine pure_step_sw (sz := 2) (rs2 := .x15) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
      (base := outPtr) (ws := outWs) (i := i) (by omega) hfdS hpS (by rw [eB10, h4i])
      (by omega) (by omega) hoAlI hmemO fun dm1 hdm1 =>
      ⟨⟨wordsAt outPtr (outWs.set i (rfB.get .x15)) ⋆
        (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
        fperm% hdm1⟩, ?_⟩
    have hro1 : RodataInv dm1 :=
      ⟨wordsAt outPtr (outWs.set i (rfB.get .x15)) ⋆
        (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
        fperm% hdm1⟩
    rw [show off + 0x2c + 2 = off + 0x2e by omega]
    refine aluBlockPure_sound (block := [(2, ⟨.ADD .x5 .x5 .x14⟩)]) hro1 hblkC ?_
    rw [show blockBytes [(2, ⟨.ADD .x5 .x5 .x14⟩)] = 2 by decide,
      show off + 0x2e + 2 = 0x0618 + 0x30 * i by omega]
    have hmac := signed_mac2_u_step_exact u v (dWs[i]'(by omega)) (eWs[i]'(by omega))
      (d.regs.get .x5) huv hcB
    dsimp only at hmac
    have hcoutEq : (evalAluBlock (off + 0x2e) [(2, ⟨.ADD .x5 .x5 .x14⟩)] rfB).get .x5 =
        (d.regs.get .x5).sshiftRight 31 +
        ((u.signExtend 64 * (dWs[i]'(by omega)).zeroExtend 64).extractLsb' 32 32 +
         (v.signExtend 64 * (eWs[i]'(by omega)).zeroExtend 64).extractLsb' 32 32) +
        (if (u * dWs[i]'(by omega) + v * eWs[i]'(by omega)).ult (v * eWs[i]'(by
          omega)) then 1#32 else 0#32) +
        (if (u * dWs[i]'(by omega) + v * eWs[i]'(by omega) + d.regs.get .x5).ult
          (d.regs.get .x5) then 1#32 else 0#32) := by
      rf_norm [eB5, eB14, rvMulhsu_eq_extract, rvMulhsu_eq_extract]
      ac_rfl
    have hInv' : (evalWords32 ((outWs.set i (rfB.get .x15)).take (i + 1)) : Int) +
        (2 ^ (32 * (i + 1)) : Int) *
          ((evalAluBlock (off + 0x2e) [(2, ⟨.ADD .x5 .x5 .x14⟩)] rfB).get .x5).toInt =
        u.toInt * (evalWords32 (dWs.take (i + 1)) : Int) +
          v.toInt * (evalWords32 (eWs.take (i + 1)) : Int) := by
      have htake : (outWs.set i (rfB.get .x15)).take i = outWs.take i := by
        apply List.ext_getElem (by simp)
        intro k hk _
        have hki : k < i := by
          simp only [List.length_take, List.length_set] at hk
          omega
        simp only [List.getElem_take, List.getElem_set_ne (by omega : i ≠ k)]
      rw [evalWords32_take_succ _ (by
        simp [hoL]
        omega), htake,
        List.getElem_set_self (by
          simp [hoL]
          omega),
        evalWords32_take_succ dWs (by omega), evalWords32_take_succ eWs (by omega),
        hcoutEq, eB15]
      have hpow : (2 : Int) ^ (32 * (i + 1)) = (2 : Int) ^ (32 * i) * (2 ^ 32 : Int) := by
        rw [Nat.mul_add, Nat.mul_one, Int.pow_add]
      have hmul := congrArg ((2 : Int) ^ (32 * i) * ·) hmac.1
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl] at hInv ⊢
      rw [hpow]
      grind
    have hmem1 : dm1 =⋆ deMem inplace outPtr dPtr ePtr (outWs.set i (rfB.get .x15)) dWs eWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
      cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hdm1 ⊢ <;>
        fperm hdm1
    have hlkEq : tr ++ [.fetch (BitVec.ofNat 32 off) 2,
      .load (dPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
        [.fetch (BitVec.ofNat 32 (off + 2)) 2, .load (ePtr + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak (off + 4) deMacStepA ++ aluBlockLeak (off + 0x18) deMacStepB ++
        [.fetch (BitVec.ofNat 32 (off + 0x2c)) 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak (off + 0x2e) [(2, ⟨.ADD .x5 .x5 .x14⟩)] =
        tr ++ deMacStepLeak outPtr dPtr ePtr i := by
      dsimp only [deMacStepLeak]
      rw [show aluBlockLeak (off + 0x2e) [(2, ⟨.ADD .x5 .x5 .x14⟩)] =
        [.fetch (BitVec.ofNat 32 (off + 0x2e)) 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append, off]
    rw [hlkEq]
    exact hcont _ (rfB.get .x15)
      (by rf_norm [eB1]) (by rf_norm [eB2]) (by rf_norm [eB26])
      (by rf_norm [eB8]) (by rf_norm [eB9])
      (by rf_norm [eB10]) (by rf_norm [eB11]) (by rf_norm [eB12])
      (by
        rw [hcoutEq]
        exact hmac.2) hInv' hmem1
  cases hin : inplace
  · have hmemE : d.dmem =⋆ wordsAt ePtr eWs ⋆
        (wordsAt outPtr outWs ⋆ wordsAt dPtr dWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
      rw [hin] at hmem
      simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hmem
      fperm hmem
    refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := Int64.ofNat (4 * i))
      (base := ePtr) (ws := eWs) (i := i) (by omega) hro hfdE hpE (by rf_norm [h12, h4i])
      (by omega) (by omega) heAlI hmemE (hstepE _ rfl)
  · have ⟨heq, hsuf⟩ := hinp hin
    have hmemE : d.dmem =⋆ wordsAt ePtr outWs ⋆
        (wordsAt dPtr dWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
      rw [hin] at hmem
      simp only [deMem, ↓reduceIte] at hmem
      rw [← heq]
      fperm hmem
    refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := Int64.ofNat (4 * i))
      (base := ePtr) (ws := outWs) (i := i) (by omega) hro hfdE hpE (by rf_norm [h12, h4i])
      (by omega) (by omega) heAlI hmemE (hstepE _ (hsuf i (by omega) (Nat.le_refl i)))

/-- Exact CT machine-code spec for `.Lde_mac8` (`0x05f4..0x076a`), supporting both disjoint
(`inplace = false`) and in-place (`inplace = true`, `outPtr = ePtr`) output buffers. -/
theorem de_mac8_spec {inplace : Bool} {d : MachineData 32} {tr : LeakTrace 32}
    {outPtr dPtr ePtr retPc u v : BitVec 32}
    {outWs dWs eWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hinp : inplace = true → outPtr = ePtr ∧ outWs = eWs)
    (hoL : outWs.length = 8) (hdL : dWs.length = 8) (heL : eWs.length = 8)
    (hoAl : outPtr.toNat % 4 = 0) (hdAl : dPtr.toNat % 4 = 0) (heAl : ePtr.toNat % 4 = 0)
    (hev : retPc.toNat % 2 = 0)
    (h10 : d.regs.get .x10 = outPtr) (h11 : d.regs.get .x11 = dPtr) (h12 : d.regs.get .x12 = ePtr)
    (h8 : d.regs.get .x8 = u) (h9 : d.regs.get .x9 = v) (h26 : d.regs.get .x26 = retPc)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hmem : d.dmem =⋆ deMem inplace outPtr dPtr ePtr outWs dWs eWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
        st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
        st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
        st.ms.data.regs.get .x8 = u ∧
        st.ms.data.regs.get .x9 = v ∧
        st.ms.data.regs.get .x10 = outPtr ∧
        (st.ms.data.regs.get .x5).toInt.natAbs ≤ 2 ^ 30 ∧
        (∃ outWs', outWs'.length = 8 ∧
          (evalWords32 outWs' : Int) + (2 ^ 256 : Int) * (st.ms.data.regs.get .x5).toInt =
            u.toInt * (evalWords32 dWs : Int) + v.toInt * (evalWords32 eWs : Int) ∧
          (st.ms.data.dmem =⋆ deMem inplace outPtr dPtr ePtr outWs' dWs eWs ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ deMac8Leak outPtr dPtr ePtr retPc)
      ⟨⟨d, Int64.ofNat 0x05f4⟩, tr⟩ := by
  have hro : RodataInv d.dmem :=
    ⟨deMem inplace outPtr dPtr ePtr outWs dWs eWs ⋆ R, fperm% hmem⟩
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have hdAl0 : isAligned .W32 (dPtr + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod hdAl
  have heAl0 : isAligned .W32 (ePtr + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod heAl
  have hoAl0 : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod hoAl
  have hmemD : d.dmem =⋆ wordsAt dPtr dWs ⋆
      ((if inplace then wordsAt outPtr outWs else wordsAt outPtr outWs ⋆ wordsAt ePtr eWs) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
    cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hmem ⊢ <;>
      fperm hmem
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0)
    (base := dPtr) (ws := dWs) (i := 0) (by decide) hro (by decide) (by decide)
    (by rw [h11, h0i]) (by omega) (by omega) hdAl0 hmemD ?_
  let Qmac : MachineStateCT 32 → Prop := fun st =>
    st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
    st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
    st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
    st.ms.data.regs.get .x8 = u ∧
    st.ms.data.regs.get .x9 = v ∧
    st.ms.data.regs.get .x10 = outPtr ∧
    (st.ms.data.regs.get .x5).toInt.natAbs ≤ 2 ^ 30 ∧
    (∃ outWs', outWs'.length = 8 ∧
      (evalWords32 outWs' : Int) + (2 ^ 256 : Int) * (st.ms.data.regs.get .x5).toInt =
        u.toInt * (evalWords32 dWs : Int) + v.toInt * (evalWords32 eWs : Int) ∧
      (st.ms.data.dmem =⋆ deMem inplace outPtr dPtr ePtr outWs' dWs eWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
    st.leak = tr ++ deMac8Leak outPtr dPtr ePtr retPc
  have hstep0 : ∀ (eVal : BitVec 32), eVal = eWs[0]'(by omega) →
      Eventually byteStepCTPure Qmac
        ⟨⟨{ d with regs := (d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal },
          Int64.ofNat (0x05f4 + 2 + 2)⟩,
          tr ++ [.fetch (BitVec.ofNat 32 0x05f4) 2, .load (dPtr + BitVec.ofNat 32 (4 * 0)) .W32] ++
            [.fetch (BitVec.ofNat 32 (0x05f4 + 2)) 2, .load (ePtr + BitVec.ofNat 32
              (4 * 0)) .W32]⟩ := by
    intro eVal heVal
    refine aluBlockPure_bind (block := deMac0A) hro (by decide) (P := deMacStepAPost _)
      (deMacStepA_eval _ _) fun rfA eA => ?_
    rw [show blockBytes deMac0A = 20 by decide]
    rcases eA with ⟨eA1, eA2, eA3, _, eA8, eA9, eA10, eA11, eA12, eA13, eA15, eA26⟩
    dsimp only at eA1 eA2 eA3 eA8 eA9 eA10 eA11 eA12 eA13 eA15 eA26
    have hIn :
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x1 = d.regs.get .x1 ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x2 = d.regs.get .x2 ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x8 = u ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x9 = v ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x10 = outPtr ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x11 = dPtr ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x12 = ePtr ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x13 = dWs[0]'(by omega) ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x14 = eWs[0]'(by omega) ∧
        ((d.regs.set .x13 (dWs[0]'(by omega))).set .x14 eVal).get .x26 = retPc := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rf_norm
         try (first | exact heVal | assumption | rfl))
    simp only [hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
      hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2.2.1,
        hIn.2.2.2.2.2.2.2.2.2] at eA1 eA2 eA3 eA8 eA9 eA10 eA11 eA12 eA13 eA15 eA26
    refine aluBlockPure_sound (block := [(4, ⟨.SLTU .x13 .x15 .x13⟩)]) hro (by decide) ?_
    rw [show blockBytes [(4, ⟨.SLTU .x13 .x15 .x13⟩)] = 4 by decide]
    have hmemO : d.dmem =⋆ wordsAt outPtr outWs ⋆
        ((if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
      cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hmem ⊢ <;>
        fperm hmem
    refine pure_step_sw (sz := 2) (rs2 := .x15) (rs1 := .x10) (imm := 0)
      (base := outPtr) (ws := outWs) (i := 0) (by decide) (by decide) (by decide)
      (by rf_norm [eA10, h0i]) (by omega) (by omega) hoAl0 hmemO fun dm0 hdm0 =>
      ⟨⟨wordsAt outPtr (outWs.set 0 _) ⋆
        (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
        fperm% hdm0⟩, ?_⟩
    have hro0 : RodataInv dm0 :=
      ⟨wordsAt outPtr (outWs.set 0 _) ⋆
        (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
        fperm% hdm0⟩
    refine aluBlockPure_sound (block := deMac0B) hro0 (by decide) ?_
    rw [show blockBytes deMac0B = 6 by decide]
    have hmac0 : ((u * dWs[0]'(by omega) + v * eWs[0]'(by omega)).toNat : Int) +
        (2 ^ 32 : Int) * (rvMulhsu u (dWs[0]'(by omega)) + rvMulhsu v (eWs[0]'(by omega)) +
          (if (u * dWs[0]'(by omega) + v * eWs[0]'(by omega)).ult (v * eWs[0]'(by
            omega)) then 1#32 else 0#32)).toInt =
        u.toInt * ((dWs[0]'(by omega)).toNat : Int) + v.toInt * ((eWs[0]'(by omega)).toNat : Int) ∧
        (rvMulhsu u (dWs[0]'(by omega)) + rvMulhsu v (eWs[0]'(by omega)) +
          (if (u * dWs[0]'(by omega) + v * eWs[0]'(by omega)).ult (v * eWs[0]'(by
            omega)) then 1#32 else 0#32)).toInt.natAbs ≤ 2 ^ 30 := by
      have hm := signed_mac2_u_step_exact u v (dWs[0]'(by omega)) (eWs[0]'(by omega)) 0#32 huv (by
        decide)
      dsimp only at hm
      rw [rvMulhsu_eq_extract, rvMulhsu_eq_extract]
      have h0s : (0#32 : BitVec 32).sshiftRight 31 = 0#32 := by decide
      have h0u : ∀ w : BitVec 32, w.ult 0#32 = false := fun w => by simp [BitVec.ult]
      simp only [h0s, BitVec.zero_add, BitVec.add_zero, h0u, Bool.false_eq_true, ↓reduceIte,
        show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at hm
      exact hm
    have h0w : ((evalAluBlock (0x05f4 + 2 + 2 + 20) [(4, ⟨.SLTU .x13 .x15 .x13⟩)] rfA).get .x15) =
        u * dWs[0]'(by omega) + v * eWs[0]'(by omega) := by rf_norm [eA15]
    have h5_0 : (evalAluBlock (0x05f4 + 2 + 2 + 20 + 4 + 2) deMac0B
        (evalAluBlock (0x05f4 + 2 + 2 + 20) [(4, ⟨.SLTU .x13 .x15 .x13⟩)] rfA)).get .x5 =
        rvMulhsu u (dWs[0]'(by omega)) + rvMulhsu v (eWs[0]'(by omega)) +
          (if (u * dWs[0]'(by omega) + v * eWs[0]'(by omega)).ult (v * eWs[0]'(by
            omega)) then 1#32 else 0#32) := by
      rf_norm [deMac0B, eA3, eA15, eA13, h0i, BitVec.add_zero]
    have hInv0 : (evalWords32 ((outWs.set 0 ((evalAluBlock (0x05f4 + 2 + 2 + 20)
        [(4, ⟨.SLTU .x13 .x15 .x13⟩)] rfA).get .x15)).take 1) : Int) +
        (2 ^ (32 * 1) : Int) * ((evalAluBlock (0x05f4 + 2 + 2 + 20 + 4 + 2) deMac0B
          (evalAluBlock (0x05f4 + 2 + 2 + 20) [(4, ⟨.SLTU .x13 .x15 .x13⟩)] rfA)).get .x5).toInt =
        u.toInt * (evalWords32 (dWs.take 1) : Int) + v.toInt * (evalWords32
          (eWs.take 1) : Int) := by
      rw [evalWords32_take_succ _ (by simp [hoL]), evalWords32_take_succ dWs (by omega),
        evalWords32_take_succ eWs (by omega), List.take_zero, List.take_zero, List.take_zero,
        evalWords32_nil, List.getElem_set_self (by simp [hoL]), h0w, h5_0]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.mul_one]
      exact hmac0.1
    have hmem0 : dm0 =⋆ deMem inplace outPtr dPtr ePtr
        (outWs.set 0 ((evalAluBlock (0x05f4 + 2 + 2 + 20)
          [(4, ⟨.SLTU .x13 .x15 .x13⟩)] rfA).get .x15)) dWs eWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
      cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hdm0 ⊢ <;>
        fperm hdm0
    -- Chain limbs 1..7 via `de_mac_step`
    refine de_mac_step (i := 1) (by decide) (by decide)
      (by simp [hoL]) hdL heL
      (fun h => ⟨(hinp h).1, fun k hk hk1 => by
        rw [List.getElem_set_ne (by omega)]
        have heq := (hinp h).2
        subst heq
        rfl⟩)
      hoAl hdAl heAl
      (by rf_norm [deMac0B, eA10])
      (by rf_norm [deMac0B, eA11])
      (by rf_norm [deMac0B, eA12])
      (by rf_norm [deMac0B, eA8])
      (by rf_norm [deMac0B, eA9])
      huv (by
        rw [h5_0]
        exact hmac0.2) hInv0 hmem0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      fun d1 w1 h1_1 h1_2 h1_26 h1_8 h1_9 h1_10 h1_11 h1_12 h1_c h1_inv h1_m => ?_
    refine de_mac_step (i := 2) (by decide) (by decide)
      (by simp [hoL]) hdL heL
      (fun h => ⟨(hinp h).1, fun k hk hk2 => by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        have heq := (hinp h).2
        subst heq
        rfl⟩)
      hoAl hdAl heAl h1_10 h1_11 h1_12 h1_8 h1_9 huv h1_c h1_inv h1_m
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      fun d2 w2 h2_1 h2_2 h2_26 h2_8 h2_9 h2_10 h2_11 h2_12 h2_c h2_inv h2_m => ?_
    refine de_mac_step (i := 3) (by decide) (by decide)
      (by simp [hoL]) hdL heL
      (fun h => ⟨(hinp h).1, fun k hk hk3 => by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega)]
        have heq := (hinp h).2
        subst heq
        rfl⟩)
      hoAl hdAl heAl h2_10 h2_11 h2_12 h2_8 h2_9 huv h2_c h2_inv h2_m
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      fun d3 w3 h3_1 h3_2 h3_26 h3_8 h3_9 h3_10 h3_11 h3_12 h3_c h3_inv h3_m => ?_
    refine de_mac_step (i := 4) (by decide) (by decide)
      (by simp [hoL]) hdL heL
      (fun h => ⟨(hinp h).1, fun k hk hk4 => by
        simp only [List.getElem_set_ne (show 3 ≠ k by omega), List.getElem_set_ne (show 2 ≠ k by
          omega),
          List.getElem_set_ne (show 1 ≠ k by omega), List.getElem_set_ne (show 0 ≠ k by omega)]
        have heq := (hinp h).2
        subst heq
        rfl⟩)
      hoAl hdAl heAl h3_10 h3_11 h3_12 h3_8 h3_9 huv h3_c h3_inv h3_m
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      fun d4 w4 h4_1 h4_2 h4_26 h4_8 h4_9 h4_10 h4_11 h4_12 h4_c h4_inv h4_m => ?_
    refine de_mac_step (i := 5) (by decide) (by decide)
      (by simp [hoL]) hdL heL
      (fun h => ⟨(hinp h).1, fun k hk hk5 => by
        simp only [List.getElem_set_ne (show 4 ≠ k by omega), List.getElem_set_ne (show 3 ≠ k by
          omega),
          List.getElem_set_ne (show 2 ≠ k by omega), List.getElem_set_ne (show 1 ≠ k by omega),
          List.getElem_set_ne (show 0 ≠ k by omega)]
        have heq := (hinp h).2
        subst heq
        rfl⟩)
      hoAl hdAl heAl h4_10 h4_11 h4_12 h4_8 h4_9 huv h4_c h4_inv h4_m
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      fun d5 w5 h5_1 h5_2 h5_26 h5_8 h5_9 h5_10 h5_11 h5_12 h5_c h5_inv h5_m => ?_
    refine de_mac_step (i := 6) (by decide) (by decide)
      (by simp [hoL]) hdL heL
      (fun h => ⟨(hinp h).1, fun k hk hk6 => by
        simp only [List.getElem_set_ne (show 5 ≠ k by omega), List.getElem_set_ne (show 4 ≠ k by
          omega),
          List.getElem_set_ne (show 3 ≠ k by omega), List.getElem_set_ne (show 2 ≠ k by omega),
          List.getElem_set_ne (show 1 ≠ k by omega), List.getElem_set_ne (show 0 ≠ k by omega)]
        have heq := (hinp h).2
        subst heq
        rfl⟩)
      hoAl hdAl heAl h5_10 h5_11 h5_12 h5_8 h5_9 huv h5_c h5_inv h5_m
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      fun d6 w6 h6_1 h6_2 h6_26 h6_8 h6_9 h6_10 h6_11 h6_12 h6_c h6_inv h6_m => ?_
    refine de_mac_step (i := 7) (by decide) (by decide)
      (by simp [hoL]) hdL heL
      (fun h => ⟨(hinp h).1, fun k hk hk7 => by
        simp only [List.getElem_set_ne (show 6 ≠ k by omega), List.getElem_set_ne (show 5 ≠ k by
          omega),
          List.getElem_set_ne (show 4 ≠ k by omega), List.getElem_set_ne (show 3 ≠ k by omega),
          List.getElem_set_ne (show 2 ≠ k by omega), List.getElem_set_ne (show 1 ≠ k by omega),
          List.getElem_set_ne (show 0 ≠ k by omega)]
        have heq := (hinp h).2
        subst heq
        rfl⟩)
      hoAl hdAl heAl h6_10 h6_11 h6_12 h6_8 h6_9 huv h6_c h6_inv h6_m
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      fun d7 w7 h7_1 h7_2 h7_26 h7_8 h7_9 h7_10 h7_11 h7_12 h7_c h7_inv h7_m => ?_
    have hro7 : RodataInv d7.dmem :=
      ⟨deMem inplace outPtr dPtr ePtr _ dWs eWs ⋆ R, fperm% h7_m⟩
    have hret7 : d7.regs.get .x26 = retPc := by
      rw [h7_26, h6_26, h5_26, h4_26, h3_26, h2_26, h1_26]
      rf_norm [deMac0B, eA26]
    refine pure_step_jr (sz := 2) (rs1 := .x26) (by decide) hro7 (by decide) (by decide) hret7 hev
      (.done _ ?_)
    have htake8 : ∀ (ws : List (BitVec 32)), ws.length = 8 → ws.take 8 = ws :=
      fun ws h => by rw [List.take_of_length_le (by omega)]
    rw [htake8 _ (by simp [hoL]), htake8 dWs hdL, htake8 eWs heL] at h7_inv
    refine ⟨rfl,
      by
        rw [h7_1, h6_1, h5_1, h4_1, h3_1, h2_1, h1_1]
        rf_norm [deMac0B, eA1],
      by
        rw [h7_2, h6_2, h5_2, h4_2, h3_2, h2_2, h1_2]
        rf_norm [deMac0B, eA2],
      h7_8, h7_9, h7_10, h7_c, ⟨_, by simp [hoL], h7_inv, h7_m⟩, ?_⟩
    dsimp only [deMac8Leak]
    rw [show aluBlockLeak (0x05f4 + 2 + 2 + 20) [(4, ⟨.SLTU .x13 .x15 .x13⟩)] =
      [.fetch 0x060c#32 4] from rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  cases hin : inplace
  · have hmemE : d.dmem =⋆ wordsAt ePtr eWs ⋆
        (wordsAt outPtr outWs ⋆ wordsAt dPtr dWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
      rw [hin] at hmem
      simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hmem
      fperm hmem
    refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
      (base := ePtr) (ws := eWs) (i := 0) (by decide) hro (by decide) (by decide)
      (by rf_norm [h12, h0i]) (by omega) (by omega) heAl0 hmemE ?_
    simpa only [Qmac, hin] using hstep0 _ rfl
  · have ⟨heq, hws⟩ := hinp hin
    have hmemE : d.dmem =⋆ wordsAt ePtr outWs ⋆
        (wordsAt dPtr dWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
      rw [hin] at hmem
      simp only [deMem, ↓reduceIte] at hmem
      rw [← heq]
      fperm hmem
    refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
      (base := ePtr) (ws := outWs) (i := 0) (by decide) hro (by decide) (by decide)
      (by rf_norm [h12, h0i]) (by omega) (by omega) heAl0 hmemE ?_
    simpa only [Qmac, hin] using hstep0 _ (by
      subst hws
      rfl)

/-! ## 3. `sg_update_de_n` Fold 1 & Fold 2 (`0x076c..0x095c`) -/

noncomputable def deFold1Init : List (Nat × Instr) := [
  (4, ⟨.AUIPC .x11 (.int64 0)⟩),
  (4, ⟨.ADDI .x11 .x11 (.int64 1884)⟩)
]

noncomputable def deF1L0A : List (Nat × Instr) := [
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (4, ⟨.MUL .x15 .x5 .x14⟩),
  (4, ⟨.MULHSU .x3 .x5 .x14⟩)
]

noncomputable def deF1L0B : List (Nat × Instr) := [
  (2, ⟨.ADD .x13 .x13 .x15⟩),
  (4, ⟨.SLTU .x14 .x13 .x15⟩)
]

noncomputable def deF1MulA : List (Nat × Instr) := [
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (4, ⟨.MUL .x15 .x5 .x14⟩),
  (4, ⟨.MULHSU .x3 .x5 .x14⟩),
  (4, ⟨.SRAI .x7 .x6 31⟩)
]

noncomputable def deF1MulB : List (Nat × Instr) := [
  (2, ⟨.ADD .x13 .x13 .x15⟩),
  (4, ⟨.SLTU .x14 .x13 .x15⟩),
  (2, ⟨.ADD .x13 .x13 .x6⟩)
]

noncomputable def deF1MulC : List (Nat × Instr) := [
  (4, ⟨.SLTU .x15 .x13 .x6⟩),
  (4, ⟨.ADD .x6 .x7 .x3⟩),
  (2, ⟨.ADD .x6 .x6 .x14⟩),
  (2, ⟨.ADD .x6 .x6 .x15⟩)
]

noncomputable def deF1ZeroA : List (Nat × Instr) := [
  (2, ⟨.ADD .x13 .x13 .x6⟩),
  (4, ⟨.SLTU .x14 .x13 .x6⟩),
  (4, ⟨.ADD .x6 .x7 .x14⟩)
]

noncomputable def deF1L6A : List (Nat × Instr) := [
  (4, ⟨.SRAI .x3 .x5 31⟩),
  (4, ⟨.SUB .x15 .x0 .x5⟩),
  (4, ⟨.SRAI .x4 .x15 31⟩),
  (4, ⟨.SRAI .x7 .x6 31⟩)
]

noncomputable def deF1L6B1 : List (Nat × Instr) := [
  (2, ⟨.ADD .x13 .x13 .x6⟩),
  (4, ⟨.SLTU .x14 .x13 .x6⟩),
  (4, ⟨.ADD .x6 .x7 .x14⟩),
  (4, ⟨.ADD .x13 .x13 .x15⟩)
]

noncomputable def deF1L6B2 : List (Nat × Instr) := [
  (4, ⟨.SLTU .x14 .x13 .x15⟩),
  (2, ⟨.ADD .x6 .x6 .x4⟩),
  (2, ⟨.ADD .x6 .x6 .x14⟩)
]

noncomputable def deF1L7A : List (Nat × Instr) := [
  (2, ⟨.ADD .x13 .x13 .x6⟩),
  (4, ⟨.SLTU .x14 .x13 .x6⟩),
  (4, ⟨.ADD .x6 .x7 .x14⟩),
  (4, ⟨.ADD .x13 .x13 .x5⟩)
]

noncomputable def deF1L7B : List (Nat × Instr) := [
  (4, ⟨.SLTU .x14 .x13 .x5⟩),
  (2, ⟨.ADD .x6 .x6 .x3⟩)
]

noncomputable def deF2Init : List (Nat × Instr) := [
  (4, ⟨.SRAI .x3 .x5 31⟩),
  (4, ⟨.SUB .x14 .x0 .x5⟩),
  (4, ⟨.OR .x14 .x14 .x5⟩),
  (4, ⟨.ANDI .x6 .x3 (.int64 1)⟩),
  (4, ⟨.SRAI .x4 .x14 31⟩)
]

noncomputable def deF2LoA : List (Nat × Instr) := [
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (4, ⟨.AND .x14 .x14 .x4⟩),
  (4, ⟨.XOR .x14 .x14 .x3⟩)
]

noncomputable def deF2LoB : List (Nat × Instr) := [
  (2, ⟨.ADD .x13 .x13 .x14⟩),
  (4, ⟨.SLTU .x7 .x13 .x14⟩),
  (2, ⟨.ADD .x13 .x13 .x6⟩)
]

noncomputable def deF2LoC : List (Nat × Instr) := [
  (4, ⟨.SLTU .x6 .x13 .x6⟩),
  (2, ⟨.ADD .x6 .x6 .x7⟩),
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)
]

noncomputable def deF2MidA : List (Nat × Instr) := [
  (2, ⟨.ADD .x13 .x13 .x3⟩),
  (4, ⟨.SLTU .x7 .x13 .x3⟩),
  (2, ⟨.ADD .x13 .x13 .x6⟩)
]

noncomputable def deF2MidB : List (Nat × Instr) := [
  (4, ⟨.SLTU .x6 .x13 .x6⟩),
  (2, ⟨.ADD .x6 .x6 .x7⟩),
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)
]

noncomputable def deF2L6B : List (Nat × Instr) := [
  (4, ⟨.SLTU .x6 .x13 .x6⟩),
  (2, ⟨.ADD .x6 .x6 .x7⟩)
]

noncomputable def deF2L7A : List (Nat × Instr) := [
  (2, ⟨.ADD .x13 .x13 .x3⟩),
  (2, ⟨.ADD .x13 .x13 .x6⟩)
]

noncomputable def deF1MulStepLeak (outPtr : BitVec 32) (i : Nat) : LeakTrace 32 :=
  let off := 0x0794 + 0x28 * (i - 1)
  [.fetch (BitVec.ofNat 32 off) 2, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 2) deF1MulA ++
  [.fetch (BitVec.ofNat 32 (off + 0x10)) 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 0x12) deF1MulB ++
  [.fetch (BitVec.ofNat 32 (off + 0x1a)) 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 0x1c) deF1MulC

noncomputable def deF1ZeroStepLeak (outPtr : BitVec 32) (i : Nat) : LeakTrace 32 :=
  let off := 0x080c + 0x14 * (i - 4)
  [.fetch (BitVec.ofNat 32 off) 4,
   .fetch (BitVec.ofNat 32 (off + 4)) 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 6) deF1ZeroA ++
  [.fetch (BitVec.ofNat 32 (off + 0x10)) 4, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32]

noncomputable def deF2LoStepLeak (outPtr : BitVec 32) (i : Nat) : LeakTrace 32 :=
  let off := 0x0894 + 0x20 * i
  [.fetch (BitVec.ofNat 32 off) 2, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 2) deF2LoA ++
  [.fetch (BitVec.ofNat 32 (off + 0x0c)) 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 0x0e) deF2LoB ++
  [.fetch (BitVec.ofNat 32 (off + 0x16)) 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 0x18) deF2LoC

noncomputable def deF2MidStepLeak (outPtr : BitVec 32) (i : Nat) : LeakTrace 32 :=
  let off := 0x0914 + 0x14 * (i - 4)
  [.fetch (BitVec.ofNat 32 off) 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 2) deF2MidA ++
  [.fetch (BitVec.ofNat 32 (off + 0x0a)) 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
  aluBlockLeak (off + 0x0c) deF2MidB

/-- Public-only CT leak trace of `sg_update_de_n` (`0x076c..0x095c`). -/
noncomputable def sgUpdateDeNLeak (outPtr dPtr ePtr retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x076c#32 4, .jump] ++
  deMac8Leak outPtr dPtr ePtr 0x0770#32 ++
  aluBlockLeak 0x0770 deFold1Init ++
  [.fetch 0x0778#32 2, .load (0x0ecc#32 + 0#32) .W32] ++
  aluBlockLeak 0x077a deF1L0A ++
  [.fetch 0x0784#32 2, .load (outPtr + 0#32) .W32] ++
  aluBlockLeak 0x0786 deF1L0B ++
  [.fetch 0x078c#32 4, .store (outPtr + 0#32) .W32, .fetch 0x0790#32 4] ++
  deF1MulStepLeak outPtr 1 ++ deF1MulStepLeak outPtr 2 ++ deF1MulStepLeak outPtr 3 ++
  deF1ZeroStepLeak outPtr 4 ++ deF1ZeroStepLeak outPtr 5 ++
  aluBlockLeak 0x0834 deF1L6A ++
  [.fetch 0x0844#32 2, .load (outPtr + 24#32) .W32] ++
  aluBlockLeak 0x0846 deF1L6B1 ++ aluBlockLeak 0x0854 deF1L6B2 ++
  [.fetch 0x085c#32 4, .store (outPtr + 24#32) .W32,
   .fetch 0x0860#32 4, .fetch 0x0864#32 2, .load (outPtr + 28#32) .W32] ++
  aluBlockLeak 0x0866 deF1L7A ++ aluBlockLeak 0x0874 deF1L7B ++
  [.fetch 0x087a#32 2, .store (outPtr + 28#32) .W32, .fetch 0x087c#32 4] ++
  aluBlockLeak 0x0880 deF2Init ++
  deF2LoStepLeak outPtr 0 ++ deF2LoStepLeak outPtr 1 ++
  deF2LoStepLeak outPtr 2 ++ deF2LoStepLeak outPtr 3 ++
  deF2MidStepLeak outPtr 4 ++ deF2MidStepLeak outPtr 5 ++
  [.fetch 0x093c#32 4, .fetch 0x0940#32 2, .load (outPtr + 24#32) .W32] ++
  aluBlockLeak 0x0942 deF2LoB ++
  [.fetch 0x094a#32 2, .store (outPtr + 24#32) .W32] ++
  aluBlockLeak 0x094c deF2L6B ++
  [.fetch 0x0952#32 2, .load (outPtr + 28#32) .W32] ++
  aluBlockLeak 0x0954 deF2L7A ++
  [.fetch 0x0958#32 2, .store (outPtr + 28#32) .W32,
   .fetch 0x095a#32 2, .jalr retPc]

private theorem de_f1_mul_step {i : Nat} {outPtr q0 : BitVec 32}
    {outWs : List (BitVec 32)} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (hoL : outWs.length = 8) (hoAl : outPtr.toNat % 4 = 0)
    (h10 : d.regs.get .x10 = outPtr) (h11 : d.regs.get .x11 = 0x0ecc#32)
    (h5 : d.regs.get .x5 = q0) (hq0 : q0.toInt.natAbs ≤ 2 ^ 30)
    (hcB : (d.regs.get .x6).toInt.natAbs ≤ 2 ^ 30)
    (hmem : d.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (hfdK : phaseBFetchDecodeFast (0x0794 + 0x28 * (i - 1)) =
      some (2, ⟨.LW .x14 ⟨.x11, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpK : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0794 + 0x28 * (i - 1))) = true)
    (hblkA : checkPhaseBAluBlock (0x0794 + 0x28 * (i - 1) + 2) deF1MulA = true)
    (hfdL : phaseBFetchDecodeFast (0x0794 + 0x28 * (i - 1) + 0x10) =
      some (2, ⟨.LW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpL : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0794 + 0x28 * (i - 1) + 0x10)) = true)
    (hblkB : checkPhaseBAluBlock (0x0794 + 0x28 * (i - 1) + 0x12) deF1MulB = true)
    (hfdS : phaseBFetchDecodeFast (0x0794 + 0x28 * (i - 1) + 0x1a) =
      some (2, ⟨.SW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpS : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0794 + 0x28 * (i - 1) + 0x1a)) = true)
    (hblkC : checkPhaseBAluBlock (0x0794 + 0x28 * (i - 1) + 0x1c) deF1MulC = true)
    (hcont : ∀ (d' : MachineData 32) (w : BitVec 32),
      d'.regs.get .x1 = d.regs.get .x1 → d'.regs.get .x2 = d.regs.get .x2 →
      d'.regs.get .x8 = d.regs.get .x8 → d'.regs.get .x9 = d.regs.get .x9 →
      d'.regs.get .x10 = outPtr → d'.regs.get .x11 = 0x0ecc#32 → d'.regs.get .x5 = q0 →
      (d'.regs.get .x6).toInt.natAbs ≤ 2 ^ 30 →
      (w.toNat : Int) + (2 ^ 32 : Int) * (d'.regs.get .x6).toInt =
        ((outWs[i]'(by omega)).toNat : Int) +
          q0.toInt * ((phaseBKnWords[i]'(by
            simp [phaseBKnWords]
            omega)).toNat : Int) +
          (d.regs.get .x6).toInt →
      (d'.dmem =⋆ wordsAt outPtr (outWs.set i w) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure Q
        ⟨⟨d', Int64.ofNat (0x0794 + 0x28 * i)⟩, tr ++ deF1MulStepLeak outPtr i⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat (0x0794 + 0x28 * (i - 1))⟩, tr⟩ := by
  let off := 0x0794 + 0x28 * (i - 1)
  have hro : RodataInv d.dmem := ⟨wordsAt outPtr outWs ⋆ R, fperm% hmem⟩
  have h4i : (Int64.ofNat (4 * i)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i) :=
    int64_ofNat_setWidth32 (by omega)
  have hkAl : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hkEq : phaseBRodataWords[i]'(by
    simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
    omega) =
      phaseBKnWords[i]'(by
        simp [phaseBKnWords]
        omega) := by
    simp only [phaseBRodataWords, List.getElem_append_left (show i < phaseBKnWords.length by
      simp [phaseBKnWords]
      omega)]
  refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x11) (imm := Int64.ofNat (4 * i))
    (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := wordsAt outPtr outWs ⋆ R) (i := i)
    (by omega) hro hfdK hpK
    (by rw [h11, h4i]) (by
      simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
      omega)
    (by decide) hkAl (fperm% hmem) ?_
  refine aluBlockPure_sound (block := deF1MulA) hro hblkA ?_
  rw [show blockBytes deF1MulA = 14 by decide, show off + 2 + 14 = off + 0x10 by omega]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
    (base := outPtr) (ws := outWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
    (by omega) hro hfdL hpL
    (by rf_norm [deF1MulA, h10, h4i])
    (by omega) (by omega) hoAlI (fperm% hmem) ?_
  rw [show off + 0x10 + 2 = off + 0x12 by omega]
  refine aluBlockPure_sound (block := deF1MulB) hro hblkB ?_
  rw [show blockBytes deF1MulB = 8 by decide, show off + 0x12 + 8 = off + 0x1a by omega]
  refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
    (base := outPtr) (ws := outWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
    (by omega) hfdS hpS
    (by rf_norm [deF1MulB, deF1MulA, h10, h4i])
    (by omega) (by omega) hoAlI (fperm% hmem) fun dm1 hdm1 =>
    ⟨⟨wordsAt outPtr (outWs.set i _) ⋆ R, fperm% hdm1⟩, ?_⟩
  have hro1 : RodataInv dm1 := ⟨wordsAt outPtr (outWs.set i _) ⋆ R, fperm% hdm1⟩
  rw [show off + 0x1a + 2 = off + 0x1c by omega]
  refine aluBlockPure_sound (block := deF1MulC) hro1 hblkC ?_
  rw [show blockBytes deF1MulC = 12 by decide, show off + 0x1c + 12 = 0x0794 + 0x28 * i by omega]
  have hmac := signed_mac1_u_exact q0 (phaseBKnWords[i]'(by
    simp [phaseBKnWords]
    omega))
    (outWs[i]'(by omega)) (d.regs.get .x6) hq0 hcB
  dsimp only at hmac
  let kVal := phaseBRodataWords[i]'(by
    simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
    omega)
  have hwVal : (evalAluBlock (off + 0x12) deF1MulB
      ((evalAluBlock (off + 2) deF1MulA (d.regs.set .x14 kVal)).set .x13 (outWs[i]'(by
        omega)))).get .x13 =
      outWs[i]'(by omega) + q0 * (phaseBKnWords[i]'(by
        simp [phaseBKnWords]
        omega)) + d.regs.get .x6 := by
    rf_norm [kVal, deF1MulB, deF1MulA, h5, hkEq]
  have hcVal : (evalAluBlock (off + 0x1c) deF1MulC (evalAluBlock (off + 0x12) deF1MulB
      ((evalAluBlock (off + 2) deF1MulA (d.regs.set .x14 kVal)).set .x13 (outWs[i]'(by
        omega))))).get .x6 =
      (d.regs.get .x6).sshiftRight 31 + rvMulhsu q0 (phaseBKnWords[i]'(by
        simp [phaseBKnWords]
        omega)) +
        (if (outWs[i]'(by omega) + q0 * phaseBKnWords[i]'(by
          simp [phaseBKnWords]
          omega)).ult
            (q0 * phaseBKnWords[i]'(by
              simp [phaseBKnWords]
              omega)) then 1#32 else 0#32) +
        (if (outWs[i]'(by omega) + q0 * phaseBKnWords[i]'(by
          simp [phaseBKnWords]
          omega) +
            d.regs.get .x6).ult (d.regs.get .x6) then 1#32 else 0#32) := by
    rf_norm [kVal, deF1MulC, deF1MulB, deF1MulA, h5, hkEq]
  have hlkEq : tr ++ [.fetch (BitVec.ofNat 32 off) 2, .load (0x0ecc#32 + BitVec.ofNat 32
    (4 * i)) .W32] ++
      aluBlockLeak (off + 2) deF1MulA ++
      [.fetch (BitVec.ofNat 32 (off + 0x10)) 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
      aluBlockLeak (off + 0x12) deF1MulB ++
      [.fetch (BitVec.ofNat 32 (off + 0x1a)) 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
      aluBlockLeak (off + 0x1c) deF1MulC =
      tr ++ deF1MulStepLeak outPtr i := by
    dsimp only [deF1MulStepLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, off]
  rw [hlkEq]
  exact hcont _ ((evalAluBlock (off + 0x12) deF1MulB
      ((evalAluBlock (off + 2) deF1MulA (d.regs.set .x14 kVal)).set .x13 (outWs[i]'(by
        omega)))).get .x13)
    (by rf_norm [deF1MulC, deF1MulB, deF1MulA])
    (by rf_norm [deF1MulC, deF1MulB, deF1MulA])
    (by rf_norm [deF1MulC, deF1MulB, deF1MulA])
    (by rf_norm [deF1MulC, deF1MulB, deF1MulA])
    (by rf_norm [deF1MulC, deF1MulB, deF1MulA, h10])
    (by rf_norm [deF1MulC, deF1MulB, deF1MulA, h11])
    (by rf_norm [deF1MulC, deF1MulB, deF1MulA, h5])
    (by
      dsimp only [kVal] at hcVal
      rw [hcVal]
      exact hmac.2)
    (by
      dsimp only [kVal] at hwVal hcVal
      rw [hwVal, hcVal]
      exact hmac.1)
    (fperm% hdm1)

private theorem de_f1_zero_step {i : Nat} {outPtr q0 : BitVec 32}
    {outWs : List (BitVec 32)} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hi4 : 4 ≤ i) (hi5 : i ≤ 5) (hoL : outWs.length = 8) (hoAl : outPtr.toNat % 4 = 0)
    (h10 : d.regs.get .x10 = outPtr) (h11 : d.regs.get .x11 = 0x0ecc#32)
    (h5 : d.regs.get .x5 = q0) (hcB : (d.regs.get .x6).toInt.natAbs ≤ 2 ^ 30)
    (hmem : d.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (hblk0 : checkPhaseBAluBlock (0x080c + 0x14 * (i - 4)) [(4, ⟨.SRAI .x7 .x6 31⟩)] = true)
    (hfdL : phaseBFetchDecodeFast (0x080c + 0x14 * (i - 4) + 4) =
      some (2, ⟨.LW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpL : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x080c + 0x14 * (i - 4) + 4)) = true)
    (hblkA : checkPhaseBAluBlock (0x080c + 0x14 * (i - 4) + 6) deF1ZeroA = true)
    (hfdS : phaseBFetchDecodeFast (0x080c + 0x14 * (i - 4) + 0x10) =
      some (4, ⟨.SW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpS : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x080c + 0x14 * (i - 4) + 0x10)) = true)
    (hcont : ∀ (d' : MachineData 32) (w : BitVec 32),
      d'.regs.get .x1 = d.regs.get .x1 → d'.regs.get .x2 = d.regs.get .x2 →
      d'.regs.get .x8 = d.regs.get .x8 → d'.regs.get .x9 = d.regs.get .x9 →
      d'.regs.get .x10 = outPtr → d'.regs.get .x11 = 0x0ecc#32 → d'.regs.get .x5 = q0 →
      (d'.regs.get .x6).toInt.natAbs ≤ 1 →
      (w.toNat : Int) + (2 ^ 32 : Int) * (d'.regs.get .x6).toInt =
        ((outWs[i]'(by omega)).toNat : Int) + (d.regs.get .x6).toInt →
      (d'.dmem =⋆ wordsAt outPtr (outWs.set i w) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure Q
        ⟨⟨d', Int64.ofNat (0x080c + 0x14 * (i - 3))⟩, tr ++ deF1ZeroStepLeak outPtr i⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat (0x080c + 0x14 * (i - 4))⟩, tr⟩ := by
  let off := 0x080c + 0x14 * (i - 4)
  have hro : RodataInv d.dmem := ⟨wordsAt outPtr outWs ⋆ R, fperm% hmem⟩
  have h4i : (Int64.ofNat (4 * i)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i) :=
    int64_ofNat_setWidth32 (by omega)
  have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  refine aluBlockPure_sound (block := [(4, ⟨.SRAI .x7 .x6 31⟩)]) hro hblk0 ?_
  rw [show blockBytes [(4, ⟨.SRAI .x7 .x6 31⟩)] = 4 by decide]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
    (base := outPtr) (ws := outWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
    (by omega) hro hfdL hpL
    (by rf_norm [h10, h4i]) (by omega) (by omega) hoAlI (fperm% hmem) ?_
  rw [show off + 4 + 2 = off + 6 by omega]
  refine aluBlockPure_sound (block := deF1ZeroA) hro hblkA ?_
  rw [show blockBytes deF1ZeroA = 10 by decide, show off + 6 + 10 = off + 0x10 by omega]
  refine pure_step_sw (sz := 4) (rs2 := .x13) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
    (base := outPtr) (ws := outWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
    (by omega) hfdS hpS
    (by rf_norm [deF1ZeroA, h10, h4i])
    (by omega) (by omega) hoAlI (fperm% hmem) fun dm1 hdm1 =>
    ⟨⟨wordsAt outPtr (outWs.set i _) ⋆ R, fperm% hdm1⟩, ?_⟩
  rw [show off + 0x10 + 4 = 0x080c + 0x14 * (i - 3) by omega]
  have ha := signed_add1_exact (outWs[i]'(by omega)) (d.regs.get .x6) hcB
  dsimp only at ha
  have hwVal : (evalAluBlock (off + 6) deF1ZeroA ((evalAluBlock off [(4, ⟨.SRAI .x7 .x6 31⟩)]
      d.regs).set .x13 (outWs[i]'(by omega)))).get .x13 = outWs[i]'(by omega) + d.regs.get .x6 := by
    rf_norm [deF1ZeroA]
  have hcVal : (evalAluBlock (off + 6) deF1ZeroA ((evalAluBlock off [(4, ⟨.SRAI .x7 .x6 31⟩)]
      d.regs).set .x13 (outWs[i]'(by omega)))).get .x6 =
      (d.regs.get .x6).sshiftRight 31 +
        (if (outWs[i]'(by omega) + d.regs.get .x6).ult (d.regs.get .x6) then 1#32 else 0#32) := by
    rf_norm [deF1ZeroA]
  have hlkEq : tr ++ aluBlockLeak off [(4, ⟨.SRAI .x7 .x6 31⟩)] ++
      [.fetch (BitVec.ofNat 32 (off + 4)) 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
      aluBlockLeak (off + 6) deF1ZeroA ++
      [.fetch (BitVec.ofNat 32 (off + 0x10)) 4, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] =
      tr ++ deF1ZeroStepLeak outPtr i := by
    dsimp only [deF1ZeroStepLeak]
    rw [show aluBlockLeak off [(4, ⟨.SRAI .x7 .x6 31⟩)] = [.fetch (BitVec.ofNat 32 off) 4] from rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append, off]
  rw [hlkEq]
  exact hcont _ ((evalAluBlock (off + 6) deF1ZeroA ((evalAluBlock off [(4, ⟨.SRAI .x7 .x6 31⟩)]
      d.regs).set .x13 (outWs[i]'(by omega)))).get .x13)
    (by rf_norm [deF1ZeroA]) (by rf_norm [deF1ZeroA])
    (by rf_norm [deF1ZeroA]) (by rf_norm [deF1ZeroA])
    (by rf_norm [deF1ZeroA, h10])
    (by rf_norm [deF1ZeroA, h11])
    (by rf_norm [deF1ZeroA, h5])
    (by
      rw [hcVal]
      exact ha.2) (by
        rw [hwVal, hcVal]
        exact ha.1) (fperm% hdm1)

private theorem de_f2_lo_step {i : Nat} {outPtr m3 m4 : BitVec 32}
    {outWs : List (BitVec 32)} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hi3 : i ≤ 3) (hoL : outWs.length = 8) (hoAl : outPtr.toNat % 4 = 0)
    (h10 : d.regs.get .x10 = outPtr) (h11 : d.regs.get .x11 = 0x0ecc#32)
    (h3 : d.regs.get .x3 = m3) (h4 : d.regs.get .x4 = m4)
    (hcB : (d.regs.get .x6).toNat ≤ 1)
    (hmem : d.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (hfdK : phaseBFetchDecodeFast (0x0894 + 0x20 * i) =
      some (2, ⟨.LW .x14 ⟨.x11, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpK : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0894 + 0x20 * i)) = true)
    (hblkA : checkPhaseBAluBlock (0x0894 + 0x20 * i + 2) deF2LoA = true)
    (hfdL : phaseBFetchDecodeFast (0x0894 + 0x20 * i + 0x0c) =
      some (2, ⟨.LW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpL : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0894 + 0x20 * i + 0x0c)) = true)
    (hblkB : checkPhaseBAluBlock (0x0894 + 0x20 * i + 0x0e) deF2LoB = true)
    (hfdS : phaseBFetchDecodeFast (0x0894 + 0x20 * i + 0x16) =
      some (2, ⟨.SW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpS : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0894 + 0x20 * i + 0x16)) = true)
    (hblkC : checkPhaseBAluBlock (0x0894 + 0x20 * i + 0x18) deF2LoC = true)
    (hcont : ∀ (d' : MachineData 32) (w : BitVec 32),
      d'.regs.get .x1 = d.regs.get .x1 → d'.regs.get .x2 = d.regs.get .x2 →
      d'.regs.get .x8 = d.regs.get .x8 → d'.regs.get .x9 = d.regs.get .x9 →
      d'.regs.get .x10 = outPtr → d'.regs.get .x11 = 0x0ecc#32 →
      d'.regs.get .x3 = m3 → d'.regs.get .x4 = m4 →
      (d'.regs.get .x6).toNat ≤ 1 →
      w.toNat + 2 ^ 32 * (d'.regs.get .x6).toNat =
        (outWs[i]'(by omega)).toNat +
          (((phaseBKnWords[i]'(by
            simp [phaseBKnWords]
            omega)) &&& m4) ^^^ m3).toNat +
          (d.regs.get .x6).toNat →
      (d'.dmem =⋆ wordsAt outPtr (outWs.set i w) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure Q
        ⟨⟨d', Int64.ofNat (0x0894 + 0x20 * (i + 1))⟩, tr ++ deF2LoStepLeak outPtr i⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat (0x0894 + 0x20 * i)⟩, tr⟩ := by
  let off := 0x0894 + 0x20 * i
  have hro : RodataInv d.dmem := ⟨wordsAt outPtr outWs ⋆ R, fperm% hmem⟩
  have h4i : (Int64.ofNat (4 * i)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i) :=
    int64_ofNat_setWidth32 (by omega)
  have hkAl : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hkEq : phaseBRodataWords[i]'(by
    simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
    omega) =
      phaseBKnWords[i]'(by
        simp [phaseBKnWords]
        omega) := by
    simp only [phaseBRodataWords, List.getElem_append_left (show i < phaseBKnWords.length by
      simp [phaseBKnWords]
      omega)]
  refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x11) (imm := Int64.ofNat (4 * i))
    (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := wordsAt outPtr outWs ⋆ R) (i := i)
    (by omega) hro hfdK hpK
    (by rw [h11, h4i]) (by
      simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
      omega)
    (by decide) hkAl (fperm% hmem) ?_
  refine aluBlockPure_sound (block := deF2LoA) hro hblkA ?_
  rw [show blockBytes deF2LoA = 10 by decide, show off + 2 + 10 = off + 0x0c by omega]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
    (base := outPtr) (ws := outWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
    (by omega) hro hfdL hpL
    (by rf_norm [deF2LoA, h10, h4i])
    (by omega) (by omega) hoAlI (fperm% hmem) ?_
  rw [show off + 0x0c + 2 = off + 0x0e by omega]
  refine aluBlockPure_sound (block := deF2LoB) hro hblkB ?_
  rw [show blockBytes deF2LoB = 8 by decide, show off + 0x0e + 8 = off + 0x16 by omega]
  refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
    (base := outPtr) (ws := outWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
    (by omega) hfdS hpS
    (by rf_norm [deF2LoB, deF2LoA, h10, h4i])
    (by omega) (by omega) hoAlI (fperm% hmem) fun dm1 hdm1 =>
    ⟨⟨wordsAt outPtr (outWs.set i _) ⋆ R, fperm% hdm1⟩, ?_⟩
  have hro1 : RodataInv dm1 := ⟨wordsAt outPtr (outWs.set i _) ⋆ R, fperm% hdm1⟩
  rw [show off + 0x16 + 2 = off + 0x18 by omega]
  refine aluBlockPure_sound (block := deF2LoC) hro1 hblkC ?_
  rw [show blockBytes deF2LoC = 8 by decide, show off + 0x18 + 8 = 0x0894 + 0x20 * (i + 1) by omega]
  let addW := ((phaseBKnWords[i]'(by
    simp [phaseBKnWords]
    omega)) &&& m4) ^^^ m3
  have ha := unsigned_add_carry_exact (outWs[i]'(by omega)) addW (d.regs.get .x6) hcB
  dsimp only at ha
  let kVal := phaseBRodataWords[i]'(by
    simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
    omega)
  have hwVal : (evalAluBlock (off + 0x0e) deF2LoB ((evalAluBlock (off + 2) deF2LoA
      (d.regs.set .x14 kVal)).set .x13 (outWs[i]'(by omega)))).get .x13 =
      outWs[i]'(by omega) + addW + d.regs.get .x6 := by
    rf_norm [kVal, deF2LoB, deF2LoA, addW, h3, h4, hkEq]
  have hcVal : (evalAluBlock (off + 0x18) deF2LoC (evalAluBlock (off + 0x0e) deF2LoB
      ((evalAluBlock (off + 2) deF2LoA (d.regs.set .x14 kVal)).set .x13 (outWs[i]'(by
        omega))))).get .x6 =
      (if (outWs[i]'(by omega) + addW + d.regs.get .x6).ult (d.regs.get .x6) then 1#32 else 0#32) +
      (if (outWs[i]'(by omega) + addW).ult addW then 1#32 else 0#32) := by
    rf_norm [kVal, deF2LoC, deF2LoB, deF2LoA, addW, h3, h4, hkEq]
  have hlkEq : tr ++ [.fetch (BitVec.ofNat 32 off) 2, .load (0x0ecc#32 + BitVec.ofNat 32
    (4 * i)) .W32] ++
      aluBlockLeak (off + 2) deF2LoA ++
      [.fetch (BitVec.ofNat 32 (off + 0x0c)) 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
      aluBlockLeak (off + 0x0e) deF2LoB ++
      [.fetch (BitVec.ofNat 32 (off + 0x16)) 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
      aluBlockLeak (off + 0x18) deF2LoC =
      tr ++ deF2LoStepLeak outPtr i := by
    dsimp only [deF2LoStepLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, off]
  rw [hlkEq]
  exact hcont _ ((evalAluBlock (off + 0x0e) deF2LoB ((evalAluBlock (off + 2) deF2LoA
      (d.regs.set .x14 kVal)).set .x13 (outWs[i]'(by omega)))).get .x13)
    (by rf_norm [deF2LoC, deF2LoB, deF2LoA])
    (by rf_norm [deF2LoC, deF2LoB, deF2LoA])
    (by rf_norm [deF2LoC, deF2LoB, deF2LoA])
    (by rf_norm [deF2LoC, deF2LoB, deF2LoA])
    (by rf_norm [deF2LoC, deF2LoB, deF2LoA, h10])
    (by rf_norm [deF2LoC, deF2LoB, deF2LoA, h11])
    (by rf_norm [deF2LoC, deF2LoB, deF2LoA, h3])
    (by rf_norm [deF2LoC, deF2LoB, deF2LoA, h4])
    (by
      dsimp only [kVal] at hcVal
      rw [hcVal]
      exact ha.2)
    (by
      dsimp only [kVal] at hwVal hcVal
      rw [hwVal, hcVal]
      exact ha.1)
    (fperm% hdm1)

private theorem de_f2_mid_step {i : Nat} {outPtr m3 m4 : BitVec 32}
    {outWs : List (BitVec 32)} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hi4 : 4 ≤ i) (hi5 : i ≤ 5) (hoL : outWs.length = 8) (hoAl : outPtr.toNat % 4 = 0)
    (h10 : d.regs.get .x10 = outPtr) (h3 : d.regs.get .x3 = m3) (h4 : d.regs.get .x4 = m4)
    (hcB : (d.regs.get .x6).toNat ≤ 1)
    (hmem : d.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (hfdL : phaseBFetchDecodeFast (0x0914 + 0x14 * (i - 4)) =
      some (2, ⟨.LW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpL : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0914 + 0x14 * (i - 4))) = true)
    (hblkA : checkPhaseBAluBlock (0x0914 + 0x14 * (i - 4) + 2) deF2MidA = true)
    (hfdS : phaseBFetchDecodeFast (0x0914 + 0x14 * (i - 4) + 0x0a) =
      some (2, ⟨.SW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpS : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0914 + 0x14 * (i - 4) + 0x0a)) = true)
    (hblkB : checkPhaseBAluBlock (0x0914 + 0x14 * (i - 4) + 0x0c) deF2MidB = true)
    (hcont : ∀ (d' : MachineData 32) (w : BitVec 32),
      d'.regs.get .x1 = d.regs.get .x1 → d'.regs.get .x2 = d.regs.get .x2 →
      d'.regs.get .x8 = d.regs.get .x8 → d'.regs.get .x9 = d.regs.get .x9 →
      d'.regs.get .x10 = outPtr → d'.regs.get .x3 = m3 → d'.regs.get .x4 = m4 →
      (d'.regs.get .x6).toNat ≤ 1 →
      w.toNat + 2 ^ 32 * (d'.regs.get .x6).toNat =
        (outWs[i]'(by omega)).toNat + m3.toNat + (d.regs.get .x6).toNat →
      (d'.dmem =⋆ wordsAt outPtr (outWs.set i w) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure Q
        ⟨⟨d', Int64.ofNat (0x0914 + 0x14 * (i - 3))⟩, tr ++ deF2MidStepLeak outPtr i⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat (0x0914 + 0x14 * (i - 4))⟩, tr⟩ := by
  let off := 0x0914 + 0x14 * (i - 4)
  have hro : RodataInv d.dmem := ⟨wordsAt outPtr outWs ⋆ R, fperm% hmem⟩
  have h4i : (Int64.ofNat (4 * i)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i) :=
    int64_ofNat_setWidth32 (by omega)
  have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
    (base := outPtr) (ws := outWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
    (by omega) hro hfdL hpL
    (by rw [h10, h4i]) (by omega) (by omega) hoAlI (fperm% hmem) ?_
  refine aluBlockPure_sound (block := deF2MidA) hro hblkA ?_
  rw [show blockBytes deF2MidA = 8 by decide, show off + 2 + 8 = off + 0x0a by omega]
  refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := Int64.ofNat (4 * i))
    (base := outPtr) (ws := outWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
    (by omega) hfdS hpS
    (by rf_norm [deF2MidA, h10, h4i])
    (by omega) (by omega) hoAlI (fperm% hmem) fun dm1 hdm1 =>
    ⟨⟨wordsAt outPtr (outWs.set i _) ⋆ R, fperm% hdm1⟩, ?_⟩
  have hro1 : RodataInv dm1 := ⟨wordsAt outPtr (outWs.set i _) ⋆ R, fperm% hdm1⟩
  rw [show off + 0x0a + 2 = off + 0x0c by omega]
  refine aluBlockPure_sound (block := deF2MidB) hro1 hblkB ?_
  rw [show blockBytes deF2MidB = 8 by decide, show off + 0x0c + 8 = 0x0914 + 0x14 * (i - 3) by
    omega]
  have ha := unsigned_add_carry_exact (outWs[i]'(by omega)) m3 (d.regs.get .x6) hcB
  dsimp only at ha
  have hwVal : (evalAluBlock (off + 2) deF2MidA (d.regs.set .x13 (outWs[i]'(by omega)))).get .x13 =
      outWs[i]'(by omega) + m3 + d.regs.get .x6 := by
    rf_norm [deF2MidA, h3]
  have hcVal : (evalAluBlock (off + 0x0c) deF2MidB (evalAluBlock (off + 2) deF2MidA
      (d.regs.set .x13 (outWs[i]'(by omega))))).get .x6 =
      (if (outWs[i]'(by omega) + m3 + d.regs.get .x6).ult (d.regs.get .x6) then 1#32 else 0#32) +
      (if (outWs[i]'(by omega) + m3).ult m3 then 1#32 else 0#32) := by
    rf_norm [deF2MidB, deF2MidA, h3]
  have hlkEq : tr ++ [.fetch (BitVec.ofNat 32 off) 2, .load (outPtr + BitVec.ofNat 32
    (4 * i)) .W32] ++
      aluBlockLeak (off + 2) deF2MidA ++
      [.fetch (BitVec.ofNat 32 (off + 0x0a)) 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
      aluBlockLeak (off + 0x0c) deF2MidB =
      tr ++ deF2MidStepLeak outPtr i := by
    dsimp only [deF2MidStepLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, off]
  rw [hlkEq]
  exact hcont _ ((evalAluBlock (off + 2) deF2MidA (d.regs.set .x13 (outWs[i]'(by omega)))).get .x13)
    (by rf_norm [deF2MidB, deF2MidA]) (by rf_norm [deF2MidB, deF2MidA])
    (by rf_norm [deF2MidB, deF2MidA]) (by rf_norm [deF2MidB, deF2MidA])
    (by rf_norm [deF2MidB, deF2MidA, h10])
    (by rf_norm [deF2MidB, deF2MidA, h3])
    (by rf_norm [deF2MidB, deF2MidA, h4])
    (by
      rw [hcVal]
      exact ha.2) (by
        rw [hwVal, hcVal]
        exact ha.1) (fperm% hdm1)

private def deF1L6APost (rf rf' : RegFile 32) : Prop :=
  let q0 := rf.get .x5
  let c := rf.get .x6
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x3 = q0.sshiftRight 31 ∧ rf'.get .x4 = (0#32 - q0).sshiftRight 31 ∧
  rf'.get .x5 = q0 ∧ rf'.get .x6 = c ∧ rf'.get .x7 = c.sshiftRight 31 ∧
  rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x11 = rf.get .x11 ∧
  rf'.get .x15 = 0#32 - q0

private theorem deF1L6A_eval (pc : Nat) (rf : RegFile 32) :
    deF1L6APost rf (evalAluBlock pc deF1L6A rf) := by
  dsimp only [deF1L6APost, deF1L6A]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rf_norm

private def deF1L6BPost (rf rf' : RegFile 32) : Prop :=
  let x := rf.get .x13
  let c := rf.get .x6
  let a := rf.get .x15
  let s1 := x + c
  let c1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
  let s2 := s1 + a
  let c2 : BitVec 32 := if s2.ult a then 1#32 else 0#32
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x3 = rf.get .x3 ∧ rf'.get .x5 = rf.get .x5 ∧
  rf'.get .x6 = rf.get .x7 + c1 + rf.get .x4 + c2 ∧
  rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x11 = rf.get .x11 ∧
  rf'.get .x13 = s2

private theorem deF1L6B_eval (rf : RegFile 32) :
    deF1L6BPost rf (evalAluBlock (0x0834 + 16 + 2 + 14) deF1L6B2
      (evalAluBlock (0x0834 + 16 + 2) deF1L6B1 rf)) := by
  dsimp only [deF1L6BPost, deF1L6B2, deF1L6B1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rf_norm

private def deF1L7Post (rf rf' : RegFile 32) : Prop :=
  let x := rf.get .x13
  let c := rf.get .x6
  let q0 := rf.get .x5
  let s1 := x + c
  let c1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
  let s2 := s1 + q0
  let c2 : BitVec 32 := if s2.ult q0 then 1#32 else 0#32
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x6 = rf.get .x7 + c1 + rf.get .x3 ∧
  rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x11 = rf.get .x11 ∧
  rf'.get .x13 = s2 ∧ rf'.get .x14 = c2

private theorem deF1L7_eval (rf : RegFile 32) :
    deF1L7Post rf (evalAluBlock (0x0860 + 4 + 2 + 14) deF1L7B
      (evalAluBlock (0x0860 + 4 + 2) deF1L7A rf)) := by
  dsimp only [deF1L7Post, deF1L7B, deF1L7A]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rf_norm

private def deF2InitPost (rf rf' : RegFile 32) : Prop :=
  let q1 := rf.get .x5
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x3 = q1.sshiftRight 31 ∧
  rf'.get .x4 = ((0#32 - q1) ||| q1).sshiftRight 31 ∧
  rf'.get .x6 = (q1.sshiftRight 31) &&& (1 : Int64).toBitVec.setWidth 32 ∧
  rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x11 = rf.get .x11

private theorem deF2Init_eval (pc : Nat) (rf : RegFile 32) :
    deF2InitPost rf (evalAluBlock pc deF2Init rf) := by
  dsimp only [deF2InitPost, deF2Init]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rf_norm

private theorem int_ediv_emod_unique {s r q : Int} (h : r + (2 ^ 256 : Int) * q = s)
    (hr0 : 0 ≤ r) (hr1 : r < 2 ^ 256) :
    q = s.ediv (2 ^ 256 : Int) ∧ r = s.emod (2 ^ 256 : Int) := by
  change q = s / 2 ^ 256 ∧ r = s % 2 ^ 256
  have hs := Int.mul_ediv_add_emod s (2 ^ 256 : Int)
  have h0 := Int.emod_nonneg s (by decide : (2 ^ 256 : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos s (by decide : (0 : Int) < 2 ^ 256)
  omega

private theorem evalWords32_8_eq (ws : List (BitVec 32)) (h : ws.length = 8) :
    evalWords32 ws =
      (ws[0]'(by omega)).toNat + 2 ^ 32 * (ws[1]'(by omega)).toNat +
      2 ^ 64 * (ws[2]'(by omega)).toNat + 2 ^ 96 * (ws[3]'(by omega)).toNat +
      2 ^ 128 * (ws[4]'(by omega)).toNat + 2 ^ 160 * (ws[5]'(by omega)).toNat +
      2 ^ 192 * (ws[6]'(by omega)).toNat + 2 ^ 224 * (ws[7]'(by omega)).toNat := by
  match ws, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    simp only [evalWords32_cons, evalWords32_nil, List.getElem_cons_zero, List.getElem_cons_succ]
    omega

private theorem fold1_telescope
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 q0 q1 k0 k1 k2 k3 kN :
      Int)
    (hkN : k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3 - 2 ^ 192 + 2 ^ 224 = kN)
    (h0 : a0 + 2 ^ 32 * c0 = b0 + q0 * k0)
    (h1 : a1 + 2 ^ 32 * c1 = b1 + q0 * k1 + c0)
    (h2 : a2 + 2 ^ 32 * c2 = b2 + q0 * k2 + c1)
    (h3 : a3 + 2 ^ 32 * c3 = b3 + q0 * k3 + c2)
    (h4 : a4 + 2 ^ 32 * c4 = b4 + c3)
    (h5 : a5 + 2 ^ 32 * c5 = b5 + c4)
    (h6 : a6 + 2 ^ 32 * c6 = b6 + c5 - q0)
    (h7 : a7 + 2 ^ 32 * q1 = b7 + c6 + q0) :
    (a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + 2 ^ 96 * a3 + 2 ^ 128 * a4 + 2 ^ 160 * a5 +
      2 ^ 192 * a6 + 2 ^ 224 * a7) + 2 ^ 256 * q1 =
    (b0 + 2 ^ 32 * b1 + 2 ^ 64 * b2 + 2 ^ 96 * b3 + 2 ^ 128 * b4 + 2 ^ 160 * b5 +
      2 ^ 192 * b6 + 2 ^ 224 * b7) + q0 * kN := by
  have p32 : (2 : Int) ^ 64 = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
  have p64 : (2 : Int) ^ 96 = (2 ^ 64 : Int) * (2 ^ 32 : Int) := by decide
  have p96 : (2 : Int) ^ 128 = (2 ^ 96 : Int) * (2 ^ 32 : Int) := by decide
  have p128 : (2 : Int) ^ 160 = (2 ^ 128 : Int) * (2 ^ 32 : Int) := by decide
  have p160 : (2 : Int) ^ 192 = (2 ^ 160 : Int) * (2 ^ 32 : Int) := by decide
  have p192 : (2 : Int) ^ 224 = (2 ^ 192 : Int) * (2 ^ 32 : Int) := by decide
  have p224 : (2 : Int) ^ 256 = (2 ^ 224 : Int) * (2 ^ 32 : Int) := by decide
  have m1 := congrArg ((2 ^ 32 : Int) * ·) h1
  have m2 := congrArg ((2 ^ 64 : Int) * ·) h2
  have m3 := congrArg ((2 ^ 96 : Int) * ·) h3
  have m4 := congrArg ((2 ^ 128 : Int) * ·) h4
  have m5 := congrArg ((2 ^ 160 : Int) * ·) h5
  have m6 := congrArg ((2 ^ 192 : Int) * ·) h6
  have m7 := congrArg ((2 ^ 224 : Int) * ·) h7
  simp only [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, ← p32, ← p64, ← p96, ← p128,
    ← p160, ← p192, ← p224] at m1 m2 m3 m4 m5 m6 m7
  have s1 : (2 ^ 32 : Int) * q0 * k1 = q0 * ((2 ^ 32 : Int) * k1) := by ac_rfl
  have s2 : (2 ^ 64 : Int) * q0 * k2 = q0 * ((2 ^ 64 : Int) * k2) := by ac_rfl
  have s3 : (2 ^ 96 : Int) * q0 * k3 = q0 * ((2 ^ 96 : Int) * k3) := by ac_rfl
  rw [s1] at m1
  rw [s2] at m2
  rw [s3] at m3
  rw [Int.mul_comm (2 ^ 192 : Int) q0] at m6
  rw [Int.mul_comm (2 ^ 224 : Int) q0] at m7
  rw [← hkN]
  simp only [Int.mul_add, Int.mul_sub]
  omega

private theorem de_fold2_spec {d : MachineData 32} {tr : LeakTrace 32}
    {outPtr retPc q1 : BitVec 32} {w1 : List (BitVec 32)} {R' : Mem 32 → Prop}
    (hw1L : w1.length = 8) (hoAl : outPtr.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (hq1Range : -1 ≤ q1.toInt ∧ q1.toInt ≤ 1)
    (h1 : d.regs.get .x1 = retPc) (h5 : d.regs.get .x5 = q1)
    (h10 : d.regs.get .x10 = outPtr) (h11 : d.regs.get .x11 = 0x0ecc#32)
    (hdm : d.dmem =⋆ wordsAt outPtr w1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
        st.ms.data.regs.get .x1 = retPc ∧
        st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
        st.ms.data.regs.get .x8 = d.regs.get .x8 ∧
        st.ms.data.regs.get .x9 = d.regs.get .x9 ∧
        (∃ outFin : List (BitVec 32),
          outFin.length = 8 ∧
          ((evalWords32 outFin : Nat) : Int) % (2 ^ 256 : Int) =
            ((evalWords32 w1 : Int) + q1.toInt * (kN : Int)) % (2 ^ 256 : Int) ∧
          (st.ms.data.dmem =⋆ wordsAt outPtr outFin ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R')) ∧
        st.leak = tr ++
          aluBlockLeak 0x0880 deF2Init ++
          deF2LoStepLeak outPtr 0 ++ deF2LoStepLeak outPtr 1 ++
          deF2LoStepLeak outPtr 2 ++ deF2LoStepLeak outPtr 3 ++
          deF2MidStepLeak outPtr 4 ++ deF2MidStepLeak outPtr 5 ++
          [.fetch 0x093c#32 4, .fetch 0x0940#32 2, .load (outPtr + 24#32) .W32] ++
          aluBlockLeak 0x0942 deF2LoB ++
          [.fetch 0x094a#32 2, .store (outPtr + 24#32) .W32] ++
          aluBlockLeak 0x094c deF2L6B ++
          [.fetch 0x0952#32 2, .load (outPtr + 28#32) .W32] ++
          aluBlockLeak 0x0954 deF2L7A ++
          [.fetch 0x0958#32 2, .store (outPtr + 28#32) .W32, .fetch 0x095a#32 2, .jalr retPc])
      ⟨⟨d, Int64.ofNat 0x0880⟩, tr⟩ := by
  have hro : RodataInv d.dmem := ⟨wordsAt outPtr w1 ⋆ R', fperm% hdm⟩
  have hF2mod := fold2_kn_mod256 q1 hq1Range
  dsimp only at hF2mod
  have h24i : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h28i : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hoAl6 : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * 6)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hoAl7 : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * 7)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  refine aluBlockPure_bind (block := deF2Init) hro (by decide) (P := deF2InitPost _)
    (deF2Init_eval _ _) fun rfF2 eF2 => ?_
  rw [show blockBytes deF2Init = 20 by decide]
  rcases eF2 with ⟨eF2_1, eF2_2, eF2_3, eF2_4, eF2_6, eF2_8, eF2_9, eF2_10, eF2_11⟩
  have h1i : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  rw [h5] at eF2_3 eF2_4 eF2_6
  rw [h1i] at eF2_6
  rw [h1] at eF2_1
  rw [h10] at eF2_10
  rw [h11] at eF2_11
  let m3 := q1.sshiftRight 31
  let m4 := ((0#32 - q1) ||| q1).sshiftRight 31
  let c2_0 := m3 &&& 1#32
  refine de_f2_lo_step (i := 0) (m3 := m3) (m4 := m4) (by decide) hw1L hoAl
    eF2_10 eF2_11 eF2_3 eF2_4 (by
      rw [eF2_6]
      exact hF2mod.2)
    hdm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    fun d2_0 u0 h20_1 h20_2 h20_8 h20_9 h20_10 h20_11 h20_3 h20_4 h20_cB h20_eq hdm2_0 => ?_
  refine de_f2_lo_step (i := 1) (m3 := m3) (m4 := m4) (by decide) (by simp [hw1L]) hoAl
    h20_10 h20_11 h20_3 h20_4 h20_cB hdm2_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    fun d2_1 u1 h21_1 h21_2 h21_8 h21_9 h21_10 h21_11 h21_3 h21_4 h21_cB h21_eq hdm2_1 => ?_
  refine de_f2_lo_step (i := 2) (m3 := m3) (m4 := m4) (by decide) (by simp [hw1L]) hoAl
    h21_10 h21_11 h21_3 h21_4 h21_cB hdm2_1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    fun d2_2 u2 h22_1 h22_2 h22_8 h22_9 h22_10 h22_11 h22_3 h22_4 h22_cB h22_eq hdm2_2 => ?_
  refine de_f2_lo_step (i := 3) (m3 := m3) (m4 := m4) (by decide) (by simp [hw1L]) hoAl
    h22_10 h22_11 h22_3 h22_4 h22_cB hdm2_2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    fun d2_3 u3 h23_1 h23_2 h23_8 h23_9 h23_10 h23_11 h23_3 h23_4 h23_cB h23_eq hdm2_3 => ?_
  refine de_f2_mid_step (i := 4) (m3 := m3) (m4 := m4) (by decide) (by decide)
    (by simp [hw1L]) hoAl h23_10 h23_3 h23_4 h23_cB hdm2_3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    fun d2_4 u4 h24_1 h24_2 h24_8 h24_9 h24_10 h24_3 h24_4 h24_cB h24_eq hdm2_4 => ?_
  refine de_f2_mid_step (i := 5) (m3 := m3) (m4 := m4) (by decide) (by decide)
    (by simp [hw1L]) hoAl h24_10 h24_3 h24_4 h24_cB hdm2_4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    fun d2_5 u5 h25_1 h25_2 h25_8 h25_9 h25_10 h25_3 h25_4 h25_cB h25_eq hdm2_5 => ?_
  let w2_5s := (((((w1.set 0 u0).set 1 u1).set 2 u2).set 3 u3).set 4 u4).set 5 u5
  have hro25 : RodataInv d2_5.dmem := ⟨wordsAt outPtr w2_5s ⋆ R', fperm% hdm2_5⟩
  have ha6 := unsigned_add_carry_exact (w1[6]'(by omega)) (m4 ^^^ m3) (d2_5.regs.get .x6) h25_cB
  dsimp only at ha6
  let c2_6 := (if (w1[6]'(by omega) + (m4 ^^^ m3) + d2_5.regs.get .x6).ult
    (d2_5.regs.get .x6) then 1#32 else 0#32) +
    (if (w1[6]'(by omega) + (m4 ^^^ m3)).ult (m4 ^^^ m3) then 1#32 else 0#32)
  have ha7 := unsigned_add_carry_exact (w1[7]'(by omega)) m3 c2_6 ha6.2
  dsimp only at ha7
  let u6 := w1[6]'(by omega) + (m4 ^^^ m3) + d2_5.regs.get .x6
  let u7 := w1[7]'(by omega) + m3 + c2_6
  let outFin := (((((((w1.set 0 u0).set 1 u1).set 2 u2).set 3 u3).set 4 u4).set 5 u5).set 6 u6).set
    7 u7
  have hw25_6 : w2_5s[6]'(by simp [w2_5s, hw1L]) = w1[6]'(by omega) := by
    dsimp only [w2_5s]
    simp
  refine aluBlockPure_sound (block := [(4, ⟨.XOR .x14 .x4 .x3⟩)]) hro25 (by decide) ?_
  rw [show blockBytes [(4, ⟨.XOR .x14 .x4 .x3⟩)] = 4 by decide]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 24)
    (base := outPtr) (ws := w2_5s) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 6)
    (by decide) hro25 (by decide) (by decide)
    (by rf_norm [h25_10, h24i]) (by simp [w2_5s, hw1L]) (by simp [w2_5s, hw1L]) hoAl6
    (fperm% hdm2_5) ?_
  refine aluBlockPure_bind (block := deF2LoB) hro25 (by decide)
    (P := fun rf => rf.get .x1 = d2_5.regs.get .x1 ∧ rf.get .x2 = d2_5.regs.get .x2 ∧
      rf.get .x3 = m3 ∧ rf.get .x6 = d2_5.regs.get .x6 ∧
      rf.get .x7 = (if (w1[6]'(by omega) + (m4 ^^^ m3)).ult (m4 ^^^ m3) then 1#32 else 0#32) ∧
      rf.get .x8 = d2_5.regs.get .x8 ∧ rf.get .x9 = d2_5.regs.get .x9 ∧
      rf.get .x10 = outPtr ∧ rf.get .x13 = u6)
    ⟨by rf_norm [deF2LoB], by rf_norm [deF2LoB],
     by rf_norm [deF2LoB, h25_3], by rf_norm [deF2LoB],
     by rf_norm [deF2LoB, h25_3, h25_4, hw25_6],
     by rf_norm [deF2LoB], by rf_norm [deF2LoB],
     by rf_norm [deF2LoB, h25_10],
     by rf_norm [deF2LoB, u6, h25_3, h25_4, hw25_6]⟩
    fun rf2_6 ⟨h6_1, h6_2, h6_3, h6_6, h6_7, h6_8, h6_9, h6_10, h6_13⟩ => ?_
  rw [show blockBytes deF2LoB = 8 by decide]
  refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 24)
    (base := outPtr) (ws := w2_5s) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 6)
    (by decide) (by decide) (by decide) (by rw [h6_10, h24i])
    (by simp [w2_5s, hw1L]) (by simp [w2_5s, hw1L]) hoAl6 (fperm% hdm2_5)
    fun dm2_6 hdm2_6 => ⟨⟨wordsAt outPtr (w2_5s.set 6 (rf2_6.get .x13)) ⋆ R', fperm% hdm2_6⟩, ?_⟩
  rw [h6_13] at hdm2_6
  let w2_6s := w2_5s.set 6 u6
  have hro26 : RodataInv dm2_6 := ⟨wordsAt outPtr w2_6s ⋆ R', fperm% hdm2_6⟩
  have hw2_6L : w2_6s.length = 8 := by simp [w2_6s, w2_5s, hw1L]
  have hw26_7 : w2_6s[7]'(by omega) = w1[7]'(by omega) := by
    dsimp only [w2_6s, w2_5s]
    simp
  refine aluBlockPure_bind (block := deF2L6B) hro26 (by decide)
    (P := fun rf => rf.get .x1 = d2_5.regs.get .x1 ∧ rf.get .x2 = d2_5.regs.get .x2 ∧
      rf.get .x3 = m3 ∧ rf.get .x6 = c2_6 ∧ rf.get .x8 = d2_5.regs.get .x8 ∧
      rf.get .x9 = d2_5.regs.get .x9 ∧ rf.get .x10 = outPtr)
    ⟨by rf_norm [deF2L6B, h6_1], by rf_norm [deF2L6B, h6_2],
     by rf_norm [deF2L6B, h6_3],
     by
       dsimp only [deF2L6B, c2_6]
       rf_norm
       rw [h6_13, h6_6, h6_7],
     by rf_norm [deF2L6B, h6_8], by rf_norm [deF2L6B, h6_9],
     by rf_norm [deF2L6B, h6_10]⟩
    fun rf2_6b ⟨h6b_1, h6b_2, h6b_3, h6b_6, h6b_8, h6b_9, h6b_10⟩ => ?_
  rw [show blockBytes deF2L6B = 6 by decide]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 28)
    (base := outPtr) (ws := w2_6s) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 7)
    (by decide) hro26 (by decide) (by decide) (by rw [h6b_10, h28i])
    (by omega) (by omega) hoAl7 (fperm% hdm2_6) ?_
  refine aluBlockPure_bind (block := deF2L7A) hro26 (by decide)
    (P := fun rf => rf.get .x1 = d2_5.regs.get .x1 ∧ rf.get .x2 = d2_5.regs.get .x2 ∧
      rf.get .x8 = d2_5.regs.get .x8 ∧ rf.get .x9 = d2_5.regs.get .x9 ∧
      rf.get .x10 = outPtr ∧ rf.get .x13 = u7)
    ⟨by rf_norm [deF2L7A, h6b_1], by rf_norm [deF2L7A, h6b_2],
     by rf_norm [deF2L7A, h6b_8], by rf_norm [deF2L7A, h6b_9],
     by rf_norm [deF2L7A, h6b_10],
     by rf_norm [deF2L7A, u7, hw26_7, h6b_3, h6b_6]⟩
    fun rf2_7 ⟨h7_1, h7_2, h7_8, h7_9, h7_10, h7_13⟩ => ?_
  rw [show blockBytes deF2L7A = 4 by decide]
  refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 28)
    (base := outPtr) (ws := w2_6s) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 7)
    (by decide) (by decide) (by decide) (by rw [h7_10, h28i])
    (by omega) (by omega) hoAl7 (fperm% hdm2_6) fun dmFin hdmFin =>
    ⟨⟨wordsAt outPtr (w2_6s.set 7 (rf2_7.get .x13)) ⋆ R', fperm% hdmFin⟩, ?_⟩
  rw [h7_13] at hdmFin
  have hroFin : RodataInv dmFin := ⟨wordsAt outPtr outFin ⋆ R', fperm% hdmFin⟩
  have hretFin : rf2_7.get .x1 = retPc := by
    rw [h7_1, h25_1, h24_1, h23_1, h22_1, h21_1, h20_1, eF2_1]
  refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) hroFin (by decide) (by decide) hretFin hev
    (.done _ ?_)
  have houtMod : ((evalWords32 outFin : Nat) : Int) % (2 ^ 256 : Int) =
      ((evalWords32 w1 : Int) + q1.toInt * (kN : Int)) % (2 ^ 256 : Int) := by
    have hsum : evalWords32 outFin + 2 ^ 256 *
        ((if (w1[7]'(by omega) + m3 + c2_6).ult c2_6 then 1#32 else 0#32) +
         (if (w1[7]'(by omega) + m3).ult m3 then 1#32 else 0#32)).toNat =
        evalWords32 w1 +
          evalWords32 [((phaseBKnWords[0]'(by decide)) &&& m4) ^^^ m3,
            ((phaseBKnWords[1]'(by decide)) &&& m4) ^^^ m3,
            ((phaseBKnWords[2]'(by decide)) &&& m4) ^^^ m3,
            ((phaseBKnWords[3]'(by decide)) &&& m4) ^^^ m3,
            m3, m3, m4 ^^^ m3, m3] + c2_0.toNat := by
      rw [evalWords32_8_eq outFin (by simp [outFin, hw1L]),
        evalWords32_8_eq w1 hw1L,
        evalWords32_8_eq _ rfl]
      have ht1 : (w1.set 0 u0)[1]'(by simp [hw1L]) = w1[1]'(by omega) := by simp
      have ht2 : ((w1.set 0 u0).set 1 u1)[2]'(by simp [hw1L]) = w1[2]'(by omega) := by simp
      have ht3 : (((w1.set 0 u0).set 1 u1).set 2 u2)[3]'(by simp [hw1L]) = w1[3]'(by omega) := by
        simp
      have ht4 : ((((w1.set 0 u0).set 1 u1).set 2 u2).set 3 u3)[4]'(by simp [hw1L]) = w1[4]'(by
        omega) := by simp
      have ht5 : (((((w1.set 0 u0).set 1 u1).set 2 u2).set 3 u3).set 4 u4)[5]'(by simp [hw1L]) =
        w1[5]'(by omega) := by simp
      rw [ht1] at h21_eq
      rw [ht2] at h22_eq
      rw [ht3] at h23_eq
      rw [ht4] at h24_eq
      rw [ht5] at h25_eq
      rw [eF2_6] at h20_eq
      have ho0 : outFin[0]'(by simp [outFin, hw1L]) = u0 := by simp [outFin]
      have ho1 : outFin[1]'(by simp [outFin, hw1L]) = u1 := by simp [outFin]
      have ho2 : outFin[2]'(by simp [outFin, hw1L]) = u2 := by simp [outFin]
      have ho3 : outFin[3]'(by simp [outFin, hw1L]) = u3 := by simp [outFin]
      have ho4 : outFin[4]'(by simp [outFin, hw1L]) = u4 := by simp [outFin]
      have ho5 : outFin[5]'(by simp [outFin, hw1L]) = u5 := by simp [outFin]
      have ho6 : outFin[6]'(by simp [outFin, hw1L]) = u6 := by simp [outFin]
      have ho7 : outFin[7]'(by simp [outFin, hw1L]) = u7 := by simp [outFin]
      rw [ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have np32 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      have np64 : 2 ^ 96 = 2 ^ 64 * 2 ^ 32 := by decide
      have np96 : 2 ^ 128 = 2 ^ 96 * 2 ^ 32 := by decide
      have np128 : 2 ^ 160 = 2 ^ 128 * 2 ^ 32 := by decide
      have np160 : 2 ^ 192 = 2 ^ 160 * 2 ^ 32 := by decide
      have np192 : 2 ^ 224 = 2 ^ 192 * 2 ^ 32 := by decide
      have np224 : 2 ^ 256 = 2 ^ 224 * 2 ^ 32 := by decide
      have s1 := congrArg (2 ^ 32 * ·) h21_eq
      have s2 := congrArg (2 ^ 64 * ·) h22_eq
      have s3 := congrArg (2 ^ 96 * ·) h23_eq
      have s4 := congrArg (2 ^ 128 * ·) h24_eq
      have s5 := congrArg (2 ^ 160 * ·) h25_eq
      have s6 := congrArg (2 ^ 192 * ·) ha6.1
      have s7 := congrArg (2 ^ 224 * ·) ha7.1
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← np32, ← np64, ← np96, ← np128, ← np160,
        ← np192, ← np224] at s1 s2 s3 s4 s5 s6 s7
      dsimp only [u6, u7, c2_6, c2_0, m3, m4] at *
      omega
    have hsumI : (evalWords32 outFin : Int) % (2 ^ 256 : Int) =
        ((evalWords32 w1 : Int) +
          ((evalWords32 [((phaseBKnWords[0]'(by decide)) &&& m4) ^^^ m3,
            ((phaseBKnWords[1]'(by decide)) &&& m4) ^^^ m3,
            ((phaseBKnWords[2]'(by decide)) &&& m4) ^^^ m3,
            ((phaseBKnWords[3]'(by decide)) &&& m4) ^^^ m3,
            m3, m3, m4 ^^^ m3, m3] + c2_0.toNat : Nat) : Int)) % (2 ^ 256 : Int) := by
      have hcast := congrArg Int.ofNat hsum
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl] at hcast
      rw [Int.natCast_add, ← Int.add_assoc, ← hcast, Int.add_mul_emod_self_left]
    rw [hsumI, Int.add_emod, hF2mod.1, ← Int.add_emod]
  refine ⟨rfl, hretFin,
    by rw [h7_2, h25_2, h24_2, h23_2, h22_2, h21_2, h20_2, eF2_2],
    by rw [h7_8, h25_8, h24_8, h23_8, h22_8, h21_8, h20_8, eF2_8],
    by rw [h7_9, h25_9, h24_9, h23_9, h22_9, h21_9, h20_9, eF2_9],
    ⟨outFin, by simp [outFin, hw1L], houtMod, fperm% hdmFin⟩, ?_⟩
  rw [show aluBlockLeak (0x0914 + 0x14 * (5 - 3)) [(4, ⟨.XOR .x14 .x4 .x3⟩)] =
    [.fetch 0x093c#32 4] from rfl]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

set_option maxHeartbeats 400000 in
/-- Exact CT machine-code spec for `sg_update_de_n` (`0x076c..0x095c`):
computes `out := sgUpdateDe2Fold kN u.toInt v.toInt (evalWords32 dWs) (evalWords32 eWs)`
in `[0, 2^256)` satisfying `out ≡ u*d + v*e (mod n256)`, supporting both disjoint and
in-place (`outPtr = ePtr`) calls. -/
theorem sg_update_de_n_spec {inplace : Bool} {d : MachineData 32} {tr : LeakTrace 32}
    {outPtr dPtr ePtr retPc u v : BitVec 32}
    {outWs dWs eWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hinp : inplace = true → outPtr = ePtr ∧ outWs = eWs)
    (hoL : outWs.length = 8) (hdL : dWs.length = 8) (heL : eWs.length = 8)
    (hoAl : outPtr.toNat % 4 = 0) (hdAl : dPtr.toNat % 4 = 0) (heAl : ePtr.toNat % 4 = 0)
    (hev : retPc.toNat % 2 = 0)
    (h1 : d.regs.get .x1 = retPc)
    (h10 : d.regs.get .x10 = outPtr) (h11 : d.regs.get .x11 = dPtr) (h12 : d.regs.get .x12 = ePtr)
    (h8 : d.regs.get .x8 = u) (h9 : d.regs.get .x9 = v)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hmem : d.dmem =⋆ deMem inplace outPtr dPtr ePtr outWs dWs eWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
        st.ms.data.regs.get .x1 = retPc ∧
        st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
        st.ms.data.regs.get .x8 = u ∧
        st.ms.data.regs.get .x9 = v ∧
        (∃ outWs', outWs'.length = 8 ∧
          (evalWords32 outWs' : Int) =
            sgUpdateDe2Fold kN u.toInt v.toInt (evalWords32 dWs) (evalWords32 eWs) ∧
          (evalWords32 outWs' : Int) % (n256 : Int) =
            (u.toInt * (evalWords32 dWs : Int) + v.toInt * (evalWords32 eWs : Int)) % (n256 : Int) ∧
          (st.ms.data.dmem =⋆ deMem inplace outPtr dPtr ePtr outWs' dWs eWs ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ sgUpdateDeNLeak outPtr dPtr ePtr retPc)
      ⟨⟨d, Int64.ofNat 0x076c⟩, tr⟩ := by
  have hro : RodataInv d.dmem :=
    ⟨deMem inplace outPtr dPtr ePtr outWs dWs eWs ⋆ R, fperm% hmem⟩
  refine pure_step_jal (sz := 4) (tgt := 0x05f4) (rd := .x26) (imm := -376)
    (by decide) hro (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_bind (de_mac8_spec (inplace := inplace) (retPc := 0x0770#32)
    hinp hoL hdL heL hoAl hdAl heAl (by decide)
    (by rf_norm [h10]) (by rf_norm [h11]) (by rf_norm [h12])
    (by rf_norm [h8]) (by rf_norm [h9]) (by rf_norm) huv hmem) fun st0 hst0 => ?_
  rcases st0 with ⟨⟨d0, pc0⟩, tr0⟩
  rcases hst0 with ⟨hpc0, h0_1, h0_2, h0_8, h0_9, h0_10, h0_q0B, ⟨w0, hw0L, hw0Eq, hdm0⟩, hlk0⟩
  dsimp only at hpc0 h0_1 h0_2 h0_8 h0_9 h0_10 h0_q0B hw0Eq hdm0 hlk0
  have hpc0Eq : pc0 = Int64.ofNat 0x0770 :=
    hpc0.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  subst hpc0Eq
  have h0_1' : d0.regs.get .x1 = retPc := by
    rw [h0_1]
    rf_norm [h1]
  have h0_2' : d0.regs.get .x2 = d.regs.get .x2 := by
    rw [h0_2]
    rf_norm
  let R' : Mem 32 → Prop :=
    (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R
  have hdm0' : d0.dmem =⋆ wordsAt outPtr w0 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R' := by
    cases inplace <;> simp only [deMem, R', Bool.false_eq_true, ↓reduceIte] at hdm0 ⊢ <;>
      fperm hdm0
  have hro0 : RodataInv d0.dmem := ⟨wordsAt outPtr w0 ⋆ R', fperm% hdm0'⟩
  let q0 := d0.regs.get .x5
  -- Fold 1: `0x0770..0x0880`
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h24i : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h28i : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hkAl0 : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * 0)) = true := by decide
  have hoAl0 : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod hoAl
  have hoAl6 : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * 6)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hoAl7 : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * 7)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  refine aluBlockPure_sound (block := deFold1Init) hro0 (by decide) ?_
  rw [show blockBytes deFold1Init = 8 by decide]
  have hknPtr : (evalAluBlock 0x0770 deFold1Init d0.regs).get .x11 = 0x0ecc#32 := by
    rf_norm [deFold1Init]
    decide
  refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x11) (imm := 0)
    (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := wordsAt outPtr w0 ⋆ R') (i := 0)
    (by decide) hro0 (by decide) (by decide)
    (by rw [hknPtr, h0i]) (by decide) (by decide) hkAl0 (fperm% hdm0') ?_
  refine aluBlockPure_sound (block := deF1L0A) hro0 (by decide) ?_
  rw [show blockBytes deF1L0A = 10 by decide]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 0)
    (base := outPtr) (ws := w0) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 0)
    (by decide) hro0 (by decide) (by decide)
    (by rf_norm [deF1L0A, deFold1Init, h0_10, h0i])
    (by omega) (by omega) hoAl0 (fperm% hdm0') ?_
  refine aluBlockPure_sound (block := deF1L0B) hro0 (by decide) ?_
  rw [show blockBytes deF1L0B = 6 by decide]
  refine pure_step_sw (sz := 4) (rs2 := .x13) (rs1 := .x10) (imm := 0)
    (base := outPtr) (ws := w0) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 0)
    (by decide) (by decide) (by decide)
    (by rf_norm [deF1L0B, deF1L0A, deFold1Init, h0_10, h0i])
    (by omega) (by omega) hoAl0 (fperm% hdm0') fun dmF0 hdmF0 =>
    ⟨⟨wordsAt outPtr (w0.set 0 _) ⋆ R', fperm% hdmF0⟩, ?_⟩
  have hroF0 : RodataInv dmF0 := ⟨wordsAt outPtr (w0.set 0 _) ⋆ R', fperm% hdmF0⟩
  refine aluBlockPure_sound (block := [(4, ⟨.ADD .x6 .x3 .x14⟩)]) hroF0 (by decide) ?_
  rw [show blockBytes [(4, ⟨.ADD .x6 .x3 .x14⟩)] = 4 by decide]
  have hf1_0 := signed_mac1_limb0_exact q0 (phaseBKnWords[0]'(by decide)) (w0[0]'(by omega)) h0_q0B
  dsimp only at hf1_0
  have hk0Eq : phaseBRodataWords[0]'(by decide) = phaseBKnWords[0]'(by decide) := rfl
  let wF0 := (evalAluBlock (0x0770 + 8 + 2 + 10 + 2) deF1L0B
    ((evalAluBlock (0x0770 + 8 + 2) deF1L0A ((evalAluBlock 0x0770 deFold1Init d0.regs).set .x14
      (phaseBRodataWords[0]'(by decide)))).set .x13 (w0[0]'(by omega)))).get .x13
  let cF0 := (evalAluBlock (0x0770 + 8 + 2 + 10 + 2 + 6 + 4) [(4, ⟨.ADD .x6 .x3 .x14⟩)]
    (evalAluBlock (0x0770 + 8 + 2 + 10 + 2) deF1L0B
      ((evalAluBlock (0x0770 + 8 + 2) deF1L0A ((evalAluBlock 0x0770 deFold1Init d0.regs).set .x14
        (phaseBRodataWords[0]'(by decide)))).set .x13 (w0[0]'(by omega))))).get .x6
  have hwF0 : wF0 = w0[0]'(by omega) + q0 * (phaseBKnWords[0]'(by decide)) := by
    dsimp only [wF0, deF1L0B, deF1L0A, deFold1Init]
    rf_norm
    rw [hk0Eq]
  have hcF0 : cF0 = rvMulhsu q0 (phaseBKnWords[0]'(by decide)) +
      (if (w0[0]'(by omega) + q0 * phaseBKnWords[0]'(by decide)).ult
          (q0 * phaseBKnWords[0]'(by decide)) then 1#32 else 0#32) := by
    dsimp only [cF0, deF1L0B, deF1L0A, deFold1Init]
    rf_norm
    rw [hk0Eq]
  refine de_f1_mul_step (i := 1) (outWs := w0.set 0 wF0) (R := R')
    (by decide) (by decide) (by simp [hw0L]) hoAl
    (by rf_norm [deF1L0B, deF1L0A, deFold1Init, h0_10])
    (by
      rf_norm [deF1L0B, deF1L0A, deFold1Init]
      decide)
    (by
      dsimp only [deF1L0B, deF1L0A, deFold1Init]
      rf_norm)
    h0_q0B (by
      change cF0.toInt.natAbs ≤ 2 ^ 30
      rw [hcF0]
      exact hf1_0.2)
    (by
      dsimp only [wF0]
      fperm hdmF0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    fun dF1 wF1 hF1_1 hF1_2 hF1_8 hF1_9 hF1_10 hF1_11 hF1_5 hF1_cB hF1_eq hdmF1 => ?_
  refine de_f1_mul_step (i := 2) (by decide) (by decide) (by simp [hw0L]) hoAl
    hF1_10 hF1_11 hF1_5 h0_q0B hF1_cB hdmF1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    fun dF2 wF2 hF2_1 hF2_2 hF2_8 hF2_9 hF2_10 hF2_11 hF2_5 hF2_cB hF2_eq hdmF2 => ?_
  refine de_f1_mul_step (i := 3) (by decide) (by decide) (by simp [hw0L]) hoAl
    hF2_10 hF2_11 hF2_5 h0_q0B hF2_cB hdmF2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    fun dF3 wF3 hF3_1 hF3_2 hF3_8 hF3_9 hF3_10 hF3_11 hF3_5 hF3_cB hF3_eq hdmF3 => ?_
  refine de_f1_zero_step (i := 4) (by decide) (by decide) (by simp [hw0L]) hoAl
    hF3_10 hF3_11 hF3_5 hF3_cB hdmF3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    fun dF4 wF4 hF4_1 hF4_2 hF4_8 hF4_9 hF4_10 hF4_11 hF4_5 hF4_cB hF4_eq hdmF4 => ?_
  refine de_f1_zero_step (i := 5) (by decide) (by decide) (by simp [hw0L]) hoAl
    hF4_10 hF4_11 hF4_5 (by omega) hdmF4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    fun dF5 wF5 hF5_1 hF5_2 hF5_8 hF5_9 hF5_10 hF5_11 hF5_5 hF5_cB hF5_eq hdmF5 => ?_
  -- Fold 1 Limb 6 (`0x0834..0x0860`) & Limb 7 (`0x0860..0x0880`) via `aluBlockPure_bind`
  let wF5s := (((((w0.set 0 wF0).set 1 wF1).set 2 wF2).set 3 wF3).set 4 wF4).set 5 wF5
  have hroF5 : RodataInv dF5.dmem := ⟨wordsAt outPtr wF5s ⋆ R', fperm% hdmF5⟩
  rw [show 0x080c + 0x14 * (5 - 3) = 0x0834 from rfl]
  refine aluBlockPure_bind (block := deF1L6A) hroF5 (by decide) (P := deF1L6APost _)
    (deF1L6A_eval _ _) fun rf6A e6A => ?_
  rw [show blockBytes deF1L6A = 16 by decide]
  rcases e6A with ⟨e6A1, e6A2, e6A3, e6A4, e6A5, e6A6, e6A7, e6A8, e6A9, e6A10, e6A11, e6A15⟩
  have hw5_6 : wF5s[6]'(by simp [wF5s, hw0L]) = w0[6]'(by omega) := by simp [wF5s]
  have hw5_7 : wF5s[7]'(by simp [wF5s, hw0L]) = w0[7]'(by omega) := by simp [wF5s]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 24)
    (base := outPtr) (ws := wF5s) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 6)
    (by decide) hroF5 (by decide) (by decide)
    (by rw [e6A10, hF5_10, h24i])
    (by simp [wF5s, hw0L]) (by simp [wF5s, hw0L]) hoAl6 (fperm% hdmF5) ?_
  refine aluBlockPure_bind (block := deF1L6B1 ++ deF1L6B2) hroF5 (by decide) (P := deF1L6BPost _)
    (by
      rw [evalAluBlock_append]
      exact deF1L6B_eval _) fun rf6B e6B => ?_
  rw [show blockBytes (deF1L6B1 ++ deF1L6B2) = 22 by decide]
  rcases e6B with ⟨e6B1, e6B2, e6B3, e6B5, e6B6, e6B8, e6B9, e6B10, e6B11, e6B13⟩
  dsimp only at e6B1 e6B2 e6B3 e6B5 e6B6 e6B8 e6B9 e6B10 e6B11 e6B13
  have h6B_in : (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x1 = dF5.regs.get .x1 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x2 = dF5.regs.get .x2 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x3 = q0.sshiftRight 31 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x4 = (0#32 - q0).sshiftRight 31 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x5 = q0 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x6 = dF5.regs.get .x6 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x7 = (dF5.regs.get .x6).sshiftRight 31 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x8 = dF5.regs.get .x8 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x9 = dF5.regs.get .x9 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x10 = outPtr ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x11 = 0x0ecc#32 ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x13 = w0[6]'(by omega) ∧
      (rf6A.set .x13 (wF5s[6]'(by simp [wF5s, hw0L]))).get .x15 = 0#32 - q0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [e6A1]
    · rf_norm [e6A2]
    · rf_norm
      rw [e6A3, hF5_5]
    · rf_norm
      rw [e6A4, hF5_5]
    · rf_norm
      rw [e6A5, hF5_5]
    · rf_norm [e6A6]
    · rf_norm [e6A7]
    · rf_norm [e6A8]
    · rf_norm [e6A9]
    · rf_norm [e6A10, hF5_10]
    · rf_norm [e6A11, hF5_11]
    · rf_norm [hw5_6]
    · rf_norm
      rw [e6A15, hF5_5]
  simp only [h6B_in.1, h6B_in.2.1, h6B_in.2.2.1, h6B_in.2.2.2.1, h6B_in.2.2.2.2.1,
    h6B_in.2.2.2.2.2.1,
    h6B_in.2.2.2.2.2.2.1, h6B_in.2.2.2.2.2.2.2.1, h6B_in.2.2.2.2.2.2.2.2.1,
    h6B_in.2.2.2.2.2.2.2.2.2.1, h6B_in.2.2.2.2.2.2.2.2.2.2.1, h6B_in.2.2.2.2.2.2.2.2.2.2.2.1,
    h6B_in.2.2.2.2.2.2.2.2.2.2.2.2] at e6B1 e6B2 e6B3 e6B5 e6B6 e6B8 e6B9 e6B10 e6B11 e6B13
  let cF6 := (dF5.regs.get .x6).sshiftRight 31 +
    (if (w0[6]'(by omega) + dF5.regs.get .x6).ult (dF5.regs.get .x6) then 1#32 else 0#32) +
    (0#32 - q0).sshiftRight 31 +
    (if (w0[6]'(by omega) + dF5.regs.get .x6 + (0#32 - q0)).ult (0#32 - q0) then 1#32 else 0#32)
  refine pure_step_sw (sz := 4) (rs2 := .x13) (rs1 := .x10) (imm := 24)
    (base := outPtr) (ws := wF5s) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 6)
    (by decide) (by decide) (by decide) (by rw [e6B10, h24i])
    (by simp [wF5s, hw0L]) (by simp [wF5s, hw0L]) hoAl6 (fperm% hdmF5) fun dmF6 hdmF6 =>
    ⟨⟨wordsAt outPtr (wF5s.set 6 (rf6B.get .x13)) ⋆ R', fperm% hdmF6⟩, ?_⟩
  let wF6s := wF5s.set 6 (rf6B.get .x13)
  have hroF6 : RodataInv dmF6 := ⟨wordsAt outPtr wF6s ⋆ R', fperm% hdmF6⟩
  rw [show 0x0834 + 16 + 2 + 22 + 4 = 0x0860 from rfl]
  refine aluBlockPure_sound (block := [(4, ⟨.SRAI .x7 .x6 31⟩)]) hroF6 (by decide) ?_
  rw [show blockBytes [(4, ⟨.SRAI .x7 .x6 31⟩)] = 4 by decide]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 28)
    (base := outPtr) (ws := wF6s) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 7)
    (by decide) hroF6 (by decide) (by decide) (by rf_norm [e6B10, h28i])
    (by simp [wF6s, wF5s, hw0L]) (by simp [wF6s, wF5s, hw0L]) hoAl7 (fperm% hdmF6) ?_
  refine aluBlockPure_bind (block := deF1L7A ++ deF1L7B) hroF6 (by decide) (P := deF1L7Post _)
    (by
      rw [evalAluBlock_append]
      exact deF1L7_eval _) fun rf7 e7 => ?_
  rw [show blockBytes (deF1L7A ++ deF1L7B) = 20 by decide]
  rcases e7 with ⟨e7_1, e7_2, e7_6, e7_8, e7_9, e7_10, e7_11, e7_13, e7_14⟩
  dsimp only at e7_1 e7_2 e7_6 e7_8 e7_9 e7_10 e7_11 e7_13 e7_14
  have h7_in : ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x1 = dF5.regs.get .x1 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x2 = dF5.regs.get .x2 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x3 = q0.sshiftRight 31 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x5 = q0 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x6 = cF6 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x7 = cF6.sshiftRight 31 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x8 = dF5.regs.get .x8 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x9 = dF5.regs.get .x9 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x10 = outPtr ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x11 = 0x0ecc#32 ∧
      ((evalAluBlock 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] rf6B).set .x13
        (wF6s[7]'(by simp [wF6s, wF5s, hw0L]))).get .x13 = w0[7]'(by omega) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [e6B1]
    · rf_norm [e6B2]
    · rf_norm [e6B3]
    · rf_norm [e6B5]
    · rf_norm
      rw [e6B6]
    · rf_norm
      rw [e6B6]
    · rf_norm [e6B8]
    · rf_norm [e6B9]
    · rf_norm [e6B10]
    · rf_norm [e6B11]
    · rf_norm
      simp [wF6s, wF5s]
  simp only [h7_in.1, h7_in.2.1, h7_in.2.2.1, h7_in.2.2.2.1, h7_in.2.2.2.2.1, h7_in.2.2.2.2.2.1,
    h7_in.2.2.2.2.2.2.1, h7_in.2.2.2.2.2.2.2.1, h7_in.2.2.2.2.2.2.2.2.1,
    h7_in.2.2.2.2.2.2.2.2.2.1, h7_in.2.2.2.2.2.2.2.2.2.2]
    at e7_1 e7_2 e7_6 e7_8 e7_9 e7_10 e7_11 e7_13 e7_14
  refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 28)
    (base := outPtr) (ws := wF6s) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R') (i := 7)
    (by decide) (by decide) (by decide) (by rw [e7_10, h28i])
    (by simp [wF6s, wF5s, hw0L]) (by simp [wF6s, wF5s, hw0L]) hoAl7 (fperm% hdmF6) fun dmF7 hdmF7 =>
    ⟨⟨wordsAt outPtr (wF6s.set 7 (rf7.get .x13)) ⋆ R', fperm% hdmF7⟩, ?_⟩
  have hroF7 : RodataInv dmF7 := ⟨wordsAt outPtr (wF6s.set 7 (rf7.get .x13)) ⋆ R', fperm% hdmF7⟩
  rw [show 0x0860 + 4 + 2 + 20 + 2 = 0x087c from rfl]
  refine aluBlockPure_sound (block := [(4, ⟨.ADD .x5 .x6 .x14⟩)]) hroF7 (by decide) ?_
  rw [show blockBytes [(4, ⟨.ADD .x5 .x6 .x14⟩)] = 4 by decide]
  -- Assemble Fold 1 algebraic identity
  have hnegQ0 := bv32_neg_toInt_of_abs q0 h0_q0B
  have hf1_6 := signed_add2_exact (w0[6]'(by omega)) (dF5.regs.get .x6) (0#32 - q0)
    (Nat.le_succ_of_le hF5_cB) (by
      rw [hnegQ0, Int.natAbs_neg]
      exact h0_q0B)
  dsimp only at hf1_6
  have hf1_7 := signed_add2_exact (w0[7]'(by omega)) cF6 q0 hf1_6.2 h0_q0B
  dsimp only at hf1_7
  let q1 := cF6.sshiftRight 31 +
    (if (w0[7]'(by omega) + cF6).ult cF6 then 1#32 else 0#32) +
    q0.sshiftRight 31 +
    (if (w0[7]'(by omega) + cF6 + q0).ult q0 then 1#32 else 0#32)
  have hSpec2 := sgUpdateDe2Fold_spec n256_add_kN kN_pos kN_lt_pow224
    (by
      have h := evalWords32_lt_pow dWs
      rwa [hdL] at h)
    (by
      have h := evalWords32_lt_pow eWs
      rwa [heL] at h) huv
  dsimp only at hSpec2
  have hQ0_ediv : q0.toInt = (u.toInt * (evalWords32 dWs : Int) + v.toInt *
    (evalWords32 eWs : Int)).ediv (2 ^ 256 : Int) ∧
      (evalWords32 w0 : Int) = (u.toInt * (evalWords32 dWs : Int) + v.toInt *
        (evalWords32 eWs : Int)).emod (2 ^ 256 : Int) :=
    int_ediv_emod_unique hw0Eq (Int.natCast_nonneg _)
      (by
        have h := evalWords32_lt_pow w0
        rw [hw0L] at h
        exact_mod_cast h)
  let w1 := (((((((w0.set 0 wF0).set 1 wF1).set 2 wF2).set 3 wF3).set 4 wF4).set 5 wF5).set 6
    (w0[6]'(by omega) + dF5.regs.get .x6 + (0#32 - q0))).set 7 (w0[7]'(by omega) + cF6 + q0)
  have hw1_eq : (evalWords32 w1 : Int) + (2 ^ 256 : Int) * q1.toInt =
      (evalWords32 w0 : Int) + q0.toInt * (kN : Int) := by
    rw [evalWords32_8_eq w1 (by simp [w1, hw0L]), evalWords32_8_eq w0 hw0L]
    have hg0 : w1[0]'(by simp [w1, hw0L]) = wF0 := by simp [w1]
    have hg1 : w1[1]'(by simp [w1, hw0L]) = wF1 := by simp [w1]
    have hg2 : w1[2]'(by simp [w1, hw0L]) = wF2 := by simp [w1]
    have hg3 : w1[3]'(by simp [w1, hw0L]) = wF3 := by simp [w1]
    have hg4 : w1[4]'(by simp [w1, hw0L]) = wF4 := by simp [w1]
    have hg5 : w1[5]'(by simp [w1, hw0L]) = wF5 := by simp [w1]
    have hg6 : w1[6]'(by simp [w1, hw0L]) = w0[6]'(by omega) + dF5.regs.get .x6 + (0#32 - q0) := by
      simp [w1]
    have hg7 : w1[7]'(by simp [w1, hw0L]) = w0[7]'(by omega) + cF6 + q0 := by simp [w1]
    rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7]
    have hs1 : (w0.set 0 wF0)[1]'(by simp [hw0L]) = w0[1]'(by omega) := by simp
    have hs2 : ((w0.set 0 wF0).set 1 wF1)[2]'(by simp [hw0L]) = w0[2]'(by omega) := by simp
    have hs3 : (((w0.set 0 wF0).set 1 wF1).set 2 wF2)[3]'(by simp [hw0L]) = w0[3]'(by omega) := by
      simp
    have hs4 : ((((w0.set 0 wF0).set 1 wF1).set 2 wF2).set 3 wF3)[4]'(by simp [hw0L]) = w0[4]'(by
      omega) := by simp
    have hs5 : (((((w0.set 0 wF0).set 1 wF1).set 2 wF2).set 3 wF3).set 4 wF4)[5]'(by simp [hw0L]) =
      w0[5]'(by omega) := by simp
    rw [hs1] at hF1_eq
    rw [hs2] at hF2_eq
    rw [hs3] at hF3_eq
    rw [hs4] at hF4_eq
    rw [hs5] at hF5_eq
    have h0' : (wF0.toNat : Int) + (2 ^ 32 : Int) * cF0.toInt =
        ((w0[0]'(by omega)).toNat : Int) + q0.toInt * ((phaseBKnWords[0]'(by
          decide)).toNat : Int) := by
      rw [hwF0, hcF0]
      exact hf1_0.1
    rw [hnegQ0] at hf1_6
    have hcF0_eq : (evalAluBlock (0x0770 + 8 + 2 + 10 + 2 + 6 + 4) [(4, ⟨.ADD .x6 .x3 .x14⟩)]
      (evalAluBlock (0x0770 + 8 + 2 + 10 + 2) deF1L0B
        ((evalAluBlock (0x0770 + 8 + 2) deF1L0A ((evalAluBlock 0x0770 deFold1Init d0.regs).set .x14
          (phaseBRodataWords[0]'(by decide)))).set .x13 (w0[0]'(by omega))))).get .x6 = cF0 := rfl
    rw [hcF0_eq] at hF1_eq
    have h6' : ((w0[6]'(by omega) + dF5.regs.get .x6 + (0#32 - q0)).toNat : Int) +
        (2 ^ 32 : Int) * cF6.toInt = ((w0[6]'(by omega)).toNat : Int) +
          (dF5.regs.get .x6).toInt - q0.toInt := by
      simpa only [cF6, Int.add_neg_eq_sub] using hf1_6.1
    have h7' : ((w0[7]'(by omega) + cF6 + q0).toNat : Int) + (2 ^ 32 : Int) * q1.toInt =
        ((w0[7]'(by omega)).toNat : Int) + cF6.toInt + q0.toInt := hf1_7.1
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]
    exact fold1_telescope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      kN_words_identity h0' hF1_eq hF2_eq hF3_eq hF4_eq hF5_eq h6' h7'
  have hQ1_ediv : q1.toInt = ((evalWords32 w0 : Int) + q0.toInt * (kN : Int)).ediv (2 ^ 256 : Int) ∧
      (evalWords32 w1 : Int) = ((evalWords32 w0 : Int) + q0.toInt * (kN : Int)).emod
        (2 ^ 256 : Int) :=
    int_ediv_emod_unique hw1_eq (Int.natCast_nonneg _)
      (by
        have h := evalWords32_lt_pow w1
        rw [show w1.length = 8 by simp [w1, hw0L]] at h
        exact_mod_cast h)
  have hq1Range : -1 ≤ q1.toInt ∧ q1.toInt ≤ 1 := by
    rw [hQ1_ediv.1, hQ0_ediv.1, hQ0_ediv.2]
    exact hSpec2.2.1
  have hdmF7' : dmF7 =⋆ wordsAt outPtr w1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R' := by
    have hw1EqList : wF6s.set 7 (rf7.get .x13) = w1 := by
      dsimp only [wF6s, wF5s, w1]
      rw [e6B13, e7_13]
    rw [hw1EqList] at hdmF7
    fperm hdmF7
  -- Execute Fold 2 (`0x0880..0x095c`) via `de_fold2_spec`
  rw [show 0x087c + 4 = 0x0880 from rfl]
  have h1F7 : (evalAluBlock 0x087c [(4, ⟨.ADD .x5 .x6 .x14⟩)] rf7).get .x1 = retPc := by
    rf_norm [e7_1, hF5_1, hF4_1, hF3_1, hF2_1, hF1_1]
    rf_norm [deF1L0B, deF1L0A, deFold1Init, h0_1']
  have h2F7 : (evalAluBlock 0x087c [(4, ⟨.ADD .x5 .x6 .x14⟩)] rf7).get .x2 = d.regs.get .x2 := by
    rf_norm [e7_2, hF5_2, hF4_2, hF3_2, hF2_2, hF1_2]
    rf_norm [deF1L0B, deF1L0A, deFold1Init, h0_2']
  have h5F7 : (evalAluBlock 0x087c [(4, ⟨.ADD .x5 .x6 .x14⟩)] rf7).get .x5 = q1 := by
    rf_norm [e7_6, e7_14]
    rfl
  have h8F7 : (evalAluBlock 0x087c [(4, ⟨.ADD .x5 .x6 .x14⟩)] rf7).get .x8 = u := by
    rf_norm [e7_8, hF5_8, hF4_8, hF3_8, hF2_8, hF1_8]
    rf_norm [deF1L0B, deF1L0A, deFold1Init, h0_8]
  have h9F7 : (evalAluBlock 0x087c [(4, ⟨.ADD .x5 .x6 .x14⟩)] rf7).get .x9 = v := by
    rf_norm [e7_9, hF5_9, hF4_9, hF3_9, hF2_9, hF1_9]
    rf_norm [deF1L0B, deF1L0A, deFold1Init, h0_9]
  have h10F7 : (evalAluBlock 0x087c [(4, ⟨.ADD .x5 .x6 .x14⟩)] rf7).get .x10 = outPtr := by
    rf_norm [e7_10]
  have h11F7 : (evalAluBlock 0x087c [(4, ⟨.ADD .x5 .x6 .x14⟩)] rf7).get .x11 = 0x0ecc#32 := by
    rf_norm [e7_11]
  refine eventually_mono
    (de_fold2_spec (by simp [w1, hw0L]) hoAl hev hq1Range h1F7 h5F7 h10F7 h11F7 hdmF7')
    fun st ⟨hpcF, h1F, h2F, h8F, h9F, ⟨outFin, houtL, houtMod, hdmFin⟩, hlkF⟩ => ?_
  have houtEq : (evalWords32 outFin : Int) =
      sgUpdateDe2Fold kN u.toInt v.toInt (evalWords32 dWs) (evalWords32 eWs) := by
    have hfoldEq : (evalWords32 w1 : Int) + q1.toInt * (kN : Int) =
        sgUpdateDe2Fold kN u.toInt v.toInt (evalWords32 dWs) (evalWords32 eWs) := by
      dsimp only [sgUpdateDe2Fold]
      rw [hQ1_ediv.1, hQ1_ediv.2, hQ0_ediv.1, hQ0_ediv.2]
    rw [hfoldEq] at houtMod
    have hLt := evalWords32_lt_pow outFin
    rw [houtL] at hLt
    have hL1 : (evalWords32 outFin : Int) % (2 ^ 256 : Int) = (evalWords32 outFin : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hLt)
    have hR1 : sgUpdateDe2Fold kN u.toInt v.toInt (evalWords32 dWs) (evalWords32 eWs) %
      (2 ^ 256 : Int) =
        sgUpdateDe2Fold kN u.toInt v.toInt (evalWords32 dWs) (evalWords32 eWs) :=
      Int.emod_eq_of_lt hSpec2.2.2.1.1 hSpec2.2.2.1.2
    rw [hL1, hR1] at houtMod
    exact houtMod
  have hdmFinOut : st.ms.data.dmem =⋆ deMem inplace outPtr dPtr ePtr outFin dWs eWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
    cases inplace <;> simp only [deMem, R', Bool.false_eq_true, ↓reduceIte] at hdmFin ⊢ <;>
      fperm hdmFin
  refine ⟨hpcF, h1F, h2F.trans h2F7, h8F.trans h8F7, h9F.trans h9F7,
    ⟨outFin, houtL, houtEq, (by
      rw [houtEq]
      exact hSpec2.2.2.2), hdmFinOut⟩, ?_⟩
  rw [hlkF, hlk0]
  dsimp only [sgUpdateDeNLeak]
  rw [show aluBlockLeak (0x0770 + 8 + 2 + 10 + 2 + 6 + 4) [(4, ⟨.ADD .x6 .x3 .x14⟩)] =
    [.fetch 0x0790#32 4] from rfl]
  rw [show aluBlockLeak 0x0860 [(4, ⟨.SRAI .x7 .x6 31⟩)] = [.fetch 0x0860#32 4] from rfl]
  rw [show aluBlockLeak 0x087c [(4, ⟨.ADD .x5 .x6 .x14⟩)] = [.fetch 0x087c#32 4] from rfl]
  rw [show aluBlockLeak (0x0834 + 16 + 2) (deF1L6B1 ++ deF1L6B2) =
    aluBlockLeak 0x0846 deF1L6B1 ++ aluBlockLeak 0x0854 deF1L6B2 from rfl]
  rw [show aluBlockLeak (0x0860 + 4 + 2) (deF1L7A ++ deF1L7B) =
    aluBlockLeak 0x0866 deF1L7A ++ aluBlockLeak 0x0874 deF1L7B from rfl]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
