/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Logic.MemLemmas

/-!
# BitVec, Arithmetic, `array64`, & Arena Memory Bridges (`JitA64.ProofsMem`)

Pure `<= std3` algebraic and separation-logic bridges used by `JitA64.ProofsOp` and
`JitA64.ProofsRun`:
1. Exact agreement between `Lqb0.InterpSpec` (`constLo`, `constHi`, all 14 `evalBinOp` opcodes
   `3..16`, `inBounds`) and Kraken AArch64 `BitVec 64` / `StatusFlags.subs` semantics.
2. Separation-logic `Mem.loadInt` / `Mem.storeInt` rules for flat `array64` frame buffers,
   48-byte native saved-register frames, and `memToBytes` linear arenas (`load8/32/64`,
   `store8/32/64`, `loadLE`, `storeLE`, initial arena copy, and output slice readback).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel

public section

/-! ## 1. `BitVec 64`, `constLo`/`constHi`, `evalBinOp`, & `inBounds` Lemmas -/

private theorem int64_ofNat_toInt_lt {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofNat n).toBitVec.toInt = (n : Int)
  rw [Int64.toBitVec_ofNat', BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]

private theorem bv64_ofInt_ofNat_lt {n : Nat} (h : n < 2 ^ 63) :
    BitVec.ofInt 64 (Int64.ofNat n).toInt = BitVec.ofNat 64 n := by
  rw [int64_ofNat_toInt_lt h, BitVec.ofInt_natCast]

private theorem bv64_and_ffff {n : Nat} (h : n < 65536) :
    BitVec.ofNat 64 n &&& 0xFFFF#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  have h2 : (0xFFFF : Nat) % 2 ^ 64 = 2 ^ 16 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem bv64_constLo_eq (imm : Nat) :
    let lo16 := imm % 65536
    let hi16 := (imm / 65536) % 65536
    let v1 := (BitVec.ofInt 64 (Int64.ofNat lo16).toInt &&& 0xFFFF#64) <<< 0
    (v1 &&& ~~~(0xFFFF#64 <<< 16)) |||
      ((BitVec.ofInt 64 (Int64.ofNat hi16).toInt &&& 0xFFFF#64) <<< 16) =
      BitVec.ofNat 64 (imm % u32Mod) := by
  dsimp only
  have hlo : imm % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hhi : (imm / 65536) % 65536 < 65536 := Nat.mod_lt _ (by decide)
  rw [bv64_ofInt_ofNat_lt (by omega), bv64_ofInt_ofNat_lt (by omega),
    bv64_and_ffff hlo, bv64_and_ffff hhi]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.sub_zero]
  have hu32 : u32Mod = 2 ^ 32 := rfl
  rw [hu32, Nat.testBit_mod_two_pow]
  by_cases h16 : i < 16
  · have hlt32 : i < 32 := by omega
    have hloB : (imm % 65536).testBit i = imm.testBit i := by
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow]
      simp [h16]
    simp [h16, hlt32, hloB]
  · by_cases h32 : i < 32
    · have hge16 : 16 ≤ i := by omega
      have hlo0 : (imm % 65536).testBit i = false := Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge16
        omega)
      have hhiB : ((imm / 65536) % 65536).testBit (i - 16) = imm.testBit i := by
        rw [show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow,
          ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        simp [show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega]
      simp [h16, h32, hlo0, hhiB, show i - 16 < 64 by omega]
    · have hge16 : 16 ≤ i := by omega
      have hlo0 : (imm % 65536).testBit i = false := Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge16
        omega)
      have hhi0 : ((imm / 65536) % 65536).testBit (i - 16) = false := Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 16 ≤ 2 ^ (i - 16) := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      simp [h16, h32, hlo0, hhi0]

theorem bv64_constHi_eq (oldVal : BitVec 64) (imm : Nat) :
    let lo16 := imm % 65536
    let hi16 := (imm / 65536) % 65536
    let v1 := (oldVal &&& ~~~(0xFFFF#64 <<< 32)) |||
      ((BitVec.ofInt 64 (Int64.ofNat lo16).toInt &&& 0xFFFF#64) <<< 32)
    (v1 &&& ~~~(0xFFFF#64 <<< 48)) |||
      ((BitVec.ofInt 64 (Int64.ofNat hi16).toInt &&& 0xFFFF#64) <<< 48) =
      BitVec.ofNat 64 (oldVal.toNat % u32Mod + (imm % u32Mod) * u32Mod) := by
  dsimp only
  have hlo : imm % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hhi : (imm / 65536) % 65536 < 65536 := Nat.mod_lt _ (by decide)
  rw [bv64_ofInt_ofNat_lt (by omega), bv64_ofInt_ofNat_lt (by omega),
    bv64_and_ffff hlo, bv64_and_ffff hhi]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hrhs : (oldVal.toNat % u32Mod + (imm % u32Mod) * u32Mod).testBit i =
      if i < 32 then oldVal.getLsbD i else (imm % u32Mod).testBit (i - 32) := by
    have hu32 : u32Mod = 2 ^ 32 := rfl
    rw [hu32, Nat.add_comm, Nat.mul_comm (imm % 2 ^ 32),
      Nat.testBit_two_pow_mul_add (a := imm % 2 ^ 32) (b := oldVal.toNat % 2 ^ 32)
        (Nat.mod_lt _ (by decide))]
    by_cases h32 : i < 32
    · simp only [h32, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    · simp only [h32, ↓reduceIte]
  rw [hrhs]
  by_cases h32 : i < 32
  · simp [h32, show i < 48 by omega]
  · by_cases h48 : i < 48
    · have hmask : Nat.testBit 65535 (i - 32) = true := by
        have h16 : (65535 : Nat) = 2 ^ 16 - 1 := rfl
        rw [h16, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hloB : (imm % 65536).testBit (i - 32) = (imm % u32Mod).testBit (i - 32) := by
        rw [show (65536 : Nat) = 2 ^ 16 from rfl, show u32Mod = 2 ^ 32 from rfl,
          Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        simp [show i - 32 < 16 by omega, show i - 32 < 32 by omega]
      simp [h32, h48, hmask, hloB, show i - 32 < 64 by omega]
    · have hmask : Nat.testBit 65535 (i - 48) = true := by
        have h16 : (65535 : Nat) = 2 ^ 16 - 1 := rfl
        rw [h16, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hhiB : ((imm / 65536) % 65536).testBit (i - 48) = (imm % u32Mod).testBit (i - 32) := by
        rw [show (65536 : Nat) = 2 ^ 16 from rfl, show u32Mod = 2 ^ 32 from rfl,
          Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
          ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        simp [show i - 48 < 16 by omega, show i - 32 < 32 by omega,
          show 16 + (i - 48) = i - 32 by omega]
      simp [h32, h48, hmask, hhiB, show i - 48 < 64 by omega]

theorem bv64_add_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      BitVec.ofNat 64 ((a % u64Mod + b % u64Mod) % u64Mod) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, u64Mod]
  omega

theorem bv64_sub_eq (a b : Nat) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (sub64 (a % u64Mod) (b % u64Mod)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, sub64, u64Mod]
  omega

theorem bv64_mul_eq (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b + 0#64 =
      BitVec.ofNat 64 (((a % u64Mod) * (b % u64Mod)) % u64Mod) := by
  rw [BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, u64Mod, Nat.mod_mod]

theorem bv64_udiv_eq (a b : Nat) :
    (if BitVec.ofNat 64 b == 0#64 then 0#64 else BitVec.ofNat 64 a / BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (if Nat.beq (b % u64Mod) 0 then 0 else (a % u64Mod) / (b % u64Mod)) := by
  by_cases hb : b % u64Mod = 0
  · have hbv : BitVec.ofNat 64 b = 0#64 := BitVec.eq_of_toNat_eq (by simpa [u64Mod] using hb)
    simp [hb, hbv]
  · have hbv : (BitVec.ofNat 64 b == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp at this
      exact hb this
    have hnb : Nat.beq (b % u64Mod) 0 = false := by
      cases h : Nat.beq (b % u64Mod) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hb
    rw [hbv, hnb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, u64Mod]
    exact (Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))).symm

theorem bv64_umod_eq (a b : Nat) :
    let va := BitVec.ofNat 64 a
    let vb := BitVec.ofNat 64 b
    let q := if vb == 0#64 then 0#64 else va / vb
    va - q * vb =
      BitVec.ofNat 64
        (if Nat.beq (b % u64Mod) 0 then a % u64Mod else (a % u64Mod) % (b % u64Mod)) := by
  dsimp only
  by_cases hb : b % u64Mod = 0
  · have hbv : BitVec.ofNat 64 b = 0#64 := BitVec.eq_of_toNat_eq (by simpa [u64Mod] using hb)
    simp [hb, hbv]
    apply BitVec.eq_of_toNat_eq
    simp [u64Mod]
  · have hbv : (BitVec.ofNat 64 b == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp at this
      exact hb this
    have hnb : Nat.beq (b % u64Mod) 0 = false := by
      cases h : Nat.beq (b % u64Mod) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hb
    rw [hbv, hnb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat, u64Mod]
    have ha' : a % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hb' : 0 < b % 2 ^ 64 := Nat.pos_of_ne_zero hb
    have hdm : a % 2 ^ 64 / (b % 2 ^ 64) * (b % 2 ^ 64) + a % 2 ^ 64 % (b % 2 ^ 64) =
        a % 2 ^ 64 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (a % 2 ^ 64) (b % 2 ^ 64)
    have hprodLt : a % 2 ^ 64 / (b % 2 ^ 64) * (b % 2 ^ 64) < 2 ^ 64 := by omega
    have hremLt : a % 2 ^ 64 % (b % 2 ^ 64) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hprodLt]
    have hpow : (18446744073709551616 : Nat) = 2 ^ 64 := rfl
    rw [hpow, Nat.mod_eq_of_lt hremLt]
    omega

theorem bv64_land_eq (a b : Nat) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b =
      BitVec.ofNat 64 (Nat.land (a % u64Mod) (b % u64Mod) % u64Mod) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, u64Mod]
  change (a % 2 ^ 64) &&& (b % 2 ^ 64) = ((a % 2 ^ 64) &&& (b % 2 ^ 64)) % 2 ^ 64 % 2 ^ 64
  have hlt : (a % 2 ^ 64) &&& (b % 2 ^ 64) < 2 ^ 64 :=
    Nat.and_lt_two_pow _ (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem bv64_lor_eq (a b : Nat) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b =
      BitVec.ofNat 64 (Nat.lor (a % u64Mod) (b % u64Mod) % u64Mod) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, u64Mod]
  change (a % 2 ^ 64) ||| (b % 2 ^ 64) = ((a % 2 ^ 64) ||| (b % 2 ^ 64)) % 2 ^ 64 % 2 ^ 64
  have hlt : (a % 2 ^ 64) ||| (b % 2 ^ 64) < 2 ^ 64 :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem bv64_xor_eq (a b : Nat) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b =
      BitVec.ofNat 64 (Nat.xor (a % u64Mod) (b % u64Mod) % u64Mod) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, u64Mod]
  change (a % 2 ^ 64) ^^^ (b % 2 ^ 64) = ((a % 2 ^ 64) ^^^ (b % 2 ^ 64)) % 2 ^ 64 % 2 ^ 64
  have hlt : (a % 2 ^ 64) ^^^ (b % 2 ^ 64) < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem bv64_shl_eq (a b : Nat) :
    BitVec.ofNat 64 a <<< ((BitVec.ofNat 64 b).toNat % 64) =
      BitVec.ofNat 64 (Nat.shiftLeft (a % u64Mod) ((b % u64Mod) % 64) % u64Mod) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  change (a % 2 ^ 64) <<< (b % 2 ^ 64 % 64) % 2 ^ 64 =
    (a % 2 ^ 64) <<< (b % 2 ^ 64 % 64) % 2 ^ 64 % 2 ^ 64
  rw [Nat.mod_mod]

theorem bv64_lshr_eq (a b : Nat) :
    (BitVec.ofNat 64 a).ushiftRight ((BitVec.ofNat 64 b).toNat % 64) =
      BitVec.ofNat 64 (Nat.shiftRight ((a % u64Mod) % u64Mod) ((b % u64Mod) % 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, u64Mod, Nat.mod_mod]
  have hlt : (a % 2 ^ 64) >>> ((b % 2 ^ 64) % 64) < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  exact (Nat.mod_eq_of_lt hlt).symm

theorem bv64_ashr_eq (a b : Nat) :
    (BitVec.ofNat 64 a).sshiftRight ((BitVec.ofNat 64 b).toNat % 64) =
      BitVec.ofNat 64 (ashr64 (a % u64Mod) (b % u64Mod)) := by
  unfold ashr64
  dsimp only
  let v := a % u64Mod
  let sh := (b % u64Mod) % 64
  have hvMod : v % u64Mod = v := Nat.mod_mod _ _
  have hvLt : v < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hshLt : sh < 64 := Nat.mod_lt _ (by decide)
  have hshEq : (BitVec.ofNat 64 b).toNat % 64 = sh := by
    simp only [BitVec.toNat_ofNat]; rfl
  change (BitVec.ofNat 64 a).sshiftRight ((BitVec.ofNat 64 b).toNat % 64) =
    BitVec.ofNat 64 (if (sh.beq 0 || (v % u64Mod + 1).ble u64SignBit) = true
      then (v % u64Mod).shiftRight sh
      else ((v % u64Mod).shiftRight sh).lor (u64Mod - Nat.shiftLeft 1 (64 - sh)))
  rw [hvMod, hshEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hnot64 : ¬ 64 ≤ i := by omega
  simp only [hnot64, decide_false, Bool.not_false, Bool.true_and]
  have hmsb : (BitVec.ofNat 64 a).msb = decide (u64SignBit ≤ v) := by
    rw [BitVec.msb_eq_decide]
    change decide (2 ^ 63 ≤ a % 2 ^ 64) = decide (u64SignBit ≤ v)
    rfl
  by_cases hsh0 : sh = 0
  · rw [hsh0]
    have hcond : (Nat.beq 0 0 || Nat.ble (v + 1) u64SignBit) = true := by rfl
    simp only [hcond, ↓reduceIte, Nat.zero_add, hi, BitVec.getLsbD_ofNat, decide_true,
      Bool.true_and]
    change a.testBit i = ((a % 2 ^ 64) >>> 0).testBit i
    rw [Nat.shiftRight_zero, Nat.testBit_mod_two_pow]
    simp [hi]
  · have hbeqF : Nat.beq sh 0 = false := by
      cases h : Nat.beq sh 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hsh0
    by_cases hpos : v < u64SignBit
    · have hbleT : Nat.ble (v + 1) u64SignBit = true := Nat.ble_eq.mpr (by omega)
      have hmsbF : (BitVec.ofNat 64 a).msb = false := by rw [hmsb]; exact decide_eq_false (by omega)
      simp only [hbeqF, hbleT, Bool.false_or, ↓reduceIte, hmsbF, BitVec.getLsbD_ofNat, hi,
        decide_true, Bool.true_and]
      change (if sh + i < 64 then decide (sh + i < 64) && a.testBit (sh + i) else false) =
        (v >>> sh).testBit i
      rw [Nat.testBit_shiftRight]
      by_cases his : sh + i < 64
      · simp only [his, decide_true, Bool.true_and, ↓reduceIte]
        rw [show v = a % 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
        simp [his]
      · simp only [his, ↓reduceIte]
        have hlt2 : v < 2 ^ (sh + i) := by
          have hpow : 2 ^ 64 ≤ 2 ^ (sh + i) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact (Nat.testBit_lt_two_pow hlt2).symm
    · have hbleF : Nat.ble (v + 1) u64SignBit = false := by
        cases h : Nat.ble (v + 1) u64SignBit
        · rfl
        · have := Nat.ble_eq.mp h; omega
      have hmsbT : (BitVec.ofNat 64 a).msb = true := by rw [hmsb]; exact decide_eq_true (by omega)
      simp only [hbeqF, hbleF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hmsbT,
        BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      change (if sh + i < 64 then decide (sh + i < 64) && a.testBit (sh + i) else true) =
        ((v >>> sh) ||| (u64Mod - (1 <<< (64 - sh)))).testBit i
      rw [Nat.testBit_or, Nat.testBit_shiftRight, show (1 <<< (64 - sh)) = 2 ^ (64 - sh) by
        rw [Nat.shiftLeft_eq, Nat.one_mul]]
      have hmaskBit : (u64Mod - 2 ^ (64 - sh)).testBit i = decide (64 - sh ≤ i) := by
        have hsub : u64Mod - 2 ^ (64 - sh) = (2 ^ sh - 1) * 2 ^ (64 - sh) := by
          have hmul : 2 ^ sh * 2 ^ (64 - sh) = u64Mod := by
            rw [← Nat.pow_add, show sh + (64 - sh) = 64 by omega]
          rw [Nat.sub_mul, Nat.one_mul, hmul]
        rw [hsub, show (2 ^ sh - 1) * 2 ^ (64 - sh) = (2 ^ sh - 1) <<< (64 - sh) by
          rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
        by_cases hge : 64 - sh ≤ i
        · simp [hge, show i - (64 - sh) < sh by omega]
        · simp [hge]
      rw [hmaskBit]
      by_cases his : sh + i < 64
      · simp only [his, decide_true, Bool.true_and, ↓reduceIte,
          show ¬ 64 - sh ≤ i by omega, decide_false, Bool.or_false]
        rw [show v = a % 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
        simp [his]
      · simp [his, show 64 - sh ≤ i by omega]

theorem bv64_subs_c_iff (va vb : BitVec 64) :
    (StatusFlags.subs (va - vb) va vb).c = decide (vb.toNat ≤ va.toNat) := by
  simp only [StatusFlags.subs, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_sub]
  have ha := va.isLt; have hb := vb.isLt
  by_cases hle : vb.toNat ≤ va.toNat
  · have hmod : (2 ^ 64 - vb.toNat + va.toNat) % 2 ^ 64 = va.toNat - vb.toNat := by omega
    rw [hmod]
    simp only [hle, decide_true]
    exact beq_iff_eq.mpr (by omega)
  · have hmod : (2 ^ 64 - vb.toNat + va.toNat) % 2 ^ 64 = 2 ^ 64 + va.toNat - vb.toNat := by omega
    rw [hmod]
    simp only [hle, decide_false]
    exact beq_false_of_ne (by omega)

theorem bv64_subs_ceq_eq (a b : Nat) :
    let va := BitVec.ofNat 64 a
    let vb := BitVec.ofNat 64 b
    let st := StatusFlags.subs (va - vb) va vb
    (if CondCode.NE.interp st then 0#64 else 0#64 + 1#64) =
      BitVec.ofNat 64 (if Nat.beq (a % u64Mod) (b % u64Mod) then 1 else 0) := by
  dsimp only
  simp only [CondCode.interp, StatusFlags.subs, StatusFlags.from_result]
  by_cases heq : a % u64Mod = b % u64Mod
  · have hbv : BitVec.ofNat 64 a = BitVec.ofNat 64 b :=
      BitVec.eq_of_toNat_eq (by simpa [u64Mod] using heq)
    have hsub0 : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.zero 64 := by
      rw [hbv, BitVec.sub_self]; rfl
    have hbeq : Nat.beq (a % u64Mod) (b % u64Mod) = true := Nat.beq_eq.mpr heq
    rw [hsub0, hbeq]; rfl
  · have hne : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ BitVec.zero 64 := by
      intro h
      change BitVec.ofNat 64 a - BitVec.ofNat 64 b = 0#64 at h
      have h0 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
        have h1 := congrArg (· + BitVec.ofNat 64 b) h
        rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
        exact h1
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      exact heq this
    have hzF : (BitVec.ofNat 64 a - BitVec.ofNat 64 b == BitVec.zero 64) = false :=
      beq_false_of_ne hne
    have hbeqF : Nat.beq (a % u64Mod) (b % u64Mod) = false := by
      cases h : Nat.beq (a % u64Mod) (b % u64Mod)
      · rfl
      · exact absurd (Nat.beq_eq.mp h) heq
    simp only [hzF, hbeqF]; rfl

theorem bv64_subs_cult_eq (a b : Nat) :
    let va := BitVec.ofNat 64 a
    let vb := BitVec.ofNat 64 b
    let st := StatusFlags.subs (va - vb) va vb
    (if CondCode.CS.interp st then 0#64 else 0#64 + 1#64) =
      BitVec.ofNat 64 (if Nat.ble (a % u64Mod + 1) (b % u64Mod) then 1 else 0) := by
  dsimp only
  simp only [CondCode.interp, bv64_subs_c_iff, BitVec.toNat_ofNat]
  by_cases hlt : a % u64Mod < b % u64Mod
  · have h1 : decide (b % 2 ^ 64 ≤ a % 2 ^ 64) = false := decide_eq_false (by
      dsimp only [u64Mod] at hlt; omega)
    have h2 : Nat.ble (a % u64Mod + 1) (b % u64Mod) = true := Nat.ble_eq.mpr (by omega)
    rw [h1, h2]; rfl
  · have h1 : decide (b % 2 ^ 64 ≤ a % 2 ^ 64) = true := decide_eq_true (by
      dsimp only [u64Mod] at hlt; omega)
    have h2 : Nat.ble (a % u64Mod + 1) (b % u64Mod) = false := by
      cases h : Nat.ble (a % u64Mod + 1) (b % u64Mod)
      · rfl
      · have := Nat.ble_eq.mp h; omega
    rw [h1, h2]; rfl

private theorem xor_signBit_eq (x : Nat) (hx : x < 2 ^ 64) :
    ((Nat.xor x u64SignBit : Nat) : Int) = (BitVec.ofNat 64 x).toInt + (2 ^ 63 : Int) := by
  have h1 : (BitVec.ofNat 64 x).toInt =
      if 2 * x < 2 ^ 64 then (x : Int) else (x : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    rfl
  have hxor : Nat.xor x u64SignBit = if x < u64SignBit then x + u64SignBit else x - u64SignBit := by
    have hbv : BitVec.ofNat 64 (Nat.xor x u64SignBit) =
        BitVec.ofNat 64 (if x < u64SignBit then x + u64SignBit else x - u64SignBit) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      change (x ^^^ u64SignBit).testBit i = _
      rw [Nat.testBit_xor]
      have hsb : u64SignBit.testBit i = decide (i = 63) := by
        rw [show u64SignBit = 2 ^ 63 from rfl, Nat.testBit_two_pow]
        by_cases h63 : i = 63 <;> simp [h63, eq_comm]
      rw [hsb]
      by_cases hlt : x < u64SignBit
      · simp only [hlt, ↓reduceIte]
        have hadd : x + u64SignBit = 2 ^ 63 * 1 + x := by dsimp only [u64SignBit]; omega
        rw [hadd, Nat.testBit_two_pow_mul_add (a := 1) (b := x) hlt]
        by_cases hi63 : i < 63
        · simp [hi63, show ¬ i = 63 by omega]
        · have rfl63 : i = 63 := by omega
          subst rfl63
          have hx63 : x.testBit 63 = false := Nat.testBit_lt_two_pow hlt
          simp [hx63]
      · simp only [hlt, ↓reduceIte]
        have hxEq : x = 2 ^ 63 * 1 + (x - u64SignBit) := by dsimp only [u64SignBit] at hlt ⊢; omega
        have hsubLt : x - u64SignBit < 2 ^ 63 := by dsimp only [u64SignBit] at hlt ⊢; omega
        conv => lhs; rw [hxEq, Nat.testBit_two_pow_mul_add (a := 1) (b := x - u64SignBit) hsubLt]
        by_cases hi63 : i < 63
        · simp [hi63, show ¬ i = 63 by omega]
        · have rfl63 : i = 63 := by omega
          subst rfl63
          have hs63 : (x - u64SignBit).testBit 63 = false := Nat.testBit_lt_two_pow hsubLt
          simp [hs63]
    have hnat := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_ofNat] at hnat
    have hlt1 : Nat.xor x u64SignBit < 2 ^ 64 := Nat.xor_lt_two_pow hx (by decide)
    have hlt2 : (if x < u64SignBit then x + u64SignBit else x - u64SignBit) < 2 ^ 64 := by
      dsimp only [u64SignBit]; split <;> omega
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat
  rw [hxor, h1]
  dsimp only [u64SignBit]
  split <;> split <;> omega

theorem bv64_subs_ge_iff (va vb : BitVec 64) :
    CondCode.GE.interp (StatusFlags.subs (va - vb) va vb) = decide (vb.toInt ≤ va.toInt) := by
  simp only [CondCode.interp, StatusFlags.subs, StatusFlags.from_result, BitVec.signed]
  have ha := va.toInt_lt; have ha2 := va.le_toInt
  have hb := vb.toInt_lt; have hb2 := vb.le_toInt
  have hr := (va - vb).toInt_lt; have hr2 := (va - vb).le_toInt
  have hmod : (va - vb).toInt = (va.toInt - vb.toInt).bmod (2 ^ 64) := by
    rw [BitVec.toInt_sub]
  have hmsb : (va - vb).msb = decide ((va - vb).toInt < 0) := by
    rw [BitVec.msb_eq_toInt]
  rw [hmsb]
  by_cases hlo : -(2 ^ 63 : Int) ≤ va.toInt - vb.toInt
  · by_cases hhi : va.toInt - vb.toInt < 2 ^ 63
    · have hno : (va - vb).toInt = va.toInt - vb.toInt := by
        rw [hmod]; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [hno]
      simp only [bne_self_eq_false]
      by_cases hge : vb.toInt ≤ va.toInt <;>
        simp [hge, show (va.toInt - vb.toInt < 0) ↔ ¬ (vb.toInt ≤ va.toInt) by omega]
    · have hov : (va - vb).toInt = va.toInt - vb.toInt - 2 ^ 64 := by
        rw [hmod]
        have h1 : va.toInt - vb.toInt - 2 ^ 64 = (va.toInt - vb.toInt - 2 ^ 64).bmod (2 ^ 64) :=
          (Int.bmod_eq_of_le (by omega) (by omega)).symm
        rw [h1]
        simp [Int.bmod]
      rw [hov]
      have hneg : decide (va.toInt - vb.toInt - 2 ^ 64 < 0) = true := decide_eq_true (by omega)
      have hv : (va.toInt - vb.toInt - 2 ^ 64 != va.toInt - vb.toInt) = true :=
        bne_iff_ne.mpr (by omega)
      have hge : decide (vb.toInt ≤ va.toInt) = true := decide_eq_true (by omega)
      rw [hneg, hv, hge]; rfl
  · have hov : (va - vb).toInt = va.toInt - vb.toInt + 2 ^ 64 := by
      rw [hmod]
      have h1 : va.toInt - vb.toInt + 2 ^ 64 = (va.toInt - vb.toInt + 2 ^ 64).bmod (2 ^ 64) :=
        (Int.bmod_eq_of_le (by omega) (by omega)).symm
      rw [h1]
      simp [Int.bmod]
    rw [hov]
    have hnn : decide (va.toInt - vb.toInt + 2 ^ 64 < 0) = false := decide_eq_false (by omega)
    have hv : (va.toInt - vb.toInt + 2 ^ 64 != va.toInt - vb.toInt) = true :=
      bne_iff_ne.mpr (by omega)
    have hge : decide (vb.toInt ≤ va.toInt) = false := decide_eq_false (by omega)
    rw [hnn, hv, hge]; rfl

theorem bv64_subs_cslt_eq (a b : Nat) :
    let va := BitVec.ofNat 64 a
    let vb := BitVec.ofNat 64 b
    let st := StatusFlags.subs (va - vb) va vb
    (if CondCode.GE.interp st then 0#64 else 0#64 + 1#64) =
      BitVec.ofNat 64 (cslt64 (a % u64Mod) (b % u64Mod)) := by
  dsimp only
  rw [bv64_subs_ge_iff]
  unfold cslt64
  rw [Nat.mod_mod, Nat.mod_mod]
  have ha := xor_signBit_eq (a % u64Mod) (Nat.mod_lt _ (by decide))
  have hb := xor_signBit_eq (b % u64Mod) (Nat.mod_lt _ (by decide))
  have htoa : (BitVec.ofNat 64 (a % u64Mod)).toInt = (BitVec.ofNat 64 a).toInt := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp [u64Mod]
  have htob : (BitVec.ofNat 64 (b % u64Mod)).toInt = (BitVec.ofNat 64 b).toInt := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp [u64Mod]
  rw [htoa] at ha; rw [htob] at hb
  by_cases hlt : (BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt
  · have h1 : decide ((BitVec.ofNat 64 b).toInt ≤ (BitVec.ofNat 64 a).toInt) = false :=
      decide_eq_false (by omega)
    have h2 : Nat.ble (Nat.xor (a % u64Mod) u64SignBit + 1)
        (Nat.xor (b % u64Mod) u64SignBit) = true := Nat.ble_eq.mpr (by omega)
    dsimp only; rw [h1, h2]; rfl
  · have h1 : decide ((BitVec.ofNat 64 b).toInt ≤ (BitVec.ofNat 64 a).toInt) = true :=
      decide_eq_true (by omega)
    have h2 : Nat.ble (Nat.xor (a % u64Mod) u64SignBit + 1)
        (Nat.xor (b % u64Mod) u64SignBit) = false := by
      cases h : Nat.ble (Nat.xor (a % u64Mod) u64SignBit + 1) (Nat.xor (b % u64Mod) u64SignBit)
      · rfl
      · have := Nat.ble_eq.mp h; omega
    dsimp only; rw [h1, h2]; rfl

theorem inBounds_wEff_iff {arenaLen addr w : Nat} (ha : arenaLen ≤ maxArenaLen) :
    let wEff := if w < u32Mod then w else maxArenaLen + 1
    (wEff ≤ arenaLen ∧ addr % u64Mod ≤ arenaLen - wEff) ↔
      inBounds arenaLen (addr % u64Mod) w = true := by
  dsimp only [inBounds]
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  dsimp only [u32Mod, maxArenaLen] at ha ⊢
  split
  · exact Iff.rfl
  · constructor <;> (intro h; omega)

/-! ## 2. `array64`, Saved-Stack, & Status-Word Memory Bridges -/

theorem mem_loadInt_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    ∃ z, Mem.loadInt m (a + BitVec.ofNat 64 (8 * i)) 8 = some z ∧
      BitVec.ofInt 64 z = xs[i] := by
  have hlv := loadVal_array64 hi h
  simp only [loadVal, Ty.bytes, Option.bind_eq_some_iff] at hlv
  rcases hlv with ⟨z, hz, hof⟩
  refine ⟨z, hz, ?_⟩
  simpa [ofBits] using hof

theorem mem_storeInt_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    (∃ z, Mem.loadInt m (a + BitVec.ofNat 64 (8 * i)) 8 = some z) ∧
      (array64 a (xs.set i v) ⋆ R)
        (Mem.storeInt m (a + BitVec.ofNat 64 (8 * i)) 8 v.toInt) := by
  obtain ⟨⟨z, hz⟩, hst⟩ := store_array64 v hi h
  exact ⟨⟨z, hz⟩, hst⟩

theorem mem_loadBytes_array64_head {a v : BitVec 64} {rest : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a (v :: rest) ⋆ R) m) :
    m.loadBytes a 8 = some (Int.toBytes 8 v.toInt) := by
  rw [array64_cons, sep_assoc] at h
  have hcell : (Eq ((Int.toBytes 8 v.toInt).At a) ⋆ (array64 (a + 8) rest ⋆ R)) m := h
  have hlen : (Int.toBytes 8 v.toInt).length = 8 := Int.toBytes_length 8 _
  simpa [hlen] using
    loadBytes_sep_At (by rw [hlen]; decide : (Int.toBytes 8 v.toInt).length ≤ 2 ^ 64)
    hcell

private theorem toBytes_succ_nat (k x : Nat) :
    Int.toBytes (k + 1) (x : Int) =
      UInt8.ofNat (x % 256) :: Int.toBytes k ((x / 256 : Nat) : Int) := by
  have h1 : (((x : Int).take 8).toNat).toUInt8 = UInt8.ofNat (x % 256) := by
    change UInt8.ofNat (((x : Int) % (2 ^ 8 : Int)).toNat) = UInt8.ofNat (x % 256)
    congr 1
  have h2 : (x : Int) / 256 = ((x / 256 : Nat) : Int) := by omega
  change (((x : Int).take 8).toNat).toUInt8 :: Int.toBytes k ((x : Int) / 256) = _
  rw [h1, h2]

private theorem littleEndianNat_toBytes (k : Nat) (x : Nat) :
    littleEndianNat ((Int.toBytes k (x : Int)).map UInt8.toNat) = x % 2 ^ (8 * k) := by
  induction k generalizing x with
  | zero => simp [Int.toBytes, littleEndianNat, Nat.mod_one]
  | succ k ih =>
    rw [toBytes_succ_nat, List.map_cons, littleEndianNat, ih (x / 256)]
    have hb : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      simp [UInt8.toNat_ofNat']
    rw [hb, Nat.mod_mod, show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
    have h256 : 2 ^ 8 = 256 := rfl
    rw [h256]
    have h1 : x = x % 256 + 256 * (x / 256) := by omega
    conv => rhs; rw [h1]
    have hlt : x % 256 < 256 := Nat.mod_lt _ (by decide)
    have hdiv : (x % 256 + 256 * (x / 256)) % (256 * 2 ^ (8 * k)) =
        x % 256 + 256 * ((x / 256) % 2 ^ (8 * k)) := by
      have hp : 0 < 2 ^ (8 * k) := Nat.two_pow_pos _
      have hm1 := Nat.div_add_mod (x / 256) (2 ^ (8 * k))
      have hm2 : (x / 256) % 2 ^ (8 * k) < 2 ^ (8 * k) := Nat.mod_lt _ hp
      have hre : x % 256 + 256 * (x / 256) =
          (256 * 2 ^ (8 * k)) * ((x / 256) / 2 ^ (8 * k)) +
            (x % 256 + 256 * ((x / 256) % 2 ^ (8 * k))) := by
        calc x % 256 + 256 * (x / 256)
            = x % 256 + 256 * (2 ^ (8 * k) * ((x / 256) / 2 ^ (8 * k)) +
                (x / 256) % 2 ^ (8 * k)) := by rw [hm1]
          _ = (256 * 2 ^ (8 * k)) * ((x / 256) / 2 ^ (8 * k)) +
                (x % 256 + 256 * ((x / 256) % 2 ^ (8 * k))) := by
              rw [Nat.mul_add, Nat.mul_assoc]; omega
      rw [hre, Nat.mul_add_mod, Nat.mod_eq_of_lt]
      have : 256 * ((x / 256) % 2 ^ (8 * k)) + 256 ≤ 256 * 2 ^ (8 * k) := by
        calc 256 * ((x / 256) % 2 ^ (8 * k)) + 256
            = 256 * ((x / 256) % 2 ^ (8 * k) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 256 * 2 ^ (8 * k) := Nat.mul_le_mul_left 256 (by omega)
      omega
    exact hdiv.symm

theorem decodeU64LE_toBytes8 (v : BitVec 64) :
    decodeU64LE (Int.toBytes 8 v.toInt) = v.toNat := by
  unfold decodeU64LE
  have hto : Int.toBytes 8 v.toInt = Int.toBytes 8 (v.toNat : Int) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (v.toNat : Int))]
    congr 1
    simp only [Int.take, BitVec.toInt_eq_toNat_cond]
    have hlt := v.isLt
    split <;> omega
  rw [hto, littleEndianNat_toBytes]
  exact Nat.mod_eq_of_lt v.isLt

theorem replicate_zero_eq_array64 (a : BitVec 64) :
    ∀ (n : Nat), 8 * n ≤ 2 ^ 64 →
      Eq ((List.replicate (8 * n) (0 : UInt8)).At a) = array64 a (List.replicate n 0#64)
  | 0, _ => by
    simp only [Nat.mul_zero, List.replicate_zero, array64_nil]
    funext m
    rw [emp_iff]
    have hem : (([] : List UInt8).At a) = ∅ := by
      apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr
      intro k hk; rw [mem_At_iff] at hk; rcases hk with ⟨_, h, _⟩; cases h
    rw [hem]; exact propext eq_comm
  | n + 1, hn => by
    have h8 : List.replicate (8 * (n + 1)) (0 : UInt8) =
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate (8 * n) (0 : UInt8) := by
      have hz : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := rfl
      rw [hz]
      apply List.ext_getElem
      · simp; omega
      · intro i _ _
        simp only [List.getElem_replicate, List.getElem_append]
        split <;> simp
    rw [h8, List.replicate_succ, array64_cons]
    have hsep := Mem.At_append_sep (Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (List.replicate (8 * n) (0 : UInt8)) a
      (by rw [Int.toBytes_length, List.length_replicate]; omega)
    rw [Int.toBytes_length] at hsep
    rw [hsep, replicate_zero_eq_array64 (a + 8#64) n (by omega)]
    rfl

private theorem bytes_to_array64_aux (a : BitVec 64) :
    ∀ (n : Nat) (bs : List UInt8), bs.length = 8 * n → 8 * n ≤ 2 ^ 64 →
      ∃ ws : List (BitVec 64), ws.length = n ∧ Eq (bs.At a) = array64 a ws
  | 0, bs, hlen, _ => by
    cases bs with
    | nil =>
      refine ⟨[], rfl, ?_⟩
      simpa using replicate_zero_eq_array64 a 0 (by decide)
    | cons _ _ => simp at hlen
  | n + 1, bs, hlen, hbd => by
    let hd := bs.take 8
    let tl := bs.drop 8
    have hhdLen : hd.length = 8 := by simp [hd, hlen]; omega
    have htlLen : tl.length = 8 * n := by simp [tl, hlen]; omega
    have hcat : bs = hd ++ tl := (List.take_append_drop 8 bs).symm
    let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes hd)
    have hhdBytes : Int.toBytes 8 v.toInt = hd := by
      have h1 : Int.toBytes 8 v.toInt = Int.toBytes 8 (Int.ofBytes hd) := by
        rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := Int.ofBytes hd)]
        congr 1
        simp only [Int.take, v, BitVec.toInt_ofInt]
        have hpow : (2 ^ (8 * 8) : Int) = 2 ^ 64 := rfl
        rw [hpow]
        exact Int.bmod_emod
      rw [h1, Int.toBytes_ofBytes _ _ (by omega)]
      simpa [hhdLen] using List.take_length (l := hd)
    obtain ⟨ws, hwsLen, hwsEq⟩ := bytes_to_array64_aux (a + 8#64) n tl htlLen (by omega)
    refine ⟨v :: ws, by simp [hwsLen], ?_⟩
    rw [hcat, Mem.At_append_sep hd tl a (by rw [hhdLen, htlLen]; omega),
      hhdLen, hwsEq, array64_cons, ← hhdBytes]
    rfl

theorem region_48_to_array64 (a : BitVec 64) {m : Mem 64} (h : region a 48 m) :
    ∃ ws : List (BitVec 64), ws.length = 6 ∧ array64 a ws m := by
  rcases h with ⟨bs, hlen, rfl⟩
  obtain ⟨ws, hwsLen, hEq⟩ := bytes_to_array64_aux a 6 bs hlen (by decide)
  exact ⟨ws, hwsLen, hEq ▸ rfl⟩

private theorem array64_to_bytes_aux (a : BitVec 64) :
    ∀ (ws : List (BitVec 64)), 8 * ws.length ≤ 2 ^ 64 →
      ∃ bs : List UInt8, bs.length = 8 * ws.length ∧ array64 a ws = Eq (bs.At a)
  | [], _ =>
    ⟨[], rfl, (replicate_zero_eq_array64 a 0 (by decide)).symm⟩
  | v :: rest, hbd => by
    simp only [List.length_cons] at hbd ⊢
    obtain ⟨bs, hbsLen, hbsEq⟩ := array64_to_bytes_aux (a + 8) rest (by omega)
    refine ⟨Int.toBytes 8 v.toInt ++ bs,
      by rw [List.length_append, Int.toBytes_length, hbsLen]; omega, ?_⟩
    rw [array64_cons, hbsEq, Mem.At_append_sep _ bs a
      (by rw [Int.toBytes_length, hbsLen]; omega), Int.toBytes_length]
    rfl

theorem array64_to_region (a : BitVec 64) (ws : List (BitVec 64))
    (hlen : 8 * ws.length ≤ 2 ^ 64) {m : Mem 64} (h : array64 a ws m) :
    region a (8 * ws.length) m := by
  obtain ⟨bs, hbsLen, hEq⟩ := array64_to_bytes_aux a ws hlen
  rw [hEq] at h
  exact ⟨bs, hbsLen, h.symm⟩

/-! ## 3. `memToBytes` Linear Arena Load / Store / Init / Output Bridges -/

theorem memToBytes_length (mem : List Nat) : (memToBytes mem).length = mem.length :=
  List.length_map _

theorem mem_loadInt_bytes_slice {bs : List UInt8} {a : BitVec 64} {addr w : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hsz : bs.length ≤ 2 ^ 64) (hbd : addr + w ≤ bs.length)
    (h : (Eq (bs.At a) ⋆ R) m) :
    Mem.loadInt m (a + BitVec.ofNat 64 addr) w =
      some (Int.ofBytes ((bs.drop addr).take w)) := by
  let pre := bs.take addr
  let mid := (bs.drop addr).take w
  let suf := bs.drop (addr + w)
  have hpreLen : pre.length = addr := by simp [pre]; omega
  have hmidLen : mid.length = w := by simp [mid]; omega
  have hsufLen : suf.length = bs.length - (addr + w) := by simp [suf]
  have hcat : bs = pre ++ (mid ++ suf) := by
    have h1 : bs.drop addr = mid ++ suf := by
      dsimp only [mid, suf]
      rw [← List.drop_drop]
      exact (List.take_append_drop w (bs.drop addr)).symm
    rw [← h1]
    exact (List.take_append_drop addr bs).symm
  have hsep1 := Mem.At_append_sep pre (mid ++ suf) a
    (by rw [List.length_append, hpreLen, hmidLen, hsufLen]; omega)
  have hsep2 := Mem.At_append_sep mid suf (a + BitVec.ofNat 64 addr)
    (by rw [hmidLen, hsufLen]; omega)
  rw [hcat, hsep1, hpreLen, hsep2] at h
  have hmidFirst :
      (Eq (mid.At (a + BitVec.ofNat 64 addr)) ⋆
        (Eq (pre.At a) ⋆ Eq (suf.At (a + BitVec.ofNat 64 addr + BitVec.ofNat 64 mid.length)) ⋆ R))
        m := by
    sep_ac h
  exact Mem.loadInt_sep mid (a + BitVec.ofNat 64 addr) w _ m hmidFirst hmidLen (by omega)

theorem mem_storeInt_bytes_slice {bs : List UInt8} {a : BitVec 64} {addr w : Nat} (v : Int)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hsz : bs.length ≤ 2 ^ 64) (hbd : addr + w ≤ bs.length)
    (h : (Eq (bs.At a) ⋆ R) m) :
    Mem.loadInt m (a + BitVec.ofNat 64 addr) w =
      some (Int.ofBytes ((bs.drop addr).take w)) ∧
    (Eq ((bs.take addr ++ Int.toBytes w v ++ bs.drop (addr + w)).At a) ⋆ R)
      (Mem.storeInt m (a + BitVec.ofNat 64 addr) w v) := by
  let pre := bs.take addr
  let mid := (bs.drop addr).take w
  let suf := bs.drop (addr + w)
  have hpreLen : pre.length = addr := by simp [pre]; omega
  have hmidLen : mid.length = w := by simp [mid]; omega
  have hsufLen : suf.length = bs.length - (addr + w) := by simp [suf]
  have hcat : bs = pre ++ (mid ++ suf) := by
    have h1 : bs.drop addr = mid ++ suf := by
      dsimp only [mid, suf]
      rw [← List.drop_drop]
      exact (List.take_append_drop w (bs.drop addr)).symm
    rw [← h1]
    exact (List.take_append_drop addr bs).symm
  have hsep1 := Mem.At_append_sep pre (mid ++ suf) a
    (by rw [List.length_append, hpreLen, hmidLen, hsufLen]; omega)
  have hsep2 := Mem.At_append_sep mid suf (a + BitVec.ofNat 64 addr)
    (by rw [hmidLen, hsufLen]; omega)
  have hload := mem_loadInt_bytes_slice hsz hbd h
  rw [hcat, hsep1, hpreLen, hsep2] at h
  have hmidFirst :
      (Eq (mid.At (a + BitVec.ofNat 64 addr)) ⋆
        (Eq (pre.At a) ⋆ Eq (suf.At (a + BitVec.ofNat 64 addr + BitVec.ofNat 64 w)) ⋆ R)) m := by
    rw [hmidLen] at h
    sep_ac h
  have hst := Mem.storeInt_sep (a + BitVec.ofNat 64 addr) w mid _ m ⟨hmidFirst, hmidLen⟩ v
  have hnewBytes : pre ++ Int.toBytes w v ++ suf = pre ++ (Int.toBytes w v ++ suf) :=
    List.append_assoc _ _ _
  have hsep1' := Mem.At_append_sep pre (Int.toBytes w v ++ suf) a
    (by rw [List.length_append, Int.toBytes_length, hpreLen, hsufLen]; omega)
  have hsep2' := Mem.At_append_sep (Int.toBytes w v) suf (a + BitVec.ofNat 64 addr)
    (by rw [Int.toBytes_length, hsufLen]; omega)
  refine ⟨hload, ?_⟩
  rw [hnewBytes, hsep1', hpreLen, hsep2', Int.toBytes_length]
  sep_ac hst

private theorem ofBytes_eq_littleEndianNat (bs : List UInt8) :
    Int.ofBytes bs = (littleEndianNat (bs.map UInt8.toNat) : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [Int.ofBytes_cons, List.map_cons, littleEndianNat, ih]
    have hb : b.toNat % 256 = b.toNat := Nat.mod_eq_of_lt b.toFin.isLt
    rw [hb, Int.natCast_add, Int.natCast_mul]
    omega

private theorem nthNat_eq_getElem {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    nthNat xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem loadLE_eq_littleEndianNat :
    ∀ (w : Nat) (mem : List Nat) (addr : Nat),
      addr + w ≤ mem.length →
      loadLE mem addr w = littleEndianNat ((((memToBytes mem).drop addr).take w).map UInt8.toNat)
  | 0, _, _, _ => rfl
  | k + 1, mem, addr, hbd => by
    have hlt : addr < (memToBytes mem).length := by rw [memToBytes_length]; omega
    have hdrop : (memToBytes mem).drop addr =
        (memToBytes mem)[addr] :: (memToBytes mem).drop (addr + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop, List.take_succ_cons, List.map_cons, littleEndianNat, loadLE]
    have hb : ((memToBytes mem)[addr]).toNat = nthNat mem addr % 256 := by
      simp only [memToBytes, List.getElem_map, UInt8.toNat_ofNat', Nat.mod_mod,
        nthNat_eq_getElem (by omega : addr < mem.length)]
    rw [hb, Nat.mod_mod, loadLE_eq_littleEndianNat k mem (addr + 1) (by omega)]

private theorem loadLE_lt_pow (w : Nat) (mem : List Nat) (addr : Nat) :
    loadLE mem addr w < 2 ^ (8 * w) := by
  induction w generalizing addr with
  | zero => simp [loadLE]
  | succ k ih =>
    simp only [loadLE]
    have h1 : nthNat mem addr % 256 < 256 := Nat.mod_lt _ (by decide)
    have h2 := ih (addr + 1)
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
    have h256 : 2 ^ 8 = 256 := rfl
    rw [h256]
    have : 256 * (loadLE mem (addr + 1) k + 1) ≤ 256 * 2 ^ (8 * k) :=
      Nat.mul_le_mul_left 256 (by omega)
    omega

theorem bv_ofBytes_memToBytes_eq_loadLE {mem : List Nat} {addr w : Nat}
    (hw : w ≤ 8) (hbd : addr + w ≤ mem.length) :
    (BitVec.ofInt (8 * w) (Int.ofBytes (((memToBytes mem).drop addr).take w))).zeroExtend 64 =
      BitVec.ofNat 64 (loadLE mem addr w) := by
  rw [ofBytes_eq_littleEndianNat, ← loadLE_eq_littleEndianNat w mem addr hbd, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat (8 * w) (loadLE mem addr w)).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt := loadLE_lt_pow w mem addr
  have hpow : 2 ^ (8 * w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

private theorem setNat_eq_set {xs : List Nat} {i v : Nat} (hi : i < xs.length) :
    setNat xs i v = xs.set i v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => simp only [setNat, List.set_cons_succ, ih (Nat.lt_of_succ_lt_succ hi)]

private theorem memToBytes_setNat {mem : List Nat} {addr v : Nat} (hi : addr < mem.length) :
    memToBytes (setNat mem addr v) =
      (memToBytes mem).take addr ++ [UInt8.ofNat (v % 256)] ++
        (memToBytes mem).drop (addr + 1) := by
  rw [setNat_eq_set hi]
  unfold memToBytes
  rw [List.map_set]
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.le_of_lt hi)]; omega
  · intro i hi1 hi2
    have hlen : (mem.map (fun x => UInt8.ofNat (x % 256))).length = mem.length := List.length_map _
    have htakeLen : ((mem.map (fun x => UInt8.ofNat (x % 256))).take addr).length = addr := by
      simp [hlen]; omega
    rw [List.getElem_set]
    by_cases hlt : i < addr
    · rw [List.getElem_append_left (by simp [htakeLen]; omega),
        List.getElem_append_left (by rw [htakeLen]; exact hlt), List.getElem_take]
      simp [show addr ≠ i by omega]
    · by_cases heq : i = addr
      · subst heq
        rw [List.getElem_append_left (by simp [htakeLen]),
          List.getElem_append_right (by rw [htakeLen]; exact Nat.le_refl _)]
        simp [htakeLen]
      · rw [List.getElem_append_right (by simp [htakeLen]; omega), List.getElem_drop]
        simp [htakeLen, show addr ≠ i by omega, show addr + 1 + (i - (addr + 1)) = i by omega]

theorem memToBytes_storeLE_eq :
    ∀ (w : Nat) (mem : List Nat) (addr val : Nat),
      addr + w ≤ mem.length →
      memToBytes (storeLE mem addr val w) =
        (memToBytes mem).take addr ++ Int.toBytes w (val : Int) ++
          (memToBytes mem).drop (addr + w)
  | 0, mem, addr, _, hbd => by
    simp only [storeLE, Int.toBytes, List.append_nil, Nat.add_zero, List.take_append_drop]
  | k + 1, mem, addr, val, hbd => by
    have hlen1 : (setNat mem addr (val % 256)).length = mem.length := by
      rw [setNat_eq_set (by omega), List.length_set]
    simp only [storeLE]
    rw [memToBytes_storeLE_eq k (setNat mem addr (val % 256)) (addr + 1) (val / 256) (by omega)]
    rw [memToBytes_setNat (by omega : addr < mem.length)]
    have htakeLen : ((memToBytes mem).take addr).length = addr := by
      simp [memToBytes_length]; omega
    have hpre :
        (((memToBytes mem).take addr ++ [UInt8.ofNat (val % 256 % 256)] ++
          (memToBytes mem).drop (addr + 1)).take (addr + 1)) =
        (memToBytes mem).take addr ++ [UInt8.ofNat (val % 256)] := by
      rw [List.take_append_of_le_length (by simp [htakeLen]),
        List.take_of_length_le (by simp [htakeLen]), Nat.mod_mod]
    have hsuf :
        (((memToBytes mem).take addr ++ [UInt8.ofNat (val % 256 % 256)] ++
          (memToBytes mem).drop (addr + 1)).drop (addr + 1 + k)) =
        (memToBytes mem).drop (addr + (k + 1)) := by
      rw [List.drop_append]
      simp only [List.length_append, htakeLen, List.length_singleton]
      rw [List.drop_eq_nil_of_le (by simp [htakeLen]), List.nil_append, List.drop_drop]
      congr 1; omega
    rw [hpre, hsuf, toBytes_succ_nat]
    simp [List.append_assoc]

theorem toBytes_bv_eq_nat {w : Nat} (v : BitVec (8 * w)) :
    Int.toBytes w v.toInt = Int.toBytes w (v.toNat : Int) := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (v.toNat : Int))]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · have hp : ((2 ^ (8 * w) : Nat) : Int) = (2 : Int) ^ (8 * w) := by
      simp [Int.natCast_pow]
    rw [hp, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]

theorem memToBytes_init {inBs : List UInt8} {k : Nat} (hlen : inBs.length < 2 ^ 28) :
    memToBytes (decodeBytesNatAux (encodeBytesU8 inBs) inBs.length ++ List.replicate k 0) =
      inBs ++ List.replicate k 0 := by
  have hbytes : ∀ x ∈ inBs.map UInt8.toNat, x < 256 := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact b.toFin.isLt
  have hdec : decodeBytesNat? (encodeBytesU8 inBs) = some (inBs.map UInt8.toNat) :=
    decodeBytesNat?_encodeBytesNat (bs := inBs.map UInt8.toNat) hbytes (by simpa using hlen)
  have hsz : sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length := by
    simpa [encodeBytesU8] using sizedBytesLen?_encodeBytesNat (bs := inBs.map UInt8.toNat)
      (by simpa using hlen)
  have haux : decodeBytesNatAux (encodeBytesU8 inBs) inBs.length = inBs.map UInt8.toNat := by
    unfold decodeBytesNat? at hdec
    rw [hsz] at hdec
    exact Option.some.inj hdec
  rw [haux]
  unfold memToBytes
  rw [List.map_append, List.map_map, List.map_replicate]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, Function.comp_def]
      rw [Nat.mod_eq_of_lt (show (inBs[i]).toNat < 256 from (inBs[i]).toFin.isLt),
        UInt8.ofNat_toNat]

theorem encodeBytesU8_memToBytes_slice (mem : List Nat) (inLen outLen : Nat) :
    encodeBytesU8 (((memToBytes mem).drop inLen).take outLen) =
      encodeBytesNat ((mem.drop inLen).take outLen) := by
  unfold encodeBytesU8 memToBytes
  rw [← List.map_drop, ← List.map_take, List.map_map]
  unfold encodeBytesNat
  congr 1
  · induction ((mem.drop inLen).take outLen) with
    | nil => rfl
    | cons x rest ih =>
      rw [List.map_cons, littleEndianNat, littleEndianNat, ih]
      simp [UInt8.toNat_ofNat']
  · simp

theorem memToBytes_set_u8 (bs : List UInt8) (i : Nat) (b : UInt8) (hi : i < bs.length) :
    bs.take i ++ Int.toBytes 1 (b.toBitVec).toInt ++ bs.drop (i + 1) = bs.set i b := by
  have h1 : Int.toBytes 1 b.toBitVec.toInt = [b] := by
    rw [toBytes_bv_eq_nat (w := 1) b.toBitVec, toBytes_succ_nat]
    simp only [Int.toBytes, List.cons.injEq, and_true]
    have hbv : b.toBitVec.toNat = b.toNat := rfl
    rw [hbv, Nat.mod_eq_of_lt (show b.toNat < 256 from b.toFin.isLt), UInt8.ofNat_toNat]
  rw [h1]
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.le_of_lt hi)]; omega
  · intro j hj1 hj2
    have htake : (bs.take i).length = i := by simp; omega
    rw [List.getElem_set]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp [htake]; omega),
        List.getElem_append_left (by rw [htake]; exact hlt), List.getElem_take]
      simp [show i ≠ j by omega]
    · by_cases heq : j = i
      · subst heq
        rw [List.getElem_append_left (by simp [htake]),
          List.getElem_append_right (by rw [htake]; exact Nat.le_refl _)]
        simp [htake]
      · rw [List.getElem_append_right (by simp [htake]; omega), List.getElem_drop]
        simp [htake, show i ≠ j by omega, show i + 1 + (j - (i + 1)) = j by omega]

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
