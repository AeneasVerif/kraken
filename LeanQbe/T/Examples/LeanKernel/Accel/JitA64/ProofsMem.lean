/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.MemLemmas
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
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open Kraken.AArch64

public section

export LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
  (bv64_add_eq bv64_sub_eq bv64_mul_eq bv64_udiv_eq bv64_umod_eq bv64_land_eq bv64_lor_eq
   bv64_xor_eq bv64_shl_eq bv64_lshr_eq bv64_ashr_eq xor_signBit_eq inBounds_wEff_iff
   mem_loadInt_array64 mem_storeInt_array64 mem_loadBytes_array64_head decodeU64LE_toBytes8
   replicate_zero_eq_array64 array64_to_region region_48_to_array64 region_64_to_array64
   memToBytes_length mem_loadInt_bytes_slice mem_storeInt_bytes_slice
   bv_ofBytes_memToBytes_eq_loadLE memToBytes_storeLE_eq toBytes_bv_eq_nat memToBytes_init
   encodeBytesU8_memToBytes_slice memToBytes_set_u8 memToBytes_zero_tail)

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

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
