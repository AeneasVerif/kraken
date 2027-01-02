/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.MemLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Logic.MemLemmas

/-!
# x86-64 BitVec, `StatusFlags`, & Shared `JitCommon` Memory Bridges (`JitX64.ProofsMem`)

Re-exports all arch-free `BitVec 64`, `array64`, `region`, and `memToBytes` lemmas from
`JitCommon.MemLemmas`, plus x86-64-specific `constLo`/`constHi`, `div`/`mod` nonzero helpers,
`x64SubFlags`, and `setcc`/`cmp` comparison lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open Kraken.X64

public section

export LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
  (bv64_add_eq bv64_sub_eq bv64_mul_eq bv64_udiv_eq bv64_umod_eq bv64_land_eq bv64_lor_eq
   bv64_xor_eq bv64_shl_eq bv64_lshr_eq bv64_ashr_eq xor_signBit_eq inBounds_wEff_iff
   mem_loadInt_array64 mem_storeInt_array64 mem_loadInt_cell64 mem_loadBytes_array64_head
   decodeU64LE_toBytes8 replicate_zero_eq_array64 array64_to_region cell64_to_region
   region_split_add region_join_add region_8_store64 region_48_to_array64
   memToBytes_length mem_loadInt_bytes_slice mem_storeInt_bytes_slice
   bv_ofBytes_memToBytes_eq_loadLE memToBytes_storeLE_eq toBytes_bv_eq_nat memToBytes_init
   encodeBytesU8_memToBytes_slice memToBytes_set_u8 memToBytes_zero_tail)

/-! ## 1. x86-64 `constLo`/`constHi`, Shift Mask, & `StatusFlags` Lemmas -/

/-- Exact x86-64 `StatusFlags` produced by `cmp a, b` or `sub a, b` on 64-bit operands. -/
@[expose] def x64SubFlags (a b : BitVec 64) : StatusFlags :=
  StatusFlags.from_result (a - b) {
    cf := (a - b).unsigned != a.unsigned - b.unsigned
    af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
    of := (a - b).signed != a.signed - b.signed }

theorem bv64_constLo_eq (imm : Nat) :
    ((Int64.ofNat (imm % u32Mod)).toBitVec.truncate 32).zeroExtend 64 =
      BitVec.ofNat 64 (imm % u32Mod) := by
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofNat']
  change (((BitVec.ofNat 64 (imm % u32Mod)).setWidth 32).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt : imm % u32Mod < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : imm % u32Mod < 2 ^ 64),
    Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : imm % u32Mod < 2 ^ 64)]

theorem bv64_constHi_eq (oldVal : BitVec 64) (imm : Nat) :
    (oldVal.take 32).zeroExtend 64 ||| (BitVec.ofNat 64 (imm % u32Mod) <<< 32) =
      BitVec.ofNat 64 (oldVal.toNat % u32Mod + (imm % u32Mod) * u32Mod) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have htake : (oldVal.take 32).zeroExtend 64 = BitVec.ofNat 64 (oldVal.toNat % u32Mod) := by
    apply BitVec.eq_of_toNat_eq
    change ((oldVal.take 32).setWidth 64).toNat = (oldVal.toNat % u32Mod) % 2 ^ 64
    simp only [BitVec.toNat_setWidth, BitVec.take, BitVec.extractLsb', Nat.shiftRight_zero,
      BitVec.toNat_ofNat]
  have htakeBit : ((oldVal.take 32).setWidth 64).getLsbD i =
      (oldVal.toNat % u32Mod).testBit i := by
    change ((oldVal.take 32).zeroExtend 64).getLsbD i = _
    rw [htake, BitVec.getLsbD_ofNat]
    simp [hi]
  have htakeBit' : (oldVal.take 32).getLsbD i = (oldVal.toNat % u32Mod).testBit i := by
    have h1 := htakeBit
    rw [BitVec.getLsbD_setWidth] at h1
    simpa [hi] using h1
  rw [htakeBit']
  have hrhs : (oldVal.toNat % u32Mod + (imm % u32Mod) * u32Mod).testBit i =
      if i < 32 then (oldVal.toNat % u32Mod).testBit i else (imm % u32Mod).testBit (i - 32) := by
    have hu32 : u32Mod = 2 ^ 32 := rfl
    rw [hu32, Nat.add_comm, Nat.mul_comm (imm % 2 ^ 32),
      Nat.testBit_two_pow_mul_add (a := imm % 2 ^ 32) (b := oldVal.toNat % 2 ^ 32)
        (Nat.mod_lt _ (by decide))]
  rw [hrhs]
  by_cases h32 : i < 32
  · simp [h32]
  · have hlo0 : (oldVal.toNat % u32Mod).testBit i = false := Nat.testBit_lt_two_pow (by
      have h1 : oldVal.toNat % u32Mod < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    simp [h32, hlo0, show i - 32 < 64 by omega]

theorem bv64_udiv_nonzero_eq (a b : Nat) (hb : b % u64Mod ≠ 0) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 a).toNat / (BitVec.ofNat 64 b).toNat) =
      BitVec.ofNat 64 (if Nat.beq (b % u64Mod) 0 then 0 else (a % u64Mod) / (b % u64Mod)) := by
  have hnb : Nat.beq (b % u64Mod) 0 = false := by
    cases h : Nat.beq (b % u64Mod) 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) hb
  rw [hnb]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, u64Mod]

theorem bv64_umod_nonzero_eq (a b : Nat) (hb : b % u64Mod ≠ 0) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 a).toNat % (BitVec.ofNat 64 b).toNat) =
      BitVec.ofNat 64
        (if Nat.beq (b % u64Mod) 0 then a % u64Mod else (a % u64Mod) % (b % u64Mod)) := by
  have hnb : Nat.beq (b % u64Mod) 0 = false := by
    cases h : Nat.beq (b % u64Mod) 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) hb
  rw [hnb]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, u64Mod]

theorem bv64_shiftMask_eq (v : BitVec 64) :
    (v.take 8).toNat &&& 0x3f = v.toNat % 64 := by
  have h1 : (v.take 8).toNat = v.toNat % 2 ^ 8 := by
    simp [BitVec.take, BitVec.extractLsb']
  rw [h1]
  have h63 : (0x3f : Nat) = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem bv64_replaceLow_take8 (old : BitVec 64) (b : BitVec 8) :
    (old.replaceLow b).take 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.take, BitVec.extractLsb', Nat.shiftRight_zero,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have h1 : (((old.drop 8).append b).setWidth 64).toNat.testBit i =
      (((old.drop 8).append b).setWidth 64).getLsbD i := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
  rw [h1, BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and]
  change (old.drop 8 ++ b).getLsbD i = b.getLsbD i
  rw [BitVec.getLsbD_append]
  simp [hi]

theorem x64SubFlags_cf_iff (va vb : BitVec 64) :
    (x64SubFlags va vb).cf = decide (va.toNat < vb.toNat) := by
  simp only [x64SubFlags, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_sub]
  have ha := va.isLt; have hb := vb.isLt
  by_cases hlt : va.toNat < vb.toNat
  · have hmod : (2 ^ 64 - vb.toNat + va.toNat) % 2 ^ 64 = 2 ^ 64 + va.toNat - vb.toNat := by omega
    rw [hmod]
    simp only [hlt, decide_true]
    exact bne_iff_ne.mpr (by omega)
  · have hmod : (2 ^ 64 - vb.toNat + va.toNat) % 2 ^ 64 = va.toNat - vb.toNat := by omega
    rw [hmod]
    simp only [hlt, decide_false]
    exact bne_eq_false_iff_eq.mpr (by omega)

theorem x64SubFlags_zf_iff (va vb : BitVec 64) :
    (x64SubFlags va vb).zf = decide (va = vb) := by
  simp only [x64SubFlags, StatusFlags.from_result]
  by_cases heq : va = vb
  · subst heq
    have h0 : va - va = BitVec.zero 64 := by rw [BitVec.sub_self]; rfl
    rw [h0]; simp
  · have hne : va - vb ≠ BitVec.zero 64 := by
      intro h
      change va - vb = 0#64 at h
      have h1 := congrArg (· + vb) h
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact heq h1
    rw [beq_false_of_ne hne, decide_eq_false heq]

theorem x64SubFlags_l_iff (va vb : BitVec 64) :
    CondCode.l.interp (x64SubFlags va vb) = decide (va.toInt < vb.toInt) := by
  simp only [CondCode.interp, x64SubFlags, StatusFlags.from_result, BitVec.signed]
  have ha := va.toInt_lt; have ha2 := va.le_toInt
  have hb := vb.toInt_lt; have hb2 := vb.le_toInt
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
      by_cases hlt : va.toInt < vb.toInt <;>
        simp [hlt, show (va.toInt - vb.toInt < 0) ↔ (va.toInt < vb.toInt) by omega]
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
      have hlt : decide (va.toInt < vb.toInt) = false := decide_eq_false (by omega)
      rw [hneg, hv, hlt]; rfl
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
    have hlt : decide (va.toInt < vb.toInt) = true := decide_eq_true (by omega)
    rw [hnn, hv, hlt]; rfl

theorem bv64_cmp_ceq_eq (a b : Nat) :
    (BitVec.ofNat 8 (CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))).toNat
      ).zeroExtend 64 =
      BitVec.ofNat 64 (if Nat.beq (a % u64Mod) (b % u64Mod) then 1 else 0) := by
  simp only [CondCode.interp, x64SubFlags_zf_iff]
  by_cases heq : a % u64Mod = b % u64Mod
  · have hbv : BitVec.ofNat 64 a = BitVec.ofNat 64 b :=
      BitVec.eq_of_toNat_eq (by simpa [u64Mod] using heq)
    have hbeq : Nat.beq (a % u64Mod) (b % u64Mod) = true := Nat.beq_eq.mpr heq
    rw [hbv, hbeq]; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
      exact heq this
    have hbeq : Nat.beq (a % u64Mod) (b % u64Mod) = false := by
      cases h : Nat.beq (a % u64Mod) (b % u64Mod)
      · rfl
      · exact absurd (Nat.beq_eq.mp h) heq
    simp [hne, hbeq]

theorem bv64_cmp_cult_eq (a b : Nat) :
    (BitVec.ofNat 8 (CondCode.c.interp (x64SubFlags (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))).toNat
      ).zeroExtend 64 =
      BitVec.ofNat 64 (if Nat.ble (a % u64Mod + 1) (b % u64Mod) then 1 else 0) := by
  simp only [CondCode.interp, x64SubFlags_cf_iff, BitVec.toNat_ofNat]
  by_cases hlt : a % u64Mod < b % u64Mod
  · have h1 : decide (a % 2 ^ 64 < b % 2 ^ 64) = true := decide_eq_true hlt
    have h2 : Nat.ble (a % u64Mod + 1) (b % u64Mod) = true := Nat.ble_eq.mpr (by omega)
    rw [h1, h2]; rfl
  · have h1 : decide (a % 2 ^ 64 < b % 2 ^ 64) = false := decide_eq_false hlt
    have h2 : Nat.ble (a % u64Mod + 1) (b % u64Mod) = false := by
      cases h : Nat.ble (a % u64Mod + 1) (b % u64Mod)
      · rfl
      · have := Nat.ble_eq.mp h; omega
    rw [h1, h2]; rfl

theorem bv64_cmp_cslt_eq (a b : Nat) :
    (BitVec.ofNat 8 (CondCode.l.interp (x64SubFlags (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))).toNat
      ).zeroExtend 64 =
      BitVec.ofNat 64 (cslt64 (a % u64Mod) (b % u64Mod)) := by
  rw [x64SubFlags_l_iff]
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
  · have h1 : decide ((BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt) = true :=
      decide_eq_true hlt
    have h2 : Nat.ble (Nat.xor (a % u64Mod) u64SignBit + 1)
        (Nat.xor (b % u64Mod) u64SignBit) = true := Nat.ble_eq.mpr (by omega)
    dsimp only; rw [h1, h2]; rfl
  · have h1 : decide ((BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt) = false :=
      decide_eq_false hlt
    have h2 : Nat.ble (Nat.xor (a % u64Mod) u64SignBit + 1)
        (Nat.xor (b % u64Mod) u64SignBit) = false := by
      cases h : Nat.ble (Nat.xor (a % u64Mod) u64SignBit + 1) (Nat.xor (b % u64Mod) u64SignBit)
      · rfl
      · have := Nat.ble_eq.mp h; omega
    dsimp only; rw [h1, h2]; rfl

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64
