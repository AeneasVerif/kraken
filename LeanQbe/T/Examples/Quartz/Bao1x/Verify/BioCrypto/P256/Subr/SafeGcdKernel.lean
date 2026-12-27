/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MontKernels
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath

/-!
# Shared Relocatable NIST P-256 SafeGCD Kernels (`P256.Subr.SafeGcdKernel`)

Verifies the shared, relocatable pure-RV32IMC + `{x26, x27}` P-256 constant-time Bernstein-Yang
SafeGCD subroutines ONCE over `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) +
`Kraken.SeparationMem` + `SwarDivstepMath` + `P256SafeGcdMath` (`<= std3`, zero `sorry`, zero
`simp` bombs), with 1-line `by decide` `SubImageAt` certificates into `ImageDataP256`:

1. **`init_p_9` (32 B, `4core_c3` & `3core_c1`):** writes 9-limb two's-complement `p256`.
2. **`sg_limb0` (56 B, `4core_c3` & `3core_c1`):** 0-stack fast limb-0 predictor
   `((u*f + v*g) >> 30) mod 2^32` connecting directly to `P256SafeGcdMath.sgLimb0_mod_pow32`.
3. **`DS_SWAR_STEP` (56 B, 5 binaries!) & `divsteps_n` 2×2 matrix multiply (48 B, 7 binaries!):**
   relocatable SWAR divstep2 primitive and matrix composition shared across `4core_c1`,
   `4core_c3`, `3core_c2`, `1core_xyzz_kg`, `1core_xyzz_ecdsa`, and `ecdh_*`.
4. **Full `divsteps_swar_15` + `divsteps_n` (`3core_c2` 1x, `4core_c1`/`c3` 2x, `xyzz_kg` half):**
   complete 15-step SWAR loops & 30-step `15+15` composition matching
   `SwarDivstepMath.divstepsSwarHalf_15_sound` and `divsteps_30_s32_exact`.
5. **`sg_update_fg` (148 B, `4core_c3` & `3core_c1`):** shrinking `(n+1)`-limb signed
   two's-complement update `out = (u*f + v*g) >> 30` via `Kraken.tailrec_loop`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

local macro "ralu_norm" : tactic =>
  `(tactic| (try dsimp only; dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set,
    blockByteSize, aluBlockLeak]; try dsimp only))

private theorem bv64_split_toInt (p : BitVec 64) :
    p.toInt = ((p.extractLsb' 0 32).toNat : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt := by
  have hlo : (p.extractLsb' 0 32).toNat = p.toNat % 2 ^ 32 := by
    simp [BitVec.extractLsb']
  have hhi : (p.extractLsb' 32 32).toNat = p.toNat / 2 ^ 32 := by
    have := p.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hp := p.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hlo, hhi]
  split <;> split <;> omega

private theorem bv32_signExtend64_mod32 (x : BitVec 32) :
    (x.signExtend 64).toNat % 2 ^ 32 = x.toNat := by
  have := x.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  cases x.msb <;> simp <;> omega

private theorem bv32_mulhsu_exact (a b : BitVec 32) :
    a.toInt * (b.toNat : Int) = ((a * b).toNat : Int) + 2 ^ 32 * (rvMulhsu a b).toInt := by
  let p : BitVec 64 := a.signExtend 64 * b.zeroExtend 64
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.setWidth 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hb : (b.setWidth 64).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))
    rw [h64, Nat.mod_mul_right_mod, Nat.mul_mod, bv32_signExtend64_mod32, hb,
      Nat.mod_eq_of_lt b.isLt]
  have hpInt : p.toInt = a.toInt * (b.toNat : Int) := by
    have ha : -2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]; have := a.isLt; split <;> omega
    have hb : 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 2 ^ 32 :=
      ⟨Int.natCast_nonneg _, by have := b.isLt; omega⟩
    have hloB : -2 ^ 63 ≤ a.toInt * (b.toNat : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right ha.1 hb.1
      omega
    have hhiB : a.toInt * (b.toNat : Int) < 2 ^ 33 * 2 ^ 30 := by
      have h1 := Int.mul_le_mul_of_nonneg_right (show a.toInt ≤ 2 ^ 31 - 1 by omega) hb.1
      omega
    have hse : (a.signExtend 64).toInt = a.toInt := by
      rw [BitVec.toInt_signExtend]; simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    have hze : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
      change (b.setWidth 64).toInt = (b.toNat : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
      have := b.isLt; omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.zeroExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hse, hze, Int.bmod_def]
    omega
  have hs := bv64_split_toInt p
  rw [hpInt, hlo] at hs
  exact hs

private theorem bv32_mulh_exact (a b : BitVec 32)
    (hno : a.toInt * b.toInt < 2 ^ 63) :
    a.toInt * b.toInt = ((a * b).toNat : Int) + 2 ^ 32 * (rvMulh a b).toInt := by
  let p : BitVec 64 := a.signExtend 64 * b.signExtend 64
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.signExtend 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mod_mul_right_mod, Nat.mul_mod, bv32_signExtend64_mod32, bv32_signExtend64_mod32]
  have hpInt : p.toInt = a.toInt * b.toInt := by
    have ha : -2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]; have := a.isLt; split <;> omega
    have hb : -2 ^ 31 ≤ b.toInt ∧ b.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]; have := b.isLt; split <;> omega
    have hloB : -2 ^ 63 ≤ a.toInt * b.toInt := by
      by_cases hb0 : 0 ≤ b.toInt
      · have h1 := Int.mul_le_mul_of_nonneg_right ha.1 hb0; omega
      · have h1 := Int.mul_le_mul_of_nonpos_right (show a.toInt ≤ 2 ^ 31 - 1 by omega)
          (show b.toInt ≤ 0 by omega)
        have h2 : (-2 ^ 31 : Int) * (2 ^ 31 - 1) ≤ b.toInt * (2 ^ 31 - 1) :=
          Int.mul_le_mul_of_nonneg_right hb.1 (by decide)
        rw [Int.mul_comm] at h2; omega
    have hseA : (a.signExtend 64).toInt = a.toInt := by
      rw [BitVec.toInt_signExtend]; simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    have hseB : (b.signExtend 64).toInt = b.toInt := by
      rw [BitVec.toInt_signExtend]; simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.signExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hseA, hseB, Int.bmod_def]
    omega
  have hs := bv64_split_toInt p
  rw [hpInt, hlo] at hs
  exact hs

private theorem bv32_shift30_join (lo hi : BitVec 32) :
    ((hi <<< 2) ||| ((lo.ushiftRight 16).ushiftRight 14)).toNat =
      ((lo.toNat + 2 ^ 32 * hi.toNat) / 2 ^ 30) % 2 ^ 32 := by
  have h16 : ((lo.ushiftRight 16).ushiftRight 14).toNat = lo.toNat / 2 ^ 30 := by
    change ((lo >>> 16) >>> 14).toNat = lo.toNat / 2 ^ 30
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have := lo.isLt; omega
  have h2 : (hi <<< 2).toNat = (hi.toNat % 2 ^ 30) * 4 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := hi.isLt; omega
  have hadd : (hi <<< 2) ||| ((lo.ushiftRight 16).ushiftRight 14) =
      (hi <<< 2) + ((lo.ushiftRight 16).ushiftRight 14) := by
    have hz : (hi <<< 2) &&& ((lo.ushiftRight 16).ushiftRight 14) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases h2k : k < 2
      · simp [h2k]
      · simp only [h2k, decide_false, Bool.not_false, Bool.and_eq_false_iff]
        right
        change ((lo >>> 16) >>> 14).getLsbD k = false
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
        exact BitVec.getLsbD_of_ge lo (16 + (14 + k)) (by omega)
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hz).symm
  rw [hadd, BitVec.toNat_add, h2, h16]
  have := lo.isLt; have := hi.isLt
  omega

@[expose] public section

/-! ## 1. Shared 9-Limb Modulus Materializer (`init_p_9`, 32 B, `4core_c3` & `3core_c1`) -/

/-- Exact 32-byte `init_p_9` halfwords shared byte-for-byte in `p256_4core_c3` & `p256_3core_c1`. -/
noncomputable def initP9Hws : List (BitVec 16) :=
  bioSliceHws p256_4core_c3 0x79c 0x7bc

/-- Standalone 32-byte `init_p_9` image. -/
noncomputable def initP9Subr : ByteArray :=
  bioHalfwordsToBytes initP9Hws

/-- Canonical 9-limb little-endian two's-complement word list representing `p256`. -/
def p256Words9 : List (BitVec 32) :=
  [0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0#32, 0#32, 0#32, 1#32, 0xffffffff#32, 0#32]

theorem evalWords32_p256Words9 : evalWords32 p256Words9 = p256 := by decide

/-- Public `CtProfile.bao1x` leakage trace of `init_p_9`. -/
noncomputable def initP9Leak (base dstPtr raVal : BitVec 32) : LeakTrace 32 :=
  [.fetch base 2,
   .fetch (base + 2#32) 2, .store dstPtr .W32,
   .fetch (base + 4#32) 2, .store (dstPtr + 4#32) .W32,
   .fetch (base + 6#32) 2, .store (dstPtr + 8#32) .W32,
   .fetch (base + 8#32) 4, .store (dstPtr + 12#32) .W32,
   .fetch (base + 12#32) 4, .store (dstPtr + 16#32) .W32,
   .fetch (base + 16#32) 4, .store (dstPtr + 20#32) .W32,
   .fetch (base + 20#32) 2,
   .fetch (base + 22#32) 2, .store (dstPtr + 24#32) .W32,
   .fetch (base + 24#32) 2, .store (dstPtr + 28#32) .W32,
   .fetch (base + 26#32) 4, .store (dstPtr + 32#32) .W32,
   .fetch (base + 30#32) 2, .jalr (raVal &&& ~~~1#32)]

/-- **Relocatable CT Correctness of `init_p_9` (`initP9_spec`):**
writes `p256Words9` (`evalWords32 = p256`) to `0..32(a0)` preserving `a0, sp, ra`. -/
theorem initP9_spec {subrBase dstPtr : BitVec 32} {old : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + initP9Subr.size ≤ 2 ^ 32)
    (hdstAl : isAligned .W32 dstPtr = true) (holdLen : old.length = 9)
    (ha0 : d.regs.get .a0 = dstPtr) (hmem : d.dmem =⋆ wordsAt dstPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x initP9Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = dstPtr ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ wordsAt dstPtr p256Words9 ⋆ R) ∧
        st.leak = tr ++ initP9Leak subrBase dstPtr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases old with
    _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ |
      ⟨o5, _ | ⟨o6, _ | ⟨o7, _ | ⟨o8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at holdLen
  rcases d with ⟨rf, dm, csrs⟩; cases rf
  dsimp only [RegFile.get] at ha0; rw [ha0]
  have hsz : initP9Subr.size = 32 := by rw [initP9Subr, size_bioHalfwordsToBytes]; decide
  have hald : ∀ off, off % 4 = 0 → isAligned .W32 (dstPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hdstAl off hoff
  have hadd : ∀ a b : BitVec 32, dstPtr + a + b = dstPtr + (a + b) := fun a b =>
    BitVec.add_assoc ..
  have hc4 : (4#32 : BitVec 32) + 4#32 = 8#32 := rfl
  have hc8 : (8#32 : BitVec 32) + 4#32 = 12#32 := rfl
  have hc12 : (12#32 : BitVec 32) + 4#32 = 16#32 := rfl
  have hc16 : (16#32 : BitVec 32) + 4#32 = 20#32 := rfl
  have hc20 : (20#32 : BitVec 32) + 4#32 = 24#32 := rfl
  have hc24 : (24#32 : BitVec 32) + 4#32 = 28#32 := rfl
  have hc28 : (28#32 : BitVec 32) + 4#32 = 32#32 := rfl
  simp only [wordsAt, hadd, hc4, hc8, hc12, hc16, hc20, hc24, hc28] at hmem
  refine reloc_aluBlock_step [(2, .ADDI .a3 .x0 (.int64 (-1)))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  have hm1 : 0#32 + (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a0) (old := o0)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel) (hald 0 (by decide))
    fun dm0 hdm0 => ?_
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .a3) (rs1 := .a0) (old := o1)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; ecancel) (hald 4 (by decide)) fun dm1 hdm1 => ?_
  refine reloc_sw_off (sz := 2) (off := 8) (rs2 := .a3) (rs1 := .a0) (old := o2)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; ecancel) (hald 8 (by decide)) fun dm2 hdm2 => ?_
  refine reloc_sw_off (sz := 4) (off := 12) (rs2 := .x0) (rs1 := .a0) (old := o3)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; ecancel) (hald 12 (by decide)) fun dm3 hdm3 => ?_
  refine reloc_sw_off (sz := 4) (off := 16) (rs2 := .x0) (rs1 := .a0) (old := o4)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; ecancel) (hald 16 (by decide)) fun dm4 hdm4 => ?_
  refine reloc_sw_off (sz := 4) (off := 20) (rs2 := .x0) (rs1 := .a0) (old := o5)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; ecancel) (hald 20 (by decide)) fun dm5 hdm5 => ?_
  refine reloc_aluBlock_step [(2, .ADDI .a4 .x0 (.int64 1))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  have h1 : 0#32 + (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  rw [h1]
  refine reloc_sw_off (sz := 2) (off := 24) (rs2 := .a4) (rs1 := .a0) (old := o6)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; ecancel) (hald 24 (by decide)) fun dm6 hdm6 => ?_
  refine reloc_sw_off (sz := 2) (off := 28) (rs2 := .a3) (rs1 := .a0) (old := o7)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; ecancel) (hald 28 (by decide)) fun dm7 hdm7 => ?_
  refine reloc_sw_off (sz := 4) (off := 32) (rs2 := .x0) (rs1 := .a0) (old := o8)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; ecancel) (hald 32 (by decide)) fun dm8 hdm8 => ?_
  refine reloc_ret_step (off := 30) (sz := 2) hal hfit (by omega)
    (decodeAt_of_hws (by decide) (by decide)) ?_
  dsimp only [RegFile.get] at hdm0 hdm1 hdm2 hdm3 hdm4 hdm5 hdm6 hdm7 hdm8 ⊢
  refine .done _ ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [p256Words9, wordsAt, hadd, hc4, hc8, hc12, hc16, hc20, hc24, hc28]
    rw [BitVec.add_zero] at hdm8
    ecancel
  · dsimp only [initP9Leak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

theorem initP9_subimage_4core_c3 :
    SubImageAt (bioImageBytes p256_4core_c3) initP9Subr 0#32 0x79c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem initP9_subimage_3core_c1 :
    SubImageAt (bioImageBytes p256_3core_c1) initP9Subr 0#32 0x7b0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 2. Shared Fast Limb-0 Predictor (`sg_limb0`, 56 B, `4core_c3` & `3core_c1`) -/

/-- Exact 56-byte `sg_limb0` halfwords shared byte-for-byte in `p256_4core_c3` & `p256_3core_c1`. -/
noncomputable def sgLimb0Hws : List (BitVec 16) :=
  bioSliceHws p256_4core_c3 0x6d0 0x708

/-- Standalone 56-byte `sg_limb0` image. -/
noncomputable def sgLimb0Subr : ByteArray :=
  bioHalfwordsToBytes sgLimb0Hws

/-- Public `CtProfile.bao1x` leakage trace of `sg_limb0`. -/
noncomputable def sgLimb0Leak (base fPtr gPtr raVal : BitVec 32) : LeakTrace 32 :=
  [.fetch base 2, .load fPtr .W32, .fetch (base + 2#32) 2, .load gPtr .W32,
   .fetch (base + 4#32) 4, .fetch (base + 8#32) 4, .fetch (base + 12#32) 4,
   .fetch (base + 16#32) 4, .fetch (base + 20#32) 2, .fetch (base + 22#32) 2,
   .fetch (base + 24#32) 4, .fetch (base + 28#32) 2, .fetch (base + 30#32) 2,
   .fetch (base + 32#32) 2, .fetch (base + 34#32) 2, .load (fPtr + 4#32) .W32,
   .fetch (base + 36#32) 4, .fetch (base + 40#32) 2, .load (gPtr + 4#32) .W32,
   .fetch (base + 42#32) 2, .fetch (base + 44#32) 4, .fetch (base + 48#32) 2,
   .fetch (base + 50#32) 2, .fetch (base + 52#32) 2,
   .fetch (base + 54#32) 2, .jalr (raVal &&& ~~~1#32)]

private theorem sgLimb0_bv32_arith (u v f0 f1 g0 g1 : BitVec 32) {f g : Int}
    (hf : f % (2 ^ 64 : Int) = (f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int))
    (hg : g % (2 ^ 64 : Int) = (g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int))
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * f + v.toInt * g) :
    let lo0 := u * f0 + v * g0
    let c0 : BitVec 32 := cond (lo0.ult (v * g0)) 1#32 0#32
    let hi0 := rvMulhsu u f0 + rvMulhsu v g0 + c0
    let lo1 := u * f1 + hi0 + v * g1
    ((lo1 <<< 2) ||| ((lo0.ushiftRight 16).ushiftRight 14)) =
      BitVec.ofInt 32 ((u.toInt * f + v.toInt * g) / 2 ^ 30) := by
  dsimp only
  let lo0 := u * f0 + v * g0
  let c0 : BitVec 32 := cond (lo0.ult (v * g0)) 1#32 0#32
  let hi0 := rvMulhsu u f0 + rvMulhsu v g0 + c0
  let lo1 := u * f1 + hi0 + v * g1
  have hjoin := bv32_shift30_join lo0 lo1
  have huf0 := bv32_mulhsu_exact u f0
  have hvg0 := bv32_mulhsu_exact v g0
  have ⟨hadd0, _⟩ := bv32_add_carry_nat (u * f0) (v * g0)
  have huf1 : ((u * f1).toNat : Int) % 2 ^ 32 = (u.toInt * (f1.toNat : Int)) % 2 ^ 32 := by
    have h := bv32_mulhsu_exact u f1
    have h1 := congrArg (· % (2 ^ 32 : Int)) h
    rw [Int.add_mul_emod_self_left] at h1
    exact h1.symm
  have hvg1 : ((v * g1).toNat : Int) % 2 ^ 32 = (v.toInt * (g1.toNat : Int)) % 2 ^ 32 := by
    have h := bv32_mulhsu_exact v g1
    have h1 := congrArg (· % (2 ^ 32 : Int)) h
    rw [Int.add_mul_emod_self_left] at h1
    exact h1.symm
  have hmodAdd : ∀ (m a b c d : Int), a % m = c % m → b % m = d % m →
      (a + b) % m = (c + d) % m := fun m a b c d h1 h2 => by
    rw [Int.add_emod, h1, h2, ← Int.add_emod]
  have haddM : ∀ x y : BitVec 32, ((x + y).toNat : Int) % (2 ^ 32 : Int) =
      ((x.toNat : Int) + (y.toNat : Int)) % (2 ^ 32 : Int) := fun x y => by
    rw [BitVec.toNat_add]; omega
  have htoI : ∀ x : BitVec 32, (x.toNat : Int) % (2 ^ 32 : Int) = x.toInt % (2 ^ 32 : Int) :=
    fun x => by rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> omega
  have hhi0 : (hi0.toNat : Int) % (2 ^ 32 : Int) =
      ((rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int)) % (2 ^ 32 : Int) := by
    dsimp only [hi0]
    rw [haddM]
    exact hmodAdd _ _ _ _ _ ((haddM _ _).trans (hmodAdd _ _ _ _ _ (htoI _) (htoI _))) rfl
  have hlo1 : (lo1.toNat : Int) % (2 ^ 32 : Int) =
      (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int)) % (2 ^ 32 : Int) := by
    dsimp only [lo1]
    rw [haddM]
    refine (hmodAdd _ _ _ _ _ ((haddM _ _).trans (hmodAdd _ _ _ _ _ huf1 hhi0)) hvg1).trans ?_
    congr 1; omega
  have hS64 : (u.toInt * f + v.toInt * g) % (2 ^ 64 : Int) =
      ((lo0.toNat : Int) + 2 ^ 32 * (lo1.toNat : Int)) := by
    have hfg : (u.toInt * f + v.toInt * g) % (2 ^ 64 : Int) =
        (u.toInt * ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) +
         v.toInt * ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int))) % (2 ^ 64 : Int) := by
      refine hmodAdd _ _ _ _ _ ?_ ?_
      · rw [Int.mul_emod, hf]
        conv => rhs; rw [Int.mul_emod]
        rw [show ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) % (2 ^ 64 : Int) =
          (f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int) by have := f0.isLt; have := f1.isLt; omega]
      · rw [Int.mul_emod, hg]
        conv => rhs; rw [Int.mul_emod]
        rw [show ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int)) % (2 ^ 64 : Int) =
          (g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int) by have := g0.isLt; have := g1.isLt; omega]
    rw [hfg]
    have hlo0I : ((u * f0).toNat : Int) + ((v * g0).toNat : Int) =
        (lo0.toNat : Int) + 2 ^ 32 * (c0.toNat : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hadd0
      simpa [lo0, c0] using this.symm
    have hsum : u.toInt * ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) +
        v.toInt * ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int)) =
        (lo0.toNat : Int) + 2 ^ 32 * (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
          (rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int)) := by
      have h1 : u.toInt * ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) =
          u.toInt * (f0.toNat : Int) + 2 ^ 32 * (u.toInt * (f1.toNat : Int)) := by
        rw [Int.mul_add, Int.mul_left_comm]
      have h2 : v.toInt * ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int)) =
          v.toInt * (g0.toNat : Int) + 2 ^ 32 * (v.toInt * (g1.toNat : Int)) := by
        rw [Int.mul_add, Int.mul_left_comm]
      omega
    rw [hsum]
    have hhiMod : ∃ k : Int, u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int) =
        (lo1.toNat : Int) + 2 ^ 32 * k := by
      have hd : (2 ^ 32 : Int) ∣ (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
          (rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int)) - (lo1.toNat : Int) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← hlo1, Int.sub_self, Int.zero_emod])
      rcases hd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    rcases hhiMod with ⟨k, hk⟩
    rw [hk, Int.mul_add, ← Int.mul_assoc, show (2 ^ 32 : Int) * 2 ^ 32 = 2 ^ 64 by decide,
      ← Int.add_assoc, Int.add_mul_emod_self_left]
    have := lo0.isLt; have := lo1.isLt
    exact Int.emod_eq_of_lt (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [hjoin, BitVec.toNat_ofInt]
  rcases hdvd with ⟨q, hq⟩
  have hqDiv : (u.toInt * f + v.toInt * g) / (2 ^ 30 : Int) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  have hqMod : (u.toInt * f + v.toInt * g) % (2 ^ 64 : Int) =
      2 ^ 30 * (q % (2 ^ 34 : Int)) := by
    rw [hq, show (2 ^ 64 : Int) = 2 ^ 30 * 2 ^ 34 by decide,
      Int.mul_emod_mul_of_pos (a := 2 ^ 30) (b := q) (c := 2 ^ 34) (by decide)]
  rw [hqDiv, show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl]
  have := lo0.isLt; have := lo1.isLt
  omega

/-- **Relocatable CT Correctness of `sg_limb0` (`sgLimb0_spec`):**
alias-safe (`WordsReadable` on `f[0..1]` and `g[0..1]`), yields `a3 = ((u*f + v*g) >> 30) mod 2^32`
matching `P256SafeGcdMath.sgLimb0_mod_pow32`, preserving `a0, a1, a2, s0, s1, sp, ra`. -/
theorem sgLimb0_spec {subrBase fPtr gPtr u v f0 f1 g0 g1 : BitVec 32} {f g : Int}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgLimb0Subr.size ≤ 2 ^ 32)
    (hfAl : isAligned .W32 fPtr = true) (hgAl : isAligned .W32 gPtr = true)
    (ha1 : d.regs.get .a1 = fPtr) (ha2 : d.regs.get .a2 = gPtr)
    (hs0 : d.regs.get .s0 = u) (hs1 : d.regs.get .s1 = v)
    (hrf : WordsReadable d.dmem fPtr [f0, f1]) (hrg : WordsReadable d.dmem gPtr [g0, g1])
    (hf : f % (2 ^ 64 : Int) = (f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int))
    (hg : g % (2 ^ 64 : Int) = (g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int))
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * f + v.toInt * g) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgLimb0Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = d.regs.get .a0 ∧ st.ms.data.regs.get .a1 = fPtr ∧
        st.ms.data.regs.get .a2 = gPtr ∧ st.ms.data.regs.get .s0 = u ∧
        st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .a3 = BitVec.ofInt 32 ((u.toInt * f + v.toInt * g) / 2 ^ 30) ∧
        st.leak = tr ++ sgLimb0Leak subrBase fPtr gPtr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩; cases rf
  dsimp only [RegFile.get] at ha1 ha2 hs0 hs1; rw [ha1, ha2, hs0, hs1]
  have hsz : sgLimb0Subr.size = 56 := by rw [sgLimb0Subr, size_bioHalfwordsToBytes]; decide
  rcases hrf with ⟨⟨Rf0, hmf0⟩, ⟨Rf1, hmf1⟩, _⟩
  rcases hrg with ⟨⟨Rg0, hmg0⟩, ⟨Rg1, hmg1⟩, _⟩
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := f0) (R := Rf0)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hmf0)
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hfAl) ?_
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := g0) (R := Rg0)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hmg0)
    (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hgAl) ?_
  refine reloc_aluBlock_step [(4, .MUL .a5 .s0 .a3), (4, .MULHSU .gp .s0 .a3),
    (4, .MUL .a3 .s1 .a4), (4, .MULHSU .tp .s1 .a4), (2, .ADD .a5 .a5 .a3),
    (2, .ADD .gp .gp .tp), (4, .SLTU .a3 .a5 .a3), (2, .SRLI .a5 .a5 16),
    (2, .SRLI .a5 .a5 14), (2, .ADD .gp .gp .a3)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .a3) (rs1 := .a1) (v := f1) (R := Rf1)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; exact hmf1) (isAligned32_add_const hfAl 4 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .MUL .a3 .s0 .a3)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .a4) (rs1 := .a2) (v := g1) (R := Rg1)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; exact hmg1) (isAligned32_add_const hgAl 4 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .a3 .a3 .gp), (4, .MUL .a4 .s1 .a4),
    (2, .ADD .a3 .a3 .a4), (2, .SLLI .a3 .a3 2), (2, .OR .a3 .a3 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  refine reloc_ret_step (off := 54) (sz := 2) hal hfit (by omega)
    (decodeAt_of_hws (by decide) (by decide)) ?_
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    sgLimb0_bv32_arith u v f0 f1 g0 g1 hf hg hdvd, ?_⟩
  dsimp only [RegFile.get, sgLimb0Leak]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

theorem sgLimb0_subimage_4core_c3 :
    SubImageAt (bioImageBytes p256_4core_c3) sgLimb0Subr 0#32 0x6d0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem sgLimb0_subimage_3core_c1 :
    SubImageAt (bioImageBytes p256_3core_c1) sgLimb0Subr 0#32 0x6e4#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 3. Shared SWAR `DS_SWAR_STEP` (5 Binaries!) & 2×2 Matrix Mul (`DS_MUL2X2`, 7 Binaries!) -/

/-- Exact 56-byte `DS_SWAR_STEP` halfwords shared byte-for-byte across **6** P-256 BIO binaries
(`4core_c1`, `4core_c3`, `3core_c2`, `1core_xyzz_kg`, `1core_xyzz_ecdsa`, `1core_phase_b_ecdsa`). -/
noncomputable def dsSwarStepHws : List (BitVec 16) :=
  bioSliceHws p256_3core_c2 0x4a8 0x4e0

/-- Standalone 56-byte `DS_SWAR_STEP` block image. -/
noncomputable def dsSwarStepSubr : ByteArray :=
  bioHalfwordsToBytes dsSwarStepHws

/-- Exact 22-instruction pure-ALU list of `DS_SWAR_STEP` (56 bytes). -/
noncomputable def dsSwarStepOps : List (Nat × Operation) :=
  [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31), (2, .AND .a4 .a4 .a3),
   (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1))), (4, .AND .a5 .s0 .a3),
   (2, .AND .a3 .a3 .a1), (2, .XOR .a3 .a3 .a4), (2, .SUB .a3 .a3 .a4), (2, .XOR .a5 .a5 .a4),
   (4, .XOR .s1 .a1 .a2), (2, .AND .s1 .s1 .a4), (2, .XOR .a1 .a1 .s1), (2, .ADD .a2 .a2 .a3),
   (2, .SRAI .a2 .a2 1), (4, .SUB .a5 .a5 .a4), (4, .XOR .a3 .s0 .gp), (2, .AND .a3 .a3 .a4),
   (2, .XOR .s0 .s0 .a3), (2, .ADD .gp .gp .a5), (2, .SLLI .s0 .s0 1)]

private theorem evalAluOps_append (rf : RegFile 32) (xs ys : List (Nat × Operation)) :
    evalAluOps rf (xs ++ ys) = evalAluOps (evalAluOps rf xs) ys := by
  induction xs generalizing rf with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem evalAluOps_dsSwarA (rf : RegFile 32) :
    let a3 := ((rf.get .a2) <<< 31).sshiftRight 31
    let a4 := (rf.get .a0).sshiftRight 31 &&& a3
    let rf' := evalAluOps rf
      [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
       (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1)))]
    rf'.get .a0 = (rf.get .a0 ^^^ a4) + BitVec.ofInt 32 (-1) ∧
    rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = a3 ∧ rf'.get .a4 = a4 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) := by decide
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨by rw [hm1], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsSwarB (rf : RegFile 32) :
    let a3 := rf.get .a3; let a4 := rf.get .a4
    let a5_fg := ((rf.get .a1 &&& a3) ^^^ a4) - a4
    let rf' := evalAluOps rf
      [(4, .AND .a5 .s0 .a3), (2, .AND .a3 .a3 .a1), (2, .XOR .a3 .a3 .a4),
       (2, .SUB .a3 .a3 .a4), (2, .XOR .a5 .a5 .a4), (4, .XOR .s1 .a1 .a2),
       (2, .AND .s1 .s1 .a4), (2, .XOR .a1 .a1 .s1), (2, .ADD .a2 .a2 .a3),
       (2, .SRAI .a2 .a2 1)]
    rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a1 = rf.get .a1 ^^^ ((rf.get .a1 ^^^ rf.get .a2) &&& a4) ∧
    rf'.get .a2 = (rf.get .a2 + a5_fg).sshiftRight 1 ∧
    rf'.get .a4 = a4 ∧ rf'.get .a5 = (rf.get .s0 &&& a3) ^^^ a4 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [BitVec.and_comm]

private theorem evalAluOps_dsSwarC (rf : RegFile 32) :
    let a4 := rf.get .a4; let a5 := rf.get .a5
    let rf' := evalAluOps rf
      [(4, .SUB .a5 .a5 .a4), (4, .XOR .a3 .s0 .gp), (2, .AND .a3 .a3 .a4),
       (2, .XOR .s0 .s0 .a3), (2, .ADD .gp .gp .a5), (2, .SLLI .s0 .s0 1)]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = (rf.get .s0 ^^^ ((rf.get .s0 ^^^ rf.get .gp) &&& a4)) <<< 1 ∧
    rf'.get .gp = rf.get .gp + (a5 - a4) ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact register-level equivalence between `evalAluOps rf dsSwarStepOps` and
`SwarDivstepMath.divstep2SwarStep` (preserving `sp, ra, tp, t0, t1, t2, x26, x27`). -/
theorem evalAluOps_dsSwarStep (rf : RegFile 32) :
    let st : SwarRegState := ⟨rf.get .a0, rf.get .a1, rf.get .a2, rf.get .s0, rf.get .gp⟩
    let rf' := evalAluOps rf dsSwarStepOps
    let st' := divstep2SwarStep st
    rf'.get .a0 = st'.m ∧ rf'.get .a1 = st'.f0 ∧ rf'.get .a2 = st'.g0 ∧
    rf'.get .s0 = st'.uv ∧ rf'.get .gp = st'.qr ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  have hsplit : dsSwarStepOps =
      [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
       (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1)))] ++
      [(4, .AND .a5 .s0 .a3), (2, .AND .a3 .a3 .a1), (2, .XOR .a3 .a3 .a4),
       (2, .SUB .a3 .a3 .a4), (2, .XOR .a5 .a5 .a4), (4, .XOR .s1 .a1 .a2),
       (2, .AND .s1 .s1 .a4), (2, .XOR .a1 .a1 .s1), (2, .ADD .a2 .a2 .a3),
       (2, .SRAI .a2 .a2 1)] ++
      [(4, .SUB .a5 .a5 .a4), (4, .XOR .a3 .s0 .gp), (2, .AND .a3 .a3 .a4),
       (2, .XOR .s0 .s0 .a3), (2, .ADD .gp .gp .a5), (2, .SLLI .s0 .s0 1)] := rfl
  dsimp only [divstep2SwarStep]
  rw [hsplit, evalAluOps_append, evalAluOps_append]
  have hA := evalAluOps_dsSwarA rf; dsimp only at hA
  let rf1 := evalAluOps rf
      [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
       (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1)))]
  have hB := evalAluOps_dsSwarB rf1; dsimp only at hB
  let rf2 := evalAluOps rf1
      [(4, .AND .a5 .s0 .a3), (2, .AND .a3 .a3 .a1), (2, .XOR .a3 .a3 .a4),
       (2, .SUB .a3 .a3 .a4), (2, .XOR .a5 .a5 .a4), (4, .XOR .s1 .a1 .a2),
       (2, .AND .s1 .s1 .a4), (2, .XOR .a1 .a1 .s1), (2, .ADD .a2 .a2 .a3),
       (2, .SRAI .a2 .a2 1)]
  have hC := evalAluOps_dsSwarC rf2; dsimp only at hC
  exact ⟨by rw [hC.1, hB.1, hA.1], by rw [hC.2.1, hB.2.1, hA.2.1, hA.2.2.1, hA.2.2.2.2.1],
    by rw [hC.2.2.1, hB.2.2.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1],
    by rw [hC.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.1, hA.2.2.2.2.1,
           hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.1, hA.2.2.2.2.1,
           hA.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.2.2.2.2, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩

private theorem reloc_dsSwarStep_cont {subr : ByteArray} {subrBase : BitVec 32} {off : Nat}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hblk : decodeAluBlock subr off dsSwarStepOps.length = some dsSwarStepOps)
    (hcont : ∀ rf' : RegFile 32,
      let st' := divstep2SwarStep
        ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, d.regs.get .s0, d.regs.get .gp⟩
      (rf'.get .a0 = st'.m ∧ rf'.get .a1 = st'.f0 ∧ rf'.get .a2 = st'.g0 ∧
       rf'.get .s0 = st'.uv ∧ rf'.get .gp = st'.qr ∧
       rf'.get .sp = d.regs.get .sp ∧ rf'.get .ra = d.regs.get .ra ∧
       rf'.get .tp = d.regs.get .tp ∧ rf'.get .t0 = d.regs.get .t0 ∧
       rf'.get .t1 = d.regs.get .t1 ∧ rf'.get .t2 = d.regs.get .t2 ∧
       rf'.get .x26 = d.regs.get .x26 ∧ rf'.get .x27 = d.regs.get .x27) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ d with regs := rf' }, pcAt subrBase (off + 56)⟩,
          tr ++ aluBlockLeak subrBase off dsSwarStepOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ :=
  reloc_aluBlock_step dsSwarStepOps hal hfit hblk (hcont _ (evalAluOps_dsSwarStep d.regs))

/-- **Relocatable CT Correctness of `DS_SWAR_STEP` (`dsSwarStep_spec`):**
1-step SWAR `divstep2` matching `SwarDivstepMath.divstep2SwarStep` with fetch-only leakage. -/
theorem dsSwarStep_spec {subrBase : BitVec 32} {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + dsSwarStepSubr.size ≤ 2 ^ 32) :
    let st : SwarRegState :=
      ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, d.regs.get .s0, d.regs.get .gp⟩
    let st' := divstep2SwarStep st
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x dsSwarStepSubr subrBase)
      (fun s =>
        s.ms.pc = pcAt subrBase 56 ∧ s.ms.data.dmem = d.dmem ∧
        s.ms.data.regs.get .a0 = st'.m ∧ s.ms.data.regs.get .a1 = st'.f0 ∧
        s.ms.data.regs.get .a2 = st'.g0 ∧ s.ms.data.regs.get .s0 = st'.uv ∧
        s.ms.data.regs.get .gp = st'.qr ∧ s.ms.data.regs.get .sp = d.regs.get .sp ∧
        s.ms.data.regs.get .ra = d.regs.get .ra ∧ s.ms.data.regs.get .tp = d.regs.get .tp ∧
        s.leak = tr ++ aluBlockLeak subrBase 0 dsSwarStepOps)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  dsimp only
  refine reloc_dsSwarStep_cont hal hfit (decodeAluBlock_of_hws (by decide) (by decide))
    fun rf' h => ?_
  dsimp only at h
  exact .done _ ⟨rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, rfl⟩

theorem dsSwarStep_subimage_4core_c1 :
    SubImageAt (bioImageBytes p256_4core_c1) dsSwarStepSubr 0#32 0x6d0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsSwarStep_subimage_4core_c3 :
    SubImageAt (bioImageBytes p256_4core_c3) dsSwarStepSubr 0#32 0x5ec#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsSwarStep_subimage_3core_c2 :
    SubImageAt (bioImageBytes p256_3core_c2) dsSwarStepSubr 0#32 0x4a8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsSwarStep_subimage_xyzz_kg :
    SubImageAt (bioImageBytes p256_1core_xyzz_kg) dsSwarStepSubr 0#32 0x930#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsSwarStep_subimage_xyzz_ecdsa :
    SubImageAt (bioImageBytes p256_1core_xyzz_ecdsa) dsSwarStepSubr 0#32 0x7bc#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-- Exact 50-byte `divsteps_n` 2×2 matrix multiply + epilogue shared across **7** P-256 binaries! -/
noncomputable def dsMul2x2Hws : List (BitVec 16) :=
  bioSliceHws p256_3core_c2 0x520 0x552

/-- Standalone 50-byte `DS_MUL2X2` image. -/
noncomputable def dsMul2x2Subr : ByteArray :=
  bioHalfwordsToBytes dsMul2x2Hws

/-- Exact 14-instruction pure-ALU 2×2 `SwarMat.mul` block (44 bytes). -/
noncomputable def dsMul2x2Ops : List (Nat × Operation) :=
  [(4, .MUL .a4 .a3 .x26), (4, .MUL .gp .s0 .t0), (4, .MUL .tp .a3 .x27),
   (4, .MUL .a1 .s0 .t1), (2, .ADD .a4 .a4 .gp), (2, .ADD .tp .tp .a1),
   (4, .MUL .gp .a5 .x27), (4, .MUL .t1 .s1 .t1), (4, .MUL .a1 .a5 .x26),
   (4, .MUL .t0 .s1 .t0), (2, .ADD .t1 .t1 .gp), (2, .ADD .t0 .t0 .a1),
   (2, .ADD .s0 .x0 .a4), (2, .ADD .s1 .x0 .tp)]

/-- **Relocatable CT Correctness of `divsteps_n` 2×2 Matrix Multiply + Epilogue (`dsMul2x2_spec`):**
computes `M2 * M1` (`s0=u, s1=v, t0=q, t1=r`), restores `ra` from `0(sp)`, frees `sp += 16`. -/
theorem dsMul2x2_spec {subrBase sp0 savedRa u1 v1 q1 r1 u2 v2 q2 r2 : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + dsMul2x2Subr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true)
    (hsp : d.regs.get .sp = sp0)
    (hx26 : d.regs.get .x26 = u1) (hx27 : d.regs.get .x27 = v1)
    (ht0 : d.regs.get .t0 = q1) (ht1 : d.regs.get .t1 = r1)
    (ha3 : d.regs.get .a3 = u2) (hs0 : d.regs.get .s0 = v2)
    (ha5 : d.regs.get .a5 = q2) (hs1 : d.regs.get .s1 = r2)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec savedRa).At sp0) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x dsMul2x2Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧ st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
        st.ms.data.regs.get .sp = sp0 + 16#32 ∧ st.ms.data.regs.get .ra = savedRa ∧
        st.ms.data.regs.get .s0 = u2 * u1 + v2 * q1 ∧
        st.ms.data.regs.get .s1 = u2 * v1 + v2 * r1 ∧
        st.ms.data.regs.get .t0 = q2 * u1 + r2 * q1 ∧
        st.ms.data.regs.get .t1 = q2 * v1 + r2 * r1 ∧
        st.leak = tr ++ aluBlockLeak subrBase 0 dsMul2x2Ops ++
          [.fetch (subrBase + 44#32) 2, .load sp0 .W32, .fetch (subrBase + 46#32) 2,
           .fetch (subrBase + 48#32) 2, .jalr (savedRa &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩; cases rf
  dsimp only [RegFile.get] at hsp hx26 hx27 ht0 ht1 ha3 hs0 ha5 hs1
  rw [hsp, hx26, hx27, ht0, ht1, ha3, hs0, ha5, hs1]
  have hsz : dsMul2x2Subr.size = 50 := by rw [dsMul2x2Subr, size_bioHalfwordsToBytes]; decide
  refine reloc_aluBlock_step dsMul2x2Ops hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h44 : blockByteSize dsMul2x2Ops = 44 := rfl
  rw [h44]
  dsimp only [dsMul2x2Ops]; ralu_norm
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .ra) (rs1 := .sp) (v := savedRa) (R := R)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hmem)
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hspAl) ?_
  refine reloc_aluBlock_step [(2, .ADDI .sp .sp (.int64 16))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  refine reloc_ret_step (off := 48) (sz := 2) hal hfit (by omega)
    (decodeAt_of_hws (by decide) (by decide)) ?_
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
  refine .done _ ⟨rfl, rfl, rfl, by dsimp only [RegFile.get]; rw [h16], rfl,
    by dsimp only [RegFile.get]; rw [BitVec.zero_add],
    by dsimp only [RegFile.get]; rw [BitVec.zero_add],
    by dsimp only [RegFile.get]; rw [BitVec.add_comm],
    by dsimp only [RegFile.get]; rw [BitVec.add_comm], ?_⟩
  dsimp only [RegFile.get, aluBlockLeak, dsMul2x2Ops]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

theorem dsMul2x2_subimage_4core_c1 :
    SubImageAt (bioImageBytes p256_4core_c1) dsMul2x2Subr 0#32 0x780#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsMul2x2_subimage_4core_c3 :
    SubImageAt (bioImageBytes p256_4core_c3) dsMul2x2Subr 0#32 0x69c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsMul2x2_subimage_3core_c2 :
    SubImageAt (bioImageBytes p256_3core_c2) dsMul2x2Subr 0#32 0x520#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsMul2x2_subimage_phase_b :
    SubImageAt (bioImageBytes p256_1core_phase_b_ecdsa) dsMul2x2Subr 0#32 0x38c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsMul2x2_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) dsMul2x2Subr 0#32 0x768#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsMul2x2_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) dsMul2x2Subr 0#32 0xaa8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem dsMul2x2_subimage_ecdh_4core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c2) dsMul2x2Subr 0#32 0xc2c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 4. Full Relocatable `divsteps_swar_15` & `divsteps_n` (1x, 2x, & `1core_xyzz_kg`) -/

/-- Exact 15-instruction SWAR unpack ALU block (`lui4Sz = 2` for `3core_c2`/`4core_c1,c3`,
`lui4Sz = 4` for `1core_xyzz_kg`/`1core_xyzz_ecdsa`). -/
noncomputable def dsUnpackOps (lui4Sz : Nat) : List (Nat × Operation) :=
  [(4, .LUI .a5 (.int64 0x60000)), (lui4Sz, .LUI .a4 (.int64 6)),
   (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16), (2, .SUB .a3 .a3 .a4),
   (2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5), (2, .SRLI .s0 .s0 16), (2, .SUB .s0 .s0 .a4),
   (2, .ADD .a5 .x0 .gp), (2, .SLLI .a5 .a5 16), (2, .SRAI .a5 .a5 16),
   (4, .SUB .s1 .gp .a5), (2, .SRAI .s1 .s1 16)]

private theorem evalAluOps_dsUnpackA (lui4Sz : Nat) (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(4, .LUI .a5 (.int64 0x60000)), (lui4Sz, .LUI .a4 (.int64 6)),
       (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16), (2, .SUB .a3 .a3 .a4)]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = (unpackBiasedUV (rf.get .s0)).1 ∧ rf'.get .a4 = 0x00006000#32 ∧
    rf'.get .a5 = 0x60000000#32 ∧ rf'.get .s0 = rf.get .s0 ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  have hbias : ((6 : Int64).toBitVec.setWidth 32) <<< 12 = 0x00006000#32 := by decide
  have hbiasHi : ((0x60000 : Int64).toBitVec.setWidth 32) <<< 12 = 0x60000000#32 := by decide
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, unpackBiasedUV]
  rw [hbias, hbiasHi]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsUnpackB (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5), (2, .SRLI .s0 .s0 16), (2, .SUB .s0 .s0 .a4),
       (2, .ADD .a5 .x0 .gp), (2, .SLLI .a5 .a5 16), (2, .SRAI .a5 .a5 16),
       (4, .SUB .s1 .gp .a5), (2, .SRAI .s1 .s1 16)]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = rf.get .a3 ∧
    rf'.get .s0 = (((rf.get .s0 - rf.get .a3) + rf.get .a5) >>> 16) - rf.get .a4 ∧
    rf'.get .a5 = (unpackSignedQR (rf.get .gp)).1 ∧
    rf'.get .s1 = (unpackSignedQR (rf.get .gp)).2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, unpackSignedQR]
  rw [BitVec.zero_add]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsUnpack (lui4Sz : Nat) (rf : RegFile 32) :
    let rf' := evalAluOps rf (dsUnpackOps lui4Sz)
    let uv := unpackBiasedUV (rf.get .s0)
    let qr := unpackSignedQR (rf.get .gp)
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = uv.1 ∧ rf'.get .s0 = uv.2 ∧ rf'.get .a5 = qr.1 ∧ rf'.get .s1 = qr.2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  have hsplit : dsUnpackOps lui4Sz =
      [(4, .LUI .a5 (.int64 0x60000)), (lui4Sz, .LUI .a4 (.int64 6)),
       (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16),
       (2, .SUB .a3 .a3 .a4)] ++
      [(2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5), (2, .SRLI .s0 .s0 16), (2, .SUB .s0 .s0 .a4),
       (2, .ADD .a5 .x0 .gp), (2, .SLLI .a5 .a5 16), (2, .SRAI .a5 .a5 16),
       (4, .SUB .s1 .gp .a5), (2, .SRAI .s1 .s1 16)] := rfl
  dsimp only
  rw [hsplit, evalAluOps_append]
  have hA := evalAluOps_dsUnpackA lui4Sz rf; dsimp only at hA
  let rf1 := evalAluOps rf
      [(4, .LUI .a5 (.int64 0x60000)), (lui4Sz, .LUI .a4 (.int64 6)),
       (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16), (2, .SUB .a3 .a3 .a4)]
  have hB := evalAluOps_dsUnpackB rf1; dsimp only at hB
  exact ⟨by rw [hB.1, hA.1], by rw [hB.2.1, hA.2.1], by rw [hB.2.2.1, hA.2.2.1],
    by rw [hB.2.2.2.1, hA.2.2.2.1],
    by rw [hB.2.2.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1]; rfl,
    by rw [hB.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.2.2.2.2.2.2.2, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩

private theorem reloc_dsUnpack_cont {subr : ByteArray} {subrBase : BitVec 32} {off lui4Sz : Nat}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hblk : decodeAluBlock subr off (dsUnpackOps lui4Sz).length = some (dsUnpackOps lui4Sz))
    (hcont : ∀ rf' : RegFile 32,
      let uv := unpackBiasedUV (d.regs.get .s0)
      let qr := unpackSignedQR (d.regs.get .gp)
      (rf'.get .a0 = d.regs.get .a0 ∧ rf'.get .a1 = d.regs.get .a1 ∧ rf'.get .a2 = d.regs.get .a2 ∧
       rf'.get .a3 = uv.1 ∧ rf'.get .s0 = uv.2 ∧ rf'.get .a5 = qr.1 ∧ rf'.get .s1 = qr.2 ∧
       rf'.get .sp = d.regs.get .sp ∧ rf'.get .ra = d.regs.get .ra ∧ rf'.get .t0 = d.regs.get .t0 ∧
       rf'.get .t1 = d.regs.get .t1 ∧ rf'.get .t2 = d.regs.get .t2 ∧
       rf'.get .x26 = d.regs.get .x26 ∧ rf'.get .x27 = d.regs.get .x27) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ d with regs := rf' }, pcAt subrBase (off + blockByteSize (dsUnpackOps lui4Sz))⟩,
          tr ++ aluBlockLeak subrBase off (dsUnpackOps lui4Sz)⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ :=
  reloc_aluBlock_step (dsUnpackOps lui4Sz) hal hfit hblk
    (hcont _ (evalAluOps_dsUnpack lui4Sz d.regs))

/-- Exact 178B `divsteps_swar_15` + `divsteps_n` slice (`p256_3core_c2` `0x4a0..0x552`). -/
noncomputable def divsteps1xFullHws : List (BitVec 16) :=
  bioSliceHws p256_3core_c2 0x4a0 0x552

noncomputable def divsteps1xFullSubr : ByteArray :=
  bioHalfwordsToBytes divsteps1xFullHws

/-- Exact 112B `divsteps_swar_half` slice (`p256_1core_xyzz_kg` `0x928..0x998` & `xyzz_ecdsa`). -/
noncomputable def divstepsKgHws : List (BitVec 16) :=
  bioSliceHws p256_1core_xyzz_kg 0x928 0x998

noncomputable def divstepsKgSubr : ByteArray :=
  bioHalfwordsToBytes divstepsKgHws

/-- Exact 234-byte contiguous `divsteps_swar_15` (2x) + `divsteps_n` slice
(`p256_4core_c1` `0x6c8..0x7b2` & `p256_4core_c3` `0x5e4..0x6ce`). -/
noncomputable def divsteps2xFullHws : List (BitVec 16) :=
  bioSliceHws p256_4core_c1 0x6c8 0x7b2

noncomputable def divsteps2xFullSubr : ByteArray :=
  bioHalfwordsToBytes divsteps2xFullHws

/-- Public `CtProfile.bao1x` leakage of `k` iterations of the 1x SWAR loop (`+8..+72`). -/
noncomputable def dsLoop1xLeak (base : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    aluBlockLeak base 8 dsSwarStepOps ++
    [.fetch (base + 64#32) 4, .fetch (base + 68#32) 4, .branch (decide (k ≠ 0))] ++
    dsLoop1xLeak base k

/-- Public `CtProfile.bao1x` leakage of `k` iterations of the 2x mid-exit SWAR loop (`+8..+130`). -/
noncomputable def dsLoop2xLeak (base : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | 1 =>
    aluBlockLeak base 8 dsSwarStepOps ++
    [.fetch (base + 64#32) 4, .fetch (base + 68#32) 4, .branch true]
  | k + 2 =>
    aluBlockLeak base 8 dsSwarStepOps ++
    [.fetch (base + 64#32) 4, .fetch (base + 68#32) 4, .branch false] ++
    aluBlockLeak base 72 dsSwarStepOps ++ [.fetch (base + 128#32) 2, .jump] ++
    dsLoop2xLeak base (k + 1)

private theorem evalAluOps_dsLoop1x_pro (iters : Nat) (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .gp (.int64 16)),
       (2, .ADDI .tp .x0 (.int64 (Int64.ofNat iters))), (2, .ADDI .x0 .x0 (.int64 0))]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = 0x00000001#32 ∧ rf'.get .gp = 0x00010000#32 ∧
    rf'.get .tp = BitVec.ofNat 32 iters ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, by decide, by decide,
    by rw [BitVec.zero_add, i64_setWidth32_ofNat],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dsLoop1x_iter_step {subr : ByteArray} {subrBase : BitVec 32} {k : Nat}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hsz : 72 ≤ subr.size) (hk15 : k + 1 ≤ 15)
    (htp : d.regs.get .tp = BitVec.ofNat 32 (k + 1))
    (hstep : decodeAluBlock subr 8 dsSwarStepOps.length = some dsSwarStepOps)
    (hdec : decodeAluBlock subr 64 1 = some [(4, .ADDI .tp .tp (.int64 (-1)))])
    (hbne : decodeAt subr 68 = some (4, ⟨.BNE .tp .x0 (.int64 (-60))⟩)) :
    let st1 := divstep2SwarStep
      ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, d.regs.get .s0, d.regs.get .gp⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st =>
        st.ms.pc = (if k = 0 then pcAt subrBase 72 else pcAt subrBase 8) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = st1.m ∧ st.ms.data.regs.get .a1 = st1.f0 ∧
        st.ms.data.regs.get .a2 = st1.g0 ∧ st.ms.data.regs.get .s0 = st1.uv ∧
        st.ms.data.regs.get .gp = st1.qr ∧ st.ms.data.regs.get .tp = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .t0 = d.regs.get .t0 ∧ st.ms.data.regs.get .t1 = d.regs.get .t1 ∧
        st.ms.data.regs.get .t2 = d.regs.get .t2 ∧ st.ms.data.regs.get .x26 = d.regs.get .x26 ∧
        st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.leak = tr ++ aluBlockLeak subrBase 8 dsSwarStepOps ++
          [.fetch (subrBase + 64#32) 4, .fetch (subrBase + 68#32) 4,
           .branch (decide (k ≠ 0))])
      ⟨⟨d, pcAt subrBase 8⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  dsimp only at htp ⊢
  refine reloc_dsSwarStep_cont hal hfit hstep fun rf1 hs => ?_
  dsimp only at hs
  have h64 : 8 + 56 = 64 := rfl
  rw [h64]
  refine reloc_aluBlock_step [(4, .ADDI .tp .tp (.int64 (-1)))] hal hfit hdec ?_
  dsimp only [evalAluOps, evalAluOp32, blockByteSize, aluBlockLeak]
  have h68 : 64 + (4 + 0) = 68 := rfl
  rw [h68]
  have hsub1 : rf1.get .tp + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    rw [hs.2.2.2.2.2.2.2.1, htp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have h60 : (-60 : Int64).toInt = -60 := by decide
  refine reloc_bne_step (off := 68) (sz := 4) (rs1 := .tp) (rs2 := .x0) (delta := -60)
    hal hfit (by omega) hbne (fun _ => by rw [h60]; omega)
    (fun _ => by rw [h60]; omega) (fun _ => by rw [h60]; omega) ?_
  have htp' : (rf1.set .tp (rf1.get .tp + (-1 : Int64).toBitVec.setWidth 32)).get .tp =
      BitVec.ofNat 32 k := by
    rw [RegFile.get_set_same _ (by decide), hsub1]
  have hx0' : (rf1.set .tp (rf1.get .tp + (-1 : Int64).toBitVec.setWidth 32)).get .x0 = 0#32 := by
    simp [RegFile.get]
  dsimp only
  rw [htp', hx0']
  have hne : (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
    by_cases hk0 : k = 0
    · subst hk0; decide
    · simp only [hk0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
  have h8 : (((68 : Nat) : Int) + (-60 : Int64).toInt).toNat = 8 := by rw [h60]; decide
  rw [hne, h8]
  refine .done _ ⟨?_, rfl,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.2.1,
    htp',
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.2.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.2.2.2.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.2.2.2.2.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.2.2.2.2.2.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0; rfl
    · simp only [hk0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
  · simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem divstep2SwarN_one (st : SwarRegState) :
    divstep2SwarN 1 st = divstep2SwarStep st := by
  rw [divstep2SwarN.eq_2, divstep2SwarN.eq_1]

private theorem divstep2SwarN_succ (k : Nat) (st : SwarRegState) :
    divstep2SwarN (k + 1) st = divstep2SwarN k (divstep2SwarStep st) :=
  divstep2SwarN.eq_2 st k

private theorem dsLoop1x_loop {subr : ByteArray} {subrBase : BitVec 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hsz : 72 ≤ subr.size)
    (hstep : decodeAluBlock subr 8 dsSwarStepOps.length = some dsSwarStepOps)
    (hdec : decodeAluBlock subr 64 1 = some [(4, .ADDI .tp .tp (.int64 (-1)))])
    (hbne : decodeAt subr 68 = some (4, ⟨.BNE .tp .x0 (.int64 (-60))⟩)) :
    ∀ (k : Nat), k + 1 ≤ 15 → ∀ (d : MachineData 32) (tr : LeakTrace 32),
      d.regs.get .tp = BitVec.ofNat 32 (k + 1) →
      let stN := divstep2SwarN (k + 1)
        ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, d.regs.get .s0, d.regs.get .gp⟩
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
        (fun st =>
          st.ms.pc = pcAt subrBase 72 ∧ st.ms.data.dmem = d.dmem ∧
          st.ms.data.regs.get .a0 = stN.m ∧ st.ms.data.regs.get .a1 = stN.f0 ∧
          st.ms.data.regs.get .a2 = stN.g0 ∧ st.ms.data.regs.get .s0 = stN.uv ∧
          st.ms.data.regs.get .gp = stN.qr ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
          st.ms.data.regs.get .ra = d.regs.get .ra ∧ st.ms.data.regs.get .t0 = d.regs.get .t0 ∧
          st.ms.data.regs.get .t1 = d.regs.get .t1 ∧ st.ms.data.regs.get .t2 = d.regs.get .t2 ∧
          st.ms.data.regs.get .x26 = d.regs.get .x26 ∧ st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
          st.leak = tr ++ dsLoop1xLeak subrBase (k + 1))
        ⟨⟨d, pcAt subrBase 8⟩, tr⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk15 d tr htp
    refine eventually_trans _ _ _ _
      (dsLoop1x_iter_step hal hfit hsz hk15 htp hstep hdec hbne) ?_
    rintro st ⟨hpc, hdm, ha0, ha1, ha2, hs0, hgp, _, hsp, hra, ht0, ht1, ht2, hx26, hx27, hlk⟩
    simp only [↓reduceIte] at hpc
    refine .done _ ⟨hpc, hdm,
      ha0.trans (congrArg SwarRegState.m (divstep2SwarN_one _).symm),
      ha1.trans (congrArg SwarRegState.f0 (divstep2SwarN_one _).symm),
      ha2.trans (congrArg SwarRegState.g0 (divstep2SwarN_one _).symm),
      hs0.trans (congrArg SwarRegState.uv (divstep2SwarN_one _).symm),
      hgp.trans (congrArg SwarRegState.qr (divstep2SwarN_one _).symm),
      hsp, hra, ht0, ht1, ht2, hx26, hx27, ?_⟩
    rw [hlk]
    simp only [dsLoop1xLeak, List.append_nil, List.append_assoc]
  | succ k ih =>
    intro hk15 d tr htp
    refine eventually_trans _ _ _ _
      (dsLoop1x_iter_step hal hfit hsz hk15 htp hstep hdec hbne) ?_
    rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha01, ha11, ha21, hs01, hgp1, htp1,
      hsp1, hra1, ht01, ht11, ht21, hx261, hx271, hlk1⟩
    dsimp only at hpc1 hdm1 ha01 ha11 ha21 hs01 hgp1 htp1 hsp1 hra1 ht01 ht11 ht21 hx261 hx271 hlk1
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc1
    subst hpc1
    have hst1 : (⟨d1.regs.get .a0, d1.regs.get .a1, d1.regs.get .a2,
        d1.regs.get .s0, d1.regs.get .gp⟩ : SwarRegState) =
        divstep2SwarStep ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2,
          d.regs.get .s0, d.regs.get .gp⟩ := by
      rw [ha01, ha11, ha21, hs01, hgp1]
    refine eventually_trans _ _ _ _ (ih (by omega) d1 tr1 htp1) ?_
    rintro st ⟨hpc, hdm, ha0, ha1, ha2, hs0, hgp, hsp, hra, ht0, ht1, ht2, hx26, hx27, hlk⟩
    rw [hst1] at ha0 ha1 ha2 hs0 hgp
    refine .done _ ⟨hpc, hdm.trans hdm1,
      ha0.trans (congrArg SwarRegState.m (divstep2SwarN_succ (k + 1) _).symm),
      ha1.trans (congrArg SwarRegState.f0 (divstep2SwarN_succ (k + 1) _).symm),
      ha2.trans (congrArg SwarRegState.g0 (divstep2SwarN_succ (k + 1) _).symm),
      hs0.trans (congrArg SwarRegState.uv (divstep2SwarN_succ (k + 1) _).symm),
      hgp.trans (congrArg SwarRegState.qr (divstep2SwarN_succ (k + 1) _).symm),
      hsp.trans hsp1, hra.trans hra1, ht0.trans ht01, ht1.trans ht11, ht2.trans ht21,
      hx26.trans hx261, hx27.trans hx271, ?_⟩
    rw [hlk, hlk1]
    simp only [dsLoop1xLeak, Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem dsLoop1x_spec {subr : ByteArray} {subrBase : BitVec 32} {iters : Nat}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hsz : 72 ≤ subr.size) (hi1 : 1 ≤ iters) (hi15 : iters ≤ 15)
    (hpro : decodeAluBlock subr 0 4 =
      some [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .gp (.int64 16)),
            (2, .ADDI .tp .x0 (.int64 (Int64.ofNat iters))), (2, .ADDI .x0 .x0 (.int64 0))])
    (hstep : decodeAluBlock subr 8 dsSwarStepOps.length = some dsSwarStepOps)
    (hdec : decodeAluBlock subr 64 1 = some [(4, .ADDI .tp .tp (.int64 (-1)))])
    (hbne : decodeAt subr 68 = some (4, ⟨.BNE .tp .x0 (.int64 (-60))⟩)) :
    let stN := divstep2SwarN iters
      ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, 0x00000001#32, 0x00010000#32⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 72 ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = stN.m ∧ st.ms.data.regs.get .a1 = stN.f0 ∧
        st.ms.data.regs.get .a2 = stN.g0 ∧ st.ms.data.regs.get .s0 = stN.uv ∧
        st.ms.data.regs.get .gp = stN.qr ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧ st.ms.data.regs.get .t0 = d.regs.get .t0 ∧
        st.ms.data.regs.get .t1 = d.regs.get .t1 ∧ st.ms.data.regs.get .t2 = d.regs.get .t2 ∧
        st.ms.data.regs.get .x26 = d.regs.get .x26 ∧ st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.leak = tr ++ aluBlockLeak subrBase 0
          [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .gp (.int64 16)),
           (2, .ADDI .tp .x0 (.int64 (Int64.ofNat iters))), (2, .ADDI .x0 .x0 (.int64 0))] ++
          dsLoop1xLeak subrBase iters)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  cases iters with
  | zero => omega
  | succ k =>
    rcases d with ⟨rf, dm, csrs⟩
    dsimp only
    let proOps : List (Nat × Operation) :=
      [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .gp (.int64 16)),
       (2, .ADDI .tp .x0 (.int64 (Int64.ofNat (k + 1)))), (2, .ADDI .x0 .x0 (.int64 0))]
    refine reloc_aluBlock_step proOps hal hfit hpro ?_
    have h8 : 0 + blockByteSize proOps = 8 := rfl
    rw [h8]
    have hP := evalAluOps_dsLoop1x_pro (k + 1) rf
    dsimp only at hP
    have hst0 : (⟨(evalAluOps rf proOps).get .a0, (evalAluOps rf proOps).get .a1,
        (evalAluOps rf proOps).get .a2, (evalAluOps rf proOps).get .s0,
        (evalAluOps rf proOps).get .gp⟩ : SwarRegState) =
        ⟨rf.get .a0, rf.get .a1, rf.get .a2, 0x00000001#32, 0x00010000#32⟩ := by
      rw [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1]
    refine eventually_trans _ _ _ _ (dsLoop1x_loop hal hfit hsz hstep hdec hbne k hi15
      { regs := evalAluOps rf proOps, dmem := dm, csrs := csrs }
      (tr ++ aluBlockLeak subrBase 0 proOps) hP.2.2.2.2.2.1) ?_
    rintro st ⟨hpc, hdm, ha0, ha1, ha2, hs0, hgp, hsp, hra, ht0, ht1, ht2, hx26, hx27, hlk⟩
    rw [hst0] at ha0 ha1 ha2 hs0 hgp
    exact .done _ ⟨hpc, hdm, ha0, ha1, ha2, hs0, hgp,
      hsp.trans hP.2.2.2.2.2.2.1, hra.trans hP.2.2.2.2.2.2.2.1,
      ht0.trans hP.2.2.2.2.2.2.2.2.1, ht1.trans hP.2.2.2.2.2.2.2.2.2.1,
      ht2.trans hP.2.2.2.2.2.2.2.2.2.2.1, hx26.trans hP.2.2.2.2.2.2.2.2.2.2.2.1,
      hx27.trans hP.2.2.2.2.2.2.2.2.2.2.2.2, hlk⟩

private theorem divstepsSwarHalf_fields (k : Nat) (m f0 g0 : BitVec 32) :
    let st := divstep2SwarN k ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩
    let out := divstepsSwarHalf k m f0 g0
    st.m = out.m ∧ st.f0 = out.f0 ∧ st.g0 = out.g0 ∧
    (unpackBiasedUV st.uv).1 = out.u ∧ (unpackBiasedUV st.uv).2 = out.v ∧
    (unpackSignedQR st.qr).1 = out.q ∧ (unpackSignedQR st.qr).2 = out.r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Relocatable CT Correctness of `divsteps_swar_half` (`1core_xyzz_kg` & `1core_xyzz_ecdsa`):**
exact 15-step SWAR divsteps matching `SwarDivstepMath.divstepsSwarHalf 15` (returns via `jr t2`). -/
theorem divstepsSwarKg_spec {subrBase : BitVec 32} {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + divstepsKgSubr.size ≤ 2 ^ 32) :
    let out := divstepsSwarHalf 15 (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x divstepsKgSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .t2) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = out.m ∧ st.ms.data.regs.get .a1 = out.f0 ∧
        st.ms.data.regs.get .a2 = out.g0 ∧ st.ms.data.regs.get .a3 = out.u ∧
        st.ms.data.regs.get .s0 = out.v ∧ st.ms.data.regs.get .a5 = out.q ∧
        st.ms.data.regs.get .s1 = out.r ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧ st.ms.data.regs.get .t0 = d.regs.get .t0 ∧
        st.ms.data.regs.get .t1 = d.regs.get .t1 ∧ st.ms.data.regs.get .t2 = d.regs.get .t2 ∧
        st.ms.data.regs.get .x26 = d.regs.get .x26 ∧ st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.leak = tr ++ aluBlockLeak subrBase 0
          [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .gp (.int64 16)),
           (2, .ADDI .tp .x0 (.int64 15)), (2, .ADDI .x0 .x0 (.int64 0))] ++
          dsLoop1xLeak subrBase 15 ++ aluBlockLeak subrBase 72 (dsUnpackOps 4) ++
          [.fetch (subrBase + 110#32) 2, .jalr ((d.regs.get .t2) &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  dsimp only
  have hsz : divstepsKgSubr.size = 112 := by rw [divstepsKgSubr, size_bioHalfwordsToBytes]; decide
  refine eventually_trans _ _ _ _ (dsLoop1x_spec (iters := 15) hal hfit (by omega)
    (by decide) (by decide)
    (decodeAluBlock_of_hws (hws := divstepsKgHws) (off := 0)
      (ops := [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .gp (.int64 16)),
               (2, .ADDI .tp .x0 (.int64 15)), (2, .ADDI .x0 .x0 (.int64 0))])
      (by decide) (by decide))
    (decodeAluBlock_of_hws (hws := divstepsKgHws) (off := 8) (ops := dsSwarStepOps)
      (by decide) (by decide))
    (decodeAluBlock_of_hws (hws := divstepsKgHws) (off := 64)
      (ops := [(4, .ADDI .tp .tp (.int64 (-1)))]) (by decide) (by decide))
    (decodeAt_of_hws (hws := divstepsKgHws) (off := 68) (by decide) (by decide))) ?_
  rintro ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha01, ha11, ha21, hs01, hgp1,
    hsp1, hra1, ht01, ht11, ht21, hx261, hx271, hlk1⟩
  dsimp only at hpc1 hdm1 ha01 ha11 ha21 hs01 hgp1 hsp1 hra1 ht01 ht11 ht21 hx261 hx271 hlk1
  subst hpc1 hlk1
  refine reloc_dsUnpack_cont (lui4Sz := 4) hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) fun rf2 hu => ?_
  dsimp only at hu
  have h110 : 72 + blockByteSize (dsUnpackOps 4) = 110 := rfl
  rw [h110]
  refine reloc_jr_step (rs1 := .t2) (off := 110) (sz := 2) hal hfit (by omega)
    (decodeAt_of_hws (by decide) (by decide)) ?_
  have hf := divstepsSwarHalf_fields 15 (rf.get .a0) (rf.get .a1) (rf.get .a2)
  dsimp only at hf
  refine .done _ ⟨by rw [hu.2.2.2.2.2.2.2.2.2.2.2.1, ht21], hdm1,
    hu.1.trans (ha01.trans hf.1), hu.2.1.trans (ha11.trans hf.2.1),
    hu.2.2.1.trans (ha21.trans hf.2.2.1),
    hu.2.2.2.1.trans ((congrArg (fun x => (unpackBiasedUV x).1) hs01).trans hf.2.2.2.1),
    hu.2.2.2.2.1.trans ((congrArg (fun x => (unpackBiasedUV x).2) hs01).trans hf.2.2.2.2.1),
    hu.2.2.2.2.2.1.trans ((congrArg (fun x => (unpackSignedQR x).1) hgp1).trans hf.2.2.2.2.2.1),
    hu.2.2.2.2.2.2.1.trans ((congrArg (fun x => (unpackSignedQR x).2) hgp1).trans hf.2.2.2.2.2.2),
    hu.2.2.2.2.2.2.2.1.trans hsp1, hu.2.2.2.2.2.2.2.2.1.trans hra1,
    hu.2.2.2.2.2.2.2.2.2.1.trans ht01, hu.2.2.2.2.2.2.2.2.2.2.1.trans ht11,
    hu.2.2.2.2.2.2.2.2.2.2.2.1.trans ht21, hu.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx261,
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hx271,
    by rw [hu.2.2.2.2.2.2.2.2.2.2.2.1, ht21, show Int64.ofNat 15 = 15 from rfl]⟩

theorem divstepsKg_subimage_xyzz_kg :
    SubImageAt (bioImageBytes p256_1core_xyzz_kg) divstepsKgSubr 0#32 0x928#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem divstepsKg_subimage_xyzz_ecdsa :
    SubImageAt (bioImageBytes p256_1core_xyzz_ecdsa) divstepsKgSubr 0#32 0x7b4#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem divsteps1xFull_subimage_3core_c2 :
    SubImageAt (bioImageBytes p256_3core_c2) divsteps1xFullSubr 0#32 0x4a0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem divsteps2xFull_subimage_4core_c1 :
    SubImageAt (bioImageBytes p256_4core_c1) divsteps2xFullSubr 0#32 0x6c8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem divsteps2xFull_subimage_4core_c3 :
    SubImageAt (bioImageBytes p256_4core_c3) divsteps2xFullSubr 0#32 0x5e4#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
