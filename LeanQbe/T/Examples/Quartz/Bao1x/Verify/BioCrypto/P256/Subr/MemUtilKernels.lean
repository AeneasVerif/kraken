/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.SafeGcdKernel

/-!
# Shared Relocatable P-256 Constant-Time Memory Utility Kernels
(`P256.Subr.MemUtilKernels`)

Verifies the shared, relocatable pure-RV32IMC P-256 constant-time word-buffer utilities ONCE
over `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) + `Kraken.SeparationMem` (`<= std3`, zero
`sorry`, zero `simp` bombs), with **27** 1-line `by decide` `SubImageAt` certificates into
`ImageDataP256`:

1. **`copy_w` (14 B, all 8 ECDH binaries):** wordwise memory copy (`n ≥ 1` words).
2. **`zero_w` (12 B, 8 ECDH/Verify binaries):** wordwise zero-fill (`n ≥ 1` words).
3. **`cmov_w` (24 B, all 8 ECDH binaries):** constant-time masked word select
   `dst[i] := dst[i] ^^^ ((src[i] ^^^ dst[i]) &&& mask)` (`mask = 0` keeps, `mask = -1` copies).
4. **`is_zero_mask` (24 B, 3 ECDH binaries):** constant-time 8-word all-zero detector
   (`a0 = 0xffffffff#32` iff all 8 words are `0#32`, else `0#32`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

private theorem bv32_ofNat_sub1 {k : Nat} (_ : k + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv32_ofNat_bne_zero {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
  by_cases hk0 : k = 0
  · subst hk0
    decide
  · simp only [hk0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp [BitVec.toNat_ofNat] at this
    omega

private theorem wordsAt_cons (a w : BitVec 32) (ws : List (BitVec 32)) :
    wordsAt a (w :: ws) = (Eq ((UInt32.ofBitVec w).At a) ⋆ wordsAt (a + 4#32) ws) := rfl

@[expose] public section

/-! ## 1. Shared `copy_w` (14 B, all 8 ECDH binaries) -/

/-- Exact 14-byte `copy_w` halfwords shared byte-for-byte across all **8** ECDH binaries. -/
noncomputable def copyWHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x73c 0x74a

/-- Standalone 14-byte `copy_w` image. -/
noncomputable def copyWSubr : ByteArray :=
  bioHalfwordsToBytes copyWHws

/-- Public `CtProfile.bao1x` leakage trace of `copy_w` loop for `n` words. -/
noncomputable def copyWLoopLeak (base srcPtr dstPtr : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    [.fetch base 2, .load srcPtr .W32, .fetch (base + 2#32) 2, .store dstPtr .W32,
     .fetch (base + 4#32) 2, .fetch (base + 6#32) 2, .fetch (base + 8#32) 2,
     .fetch (base + 10#32) 2, .branch (decide (k ≠ 0))] ++
    copyWLoopLeak base (srcPtr + 4#32) (dstPtr + 4#32) k

private theorem copyW_loop_spec {subrBase : BitVec 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + copyWSubr.size ≤ 2 ^ 32) :
    ∀ (k : Nat), k + 1 < 2 ^ 32 → ∀ (srcPtr dstPtr : BitVec 32)
      (src dst : List (BitVec 32)) (d : MachineData 32) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      src.length = k + 1 → dst.length = k + 1 →
      isAligned .W32 srcPtr = true → isAligned .W32 dstPtr = true →
      d.regs.get .a0 = srcPtr → d.regs.get .a1 = dstPtr →
      d.regs.get .a2 = BitVec.ofNat 32 (k + 1) →
      (d.dmem =⋆ wordsAt srcPtr src ⋆ wordsAt dstPtr dst ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x copyWSubr subrBase)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = d.regs.get .sp ∧
          st.ms.data.regs.get .ra = d.regs.get .ra ∧
          (st.ms.data.dmem =⋆ wordsAt srcPtr src ⋆ wordsAt dstPtr src ⋆ R) ∧
          st.leak = tr ++ copyWLoopLeak subrBase srcPtr dstPtr (k + 1) ++
            [.fetch (subrBase + 12#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
        ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz : copyWSubr.size = 14 := by rw [copyWSubr, size_bioHalfwordsToBytes]; decide
  have hd0 : decodeAt copyWSubr 0 = some (2, ⟨.LW .a3 ⟨.a0, .int64 0⟩⟩) :=
    decodeAt_of_hws (hws := copyWHws) (by decide) (by decide)
  have hd2 : decodeAt copyWSubr 2 = some (2, ⟨.SW .a3 ⟨.a1, .int64 0⟩⟩) :=
    decodeAt_of_hws (hws := copyWHws) (by decide) (by decide)
  have hd4 : decodeAluBlock copyWSubr 4 3 =
      some [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
            (2, .ADDI .a2 .a2 (.int64 (-1)))] :=
    decodeAluBlock_of_hws (hws := copyWHws) (off := 4)
      (ops := [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
               (2, .ADDI .a2 .a2 (.int64 (-1)))]) (by decide) (by decide)
  have hd10 : decodeAt copyWSubr 10 = some (2, ⟨.BNE .a2 .x0 (.int64 (-10))⟩) :=
    decodeAt_of_hws (hws := copyWHws) (by decide) (by decide)
  have hd12 : decodeAt copyWSubr 12 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    decodeAt_of_hws (hws := copyWHws) (by decide) (by decide)
  have h10i : (-10 : Int64).toInt = -10 := by decide
  have h0off : (((10 : Nat) : Int) + (-10 : Int64).toInt).toNat = 0 := by rw [h10i]; decide
  intro k
  induction k with
  | zero =>
    intro hk srcPtr dstPtr src dst d R tr hsLen hdLen hsAl hdAl ha0 ha1 ha2 hmem
    rcases src with _ | ⟨s0, _ | _⟩ <;> simp at hsLen
    rcases dst with _ | ⟨d0, _ | _⟩ <;> simp at hdLen
    rcases d with ⟨rf, dm, csrs⟩
    cases rf
    dsimp only [RegFile.get] at ha0 ha1 ha2
    rw [ha0, ha1, ha2]
    rw [wordsAt_cons srcPtr s0 [], wordsAt_cons dstPtr d0 []] at hmem
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := s0) hal hfit
      (by omega) hd0 (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hsAl) ?_
    refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a1) (old := d0) hal hfit
      (by omega) hd2 (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hdAl)
      fun dm1 hdm1 => ?_
    refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
      (2, .ADDI .a2 .a2 (.int64 (-1)))] hal hfit hd4 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    rw [bv32_ofNat_sub1 hk]
    refine reloc_bne_step (off := 10) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -10)
      hal hfit (by omega) hd10 (fun _ => by rw [h10i]; omega) (fun _ => by rw [h10i]; omega)
      (fun _ => by rw [h10i]; omega) ?_
    dsimp only [RegFile.get, RegFile.set]
    refine reloc_ret_step (off := 12) (sz := 2) hal hfit (by omega) hd12 ?_
    refine .done _ ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [wordsAt_cons srcPtr s0 [], wordsAt_cons dstPtr s0 []]
      dsimp only [RegFile.get, RegFile.set] at hdm1
      rw [BitVec.add_zero] at hdm1
      ecancel
    · dsimp only [RegFile.get, RegFile.set]
      simp only [copyWLoopLeak, List.append_assoc, List.cons_append, List.nil_append,
        BitVec.add_zero]
      rfl
  | succ k ih =>
    intro hk srcPtr dstPtr src dst d R tr hsLen hdLen hsAl hdAl ha0 ha1 ha2 hmem
    rcases src with _ | ⟨s0, sRest⟩
    · simp at hsLen
    rcases dst with _ | ⟨d0, dRest⟩
    · simp at hdLen
    rcases d with ⟨rf, dm, csrs⟩
    cases rf
    dsimp only [RegFile.get] at ha0 ha1 ha2
    rw [ha0, ha1, ha2]
    rw [wordsAt_cons srcPtr s0 sRest, wordsAt_cons dstPtr d0 dRest] at hmem
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := s0) hal hfit
      (by omega) hd0 (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hsAl) ?_
    refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a1) (old := d0) hal hfit
      (by omega) hd2 (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hdAl)
      fun dm1 hdm1 => ?_
    refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
      (2, .ADDI .a2 .a2 (.int64 (-1)))] hal hfit hd4 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    rw [bv32_ofNat_sub1 hk]
    refine reloc_bne_step (off := 10) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -10)
      hal hfit (by omega) hd10 (fun _ => by rw [h10i]; omega) (fun _ => by rw [h10i]; omega)
      (fun _ => by rw [h10i]; omega) ?_
    dsimp only [RegFile.get, RegFile.set]
    rw [bv32_ofNat_bne_zero (by omega), h0off]
    simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    rw [h4]
    refine eventually_trans _ _ _ _ (ih (by omega) (srcPtr + 4#32) (dstPtr + 4#32) sRest dRest _
      (Eq ((UInt32.ofBitVec s0).At srcPtr) ⋆ Eq ((UInt32.ofBitVec s0).At dstPtr) ⋆ R) _
      (by simpa using hsLen) (by simpa using hdLen)
      (isAligned32_add_const hsAl 4 (by decide)) (isAligned32_add_const hdAl 4 (by decide))
      rfl rfl rfl (by
        dsimp only [RegFile.get, RegFile.set] at hdm1
        rw [BitVec.add_zero] at hdm1
        ecancel)) ?_
    rintro st ⟨hpc, hsp, hra, hmem', hlk⟩
    refine .done _ ⟨hpc, hsp, hra, ?_, ?_⟩
    · rw [wordsAt_cons srcPtr s0 sRest, wordsAt_cons dstPtr s0 sRest]
      ecancel
    · rw [hlk]
      dsimp only [RegFile.get, RegFile.set]
      simp only [copyWLoopLeak, Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true,
        List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-- **Relocatable CT Correctness of `copy_w` (`copyW_spec`, 8 ECDH binaries):**
copies `n ≥ 1` 32-bit words from `a0=srcPtr` to `a1=dstPtr` with exact secret-independent
`CtProfile.bao1x` leakage. -/
theorem copyW_spec {subrBase srcPtr dstPtr : BitVec 32} {src dst : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + copyWSubr.size ≤ 2 ^ 32)
    (hne : 1 ≤ src.length) (hlt : src.length < 2 ^ 32) (hlen : dst.length = src.length)
    (hsAl : isAligned .W32 srcPtr = true) (hdAl : isAligned .W32 dstPtr = true)
    (ha0 : d.regs.get .a0 = srcPtr) (ha1 : d.regs.get .a1 = dstPtr)
    (ha2 : d.regs.get .a2 = BitVec.ofNat 32 src.length)
    (hmem : d.dmem =⋆ wordsAt srcPtr src ⋆ wordsAt dstPtr dst ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x copyWSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ wordsAt srcPtr src ⋆ wordsAt dstPtr src ⋆ R) ∧
        st.leak = tr ++ copyWLoopLeak subrBase srcPtr dstPtr src.length ++
          [.fetch (subrBase + 12#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, src.length = k + 1 := ⟨src.length - 1, by omega⟩
  rw [hk] at hlt hlen ha2 ⊢
  exact copyW_loop_spec hal hfit k hlt srcPtr dstPtr src dst d R tr hk hlen hsAl hdAl
    ha0 ha1 ha2 hmem

theorem copyW_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) copyWSubr 0#32 0xb20#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem copyW_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) copyWSubr 0#32 0x73c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem copyW_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) copyWSubr 0#32 0x9ec#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem copyW_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) copyWSubr 0#32 0x938#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem copyW_subimage_ecdh_4core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c0) copyWSubr 0#32 0xcfc#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem copyW_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) copyWSubr 0#32 0xc94#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem copyW_subimage_ecdh_4core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c2) copyWSubr 0#32 0xd8c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem copyW_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) copyWSubr 0#32 0xd24#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 2. Shared `zero_w` (12 B, 8 ECDH/Verify binaries) -/

/-- Exact 12-byte `zero_w` halfwords shared byte-for-byte across **8** ECDH/Verify binaries. -/
noncomputable def zeroWHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x764 0x770

/-- Standalone 12-byte `zero_w` image. -/
noncomputable def zeroWSubr : ByteArray :=
  bioHalfwordsToBytes zeroWHws

/-- Public `CtProfile.bao1x` leakage trace of `zero_w` loop for `n` words. -/
noncomputable def zeroWLoopLeak (base dstPtr : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    [.fetch base 4, .store dstPtr .W32, .fetch (base + 4#32) 2, .fetch (base + 6#32) 2,
     .fetch (base + 8#32) 2, .branch (decide (k ≠ 0))] ++
    zeroWLoopLeak base (dstPtr + 4#32) k

private theorem zeroW_loop_spec {subrBase : BitVec 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + zeroWSubr.size ≤ 2 ^ 32) :
    ∀ (k : Nat), k + 1 < 2 ^ 32 → ∀ (dstPtr : BitVec 32)
      (dst : List (BitVec 32)) (d : MachineData 32) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      dst.length = k + 1 → isAligned .W32 dstPtr = true →
      d.regs.get .a0 = dstPtr → d.regs.get .a1 = BitVec.ofNat 32 (k + 1) →
      (d.dmem =⋆ wordsAt dstPtr dst ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x zeroWSubr subrBase)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = d.regs.get .sp ∧
          st.ms.data.regs.get .ra = d.regs.get .ra ∧
          (st.ms.data.dmem =⋆ wordsAt dstPtr (List.replicate (k + 1) 0#32) ⋆ R) ∧
          st.leak = tr ++ zeroWLoopLeak subrBase dstPtr (k + 1) ++
            [.fetch (subrBase + 10#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
        ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz : zeroWSubr.size = 12 := by rw [zeroWSubr, size_bioHalfwordsToBytes]; decide
  have hd0 : decodeAt zeroWSubr 0 = some (4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩) :=
    decodeAt_of_hws (hws := zeroWHws) (by decide) (by decide)
  have hd4 : decodeAluBlock zeroWSubr 4 2 =
      some [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 (-1)))] :=
    decodeAluBlock_of_hws (hws := zeroWHws) (off := 4)
      (ops := [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 (-1)))])
      (by decide) (by decide)
  have hd8 : decodeAt zeroWSubr 8 = some (2, ⟨.BNE .a1 .x0 (.int64 (-8))⟩) :=
    decodeAt_of_hws (hws := zeroWHws) (by decide) (by decide)
  have hd10 : decodeAt zeroWSubr 10 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    decodeAt_of_hws (hws := zeroWHws) (by decide) (by decide)
  have h8i : (-8 : Int64).toInt = -8 := by decide
  have h0off : (((8 : Nat) : Int) + (-8 : Int64).toInt).toNat = 0 := by rw [h8i]; decide
  intro k
  induction k with
  | zero =>
    intro hk dstPtr dst d R tr hdLen hdAl ha0 ha1 hmem
    rcases dst with _ | ⟨d0, _ | _⟩ <;> simp at hdLen
    rcases d with ⟨rf, dm, csrs⟩
    cases rf
    dsimp only [RegFile.get] at ha0 ha1
    rw [ha0, ha1]
    rw [wordsAt_cons dstPtr d0 []] at hmem
    refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .x0) (rs1 := .a0) (old := d0) hal hfit
      (by omega) hd0 (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hdAl) fun dm1 hdm1 => ?_
    refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)),
      (2, .ADDI .a1 .a1 (.int64 (-1)))] hal hfit hd4 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    rw [bv32_ofNat_sub1 hk]
    refine reloc_bne_step (off := 8) (sz := 2) (rs1 := .a1) (rs2 := .x0) (delta := -8)
      hal hfit (by omega) hd8 (fun _ => by rw [h8i]; omega) (fun _ => by rw [h8i]; omega)
      (fun _ => by rw [h8i]; omega) ?_
    dsimp only [RegFile.get]
    refine reloc_ret_step (off := 10) (sz := 2) hal hfit (by omega) hd10 ?_
    refine .done _ ⟨rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only [List.replicate]
      rw [wordsAt_cons dstPtr 0#32 []]
      dsimp only [RegFile.get] at hdm1
      rw [BitVec.add_zero] at hdm1
      ecancel
    · simp only [zeroWLoopLeak, List.append_assoc, List.cons_append, List.nil_append,
        BitVec.add_zero]
      rfl
  | succ k ih =>
    intro hk dstPtr dst d R tr hdLen hdAl ha0 ha1 hmem
    rcases dst with _ | ⟨d0, dRest⟩
    · simp at hdLen
    rcases d with ⟨rf, dm, csrs⟩
    cases rf
    dsimp only [RegFile.get] at ha0 ha1
    rw [ha0, ha1]
    rw [wordsAt_cons dstPtr d0 dRest] at hmem
    refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .x0) (rs1 := .a0) (old := d0) hal hfit
      (by omega) hd0 (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hdAl) fun dm1 hdm1 => ?_
    refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)),
      (2, .ADDI .a1 .a1 (.int64 (-1)))] hal hfit hd4 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    rw [bv32_ofNat_sub1 hk]
    refine reloc_bne_step (off := 8) (sz := 2) (rs1 := .a1) (rs2 := .x0) (delta := -8)
      hal hfit (by omega) hd8 (fun _ => by rw [h8i]; omega) (fun _ => by rw [h8i]; omega)
      (fun _ => by rw [h8i]; omega) ?_
    dsimp only [RegFile.get]
    rw [bv32_ofNat_bne_zero (by omega), h0off]
    simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    rw [h4]
    refine eventually_trans _ _ _ _ (ih (by omega) (dstPtr + 4#32) dRest _
      (Eq ((UInt32.ofBitVec 0#32).At dstPtr) ⋆ R) _ (by simpa using hdLen)
      (isAligned32_add_const hdAl 4 (by decide)) rfl rfl
      (by dsimp only [RegFile.get] at hdm1; rw [BitVec.add_zero] at hdm1; ecancel)) ?_
    rintro st ⟨hpc, hsp, hra, hmem', hlk⟩
    refine .done _ ⟨hpc, hsp, hra, ?_, ?_⟩
    · rw [List.replicate_succ, wordsAt_cons]
      ecancel
    · rw [hlk]
      dsimp only [RegFile.get, RegFile.set]
      simp only [zeroWLoopLeak, Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true,
        List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-- **Relocatable CT Correctness of `zero_w` (`zeroW_spec`, 8 ECDH/Verify binaries):**
zeros `n ≥ 1` 32-bit words at `a0=dstPtr` with exact secret-independent leakage. -/
theorem zeroW_spec {subrBase dstPtr : BitVec 32} {dst : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + zeroWSubr.size ≤ 2 ^ 32)
    (hne : 1 ≤ dst.length) (hlt : dst.length < 2 ^ 32)
    (hdAl : isAligned .W32 dstPtr = true)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = BitVec.ofNat 32 dst.length)
    (hmem : d.dmem =⋆ wordsAt dstPtr dst ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x zeroWSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ wordsAt dstPtr (List.replicate dst.length 0#32) ⋆ R) ∧
        st.leak = tr ++ zeroWLoopLeak subrBase dstPtr dst.length ++
          [.fetch (subrBase + 10#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, dst.length = k + 1 := ⟨dst.length - 1, by omega⟩
  rw [hk] at hlt ha1 ⊢
  exact zeroW_loop_spec hal hfit k hlt dstPtr dst d R tr hk hdAl ha0 ha1 hmem

theorem zeroW_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) zeroWSubr 0#32 0xb48#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem zeroW_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) zeroWSubr 0#32 0x764#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem zeroW_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) zeroWSubr 0#32 0xa14#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem zeroW_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) zeroWSubr 0#32 0x960#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem zeroW_subimage_ecdh_4core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c0) zeroWSubr 0#32 0xd24#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem zeroW_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) zeroWSubr 0#32 0xcbc#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem zeroW_subimage_ecdh_4core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c2) zeroWSubr 0#32 0xdb4#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem zeroW_subimage_verify_1core :
    SubImageAt (bioImageBytes p256_verify_1core) zeroWSubr 0#32 0x512#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 3. Shared Constant-Time `cmov_w` (24 B, all 8 ECDH binaries) -/

/-- Wordwise constant-time masked select: `dst ^^^ ((src ^^^ dst) &&& mask)`. -/
def cmovWords (mask : BitVec 32) : List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | [], _ => []
  | _, [] => []
  | d :: ds, s :: ss => (d ^^^ ((s ^^^ d) &&& mask)) :: cmovWords mask ds ss

theorem cmovWords_zero (dst src : List (BitVec 32)) (h : dst.length = src.length) :
    cmovWords 0#32 dst src = dst := by
  induction dst generalizing src with
  | nil => rfl
  | cons d ds ih =>
    rcases src with _ | ⟨s, ss⟩
    · simp at h
    · simp only [cmovWords, BitVec.and_zero, BitVec.xor_zero]
      exact congrArg (d :: ·) (ih ss (by simpa using h))

theorem cmovWords_allOnes (dst src : List (BitVec 32)) (h : dst.length = src.length) :
    cmovWords 0xffffffff#32 dst src = src := by
  induction dst generalizing src with
  | nil =>
    cases src <;> simp_all [cmovWords]
  | cons d ds ih =>
    rcases src with _ | ⟨s, ss⟩
    · simp at h
    · have h1 : d ^^^ ((s ^^^ d) &&& 0xffffffff#32) = s := by
        change d ^^^ ((s ^^^ d) &&& BitVec.allOnes 32) = s
        rw [BitVec.and_allOnes, BitVec.xor_comm s d, ← BitVec.xor_assoc, BitVec.xor_self,
          BitVec.zero_xor]
      simp only [cmovWords, h1]
      exact congrArg (s :: ·) (ih ss (by simpa using h))

/-- Exact 24-byte `cmov_w` halfwords shared byte-for-byte across all **8** ECDH binaries. -/
noncomputable def cmovWHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x74c 0x764

/-- Standalone 24-byte `cmov_w` image. -/
noncomputable def cmovWSubr : ByteArray :=
  bioHalfwordsToBytes cmovWHws

/-- Public `CtProfile.bao1x` leakage trace of `cmov_w` loop for `n` words (0 secret dependence). -/
noncomputable def cmovWLoopLeak (base dstPtr srcPtr : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    [.fetch base 2, .load dstPtr .W32, .fetch (base + 2#32) 2, .load srcPtr .W32,
     .fetch (base + 4#32) 2, .fetch (base + 6#32) 4, .fetch (base + 10#32) 2,
     .fetch (base + 12#32) 2, .store dstPtr .W32,
     .fetch (base + 14#32) 2, .fetch (base + 16#32) 2, .fetch (base + 18#32) 2,
     .fetch (base + 20#32) 2, .branch (decide (k ≠ 0))] ++
    cmovWLoopLeak base (dstPtr + 4#32) (srcPtr + 4#32) k

private theorem cmovW_loop_spec {subrBase : BitVec 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + cmovWSubr.size ≤ 2 ^ 32) :
    ∀ (k : Nat), k + 1 < 2 ^ 32 → ∀ (dstPtr srcPtr mask : BitVec 32)
      (dst src : List (BitVec 32)) (d : MachineData 32) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      dst.length = k + 1 → src.length = k + 1 →
      isAligned .W32 dstPtr = true → isAligned .W32 srcPtr = true →
      d.regs.get .a0 = dstPtr → d.regs.get .a1 = srcPtr →
      d.regs.get .a2 = BitVec.ofNat 32 (k + 1) → d.regs.get .t0 = mask →
      (d.dmem =⋆ wordsAt dstPtr dst ⋆ wordsAt srcPtr src ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x cmovWSubr subrBase)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = d.regs.get .sp ∧
          st.ms.data.regs.get .ra = d.regs.get .ra ∧
          st.ms.data.regs.get .t0 = mask ∧
          (st.ms.data.dmem =⋆ wordsAt dstPtr (cmovWords mask dst src) ⋆ wordsAt srcPtr src ⋆ R) ∧
          st.leak = tr ++ cmovWLoopLeak subrBase dstPtr srcPtr (k + 1) ++
            [.fetch (subrBase + 22#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
        ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz : cmovWSubr.size = 24 := by rw [cmovWSubr, size_bioHalfwordsToBytes]; decide
  have hd0 : decodeAt cmovWSubr 0 = some (2, ⟨.LW .a3 ⟨.a0, .int64 0⟩⟩) :=
    decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide)
  have hd2 : decodeAt cmovWSubr 2 = some (2, ⟨.LW .a4 ⟨.a1, .int64 0⟩⟩) :=
    decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide)
  have hd4 : decodeAluBlock cmovWSubr 4 3 =
      some [(2, .XOR .a4 .a4 .a3), (4, .AND .a4 .a4 .t0), (2, .XOR .a3 .a3 .a4)] :=
    decodeAluBlock_of_hws (hws := cmovWHws) (off := 4)
      (ops := [(2, .XOR .a4 .a4 .a3), (4, .AND .a4 .a4 .t0), (2, .XOR .a3 .a3 .a4)])
      (by decide) (by decide)
  have hd12 : decodeAt cmovWSubr 12 = some (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩) :=
    decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide)
  have hd14 : decodeAluBlock cmovWSubr 14 3 =
      some [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
            (2, .ADDI .a2 .a2 (.int64 (-1)))] :=
    decodeAluBlock_of_hws (hws := cmovWHws) (off := 14)
      (ops := [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
               (2, .ADDI .a2 .a2 (.int64 (-1)))]) (by decide) (by decide)
  have hd20 : decodeAt cmovWSubr 20 = some (2, ⟨.BNE .a2 .x0 (.int64 (-20))⟩) :=
    decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide)
  have hd22 : decodeAt cmovWSubr 22 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide)
  have h20i : (-20 : Int64).toInt = -20 := by decide
  have h0off : (((20 : Nat) : Int) + (-20 : Int64).toInt).toNat = 0 := by rw [h20i]; decide
  intro k
  induction k with
  | zero =>
    intro hk dstPtr srcPtr mask dst src d R tr hdLen hsLen hdAl hsAl ha0 ha1 ha2 ht0 hmem
    rcases dst with _ | ⟨d0, _ | _⟩ <;> simp at hdLen
    rcases src with _ | ⟨s0, _ | _⟩ <;> simp at hsLen
    rcases d with ⟨rf, dm, csrs⟩
    cases rf
    dsimp only [RegFile.get] at ha0 ha1 ha2 ht0
    rw [ha0, ha1, ha2, ht0]
    rw [wordsAt_cons dstPtr d0 [], wordsAt_cons srcPtr s0 []] at hmem
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := d0) hal hfit
      (by omega) hd0 (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hdAl) ?_
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a1) (v := s0) hal hfit
      (by omega) hd2 (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hsAl) ?_
    refine reloc_aluBlock_step [(2, .XOR .a4 .a4 .a3), (4, .AND .a4 .a4 .t0),
      (2, .XOR .a3 .a3 .a4)] hal hfit hd4 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a0) (old := d0) hal hfit
      (by omega) hd12 (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hdAl)
      fun dm1 hdm1 => ?_
    refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
      (2, .ADDI .a2 .a2 (.int64 (-1)))] hal hfit hd14 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    rw [bv32_ofNat_sub1 hk]
    refine reloc_bne_step (off := 20) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -20)
      hal hfit (by omega) hd20 (fun _ => by rw [h20i]; omega) (fun _ => by rw [h20i]; omega)
      (fun _ => by rw [h20i]; omega) ?_
    dsimp only [RegFile.get, RegFile.set]
    refine reloc_ret_step (off := 22) (sz := 2) hal hfit (by omega) hd22 ?_
    refine .done _ ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only [cmovWords]
      rw [wordsAt_cons dstPtr _ [], wordsAt_cons srcPtr s0 []]
      dsimp only [RegFile.get, RegFile.set] at hdm1
      rw [BitVec.add_zero] at hdm1
      ecancel
    · dsimp only [RegFile.get, RegFile.set]
      simp only [cmovWLoopLeak, List.append_assoc, List.cons_append, List.nil_append,
        BitVec.add_zero]
      rfl
  | succ k ih =>
    intro hk dstPtr srcPtr mask dst src d R tr hdLen hsLen hdAl hsAl ha0 ha1 ha2 ht0 hmem
    rcases dst with _ | ⟨d0, dRest⟩
    · simp at hdLen
    rcases src with _ | ⟨s0, sRest⟩
    · simp at hsLen
    rcases d with ⟨rf, dm, csrs⟩
    cases rf
    dsimp only [RegFile.get] at ha0 ha1 ha2 ht0
    rw [ha0, ha1, ha2, ht0]
    rw [wordsAt_cons dstPtr d0 dRest, wordsAt_cons srcPtr s0 sRest] at hmem
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := d0) hal hfit
      (by omega) hd0 (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hdAl) ?_
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a1) (v := s0) hal hfit
      (by omega) hd2 (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hsAl) ?_
    refine reloc_aluBlock_step [(2, .XOR .a4 .a4 .a3), (4, .AND .a4 .a4 .t0),
      (2, .XOR .a3 .a3 .a4)] hal hfit hd4 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a0) (old := d0) hal hfit
      (by omega) hd12 (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hdAl)
      fun dm1 hdm1 => ?_
    refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
      (2, .ADDI .a2 .a2 (.int64 (-1)))] hal hfit hd14 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    rw [bv32_ofNat_sub1 hk]
    refine reloc_bne_step (off := 20) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -20)
      hal hfit (by omega) hd20 (fun _ => by rw [h20i]; omega) (fun _ => by rw [h20i]; omega)
      (fun _ => by rw [h20i]; omega) ?_
    dsimp only [RegFile.get, RegFile.set]
    rw [bv32_ofNat_bne_zero (by omega), h0off]
    simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    rw [h4]
    refine eventually_trans _ _ _ _ (ih (by omega) (dstPtr + 4#32) (srcPtr + 4#32) mask dRest sRest
      _ (Eq ((UInt32.ofBitVec (d0 ^^^ ((s0 ^^^ d0) &&& mask))).At dstPtr) ⋆
        Eq ((UInt32.ofBitVec s0).At srcPtr) ⋆ R) _
      (by simpa using hdLen) (by simpa using hsLen)
      (isAligned32_add_const hdAl 4 (by decide)) (isAligned32_add_const hsAl 4 (by decide))
      rfl rfl rfl rfl (by
        dsimp only [RegFile.get, RegFile.set] at hdm1
        rw [BitVec.add_zero] at hdm1
        ecancel)) ?_
    rintro st ⟨hpc, hsp, hra, ht0', hmem', hlk⟩
    refine .done _ ⟨hpc, hsp, hra, ht0', ?_, ?_⟩
    · dsimp only [cmovWords]
      rw [wordsAt_cons dstPtr _ (cmovWords mask dRest sRest), wordsAt_cons srcPtr s0 sRest]
      ecancel
    · rw [hlk]
      dsimp only [RegFile.get, RegFile.set]
      simp only [cmovWLoopLeak, Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true,
        List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-- **Relocatable CT Correctness of `cmov_w` (`cmovW_spec`, 8 ECDH binaries):**
masked constant-time word select `dst[i] := dst[i] ^^^ ((src[i] ^^^ dst[i]) &&& mask)` for `n ≥ 1`
words (`mask = 0` keeps `dst`, `mask = -1` copies `src`), zero secret leakage. -/
theorem cmovW_spec {subrBase dstPtr srcPtr mask : BitVec 32} {dst src : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + cmovWSubr.size ≤ 2 ^ 32)
    (hne : 1 ≤ dst.length) (hlt : dst.length < 2 ^ 32) (hlen : src.length = dst.length)
    (hdAl : isAligned .W32 dstPtr = true) (hsAl : isAligned .W32 srcPtr = true)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = srcPtr)
    (ha2 : d.regs.get .a2 = BitVec.ofNat 32 dst.length) (ht0 : d.regs.get .t0 = mask)
    (hmem : d.dmem =⋆ wordsAt dstPtr dst ⋆ wordsAt srcPtr src ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x cmovWSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .t0 = mask ∧
        (st.ms.data.dmem =⋆ wordsAt dstPtr (cmovWords mask dst src) ⋆ wordsAt srcPtr src ⋆ R) ∧
        st.leak = tr ++ cmovWLoopLeak subrBase dstPtr srcPtr dst.length ++
          [.fetch (subrBase + 22#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, dst.length = k + 1 := ⟨dst.length - 1, by omega⟩
  rw [hk] at hlt hlen ha2 ⊢
  exact cmovW_loop_spec hal hfit k hlt dstPtr srcPtr mask dst src d R tr hk hlen hdAl hsAl
    ha0 ha1 ha2 ht0 hmem

theorem cmovW_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) cmovWSubr 0#32 0xb30#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem cmovW_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) cmovWSubr 0#32 0x74c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem cmovW_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) cmovWSubr 0#32 0x9fc#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem cmovW_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) cmovWSubr 0#32 0x948#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem cmovW_subimage_ecdh_4core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c0) cmovWSubr 0#32 0xd0c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem cmovW_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) cmovWSubr 0#32 0xca4#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem cmovW_subimage_ecdh_4core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c2) cmovWSubr 0#32 0xd9c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem cmovW_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) cmovWSubr 0#32 0xd34#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 4. Shared Constant-Time `is_zero_mask` (24 B, 3 ECDH binaries) -/

/-- Exact 24-byte `is_zero_mask` halfwords shared byte-for-byte in `ecdh_3c2`, `ecdh_4c1`,
`ecdh_4c3`. -/
noncomputable def isZeroMaskHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c2 0x96c 0x984

/-- Standalone 24-byte `is_zero_mask` image. -/
noncomputable def isZeroMaskSubr : ByteArray :=
  bioHalfwordsToBytes isZeroMaskHws

/-- Bitwise OR fold of a word list. -/
def orWords : List (BitVec 32) → BitVec 32
  | [] => 0#32
  | w :: ws => ws.foldl (· ||| ·) w

theorem orWords_eq_zero_iff (ws : List (BitVec 32)) :
    orWords ws = 0#32 ↔ ∀ w ∈ ws, w = 0#32 := by
  have hfold : ∀ (xs : List (BitVec 32)) (acc : BitVec 32),
      xs.foldl (· ||| ·) acc = 0#32 ↔ acc = 0#32 ∧ ∀ w ∈ xs, w = 0#32 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih, BitVec.or_eq_zero_iff]
      simp [and_assoc]
  cases ws with
  | nil => simp [orWords]
  | cons w ws =>
    simp [orWords, hfold]

/-- Public `CtProfile.bao1x` leakage trace of `is_zero_mask` loop (`+4..+14`). -/
noncomputable def isZeroMaskLoopLeak (base ptr : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    [.fetch (base + 4#32) 2, .load ptr .W32, .fetch (base + 6#32) 2,
     .fetch (base + 8#32) 2, .fetch (base + 10#32) 2, .fetch (base + 12#32) 2,
     .branch (decide (k ≠ 0))] ++
    isZeroMaskLoopLeak base (ptr + 4#32) k

private theorem isZeroMask_loop_spec {subrBase : BitVec 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + isZeroMaskSubr.size ≤ 2 ^ 32) :
    ∀ (k : Nat), k + 1 < 2 ^ 32 → ∀ (ptr acc : BitVec 32)
      (ws : List (BitVec 32)) (d : MachineData 32) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      ws.length = k + 1 → isAligned .W32 ptr = true →
      d.regs.get .a0 = ptr → d.regs.get .a1 = acc →
      d.regs.get .a2 = BitVec.ofNat 32 (k + 1) →
      (d.dmem =⋆ wordsAt ptr ws ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x isZeroMaskSubr subrBase)
        (fun st =>
          st.ms.pc = pcAt subrBase 14 ∧ st.ms.data.dmem = d.dmem ∧
          st.ms.data.regs.get .a1 = ws.foldl (· ||| ·) acc ∧
          st.ms.data.regs.get .sp = d.regs.get .sp ∧
          st.ms.data.regs.get .ra = d.regs.get .ra ∧
          st.leak = tr ++ isZeroMaskLoopLeak subrBase ptr (k + 1))
        ⟨⟨d, pcAt subrBase 4⟩, tr⟩ := by
  have hsz : isZeroMaskSubr.size = 24 := by rw [isZeroMaskSubr, size_bioHalfwordsToBytes]; decide
  have hd4 : decodeAt isZeroMaskSubr 4 = some (2, ⟨.LW .a3 ⟨.a0, .int64 0⟩⟩) :=
    decodeAt_of_hws (hws := isZeroMaskHws) (by decide) (by decide)
  have hd6 : decodeAluBlock isZeroMaskSubr 6 3 =
      some [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)),
            (2, .ADDI .a2 .a2 (.int64 (-1)))] :=
    decodeAluBlock_of_hws (hws := isZeroMaskHws) (off := 6)
      (ops := [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)),
               (2, .ADDI .a2 .a2 (.int64 (-1)))]) (by decide) (by decide)
  have hd12 : decodeAt isZeroMaskSubr 12 = some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) :=
    decodeAt_of_hws (hws := isZeroMaskHws) (by decide) (by decide)
  have h8i : (-8 : Int64).toInt = -8 := by decide
  have h4off : (((12 : Nat) : Int) + (-8 : Int64).toInt).toNat = 4 := by rw [h8i]; decide
  intro k
  induction k with
  | zero =>
    intro hk ptr acc ws d R tr hwLen hpAl ha0 ha1 ha2 hmem
    rcases ws with _ | ⟨w0, _ | _⟩ <;> simp at hwLen
    rcases d with ⟨rf, dm, csrs⟩
    cases rf
    dsimp only [RegFile.get] at ha0 ha1 ha2
    rw [ha0, ha1, ha2]
    rw [wordsAt_cons ptr w0 []] at hmem
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := w0) hal hfit
      (by omega) hd4 (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hpAl) ?_
    refine reloc_aluBlock_step [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)),
      (2, .ADDI .a2 .a2 (.int64 (-1)))] hal hfit hd6 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    rw [bv32_ofNat_sub1 hk]
    refine reloc_bne_step (off := 12) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -8)
      hal hfit (by omega) hd12 (fun _ => by rw [h8i]; omega) (fun _ => by rw [h8i]; omega)
      (fun _ => by rw [h8i]; omega) ?_
    dsimp only [RegFile.get]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [isZeroMaskLoopLeak, List.append_assoc, List.cons_append, List.nil_append,
      BitVec.add_zero]
    rfl
  | succ k ih =>
    intro hk ptr acc ws d R tr hwLen hpAl ha0 ha1 ha2 hmem
    rcases ws with _ | ⟨w0, wRest⟩
    · simp at hwLen
    rcases d with ⟨rf, dm, csrs⟩
    cases rf
    dsimp only [RegFile.get] at ha0 ha1 ha2
    rw [ha0, ha1, ha2]
    rw [wordsAt_cons ptr w0 wRest] at hmem
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := w0) hal hfit
      (by omega) hd4 (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
      (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hpAl) ?_
    refine reloc_aluBlock_step [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)),
      (2, .ADDI .a2 .a2 (.int64 (-1)))] hal hfit hd6 ?_
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
    rw [bv32_ofNat_sub1 hk]
    refine reloc_bne_step (off := 12) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -8)
      hal hfit (by omega) hd12 (fun _ => by rw [h8i]; omega) (fun _ => by rw [h8i]; omega)
      (fun _ => by rw [h8i]; omega) ?_
    dsimp only [RegFile.get]
    rw [bv32_ofNat_bne_zero (by omega), h4off]
    simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    rw [h4]
    refine eventually_trans _ _ _ _ (ih (by omega) (ptr + 4#32) (acc ||| w0) wRest _
      (Eq ((UInt32.ofBitVec w0).At ptr) ⋆ R) _ (by simpa using hwLen)
      (isAligned32_add_const hpAl 4 (by decide)) rfl rfl rfl (by ecancel)) ?_
    rintro st ⟨hpc, hdm, ha1', hsp, hra, hlk⟩
    refine .done _ ⟨hpc, hdm, ha1', hsp, hra, ?_⟩
    rw [hlk]
    simp only [isZeroMaskLoopLeak, Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true,
      List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

private theorem evalAluOps_isZeroMask_epi (rf : RegFile 32) :
    let rf' := evalAluOps rf [(4, .SLTIU .a0 .a1 (.int64 1)), (4, .SUB .a0 .x0 .a0)]
    rf'.get .a0 = (if rf.get .a1 == 0#32 then 0xffffffff#32 else 0#32) ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  have h1w : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
  have hbit : ∀ v : BitVec 32,
      0#32 - cond (v.ult 1#32) 1#32 0#32 = if v == 0#32 then 0xffffffff#32 else 0#32 := by
    intro v
    by_cases hz : v = 0#32
    · rw [hz]; decide
    · have hult : v.ult 1#32 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
        have hne0 : v.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq h0)
        have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
        omega
      rw [hult]
      simp [hz]
  cases rf
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  rw [h1w]
  exact ⟨hbit _, rfl, rfl⟩

/-- **Relocatable CT Correctness of `is_zero_mask` (`isZeroMask_spec`, 3 ECDH binaries):**
scans an 8-word buffer at `a0` and returns `a0 = 0xffffffff#32` iff all 8 words are `0#32`,
else `0#32`, preserving memory and `sp`/`ra` with zero secret leakage. -/
theorem isZeroMask_spec {subrBase ptr : BitVec 32} {ws : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + isZeroMaskSubr.size ≤ 2 ^ 32)
    (hlen : ws.length = 8) (hpAl : isAligned .W32 ptr = true)
    (ha0 : d.regs.get .a0 = ptr) (hmem : d.dmem =⋆ wordsAt ptr ws ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x isZeroMaskSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = (if orWords ws == 0#32 then 0xffffffff#32 else 0#32) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.leak = tr ++ [.fetch subrBase 2, .fetch (subrBase + 2#32) 2] ++
          isZeroMaskLoopLeak subrBase ptr 8 ++
          [.fetch (subrBase + 14#32) 4, .fetch (subrBase + 18#32) 4,
           .fetch (subrBase + 22#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz : isZeroMaskSubr.size = 24 := by rw [isZeroMaskSubr, size_bioHalfwordsToBytes]; decide
  have hdPro : decodeAluBlock isZeroMaskSubr 0 2 =
      some [(2, .ADDI .a1 .x0 (.int64 0)), (2, .ADDI .a2 .x0 (.int64 8))] :=
    decodeAluBlock_of_hws (hws := isZeroMaskHws) (off := 0)
      (ops := [(2, .ADDI .a1 .x0 (.int64 0)), (2, .ADDI .a2 .x0 (.int64 8))])
      (by decide) (by decide)
  have hdEpi : decodeAluBlock isZeroMaskSubr 14 2 =
      some [(4, .SLTIU .a0 .a1 (.int64 1)), (4, .SUB .a0 .x0 .a0)] :=
    decodeAluBlock_of_hws (hws := isZeroMaskHws) (off := 14)
      (ops := [(4, .SLTIU .a0 .a1 (.int64 1)), (4, .SUB .a0 .x0 .a0)])
      (by decide) (by decide)
  have hdRet : decodeAt isZeroMaskSubr 22 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    decodeAt_of_hws (hws := isZeroMaskHws) (by decide) (by decide)
  rcases d with ⟨rf, dm, csrs⟩
  cases rf
  dsimp only [RegFile.get] at ha0
  rw [ha0]
  refine reloc_aluBlock_step [(2, .ADDI .a1 .x0 (.int64 0)), (2, .ADDI .a2 .x0 (.int64 8))]
    hal hfit hdPro ?_
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
  have h0w : 0#32 + (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h8w : 0#32 + (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (7 + 1) := by decide
  refine eventually_trans _ _ _ _ (isZeroMask_loop_spec hal hfit 7 (by decide) ptr 0#32 ws _ R _
    hlen hpAl rfl h0w h8w hmem) ?_
  rintro ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha1', hsp1, hra1, hlk1⟩
  dsimp only at hpc1 hdm1 ha1' hsp1 hra1 hlk1
  subst hpc1 hdm1 hlk1
  refine reloc_aluBlock_step [(4, .SLTIU .a0 .a1 (.int64 1)), (4, .SUB .a0 .x0 .a0)]
    hal hfit hdEpi ?_
  have h22 : 14 + blockByteSize [(4, .SLTIU .a0 .a1 (.int64 1)), (4, .SUB .a0 .x0 .a0)] = 22 := rfl
  rw [h22]
  refine reloc_ret_step (off := 22) (sz := 2) hal hfit (by omega) hdRet ?_
  have hE := evalAluOps_isZeroMask_epi rf1
  dsimp only at hE
  have horEq : ws.foldl (· ||| ·) 0#32 = orWords ws := by
    cases ws with
    | nil => rfl
    | cons w rest => simp [orWords, BitVec.zero_or]
  refine .done _ ⟨by rw [hE.2.2, hra1]; rfl, rfl,
    by change (evalAluOps rf1 _).get .a0 = _; rw [hE.1, ha1', horEq],
    by change (evalAluOps rf1 _).get .sp = _; rw [hE.2.1, hsp1]; rfl,
    by change (evalAluOps rf1 _).get .ra = _; rw [hE.2.2, hra1]; rfl, ?_⟩
  rw [hE.2.2, hra1]
  dsimp only [aluBlockLeak, RegFile.get]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

theorem isZeroMask_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) isZeroMaskSubr 0#32 0x96c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem isZeroMask_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) isZeroMaskSubr 0#32 0xcc8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem isZeroMask_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) isZeroMaskSubr 0#32 0xd4c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
