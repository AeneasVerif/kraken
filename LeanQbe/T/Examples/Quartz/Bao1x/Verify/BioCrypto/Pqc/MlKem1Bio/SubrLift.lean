/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.CommandSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.All
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# `k4_1bio` Subroutine Constant-Time Proofs & `CoreIoExec` Step Engine (`Pqc.MlKem1Bio.SubrLift`)

Machine-code verification primitives across ALL **12** concrete Baochip-1x 1-BIO ML-KEM binaries
`k4_1bio_{512,768,1024}_c{0..3}` (`MlKem1BioParam × CoreId`):

1. **Direct Reuse of Landed `Pqc/Subr/MlKem/*` Theorems (ALL 12 Binaries):**
   - `k4_1bio_matches_template` (`CodeTemplate (Fin 4)`),
   - `k4_1bio_fnSwarPl_ct` (`subrFnSwarPl`, 32B Plantard SWAR CT),
   - `k4_1bio_dec12E2_ct` (`subrDec12E2`, 36B branchless `dec12_chk` CT),
   - `rodata1BioTable_matches_fips203_nttRoot`, `compress_1bio_exact`, `decompress_exact_range`,
     `swarCbd2Word_exact`, `swarCbd3Word_exact`, `basemul_plantard_equiv_fips203`.
2. **New `BioKrakenKit v2` (`CTByteSem` / `CtProfile.bao1x` + `SeparationMem` + `SubImageAt`):**
   - `subrFoMaskPrep` (12B: `lw x5, 8(x2); sltu x5, x0, x5; sub x8, x0, x5`) — proves exact
     branchless `foDiffFlag` / `foCmovMask` across ALL 12 concrete binaries with full address+PC
     `LeakTrace`.
   - `subrFoCmovStep` (12B: `lw x13, 0(x11); c.lw x14, 32(x11); c.xor; c.and; c.xor`) — proves
     exact branchless FO implicit rejection `foCmovWord foDiff r b` across ALL 12 concrete
     binaries with `SeparationMem` framing and full address+PC `LeakTrace`.
3. **Reusable `BioIsa.Clean` `CoreIoExec` Step Kit (`ImemMatchesImage` + Stack Framing):**
   - Proves `(imemWordsOfImage (k41BioImg p cid)).length ≤ 750 < 756 = 0x0BD0 / 4`, so EVERY
     stack write in `[0x0BD0, 0x1000)` preserves `ImemMatchesImage` across all 12 binaries.
   - Generic 1-step `CoreIoExec` rules for pure RV32E ALU/control, local IMEM `LW`/`SW`,
     compressed `c.mv` BIO IO (`fifoPop`, `fifoPush`, `clkRead`, `evWait`, `evWait_blocked`),
     and `addi x(16+c), x0, 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

@[expose] public section

/-! ## 1. Bridge to Landed `Pqc/Subr/MlKem/*` Across ALL 12 `k4_1bio` Binaries -/

/-- Maps `MlKem1BioParam` to `Pqc.Subr.MlKem.MlKemParam`. -/
def MlKem1BioParam.toSubr : MlKem1BioParam → MlKemParam
  | .k512  => .k512
  | .k768  => .k768
  | .k1024 => .k1024

theorem k41BioImg_eq_subr (p : MlKem1BioParam) (cid : CoreId) :
    k41BioImg p cid = k4_1bio_img p.toSubr cid := by
  cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl

/-- All 12 `k4_1bio` binaries match the landed parameterized `k4_1bio_template`. -/
theorem k41Bio_matches_template (p : MlKem1BioParam) (cid : CoreId) :
    CodeMatchesTemplate (bioCryptoImageBytes (k41BioImg p cid)) 0#32 0#32
      (k4_1bio_template p.toSubr) cid := by
  rw [k41BioImg_eq_subr]
  exact k4_1bio_matches_template p.toSubr cid

/-- Landed `fn_swar_pl` (32B @ `0x002c`) full `ByteIsConstantTimeAt` (`CtProfile.bao1x`)
across all 12 concrete `k4_1bio` binaries. -/
theorem k41Bio_fnSwarPl_subimage (p : MlKem1BioParam) (cid : CoreId) :
    SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subrFnSwarPl 0#32 0x002c#32 := by
  rw [k41BioImg_eq_subr]
  exact (k4_1bio_shared_subimages p.toSubr cid).1

/-- Landed `dec12_chk` `.Ld12_e2` (36B @ `(k41BioLayout p).d12E2Pc`) `SubImageAt` across all 12
concrete `k4_1bio` binaries. -/
theorem k41Bio_dec12E2_subimage (p : MlKem1BioParam) (cid : CoreId) :
    SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subrDec12E2 0#32
      (k41BioLayout p).d12E2Pc := by
  rw [k41BioImg_eq_subr]
  have h := (k4_1bio_shared_subimages p.toSubr cid).2
  cases p <;> exact h

/-! ## 2. New `BioKrakenKit v2` Constant-Time FO Kernels Across ALL 12 Binaries -/

/-- Exact 12-byte FO mask-prep kernel (`lw x5, 8(x2); sltu x5, x0, x5; sub x8, x0, x5`)
appearing verbatim at `(k41BioLayout p).doFoCtrlPc + 0x10#32` in ALL 12 `k4_1bio` binaries. -/
def subrFoMaskPrep : ByteArray :=
  ByteArray.mk #[0x83, 0x22, 0x81, 0x00, 0xb3, 0x32, 0x50, 0x00, 0x33, 0x04, 0x50, 0x40]

/-- Exact 12-byte FO implicit-rejection CMOV inner step (`lw x13, 0(x11); c.lw x14, 32(x11);
c.xor x13, x14; c.and x13, x8; c.xor x13, x14`) appearing verbatim at
`(k41BioLayout p).doFoCtrlPc + 0x30#32` in ALL 12 `k4_1bio` binaries. -/
def subrFoCmovStep : ByteArray :=
  ByteArray.mk #[0x83, 0xa6, 0x05, 0x00, 0x98, 0x51, 0xb9, 0x8e, 0xe1, 0x8e, 0xb9, 0x8e]

/-- Both `subrFoMaskPrep` and `subrFoCmovStep` sit verbatim inside ALL 12 concrete `k4_1bio`
binaries (`SubImageAt`). -/
theorem k41Bio_fo_subimages (p : MlKem1BioParam) (cid : CoreId) :
    SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subrFoMaskPrep 0#32
      ((k41BioLayout p).doFoCtrlPc + 0x10#32) ∧
    SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subrFoCmovStep 0#32
      ((k41BioLayout p).doFoCtrlPc + 0x30#32) := by
  refine ⟨subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_⟩ <;>
    (cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)

/-- Public address+PC leakage trace of `subrFoMaskPrep` at `(baseAddr, sp)`. -/
def foMaskPrepLeak (baseAddr sp : BitVec 32) : LeakTrace 32 :=
  [ .fetch baseAddr 4, .load (sp + 8#32) .W32,
    .fetch (baseAddr + 4#32) 4, .fetch (baseAddr + 8#32) 4 ]

/-- Public address+PC leakage trace of `subrFoCmovStep` at `(baseAddr, ptr)`. -/
def foCmovStepLeak (baseAddr ptr : BitVec 32) : LeakTrace 32 :=
  [ .fetch baseAddr 4, .load ptr .W32,
    .fetch (baseAddr + 4#32) 2, .load (ptr + 32#32) .W32,
    .fetch (baseAddr + 6#32) 2, .fetch (baseAddr + 8#32) 2, .fetch (baseAddr + 10#32) 2 ]

private theorem pc64_sw32 (a : BitVec 32) : (pc64 a).toBitVec.setWidth 32 = a := by
  unfold pc64
  wnf_omega

private theorem pc64_step (baseAddr : BitVec 32) (k sz : Nat) :
    Int64.ofBitVec (((pc64 (baseAddr + BitVec.ofNat 32 k)).toBitVec.setWidth 32 +
      BitVec.ofNat 32 sz).zeroExtend 64) =
    pc64 (baseAddr + BitVec.ofNat 32 (k + sz)) := by
  rw [pc64_sw32, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

private theorem sltu_zero_eq_foDiffFlag (v : BitVec 32) :
    (if (0#32 : BitVec 32) < v then (1#32 : BitVec 32) else 0#32) = foDiffFlag v := by
  unfold foDiffFlag
  by_cases h : v = 0#32
  · subst h
    decide
  · have hpos : (0#32 : BitVec 32) < v := by
      rw [BitVec.lt_def]
      have hne : v.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
      simp only [BitVec.toNat_ofNat]
      omega
    have hbeq : (v == 0#32) = false := beq_false_of_ne h
    simp [hpos, hbeq]

private theorem sub_foDiffFlag_eq_mask (v : BitVec 32) :
    (0#32 : BitVec 32) - foDiffFlag v = foCmovMask v := rfl

private theorem not_pcInImage_add12 (baseAddr : BitVec 32)
    (hfit : baseAddr.toNat + 12 < 2 ^ 32) :
    ¬pcInImage baseAddr 12 (pc64 (baseAddr + 12#32)) := by
  intro hin
  unfold pcInImage pc64 at hin
  have hadd : (baseAddr + 12#32).toNat = baseAddr.toNat + 12 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  have hto : (Int64.ofBitVec (BitVec.zeroExtend 64 (baseAddr + 12#32))).toUInt64.toNat =
      baseAddr.toNat + 12 := by
    change (BitVec.setWidth 64 (baseAddr + 12#32)).toNat = baseAddr.toNat + 12
    rw [BitVec.toNat_setWidth, hadd, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fetchDecode_sub12 (subr : ByteArray) {baseAddr : BitVec 32} (off : Nat)
    (res : Option (Nat × Instr)) (hsz : subr.size = 12) (hal : baseAddr.toNat % 2 = 0)
    (hfit : baseAddr.toNat + 12 < 2 ^ 32) (hoff : off < 12)
    (heq : fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off) = res) :
    fetchDecode Config.rv32imc subr baseAddr (pc64 (baseAddr + BitVec.ofNat 32 off)) = res := by
  have hle : baseAddr.toNat + subr.size ≤ 2 ^ 32 := by omega
  have hlt : off < subr.size := by omega
  rw [fetchDecode_reloc (subr := subr) hal hle hlt, heq]

/-- **Relocatable `ByteHasPubLeakAt` for `subrFoMaskPrep` (`CtProfile.bao1x`):**
Loads secret `foDiff` from `sp + 8`, computes `t0 := foDiffFlag foDiff` (`0` or `1`) and
`s0 := foCmovMask foDiff` (`0` or `0xFFFFFFFF`) with ZERO secret-dependent branches or addresses! -/
theorem subrFoMaskPrep_hasPubLeak (baseAddr : BitVec 32)
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + 12 < 2 ^ 32) :
    ByteHasPubLeakAt Config.rv32imc CtProfile.bao1x subrFoMaskPrep baseAddr
      (fun _ : BitVec 32 => pc64 (baseAddr + 12#32))
      (fun (sp : BitVec 32) (sec : UInt32 × (Mem 32 → Prop) × MachineData 32) =>
        ⟨{ sec.2.2 with regs := sec.2.2.regs.set .sp sp }, pc64 baseAddr⟩)
      (fun sp sec =>
        isAligned .W32 (sp + 8#32) = true ∧ (sec.2.2.dmem =⋆ Eq (sec.1.At (sp + 8#32)) ⋆ sec.2.1))
      (fun sp sec ms' =>
        let foDiff : BitVec 32 := sec.1.toBitVec
        ms'.data.regs.get .sp = sp ∧
        ms'.data.regs.get .t0 = foDiffFlag foDiff ∧
        ms'.data.regs.get .s0 = foCmovMask foDiff ∧
        (ms'.data.dmem =⋆ Eq (sec.1.At (sp + 8#32)) ⋆ sec.2.1))
      (fun sp => foMaskPrepLeak baseAddr sp) := by
  have hfd0 : fetchDecode Config.rv32imc subrFoMaskPrep baseAddr (pc64 baseAddr) =
      some (4, ⟨.LW .t0 ⟨.sp, 8⟩⟩) := by
    rw [show pc64 baseAddr = pc64 (baseAddr + BitVec.ofNat 32 0) by simp [pc64]]
    exact fetchDecode_sub12 subrFoMaskPrep 0 _ rfl hal hfit (by decide) (by decide)
  have hfd4 := fetchDecode_sub12 subrFoMaskPrep 4
    (some (4, ⟨.SLTU .t0 .x0 .t0⟩)) rfl hal hfit (by decide) (by decide)
  have hfd8 := fetchDecode_sub12 subrFoMaskPrep 8
    (some (4, ⟨.SUB .s0 .x0 .t0⟩)) rfl hal hfit (by decide) (by decide)
  refine ByteHasPubLeakAt.of_nil (fun _ => not_pcInImage_add12 baseAddr hfit)
    fun sp ⟨foW, R, s⟩ ⟨halSp, hmem⟩ => ?_
  dsimp only at hmem ⊢
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  refine byteStepCT_fetch_step hfd0 ?_
  kstep_bct_norm
  have hadd8 : sp + (8 : Int64).toBitVec.setWidth 32 = sp + 8#32 := rfl
  have hmemD : (MachineData.mk
      { X1 := x1, X2 := sp, X3 := x3, X4 := x4, X5 := x5, X6 := x6, X7 := x7, X8 := x8,
        X9 := x9, X10 := x10, X11 := x11, X12 := x12, X13 := x13, X14 := x14, X15 := x15,
        X16 := x16, X17 := x17, X18 := x18, X19 := x19, X20 := x20, X21 := x21, X22 := x22,
        X23 := x23, X24 := x24, X25 := x25, X26 := x26, X27 := x27, X28 := x28, X29 := x29,
        X30 := x30, X31 := x31 } dm csrs).dmem =⋆ Eq (foW.At (sp + 8#32)) ⋆ R := hmem
  rw [hadd8, load_all_u32_sep (v := foW) hmemD halSp]
  kstep_bct_norm
  have hpc0 : pc64 baseAddr = pc64 (baseAddr + BitVec.ofNat 32 0) := by simp [pc64]
  rw [hpc0, pc64_step]
  simp only [Nat.zero_add]
  refine byteStepCT_fetch_step hfd4 ?_
  kstep_bct_norm
  rw [pc64_step]
  simp only [Nat.reduceAdd]
  refine byteStepCT_fetch_step hfd8 ?_
  kstep_bct_norm
  rw [pc64_step]
  simp only [Nat.reduceAdd]
  have hse : foW.toBitVec.signExtend 32 = foW.toBitVec := BitVec.signExtend_eq _
  have hflg : (if (0#32 : BitVec 32).ult (foW.toBitVec.signExtend 32) = true
      then (1#32 : BitVec 32) else 0#32) = foDiffFlag foW.toBitVec := by
    rw [hse]
    have hult : (0#32 : BitVec 32).ult foW.toBitVec = true ↔ (0#32 : BitVec 32) < foW.toBitVec :=
      BitVec.ult_iff_lt
    simp only [hult]
    exact sltu_zero_eq_foDiffFlag foW.toBitVec
  refine .done _ ⟨rfl, ⟨rfl, hflg, ?_, hmem⟩, ?_⟩
  · change (0#32 : BitVec 32) -
      (if (0#32 : BitVec 32).ult (foW.toBitVec.signExtend 32) = true then 1#32 else 0#32) =
      foCmovMask foW.toBitVec
    rw [hflg]
    rfl
  simp only [foMaskPrepLeak, pc64_sw32, BitVec.add_zero]

/-- **Relocatable `ByteHasPubLeakAt` for `subrFoCmovStep` (`CtProfile.bao1x`):**
Reads `r = [ptr]` and `b = [ptr + 32]` under `SeparationMem` and branchlessly computes
`a3 := foCmovWord foDiff r b` (`= b` if `foDiff = 0` else `r`) with ZERO secret-dependent
branches or memory addresses! -/
theorem subrFoCmovStep_hasPubLeak (baseAddr : BitVec 32)
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + 12 < 2 ^ 32) :
    ByteHasPubLeakAt Config.rv32imc CtProfile.bao1x subrFoCmovStep baseAddr
      (fun _ : BitVec 32 => pc64 (baseAddr + 12#32))
      (fun (ptr : BitVec 32)
          (sec : BitVec 32 × UInt32 × UInt32 × (Mem 32 → Prop) × MachineData 32) =>
        let (foDiff, _, _, _, s) := sec
        ⟨{ s with regs := (s.regs.set .a1 ptr).set .s0 (foCmovMask foDiff) }, pc64 baseAddr⟩)
      (fun ptr sec =>
        let (_, rW, bW, R, s) := sec
        isAligned .W32 ptr = true ∧ isAligned .W32 (ptr + 32#32) = true ∧
        (s.dmem =⋆ Eq (rW.At ptr) ⋆ (Eq (bW.At (ptr + 32#32)) ⋆ R)))
      (fun ptr sec ms' =>
        let (foDiff, rW, bW, R, _) := sec
        ms'.data.regs.get .a1 = ptr ∧
        ms'.data.regs.get .s0 = foCmovMask foDiff ∧
        ms'.data.regs.get .a3 = foCmovWord foDiff rW.toBitVec bW.toBitVec ∧
        ms'.data.regs.get .a3 = (if foDiff = 0#32 then bW.toBitVec else rW.toBitVec) ∧
        (ms'.data.dmem =⋆ Eq (rW.At ptr) ⋆ (Eq (bW.At (ptr + 32#32)) ⋆ R)))
      (fun ptr => foCmovStepLeak baseAddr ptr) := by
  have hfd0 : fetchDecode Config.rv32imc subrFoCmovStep baseAddr (pc64 baseAddr) =
      some (4, ⟨.LW .a3 ⟨.a1, 0⟩⟩) := by
    rw [show pc64 baseAddr = pc64 (baseAddr + BitVec.ofNat 32 0) by simp [pc64]]
    exact fetchDecode_sub12 subrFoCmovStep 0 _ rfl hal hfit (by decide) (by decide)
  have hfd4 := fetchDecode_sub12 subrFoCmovStep 4
    (some (2, ⟨.LW .a4 ⟨.a1, 32⟩⟩)) rfl hal hfit (by decide) (by decide)
  have hfd6 := fetchDecode_sub12 subrFoCmovStep 6
    (some (2, ⟨.XOR .a3 .a3 .a4⟩)) rfl hal hfit (by decide) (by decide)
  have hfd8 := fetchDecode_sub12 subrFoCmovStep 8
    (some (2, ⟨.AND .a3 .a3 .s0⟩)) rfl hal hfit (by decide) (by decide)
  have hfd10 := fetchDecode_sub12 subrFoCmovStep 10
    (some (2, ⟨.XOR .a3 .a3 .a4⟩)) rfl hal hfit (by decide) (by decide)
  refine ByteHasPubLeakAt.of_nil (fun _ => not_pcInImage_add12 baseAddr hfit)
    fun ptr ⟨foDiff, rW, bW, R, s⟩ ⟨hal0, hal32, hmem⟩ => ?_
  dsimp only at hmem ⊢
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  refine byteStepCT_fetch_step hfd0 ?_
  kstep_bct_norm
  have hadd0 : ptr + (0 : Int64).toBitVec.setWidth 32 = ptr := BitVec.add_zero ptr
  have hmemD0 : (MachineData.mk
      { X1 := x1, X2 := x2, X3 := x3, X4 := x4, X5 := x5, X6 := x6, X7 := x7,
        X8 := foCmovMask foDiff, X9 := x9, X10 := x10, X11 := ptr, X12 := x12, X13 := x13,
        X14 := x14, X15 := x15, X16 := x16, X17 := x17, X18 := x18, X19 := x19, X20 := x20,
        X21 := x21, X22 := x22, X23 := x23, X24 := x24, X25 := x25, X26 := x26, X27 := x27,
        X28 := x28, X29 := x29, X30 := x30, X31 := x31 } dm csrs).dmem =⋆
      Eq (rW.At ptr) ⋆ (Eq (bW.At (ptr + 32#32)) ⋆ R) := hmem
  rw [hadd0, load_all_u32_sep (v := rW) hmemD0 hal0]
  kstep_bct_norm
  have hpc0 : pc64 baseAddr = pc64 (baseAddr + BitVec.ofNat 32 0) := by simp [pc64]
  rw [hpc0, pc64_step]
  simp only [Nat.zero_add]
  refine byteStepCT_fetch_step hfd4 ?_
  kstep_bct_norm
  have hadd32 : ptr + (32 : Int64).toBitVec.setWidth 32 = ptr + 32#32 := rfl
  rw [hadd32]
  have hmemB : (MachineData.mk
      { X1 := x1, X2 := x2, X3 := x3, X4 := x4, X5 := x5, X6 := x6, X7 := x7,
        X8 := foCmovMask foDiff, X9 := x9, X10 := x10, X11 := ptr, X12 := x12,
        X13 := rW.toBitVec.signExtend 32, X14 := x14, X15 := x15, X16 := x16, X17 := x17,
        X18 := x18, X19 := x19, X20 := x20, X21 := x21, X22 := x22, X23 := x23, X24 := x24,
        X25 := x25, X26 := x26, X27 := x27, X28 := x28, X29 := x29, X30 := x30,
        X31 := x31 } dm csrs).dmem =⋆ Eq (bW.At (ptr + 32#32)) ⋆ (Eq (rW.At ptr) ⋆ R) := by
    have hsw : (Eq (rW.At ptr) ⋆ (Eq (bW.At (ptr + 32#32)) ⋆ R)) =
        (Eq (bW.At (ptr + 32#32)) ⋆ (Eq (rW.At ptr) ⋆ R)) := by
      ac_rfl
    change (Eq (rW.At ptr) ⋆ (Eq (bW.At (ptr + 32#32)) ⋆ R)) dm at hmem
    rwa [hsw] at hmem
  rw [load_all_u32_sep (v := bW) hmemB hal32]
  kstep_bct_norm
  rw [pc64_step]
  simp only [Nat.reduceAdd]
  refine byteStepCT_fetch_step hfd6 ?_
  kstep_bct_norm
  rw [pc64_step]
  simp only [Nat.reduceAdd]
  refine byteStepCT_fetch_step hfd8 ?_
  kstep_bct_norm
  rw [pc64_step]
  simp only [Nat.reduceAdd]
  refine byteStepCT_fetch_step hfd10 ?_
  kstep_bct_norm
  rw [pc64_step]
  simp only [Nat.reduceAdd]
  refine .done _ ⟨rfl, ⟨rfl, rfl, ?_, ?_, hmem⟩, ?_⟩
  · simp [foCmovWord]
  · simp [← foCmovWord_eq_ite, foCmovWord]
  · simp only [foCmovStepLeak, pc64_sw32, BitVec.add_zero]

/-- **Relocation Corollary (`fo_cmov` across ALL 12 `k4_1bio` binaries, `CtProfile.bao1x`):**
Transfers BOTH `subrFoMaskPrep_hasPubLeak` and `subrFoCmovStep_hasPubLeak` into EVERY concrete
`k4_1bio_{512,768,1024}_c{0..3}` binary via `eventually_byteStepCT_subimage`, proving exact
secret-independent `LeakTrace` execution on the full concrete binary `bioCryptoImageBytes`! -/
theorem k41Bio_foCmov_ct_all12 (p : MlKem1BioParam) (cid : CoreId) :
    let img := bioCryptoImageBytes (k41BioImg p cid)
    let prepBase := (k41BioLayout p).doFoCtrlPc + 0x10#32
    let stepBase := (k41BioLayout p).doFoCtrlPc + 0x30#32
    (∀ (sp : BitVec 32) (foW : UInt32) (R : Mem 32 → Prop) (s : MachineData 32)
        (k₀ : LeakTrace 32),
      isAligned .W32 (sp + 8#32) = true →
      (s.dmem =⋆ Eq (foW.At (sp + 8#32)) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
        (fun st => st.ms.pc = pc64 (prepBase + 12#32) ∧
          st.ms.data.regs.get .sp = sp ∧
          st.ms.data.regs.get .t0 = foDiffFlag foW.toBitVec ∧
          st.ms.data.regs.get .s0 = foCmovMask foW.toBitVec ∧
          (st.ms.data.dmem =⋆ Eq (foW.At (sp + 8#32)) ⋆ R) ∧
          st.leak = k₀ ++ foMaskPrepLeak prepBase sp)
        ⟨⟨{ s with regs := s.regs.set .sp sp }, pc64 prepBase⟩, k₀⟩) ∧
    (∀ (ptr foDiff : BitVec 32) (rW bW : UInt32) (R : Mem 32 → Prop) (s : MachineData 32)
        (k₀ : LeakTrace 32),
      isAligned .W32 ptr = true → isAligned .W32 (ptr + 32#32) = true →
      (s.dmem =⋆ Eq (rW.At ptr) ⋆ (Eq (bW.At (ptr + 32#32)) ⋆ R)) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
        (fun st => st.ms.pc = pc64 (stepBase + 12#32) ∧
          st.ms.data.regs.get .a1 = ptr ∧
          st.ms.data.regs.get .s0 = foCmovMask foDiff ∧
          st.ms.data.regs.get .a3 = foCmovWord foDiff rW.toBitVec bW.toBitVec ∧
          st.ms.data.regs.get .a3 = (if foDiff = 0#32 then bW.toBitVec else rW.toBitVec) ∧
          (st.ms.data.dmem =⋆ Eq (rW.At ptr) ⋆ (Eq (bW.At (ptr + 32#32)) ⋆ R)) ∧
          st.leak = k₀ ++ foCmovStepLeak stepBase ptr)
        ⟨⟨{ s with regs := (s.regs.set .a1 ptr).set .s0 (foCmovMask foDiff) },
          pc64 stepBase⟩, k₀⟩) := by
  intro img prepBase stepBase
  have ⟨hsubP, hsubS⟩ := k41Bio_fo_subimages p cid
  have halP : prepBase.toNat % 2 = 0 := by cases p <;> decide
  have hfitP : prepBase.toNat + 12 < 2 ^ 32 := by cases p <;> decide
  have halS : stepBase.toNat % 2 = 0 := by cases p <;> decide
  have hfitS : stepBase.toNat + 12 < 2 ^ 32 := by cases p <;> decide
  have hpubP := (subrFoMaskPrep_hasPubLeak prepBase halP hfitP).2
  have hpubS := (subrFoCmovStep_hasPubLeak stepBase halS hfitS).2
  have hmono : ∀ {α : Type} {step : α → (α → Prop) → Prop} {P Q : α → Prop} {x : α},
      (∀ a, P a → Q a) → Eventually step P x → Eventually step Q x := by
    intro α step P Q x hPQ hev
    induction hev with
    | done a hp => exact .done a (hPQ a hp)
    | step a _ hst _ ih => exact .step a _ hst ih
  refine ⟨fun sp foW R s k₀ hal hmem => ?_, fun ptr foDiff rW bW R s k₀ hal0 hal32 hmem => ?_⟩
  · have h := eventually_byteStepCT_subimage hsubP (hpubP sp (foW, R, s) k₀ ⟨hal, hmem⟩)
    exact hmono (fun _ ⟨hpc, ⟨h1, h2, h3, h4⟩, hlk⟩ => ⟨hpc, h1, h2, h3, h4, hlk⟩) h
  · have h := eventually_byteStepCT_subimage hsubS
      (hpubS ptr (foDiff, rW, bW, R, s) k₀ ⟨hal0, hal32, hmem⟩)
    exact hmono
      (fun _ ⟨hpc, ⟨h1, h2, h3, h4, h5⟩, hlk⟩ => ⟨hpc, h1, h2, h3, h4, h5, hlk⟩) h

/-! ## 3. Reusable `BioIsa.Clean` `CoreIoExec` Step Engine & `ImemMatchesImage` Framing -/

private def listLenSum {α : Type} : List (List α) → Nat
  | [] => 0
  | c :: cs => c.length + listLenSum cs

private theorem flatten_length_eq_sum {α : Type} (xs : List (List α)) :
    xs.flatten.length = listLenSum xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [listLenSum, ih]

private def regHalfLen : BioTextRegion → Nat
  | .exec cs => listLenSum cs
  | .haltTrap n => n
  | .inlinePool ws => 2 * ws.length

private def regsHalfLen : List BioTextRegion → Nat
  | [] => 0
  | r :: rs => regHalfLen r + regsHalfLen rs

private theorem textHalfwords_len_eq (rs : List BioTextRegion) :
    (regionsToHalfwords rs).length = regsHalfLen rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [regionsToHalfwords, List.map_cons, List.flatten_cons, List.length_append,
      regsHalfLen] at ih ⊢
    rw [ih]
    cases r with
    | exec cs => exact congrArg (· + _) (flatten_length_eq_sum cs)
    | haltTrap n => simp [BioTextRegion.toHalfwords, regHalfLen]
    | inlinePool ws =>
      have h2 : (ws.map word32ToHalfwords).flatten.length = 2 * ws.length := by
        induction ws with
        | nil => rfl
        | cons _ _ ihw =>
          simp [word32ToHalfwords, ihw]
          omega
      simp [BioTextRegion.toHalfwords, regHalfLen, h2]

/-- Every `k4_1bio` binary has at most `750` 32-bit IMEM words (`3,000` bytes), strictly below
the 1,072-byte stack base word index `0x0BD0 / 4 = 756`. -/
theorem k41Bio_imemWords_length (p : MlKem1BioParam) (cid : CoreId) :
    (imemWordsOfImage (k41BioImg p cid)).length = (k41BioLayout p).imgBytes / 4 := by
  simp only [imemWordsOfImage, List.length_append, packHalfwordsToWords32_length,
    BioCryptoImage.textHalfwords, BioCryptoImage.rodataWords, textHalfwords_len_eq,
    flatten_length_eq_sum]
  cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem k41Bio_imemWords_lt_sp (p : MlKem1BioParam) (cid : CoreId) :
    (imemWordsOfImage (k41BioImg p cid)).length < 756 := by
  rw [k41Bio_imemWords_length]
  cases p <;> decide

/-- Writing any stack word `widx ∈ [756, 1024)` (`[0x0BD0, 0x1000)`) preserves
`ImemMatchesImage im (k41BioImg p cid)` across ALL 12 concrete binaries! -/
theorem imemMatchesImage_writeWord_stack {p : MlKem1BioParam} {cid : CoreId} {im : Imem}
    (h : ImemMatchesImage im (k41BioImg p cid)) {widx : Nat} (hlo : 756 ≤ widx) (hhi : widx < 1024)
    (v : BitVec 32) :
    ImemMatchesImage (im.writeWord (BitVec.ofNat 10 widx) v) (k41BioImg p cid) := by
  intro i hi
  have hlt := k41Bio_imemWords_lt_sp p cid
  have hne : BitVec.ofNat 10 widx ≠ BitVec.ofNat 10 i := by
    intro heq
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hn
    omega
  rw [WordMem.readWord_writeWord_ne _ hne v]
  exact h i hi

/-- Reading an aligned local IMEM word at `4 * idx` (`idx < 1024`). -/
theorem bioReadWord32_local_idx (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have h1 : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 idx := by
    wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  simp only [beq_self_eq_true, ↓reduceIte, h1]

/-! ### Core `BioIsa.Clean` 1-Step `CoreIoExec` Primitives -/

/-- Decoded `NoGpioAccess` checker. -/
def decodedNoGpio1Bio (d : DecodedBioInstr) : Bool :=
  decide (d.raddr1 ≠ .x21) && decide (d.raddr2 ≠ .x21) &&
  match d.rd with
  | none => true
  | some rd =>
    decide (rd ≠ .x21) && decide (rd ≠ .x22) && decide (rd ≠ .x23) &&
    decide (rd ≠ .x24) && decide (rd ≠ .x25)

theorem noGpioAccess_of_decoded1Bio {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : decodedNoGpio1Bio d = true) : NoGpioAccess cid c sh := by
  unfold NoGpioAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  unfold decodedNoGpio1Bio at hng
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hng
  refine ⟨Or.inl ⟨hng.1.1, hng.1.2⟩, ?_⟩
  cases hrd : d.rd with
  | none => trivial
  | some rd =>
    have h2 := hng.2
    rw [hrd] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩

private theorem reg_beq_false {r₁ r₂ : Reg} (h : r₁ ≠ r₂) : (r₁ == r₂) = false := by
  cases r₁ <;> cases r₂ <;> first | rfl | exact absurd rfl h

private theorem reg_lt16_fifoBit1 (r : Reg) (hr : r.toNat < 16) : fifoMaskOfReg r = 0#4 := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_ne_x30_1 (r : Reg) (hr : r.toNat < 16) : (r == .x30) = false := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_checkWrite1 (sh : BioSharedState) (e : BioCoreEnv) (r : Reg)
    (hr : r.toNat < 16) : checkWriteBlock sh e r = none := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_applyDeviceWrite1 (c : BioCoreState) (sh : BioSharedState) (r : Reg)
    (h0 : r ≠ .x0) (hr : r.toNat < 16) (v : BitVec 32) :
    applyDeviceWrite c sh r v = ({ c with regs := c.regs.set r v }, sh) := by
  cases r with
  | x0 => exact absurd rfl h0
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem checkArchReadBlock_none1 {c : BioCoreState} {sh : BioSharedState} {op : Operation}
    (hfm : archFifoRdMask op = 0#4) (hev : archEventRd op = false) :
    checkArchReadBlock c sh op = none := by
  unfold checkArchReadBlock
  rw [hfm, hev]
  rfl

private theorem popMaskedFifos_zero1 {sh : BioSharedState} {op : Operation}
    (hfm : archFifoRdMask op = 0#4) : popMaskedFifos sh (archFifoRdMask op) = sh := by
  rw [hfm]
  cases sh
  rfl

private theorem pc_next_back1 (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec
      ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  wnf_omega

private theorem pc_jal_back1 (pc : BitVec 32) (imm : Int64) :
    BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32
          (Int64.ofBitVec (BitVec.zeroExtend 64 (pc &&& ~~~1#32)) + imm).toBitVec
          &&& ~~~1#32))).toBitVec &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
  rw [Int64.toBitVec_ofBitVec, Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
  wnf_bv

private theorem mem_loadInt_empty1 (addr : BitVec 32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
  simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEff_reqR (cid : CoreId) (sh : BioSharedState)
    (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid sh (Kraken.require_access .require_read_access a b ok) =
      evalBioEffects cid sh (ok ()) := by
  dsimp only [Kraken.require_access]
  split <;> rfl

private theorem evalBioEff_reqW (cid : CoreId) (sh : BioSharedState)
    (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid sh (Kraken.require_access .require_write_access a b ok) =
      evalBioEffects cid sh (ok ()) := by
  dsimp only [Kraken.require_access]
  split <;> rfl

private theorem coreIoExec_of_stepCore_stepped {cid : CoreId} {c c' : BioCoreState}
    {sh sh' : BioSharedState} {d : DecodedBioInstr} {ops : List BioIoOp} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : decodedNoGpio1Bio d = true)
    (hstep : stepCore cid c sh { quantum := false, clkCount := clk } = (c', sh', .stepped))
    (hcomm : SharedCommStateEq sh' (applyBioIoOps sh ops))
    (hgp : sh'.gpio = sh.gpio)
    (hoim : ∀ o : CoreId, o ≠ cid → sh'.imems.get o = sh.imems.get o) :
    CoreIoExec cid c sh [clk] c' sh' ops [c.pc] := by
  have hrun : (stepCore cid c sh { quantum := false, clkCount := clk }).1 = c' ∧
      (stepCore cid c sh { quantum := false, clkCount := clk }).2.1 = sh' := by
    rw [hstep]
    exact ⟨rfl, rfl⟩
  have hnb1 :
      (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 ≠ .blocked .quantum := by
    rw [hstep]
    intro h
    cases h
  have hnb2 : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 ≠
      .blockedWriteback .quantum := by
    rw [hstep]
    intro h
    cases h
  exact CoreIoExec.single hrun hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk hnb1 hnb2)
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_decoded1Bio hnt hnp hdec hng))
    hcomm hgp hoim

/-- Generic 1-step `CoreIoExec` for any pure local RV32E instruction (0 memory/FIFO/event/GPIO). -/
theorem coreIoExec_pure_noMem {cid : CoreId} {c c' : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hstep : ∀ e : BioCoreEnv, stepCoreCleanOp cid c sh e d.instr.op d.size = (c', sh, .stepped)) :
    CoreIoExec cid c sh [clk] c' sh [] [c.pc] := by
  have hsc : stepCore cid c sh { quantum := false, clkCount := clk } = (c', sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hstep _]
  exact coreIoExec_of_stepCore_stepped clk hnt hnp hdec hng hsc
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Generic 1-step `CoreIoExec` for local IMEM `LW rd, imm(rs1)` (`a < 0x1000`, aligned). -/
theorem coreIoExec_lw_local {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .LW rd ⟨rs1, imm⟩)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16)
    (haddr : let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
      a.toNat % 4 = 0 ∧ a.toNat < 0x1000) :
    let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
    let v := (sh.imems.get cid).readWord (BitVec.ofNat 10 (a.toNat / 4))
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  intro a v nextPc
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have ha1 : a.toNat % 4 = 0 := haddr.1
  have ha2 : a.toNat < 0x1000 := haddr.2
  have haAl : isAligned .W32 a = true := by
    rw [isAligned_iff_mod]
    exact ha1
  have hroute : routeAddr sh.filter a = .localRam (BitVec.ofNat 10 (a.toNat / 4)) := by
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    have hidx : ((a &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 (a.toNat / 4) := by
      wnf_omega
    unfold routeAddr
    dsimp only
    rw [htop, hidx]
    rfl
  have hfm : archFifoRdMask (.LW rd ⟨rs1, imm⟩) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_fifoBit1 rs1 hrs1]
    rfl
  have hev : archEventRd (.LW rd ⟨rs1, imm⟩) = false := by
    unfold archEventRd opSrcRegs
    simp [reg_lt16_ne_x30_1 rs1 hrs1]
  have hr1 : (archEvalRegs cid c sh e (.LW rd ⟨rs1, imm⟩)).get rs1 = c.regs.get rs1 := by
    have h1 : ¬ rs1.toNat ≥ 16 := by omega
    simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs1]
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hme : MemExpr.eval ⟨rs1, imm⟩ (archEvalRegs cid c sh e (.LW rd ⟨rs1, imm⟩))
      ⟨Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64),
       Int64.ofBitVec (nextPc.zeroExtend 64)⟩ = a := by
    unfold MemExpr.eval
    rw [hr1]
    rfl
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none1 hfm hev, popMaskedFifos_zero1 hfm]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.load, Config.bits, Xlen.bits,
    MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
  rw [hme, haAl, reg_beq_false hrd0]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEff_reqR, mem_loadInt_empty1,
    evalBioEffects, show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    bioReadWord32, hroute, MachineData.setReg, RegFile.get_set_same _ hrd0, Option.map,
    reg_lt16_checkWrite1 sh e rd hrd16, reg_lt16_applyDeviceWrite1 c sh rd hrd0 hrd16,
    pc_next_back1, BitVec.setWidth_eq, BitVec.signExtend_eq]
  rfl

/-- Generic 1-step `CoreIoExec` for local IMEM `SW rs2, imm(rs1)` (`a < 0x1000`, aligned). -/
theorem coreIoExec_sw_local {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 rs2 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .SW rs2 ⟨rs1, imm⟩)
    (hrs1 : rs1.toNat < 16) (hrs2 : rs2.toNat < 16)
    (haddr : let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
      a.toNat % 4 = 0 ∧ a.toNat < 0x1000) :
    let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
    let widx := BitVec.ofNat 10 (a.toNat / 4)
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let sh' := { sh with
      imems := sh.imems.set cid ((sh.imems.get cid).writeWord widx (c.regs.get rs2)) }
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh' [] [c.pc] := by
  intro a widx nextPc sh'
  have ha1 : a.toNat % 4 = 0 := haddr.1
  have ha2 : a.toNat < 0x1000 := haddr.2
  have haAl : isAligned .W32 a = true := by
    rw [isAligned_iff_mod]
    exact ha1
  have hroute : routeAddr sh.filter a = .localRam widx := by
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    have hidx : ((a &&& ~~~3#32).extractLsb' 2 10) = widx := by
      dsimp only [widx]
      wnf_omega
    unfold routeAddr
    dsimp only
    rw [htop, hidx]
    rfl
  have hwm : bioWriteMasked cid sh a (c.regs.get rs2) 0b1111#4 = sh' := by
    have hmerge : ∀ old v : BitVec 32, mergeWordMask old v 0b1111#4 = v := fun old v => by
      unfold mergeWordMask
      simp only [show (0b1111#4 : BitVec 4).getLsbD 0 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 1 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 2 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      grind
    unfold bioWriteMasked
    rw [hroute]
    dsimp only [sh']
    unfold WordMem.writeMasked
    rw [hmerge]
    rfl
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e = ({ c with pc := nextPc }, sh', .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.SW rs2 ⟨rs1, imm⟩) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [reg_lt16_fifoBit1 rs1 hrs1, reg_lt16_fifoBit1 rs2 hrs2]
      rfl
    have hev : archEventRd (.SW rs2 ⟨rs1, imm⟩) = false := by
      unfold archEventRd opSrcRegs
      simp [reg_lt16_ne_x30_1 rs1 hrs1, reg_lt16_ne_x30_1 rs2 hrs2]
    have hr1 : (archEvalRegs cid c sh e (.SW rs2 ⟨rs1, imm⟩)).get rs1 = c.regs.get rs1 := by
      have h1 : ¬ rs1.toNat ≥ 16 := by omega
      have h2 : ¬ rs2.toNat ≥ 16 := by omega
      simp [archEvalRegs, opSrcRegs, h1, h2, BioRegs.toRegFile_get_lt16 _ hrs1]
    have hr2 : (archEvalRegs cid c sh e (.SW rs2 ⟨rs1, imm⟩)).get rs2 = c.regs.get rs2 := by
      have h1 : ¬ rs1.toNat ≥ 16 := by omega
      have h2 : ¬ rs2.toNat ≥ 16 := by omega
      simp [archEvalRegs, opSrcRegs, h1, h2, BioRegs.toRegFile_get_lt16 _ hrs2]
    letI : Kraken.Labels := ⟨fun _ => none⟩
    have hme : MemExpr.eval ⟨rs1, imm⟩ (archEvalRegs cid c sh e (.SW rs2 ⟨rs1, imm⟩))
        ⟨Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64),
         Int64.ofBitVec (nextPc.zeroExtend 64)⟩ = a := by
      unfold MemExpr.eval
      rw [hr1]
      rfl
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none1 hfm hev, popMaskedFifos_zero1 hfm]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.store, Config.bits, Xlen.bits,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
    rw [hme, hr2, haAl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEff_reqW, mem_loadInt_empty1,
      evalBioEffects, show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
      bioWriteWord32, hwm, pc_next_back1, BitVec.setWidth_eq]
    rfl
  exact coreIoExec_of_stepCore_stepped clk hnt hnp hdec hng (hstep _)
    (sharedCommStateEq_refl _) rfl (fun o ho => Vec4.get_set_of_ne _ ho.symm _)

/-- 1-step BIO IO rule for compressed `c.mv rd, x(16+fid)` (`.ADD rd .x0 (fifoReg fid)`):
dequeues head word `v` from FIFO `fid` into `rd ∈ x1..x15`. -/
theorem coreIoExec_cmv_fifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .ADD rd .x0 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hpop : (sh.fifos.get fid).pop.1 = v := by
    cases hf : sh.fifos.get fid with
    | mk es lr =>
      simp only [hf] at hent
      simp [BioFifo.pop, hent]
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd v },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.ADD rd .x0 (fifoReg fid)) = (1#4 <<< fid.val) := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    have hev : archEventRd (.ADD rd .x0 (fifoReg fid)) = false := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 (fifoReg fid)) = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl
      · simp [firstEmptyFifo, hr]
      · simp [firstEmptyFifo, hr]
      · simp [firstEmptyFifo, hr]
      · simp [firstEmptyFifo, hr, show (3 : Fin 4).val = 3 from rfl]
    have hpf : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 (fifoReg fid))) =
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
      rw [hfm]
      rcases sh with ⟨im, ⟨f0, f1, f2, f3⟩, ev, fev, flt, gp, ex⟩
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    have hr1 : (archEvalRegs cid c sh e (.ADD rd .x0 (fifoReg fid))).get .x0 = 0#32 := rfl
    have hr2 : (archEvalRegs cid c sh e (.ADD rd .x0 (fifoReg fid))).get (fifoReg fid) = v := by
      have hpk : (sh.fifos.get fid).peek = v := by
        cases hf : sh.fifos.get fid with
        | mk es lr =>
          simp only [hf] at hent
          simp [BioFifo.peek, hent]
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;>
        simp [archEvalRegs, opSrcRegs, fifoReg, Reg.toNat, readBioReg, RegFile.get_set_same, hpk]
    unfold stepCoreCleanOp
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr1, hr2, reg_beq_false hrd0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, RegFile.get_set_same _ hrd0,
      Option.map, reg_lt16_checkWrite1 _ e rd hrd16, reg_lt16_applyDeviceWrite1 c _ rd hrd0 hrd16,
      pc_next_back1]
  exact coreIoExec_of_stepCore_stepped clk hnt hnp hdec hng (hstep _)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed `c.mv x(16+fid), rs` (`.ADD (fifoReg fid) .x0 rs`):
enqueues `c.regs.get rs` into FIFO `fid` when writable. -/
theorem coreIoExec_cmv_fifoPush {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)) },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [reg_lt16_fifoBit1 rs hrs]
      rfl
    have hev : archEventRd (.ADD (fifoReg fid) .x0 rs) = false := by
      unfold archEventRd opSrcRegs
      simp [reg_lt16_ne_x30_1 rs hrs, show (Reg.x0 == Reg.x30) = false from rfl]
    have hr1 : (archEvalRegs cid c sh e (.ADD (fifoReg fid) .x0 rs)).get .x0 = 0#32 := rfl
    have hr2 : (archEvalRegs cid c sh e (.ADD (fifoReg fid) .x0 rs)).get rs = c.regs.get rs := by
      have h1 : ¬ rs.toNat ≥ 16 := by omega
      simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs]
    have hne0 : (fifoReg fid == .x0) = false := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    have hne0' : fifoReg fid ≠ .x0 := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> decide
    have hcw : checkWriteBlock sh e (fifoReg fid) = none := by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;>
        simp [checkWriteBlock, fifoReg, hw]
    have hdw : ∀ v, applyDeviceWrite c sh (fifoReg fid) v =
        (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }) := fun v => by
      rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none1 hfm hev, popMaskedFifos_zero1 hfm]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr1, hr2, hne0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, RegFile.get_set_same _ hne0',
      Option.map, hcw, hdw, pc_next_back1]
  exact coreIoExec_of_stepCore_stepped clk hnt hnp hdec hng (hstep _)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed `c.mv rd, x31` (`.ADD rd .x0 .x31`): reads `clkId`. -/
theorem coreIoExec_cmv_clkRead {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ clk
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd clkId } sh
      [.clkRead clkId] [c.pc] := by
  have hstep : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ clk) }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh { quantum := false, clkCount := clk }
      hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none1 (by rfl) (by rfl), popMaskedFifos_zero1 (by rfl)]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    have hr1 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 .x31)).get .x0 = 0#32 := rfl
    have hr2 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 .x31)).get .x31 = (BitVec.ofNat 2 cid.val) ++ clk := by
      simp [archEvalRegs, opSrcRegs, readBioReg, Reg.toNat, RegFile.get_set_same]
    rw [hr1, hr2, reg_beq_false hrd0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, RegFile.get_set_same _ hrd0,
      Option.map, reg_lt16_checkWrite1 sh _ rd hrd16,
      reg_lt16_applyDeviceWrite1 c sh rd hrd0 hrd16, pc_next_back1]
  exact coreIoExec_of_stepCore_stepped clk hnt hnp hdec hng hstep
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Blocking lemma for compressed `c.mv rd, x30` (`.ADD rd .x0 .x30`) when event is not ready. -/
theorem stepCore_cmv_evWait_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30)
    (hm : c.eventMask ≠ 0#32)
    (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore cid c sh env = (c, sh, .blocked .event) := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  unfold stepCoreCleanOp checkArchReadBlock
  have h1 : archFifoRdMask (.ADD rd .x0 .x30) = 0#4 := rfl
  have h2 : archEventRd (.ADD rd .x0 .x30) = true := rfl
  have hne : (c.eventMask != 0#32) = true := bne_iff_ne.mpr hm
  have hz : ((c.eventMask &&& sh.aggregatedEvents) == 0#32) = true := beq_iff_eq.mpr he
  simp [h1, h2, firstEmptyFifo, hne, hz]

/-- 1-step BIO IO rule for compressed `c.mv rd, x30` (`.ADD rd .x0 .x30`) when event is ready. -/
theorem coreIoExec_cmv_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock
      have h1 : archFifoRdMask (.ADD rd .x0 .x30) = 0#4 := rfl
      have h2 : archEventRd (.ADD rd .x0 .x30) = true := rfl
      rw [h1, h2]
      rcases hready with hm | he
      · simp [firstEmptyFifo, hm]
      · simp [firstEmptyFifo, beq_false_of_ne he]
    unfold stepCoreCleanOp
    rw [hrb, popMaskedFifos_zero1 (by rfl)]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    have hr1 : (archEvalRegs cid c sh e (.ADD rd .x0 .x30)).get .x0 = 0#32 := rfl
    have hr2 : (archEvalRegs cid c sh e (.ADD rd .x0 .x30)).get .x30 = sh.aggregatedEvents := by
      simp [archEvalRegs, opSrcRegs, readBioReg, Reg.toNat, RegFile.get_set_same]
    rw [hr1, hr2, reg_beq_false hrd0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, RegFile.get_set_same _ hrd0,
      Option.map, reg_lt16_checkWrite1 sh e rd hrd16,
      reg_lt16_applyDeviceWrite1 c sh rd hrd0 hrd16, pc_next_back1]
  exact coreIoExec_of_stepCore_stepped clk hnt hnp hdec hng (hstep _)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio
