/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Specs
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs

/-!
# Baochip-1x `boot0` ↔ Hardware Aperture & VexRiscv Decoder Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0HwDecodeBridge`)

Lightweight, strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide`,
zero-warning bridge (ZERO heavy Quartz core/silicon imports!) establishing:

1. **`bao1xBoot0_mmio_aperture_routing`:**
   Universal bit-exact agreement between `Boot0Specs.boot0Aperture` and live
   `Arch/Soc/AddrMap.decodeCrossbarAperture`, `AddrMap.isIoRange`, and
   `AddrMap.isCsrBridgeWordAddr`, plus exact routing & M1 CSR bank IDs
   for ALL `19` M0 peripheral bases, ALL `4` M1 CSR bases (`CoreUser` bank `2`, `IrqArray13`
   bank `9`, `IrqArray15` bank `11`, `CramsocTimer` bank `28`), and ALL `8` M2 regions in
   `Boot0Header` (including the Main SRAM allocator lock `0x6100_0008`).
2. **`bao1xBoot0_decode_agrees_with_vexRiscv`:**
   Universal decoder agreement: every 32-bit word accepted by `Kraken.RISCV.decode32 .RV32`
   (RV32IM + `FENCE`/`FENCE.I` + `CFLUSH_D_L1` + RV32A `LR_W`/`SC_W`/`AMO_W` + `Zicsr` +
   `MRET`/`WFI`/`ECALL`/`EBREAK`) is accepted by live `DecodeSpecs.rv32LegalEval w = 1#1`, and
   every 16-bit halfword accepted by `Kraken.RISCV.expandRvc .RV32` expands identically under live
   `DecodeSpecs.rvcDecompEval` to a legal 32-bit word.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs

/-! ## 1. MMIO Aperture, PMA `isIoRange`, and M1 CSR Bank Routing -/

/-- Main SRAM allocator spinlock word address (`0x6100_0008`, targeted by all `5` `amoor.w`
sites). -/
@[expose] public def ALLOC_LOCK_ADDR : BitVec 32 := 0x6100_0008#32

/-- Map `Boot0Aperture` to `Arch/Soc/AxiTypes.AxiAperture`. -/
@[expose] public def Boot0Aperture.toAxiAperture : Boot0Aperture → AxiAperture
  | .m0     => .m0
  | .m1     => .m1
  | .m2     => .m2
  | .decerr => .decerr

/-- PMA IO region (`PA[31:28] ∈ {4, 5} ∪ {A..F}`), matching `Arch/Soc/AddrMap.isIoRange`. -/
@[expose] public def isIoRangeSpec (pa : BitVec 32) : Bool :=
  let hi3 := pa.extractLsb' 29 3
  hi3 == 2#3 || (hi3.getLsbD 2 && (hi3.getLsbD 1 || hi3.getLsbD 0))

/-- CSR bridge address-range hit (`PA[31:18] == 0x3800`, i.e. `0xE000_0000..0xE003_FFFF`),
matching `Arch/Soc/AddrMap.isCsrBridgeWordAddr`. -/
@[expose] public def isCsrBridgeAddrSpec (pa : BitVec 32) : Bool :=
  pa.extractLsb' 18 14 == 0x3800#14

/-- Live Quartz evaluation of Baochip-1x's `1 → 3` AXI4 crossbar decoder (`Arch/Soc/AddrMap`). -/
public abbrev hwDecodeCrossbarAperture (pa : BitVec 32) : BitVec 1 × BitVec 2 :=
  (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
    (.const (pa.extractLsb' 28 4))).interp

/-- Live Quartz evaluation of Baochip-1x's PMA IO-range predicate (`Arch/Soc/AddrMap.isIoRange`). -/
public abbrev hwIsIoRange (pa : BitVec 32) : BitVec 1 :=
  (AddrMap.isIoRange (var := QType.interp) (fn := QType.interpFn) (.const pa)).interp

/-- Live Quartz evaluation of Baochip-1x's CSR-bridge word-address hit predicate
(`Arch/Soc/AddrMap.isCsrBridgeWordAddr` on `PA[31:2]`). -/
public abbrev hwIsCsrBridgeWordAddr (pa : BitVec 32) : BitVec 1 :=
  (AddrMap.isCsrBridgeWordAddr (var := QType.interp) (fn := QType.interpFn)
    (.const (pa.extractLsb' 2 30))).interp

/-- Extract the 6-bit M1 CSR bank ID `PA[17:12]` matching `Arch/Soc/AddrMap.bank*`. -/
public abbrev hwCsrBankId (pa : BitVec 32) : Nat :=
  (pa.extractLsb' 12 6).toNat

/-- All `19` external M0 (`p_axi_*`) peripheral bases referenced by `bao1x-boot0.img`. -/
@[expose] public def boot0M0Bases : List (BitVec 32) :=
  [ HW_RRC_BASE
  , HW_CORESUB_SRAMTRM_BASE
  , HW_SEG_LKEY_MEM
  , HW_SCE_MEM
  , HW_COMBOHASH_BASE
  , HW_TRNG_BASE
  , HW_SYSCTRL_BASE
  , HW_DUART_BASE
  , HW_MESH_BASE
  , HW_SENSORC_BASE
  , HW_GLUECHAIN_BASE
  , HW_AO_SYSCTRL_BASE
  , HW_AOBUREG_BASE
  , HW_IFRAM0_MEM
  , HW_UDMA_CTRL_BASE
  , HW_BIO_IMEM0_MEM
  , HW_IOX_BASE
  , HW_UDC_MEM
  , HW_AORAM_MEM ]

/-- All `4` on-chip M1 (`CsrSubsys`) peripheral bases referenced by `bao1x-boot0.img` paired with
their canonical `Arch/Soc/AddrMap` CSR bank IDs (`2`, `9`, `11`, `28`). -/
@[expose] public def boot0M1BasesWithBank : List (BitVec 32 × Nat) :=
  [ (HW_COREUSER_BASE,   AddrMap.bankCoreUser)
  , (HW_IRQARRAY13_BASE, AddrMap.bankIrqArray13)
  , (HW_IRQARRAY15_BASE, AddrMap.bankIrqArray15)
  , (HW_TIMER0_BASE,     AddrMap.bankCramsocTimer) ]

/-- All `8` M2 cacheable memory regions referenced by `bao1x-boot0.img` (RRAM partitions, OWC,
IFR, Main SRAM, and allocator spinlock `0x6100_0008`). -/
@[expose] public def boot0M2Regions : List (BitVec 32) :=
  [ BOOT0_START
  , BOOT1_START
  , LOADER_START
  , KERNEL_START
  , ONEWAY_START
  , IFR_BASE
  , SRAM_BASE
  , ALLOC_LOCK_ADDR ]

private theorem extract_hi3_of_hi4 (pa : BitVec 32) :
    pa.extractLsb' 29 3 = (pa.extractLsb' 28 4).extractLsb' 1 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : 1 + i < 4 := by omega
  have hadd : 28 + (1 + i) = 29 + i := by omega
  simp [hi, hlt, hadd]

private theorem extract_csrTag_of_wordAddr (pa : BitVec 32) :
    (pa.extractLsb' 2 30).extractLsb' 16 14 = pa.extractLsb' 18 14 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : 16 + i < 30 := by omega
  have hadd : 2 + (16 + i) = 18 + i := by omega
  simp [hi, hlt, hadd]

private theorem top4_aperture_agreement (h : BitVec 4) :
    let ap : Boot0Aperture :=
      if h == 0x4#4 || h == 0x5#4 then .m0
      else if h == 0xE#4 then .m1
      else if h == 0x6#4 || h == 0x7#4 then .m2
      else .decerr
    let hi3 := h.extractLsb' 1 3
    let hwDec : BitVec 1 × BitVec 2 :=
      (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
        (.const h)).interp
    let hwIo : BitVec 1 :=
      (AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn) (.const hi3)).interp
    let specIo : Bool :=
      hi3 == 2#3 || (hi3.getLsbD 2 && (hi3.getLsbD 1 || hi3.getLsbD 0))
    hwDec = (BitVec.ofBool (ap != .decerr), ap.toAxiAperture.toQ) ∧
    (hwDec.1 = 1#1 ↔ ap ≠ .decerr) ∧
    hwIo = BitVec.ofBool specIo ∧
    ((ap = .m0 ∨ ap = .m1) → hwIo = 1#1) ∧
    (ap = .m2 → hwIo = 0#1) := by
  dsimp only [AddrMap.decodeCrossbarAperture, AddrMap.isIoRangeHi3, QExpr.interp, QUnop.interp,
    QBinop.interp, QExpr.btrue, QExpr.bfalse, QType.interp, AxiAperture.qtype, AxiAperture.toQ,
    Boot0Aperture.toAxiAperture]
  revert h
  decide

private theorem hwDecodeCrossbar_and_io_univ (pa : BitVec 32) :
    hwDecodeCrossbarAperture pa =
      (BitVec.ofBool (boot0Aperture pa != .decerr), (boot0Aperture pa).toAxiAperture.toQ) ∧
    ((hwDecodeCrossbarAperture pa).1 = 1#1 ↔ boot0Aperture pa ≠ .decerr) ∧
    hwIsIoRange pa = BitVec.ofBool (isIoRangeSpec pa) ∧
    hwIsCsrBridgeWordAddr pa = BitVec.ofBool (isCsrBridgeAddrSpec pa) ∧
    ((boot0Aperture pa = .m0 ∨ boot0Aperture pa = .m1) → hwIsIoRange pa = 1#1) ∧
    (boot0Aperture pa = .m2 → hwIsIoRange pa = 0#1) := by
  have h4 := top4_aperture_agreement (pa.extractLsb' 28 4)
  have hHi3 : pa.extractLsb' 29 3 = (pa.extractLsb' 28 4).extractLsb' 1 3 := extract_hi3_of_hi4 pa
  have hIoEq :
      hwIsIoRange pa =
        (AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
          (.const ((pa.extractLsb' 28 4).extractLsb' 1 3))).interp := by
    unfold hwIsIoRange AddrMap.isIoRange AddrMap.isIoRangeHi3
    dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
    rw [hHi3]
  have hSpecIoEq :
      isIoRangeSpec pa =
        let hi3 := (pa.extractLsb' 28 4).extractLsb' 1 3
        hi3 == 2#3 || (hi3.getLsbD 2 && (hi3.getLsbD 1 || hi3.getLsbD 0)) := by
    unfold isIoRangeSpec
    rw [hHi3]
  have hCsrEq :
      hwIsCsrBridgeWordAddr pa = BitVec.ofBool (isCsrBridgeAddrSpec pa) := by
    unfold hwIsCsrBridgeWordAddr AddrMap.isCsrBridgeWordAddr isCsrBridgeAddrSpec
    dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
    rw [extract_csrTag_of_wordAddr]
  refine ⟨h4.1, h4.2.1, ?_, hCsrEq, ?_, ?_⟩
  · rw [hIoEq, hSpecIoEq]; exact h4.2.2.1
  · intro hm; rw [hIoEq]; exact h4.2.2.2.1 hm
  · intro hm; rw [hIoEq]; exact h4.2.2.2.2 hm

/-- **Theorem 1 (`bao1xBoot0_mmio_aperture_routing`, `<= std3`):**
1. For EVERY 32-bit physical address `pa : BitVec 32`, `Boot0Specs.boot0Aperture pa` agrees
   bit-for-bit with Baochip-1x's live Quartz crossbar decoder `AddrMap.decodeCrossbarAperture`
   (including valid bit `1#1 ↔ ≠ .decerr`); `AddrMap.isIoRange` equals `isIoRangeSpec` (`1#1` on
   all M0/M1 addresses, `0#1` on all M2 addresses); and `AddrMap.isCsrBridgeWordAddr` equals
   `isCsrBridgeAddrSpec`.
2. ALL `19` M0 peripheral bases in `Boot0Header` route to `M0` (`p_axi_*`) with
   `hwIsIoRange = 1#1`.
3. ALL `4` M1 CSR peripheral bases in `Boot0Header` route to `M1` (`CsrSubsys`) with
   `hwIsIoRange = 1#1`, `hwIsCsrBridgeWordAddr = 1#1`, and exact bank IDs (`HW_COREUSER_BASE` =
   bank `2`, `HW_IRQARRAY13_BASE` = bank `9`, `HW_IRQARRAY15_BASE` = bank `11`,
   `HW_TIMER0_BASE` = bank `28`).
4. ALL `8` M2 regions in `Boot0Header` (`BOOT0_START`, `BOOT1_START`, `LOADER_START`,
   `KERNEL_START`, `ONEWAY_START`, `IFR_BASE`, `SRAM_BASE`, `0x6100_0008`) route to `M2` with
   `hwIsIoRange = 0#1`. -/
public theorem bao1xBoot0_mmio_aperture_routing :
    (∀ pa : BitVec 32,
      hwDecodeCrossbarAperture pa =
        (BitVec.ofBool (boot0Aperture pa != .decerr), (boot0Aperture pa).toAxiAperture.toQ) ∧
      ((hwDecodeCrossbarAperture pa).1 = 1#1 ↔ boot0Aperture pa ≠ .decerr) ∧
      hwIsIoRange pa = BitVec.ofBool (isIoRangeSpec pa) ∧
      hwIsCsrBridgeWordAddr pa = BitVec.ofBool (isCsrBridgeAddrSpec pa) ∧
      ((boot0Aperture pa = .m0 ∨ boot0Aperture pa = .m1) → hwIsIoRange pa = 1#1) ∧
      (boot0Aperture pa = .m2 → hwIsIoRange pa = 0#1)) ∧
    (∀ pa ∈ boot0M0Bases,
      boot0Aperture pa = .m0 ∧
      hwDecodeCrossbarAperture pa = (1#1, AxiAperture.m0.toQ) ∧
      hwIsIoRange pa = 1#1) ∧
    (∀ p ∈ boot0M1BasesWithBank,
      boot0Aperture p.1 = .m1 ∧
      hwDecodeCrossbarAperture p.1 = (1#1, AxiAperture.m1.toQ) ∧
      hwIsIoRange p.1 = 1#1 ∧
      hwIsCsrBridgeWordAddr p.1 = 1#1 ∧
      hwCsrBankId p.1 = p.2) ∧
    (AddrMap.bankCoreUser = 2 ∧ AddrMap.bankIrqArray13 = 9 ∧
     AddrMap.bankIrqArray15 = 11 ∧ AddrMap.bankCramsocTimer = 28) ∧
    (∀ pa ∈ boot0M2Regions,
      boot0Aperture pa = .m2 ∧
      hwDecodeCrossbarAperture pa = (1#1, AxiAperture.m2.toQ) ∧
      hwIsIoRange pa = 0#1) := by
  refine ⟨hwDecodeCrossbar_and_io_univ, ?_, ?_, ?_, ?_⟩
  · intro pa hpa
    have h0 := hwDecodeCrossbar_and_io_univ pa
    have hm0 : boot0Aperture pa = .m0 :=
      beq_iff_eq.mp (List.all_eq_true.mp
        (by decide : boot0M0Bases.all (fun x => boot0Aperture x == .m0) = true) pa hpa)
    exact ⟨hm0, by rw [h0.1, hm0]; rfl, h0.2.2.2.2.1 (Or.inl hm0)⟩
  · intro p hp
    have h0 := hwDecodeCrossbar_and_io_univ p.1
    have hall := List.all_eq_true.mp
      (by decide : boot0M1BasesWithBank.all (fun x =>
        (boot0Aperture x.1 == .m1) &&
        isCsrBridgeAddrSpec x.1 &&
        (hwCsrBankId x.1 == x.2)) = true) p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    exact ⟨hall.1.1, by rw [h0.1, hall.1.1]; rfl, h0.2.2.2.2.1 (Or.inr hall.1.1),
      by rw [h0.2.2.2.1, hall.1.2]; rfl, hall.2⟩
  · decide
  · intro pa hpa
    have h0 := hwDecodeCrossbar_and_io_univ pa
    have hm2 : boot0Aperture pa = .m2 :=
      beq_iff_eq.mp (List.all_eq_true.mp
        (by decide : boot0M2Regions.all (fun x => boot0Aperture x == .m2) = true) pa hpa)
    exact ⟨hm2, by rw [h0.1, hm2]; rfl, h0.2.2.2.2.2 hm2⟩

/-! ## 2. Universal Decoder Agreement: `Kraken.RISCV` ↔ Live VexRiscv Quartz -/

private theorem bv3_cases_local (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  have h : x.toNat < 8 := x.isLt
  match hx : x.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq hx
  | 1 => right; left; exact BitVec.eq_of_toNat_eq hx
  | 2 => right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 3 => right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 4 => right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 5 => right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 6 => right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 7 => right; right; right; right; right; right; right; exact BitVec.eq_of_toNat_eq hx
  | _ + 8 => omega

private theorem ite_eq_some_or {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) :
    (c = true ∧ a = some x) ∨ (c = false ∧ b = some x) := by
  cases c <;> simp_all

private theorem decode32_rv32_implies_isa_or_dcache (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (h : Kraken.RISCV.decode32 .RV32 w = some ins) :
    Rv32DecodeRef.Rv32IsaLegal w = true ∨ Rv32DecodeRef.isDcacheMgmt w = true := by
  unfold Kraken.RISCV.decode32 at h
  dsimp only [Kraken.RISCV.rvOpcode, Kraken.RISCV.rvFunct3, Kraken.RISCV.rvRd,
    Kraken.RISCV.rvRs1, Kraken.RISCV.rvRs2, Kraken.RISCV.rvFunct7] at h
  unfold Rv32DecodeRef.Rv32IsaLegal Rv32DecodeRef.isDcacheMgmt
    Rv32DecodeRef.isFence Rv32DecodeRef.isFenceI
  dsimp only
  -- 1. LUI
  rcases ite_eq_some_or h with ⟨hop, _⟩ | ⟨_, h⟩
  · left; simp only [hop, Bool.true_or, Bool.or_true]
  -- 2. AUIPC
  rcases ite_eq_some_or h with ⟨hop, _⟩ | ⟨_, h⟩
  · left; simp only [hop, Bool.true_or, Bool.or_true]
  -- 3. JAL
  rcases ite_eq_some_or h with ⟨hop, _⟩ | ⟨_, h⟩
  · left; simp only [hop, Bool.true_or, Bool.or_true]
  -- 4. JALR
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · rcases ite_eq_some_or h with ⟨hf3, _⟩ | ⟨_, h⟩
    · left; simp only [hop, hf3, Bool.true_and, Bool.true_or, Bool.or_true]
    · cases h
  -- 5. BRANCH
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · unfold Kraken.RISCV.decodeBranch at h; dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases bv3_cases_local (w.extractLsb' 12 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · have hbr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opBranch) &&
          !(w.extractLsb' 12 3 == 2#3 || w.extractLsb' 12 3 == 3#3)) = true := by
        rw [beq_iff_eq.mp hop, hf3]; decide
      left; simp only [hbr, Bool.true_or, Bool.or_true]
    · have hbr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opBranch) &&
          !(w.extractLsb' 12 3 == 2#3 || w.extractLsb' 12 3 == 3#3)) = true := by
        rw [beq_iff_eq.mp hop, hf3]; decide
      left; simp only [hbr, Bool.true_or, Bool.or_true]
    · rw [hf3] at h; simp at h
    · rw [hf3] at h; simp at h
    · have hbr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opBranch) &&
          !(w.extractLsb' 12 3 == 2#3 || w.extractLsb' 12 3 == 3#3)) = true := by
        rw [beq_iff_eq.mp hop, hf3]; decide
      left; simp only [hbr, Bool.true_or, Bool.or_true]
    · have hbr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opBranch) &&
          !(w.extractLsb' 12 3 == 2#3 || w.extractLsb' 12 3 == 3#3)) = true := by
        rw [beq_iff_eq.mp hop, hf3]; decide
      left; simp only [hbr, Bool.true_or, Bool.or_true]
    · have hbr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opBranch) &&
          !(w.extractLsb' 12 3 == 2#3 || w.extractLsb' 12 3 == 3#3)) = true := by
        rw [beq_iff_eq.mp hop, hf3]; decide
      left; simp only [hbr, Bool.true_or, Bool.or_true]
    · have hbr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opBranch) &&
          !(w.extractLsb' 12 3 == 2#3 || w.extractLsb' 12 3 == 3#3)) = true := by
        rw [beq_iff_eq.mp hop, hf3]; decide
      left; simp only [hbr, Bool.true_or, Bool.or_true]
  -- 6. LOAD
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · unfold Kraken.RISCV.decodeLoad at h; dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases bv3_cases_local (w.extractLsb' 12 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    all_goals (rw [hf3] at h; try contradiction)
    all_goals
      left
      simp only [hop, hf3, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
  -- 7. STORE
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · unfold Kraken.RISCV.decodeStore at h; dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases bv3_cases_local (w.extractLsb' 12 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    all_goals (rw [hf3] at h; try contradiction)
    all_goals
      left
      simp only [hop, hf3, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
  -- 8. OP-IMM
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · unfold Kraken.RISCV.decodeOpImm at h
    dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7] at h
    rcases bv3_cases_local (w.extractLsb' 12 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · left; simp only [hop, hf3, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
    · rw [hf3] at h
      simp only [show (1#3 == 0#3) = false by decide, show (1#3 == 2#3) = false by decide,
        show (1#3 == 3#3) = false by decide, show (1#3 == 4#3) = false by decide,
        show (1#3 == 6#3) = false by decide, show (1#3 == 7#3) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases ite_eq_some_or h with ⟨hf7, _⟩ | ⟨_, h⟩
      · left
        simp only [hop, hf3, hf7, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
      · cases h
    · left; simp only [hop, hf3, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
    · left; simp only [hop, hf3, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
    · left; simp only [hop, hf3, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
    · rw [hf3] at h
      simp only [show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
        show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
        show (5#3 == 4#3) = false by decide, show (5#3 == 6#3) = false by decide,
        show (5#3 == 7#3) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases ite_eq_some_or h with ⟨hf7, _⟩ | ⟨_, h⟩
      · left
        simp only [hop, hf3, hf7, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
      · rcases ite_eq_some_or h with ⟨hf7, _⟩ | ⟨_, h⟩
        · left
          simp only [hop, hf3, hf7, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
        · cases h
    · left; simp only [hop, hf3, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
    · left; simp only [hop, hf3, beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
  -- 9. OP-IMM-32 (none in RV32)
  rcases ite_eq_some_or h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  -- 10. OP-REG (RV32I + RV32M)
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · unfold Kraken.RISCV.decodeOpReg at h
    dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7] at h
    rcases ite_eq_some_or h with ⟨hf7, _⟩ | ⟨_, h⟩
    · left; simp only [hop, hf7, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hf7, h⟩ | ⟨_, h⟩
    · rcases ite_eq_some_or h with ⟨hf3, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf7, hf3, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf3, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf7, hf3, Bool.true_and, Bool.true_or, Bool.or_true]
      cases h
    rcases ite_eq_some_or h with ⟨hf7, _⟩ | ⟨_, h⟩
    · left; simp only [hop, hf7, Bool.true_and, Bool.true_or, Bool.or_true]
    cases h
  -- 11. OP-REG-32 (none in RV32)
  rcases ite_eq_some_or h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  -- 12. MISC-MEM (`FENCE`, `FENCE.I`, `CFLUSH_D_L1`)
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · unfold Kraken.RISCV.decodeMiscMem at h; dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases ite_eq_some_or h with ⟨hf3, _⟩ | ⟨_, h⟩
    · left; simp only [hop, hf3, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hf3, _⟩ | ⟨_, h⟩
    · left; simp only [hop, hf3, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hw, _⟩ | ⟨_, h⟩
    · right; have hweq : w = 0x0000500f#32 := beq_iff_eq.mp hw; subst hweq; decide
    cases h
  -- 13. AMO (`LR.W`, `SC.W`, `AMO*.W`)
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · unfold Kraken.RISCV.decodeAmo at h
    dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvRs2] at h
    rcases ite_eq_some_or h with ⟨hf3, h⟩ | ⟨_, h⟩
    · rcases ite_eq_some_or h with ⟨hf5, h⟩ | ⟨_, h⟩
      · rcases ite_eq_some_or h with ⟨hrs2, _⟩ | ⟨_, h⟩
        · left; simp only [hop, hf3, hf5, hrs2, Bool.true_and, Bool.true_or, Bool.or_true]
        cases h
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hf5, _⟩ | ⟨_, h⟩
      · left; simp only [hop, hf3, hf5, Bool.true_and, Bool.true_or, Bool.or_true]
      cases h
    cases h
  -- 14. SYSTEM (`ECALL`, `EBREAK`, `MRET`, `WFI`, `CSR*`)
  rcases ite_eq_some_or h with ⟨hop, h⟩ | ⟨_, h⟩
  · unfold Kraken.RISCV.decodeSystem at h; dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases ite_eq_some_or h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_eq_some_or h with ⟨hw, _⟩ | ⟨_, h⟩
      · left; simp only [hw, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hw, _⟩ | ⟨_, h⟩
      · left; simp only [hw, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hw, _⟩ | ⟨_, h⟩
      · left; simp only [hw, Bool.true_or, Bool.or_true]
      rcases ite_eq_some_or h with ⟨hw, _⟩ | ⟨_, h⟩
      · left; simp only [hw, Bool.true_or, Bool.or_true]
      cases h
    · rcases bv3_cases_local (w.extractLsb' 12 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
      · rw [hf3] at h; simp at h
      · have hcsr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
            !(w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 4#3)) = true := by
          rw [beq_iff_eq.mp hop, hf3]; decide
        left; simp only [hcsr, Bool.true_or, Bool.or_true]
      · have hcsr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
            !(w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 4#3)) = true := by
          rw [beq_iff_eq.mp hop, hf3]; decide
        left; simp only [hcsr, Bool.true_or, Bool.or_true]
      · have hcsr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
            !(w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 4#3)) = true := by
          rw [beq_iff_eq.mp hop, hf3]; decide
        left; simp only [hcsr, Bool.true_or, Bool.or_true]
      · rw [hf3] at h; simp at h
      · have hcsr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
            !(w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 4#3)) = true := by
          rw [beq_iff_eq.mp hop, hf3]; decide
        left; simp only [hcsr, Bool.true_or, Bool.or_true]
      · have hcsr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
            !(w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 4#3)) = true := by
          rw [beq_iff_eq.mp hop, hf3]; decide
        left; simp only [hcsr, Bool.true_or, Bool.or_true]
      · have hcsr : ((w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
            !(w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 4#3)) = true := by
          rw [beq_iff_eq.mp hop, hf3]; decide
        left; simp only [hcsr, Bool.true_or, Bool.or_true]
  cases h

private theorem kraken_rvcLegal_diff_hint (c : BitVec 16)
    (hK : Kraken.RISCV.rvcLegal c = true) (hR : Rv32DecodeRef.rvcLegal c = false) :
    c.extractLsb' 0 2 = 1#2 ∧ c.extractLsb' 13 3 = 3#3 ∧ c.extractLsb' 7 5 = 0#5 := by
  unfold Kraken.RISCV.rvcLegal at hK
  unfold Rv32DecodeRef.rvcLegal at hR
  dsimp only at hK hR
  rcases bv2_cases (c.extractLsb' 0 2) with hq | hq | hq | hq
  · simp only [hq, beq_self_eq_true, ↓reduceIte] at hK hR
    rw [hK] at hR; cases hR
  · rcases bv3_cases_local (c.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [hq, hf] at hR
    · simp [hq, hf] at hR
    · simp [hq, hf] at hR
    · simp only [hq, hf, show (1#2 == 0#2) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hK hR
      rcases hR with hNz | hRd0
      · rw [hNz] at hK; cases hK
      · exact ⟨hq, hf, hRd0⟩
    · simp only [hq, hf, show (1#2 == 0#2) = false by decide,
        show (4#3 == 3#3) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hK hR
      rw [hK] at hR; cases hR
    · simp [hq, hf] at hR
    · simp [hq, hf] at hR
    · simp [hq, hf] at hR
  · simp only [hq, show (2#2 == 0#2) = false by decide, show (2#2 == 1#2) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hK hR
    rw [hK] at hR; cases hR
  · simp [hq] at hK

private theorem expandRvc_some_eq_spec (c : BitVec 16) (w : BitVec 32)
    (h : Kraken.RISCV.expandRvc .RV32 c = some w) :
    Kraken.RISCV.rvcLegal c = true ∧ w = Rv32DecodeRef.rv32ExpandSpec c := by
  unfold Kraken.RISCV.expandRvc at h
  cases hLeg : Kraken.RISCV.rvcLegal c with
  | false => simp [hLeg] at h
  | true =>
    simp only [hLeg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩

private theorem rvcDecomp_hint_lui (c : BitVec 16)
    (hq : c.extractLsb' 0 2 = 1#2) (hf : c.extractLsb' 13 3 = 3#3)
    (hrd : c.extractLsb' 7 5 = 0#5) :
    DecodeSpecs.rvcDecompEval c = Rv32DecodeRef.rv32ExpandSpec c ∧
    DecodeSpecs.rv32LegalEval (Rv32DecodeRef.rv32ExpandSpec c) = 1#1 := by
  have hExp : Rv32DecodeRef.rv32ExpandSpec c =
      Rv32DecodeRef.encU (BitVec.signExtend 20 (c.extractLsb' 12 1 ++ c.extractLsb' 2 5)) 0#5
        Rv32DecodeRef.opLui := by
    unfold Rv32DecodeRef.rv32ExpandSpec
    simp [hq, hf, hrd]
  have hDecomp : DecodeSpecs.rvcDecompEval c =
      Rv32DecodeRef.encU (BitVec.signExtend 20 (c.extractLsb' 12 1 ++ c.extractLsb' 2 5)) 0#5
        Rv32DecodeRef.opLui := by
    unfold DecodeSpecs.rvcDecompEval Arch.VexRiscv.Decode.rvcDecompBody Rv32DecodeRef.encU
    simp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, bv1_ofBool_ne_zero,
      hq, hf, hrd]
    simp
  refine ⟨hDecomp.trans hExp.symm, ?_⟩
  rw [hExp, DecodeSpecs.rv32Legal_eq_isa]
  left
  unfold Rv32DecodeRef.Rv32IsaLegal Rv32DecodeRef.encU
  have hop :
      (BitVec.signExtend 20 (c.extractLsb' 12 1 ++ c.extractLsb' 2 5) ++
        (0#5 ++ Rv32DecodeRef.opLui)).extractLsb' 0 7 = Rv32DecodeRef.opLui := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Nat.zero_add, Bool.true_and,
      BitVec.getLsbD_append, show i < 5 + 7 by omega, ↓reduceIte]
  simp only [hop, beq_self_eq_true, Bool.true_or, Bool.or_true]

/-- **Theorem 2 (`bao1xBoot0_decode_agrees_with_vexRiscv`, `<= std3`):**
Universal bit-level decoder agreement between `Kraken.RISCV` and Baochip-1x's live Quartz
`VexRiscvAxi4` decoder (`Arch/VexRiscv/Decode` / `DecodeSpecs`):
1. Every 32-bit word `w` accepted by `Kraken.RISCV.decode32 .RV32 w = some ins` (RV32IM +
   `FENCE`/`FENCE.I` + `CFLUSH_D_L1` + RV32A `LR_W`/`SC_W`/`AMO_W` + `Zicsr` +
   `MRET`/`WFI`/`ECALL`/`EBREAK`) is accepted by live `DecodeSpecs.rv32LegalEval w = 1#1`.
2. Every 16-bit halfword `c` expanded by `Kraken.RISCV.expandRvc .RV32 c = some w` expands
   bit-for-bit identically under live `DecodeSpecs.rvcDecompEval c = w` AND satisfies
   `DecodeSpecs.rv32LegalEval w = 1#1`.
3. Consequently, every 16-bit halfword accepted by `Kraken.RISCV.decode16 .RV32` expands to a
   word accepted by live `DecodeSpecs.rv32LegalEval`. -/
public theorem bao1xBoot0_decode_agrees_with_vexRiscv :
    (∀ (w : BitVec 32) (ins : Kraken.RISCV.Instr),
      Kraken.RISCV.decode32 .RV32 w = some ins →
      DecodeSpecs.rv32LegalEval w = 1#1) ∧
    (∀ (c : BitVec 16) (w : BitVec 32),
      Kraken.RISCV.expandRvc .RV32 c = some w →
      DecodeSpecs.rvcDecompEval c = w ∧ DecodeSpecs.rv32LegalEval w = 1#1) ∧
    (∀ (c : BitVec 16) (ins : Kraken.RISCV.Instr),
      Kraken.RISCV.decode16 .RV32 c = some ins →
      DecodeSpecs.rv32LegalEval (DecodeSpecs.rvcDecompEval c) = 1#1) := by
  have h32 : ∀ (w : BitVec 32) (ins : Kraken.RISCV.Instr),
      Kraken.RISCV.decode32 .RV32 w = some ins → DecodeSpecs.rv32LegalEval w = 1#1 := by
    intro w ins h
    rw [DecodeSpecs.rv32Legal_eq_isa]
    exact decode32_rv32_implies_isa_or_dcache w ins h
  have h16 : ∀ (c : BitVec 16) (w : BitVec 32),
      Kraken.RISCV.expandRvc .RV32 c = some w →
      DecodeSpecs.rvcDecompEval c = w ∧ DecodeSpecs.rv32LegalEval w = 1#1 := by
    intro c w h
    obtain ⟨hK, rfl⟩ := expandRvc_some_eq_spec c w h
    cases hR : Rv32DecodeRef.rvcLegal c with
    | true =>
      have ⟨heq, hleg⟩ := DecodeSpecs.rvcDecomp_eq_expandSpec c hR
      exact ⟨heq, heq ▸ hleg⟩
    | false =>
      obtain ⟨hq, hf, hrd⟩ := kraken_rvcLegal_diff_hint c hK hR
      exact rvcDecomp_hint_lui c hq hf hrd
  refine ⟨h32, h16, fun c ins h => ?_⟩
  unfold Kraken.RISCV.decode16 at h
  cases hx : Kraken.RISCV.expandRvc .RV32 c with
  | none => rw [hx] at h; cases h
  | some w =>
    obtain ⟨heq, hleg⟩ := h16 c w hx
    rw [heq]; exact hleg

/-! ## 3. Axiom Hygiene Audit (`<= std3`, zero `sorry`, zero `native_decide`, zero `bv_decide`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_mmio_aperture_routing'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_mmio_aperture_routing

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_decode_agrees_with_vexRiscv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_decode_agrees_with_vexRiscv

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
