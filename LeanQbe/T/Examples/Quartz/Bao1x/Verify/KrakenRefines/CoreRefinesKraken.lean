/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.ByteSem
public import Kraken.RISCV.OmniSemantics
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.WbToKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeAuxPreserve
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x End-to-End Core-to-Kraken Refinement (Connection Theorem 2A)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CoreRefinesKraken`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning (`<= std3`) Milestone 3
Connection Theorem 2A gluing `PipeAuxPreserve` (`FullCoreInv`, `fullCoreInv_of_cleanEntry`,
`fullCoreInv_preserve`) and `WbToKraken` (`Bao1xKrakenRel`,
`coreBusStep_commit_refines_kraken_byteStep1`, `coreBusStep_stutter_preserves_kraken_rel`,
`coreTrace_sound_of_kraken_eventually_at_ra`) into end-to-end processor correctness for both
`Core.stepCpuAclk` (`CoreBusStep`) and 3-clock-domain `Core.qVexRiscvCore` (`VexCoreBusStep`)
against `Kraken.RISCV.byteStep1 .rv32im`:

1. **Static Decidable Image Properties & NOP-Padded Code Memory:**
   `nopPad16`, `PhysMemHasBytesNopPad`, `imgAllBareMModeBool`, `imgAllStoresFullWordBool`,
   `StaticImgOk`, and soundness lemmas for kernel-reducible image verification.
2. **Bundled Step Guard & Discharge Helpers (`CoreStepGuard`):**
   Bundles the 5 minimal side conditions of `fullCoreInv_preserve` with clean helper lemmas
   discharging them from `FullCoreInv`, static image checks, and `Kraken.RISCV.byteStep1` safety.
3. **Single-Step & Multi-Step `CoreBusStep` Refinement (`coreBusStep_refines_kraken_step`,
   `bao1xCore_trace_fullInv`, `bao1xCore_sound_of_kraken_eventually`):**
   Transfers every `Kraken.Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)` postcondition
   directly to live hardware architectural registers and memory at return address `ra`.
4. **3-Clock-Domain `Core.qVexRiscvCore` Refinement (`bao1xVexCore_sound_of_kraken_eventually`):**
   Lifts Connection Theorem 2A to `VexCoreBusStep` with `DebugAclkIdle` preservation.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete

/-! ## 1. Static Decidable Image Properties & NOP-Padded Code Memory -/

/-- Canonical RV32I `ADDI x0, x0, 0` NOP word (`0x00000013`). -/
private def nopWord32 : BitVec 32 := 0x00000013#32

/-- 16 bytes (4 little-endian `0x00000013` words) of trailing RV32I NOP padding. -/
@[expose] def nopPad16 : ByteArray :=
  ByteArray.mk #[
    0x13, 0x00, 0x00, 0x00,
    0x13, 0x00, 0x00, 0x00,
    0x13, 0x00, 0x00, 0x00,
    0x13, 0x00, 0x00, 0x00]

/-- Code memory `codeMem` contains `img` at `baseAddr` followed by `padBytes` bytes of 4B-aligned
RV32I NOP (`0x00000013`) padding for safe speculative instruction fetch past the image end. -/
private def PhysMemHasBytesNopPad (codeMem : PhysMem) (baseAddr : BitVec 32) (img : ByteArray)
    (padBytes : Nat := 16) : Prop :=
  PhysMemHasBytes codeMem baseAddr img ∧
  ∀ pc : BitVec 32, pc.toNat % 4 = 0 →
    baseAddr.toNat + img.size ≤ pc.toNat →
    pc.toNat < baseAddr.toNat + img.size + padBytes →
    codeMem.readWord32 pc = nopWord32

private theorem bv8_append4_eq_nop :
    (0x00#8 : BitVec 8) ++ (0x00#8 : BitVec 8) ++ (0x00#8 : BitVec 8) ++ (0x13#8 : BitVec 8) =
      nopWord32 := by
  decide

private theorem nopPad16_byte (k : Nat) (hk : k < 16) :
    (nopPad16[k]'(by change k < 16; exact hk)).toBitVec =
      if k % 4 = 0 then 0x13#8 else 0x00#8 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Appending `nopPad16` to `img` in `codeMem` yields `PhysMemHasBytesNopPad codeMem baseAddr img`.
-/
private theorem physMemHasBytesNopPad_of_append_nopPad16
    {codeMem : PhysMem} {baseAddr : BitVec 32} {img : ByteArray}
    (hHas : PhysMemHasBytes codeMem baseAddr (img ++ nopPad16))
    (hMod4 : img.size % 4 = 0)
    (hBase4 : baseAddr.toNat % 4 = 0) :
    PhysMemHasBytesNopPad codeMem baseAddr img 16 := by
  have hPadSz : nopPad16.size = 16 := rfl
  have hTotSz : (img ++ nopPad16).size = img.size + 16 := by
    rw [ByteArray.size_append, hPadSz]
  constructor
  · intro i hi
    have hi' : i < (img ++ nopPad16).size := by rw [hTotSz]; omega
    have hEq := hHas i hi'
    have hGet : (img ++ nopPad16)[i]'hi' = img[i]'hi := by
      simp [ByteArray.getElem_append_left hi]
    rwa [hGet] at hEq
  · intro pc hPc4 hLo hHi
    let off := pc.toNat - baseAddr.toNat
    have hOffGe : img.size ≤ off := by omega
    have hOffLt : off + 4 ≤ img.size + 16 := by omega
    have hByte : ∀ j < 4, codeMem (pc + BitVec.ofNat 32 j) =
        if j = 0 then 0x13#8 else 0x00#8 := by
      intro j hj
      have hIdxLt : off + j < (img ++ nopPad16).size := by rw [hTotSz]; omega
      have hAddr : pc + BitVec.ofNat 32 j = baseAddr + BitVec.ofNat 32 (off + j) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hAddr, hHas (off + j) hIdxLt]
      have hGe : img.size ≤ off + j := by omega
      have hSubLt : off + j - img.size < nopPad16.size := by rw [hPadSz]; omega
      have hGet : (img ++ nopPad16)[off + j]'hIdxLt = nopPad16[off + j - img.size]'hSubLt := by
        simp [ByteArray.getElem_append_right hGe]
      rw [hGet, nopPad16_byte (off + j - img.size) (by rw [hPadSz] at hSubLt; exact hSubLt)]
      have hModEq : (off + j - img.size) % 4 = j := by omega
      rw [hModEq]
    unfold PhysMem.readWord32
    have h0 := hByte 0 (by decide); simp only [BitVec.add_zero, ↓reduceIte] at h0
    have h1 := hByte 1 (by decide); simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at h1
    have h2 := hByte 2 (by decide); simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at h2
    have h3 := hByte 3 (by decide); simp only [show (3 : Nat) ≠ 0 by decide, ↓reduceIte] at h3
    rw [h0, h1, h2, h3]
    exact bv8_append4_eq_nop

/-- Decidable `Bool` checker for `IsBareMModeRv32imInst`. -/
@[expose] def isBareMModeRv32imInstBool (inst : BitVec 32) : Bool :=
  let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)
  let c := d.ctrl
  (inst.extractLsb' 0 2 == 3#2) && (d.legal == 1#1) && (c.isCsr == 0#1) &&
  (c.isAes == 0#1) && (!(c.memEn == 1#1) || ((c.memLrsc == 0#1) && (c.memAmo == 0#1))) &&
  (c.memMgmt == 0#1) && (c.isSfenceVma == 0#1) && (c.isSfenceVma2 == 0#1) &&
  (match c.envCtrl with | .none => true | _ => false) && (DecodeSpecs.isFenceI inst == 0#1)

private theorem isBareMModeRv32imInst_of_bool {inst : BitVec 32}
    (h : isBareMModeRv32imInstBool inst = true) :
    IsBareMModeRv32imInst inst := by
  unfold isBareMModeRv32imInstBool at h
  unfold IsBareMModeRv32imInst
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  have hMemLA :
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn = 1#1 →
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memLrsc = 0#1 ∧
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memAmo = 0#1 := by
    intro hEn
    rcases h5 with hNe | hLA
    · exact absurd hEn hNe
    · exact hLA
  have hEnv :
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.envCtrl = .none := by
    cases hE : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.envCtrl <;>
      simp [hE] at h9 ⊢
  exact ⟨h1, h2, h3, h4, hMemLA, h6, h7, h8, hEnv, h10⟩

/-- Decidable `Bool` checker ensuring that any BTFN-predicted branch/JAL offset is 4B-aligned. -/
@[expose] def btfnOffsetAlignedBool (inst : BitVec 32) : Bool :=
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
  if c.predBranched == 1#1 then
    let instHi := inst.extractLsb' 7 25
    let off :=
      match c.branchCtrl with
      | .jal =>
        (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp
      | _ =>
        (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp
    off.extractLsb' 0 2 == 0#2
  else true

private theorem bv32_add_extract02_zero {a b : BitVec 32}
    (ha : a.extractLsb' 0 2 = 0#2) (hb : b.extractLsb' 0 2 = 0#2) :
    (a + b).extractLsb' 0 2 = 0#2 := by
  have ha' : a.toNat % 4 = 0 := by
    have h := congrArg BitVec.toNat ha; simpa [BitVec.extractLsb'_toNat] using h
  have hb' : b.toNat % 4 = 0 := by
    have h := congrArg BitVec.toNat hb; simpa [BitVec.extractLsb'_toNat] using h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_add]
  simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat]
  omega

private theorem btfnPredNextPc_aligned_of_bool {pc inst : BitVec 32}
    (hPc : pc.extractLsb' 0 2 = 0#2) (hOff : btfnOffsetAlignedBool inst = true) :
    (btfnPredNextPc pc inst).extractLsb' 0 2 = 0#2 := by
  unfold btfnOffsetAlignedBool at hOff
  unfold btfnPredNextPc
  dsimp only at hOff ⊢
  by_cases hPred : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.predBranched =
      1#1
  · simp only [hPred, beq_self_eq_true, ↓reduceIte] at hOff ⊢
    cases hBr : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl <;>
      simp only [hBr, beq_iff_eq, ↓reduceIte, reduceCtorEq] at hOff ⊢ <;>
      exact bv32_add_extract02_zero hPc hOff
  · simp only [hPred, ↓reduceIte]
    exact bv32_add_extract02_zero hPc (by decide)

private theorem isBareMModeRv32imInst_nop : IsBareMModeRv32imInst nopWord32 :=
  isBareMModeRv32imInst_of_bool (by decide)

private theorem isBareMModeRv32imInstBool_jal_pos4 :
    isBareMModeRv32imInstBool 0x0040006f#32 = true := by decide

private theorem isBareMModeRv32imInstBool_jal_neg192 :
    isBareMModeRv32imInstBool 0xf41ff06f#32 = true := by decide

private theorem btfnPredNextPc_nop_aligned (pc : BitVec 32) (hAl : pc.extractLsb' 0 2 = 0#2) :
    (btfnPredNextPc pc nopWord32).extractLsb' 0 2 = 0#2 :=
  btfnPredNextPc_aligned_of_bool hAl (by decide)

/-- Decidable `Bool` checker ensuring every store word (`memEn = 1 ∧ memWr = 1`) is `SW`
(`funct3 = 2#3`). -/
@[expose] def isFullWordIfStoreBool (inst : BitVec 32) : Bool :=
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
  if c.memEn == 1#1 && c.memWr == 1#1 then
    inst.extractLsb' 12 3 == 2#3
  else true

/-- Pure structural recursion over all 4B-aligned 32-bit little-endian words of `img`. -/
@[expose] def imgAllWordsLoop (p : BitVec 32 → Bool) (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 => p (readU32LE img (4 * k)) && imgAllWordsLoop p img k

/-- Checks that `img.size % 4 = 0` and every 4B-aligned 32-bit word in `img` satisfies `p`. -/
@[expose] def imgAllWordsBool (p : BitVec 32 → Bool) (img : ByteArray) : Bool :=
  (img.size % 4 == 0) && imgAllWordsLoop p img (img.size / 4)

private theorem imgAllWordsLoop_spec {p : BitVec 32 → Bool} {img : ByteArray} :
    ∀ (n : Nat), imgAllWordsLoop p img n = true →
      ∀ (k : Nat), k < n → p (readU32LE img (4 * k)) = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    unfold imgAllWordsLoop at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact imgAllWordsLoop_spec n h.2 k hlt
    · exact h.1

theorem imgAllWordsBool_spec {p : BitVec 32 → Bool} {img : ByteArray}
    (h : imgAllWordsBool p img = true) :
    img.size % 4 = 0 ∧
    ∀ (off : Nat), off % 4 = 0 → off + 4 ≤ img.size → p (readU32LE img off) = true := by
  unfold imgAllWordsBool at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun off hOff4 hLe => ?_⟩
  have hkLt : off / 4 < img.size / 4 := by omega
  have hEq : 4 * (off / 4) = off := by omega
  have hp := imgAllWordsLoop_spec (img.size / 4) h.2 (off / 4) hkLt
  rwa [hEq] at hp

/-- Decidable `Bool` checker: every 4B-aligned word in `img` is a legal bare-M-mode RV32IM
instruction with 4B-aligned BTFN target offset. -/
@[expose] def imgAllBareMModeBool (img : ByteArray) : Bool :=
  imgAllWordsBool (fun w => isBareMModeRv32imInstBool w && btfnOffsetAlignedBool w) img

/-- Decidable `Bool` checker: every store word in `img` is full-word `SW` (`funct3 = 2#3`). -/
@[expose] def imgAllStoresFullWordBool (img : ByteArray) : Bool :=
  imgAllWordsBool isFullWordIfStoreBool img

/-- Bundled static decidable image properties for M4 binary verification. -/
private def StaticImgOk (img : ByteArray) : Prop :=
  imgAllBareMModeBool img = true ∧ imgAllStoresFullWordBool img = true

private theorem bv8_append4_assoc_crk (b3 b2 b1 b0 : BitVec 8) :
    b3 ++ (b2 ++ (b1 ++ b0)) = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  grind

private theorem readU32LE_eq_readWord32_crk {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hGe : baseAddr.toNat ≤ pc.toNat)
    (h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ img.size) :
    readU32LE img (pc.toNat - baseAddr.toNat) = codeMem.readWord32 pc := by
  let off := pc.toNat - baseAddr.toNat
  have hnw := hM2.no_wrap
  have hByte : ∀ k < 4, (byteAt img (off + k)).toBitVec = codeMem (pc + BitVec.ofNat 32 k) := by
    intro k hk
    have hlt : off + k < img.size := by omega
    have hAddr : pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hAddr, hImg (off + k) hlt]
    simp [byteAt, hlt]
  unfold readU32LE PhysMem.readWord32
  have h0 := hByte 0 (by decide); simp only [Nat.add_zero, BitVec.add_zero] at h0
  rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  exact bv8_append4_assoc_crk _ _ _ _

private theorem pc_mod4_of_extract02_crk {pc : BitVec 32} (h : pc.extractLsb' 0 2 = 0#2) :
    pc.toNat % 4 = 0 := by
  have hn := congrArg BitVec.toNat h
  simpa [BitVec.extractLsb'_toNat] using hn

/-- Any 4B-aligned word in `img` (when `imgAllBareMModeBool img = true`) is bare-M-mode RV32IM
with 4B-aligned BTFN prediction. -/
theorem imgAllBareMModeBool_word_ok {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hOk : imgAllBareMModeBool img = true)
    (hAl : pc.extractLsb' 0 2 = 0#2)
    (hRange : AddrInRange baseAddr img.size pc) :
    IsBareMModeRv32imInst (codeMem.readWord32 pc) ∧
    (btfnPredNextPc pc (codeMem.readWord32 pc)).extractLsb' 0 2 = 0#2 := by
  obtain ⟨hSz4, hAll⟩ := imgAllWordsBool_spec hOk
  have hPc4 := pc_mod4_of_extract02_crk hAl
  have hOff4 : (pc.toNat - baseAddr.toNat) % 4 = 0 := by omega
  have h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ img.size := by
    have h1 := hRange.1; have h2 := hRange.2; omega
  have hWordEq := readU32LE_eq_readWord32_crk hImg hM2 hRange.1 h4
  have hp := hAll (pc.toNat - baseAddr.toNat) hOff4 h4
  rw [hWordEq, Bool.and_eq_true] at hp
  exact ⟨isBareMModeRv32imInst_of_bool hp.1, btfnPredNextPc_aligned_of_bool hAl hp.2⟩

/-- Extends `imgAllBareMModeBool_word_ok` across the trailing NOP pad `[baseAddr, baseAddr +
img.size + padBytes)`. -/
private theorem imgAllBareMModeBool_nopPad_word_ok {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray} {padBytes : Nat}
    (hPad : PhysMemHasBytesNopPad codeMem baseAddr img padBytes)
    (hM2 : InM2Aperture baseAddr img.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hOk : imgAllBareMModeBool img = true)
    (hAl : pc.extractLsb' 0 2 = 0#2)
    (hLo : baseAddr.toNat ≤ pc.toNat)
    (hHi : pc.toNat < baseAddr.toNat + img.size + padBytes) :
    IsBareMModeRv32imInst (codeMem.readWord32 pc) ∧
    (btfnPredNextPc pc (codeMem.readWord32 pc)).extractLsb' 0 2 = 0#2 := by
  by_cases hIn : pc.toNat < baseAddr.toNat + img.size
  · exact imgAllBareMModeBool_word_ok hPad.1 hM2 hBase4 hOk hAl ⟨hLo, hIn⟩
  · have hGe : baseAddr.toNat + img.size ≤ pc.toNat := by omega
    have hNop := hPad.2 pc (pc_mod4_of_extract02_crk hAl) hGe hHi
    rw [hNop]
    exact ⟨isBareMModeRv32imInst_nop, btfnPredNextPc_nop_aligned pc hAl⟩

/-! ## 2. Bundled Step Guard (`CoreStepGuard`) & Discharge Helpers -/

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Bundled semantic side conditions required for one `CoreBusStep` preservation of `FullCoreInv`
(`fullCoreInv_preserve`). -/
structure CoreStepGuard (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (g : PipeGhost) : Prop where
  decInImg :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
    let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
    pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧ IsBareMModeRv32imInst inst
  decAccessOk :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
    let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    let rs1 := g.archReg3 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
    let rs2 := g.archReg3 ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25, srcOut, ()))
    (c.memEn = 1#1 →
      Lsu.lsuIsMisalignedMod.eval
        (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ()) = 0#1 ∧
      InM2Addr srcOut.2.2.1) ∧
    (c.memEn = 0#1 → brOut.branchDo = 1#1 →
      (BitVec.cast (by decide : 31 + 1 = 32) (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2)
  decUnusedReg :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
    let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)
    let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
    let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
    (d.rs1Use = 0#1 →
      (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
        ex.inst.extractLsb' 7 5 = inst.extractLsb' 15 5 → ex.ctrl.bypEx = 1#1) ∧
      (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 →
        mem.inst.rd = inst.extractLsb' 15 5 → mem.ctrl.bypMem = 1#1)) ∧
    (d.rs2Use = 0#1 →
      (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
        ex.inst.extractLsb' 7 5 = inst.extractLsb' 20 5 → ex.ctrl.bypEx = 1#1) ∧
      (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 →
        mem.inst.rd = inst.extractLsb' 20 5 → mem.ctrl.bypMem = 1#1))
  fullWord :
    ∀ w, g.wbG = some w → w.isStore = true → InM2Addr w.storeAddr ∧ w.storeMask = 0xF#4
  btfnAligned :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
    (btfnPredNextPc (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
      qget((icDecode (cpuICache s.1)) .fetchData)).extractLsb' 0 2 = 0#2

private theorem sw_mask_full_of_aligned (vaLo2 : BitVec 2)
    (hAl : Lsu.lsuIsMisalignedMod.eval (vaLo2, 2#2, ()) = 0#1) :
    Lsu.lsuByteMaskMod.eval (vaLo2, 2#2, ()) = 0xF#4 := by
  revert vaLo2 hAl; decide

private theorem extract12_2_of_funct3_2 {inst : BitVec 32} (h : inst.extractLsb' 12 3 = 2#3) :
    inst.extractLsb' 12 2 = 2#2 := by
  have h1 : (inst.extractLsb' 12 3).extractLsb' 0 2 = inst.extractLsb' 12 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]
  rw [← h1, h]; decide

/-- Discharges `CoreStepGuard.fullWord` from `FullCoreInv` and `imgAllStoresFullWordBool`. -/
theorem fullWord_of_fullCoreInv_static
    {img : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv img baseAddr s env g)
    (hM2 : InM2Aperture baseAddr img.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hSwOk : imgAllStoresFullWordBool img = true)
    (hWbInImg : ∀ w, g.wbG = some w → w.isStore = true → AddrInRange baseAddr img.size w.pc) :
    ∀ w, g.wbG = some w → w.isStore = true → InM2Addr w.storeAddr ∧ w.storeMask = 0xF#4 := by
  intro w hWG hSt
  have hWs := hFull.pipe.stageSpec.wbSpec w hWG
  have hStDef := hWs.isStoreDef; rw [hSt] at hStDef
  have hMem1 : w.ctrl.memEn = 1#1 := by
    rcases bv1_cases w.ctrl.memEn with h0 | h1
    · rw [h0] at hStDef; simp at hStDef
    · exact h1
  have hWr1 : w.ctrl.memWr = 1#1 := by
    rcases bv1_cases w.ctrl.memWr with h0 | h1
    · rw [h0] at hStDef; simp at hStDef
    · exact h1
  have hMs := hWs.memStageBMatch hMem1
  have hEx := hWs.execMatch.2
  dsimp only [InstExecMatchesDatapath] at hEx
  have hMem1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn = 1#1 :=
    hMem1
  simp only [hMem1', ↓reduceIte] at hEx
  have hAddrEq : w.storeAddr = (evalQFns AluBranchShift.srcPluginFn (0#1,
      g.archReg0 ⟨(w.inst.extractLsb' 15 5).toNat, (w.inst.extractLsb' 15 5).isLt⟩,
      g.archReg0 ⟨(w.inst.extractLsb' 20 5).toNat, (w.inst.extractLsb' 20 5).isLt⟩,
      w.pc, w.inst.extractLsb' 7 25, w.ctrl.src1Ctrl.toQ, w.ctrl.src2Ctrl.toQ,
      w.ctrl.src2ForceZero, w.ctrl.srcLessUns, w.ctrl.srcUseSubLess, ())).2.2.1 := by
    rw [hMs.2.1, hWs.rs1Match, hWs.rs2Match]
  have hInM2 : InM2Addr w.storeAddr := by rw [hAddrEq]; exact hEx.2.1
  have hMis0 : Lsu.lsuIsMisalignedMod.eval
      (w.storeAddr.extractLsb' 0 2, w.inst.extractLsb' 12 2, ()) = 0#1 := by
    have hF3 : (w.inst.extractLsb' 12 3).extractLsb' 0 2 = w.inst.extractLsb' 12 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]
    rw [hAddrEq, ← hF3]; exact hEx.1
  obtain ⟨hSz4, hAllSw⟩ := imgAllWordsBool_spec hSwOk
  have hRange := hWbInImg w hWG hSt
  have hPc4 := pc_mod4_of_extract02_crk hWs.pcAligned
  have hOff4 : (w.pc.toNat - baseAddr.toNat) % 4 = 0 := by omega
  have h4 : (w.pc.toNat - baseAddr.toNat) + 4 ≤ img.size := by
    have h1 := hRange.1; have h2 := hRange.2; omega
  have hWordEq : readU32LE img (w.pc.toNat - baseAddr.toNat) = w.inst :=
    (readU32LE_eq_readWord32_crk hFull.pipe.codeMemHasImg hM2 hRange.1 h4).trans hWs.fetchedCode
  have hSwW := hAllSw (w.pc.toNat - baseAddr.toNat) hOff4 h4
  rw [hWordEq] at hSwW
  unfold isFullWordIfStoreBool at hSwW
  have hF3Eq : w.inst.extractLsb' 12 3 = 2#3 := by
    simp only [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn =
        1#1 from hMem1,
      show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memWr =
        1#1 from hWr1,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hSwW
    exact hSwW
  have hSz2 : w.inst.extractLsb' 12 2 = 2#2 := extract12_2_of_funct3_2 hF3Eq
  refine ⟨hInM2, ?_⟩
  unfold StageGhostEntry.storeMask
  rw [hSz2] at hMis0 ⊢
  exact sw_mask_full_of_aligned _ hMis0

/-- Discharges `CoreStepGuard.decInImg` and `CoreStepGuard.btfnAligned` from
`PhysMemHasBytesNopPad` and `imgAllBareMModeBool`. -/
private theorem decInImg_and_btfnAligned_of_nopPad
    {img : ByteArray} {baseAddr : BitVec 32} {padBytes : Nat}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    (hPad : PhysMemHasBytesNopPad env.codeMem baseAddr img padBytes)
    (hM2 : InM2Aperture baseAddr img.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hBareOk : imgAllBareMModeBool img = true)
    (hDecFetch :
      (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
      pc.extractLsb' 0 2 = 0#2 ∧
      env.codeMem.readWord32 pc = qget((icDecode (cpuICache s.1)) .fetchData) ∧
      baseAddr.toNat ≤ pc.toNat ∧ pc.toNat < baseAddr.toNat + img.size + padBytes) :
    ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
      let inst := qget((icDecode (cpuICache s.1)) .fetchData)
      pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧ IsBareMModeRv32imInst inst) ∧
    ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      (btfnPredNextPc (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
        qget((icDecode (cpuICache s.1)) .fetchData)).extractLsb' 0 2 = 0#2) := by
  constructor
  · intro hS2 hHv
    obtain ⟨hAl, hEq, hLo, hHi⟩ := hDecFetch hS2 hHv
    have hOk := imgAllBareMModeBool_nopPad_word_ok hPad hM2 hBase4 hBareOk hAl hLo hHi
    exact ⟨hAl, hEq, hEq ▸ hOk.1⟩
  · intro hS2 hHv
    obtain ⟨hAl, hEq, hLo, hHi⟩ := hDecFetch hS2 hHv
    have hOk := imgAllBareMModeBool_nopPad_word_ok hPad hM2 hBase4 hBareOk hAl hLo hHi
    exact hEq ▸ hOk.2

private theorem regsAgree32_x0_crk {regs : Fin 32 → BitVec 32} {kr : RegFile 32}
    (h : regsAgree32 regs kr) : regs ⟨0, by decide⟩ = 0#32 :=
  (h .x0).symm.trans (RegFile.get_x0 kr)

private theorem int64_ofBitVec_zeroExtend_toNat_crk (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  change (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.toNat = x.toNat
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx := x.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem int64_ofBitVec_zeroExtend_setWidth_crk (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

private theorem extract02_zero_of_mod4 {x : BitVec 32} (h : x.toNat % 4 = 0) :
    x.extractLsb' 0 2 = 0#2 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat]
  omega

private theorem mem_loadInt_some_head {m : Mem 32} {a : BitVec 32} {n : Nat} {v : Int}
    (hn : 0 < n) (h : Mem.loadInt m a n = some v) : m.get? a ≠ none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    have hRange : List.range (k + 1) = 0 :: (List.range k).map Nat.succ :=
      List.range_succ_eq_map (n := k)
    rw [hRange, List.map_cons, List.mapM_cons] at h
    simp only [id_eq, BitVec.add_zero, Option.pure_def, Option.bind_eq_bind] at h
    cases hg : m.get? a with
    | none => rw [hg] at h; cases h
    | some _ => simp

private def accessStart? : Kraken.RISCV.Effects 32 → Option Nat
  | .require_read_access span _ => some span.lower.val
  | .require_write_access span _ => some span.lower.val
  | _ => none

private theorem accessStart?_require_access_read (addr bytes : BitVec 32)
    (ok : Unit → Kraken.RISCV.Effects 32) :
    accessStart? (Kraken.require_access .require_read_access addr bytes ok) = some addr.toNat := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem accessStart?_require_access_write (addr bytes : BitVec 32)
    (ok : Unit → Kraken.RISCV.Effects 32) :
    accessStart? (Kraken.require_access .require_write_access addr bytes ok) = some addr.toNat := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private def padByteZero (m : Mem 32) (a : BitVec 32) : Mem 32 :=
  match m.get? a with
  | some _ => m
  | none   => m.insert a 0

private def padWordZero (m : Mem 32) (wa : BitVec 32) : Mem 32 :=
  padByteZero (padByteZero (padByteZero (padByteZero m wa) (wa + 1#32)) (wa + 2#32)) (wa + 3#32)

private theorem padByteZero_sub (m : Mem 32) (a : BitVec 32) :
    ∀ k b, m.get? k = some b → (padByteZero m a).get? k = some b := by
  intro k b hk; unfold padByteZero
  cases hg : m.get? a with
  | some _ => exact hk
  | none =>
    have hne : a ≠ k := fun heq => by subst heq; rw [hg] at hk; cases hk
    rw [Std.ExtHashMap.get?_eq_getElem?] at hk ⊢
    change (m.insert a 0)[k]? = some b
    rw [Std.ExtHashMap.getElem?_insert, beq_false_of_ne hne]
    exact hk

private theorem padWordZero_sub (m : Mem 32) (wa : BitVec 32) :
    ∀ k b, m.get? k = some b → (padWordZero m wa).get? k = some b := fun k b hk =>
  padByteZero_sub _ (wa + 3#32) k b
    (padByteZero_sub _ (wa + 2#32) k b
      (padByteZero_sub _ (wa + 1#32) k b (padByteZero_sub m wa k b hk)))

private theorem padByteZero_isSome_self (m : Mem 32) (a : BitVec 32) :
    ((padByteZero m a).get? a).isSome = true := by
  unfold padByteZero
  cases hg : m.get? a with
  | some _ => rw [hg]; rfl
  | none =>
    rw [Std.ExtHashMap.get?_eq_getElem?]
    change ((m.insert a 0)[a]?).isSome = true
    rw [Std.ExtHashMap.getElem?_insert_self]; rfl

private theorem padWordZero_readWord32?_isSome (m : Mem 32) (wa : BitVec 32) :
    (readWord32? (padWordZero m wa) wa).isSome = true := by
  have h0 : ∃ b, (padWordZero m wa).get? wa = some b := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (padByteZero_isSome_self m wa)
    exact ⟨b, padByteZero_sub _ (wa + 3#32) _ _
      (padByteZero_sub _ (wa + 2#32) _ _ (padByteZero_sub _ (wa + 1#32) _ _ hb))⟩
  have h1 : ∃ b, (padWordZero m wa).get? (wa + 1#32) = some b := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (padByteZero_isSome_self _ (wa + 1#32))
    exact ⟨b, padByteZero_sub _ (wa + 3#32) _ _ (padByteZero_sub _ (wa + 2#32) _ _ hb)⟩
  have h2 : ∃ b, (padWordZero m wa).get? (wa + 2#32) = some b := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (padByteZero_isSome_self _ (wa + 2#32))
    exact ⟨b, padByteZero_sub _ (wa + 3#32) _ _ hb⟩
  have h3 : ∃ b, (padWordZero m wa).get? (wa + 3#32) = some b :=
    Option.isSome_iff_exists.mp (padByteZero_isSome_self _ (wa + 3#32))
  rcases h0 with ⟨b0, hb0⟩; rcases h1 with ⟨b1, hb1⟩
  rcases h2 with ⟨b2, hb2⟩; rcases h3 with ⟨b3, hb3⟩
  unfold readWord32?; rw [hb0, hb1, hb2, hb3]; rfl

private theorem mapM_id_mono_crk {α : Type} {f g : Nat → Option α}
    (hfg : ∀ i v, f i = some v → g i = some v) :
    ∀ (xs : List Nat) (ys : List α), (xs.map f).mapM id = some ys → (xs.map g).mapM id = some ys
  | [], _, h => h
  | x :: xs, ys, h => by
    simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind] at h ⊢
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some v =>
      rw [hfx] at h; rw [hfg x v hfx]
      cases hrest : (xs.map f).mapM id with
      | none => rw [hrest] at h; cases h
      | some vs => rw [hrest] at h; rw [mapM_id_mono_crk hfg xs vs hrest]; exact h

private theorem mem_loadInt_mono_crk {m0 m1 : Mem 32}
    (hSub : ∀ a b, m0.get? a = some b → m1.get? a = some b)
    (a : BitVec 32) (n : Nat) {v : Int} (h : Mem.loadInt m0 a n = some v) :
    Mem.loadInt m1 a n = some v := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h ⊢
  cases hlb : ((List.range n).map (fun i => m0.get? (a + BitVec.ofNat 32 i))).mapM id with
  | none => rw [hlb] at h; cases h
  | some bs =>
    rw [hlb] at h
    rw [mapM_id_mono_crk (fun i b hb => hSub (a + BitVec.ofNat 32 i) b hb) (List.range n) bs hlb]
    exact h

private theorem machineData_load_al_mono (addr : BitVec 32) (mw : MemWidth)
    {d0 d1 : MachineData 32} (hSub : ∀ a b, d0.dmem.get? a = some b → d1.dmem.get? a = some b)
    {ret0 ret1 : mw.type → MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 Q1 : MachineState 32 → Prop}
    (hret : ∀ v s0 s1, (ret0 v s0).All Q0 → (ret1 v s1).All Q1)
    (h : (d0.load addr mw ret0).All Q0) :
    (d1.load addr mw ret1).All Q1 := by
  unfold MachineData.load at h ⊢
  split at h
  · exact False.elim h
  · rename_i hnal; simp only [hnal, Bool.false_eq_true, ↓reduceIte]
    unfold Kraken.require_access at h ⊢; dsimp only at h ⊢
    have h0 : (match Mem.loadInt d0.dmem addr mw.bytes with
        | some i => ret0 (BitVec.ofInt mw.bits i) d0
        | none => .nonmem_load d0.dmem addr mw.bits
            fun v dmem => ret0 v { d0 with dmem }).All Q0 := by
      split at h <;> exact h
    cases hld : Mem.loadInt d0.dmem addr mw.bytes with
    | none => rw [hld] at h0; exact False.elim h0
    | some v =>
      rw [hld] at h0
      have hld1 := mem_loadInt_mono_crk hSub addr mw.bytes hld
      split <;> (dsimp only [Kraken.Effects.All]; rw [hld1]; exact hret _ d0 d1 h0)

private theorem machineData_store_al_mono (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
    {d0 d1 : MachineData 32} (hSub : ∀ a b, d0.dmem.get? a = some b → d1.dmem.get? a = some b)
    {ret0 ret1 : MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 Q1 : MachineState 32 → Prop}
    (hret : ∀ s0 s1, (ret0 s0).All Q0 → (ret1 s1).All Q1)
    (h : (d0.store addr v ret0).All Q0) :
    (d1.store addr v ret1).All Q1 := by
  unfold MachineData.store at h ⊢
  split at h
  · exact False.elim h
  · rename_i hnal; simp only [hnal, Bool.false_eq_true, ↓reduceIte]
    unfold Kraken.require_access at h ⊢; dsimp only at h ⊢
    have h0 : (match Mem.loadInt d0.dmem addr mw.bytes with
        | some _ => ret0 { d0 with dmem := Mem.storeInt d0.dmem addr mw.bytes v.toInt }
        | none => .nonmem_store d0.dmem addr v fun dmem => ret0 { d0 with dmem }).All Q0 := by
      split at h <;> exact h
    cases hld : Mem.loadInt d0.dmem addr mw.bytes with
    | none => rw [hld] at h0; exact False.elim h0
    | some i =>
      rw [hld] at h0
      have hld1 := mem_loadInt_mono_crk hSub addr mw.bytes hld
      split <;> (dsimp only [Kraken.Effects.All]; rw [hld1]; exact hret _ _ h0)

private theorem opInterp_al_mono [Kraken.Labels] (op : Operation) (p : Std.Rco Int64)
    {d0 d1 : MachineData 32} (hRegs : d0.regs = d1.regs)
    (hSub : ∀ a b, d0.dmem.get? a = some b → d1.dmem.get? a = some b)
    {next0 next1 : MachineData 32 → Kraken.RISCV.Effects 32}
    {jmp0 jmp1 : Int64 → MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 Q1 : MachineState 32 → Prop}
    (hNext : ∀ s0 s1, (next0 s0).All Q0 → (next1 s1).All Q1)
    (hJmp : ∀ t s0 s1, (jmp0 t s0).All Q0 → (jmp1 t s1).All Q1)
    (h : (op.interp .rv32im p d0 next0 jmp0).All Q0) :
    (op.interp .rv32im p d1 next1 jmp1).All Q1 := by
  rcases d0 with ⟨regs0, dmem0, csrs0⟩
  rcases d1 with ⟨regs1, dmem1, csrs1⟩
  dsimp only at hRegs hSub h ⊢
  subst hRegs
  cases op <;> dsimp only [Operation.interp, MachineData.setReg, MemExpr.eval,
    Config.rv32im, Config.bits, Xlen.bits] at h ⊢
  all_goals first
    | exact hNext _ _ h
    | exact hJmp _ _ _ h
    | exact False.elim h
    | (rename_i _ _ shamt
       cases hdec : decide (shamt < 32) <;> simp only [hdec] at h ⊢
       · exact False.elim h
       · exact hNext _ _ h)
    | (split at h <;> rename_i hb <;>
       first
       | exact False.elim h
       | (simp only [hb]; exact hJmp _ _ _ h)
       | (simp only [hb]; exact hNext _ _ h))
    | exact machineData_load_al_mono _ _ (d0 := ⟨regs0, dmem0, csrs0⟩) (d1 := ⟨regs0, dmem1, csrs1⟩)
        hSub (fun _ _ _ h0 => hNext _ _ h0) h
    | exact machineData_store_al_mono _ _
        (d0 := ⟨regs0, dmem0, csrs0⟩) (d1 := ⟨regs0, dmem1, csrs1⟩)
        hSub hNext h

private theorem machineData_load_accessStart_in_dmem (addr : BitVec 32) (mw : MemWidth)
    {d0 d1 : MachineData 32}
    {ret0 ret1 : mw.type → MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 : MachineState 32 → Prop}
    (h : (d0.load addr mw ret0).All Q0)
    (hDom : ∀ a, d0.dmem.get? a ≠ none → InM2Addr a)
    {a : BitVec 32}
    (hStart : accessStart? (d1.load addr mw ret1) = some a.toNat) :
    InM2Addr a := by
  unfold MachineData.load at h hStart
  split at h
  · exact False.elim h
  · rename_i hnal
    simp only [hnal, Bool.false_eq_true, ↓reduceIte, accessStart?_require_access_read] at hStart
    have hEq : a = addr := BitVec.eq_of_toNat_eq (Option.some.inj hStart).symm
    subst hEq
    unfold Kraken.require_access at h; dsimp only at h
    have h0 : (match Mem.loadInt d0.dmem a mw.bytes with
        | some i => ret0 (BitVec.ofInt mw.bits i) d0
        | none => .nonmem_load d0.dmem a mw.bits
            fun v dmem => ret0 v { d0 with dmem }).All Q0 := by
      split at h <;> exact h
    cases hld : Mem.loadInt d0.dmem a mw.bytes with
    | none => rw [hld] at h0; exact False.elim h0
    | some _ => exact hDom a (mem_loadInt_some_head (by cases mw <;> decide) hld)

private theorem machineData_store_accessStart_in_dmem (addr : BitVec 32) {mw : MemWidth}
    (v : mw.type) {d0 d1 : MachineData 32}
    {ret0 ret1 : MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 : MachineState 32 → Prop}
    (h : (d0.store addr v ret0).All Q0)
    (hDom : ∀ a, d0.dmem.get? a ≠ none → InM2Addr a)
    {a : BitVec 32}
    (hStart : accessStart? (d1.store addr v ret1) = some a.toNat) :
    InM2Addr a := by
  unfold MachineData.store at h hStart
  split at h
  · exact False.elim h
  · rename_i hnal
    simp only [hnal, Bool.false_eq_true, ↓reduceIte, accessStart?_require_access_write] at hStart
    have hEq : a = addr := BitVec.eq_of_toNat_eq (Option.some.inj hStart).symm
    subst hEq
    unfold Kraken.require_access at h; dsimp only at h
    have h0 : (match Mem.loadInt d0.dmem a mw.bytes with
        | some _ => ret0 { d0 with dmem := Mem.storeInt d0.dmem a mw.bytes v.toInt }
        | none => .nonmem_store d0.dmem a v fun dmem => ret0 { d0 with dmem }).All Q0 := by
      split at h <;> exact h
    cases hld : Mem.loadInt d0.dmem a mw.bytes with
    | none => rw [hld] at h0; exact False.elim h0
    | some _ => exact hDom a (mem_loadInt_some_head (by cases mw <;> decide) hld)

private theorem opInterp_accessStart_in_dmem [Kraken.Labels] (op : Operation) (p : Std.Rco Int64)
    {d0 d1 : MachineData 32} (hRegs : d0.regs = d1.regs)
    {next0 next1 : MachineData 32 → Kraken.RISCV.Effects 32}
    {jmp0 jmp1 : Int64 → MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 : MachineState 32 → Prop}
    (h : (op.interp .rv32im p d0 next0 jmp0).All Q0)
    (hDom : ∀ a, d0.dmem.get? a ≠ none → InM2Addr a)
    (hNextNone : ∀ s, accessStart? (next1 s) = none)
    (hJmpNone : ∀ t s, accessStart? (jmp1 t s) = none)
    {a : BitVec 32}
    (hStart : accessStart? (op.interp .rv32im p d1 next1 jmp1) = some a.toNat) :
    InM2Addr a := by
  rcases d0 with ⟨regs0, dmem0, csrs0⟩
  rcases d1 with ⟨regs1, dmem1, csrs1⟩
  dsimp only at hRegs h hDom hStart
  subst hRegs
  cases op <;> dsimp only [Operation.interp, MachineData.setReg, MemExpr.eval,
    Config.rv32im, Config.bits, Xlen.bits] at h hStart
  all_goals first
    | (rw [hNextNone] at hStart; cases hStart)
    | (rw [hJmpNone] at hStart; cases hStart)
    | exact False.elim h
    | (rename_i _ _ shamt
       cases hdec : decide (shamt < 32) <;> simp only [hdec] at h hStart
       · exact False.elim h
       · rw [hNextNone] at hStart; cases hStart)
    | (split at h <;> rename_i hb <;>
       first
       | exact False.elim h
       | (simp only [hb, Bool.false_eq_true, ↓reduceIte] at hStart;
          rw [hJmpNone] at hStart; cases hStart)
       | (simp only [hb, Bool.false_eq_true, ↓reduceIte] at hStart;
          rw [hNextNone] at hStart; cases hStart))
    | exact machineData_load_accessStart_in_dmem _ _ (d0 := ⟨regs0, dmem0, csrs0⟩)
        (d1 := ⟨regs0, dmem1, csrs1⟩) h hDom hStart
    | exact machineData_store_accessStart_in_dmem _ _ (d0 := ⟨regs0, dmem0, csrs0⟩)
        (d1 := ⟨regs0, dmem1, csrs1⟩) h hDom hStart

/-- Discharges `CoreStepGuard.decAccessOk` (both load/store alignment & M2 bounds AND branch
target alignment) directly from `Kraken.RISCV.byteStep1 .rv32im img baseAddr ks Q` and M2 domain
containment of `ks.data.dmem`. -/
theorem decAccessOk_of_kraken_byteStep1
    {img : ByteArray} {baseAddr pc inst : BitVec 32}
    {codeMem : PhysMem} {regs : Fin 32 → BitVec 32}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hFetch : codeMem.readWord32 pc = inst)
    (hRange : AddrInRange baseAddr img.size pc)
    (hAl : pc.extractLsb' 0 2 = 0#2)
    (hBare : IsBareMModeRv32imInst inst)
    (hRegs : regsAgree32 regs ks.data.regs)
    (hPc : ks.pc = Int64.ofBitVec (pc.zeroExtend 64))
    (hDom : ∀ a, ks.data.dmem.get? a ≠ none → InM2Addr a)
    (hKrStep : Kraken.RISCV.byteStep1 .rv32im img baseAddr ks Q) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    let rs1 := regs ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
    let rs2 := regs ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25, srcOut, ()))
    (c.memEn = 1#1 →
      Lsu.lsuIsMisalignedMod.eval
        (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ()) = 0#1 ∧
      InM2Addr srcOut.2.2.1) ∧
    (c.memEn = 0#1 → brOut.branchDo = 1#1 →
      (BitVec.cast (by decide : 31 + 1 = 32) (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2) := by
  have hAligned : pc.toNat % 4 = 0 := pc_mod4_of_extract02_crk hAl
  have hIn : pcInImage baseAddr img.size ks.pc := by
    rw [hPc]
    have hnw := hM2.no_wrap
    refine ⟨by omega, ?_, ?_⟩
    · rw [int64_ofBitVec_zeroExtend_toNat_crk]; exact hRange.1
    · rw [int64_ofBitVec_zeroExtend_toNat_crk]; exact hRange.2
  have hAlKs : ks.pc.toUInt64.toNat % 4 = 0 := by
    rw [hPc, int64_ofBitVec_zeroExtend_toNat_crk]; exact hAligned
  have hUnpack : (ks.pc.toUInt64.toNat - baseAddr.toNat) + 4 ≤ img.size ∧
      ∃ ins, decode32 .RV32 (readU32LE img (ks.pc.toUInt64.toNat - baseAddr.toNat)) = some ins ∧
        (execDecoded .rv32im ks 4 ins .done).All Q := by
    unfold byteStep1 stepB at hKrStep
    simp only [hIn, Config.rv32im, Config.ialign, Bool.false_eq_true, ↓reduceIte, hAlKs] at hKrStep
    split at hKrStep
    · split at hKrStep
      · split at hKrStep
        · rename_i h4
          cases hdec : decode32 .RV32 (readU32LE img (ks.pc.toUInt64.toNat - baseAddr.toNat)) with
          | none => rw [hdec] at hKrStep; exact False.elim hKrStep
          | some ins => rw [hdec] at hKrStep; exact ⟨h4, ins, rfl, hKrStep⟩
        · exact False.elim hKrStep
      · exact False.elim hKrStep
    · exact False.elim hKrStep
  obtain ⟨h4, ins, hdecImg, hexec⟩ := hUnpack
  have hPcNat : ks.pc.toUInt64.toNat = pc.toNat := by
    rw [hPc, int64_ofBitVec_zeroExtend_toNat_crk]
  rw [hPcNat] at h4 hdecImg
  have hWordEq : readU32LE img (pc.toNat - baseAddr.toNat) = inst :=
    (readU32LE_eq_readWord32_crk hImg hM2 hRange.1 h4).trans hFetch
  have hdec : decode32 .RV32 inst = some ins := by rwa [← hWordEq]
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
  let rs1 := regs ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
  let rs2 := regs ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
  let srcOut := evalQFns AluBranchShift.srcPluginFn
    (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
     c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
  let wa : BitVec 32 := srcOut.2.2.1 &&& ~~~3#32
  let dmemPad : Mem 32 := padWordZero ks.data.dmem wa
  let sFull : MachineData 32 := { ks.data with dmem := dmemPad }
  let nextPc64 : Int64 := Int64.ofBitVec ((pc + 4#32).zeroExtend 64)
  let p : Std.Rco Int64 := ⟨ks.pc, nextPc64⟩
  let next1 (d' : MachineData 32) : Kraken.RISCV.Effects 32 := .done ⟨d', nextPc64⟩
  let jmp32 (t32 : BitVec 32) (d' : MachineData 32) : Kraken.RISCV.Effects 32 :=
    .done ⟨d', Int64.ofBitVec (t32.zeroExtend 64)⟩
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hRs1Eq : sFull.regs.get (Reg.ofBitVec5 (inst.extractLsb' 15 5)) = rs1 := by
    have hF : ∀ x : BitVec 5, (Reg.ofBitVec5 x).toFin = ⟨x.toNat, x.isLt⟩ := by decide
    change ks.data.regs.get (Reg.ofBitVec5 (inst.extractLsb' 15 5)) = rs1
    rw [hRegs (Reg.ofBitVec5 (inst.extractLsb' 15 5)), hF]
  have hRs2Eq : sFull.regs.get (Reg.ofBitVec5 (inst.extractLsb' 20 5)) = rs2 := by
    have hF : ∀ x : BitVec 5, (Reg.ofBitVec5 x).toFin = ⟨x.toNat, x.isLt⟩ := by decide
    change ks.data.regs.get (Reg.ofBitVec5 (inst.extractLsb' 20 5)) = rs2
    rw [hRegs (Reg.ofBitVec5 (inst.extractLsb' 20 5)), hF]
  have hMemMapped : bao1xMemWordMapped inst pc sFull := by
    unfold bao1xMemWordMapped bao1xMemWordMappedOfCtrl
    dsimp only; rw [hRs1Eq, hRs2Eq]; intro _ _
    exact padWordZero_readWord32?_isSome ks.data.dmem wa
  have hLsb0 : pc.getLsbD 0 = false := by
    change pc.toNat.testBit 0 = false
    rw [Nat.testBit_zero]
    have : pc.toNat % 2 = 0 := by omega
    simp [this]
  have hDpEq := bao1x_datapath_eq_kraken_rv32im inst ins p pc sFull next1 jmp32 hdec
    (by dsimp only [p]; rw [hPc, int64_ofBitVec_zeroExtend_setWidth_crk])
    (by dsimp only [p, nextPc64]; rw [int64_ofBitVec_zeroExtend_setWidth_crk])
    hLsb0 hMemMapped
  have hNextPcEq :
      Int64.ofBitVec (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
        nextPc64 := by
    rw [hPc, int64_ofBitVec_zeroExtend_setWidth_crk]
  have hexec' : (ins.op.interp .rv32im p ks.data
      (fun d' => .done ⟨d', nextPc64⟩)
      (fun tgt d' =>
        let tgtWord : BitVec 32 := tgt.toBitVec.setWidth 32
        if tgtWord.toNat % 4 = 0 then
          .done ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
        else .gp_unaligned tgtWord 4)).All Q := by
    dsimp only [execDecoded, Instr.interp, Config.rv32im, Config.bits, Config.ialign,
      Xlen.bits, Kraken.Effects.All] at hexec
    simp only [hNextPcEq] at hexec
    exact hexec
  let QAl : MachineState 32 → Prop := fun st => (st.pc.toBitVec.setWidth 32).toNat % 4 = 0
  have hNextAl : (nextPc64.toBitVec.setWidth 32).toNat % 4 = 0 := by
    dsimp only [nextPc64]; rw [int64_ofBitVec_zeroExtend_setWidth_crk, BitVec.toNat_add]
    have hpc := pc.isLt; simp only [BitVec.toNat_ofNat]; omega
  have hAlEff : (ins.op.interp .rv32im p sFull next1
      (fun t s' => jmp32 (t.toBitVec.setWidth 32) s')).All QAl := by
    refine opInterp_al_mono ins.op p (d0 := ks.data) (d1 := sFull) rfl
      (padWordZero_sub ks.data.dmem wa) (fun _ _ _ => hNextAl) (fun tgt _ _ hJ => ?_) hexec'
    dsimp only at hJ
    by_cases hal : (tgt.toBitVec.setWidth 32).toNat % 4 = 0
    · dsimp only [jmp32, Kraken.Effects.All, QAl]
      rwa [int64_ofBitVec_zeroExtend_setWidth_crk]
    · simp only [hal, ↓reduceIte] at hJ; exact False.elim hJ
  have hEnvNone : c.envCtrl = .none := hBare.2.2.2.2.2.2.2.2.1
  have hIsCsr0 : c.isCsr = 0#1 := hBare.2.2.1
  have hMemMgmt0 : c.memMgmt = 0#1 := hBare.2.2.2.2.2.1
  have hMemLA : c.memEn = 1#1 → c.memLrsc = 0#1 ∧ c.memAmo = 0#1 := hBare.2.2.2.2.1
  have hAlDp := hDpEq ▸ hAlEff
  unfold bao1xDatapathStep bao1xDatapathStepOfCtrl at hAlDp hDpEq
  dsimp only at hAlDp hDpEq
  have hNoA :
      ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn == 1#1 &&
        ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memLrsc == 1#1 ||
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memAmo == 1#1)) =
      false := by
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn with
      h0 | h1
    · rw [h0]; rfl
    · obtain ⟨hl, ha⟩ := hMemLA h1; rw [h1, hl, ha]; rfl
  rw [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.isCsr = 0#1 from
        hIsCsr0,
      show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memMgmt = 0#1 from
        hMemMgmt0,
      hNoA,
      show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.envCtrl = .none from
        hEnvNone] at hAlDp hDpEq
  simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hAlDp hDpEq
  rw [hRs1Eq, hRs2Eq] at hAlDp hDpEq
  have hF3Lo2 : (inst.extractLsb' 12 3).extractLsb' 0 2 = inst.extractLsb' 12 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]
  constructor
  · intro hMem1
    have hMem1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn = 1#1 :=
      hMem1
    simp only [hMem1', beq_self_eq_true, ↓reduceIte] at hAlDp hDpEq
    have hMis0 : Lsu.lsuIsMisalignedMod.eval
        (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ()) = 0#1 := by
      rcases bv1_cases (Lsu.lsuIsMisalignedMod.eval
          (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ())) with h0 | h1
      · exact h0
      · rw [hF3Lo2, h1] at hAlDp
        simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hAlDp
        exact False.elim hAlDp
    refine ⟨hMis0, ?_⟩
    rw [hF3Lo2, hMis0] at hDpEq
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hDpEq
    have hStartDp : accessStart? (ins.op.interp .rv32im p sFull next1
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s')) = some srcOut.2.2.1.toNat := by
      rw [← hDpEq]
      rcases bv1_cases
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memWr with hW0 | hW1
      · simp only [hW0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact accessStart?_require_access_read _ _ _
      · simp only [hW1, beq_self_eq_true, ↓reduceIte]
        exact accessStart?_require_access_write _ _ _
    exact opInterp_accessStart_in_dmem ins.op p (d0 := ks.data) (d1 := sFull) rfl hexec' hDom
      (fun _ => rfl) (fun _ _ => rfl) hStartDp
  · intro hMem0 hBr1
    have hMem0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn = 0#1 :=
      hMem0
    simp only [hMem0', show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hAlDp
    have hBr1' : (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl.toQ,
         0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25,
         evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, inst.extractLsb' 7 25,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2ForceZero,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcLessUns,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcUseSubLess, ()),
         ()))).branchDo = 1#1 := hBr1
    simp only [hBr1', beq_self_eq_true, ↓reduceIte, jmp32] at hAlDp
    have hMod4 : (BitVec.cast (by decide : 31 + 1 = 32)
        ((AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
          (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25,
           srcOut, ()))).targetPcHi ++ 0#1)).toNat % 4 = 0 := by
      have hQAl : ∃ d, QAl ⟨d, Int64.ofBitVec ((BitVec.cast (by decide : 31 + 1 = 32)
          ((AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
            (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25,
             srcOut, ()))).targetPcHi ++ 0#1)).zeroExtend 64)⟩ := by
        split at hAlDp
        · split at hAlDp
          · exact False.elim hAlDp
          · exact ⟨_, hAlDp⟩
        · exact ⟨_, hAlDp⟩
      rcases hQAl with ⟨_, hQAl⟩
      dsimp only [QAl] at hQAl
      rwa [int64_ofBitVec_zeroExtend_setWidth_crk] at hQAl
    exact extract02_zero_of_mod4 hMod4

/-! ## 3. Connection Theorem 2A — `CoreBusStep` Refinement -/

/-- **Single-Step Closed-Loop Refinement (`coreBusStep_refines_kraken_step`):**
Combines `fullCoreInv_preserve` with `coreBusStep_commit_refines_kraken_byteStep1` and
`coreBusStep_stutter_preserves_kraken_rel`: every live `CoreBusStep` under `CoreStepGuard`
preserves `FullCoreInv` and simulates either one `Kraken.RISCV.byteStep1 .rv32im` step (on
WriteBack commit inside `img`) or a stutter step (on WriteBack non-commit). -/
theorem coreBusStep_refines_kraken_step
    (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g : PipeGhost)
    (ks : Kraken.RISCV.MachineState 32)
    (hFull : FullCoreInv img baseAddr s env g)
    (hRel : Bao1xKrakenRel s env g ks)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hGuard : CoreStepGuard img baseAddr s env g) :
    ∃ g' : PipeGhost,
      FullCoreInv img baseAddr s' env' g' ∧
      (qget((coreWbCommit s.1) .fire) = 1#1 →
        InM2Aperture baseAddr img.size →
        AddrInRange baseAddr img.size (absPc s.1) →
        ∀ Q : Kraken.RISCV.MachineState 32 → Prop,
          Kraken.RISCV.byteStep1 .rv32im img baseAddr ks Q →
          ∃ ks', Q ks' ∧ Bao1xKrakenRel s' env' g' ks') ∧
      (qget((coreWbCommit s.1) .fire) = 0#1 →
        Bao1xKrakenRel s' env' g' ks) := by
  obtain ⟨g', hFull', _, _⟩ := fullCoreInv_preserve img baseAddr s s' env env' inp g
    hFull hStep hNoRst hDbgIdle
    hGuard.decInImg hGuard.decAccessOk hGuard.decUnusedReg hGuard.fullWord hGuard.btfnAligned
  have hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData) :=
    fun h1 h2 => (hGuard.decInImg h1 h2).2.2
  refine ⟨g', hFull', ?_, ?_⟩
  · intro hFire1 hM2 hRange Q hKrStep
    exact coreBusStep_commit_refines_kraken_byteStep1 img baseAddr s s' env env' inp g g' ks Q
      hM2 hFull.pipe hFull'.pipe hStep hNoRst hDbgIdle hFire1 hDecNoExc
      hFull'.pipe.bareMMode.hadExcZero hFull'.pipe.bareMMode.excValidsZero
      hRange hRel hKrStep
  · intro hFire0
    exact coreBusStep_stutter_preserves_kraken_rel img baseAddr s s' env env' inp g g' ks
      hFull.pipe hFull'.pipe hStep hNoRst hDbgIdle hFire0 hDecNoExc
      hFull'.pipe.bareMMode.hadExcZero hFull'.pipe.bareMMode.excValidsZero hRel

/-- **Multi-Step `FullCoreInv` Trace Induction (`bao1xCore_trace_fullInv`):**
Starting from `Bao1xCleanCoreEntry` + `ICacheNoTagError`, any closed-loop `CoreBusStep` trace
satisfying `CoreStepGuard` preserves `FullCoreInv` at every cycle `k ≤ t`. -/
theorem bao1xCore_trace_fullInv
    (img : ByteArray) (baseAddr pc0 : BitVec 32)
    (s : Nat → CoreBridge.CoreWithRams) (env : Nat → Bao1xBusEnvState)
    (inps : Nat → Core.CpuAclkIn.interp) (t : Nat)
    (hClean0 : Bao1xCleanCoreEntry img baseAddr (s 0) (env 0) pc0)
    (hIcNoErr0 : ICacheNoTagError (s 0))
    (hStepAll : ∀ k < t, CoreBusStep (s k) (env k) (inps k) (s (k + 1)) (env (k + 1)))
    (hNoRstAll : ∀ k < t, qget((inps k) .rst) = 0#1)
    (hDbgAll : ∀ k < t, DebugMooreQuiescent qget((inps k) .dbgMoore))
    (hGuardAll : ∀ k < t, ∀ g,
      FullCoreInv img baseAddr (s k) (env k) g → CoreStepGuard img baseAddr (s k) (env k) g) :
    ∃ g : Nat → PipeGhost,
      (∀ k ≤ t, FullCoreInv img baseAddr (s k) (env k) (g k)) ∧
      (g 0).wbG = none ∧ (g 0).memG = none ∧ (g 0).exG = none ∧ absPc (s 0).1 = pc0 := by
  induction t with
  | zero =>
    obtain ⟨g0, hFull0, hWb0, hMem0, hEx0, hPc0⟩ :=
      fullCoreInv_of_cleanEntry img baseAddr (s 0) (env 0) pc0 hClean0 hIcNoErr0
    refine ⟨fun _ => g0, fun k hk => ?_, hWb0, hMem0, hEx0, hPc0⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; exact hFull0
  | succ t ih =>
    obtain ⟨g, hFullLe, hWb0, hMem0, hEx0, hPc0⟩ := ih
      (fun k hk => hStepAll k (Nat.lt_succ_of_lt hk))
      (fun k hk => hNoRstAll k (Nat.lt_succ_of_lt hk))
      (fun k hk => hDbgAll k (Nat.lt_succ_of_lt hk))
      (fun k hk => hGuardAll k (Nat.lt_succ_of_lt hk))
    have hFullT := hFullLe t (Nat.le_refl t)
    have hGuardT := hGuardAll t (Nat.lt_succ_self t) (g t) hFullT
    obtain ⟨gNext, hFullNext, _, _⟩ := fullCoreInv_preserve img baseAddr
      (s t) (s (t + 1)) (env t) (env (t + 1)) (inps t) (g t)
      hFullT (hStepAll t (Nat.lt_succ_self t))
      (hNoRstAll t (Nat.lt_succ_self t)) (hDbgAll t (Nat.lt_succ_self t))
      hGuardT.decInImg hGuardT.decAccessOk hGuardT.decUnusedReg
      hGuardT.fullWord hGuardT.btfnAligned
    let g' : Nat → PipeGhost := fun k => if k ≤ t then g k else gNext
    refine ⟨g', fun k hk => ?_, ?_, ?_, ?_, hPc0⟩
    · by_cases hkt : k ≤ t
      · simp only [g', hkt, ↓reduceIte]; exact hFullLe k hkt
      · have hEq : k = t + 1 := by omega
        subst hEq
        simp only [g', show ¬(t + 1 ≤ t) by omega, ↓reduceIte]
        exact hFullNext
    · simp only [g', Nat.zero_le, ↓reduceIte]; exact hWb0
    · simp only [g', Nat.zero_le, ↓reduceIte]; exact hMem0
    · simp only [g', Nat.zero_le, ↓reduceIte]; exact hEx0

/-- **Main `Core.stepCpuAclk` Connection Theorem 2A (`bao1xCore_sound_of_kraken_eventually`):**
Starting from `Bao1xCleanCoreEntry` + `ICacheNoTagError` with initial hardware-to-Kraken
register/memory/PC agreement, any closed-loop `CoreBusStep` trace under `CoreStepGuard` reaching
return address `ra` (`RaOutside32 baseAddr img.size ra`) at cycle `t` transfers any
`Kraken.Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)` postcondition `P` directly to
the live hardware architectural registers and memory at cycle `t`. -/
theorem bao1xCore_sound_of_kraken_eventually
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (s : Nat → CoreBridge.CoreWithRams) (env : Nat → Bao1xBusEnvState)
    (inps : Nat → Core.CpuAclkIn.interp)
    (ks0 : Kraken.RISCV.MachineState 32) (t : Nat)
    (hClean0 : Bao1xCleanCoreEntry img baseAddr (s 0) (env 0) pc0)
    (hIcNoErr0 : ICacheNoTagError (s 0))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hStepAll : ∀ k < t, CoreBusStep (s k) (env k) (inps k) (s (k + 1)) (env (k + 1)))
    (hNoRstAll : ∀ k < t, qget((inps k) .rst) = 0#1)
    (hDbgAll : ∀ k < t, DebugMooreQuiescent qget((inps k) .dbgMoore))
    (hGuardAll : ∀ k < t, ∀ g,
      FullCoreInv img baseAddr (s k) (env k) g → CoreStepGuard img baseAddr (s k) (env k) g)
    (hRegs0 : regsAgree32 (qvecGet (cpuRegFile (s 0).1).2.2.1) ks0.data.regs)
    (hMem0 : memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s 0).1) (env 0).extMem) ks0.data.dmem)
    (hPc0 : ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64))
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
    (hBefore : ∀ k < t, absPc (s k).1 ≠ ra)
    (hat : absPc (s t).1 = ra) :
    ∃ ks_f,
      P ks_f ∧
      regsAgree32 (qvecGet (cpuRegFile (s t).1).2.2.1) ks_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s t).1) (env t).extMem) ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
  obtain ⟨g, hFullAll, _, _, _, hAbsPc0⟩ :=
    bao1xCore_trace_fullInv img baseAddr pc0 s env inps t hClean0 hIcNoErr0
      hStepAll hNoRstAll hDbgAll hGuardAll
  have hFull0 := hFullAll 0 (Nat.zero_le t)
  have hRel0 : Bao1xKrakenRel (s 0) (env 0) (g 0) ks0 :=
    { regsEq := hFull0.pipe.archReg0Eq.symm ▸ hRegs0
      memEq  := hFull0.pipe.archMem0Eq.symm ▸ hMem0
      pcEq   := hAbsPc0.symm ▸ hPc0
      x0Zero := regsAgree32_x0_crk (hFull0.pipe.archReg0Eq.symm ▸ hRegs0) }
  let tr : Nat → CoreBridge.CoreWithRams × Bao1xBusEnvState × PipeGhost :=
    fun k => (s k, env k, g k)
  obtain ⟨ks_f, hPf, hRelF⟩ :=
    coreTrace_sound_of_kraken_eventually_at_ra img baseAddr ra P tr inps ks0 t
      hM2 hRaOut
      (fun k hk => (hFullAll k hk).pipe)
      hStepAll hNoRstAll hDbgAll
      (fun k hlt hS2 hHv =>
        ((hGuardAll k hlt (g k) (hFullAll k (Nat.le_of_lt hlt))).decInImg hS2 hHv).2.2)
      (fun k hlt _ => hBefore k hlt)
      hRel0 hev hat
  have hFullT := hFullAll t (Nat.le_refl t)
  exact ⟨ks_f, hPf,
    hFullT.pipe.archReg0Eq ▸ hRelF.regsEq,
    hFullT.pipe.archMem0Eq ▸ hRelF.memEq,
    hat ▸ hRelF.pcEq⟩

/-! ## 4. 3-Clock-Domain `Core.qVexRiscvCore` Connection Theorem 2A -/

/-- **3-Clock-Domain `Core.qVexRiscvCore` Connection Theorem 2A
(`bao1xVexCore_sound_of_kraken_eventually`):**
Lifts `bao1xCore_sound_of_kraken_eventually` to `VexCoreBusStep` starting from
`Bao1xCleanVexEntry` + `ICacheNoTagError`, preserving `DebugAclkIdle` across all `k ≤ t` and
transferring any `Kraken.Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)` postcondition
directly to the live 3-clock-domain core state at cycle `t`. -/
theorem bao1xVexCore_sound_of_kraken_eventually
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Nat → Bao1xBusEnvState)
    (inps : Nat → Core.VexCoreIn.interp)
    (ks0 : Kraken.RISCV.MachineState 32) (t : Nat)
    (hClean0 : Bao1xCleanVexEntry img baseAddr (vs 0) (env 0) pc0)
    (hIcNoErr0 : ICacheNoTagError (qget((vs 0).1 .cpuAclk), (vs 0).2))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hStepAll : ∀ k < t, VexCoreBusStep (vs k) (env k) (inps k) (vs (k + 1)) (env (k + 1)))
    (hTickAclkAll : ∀ k < t, qget((inps k) .ticks.tickAclkPos) = 1#1)
    (hNoRstAll : ∀ k < t, qget((inps k) .rst) = 0#1)
    (hFccAll : ∀ k < t,
      qget((vs k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEbreakAll : ∀ k < t,
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs k).1 .debugAclk)
      let effIn := feedRamsToVexCore (vs k).2 (feedVexCoreBusEnv (env k) (inps k))
      let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) :=
        effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget((vs k).1 .cpuAclk),
          (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
            qget((vs k).1 .jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1)
    (hGuardAll : ∀ k < t, ∀ g,
      FullCoreInv img baseAddr (qget((vs k).1 .cpuAclk), (vs k).2) (env k) g →
      CoreStepGuard img baseAddr (qget((vs k).1 .cpuAclk), (vs k).2) (env k) g)
    (hRegs0 : regsAgree32 (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ks0.data.regs)
    (hMem0 : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (env 0).extMem) ks0.data.dmem)
    (hPc0 : ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64))
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
    (hBefore : ∀ k < t, absPc qget((vs k).1 .cpuAclk) ≠ ra)
    (hat : absPc qget((vs t).1 .cpuAclk) = ra) :
    DebugAclkIdle qget((vs t).1 .debugAclk) ∧
    ∃ ks_f,
      P ks_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget((vs t).1 .cpuAclk)).2.2.1) ks_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget((vs t).1 .cpuAclk)) (env t).extMem)
        ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
  let s : Nat → CoreBridge.CoreWithRams := fun k => (qget((vs k).1 .cpuAclk), (vs k).2)
  let cpuInps : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs k).1 .debugAclk)
    let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) :=
      inps k
    (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
      qget((vs k).1 .jtagTckNeg.tdoReg), ())
  have hIdleAll : ∀ k ≤ t, DebugAclkIdle qget((vs k).1 .debugAclk) := by
    intro k
    induction k with
    | zero => intro _; exact hClean0.debugIdle
    | succ k ih =>
      intro hle
      have hlt : k < t := Nat.lt_of_succ_le hle
      have hDec := vexCoreBusStep_to_coreBusStep_of_debugIdle (vs k) (vs (k + 1)) (env k)
        (env (k + 1)) (inps k) (ih (Nat.le_of_lt hlt)) (hTickAclkAll k hlt)
        (hFccAll k hlt) (hNoEbreakAll k hlt) (hStepAll k hlt)
      exact hDec.1
  have hCoreSteps : ∀ k < t,
      DebugMooreQuiescent qget((cpuInps k) .dbgMoore) ∧
      CoreBusStep (s k) (env k) (cpuInps k) (s (k + 1)) (env (k + 1)) := by
    intro k hlt
    have hDec := vexCoreBusStep_to_coreBusStep_of_debugIdle (vs k) (vs (k + 1)) (env k)
      (env (k + 1)) (inps k) (hIdleAll k (Nat.le_of_lt hlt)) (hTickAclkAll k hlt)
      (hFccAll k hlt) (hNoEbreakAll k hlt) (hStepAll k hlt)
    exact ⟨hDec.2.1, hDec.2.2⟩
  have hNoRstCore : ∀ k < t, qget((cpuInps k) .rst) = 0#1 := by
    intro k hlt
    exact hNoRstAll k hlt
  refine ⟨hIdleAll t (Nat.le_refl t), ?_⟩
  exact bao1xCore_sound_of_kraken_eventually img baseAddr pc0 ra P s env cpuInps ks0 t
    hClean0.coreClean hIcNoErr0 hM2 hRaOut
    (fun k hlt => (hCoreSteps k hlt).2)
    hNoRstCore
    (fun k hlt => (hCoreSteps k hlt).1)
    hGuardAll hRegs0 hMem0 hPc0 hev hBefore hat

/-! ## 5. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.coreBusStep_refines_kraken_step'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coreBusStep_refines_kraken_step

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xCore_trace_fullInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xCore_trace_fullInv

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xCore_sound_of_kraken_eventually'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xCore_sound_of_kraken_eventually

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xVexCore_sound_of_kraken_eventually'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xVexCore_sound_of_kraken_eventually

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
