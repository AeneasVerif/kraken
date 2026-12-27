/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# End-to-End Multi-Core BIO Verification Smoke Test (`KrakenKit.SmokeTest`)

Self-contained non-vacuity multi-core Baochip-1x BIO RV32IMC program exercised end-to-end through
`KrakenKit.SeqCore` → `KrakenKit.KahnMultiCore` → zero-Kraken-TCB `BioSystemSteps` +
timing-only CT + `ImemRam.qImemRam_obs_irrelevant` + fabricated `1,202`-FF `qPicoRv32` lift:

- **Core 0 (`smokeC0Words`, 10 words):**
  1. Pops secret inputs `a, b : BitVec 32` from `FIFO0` (`mv a0, x16; mv a1, x16`).
  2. Executes a 5-instruction mixed RV32IMC + `{x26, x27}` scratch span (`0x08..0x18`):
     `c.mv x26, a0; c.mv x27, a1; add a2, x26, x27; sltu a3, a2, x26; addi a4, x0, 1`,
     proved directly in `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) and lifted via
     `SeqCore.coreIoExec_of_kraken_ct_scratch`.
  3. Pushes `(sum, carry)` to `FIFO1`, sets `ev0 = 1` (`mv x28, a4`), and halts (`0x00000000`).
- **Core 1 (`smokeC1Words`, 9 words):**
  1. Loads `a0 := 1` (`addi a0, x0, 1`, proved in `CTByteSem` `CtProfile.bao1x`), reloads
     `x27 := 1` (`mv x27, a0`), and waits on `x30` (`mv a1, x30`, certified to block before Core 0
     sets `ev0` and wake immediately after).
  2. Clears `ev0` (`mv x29, a0`), pops `(sum, carry)` from `FIFO1`, pushes `(sum, carry)` to
     `FIFO2`, and halts (`0x00000000`).
- **`LimbGrind` Exact Math:** `evalWords32 (FIFO2.entries) = a.toNat + b.toNat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SmokeTest

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

/-! ## 1. Concrete RV32IMC Program Images (Core 0 & Core 1, Pure 32-Bit Words) -/

@[expose] public section

/-- Core 0 RV32IMC machine words (10 words, `0x00..0x28`):
`mv a0, x16; mv a1, x16; [c.mv x26, a0; c.mv x27, a1; add a2, x26, x27; sltu a3, a2, x26;`
`addi a4, x0, 1]; mv x17, a2; mv x17, a3; mv x28, a4; .word 0` (trap). -/
def smokeC0Words : List (BitVec 32) :=
  [ 0x00080513#32  -- 0x00: mv   a0, x16
  , 0x00080593#32  -- 0x04: mv   a1, x16
  , 0x8dae8d2a#32  -- 0x08: c.mv x26, a0 ; 0x0a: c.mv x27, a1
  , 0x01bd0633#32  -- 0x0c: add  a2, x26, x27
  , 0x01a636b3#32  -- 0x10: sltu a3, a2, x26
  , 0x00100713#32  -- 0x14: addi a4, x0, 1
  , 0x00060893#32  -- 0x18: mv   x17, a2
  , 0x00068893#32  -- 0x1c: mv   x17, a3
  , 0x00070e13#32  -- 0x20: mv   x28, a4
  , 0x00000000#32  -- 0x24: trap
  ]

/-- Core 1 RV32IMC machine words (9 words, `0x00..0x24`):
`addi a0, x0, 1; mv x27, a0; mv a1, x30; mv x29, a0; mv a2, x17; mv a3, x17;`
`mv x18, a2; mv x18, a3; .word 0` (trap). -/
def smokeC1Words : List (BitVec 32) :=
  [ 0x00100513#32  -- 0x00: addi a0, x0, 1
  , 0x00050d93#32  -- 0x04: mv   x27, a0
  , 0x000f0593#32  -- 0x08: mv   a1, x30
  , 0x00050e93#32  -- 0x0c: mv   x29, a0
  , 0x00088613#32  -- 0x10: mv   a2, x17
  , 0x00088693#32  -- 0x14: mv   a3, x17
  , 0x00060913#32  -- 0x18: mv   x18, a2
  , 0x00068913#32  -- 0x1c: mv   x18, a3
  , 0x00000000#32  -- 0x20: trap
  ]

/-- Core 0 and Core 1 IMEMs loaded with `smokeC0Words` and `smokeC1Words` at word `0`. -/
def SmokeImemsLoaded (imems : Vec4 Imem) : Prop :=
  (∀ i (hi : i < smokeC0Words.length),
    (imems.get 0).readWord (BitVec.ofNat 10 i) = smokeC0Words[i]) ∧
  (∀ i (hi : i < smokeC1Words.length),
    (imems.get 1).readWord (BitVec.ofNat 10 i) = smokeC1Words[i])

/-- Host input feeder: pushes secret 32-bit limbs `[a, b]` into `FIFO0`. -/
def feedSmokeInputs (inp : BitVec 32 × BitVec 32) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords bio ⟨0, by decide⟩ [inp.1, inp.2]

/-- Fixed secret-independent 2-core Kahn wave schedule (20 `.coreStep` events total). -/
noncomputable def smokeWavePlan : List KahnSegDesc :=
  [ { cid := 1, clks := [0#30, 0#30], pcs := [0x00#32, 0x04#32], postPc := 0x08#32 }
  , { cid := 0, clks := List.replicate 10 0#30,
      pcs := [0x00#32, 0x04#32, 0x08#32, 0x0a#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1c#32,
        0x20#32],
      postPc := 0x24#32 }
  , { cid := 0, clks := [0#30], pcs := [0x24#32], postPc := 0x24#32 }
  , { cid := 1, clks := List.replicate 7 0#30,
      pcs := [0x08#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1c#32, 0x20#32],
      postPc := 0x20#32 } ]

end

/-! ## 2. Private Byte Images, Static Purity Checks, & Fetch Helpers -/

private def smokeC0ComputeImg : ByteArray :=
  bioWordsToBytes [0x8dae8d2a#32, 0x01bd0633#32, 0x01a636b3#32, 0x00100713#32]

private def smokeC1ComputeImg : ByteArray :=
  bioWordsToBytes [0x00100513#32]

private theorem smokeC0ComputeImg_pure :
    BioImagePureRv32eScratch smokeC0ComputeImg 0x08#32 :=
  bioImagePureRv32eScratch_of_check rfl (by decide)

private theorem smokeC1ComputeImg_pure :
    BioImagePureRv32eScratch smokeC1ComputeImg 0x00#32 :=
  bioImagePureRv32eScratch_of_check rfl (by decide)

private theorem localWord_eq (cid : CoreId) (sh : BioSharedState) (idx : Nat) (hidx : idx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  apply congrArg (sh.imems.get cid).readWord
  have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
  omega

private theorem fetchWord32_at_aligned (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) :
    let w := (sh.imems.get cid).readWord (BitVec.ofNat 10 idx)
    bioFetchHalf cid sh (BitVec.ofNat 32 (4 * idx)) = w.extractLsb' 0 16 ∧
    bioFetchWord32 cid sh (BitVec.ofNat 32 (4 * idx)) = w := by
  have hw0 := localWord_eq cid sh idx hidx
  have hw2 : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx) + 2#32) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
    rw [← hw0]
    unfold bioReadWord32 routeAddr
    rw [show (BitVec.ofNat 32 (4 * idx) + 2#32) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
  have hb0 : (BitVec.ofNat 32 (4 * idx)).getLsbD 1 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    omega
  have hb2 : (BitVec.ofNat 32 (4 * idx) + 2#32).getLsbD 1 = true := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.reducePow]
    omega
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold bioFetchHalf bioReadHalf
    rw [hw0, hb0]
    rfl
  · unfold bioFetchWord32 bioReadHalf
    rw [hw0, hw2, hb0, hb2]
    dsimp only
    generalize (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append]
    split <;> simp_all <;> omega

private theorem bioReadByte_local_word (cid : CoreId) (sh : BioSharedState)
    (idx lane : Nat) (hidx : idx < 1024) (hlane : lane < 4) :
    bioReadByte cid sh (BitVec.ofNat 32 (4 * idx + lane)) =
      ((sh.imems.get cid).readWord (BitVec.ofNat 10 idx)).extractLsb' (8 * lane) 8 := by
  have hw : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx + lane)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
    rw [← localWord_eq cid sh idx hidx]
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 (4 * idx + lane) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
  have hl : ((BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane := by wnf_omega
  unfold bioReadByte
  rw [hw, hl]
  have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

private theorem smokeC0Compute_codeMatches (sh : BioSharedState)
    (him : SmokeImemsLoaded sh.imems) :
    bioCodeMatchesImage 0 sh smokeC0ComputeImg 0x08#32 := by
  refine ⟨by decide, fun off hoff => Or.inl (by
    have h16 : off < 16 := hoff
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega), fun off hoff => ?_⟩
  have h16 : off < 16 := hoff
  have hcases : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 ∨
      off = 8 ∨ off = 9 ∨ off = 10 ∨ off = 11 ∨ off = 12 ∨ off = 13 ∨ off = 14 ∨ off = 15 := by
    omega
  have hByteAt : ∀ (cid : CoreId) (idx lane : Nat) (hidx : idx < 1024) (hlane : lane < 4)
      (a : BitVec 32) (w : BitVec 32) (b : BitVec 8),
      a = BitVec.ofNat 32 (4 * idx + lane) →
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w →
      w.extractLsb' (8 * lane) 8 = b →
      bioReadByte cid sh a = b := fun cid idx lane hidx hlane a w b ha hw hb => by
    rw [ha, bioReadByte_local_word cid sh idx lane hidx hlane, hw, hb]
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hByteAt 0 2 0 (by decide) (by decide) _ _ _ (by decide) (him.1 2 (by decide)) (by decide)
  · exact hByteAt 0 2 1 (by decide) (by decide) _ _ _ (by decide) (him.1 2 (by decide)) (by decide)
  · exact hByteAt 0 2 2 (by decide) (by decide) _ _ _ (by decide) (him.1 2 (by decide)) (by decide)
  · exact hByteAt 0 2 3 (by decide) (by decide) _ _ _ (by decide) (him.1 2 (by decide)) (by decide)
  · exact hByteAt 0 3 0 (by decide) (by decide) _ _ _ (by decide) (him.1 3 (by decide)) (by decide)
  · exact hByteAt 0 3 1 (by decide) (by decide) _ _ _ (by decide) (him.1 3 (by decide)) (by decide)
  · exact hByteAt 0 3 2 (by decide) (by decide) _ _ _ (by decide) (him.1 3 (by decide)) (by decide)
  · exact hByteAt 0 3 3 (by decide) (by decide) _ _ _ (by decide) (him.1 3 (by decide)) (by decide)
  · exact hByteAt 0 4 0 (by decide) (by decide) _ _ _ (by decide) (him.1 4 (by decide)) (by decide)
  · exact hByteAt 0 4 1 (by decide) (by decide) _ _ _ (by decide) (him.1 4 (by decide)) (by decide)
  · exact hByteAt 0 4 2 (by decide) (by decide) _ _ _ (by decide) (him.1 4 (by decide)) (by decide)
  · exact hByteAt 0 4 3 (by decide) (by decide) _ _ _ (by decide) (him.1 4 (by decide)) (by decide)
  · exact hByteAt 0 5 0 (by decide) (by decide) _ _ _ (by decide) (him.1 5 (by decide)) (by decide)
  · exact hByteAt 0 5 1 (by decide) (by decide) _ _ _ (by decide) (him.1 5 (by decide)) (by decide)
  · exact hByteAt 0 5 2 (by decide) (by decide) _ _ _ (by decide) (him.1 5 (by decide)) (by decide)
  · exact hByteAt 0 5 3 (by decide) (by decide) _ _ _ (by decide) (him.1 5 (by decide)) (by decide)

private theorem smokeC1Compute_codeMatches (sh : BioSharedState)
    (him : SmokeImemsLoaded sh.imems) :
    bioCodeMatchesImage 1 sh smokeC1ComputeImg 0x00#32 := by
  refine ⟨by decide, fun off hoff => Or.inl (by
    have h4 : off < 4 := hoff
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega), fun off hoff => ?_⟩
  have h4 : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 := by
    have : off < 4 := hoff
    omega
  have hByteAt : ∀ (lane : Nat) (hlane : lane < 4) (a : BitVec 32) (b : BitVec 8),
      a = BitVec.ofNat 32 (4 * 0 + lane) →
      (smokeC1Words[0]).extractLsb' (8 * lane) 8 = b →
      bioReadByte 1 sh a = b := fun lane hlane a b ha hb => by
    rw [ha, bioReadByte_local_word 1 sh 0 lane (by decide) hlane, him.2 0 (by decide), hb]
  rcases h4 with rfl | rfl | rfl | rfl
  · exact hByteAt 0 (by decide) _ _ (by decide) (by decide)
  · exact hByteAt 1 (by decide) _ _ (by decide) (by decide)
  · exact hByteAt 2 (by decide) _ _ (by decide) (by decide)
  · exact hByteAt 3 (by decide) _ _ (by decide) (by decide)

/-! ## 3. Core 0 & Core 1 Pure `CTByteSem` (`CtProfile.bao1x`) Compute Span Proofs -/

private def smokeC0ComputePcs : List (BitVec 32) :=
  [0x08#32, 0x0a#32, 0x0c#32, 0x10#32, 0x14#32]

private def smokeC0ComputeLeak : LeakTrace 32 :=
  [.fetch 0x08#32 2, .fetch 0x0a#32 2, .fetch 0x0c#32 4, .fetch 0x10#32 4, .fetch 0x14#32 4]

private theorem smokeC0Compute_ct_kraken (core₀ : BioCoreState) (a b : BitVec 32)
    (ha0 : core₀.regs.X10 = a) (ha1 : core₀.regs.X11 = b) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x smokeC0ComputeImg 0x08#32)
      (fun st => st.ms.pc = Int64.ofNat 0x18 ∧
        (st.ms.data.regs.get .x26 = a ∧ st.ms.data.regs.get .x27 = b ∧
         st.ms.data.regs.get .a2 = a + b ∧
         st.ms.data.regs.get .a3 = (if (a + b).ult a then 1#32 else 0#32) ∧
         st.ms.data.regs.get .a4 = 1#32) ∧
        st.leak = [] ++ smokeC0ComputeLeak)
      ⟨⟨{ regs := core₀.toScratchRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 0x08⟩, []⟩ := by
  let ks₀ : MachineState 32 :=
    ⟨{ regs := core₀.toScratchRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 0x08⟩
  let s := a + b
  let c : BitVec 32 := if s.ult a then 1#32 else 0#32
  let r1 := ks₀.data.regs.set .x26 a
  let r2 := r1.set .x27 b
  let r3 := r2.set .a2 s
  let r4 := r3.set .a3 c
  let r5 := r4.set .a4 1#32
  let ks1 : MachineState 32 := ⟨{ ks₀.data with regs := r1 }, Int64.ofNat 0x0a⟩
  let ks2 : MachineState 32 := ⟨{ ks₀.data with regs := r2 }, Int64.ofNat 0x0c⟩
  let ks3 : MachineState 32 := ⟨{ ks₀.data with regs := r3 }, Int64.ofNat 0x10⟩
  let ks4 : MachineState 32 := ⟨{ ks₀.data with regs := r4 }, Int64.ofNat 0x14⟩
  let ks5 : MachineState 32 := ⟨{ ks₀.data with regs := r5 }, Int64.ofNat 0x18⟩
  have hs0 : byteStepCT Config.rv32imc CtProfile.bao1x smokeC0ComputeImg 0x08#32 ⟨ks₀, []⟩
      (· = ⟨ks1, [.fetch 0x08#32 2]⟩) := by
    refine byteStepCT_of_fetch16 rfl
      (show pcInImage 0x08#32 16 (Int64.ofNat 0x08) by decide)
      (show (Int64.ofNat 0x08).toUInt64.toNat % 2 = 0 by decide)
      (show (Int64.ofNat 0x08).toUInt64.toNat - (0x08#32).toNat + 2 ≤ 16 by decide)
      (show decode16 .RV32 (readU16LE smokeC0ComputeImg 0) = some ⟨.ADD .x26 .x0 .a0⟩ by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
      MachineData.setReg, Kraken.Effects.All, ks₀]
    have hga0 : core₀.toScratchRegFile.get .a0 = a := by
      rw [core₀.toScratchRegFile_get_lt16 (by decide)]; exact ha0
    rw [hga0, show core₀.toScratchRegFile.get .x0 = 0#32 from rfl, BitVec.zero_add]; rfl
  have hs1 : byteStepCT Config.rv32imc CtProfile.bao1x smokeC0ComputeImg 0x08#32
      ⟨ks1, [.fetch 0x08#32 2]⟩ (· = ⟨ks2, [.fetch 0x08#32 2, .fetch 0x0a#32 2]⟩) := by
    refine byteStepCT_of_fetch16 rfl
      (show pcInImage 0x08#32 16 (Int64.ofNat 0x0a) by decide)
      (show (Int64.ofNat 0x0a).toUInt64.toNat % 2 = 0 by decide)
      (show (Int64.ofNat 0x0a).toUInt64.toNat - (0x08#32).toNat + 2 ≤ 16 by decide)
      (show decode16 .RV32 (readU16LE smokeC0ComputeImg 2) = some ⟨.ADD .x27 .x0 .a1⟩ by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
      MachineData.setReg, Kraken.Effects.All, ks1, ks₀, r1]
    have hga1 : (core₀.toScratchRegFile.set .x26 a).get .a1 = b := by
      rw [RegFile.get_set_of_ne _ (by decide), core₀.toScratchRegFile_get_lt16 (by decide)]
      exact ha1
    rw [hga1, show (core₀.toScratchRegFile.set .x26 a).get .x0 = 0#32 from rfl, BitVec.zero_add]
    rfl
  have hs2 : byteStepCT Config.rv32imc CtProfile.bao1x smokeC0ComputeImg 0x08#32
      ⟨ks2, [.fetch 0x08#32 2, .fetch 0x0a#32 2]⟩
      (· = ⟨ks3, [.fetch 0x08#32 2, .fetch 0x0a#32 2, .fetch 0x0c#32 4]⟩) := by
    refine byteStepCT_of_fetch32
      (show pcInImage 0x08#32 16 (Int64.ofNat 0x0c) by decide)
      (show (Int64.ofNat 0x0c).toUInt64.toNat % 2 = 0 by decide)
      (show (Int64.ofNat 0x0c).toUInt64.toNat - (0x08#32).toNat + 4 ≤ 16 by decide)
      (show decode32 .RV32 (readU32LE smokeC0ComputeImg 4) =
        some ⟨.ADD .a2 .x26 .x27⟩ by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
      MachineData.setReg, Kraken.Effects.All, ks2, ks1, r2, r1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
      RegFile.get_set_same _ (by decide)]; rfl
  have hs3 : byteStepCT Config.rv32imc CtProfile.bao1x smokeC0ComputeImg 0x08#32
      ⟨ks3, [.fetch 0x08#32 2, .fetch 0x0a#32 2, .fetch 0x0c#32 4]⟩
      (· = ⟨ks4, [.fetch 0x08#32 2, .fetch 0x0a#32 2, .fetch 0x0c#32 4, .fetch 0x10#32 4]⟩) := by
    refine byteStepCT_of_fetch32
      (show pcInImage 0x08#32 16 (Int64.ofNat 0x10) by decide)
      (show (Int64.ofNat 0x10).toUInt64.toNat % 2 = 0 by decide)
      (show (Int64.ofNat 0x10).toUInt64.toNat - (0x08#32).toNat + 4 ≤ 16 by decide)
      (show decode32 .RV32 (readU32LE smokeC0ComputeImg 8) = some ⟨.SLTU .a3 .a2 .x26⟩ by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
      MachineData.setReg, Kraken.Effects.All, ks3, ks2, r3, r2, r1]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    rfl
  have hs4 : byteStepCT Config.rv32imc CtProfile.bao1x smokeC0ComputeImg 0x08#32
      ⟨ks4, [.fetch 0x08#32 2, .fetch 0x0a#32 2, .fetch 0x0c#32 4, .fetch 0x10#32 4]⟩
      (· = ⟨ks5, smokeC0ComputeLeak⟩) := by
    refine byteStepCT_of_fetch32
      (show pcInImage 0x08#32 16 (Int64.ofNat 0x14) by decide)
      (show (Int64.ofNat 0x14).toUInt64.toNat % 2 = 0 by decide)
      (show (Int64.ofNat 0x14).toUInt64.toNat - (0x08#32).toNat + 4 ≤ 16 by decide)
      (show decode32 .RV32 (readU32LE smokeC0ComputeImg 12) =
        some ⟨.ADDI .a4 .x0 (.int64 1)⟩ by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
      ConstExpr.interp!, MachineData.setReg, Kraken.Effects.All, ks4, r4]
    rw [show r4.get .x0 = 0#32 from rfl]; rfl
  refine .step _ _ hs0 fun _ h1 => by
    subst h1; exact .step _ _ hs1 fun _ h2 => by
      subst h2; exact .step _ _ hs2 fun _ h3 => by
        subst h3; exact .step _ _ hs3 fun _ h4 => by
          subst h4; exact .step _ _ hs4 fun _ h5 => by
            subst h5; refine .done _ ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
            · dsimp only [ks5, r5, r4, r3, r2, r1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_same _ (by decide)]
            · dsimp only [ks5, r5, r4, r3, r2, r1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
            · dsimp only [ks5, r5, r4, r3, r2, r1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_same _ (by decide)]
            · dsimp only [ks5, r5, r4, r3, r2, r1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
            · dsimp only [ks5, r5]
              rw [RegFile.get_set_same _ (by decide)]

/-- Lift Core 0's 5-instruction `{x26, x27}` scratch span from `CTByteSem` (`CtProfile.bao1x`)
into `CoreIoExec` via `SeqCore.coreIoExec_of_kraken_ct_scratch`. -/
private theorem smokeC0Compute_coreIoExec (core₀ : BioCoreState) (sh₀ : BioSharedState)
    (a b : BitVec 32)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x08#32) (ha0 : core₀.regs.X10 = a) (ha1 : core₀.regs.X11 = b)
    (him : SmokeImemsLoaded sh₀.imems) :
    let s := a + b
    let c : BitVec 32 := if s.ult a then 1#32 else 0#32
    ∃ core₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = 5 →
        CoreIoExec 0 core₀ sh₀ clks core₁ sh₁ [] smokeC0ComputePcs) ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x18#32 ∧
      core₁.gpioMask = a ∧ core₁.eventMask = b ∧
      core₁.regs.get .a2 = s ∧ core₁.regs.get .a3 = c ∧ core₁.regs.get .a4 = 1#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      SmokeImemsLoaded sh₁.imems := by
  intro s c
  let ks₀ : MachineState 32 :=
    ⟨{ regs := core₀.toScratchRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 0x08⟩
  have hrel₀ : BioKrakenRelScratch 0 smokeC0ComputeImg 0x08#32 core₀ sh₀ ks₀ :=
    ⟨⟨hnt, hnp, by rw [hpc]; rfl, by rw [hpc]; rfl,
      fun _ hr => core₀.toScratchRegFile_get_lt16 hr,
      fun _ _ hg => by dsimp only [ks₀] at hg; simp [Std.ExtHashMap.get?_eq_getElem?] at hg,
      fun _ ha => by dsimp only [ks₀] at ha; simp at ha,
      smokeC0Compute_codeMatches sh₀ him, fun _ ha => by dsimp only [ks₀] at ha; simp at ha⟩,
      core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  have hloc₀ : BioLocalSramDom ks₀.data.dmem := fun _ ha => by dsimp only [ks₀] at ha; simp at ha
  obtain ⟨core₁, sh₁, ks₁, hExec, hrel₁, hpc₁, ⟨hx26, hx27, ha2, ha3, ha4⟩, _, hoff₁⟩ :=
    coreIoExec_of_kraken_ct_scratch (prof := CtProfile.bao1x) (k₀ := []) (L := smokeC0ComputeLeak)
      (P := fun ms => ms.data.regs.get .x26 = a ∧ ms.data.regs.get .x27 = b ∧
        ms.data.regs.get .a2 = s ∧ ms.data.regs.get .a3 = c ∧ ms.data.regs.get .a4 = 1#32)
      hrel₀ hloc₀ smokeC0ComputeImg_pure (smokeC0Compute_ct_kraken core₀ a b ha0 ha1)
  have hFpcs : fetchPcsOfLeak smokeC0ComputeLeak = smokeC0ComputePcs := rfl
  rw [hFpcs] at hExec
  have hExec0 := hExec (List.replicate 5 0#30) (by decide)
  have hPc1Eq : core₁.pc = 0x18#32 := by
    have hp := hrel₁.pcEq
    rw [hpc₁] at hp
    have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hp
    have hL : (Int64.ofNat 0x18).toBitVec.setWidth 32 = 0x18#32 := by decide
    have hR : (Int64.ofBitVec (core₁.pc.zeroExtend 64)).toBitVec.setWidth 32 = core₁.pc := by
      wnf_omega
    rw [hL, hR] at h32
    exact h32.symm
  have hIm1 : SmokeImemsLoaded sh₁.imems :=
    ⟨fun i hi => (hoff₁.2.1 _ fun _ _ hm => by dsimp only [ks₀] at hm; simp at hm).trans
      (him.1 i hi),
     fun i hi => by rw [hExec0.other_imem_eq 1 (by decide)]; exact him.2 i hi⟩
  refine ⟨core₁, sh₁, hExec, hrel₁.notTrapped, hrel₁.noPending, hPc1Eq,
    hrel₁.x26Eq.symm.trans hx26, hrel₁.x27Eq.symm.trans hx27,
    (hrel₁.regsEq .a2 (by decide)).symm.trans ha2,
    (hrel₁.regsEq .a3 (by decide)).symm.trans ha3,
    (hrel₁.regsEq .a4 (by decide)).symm.trans ha4,
    hExec0.comm_eq.1, hExec0.comm_eq.2.1, hIm1⟩

private theorem smokeC1Compute_coreIoExec (core₀ : BioCoreState) (sh₀ : BioSharedState)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x00#32) (him : SmokeImemsLoaded sh₀.imems) :
    ∃ core₁ sh₁,
      (∀ clk : BitVec 30, CoreIoExec 1 core₀ sh₀ [clk] core₁ sh₁ [] [0x00#32]) ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x04#32 ∧
      core₁.regs.get .a0 = 1#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      SmokeImemsLoaded sh₁.imems := by
  let ks₀ : MachineState 32 :=
    ⟨{ regs := core₀.toScratchRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 0⟩
  have hrel₀ : BioKrakenRelScratch 1 smokeC1ComputeImg 0x00#32 core₀ sh₀ ks₀ :=
    ⟨⟨hnt, hnp, by rw [hpc]; rfl, by rw [hpc]; rfl,
      fun _ hr => core₀.toScratchRegFile_get_lt16 hr,
      fun _ _ hg => by dsimp only [ks₀] at hg; simp [Std.ExtHashMap.get?_eq_getElem?] at hg,
      fun _ ha => by dsimp only [ks₀] at ha; simp at ha,
      smokeC1Compute_codeMatches sh₀ him, fun _ ha => by dsimp only [ks₀] at ha; simp at ha⟩,
      core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  have hloc₀ : BioLocalSramDom ks₀.data.dmem := fun _ ha => by dsimp only [ks₀] at ha; simp at ha
  let ks₁ : MachineState 32 :=
    ⟨{ ks₀.data with regs := ks₀.data.regs.set .a0 1#32 }, Int64.ofNat 4⟩
  have hs0 : byteStepCT Config.rv32imc CtProfile.bao1x smokeC1ComputeImg 0x00#32 ⟨ks₀, []⟩
      (· = ⟨ks₁, [.fetch 0x00#32 4]⟩) := by
    refine byteStepCT_of_fetch32
      (show pcInImage 0x00#32 4 (Int64.ofNat 0) by decide)
      (show (Int64.ofNat 0).toUInt64.toNat % 2 = 0 by decide)
      (show (Int64.ofNat 0).toUInt64.toNat - (0x00#32).toNat + 4 ≤ 4 by decide)
      (show decode32 .RV32 (readU32LE smokeC1ComputeImg 0) =
        some ⟨.ADDI .a0 .x0 (.int64 1)⟩ by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
      ConstExpr.interp!, MachineData.setReg, Kraken.Effects.All, ks₀]
    rw [show core₀.toScratchRegFile.get .x0 = 0#32 from rfl]; rfl
  have hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x smokeC1ComputeImg 0x00#32)
      (fun st => st.ms.pc = Int64.ofNat 4 ∧ st.ms.data.regs.get .a0 = 1#32 ∧
        st.leak = [] ++ [.fetch 0x00#32 4]) ⟨ks₀, []⟩ :=
    .step _ _ hs0 fun _ h1 => by
      subst h1
      exact .done _ ⟨rfl, by dsimp only [ks₁]; rw [RegFile.get_set_same _ (by decide)], rfl⟩
  obtain ⟨core₁, sh₁, ks', hExec, hrel₁, hpc₁, ha0₁, _, hoff₁⟩ :=
    coreIoExec_of_kraken_ct_scratch (prof := CtProfile.bao1x) (k₀ := [])
      (L := [.fetch 0x00#32 4]) (P := fun ms => ms.data.regs.get .a0 = 1#32)
      hrel₀ hloc₀ smokeC1ComputeImg_pure hev
  have hExec0 := hExec [0#30] rfl
  have hPc1Eq : core₁.pc = 0x04#32 := by
    have hp := hrel₁.pcEq
    rw [hpc₁] at hp
    have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hp
    have hL : (Int64.ofNat 4).toBitVec.setWidth 32 = 0x04#32 := by decide
    have hR : (Int64.ofBitVec (core₁.pc.zeroExtend 64)).toBitVec.setWidth 32 = core₁.pc := by
      wnf_omega
    rw [hL, hR] at h32
    exact h32.symm
  have hIm1 : SmokeImemsLoaded sh₁.imems :=
    ⟨fun i hi => by rw [hExec0.other_imem_eq 0 (by decide)]; exact him.1 i hi,
     fun i hi => (hoff₁.2.1 _ fun _ _ hm => by dsimp only [ks₀] at hm; simp at hm).trans
      (him.2 i hi)⟩
  exact ⟨core₁, sh₁, (fun clk => hExec [clk] rfl), hrel₁.notTrapped, hrel₁.noPending, hPc1Eq,
    (hrel₁.regsEq .a0 (by decide)).symm.trans ha0₁, hExec0.comm_eq.1, hExec0.comm_eq.2.1, hIm1⟩

/-! ## 4. Modular Per-Segment `CoreIoExec` Lemmas & Full 2-Core `KahnPlanExec` -/

private theorem decode_aligned_eq {cid : CoreId} {sh : BioSharedState} {pc w : BitVec 32}
    {idx : Nat} (hidx : idx < 1024) (hpc : pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w) :
    bioDecode (bioFetchHalf cid sh (pc &&& ~~~1#32)) (bioFetchWord32 cid sh (pc &&& ~~~1#32)) =
      bioDecode (w.extractLsb' 0 16) w := by
  have hfw := fetchWord32_at_aligned cid sh idx hidx
  rw [hw] at hfw
  rw [hpc, hfw.1, hfw.2]

private theorem bioDecode_mv_spec (w : BitVec 32) (rd rs : Reg)
    (hsome : (bioDecode (w.extractLsb' 0 16) w).isSome = true)
    (hwf : bioWellFormedInstr ((bioDecode (w.extractLsb' 0 16) w).get hsome) = true)
    (hsz : ((bioDecode (w.extractLsb' 0 16) w).get hsome).size = 4)
    (hop : ((bioDecode (w.extractLsb' 0 16) w).get hsome).instr.op = .ADDI rd rs (.int64 0)) :
    ∃ d, bioDecode (w.extractLsb' 0 16) w = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 4 ∧ d.instr.op = .ADDI rd rs (.int64 0) :=
  ⟨_, (Option.some_get hsome).symm, hwf, hsz, hop⟩

private theorem smoke_c1_setup_exec {bio0 : BioSystem} {inp : BitVec 32 × BitVec 32}
    (hR : CryptoBioReadyState 3#4 SmokeImemsLoaded bio0) :
    let bioInit := feedSmokeInputs inp bio0
    ∃ c1' sh1',
      CoreIoExec 1 (bioInit.cores.get 1) bioInit.shared [0#30, 0#30] c1' sh1' []
        [0x00#32, 0x04#32] ∧
      c1'.trapped = false ∧ c1'.pendingWb = none ∧ c1'.pc = 0x08#32 ∧
      c1'.eventMask = 1#32 ∧ c1'.regs.get .a0 = 1#32 ∧
      sh1'.fifos = bioInit.shared.fifos ∧ sh1'.eventBits = 0#24 ∧
      sh1'.fifoEvents = {} ∧ SmokeImemsLoaded sh1'.imems := by
  intro bioInit
  have hFeed := hostPushFifoWords_entries bio0 ⟨0, by decide⟩ [inp.1, inp.2]
    (by rw [hR.2.2.2.1 ⟨0, by decide⟩]; simp [bioFifoDepth])
  have hC1Init := hR.2.1 1 (by decide)
  have hImInit : SmokeImemsLoaded bioInit.shared.imems := by
    dsimp only [bioInit, feedSmokeInputs]
    rw [hFeed.2.2.2.2]; exact hR.2.2.2.2.2.2
  have hEv0 : bioInit.shared.eventBits = 0#24 := by
    simpa [bioInit, feedSmokeInputs, hostPushFifoWords, hostPushFifo, applyHostAction]
      using hR.2.2.2.2.1
  have hFev0 : bioInit.shared.fifoEvents = {} := by
    simpa [bioInit, feedSmokeInputs, hostPushFifoWords, hostPushFifo, applyHostAction]
      using hR.2.2.2.2.2.1
  obtain ⟨c1a, sh1a, hIo1a, hnt1a, hnp1a, hpc1a, ha01a, hfif1a, hevb1a, hIm1a⟩ :=
    smokeC1Compute_coreIoExec (bioInit.cores.get 1) bioInit.shared
      (by dsimp only [bioInit, feedSmokeInputs]; rw [hFeed.2.2.1]; exact hC1Init.2.1)
      (by dsimp only [bioInit, feedSmokeInputs]; rw [hFeed.2.2.1]; exact hC1Init.2.2.1)
      (by dsimp only [bioInit, feedSmokeInputs]; rw [hFeed.2.2.1]; exact hC1Init.1) hImInit
  have hFev1a : sh1a.fifoEvents = {} := by
    have hce := (hIo1a 0#30).comm_eq.2.2.1
    simpa [applyBioIoOps, hFev0] using hce
  obtain ⟨d1, hd1, hwf1, hsz1, hop1⟩ :=
    bioDecode_mv_spec 0x00050d93#32 .x27 .a0 (by decide) (by decide) (by decide) (by decide)
  have hDec1 : bioDecode (bioFetchHalf 1 sh1a (c1a.pc &&& ~~~1#32))
      (bioFetchWord32 1 sh1a (c1a.pc &&& ~~~1#32)) = some d1 :=
    (decode_aligned_eq (by decide) (by rw [hpc1a]; decide) (hIm1a.2 1 (by decide))).trans hd1
  have hIo1b := coreIoExec_setEvMask 0#30 hnt1a hnp1a hDec1 hwf1 hop1 (by decide)
  dsimp only at hIo1b
  rw [hpc1a, hsz1] at hIo1b
  have hComb := (hIo1a 0#30).trans hIo1b
  let c1b : BioCoreState :=
    { c1a with
      pc := ((0x04#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32
      eventMask := c1a.regs.get .a0 }
  have hPc1b : c1b.pc = 0x08#32 := by
    change ((0x04#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x08#32; decide
  refine ⟨c1b, sh1a, ?_, hnt1a, hnp1a, hPc1b, ha01a, ha01a, hfif1a,
    hevb1a.trans hEv0, hFev1a, hIm1a⟩
  simpa [c1b] using hComb

private theorem smoke_step_fifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {idx : Nat} {w : BitVec 32} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (hidx : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hsome : (bioDecode (w.extractLsb' 0 16) w).isSome = true)
    (hwf : bioWellFormedInstr ((bioDecode (w.extractLsb' 0 16) w).get hsome) = true)
    (hsz : ((bioDecode (w.extractLsb' 0 16) w).get hsome).size = 4)
    (hop : ((bioDecode (w.extractLsb' 0 16) w).get hsome).instr.op =
      .ADDI rd (fifoReg fid) (.int64 0))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    ∃ c' sh',
      CoreIoExec cid c sh [0#30] c' sh' [.fifoPop fid v] [c.pc] ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c'.regs = c.regs.set rd v ∧
      c'.eventMask = c.eventMask ∧
      (sh'.fifos.get fid).entries = rest ∧
      (∀ f' : FifoId, f' ≠ fid → sh'.fifos.get f' = sh.fifos.get f') ∧
      sh'.eventBits = sh.eventBits ∧ sh'.imems = sh.imems := by
  obtain ⟨d, hd, hdwf, hdsz, hdop⟩ := bioDecode_mv_spec w rd (fifoReg fid) hsome hwf hsz hop
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) := by
    rw [hpc]
    wnf_omega
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d :=
    (decode_aligned_eq hidx hpcAl hw).trans hd
  have hio := coreIoExec_fifoPop 0#30 hnt hnp hdec hdwf hdop hrd0 hrd16 hent
  dsimp only at hio
  rw [hdsz] at hio
  refine ⟨_, _, hio, hnt, hnp, ?_, rfl, rfl, ?_,
    fun f' hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl⟩
  · dsimp only
    rw [hpcAl]
    wnf_omega
  · simp only [Vec4.get_set_same]
    cases hf : sh.fifos.get fid with
    | mk es lr =>
      simp only [hf] at hent
      simp [BioFifo.pop, hent]

private theorem smoke_step_fifoPush {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {idx : Nat} {w : BitVec 32} {fid : FifoId} {rs : Reg} {es : List (BitVec 32)}
    (hidx : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hsome : (bioDecode (w.extractLsb' 0 16) w).isSome = true)
    (hwf : bioWellFormedInstr ((bioDecode (w.extractLsb' 0 16) w).get hsome) = true)
    (hsz : ((bioDecode (w.extractLsb' 0 16) w).get hsome).size = 4)
    (hop : ((bioDecode (w.extractLsb' 0 16) w).get hsome).instr.op =
      .ADDI (fifoReg fid) rs (.int64 0))
    (hrs : rs.toNat < 16) (hent : (sh.fifos.get fid).entries = es)
    (hlen : es.length < bioFifoDepth) :
    ∃ c' sh',
      CoreIoExec cid c sh [0#30] c' sh' [.fifoPush fid (c.regs.get rs)] [c.pc] ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c'.regs = c.regs ∧
      (sh'.fifos.get fid).entries = es ++ [c.regs.get rs] ∧
      (∀ f' : FifoId, f' ≠ fid → sh'.fifos.get f' = sh.fifos.get f') ∧
      sh'.eventBits = sh.eventBits ∧ sh'.imems = sh.imems := by
  obtain ⟨d, hd, hdwf, hdsz, hdop⟩ := bioDecode_mv_spec w (fifoReg fid) rs hsome hwf hsz hop
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) := by rw [hpc]; wnf_omega
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d :=
    (decode_aligned_eq hidx hpcAl hw).trans hd
  have hwr : (sh.fifos.get fid).writable = true := by
    simp only [BioFifo.writable, decide_eq_true_eq, hent]; exact hlen
  have hio := coreIoExec_fifoPush 0#30 hnt hnp hdec hdwf hdop hrs hwr
  dsimp only at hio; rw [hdsz] at hio
  refine ⟨_, _, hio, hnt, hnp, ?_, rfl, ?_, fun f' hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl⟩
  · dsimp only; rw [hpcAl]; wnf_omega
  · simp [Vec4.get_set_same, BioFifo.push, hwr, hent]

private theorem smoke_c0_seg2_exec (c0 : BioCoreState) (sh1 : BioSharedState) (a b : BitVec 32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x00#32)
    (hF0 : (sh1.fifos.get ⟨0, by decide⟩).entries = [a, b])
    (hF1 : (sh1.fifos.get ⟨1, by decide⟩).entries = [])
    (hF2 : (sh1.fifos.get ⟨2, by decide⟩).entries = [])
    (hEv : sh1.eventBits = 0#24) (hIm : SmokeImemsLoaded sh1.imems) :
    let s := a + b
    let c : BitVec 32 := if s.ult a then 1#32 else 0#32
    ∃ c0f sh2f ops,
      CoreIoExec 0 c0 sh1 (List.replicate 10 0#30) c0f sh2f ops
        [0x00#32, 0x04#32, 0x08#32, 0x0a#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1c#32, 0x20#32] ∧
      c0f.trapped = false ∧ c0f.pendingWb = none ∧ c0f.pc = 0x24#32 ∧
      (sh2f.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (sh2f.fifos.get ⟨1, by decide⟩).entries = [s, c] ∧
      (sh2f.fifos.get ⟨2, by decide⟩).entries = [] ∧
      sh2f.eventBits = 1#24 ∧ SmokeImemsLoaded sh2f.imems := by
  intro s c
  obtain ⟨c0a, sh2a, h2a, hnt2a, hnp2a, hPc0a, hR0a, _, hF0_2a, hO2a, hEv2a, hIm2a⟩ :=
    smoke_step_fifoPop (cid := 0) (idx := 0) (w := 0x00080513#32) (fid := ⟨0, by decide⟩)
      (rd := .a0) (v := a) (rest := [b]) (by decide) hnt hnp hpc (hIm.1 0 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hF0
  obtain ⟨c0b, sh2b, h2b, hnt2b, hnp2b, hPc0b, hR0b, _, hF0_2b, hO2b, hEv2b, hIm2b⟩ :=
    smoke_step_fifoPop (cid := 0) (idx := 1) (w := 0x00080593#32) (fid := ⟨0, by decide⟩)
      (rd := .a1) (v := b) (rest := []) (by decide) hnt2a hnp2a hPc0a
      (hIm2a ▸ hIm.1 1 (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hF0_2a
  have ha0b : c0b.regs.X10 = a := by rw [hR0b, hR0a]; rfl
  have ha1b : c0b.regs.X11 = b := by rw [hR0b]; rfl
  obtain ⟨c0c, sh2c, hIo2c, hnt0c, hnp0c, hpc0c, _, _, ha2c, ha3c, ha4c, hfif2c, hevb2c, hIm2c⟩ :=
    smokeC0Compute_coreIoExec c0b sh2b a b hnt2b hnp2b hPc0b ha0b ha1b (hIm2b ▸ hIm2a ▸ hIm)
  have hF0_2c : (sh2c.fifos.get ⟨0, by decide⟩).entries = [] := by rw [hfif2c]; exact hF0_2b
  have hF1_2c : (sh2c.fifos.get ⟨1, by decide⟩).entries = [] := by
    rw [hfif2c, hO2b _ (by decide), hO2a _ (by decide)]; exact hF1
  have hF2_2c : (sh2c.fifos.get ⟨2, by decide⟩).entries = [] := by
    rw [hfif2c, hO2b _ (by decide), hO2a _ (by decide)]; exact hF2
  obtain ⟨c0d, sh2d, h2d, hnt2d, hnp2d, hPc0d, hR0d, hF1_2d, hO2d, hEv2d, hIm2d⟩ :=
    smoke_step_fifoPush (cid := 0) (idx := 6) (w := 0x00060893#32) (fid := ⟨1, by decide⟩)
      (rs := .a2) (es := []) (by decide) hnt0c hnp0c hpc0c (hIm2c.1 6 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hF1_2c (by decide)
  rw [ha2c] at hF1_2d
  obtain ⟨c0e, sh2e, h2e, hnt2e, hnp2e, hPc0e, hR0e, hF1_2e, hO2e, hEv2e, hIm2e⟩ :=
    smoke_step_fifoPush (cid := 0) (idx := 7) (w := 0x00068893#32) (fid := ⟨1, by decide⟩)
      (rs := .a3) (es := [s]) (by decide) hnt2d hnp2d hPc0d (hIm2d ▸ hIm2c.1 7 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hF1_2d (by simp [bioFifoDepth])
  rw [hR0d, ha3c] at hF1_2e
  obtain ⟨d08, hd08, hwf08, hsz08, hop08⟩ :=
    bioDecode_mv_spec 0x00070e13#32 .x28 .a4 (by decide) (by decide) (by decide) (by decide)
  have hDec08 : bioDecode (bioFetchHalf 0 sh2e (c0e.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh2e (c0e.pc &&& ~~~1#32)) = some d08 :=
    (decode_aligned_eq (by decide) (by rw [hPc0e]; decide)
      (hIm2e ▸ hIm2d ▸ hIm2c.1 8 (by decide))).trans hd08
  have h2f := coreIoExec_evSet (rs := .a4) 0#30 hnt2e hnp2e hDec08 hwf08 hop08 (by decide)
  dsimp only at h2f; rw [hsz08] at h2f
  have hSeg2 := (h2a.trans h2b).trans ((hIo2c (List.replicate 5 0#30) rfl).trans
    ((h2d.trans h2e).trans h2f))
  have hSeg2Pcs : [c0.pc] ++ [c0a.pc] ++
      (smokeC0ComputePcs ++ ([c0c.pc] ++ [c0d.pc] ++ [c0e.pc])) =
      [0x00#32, 0x04#32, 0x08#32, 0x0a#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32,
        0x1c#32, 0x20#32] := by
    simp [hpc, hPc0a, smokeC0ComputePcs, hpc0c, hPc0d, hPc0e]
  rw [hSeg2Pcs] at hSeg2
  refine ⟨_, _, _, hSeg2, hnt2e, hnp2e, by dsimp only; rw [hPc0e]; decide, ?_, hF1_2e, ?_, ?_,
    hIm2e ▸ hIm2d ▸ hIm2c⟩
  · dsimp only; rw [hO2e _ (by decide), hO2d _ (by decide)]; exact hF0_2c
  · dsimp only; rw [hO2e _ (by decide), hO2d _ (by decide)]; exact hF2_2c
  · dsimp only; rw [hEv2e, hEv2d, hevb2c, hEv2b, hEv2a, hEv, hR0e, hR0d, ha4c]; decide

private theorem smoke_c1_seg4_exec (c1 : BioCoreState) (sh2f : BioSharedState) (s c : BitVec 32)
    (hnt : c1.trapped = false) (hnp : c1.pendingWb = none) (hpc : c1.pc = 0x08#32)
    (hm : c1.eventMask = 1#32) (ha0 : c1.regs.get .a0 = 1#32)
    (hF0 : (sh2f.fifos.get ⟨0, by decide⟩).entries = [])
    (hF1 : (sh2f.fifos.get ⟨1, by decide⟩).entries = [s, c])
    (hF2 : (sh2f.fifos.get ⟨2, by decide⟩).entries = [])
    (hEv : sh2f.eventBits = 1#24) (hIm : SmokeImemsLoaded sh2f.imems) :
    ∃ c1Halt sh4f ops,
      CoreIoExec 1 c1 sh2f (List.replicate 7 0#30) c1Halt sh4f ops
        [0x08#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1c#32, 0x20#32] ∧
      c1Halt.trapped = true ∧ c1Halt.pc = 0x20#32 ∧
      (sh4f.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (sh4f.fifos.get ⟨1, by decide⟩).entries = [] ∧
      (sh4f.fifos.get ⟨2, by decide⟩).entries = [s, c] ∧
      sh4f.eventBits = 0#24 := by
  -- 4a: `0x08`: `mv a1, x30` (`evWait`)
  obtain ⟨d12, hd12, hwf12, hsz12, hop12⟩ :=
    bioDecode_mv_spec 0x000f0593#32 .a1 .x30 (by decide) (by decide) (by decide) (by decide)
  have hDec12 : bioDecode (bioFetchHalf 1 sh2f (c1.pc &&& ~~~1#32))
      (bioFetchWord32 1 sh2f (c1.pc &&& ~~~1#32)) = some d12 :=
    (decode_aligned_eq (by decide) (by rw [hpc]; decide) (hIm.2 2 (by decide))).trans hd12
  have hReady1 : c1.eventMask = 0#32 ∨ (c1.eventMask &&& sh2f.aggregatedEvents) ≠ 0#32 := by
    right
    have hAgg := evSet_enables_evWait { sh2f with eventBits := 0#24 } ⟨0, by decide⟩
    have hEqSh :
        (applyBioIoOp { sh2f with eventBits := 0#24 }
          (.evSet (eventBitMask24 ⟨0, by decide⟩))).aggregatedEvents =
        sh2f.aggregatedEvents := by
      simp [BioSharedState.aggregatedEvents, applyBioIoOp, eventBitMask24, hEv]
    rw [hEqSh] at hAgg
    simpa [hm, eventBitMask32] using hAgg
  have h4a := coreIoExec_evWait (rd := .a1) 0#30 hnt hnp hDec12 hwf12 hop12
    (by decide) (by decide) hReady1
  dsimp only at h4a; rw [hsz12] at h4a
  have hStep4ab :
      ∃ c1b sh4b ops4ab,
        CoreIoExec 1 c1 sh2f [0#30, 0#30] c1b sh4b ops4ab [0x08#32, 0x0c#32] ∧
        c1b.trapped = false ∧ c1b.pendingWb = none ∧ c1b.pc = 0x10#32 ∧
        sh4b.fifos = sh2f.fifos ∧ sh4b.eventBits = 0#24 ∧ sh4b.imems = sh2f.imems := by
    let c1a := { c1 with
        pc := (c1.pc &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32
        regs := c1.regs.set .a1 sh2f.aggregatedEvents }
    have hPc1a : c1a.pc = 0x0c#32 := by dsimp only [c1a]; rw [hpc]; decide
    have ha0_1a : c1a.regs.get .a0 = 1#32 := by
      dsimp only [c1a]; rw [BioRegs.get_set_of_ne _ (by decide)]; exact ha0
    obtain ⟨d13, hd13, hwf13, hsz13, hop13⟩ :=
      bioDecode_mv_spec 0x00050e93#32 .x29 .a0 (by decide) (by decide) (by decide) (by decide)
    have hDec13 : bioDecode (bioFetchHalf 1 sh2f (c1a.pc &&& ~~~1#32))
        (bioFetchWord32 1 sh2f (c1a.pc &&& ~~~1#32)) = some d13 :=
      (decode_aligned_eq (by decide) (by rw [hPc1a]; decide) (hIm.2 3 (by decide))).trans hd13
    have h4b := coreIoExec_evClr (cid := 1) (c := c1a) (sh := sh2f) (rs := .a0)
      0#30 hnt hnp hDec13 hwf13 hop13 (by decide)
    dsimp only at h4b; rw [hsz13] at h4b
    have h4ab := h4a.trans h4b
    have hPcs : [c1.pc] ++ [c1a.pc] = [0x08#32, 0x0c#32] := by simp [hpc, hPc1a]
    rw [hPcs] at h4ab
    refine ⟨_, _, _, h4ab, hnt, hnp, by dsimp only; rw [hPc1a]; decide, rfl, ?_, rfl⟩
    dsimp only; rw [hEv, ha0_1a]; decide
  obtain ⟨c1b, sh4b, _, h4ab, hnt4b, hnp4b, hPc1b, hFif4b, hEv4b, hIm4b⟩ := hStep4ab
  -- 4c..4f: pop `s, c` from `FIFO1`, push `s, c` to `FIFO2`
  obtain ⟨c1c, sh4c, h4c, hnt4c, hnp4c, hPc1c, hR1c, _, hF1_4c, hO4c, hEv4c, hIm4c⟩ :=
    smoke_step_fifoPop (cid := 1) (idx := 4) (w := 0x00088613#32) (fid := ⟨1, by decide⟩)
      (rd := .a2) (v := s) (rest := [c]) (by decide) hnt4b hnp4b hPc1b
      (hIm4b ▸ hIm.2 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (hFif4b ▸ hF1)
  obtain ⟨c1d, sh4d, h4d, hnt4d, hnp4d, hPc1d, hR1d, _, hF1_4d, hO4d, hEv4d, hIm4d⟩ :=
    smoke_step_fifoPop (cid := 1) (idx := 5) (w := 0x00088693#32) (fid := ⟨1, by decide⟩)
      (rd := .a3) (v := c) (rest := []) (by decide) hnt4c hnp4c hPc1c
      (hIm4c ▸ hIm4b ▸ hIm.2 5 (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hF1_4c
  have hF2_4d : (sh4d.fifos.get ⟨2, by decide⟩).entries = [] := by
    rw [hO4d _ (by decide), hO4c _ (by decide), hFif4b]; exact hF2
  obtain ⟨c1e, sh4e, h4e, hnt4e, hnp4e, hPc1e, hR1e, hF2_4e, hO4e, hEv4e, hIm4e⟩ :=
    smoke_step_fifoPush (cid := 1) (idx := 6) (w := 0x00060913#32) (fid := ⟨2, by decide⟩)
      (rs := .a2) (es := []) (by decide) hnt4d hnp4d hPc1d
      (hIm4d ▸ hIm4c ▸ hIm4b ▸ hIm.2 6 (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) hF2_4d (by simp only [List.length_nil, bioFifoDepth]; omega)
  have ha2d : c1d.regs.get .a2 = s := by
    rw [hR1d, hR1c, BioRegs.get_set_of_ne _ (by decide),
      BioRegs.get_set_same _ (by decide) (by decide)]
  rw [ha2d] at hF2_4e
  obtain ⟨c1f, sh4f, h4f, hnt4f, hnp4f, hPc1f, hR1f, hF2_4f, hO4f, hEv4f, hIm4f⟩ :=
    smoke_step_fifoPush (cid := 1) (idx := 7) (w := 0x00068913#32) (fid := ⟨2, by decide⟩)
      (rs := .a3) (es := [s]) (by decide) hnt4e hnp4e hPc1e
      (hIm4e ▸ hIm4d ▸ hIm4c ▸ hIm4b ▸ hIm.2 7 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) hF2_4e (by
        simp only [List.length_cons, List.length_nil, bioFifoDepth]
        omega)
  have ha3e : c1e.regs.get .a3 = c := by
    rw [hR1e, hR1d, BioRegs.get_set_same _ (by decide) (by decide)]
  rw [ha3e] at hF2_4f
  -- 4g: `0x20`: `0#32` (halt trap)
  have hDec18 : bioDecode (bioFetchHalf 1 sh4f (c1f.pc &&& ~~~1#32))
      (bioFetchWord32 1 sh4f (c1f.pc &&& ~~~1#32)) = none := by
    rw [decode_aligned_eq (by decide) (by rw [hPc1f]; decide)
      (hIm4f ▸ hIm4e ▸ hIm4d ▸ hIm4c ▸ hIm4b ▸ hIm.2 8 (by decide))]; decide
  have h4g := coreIoExec_halt_trap 0#30 hnt4f hnp4f hDec18
  have hSeg4 := ((h4ab.trans (h4c.trans h4d)).trans (h4e.trans h4f)).trans h4g
  have hSeg4Pcs : ([0x08#32, 0x0c#32] ++ ([c1b.pc] ++ [c1c.pc]) ++ ([c1d.pc] ++ [c1e.pc]) ++
      [c1f.pc]) = [0x08#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1c#32, 0x20#32] := by
    simp [hPc1b, hPc1c, hPc1d, hPc1e, hPc1f]
  rw [hSeg4Pcs] at hSeg4
  refine ⟨{ c1f with trapped := true }, sh4f, _, hSeg4, rfl, hPc1f, ?_, ?_, hF2_4f, ?_⟩
  · rw [hO4f _ (by decide), hO4e _ (by decide), hO4d _ (by decide), hO4c _ (by decide), hFif4b]
    exact hF0
  · rw [hO4f _ (by decide), hO4e _ (by decide)]; exact hF1_4d
  · rw [hEv4f, hEv4e, hEv4d, hEv4c, hEv4b]

private theorem smoke_plan_exec_full (inp : BitVec 32 × BitVec 32) (bio0 : BioSystem)
    (hR : CryptoBioReadyState 3#4 SmokeImemsLoaded bio0) :
    let s := inp.1 + inp.2
    let c : BitVec 32 := if s.ult inp.1 then 1#32 else 0#32
    ∃ bioDone,
      KahnPlanExec smokeWavePlan (feedSmokeInputs inp bio0) bioDone ∧
      (bioDone.cores.get 0).trapped = true ∧
      (bioDone.cores.get 1).trapped = true ∧
      (bioDone.shared.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (bioDone.shared.fifos.get ⟨1, by decide⟩).entries = [] ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = [s, c] ∧
      bioDone.shared.eventBits = 0#24 := by
  intro s c
  let bioInit := feedSmokeInputs inp bio0
  have hFeed := hostPushFifoWords_entries bio0 ⟨0, by decide⟩ [inp.1, inp.2]
    (by rw [hR.2.2.2.1 ⟨0, by decide⟩]; simp [bioFifoDepth])
  have hEn0 : bioInit.coreEnabled.get 0 = true := by
    dsimp only [bioInit, feedSmokeInputs]; rw [hFeed.2.2.2.1, hR.1 0]; decide
  have hEn1 : bioInit.coreEnabled.get 1 = true := by
    dsimp only [bioInit, feedSmokeInputs]; rw [hFeed.2.2.2.1, hR.1 1]; decide
  obtain ⟨c1_1, sh1, hSeg1, hnt1, hnp1, hpc1, hm1, ha01, hfif1, hevb1, _, hIm1⟩ :=
    smoke_c1_setup_exec (inp := inp) hR
  let sys1 : BioSystem := { bioInit with cores := bioInit.cores.set 1 c1_1, shared := sh1 }
  have hF0_1 : (sh1.fifos.get ⟨0, by decide⟩).entries = [inp.1, inp.2] := by
    rw [hfif1]; dsimp only [bioInit, feedSmokeInputs]; rw [hFeed.1, hR.2.2.2.1]; rfl
  have hF1_1 : (sh1.fifos.get ⟨1, by decide⟩).entries = [] := by
    rw [hfif1]; dsimp only [bioInit, feedSmokeInputs]
    rw [hFeed.2.1 _ (by decide), hR.2.2.2.1]
  have hF2_1 : (sh1.fifos.get ⟨2, by decide⟩).entries = [] := by
    rw [hfif1]; dsimp only [bioInit, feedSmokeInputs]
    rw [hFeed.2.1 _ (by decide), hR.2.2.2.1]
  have hC0Init := hR.2.1 0 (by decide)
  have hc0_sys1 : sys1.cores.get 0 = bio0.cores.get 0 := by
    dsimp only [sys1, bioInit, feedSmokeInputs]
    rw [Vec4.get_set_of_ne _ (by decide), hFeed.2.2.1]
  obtain ⟨c0f, sh2f, _, hSeg2, hnt0f, hnp0f, hPc0f, hF0_2f, hF1_2f, hF2_2f, hEv2f, hIm2f⟩ :=
    smoke_c0_seg2_exec (sys1.cores.get 0) sh1 inp.1 inp.2
      (hc0_sys1 ▸ hC0Init.2.1) (hc0_sys1 ▸ hC0Init.2.2.1) (hc0_sys1 ▸ hC0Init.1)
      hF0_1 hF1_1 hF2_1 hevb1 hIm1
  let sys2 : BioSystem := { sys1 with cores := sys1.cores.set 0 c0f, shared := sh2f }
  have hDec09 : bioDecode (bioFetchHalf 0 sh2f (c0f.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh2f (c0f.pc &&& ~~~1#32)) = none := by
    rw [decode_aligned_eq (by decide) (by rw [hPc0f]; decide) (hIm2f.1 9 (by decide))]; decide
  have hSeg3 := coreIoExec_halt_trap 0#30 hnt0f hnp0f hDec09
  have hc0_sys2 : sys2.cores.get 0 = c0f := by dsimp only [sys2]; rw [Vec4.get_set_same]
  let c0Halt := { c0f with trapped := true }
  have hSeg3' :
      CoreIoExec 0 (sys2.cores.get 0) sys2.shared [0#30] c0Halt sh2f [.halt] [0x24#32] := by
    rw [hc0_sys2, show [0x24#32] = [c0f.pc] by rw [hPc0f]]
    exact hSeg3
  let sys3 : BioSystem := { sys2 with cores := sys2.cores.set 0 c0Halt, shared := sh2f }
  have hc1_sys3 : sys3.cores.get 1 = c1_1 := by
    dsimp only [sys3, sys2, sys1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
  obtain ⟨c1Halt, sh4f, ops4, hSeg4, ht1, hPc1f, hF0_4f, hF1_4f, hF2_4f, hEv4f⟩ :=
    smoke_c1_seg4_exec c1_1 sh2f s c hnt1 hnp1 hpc1 hm1 ha01 hF0_2f hF1_2f hF2_2f hEv2f hIm2f
  have hSeg4' : CoreIoExec 1 (sys3.cores.get 1) sys3.shared (List.replicate 7 0#30) c1Halt sh4f ops4
      [0x08#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1c#32, 0x20#32] := by
    rw [hc1_sys3]; exact hSeg4
  let bioDone : BioSystem := { sys3 with cores := sys3.cores.set 1 c1Halt, shared := sh4f }
  refine ⟨bioDone, ?_, ?_, ?_, hF0_4f, hF1_4f, hF2_4f, hEv4f⟩
  · exact .cons hEn1 hSeg1 hpc1 (.cons hEn0 hSeg2 hPc0f (.cons hEn0 hSeg3' hPc0f
      (.cons hEn1 hSeg4' hPc1f (.nil bioDone))))
  · dsimp only [bioDone, sys3, c0Halt]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
  · dsimp only [bioDone]; rw [Vec4.get_set_same]; exact ht1

/-! ## 5. Exported Zero-Kraken-TCB End-to-End Smoke Test Headlines -/

public section

/-- **Headline 1 (Pre-Set Event-Wait Blocking Check, Zero Kraken TCB):**
After Core 1 runs its setup (`0x00..0x08`, loading `x27 := 1#32`), before Core 0 sets `ev0`,
stepping Core 1 at `0x08` (`mv a1, x30`) deterministically blocks (`some (.blocked .event)`)
with zero state change on `BioSystem`. -/
theorem smoke_c1_evWait_blocks_before_c0_evSet (inp : BitVec 32 × BitVec 32) (bio0 : BioSystem)
    (clk : BitVec 30) (hR : CryptoBioReadyState 3#4 SmokeImemsLoaded bio0) :
    ∃ sys1,
      BioSystemSteps [.coreStep 1 0#30, .coreStep 1 0#30] (feedSmokeInputs inp bio0) sys1 ∧
      stepSystem sys1 (.coreStep 1 clk) = (sys1, some (.blocked .event)) := by
  have hFeed := hostPushFifoWords_entries bio0 ⟨0, by decide⟩ [inp.1, inp.2]
    (by rw [hR.2.2.2.1 ⟨0, by decide⟩]; simp [bioFifoDepth])
  have hEn1 : (feedSmokeInputs inp bio0).coreEnabled.get 1 = true := by
    dsimp only [feedSmokeInputs]; rw [hFeed.2.2.2.1, hR.1 1]; decide
  obtain ⟨c1_1, sh1, hSeg1, hnt1, hnp1, hpc1, hm1, _, _, hevb1, hfev1, hIm1⟩ :=
    smoke_c1_setup_exec (inp := inp) hR
  let sys1 : BioSystem :=
    { feedSmokeInputs inp bio0 with
      cores := (feedSmokeInputs inp bio0).cores.set 1 c1_1, shared := sh1 }
  obtain ⟨d12, hd12, hwf12, _, hop12⟩ :=
    bioDecode_mv_spec 0x000f0593#32 .a1 .x30 (by decide) (by decide) (by decide) (by decide)
  have hDec : bioDecode (bioFetchHalf 1 sh1 ((sys1.cores.get 1).pc &&& ~~~1#32))
      (bioFetchWord32 1 sh1 ((sys1.cores.get 1).pc &&& ~~~1#32)) = some d12 :=
    (decode_aligned_eq (by decide) (by simp [sys1, Vec4.get_set_same, hpc1])
      (hIm1.2 2 (by decide))).trans hd12
  have hAgg0 : sh1.aggregatedEvents = 0#32 := by
    simp only [BioSharedState.aggregatedEvents, hevb1, hfev1]
    have hZ : evalFifoEventBits sh1.fifos {} = 0#8 := by simp [evalFifoEventBits]
    rw [hZ]; rfl
  refine ⟨sys1, (coreIoExec_to_waveStep hEn1 hSeg1).steps, ?_⟩
  exact bioSystem_evWait_blocked_before_set (sys := sys1) (waiter := 1) (d := d12) (rd := .a1)
    clk hEn1 (by simp [sys1, Vec4.get_set_same, hnt1]) (by simp [sys1, Vec4.get_set_same, hnp1])
    hDec hwf12 hop12 (by simp [sys1, Vec4.get_set_same, hm1])
    (by simp [sys1, Vec4.get_set_same, hm1, hAgg0])

/-- **Headline 2 (End-to-End Multi-Core `BioSystemSteps` + `LimbGrind` Spec, Zero Kraken TCB):**
For ANY symbolic 32-bit inputs `(a, b)` and ANY ready 2-core BIO system (`mask = 3#4`) loaded
with `smokeC0Words`/`smokeC1Words`, the explicit `.coreStep`-only schedule
`kahnPlanEvs smokeWavePlan` executes both cores to halt, drains `FIFO0`/`FIFO1`, restores
`eventBits = 0#24`, and delivers `FIFO2 = [s, c]` satisfying exact `LimbGrind` radix-`2^32`
addition `evalWords32 ((bioDone.shared.fifos.get ⟨2, by decide⟩).entries) = a.toNat + b.toNat`. -/
theorem smoke_multicore_end_to_end_spec (a b : BitVec 32) (bio0 : BioSystem)
    (hR : CryptoBioReadyState 3#4 SmokeImemsLoaded bio0) :
    ∃ bioDone,
      (∀ ev ∈ kahnPlanEvs smokeWavePlan, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps (kahnPlanEvs smokeWavePlan) (feedSmokeInputs (a, b) bio0) bioDone ∧
      (bioDone.cores.get 0).trapped = true ∧
      (bioDone.cores.get 1).trapped = true ∧
      (bioDone.shared.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (bioDone.shared.fifos.get ⟨1, by decide⟩).entries = [] ∧
      bioDone.shared.eventBits = 0#24 ∧
      ((bioDone.shared.fifos.get ⟨2, by decide⟩).entries).length = 2 ∧
      evalWords32 ((bioDone.shared.fifos.get ⟨2, by decide⟩).entries) = a.toNat + b.toNat := by
  obtain ⟨bioDone, hPlan, ht0, ht1, hf0, hf1, hf2, hev⟩ := smoke_plan_exec_full (a, b) bio0 hR
  have hEvOk : ∀ ev ∈ kahnPlanEvs smokeWavePlan, IsCryptoEnvBioEvent ev := fun ev hm => by
    obtain ⟨_, _, rfl⟩ := kahnPlanEvs_only_coreStep smokeWavePlan ev hm
    trivial
  have hMath :
      evalWords32 ((bioDone.shared.fifos.get ⟨2, by decide⟩).entries) = a.toNat + b.toNat := by
    rw [hf2, evalWords32_cons, evalWords32_cons, evalWords32_nil]
    have ⟨hAdd, _⟩ := u32_add_carry_spec a b
    omega
  exact ⟨bioDone, hEvOk, hPlan.toBioSystemSteps, ht0, ht1, hf0, hf1, hev,
    by rw [hf2]; rfl, hMath⟩

/-- **Headline 3 (Timing-Only CT + Private-SRAM `O(1)` Irrelevance, Zero Kraken TCB):**
Erases `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) into exact `BioSystem.corePcTrace` equality
across all 4 cores for ANY two secret input pairs `(a₁, b₁)` and `(a₂, b₂)`, paired with
`ImemRam.qImemRam_obs_irrelevant`. -/
theorem smoke_multicore_timing_ct_and_sram (a₁ b₁ a₂ b₂ : BitVec 32) (bio0 : BioSystem)
    (hR : CryptoBioReadyState 3#4 SmokeImemsLoaded bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ bioDone₁ bioDone₂,
      BioSystemSteps (kahnPlanEvs smokeWavePlan) (feedSmokeInputs (a₁, b₁) bio0) bioDone₁ ∧
      BioSystemSteps (kahnPlanEvs smokeWavePlan) (feedSmokeInputs (a₂, b₂) bio0) bioDone₂ ∧
      ∀ cid : CoreId,
        corePcTrace cid (feedSmokeInputs (a₁, b₁) bio0) (kahnPlanEvs smokeWavePlan) =
          corePcTrace cid (feedSmokeInputs (a₂, b₂) bio0) (kahnPlanEvs smokeWavePlan) := by
  obtain ⟨bioDone₁, hPlan1, _⟩ := smoke_plan_exec_full (a₁, b₁) bio0 hR
  obtain ⟨bioDone₂, hPlan2, _⟩ := smoke_plan_exec_full (a₂, b₂) bio0 hR
  have hPcsEq : AllCorePcsEq (feedSmokeInputs (a₁, b₁) bio0) (feedSmokeInputs (a₂, b₂) bio0) := by
    have hE0 := hR.2.2.2.1 ⟨0, by decide⟩
    have hf1 := hostPushFifoWords_entries bio0 ⟨0, by decide⟩ [a₁, b₁]
      (by rw [hE0]; simp [bioFifoDepth])
    have hf2 := hostPushFifoWords_entries bio0 ⟨0, by decide⟩ [a₂, b₂]
      (by rw [hE0]; simp [bioFifoDepth])
    intro cid
    dsimp only [feedSmokeInputs]
    rw [hf1.2.2.1, hf2.2.2.1]
  exact ⟨qImemRam_obs_irrelevant, bioDone₁, bioDone₂, hPlan1.toBioSystemSteps,
    hPlan2.toBioSystemSteps, hPlan1.pcTrace_eq hPlan2 hPcsEq⟩

/-- **Headline 4 (Per-Core Fabricated `1,202`-FF `qPicoRv32` Lift, Zero Kraken TCB):**
Lifts Core 0's 5-instruction `{x26, x27}` scratch + `LimbGrind` compute span (`0x08..0x18`)
directly onto the fabricated `1,202`-FF Quartz `qPicoRv32` sequential model under arbitrary
`BusLive readys` wait states and arbitrary non-quantum `envs`, concluding exact `runPicoCoreStream`,
`CoreBoundaryRel`, `a2 = a + b`, `a3 = carry`, and `evalWords32 [a2, a3] = a.toNat + b.toNat`. -/
theorem smoke_c0_compute_qPicoRv32_lift (q : PicoRv32State) (core₀ : BioCoreState)
    (sh₀ : BioSharedState) (a b : BitVec 32)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 0 q core₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x08#32) (ha0 : core₀.regs.X10 = a) (ha1 : core₀.regs.X11 = b)
    (him : SmokeImemsLoaded sh₀.imems) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 5 ∧
      stepEnvs.length = 5 ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps 0 core₀ sh₀ stepEnvs
      runPicoCoreStream 0 q sh₀ envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel 0 q' core' shared' ∧
      core'.pc = 0x18#32 ∧
      core'.gpioMask = a ∧ core'.eventMask = b ∧
      evalWords32 [core'.regs.get .a2, core'.regs.get .a3] = a.toNat + b.toNat := by
  let smokeC0Pcs : List (BitVec 32) :=
    [0x08#32, 0x0a#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1c#32, 0x20#32, 0x24#32]
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    c.trapped = true ∨
    (c.trapped = false ∧ c.pendingWb = none ∧ SmokeImemsLoaded sh.imems ∧ c.pc ∈ smokeC0Pcs)
  let Post : BioCoreState → BioSharedState → Prop := fun c _ =>
    c.pc = 0x18#32 ∧ c.gpioMask = a ∧ c.eventMask = b ∧
    evalWords32 [c.regs.get .a2, c.regs.get .a3] = a.toNat + b.toNat
  have hW0a : ∀ sh : BioSharedState, SmokeImemsLoaded sh.imems →
      bioFetchHalf 0 sh 0x0a#32 = 0x8dae#16 := fun sh hIm => by
    have h0 := localWord_eq 0 sh 2 (by decide)
    rw [hIm.1 2 (by decide)] at h0
    have hEq : bioReadWord32 0 sh 0x0a#32 = bioReadWord32 0 sh (BitVec.ofNat 32 (4 * 2)) := by
      unfold bioReadWord32 routeAddr
      rw [show (0x0a#32 : BitVec 32) &&& ~~~3#32 =
        BitVec.ofNat 32 (4 * 2) &&& ~~~3#32 by decide]
    unfold bioFetchHalf bioReadHalf
    rw [hEq.trans h0]
    decide
  have hNqrAligned : ∀ sh : BioSharedState, SmokeImemsLoaded sh.imems →
      ∀ (idx : Nat) (hi : idx < smokeC0Words.length),
        NoQuantaRdWord smokeC0Words[idx] → NoQuantaRdAt 0 sh (BitVec.ofNat 32 (4 * idx)) := by
    intro sh hIm idx hi hok
    have hfw := fetchWord32_at_aligned 0 sh idx (by
      simp [smokeC0Words] at hi
      omega)
    rw [hIm.1 idx hi] at hfw
    unfold NoQuantaRdAt picoLatchedWord
    dsimp only
    have hb1 : (BitVec.ofNat 32 (4 * idx)).getLsbD 1 = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      simp [smokeC0Words] at hi
      omega
    rw [hb1, Bool.false_and, ite_eq_right (by decide), hfw.2]
    exact hok
  have hNoQuantaAt : ∀ sh : BioSharedState, SmokeImemsLoaded sh.imems →
      ∀ pc ∈ [0x0a#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1c#32, 0x20#32, 0x24#32],
        NoQuantaRdAt 0 sh pc := by
    intro sh hIm pc hpcMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpcMem
    rcases hpcMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold NoQuantaRdAt picoLatchedWord
      dsimp only
      rw [hW0a sh hIm, ite_eq_left (by decide)]
      decide
    · exact hNqrAligned sh hIm 3 (by decide) (by unfold NoQuantaRdWord; decide)
    · exact hNqrAligned sh hIm 4 (by decide) (by unfold NoQuantaRdWord; decide)
    · exact hNqrAligned sh hIm 5 (by decide) (by unfold NoQuantaRdWord; decide)
    · exact hNqrAligned sh hIm 6 (by decide) (by unfold NoQuantaRdWord; decide)
    · exact hNqrAligned sh hIm 7 (by decide) (by unfold NoQuantaRdWord; decide)
    · exact hNqrAligned sh hIm 8 (by decide) (by unfold NoQuantaRdWord; decide)
    · exact hNqrAligned sh hIm 9 (by decide) (by unfold NoQuantaRdWord; decide)
  have hDecAligned : ∀ sh : BioSharedState, SmokeImemsLoaded sh.imems →
      ∀ (idx : Nat) (hi : idx < smokeC0Words.length) (sz : Nat) (op : Operation),
        let w := smokeC0Words[idx]
        ∀ (hsome : (bioDecode (w.extractLsb' 0 16) w).isSome = true),
        bioWellFormedInstr ((bioDecode (w.extractLsb' 0 16) w).get hsome) = true →
        bioRefinableInstr ((bioDecode (w.extractLsb' 0 16) w).get hsome) = true →
        ((bioDecode (w.extractLsb' 0 16) w).get hsome).size = sz →
        ((bioDecode (w.extractLsb' 0 16) w).get hsome).instr.op = op →
        ∃ d, bioDecode (bioFetchHalf 0 sh (BitVec.ofNat 32 (4 * idx)))
          (bioFetchWord32 0 sh (BitVec.ofNat 32 (4 * idx))) = some d ∧
          bioWellFormedInstr d = true ∧ bioRefinableInstr d = true ∧
          d.size = sz ∧ d.instr.op = op := by
    intro sh hIm idx hi sz op w hsome hwf href hsz hop
    have hfw := fetchWord32_at_aligned 0 sh idx (by
      simp [smokeC0Words] at hi
      omega)
    rw [hIm.1 idx hi] at hfw
    exact ⟨_, by rw [hfw.1, hfw.2]; exact (Option.some_get hsome).symm, hwf, href, hsz, hop⟩
  have hDec0a : ∀ sh : BioSharedState, SmokeImemsLoaded sh.imems →
      ∃ d, bioDecode (bioFetchHalf 0 sh 0x0a#32) (bioFetchWord32 0 sh 0x0a#32) = some d ∧
        bioWellFormedInstr d = true ∧ bioRefinableInstr d = true ∧
        d.size = 2 ∧ d.instr.op = .ADD .x27 .x0 .a1 := fun sh hIm =>
    ⟨(bioDecode 0x8dae#16 0#32).get (by decide),
      by
        rw [hW0a sh hIm, show bioDecode 0x8dae#16 (bioFetchWord32 0 sh 0x0a#32) =
          bioDecode 0x8dae#16 0#32 by unfold bioDecode; rfl]
        exact (Option.some_get _).symm,
      by decide, by decide, by decide, by decide⟩
  have hPreOfOp : ∀ (c : BioCoreState) (sh : BioSharedState) (t : Nat)
      (d : DecodedBioInstr) (sz : Nat) (op : Operation),
      c.trapped = false → c.pendingWb = none → c.pc &&& ~~~1#32 = c.pc →
      bioDecode (bioFetchHalf 0 sh c.pc) (bioFetchWord32 0 sh c.pc) = some d →
      bioRefinableInstr d = true → d.size = sz → d.instr.op = op →
      NoQuantaRdAt 0 sh (c.pc + BitVec.ofNat 32 sz) →
      (∀ (k : PicoStoreKind) rs1 rs2 imm, op ≠ k.toOp rs1 rs2 imm) →
      (∀ (k : PicoBranchKind) rs1 rs2 imm, op ≠ k.toOp rs1 rs2 imm) →
      StepPrecondStream 0 c sh (envs t) := by
    intro c sh t d sz op hct hcp hpcAl hdec href hsz hop hNqr hNS hNB
    unfold StepPrecondStream StepPrecond
    dsimp only
    rw [hct, hcp, hpcAl, hdec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsz, hop]
    exact ⟨⟨href, hNqr, fun k r1 r2 i h => absurd h (hNS k r1 r2 i)⟩,
      fun k r1 r2 i h => absurd h (hNB k r1 r2 i)⟩
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream 0 c sh (envs t) := by
    intro c sh t hInv
    rcases hInv with hTrap | ⟨hct, hcp, hIm, hPc⟩
    · simp [StepPrecondStream, StepPrecond, hTrap]
    · simp only [smokeC0Pcs, List.mem_cons, List.not_mem_nil, or_false] at hPc
      rcases hPc with h | h | h | h | h | h | h | h | h
      · obtain ⟨d, hd, _, hr, hsz, hop⟩ := hDecAligned sh hIm 2 (by decide) 2 (.ADD .x26 .x0 .a0)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hPreOfOp c sh t d 2 _ hct hcp (by rw [h]; decide) (by rw [h]; exact hd) hr hsz hop
          (by rw [h]; exact hNoQuantaAt sh hIm 0x0a#32 (by simp))
          (fun k _ _ _ heq => by cases k <;> cases heq)
          (fun k _ _ _ heq => by cases k <;> cases heq)
      · obtain ⟨d, hd, _, hr, hsz, hop⟩ := hDec0a sh hIm
        exact hPreOfOp c sh t d 2 _ hct hcp (by rw [h]; decide) (by rw [h]; exact hd) hr hsz hop
          (by rw [h]; exact hNoQuantaAt sh hIm 0x0c#32 (by simp))
          (fun k _ _ _ heq => by cases k <;> cases heq)
          (fun k _ _ _ heq => by cases k <;> cases heq)
      · obtain ⟨d, hd, _, hr, hsz, hop⟩ := hDecAligned sh hIm 3 (by decide) 4 (.ADD .a2 .x26 .x27)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hPreOfOp c sh t d 4 _ hct hcp (by rw [h]; decide) (by rw [h]; exact hd) hr hsz hop
          (by rw [h]; exact hNoQuantaAt sh hIm 0x10#32 (by simp))
          (fun k _ _ _ heq => by cases k <;> cases heq)
          (fun k _ _ _ heq => by cases k <;> cases heq)
      · obtain ⟨d, hd, _, hr, hsz, hop⟩ := hDecAligned sh hIm 4 (by decide) 4 (.SLTU .a3 .a2 .x26)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hPreOfOp c sh t d 4 _ hct hcp (by rw [h]; decide) (by rw [h]; exact hd) hr hsz hop
          (by rw [h]; exact hNoQuantaAt sh hIm 0x14#32 (by simp))
          (fun k _ _ _ heq => by cases k <;> cases heq)
          (fun k _ _ _ heq => by cases k <;> cases heq)
      · obtain ⟨d, hd, _, hr, hsz, hop⟩ := hDecAligned sh hIm 5 (by decide) 4
          (.ADDI .a4 .x0 (.int64 1)) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hPreOfOp c sh t d 4 _ hct hcp (by rw [h]; decide) (by rw [h]; exact hd) hr hsz hop
          (by rw [h]; exact hNoQuantaAt sh hIm 0x18#32 (by simp))
          (fun k _ _ _ heq => by cases k <;> cases heq)
          (fun k _ _ _ heq => by cases k <;> cases heq)
      · obtain ⟨d, hd, _, hr, hsz, hop⟩ := hDecAligned sh hIm 6 (by decide) 4
          (.ADDI .x17 .a2 (.int64 0)) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hPreOfOp c sh t d 4 _ hct hcp (by rw [h]; decide) (by rw [h]; exact hd) hr hsz hop
          (by rw [h]; exact hNoQuantaAt sh hIm 0x1c#32 (by simp))
          (fun k _ _ _ heq => by cases k <;> cases heq)
          (fun k _ _ _ heq => by cases k <;> cases heq)
      · obtain ⟨d, hd, _, hr, hsz, hop⟩ := hDecAligned sh hIm 7 (by decide) 4
          (.ADDI .x17 .a3 (.int64 0)) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hPreOfOp c sh t d 4 _ hct hcp (by rw [h]; decide) (by rw [h]; exact hd) hr hsz hop
          (by rw [h]; exact hNoQuantaAt sh hIm 0x20#32 (by simp))
          (fun k _ _ _ heq => by cases k <;> cases heq)
          (fun k _ _ _ heq => by cases k <;> cases heq)
      · obtain ⟨d, hd, _, hr, hsz, hop⟩ := hDecAligned sh hIm 8 (by decide) 4
          (.ADDI .x28 .a4 (.int64 0)) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hPreOfOp c sh t d 4 _ hct hcp (by rw [h]; decide) (by rw [h]; exact hd) hr hsz hop
          (by rw [h]; exact hNoQuantaAt sh hIm 0x24#32 (by simp))
          (fun k _ _ _ heq => by cases k <;> cases heq)
          (fun k _ _ _ heq => by cases k <;> cases heq)
      · have hDec24 : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
          rw [decode_aligned_eq (by decide) (by rw [h]; decide) (hIm.1 9 (by decide))]
          decide
        unfold StepPrecondStream StepPrecond
        dsimp only
        simp only [hct, Bool.false_eq_true, ↓reduceIte, hcp, hDec24]
        refine ⟨?_, trivial⟩
        rw [show c.pc &&& ~~~1#32 = 0x24#32 by rw [h]; decide]
        have hpw : picoLatchedWord 0 sh 0x24#32 = 0#32 := by
          unfold picoLatchedWord
          dsimp only
          rw [show (0x24#32).getLsbD 1 = false by decide, Bool.false_and,
            ite_eq_right (by decide)]
          have hfw := fetchWord32_at_aligned 0 sh 9 (by decide)
          rw [hIm.1 9 (by decide)] at hfw
          exact hfw.2
        rw [hpw]
        decide
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore 0 c sh e
      Inv c' sh' := by
    intro c sh tRd tWb hInv
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    change let (c', sh', _) := stepCore 0 c sh e; Inv c' sh'
    dsimp only
    rcases hInv with hTrap | ⟨hct, hcp, hIm, hPc⟩
    · rw [stepCore_trapped_idempotent 0 c sh e hTrap]
      exact Or.inl hTrap
    · have hPureStep : ∀ (op : Operation) (sz : Nat) (rd : Reg),
          archFifoRdMask op = 0#4 → archEventRd op = false → opArchRd op = some rd →
          rd ∈ [.x26, .x27, .a2, .a3, .a4] →
          op ∈ [.ADD .x26 .x0 .a0, .ADD .x27 .x0 .a1, .ADD .a2 .x26 .x27,
            .SLTU .a3 .a2 .x26, .ADDI .a4 .x0 (.int64 1)] →
          let res := stepCoreCleanOp 0 c sh e op sz
          res.1.trapped = false ∧ res.1.pendingWb = none ∧
          res.1.pc = ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 ∧
          res.2.1 = sh := by
        intro op sz rd hfm hev hrd hRdMem hOpMem
        have hrb : checkArchReadBlock c sh op = none := by
          unfold checkArchReadBlock
          rw [hfm, hev]
          rfl
        have hpop : popMaskedFifos sh (archFifoRdMask op) = sh := by
          rw [hfm]
          cases sh
          rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hRdMem hOpMem
        have hcw : checkWriteBlock sh e rd = none := by
          rcases hRdMem with rfl | rfl | rfl | rfl | rfl <;> rfl
        have hdw : ∀ (c' : BioCoreState) (w : BitVec 32),
            (applyDeviceWrite c' sh rd w).1.trapped = c'.trapped ∧
            (applyDeviceWrite c' sh rd w).1.pendingWb = c'.pendingWb ∧
            (applyDeviceWrite c' sh rd w).2 = sh := fun c' w => by
          rcases hRdMem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
        have hNextId : ∀ x : BitVec 32,
            (Int64.ofBitVec ((x &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
              x &&& ~~~1#32 := fun x => by wnf_omega
        unfold stepCoreCleanOp
        rw [hrb, hpop]
        rcases hOpMem with rfl | rfl | rfl | rfl | rfl
        all_goals
          dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects,
            Config.bits, Xlen.bits, MachineData.setReg, ConstExpr.interp!]
          rw [hrd]
          dsimp only [Option.map]
          rw [hcw]
          dsimp only
          have := hdw c
          exact ⟨(this _).1.trans hct, (this _).2.1.trans hcp, hNextId _, (this _).2.2⟩
      have hPushNext : ∀ (rs : Reg) (curPc nextPc : BitVec 32),
          rs.toNat < 16 → c.pc = curPc → curPc ∈ smokeC0Pcs → nextPc ∈ smokeC0Pcs →
          ((curPc &&& ~~~1#32) + 4#32) &&& ~~~1#32 = nextPc →
          let res := stepCoreCleanOp 0 c sh e (.ADDI .x17 rs (.int64 0)) 4
          Inv res.1 res.2.1 := by
        intro rs curPc nextPc hrs hpc hcur hnext hstepPc
        cases hw : (sh.fifos.get ⟨1, by decide⟩).writable
        · have hs := stepCoreCleanOp_mv_pushFifo_full 0 c sh e ⟨1, by decide⟩ rs 4 hrs hw
          change stepCoreCleanOp 0 c sh e (.ADDI .x17 rs (.int64 0)) 4 = _ at hs
          rw [hs]
          exact Or.inr ⟨hct, hcp, hIm, hpc ▸ hcur⟩
        · have hs := stepCoreCleanOp_mv_pushFifo_ok 0 c sh e ⟨1, by decide⟩ rs 4 hrs hw
          change stepCoreCleanOp 0 c sh e (.ADDI .x17 rs (.int64 0)) 4 = _ at hs
          rw [hs]
          dsimp only
          exact Or.inr ⟨hct, hcp, hIm, by
            dsimp only
            rw [hpc, hstepPc]
            exact hnext⟩
      simp only [smokeC0Pcs, List.mem_cons, List.not_mem_nil, or_false] at hPc
      rcases hPc with h | h | h | h | h | h | h | h | h
      · obtain ⟨d, hd, hwf, _, hsz, hop⟩ := hDecAligned sh hIm 2 (by decide) 2 (.ADD .x26 .x0 .a0)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [stepCore_eq_clean_of_wellFormed 0 c sh e hct hcp
          (by rw [show c.pc &&& ~~~1#32 = 0x08#32 by rw [h]; decide]; exact hd) hwf, hsz, hop]
        have hP := hPureStep (.ADD .x26 .x0 .a0) 2 .x26 rfl rfl rfl (by simp) (by simp)
        exact Or.inr ⟨hP.1, hP.2.1, hP.2.2.2 ▸ hIm,
          by rw [hP.2.2.1, h]; simp [smokeC0Pcs]⟩
      · obtain ⟨d, hd, hwf, _, hsz, hop⟩ := hDec0a sh hIm
        rw [stepCore_eq_clean_of_wellFormed 0 c sh e hct hcp
          (by rw [show c.pc &&& ~~~1#32 = 0x0a#32 by rw [h]; decide]; exact hd) hwf, hsz, hop]
        have hP := hPureStep (.ADD .x27 .x0 .a1) 2 .x27 rfl rfl rfl (by simp) (by simp)
        exact Or.inr ⟨hP.1, hP.2.1, hP.2.2.2 ▸ hIm,
          by rw [hP.2.2.1, h]; simp [smokeC0Pcs]⟩
      · obtain ⟨d, hd, hwf, _, hsz, hop⟩ := hDecAligned sh hIm 3 (by decide) 4 (.ADD .a2 .x26 .x27)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [stepCore_eq_clean_of_wellFormed 0 c sh e hct hcp
          (by rw [show c.pc &&& ~~~1#32 = 0x0c#32 by rw [h]; decide]; exact hd) hwf, hsz, hop]
        have hP := hPureStep (.ADD .a2 .x26 .x27) 4 .a2 rfl rfl rfl (by simp) (by simp)
        exact Or.inr ⟨hP.1, hP.2.1, hP.2.2.2 ▸ hIm,
          by rw [hP.2.2.1, h]; simp [smokeC0Pcs]⟩
      · obtain ⟨d, hd, hwf, _, hsz, hop⟩ := hDecAligned sh hIm 4 (by decide) 4 (.SLTU .a3 .a2 .x26)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [stepCore_eq_clean_of_wellFormed 0 c sh e hct hcp
          (by rw [show c.pc &&& ~~~1#32 = 0x10#32 by rw [h]; decide]; exact hd) hwf, hsz, hop]
        have hP := hPureStep (.SLTU .a3 .a2 .x26) 4 .a3 rfl rfl rfl (by simp) (by simp)
        exact Or.inr ⟨hP.1, hP.2.1, hP.2.2.2 ▸ hIm,
          by rw [hP.2.2.1, h]; simp [smokeC0Pcs]⟩
      · obtain ⟨d, hd, hwf, _, hsz, hop⟩ := hDecAligned sh hIm 5 (by decide) 4
          (.ADDI .a4 .x0 (.int64 1)) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [stepCore_eq_clean_of_wellFormed 0 c sh e hct hcp
          (by rw [show c.pc &&& ~~~1#32 = 0x14#32 by rw [h]; decide]; exact hd) hwf, hsz, hop]
        have hP := hPureStep (.ADDI .a4 .x0 (.int64 1)) 4 .a4 rfl rfl rfl (by simp) (by simp)
        exact Or.inr ⟨hP.1, hP.2.1, hP.2.2.2 ▸ hIm,
          by rw [hP.2.2.1, h]; simp [smokeC0Pcs]⟩
      · obtain ⟨d, hd, hwf, _, hsz, hop⟩ := hDecAligned sh hIm 6 (by decide) 4
          (.ADDI .x17 .a2 (.int64 0)) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [stepCore_eq_clean_of_wellFormed 0 c sh e hct hcp
          (by rw [show c.pc &&& ~~~1#32 = 0x18#32 by rw [h]; decide]; exact hd) hwf, hsz, hop]
        exact hPushNext .a2 0x18#32 0x1c#32 (by decide) h (by simp [smokeC0Pcs])
          (by simp [smokeC0Pcs]) (by decide)
      · obtain ⟨d, hd, hwf, _, hsz, hop⟩ := hDecAligned sh hIm 7 (by decide) 4
          (.ADDI .x17 .a3 (.int64 0)) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [stepCore_eq_clean_of_wellFormed 0 c sh e hct hcp
          (by rw [show c.pc &&& ~~~1#32 = 0x1c#32 by rw [h]; decide]; exact hd) hwf, hsz, hop]
        exact hPushNext .a3 0x1c#32 0x20#32 (by decide) h (by simp [smokeC0Pcs])
          (by simp [smokeC0Pcs]) (by decide)
      · obtain ⟨d, hd, hwf, _, hsz, hop⟩ := hDecAligned sh hIm 8 (by decide) 4
          (.ADDI .x28 .a4 (.int64 0)) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [stepCore_eq_clean_of_wellFormed 0 c sh e hct hcp
          (by rw [show c.pc &&& ~~~1#32 = 0x20#32 by rw [h]; decide]; exact hd) hwf, hsz, hop]
        have hs := stepCoreCleanOp_mv_deviceWrite 0 c sh e .x28 .a4 4 (by decide) rfl (by decide)
        dsimp only at hs
        rw [hs]
        dsimp only
        exact Or.inr ⟨hct, hcp, hIm, by
          dsimp only
          rw [h]
          simp [smokeC0Pcs]⟩
      · have hDec24 : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
          rw [decode_aligned_eq (by decide) (by rw [h]; decide) (hIm.1 9 (by decide))]
          decide
        unfold stepCore
        simp only [hct, Bool.false_eq_true, ↓reduceIte, hcp, hDec24]
        exact Or.inl rfl
  obtain ⟨core₁, sh₁, hIo, _, _, hpc₁, hx26₁, hx27₁, ha2₁, ha3₁, _, _, _, _⟩ :=
    smokeC0Compute_coreIoExec core₀ sh₀ a b hnt hnp hpc ha0 ha1 him
  have hPost1 : Post core₁ sh₁ := by
    refine ⟨hpc₁, hx26₁, hx27₁, ?_⟩
    rw [ha2₁, ha3₁, evalWords32_cons, evalWords32_cons, evalWords32_nil]
    have ⟨hAdd, _⟩ := u32_add_carry_spec a b
    omega
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    coreIoExec_to_qPicoRv32 0 q core₀ sh₀ envs readys t0 5 hlive hrel hNoQEnv Inv Post
      (Or.inr ⟨hnt, hnp, him, by rw [hpc]; simp [smokeC0Pcs]⟩) hInvPre hInvNext
      (fun clks hcl => ⟨core₁, sh₁, [], smokeC0ComputePcs, hIo clks hcl, hPost1⟩)
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel',
    hPost.1, hPost.2.1, hPost.2.2.1, hPost.2.2.2⟩

/-! ## 6. `ByteCtStep` Smoke Tests (Sub-Image SWAR `lh`/`sh` + `lw`/`sw`, Templates, Block) -/

/-- Standalone 26-byte RV32IMC SWAR + 32-bit subroutine (`0x1010..0x102a`):
`lh t0,0(a0); lh t1,2(a0); c.add t0,t1; sh t0,0(a0); sh t1,2(a0); lw a1,0(a0); sw a1,0(a2)`. -/
def swarSubrImg : ByteArray :=
  ByteArray.mk #[
    0x83, 0x12, 0x05, 0x00,  -- 0x1010 (4B): lh    t0, 0(a0)
    0x03, 0x13, 0x25, 0x00,  -- 0x1014 (4B): lh    t1, 2(a0)
    0x9a, 0x92,              -- 0x1018 (2B): c.add t0, t1
    0x23, 0x10, 0x55, 0x00,  -- 0x101a (4B): sh    t0, 0(a0)
    0x23, 0x11, 0x65, 0x00,  -- 0x101e (4B): sh    t1, 2(a0)
    0x83, 0x25, 0x05, 0x00,  -- 0x1022 (4B): lw    a1, 0(a0)
    0x23, 0x20, 0xb6, 0x00   -- 0x1026 (4B): sw    a1, 0(a2)
  ]

/-- Enclosing 46-byte full binary (`0x1000..0x102e`) containing `swarSubrImg` at `0x1010`. -/
def swarFullImg : ByteArray :=
  ByteArray.mk (Array.replicate 16 0x13 ++ swarSubrImg.data ++ Array.replicate 4 0x00)

/-- Public leakage trace of `swarSubrImg` for public pointers `(pa, pb)`. -/
def swarSubrLeak (pa pb : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x1010#32 4, .load pa .W16,
    .fetch 0x1014#32 4, .load (pa + 2#32) .W16,
    .fetch 0x1018#32 2,
    .fetch 0x101a#32 4, .store pa .W16,
    .fetch 0x101e#32 4, .store (pa + 2#32) .W16,
    .fetch 0x1022#32 4, .load pa .W32,
    .fetch 0x1026#32 4, .store pb .W32 ]

/-- **Headline 5 (`ByteCtStep` SWAR `lh`/`sh` + `lw`/`sw` + `SubImageAt` Relocation):**
Verifies `swarSubrImg` ONCE using `kstep_bct` + `kstep_bct_load16`/`store16` +
`kstep_bct_load32`/`store32` + `u32_At_eq_u16_sep` + `ecancel`, and transfers the CT proof
directly into the enclosing full binary `swarFullImg` via `eventually_byteStepCT_subimage`! -/
theorem smoke_subimage_swar_lh_sh_lw_sw_ct (prof : CtProfile) (pa pb : BitVec 32)
    (wIn wDst : UInt32) (R : Mem 32 → Prop) (s : MachineData 32)
    (hpa : isAligned .W32 pa = true) (hpb : isAligned .W32 pb = true)
    (hmem : s.dmem =⋆ Eq (wIn.At pa) ⋆ Eq (wDst.At pb) ⋆ R) :
    let lo0 : BitVec 16 := wIn.toBitVec.extractLsb' 0 16
    let hi0 : BitVec 16 := wIn.toBitVec.extractLsb' 16 16
    let lo1 : BitVec 16 := (lo0.signExtend 32 + hi0.signExtend 32).setWidth 16
    let wOut : UInt32 := UInt32.ofBitVec (hi0 ++ lo1)
    Eventually (byteStepCT Config.rv32imc prof swarFullImg 0x1000#32)
      (fun st => st.ms.pc = 0x102a ∧
        (st.ms.data.dmem =⋆ Eq (wOut.At pa) ⋆ Eq (wOut.At pb) ⋆ R) ∧
        st.leak = swarSubrLeak pa pb)
      ⟨⟨{ s with regs := (s.regs.set .a0 pa).set .a2 pb }, 0x1010⟩, []⟩ := by
  intro lo0 hi0 lo1 wOut
  have hsub : SubImageAt swarFullImg swarSubrImg 0x1000#32 0x1010#32 :=
    subImageAt_of_check (by decide)
  refine eventually_byteStepCT_subimage hsub ?_
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  dsimp only [RegFile.set] at hmem ⊢
  have hpa16 : isAligned .W16 pa = true := by
    rw [isAligned_iff_mod] at hpa ⊢
    dsimp only [MemWidth.bytes] at hpa ⊢
    omega
  have hpa2 : isAligned .W16 (pa + 2#32) = true := by
    rw [isAligned_iff_mod] at hpa16 ⊢
    dsimp only [MemWidth.bytes] at hpa16 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt := pa.isLt
    omega
  have hadd0 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 0) = a := fun a => by
    change a + 0#32 = a
    exact BitVec.add_zero a
  have hadd2 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 2) = a + 2#32 :=
    fun _ => rfl
  rw [u32_At_eq_u16_sep wIn pa] at hmem
  change dm =⋆ Eq ((UInt16.ofBitVec lo0).At pa) ⋆ Eq ((UInt16.ofBitVec hi0).At (pa + 2#32)) ⋆
    Eq (wDst.At pb) ⋆ R at hmem
  have hhiEq : (hi0.signExtend 32).setWidth 16 = hi0 := by wnf_omega
  have hwSplit : Eq (wOut.At pa) =
      Eq ((UInt16.ofBitVec lo1).At pa) ⋆ Eq ((UInt16.ofBitVec hi0).At (pa + 2#32)) := by
    have hs := u32_At_eq_u16_sep wOut pa
    have h0 : wOut.toBitVec.extractLsb' 0 16 = lo1 := by
      dsimp only [wOut]
      wnf_omega
    have h1 : wOut.toBitVec.extractLsb' 16 16 = hi0 := by
      dsimp only [wOut]
      wnf_omega
    rwa [h0, h1] at hs
  -- 0x1010: lh t0, 0(a0)
  kstep_bct ⟨.LH .t0 ⟨.a0, 0⟩⟩
  rw [hadd0 pa]
  rw [load_all_u16_sep (v := UInt16.ofBitVec lo0) (by
    dsimp only
    ecancel) hpa16]
  kstep_bct_norm
  change Eventually _ _ (⟨⟨_, 0x1014⟩, [.fetch 0x1010#32 4, .load pa .W16]⟩ : MachineStateCT 32)
  -- 0x1014: lh t1, 2(a0)
  kstep_bct ⟨.LH .t1 ⟨.a0, 2⟩⟩
  rw [hadd2 pa]
  rw [load_all_u16_sep (v := UInt16.ofBitVec hi0) (by
    dsimp only
    ecancel) hpa2]
  kstep_bct_norm
  change Eventually _ _ (⟨⟨_, 0x1018⟩,
    [.fetch 0x1010#32 4, .load pa .W16, .fetch 0x1014#32 4, .load (pa + 2#32) .W16]⟩ :
    MachineStateCT 32)
  -- 0x1018: c.add t0, t1 (16-bit compressed)
  kstep_bct ⟨.ADD .t0 .t0 .t1⟩
  change Eventually _ _ (⟨⟨_, 0x101a⟩,
    [.fetch 0x1010#32 4, .load pa .W16, .fetch 0x1014#32 4, .load (pa + 2#32) .W16,
     .fetch 0x1018#32 2]⟩ : MachineStateCT 32)
  -- 0x101a: sh t0, 0(a0)
  kstep_bct ⟨.SH .t0 ⟨.a0, 0⟩⟩
  rw [hadd0 pa]
  refine store_all_u16_sep_cont (old := UInt16.ofBitVec lo0) (by
    dsimp only
    ecancel) hpa16 fun dm1 hdm1 => ?_
  kstep_bct_norm
  change dm1 =⋆ Eq ((UInt16.ofBitVec lo1).At pa) ⋆ _ at hdm1
  change Eventually _ _ (⟨⟨_, 0x101e⟩,
    [.fetch 0x1010#32 4, .load pa .W16, .fetch 0x1014#32 4, .load (pa + 2#32) .W16,
     .fetch 0x1018#32 2, .fetch 0x101a#32 4, .store pa .W16]⟩ : MachineStateCT 32)
  -- 0x101e: sh t1, 2(a0)
  kstep_bct ⟨.SH .t1 ⟨.a0, 2⟩⟩
  rw [hadd2 pa]
  refine store_all_u16_sep_cont (old := UInt16.ofBitVec hi0) (by
    dsimp only
    ecancel) hpa2 fun dm2 hdm2 => ?_
  kstep_bct_norm
  rw [hhiEq] at hdm2
  have hdm2W : dm2 =⋆ Eq (wOut.At pa) ⋆ Eq (wDst.At pb) ⋆ R := by
    rw [hwSplit]
    ecancel
  clear hdm2
  change Eventually _ _ (⟨⟨_, 0x1022⟩,
    [.fetch 0x1010#32 4, .load pa .W16, .fetch 0x1014#32 4, .load (pa + 2#32) .W16,
     .fetch 0x1018#32 2, .fetch 0x101a#32 4, .store pa .W16, .fetch 0x101e#32 4,
     .store (pa + 2#32) .W16]⟩ : MachineStateCT 32)
  -- 0x1022: lw a1, 0(a0)
  kstep_bct ⟨.LW .a1 ⟨.a0, 0⟩⟩
  rw [hadd0 pa]
  rw [load_all_u32_sep (v := wOut) (by
    dsimp only
    ecancel) hpa]
  kstep_bct_norm
  change Eventually _ _ (⟨⟨_, 0x1026⟩,
    [.fetch 0x1010#32 4, .load pa .W16, .fetch 0x1014#32 4, .load (pa + 2#32) .W16,
     .fetch 0x1018#32 2, .fetch 0x101a#32 4, .store pa .W16, .fetch 0x101e#32 4,
     .store (pa + 2#32) .W16, .fetch 0x1022#32 4, .load pa .W32]⟩ : MachineStateCT 32)
  -- 0x1026: sw a1, 0(a2)
  kstep_bct ⟨.SW .a1 ⟨.a2, 0⟩⟩
  rw [hadd0 pb]
  have hdm2Sw : dm2 =⋆ Eq (wDst.At pb) ⋆ (Eq (wOut.At pa) ⋆ R) := by
    rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l] at hdm2W
    exact hdm2W
  refine store_all_u32_sep_cont (old := wDst) hdm2Sw hpb fun dm3 hdm3 => ?_
  kstep_bct_norm
  have hdm3Final : dm3 =⋆ Eq (wOut.At pa) ⋆ Eq (wOut.At pb) ⋆ R := by
    have hwSign : UInt32.ofBitVec ((wOut.toBitVec.signExtend 32).setWidth 32) = wOut := by
      cases wOut
      simp [BitVec.signExtend_eq, BitVec.setWidth_eq]
    rw [hwSign, Std.ExtHashMap.sep_comm_l, ← Std.ExtHashMap.sep_assoc] at hdm3
    exact hdm3
  exact .done _ ⟨rfl, hdm3Final, rfl⟩

/-- Concrete 80-byte (20-instruction) RV32IM+Zmmul straight-line basic block (`0x1000..0x1050`):
word 0 is `addi a3, x0, 0` (patched per core in `spmdTemplate`), followed by `add`, `sub`, `xor`,
`mul`, and 15 `addi t0, t0, 1` ops. -/
def spmdBlockImg : ByteArray :=
  ByteArray.mk #[
    0x93, 0x06, 0x00, 0x00,  -- 00: addi a3, x0, 0
    0xb3, 0x02, 0xb5, 0x00,  -- 04: add  t0, a0, a1
    0x33, 0x03, 0xb5, 0x40,  -- 08: sub  t1, a0, a1
    0xb3, 0x43, 0xb5, 0x00,  -- 0c: xor  t2, a0, a1
    0x33, 0x06, 0xb5, 0x02,  -- 10: mul  a2, a0, a1
    0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00,
    0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00,
    0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00,
    0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00,
    0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00, 0x93, 0x82, 0x12, 0x00
  ]

def spmdTemplate : CodeTemplate (Fin 4) :=
  { base := spmdBlockImg
    patches := fun c => [patchWord32 0 (0x00000693#32 ||| (BitVec.ofNat 32 c.val <<< 20))] }

private def spmdBlockDecoded : List (Nat × Instr) :=
  [ (4, ⟨.ADDI .a3 .x0 0⟩),
    (4, ⟨.ADD .t0 .a0 .a1⟩),
    (4, ⟨.SUB .t1 .a0 .a1⟩),
    (4, ⟨.XOR .t2 .a0 .a1⟩),
    (4, ⟨.MUL .a2 .a0 .a1⟩) ] ++
  List.replicate 15 (4, ⟨.ADDI .t0 .t0 1⟩)

/-- **Headline 6 (Template Matching + 1-Call 20-Instruction Reflective Symbolic Block):**
Checks `CodeMatchesTemplate` via `by decide`, verifies unpatched-slot decode invariance via
`readU32LE_instantiate_of_disjoint`, and steps all 20 symbolic RV32IMC+Zmmul instructions
(`addi`/`add`/`sub`/`xor`/`mul`) in ONE `straightLineBlock_sound` call over arbitrary symbolic
`(a, b, dm)` (plus `stepBCTRunN_sound` concrete check). -/
theorem smoke_template_and_reflective_20instr_block (c : Fin 4) (a b : BitVec 32)
    (dm : Mem 32) :
    CodeMatchesTemplate (spmdTemplate.instantiate c) 0x1000#32 0x1000#32 spmdTemplate c ∧
    (∀ off ∈ [4, 8, 12, 16],
      readU32LE (spmdTemplate.instantiate c) off = readU32LE spmdTemplate.base off) ∧
    ∃ st' : MachineStateCT 32,
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x spmdBlockImg 0x1000#32) (· = st')
        ⟨⟨{ regs := (({} : RegFile 32).set .a0 a).set .a1 b, dmem := dm, csrs := {} },
          0x1000⟩, []⟩ ∧
      st'.ms.pc = 0x1050 ∧ st'.ms.data.regs.X12 = a * b ∧
      st'.ms.data.dmem = dm ∧ st'.leak.length = 20 := by
  have h4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr (.inl rfl))
    | 3, _ => exact .inr (.inr (.inr rfl))
  have hm :
      CodeMatchesTemplate (spmdTemplate.instantiate c) 0x1000#32 0x1000#32 spmdTemplate c := by
    rcases h4 with rfl | rfl | rfl | rfl <;> exact codeMatchesTemplate_of_check (by decide)
  have hUnp : ∀ off ∈ [4, 8, 12, 16],
      readU32LE (spmdTemplate.instantiate c) off = readU32LE spmdTemplate.base off := by
    intro off hoff
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl <;>
      exact readU32LE_instantiate_of_disjoint spmdTemplate c _ (by
        rcases h4 with rfl | rfl | rfl | rfl <;> decide)
  have hchk : checkStraightLineBlock Config.rv32imc spmdBlockImg 0x1000#32 0x1000
      spmdBlockDecoded = true := by decide
  let r0 : RegFile 32 := (({} : RegFile 32).set .a0 a).set .a1 b
  let rFinal : RegFile 32 :=
    (((((r0.set .a3 0#32).set .t0 (a + b)).set .t1 (a - b)).set .t2 (a ^^^ b)).set
      .a2 (a * b)).set .t0
      (a + b + 1#32 + 1#32 + 1#32 + 1#32 + 1#32 + 1#32 + 1#32 + 1#32 +
       1#32 + 1#32 + 1#32 + 1#32 + 1#32 + 1#32 + 1#32)
  let leakFinal : LeakTrace 32 :=
    (List.range 20).map fun i => .fetch (0x1000#32 + BitVec.ofNat 32 (4 * i)) 4
  let stFinal : MachineStateCT 32 :=
    ⟨⟨{ regs := rFinal, dmem := dm, csrs := {} }, 0x1050⟩, leakFinal⟩
  have hblk :
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x spmdBlockImg 0x1000#32) (· = stFinal)
        ⟨⟨{ regs := r0, dmem := dm, csrs := {} }, 0x1000⟩, []⟩ := by
    refine straightLineBlock_sound (block := spmdBlockDecoded) hchk ?_
    dsimp only [spmdBlockDecoded, List.replicate, List.cons_append, List.nil_append,
      execStraightLineCT, execDecodedCT, execDecoded, Instr.interp, Operation.interp,
      MachineData.setReg, ConstExpr.interp!, RegFile.get, RegFile.set,
      Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
      List.cons_append, List.nil_append, r0, rFinal, leakFinal, stFinal, List.range, List.map]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hm, hUnp, stFinal, hblk, rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SmokeTest
