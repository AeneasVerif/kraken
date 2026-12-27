/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.BioOnlyPolyP0Lift
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA BIO-Only Mode B Poly Engine P1 (`w6_p1`, Core 3) `CoreIoExec` Lift
(`BioCrypto.Pqc.MlDsa1Bio.BioOnlyPolyP1Lift`)

Machine-code verification of the 12th and final ML-DSA 1-BIO binary `w6_p1` (Core 3, awaits
software event `ev2`, clears `ev2`, pops echoed command from FIFO2 `x18`, drains FIFO2 so `w6_p0`
unblocks on `ev28`):
- Exact 38-step `_start → setEvMask(4) → evWait(ev2) → evClr(ev2) → restore x27 → pop(x18) →
  decode → sw arg, 4(sp) → 9-way halt dispatch → .Lcmd_halt` at `0x0090`,
- Preserves `BioFullImemLoaded w6_p1` (`.text` + `.rodata`), writes `arg.zeroExtend 32` to stack
  slot `0x0bd4`, drains FIFO2, and traps cleanly at `pc = 0x0090`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. `w6_p1` Sub-Images & Exact 38-Step PC Trace -/

def w6P1Addi4Subr : ByteArray := ByteArray.mk #[0x13, 0x07, 0x40, 0x00]
def w6P1Li4Subr : ByteArray := ByteArray.mk #[0x11, 0x47]
def w6P1RestX27Subr : ByteArray := ByteArray.mk #[0xb7, 0x2d, 0x80, 0x03, 0x85, 0x0d]
def w6P1DecSubr : ByteArray :=
  ByteArray.mk #[0x13, 0x75, 0xf4, 0x00, 0x93, 0x55, 0x44, 0x00, 0x23, 0x22, 0xb1, 0x00]
def w6P1DispSubr : ByteArray :=
  ByteArray.mk #[0x7d, 0x15, 0x0d, 0xc1, 0x7d, 0x15, 0x05, 0xc1, 0x7d, 0x15, 0x19, 0xcd,
                 0x7d, 0x15, 0x11, 0xcd, 0x7d, 0x15, 0x09, 0xcd, 0x7d, 0x15, 0x29, 0xc1,
                 0x7d, 0x15, 0x29, 0xc9, 0x7d, 0x15, 0x1d, 0xc9, 0x05, 0xa8]

/-- Exact 38-step secret-independent PC trace for `w6_p1` boot → `evWait ev2` → `evClr ev2` →
pop FIFO2 → decode → 9-way halt dispatch → trap at `0x0090`. -/
def w6P1BootHaltPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0014#32, 0x0018#32, 0x001a#32,
    0x001c#32, 0x0020#32, 0x0022#32, 0x0024#32, 0x0026#32, 0x0028#32, 0x002c#32, 0x002e#32,
    0x0030#32, 0x0034#32, 0x0038#32, 0x003c#32,
    0x0040#32, 0x0042#32, 0x0044#32, 0x0046#32, 0x0048#32, 0x004a#32, 0x004c#32, 0x004e#32,
    0x0050#32, 0x0052#32, 0x0054#32, 0x0056#32, 0x0058#32, 0x005a#32, 0x005c#32, 0x005e#32,
    0x0060#32, 0x0090#32 ]

private theorem w6P1_restX27_ev (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P1RestX27Subr 0x0028#32)
      (fun st => st.ms.pc = 0x002e ∧ st.ms.data.regs = rf.set .x27 mldsaQInv32 ∧
        st.leak = [] ++ [.fetch 0x0028#32 4, .fetch 0x002c#32 2])
      ⟨⟨⟨rf, ∅, {}⟩, 0x0028⟩, []⟩ := by
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  kstep_bct ⟨.LUI .x27 (.int64 14338)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 14338) <<< 12) =
    0x03802000#32 by decide]
  change Eventually _ _ (⟨⟨_, 0x002c⟩, [.fetch 0x0028#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x27 .x27 (.int64 1)⟩
  rw [show (0x03802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = mldsaQInv32 by
    decide]
  exact .done _ ⟨by dsimp only; decide, rfl, rfl⟩

private theorem w6P1_dec_ev (rf : RegFile 32) (oldW : BitVec 32) (op : BitVec 4) (arg : BitVec 28)
    (hs0 : rf.get .s0 = encodeBioOnlyPolyCmd (.halt op arg)) (hsp : rf.get .sp = 0x0bd0#32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P1DecSubr 0x0030#32)
      (fun st => st.ms.pc = 0x003c ∧
        (st.ms.data.regs = (rf.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32) ∧
         (st.ms.data.dmem =⋆ Eq ((words32ToBytes [arg.zeroExtend 32]).At 0x0bd4#32) ⋆
           Std.ExtHashMap.emp)) ∧
        st.leak = [] ++ [.fetch 0x0030#32 4, .fetch 0x0034#32 4, .fetch 0x0038#32 4,
          .store 0x0bd4#32 .W32])
      ⟨⟨⟨rf, (words32ToBytes [oldW]).At 0x0bd4#32, {}⟩, 0x0030⟩, []⟩ := by
  have hLo : encodeBioOnlyPolyCmd (.halt op arg) &&& 15#32 = op.zeroExtend 32 := by
    unfold encodeBioOnlyPolyCmd BioOnlyPolyCmd.opcode BioOnlyPolyCmd.arg
    wnf_omega
  have hHi : encodeBioOnlyPolyCmd (.halt op arg) >>> 4 = arg.zeroExtend 32 := by
    unfold encodeBioOnlyPolyCmd BioOnlyPolyCmd.opcode BioOnlyPolyCmd.arg
    wnf_omega
  have hmem0 : (words32ToBytes [oldW]).At 0x0bd4#32 =⋆
      Eq ((UInt32.ofBitVec oldW).At 0x0bd4#32) ⋆ Std.ExtHashMap.emp := by
    rw [words32ToBytes_singleton_at]
    exact mem_sep_emp _
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  dsimp only [RegFile.get] at hs0 hsp
  subst hs0
  subst hsp
  kstep_bct ⟨.ANDI .a0 .s0 (.int64 15)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 15) = 15#32 by decide, hLo]
  change Eventually _ _ (⟨⟨_, 0x0034⟩, [.fetch 0x0030#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.SRLI .a1 .s0 4⟩
  rw [show (encodeBioOnlyPolyCmd (.halt op arg)).ushiftRight (4 % 32) = arg.zeroExtend 32 by
    simpa [BitVec.ushiftRight_eq'] using hHi]
  change Eventually _ _ (⟨⟨_, 0x0038⟩, [.fetch 0x0030#32 4,
  .fetch 0x0034#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.SW .a1 ⟨.sp, .int64 4⟩⟩
  change (MachineData.store _ 0x0bd4#32 (mw := .W32) _ _).All _
  refine store_all_u32_sep_cont (old := UInt32.ofBitVec oldW) hmem0 (by decide) fun dm1 hdm1 => ?_
  kstep_bct_norm
  rw [show UInt32.ofBitVec ((arg.zeroExtend 32).setWidth 32) =
      UInt32.ofBitVec (arg.zeroExtend 32) by simp [BitVec.setWidth_eq],
    ← words32ToBytes_singleton_at] at hdm1
  exact .done _ ⟨by dsimp only; decide, ⟨rfl, hdm1⟩, rfl⟩

private theorem w6P1_disp_ev (rf : RegFile 32) (op : BitVec 4) (hOp : 9 ≤ op.toNat)
    (ha0 : rf.get .a0 = op.zeroExtend 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P1DispSubr 0x0040#32)
      (fun st => st.ms.pc = 0x0090 ∧
        (st.ms.data.regs.get .sp = rf.get .sp ∧
         st.ms.data.regs.get .x26 = rf.get .x26 ∧ st.ms.data.regs.get .x27 = rf.get .x27) ∧
        st.leak = [] ++ [.fetch 0x0040#32 2, .fetch 0x0042#32 2, .branch false,
          .fetch 0x0044#32 2, .fetch 0x0046#32 2, .branch false,
          .fetch 0x0048#32 2, .fetch 0x004a#32 2, .branch false,
          .fetch 0x004c#32 2, .fetch 0x004e#32 2, .branch false,
          .fetch 0x0050#32 2, .fetch 0x0052#32 2, .branch false,
          .fetch 0x0054#32 2, .fetch 0x0056#32 2, .branch false,
          .fetch 0x0058#32 2, .fetch 0x005a#32 2, .branch false,
          .fetch 0x005c#32 2, .fetch 0x005e#32 2, .branch false,
          .fetch 0x0060#32 2, .jump])
      ⟨⟨⟨rf, ∅, {}⟩, 0x0040⟩, []⟩ := by
  have hSubNe : ∀ k : Nat, 1 ≤ k → k ≤ 8 →
      op.zeroExtend 32 - BitVec.ofNat 32 k ≠ 0#32 := by
    intro k hk1 hk8 heq
    have htn := congrArg BitVec.toNat heq
    have hlt : op.toNat < 16 := op.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat] at htn
    omega
  have hStepAdd : ∀ k : Nat, (op.zeroExtend 32 - BitVec.ofNat 32 k) + 0xffffffff#32 =
      op.zeroExtend 32 - BitVec.ofNat 32 (k + 1) := by
    intro k
    have : BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1#32 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [this]
    wnf_omega
  have hSetSet : ∀ (r : RegFile 32) (u v : BitVec 32), (r.set .a0 u).set .a0 v = r.set .a0 v := by
    intro r u v
    cases r
    rfl
  have hGetSet : ∀ (r : RegFile 32) (v : BitVec 32), (r.set .a0 v).X10 = v := fun _ _ => rfl
  have ha0' : rf.X10 = op.zeroExtend 32 - BitVec.ofNat 32 0 := by simpa [RegFile.get] using ha0
  change Eventually _ _ (⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x0040#32 : BitVec 32).zeroExtend 64)⟩,
    []⟩ : MachineStateCT 32)
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x0042#32) (pc2 := 0x0044#32) (disp := 34)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [ha0', hStepAdd 0]; exact hSubNe 1 (by decide) (by decide)) ?_
  rw [ha0', hStepAdd 0]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x0046#32) (pc2 := 0x0048#32) (disp := 32)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 1]; exact hSubNe 2 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 1, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x004a#32) (pc2 := 0x004c#32) (disp := 30)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 2]; exact hSubNe 3 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 2, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x004e#32) (pc2 := 0x0050#32) (disp := 28)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 3]; exact hSubNe 4 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 3, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x0052#32) (pc2 := 0x0054#32) (disp := 26)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 4]; exact hSubNe 5 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 4, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x0056#32) (pc2 := 0x0058#32) (disp := 66)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 5]; exact hSubNe 6 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 5, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x005a#32) (pc2 := 0x005c#32) (disp := 82)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 6]; exact hSubNe 7 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 6, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x005e#32) (pc2 := 0x0060#32) (disp := 54)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 7]; exact hSubNe 8 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 7, hSetSet,
    show Int64.ofBitVec ((0x0060#32 : BitVec 32).zeroExtend 64) = 0x0060 by decide]
  refine byteStepCT_fetch_step (sz := 2) (ins := ⟨.JAL .x0 (.int64 48)⟩) (by decide) ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc,
    Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All]
  split
  · refine .done _ ⟨by dsimp only; decide,
      ⟨by dsimp only; rw [RegFile.set_x0]; exact RegFile.get_set_of_ne rf (by decide) _,
       by dsimp only; rw [RegFile.set_x0]; exact RegFile.get_set_of_ne rf (by decide) _,
       by dsimp only; rw [RegFile.set_x0]; exact RegFile.get_set_of_ne rf (by decide) _⟩, ?_⟩
    dsimp only
    rw [show BitVec.setWidth 32 (Int64.toBitVec 96) = 0x0060#32 by decide]
    simp
  · rename_i hne
    exact absurd (by decide) hne

/-! ## 2. `w6_p1` Full 38-Step Boot + Handshake + Halt `CoreIoExec 3` -/

/-- **`w6_p1` (Core 3) Boot + Handshake + Halt Dispatch (`CoreIoExec 3`, 38 steps):**
From `CoreResetReady` when `ev2` is set (`(4#32 &&& sh₀.aggregatedEvents) ≠ 0#32`) and FIFO2
holds `cmd :: rest` (`cmd = encodeBioOnlyPolyCmd (.halt op arg)` with `9 ≤ op.toNat`), runs all
38 steps along `w6P1BootHaltPcs`: initializes `sp = 0x0bd0`, `x26 = mldsaQ32`, awaits & clears
`ev2` (`4#24`), restores `x27 = mldsaQInv32`, pops `cmd` from FIFO2 (`x18`), stores
`arg.zeroExtend 32` to stack slot `0x0bd4`, preserves `BioFullImemLoaded w6_p1`, and traps cleanly
at `pc = 0x0090`! -/
theorem w6_p1_boot_halt_coreIoExec (op : BitVec 4) (arg : BitVec 28) (hOp : 9 ≤ op.toNat)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (clks : List (BitVec 30)) (hclks : clks.length = 38)
    (hReady : CoreResetReady c₀)
    (hIm : BioFullImemLoaded w6_p1 (sh₀.imems.get 3))
    (hEv2 : (4#32 &&& sh₀.aggregatedEvents) ≠ 0#32)
    (hFifo : (sh₀.fifos.get 2).entries = encodeBioOnlyPolyCmd (.halt op arg) :: rest) :
    let cmd := encodeBioOnlyPolyCmd (.halt op arg)
    ∃ c₁ sh₁,
      CoreIoExec 3 c₀ sh₀ clks c₁ sh₁
        [.evWait 4#32 sh₀.aggregatedEvents, .evClr 4#24, .fifoPop 2 cmd, .halt] w6P1BootHaltPcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x0090#32 ∧ c₁.regs.get .sp = 0x0bd0#32 ∧
      c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
      (sh₁.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
      (sh₁.fifos.get 2).entries = rest ∧
      sh₁.eventBits = sh₀.eventBits &&& ~~~4#24 ∧
      sh₁.fifoEvents = sh₀.fifoEvents ∧
      BioFullImemLoaded w6_p1 (sh₁.imems.get 3) := by
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | ⟨k8, _ | ⟨k9, _ | ⟨k10, _ | ⟨k11, _ | ⟨k12, _ | ⟨k13, _ | ⟨k14, _ | ⟨k15,
    _ | ⟨k16, _ | ⟨k17, _ | ⟨k18, _ | ⟨k19, _ | ⟨k20, _ | ⟨k21, _ | ⟨k22, _ | ⟨k23,
    _ | ⟨k24, _ | ⟨k25, _ | ⟨k26, _ | ⟨k27, _ | ⟨k28, _ | ⟨k29, _ | ⟨k30, _ | ⟨k31,
    _ | ⟨k32, _ | ⟨k33, _ | ⟨k34, _ | ⟨k35, _ | ⟨k36, _ | ⟨k37,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hclks
  let cmd := encodeBioOnlyPolyCmd (.halt op arg)
  have hcode0 := mldsa1Bio_codeMatches_of_imemLoaded 3 sh₀ (.bioOnly .p1) hIm.1
  have hTxtSz : (bioImageTextBytes w6_p1).size ≤ (0x0bdc#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    decide
  obtain ⟨hrel0, hloc0⟩ := mkRelWords (cid := 3) (c := c₀) (sh := sh₀) (addr := 0x0bdc#32) (n := 2)
    hReady.2.1 hReady.2.2.1 (by rw [hReady.1]; decide) hcode0 (by decide) (by decide) hTxtSz
  rw [hReady.1, show Int64.ofBitVec ((0#32 : BitVec 32).zeroExtend 64) = 0 by decide] at hrel0
  let w12 := bioReadWord32 3 sh₀ 0x0bdc#32
  let w16 := bioReadWord32 3 sh₀ (0x0bdc#32 + 4#32)
  have hRbw : readBioWords 3 sh₀ 0x0bdc#32 2 = [w12, w16] := rfl
  rw [hRbw] at hrel0 hloc0
  obtain ⟨cA, shA, ksA, hIoA, hrelA, hpcA, hPostA, _, hoffA⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms =>
        ms.data.regs = ((c₀.toScratchRegFile.set .sp 0x0bd0#32).set .x26 mldsaQ32).set .x27
          mldsaQInv32 ∧
        (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec 0#32).At 0x0bdc#32) ⋆
          Eq ((UInt32.ofBitVec 0#32).At 0x0be0#32) ⋆ Std.ExtHashMap.emp))
      (subImageAt_of_checkBio (by decide +kernel)) w6PolyStartSubr_pure hrel0 hloc0
      (w6PolyStart_ev c₀.toScratchRegFile w12 w16)
  have hcApc : cA.pc = 0x001c#32 := pc_of_rel_eq hrelA hpcA
  have hImA : BioFullImemLoaded w6_p1 (shA.imems.get 3) :=
    fullImemLoaded_preserved_above (wLo := 0x2f7) hIm hoffA
      (by have h1 := bioImageTextWords_length_le w6_p1
          have h2 : regionsHwCount w6_p1.textRegions ≤ 1156 := by decide
          omega)
      (by decide +kernel) (by simp)
  -- Step 8: 0x001c `addi a4, x0, 4`
  have hrelA' := mkRelEmpty hrelA.notTrapped hrelA.noPending (by rw [hcApc]; decide) hrelA.codeEq
  rw [hcApc, show Int64.ofBitVec ((0x001c#32 : BitVec 32).zeroExtend 64) = 0x1c by decide] at hrelA'
  have hEvA4 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P1Addi4Subr 0x001c#32)
      (fun st => st.ms.pc = 0x20 ∧ st.ms.data.regs = cA.toScratchRegFile.set .a4 4#32 ∧
        st.leak = [] ++ [.fetch 0x001c#32 4])
      ⟨⟨⟨cA.toScratchRegFile, ∅, {}⟩, 0x1c⟩, []⟩ := by
    refine byteStepCT_fetch_step (sz := 4) (ins := ⟨.ADDI .a4 .x0 (.int64 4)⟩) (by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc, Config.bits,
      Xlen.bits, Kraken.Effects.All]
    exact .done _ ⟨by dsimp only; decide,
      by dsimp only; rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 4) = 4#32 by
        decide],
      by dsimp only; rw [show BitVec.setWidth 32 (Int64.toBitVec 28) = 0x001c#32 by decide]⟩
  obtain ⟨cB, shB, ksB, hIoB, hrelB, hpcB, hregB, _, hoffB⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cA.toScratchRegFile.set .a4 4#32)
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelA' (fun _ ha => by simp at ha) hEvA4
  have hcBpc : cB.pc = 0x0020#32 := pc_of_rel_eq hrelB hpcB
  have hImB : BioFullImemLoaded w6_p1 (shB.imems.get 3) :=
    ⟨fun i hi => (hoffB.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImA.1 i hi),
     fun i hi => (hoffB.2.1 (BitVec.ofNat 10 (w6_p1.rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hImA.2 i hi)⟩
  -- Step 9: 0x0020 `c.mv x27, a4` (setEvMask := 4)
  obtain ⟨hw8, hv8⟩ : ∃ h : 8 < (bioImageTextWords w6_p1).length,
      (bioImageTextWords w6_p1)[8] = 0x877a8dba#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨hw9, hv9⟩ : ∃ h : 9 < (bioImageTextWords w6_p1).length,
      (bioImageTextWords w6_p1)[9] = 0x8eba4711#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dEvM, hEvMDec, hEvMWf, hEvMOp, hEvMSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 3 shB (cB.pc &&& ~~~1#32))
        (bioFetchWord32 3 shB (cB.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .x27 .x0 .a4 ∧ d.size = 2 := by
    rw [hcBpc, show (0x0020#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 8) by decide,
      bioFetchHalf_of_imemLoaded_0 hImB.1 hw8 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImB.1 hw8 (by decide), hv8]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoEvM := coreIoExec_cmv_setEvMask (cid := 3) (c := cB) (sh := shB) (rs := .a4) k9
    hrelB.notTrapped hrelB.noPending hEvMDec hEvMWf hEvMOp (by decide)
  dsimp only at hIoEvM
  have ha4B : cB.regs.get .a4 = 4#32 := by rw [← hrelB.regsEq .a4 (by decide), hregB]; rfl
  let cC : BioCoreState :=
    { cB with pc := ((cB.pc &&& ~~~1#32) + BitVec.ofNat 32 dEvM.size) &&& ~~~1#32,
              eventMask := cB.regs.get .a4 }
  have hcCpc : cC.pc = 0x0022#32 := by simp [cC, hcBpc, hEvMSz]
  -- Step 10: 0x0022 `c.mv a4, x30` (evWait 4)
  have hAggB : shB.aggregatedEvents = sh₀.aggregatedEvents := by
    have h1 := (hIoB [k8] rfl).comm_eq
    have h2 := (hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).comm_eq
    dsimp only [applyBioIoOps, List.foldl] at h1 h2
    unfold BioSharedState.aggregatedEvents
    rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1]
  obtain ⟨dEvW, hEvWDec, hEvWWf, hEvWOp, hEvWSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 3 shB (cC.pc &&& ~~~1#32))
        (bioFetchWord32 3 shB (cC.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .a4 .x0 .x30 ∧ d.size = 2 := by
    rw [hcCpc, show (0x0022#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 8 + 2) by decide,
      bioFetchHalf_of_imemLoaded_2 hImB.1 hw8 (by decide),
      bioFetchWord32_of_imemLoaded_2 hImB.1 hw9 (by decide), hv8, hv9]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoEvW := coreIoExec_cmv_evWait (cid := 3) (c := cC) (sh := shB) (rd := .a4) k10
    hrelB.notTrapped hrelB.noPending hEvWDec hEvWWf hEvWOp (by decide) (by decide)
    (Or.inr (by simp only [cC, ha4B, hAggB]; exact hEv2))
  dsimp only at hIoEvW
  let cD : BioCoreState :=
    { cC with pc := ((cC.pc &&& ~~~1#32) + BitVec.ofNat 32 dEvW.size) &&& ~~~1#32,
              regs := cC.regs.set .a4 shB.aggregatedEvents }
  have hcDpc : cD.pc = 0x0024#32 := by simp [cD, hcCpc, hEvWSz]
  -- Step 11: 0x0024 `c.li a4, 4`
  have hrelD := mkRelEmpty (c := cD) (sh := shB) hrelB.notTrapped hrelB.noPending
    (by rw [hcDpc]; decide) hrelB.codeEq
  rw [hcDpc, show Int64.ofBitVec ((0x0024#32 : BitVec 32).zeroExtend 64) = 0x24 by decide] at hrelD
  have hEvLi4 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P1Li4Subr 0x0024#32)
      (fun st => st.ms.pc = 0x26 ∧ st.ms.data.regs = cD.toScratchRegFile.set .a4 4#32 ∧
        st.leak = [] ++ [.fetch 0x0024#32 2])
      ⟨⟨⟨cD.toScratchRegFile, ∅, {}⟩, 0x24⟩, []⟩ := by
    refine byteStepCT_fetch_step (sz := 2) (ins := ⟨.ADDI .a4 .x0 (.int64 4)⟩) (by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc, Config.bits,
      Xlen.bits, Kraken.Effects.All]
    exact .done _ ⟨by dsimp only; decide,
      by dsimp only; rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 4) = 4#32 by
        decide],
      by dsimp only; rw [show BitVec.setWidth 32 (Int64.toBitVec 36) = 0x0024#32 by decide]⟩
  obtain ⟨cE, shE, ksE, hIoE, hrelE, hpcE, hregE, _, hoffE⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cD.toScratchRegFile.set .a4 4#32)
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelD (fun _ ha => by simp at ha) hEvLi4
  have hcEpc : cE.pc = 0x0026#32 := pc_of_rel_eq hrelE hpcE
  have hImE : BioFullImemLoaded w6_p1 (shE.imems.get 3) :=
    ⟨fun i hi => (hoffE.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImB.1 i hi),
     fun i hi => (hoffE.2.1 (BitVec.ofNat 10 (w6_p1.rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hImB.2 i hi)⟩
  -- Step 12: 0x0026 `c.mv x29, a4` (evClr 4#24)
  obtain ⟨hw10, hv10⟩ : ∃ h : 10 < (bioImageTextWords w6_p1).length,
      (bioImageTextWords w6_p1)[10] = 0x03802db7#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dEvC, hEvCDec, hEvCWf, hEvCOp, hEvCSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 3 shE (cE.pc &&& ~~~1#32))
        (bioFetchWord32 3 shE (cE.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .x29 .x0 .a4 ∧ d.size = 2 := by
    rw [hcEpc, show (0x0026#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 9 + 2) by decide,
      bioFetchHalf_of_imemLoaded_2 hImE.1 hw9 (by decide),
      bioFetchWord32_of_imemLoaded_2 hImE.1 hw10 (by decide), hv9, hv10]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoEvC := coreIoExec_cmv_evClr (cid := 3) (c := cE) (sh := shE) (rs := .a4) k12
    hrelE.notTrapped hrelE.noPending hEvCDec hEvCWf hEvCOp (by decide)
  dsimp only at hIoEvC
  have ha4E : cE.regs.get .a4 = 4#32 := by rw [← hrelE.regsEq .a4 (by decide), hregE]; rfl
  let cF : BioCoreState :=
    { cE with pc := ((cE.pc &&& ~~~1#32) + BitVec.ofNat 32 dEvC.size) &&& ~~~1#32 }
  let shF : BioSharedState :=
    { shE with eventBits := shE.eventBits &&& ~~~((cE.regs.get .a4).extractLsb' 0 24) }
  have hcFpc : cF.pc = 0x0028#32 := by simp [cF, hcEpc, hEvCSz]
  -- Steps 13-14: 0x0028..0x002e `lui x27, 0x03802; c.addi x27, 1`
  have hcodeF := bioCodeMatchesImage_of_coreIoExec_imemEq hrelE.codeEq hIoEvC rfl
  have hrelF := mkRelEmpty (c := cF) (sh := shF) hrelE.notTrapped hrelE.noPending
    (by rw [hcFpc]; decide) hcodeF
  rw [hcFpc, show Int64.ofBitVec ((0x0028#32 : BitVec 32).zeroExtend 64) = 0x28 by decide] at hrelF
  obtain ⟨cG, shG, ksG, hIoG, hrelG, hpcG, hregG, _, hoffG⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cF.toScratchRegFile.set .x27 mldsaQInv32)
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelF (fun _ ha => by simp at ha) (w6P1_restX27_ev cF.toScratchRegFile)
  have hcGpc : cG.pc = 0x002e#32 := pc_of_rel_eq hrelG hpcG
  have hImG : BioFullImemLoaded w6_p1 (shG.imems.get 3) :=
    ⟨fun i hi => (hoffG.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImE.1 i hi),
     fun i hi => (hoffG.2.1 (BitVec.ofNat 10 (w6_p1.rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hImE.2 i hi)⟩
  -- Step 15: 0x002e `c.mv s0, x18` (fifoPop 2 cmd)
  have hFG : (shG.fifos.get 2).entries = cmd :: rest := by
    have h1 := (hIoG [k13, k14] rfl).comm_eq.1
    have h2 := (hIoE [k11] rfl).comm_eq.1
    have h3 := (hIoB [k8] rfl).comm_eq.1
    have h4 := (hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).comm_eq.1
    dsimp only [applyBioIoOps, List.foldl] at h1 h2 h3 h4
    rw [h1, show shF.fifos = shE.fifos from rfl, h2, h3, h4]
    exact hFifo
  obtain ⟨hw11, hv11⟩ : ∃ h : 11 < (bioImageTextWords w6_p1).length,
      (bioImageTextWords w6_p1)[11] = 0x844a0d85#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨hw12, hv12⟩ : ∃ h : 12 < (bioImageTextWords w6_p1).length,
      (bioImageTextWords w6_p1)[12] = 0x00f47513#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dPop, hPopDec, hPopWf, hPopOp, hPopSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 3 shG (cG.pc &&& ~~~1#32))
        (bioFetchWord32 3 shG (cG.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .s0 .x0 (fifoReg 2) ∧ d.size = 2 := by
    rw [hcGpc, show (0x002e#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 11 + 2) by decide,
      bioFetchHalf_of_imemLoaded_2 hImG.1 hw11 (by decide),
      bioFetchWord32_of_imemLoaded_2 hImG.1 hw12 (by decide), hv11, hv12]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoPop := coreIoExec_cmv_fifoPop_1bio (cid := 3) (c := cG) (sh := shG) (fid := 2) (rd := .s0)
    k15 hrelG.notTrapped hrelG.noPending hPopDec hPopWf hPopOp (by decide) (by decide) hFG
  dsimp only at hIoPop
  let cH : BioCoreState :=
    { cG with pc := ((cG.pc &&& ~~~1#32) + BitVec.ofNat 32 dPop.size) &&& ~~~1#32,
              regs := cG.regs.set .s0 cmd }
  let shH : BioSharedState := { shG with fifos := shG.fifos.set 2 (shG.fifos.get 2).pop.2 }
  have hcHpc : cH.pc = 0x0030#32 := by simp [cH, hcGpc, hPopSz]
  -- Steps 16-18: 0x0030..0x003c `andi a0, s0, 15; srli a1, s0, 4; sw a1, 4(sp)`
  have hcodeH := bioCodeMatchesImage_of_coreIoExec_imemEq hrelG.codeEq hIoPop rfl
  have hTxtSz4 : (bioImageTextBytes w6_p1).size ≤ (0x0bd4#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    decide
  obtain ⟨hrelH, hlocH⟩ := mkRelWords (cid := 3) (c := cH) (sh := shH) (addr := 0x0bd4#32) (n := 1)
    hrelG.notTrapped hrelG.noPending (by rw [hcHpc]; decide) hcodeH (by decide) (by decide) hTxtSz4
  rw [hcHpc, show Int64.ofBitVec ((0x0030#32 : BitVec 32).zeroExtend 64) = 0x30 by decide] at hrelH
  let old4 := bioReadWord32 3 shH 0x0bd4#32
  have hRbw4 : readBioWords 3 shH 0x0bd4#32 1 = [old4] := rfl
  rw [hRbw4] at hrelH hlocH
  have hSpG : cG.regs.get .sp = 0x0bd0#32 := by
    rw [← hrelG.regsEq .sp (by decide), hregG,
      show (cF.toScratchRegFile.set .x27 mldsaQInv32).get .sp =
        cF.toScratchRegFile.get .sp from rfl,
      cF.toScratchRegFile_get_lt16 (by decide), show cF.regs = cE.regs from rfl,
      ← hrelE.regsEq .sp (by decide), hregE,
      show (cD.toScratchRegFile.set .a4 4#32).get .sp = cD.toScratchRegFile.get .sp from rfl,
      cD.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a4) (r₂ := .sp) cC.regs (by decide) _,
      show cC.regs = cB.regs from rfl, ← hrelB.regsEq .sp (by decide), hregB,
      show (cA.toScratchRegFile.set .a4 4#32).get .sp = cA.toScratchRegFile.get .sp from rfl,
      cA.toScratchRegFile_get_lt16 (by decide), ← hrelA.regsEq .sp (by decide), hPostA.1]
    rfl
  have hX26G : cG.gpioMask = mldsaQ32 := by
    rw [← hrelG.x26Eq, hregG,
      show (cF.toScratchRegFile.set .x27 mldsaQInv32).get .x26 =
        cF.toScratchRegFile.get .x26 from rfl,
      cF.toScratchRegFile_get_x26, show cF.gpioMask = cE.gpioMask from rfl, ← hrelE.x26Eq, hregE,
      show (cD.toScratchRegFile.set .a4 4#32).get .x26 = cD.toScratchRegFile.get .x26 from rfl,
      cD.toScratchRegFile_get_x26, show cD.gpioMask = cB.gpioMask from rfl, ← hrelB.x26Eq, hregB,
      show (cA.toScratchRegFile.set .a4 4#32).get .x26 = cA.toScratchRegFile.get .x26 from rfl,
      cA.toScratchRegFile_get_x26, ← hrelA.x26Eq, hPostA.1]
    rfl
  have hX27G : cG.eventMask = mldsaQInv32 := by rw [← hrelG.x27Eq, hregG]; rfl
  have hs0H : cH.toScratchRegFile.get .s0 = cmd := by
    rw [cH.toScratchRegFile_get_lt16 (by decide)]
    exact BioRegs.get_set_same (r := .s0) cG.regs (by decide) (by decide) _
  have hspH : cH.toScratchRegFile.get .sp = 0x0bd0#32 := by
    rw [cH.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .s0) (r₂ := .sp) cG.regs (by decide) _, hSpG]
  obtain ⟨cI, shI, ksI, hIoI, hrelI, hpcI, hPostI, _, hoffI⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms =>
        ms.data.regs =
          (cH.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32) ∧
        (ms.data.dmem =⋆ Eq ((words32ToBytes [arg.zeroExtend 32]).At 0x0bd4#32) ⋆
          Std.ExtHashMap.emp))
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelH hlocH (w6P1_dec_ev cH.toScratchRegFile old4 op arg hs0H hspH)
  have hcIpc : cI.pc = 0x003c#32 := pc_of_rel_eq hrelI hpcI
  have hSlotI : (shI.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 :=
    imem_readWord_of_rel_oneWord (widx := 0x2f5) (by decide) hrelI hPostI.2
  have hImI : BioFullImemLoaded w6_p1 (shI.imems.get 3) :=
    fullImemLoaded_preserved_above (wLo := 0x2f5) hImG hoffI
      (by have h1 := bioImageTextWords_length_le w6_p1
          have h2 : regionsHwCount w6_p1.textRegions ≤ 1156 := by decide
          omega)
      (by decide +kernel) (by simp)
  -- Step 19: 0x003c `beq a0, x0, 176` (not taken)
  have ha0I : cI.regs.get .a0 = op.zeroExtend 32 := by
    rw [← hrelI.regsEq .a0 (by decide), hPostI.1]; rfl
  have ha0Ine : cI.regs.get .a0 ≠ 0#32 := by
    rw [ha0I]
    intro heq
    have htn := congrArg BitVec.toNat heq
    have hlt : op.toNat < 16 := op.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at htn
    omega
  obtain ⟨hw15, hv15⟩ : ∃ h : 15 < (bioImageTextWords w6_p1).length,
      (bioImageTextWords w6_p1)[15] = 0x0a050863#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dBeq, hBeqDec, hBeqWf, hBeqOp, hBeqSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 3 shI (cI.pc &&& ~~~1#32))
        (bioFetchWord32 3 shI (cI.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .BEQ .a0 .x0 (.int64 176) ∧ d.size = 4 := by
    rw [hcIpc, show (0x003c#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 15) by decide,
      bioFetchHalf_of_imemLoaded_0 hImI.1 hw15 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImI.1 hw15 (by decide), hv15]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoBeq := coreIoExec_beq_x0_not_taken (cid := 3) (c := cI) (sh := shI) k19
    hrelI.notTrapped hrelI.noPending hBeqDec hBeqWf hBeqOp (by decide) ha0Ine
  dsimp only at hIoBeq
  let cJ : BioCoreState :=
    { cI with pc := ((cI.pc &&& ~~~1#32) + BitVec.ofNat 32 dBeq.size) &&& ~~~1#32 }
  have hcJpc : cJ.pc = 0x0040#32 := by simp [cJ, hcIpc, hBeqSz]
  -- Steps 20-36: 0x0040..0x0062 dispatch cascade -> `c.j 0x0090` (17 steps)
  have hrelJ := mkRelEmpty (c := cJ) (sh := shI) hrelI.notTrapped hrelI.noPending
    (by rw [hcJpc]; decide) hrelI.codeEq
  rw [hcJpc, show Int64.ofBitVec ((0x0040#32 : BitVec 32).zeroExtend 64) = 0x40 by decide] at hrelJ
  have ha0J : cJ.toScratchRegFile.get .a0 = op.zeroExtend 32 := by
    rw [cJ.toScratchRegFile_get_lt16 (by decide)]; exact ha0I
  obtain ⟨cK, shK, ksK, hIoK, hrelK, hpcK, hPostK, _, hoffK⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs.get .sp = cJ.toScratchRegFile.get .sp ∧
        ms.data.regs.get .x26 = cJ.toScratchRegFile.get .x26 ∧
        ms.data.regs.get .x27 = cJ.toScratchRegFile.get .x27)
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelJ (fun _ ha => by simp at ha) (w6P1_disp_ev cJ.toScratchRegFile op hOp ha0J)
  have hcKpc : cK.pc = 0x0090#32 := pc_of_rel_eq hrelK hpcK
  have hImK : BioFullImemLoaded w6_p1 (shK.imems.get 3) :=
    ⟨fun i hi => (hoffK.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImI.1 i hi),
     fun i hi => (hoffK.2.1 (BitVec.ofNat 10 (w6_p1.rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hImI.2 i hi)⟩
  have hSlotK : (shK.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 :=
    (hoffK.2.1 (BitVec.ofNat 10 0x2f5) fun _ _ h => by simp at h).trans hSlotI
  -- Step 37: 0x0090 `.word 0` halt trap
  obtain ⟨hw36, hv36⟩ : ∃ h : 36 < (bioImageTextWords w6_p1).length,
      (bioImageTextWords w6_p1)[36] = 0#32 := bioImageTextWord_of_getElem? (by decide +kernel)
  have hHaltDec : bioDecode (bioFetchHalf 3 shK (cK.pc &&& ~~~1#32))
      (bioFetchWord32 3 shK (cK.pc &&& ~~~1#32)) = none := by
    rw [hcKpc, show (0x0090#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 36) by decide,
      bioFetchHalf_of_imemLoaded_0 hImK.1 hw36 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImK.1 hw36 (by decide), hv36]
    decide
  have hIoHalt := coreIoExec_halt_trap (cid := 3) (c := cK) (sh := shK) k37
    hrelK.notTrapped hrelK.noPending hHaltDec
  have hIoAll := (((((((((((((hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).trans
    (hIoB [k8] rfl)).trans hIoEvM).trans hIoEvW).trans (hIoE [k11] rfl)).trans hIoEvC).trans
    (hIoG [k13, k14] rfl)).trans hIoPop).trans (hIoI [k16, k17, k18] rfl)).trans hIoBeq).trans
    (hIoK [k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35,
      k36] rfl)).trans hIoHalt))
  have hPcs :
      fetchPcsOfLeak [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
        .fetch 0x000c#32 4, .fetch 0x0010#32 4, .fetch 0x0014#32 4, .fetch 0x0018#32 2,
        .store 0x0bdc#32 .W32, .fetch 0x001a#32 2, .store 0x0be0#32 .W32] ++
      fetchPcsOfLeak [.fetch 0x001c#32 4] ++ [cB.pc] ++ [cC.pc] ++
      fetchPcsOfLeak [.fetch 0x0024#32 2] ++ [cE.pc] ++
      fetchPcsOfLeak [.fetch 0x0028#32 4, .fetch 0x002c#32 2] ++ [cG.pc] ++
      fetchPcsOfLeak [.fetch 0x0030#32 4, .fetch 0x0034#32 4, .fetch 0x0038#32 4,
        .store 0x0bd4#32 .W32] ++ [cI.pc] ++
      fetchPcsOfLeak [.fetch 0x0040#32 2, .fetch 0x0042#32 2, .branch false,
        .fetch 0x0044#32 2, .fetch 0x0046#32 2, .branch false,
        .fetch 0x0048#32 2, .fetch 0x004a#32 2, .branch false,
        .fetch 0x004c#32 2, .fetch 0x004e#32 2, .branch false,
        .fetch 0x0050#32 2, .fetch 0x0052#32 2, .branch false,
        .fetch 0x0054#32 2, .fetch 0x0056#32 2, .branch false,
        .fetch 0x0058#32 2, .fetch 0x005a#32 2, .branch false,
        .fetch 0x005c#32 2, .fetch 0x005e#32 2, .branch false,
        .fetch 0x0060#32 2, .jump] ++ [cK.pc] = w6P1BootHaltPcs := by
    simp [fetchPcsOfLeak, w6P1BootHaltPcs, hcBpc, hcCpc, hcEpc, hcGpc, hcIpc, hcKpc]
  have hOps : (((((((((([] ++ []) ++ []) ++ [BioIoOp.evWait cC.eventMask shB.aggregatedEvents]) ++
      []) ++ [BioIoOp.evClr ((cE.regs.get .a4).extractLsb' 0 24)]) ++ []) ++
      [BioIoOp.fifoPop 2 cmd]) ++ []) ++ []) ++ []) ++ [.halt] =
      [BioIoOp.evWait 4#32 sh₀.aggregatedEvents, .evClr 4#24, .fifoPop 2 cmd, .halt] := by
    simp only [cC, ha4B, hAggB, ha4E]
    rfl
  rw [hPcs, hOps] at hIoAll
  have hSpK : cK.regs.get .sp = 0x0bd0#32 := by
    rw [← hrelK.regsEq .sp (by decide), hPostK.1, cJ.toScratchRegFile_get_lt16 (by decide),
      show cJ.regs = cI.regs from rfl, ← hrelI.regsEq .sp (by decide), hPostI.1]
    exact hspH
  have hX26K : cK.gpioMask = mldsaQ32 := by
    rw [← hrelK.x26Eq, hPostK.2.1, cJ.toScratchRegFile_get_x26,
      show cJ.gpioMask = cI.gpioMask from rfl, ← hrelI.x26Eq, hPostI.1,
      show ((cH.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32)).get .x26 =
        cH.toScratchRegFile.get .x26 from rfl, cH.toScratchRegFile_get_x26,
      show cH.gpioMask = cG.gpioMask from rfl, hX26G]
  have hX27K : cK.eventMask = mldsaQInv32 := by
    rw [← hrelK.x27Eq, hPostK.2.2, cJ.toScratchRegFile_get_x27,
      show cJ.eventMask = cI.eventMask from rfl, ← hrelI.x27Eq, hPostI.1,
      show ((cH.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32)).get .x27 =
        cH.toScratchRegFile.get .x27 from rfl, cH.toScratchRegFile_get_x27,
      show cH.eventMask = cG.eventMask from rfl, hX27G]
  have hFifoFinal : (shK.fifos.get 2).entries = rest := by
    have hKI := (hIoK [k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34,
      k35, k36] rfl).comm_eq.1
    have hIH := (hIoI [k16, k17, k18] rfl).comm_eq.1
    dsimp only [applyBioIoOps, List.foldl] at hKI hIH
    rw [hKI, hIH]
    simp only [shH, Vec4.get_set_same]
    cases hf : shG.fifos.get 2 with
    | mk es lr =>
      rw [hf] at hFG
      dsimp only at hFG
      subst hFG
      rfl
  have hEvFinal : shK.eventBits = sh₀.eventBits &&& ~~~4#24 := by
    have hKI := (hIoK [k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34,
      k35, k36] rfl).comm_eq.2.1
    have hIH := (hIoI [k16, k17, k18] rfl).comm_eq.2.1
    have hGF := (hIoG [k13, k14] rfl).comm_eq.2.1
    have hEB := (hIoE [k11] rfl).comm_eq.2.1
    have hBA := (hIoB [k8] rfl).comm_eq.2.1
    have hA0 := (hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).comm_eq.2.1
    dsimp only [applyBioIoOps, List.foldl] at hKI hIH hGF hEB hBA hA0
    rw [hKI, hIH, show shH.eventBits = shG.eventBits from rfl, hGF,
      show shF.eventBits = shE.eventBits &&& ~~~((cE.regs.get .a4).extractLsb' 0 24) from rfl,
      ha4E, hEB, hBA, hA0]
    rfl
  have hFeFinal : shK.fifoEvents = sh₀.fifoEvents := by
    have hKI := (hIoK [k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34,
      k35, k36] rfl).comm_eq.2.2.1
    have hIH := (hIoI [k16, k17, k18] rfl).comm_eq.2.2.1
    have hGF := (hIoG [k13, k14] rfl).comm_eq.2.2.1
    have hEB := (hIoE [k11] rfl).comm_eq.2.2.1
    have hBA := (hIoB [k8] rfl).comm_eq.2.2.1
    have hA0 := (hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).comm_eq.2.2.1
    dsimp only [applyBioIoOps, List.foldl] at hKI hIH hGF hEB hBA hA0
    rw [hKI, hIH, show shH.fifoEvents = shG.fifoEvents from rfl, hGF,
      show shF.fifoEvents = shE.fifoEvents from rfl, hEB, hBA, hA0]
  exact ⟨{ cK with trapped := true }, shK, hIoAll, rfl, hcKpc, hSpK, hX26K, hX27K, hSlotK,
    hFifoFinal, hEvFinal, hFeFinal, hImK⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
