/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.BioOnlyPolyBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA BIO-Only Mode B Poly Engine P0 (`w6_p0`, Core 2) `CoreIoExec` Lift
(`BioCrypto.Pqc.MlDsa1Bio.BioOnlyPolyP0Lift`)

Machine-code verification of `w6_p0` (Core 2, FIFO `x18`, sets `ev2`, awaits `ev28` FIFO2-empty)
for ANY halt command `encodeBioOnlyPolyCmd (.halt op arg)` (`9 ≤ op.toNat`):
1. Shared `w6PolyStartSubr` (`0x0000..0x001c`, 8 steps, identical on `w6_p0` and `w6_p1`),
   shared `step_caddi_a0_m1_cbeqz_nt` dispatch-cascade stepper, and `words32ToBytes_two_sep`.
2. **`w6_p0_boot_phase1_coreIoExec` (17 steps):** `_start → pop(x18) → echo push(x18) →
   evSet(ev2) → jal wait_f2_empty_restore → setEvMask(0x10000000)` — pauses cleanly at `0x00aa`
   awaiting `w6_p1` to drain FIFO2!
3. **`w6_p0_resume_halt_coreIoExec` (29 steps):** `evWait(0x10000000) → restore x27 → c.jr ra →
   decode → sw arg, 4(sp) → clkRead → sw clk, 8(sp) → 9-way dispatch cascade → .Lcmd_halt`
   at `0x00c4`, preserving `BioFullImemLoaded w6_p0`!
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

/-! ## 1. `w6_p0` Sub-Images & Exact PC Traces -/

def w6P0Li4Subr : ByteArray := ByteArray.mk #[0x11, 0x47]
def w6P0JalWaitSubr : ByteArray := ByteArray.mk #[0x9d, 0x28]
def w6P0Wait1Subr : ByteArray :=
  ByteArray.mk #[0x13, 0x00, 0x00, 0x00, 0x13, 0x00, 0x00, 0x00, 0x37, 0x07, 0x00, 0x10]
def w6P0Wait2Subr : ByteArray :=
  ByteArray.mk #[0xb7, 0x2d, 0x80, 0x03, 0x85, 0x0d, 0x82, 0x80]
def w6P0Dec1Subr : ByteArray :=
  ByteArray.mk #[0x13, 0x75, 0xf4, 0x00, 0x93, 0x55, 0x44, 0x00, 0x23, 0x22, 0xb1, 0x00]
def w6P0SwClkSubr : ByteArray := ByteArray.mk #[0x32, 0xc4]
def w6P0Disp1Subr : ByteArray :=
  ByteArray.mk #[0x7d, 0x15, 0x1d, 0xc1, 0x7d, 0x15, 0x15, 0xc1, 0x7d, 0x15, 0x0d, 0xc1,
                 0x7d, 0x15, 0x05, 0xc1, 0x7d, 0x15, 0x19, 0xcd, 0x7d, 0x15, 0x49, 0xc5,
                 0x13, 0x05, 0xf5, 0xff]
def w6P0Disp2Subr : ByteArray := ByteArray.mk #[0x7d, 0x15, 0x2d, 0xc5, 0x95, 0xa0]

/-- Exact 17-step PC trace for `w6_p0` Phase 1 (boot → echo cmd → `evSet ev2` → wait_f2 setup). -/
def w6P0Phase1Pcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0014#32, 0x0018#32, 0x001a#32,
    0x001c#32, 0x0020#32, 0x0022#32, 0x0024#32, 0x0026#32,
    0x009c#32, 0x00a0#32, 0x00a4#32, 0x00a8#32 ]

/-- Exact 29-step PC trace for `w6_p0` Phase 2 (`evWait ev28` → restore `x27` → decode →
`clkRead` → 9-way halt dispatch → trap at `0x00c4`). -/
def w6P0Phase2Pcs : List (BitVec 32) :=
  [ 0x00aa#32, 0x00ac#32, 0x00b0#32, 0x00b2#32,
    0x0028#32, 0x002c#32, 0x0030#32, 0x0034#32, 0x0036#32, 0x0038#32,
    0x003c#32, 0x003e#32, 0x0040#32, 0x0042#32, 0x0044#32, 0x0046#32,
    0x0048#32, 0x004a#32, 0x004c#32, 0x004e#32, 0x0050#32, 0x0052#32, 0x0054#32,
    0x0058#32, 0x005c#32, 0x005e#32, 0x0060#32, 0x00c4#32 ]

private theorem w6P0_wait1_ev (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Wait1Subr 0x009c#32)
      (fun st => st.ms.pc = 0x00a8 ∧ st.ms.data.regs = rf.set .a4 0x10000000#32 ∧
        st.leak = [] ++ [.fetch 0x009c#32 4, .fetch 0x00a0#32 4, .fetch 0x00a4#32 4])
      ⟨⟨⟨rf, ∅, {}⟩, 0x009c⟩, []⟩ := by
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  kstep_bct ⟨.ADDI .x0 .x0 (.int64 0)⟩
  change Eventually _ _ (⟨⟨_, 0x00a0⟩, [.fetch 0x009c#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x0 .x0 (.int64 0)⟩
  change Eventually _ _ (⟨⟨_, 0x00a4⟩, [.fetch 0x009c#32 4,
  .fetch 0x00a0#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.LUI .a4 (.int64 65536)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 65536) <<< 12) =
    0x10000000#32 by decide]
  exact .done _ ⟨by dsimp only; decide, rfl, rfl⟩

private theorem w6P0_wait2_ev (rf : RegFile 32) (hra : rf.get .ra = 0x0028#32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Wait2Subr 0x00ac#32)
      (fun st => st.ms.pc = 0x0028 ∧ st.ms.data.regs = rf.set .x27 mldsaQInv32 ∧
        st.leak = [] ++ [.fetch 0x00ac#32 4, .fetch 0x00b0#32 2, .fetch 0x00b2#32 2,
          .jalr 0x0028#32])
      ⟨⟨⟨rf, ∅, {}⟩, 0x00ac⟩, []⟩ := by
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  dsimp only [RegFile.get] at hra
  subst hra
  kstep_bct ⟨.LUI .x27 (.int64 14338)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 14338) <<< 12) =
    0x03802000#32 by decide]
  change Eventually _ _ (⟨⟨_, 0x00b0⟩, [.fetch 0x00ac#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x27 .x27 (.int64 1)⟩
  rw [show (0x03802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = mldsaQInv32 by
    decide]
  change Eventually _ _ (⟨⟨_, 0x00b2⟩,
    [.fetch 0x00ac#32 4, .fetch 0x00b0#32 2]⟩ : MachineStateCT 32)
  kstep_bct ⟨.JALR .x0 .ra (.int64 0)⟩
  split
  · exact .done _ ⟨by dsimp only; decide, rfl, by
      rw [show (0x0028#32 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = 0x0028#32 by
        decide]
      rfl⟩
  · rename_i hne
    exact absurd (by decide) hne

private theorem w6P0_dec1_ev (rf : RegFile 32) (oldW : BitVec 32) (op : BitVec 4) (arg : BitVec 28)
    (hs0 : rf.get .s0 = encodeBioOnlyPolyCmd (.halt op arg)) (hsp : rf.get .sp = 0x0bd0#32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Dec1Subr 0x0028#32)
      (fun st => st.ms.pc = 0x0034 ∧
        (st.ms.data.regs = (rf.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32) ∧
         (st.ms.data.dmem =⋆ Eq ((words32ToBytes [arg.zeroExtend 32]).At 0x0bd4#32) ⋆
           Std.ExtHashMap.emp)) ∧
        st.leak = [] ++ [.fetch 0x0028#32 4, .fetch 0x002c#32 4, .fetch 0x0030#32 4,
          .store 0x0bd4#32 .W32])
      ⟨⟨⟨rf, (words32ToBytes [oldW]).At 0x0bd4#32, {}⟩, 0x0028⟩, []⟩ := by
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
  change Eventually _ _ (⟨⟨_, 0x002c⟩, [.fetch 0x0028#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.SRLI .a1 .s0 4⟩
  rw [show (encodeBioOnlyPolyCmd (.halt op arg)).ushiftRight (4 % 32) = arg.zeroExtend 32 by
    simpa [BitVec.ushiftRight_eq'] using hHi]
  change Eventually _ _ (⟨⟨_, 0x0030⟩, [.fetch 0x0028#32 4,
  .fetch 0x002c#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.SW .a1 ⟨.sp, .int64 4⟩⟩
  change (MachineData.store _ 0x0bd4#32 (mw := .W32) _ _).All _
  refine store_all_u32_sep_cont (old := UInt32.ofBitVec oldW) hmem0 (by decide) fun dm1 hdm1 => ?_
  kstep_bct_norm
  rw [show UInt32.ofBitVec ((arg.zeroExtend 32).setWidth 32) =
      UInt32.ofBitVec (arg.zeroExtend 32) by simp [BitVec.setWidth_eq],
    ← words32ToBytes_singleton_at] at hdm1
  exact .done _ ⟨by dsimp only; decide, ⟨rfl, hdm1⟩, rfl⟩

private theorem w6P0_disp1_ev (rf : RegFile 32) (op : BitVec 4) (hOp : 9 ≤ op.toNat)
    (ha0 : rf.get .a0 = op.zeroExtend 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Disp1Subr 0x003c#32)
      (fun st => st.ms.pc = 0x0058 ∧
        st.ms.data.regs = rf.set .a0 (op.zeroExtend 32 - 7#32) ∧
        st.leak = [] ++ [.fetch 0x003c#32 2, .fetch 0x003e#32 2, .branch false,
          .fetch 0x0040#32 2, .fetch 0x0042#32 2, .branch false,
          .fetch 0x0044#32 2, .fetch 0x0046#32 2, .branch false,
          .fetch 0x0048#32 2, .fetch 0x004a#32 2, .branch false,
          .fetch 0x004c#32 2, .fetch 0x004e#32 2, .branch false,
          .fetch 0x0050#32 2, .fetch 0x0052#32 2, .branch false,
          .fetch 0x0054#32 4])
      ⟨⟨⟨rf, ∅, {}⟩, 0x003c⟩, []⟩ := by
  have hm1 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by decide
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
  change Eventually _ _ (⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x003c#32 : BitVec 32).zeroExtend 64)⟩,
    []⟩ : MachineStateCT 32)
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x003e#32) (pc2 := 0x0040#32) (disp := 38)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [ha0', hStepAdd 0]; exact hSubNe 1 (by decide) (by decide)) ?_
  rw [ha0', hStepAdd 0]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x0042#32) (pc2 := 0x0044#32) (disp := 36)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 1]; exact hSubNe 2 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 1, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x0046#32) (pc2 := 0x0048#32) (disp := 34)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 2]; exact hSubNe 3 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 2, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x004a#32) (pc2 := 0x004c#32) (disp := 32)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 3]; exact hSubNe 4 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 3, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x004e#32) (pc2 := 0x0050#32) (disp := 30)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 4]; exact hSubNe 5 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 4, hSetSet]
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x0052#32) (pc2 := 0x0054#32) (disp := 138)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hGetSet, hStepAdd 5]; exact hSubNe 6 (by decide) (by decide)) ?_
  rw [hGetSet, hStepAdd 5, hSetSet]
  rw [show Int64.ofBitVec ((0x0054#32 : BitVec 32).zeroExtend 64) = 0x0054 by decide]
  refine byteStepCT_fetch_step (sz := 4) (ins := ⟨.ADDI .a0 .a0 (.int64 (-1))⟩) (by decide) ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
    ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc,
    Config.bits, Xlen.bits, Kraken.Effects.All]
  rw [hGetSet, hm1, hStepAdd 6, hSetSet]
  exact .done _ ⟨by dsimp only; decide, rfl, by
    dsimp only
    rw [show BitVec.setWidth 32 (Int64.toBitVec 84) = 0x0054#32 by decide]
    simp⟩

private theorem w6P0_disp2_ev (rf : RegFile 32) (op : BitVec 4) (hOp : 9 ≤ op.toNat)
    (ha0 : rf.get .a0 = op.zeroExtend 32 - 7#32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Disp2Subr 0x005c#32)
      (fun st => st.ms.pc = 0x00c4 ∧
        (st.ms.data.regs.get .sp = rf.get .sp ∧
         st.ms.data.regs.get .x26 = rf.get .x26 ∧ st.ms.data.regs.get .x27 = rf.get .x27) ∧
        st.leak = [] ++ [.fetch 0x005c#32 2, .fetch 0x005e#32 2, .branch false,
          .fetch 0x0060#32 2, .jump])
      ⟨⟨⟨rf, ∅, {}⟩, 0x005c⟩, []⟩ := by
  have h8ne : (op.zeroExtend 32 - 7#32) + 0xffffffff#32 ≠ 0#32 := by
    intro heq
    have h8 : (op.zeroExtend 32 - 7#32) + 0xffffffff#32 = op.zeroExtend 32 - 8#32 := by wnf_omega
    rw [h8] at heq
    have htn := congrArg BitVec.toNat heq
    have hlt : op.toNat < 16 := op.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat] at htn
    omega
  change Eventually _ _ (⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x005c#32 : BitVec 32).zeroExtend 64)⟩,
    []⟩ : MachineStateCT 32)
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x005e#32) (pc2 := 0x0060#32) (disp := 106)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [show rf.X10 = op.zeroExtend 32 - 7#32 from ha0]; exact h8ne) ?_
  rw [show Int64.ofBitVec ((0x0060#32 : BitVec 32).zeroExtend 64) = 0x0060 by decide]
  refine byteStepCT_fetch_step (sz := 2) (ins := ⟨.JAL .x0 (.int64 100)⟩) (by decide) ?_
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
    rfl
  · rename_i hne
    exact absurd (by decide) hne

/-! ## 3. `w6_p0` Phase 1 & Phase 2 `CoreIoExec 2` Theorems -/

/-- **`w6_p0` (Core 2) Phase 1 (`CoreIoExec 2`, 17 steps):**
From `CoreResetReady`, initializes `sp = 0x0bd0`, `x26 = mldsaQ32`, `x27 = mldsaQInv32`, zeroes
`[0x0bdc]` and `[0x0be0]`, pops `cmd` from FIFO2 (`x18`), echoes `cmd` back onto FIFO2 (`x18`),
raises software event `ev2` (`4#24`) to wake `w6_p1`, jumps to `wait_f2_empty_restore`, and arms
`eventMask := 0x10000000` (`ev28` FIFO2-empty) paused at `pc = 0x00aa`. -/
theorem w6_p0_boot_phase1_coreIoExec (op : BitVec 4) (arg : BitVec 28)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (clks : List (BitVec 30)) (hclks : clks.length = 17)
    (hReady : CoreResetReady c₀)
    (hIm : BioFullImemLoaded w6_p0 (sh₀.imems.get 2))
    (hFifo : (sh₀.fifos.get 2).entries = encodeBioOnlyPolyCmd (.halt op arg) :: rest)
    (hLen : rest.length < 8) :
    let cmd := encodeBioOnlyPolyCmd (.halt op arg)
    ∃ c₁ sh₁,
      CoreIoExec 2 c₀ sh₀ clks c₁ sh₁
        [.fifoPop 2 cmd, .fifoPush 2 cmd, .evSet 4#24] w6P0Phase1Pcs ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x00aa#32 ∧
      c₁.regs.get .sp = 0x0bd0#32 ∧ c₁.regs.get .ra = 0x0028#32 ∧
      c₁.regs.get .s0 = cmd ∧ c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = 0x10000000#32 ∧
      (sh₁.fifos.get 2).entries = rest ++ [cmd] ∧
      sh₁.eventBits = sh₀.eventBits ||| 4#24 ∧
      sh₁.fifoEvents = sh₀.fifoEvents ∧
      BioFullImemLoaded w6_p0 (sh₁.imems.get 2) := by
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | ⟨k8, _ | ⟨k9, _ | ⟨k10, _ | ⟨k11, _ | ⟨k12, _ | ⟨k13, _ | ⟨k14, _ | ⟨k15,
    _ | ⟨k16, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hclks
  let cmd := encodeBioOnlyPolyCmd (.halt op arg)
  have hcode0 := mldsa1Bio_codeMatches_of_imemLoaded 2 sh₀ (.bioOnly .p0) hIm.1
  have hTxtSz : (bioImageTextBytes w6_p0).size ≤ (0x0bdc#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    decide
  obtain ⟨hrel0, hloc0⟩ := mkRelWords (cid := 2) (c := c₀) (sh := sh₀) (addr := 0x0bdc#32) (n := 2)
    hReady.2.1 hReady.2.2.1 (by rw [hReady.1]; decide) hcode0 (by decide) (by decide) hTxtSz
  rw [hReady.1, show Int64.ofBitVec ((0#32 : BitVec 32).zeroExtend 64) = 0 by decide] at hrel0
  let w12 := bioReadWord32 2 sh₀ 0x0bdc#32
  let w16 := bioReadWord32 2 sh₀ (0x0bdc#32 + 4#32)
  have hRbw : readBioWords 2 sh₀ 0x0bdc#32 2 = [w12, w16] := rfl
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
  have hImA : BioFullImemLoaded w6_p0 (shA.imems.get 2) :=
    fullImemLoaded_preserved_above (wLo := 0x2f7) hIm hoffA
      (by have h1 := bioImageTextWords_length_le w6_p0
          have h2 : regionsHwCount w6_p0.textRegions ≤ 1220 := by decide
          omega)
      (by decide +kernel) (by simp)
  -- Step 8: 0x001c `addi x8, x18, 0` (fifoPop 2 cmd)
  have hFA : (shA.fifos.get 2).entries = cmd :: rest := by
    simpa [applyBioIoOps] using
      ((congrArg (fun f : Vec4 BioFifo => (f.get 2).entries)
        (hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).comm_eq.1).trans hFifo)
  obtain ⟨hw7, hv7⟩ : ∃ h : 7 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[7] = 0x00090413#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dPop, hPopDec, hPopWf, hPopOp, hPopSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 2 shA (cA.pc &&& ~~~1#32))
        (bioFetchWord32 2 shA (cA.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADDI .s0 (fifoReg 2) (.int64 0) ∧
        d.size = 4 := by
    rw [hcApc, show (0x001c#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 7) by decide,
      bioFetchHalf_of_imemLoaded_0 hImA.1 hw7 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImA.1 hw7 (by decide), hv7]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoPop := coreIoExec_fifoPop (cid := 2) (c := cA) (sh := shA) (fid := 2) (rd := .s0) k8
    hrelA.notTrapped hrelA.noPending hPopDec hPopWf hPopOp (by decide) (by decide) hFA
  dsimp only at hIoPop
  let cB : BioCoreState :=
    { cA with pc := ((cA.pc &&& ~~~1#32) + BitVec.ofNat 32 dPop.size) &&& ~~~1#32,
              regs := cA.regs.set .s0 cmd }
  let shB : BioSharedState := { shA with fifos := shA.fifos.set 2 (shA.fifos.get 2).pop.2 }
  have hcBpc : cB.pc = 0x0020#32 := by simp [cB, hcApc, hPopSz]
  -- Step 9: 0x0020 `c.mv x18, x8` (fifoPush 2 cmd)
  have hFifoB : (shB.fifos.get 2).entries = rest := by
    simp only [shB, Vec4.get_set_same]
    cases hf : shA.fifos.get 2 with
    | mk es lr =>
      rw [hf] at hFA
      dsimp only at hFA
      subst hFA
      rfl
  have hWrB : (shB.fifos.get 2).writable = true := by
    simp only [BioFifo.writable, bioFifoDepth, hFifoB, decide_eq_true_eq]
    omega
  have hImB : BioFullImemLoaded w6_p0 (shB.imems.get 2) := hImA
  obtain ⟨hw8, hv8⟩ : ∃ h : 8 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[8] = 0x47118922#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dPush, hPushDec, hPushWf, hPushOp, hPushSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 2 shB (cB.pc &&& ~~~1#32))
        (bioFetchWord32 2 shB (cB.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD (fifoReg 2) .x0 .s0 ∧ d.size = 2 := by
    rw [hcBpc, show (0x0020#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 8) by decide,
      bioFetchHalf_of_imemLoaded_0 hImB.1 hw8 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImB.1 hw8 (by decide), hv8]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoPush := coreIoExec_cmv_fifoPush_1bio (cid := 2) (c := cB) (sh := shB) (fid := 2)
    (rs := .s0) k9 hrelA.notTrapped hrelA.noPending hPushDec hPushWf hPushOp (by decide) hWrB
  dsimp only at hIoPush
  have hs0B : cB.regs.get .s0 = cmd :=
    BioRegs.get_set_same (r := .s0) cA.regs (by decide) (by decide) _
  let cC : BioCoreState :=
    { cB with pc := ((cB.pc &&& ~~~1#32) + BitVec.ofNat 32 dPush.size) &&& ~~~1#32 }
  let shC : BioSharedState :=
    { shB with fifos := shB.fifos.set 2 ((shB.fifos.get 2).push (cB.regs.get .s0)) }
  have hcCpc : cC.pc = 0x0022#32 := by simp [cC, hcBpc, hPushSz]
  -- Step 10: 0x0022 `c.li x14, 4`
  have hcodeC := bioCodeMatchesImage_of_coreIoExec_imemEq hrelA.codeEq (hIoPop.trans hIoPush) rfl
  have hrelC := mkRelEmpty (c := cC) (sh := shC) hrelA.notTrapped hrelA.noPending
    (by rw [hcCpc]; decide) hcodeC
  rw [hcCpc, show Int64.ofBitVec ((0x0022#32 : BitVec 32).zeroExtend 64) = 0x22 by decide] at hrelC
  have hEvLi4 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Li4Subr 0x0022#32)
      (fun st => st.ms.pc = 0x24 ∧ st.ms.data.regs = cC.toScratchRegFile.set .a4 4#32 ∧
        st.leak = [] ++ [.fetch 0x0022#32 2])
      ⟨⟨⟨cC.toScratchRegFile, ∅, {}⟩, 0x22⟩, []⟩ := by
    refine byteStepCT_fetch_step (sz := 2) (ins := ⟨.ADDI .a4 .x0 (.int64 4)⟩) (by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc, Config.bits,
      Xlen.bits, Kraken.Effects.All]
    exact .done _ ⟨by dsimp only; decide,
      by dsimp only; rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 4) = 4#32 by
        decide],
      by dsimp only; rw [show BitVec.setWidth 32 (Int64.toBitVec 34) = 0x0022#32 by decide]⟩
  obtain ⟨cD, shD, ksD, hIoD, hrelD, hpcD, hregD, _, hoffD⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cC.toScratchRegFile.set .a4 4#32)
      (subImageAt_of_checkBio (img := w6_p0) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelC (fun _ ha => by simp at ha) hEvLi4
  have hcDpc : cD.pc = 0x0024#32 := pc_of_rel_eq hrelD hpcD
  have hImD : BioFullImemLoaded w6_p0 (shD.imems.get 2) :=
    ⟨fun i hi => (hoffD.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImB.1 i hi),
     fun i hi => (hoffD.2.1 (BitVec.ofNat 10 (w6_p0.rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hImB.2 i hi)⟩
  -- Step 11: 0x0024 `c.mv x28, x14` (evSet 4#24)
  obtain ⟨hw9, hv9⟩ : ∃ h : 9 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[9] = 0x289d8e3a#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dEvS, hEvSDec, hEvSWf, hEvSOp, hEvSSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 2 shD (cD.pc &&& ~~~1#32))
        (bioFetchWord32 2 shD (cD.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .x28 .x0 .a4 ∧ d.size = 2 := by
    rw [hcDpc, show (0x0024#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 9) by decide,
      bioFetchHalf_of_imemLoaded_0 hImD.1 hw9 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImD.1 hw9 (by decide), hv9]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoEvS := coreIoExec_cmv_evSet (cid := 2) (c := cD) (sh := shD) (rs := .a4) k11
    hrelD.notTrapped hrelD.noPending hEvSDec hEvSWf hEvSOp (by decide)
  dsimp only at hIoEvS
  have ha4D : cD.regs.get .a4 = 4#32 := by rw [← hrelD.regsEq .a4 (by decide), hregD]; rfl
  let cE : BioCoreState :=
    { cD with pc := ((cD.pc &&& ~~~1#32) + BitVec.ofNat 32 dEvS.size) &&& ~~~1#32 }
  let shE : BioSharedState :=
    { shD with eventBits := shD.eventBits ||| (cD.regs.get .a4).extractLsb' 0 24 }
  have hcEpc : cE.pc = 0x0026#32 := by simp [cE, hcDpc, hEvSSz]
  -- Step 12: 0x0026 `c.jal 0x009c`
  have hcodeE := bioCodeMatchesImage_of_coreIoExec_imemEq hrelD.codeEq hIoEvS rfl
  have hrelE := mkRelEmpty (c := cE) (sh := shE) hrelD.notTrapped hrelD.noPending
    (by rw [hcEpc]; decide) hcodeE
  rw [hcEpc, show Int64.ofBitVec ((0x0026#32 : BitVec 32).zeroExtend 64) = 0x26 by decide] at hrelE
  have hEvJal : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0JalWaitSubr 0x0026#32)
      (fun st => st.ms.pc = 0x009c ∧ st.ms.data.regs = cE.toScratchRegFile.set .ra 0x0028#32 ∧
        st.leak = [] ++ [.fetch 0x0026#32 2, .jump])
      ⟨⟨⟨cE.toScratchRegFile, ∅, {}⟩, 0x26⟩, []⟩ := by
    refine byteStepCT_fetch_step (sz := 2) (ins := ⟨.JAL .ra (.int64 118)⟩) (by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc, Config.bits,
      Config.ialign, Xlen.bits, Kraken.Effects.All]
    split
    · exact .done _ ⟨by dsimp only; decide,
        by dsimp only; rw [show BitVec.setWidth 32 (Int64.toBitVec (Int64.ofBitVec
          (BitVec.zeroExtend 64 (BitVec.setWidth 32 (Int64.toBitVec 38) + 2#32)))) = 0x0028#32 by
            decide],
        by dsimp only; rw [show BitVec.setWidth 32 (Int64.toBitVec 38) = 0x0026#32 by decide]⟩
    · rename_i hne
      exact absurd (by decide) hne
  obtain ⟨cF, shF, ksF, hIoF, hrelF, hpcF, hregF, _, hoffF⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cE.toScratchRegFile.set .ra 0x0028#32)
      (subImageAt_of_checkBio (img := w6_p0) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelE (fun _ ha => by simp at ha) hEvJal
  have hcFpc : cF.pc = 0x009c#32 := pc_of_rel_eq hrelF hpcF
  -- Steps 13-15: 0x009c..0x00a8 `nop; nop; lui x14, 0x10000`
  have hrelF' := mkRelEmpty hrelF.notTrapped hrelF.noPending (by rw [hcFpc]; decide) hrelF.codeEq
  rw [hcFpc,
    show Int64.ofBitVec ((0x009c#32 : BitVec 32).zeroExtend 64) = 0x009c by decide] at hrelF'
  obtain ⟨cG, shG, ksG, hIoG, hrelG, hpcG, hregG, _, hoffG⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cF.toScratchRegFile.set .a4 0x10000000#32)
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelF' (fun _ ha => by simp at ha) (w6P0_wait1_ev cF.toScratchRegFile)
  have hcGpc : cG.pc = 0x00a8#32 := pc_of_rel_eq hrelG hpcG
  have hImG : BioFullImemLoaded w6_p0 (shG.imems.get 2) :=
    ⟨fun i hi => ((hoffG.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans
        (hoffF.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h)).trans (hImD.1 i hi),
     fun i hi => ((hoffG.2.1 (BitVec.ofNat 10 (w6_p0.rodataBase / 4 + i))
          fun _ _ h => by simp at h).trans
        (hoffF.2.1 (BitVec.ofNat 10 (w6_p0.rodataBase / 4 + i))
          fun _ _ h => by simp at h)).trans (hImD.2 i hi)⟩
  -- Step 16: 0x00a8 `c.mv x27, x14` (eventMask := 0x10000000)
  obtain ⟨hw42, hv42⟩ : ∃ h : 42 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[42] = 0x877a8dba#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dEvM, hEvMDec, hEvMWf, hEvMOp, hEvMSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 2 shG (cG.pc &&& ~~~1#32))
        (bioFetchWord32 2 shG (cG.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .x27 .x0 .a4 ∧ d.size = 2 := by
    rw [hcGpc, show (0x00a8#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 42) by decide,
      bioFetchHalf_of_imemLoaded_0 hImG.1 hw42 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImG.1 hw42 (by decide), hv42]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoEvM := coreIoExec_cmv_setEvMask (cid := 2) (c := cG) (sh := shG) (rs := .a4) k16
    hrelG.notTrapped hrelG.noPending hEvMDec hEvMWf hEvMOp (by decide)
  dsimp only at hIoEvM
  have hIoAll :=
    (((((((hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).trans hIoPop).trans hIoPush).trans
    (hIoD [k10] rfl)).trans hIoEvS).trans (hIoF [k12] rfl)).trans
    (hIoG [k13, k14, k15] rfl)).trans hIoEvM
  have hPcs :
      fetchPcsOfLeak [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
        .fetch 0x000c#32 4, .fetch 0x0010#32 4, .fetch 0x0014#32 4, .fetch 0x0018#32 2,
        .store 0x0bdc#32 .W32, .fetch 0x001a#32 2, .store 0x0be0#32 .W32] ++
      [cA.pc] ++ [cB.pc] ++ fetchPcsOfLeak [.fetch 0x0022#32 2] ++ [cD.pc] ++
      fetchPcsOfLeak [.fetch 0x0026#32 2, .jump] ++
      fetchPcsOfLeak [.fetch 0x009c#32 4, .fetch 0x00a0#32 4, .fetch 0x00a4#32 4] ++
      [cG.pc] = w6P0Phase1Pcs := by
    simp [fetchPcsOfLeak, w6P0Phase1Pcs, hcApc, hcBpc, hcDpc, hcGpc]
  have hOps : (((((([] ++ [BioIoOp.fifoPop 2 cmd]) ++ [BioIoOp.fifoPush 2 (cB.regs.get .s0)]) ++
      []) ++ [BioIoOp.evSet ((cD.regs.get .a4).extractLsb' 0 24)]) ++ []) ++ []) ++ [] =
      [BioIoOp.fifoPop 2 cmd, BioIoOp.fifoPush 2 cmd, BioIoOp.evSet 4#24] := by
    rw [hs0B, ha4D]
    rfl
  rw [hPcs, hOps] at hIoAll
  have hSpG : cG.regs.get .sp = 0x0bd0#32 := by
    have h1 := hrelG.regsEq .sp (by decide)
    have h2 := hrelF.regsEq .sp (by decide)
    have h3 := hrelD.regsEq .sp (by decide)
    have h4 := hrelA.regsEq .sp (by decide)
    rw [← h1, hregG, show (cF.toScratchRegFile.set .a4 0x10000000#32).get .sp =
      cF.toScratchRegFile.get .sp from rfl, cF.toScratchRegFile_get_lt16 (by decide),
      ← h2, hregF, show (cE.toScratchRegFile.set .ra 0x0028#32).get .sp =
      cE.toScratchRegFile.get .sp from rfl, cE.toScratchRegFile_get_lt16 (by decide),
      show cE.regs = cD.regs from rfl, ← h3, hregD,
      show (cC.toScratchRegFile.set .a4 4#32).get .sp = cC.toScratchRegFile.get .sp from rfl,
      cC.toScratchRegFile_get_lt16 (by decide), show cC.regs = cB.regs from rfl,
      BioRegs.get_set_of_ne (r₁ := .s0) (r₂ := .sp) cA.regs (by decide) _, ← h4, hPostA.1]
    rfl
  have hRaG : cG.regs.get .ra = 0x0028#32 := by
    have h1 := hrelG.regsEq .ra (by decide)
    have h2 := hrelF.regsEq .ra (by decide)
    rw [← h1, hregG, show (cF.toScratchRegFile.set .a4 0x10000000#32).get .ra =
      cF.toScratchRegFile.get .ra from rfl, cF.toScratchRegFile_get_lt16 (by decide),
      ← h2, hregF]
    rfl
  have hS0G : cG.regs.get .s0 = cmd := by
    have h1 := hrelG.regsEq .s0 (by decide)
    have h2 := hrelF.regsEq .s0 (by decide)
    have h3 := hrelD.regsEq .s0 (by decide)
    rw [← h1, hregG, show (cF.toScratchRegFile.set .a4 0x10000000#32).get .s0 =
      cF.toScratchRegFile.get .s0 from rfl, cF.toScratchRegFile_get_lt16 (by decide),
      ← h2, hregF, show (cE.toScratchRegFile.set .ra 0x0028#32).get .s0 =
      cE.toScratchRegFile.get .s0 from rfl, cE.toScratchRegFile_get_lt16 (by decide),
      show cE.regs = cD.regs from rfl, ← h3, hregD,
      show (cC.toScratchRegFile.set .a4 4#32).get .s0 = cC.toScratchRegFile.get .s0 from rfl,
      cC.toScratchRegFile_get_lt16 (by decide), show cC.regs = cB.regs from rfl, hs0B]
  have hX26G : cG.gpioMask = mldsaQ32 := by
    rw [← hrelG.x26Eq, hregG, show (cF.toScratchRegFile.set .a4 0x10000000#32).get .x26 =
      cF.toScratchRegFile.get .x26 from rfl, cF.toScratchRegFile_get_x26, ← hrelF.x26Eq, hregF,
      show (cE.toScratchRegFile.set .ra 0x0028#32).get .x26 = cE.toScratchRegFile.get .x26 from rfl,
      cE.toScratchRegFile_get_x26, show cE.gpioMask = cD.gpioMask from rfl, ← hrelD.x26Eq, hregD,
      show (cC.toScratchRegFile.set .a4 4#32).get .x26 = cC.toScratchRegFile.get .x26 from rfl,
      cC.toScratchRegFile_get_x26, show cC.gpioMask = cA.gpioMask from rfl, ← hrelA.x26Eq, hPostA.1]
    rfl
  have hA4G : cG.regs.get .a4 = 0x10000000#32 := by rw [← hrelG.regsEq .a4 (by decide), hregG]; rfl
  have hFifoFinal : (shG.fifos.get 2).entries = rest ++ [cmd] := by
    have hGF : shG.fifos = shF.fifos := (hIoG [k13, k14, k15] rfl).comm_eq.1
    have hFE : shF.fifos = shE.fifos := (hIoF [k12] rfl).comm_eq.1
    have hDC : shD.fifos = shC.fifos := (hIoD [k10] rfl).comm_eq.1
    rw [hGF, hFE, show shE.fifos = shD.fifos from rfl, hDC]
    simp only [shC, Vec4.get_set_same, BioFifo.push, hWrB, ↓reduceIte, hFifoB, hs0B]
  have hEvFinal : shG.eventBits = sh₀.eventBits ||| 4#24 := by
    have hGF : shG.eventBits = shF.eventBits := (hIoG [k13, k14, k15] rfl).comm_eq.2.1
    have hFE : shF.eventBits = shE.eventBits := (hIoF [k12] rfl).comm_eq.2.1
    have hDC : shD.eventBits = shC.eventBits := (hIoD [k10] rfl).comm_eq.2.1
    have hA0 : shA.eventBits = sh₀.eventBits :=
      (hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).comm_eq.2.1
    rw [hGF, hFE, show shE.eventBits =
      shD.eventBits ||| (cD.regs.get .a4).extractLsb' 0 24 from rfl,
      ha4D, hDC, show shC.eventBits = shA.eventBits from rfl, hA0]
    rfl
  have hFeFinal : shG.fifoEvents = sh₀.fifoEvents := by
    have hGF : shG.fifoEvents = shF.fifoEvents := (hIoG [k13, k14, k15] rfl).comm_eq.2.2.1
    have hFE : shF.fifoEvents = shE.fifoEvents := (hIoF [k12] rfl).comm_eq.2.2.1
    have hDC : shD.fifoEvents = shC.fifoEvents := (hIoD [k10] rfl).comm_eq.2.2.1
    have hA0 : shA.fifoEvents = sh₀.fifoEvents :=
      (hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl).comm_eq.2.2.1
    rw [hGF, hFE, show shE.fifoEvents = shD.fifoEvents from rfl, hDC,
      show shC.fifoEvents = shA.fifoEvents from rfl, hA0]
  refine ⟨{ cG with pc := ((cG.pc &&& ~~~1#32) + BitVec.ofNat 32 dEvM.size) &&& ~~~1#32,
                    eventMask := cG.regs.get .a4 }, shG, hIoAll, hrelG.notTrapped, hrelG.noPending,
    by simp [hcGpc, hEvMSz], hSpG, hRaG, hS0G, hX26G, hA4G, hFifoFinal, hEvFinal, hFeFinal, hImG⟩

/-- **`w6_p0` (Core 2) Phase 2 (`CoreIoExec 2`, 28 steps):**
Resuming from Phase 1 (`pc = 0x00aa`, `eventMask = 0x10000000`) once FIFO2 is empty (so `ev28`
fires under `sh₀.aggregatedEvents`), completes `evWait → restore x27 → c.jr ra → decode →
sw arg, 4(sp) → clkRead → sw clk, 8(sp) → 9-way halt dispatch → .Lcmd_halt` at `0x00c4`,
preserving `BioFullImemLoaded w6_p0`! -/
theorem w6_p0_resume_halt_coreIoExec (op : BitVec 4) (arg : BitVec 28) (hOp : 9 ≤ op.toNat)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (hclks : clks.length = 28)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x00aa#32)
    (hsp : c₀.regs.get .sp = 0x0bd0#32) (hra : c₀.regs.get .ra = 0x0028#32)
    (hs0 : c₀.regs.get .s0 = encodeBioOnlyPolyCmd (.halt op arg))
    (hx26 : c₀.gpioMask = mldsaQ32) (hx27 : c₀.eventMask = 0x10000000#32)
    (hEvReady : (0x10000000#32 &&& sh₀.aggregatedEvents) ≠ 0#32)
    (hIm : BioFullImemLoaded w6_p0 (sh₀.imems.get 2)) :
    ∃ c₁ sh₁ clkId,
      CoreIoExec 2 c₀ sh₀ clks c₁ sh₁
        [.evWait 0x10000000#32 sh₀.aggregatedEvents, .clkRead clkId, .halt] w6P0Phase2Pcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x00c4#32 ∧ c₁.regs.get .sp = 0x0bd0#32 ∧
      c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
      (sh₁.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
      BioFullImemLoaded w6_p0 (sh₁.imems.get 2) := by
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | ⟨k8, _ | ⟨k9, _ | ⟨k10, _ | ⟨k11, _ | ⟨k12, _ | ⟨k13, _ | ⟨k14, _ | ⟨k15,
    _ | ⟨k16, _ | ⟨k17, _ | ⟨k18, _ | ⟨k19, _ | ⟨k20, _ | ⟨k21, _ | ⟨k22, _ | ⟨k23,
    _ | ⟨k24, _ | ⟨k25, _ | ⟨k26, _ | ⟨k27, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hclks
  -- Step 0: 0x00aa `c.mv x14, x30` (evWait 0x10000000)
  obtain ⟨hw42, hv42⟩ : ∃ h : 42 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[42] = 0x877a8dba#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨hw43, hv43⟩ : ∃ h : 43 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[43] = 0x03802db7#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dEvW, hEvWDec, hEvWWf, hEvWOp, hEvWSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 2 sh₀ (c₀.pc &&& ~~~1#32))
        (bioFetchWord32 2 sh₀ (c₀.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .a4 .x0 .x30 ∧ d.size = 2 := by
    rw [hpc, show (0x00aa#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 42 + 2) by decide,
      bioFetchHalf_of_imemLoaded_2 hIm.1 hw42 (by decide),
      bioFetchWord32_of_imemLoaded_2 hIm.1 hw43 (by decide), hv42, hv43]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoEvW := coreIoExec_cmv_evWait (cid := 2) (c := c₀) (sh := sh₀) (rd := .a4) k0
    hnt hnp hEvWDec hEvWWf hEvWOp (by decide) (by decide) (Or.inr (hx27 ▸ hEvReady))
  dsimp only at hIoEvW
  let cA : BioCoreState :=
    { c₀ with pc := ((c₀.pc &&& ~~~1#32) + BitVec.ofNat 32 dEvW.size) &&& ~~~1#32,
              regs := c₀.regs.set .a4 sh₀.aggregatedEvents }
  have hcApc : cA.pc = 0x00ac#32 := by simp [cA, hpc, hEvWSz]
  -- Steps 1-3: 0x00ac..0x00b4 `lui x27, 0x03802; c.addi x27, 1; c.jr ra`
  have hcode0 := mldsa1Bio_codeMatches_of_imemLoaded 2 sh₀ (.bioOnly .p0) hIm.1
  have hrelA := mkRelEmpty (c := cA) (sh := sh₀) hnt hnp (by rw [hcApc]; decide) hcode0
  rw [hcApc, show Int64.ofBitVec ((0x00ac#32 : BitVec 32).zeroExtend 64) =
    0x00ac by decide] at hrelA
  have hraA : cA.toScratchRegFile.get .ra = 0x0028#32 := by
    rw [cA.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a4) (r₂ := .ra) c₀.regs (by decide) _, hra]
  obtain ⟨cB, shB, ksB, hIoB, hrelB, hpcB, hregB, _, hoffB⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cA.toScratchRegFile.set .x27 mldsaQInv32)
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelA (fun _ ha => by simp at ha) (w6P0_wait2_ev cA.toScratchRegFile hraA)
  have hcBpc : cB.pc = 0x0028#32 := pc_of_rel_eq hrelB hpcB
  have hImB : BioFullImemLoaded w6_p0 (shB.imems.get 2) :=
    ⟨fun i hi => (hoffB.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hIm.1 i hi),
     fun i hi => (hoffB.2.1 (BitVec.ofNat 10 (w6_p0.rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hIm.2 i hi)⟩
  -- Steps 4-6: 0x0028..0x0034 `andi a0, s0, 15; srli a1, s0, 4; sw a1, 4(sp)`
  have hTxtSz : (bioImageTextBytes w6_p0).size ≤ (0x0bd4#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    decide
  obtain ⟨hrelB', hlocB'⟩ := mkRelWords (cid := 2) (c := cB) (sh := shB) (addr := 0x0bd4#32)
    (n := 1) hrelB.notTrapped hrelB.noPending (by rw [hcBpc]; decide) hrelB.codeEq
    (by decide) (by decide) hTxtSz
  rw [hcBpc,
    show Int64.ofBitVec ((0x0028#32 : BitVec 32).zeroExtend 64) = 0x0028 by decide] at hrelB'
  let old4 := bioReadWord32 2 shB 0x0bd4#32
  have hRbw4 : readBioWords 2 shB 0x0bd4#32 1 = [old4] := rfl
  rw [hRbw4] at hrelB' hlocB'
  have hs0B : cB.toScratchRegFile.get .s0 = encodeBioOnlyPolyCmd (.halt op arg) := by
    rw [cB.toScratchRegFile_get_lt16 (by decide), ← hrelB.regsEq .s0 (by decide), hregB,
      show (cA.toScratchRegFile.set .x27 mldsaQInv32).get .s0 =
        cA.toScratchRegFile.get .s0 from rfl,
      cA.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a4) (r₂ := .s0) c₀.regs (by decide) _, hs0]
  have hspB : cB.toScratchRegFile.get .sp = 0x0bd0#32 := by
    rw [cB.toScratchRegFile_get_lt16 (by decide), ← hrelB.regsEq .sp (by decide), hregB,
      show (cA.toScratchRegFile.set .x27 mldsaQInv32).get .sp =
        cA.toScratchRegFile.get .sp from rfl,
      cA.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a4) (r₂ := .sp) c₀.regs (by decide) _, hsp]
  obtain ⟨cC, shC, ksC, hIoC, hrelC, hpcC, hPostC, _, hoffC⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms =>
        ms.data.regs =
          (cB.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32) ∧
        (ms.data.dmem =⋆ Eq ((words32ToBytes [arg.zeroExtend 32]).At 0x0bd4#32) ⋆
          Std.ExtHashMap.emp))
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelB' hlocB' (w6P0_dec1_ev cB.toScratchRegFile old4 op arg hs0B hspB)
  have hcCpc : cC.pc = 0x0034#32 := pc_of_rel_eq hrelC hpcC
  have hSlotC : (shC.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 :=
    imem_readWord_of_rel_oneWord (widx := 0x2f5) (by decide) hrelC hPostC.2
  have hImC : BioFullImemLoaded w6_p0 (shC.imems.get 2) :=
    fullImemLoaded_preserved_above (wLo := 0x2f5) hImB hoffC
      (by have h1 := bioImageTextWords_length_le w6_p0
          have h2 : regionsHwCount w6_p0.textRegions ≤ 1220 := by decide
          omega)
      (by decide +kernel) (by simp)
  -- Step 7: 0x0034 `c.mv x12, x31` (clkRead)
  obtain ⟨hw13, hv13⟩ : ∃ h : 13 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[13] = 0xc432867e#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dClk, hClkDec, hClkWf, hClkOp, hClkSz⟩ :
      ∃ d, bioDecode (bioFetchHalf 2 shC (cC.pc &&& ~~~1#32))
        (bioFetchWord32 2 shC (cC.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .a2 .x0 .x31 ∧ d.size = 2 := by
    rw [hcCpc, show (0x0034#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 13) by decide,
      bioFetchHalf_of_imemLoaded_0 hImC.1 hw13 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImC.1 hw13 (by decide), hv13]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoClk := coreIoExec_cmv_clkRead_1bio (cid := 2) (c := cC) (sh := shC) (rd := .a2) k7
    hrelC.notTrapped hrelC.noPending hClkDec hClkWf hClkOp (by decide) (by decide)
  dsimp only at hIoClk
  let clkId := (BitVec.ofNat 2 2) ++ k7
  let cD : BioCoreState :=
    { cC with pc := ((cC.pc &&& ~~~1#32) + BitVec.ofNat 32 dClk.size) &&& ~~~1#32,
              regs := cC.regs.set .a2 clkId }
  have hcDpc : cD.pc = 0x0036#32 := by simp [cD, hcCpc, hClkSz]
  -- Step 8: 0x0036 `c.swsp x12, 8(sp)` (writes clkId to 0x0bd8)
  have hTxtSz8 : (bioImageTextBytes w6_p0).size ≤ (0x0bd8#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    decide
  obtain ⟨hrelD, hlocD⟩ := mkRelWords (cid := 2) (c := cD) (sh := shC) (addr := 0x0bd8#32) (n := 1)
    hrelC.notTrapped hrelC.noPending (by rw [hcDpc]; decide) hrelC.codeEq
    (by decide) (by decide) hTxtSz8
  rw [hcDpc, show Int64.ofBitVec ((0x0036#32 : BitVec 32).zeroExtend 64) = 0x36 by decide] at hrelD
  let old8 := bioReadWord32 2 shC 0x0bd8#32
  have hRbw8 : readBioWords 2 shC 0x0bd8#32 1 = [old8] := rfl
  rw [hRbw8] at hrelD hlocD
  have hspD : cD.toScratchRegFile.get .sp = 0x0bd0#32 := by
    rw [cD.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a2) (r₂ := .sp) cC.regs (by decide) _,
      ← hrelC.regsEq .sp (by decide), hPostC.1]
    exact hspB
  have hEvSwClk : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0SwClkSubr 0x0036#32)
      (fun st => st.ms.pc = 0x38 ∧ st.ms.data.regs = cD.toScratchRegFile ∧
        st.leak = [] ++ [.fetch 0x0036#32 2, .store 0x0bd8#32 .W32])
      ⟨⟨⟨cD.toScratchRegFile, (words32ToBytes [old8]).At 0x0bd8#32, {}⟩, 0x36⟩, []⟩ := by
    have hmem0 : (words32ToBytes [old8]).At 0x0bd8#32 =⋆
        Eq ((UInt32.ofBitVec old8).At 0x0bd8#32) ⋆ Std.ExtHashMap.emp := by
      rw [words32ToBytes_singleton_at]
      exact mem_sep_emp _
    have hspX2 : cD.toScratchRegFile.X2 = 0x0bd0#32 := hspD
    refine byteStepCT_fetch_step (sz := 2) (ins := ⟨.SW .a2 ⟨.sp, .int64 8⟩⟩) (by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MemExpr.eval, RegFile.get,
      ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc, Config.bits,
      Xlen.bits, Kraken.Effects.All]
    rw [hspX2, show (0x0bd0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 8) = 0x0bd8#32 by
      decide]
    refine store_all_u32_sep_cont (old := UInt32.ofBitVec old8) hmem0 (by decide) fun dm1 _ => ?_
    exact .done _ ⟨by dsimp only; decide, rfl, by
      dsimp only; rw [show BitVec.setWidth 32 (Int64.toBitVec 54) = 0x0036#32 by decide]⟩
  obtain ⟨cE, shE, ksE, hIoE, hrelE, hpcE, hregE, _, hoffE⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cD.toScratchRegFile)
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelD hlocD hEvSwClk
  have hcEpc : cE.pc = 0x0038#32 := pc_of_rel_eq hrelE hpcE
  have hImE : BioFullImemLoaded w6_p0 (shE.imems.get 2) :=
    fullImemLoaded_preserved_above (wLo := 0x2f6) hImC hoffE
      (by have h1 := bioImageTextWords_length_le w6_p0
          have h2 : regionsHwCount w6_p0.textRegions ≤ 1220 := by decide
          omega)
      (by decide +kernel) (by simp)
  have hSlotE : (shE.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 :=
    (hoffE.2.1 (BitVec.ofNat 10 0x2f5) fun b hb hmem => by
      dsimp only at hmem
      rw [_root_.mem_At_iff, words32ToBytes_length] at hmem
      rcases hmem with ⟨k, hk, hEq⟩
      simp only [List.length_singleton] at hk
      have htn := congrArg BitVec.toNat hEq
      have hbase : (0#20 ++ BitVec.ofNat 10 0x2f5 ++ 0#2).toNat = 0x0bd4 := by decide
      simp only [BitVec.toNat_add, hbase, BitVec.toNat_ofNat] at htn
      omega).trans hSlotC
  -- Step 9: 0x0038 `beq a0, x0, 248` (not taken)
  have ha0E : cE.regs.get .a0 = op.zeroExtend 32 := by
    rw [← hrelE.regsEq .a0 (by decide), hregE, cD.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a2) (r₂ := .a0) cC.regs (by decide) _,
      ← hrelC.regsEq .a0 (by decide), hPostC.1]
    rfl
  have ha0Ene : cE.regs.get .a0 ≠ 0#32 := by
    rw [ha0E]
    intro heq
    have htn := congrArg BitVec.toNat heq
    have hlt : op.toNat < 16 := op.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at htn
    omega
  obtain ⟨hw14, hv14⟩ : ∃ h : 14 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[14] = 0x0e050c63#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dBeq1, hBeq1Dec, hBeq1Wf, hBeq1Op, hBeq1Sz⟩ :
      ∃ d, bioDecode (bioFetchHalf 2 shE (cE.pc &&& ~~~1#32))
        (bioFetchWord32 2 shE (cE.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .BEQ .a0 .x0 (.int64 248) ∧ d.size = 4 := by
    rw [hcEpc, show (0x0038#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 14) by decide,
      bioFetchHalf_of_imemLoaded_0 hImE.1 hw14 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImE.1 hw14 (by decide), hv14]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoBeq1 := coreIoExec_beq_x0_not_taken (cid := 2) (c := cE) (sh := shE) k9
    hrelE.notTrapped hrelE.noPending hBeq1Dec hBeq1Wf hBeq1Op (by decide) ha0Ene
  dsimp only at hIoBeq1
  let cF : BioCoreState :=
    { cE with pc := ((cE.pc &&& ~~~1#32) + BitVec.ofNat 32 dBeq1.size) &&& ~~~1#32 }
  have hcFpc : cF.pc = 0x003c#32 := by simp [cF, hcEpc, hBeq1Sz]
  -- Steps 10-22: 0x003c..0x0058 dispatch cascade part 1 (13 steps)
  have hrelF := mkRelEmpty (c := cF) (sh := shE) hrelE.notTrapped hrelE.noPending
    (by rw [hcFpc]; decide) hrelE.codeEq
  rw [hcFpc, show Int64.ofBitVec ((0x003c#32 : BitVec 32).zeroExtend 64) =
    0x003c by decide] at hrelF
  have ha0F : cF.toScratchRegFile.get .a0 = op.zeroExtend 32 := by
    rw [cF.toScratchRegFile_get_lt16 (by decide)]; exact ha0E
  obtain ⟨cG, shG, ksG, hIoG, hrelG, hpcG, hregG, _, hoffG⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cF.toScratchRegFile.set .a0 (op.zeroExtend 32 - 7#32))
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelF (fun _ ha => by simp at ha) (w6P0_disp1_ev cF.toScratchRegFile op hOp ha0F)
  have hcGpc : cG.pc = 0x0058#32 := pc_of_rel_eq hrelG hpcG
  have hImG : BioFullImemLoaded w6_p0 (shG.imems.get 2) :=
    ⟨fun i hi => (hoffG.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImE.1 i hi),
     fun i hi => (hoffG.2.1 (BitVec.ofNat 10 (w6_p0.rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hImE.2 i hi)⟩
  -- Step 23: 0x0058 `beq a0, x0, 152` (not taken)
  have ha0G : cG.regs.get .a0 = op.zeroExtend 32 - 7#32 := by
    rw [← hrelG.regsEq .a0 (by decide), hregG]; rfl
  have ha0Gne : cG.regs.get .a0 ≠ 0#32 := by
    rw [ha0G]
    intro heq
    have htn := congrArg BitVec.toNat heq
    have hlt : op.toNat < 16 := op.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat] at htn
    omega
  obtain ⟨hw22, hv22⟩ : ∃ h : 22 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[22] = 0x08050c63#32 :=
        bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dBeq2, hBeq2Dec, hBeq2Wf, hBeq2Op, hBeq2Sz⟩ :
      ∃ d, bioDecode (bioFetchHalf 2 shG (cG.pc &&& ~~~1#32))
        (bioFetchWord32 2 shG (cG.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .BEQ .a0 .x0 (.int64 152) ∧ d.size = 4 := by
    rw [hcGpc, show (0x0058#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 22) by decide,
      bioFetchHalf_of_imemLoaded_0 hImG.1 hw22 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImG.1 hw22 (by decide), hv22]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoBeq2 := coreIoExec_beq_x0_not_taken (cid := 2) (c := cG) (sh := shG) k23
    hrelG.notTrapped hrelG.noPending hBeq2Dec hBeq2Wf hBeq2Op (by decide) ha0Gne
  dsimp only at hIoBeq2
  let cH : BioCoreState :=
    { cG with pc := ((cG.pc &&& ~~~1#32) + BitVec.ofNat 32 dBeq2.size) &&& ~~~1#32 }
  have hcHpc : cH.pc = 0x005c#32 := by simp [cH, hcGpc, hBeq2Sz]
  -- Steps 24-26: 0x005c..0x0062 dispatch cascade part 2 -> `c.j 0x00c4`
  have hrelH := mkRelEmpty (c := cH) (sh := shG) hrelG.notTrapped hrelG.noPending
    (by rw [hcHpc]; decide) hrelG.codeEq
  rw [hcHpc, show Int64.ofBitVec ((0x005c#32 : BitVec 32).zeroExtend 64) =
    0x005c by decide] at hrelH
  have ha0H : cH.toScratchRegFile.get .a0 = op.zeroExtend 32 - 7#32 := by
    rw [cH.toScratchRegFile_get_lt16 (by decide)]; exact ha0G
  obtain ⟨cI, shI, ksI, hIoI, hrelI, hpcI, hPostI, _, hoffI⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs.get .sp = cH.toScratchRegFile.get .sp ∧
        ms.data.regs.get .x26 = cH.toScratchRegFile.get .x26 ∧
        ms.data.regs.get .x27 = cH.toScratchRegFile.get .x27)
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelH (fun _ ha => by simp at ha) (w6P0_disp2_ev cH.toScratchRegFile op hOp ha0H)
  have hcIpc : cI.pc = 0x00c4#32 := pc_of_rel_eq hrelI hpcI
  have hImI : BioFullImemLoaded w6_p0 (shI.imems.get 2) :=
    ⟨fun i hi => (hoffI.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImG.1 i hi),
     fun i hi => (hoffI.2.1 (BitVec.ofNat 10 (w6_p0.rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hImG.2 i hi)⟩
  have hSlotI : (shI.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 :=
    ((hoffI.2.1 (BitVec.ofNat 10 0x2f5) fun _ _ h => by simp at h).trans
      (hoffG.2.1 (BitVec.ofNat 10 0x2f5) fun _ _ h => by simp at h)).trans hSlotE
  -- Step 27: 0x00c4 `.word 0` halt trap
  obtain ⟨hw49, hv49⟩ : ∃ h : 49 < (bioImageTextWords w6_p0).length,
      (bioImageTextWords w6_p0)[49] = 0#32 := bioImageTextWord_of_getElem? (by decide +kernel)
  have hHaltDec : bioDecode (bioFetchHalf 2 shI (cI.pc &&& ~~~1#32))
      (bioFetchWord32 2 shI (cI.pc &&& ~~~1#32)) = none := by
    rw [hcIpc, show (0x00c4#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 49) by decide,
      bioFetchHalf_of_imemLoaded_0 hImI.1 hw49 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImI.1 hw49 (by decide), hv49]
    decide
  have hIoHalt := coreIoExec_halt_trap (cid := 2) (c := cI) (sh := shI) k27
    hrelI.notTrapped hrelI.noPending hHaltDec
  have hIoAll := (((((((((hIoEvW.trans (hIoB [k1, k2, k3] rfl)).trans
    (hIoC [k4, k5, k6] rfl)).trans hIoClk).trans (hIoE [k8] rfl)).trans hIoBeq1).trans
    (hIoG [k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22] rfl)).trans
    hIoBeq2).trans (hIoI [k24, k25, k26] rfl)).trans hIoHalt)
  have hPcs :
      [c₀.pc] ++ fetchPcsOfLeak [.fetch 0x00ac#32 4, .fetch 0x00b0#32 2, .fetch 0x00b2#32 2,
        .jalr 0x0028#32] ++
      fetchPcsOfLeak [.fetch 0x0028#32 4, .fetch 0x002c#32 4, .fetch 0x0030#32 4,
        .store 0x0bd4#32 .W32] ++ [cC.pc] ++
      fetchPcsOfLeak [.fetch 0x0036#32 2, .store 0x0bd8#32 .W32] ++ [cE.pc] ++
      fetchPcsOfLeak [.fetch 0x003c#32 2, .fetch 0x003e#32 2, .branch false,
        .fetch 0x0040#32 2, .fetch 0x0042#32 2, .branch false,
        .fetch 0x0044#32 2, .fetch 0x0046#32 2, .branch false,
        .fetch 0x0048#32 2, .fetch 0x004a#32 2, .branch false,
        .fetch 0x004c#32 2, .fetch 0x004e#32 2, .branch false,
        .fetch 0x0050#32 2, .fetch 0x0052#32 2, .branch false,
        .fetch 0x0054#32 4] ++ [cG.pc] ++
      fetchPcsOfLeak [.fetch 0x005c#32 2, .fetch 0x005e#32 2, .branch false,
        .fetch 0x0060#32 2, .jump] ++ [cI.pc] = w6P0Phase2Pcs := by
    simp [fetchPcsOfLeak, w6P0Phase2Pcs, hpc, hcCpc, hcEpc, hcGpc, hcIpc]
  have hOps : (((((((([BioIoOp.evWait c₀.eventMask sh₀.aggregatedEvents] ++ []) ++ []) ++
      [BioIoOp.clkRead ((BitVec.ofNat 2 (2 : CoreId).val) ++ k7)]) ++ []) ++ []) ++ []) ++ []) ++
      []) ++ [.halt] =
      [BioIoOp.evWait 0x10000000#32 sh₀.aggregatedEvents, BioIoOp.clkRead clkId, .halt] := by
    rw [hx27]
    rfl
  rw [hPcs, hOps] at hIoAll
  have hSpI : cI.regs.get .sp = 0x0bd0#32 := by
    rw [← hrelI.regsEq .sp (by decide), hPostI.1, cH.toScratchRegFile_get_lt16 (by decide),
      show cH.regs = cG.regs from rfl, ← hrelG.regsEq .sp (by decide), hregG,
      show (cF.toScratchRegFile.set .a0 (op.zeroExtend 32 - 7#32)).get .sp =
        cF.toScratchRegFile.get .sp from rfl, cF.toScratchRegFile_get_lt16 (by decide),
      show cF.regs = cE.regs from rfl, ← hrelE.regsEq .sp (by decide), hregE, hspD]
  have hX26I : cI.gpioMask = mldsaQ32 := by
    rw [← hrelI.x26Eq, hPostI.2.1, cH.toScratchRegFile_get_x26, show cH.gpioMask =
      cG.gpioMask from rfl,
      ← hrelG.x26Eq, hregG, show (cF.toScratchRegFile.set .a0 (op.zeroExtend 32 - 7#32)).get .x26 =
        cF.toScratchRegFile.get .x26 from rfl, cF.toScratchRegFile_get_x26,
      show cF.gpioMask = cE.gpioMask from rfl, ← hrelE.x26Eq, hregE, cD.toScratchRegFile_get_x26,
      show cD.gpioMask = cC.gpioMask from rfl, ← hrelC.x26Eq, hPostC.1,
      show ((cB.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32)).get .x26 =
        cB.toScratchRegFile.get .x26 from rfl, cB.toScratchRegFile_get_x26, ← hrelB.x26Eq, hregB,
      show (cA.toScratchRegFile.set .x27 mldsaQInv32).get .x26 =
        cA.toScratchRegFile.get .x26 from rfl,
      cA.toScratchRegFile_get_x26, show cA.gpioMask = c₀.gpioMask from rfl, hx26]
  have hX27I : cI.eventMask = mldsaQInv32 := by
    rw [← hrelI.x27Eq, hPostI.2.2, cH.toScratchRegFile_get_x27,
      show cH.eventMask = cG.eventMask from rfl, ← hrelG.x27Eq, hregG,
      show (cF.toScratchRegFile.set .a0 (op.zeroExtend 32 - 7#32)).get .x27 =
        cF.toScratchRegFile.get .x27 from rfl, cF.toScratchRegFile_get_x27,
      show cF.eventMask = cE.eventMask from rfl, ← hrelE.x27Eq, hregE, cD.toScratchRegFile_get_x27,
      show cD.eventMask = cC.eventMask from rfl, ← hrelC.x27Eq, hPostC.1,
      show ((cB.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32)).get .x27 =
        cB.toScratchRegFile.get .x27 from rfl, cB.toScratchRegFile_get_x27, ← hrelB.x27Eq, hregB]
    rfl
  exact ⟨{ cI with trapped := true }, shI, clkId, hIoAll, rfl, hcIpc, hSpI, hX26I, hX27I, hSlotI,
    hImI⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
