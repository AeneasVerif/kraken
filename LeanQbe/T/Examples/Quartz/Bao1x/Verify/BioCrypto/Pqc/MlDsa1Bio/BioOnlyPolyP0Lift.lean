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
1. **`w6_p0_boot_phase1_coreIoExec` (17 steps):** `_start → pop(x18) → echo push(x18) →
   evSet(ev2) → jal wait_f2_empty_restore → setEvMask(0x10000000)` — pauses cleanly at `0x00aa`
   awaiting `w6_p1` to drain FIFO2!
2. **`w6_p0_resume_halt_coreIoExec` (28 steps):** `evWait(0x10000000) → restore x27 → c.jr ra →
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
abbrev w6P0Dec1Subr : ByteArray := w6PolyDecSubr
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

/-- Exact 28-step PC trace for `w6_p0` Phase 2 (`evWait ev28` → restore `x27` → decode →
`clkRead` → 9-way halt dispatch → trap at `0x00c4`). -/
def w6P0Phase2Pcs : List (BitVec 32) :=
  [ 0x00aa#32, 0x00ac#32, 0x00b0#32, 0x00b2#32,
    0x0028#32, 0x002c#32, 0x0030#32, 0x0034#32, 0x0036#32, 0x0038#32,
    0x003c#32, 0x003e#32, 0x0040#32, 0x0042#32, 0x0044#32, 0x0046#32,
    0x0048#32, 0x004a#32, 0x004c#32, 0x004e#32, 0x0050#32, 0x0052#32, 0x0054#32,
    0x0058#32, 0x005c#32, 0x005e#32, 0x0060#32, 0x00c4#32 ]

private theorem w6P0_jalWait_ev (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0JalWaitSubr 0x0026#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((0x009c#32 : BitVec 32).zeroExtend 64) ∧
        st.ms.data.regs = rf.set .ra 0x0028#32 ∧ st.leak = [] ++ [.fetch 0x0026#32 2, .jump])
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x0026#32 : BitVec 32).zeroExtend 64)⟩, []⟩ := by
  change Eventually _ _ (⟨⟨⟨rf, ∅, {}⟩, 0x26⟩, []⟩ : MachineStateCT 32)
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

private theorem w6P0_wait1_ev (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Wait1Subr 0x009c#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((0x00a8#32 : BitVec 32).zeroExtend 64) ∧
        st.ms.data.regs = rf.set .a4 0x10000000#32 ∧
        st.leak = [] ++ [.fetch 0x009c#32 4, .fetch 0x00a0#32 4, .fetch 0x00a4#32 4])
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x009c#32 : BitVec 32).zeroExtend 64)⟩, []⟩ := by
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  change Eventually _ _ (⟨⟨_, 0x009c⟩, []⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x0 .x0 (.int64 0)⟩
  change Eventually _ _ (⟨⟨_, 0x00a0⟩, [.fetch 0x009c#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x0 .x0 (.int64 0)⟩
  change Eventually _ _ (⟨⟨_, 0x00a4⟩, [.fetch 0x009c#32 4, .fetch 0x00a0#32 4]⟩ :
    MachineStateCT 32)
  kstep_bct ⟨.LUI .a4 (.int64 65536)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 65536) <<< 12) =
    0x10000000#32 by decide]
  exact .done _ ⟨by dsimp only; decide, rfl, rfl⟩

private theorem w6P0_wait2_ev (rf : RegFile 32) (hra : rf.get .ra = 0x0028#32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Wait2Subr 0x00ac#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((0x0028#32 : BitVec 32).zeroExtend 64) ∧
        st.ms.data.regs = rf.set .x27 mldsaQInv32 ∧
        st.leak = [] ++ [.fetch 0x00ac#32 4, .fetch 0x00b0#32 2, .fetch 0x00b2#32 2,
          .jalr 0x0028#32])
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x00ac#32 : BitVec 32).zeroExtend 64)⟩, []⟩ := by
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  dsimp only [RegFile.get] at hra
  subst hra
  change Eventually _ _ (⟨⟨_, 0x00ac⟩, []⟩ : MachineStateCT 32)
  kstep_bct ⟨.LUI .x27 (.int64 14338)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 14338) <<< 12) =
    0x03802000#32 by decide]
  change Eventually _ _ (⟨⟨_, 0x00b0⟩, [.fetch 0x00ac#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x27 .x27 (.int64 1)⟩
  rw [show (0x03802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = mldsaQInv32 by
    decide]
  change Eventually _ _ (⟨⟨_, 0x00b2⟩, [.fetch 0x00ac#32 4, .fetch 0x00b0#32 2]⟩ :
    MachineStateCT 32)
  kstep_bct ⟨.JALR .x0 .ra (.int64 0)⟩
  split
  · exact .done _ ⟨by dsimp only; decide, rfl, by
      rw [show (0x0028#32 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = 0x0028#32 by
        decide]; rfl⟩
  · rename_i hne
    exact absurd (by decide) hne

private theorem w6P0_disp1_ev (rf : RegFile 32) (op : BitVec 4) (hOp : 9 ≤ op.toNat)
    (ha0 : rf.get .a0 = op.zeroExtend 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Disp1Subr 0x003c#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((0x0058#32 : BitVec 32).zeroExtend 64) ∧
        st.ms.data.regs = rf.set .a0 (op.zeroExtend 32 - 7#32) ∧
        st.leak = [] ++ [.fetch 0x003c#32 2, .fetch 0x003e#32 2, .branch false,
          .fetch 0x0040#32 2, .fetch 0x0042#32 2, .branch false,
          .fetch 0x0044#32 2, .fetch 0x0046#32 2, .branch false,
          .fetch 0x0048#32 2, .fetch 0x004a#32 2, .branch false,
          .fetch 0x004c#32 2, .fetch 0x004e#32 2, .branch false,
          .fetch 0x0050#32 2, .fetch 0x0052#32 2, .branch false,
          .fetch 0x0054#32 4])
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x003c#32 : BitVec 32).zeroExtend 64)⟩, []⟩ := by
  have hm1 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by decide
  have hSetSet : ∀ (r : RegFile 32) (u v : BitVec 32), (r.set .a0 u).set .a0 v = r.set .a0 v :=
    fun r _ _ => by cases r; rfl
  let disps : List Int64 := [38, 36, 34, 32, 30, 138]
  refine step_caddi_a0_m1_cbeqz_chain hOp disps 0x003c#32 0 [] _ (by decide)
    (fun i hi => by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
        exact ⟨by decide, by
          simp only [disps, List.getElem_cons_zero, List.getElem_cons_succ]; decide⟩)
    (by simpa [RegFile.get] using ha0) ?_
  rw [show Int64.ofBitVec ((0x003c#32 + BitVec.ofNat 32 (4 * disps.length)).zeroExtend 64) = 0x0054
    by decide]
  refine byteStepCT_fetch_step (sz := 4) (ins := ⟨.ADDI .a0 .a0 (.int64 (-1))⟩) (by decide) ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
    ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc,
    Config.bits, Xlen.bits, Kraken.Effects.All]
  rw [show (rf.set .a0 (op.zeroExtend 32 - BitVec.ofNat 32 (0 + disps.length))).X10 =
      op.zeroExtend 32 - BitVec.ofNat 32 6 from rfl, hm1, w6Poly_step_add, hSetSet]
  exact .done _ ⟨by dsimp only; decide, rfl, by
    dsimp only [w6PolyDispLeak, disps]
    rw [show BitVec.setWidth 32 (Int64.toBitVec 84) = 0x0054#32 by decide]; rfl⟩

private theorem w6P0_disp2_ev (rf : RegFile 32) (op : BitVec 4) (hOp : 9 ≤ op.toNat)
    (ha0 : rf.get .a0 = op.zeroExtend 32 - 7#32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0Disp2Subr 0x005c#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((0x00c4#32 : BitVec 32).zeroExtend 64) ∧
        (st.ms.data.regs.get .sp = rf.get .sp ∧
         st.ms.data.regs.get .x26 = rf.get .x26 ∧ st.ms.data.regs.get .x27 = rf.get .x27) ∧
        st.leak = [] ++ [.fetch 0x005c#32 2, .fetch 0x005e#32 2, .branch false,
          .fetch 0x0060#32 2, .jump])
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x005c#32 : BitVec 32).zeroExtend 64)⟩, []⟩ := by
  have hne : rf.X10 + 0xffffffff#32 ≠ 0#32 := by
    rw [show rf.X10 = op.zeroExtend 32 - BitVec.ofNat 32 7 from ha0, w6Poly_step_add]
    exact w6Poly_sub_ne hOp (by decide) (by decide)
  refine step_caddi_a0_m1_cbeqz_nt (pc1 := 0x005e#32) (pc2 := 0x0060#32) (disp := 106)
    (by decide) (by decide) (by decide) (by decide) hne ?_
  rw [show Int64.ofBitVec ((0x0060#32 : BitVec 32).zeroExtend 64) = 0x0060 by decide]
  refine byteStepCT_fetch_step (sz := 2) (ins := ⟨.JAL .x0 (.int64 100)⟩) (by decide) ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc,
    Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All]
  split
  · exact .done _ ⟨by dsimp only; decide,
      ⟨by dsimp only; rw [RegFile.set_x0]; exact RegFile.get_set_of_ne rf (by decide) _,
       by dsimp only; rw [RegFile.set_x0]; exact RegFile.get_set_of_ne rf (by decide) _,
       by dsimp only; rw [RegFile.set_x0]; exact RegFile.get_set_of_ne rf (by decide) _⟩,
      by dsimp only; rw [show BitVec.setWidth 32 (Int64.toBitVec 96) = 0x0060#32 by decide]; rfl⟩
  · rename_i hne
    exact absurd (by decide) hne

/-! ## 2. `w6_p0` Phase 1 (Boot → Echo → `evSet ev2` → `wait_f2` Setup) & Phase 2 (Resume → Halt) -/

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
  obtain ⟨cA, shA, ksA, hIoA, hrelA, hcApc, hRegA, hImA⟩ :=
    w6Poly_start_coreIoExec (cid := 2) (role := .p0) (.inl ⟨rfl, rfl⟩) c₀ sh₀
      k0 k1 k2 k3 k4 k5 k6 k7 hReady hIm
  -- Step 8: 0x001c `addi x8, x18, 0` (fifoPop 2 cmd)
  have hFA : (shA.fifos.get 2).entries = cmd :: rest := by
    simpa [applyBioIoOps] using
      ((congrArg (fun f : Vec4 BioFifo => (f.get 2).entries) hIoA.comm_eq.1).trans hFifo)
  have hIoPop := coreIoExec_fifoPop (cid := 2) (c := cA) (sh := shA) (fid := 2) (rd := .s0) k8
    hrelA.notTrapped hrelA.noPending
    (decode_imem0_eq (widx := 7) (w := 0x00090413#32) hImA.1 hcApc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide) (by decide) hFA
  dsimp only at hIoPop
  let cB : BioCoreState :=
    { cA with pc := ((cA.pc &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32,
              regs := cA.regs.set .s0 cmd }
  let shB : BioSharedState := { shA with fifos := shA.fifos.set 2 (shA.fifos.get 2).pop.2 }
  have hcBpc : cB.pc = 0x0020#32 := by simp [cB, hcApc]
  -- Step 9: 0x0020 `c.mv x18, x8` (fifoPush 2 cmd)
  have hFifoB : (shB.fifos.get 2).entries = rest := by
    simp only [shB, Vec4.get_set_same]
    exact fifo_pop_entries hFA
  have hWrB : (shB.fifos.get 2).writable = true := by
    simp only [BioFifo.writable, bioFifoDepth, hFifoB, decide_eq_true_eq]
    omega
  have hIoPush := coreIoExec_cmv_fifoPush_1bio (cid := 2) (c := cB) (sh := shB) (fid := 2)
    (rs := .s0) k9 hrelA.notTrapped hrelA.noPending
    (decode_imem0_eq (widx := 8) (w := 0x47118922#32) (sh := shB) hImA.1 hcBpc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide) hWrB
  dsimp only at hIoPush
  have hs0B : cB.regs.get .s0 = cmd :=
    BioRegs.get_set_same (r := .s0) cA.regs (by decide) (by decide) _
  let cC : BioCoreState :=
    { cB with pc := ((cB.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 }
  let shC : BioSharedState :=
    { shB with fifos := shB.fifos.set 2 ((shB.fifos.get 2).push (cB.regs.get .s0)) }
  have hcCpc : cC.pc = 0x0022#32 := by simp [cC, hcBpc]
  -- Step 10: 0x0022 `c.li x14, 4`
  obtain ⟨cD, shD, ksD, hIoD, hrelD, hcDpc, hregD, hoffD⟩ :=
    run_subr_empty (cid := 2) (img := w6_p0) (c₀ := cC) (sh₀ := shC)
      (P := fun ms => ms.data.regs = cC.toScratchRegFile.set .a4 4#32)
      (subImageAt_of_checkBio (img := w6_p0) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelA.notTrapped hrelA.noPending hcCpc (by decide)
      (bioCodeMatchesImage_of_coreIoExec_imemEq hrelA.codeEq (hIoPop.trans hIoPush) rfl)
      (w6Poly_ev_a4_4 (subr := w6P0Li4Subr) (base := 0x0022#32) (sz := 2) (by decide)
        cC.toScratchRegFile)
  have hImD : BioFullImemLoaded w6_p0 (shD.imems.get 2) := fullImemLoaded_of_hoff_empty hImA hoffD
  -- Step 11: 0x0024 `c.mv x28, x14` (evSet 4#24)
  have hIoEvS := coreIoExec_cmv_evSet (cid := 2) (c := cD) (sh := shD) (rs := .a4) k11
    hrelD.notTrapped hrelD.noPending
    (decode_imem0_eq (widx := 9) (w := 0x289d8e3a#32) hImD.1 hcDpc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide)
  dsimp only at hIoEvS
  have ha4D : cD.regs.get .a4 = 4#32 := by
    rw [← hrelD.regsEq .a4 (by decide), hregD]
    rfl
  let cE : BioCoreState :=
    { cD with pc := ((cD.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 }
  let shE : BioSharedState :=
    { shD with eventBits := shD.eventBits ||| (cD.regs.get .a4).extractLsb' 0 24 }
  have hcEpc : cE.pc = 0x0026#32 := by simp [cE, hcDpc]
  -- Step 12: 0x0026 `c.jal 0x009c`
  obtain ⟨cF, shF, ksF, hIoF, hrelF, hcFpc, hregF, hoffF⟩ :=
    run_subr_empty (cid := 2) (img := w6_p0) (c₀ := cE) (sh₀ := shE)
      (P := fun ms => ms.data.regs = cE.toScratchRegFile.set .ra 0x0028#32)
      (subImageAt_of_checkBio (img := w6_p0) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelD.notTrapped hrelD.noPending hcEpc (by decide)
      (bioCodeMatchesImage_of_coreIoExec_imemEq hrelD.codeEq hIoEvS rfl)
      (w6P0_jalWait_ev cE.toScratchRegFile)
  -- Steps 13-15: 0x009c..0x00a8 `nop; nop; lui x14, 0x10000`
  obtain ⟨cG, shG, ksG, hIoG, hrelG, hcGpc, hregG, hoffG⟩ :=
    run_subr_empty (cid := 2) (img := w6_p0) (c₀ := cF) (sh₀ := shF)
      (P := fun ms => ms.data.regs = cF.toScratchRegFile.set .a4 0x10000000#32)
      (subImageAt_of_checkBio (img := w6_p0) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelF.notTrapped hrelF.noPending hcFpc (by decide) hrelF.codeEq
      (w6P0_wait1_ev cF.toScratchRegFile)
  have hImG : BioFullImemLoaded w6_p0 (shG.imems.get 2) :=
    fullImemLoaded_of_hoff_empty (fullImemLoaded_of_hoff_empty hImD hoffF) hoffG
  -- Step 16: 0x00a8 `c.mv x27, x14` (eventMask := 0x10000000)
  have hIoEvM := coreIoExec_cmv_setEvMask (cid := 2) (c := cG) (sh := shG) (rs := .a4) k16
    hrelG.notTrapped hrelG.noPending
    (decode_imem0_eq (widx := 42) (w := 0x877a8dba#32) hImG.1 hcGpc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide)
  dsimp only at hIoEvM
  have hIoAll := (((((((hIoA.trans hIoPop).trans hIoPush).trans
    (hIoD [k10] rfl)).trans hIoEvS).trans (hIoF [k12] rfl)).trans
    (hIoG [k13, k14, k15] rfl)).trans hIoEvM)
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
  have hcm := hIoAll.comm_eq
  dsimp only [applyBioIoOps, List.foldl, applyBioIoOp] at hcm
  have hFifoFinal : (shG.fifos.get 2).entries = rest ++ [cmd] := by
    rw [hcm.1, Vec4.get_set_same, Vec4.get_set_same]
    have hpop : (sh₀.fifos.get 2).pop.2.entries = rest := fifo_pop_entries hFifo
    simp only [BioFifo.push, BioFifo.writable, bioFifoDepth, hpop,
      decide_eq_true (by omega : rest.length < 9), ↓reduceIte]
  refine ⟨{ cG with pc := ((cG.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32,
                    eventMask := cG.regs.get .a4 }, shG, hIoAll, hrelG.notTrapped, hrelG.noPending,
    by simp [hcGpc], ?_, ?_, ?_, ?_, ?_, hFifoFinal, hcm.2.1, hcm.2.2.1, hImG⟩
  · rw [rel_reg_pres hrelG hregG (by decide) (by decide),
      rel_reg_pres hrelF hregF (by decide) (by decide), show cE.regs = cD.regs from rfl,
      rel_reg_pres hrelD hregD (by decide) (by decide), show cC.regs = cB.regs from rfl,
      BioRegs.get_set_of_ne (r₁ := .s0) (r₂ := .sp) cA.regs (by decide) _,
      ← hrelA.regsEq .sp (by decide), hRegA]; rfl
  · rw [rel_reg_pres hrelG hregG (by decide) (by decide), ← hrelF.regsEq .ra (by decide), hregF]
    rfl
  · rw [rel_reg_pres hrelG hregG (by decide) (by decide),
      rel_reg_pres hrelF hregF (by decide) (by decide), show cE.regs = cD.regs from rfl,
      rel_reg_pres hrelD hregD (by decide) (by decide), show cC.regs = cB.regs from rfl, hs0B]
  · rw [rel_x26_pres hrelG hregG (by decide), rel_x26_pres hrelF hregF (by decide),
      show cE.gpioMask = cD.gpioMask from rfl, rel_x26_pres hrelD hregD (by decide),
      show cC.gpioMask = cA.gpioMask from rfl, ← hrelA.x26Eq, hRegA]; rfl
  · rw [← hrelG.regsEq .a4 (by decide), hregG]
    rfl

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
  have hIoEvW := coreIoExec_cmv_evWait (cid := 2) (c := c₀) (sh := sh₀) (rd := .a4) k0
    hnt hnp
    (decode_imem2_eq (widx := 42) (w0 := 0x877a8dba#32) (w1 := 0x03802db7#32) hIm.1 hpc
      (by decide) (by decide +kernel) (by decide +kernel) rfl)
    (by decide) rfl (by decide) (by decide) (Or.inr (hx27 ▸ hEvReady))
  dsimp only at hIoEvW
  let cA : BioCoreState :=
    { c₀ with pc := ((c₀.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32,
              regs := c₀.regs.set .a4 sh₀.aggregatedEvents }
  have hcApc : cA.pc = 0x00ac#32 := by simp [cA, hpc]
  -- Steps 1-3: 0x00ac..0x00b4 `lui x27, 0x03802; c.addi x27, 1; c.jr ra`
  have hraA : cA.toScratchRegFile.get .ra = 0x0028#32 := by
    rw [cA.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a4) (r₂ := .ra) c₀.regs (by decide) _, hra]
  obtain ⟨cB, shB, ksB, hIoB, hrelB, hcBpc, hregB, hoffB⟩ :=
    run_subr_empty (cid := 2) (img := w6_p0) (c₀ := cA) (sh₀ := sh₀)
      (P := fun ms => ms.data.regs = cA.toScratchRegFile.set .x27 mldsaQInv32)
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hnt hnp hcApc (by decide) (mldsa1Bio_codeMatches_of_imemLoaded 2 sh₀ (.bioOnly .p0) hIm.1)
      (w6P0_wait2_ev cA.toScratchRegFile hraA)
  have hImB : BioFullImemLoaded w6_p0 (shB.imems.get 2) := fullImemLoaded_of_hoff_empty hIm hoffB
  -- Steps 4-6: 0x0028..0x0034 `andi a0, s0, 15; srli a1, s0, 4; sw a1, 4(sp)`
  have hs0B : cB.regs.get .s0 = encodeBioOnlyPolyCmd (.halt op arg) := by
    rw [rel_reg_pres hrelB hregB (by decide) (by decide),
      BioRegs.get_set_of_ne (r₁ := .a4) (r₂ := .s0) c₀.regs (by decide) _, hs0]
  have hspB : cB.regs.get .sp = 0x0bd0#32 := by
    rw [rel_reg_pres hrelB hregB (by decide) (by decide),
      BioRegs.get_set_of_ne (r₁ := .a4) (r₂ := .sp) c₀.regs (by decide) _, hsp]
  obtain ⟨cC, shC, ksC, hIoC, hrelC, hcCpc, hregC, hSlotC, hImC⟩ :=
    w6Poly_dec_coreIoExec (.inl ⟨rfl, rfl, rfl⟩) k4 k5 k6 hrelB.notTrapped hrelB.noPending hcBpc
      hrelB.codeEq hImB hs0B hspB
  -- Step 7: 0x0034 `c.mv x12, x31` (clkRead)
  have hIoClk := coreIoExec_cmv_clkRead_1bio (cid := 2) (c := cC) (sh := shC) (rd := .a2) k7
    hrelC.notTrapped hrelC.noPending
    (decode_imem0_eq (widx := 13) (w := 0xc432867e#32) hImC.1 hcCpc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide) (by decide)
  dsimp only at hIoClk
  let clkId := (BitVec.ofNat 2 2) ++ k7
  let cD : BioCoreState :=
    { cC with pc := ((cC.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32,
              regs := cC.regs.set .a2 clkId }
  have hcDpc : cD.pc = 0x0036#32 := by simp [cD, hcCpc]
  -- Step 8: 0x0036 `c.swsp x12, 8(sp)` (writes clkId to 0x0bd8)
  obtain ⟨hrelD, hlocD⟩ := mkRelWords (cid := 2) (c := cD) (sh := shC) (addr := 0x0bd8#32) (n := 1)
    hrelC.notTrapped hrelC.noPending (by rw [hcDpc]; decide) hrelC.codeEq
    (by decide) (by decide) (by rw [bioImageTextBytes_size_eq]; decide)
  rw [hcDpc, show Int64.ofBitVec ((0x0036#32 : BitVec 32).zeroExtend 64) = 0x36 by decide] at hrelD
  let old8 := bioReadWord32 2 shC 0x0bd8#32
  have hRbw8 : readBioWords 2 shC 0x0bd8#32 1 = [old8] := rfl
  rw [hRbw8] at hrelD hlocD
  have hspD : cD.toScratchRegFile.get .sp = 0x0bd0#32 := by
    rw [cD.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a2) (r₂ := .sp) cC.regs (by decide) _,
      ← hrelC.regsEq .sp (by decide), hregC,
      show ((cB.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32)).get .sp =
        cB.toScratchRegFile.get .sp from rfl,
      cB.toScratchRegFile_get_lt16 (by decide), hspB]
  have hEvSwClk : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P0SwClkSubr 0x0036#32)
      (fun st => st.ms.pc = 0x38 ∧ st.ms.data.regs = cD.toScratchRegFile ∧
        st.leak = [] ++ [.fetch 0x0036#32 2, .store 0x0bd8#32 .W32])
      ⟨⟨⟨cD.toScratchRegFile, (words32ToBytes [old8]).At 0x0bd8#32, {}⟩, 0x36⟩, []⟩ := by
    have hmem0 : (words32ToBytes [old8]).At 0x0bd8#32 =⋆
        Eq ((UInt32.ofBitVec old8).At 0x0bd8#32) ⋆ Std.ExtHashMap.emp := by
      rw [words32ToBytes_singleton_at]
      exact mem_sep_emp _
    refine byteStepCT_fetch_step (sz := 2) (ins := ⟨.SW .a2 ⟨.sp, .int64 8⟩⟩) (by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MemExpr.eval, RegFile.get,
      ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc, Config.bits,
      Xlen.bits, Kraken.Effects.All]
    rw [show cD.toScratchRegFile.X2 = 0x0bd0#32 from hspD,
      show (0x0bd0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 8) = 0x0bd8#32 by decide]
    refine store_all_u32_sep_cont (old := UInt32.ofBitVec old8) hmem0 (by decide) fun _ _ => ?_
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
      (by have := bioImageTextWords_length_le w6_p0
          have : regionsHwCount w6_p0.textRegions ≤ 1220 := by decide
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
      simp only [BitVec.toNat_add, hbase, BitVec.toNat_ofNat] at htn; omega).trans hSlotC
  -- Step 9: 0x0038 `beq a0, x0, 248` (not taken)
  have ha0E : cE.regs.get .a0 = op.zeroExtend 32 := by
    rw [← hrelE.regsEq .a0 (by decide), hregE, cD.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .a2) (r₂ := .a0) cC.regs (by decide) _,
      ← hrelC.regsEq .a0 (by decide), hregC]; rfl
  have hIoBeq1 := coreIoExec_beq_x0_not_taken (cid := 2) (c := cE) (sh := shE) k9
    hrelE.notTrapped hrelE.noPending
    (decode_imem0_eq (widx := 14) (w := 0x0e050c63#32) hImE.1 hcEpc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide) (ha0E.symm ▸ w6Poly_op_ne_zero hOp)
  dsimp only at hIoBeq1
  let cF : BioCoreState :=
    { cE with pc := ((cE.pc &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 }
  have hcFpc : cF.pc = 0x003c#32 := by simp [cF, hcEpc]
  -- Steps 10-22: 0x003c..0x0058 dispatch cascade part 1 (13 steps)
  have ha0F : cF.toScratchRegFile.get .a0 = op.zeroExtend 32 := by
    rw [cF.toScratchRegFile_get_lt16 (by decide)]
    exact ha0E
  obtain ⟨cG, shG, ksG, hIoG, hrelG, hcGpc, hregG, hoffG⟩ :=
    run_subr_empty (cid := 2) (img := w6_p0) (c₀ := cF) (sh₀ := shE)
      (P := fun ms => ms.data.regs = cF.toScratchRegFile.set .a0 (op.zeroExtend 32 - 7#32))
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelE.notTrapped hrelE.noPending hcFpc (by decide) hrelE.codeEq
      (w6P0_disp1_ev cF.toScratchRegFile op hOp ha0F)
  have hImG : BioFullImemLoaded w6_p0 (shG.imems.get 2) := fullImemLoaded_of_hoff_empty hImE hoffG
  -- Step 23: 0x0058 `beq a0, x0, 152` (not taken)
  have ha0G : cG.regs.get .a0 = op.zeroExtend 32 - 7#32 := by
    rw [← hrelG.regsEq .a0 (by decide), hregG]
    rfl
  have hIoBeq2 := coreIoExec_beq_x0_not_taken (cid := 2) (c := cG) (sh := shG) k23
    hrelG.notTrapped hrelG.noPending
    (decode_imem0_eq (widx := 22) (w := 0x08050c63#32) hImG.1 hcGpc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide) (ha0G.symm ▸ w6Poly_sub_ne hOp (by decide) (by decide))
  dsimp only at hIoBeq2
  let cH : BioCoreState :=
    { cG with pc := ((cG.pc &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 }
  have hcHpc : cH.pc = 0x005c#32 := by simp [cH, hcGpc]
  -- Steps 24-26: 0x005c..0x0062 dispatch cascade part 2 -> `c.j 0x00c4`
  have ha0H : cH.toScratchRegFile.get .a0 = op.zeroExtend 32 - 7#32 := by
    rw [cH.toScratchRegFile_get_lt16 (by decide)]
    exact ha0G
  obtain ⟨cI, shI, ksI, hIoI, hrelI, hcIpc, hPostI, hoffI⟩ :=
    run_subr_empty (cid := 2) (img := w6_p0) (c₀ := cH) (sh₀ := shG)
      (P := fun ms => ms.data.regs.get .sp = cH.toScratchRegFile.get .sp ∧
        ms.data.regs.get .x26 = cH.toScratchRegFile.get .x26 ∧
        ms.data.regs.get .x27 = cH.toScratchRegFile.get .x27)
      (subImageAt_of_checkBio (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelG.notTrapped hrelG.noPending hcHpc (by decide) hrelG.codeEq
      (w6P0_disp2_ev cH.toScratchRegFile op hOp ha0H)
  have hImI : BioFullImemLoaded w6_p0 (shI.imems.get 2) := fullImemLoaded_of_hoff_empty hImG hoffI
  have hSlotI : (shI.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 :=
    ((hoffI.2.1 (BitVec.ofNat 10 0x2f5) fun _ _ h => by simp at h).trans
      (hoffG.2.1 (BitVec.ofNat 10 0x2f5) fun _ _ h => by simp at h)).trans hSlotE
  -- Step 27: 0x00c4 `.word 0` halt trap
  have hIoHalt := coreIoExec_halt_trap (cid := 2) (c := cI) (sh := shI) k27
    hrelI.notTrapped hrelI.noPending
    (decode_imem0_halt (widx := 49) hImI.1 hcIpc (by decide) (by decide +kernel))
  have hIoAll := (((((((((hIoEvW.trans (hIoB [k1, k2, k3] rfl)).trans hIoC).trans hIoClk).trans
    (hIoE [k8] rfl)).trans hIoBeq1).trans
    (hIoG [k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22] rfl)).trans
    hIoBeq2).trans (hIoI [k24, k25, k26] rfl)).trans hIoHalt)
  have hPcs :
      [c₀.pc] ++ fetchPcsOfLeak [.fetch 0x00ac#32 4, .fetch 0x00b0#32 2, .fetch 0x00b2#32 2,
        .jalr 0x0028#32] ++ [0x0028#32, 0x0028#32 + 4#32, 0x0028#32 + 8#32] ++ [cC.pc] ++
      fetchPcsOfLeak [.fetch 0x0036#32 2, .store 0x0bd8#32 .W32] ++ [cE.pc] ++
      fetchPcsOfLeak [.fetch 0x003c#32 2, .fetch 0x003e#32 2, .branch false,
        .fetch 0x0040#32 2, .fetch 0x0042#32 2, .branch false,
        .fetch 0x0044#32 2, .fetch 0x0046#32 2, .branch false,
        .fetch 0x0048#32 2, .fetch 0x004a#32 2, .branch false,
        .fetch 0x004c#32 2, .fetch 0x004e#32 2, .branch false,
        .fetch 0x0050#32 2, .fetch 0x0052#32 2, .branch false, .fetch 0x0054#32 4] ++ [cG.pc] ++
      fetchPcsOfLeak [.fetch 0x005c#32 2, .fetch 0x005e#32 2, .branch false,
        .fetch 0x0060#32 2, .jump] ++ [cI.pc] = w6P0Phase2Pcs := by
    simp [fetchPcsOfLeak, w6P0Phase2Pcs, hpc, hcCpc, hcEpc, hcGpc, hcIpc]
  have hOps : (((((((([BioIoOp.evWait c₀.eventMask sh₀.aggregatedEvents] ++ []) ++ []) ++
      [BioIoOp.clkRead ((BitVec.ofNat 2 (2 : CoreId).val) ++ k7)]) ++ []) ++ []) ++ []) ++ []) ++
      []) ++ [.halt] =
      [.evWait 0x10000000#32 sh₀.aggregatedEvents, .clkRead clkId, .halt] := by
        rw [hx27]
        rfl
  rw [hPcs, hOps] at hIoAll
  refine ⟨{ cI with trapped := true }, shI, clkId, hIoAll, rfl, hcIpc, ?_, ?_, ?_, hSlotI, hImI⟩
  · rw [← hrelI.regsEq .sp (by decide), hPostI.1, cH.toScratchRegFile_get_lt16 (by decide),
      show cH.regs = cG.regs from rfl, rel_reg_pres hrelG hregG (by decide) (by decide),
      show cF.regs = cE.regs from rfl, ← hrelE.regsEq .sp (by decide), hregE, hspD]
  · rw [← hrelI.x26Eq, hPostI.2.1, cH.toScratchRegFile_get_x26,
      show cH.gpioMask = cG.gpioMask from rfl, rel_x26_pres hrelG hregG (by decide),
      show cF.gpioMask = cE.gpioMask from rfl, ← hrelE.x26Eq, hregE,
      cD.toScratchRegFile_get_x26, show cD.gpioMask = cC.gpioMask from rfl, ← hrelC.x26Eq, hregC,
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      cB.toScratchRegFile_get_x26, rel_x26_pres hrelB hregB (by decide),
      show cA.gpioMask = c₀.gpioMask from rfl, hx26]
  · rw [← hrelI.x27Eq, hPostI.2.2, cH.toScratchRegFile_get_x27,
      show cH.eventMask = cG.eventMask from rfl, rel_x27_pres hrelG hregG (by decide),
      show cF.eventMask = cE.eventMask from rfl, ← hrelE.x27Eq, hregE,
      cD.toScratchRegFile_get_x27, show cD.eventMask = cC.eventMask from rfl, ← hrelC.x27Eq, hregC,
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      cB.toScratchRegFile_get_x27, ← hrelB.x27Eq, hregB]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
