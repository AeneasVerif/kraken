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

Machine-code verification of `w6_p1` (Core 3, awaits & clears `ev2`, pops echoed command from
FIFO2 `x18`) for ANY halt command `encodeBioOnlyPolyCmd (.halt op arg)` (`9 ≤ op.toNat`):
full 38-step `_start → setEvMask(ev2) → evWait(ev2) → evClr(ev2) → restore x27 → pop(x18) →
decode → sw arg, 4(sp) → 9-way halt dispatch → .Lcmd_halt` at `0x0090`, preserving
`BioFullImemLoaded w6_p1`!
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
abbrev w6P1DecSubr : ByteArray := w6PolyDecSubr
def w6P1DispSubr : ByteArray :=
  ByteArray.mk #[0x7d, 0x15, 0x0d, 0xc1, 0x7d, 0x15, 0x05, 0xc1, 0x7d, 0x15, 0x19, 0xcd,
                 0x7d, 0x15, 0x11, 0xcd, 0x7d, 0x15, 0x09, 0xcd, 0x7d, 0x15, 0x29, 0xc1,
                 0x7d, 0x15, 0x29, 0xc9, 0x7d, 0x15, 0x1d, 0xc9, 0x05, 0xa8]

/-- Exact 38-step secret-independent PC trace for `w6_p1` (Core 3) boot → `evWait ev2` →
`evClr ev2` → restore `x27` → `fifoPop 2` → decode → 9-way halt dispatch → trap at `0x0090`. -/
def w6P1BootHaltPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0014#32, 0x0018#32, 0x001a#32,
    0x001c#32, 0x0020#32, 0x0022#32, 0x0024#32, 0x0026#32, 0x0028#32, 0x002c#32, 0x002e#32,
    0x0030#32, 0x0034#32, 0x0038#32, 0x003c#32,
    0x0040#32, 0x0042#32, 0x0044#32, 0x0046#32, 0x0048#32, 0x004a#32, 0x004c#32, 0x004e#32,
    0x0050#32, 0x0052#32, 0x0054#32, 0x0056#32, 0x0058#32, 0x005a#32, 0x005c#32, 0x005e#32,
    0x0060#32, 0x0090#32 ]

private theorem w6P1_restX27_ev (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P1RestX27Subr 0x0028#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((0x002e#32 : BitVec 32).zeroExtend 64) ∧
        st.ms.data.regs = rf.set .x27 mldsaQInv32 ∧
        st.leak = [] ++ [.fetch 0x0028#32 4, .fetch 0x002c#32 2])
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x0028#32 : BitVec 32).zeroExtend 64)⟩, []⟩ := by
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  change Eventually _ _ (⟨⟨_, 0x0028⟩, []⟩ : MachineStateCT 32)
  kstep_bct ⟨.LUI .x27 (.int64 14338)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 14338) <<< 12) =
    0x03802000#32 by decide]
  change Eventually _ _ (⟨⟨_, 0x002c⟩, [.fetch 0x0028#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x27 .x27 (.int64 1)⟩
  rw [show (0x03802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = mldsaQInv32 by
    decide]
  exact .done _ ⟨by dsimp only; decide, rfl, rfl⟩

private theorem w6P1_disp_ev (rf : RegFile 32) (op : BitVec 4) (hOp : 9 ≤ op.toNat)
    (ha0 : rf.get .a0 = op.zeroExtend 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6P1DispSubr 0x0040#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((0x0090#32 : BitVec 32).zeroExtend 64) ∧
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
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec ((0x0040#32 : BitVec 32).zeroExtend 64)⟩, []⟩ := by
  let disps : List Int64 := [34, 32, 30, 28, 26, 66, 82, 54]
  refine step_caddi_a0_m1_cbeqz_chain hOp disps 0x0040#32 0 [] _ (by decide)
    (fun i hi => by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        exact ⟨by decide, by
          simp only [disps, List.getElem_cons_zero, List.getElem_cons_succ]; decide⟩)
    (by simpa [RegFile.get] using ha0) ?_
  rw [show Int64.ofBitVec ((0x0040#32 + BitVec.ofNat 32 (4 * disps.length)).zeroExtend 64) = 0x0060
    by decide]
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
    dsimp only [w6PolyDispLeak, disps]
    rw [show BitVec.setWidth 32 (Int64.toBitVec 96) = 0x0060#32 by decide]
    rfl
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
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hclks
  let cmd := encodeBioOnlyPolyCmd (.halt op arg)
  obtain ⟨cA, shA, ksA, hIoA, hrelA, hcApc, hRegA, hImA⟩ :=
    w6Poly_start_coreIoExec (cid := 3) (role := .p1) (.inr ⟨rfl, rfl⟩) c₀ sh₀
      k0 k1 k2 k3 k4 k5 k6 k7 hReady hIm
  -- Step 8: 0x001c `addi a4, x0, 4`
  obtain ⟨cB, shB, ksB, hIoB, hrelB, hcBpc, hregB, hoffB⟩ :=
    run_subr_empty (cid := 3) (img := w6_p1) (c₀ := cA) (sh₀ := shA)
      (P := fun ms => ms.data.regs = cA.toScratchRegFile.set .a4 4#32)
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelA.notTrapped hrelA.noPending hcApc (by decide) hrelA.codeEq
      (w6Poly_ev_a4_4 (subr := w6P1Addi4Subr) (base := 0x001c#32) (sz := 4) (by decide)
        cA.toScratchRegFile)
  have hImB : BioFullImemLoaded w6_p1 (shB.imems.get 3) := fullImemLoaded_of_hoff_empty hImA hoffB
  -- Step 9: 0x0020 `c.mv x27, a4` (setEvMask := 4)
  have hIoEvM := coreIoExec_cmv_setEvMask (cid := 3) (c := cB) (sh := shB) (rs := .a4) k9
    hrelB.notTrapped hrelB.noPending
    (decode_imem0_eq (widx := 8) (w := 0x877a8dba#32) hImB.1 hcBpc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide)
  dsimp only at hIoEvM
  have ha4B : cB.regs.get .a4 = 4#32 := by
    rw [← hrelB.regsEq .a4 (by decide), hregB]
    rfl
  let cC : BioCoreState :=
    { cB with pc := ((cB.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32,
              eventMask := cB.regs.get .a4 }
  have hcCpc : cC.pc = 0x0022#32 := by simp [cC, hcBpc]
  -- Step 10: 0x0022 `c.mv a4, x30` (evWait 4)
  have hAggB : shB.aggregatedEvents = sh₀.aggregatedEvents := by
    have h1 := (hIoA.trans (hIoB [k8] rfl)).comm_eq
    simp only [applyBioIoOps, List.append_nil, List.foldl] at h1
    unfold BioSharedState.aggregatedEvents
    rw [h1.1, h1.2.1, h1.2.2.1]
  have hIoEvW := coreIoExec_cmv_evWait (cid := 3) (c := cC) (sh := shB) (rd := .a4) k10
    hrelB.notTrapped hrelB.noPending
    (decode_imem2_eq (widx := 8) (w0 := 0x877a8dba#32) (w1 := 0x8eba4711#32) hImB.1 hcCpc
      (by decide) (by decide +kernel) (by decide +kernel) rfl)
    (by decide) rfl (by decide) (by decide) (Or.inr (by simp only [cC, ha4B, hAggB]; exact hEv2))
  dsimp only at hIoEvW
  let cD : BioCoreState :=
    { cC with pc := ((cC.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32,
              regs := cC.regs.set .a4 shB.aggregatedEvents }
  have hcDpc : cD.pc = 0x0024#32 := by simp [cD, hcCpc]
  -- Step 11: 0x0024 `c.li a4, 4`
  obtain ⟨cE, shE, ksE, hIoE, hrelE, hcEpc, hregE, hoffE⟩ :=
    run_subr_empty (cid := 3) (img := w6_p1) (c₀ := cD) (sh₀ := shB)
      (P := fun ms => ms.data.regs = cD.toScratchRegFile.set .a4 4#32)
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelB.notTrapped hrelB.noPending hcDpc (by decide) hrelB.codeEq
      (w6Poly_ev_a4_4 (subr := w6P1Li4Subr) (base := 0x0024#32) (sz := 2) (by decide)
        cD.toScratchRegFile)
  have hImE : BioFullImemLoaded w6_p1 (shE.imems.get 3) := fullImemLoaded_of_hoff_empty hImB hoffE
  -- Step 12: 0x0026 `c.mv x29, a4` (evClr 4#24)
  have hIoEvC := coreIoExec_cmv_evClr (cid := 3) (c := cE) (sh := shE) (rs := .a4) k12
    hrelE.notTrapped hrelE.noPending
    (decode_imem2_eq (widx := 9) (w0 := 0x8eba4711#32) (w1 := 0x03802db7#32) hImE.1 hcEpc
      (by decide) (by decide +kernel) (by decide +kernel) rfl)
    (by decide) rfl (by decide)
  dsimp only at hIoEvC
  have ha4E : cE.regs.get .a4 = 4#32 := by
    rw [← hrelE.regsEq .a4 (by decide), hregE]
    rfl
  let cF : BioCoreState :=
    { cE with pc := ((cE.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 }
  let shF : BioSharedState :=
    { shE with eventBits := shE.eventBits &&& ~~~((cE.regs.get .a4).extractLsb' 0 24) }
  have hcFpc : cF.pc = 0x0028#32 := by simp [cF, hcEpc]
  -- Steps 13-14: 0x0028..0x002e `lui x27, 0x03802; c.addi x27, 1`
  obtain ⟨cG, shG, ksG, hIoG, hrelG, hcGpc, hregG, hoffG⟩ :=
    run_subr_empty (cid := 3) (img := w6_p1) (c₀ := cF) (sh₀ := shF)
      (P := fun ms => ms.data.regs = cF.toScratchRegFile.set .x27 mldsaQInv32)
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelE.notTrapped hrelE.noPending hcFpc (by decide)
      (bioCodeMatchesImage_of_coreIoExec_imemEq hrelE.codeEq hIoEvC rfl)
      (w6P1_restX27_ev cF.toScratchRegFile)
  have hImG : BioFullImemLoaded w6_p1 (shG.imems.get 3) := fullImemLoaded_of_hoff_empty hImE hoffG
  -- Step 15: 0x002e `c.mv s0, x18` (fifoPop 2 cmd)
  have hPreG := (((((hIoA.trans (hIoB [k8] rfl)).trans hIoEvM).trans hIoEvW).trans
    (hIoE [k11] rfl)).trans hIoEvC).trans (hIoG [k13, k14] rfl)
  have hFG : (shG.fifos.get 2).entries = cmd :: rest := by
    have h1 := hPreG.comm_eq.1
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp] at h1
    rw [h1]
    exact hFifo
  have hIoPop := coreIoExec_cmv_fifoPop_1bio (cid := 3) (c := cG) (sh := shG) (fid := 2) (rd := .s0)
    k15 hrelG.notTrapped hrelG.noPending
    (decode_imem2_eq (widx := 11) (w0 := 0x844a0d85#32) (w1 := 0x00f47513#32) hImG.1 hcGpc
      (by decide) (by decide +kernel) (by decide +kernel) rfl)
    (by decide) rfl (by decide) (by decide) hFG
  dsimp only at hIoPop
  let cH : BioCoreState :=
    { cG with pc := ((cG.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32,
              regs := cG.regs.set .s0 cmd }
  let shH : BioSharedState := { shG with fifos := shG.fifos.set 2 (shG.fifos.get 2).pop.2 }
  have hcHpc : cH.pc = 0x0030#32 := by simp [cH, hcGpc]
  -- Steps 16-18: 0x0030..0x003c `andi a0, s0, 15; srli a1, s0, 4; sw a1, 4(sp)`
  have hSpG : cG.regs.get .sp = 0x0bd0#32 := by
    rw [rel_reg_pres hrelG hregG (by decide) (by decide), show cF.regs = cE.regs from rfl,
      rel_reg_pres hrelE hregE (by decide) (by decide),
      BioRegs.get_set_of_ne (r₁ := .a4) (r₂ := .sp) cC.regs (by decide) _,
      show cC.regs = cB.regs from rfl, rel_reg_pres hrelB hregB (by decide) (by decide),
      ← hrelA.regsEq .sp (by decide), hRegA]; rfl
  have hX26G : cG.gpioMask = mldsaQ32 := by
    rw [rel_x26_pres hrelG hregG (by decide), show cF.gpioMask = cE.gpioMask from rfl,
      rel_x26_pres hrelE hregE (by decide), show cD.gpioMask = cB.gpioMask from rfl,
      rel_x26_pres hrelB hregB (by decide), ← hrelA.x26Eq, hRegA]; rfl
  have hX27G : cG.eventMask = mldsaQInv32 := by
    rw [← hrelG.x27Eq, hregG]
    rfl
  obtain ⟨cI, shI, ksI, hIoI, hrelI, hcIpc, hregI, hSlotI, hImI⟩ :=
    w6Poly_dec_coreIoExec (c₀ := cH) (sh₀ := shH) (.inr ⟨rfl, rfl, rfl⟩) k16 k17 k18
      hrelG.notTrapped hrelG.noPending hcHpc
      (bioCodeMatchesImage_of_coreIoExec_imemEq hrelG.codeEq hIoPop rfl) hImG
      (BioRegs.get_set_same (r := .s0) cG.regs (by decide) (by decide) _)
      (by rw [BioRegs.get_set_of_ne (r₁ := .s0) (r₂ := .sp) cG.regs (by decide) _, hSpG])
  -- Step 19: 0x003c `beq a0, x0, 176` (not taken)
  have ha0I : cI.regs.get .a0 = op.zeroExtend 32 := by
    rw [← hrelI.regsEq .a0 (by decide), hregI]
    rfl
  have hIoBeq := coreIoExec_beq_x0_not_taken (cid := 3) (c := cI) (sh := shI) k19
    hrelI.notTrapped hrelI.noPending
    (decode_imem0_eq (widx := 15) (w := 0x0a050863#32) hImI.1 hcIpc (by decide)
      (by decide +kernel) rfl)
    (by decide) rfl (by decide) (ha0I.symm ▸ w6Poly_op_ne_zero hOp)
  dsimp only at hIoBeq
  let cJ : BioCoreState :=
    { cI with pc := ((cI.pc &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 }
  have hcJpc : cJ.pc = 0x0040#32 := by simp [cJ, hcIpc]
  -- Steps 20-36: 0x0040..0x0062 dispatch cascade -> `c.j 0x0090` (17 steps)
  have ha0J : cJ.toScratchRegFile.get .a0 = op.zeroExtend 32 := by
    rw [cJ.toScratchRegFile_get_lt16 (by decide)]
    exact ha0I
  obtain ⟨cK, shK, ksK, hIoK, hrelK, hcKpc, hPostK, hoffK⟩ :=
    run_subr_empty (cid := 3) (img := w6_p1) (c₀ := cJ) (sh₀ := shI)
      (P := fun ms => ms.data.regs.get .sp = cJ.toScratchRegFile.get .sp ∧
        ms.data.regs.get .x26 = cJ.toScratchRegFile.get .x26 ∧
        ms.data.regs.get .x27 = cJ.toScratchRegFile.get .x27)
      (subImageAt_of_checkBio (img := w6_p1) (by decide +kernel))
      (bioImagePureRv32eScratch_of_check (by decide) (by decide))
      hrelI.notTrapped hrelI.noPending hcJpc (by decide) hrelI.codeEq
      (w6P1_disp_ev cJ.toScratchRegFile op hOp ha0J)
  have hImK : BioFullImemLoaded w6_p1 (shK.imems.get 3) := fullImemLoaded_of_hoff_empty hImI hoffK
  have hSlotK : (shK.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 :=
    (hoffK.2.1 (BitVec.ofNat 10 0x2f5) fun _ _ h => by simp at h).trans hSlotI
  -- Step 37: 0x0090 `.word 0` halt trap
  have hIoHalt := coreIoExec_halt_trap (cid := 3) (c := cK) (sh := shK) k37
    hrelK.notTrapped hrelK.noPending
    (decode_imem0_halt (widx := 36) hImK.1 hcKpc (by decide) (by decide +kernel))
  have hIoAll := ((((hPreG.trans hIoPop).trans hIoI).trans hIoBeq).trans
    (hIoK [k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35,
      k36] rfl)).trans hIoHalt
  have hPcs :
      fetchPcsOfLeak [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
        .fetch 0x000c#32 4, .fetch 0x0010#32 4, .fetch 0x0014#32 4, .fetch 0x0018#32 2,
        .store 0x0bdc#32 .W32, .fetch 0x001a#32 2, .store 0x0be0#32 .W32] ++
      fetchPcsOfLeak [.fetch 0x001c#32 4] ++ [cB.pc] ++ [cC.pc] ++
      fetchPcsOfLeak [.fetch 0x0024#32 2] ++ [cE.pc] ++
      fetchPcsOfLeak [.fetch 0x0028#32 4, .fetch 0x002c#32 2] ++ [cG.pc] ++
      [0x0030#32, 0x0030#32 + 4#32, 0x0030#32 + 8#32] ++ [cI.pc] ++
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
      [.evWait 4#32 sh₀.aggregatedEvents, .evClr 4#24, .fifoPop 2 cmd, .halt] := by
    simp only [List.nil_append, List.cons_append, cC, ha4B, hAggB, ha4E]
    rfl
  rw [hPcs, hOps] at hIoAll
  have hcm := hIoAll.comm_eq
  dsimp only [applyBioIoOps, List.foldl, applyBioIoOp] at hcm
  have hFifoFinal : (shK.fifos.get 2).entries = rest := by
    rw [hcm.1, Vec4.get_set_same]
    exact fifo_pop_entries hFifo
  refine ⟨{ cK with trapped := true }, shK, hIoAll, rfl, hcKpc, ?_, ?_, ?_, hSlotK,
    hFifoFinal, hcm.2.1, hcm.2.2.1, hImK⟩
  · rw [← hrelK.regsEq .sp (by decide), hPostK.1, cJ.toScratchRegFile_get_lt16 (by decide),
      show cJ.regs = cI.regs from rfl, ← hrelI.regsEq .sp (by decide), hregI,
      show ((cH.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32)).get .sp =
        cH.toScratchRegFile.get .sp from rfl,
      cH.toScratchRegFile_get_lt16 (by decide),
      BioRegs.get_set_of_ne (r₁ := .s0) (r₂ := .sp) cG.regs (by decide) _, hSpG]
  · rw [← hrelK.x26Eq, hPostK.2.1, cJ.toScratchRegFile_get_x26,
      show cJ.gpioMask = cI.gpioMask from rfl, ← hrelI.x26Eq, hregI,
      show ((cH.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32)).get .x26 =
        cH.toScratchRegFile.get .x26 from rfl,
      cH.toScratchRegFile_get_x26, show cH.gpioMask = cG.gpioMask from rfl, hX26G]
  · rw [← hrelK.x27Eq, hPostK.2.2, cJ.toScratchRegFile_get_x27,
      show cJ.eventMask = cI.eventMask from rfl, ← hrelI.x27Eq, hregI,
      show ((cH.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32)).get .x27 =
        cH.toScratchRegFile.get .x27 from rfl,
      cH.toScratchRegFile_get_x27, show cH.eventMask = cG.eventMask from rfl, hX27G]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
