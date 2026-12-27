/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.Templates
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA Self-DMA Overlay Loaders & Probe Verification (All 9 Overlay/Probe Binaries)
(`BioCrypto.Pqc.Subr.MlDsa.OverlayStubs`)

Complete parameterized machine-code verification for ALL **9 self-DMA overlay & probe binaries**
in the Baochip-1x BIO ML-DSA suite (`<= std3`, `0` sorry, **zero Kraken types** in top-level
`BioIsa`/`BioSystem` theorem statements):
- W6 4-core pinned-twiddle self-DMA overlay suite (5 binaries):
  `w6_overlay_c0`, `w6_overlay_c1`, `w6_overlay_c2`, `w6_overlay_c3`, `w6_ovl_probe`
- W5 3-core broadcast self-DMA overlay suite (4 binaries):
  `w5_ovl3_c0`, `w5_ovl3_c1`, `w5_ovl3_c2`, `w5_ovl3_probe`

Built directly on:
1. `Templates` (`ovlC0LoaderSubr`, `w6OvlMidLoaderTmpl`, `w5Ovl3C1LoaderSubr`,
   `ovlTailLoaderTmpl`, `w6OvlProbeSubr`, `w5Ovl3ProbeSubr`),
2. `KrakenKit.ByteCtStep` (`ByteIsConstantTimeAt ... CtProfile.bao1x`, `Kraken.tailrec_loop`,
   `coreIoExec_ct_of_subimage`),
3. `KrakenKit.KahnMultiCore` (`phase_overlay_compose`, `inactiveCore_inert_trace`, `CoreIoExec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Compressed `c.mv` BIO IO Helpers & Pure-Step Rules -/

private theorem nextPc_of_int64 (x : BitVec 32) :
    (Int64.ofBitVec ((x &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      x &&& ~~~1#32 := by wnf_omega

private theorem execBioDatapathOp_cmv (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc32 : BitVec 32) (rd rs : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc32 (.ADD rd .x0 rs) sz (some rd) =
      some ((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32, some (rf.get rs), sh) := by
  unfold execBioDatapathOp
  dsimp only [Operation.interp, evalBioEffects, Config.bits, Xlen.bits, MachineData.setReg,
    RegFile.get_x0, Option.map, isFenceOp]
  rw [RegFile.get_set_same _ hrd0, nextPc_of_int64, BitVec.zero_add]
  rfl

private theorem reg_beq_x0_false {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | exact absurd rfl h | rfl

private theorem fifoReg_props (fid : FifoId) :
    fifoReg fid ≠ .x0 ∧ (fifoReg fid).toNat ≥ 16 := by
  rcases fid with ⟨n, hn⟩
  have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [fifoReg], by simp [fifoReg]; decide⟩

private theorem popMaskedFifos_zero' (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := by
  cases sh
  rfl

private theorem checkWriteBlock_lt16 (sh : BioSharedState) (e : BioCoreEnv) {r : Reg}
    (hr : r.toNat < 16) : checkWriteBlock sh e r = none := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem applyDeviceWrite_lt16 (c : BioCoreState) (sh : BioSharedState) {r : Reg}
    (hr : r.toNat < 16) (hr0 : r ≠ .x0) (w : BitVec 32) :
    applyDeviceWrite c sh r w = ({ c with regs := c.regs.set r w }, sh) := by
  cases r <;> first | exact absurd hr (by decide) | exact absurd rfl hr0 | rfl

private theorem archFifoRdMask_cmv_lt16 (rd : Reg) {rs : Reg} (hrs : rs.toNat < 16) :
    archFifoRdMask (.ADD rd .x0 rs) = 0#4 := by
  cases rs <;> first | exact absurd hrs (by decide) | rfl

private theorem archEventRd_cmv_lt16 (rd : Reg) {rs : Reg} (hrs : rs.toNat < 16) :
    archEventRd (.ADD rd .x0 rs) = false := by
  cases rs <;> first | exact absurd hrs (by decide) | rfl

private theorem checkArchReadBlock_cmv_lt16 (c : BioCoreState) (sh : BioSharedState)
    (rd : Reg) {rs : Reg} (hrs : rs.toNat < 16) :
    checkArchReadBlock c sh (.ADD rd .x0 rs) = none := by
  unfold checkArchReadBlock
  rw [archFifoRdMask_cmv_lt16 rd hrs, archEventRd_cmv_lt16 rd hrs]
  rfl

private theorem archFifoRdMask_cmv_reg (rd rs : Reg) :
    archFifoRdMask (.ADD rd .x0 rs) = fifoMaskOfReg rs := by
  unfold archFifoRdMask opSrcRegs
  dsimp only [fifoMaskOfReg]
  exact BitVec.zero_or

private theorem opArchRd_cmv (rd rs : Reg) (hrd0 : rd ≠ .x0) :
    opArchRd (.ADD rd .x0 rs) = some rd := by
  dsimp only [opArchRd, bioDestReg]
  rw [reg_beq_x0_false hrd0]
  rfl

private theorem archEventRd_cmv_reg (rd rs : Reg) :
    archEventRd (.ADD rd .x0 rs) = (rs == .x30) := by
  unfold archEventRd opSrcRegs
  rfl

/-- 1-step BIO IO rule for compressed **`c.mv rd, x(16+fid)`** (`fifoPop`). -/
theorem coreIoExec_cmv_fifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hp : (sh.fifos.get fid).peek = v := by
    cases hf : sh.fifos.get fid with | mk es lr => simp_all [BioFifo.peek]
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd v },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2, gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    have hdecg : bioDecode (bioFetchHalf cid shg (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid shg (c.pc &&& ~~~1#32)) = some d := hdec
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdecg hwf, hop]
    have hpop :
        checkArchReadBlock c shg (.ADD rd .x0 (fifoReg fid)) = none ∧
        popMaskedFifos shg (archFifoRdMask (.ADD rd .x0 (fifoReg fid))) =
          { shg with fifos := shg.fifos.set fid (shg.fifos.get fid).pop.2 } ∧
        readBioReg cid c shg e (fifoReg fid) = (shg.fifos.get fid).peek := by
      rcases fid with ⟨n, hn⟩
      have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl
      · have hm : archFifoRdMask (.ADD rd .x0 (fifoReg ⟨0, hn⟩)) = 1#4 := by
          rw [archFifoRdMask_cmv_reg]; rfl
        have hr0 : (sh.fifos.get 0).readable = true := hr
        refine ⟨?_, ?_, rfl⟩
        · unfold checkArchReadBlock
          rw [hm, archEventRd_cmv_reg]
          simp [fifoReg, firstEmptyFifo, shg, hr0, show (Reg.x16 == Reg.x30) = false by decide]
        · rw [hm]; cases sh with | mk fs _ _ _ _ _ _ _ =>
            cases fs; simp [shg, popMaskedFifos, Vec4.get, Vec4.set]
      · have hm : archFifoRdMask (.ADD rd .x0 (fifoReg ⟨1, hn⟩)) = 2#4 := by
          rw [archFifoRdMask_cmv_reg]; rfl
        have hr1 : (sh.fifos.get 1).readable = true := hr
        refine ⟨?_, ?_, rfl⟩
        · unfold checkArchReadBlock
          rw [hm, archEventRd_cmv_reg]
          simp [fifoReg, firstEmptyFifo, shg, hr1, show (Reg.x17 == Reg.x30) = false by decide]
        · rw [hm]; cases sh with | mk fs _ _ _ _ _ _ _ =>
            cases fs; simp [shg, popMaskedFifos, Vec4.get, Vec4.set]
      · have hm : archFifoRdMask (.ADD rd .x0 (fifoReg ⟨2, hn⟩)) = 4#4 := by
          rw [archFifoRdMask_cmv_reg]; rfl
        have hr2 : (sh.fifos.get 2).readable = true := hr
        refine ⟨?_, ?_, rfl⟩
        · unfold checkArchReadBlock
          rw [hm, archEventRd_cmv_reg]
          simp [fifoReg, firstEmptyFifo, shg, hr2, show (Reg.x18 == Reg.x30) = false by decide]
        · rw [hm]; cases sh with | mk fs _ _ _ _ _ _ _ =>
            cases fs; simp [shg, popMaskedFifos, Vec4.get, Vec4.set]
      · have hm : archFifoRdMask (.ADD rd .x0 (fifoReg ⟨3, hn⟩)) = 8#4 := by
          rw [archFifoRdMask_cmv_reg]; rfl
        have hr3 : (sh.fifos.get 3).readable = true := hr
        refine ⟨?_, ?_, rfl⟩
        · unfold checkArchReadBlock
          rw [hm, archEventRd_cmv_reg]
          simp [fifoReg, firstEmptyFifo, shg, hr3, show (Reg.x19 == Reg.x30) = false by decide]
        · rw [hm]; cases sh with | mk fs _ _ _ _ _ _ _ =>
            cases fs; simp [shg, popMaskedFifos, Vec4.get, Vec4.set]
    unfold stepCoreCleanOp
    dsimp only
    rw [hpop.1, hpop.2.1, opArchRd_cmv _ _ hrd0, execBioDatapathOp_cmv _ _ _ _ _ _ _ hrd0]
    have hfp := fifoReg_props fid
    have hget : (archEvalRegs cid c shg e (.ADD rd .x0 (fifoReg fid))).get (fifoReg fid) = v := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_left hfp.2,
        RegFile.get_set_same _ hfp.1, hpop.2.2, hp]
    dsimp only [Option.map]
    rw [hget, checkWriteBlock_lt16 _ _ hrd16]
    dsimp only
    rw [applyDeviceWrite_lt16 _ _ hrd16 hrd0 v]
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv x(16+fid), rs`** (`fifoPush`). -/
theorem coreIoExec_cmv_fifoPush {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hfp := fifoReg_props fid
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)),
                   gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    have hdecg : bioDecode (bioFetchHalf cid shg (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid shg (c.pc &&& ~~~1#32)) = some d := hdec
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdecg hwf, hop]
    have hget : (archEvalRegs cid c shg e (.ADD (fifoReg fid) .x0 rs)).get rs = c.regs.get rs := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_right (by omega)]
      exact BioRegs.toRegFile_get_lt16 c.regs hrs
    have hcw : checkWriteBlock shg e (fifoReg fid) = none ∧
        applyDeviceWrite c shg (fifoReg fid) (c.regs.get rs) =
        (c, { shg with
          fifos := shg.fifos.set fid ((shg.fifos.get fid).push (c.regs.get rs)) }) := by
      rcases fid with ⟨n, hn⟩
      have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;>
        exact ⟨by unfold checkWriteBlock; dsimp only [fifoReg, shg]; rw [hw]; rfl, rfl⟩
    unfold stepCoreCleanOp
    dsimp only
    rw [checkArchReadBlock_cmv_lt16 c shg _ hrs, archFifoRdMask_cmv_lt16 _ hrs,
      popMaskedFifos_zero',
      opArchRd_cmv _ _ hfp.1, execBioDatapathOp_cmv _ _ _ _ _ _ _ hfp.1]
    dsimp only [Option.map]
    rw [hget, hcw.1]
    dsimp only
    rw [hcw.2]
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv rd, x31`** (`clkRead`). -/
theorem coreIoExec_cmv_clkRead {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ clk
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd clkId } sh
      [.clkRead clkId] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ e.clkCount) },
         { sh with gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    have hdecg : bioDecode (bioFetchHalf cid shg (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid shg (c.pc &&& ~~~1#32)) = some d := hdec
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdecg hwf, hop]
    have hm : archFifoRdMask (.ADD rd .x0 .x31) = 0#4 := by
      rw [archFifoRdMask_cmv_reg]; rfl
    have hrb : checkArchReadBlock c shg (.ADD rd .x0 .x31) = none := by
      unfold checkArchReadBlock
      rw [hm, archEventRd_cmv_reg]
      rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hm, popMaskedFifos_zero', opArchRd_cmv _ _ hrd0,
      execBioDatapathOp_cmv _ _ _ _ _ _ _ hrd0]
    have hget : (archEvalRegs cid c shg e (.ADD rd .x0 .x31)).get .x31 =
        (BitVec.ofNat 2 cid.val) ++ e.clkCount := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_left (by decide),
        RegFile.get_set_same _ (by decide)]
      rfl
    dsimp only [Option.map]
    rw [hget, checkWriteBlock_lt16 _ _ hrd16]
    dsimp only
    rw [applyDeviceWrite_lt16 _ _ hrd16 hrd0 _]
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-! ## 2. `w5_ovl3_probe` & `w6_ovl_probe` `ByteIsConstantTimeAt` (`CtProfile.bao1x`) Proofs -/

@[expose] public section

/-- Monadic bind for `Kraken.Eventually` inside `OverlayStubs`. -/
private theorem ovl_bind {α : Type} {step : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α}
    (h1 : Eventually step P s) (h2 : ∀ s', P s' → Eventually step Q s') :
    Eventually step Q s := by
  induction h1 with
  | done s hp => exact h2 s hp
  | step s m hstep _ ih => exact .step s m hstep ih

private theorem ovl_mono {α : Type} {step : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α}
    (h : Eventually step P s) (hf : ∀ s', P s' → Q s') : Eventually step Q s :=
  ovl_bind h fun s' hp => .done s' (hf s' hp)

/-- Exact public leakage trace of `w5_ovl3_probe`'s 12-byte body (`0x00..0x0c`). -/
def w5Ovl3ProbeBodyLeak : LeakTrace 32 :=
  [ .fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .store 0x0800#32 .W32 ]

/-- **`w5_ovl3_probe` Relocatable CT Proof (`ByteIsConstantTimeAt ... CtProfile.bao1x`):**
Stores arbitrary secret `a0` to SRAM word `0x0800` with constant public leakage trace and exits
to `0x000c` (`.word 0` halt trap), transferred to full `w5_ovl3_probe` via `SubImageAt`! -/
theorem w5_ovl3_probe_body_ct (prof : CtProfile) (val : BitVec 32) (old : UInt32)
    (R : Mem 32 → Prop) (s : MachineData 32)
    (hmem : s.dmem =⋆ Eq (old.At 0x0800#32) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc prof (bioImageTextBytes w5_ovl3_probe) 0#32)
      (fun st => st.ms.pc = 0x0c ∧ st.ms.data.regs.X11 = 0x0800#32 ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec val).At 0x0800#32) ⋆ R) ∧
        st.leak = w5Ovl3ProbeBodyLeak)
      ⟨⟨{ s with regs := s.regs.set .a0 val }, 0x00⟩, []⟩ := by
  have hsub : SubImageAt (bioImageTextBytes w5_ovl3_probe) w5Ovl3ProbeBodySubr 0#32 0#32 :=
    subImageAt_of_checkBio (by decide)
  refine eventually_byteStepCT_subimage hsub ?_
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  dsimp only [RegFile.set] at hmem ⊢
  kstep_bct ⟨.LUI .a1 (.int64 1)⟩
  change Eventually _ _ (⟨⟨_, 0x04⟩, [.fetch 0x00#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .a1 .a1 (.int64 (-2048))⟩
  change Eventually _ _ (⟨⟨_, 0x08⟩, [.fetch 0x00#32 4, .fetch 0x04#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.SW .a0 ⟨.a1, 0⟩⟩
  change (MachineData.store _ 0x0800#32 (mw := .W32) _ _).All _
  refine store_all_u32_sep_cont (old := old) hmem (by decide) fun dm1 hdm1 => ?_
  kstep_bct_norm
  have hvEq : UInt32.ofBitVec (val.setWidth 32) = UInt32.ofBitVec val := by
    simp [BitVec.setWidth_eq]
  rw [hvEq] at hdm1
  exact .done _ ⟨rfl, rfl, hdm1, rfl⟩

/-- **`w6_ovl_probe` Prefix CT Proof (`0x00..0x14`, `ByteIsConstantTimeAt`):**
Reads the first and last pinned twiddles (`tw0 @ 0x0ef8`, `twLast @ 0x0ffc`) and branches to
`0x14` on Core 0 (`x10 ≠ x11`) or `0x2c` on Cores 1–3 (`x10 = x11`). -/
theorem w6_ovl_probe_prefix_ct (prof : CtProfile) (v10 v11 : BitVec 32) (tw0 twLast : UInt32)
    (R : Mem 32 → Prop) (s : MachineData 32)
    (hmem : s.dmem =⋆ Eq (tw0.At 0x0ef8#32) ⋆ Eq (twLast.At 0x0ffc#32) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc prof (bioImageTextBytes w6_ovl_probe) 0#32)
      (fun st =>
        st.ms.pc = (if v10 = v11 then 0x2c else 0x14) ∧
        st.ms.data.regs.X10 = v10 ∧ st.ms.data.regs.X11 = v11 ∧
        st.ms.data.regs.X12 = 0x0ef8#32 ∧
        st.ms.data.regs.X13 = tw0.toBitVec ∧ st.ms.data.regs.X14 = twLast.toBitVec ∧
        st.ms.data.dmem = s.dmem ∧
        st.leak = [ .fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .load 0x0ef8#32 .W32,
          .fetch 0x0c#32 4, .load 0x0ffc#32 .W32, .fetch 0x10#32 4,
          .branch (v10 == v11) ])
      ⟨⟨{ s with regs := (s.regs.set .a0 v10).set .a1 v11 }, 0x00⟩, []⟩ := by
  have hsub : SubImageAt (bioImageTextBytes w6_ovl_probe) w6OvlProbePrefixSubr 0#32 0#32 :=
    subImageAt_of_checkBio (by decide)
  refine eventually_byteStepCT_subimage hsub ?_
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  dsimp only [RegFile.set] at hmem ⊢
  kstep_bct ⟨.LUI .a2 (.int64 1)⟩
  change Eventually _ _ (⟨⟨_, 0x04⟩, [.fetch 0x00#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .a2 .a2 (.int64 (-264))⟩
  change Eventually _ _ (⟨⟨_, 0x08⟩, [.fetch 0x00#32 4, .fetch 0x04#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.LW .a3 ⟨.a2, 0⟩⟩
  rw [load_all_u32_sep (v := tw0) (by change dm =⋆ Eq (tw0.At 0x0ef8#32) ⋆ _; ecancel) (by decide)]
  kstep_bct_norm
  change Eventually _ _ (⟨⟨_, 0x0c⟩,
    [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .load 0x0ef8#32 .W32]⟩ :
    MachineStateCT 32)
  kstep_bct ⟨.LW .a4 ⟨.a2, 260⟩⟩
  rw [load_all_u32_sep (v := twLast) (by change dm =⋆ Eq (twLast.At 0x0ffc#32) ⋆ _; ecancel)
    (by decide)]
  kstep_bct_norm
  change Eventually _ _ (⟨⟨_, 0x10⟩,
    [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .load 0x0ef8#32 .W32,
     .fetch 0x0c#32 4, .load 0x0ffc#32 .W32]⟩ : MachineStateCT 32)
  kstep_bct ⟨.BEQ .a0 .a1 (.int64 28)⟩
  by_cases hEq : v10 = v11
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, by simp [BitVec.signExtend_eq],
      by simp [BitVec.signExtend_eq], rfl, rfl⟩
  · have hne : (v10 == v11) = false := beq_false_of_ne hEq
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hEq]
    exact .done _ ⟨rfl, rfl, rfl, rfl, by simp [BitVec.signExtend_eq],
      by simp [BitVec.signExtend_eq], rfl, rfl⟩

/-- **`w6_ovl_probe` Suffix Return Proof (`0x2c..0x38`):**
On Cores 1–3 (and Core 0 after wait loop), loads `x1 := 0x0eb8` and jumps back to
`_overlay_loader`. -/
theorem w6_ovl_probe_return_ct (prof : CtProfile) (s : MachineData 32) :
    Eventually (byteStepCT Config.rv32imc prof (bioImageTextBytes w6_ovl_probe) 0#32)
      (fun st => st.ms.pc = 0x0eb8 ∧ st.ms.data.regs.X1 = 0x0eb8#32 ∧
        st.ms.data.dmem = s.dmem ∧
        st.leak = [ .fetch 0x2c#32 4, .fetch 0x30#32 4, .fetch 0x34#32 4, .jalr 0x0eb8#32 ])
      ⟨⟨s, 0x2c⟩, []⟩ := by
  have hsub : SubImageAt (bioImageTextBytes w6_ovl_probe) w6OvlProbeSuffixSubr 0#32 0x20#32 :=
    subImageAt_of_checkBio (by decide)
  refine eventually_byteStepCT_subimage hsub ?_
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  kstep_bct ⟨.LUI .ra (.int64 1)⟩
  change Eventually _ _ (⟨⟨_, 0x30⟩, [.fetch 0x2c#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .ra .ra (.int64 (-328))⟩
  have hra : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) +
      BitVec.setWidth 32 (-328 : Int64).toBitVec = 0x0eb8#32 := by decide
  rw [hra]
  change Eventually _ _ (⟨⟨_, 0x34⟩, [.fetch 0x2c#32 4, .fetch 0x30#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.JALR .x0 .ra (.int64 0)⟩
  split
  · exact .done _ ⟨by dsimp only; decide, rfl, rfl, by
      rw [show (0x0eb8#32 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = 0x0eb8#32 by
        decide]
      rfl⟩
  · rename_i hne
    exact absurd (by decide) hne

private noncomputable def w6ProbeLoopLeak : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    match k with
    | 0 => [ .fetch 0x24#32 4, .fetch 0x28#32 4, .branch false ]
    | _ => [ .fetch 0x24#32 4, .fetch 0x28#32 4, .branch true ] ++ w6ProbeLoopLeak k

private theorem w6ProbeLoopLeak_succ2 (k : Nat) :
    w6ProbeLoopLeak (k + 2) =
      [ .fetch 0x24#32 4, .fetch 0x28#32 4, .branch true ] ++ w6ProbeLoopLeak (k + 1) := rfl

private theorem w6ProbeLoopLeak_length : ∀ n, (w6ProbeLoopLeak n).length = 3 * n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    rw [w6ProbeLoopLeak_succ2, List.length_append, w6ProbeLoopLeak_length (k + 1)]
    change 3 + 3 * (k + 1) = 3 * (k + 2)
    omega

private def w6ProbeRetLeak : LeakTrace 32 :=
  [ .fetch 0x2c#32 4, .fetch 0x30#32 4, .fetch 0x34#32 4, .jalr 0x0eb8#32 ]

private theorem step_bne_x0_back4_ct {prof : CtProfile} {subr : ByteArray} {base : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc subr base 0x28 =
      some (4, ⟨.BNE .a5 .x0 (.int64 (-4))⟩))
    (hzero : d.regs.X15 = 0#32 → Q ⟨⟨d, 0x2c⟩, tr ++ [.fetch 0x28#32 4, .branch false]⟩)
    (hnz : d.regs.X15 ≠ 0#32 →
      Eventually (byteStepCT Config.rv32imc prof subr base) Q
        ⟨⟨d, 0x24⟩, tr ++ [.fetch 0x28#32 4, .branch true]⟩) :
    Eventually (byteStepCT Config.rv32imc prof subr base) Q ⟨⟨d, 0x28⟩, tr⟩ := by
  refine byteStepCT_fetch_step hfd ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp]
  simp only [RegFile.get, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
    Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All, ↓reduceIte]
  have h40 : BitVec.setWidth 32 (Int64.toBitVec 40) = 0x28#32 := by decide
  have h44 : Int64.ofBitVec (BitVec.zeroExtend 64 (0x28#32 + 4#32)) = 0x2c := by decide
  have hbt : Int64.ofBitVec (BitVec.zeroExtend 64
      (BitVec.setWidth 32
        (@ConstExpr.evalBranchTarget ⟨fun _ => none⟩ (.int64 (-4)) ⟨40, 44⟩).toBitVec)) =
      0x24 := by decide
  have hal : (BitVec.setWidth 32
      (@ConstExpr.evalBranchTarget ⟨fun _ => none⟩ (.int64 (-4)) ⟨40, 44⟩).toBitVec).toNat %
      2 = 0 := by decide
  by_cases hz : d.regs.X15 = 0#32
  · have hbf : (d.regs.X15 != 0#32) = false := by simp [hz]
    simp only [hbf, h40, h44, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact .done _ (hzero hz)
  · have hbt' : (d.regs.X15 != 0#32) = true := by simp [hz]
    simp only [hbt', h40, h44, hal, hbt, ↓reduceIte, Kraken.Effects.All]
    exact hnz hz

private theorem step_addi_a5_dec_ct {prof : CtProfile} {subr : ByteArray} {base : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc subr base 0x24 =
      some (4, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩))
    (hnext : Eventually (byteStepCT Config.rv32imc prof subr base) Q
      ⟨⟨{ d with regs := d.regs.set .a5 (d.regs.X15 + 4294967295#32) }, 0x28⟩,
        tr ++ [.fetch 0x24#32 4]⟩) :
    Eventually (byteStepCT Config.rv32imc prof subr base) Q ⟨⟨d, 0x24⟩, tr⟩ := by
  refine byteStepCT_fetch_step hfd ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp]
  simp only [MachineData.setReg, RegFile.get, ConstExpr.interp!, Operation.leakEvents,
    Operation.ctClass, Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All]
  rw [show BitVec.setWidth 32 (Int64.toBitVec 36) = 0x24#32 by decide,
    show Int64.ofBitVec (BitVec.zeroExtend 64 (0x24#32 + 4#32)) = 0x28 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec (-1)) = 4294967295#32 by decide]
  exact hnext

private theorem w6_probe_wait_loop_ct (prof : CtProfile) (d : MachineData 32) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 250 → ∀ (tr : LeakTrace 32),
      Eventually (byteStepCT Config.rv32imc prof w6OvlProbeSuffixSubr 0x20#32)
        (fun st => st.ms.pc = 0x2c ∧ st.ms.data = { d with regs := d.regs.set .a5 0#32 } ∧
          st.leak = tr ++ w6ProbeLoopLeak k)
        ⟨⟨{ d with regs := d.regs.set .a5 (BitVec.ofNat 32 k) }, 0x24⟩, tr⟩ := by
  have hfdDec : fetchDecode Config.rv32imc w6OvlProbeSuffixSubr 0x20#32 0x24 =
      some (4, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩) := by decide
  have hfdBne : fetchDecode Config.rv32imc w6OvlProbeSuffixSubr 0x20#32 0x28 =
      some (4, ⟨.BNE .a5 .x0 (.int64 (-4))⟩) := by decide
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ hm32 tr
    refine step_addi_a5_dec_ct hfdDec ?_
    have h15 : (d.regs.set .a5 (BitVec.ofNat 32 (m + 1))).X15 = BitVec.ofNat 32 (m + 1) := rfl
    have hsub1 : BitVec.ofNat 32 (m + 1) + 4294967295#32 = BitVec.ofNat 32 m := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, show (1#32 + 4294967295#32 : BitVec 32) = 0#32 by
        decide, BitVec.add_zero]
    have hset2 : ∀ u v : BitVec 32, (d.regs.set .a5 u).set .a5 v = d.regs.set .a5 v := by
      intro u v; cases d.regs; rfl
    rw [h15, hsub1, hset2]
    refine step_bne_x0_back4_ct hfdBne ?_ ?_
    · intro hz
      have hm0 : m = 0 := by
        have htn := congrArg BitVec.toNat hz
        change (BitVec.ofNat 32 m).toNat = 0 at htn
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
        exact htn
      subst hm0
      exact ⟨rfl, rfl, by simp [w6ProbeLoopLeak, List.append_assoc]⟩
    · intro hnz
      cases m with
      | zero => exact absurd rfl hnz
      | succ m' =>
        have hrec := ih (by omega) (by omega)
          (tr ++ [.fetch 0x24#32 4, .fetch 0x28#32 4, .branch true])
        have htrEq : tr ++ [.fetch 0x24#32 4] ++ [.fetch 0x28#32 4, .branch true] =
            tr ++ [.fetch 0x24#32 4, .fetch 0x28#32 4, .branch true] := by
          simp [List.append_assoc]
        rw [htrEq]
        exact ovl_mono hrec fun st ⟨hpc, hdat, hlk⟩ =>
          ⟨hpc, hdat, by rw [hlk, w6ProbeLoopLeak_succ2, List.append_assoc]⟩

/-- **`w6_ovl_probe` 250-Iteration Wait Loop + Return CT Proof (`0x20..0x38`):**
Proves constant 504-instruction public trace (755 leak events) and jump back to
`_overlay_loader` (`0x0eb8`). -/
theorem w6_ovl_probe_wait_return_ct (prof : CtProfile) (s : MachineData 32) :
    ∃ L : LeakTrace 32,
      L.length = 755 ∧
      Eventually (byteStepCT Config.rv32imc prof (bioImageTextBytes w6_ovl_probe) 0#32)
        (fun st => st.ms.pc = 0x0eb8 ∧ st.ms.data.regs.X1 = 0x0eb8#32 ∧
          st.ms.data.regs.X15 = 0#32 ∧ st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨s, 0x20⟩, []⟩ := by
  have hsub : SubImageAt (bioImageTextBytes w6_ovl_probe) w6OvlProbeSuffixSubr 0#32 0x20#32 :=
    subImageAt_of_checkBio (by decide)
  let L0 : LeakTrace 32 := .fetch 0x20#32 4 :: (w6ProbeLoopLeak 250 ++ w6ProbeRetLeak)
  have hlen : L0.length = 755 := by
    simp only [L0, List.length_cons, List.length_append, w6ProbeLoopLeak_length, w6ProbeRetLeak]
    decide
  refine ⟨L0, hlen, eventually_byteStepCT_subimage hsub ?_⟩
  have hinit : Eventually (byteStepCT Config.rv32imc prof w6OvlProbeSuffixSubr 0x20#32)
      (fun st => st.ms.pc = 0x24 ∧ st.ms.data = { s with regs := s.regs.set .a5 250#32 } ∧
        st.leak = [.fetch 0x20#32 4])
      ⟨⟨s, 0x20⟩, []⟩ := by
    refine byteStepCT_fetch_step (sz := 4) (ins := ⟨.ADDI .a5 .x0 (.int64 250)⟩) (by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp]
    simp only [MachineData.setReg, RegFile.get, ConstExpr.interp!, Operation.leakEvents,
      Operation.ctClass, Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All]
    exact .done _ ⟨by dsimp only; decide, by
      dsimp only
      rw [show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 250)) = 250#32 by decide],
      by dsimp only; rw [show BitVec.setWidth 32 (Int64.toBitVec 32) = 0x20#32 by decide]; rfl⟩
  have hret : ∀ (d1 : MachineData 32) (tr1 : LeakTrace 32),
      d1.regs.X15 = 0#32 → d1.dmem = s.dmem →
      Eventually (byteStepCT Config.rv32imc prof w6OvlProbeSuffixSubr 0x20#32)
        (fun st => st.ms.pc = 0x0eb8 ∧ st.ms.data.regs.X1 = 0x0eb8#32 ∧
          st.ms.data.regs.X15 = 0#32 ∧ st.ms.data.dmem = s.dmem ∧ st.leak = tr1 ++ w6ProbeRetLeak)
        ⟨⟨d1, 0x2c⟩, tr1⟩ := by
    intro d1 tr1 hx15 hdm
    have hbase := w6_ovl_probe_return_ct prof d1
    -- shift prefix trace tr1 onto w6_ovl_probe_return_ct directly via subr steps
    rcases d1 with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
      x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
    dsimp only at hx15 hdm; subst hx15 hdm
    kstep_bct ⟨.LUI .ra (.int64 1)⟩
    change Eventually _ _ (⟨⟨_, 0x30⟩, tr1 ++ [.fetch 0x2c#32 4]⟩ : MachineStateCT 32)
    kstep_bct ⟨.ADDI .ra .ra (.int64 (-328))⟩
    have hra : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) +
        BitVec.setWidth 32 (-328 : Int64).toBitVec = 0x0eb8#32 := by decide
    rw [hra]
    change Eventually _ _ (⟨⟨_, 0x34⟩, tr1 ++ [.fetch 0x2c#32 4] ++ [.fetch 0x30#32 4]⟩ :
      MachineStateCT 32)
    refine byteStepCT_fetch_step (sz := 4) (ins := ⟨.JALR .x0 .ra (.int64 0)⟩) (by decide) ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp]
    simp only [MachineData.setReg, RegFile.get, RegFile.set, ConstExpr.interp!,
      Operation.leakEvents, Operation.ctClass, Config.bits, Config.ialign,
      Xlen.bits, Kraken.Effects.All, ↓reduceIte]
    have h0eb8 : (0x0eb8#32 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = 0x0eb8#32 := by
      decide
    have hpc0eb8 : Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32 (Int64.ofBitVec (BitVec.zeroExtend 64 0x0eb8#32)).toBitVec)) =
        0x0eb8 := by decide
    have hal :
        (BitVec.setWidth 32 (Int64.ofBitVec (BitVec.zeroExtend 64 0x0eb8#32)).toBitVec).toNat %
        2 = 0 := by decide
    simp only [h0eb8, hal, hpc0eb8, ↓reduceIte, Kraken.Effects.All]
    exact .done _ ⟨rfl, rfl, rfl, rfl, by
      simp only [w6ProbeRetLeak, List.cons_append, List.nil_append, List.append_assoc]; rfl⟩
  refine ovl_bind hinit ?_
  rintro ⟨⟨d0, pc0⟩, tr0⟩ ⟨rfl, rfl, rfl⟩
  refine ovl_bind (w6_probe_wait_loop_ct prof s 250 (by decide) (by decide) [.fetch 0x20#32 4]) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨rfl, rfl, htr1⟩
  refine ovl_mono (hret _ tr1 rfl rfl) fun st ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, h3, h4, by
      dsimp only at htr1
      rw [h5, htr1]
      simp only [L0, List.cons_append, List.nil_append]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
