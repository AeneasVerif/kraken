/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.ResidentLift
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA BIO-Only Mode B Keccak Cores (`w7_k0` & `w7_k1`) `CoreIoExec` Lifts
(`BioCrypto.Pqc.MlDsa1Bio.BioOnlyKeccakLift`)

Machine-code verification of BOTH `mldsa_w7_bio_only` Keccak-f[1600] binaries (`w7_k0` on Core 0
with FIFO `x16`, `w7_k1` on Core 1 with FIFO `x17`):
- Exact 8-step `_start → sw x0, 28(sp) → c.mv a0, x(16+c) → decode → beq .Lhalt → .word 0`
  `CoreIoExec` execution along `w7K0BootHaltPcs` / `w7K1BootHaltPcs`,
- Sets `sp = 0x0b30`, zeroes stack slot `0x0b4c`, preserves `BioFullImemLoaded` (`.text` +
  `.rodata`), and traps cleanly at `0x0358` (`w7_k0`) / `0x02c4` (`w7_k1`).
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
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Compressed `c.mv` BIO FIFO & Cycle-Counter Rules -/

private theorem nextPc_of_int64_bk (x : BitVec 32) :
    (Int64.ofBitVec ((x &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      x &&& ~~~1#32 := by wnf_omega

private theorem execBioDatapathOp_cmv_bk (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc32 : BitVec 32) (rd rs : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc32 (.ADD rd .x0 rs) sz (some rd) =
      some ((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32, some (rf.get rs), sh) := by
  unfold execBioDatapathOp
  dsimp only [Operation.interp, evalBioEffects, Config.bits, Xlen.bits, MachineData.setReg,
    RegFile.get_x0, Option.map, isFenceOp]
  rw [RegFile.get_set_same _ hrd0, nextPc_of_int64_bk, BitVec.zero_add]
  rfl

private theorem popMaskedFifos_zero_bk (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := by
  cases sh
  rfl

/-- 1-step BIO IO rule for compressed **`c.mv rd, x(16+fid)`** (`fifoPop`). -/
theorem coreIoExec_cmv_fifoPop_1bio {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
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
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    have hpop :
        checkArchReadBlock c shg (.ADD rd .x0 (fifoReg fid)) = none ∧
        popMaskedFifos shg (archFifoRdMask (.ADD rd .x0 (fifoReg fid))) =
          { shg with fifos := shg.fifos.set fid (shg.fifos.get fid).pop.2 } ∧
        (archEvalRegs cid c shg e (.ADD rd .x0 (fifoReg fid))).get (fifoReg fid) = v := by
      rcases fin4_cases_mldsa fid with rfl | rfl | rfl | rfl
      · have hr0 : (sh.fifos.get 0).readable = true := hr
        refine ⟨by unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs
                   simp [fifoReg, fifoMaskOfReg, firstEmptyFifo, shg, hr0,
                     show (0#4 ||| 1#4 : BitVec 4) = 1#4 by decide,
                     show (Reg.x0 == Reg.x30) = false by decide,
                     show (Reg.x16 == Reg.x30) = false by decide],
          by cases sh with | mk fs _ _ _ _ _ _ _ =>
              cases fs
              simp [shg, popMaskedFifos, archFifoRdMask, opSrcRegs, fifoReg,
                fifoMaskOfReg, Vec4.get, Vec4.set],
          by unfold archEvalRegs; rw [show fifoReg 0 = .x16 by decide]; dsimp only [opSrcRegs]
             rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16),
               ite_eq_left (by decide : (Reg.x16).toNat ≥ 16), RegFile.get_set_same _ (by decide)]
             exact hp⟩
      · have hr1 : (sh.fifos.get 1).readable = true := hr
        refine ⟨by unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs
                   simp [fifoReg, fifoMaskOfReg, firstEmptyFifo, shg, hr1,
                     show (0#4 ||| 2#4 : BitVec 4) = 2#4 by decide,
                     show (Reg.x0 == Reg.x30) = false by decide,
                     show (Reg.x17 == Reg.x30) = false by decide],
          by cases sh with | mk fs _ _ _ _ _ _ _ =>
              cases fs
              simp [shg, popMaskedFifos, archFifoRdMask, opSrcRegs, fifoReg,
                fifoMaskOfReg, Vec4.get, Vec4.set],
          by unfold archEvalRegs; rw [show fifoReg 1 = .x17 by decide]; dsimp only [opSrcRegs]
             rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16),
               ite_eq_left (by decide : (Reg.x17).toNat ≥ 16), RegFile.get_set_same _ (by decide)]
             exact hp⟩
      · have hr2 : (sh.fifos.get 2).readable = true := hr
        refine ⟨by unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs
                   simp [fifoReg, fifoMaskOfReg, firstEmptyFifo, shg, hr2,
                     show (0#4 ||| 4#4 : BitVec 4) = 4#4 by decide,
                     show (Reg.x0 == Reg.x30) = false by decide,
                     show (Reg.x18 == Reg.x30) = false by decide],
          by cases sh with | mk fs _ _ _ _ _ _ _ =>
              cases fs
              simp [shg, popMaskedFifos, archFifoRdMask, opSrcRegs, fifoReg,
                fifoMaskOfReg, Vec4.get, Vec4.set],
          by unfold archEvalRegs; rw [show fifoReg 2 = .x18 by decide]; dsimp only [opSrcRegs]
             rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16),
               ite_eq_left (by decide : (Reg.x18).toNat ≥ 16), RegFile.get_set_same _ (by decide)]
             exact hp⟩
      · have hr3 : (sh.fifos.get 3).readable = true := hr
        refine ⟨by unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs
                   simp [fifoReg, fifoMaskOfReg, firstEmptyFifo, shg, hr3,
                     show (0#4 ||| 8#4 : BitVec 4) = 8#4 by decide,
                     show (Reg.x0 == Reg.x30) = false by decide,
                     show (Reg.x19 == Reg.x30) = false by decide],
          by cases sh with | mk fs _ _ _ _ _ _ _ =>
              cases fs
              simp [shg, popMaskedFifos, archFifoRdMask, opSrcRegs, fifoReg,
                fifoMaskOfReg, Vec4.get, Vec4.set],
          by unfold archEvalRegs; rw [show fifoReg 3 = .x19 by decide]; dsimp only [opSrcRegs]
             rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16),
               ite_eq_left (by decide : (Reg.x19).toNat ≥ 16), RegFile.get_set_same _ (by decide)]
             exact hp⟩
    have hopRd : opArchRd (.ADD rd .x0 (fifoReg fid)) = some rd := by
      dsimp only [opArchRd, bioDestReg]; cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hcw : ∀ sh', checkWriteBlock sh' e rd = none := fun sh' => by
      cases rd <;> first | exact absurd hrd16 (by decide) | rfl
    have haw : ∀ sh', applyDeviceWrite c sh' rd v = ({ c with regs := c.regs.set rd v }, sh') :=
      fun sh' => by
        cases rd <;> first | exact absurd hrd16 (by decide) | exact absurd rfl hrd0 | rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hpop.1, hpop.2.1, hopRd, execBioDatapathOp_cmv_bk _ _ _ _ _ _ _ hrd0]
    dsimp only [Option.map]
    rw [hpop.2.2, hcw]
    dsimp only
    rw [haw]
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv x(16+fid), rs`** (`fifoPush`). -/
theorem coreIoExec_cmv_fifoPush_1bio {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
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
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)),
                   gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
      cases rs <;> first | exact absurd hrs (by decide) | rfl
    have hrb : checkArchReadBlock c shg (.ADD (fifoReg fid) .x0 rs) = none := by
      unfold checkArchReadBlock
      rw [hfm]
      cases rs <;> first | exact absurd hrs (by decide) | rfl
    have hget : (archEvalRegs cid c shg e (.ADD (fifoReg fid) .x0 rs)).get rs = c.regs.get rs := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_right (by omega)]
      exact BioRegs.toRegFile_get_lt16 c.regs hrs
    have hfne : fifoReg fid ≠ .x0 := by
      rcases fin4_cases_mldsa fid with rfl | rfl | rfl | rfl <;> decide
    have hopRd : opArchRd (.ADD (fifoReg fid) .x0 rs) = some (fifoReg fid) := by
      rcases fin4_cases_mldsa fid with rfl | rfl | rfl | rfl <;> rfl
    have hcw : checkWriteBlock shg e (fifoReg fid) = none ∧
        applyDeviceWrite c shg (fifoReg fid) (c.regs.get rs) =
        (c, { shg with
          fifos := shg.fifos.set fid ((shg.fifos.get fid).push (c.regs.get rs)) }) := by
      rcases fin4_cases_mldsa fid with rfl | rfl | rfl | rfl <;>
        exact ⟨by unfold checkWriteBlock; dsimp only [fifoReg, shg]; simp [hw], rfl⟩
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hfm, popMaskedFifos_zero_bk, hopRd, execBioDatapathOp_cmv_bk _ _ _ _ _ _ _ hfne]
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
theorem coreIoExec_cmv_clkRead_1bio {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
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
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    have hopRd : opArchRd (.ADD rd .x0 .x31) = some rd := by
      dsimp only [opArchRd, bioDestReg]; cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hcw : checkWriteBlock shg e rd = none := by
      cases rd <;> first | exact absurd hrd16 (by decide) | rfl
    have haw : ∀ w, applyDeviceWrite c shg rd w = ({ c with regs := c.regs.set rd w }, shg) := by
      intro w; cases rd <;> first | exact absurd hrd16 (by decide) | exact absurd rfl hrd0 | rfl
    have hget : (archEvalRegs cid c shg e (.ADD rd .x0 .x31)).get .x31 =
        (BitVec.ofNat 2 cid.val) ++ e.clkCount := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_left (by decide),
        RegFile.get_set_same _ (by decide)]
      rfl
    unfold stepCoreCleanOp
    dsimp only
    have hrb31 : checkArchReadBlock c shg (.ADD rd .x0 .x31) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs
      simp [fifoMaskOfReg, firstEmptyFifo,
        show (Reg.x0 == Reg.x30) = false by decide,
        show (Reg.x31 == Reg.x30) = false by decide]
    rw [hrb31, show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl, popMaskedFifos_zero_bk,
      hopRd, execBioDatapathOp_cmv_bk _ _ _ _ _ _ _ hrd0]
    dsimp only [Option.map]
    rw [hget, hcw]
    dsimp only
    rw [haw]
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-! ## 2. `w7_k0` & `w7_k1` Boot + Halt Dispatch (`CoreIoExec`) -/

/-- Exact 12-byte `_start` prologue (`0x0000..0x000c`) shared identically by `w7_k0` and `w7_k1`. -/
def w7KeccakStartSubr : ByteArray :=
  ByteArray.mk #[0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0xb3, 0x23, 0x2e, 0x01, 0x00]

/-- Exact 10-byte halt-decode (`0x000e..0x0018`) for `w7_k0` (`beq +836 -> 0x0358`). -/
def w7K0HaltDecSubr : ByteArray :=
  ByteArray.mk #[0x1d, 0x46, 0x93, 0x75, 0x75, 0x00, 0x63, 0x82, 0xc5, 0x34]

/-- Exact 10-byte halt-decode (`0x000e..0x0018`) for `w7_k1` (`beq +688 -> 0x02c4`). -/
def w7K1HaltDecSubr : ByteArray :=
  ByteArray.mk #[0x1d, 0x46, 0x93, 0x75, 0x75, 0x00, 0x63, 0x88, 0xc5, 0x2a]

/-- Exact 8-step secret-independent PC trace for `w7_k0` boot → pop halt → trap at `0x0358`. -/
def w7K0BootHaltPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x000e#32, 0x0010#32, 0x0014#32, 0x0358#32 ]

/-- Exact 8-step secret-independent PC trace for `w7_k1` boot → pop halt → trap at `0x02c4`. -/
def w7K1BootHaltPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x000e#32, 0x0010#32, 0x0014#32, 0x02c4#32 ]

private theorem w7KeccakStartSubr_pure :
    BioImagePureRv32eScratch w7KeccakStartSubr 0x0000#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem w7K0HaltDecSubr_pure :
    BioImagePureRv32eScratch w7K0HaltDecSubr 0x000e#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem w7K1HaltDecSubr_pure :
    BioImagePureRv32eScratch w7K1HaltDecSubr 0x000e#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem w7KeccakStart_ev (rf : RegFile 32) (oldW : BitVec 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w7KeccakStartSubr 0x0000#32)
      (fun st => st.ms.pc = 0x0c ∧
        (st.ms.data.regs = rf.set .sp 0x0b30#32 ∧
         (st.ms.data.dmem =⋆ Eq ((words32ToBytes [0#32]).At 0x0b4c#32) ⋆ Std.ExtHashMap.emp)) ∧
        st.leak = [] ++ [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
          .store 0x0b4c#32 .W32])
      ⟨⟨⟨rf, (words32ToBytes [oldW]).At 0x0b4c#32, {}⟩, 0⟩, []⟩ := by
  have h1 : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) = 0x1000#32 := by
    decide
  have h2 : (0x1000#32 : BitVec 32) + BitVec.setWidth 32 (-1232 : Int64).toBitVec = 0x0b30#32 := by
    decide
  have hmem0 : (words32ToBytes [oldW]).At 0x0b4c#32 =⋆
      Eq ((UInt32.ofBitVec oldW).At 0x0b4c#32) ⋆ Std.ExtHashMap.emp := by
    rw [words32ToBytes_singleton_at]
    exact mem_sep_emp _
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  kstep_bct ⟨.LUI .sp (.int64 1)⟩
  rw [h1]
  change Eventually _ _ (⟨⟨_, 0x04⟩, [.fetch 0x0000#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .sp .sp (.int64 (-1232))⟩
  rw [h2]
  change Eventually _ _ (⟨⟨_, 0x08⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.SW .x0 ⟨.sp, .int64 28⟩⟩
  change (MachineData.store _ 0x0b4c#32 (mw := .W32) _ _).All _
  refine store_all_u32_sep_cont (old := UInt32.ofBitVec oldW) hmem0 (by decide) fun dm1 hdm1 => ?_
  kstep_bct_norm
  rw [show UInt32.ofBitVec ((0#32 : BitVec 32).setWidth 32) = UInt32.ofBitVec 0#32 by decide,
    ← words32ToBytes_singleton_at] at hdm1
  exact .done _ ⟨by dsimp only; decide, ⟨rfl, hdm1⟩, rfl⟩

private theorem w7KeccakHaltDec_ev (subr : ByteArray) (disp : Int64) (haltPc : Int64)
    (hfd0 : fetchDecode Config.rv32imc subr 0x000e#32 0x0e = some (2, ⟨.ADDI .a2 .x0 (.int64 7)⟩))
    (hfd1 : fetchDecode Config.rv32imc subr 0x000e#32 0x10 = some (4, ⟨.ANDI .a1 .a0 (.int64 7)⟩))
    (hfd2 : fetchDecode Config.rv32imc subr 0x000e#32 0x14 = some (4, ⟨.BEQ .a1 .a2 (.int64 disp)⟩))
    (htgt :
      letI : Kraken.Labels := ⟨fun _ => none⟩
      Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32 (ConstExpr.evalBranchTarget (.int64 disp) ⟨0x14, 0x18⟩).toBitVec)) =
        haltPc ∧
      (BitVec.setWidth 32 (ConstExpr.evalBranchTarget (.int64 disp) ⟨0x14, 0x18⟩).toBitVec).toNat %
        2 = 0)
    (rf : RegFile 32) (ha0 : rf.get .a0 = encodeBioOnlyKeccakCmd .halt) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr 0x000e#32)
      (fun st => st.ms.pc = haltPc ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.leak = [] ++ [.fetch 0x000e#32 2, .fetch 0x0010#32 4, .fetch 0x0014#32 4, .branch true])
      ⟨⟨⟨rf, ∅, {}⟩, 0x0e⟩, []⟩ := by
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  dsimp only [RegFile.get] at ha0
  subst ha0
  refine byteStepCT_fetch_step hfd0 ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
    RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc,
    Config.bits, Xlen.bits, Kraken.Effects.All]
  rw [show BitVec.setWidth 32 (Int64.toBitVec 0x0e) = 0x000e#32 by decide,
    show Int64.ofBitVec (BitVec.zeroExtend 64 (0x000e#32 + 2#32)) = 0x10 by decide,
    show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 7) = 7#32 by decide]
  refine byteStepCT_fetch_step hfd1 ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
    RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc,
    Config.bits, Xlen.bits, Kraken.Effects.All]
  rw [show BitVec.setWidth 32 (Int64.toBitVec 0x10) = 0x0010#32 by decide,
    show Int64.ofBitVec (BitVec.zeroExtend 64 (0x0010#32 + 4#32)) = 0x14 by decide,
    show encodeBioOnlyKeccakCmd .halt &&& BitVec.setWidth 32 (Int64.toBitVec 7) = 7#32 by decide]
  refine byteStepCT_fetch_step hfd2 ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, RegFile.get, RegFile.set,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, Config.rv32imc, Config.bits,
    Config.ialign, Xlen.bits, Kraken.Effects.All]
  rw [show BitVec.setWidth 32 (Int64.toBitVec 0x14) = 0x0014#32 by decide,
    show Int64.ofBitVec (BitVec.zeroExtend 64 (0x0014#32 + 4#32)) = 0x18 by decide]
  simp only [beq_self_eq_true, ↓reduceIte, htgt.2, htgt.1]
  exact .done _ ⟨rfl, rfl, rfl⟩

/-- Parameterized boot + halt `CoreIoExec` helper shared by `w7_k0` (`Core 0`, `x16`, `0x0358`)
and `w7_k1` (`Core 1`, `x17`, `0x02c4`). -/
private theorem w7_keccak_boot_halt_aux (role : BioOnlyRole)
    (hRole : role = .k0 ∨ role = .k1)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (clks : List (BitVec 30)) (hclks : clks.length = 8)
    (hReady : CoreResetReady c₀)
    (hIm : BioFullImemLoaded (bioOnlyImg role) (sh₀.imems.get (MlDsa1BioBinary.bioOnly
      role).coreId))
    (hFifo : (sh₀.fifos.get (MlDsa1BioBinary.bioOnly role).cmdFifo).entries =
      encodeBioOnlyKeccakCmd .halt :: rest) :
    let b := MlDsa1BioBinary.bioOnly role
    let cid := b.coreId
    let fid := b.cmdFifo
    let pcs := if role = .k0 then w7K0BootHaltPcs else w7K1BootHaltPcs
    ∃ c₁ sh₁,
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ [.fifoPop fid (encodeBioOnlyKeccakCmd .halt), .halt] pcs ∧
      c₁.trapped = true ∧ c₁.pc = b.haltPc ∧ c₁.regs.get .sp = 0x0b30#32 ∧
      (sh₁.imems.get cid).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
      (sh₁.fifos.get fid).entries = rest ∧
      BioFullImemLoaded (bioOnlyImg role) (sh₁.imems.get cid) := by
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6,
    _ | ⟨k7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hclks
  let b := MlDsa1BioBinary.bioOnly role
  let cid := b.coreId
  let fid := b.cmdFifo
  have hFidEq : fid = cid := by rcases hRole with rfl | rfl <;> rfl
  have hcode0 := mldsa1Bio_codeMatches_of_imemLoaded cid sh₀ b hIm.1
  have hSubStart : SubImageAt (bioImageTextBytes (bioOnlyImg role)) w7KeccakStartSubr 0#32 0#32 :=
    by
    rcases hRole with rfl | rfl <;> exact subImageAt_of_checkBio (by decide +kernel)
  have hHwCnt : regionsHwCount (bioOnlyImg role).textRegions ≤ 1308 := by
    rcases hRole with rfl | rfl <;> decide
  have hTxtSz : (bioImageTextBytes (bioOnlyImg role)).size ≤ (0x0b4c#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨hrel0, hloc0⟩ := mkRelWords (cid := cid) (c := c₀) (sh := sh₀) (addr := 0x0b4c#32)
    (n := 1) hReady.2.1 hReady.2.2.1 (by rw [hReady.1]; decide) hcode0
    (by decide) (by decide) hTxtSz
  rw [hReady.1, show Int64.ofBitVec ((0#32 : BitVec 32).zeroExtend 64) = 0 by decide] at hrel0
  let oldW : BitVec 32 := bioReadWord32 cid sh₀ 0x0b4c#32
  have hRbw : readBioWords cid sh₀ 0x0b4c#32 1 = [oldW] := rfl
  rw [hRbw] at hrel0 hloc0
  obtain ⟨cA, shA, ksA, hIoA, hrelA, hpcA, hPostA, _, hoffA⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = c₀.toScratchRegFile.set .sp 0x0b30#32 ∧
        (ms.data.dmem =⋆ Eq ((words32ToBytes [0#32]).At 0x0b4c#32) ⋆ Std.ExtHashMap.emp))
      hSubStart w7KeccakStartSubr_pure hrel0 hloc0
      (w7KeccakStart_ev c₀.toScratchRegFile oldW)
  have hcApc : cA.pc = 0x000c#32 := pc_of_rel_eq hrelA hpcA
  have hOffNot : ∀ i : Nat, i < 0x2d3 →
      ∀ b < 4, BitVec.ofNat 32 (4 * i + b) ∉ (words32ToBytes [oldW]).At 0x0b4c#32 := by
    intro i hi b hb hmem
    rw [_root_.mem_At_iff] at hmem
    rcases hmem with ⟨k, hk, hEq⟩
    have hk4 : k < 4 := by simpa [words32ToBytes, u32ToLEBytes] using hk
    have htn := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    omega
  have hWAddr : ∀ (k : Nat), k < 1024 → ∀ b < 4,
      0#20 ++ BitVec.ofNat 10 k ++ 0#2 + BitVec.ofNat 32 b = BitVec.ofNat 32 (4 * k + b) := by
    intro k hk b hb
    have hbase : (0#20 ++ BitVec.ofNat 10 k ++ 0#2).toNat = 4 * k := by
      simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hk,
        Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, hbase, BitVec.toNat_ofNat]
    omega
  have hImA : BioFullImemLoaded (bioOnlyImg role) (shA.imems.get cid) := by
    have hTxtLen : (bioImageTextWords (bioOnlyImg role)).length ≤ 0x2d3 := by
      have := bioImageTextWords_length_le (bioOnlyImg role)
      omega
    have hRoLen : (bioOnlyImg role).rodataBase / 4 + (bioOnlyImg role).rodataWords.length ≤ 0x2d3
      := by
      rcases hRole with rfl | rfl <;> decide +kernel
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · exact (hoffA.2.1 (BitVec.ofNat 10 i) fun b hb => by
        dsimp only; rw [hWAddr i (by omega) b hb]; exact hOffNot i (by omega) b hb).trans (hIm.1 i
          hi)
    · exact (hoffA.2.1 (BitVec.ofNat 10 ((bioOnlyImg role).rodataBase / 4 + i)) fun b hb => by
        dsimp only; rw [hWAddr ((bioOnlyImg role).rodataBase / 4 + i) (by omega) b hb]
        exact hOffNot ((bioOnlyImg role).rodataBase / 4 + i) (by omega) b hb).trans (hIm.2 i hi)
  have hSlotA : (shA.imems.get cid).readWord (BitVec.ofNat 10 0x2d3) = 0#32 :=
    imem_readWord_of_rel_oneWord (widx := 0x2d3) (by decide) hrelA hPostA.2
  have hFA : (shA.fifos.get fid).entries = encodeBioOnlyKeccakCmd .halt :: rest := by
    simpa [applyBioIoOps] using
      ((congrArg (fun f : Vec4 BioFifo => (f.get fid).entries)
        (hIoA [k0, k1, k2] rfl).comm_eq.1).trans hFifo)
  obtain ⟨hwPop, hvalPop⟩ :
      ∃ h : 3 < (bioImageTextWords (bioOnlyImg role)).length,
        (bioImageTextWords (bioOnlyImg role))[3] =
          if role = .k0 then 0x461d8542#32 else 0x461d8546#32 := by
    rcases hRole with rfl | rfl <;> exact bioImageTextWord_of_getElem? (by decide +kernel)
  obtain ⟨dPop, hPopDec, hPopWf, hPopOp, hPopSz⟩ :
      ∃ d, bioDecode (bioFetchHalf cid shA (cA.pc &&& ~~~1#32))
        (bioFetchWord32 cid shA (cA.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADD .a0 .x0 (fifoReg fid) ∧
        d.size = 2 := by
    rw [hcApc, show (0x000c#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 3) by decide,
      bioFetchHalf_of_imemLoaded_0 hImA.1 hwPop (by decide),
      bioFetchWord32_of_imemLoaded_0 hImA.1 hwPop (by decide), hvalPop]
    rcases hRole with rfl | rfl <;> exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoPop := coreIoExec_cmv_fifoPop_1bio (cid := cid) (c := cA) (sh := shA) (fid := fid)
    (rd := .a0) k3 hrelA.notTrapped hrelA.noPending hPopDec hPopWf hPopOp (by decide) (by decide)
      hFA
  dsimp only at hIoPop
  let cB : BioCoreState :=
    { cA with pc := ((cA.pc &&& ~~~1#32) + BitVec.ofNat 32 dPop.size) &&& ~~~1#32,
              regs := cA.regs.set .a0 (encodeBioOnlyKeccakCmd .halt) }
  let shB : BioSharedState := { shA with fifos := shA.fifos.set fid (shA.fifos.get fid).pop.2 }
  have hcBpc : cB.pc = 0x000e#32 := by simp [cB, hcApc, hPopSz]
  have hcodeB := bioCodeMatchesImage_of_coreIoExec_imemEq hrelA.codeEq hIoPop rfl
  have hrelB := mkRelEmpty (c := cB) (sh := shB) hrelA.notTrapped hrelA.noPending
    (by rw [hcBpc]; decide) hcodeB
  rw [hcBpc, show Int64.ofBitVec ((0x000e#32 : BitVec 32).zeroExtend 64) = 0x0e by decide] at hrelB
  have ha0B : cB.toScratchRegFile.get .a0 = encodeBioOnlyKeccakCmd .halt := by
    have h := hrelB.regsEq .a0 (by decide); dsimp only at h
    rw [h]; exact BioRegs.get_set_same (r := .a0) cA.regs (by decide) (by decide) _
  have hDecSub : ∃ (subr : ByteArray) (halt64 : Int64),
      SubImageAt (bioImageTextBytes (bioOnlyImg role)) subr 0#32 0x000e#32 ∧
      BioImagePureRv32eScratch subr 0x000e#32 ∧
      halt64 = Int64.ofBitVec (b.haltPc.zeroExtend 64) ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr 0x000e#32)
        (fun st => st.ms.pc = halt64 ∧ st.ms.data.regs.get .sp = cB.toScratchRegFile.get .sp ∧
          st.leak = [] ++ [.fetch 0x000e#32 2, .fetch 0x0010#32 4, .fetch 0x0014#32 4,
          .branch true])
        ⟨⟨⟨cB.toScratchRegFile, ∅, {}⟩, 0x0e⟩, []⟩ := by
    rcases hRole with rfl | rfl
    · exact ⟨w7K0HaltDecSubr, 0x0358, subImageAt_of_checkBio (by decide +kernel),
        w7K0HaltDecSubr_pure, by decide,
        w7KeccakHaltDec_ev w7K0HaltDecSubr 836 0x0358 (by decide) (by decide) (by decide)
          (by decide) cB.toScratchRegFile ha0B⟩
    · exact ⟨w7K1HaltDecSubr, 0x02c4, subImageAt_of_checkBio (by decide +kernel),
        w7K1HaltDecSubr_pure, by decide,
        w7KeccakHaltDec_ev w7K1HaltDecSubr 688 0x02c4 (by decide) (by decide) (by decide)
          (by decide) cB.toScratchRegFile ha0B⟩
  obtain ⟨decSubr, halt64, hSubDec, hPureDec, hHalt64, hEvDec⟩ := hDecSub
  obtain ⟨cC, shC, ksC, hIoC, hrelC, hpcC, hspC, _, hoffC⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs.get .sp = cB.toScratchRegFile.get .sp)
      hSubDec hPureDec hrelB (fun _ ha => by simp at ha) hEvDec
  have hcCpc : cC.pc = b.haltPc := pc_of_rel_eq hrelC (hpcC.trans hHalt64)
  have hImC : BioFullImemLoaded (bioOnlyImg role) (shC.imems.get cid) :=
    ⟨fun i hi => (hoffC.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImA.1 i hi),
     fun i hi => (hoffC.2.1 (BitVec.ofNat 10 ((bioOnlyImg role).rodataBase / 4 + i))
       fun _ _ h => by simp at h).trans (hImA.2 i hi)⟩
  have hSlotC : (shC.imems.get cid).readWord (BitVec.ofNat 10 0x2d3) = 0#32 :=
    (hoffC.2.1 (BitVec.ofNat 10 0x2d3) fun _ _ h => by simp at h).trans hSlotA
  have hHaltDec : bioDecode (bioFetchHalf cid shC (cC.pc &&& ~~~1#32))
      (bioFetchWord32 cid shC (cC.pc &&& ~~~1#32)) = none := by
    rcases hRole with rfl | rfl
    · obtain ⟨hw, hv⟩ : ∃ h : 214 < (bioImageTextWords w7_k0).length,
          (bioImageTextWords w7_k0)[214] = 0#32 := bioImageTextWord_of_getElem? (by decide +kernel)
      rw [hcCpc, show ((MlDsa1BioBinary.bioOnly .k0).haltPc &&& ~~~1#32) =
          BitVec.ofNat 32 (4 * 214) by decide,
        bioFetchHalf_of_imemLoaded_0 hImC.1 hw (by decide),
        bioFetchWord32_of_imemLoaded_0 hImC.1 hw (by decide)]
      dsimp only [bioOnlyImg]
      rw [hv]
      decide
    · obtain ⟨hw, hv⟩ : ∃ h : 177 < (bioImageTextWords w7_k1).length,
          (bioImageTextWords w7_k1)[177] = 0#32 := bioImageTextWord_of_getElem? (by decide +kernel)
      rw [hcCpc, show ((MlDsa1BioBinary.bioOnly .k1).haltPc &&& ~~~1#32) =
          BitVec.ofNat 32 (4 * 177) by decide,
        bioFetchHalf_of_imemLoaded_0 hImC.1 hw (by decide),
        bioFetchWord32_of_imemLoaded_0 hImC.1 hw (by decide)]
      dsimp only [bioOnlyImg]
      rw [hv]
      decide
  have hIoHalt := coreIoExec_halt_trap (cid := cid) (c := cC) (sh := shC) k7
    hrelC.notTrapped hrelC.noPending hHaltDec
  have hIoAll := (((hIoA [k0, k1, k2] rfl).trans hIoPop).trans
    (hIoC [k4, k5, k6] rfl)).trans hIoHalt
  have hPcs : fetchPcsOfLeak [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
      .store 0x0b4c#32 .W32] ++ [cA.pc] ++
      fetchPcsOfLeak [.fetch 0x000e#32 2, .fetch 0x0010#32 4, .fetch 0x0014#32 4, .branch true] ++
      [cC.pc] = if role = .k0 then w7K0BootHaltPcs else w7K1BootHaltPcs := by
    rcases hRole with rfl | rfl <;>
      simp [fetchPcsOfLeak, w7K0BootHaltPcs, w7K1BootHaltPcs, hcApc, hcCpc, b,
        MlDsa1BioBinary.haltPc]
  have hOps : ([] ++ [BioIoOp.fifoPop fid (encodeBioOnlyKeccakCmd .halt)]) ++ [] ++ [.halt] =
      [BioIoOp.fifoPop fid (encodeBioOnlyKeccakCmd .halt), .halt] := rfl
  rw [hPcs, hOps] at hIoAll
  have hSpFinal : cC.regs.get .sp = 0x0b30#32 := by
    have h1 := hrelC.regsEq .sp (by decide)
    have h2 := hrelB.regsEq .sp (by decide); dsimp only at h2
    have h3 := hrelA.regsEq .sp (by decide)
    rw [← h1, hspC, h2, BioRegs.get_set_of_ne (r₁ := .a0) (r₂ := .sp) cA.regs (by decide) _,
      ← h3, hPostA.1]
    rfl
  have hFifoFinal : (shC.fifos.get fid).entries = rest := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get fid).entries)
      (hIoC [k4, k5, k6] rfl).comm_eq.1
    rw [h1]
    change ((shA.fifos.set fid (shA.fifos.get fid).pop.2).get fid).entries = rest
    rw [Vec4.get_set_same]
    cases hf : shA.fifos.get fid with
    | mk es lr =>
      rw [hf] at hFA
      dsimp only at hFA
      subst hFA
      rfl
  exact ⟨{ cC with trapped := true }, shC, hIoAll, rfl, hcCpc, hSpFinal, hSlotC, hFifoFinal, hImC⟩

/-- **`w7_k0` (Core 0, FIFO `x16`) Boot + Halt-Command Dispatch (`CoreIoExec 0`):**
8-step execution along `w7K0BootHaltPcs` from `CoreResetReady` to clean halt at `0x0358`. -/
theorem w7_k0_boot_halt_coreIoExec (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (rest : List (BitVec 32)) (clks : List (BitVec 30)) (hclks : clks.length = 8)
    (hReady : CoreResetReady c₀) (hIm : BioFullImemLoaded w7_k0 (sh₀.imems.get 0))
    (hFifo : (sh₀.fifos.get 0).entries = encodeBioOnlyKeccakCmd .halt :: rest) :
    ∃ c₁ sh₁,
      CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [.fifoPop 0 (encodeBioOnlyKeccakCmd .halt), .halt]
        w7K0BootHaltPcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x0358#32 ∧ c₁.regs.get .sp = 0x0b30#32 ∧
      (sh₁.imems.get 0).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
      (sh₁.fifos.get 0).entries = rest ∧ BioFullImemLoaded w7_k0 (sh₁.imems.get 0) :=
  w7_keccak_boot_halt_aux .k0 (.inl rfl) c₀ sh₀ rest clks hclks hReady hIm hFifo

/-- **`w7_k1` (Core 1, FIFO `x17`) Boot + Halt-Command Dispatch (`CoreIoExec 1`):**
8-step execution along `w7K1BootHaltPcs` from `CoreResetReady` to clean halt at `0x02c4`. -/
theorem w7_k1_boot_halt_coreIoExec (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (rest : List (BitVec 32)) (clks : List (BitVec 30)) (hclks : clks.length = 8)
    (hReady : CoreResetReady c₀) (hIm : BioFullImemLoaded w7_k1 (sh₀.imems.get 1))
    (hFifo : (sh₀.fifos.get 1).entries = encodeBioOnlyKeccakCmd .halt :: rest) :
    ∃ c₁ sh₁,
      CoreIoExec 1 c₀ sh₀ clks c₁ sh₁ [.fifoPop 1 (encodeBioOnlyKeccakCmd .halt), .halt]
        w7K1BootHaltPcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x02c4#32 ∧ c₁.regs.get .sp = 0x0b30#32 ∧
      (sh₁.imems.get 1).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
      (sh₁.fifos.get 1).entries = rest ∧ BioFullImemLoaded w7_k1 (sh₁.imems.get 1) :=
  w7_keccak_boot_halt_aux .k1 (.inr rfl) c₀ sh₀ rest clks hclks hReady hIm hFifo

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
