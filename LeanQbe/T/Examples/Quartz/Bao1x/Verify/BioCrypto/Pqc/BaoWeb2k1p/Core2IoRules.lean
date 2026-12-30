/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2BioBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 BIO IO 1-Step Rules (`c.mv` & `addi`, `FIFO{0,1,2}`, `x31`, `ev[28]`,
  Halt) (`Core2IoRules`)

1-step `CoreIoExec 2` rules for all 19 BIO IO / halt instructions of `baoweb_2k1p_768_c2`,
uniformly supporting both 32-bit `addi rd, rs, 0` and 16-bit compressed `c.mv rd, rs`
(`ADD rd x0 rs`):
- `core2_io_fifoPop`: pops from `FIFO{0,1,2}` (`fid ≠ 3`), preserving `FIFO3` & `eventBits`.
- `core2_io_fifoPush`: pushes to `FIFO2` (`fid = 2`), preserving `FIFO3` & `eventBits`.
- `core2_io_clkRead`: reads `x31`, preserving `fifos` & `eventBits`.
- `core2_io_evWait`: waits on `x30` (`ev[28]` = `FIFO2` empty), preserving `fifos` & `eventBits`.
- `core2_io_halt`: traps at `0x0c8` (`0x0000#16`), preserving `fifos` & `eventBits`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Hardware `FIFO2`-Empty Event (`ev[28]`, Slot 4, `level = 0, eq = true`) -/

/-- Exact `HOST_PROTOCOL.md` §2 hardware FIFO-empty event configuration for Core 2:
slot 4 (`FIFO2`, `s / 2 = 2`) fires bit 28 (`0x1000_0000`) when `FIFO2.level == 0`. -/
def Core2Fifo2EmptyEvCfg (cfg : FifoEventConfig) : Prop :=
  cfg.eqMask.getLsbD 4 = true ∧ cfg.level4 = 0#4

theorem core2Fifo2Empty_enables_ev28 {sh : BioSharedState}
    (hcfg : Core2Fifo2EmptyEvCfg sh.fifoEvents)
    (hempty : (sh.fifos.get ⟨2, by decide⟩).entries = []) :
    (0x10000000#32 &&& sh.aggregatedEvents) ≠ 0#32 := by
  intro h
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 28) h
  have hlv : (sh.fifos.get ⟨2, by decide⟩).level = 0#4 := by
    unfold BioFifo.level; rw [hempty]; rfl
  have hfire : (evalFifoEventBits sh.fifos sh.fifoEvents).getLsbD 4 = true := by
    unfold evalFifoEventBits
    simp only [FifoEventConfig.levelAt, hcfg.1, hcfg.2, hlv, beq_self_eq_true, Bool.and_self,
      Bool.true_or, ↓reduceIte]
    wnf_bv
  simp only [BioSharedState.aggregatedEvents, BitVec.getLsbD_and, BitVec.getLsbD_append,
    BitVec.getLsbD_zero, show (0x10000000#32 : BitVec 32).getLsbD 28 = true by decide,
    show ¬ (28 < 24) by omega, ↓reduceIte, show 28 - 24 = 4 from rfl, hfire] at hbit
  cases hbit

/-! ## 2. Clean 1-Step `CoreIoExec 2` Rules for `c.mv` (`ADD rd x0 rs`) & `addi` -/

/-- Decidable O(1) check that `pc` inside `core2ImemWords` decodes via `bioDecode` to a
`bioWellFormedInstr` of byte size `sz` and instruction `ins`. -/
def checkCore2BioWf (pc sz : Nat) (ins : Instr) : Bool :=
  if pc < 1880 && pc + sz ≤ 1880 && pc % 2 == 0 then
    match bioDecode
      (if pc % 4 == 0 then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
       else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16)
      (if sz == 4 then core2ImemWords.getD (pc / 4) 0#32
       else 0#16 ++ (if pc % 4 == 0 then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
         else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16)) with
    | some d =>
      bioWellFormedInstr d && decide (d.size = sz) && decide (d.instr = ins) &&
      (if sz == 4 then pc % 4 == 0 else true)
    | none => false
  else false

private theorem bioDecode_at_core2 {sh : BioSharedState} (him : Core2ImemLoaded sh.imems)
    {pc sz : Nat} {ins : Instr} (hchk : checkCore2BioWf pc sz ins = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf 2 sh (BitVec.ofNat 32 pc &&& ~~~1#32))
        (bioFetchWord32 2 sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = sz ∧ d.instr = ins := by
  unfold checkCore2BioWf at hchk
  split at hchk
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hpcLt, hfit⟩, heven⟩
    have hpcAl : BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by wnf_omega
    rw [hpcAl]
    have hi : pc / 4 < 560 := by omega
    have hlen := core2ImemWords_length
    have hget : core2ImemWords.getD (pc / 4) 0#32 = core2ImemWords[pc / 4]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hlen, hi]
    have hlw : bioReadWord32 2 sh (BitVec.ofNat 32 (4 * (pc / 4))) =
        core2ImemWords.getD (pc / 4) 0#32 := by
      have htop : ((BitVec.ofNat 32 (4 * (pc / 4)) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
        wnf_omega
      unfold bioReadWord32 routeAddr; dsimp only; rw [htop]
      have hidx : ((BitVec.ofNat 32 (4 * (pc / 4)) &&& ~~~3#32).extractLsb' 2 10) =
          BitVec.ofNat 10 (pc / 4) := by
        have h1 : (BitVec.ofNat 32 (4 * (pc / 4)) &&& ~~~3#32).toNat = 4 * (pc / 4) := by wnf_omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]; omega
      rw [hidx, hget]; exact him (pc / 4) (by change pc / 4 < core2ImemWords.length; omega)
    have hlw2 : bioReadWord32 2 sh (BitVec.ofNat 32 (4 * (pc / 4)) + 2#32) =
        core2ImemWords.getD (pc / 4) 0#32 := by
      rw [← hlw]; unfold bioReadWord32 routeAddr
      rw [show (BitVec.ofNat 32 (4 * (pc / 4)) + 2#32) &&& ~~~3#32 =
        BitVec.ofNat 32 (4 * (pc / 4)) &&& ~~~3#32 by wnf_omega]
    have hb0 : (BitVec.ofNat 32 (4 * (pc / 4))).getLsbD 1 = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]; omega
    have hb2 : (BitVec.ofNat 32 (4 * (pc / 4)) + 2#32).getLsbD 1 = true := by
      simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    have hfh : bioFetchHalf 2 sh (BitVec.ofNat 32 pc) =
        if (pc % 4 == 0) = true then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
        else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16 := by
      by_cases h4 : pc % 4 = 0
      · have hpcW : BitVec.ofNat 32 pc = BitVec.ofNat 32 (4 * (pc / 4)) := by congr 1; omega
        rw [hpcW]; unfold bioFetchHalf bioReadHalf; rw [hlw, hb0]
        simp [h4]
      · have hpcW : BitVec.ofNat 32 pc = BitVec.ofNat 32 (4 * (pc / 4)) + 2#32 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hpcW]; unfold bioFetchHalf bioReadHalf; rw [hlw2, hb2]
        simp [h4]
    cases hd : bioDecode
        (if (pc % 4 == 0) = true then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
         else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16)
        (if (sz == 4) = true then core2ImemWords.getD (pc / 4) 0#32
         else 0#16 ++ if (pc % 4 == 0) =
           true then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
           else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16) with
    | none => rw [hd] at hchk; cases hchk
    | some d =>
      rw [hd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hwf, hsz⟩, hins⟩, hal4⟩
      have hsz24 : sz = 2 ∨ sz = 4 := by have := (bioDecode_spec hd).2.2.1; omega
      rcases hsz24 with rfl | rfl
      · have hlo16 : ((if (pc % 4 == 0) =
          true then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
            else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16).extractLsb' 0 2 == 3#2) =
              false := by
          by_cases h32 : ((if (pc % 4 == 0) =
            true then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
              else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16).extractLsb' 0 2 == 3#2) =
                true
          · exfalso
            unfold bioDecode at hd; rw [ite_eq_left h32] at hd
            cases hdec : decode32 .RV32 _ with
            | none => rw [hdec] at hd; cases hd
            | some i0 =>
              rw [hdec] at hd; dsimp only at hd; by_cases hs : (!isBioSupportedOp i0.op) = true
              · rw [ite_eq_left hs] at hd; cases hd
              · rw [ite_eq_right hs] at hd; cases hd; cases hsz
          · exact Bool.eq_false_iff.mpr h32
        rw [hfh]
        have heq : bioDecode
            (if (pc % 4 == 0) = true then (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16
             else (core2ImemWords.getD (pc / 4) 0#32).extractLsb' 16 16)
            (bioFetchWord32 2 sh (BitVec.ofNat 32 pc)) = some d := by
          rw [← hd]; unfold bioDecode; simp only [hlo16, Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, heq, hwf, hsz, hins⟩
      · have hal4' : pc % 4 = 0 := by simpa using hal4
        have hpcW : BitVec.ofNat 32 pc = BitVec.ofNat 32 (4 * (pc / 4)) := by congr 1; omega
        have hfw : bioFetchWord32 2 sh (BitVec.ofNat 32 pc) = core2ImemWords.getD (pc / 4) 0#32 :=
          by
          rw [hpcW]; unfold bioFetchWord32 bioReadHalf; rw [hlw, hlw2, hb0, hb2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          generalize core2ImemWords.getD (pc / 4) 0#32 = w; wnf_bv
        rw [hfh, hfw]
        exact ⟨d, by simpa using hd, hwf, hsz, hins⟩
  · cases hchk

private theorem stepCoreCleanOp_cmv_eq_mv (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd rs : Reg) (sz : Nat) :
    stepCoreCleanOp 2 c sh env (.ADD rd .x0 rs) sz =
      stepCoreCleanOp 2 c sh env (.ADDI rd rs (.int64 0)) sz := by
  have hrm : archFifoRdMask (.ADD rd .x0 rs) = archFifoRdMask (.ADDI rd rs (.int64 0)) := by
    unfold archFifoRdMask opSrcRegs; cases rs <;> rfl
  have her : archEventRd (.ADD rd .x0 rs) = archEventRd (.ADDI rd rs (.int64 0)) := by
    unfold archEventRd opSrcRegs; cases rs <;> rfl
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 rs) =
      checkArchReadBlock c sh (.ADDI rd rs (.int64 0)) := by
    unfold checkArchReadBlock; rw [hrm, her]
  have hvol : archHasSideEffectOrVolatileRead (.ADD rd .x0 rs) =
      archHasSideEffectOrVolatileRead (.ADDI rd rs (.int64 0)) := by
    unfold archHasSideEffectOrVolatileRead opSrcRegs; cases rs <;> rfl
  have hrd : opArchRd (.ADD rd .x0 rs) = opArchRd (.ADDI rd rs (.int64 0)) := rfl
  have hev : archEvalRegs 2 c sh env (.ADD rd .x0 rs) =
      archEvalRegs 2 c sh env (.ADDI rd rs (.int64 0)) := by
    unfold archEvalRegs opSrcRegs; simp only
    have hx0 : ¬ ((Reg.x0).toNat ≥ 16) := by decide
    simp only [hx0, ↓reduceIte]
  have hdp : ∀ s pc rd?,
      execBioDatapathOp 2 s (archEvalRegs 2 c sh env (.ADDI rd rs (.int64 0))) pc
        (.ADD rd .x0 rs) sz rd? =
      execBioDatapathOp 2 s (archEvalRegs 2 c sh env (.ADDI rd rs (.int64 0))) pc
        (.ADDI rd rs (.int64 0)) sz rd? := fun s pc rd? => by
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.interp!, Config.bits, Xlen.bits, MachineData.setReg,
      evalBioEffects, isFenceOp]
    have h0 : (archEvalRegs 2 c sh env (.ADDI rd rs (.int64 0))).get .x0 = 0#32 := rfl
    have heq : (archEvalRegs 2 c sh env (.ADDI rd rs (.int64 0))).get .x0 +
        (archEvalRegs 2 c sh env (.ADDI rd rs (.int64 0))).get rs =
        (archEvalRegs 2 c sh env (.ADDI rd rs (.int64 0))).get rs +
          (0 : Int64).toBitVec.setWidth 32 := by
      rw [h0, BitVec.zero_add, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero]
    rw [heq]; rfl
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, hrm, hev, hrd, hdp, hvol]

private theorem core2_gpioIrrel_of_cmv {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs : Reg}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 2 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd rs (.int64 0) ∨ d.instr.op = .ADD rd .x0 rs)
    (hrs : rs ≠ .x21)
    (hrd : rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) :
    BioCoreGpioIrrel 2 c sh := by
  refine core2_bioCoreGpioIrrel_of_clean hnt hnp hdec hwf ?_ ?_ ?_
  · rcases hop with h | h <;> rw [h]
    · dsimp only [opSrcRegs]; exact fun heq => hrs (Option.some.inj heq)
    · dsimp only [opSrcRegs]; decide
  · rcases hop with h | h <;> rw [h]
    · dsimp only [opSrcRegs]; decide
    · dsimp only [opSrcRegs]; exact fun heq => hrs (Option.some.inj heq)
  · rcases hop with h | h <;> rw [h]
    · unfold opArchRd bioDestReg; dsimp only; cases (rd == .x0) <;> simp [hrd]
    · unfold opArchRd bioDestReg; dsimp only; cases (rd == .x0) <;> simp [hrd]

/-- 1-step Core 2 BIO IO rule: **`FIFO{0,1,2}` pop** (both `addi rd, x{16..18}, 0` and
compressed `c.mv rd, x{16..18}`), strictly forbidding `FIFO3` (`fid ≠ 3`) and preserving
`Core2ImemLoaded`, `FIFO3`, and `eventBits`. -/
theorem core2_io_fifoPop {c : BioCoreState} {sh : BioSharedState}
    {pc sz : Nat} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    {ins : Instr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 pc)
    (him : Core2ImemLoaded sh.imems)
    (hchk : checkCore2BioWf pc sz ins = true)
    (hop : ins.op = .ADDI rd (fifoReg fid) (.int64 0) ∨ ins.op = .ADD rd .x0 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hfid3 : fid ≠ ⟨3, by decide⟩)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    CoreIoExec 2 c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh'
      [.fifoPop fid v] [c.pc] ∧
    Core2SafeOps [.fifoPop fid v] ∧
    (sh'.fifos.get fid).entries = rest ∧
    (∀ f' : FifoId, f' ≠ fid → sh'.fifos.get f' = sh.fifos.get f') ∧
    sh'.imems = sh.imems ∧ sh'.eventBits = sh.eventBits ∧ sh'.fifoEvents = sh.fifoEvents := by
  obtain ⟨d, hdec, hdwf, hdsz, hdi⟩ := bioDecode_at_core2 him hchk
  rw [← hpc] at hdec
  have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hv : (sh.fifos.get fid).pop.1 = v := by
    cases hf : sh.fifos.get fid with | mk es _ => simp only [hf] at hent; simp [BioFifo.pop, hent]
  have hstep : ∀ e : BioCoreEnv,
      stepCore 2 c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
                  regs := c.regs.set rd v },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed 2 c sh e hnt hnp hdec hdwf, hdsz, hdi]
    have hcl : stepCoreCleanOp 2 c sh e ins.op sz =
        stepCoreCleanOp 2 c sh e (.ADDI rd (fifoReg fid) (.int64 0)) sz := by
      rcases hop with h | h
      · rw [h]
      · rw [h, stepCoreCleanOp_cmv_eq_mv]
    rw [hcl]
    have hok := stepCoreCleanOp_mv_popFifo_ok 2 c sh e fid rd sz hrd0 hrd16 hr
    dsimp only at hok; rw [hv] at hok; exact hok
  have hfidNg : fifoReg fid ≠ .x21 := by
    rcases fid with ⟨n, hn⟩; have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [fifoReg]
  have hrdNg : rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 := by
    cases rd <;> first | exact absurd hrd16 (by decide) | decide
  have hio : CoreIoExec 2 c sh [clk]
      { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
               regs := c.regs.set rd v }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] :=
    CoreIoExec.single (by rw [hstep, hpc]; exact ⟨rfl, rfl⟩) hnt
      (noQuantumAccess_of_stepCore_nonQuantum 2 c sh clk
        (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
      (core2_gpioIrrel_of_cmv hnt hnp hdec hdwf (hdi ▸ hop) hfidNg hrdNg)
      (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  refine ⟨hio, fun o ho => by simp only [List.mem_singleton] at ho; subst ho; exact hfid3, ?_,
    fun f' hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl, rfl⟩
  simp only [Vec4.get_set_same]
  cases hf : sh.fifos.get fid with | mk es _ => simp only [hf] at hent; simp [BioFifo.pop, hent]

/-- 1-step Core 2 BIO IO rule: **`FIFO2` push** (`c.mv x18, rs` / `addi x18, rs, 0`),
strictly writing `FIFO2` (`fid = 2`) and preserving `FIFO3` and `eventBits`. -/
theorem core2_io_fifoPush2 {c : BioCoreState} {sh : BioSharedState}
    {pc sz : Nat} {rs : Reg} {es : List (BitVec 32)} {ins : Instr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 pc)
    (him : Core2ImemLoaded sh.imems)
    (hchk : checkCore2BioWf pc sz ins = true)
    (hop : ins.op = .ADDI .x18 rs (.int64 0) ∨ ins.op = .ADD .x18 .x0 rs)
    (hrs16 : rs.toNat < 16)
    (hent : (sh.fifos.get ⟨2, by decide⟩).entries = es) (hlen : es.length < bioFifoDepth) :
    let nextPc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := c.regs.get rs
    let sh' := { sh with fifos := sh.fifos.set ⟨2, by decide⟩ ((sh.fifos.get ⟨2,
                                                        by decide⟩).push v) }
    CoreIoExec 2 c sh [clk] { c with pc := nextPc } sh' [.fifoPush ⟨2, by decide⟩ v] [c.pc] ∧
    Core2SafeOps [.fifoPush ⟨2, by decide⟩ v] ∧
    (sh'.fifos.get ⟨2, by decide⟩).entries = es ++ [v] ∧
    (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh'.fifos.get f' = sh.fifos.get f') ∧
    sh'.imems = sh.imems ∧ sh'.eventBits = sh.eventBits ∧ sh'.fifoEvents = sh.fifoEvents := by
  obtain ⟨d, hdec, hdwf, hdsz, hdi⟩ := bioDecode_at_core2 him hchk
  rw [← hpc] at hdec
  let f2 : FifoId := ⟨2, by decide⟩
  have hwr : (sh.fifos.get f2).writable = true := by
    simp only [BioFifo.writable, decide_eq_true_eq, f2, hent]; exact hlen
  have hstep : ∀ e : BioCoreEnv,
      stepCore 2 c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set f2 ((sh.fifos.get f2).push (c.regs.get rs)) },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed 2 c sh e hnt hnp hdec hdwf, hdsz, hdi]
    have hcl : stepCoreCleanOp 2 c sh e ins.op sz =
        stepCoreCleanOp 2 c sh e (.ADDI .x18 rs (.int64 0)) sz := by
      rcases hop with h | h
      · rw [h]
      · rw [h, stepCoreCleanOp_cmv_eq_mv]
    rw [hcl]
    exact stepCoreCleanOp_mv_pushFifo_ok 2 c sh e f2 rs sz hrs16 hwr
  have hrsNg : rs ≠ .x21 := by cases rs <;> first | exact absurd hrs16 (by decide) | decide
  have hio : CoreIoExec 2 c sh [clk]
      { c with pc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 }
      { sh with fifos := sh.fifos.set f2 ((sh.fifos.get f2).push (c.regs.get rs)) }
      [.fifoPush f2 (c.regs.get rs)] [c.pc] :=
    CoreIoExec.single (by rw [hstep, hpc]; exact ⟨rfl, rfl⟩) hnt
      (noQuantumAccess_of_stepCore_nonQuantum 2 c sh clk
        (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
      (core2_gpioIrrel_of_cmv hnt hnp hdec hdwf (hdi ▸ hop) hrsNg (by decide))
      (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  refine ⟨hio, fun o ho => by simp only [List.mem_singleton] at ho; subst ho
                              simp [isCore2SafeOp], ?_,
    fun f' hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl, rfl⟩
  dsimp only
  change ((sh.fifos.set f2 ((sh.fifos.get f2).push (c.regs.get rs))).get f2).entries =
    es ++ [c.regs.get rs]
  rw [Vec4.get_set_same, BioFifo.push, ite_eq_left hwr]
  exact congrArg (· ++ _) hent

/-- 1-step Core 2 BIO IO rule: **`x31` cycle read** (`c.mv rd, x31`). -/
theorem core2_io_clkRead {c : BioCoreState} {sh : BioSharedState}
    {pc sz : Nat} {rd : Reg} {ins : Instr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 pc)
    (him : Core2ImemLoaded sh.imems)
    (hchk : checkCore2BioWf pc sz ins = true)
    (hop : ins.op = .ADDI rd .x31 (.int64 0) ∨ ins.op = .ADD rd .x0 .x31)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let clkId := 2#2 ++ clk
    CoreIoExec 2 c sh [clk] { c with pc := nextPc, regs := c.regs.set rd clkId } sh
      [.clkRead clkId] [c.pc] ∧
    Core2SafeOps [.clkRead clkId] := by
  obtain ⟨d, hdec, hdwf, hdsz, hdi⟩ := bioDecode_at_core2 him hchk
  rw [← hpc] at hdec
  have hstep : stepCore 2 c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
                regs := c.regs.set rd (2#2 ++ clk) }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed 2 c sh _ hnt hnp hdec hdwf, hdsz, hdi]
    have hcl : stepCoreCleanOp 2 c sh { quantum := false, clkCount := clk } ins.op sz =
        stepCoreCleanOp 2 c sh
          { quantum := false, clkCount := clk } (.ADDI rd .x31 (.int64 0)) sz := by
      rcases hop with h | h
      · rw [h]
      · rw [h, stepCoreCleanOp_cmv_eq_mv]
    rw [hcl]
    exact stepCoreCleanOp_readClkId 2 c sh { quantum := false, clkCount := clk } rd sz hrd0 hrd16
  have hrdNg : rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 := by
    cases rd <;> first | exact absurd hrd16 (by decide) | decide
  exact ⟨CoreIoExec.single (by rw [hstep, hpc]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 2 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (core2_gpioIrrel_of_cmv hnt hnp hdec hdwf (hdi ▸ hop) (by decide) hrdNg)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl),
    fun o ho => by simp only [List.mem_singleton] at ho; subst ho; trivial⟩

/-- 1-step Core 2 BIO IO rule: **`x30` event wait** (`c.mv x14, x30` at `0x98`) when ready
(e.g. `eventMask = 0x1000_0000` and `FIFO2` is empty under `Core2Fifo2EmptyEvCfg`). -/
theorem core2_io_evWait {c : BioCoreState} {sh : BioSharedState}
    {pc sz : Nat} {rd : Reg} {ins : Instr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 pc)
    (him : Core2ImemLoaded sh.imems)
    (hchk : checkCore2BioWf pc sz ins = true)
    (hop : ins.op = .ADDI rd .x30 (.int64 0) ∨ ins.op = .ADD rd .x0 .x30)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    CoreIoExec 2 c sh [clk] { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] ∧
    Core2SafeOps [.evWait c.eventMask sh.aggregatedEvents] := by
  obtain ⟨d, hdec, hdwf, hdsz, hdi⟩ := bioDecode_at_core2 him hchk
  rw [← hpc] at hdec
  have hstep : ∀ e : BioCoreEnv,
      stepCore 2 c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
                  regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed 2 c sh e hnt hnp hdec hdwf, hdsz, hdi]
    have hcl : stepCoreCleanOp 2 c sh e ins.op sz =
        stepCoreCleanOp 2 c sh e (.ADDI rd .x30 (.int64 0)) sz := by
      rcases hop with h | h
      · rw [h]
      · rw [h, stepCoreCleanOp_cmv_eq_mv]
    rw [hcl]
    exact stepCoreCleanOp_eventWait_ok 2 c sh e rd sz hrd0 hrd16 hready
  have hrdNg : rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 := by
    cases rd <;> first | exact absurd hrd16 (by decide) | decide
  exact ⟨CoreIoExec.single (by rw [hstep, hpc]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 2 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (core2_gpioIrrel_of_cmv hnt hnp hdec hdwf (hdi ▸ hop) (by decide) hrdNg)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl),
    fun o ho => by simp only [List.mem_singleton] at ho; subst ho; trivial⟩

/-- 1-step Core 2 BIO halt trap at `0x0c8` (`.word 0x00000000` inside `.L_cmd_halt`). -/
theorem core2_io_halt_0xc8 {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0c8#32)
    (him : Core2ImemLoaded sh.imems) :
    CoreIoExec 2 c sh [clk] { c with trapped := true } sh [.halt] [0x0c8#32] ∧
    Core2SafeOps [.halt] := by
  have hw50 : core2ImemWords.getD 50 0#32 = 0#32 := by decide
  have hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 2 sh (c.pc &&& ~~~1#32)) = none := by
    have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * 50) := by rw [hpc]; decide
    have hlw : bioReadWord32 2 sh (BitVec.ofNat 32 (4 * 50)) = 0#32 := by
      have htop : ((BitVec.ofNat 32 (4 * 50) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by decide
      unfold bioReadWord32 routeAddr; dsimp only; rw [htop]
      have hidx : ((BitVec.ofNat 32 (4 * 50) &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 50 :=
        by decide
      rw [hidx]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [him 50 (by change 50 < core2ImemWords.length; rw [core2ImemWords_length]; decide)]
      change core2ImemWords[50]'(by rw [core2ImemWords_length]; decide) = 0#32
      simpa [List.getD_eq_getElem?_getD, core2ImemWords_length] using hw50
    have hfh : bioFetchHalf 2 sh (BitVec.ofNat 32 (4 * 50)) = 0#16 := by
      unfold bioFetchHalf bioReadHalf; rw [hlw]; decide
    rw [hpcAl, hfh]; unfold bioDecode; rfl
  exact ⟨hpc ▸ coreIoExec_halt_trap clk hnt hnp hdec,
    fun o ho => by simp only [List.mem_singleton] at ho; subst ho; trivial⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
