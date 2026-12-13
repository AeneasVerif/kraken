/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.BranchStreamRefines

/-!
# M3 Shard 3: `Zmmul` (`MUL`, `MULH`, `MULHSU`, `MULHU`) Refinement (`MulRefines`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.MulRefines`)

Proves single-instruction multi-cycle refinement from `CleanBoundary.readyLdRs1` (unblocked read
phase) for all four RV32M `Zmmul` multiply instructions (`MUL`, `MULH`, `MULHSU`, `MULHU`) via
S3's `PicoFastMul.picoFastMul_pipeline_spec`:
- Under `bioRefinableInstr` (`noMulFifo`), `bioFifoRdMask d = 0#4` so none of the 4 `ld_rs1`
  cycles pop any FIFO (`shared` is unchanged across cycles 1–4).
- Word-aligned `pc32` (`nextPc[1] = 0`): prefetch runs `mem_state: 0 → 1 → 3 → 3 → 3`, landing
  at `cpuStateFetch` with `FetchMemInv.prefetchedRaw` + `FetchWbState.normal`.
- Unaligned `pc32` (`nextPc[1] = 1`): since every `MUL*` is 32-bit, `PhwInvNext.2` supplies
  `prefetched_high_word = 1, clear_phw_q = 0, mem_16bit_buffer = bioFetchHalf nextPc`, so
  prefetch enters `mem_state = 1, mem_valid = 0` on cycle 1 and holds across cycles 2–4, landing
  at `cpuStateFetch` with `FetchMemInv.phwPending` + `FetchWbState.normal`.
- Writeback (immediate commit, `pendingWb`, or `stalledPureWb`) is dispatched uniformly via
  `writeback_dispatch` with `pcpi_timeout_counter = 0xc#4 ≠ 0#4`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

public section

/-! ## 1. `MUL*` Static Properties & Memory Helpers -/

private theorem bv32_bit1_extract_mul (pc : BitVec 32) :
    ((pc.extractLsb' 1 31).extractLsb' 0 1 != 0#1) = pc.getLsbD 1 := by
  rw [extract_extract pc (by decide), QuartzSimp.bv1_extract_eq_ofBool,
    QuartzSimp.bv1_ofBool_ne_zero]

private theorem bv32_getElem1_eq_mul {pc : BitVec 32} {b : Bool} (h : pc.getLsbD 1 = b) :
    pc[1] = b := by
  rw [← BitVec.getLsbD_eq_getElem]; exact h

private theorem picoExpandRvc_lo7_mul (m : BitVec 32) :
    (picoExpandRvc m).extractLsb' 0 7 = m.extractLsb' 0 7 := by
  have h12 : ∀ (x : BitVec 20),
      (x ++ m.extractLsb' 0 12).extractLsb' 0 7 = m.extractLsb' 0 7 := fun x => by
    rw [extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hI : ∀ (a : BitVec 12) (b : BitVec 5) (c : BitVec 3),
      (a ++ (b ++ (c ++ m.extractLsb' 0 12))).extractLsb' 0 7 = m.extractLsb' 0 7 := fun a b c => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hR : ∀ (a : BitVec 7) (b : BitVec 10) (c : BitVec 3),
      (a ++ (b ++ (c ++ m.extractLsb' 0 12))).extractLsb' 0 7 = m.extractLsb' 0 7 := fun a b c => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hS : ∀ (a : BitVec 7) (b : BitVec 10) (c : BitVec 3) (d : BitVec 5),
      (a ++ (b ++ (c ++ (d ++ m.extractLsb' 0 7)))).extractLsb' 0 7 = m.extractLsb' 0 7 :=
        fun a b c d => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  have hB : ∀ (a : BitVec 1) (b : BitVec 6) (c : BitVec 10) (d : BitVec 3) (e : BitVec 4)
      (f : BitVec 1),
      (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ m.extractLsb' 0 7)))))).extractLsb' 0 7 =
        m.extractLsb' 0 7 := fun a b c d e f => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  rcases QuartzSimp.bv2_cases (m.extractLsb' 0 2) with hq | hq | hq | hq
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hS]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · by_cases hr : m.extractLsb' 7 5 = 2#5
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hr, hI]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, beq_false_of_ne hr, h12]
    · rcases QuartzSimp.bv2_cases (m.extractLsb' 10 2) with hs | hs | hs | hs
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hR]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hR]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hI]
      · by_cases h10 : m.extractLsb' 10 3 = 3#3
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, h10, hR]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, beq_false_of_ne h10]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hB]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hB]
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hR]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb | hb
      · by_cases hr2 : m.extractLsb' 2 5 = 0#5
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, hI]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, beq_false_of_ne hr2, hR]
      · by_cases hr2 : m.extractLsb' 2 5 = 0#5
        · by_cases hrd : m.extractLsb' 7 5 = 0#5
          · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, hrd]
          · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, beq_false_of_ne hrd, hI]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, beq_false_of_ne hr2, hR]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hS]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
  · simp [picoExpandRvc, expandRvcMemEval, hq]

private theorem mul_is_32bit {w : BitVec 32} {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} {k : MulKind} {rd rs1 rs2 : Reg}
    (hlo : w.extractLsb' 0 16 = lo16)
    (hmul : decodeMulKind (picoExpandRvc w) = some k)
    (hdec : bioDecode lo16 full32 = some d)
    (hop : d.instr.op = mulKindToOp k rd rs1 rs2) :
    lo16.extractLsb' 0 2 = 3#2 ∧ d.size = 4 ∧
    d.rd = (if rd == .x0 then none else some rd) := by
  have hop33 : (picoExpandRvc w).extractLsb' 0 7 = 0x33#7 := by
    dsimp only [decodeMulKind, isPcpiMulOpcode] at hmul
    cases h : ((picoExpandRvc w).extractLsb' 0 7 == 0x33#7)
    · simp only [h, Bool.false_and, Bool.not_false, ↓reduceIte] at hmul; cases hmul
    · exact of_decide_eq_true h
  have hw7 : w.extractLsb' 0 7 = 0x33#7 := (picoExpandRvc_lo7_mul w).symm.trans hop33
  have h32 : lo16.extractLsb' 0 2 = 3#2 := by
    subst hlo
    have h2a : (w.extractLsb' 0 16).extractLsb' 0 2 = w.extractLsb' 0 2 :=
      extract_extract w (by decide)
    have h2b : (w.extractLsb' 0 7).extractLsb' 0 2 = w.extractLsb' 0 2 :=
      extract_extract w (by decide)
    exact h2a.trans (h2b.symm.trans (by rw [hw7]; rfl))
  have hbeq : (lo16.extractLsb' 0 2 == 3#2) = true := by rw [h32]; rfl
  dsimp only [bioDecode] at hdec
  simp only [hbeq, ↓reduceIte] at hdec
  cases hd : decode32 .RV32 full32 with
  | none => rw [hd] at hdec; cases hdec
  | some ins =>
    rw [hd] at hdec
    cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
    subst hdec; dsimp only at hop ⊢
    refine ⟨h32, rfl, ?_⟩
    rw [hop]; cases k <;> rfl

/-- Under `bioRefinableInstr`, any `MUL*` has `bioFifoRdMask d = 0#4`. -/
private theorem mul_fifoRdMask_zero {d : DecodedBioInstr} {k : MulKind} {rd rs1 rs2 : Reg}
    (hop : d.instr.op = mulKindToOp k rd rs1 rs2)
    (href : bioRefinableInstr d = true) :
    bioFifoRdMask d = 0#4 := by
  have hmul : isMulOp d.instr.op = true := by rw [hop]; cases k <;> rfl
  dsimp only [bioRefinableInstr] at href
  rw [hmul] at href
  simp only [↓reduceIte] at href
  have h1 : (regToFifo? d.raddr1).isSome = false := by
    revert href; cases (regToFifo? d.raddr1).isSome <;> simp
  have h2 : (regToFifo? d.raddr2).isSome = false := by
    revert href; cases (regToFifo? d.raddr2).isSome <;> simp
  dsimp only [bioFifoRdMask]
  cases hr1 : d.raddr1 <;> rw [hr1] at h1 <;>
    first | exact absurd h1 (by decide)
          | (cases hr2 : d.raddr2 <;> rw [hr2] at h2 <;>
              first | exact absurd h2 (by decide) | rfl)

/-- Single opaque-output `cpuStateLdRs1` step for a `MUL*` cycle (`instr_trap = 1#1`,
`instr_ecall_ebreak = 0#1`, `mem_do_rinst = 0#1`, `bioFifoRdMask d = 0#4`).
Returning an existentially quantified `q'` prevents nested `picoRv32EvalStep` unfolding across
the 4 multiplier cycles! -/
private theorem mul_ldRs1_step (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (mr : Bool) {d : DecodedBioInstr}
    (nextPc : BitVec 32) (pcpiRdy pcpiWr : BitVec 1) (pcpiRd : BitVec 32)
    (hregs : absBioRegs q.cpuregs.regs = core.regs)
    (hgm : q.cpuregs.gpio_mask = core.gpioMask)
    (hem : q.cpuregs.event_mask = core.eventMask)
    (htrap : q.core.exec.trap = 0#1)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hls : q.core.exec.latched_store = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hto : q.core.exec.pcpi_timeout = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hmulOut : (picoFastMulEvalOut q.pcpi_mul).pcpi_ready = pcpiRdy ∧
      (picoFastMulEvalOut q.pcpi_mul).pcpi_wr = pcpiWr ∧
      (picoFastMulEvalOut q.pcpi_mul).pcpi_wait = 0#1 ∧
      (picoFastMulEvalOut q.pcpi_mul).pcpi_rd = pcpiRd)
    (hnowr_m : q.core.mem.mem_valid = 0#1 ∨ q.core.mem.mem_instr = 1#1)
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (htrap1 : instrTrapEval q.core.dec = 1#1)
    (hecall0 : q.core.dec.flow.instr_ecall_ebreak = 0#1)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hcrb : checkReadBlock core shared env d = none)
    (hmask0 : bioFifoRdMask d = 0#4)
    (hmcDone : (memCombEval
      { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := 0#1, mem_ready := BitVec.ofBool mr
      , mem_rdata := (mkPicoCoreIn cid q shared env mr).mem_rdata }).mem_done = 0#1) :
    let evalRegs := buildKrakenEvalRegs cid core shared env d
    let tcNext := if q.core.exec.pcpi_valid != 0#1 then q.core.exec.pcpi_timeout_counter - 1#4
                  else 0xf#4
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env mr = (q', shared) ∧
      q'.cpuregs = q.cpuregs ∧
      q'.pcpi_mul = picoFastMulEvalNext q.pcpi_mul
        { resetn := 1#1, pcpi_valid := q.core.exec.pcpi_valid
        , pcpi_insn := q.core.exec.pcpi_insn
        , pcpi_rs1 := q.core.exec.reg_op1, pcpi_rs2 := q.core.exec.reg_op2 } ∧
      q'.core.exec.trap = 0#1 ∧
      q'.core.exec.cpu_state = (if pcpiRdy != 0#1 then cpuStateFetch else cpuStateLdRs1) ∧
      q'.core.exec.pcpi_valid = BitVec.ofBool (!(pcpiRdy != 0#1)) ∧
      q'.core.exec.pcpi_timeout_counter = tcNext ∧
      q'.core.exec.pcpi_timeout = 0#1 ∧
      q'.core.exec.reg_op1 = evalRegs.get d.raddr1 ∧
      q'.core.exec.reg_op2 = evalRegs.get d.raddr2 ∧
      q'.core.exec.reg_out = pcpiRd ∧
      q'.core.exec.latched_store = (if pcpiRdy != 0#1 then pcpiWr else 0#1) ∧
      q'.core.exec.latched_stalu = 0#1 ∧
      q'.core.exec.latched_branch = 0#1 ∧
      q'.core.exec.latched_rd = q.core.exec.latched_rd ∧
      q'.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q'.core.exec.pcpi_insn = q.core.exec.pcpi_insn ∧
      DecAllAgrees q'.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)) ∧
      q'.core.dec.decoder_trigger = 0#1 ∧
      q'.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool mr
        , mem_rdata := (mkPicoCoreIn cid q shared env mr).mem_rdata
        , mem := q.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
            , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := BitVec.ofBool mr
            , mem_rdata := (mkPicoCoreIn cid q shared env mr).mem_rdata }
        , next_mem_wordsize := q.core.mem.mem_wordsize
        , next_mem_do_prefetch := q.core.mem.mem_do_prefetch
        , next_mem_do_rinst := (if pcpiRdy != 0#1 then 1#1 else 0#1)
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
  let qDummy : PicoRv32State :=
    { core := { q.core with exec := { q.core.exec with
        trap := 0#1, pcpi_valid := 0#1, pcpi_timeout_counter := 0xf#4, pcpi_timeout := 0#1 } }
    , cpuregs := q.cpuregs
    , pcpi_mul := { q.pcpi_mul with active := 0#2 } }
  have hrmD : RegsAndMulInv qDummy core :=
    ⟨hregs, hgm, hem, rfl, rfl, rfl, by dsimp only [qDummy]; decide, rfl⟩
  have ⟨hwen, hfrd, _, _, hstall, hr1V, hr2V, hregs'⟩ :=
    ldRs1_regs_and_stall cid qDummy core shared env mr hrmD hcs hs2 hnoj hdec href
  rw [hcrb] at hstall
  dsimp only [Option.isSome] at hstall
  let inp := mkPicoCoreIn cid q shared env mr
  let wb := wbCombEval { resetn := inp.resetn, exec := q.core.exec, dec := q.core.dec }
  let regsIn : PicoRegsBioIn :=
    { reset_n := inp.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  have hnowr : ((picoRv32EvalStep q inp).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q inp).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && mr) = false := by
    dsimp only [picoRv32EvalStep]
    rcases hnowr_m with hv | hi
    · simp [hv]
    · simp [hi]
  have hstallQ : hwCoreStall shared env (picoRv32EvalStep q inp).2 = false := hstall
  have hfrdQ : (picoRv32EvalStep q inp).2.regfifo_rd = 0#4 := hfrd.trans hmask0
  have hstep : stepPicoCore cid q shared env mr = ((picoRv32EvalStep q inp).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstallQ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ mr hnowr, hfrdQ, popMaskedFifos_zero,
      applyHwWriteOutputsFromCore_eq_regsOut]
    exact congrArg (Prod.mk _) (applyHwWriteOutputs_wen_zero shared q.cpuregs regsIn hwen)
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  have hrst : inp.resetn = 1#1 := rfl
  have hrdy : inp.mem_ready = BitVec.ofBool mr := rfl
  have htcF : (q.core.exec.pcpi_timeout_counter == 0#4) = false := beq_false_of_ne hptc
  have htcNe : (q.core.exec.pcpi_timeout_counter != 0#4) = true := by simp [bne, htcF]
  have hr1Q : (if q.core.dec.decoded_rs1 != 0#5 then
      (picoRegsBioEvalOut q.cpuregs
        { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
        , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
        , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
        , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
        , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
        , aggregated_events := inp.aggregated_events, core_id := inp.core_id
        , clk_count := inp.clk_count }).rdata1 else 0#32) =
      (buildKrakenEvalRegs cid core shared env d).get d.raddr1 := hr1V
  have hr2Q : (if q.core.dec.decoded_rs2 != 0#5 then
      (picoRegsBioEvalOut q.cpuregs
        { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
        , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
        , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
        , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
        , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
        , aggregated_events := inp.aggregated_events, core_id := inp.core_id
        , clk_count := inp.clk_count }).rdata2 else 0#32) =
      (buildKrakenEvalRegs cid core shared env d).get d.raddr2 := hr2V
  dsimp only [wb, inp] at hr1Q hr2Q
  rw [hrst] at hr1Q hr2Q
  refine ⟨(picoRv32EvalStep q inp).1, hstep, hregs', ?_⟩
  dsimp only [picoRv32EvalStep, inp]
  rw [hrst, hrdy, stepCpuFsmEval_ldRs1_eq _ rfl hcs]
  dsimp only [fsmLdRs1Eval]
  rw [hmulOut.1, hmulOut.2.1, hmulOut.2.2.1, hmulOut.2.2.2, hwb_np, hbr, hmcDone,
    htrap, htrap1, hecall0, hto, htcF, htcNe, hcs, hls, hsa, hnpc, hri, hmrd, hmwr, hr1Q, hr2Q]
  simp only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.false_and,
    Bool.and_false, Bool.true_and, Bool.and_true, Bool.or_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, bv1_ofBool_f, true_and]
  have hdAg := stepDecodeEval_derived_agrees
    { resetn := 1#1, dec := q.core.dec, pcpi_insn := q.core.exec.pcpi_insn
    , mem_rdata_q := q.core.mem.mem_rdata_q
    , mem_rdata_latched := (memCombEval
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := BitVec.ofBool mr
        , mem_rdata := (mkPicoCoreIn cid q shared env mr).mem_rdata }).mem_rdata_latched
    , mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }
    (picoLatchedWord cid shared (core.pc &&& ~~~1#32)) rfl rfl (Or.inl hdt) hs2
  exact ⟨by cases (pcpiRdy != 0#1) <;> rfl, hdAg.2, hdAg.1, rfl, trivial⟩

/-- Word-aligned `MUL*` prefetch cycle (`mem_state: 1 → 3`, `mem_ready = 1`, `mem_do_rinst = 0#1`):
captures `mem_rdata_q = bioReadWord32 cid shared nextPc`, sets `mem_do_rinst := nextDoRinst`, and
establishes `PhwInvNext`. -/
private theorem mem_mul_aligned_s1_to_s3 (cid : CoreId) (shared : BioSharedState)
    (nextPc : BitVec 32) (m : PicoMemState) (op1 op2 : BitVec 32) (nws : BitVec 2)
    (nextDoRinst : BitVec 1)
    (heven : nextPc.getLsbD 0 = false) (h1 : nextPc.getLsbD 1 = false)
    (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 0#1)
    (haddr : m.mem_addr_hi = nextPc.extractLsb' 2 30) (hcl : PhwClean m) :
    let rdata := bioReadWord32 cid shared ((m.mem_addr_hi ++ 0#2).cast (by decide))
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := nextDoRinst
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧
    m'.mem_state = 3#2 ∧ m'.mem_valid = 0#1 ∧
    m'.mem_do_prefetch = 1#1 ∧ m'.mem_do_rinst = nextDoRinst ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
    m'.mem_rdata_q = bioReadWord32 cid shared nextPc ∧
    PhwInvNext cid shared nextPc m' := by
  dsimp only
  have hbit1 := bv32_bit1_extract_mul nextPc
  have h1' := bv32_getElem1_eq_mul h1
  have hrd_eq : bioReadWord32 cid shared (m.mem_addr_hi ++ 0#2 : BitVec 32) =
      bioReadWord32 cid shared nextPc := by
    rw [haddr]; exact bioReadWord32_of_extract cid shared nextPc
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := 1#1
    , mem_rdata := bioReadWord32 cid shared ((m.mem_addr_hi ++ 0#2).cast (by decide)) } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
      mc.mem_rdata_latched = bioReadWord32 cid shared nextPc := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hfw, hbit1, h1', hrd_eq,
        bv2_eq_10, bv2_eq_13, bv2_ne_10, ite_self]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc4, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hsec,
    BitVec.cast_eq, hrd_eq, bv1_ofBool_f, bv2_eq_10, bv2_eq_11,
    QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
    Bool.and_true, Bool.or_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, true_and]
  refine ⟨?_, ?_⟩
  · dsimp only [expandRvcMemEval]; simp
  · by_cases h32 : (bioFetchHalf cid shared nextPc).extractLsb' 0 2 = 3#2
    · exact phwInvNext_of_32_aligned cid shared heven h1 h32 _ (Or.inr rfl)
    · have hlo2 : (bioReadWord32 cid shared nextPc).extractLsb' 0 2 =
          (bioFetchHalf cid shared nextPc).extractLsb' 0 2 := by
        dsimp only [bioFetchHalf]; rw [bioReadHalf_of_aligned h1]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi]
      have hne32 : ((bioReadWord32 cid shared nextPc).extractLsb' 0 2 != 3#2) = true := by
        rw [hlo2, bne, beq_false_of_ne h32]; rfl
      exact phwInvNext_of_compressed_aligned cid shared heven h1 h32 _
        (by dsimp only; simp [hne32]) rfl (by dsimp only; simp [hne32])

/-- Word-aligned `MUL*` prefetch wait (`mem_state: 1 → 1`, `mem_ready = 0`, `mem_do_rinst = 0#1`):
keeps bus request active while advancing `mem_do_rinst := nextDoRinst`. -/
private theorem mem_mul_aligned_s1_wait (nextPc : BitVec 32) (m : PicoMemState)
    (op1 op2 rdata : BitVec 32) (nws : BitVec 2) (nextDoRinst : BitVec 1)
    (h1 : nextPc.getLsbD 1 = false)
    (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 0#1)
    (haddr : m.mem_addr_hi = nextPc.extractLsb' 2 30) (hcl : PhwClean m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := BitVec.ofBool false, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := nextDoRinst
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧
    m'.mem_state = 1#2 ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 1#1 ∧
    m'.mem_do_prefetch = 1#1 ∧ m'.mem_do_rinst = nextDoRinst ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.mem_la_firstword_reg = 0#1 ∧
    m'.mem_addr_hi = nextPc.extractLsb' 2 30 ∧ PhwClean m' := by
  dsimp only
  have hbit1 := bv32_bit1_extract_mul nextPc
  have h1' := bv32_getElem1_eq_mul h1
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := BitVec.ofBool false, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hfw, hbit1, h1',
        bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc with ⟨hc0, hc1, _, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hins, hpr, hri, hrd, hsec, hfw, haddr,
    bv1_ofBool_f, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.and_true, Bool.or_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ite_self, true_and]
  exact Or.inr rfl

/-- Word-aligned `MUL*` prefetch hold in `mem_state = 3#2, mem_do_rinst = 0#1` (arbitrary `mr`):
holds `mem_state = 3#2` and `mem_rdata_q`, setting `mem_do_rinst := nextDoRinst`. -/
private theorem mem_mul_aligned_s3_hold (cid : CoreId) (shared : BioSharedState)
    (nextPc : BitVec 32) (m : PicoMemState) (op1 op2 rdata : BitVec 32) (nws : BitVec 2)
    (mr : Bool) (nextDoRinst : BitVec 1)
    (h1 : nextPc.getLsbD 1 = false)
    (hst : m.mem_state = 3#2) (hval : m.mem_valid = 0#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
    (hrq : m.mem_rdata_q = bioReadWord32 cid shared nextPc)
    (hphw : PhwInvNext cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := BitVec.ofBool mr, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool mr, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := nextDoRinst
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧
    m'.mem_state = 3#2 ∧ m'.mem_valid = 0#1 ∧
    m'.mem_do_prefetch = 1#1 ∧ m'.mem_do_rinst = nextDoRinst ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
    m'.mem_rdata_q = bioReadWord32 cid shared nextPc ∧
    PhwInvNext cid shared nextPc m' := by
  dsimp only
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  have hbit1 := bv32_bit1_extract_mul nextPc
  have h1' := bv32_getElem1_eq_mul h1
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := BitVec.ofBool mr, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, hbit1, h1',
        bv2_eq_30, bv2_ne_30]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc3, hc4, hst, hval, hri, hsec, hrq,
    bv1_ofBool_f, bv2_eq_30, bv2_eq_31, bv2_eq_32, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.or_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, true_and]
  refine ⟨?_, ⟨Or.inr rfl, hphw1⟩, fun h => let ⟨a, _, c⟩ := hphw2 h; ⟨a, rfl, c⟩⟩
  dsimp only [expandRvcMemEval]; simp

/-- Two-state aligned-prefetch invariant across `MUL*` Cycles 2–4 under arbitrary `readys`. -/
private inductive MulAlignedMemInv (cid : CoreId) (shared : BioSharedState)
    (nextPc : BitVec 32) (m : PicoMemState) (doRinst : BitVec 1) : Prop where
  | waiting
      (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
      (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = doRinst)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 0#1)
      (haddr : m.mem_addr_hi = nextPc.extractLsb' 2 30) (hcl : PhwClean m)
  | done
      (hst : m.mem_state = 3#2) (hval : m.mem_valid = 0#1)
      (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = doRinst)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
      (hrq : m.mem_rdata_q = bioReadWord32 cid shared nextPc)
      (hphw : PhwInvNext cid shared nextPc m)

private theorem mem_mul_aligned_step (cid : CoreId) (shared : BioSharedState)
    (nextPc : BitVec 32) (m : PicoMemState) (op1 op2 : BitVec 32) (nws : BitVec 2)
    (mr : Bool) (nextDoRinst : BitVec 1)
    (heven : nextPc.getLsbD 0 = false) (h1 : nextPc.getLsbD 1 = false)
    (hinv : MulAlignedMemInv cid shared nextPc m 0#1) :
    let rdata := bioReadWord32 cid shared ((m.mem_addr_hi ++ 0#2).cast (by decide))
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := BitVec.ofBool mr, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool mr, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := nextDoRinst
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧
    (m.mem_valid = 0#1 ∨ m.mem_instr = 1#1) ∧
    m.mem_do_prefetch = 1#1 ∧ m.mem_do_rinst = 0#1 ∧
    m.mem_do_rdata = 0#1 ∧ m.mem_do_wdata = 0#1 ∧
    MulAlignedMemInv cid shared nextPc m' nextDoRinst := by
  cases hinv with
  | waiting hst hval hins hpr hri hrd hwr hsec hfw haddr hcl =>
    cases mr with
    | false =>
      obtain ⟨hmd, hst', hval', hins', hpr', hri', hrd', hwr', hsec', hfw', haddr', hcl'⟩ :=
        mem_mul_aligned_s1_wait nextPc m op1 op2 _ nws nextDoRinst h1 hst hval hins
          hpr hri hrd hwr hsec hfw haddr hcl
      exact ⟨hmd, Or.inr hins, hpr, hri, hrd, hwr,
        .waiting hst' hval' hins' hpr' hri' hrd' hwr' hsec' hfw' haddr' hcl'⟩
    | true =>
      obtain ⟨hmd, hst', hval', hpr', hri', hrd', hwr', hsec', hlmv', hrq', hphw'⟩ :=
        mem_mul_aligned_s1_to_s3 cid shared nextPc m op1 op2 nws nextDoRinst heven h1 hst hval
          hpr hri hrd hwr hsec hfw haddr hcl
      exact ⟨hmd, Or.inr hins, hpr, hri, hrd, hwr,
        .done hst' hval' hpr' hri' hrd' hwr' hsec' hlmv' hrq' hphw'⟩
  | done hst hval hpr hri hrd hwr hsec hlmv hrq hphw =>
    obtain ⟨hmd, hst', hval', hpr', hri', hrd', hwr', hsec', hlmv', hrq', hphw'⟩ :=
      mem_mul_aligned_s3_hold cid shared nextPc m op1 op2 _ nws mr nextDoRinst h1 hst hval hpr
        hri hrd hwr hsec hlmv hrq hphw
    exact ⟨hmd, Or.inl hval, hpr, hri, hrd, hwr,
      .done hst' hval' hpr' hri' hrd' hwr' hsec' hlmv' hrq' hphw'⟩

/-- Unaligned `MUL*` prefetch hold in `mem_state = 1#2, mem_valid = 0#1, phw = 1#1, mem_do_rinst =
0#1`
(cycles 2, 3, 4): completely frozen, setting `mem_do_rinst := nextDoRinst`. -/
private theorem mem_mul_unaligned_phw_hold (cid : CoreId) (shared : BioSharedState)
    (nextPc : BitVec 32) (m : PicoMemState) (op1 op2 rdata : BitVec 32) (nws : BitVec 2)
    (nextDoRinst : BitVec 1)
    (h1 : nextPc.getLsbD 1 = true)
    (hst : m.mem_state = 1#2) (hval : m.mem_valid = 0#1) (hins : m.mem_instr = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (_hfw : m.mem_la_firstword_reg = 1#1)
    (hlmv : m.last_mem_valid = 0#1)
    (hphw : m.prefetched_high_word = 1#1) (hclr : m.clear_prefetched_high_word_q = 0#1)
    (hbuf : m.mem_16bit_buffer = bioFetchHalf cid shared nextPc) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := nextDoRinst
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧
    m'.mem_state = 1#2 ∧ m'.mem_valid = 0#1 ∧ m'.mem_instr = 1#1 ∧
    m'.mem_do_prefetch = 1#1 ∧ m'.mem_do_rinst = nextDoRinst ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.mem_la_firstword_reg = 1#1 ∧
    m'.last_mem_valid = 0#1 ∧ m'.prefetched_high_word = 1#1 ∧
    m'.clear_prefetched_high_word_q = 0#1 ∧
    m'.mem_16bit_buffer = bioFetchHalf cid shared nextPc := by
  dsimp only
  have hbit1 := bv32_bit1_extract_mul nextPc
  have h1' := bv32_getElem1_eq_mul h1
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
      mc.mem_la_use_prefetched_high_word = 1#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    simp [hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, hphw, hclr, hbit1, h1',
      bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hst, hval, hins, hsec, hlmv, hphw, hbuf,
    bv1_ofBool_f, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, true_and]

/-! ## 2. Master `Zmmul` Refinement Theorem (`mul_refines_stepCore`) -/

private theorem mul_pipe_step {k : MulKind} (st0 : PicoFastMulState) (i1 i2 i3 : PicoFastMulIn)
    (ha : st0.active = 0#2) (hr1 : i1.resetn = 1#1) (hv1 : i1.pcpi_valid = 1#1)
    (hd1 : decodeMulKind i1.pcpi_insn = some k) (hr2 : i2.resetn = 1#1) (hv2 : i2.pcpi_valid = 1#1)
    (hd2 : decodeMulKind i2.pcpi_insn = some k) :
    let st1 := picoFastMulEvalNext st0 i1
    let st2 := picoFastMulEvalNext st1 i2
    let st3 := picoFastMulEvalNext st2 i3
    ((picoFastMulEvalOut st0).pcpi_ready = 0#1 ∧ (picoFastMulEvalOut st0).pcpi_wr = 0#1 ∧
     (picoFastMulEvalOut st0).pcpi_wait = 0#1) ∧
    ((picoFastMulEvalOut st1).pcpi_ready = 0#1 ∧ (picoFastMulEvalOut st1).pcpi_wr = 0#1 ∧
     (picoFastMulEvalOut st1).pcpi_wait = 0#1) ∧
    ((picoFastMulEvalOut st2).pcpi_ready = 1#1 ∧ (picoFastMulEvalOut st2).pcpi_wr = 1#1 ∧
     (picoFastMulEvalOut st2).pcpi_wait = 0#1 ∧
     (picoFastMulEvalOut st2).pcpi_rd = mulKindSpec k i1.pcpi_rs1 i1.pcpi_rs2 ∧
     st3.active = 0#2) := by
  have hp := picoFastMul_pipeline_spec st0 i1 i2 i3 k ha hr1 hv1 hd1 hr2 hv2 hd2
  simp only [qPicoFastMul_stepFn_next, qPicoFastMul_stepFn_out] at hp
  rcases hp with ⟨⟨w0, r0, wt0, _⟩, ⟨w1, r1, wt1, _⟩, ⟨w2, r2, wt2, rd2, a3⟩⟩
  exact ⟨⟨r0, w0, wt0⟩, ⟨r1, w1, wt1⟩, ⟨r2, w2, wt2, rd2, a3⟩⟩

private theorem mul_cycles_234_aligned_stream (cid : CoreId) (q1 : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t1 : Nat)
    {d : DecodedBioInstr} {k : MulKind} {rd : Reg} {v1 v2 nextPc : BitVec 32}
    (hevenNext : nextPc.getLsbD 0 = false) (hp1 : nextPc.getLsbD 1 = false)
    (hregs : absBioRegs q1.cpuregs.regs = core.regs)
    (hgm : q1.cpuregs.gpio_mask = core.gpioMask) (hem : q1.cpuregs.event_mask = core.eventMask)
    (hact1 : q1.pcpi_mul.active = 0#2)
    (htr1 : q1.core.exec.trap = 0#1) (hcs1 : q1.core.exec.cpu_state = cpuStateLdRs1)
    (hpv1 : q1.core.exec.pcpi_valid = 1#1) (htc1 : q1.core.exec.pcpi_timeout_counter = 0xf#4)
    (hto1 : q1.core.exec.pcpi_timeout = 0#1)
    (hls1 : q1.core.exec.latched_store = 0#1) (hsa1 : q1.core.exec.latched_stalu = 0#1)
    (hlb1 : q1.core.exec.latched_branch = 0#1) (hrd1' : q1.core.exec.latched_rd = rd.toBitVec5)
    (hnpc1 : q1.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hop1_1' : q1.core.exec.reg_op1 = v1) (hop2_1' : q1.core.exec.reg_op2 = v2)
    (hpcpi1' : q1.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hall1 : DecAllAgrees q1.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hdt1 : q1.core.dec.decoder_trigger = 0#1)
    (hnoj1 : q1.core.dec.flow.instr_jal = 0#1)
    (htrap1 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      1#1)
    (hecall0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_ecall_ebreak =
      0#1)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hcrbAny : ∀ t, checkReadBlock core shared (envs t) d = none)
    (hmask0 : bioFifoRdMask d = 0#4)
    (hmul : decodeMulKind (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      some k)
    (hinv1 : MulAlignedMemInv cid shared nextPc q1.core.mem 0#1) :
    ∃ q4 : PicoRv32State,
      runPicoCoreStream cid q1 shared envs readys t1 3 = (q4, shared) ∧
      RegsAndMulInv q4 core ∧
      q4.core.exec.cpu_state = cpuStateFetch ∧
      FetchNoQuantaRd q4.core.dec ∧
      FetchWbState cid shared q4 rd (mulKindSpec k v1 v2) nextPc := by
  let w := picoLatchedWord cid shared (core.pc &&& ~~~1#32)
  have htrap1_1 : instrTrapEval q1.core.dec = 1#1 :=
    (instrTrapEval_of_stage2 hall1.toStage2).trans htrap1
  have hecall0_1 : q1.core.dec.flow.instr_ecall_ebreak = 0#1 := by
    rw [hall1.2.2.2.2.2.2.1]; exact hecall0
  -- Cycle 2 (`q1 → q2` at `t1`)
  obtain ⟨hmc2Done, hnowr1, hm1pr, hm1ri, hm1rd, hm1wr, hinv2⟩ :=
    mem_mul_aligned_step cid shared nextPc q1.core.mem q1.core.exec.reg_op1 q1.core.exec.reg_op2
      q1.core.mem.mem_wordsize (readys t1) 0#1 hevenNext hp1 hinv1
  have hmulOut1 : (picoFastMulEvalOut q1.pcpi_mul).pcpi_ready = 0#1 ∧
      (picoFastMulEvalOut q1.pcpi_mul).pcpi_wr = 0#1 ∧
      (picoFastMulEvalOut q1.pcpi_mul).pcpi_wait = 0#1 ∧
      (picoFastMulEvalOut q1.pcpi_mul).pcpi_rd = (picoFastMulEvalOut q1.pcpi_mul).pcpi_rd := by
    simp [picoFastMulEvalOut, hact1]
  obtain ⟨q2, hstep2, hregs2, hmul2Eq, htr2, hcs2, hpv2, htc2, hto2, _, _, _,
      hls2, hsa2, hlb2, hrd2, hnpc2, hpcpi2, hall2, hdt2, hm2Eq⟩ :=
    mul_ldRs1_step cid q1 core shared (envs t1) (readys t1) nextPc 0#1 0#1
      (picoFastMulEvalOut q1.pcpi_mul).pcpi_rd
      hregs hgm hem htr1 hcs1 hls1 hsa1 hlb1 hnpc1 hto1 (by rw [htc1]; decide) hmulOut1
      hnowr1 hm1ri hm1rd hm1wr hdt1 hall1.toStage2 hnoj1 htrap1_1 hecall0_1 hdec href
      (hcrbAny t1) hmask0 hmc2Done
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
    bv1_ofBool_t] at hcs2 hpv2 hls2 hm2Eq
  rw [hpv1, htc1] at htc2
  simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte] at htc2
  rw [hm1pr] at hm2Eq
  have hrdata1 : (mkPicoCoreIn cid q1 shared (envs t1) (readys t1)).mem_rdata =
      bioReadWord32 cid shared ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  rw [hrdata1] at hm2Eq
  rw [← hm2Eq] at hinv2
  have hpcpi2' : q2.core.exec.pcpi_insn = picoExpandRvc w := hpcpi2.trans hpcpi1'
  have hnoj2 : q2.core.dec.flow.instr_jal = 0#1 := by
    rw [hall2.2.2.2.2.2.2.1, ← hall1.2.2.2.2.2.2.1]; exact hnoj1
  have htrap1_2 : instrTrapEval q2.core.dec = 1#1 :=
    (instrTrapEval_of_stage2 hall2.toStage2).trans htrap1
  have hecall0_2 : q2.core.dec.flow.instr_ecall_ebreak = 0#1 := by
    rw [hall2.2.2.2.2.2.2.1]; exact hecall0
  -- Cycle 3 (`q2 → q3` at `t1 + 1`)
  obtain ⟨hmc3Done, hnowr2, hm2pr, hm2ri, hm2rd, hm2wr, hinv3⟩ :=
    mem_mul_aligned_step cid shared nextPc q2.core.mem q2.core.exec.reg_op1 q2.core.exec.reg_op2
      q2.core.mem.mem_wordsize (readys (t1 + 1)) 0#1 hevenNext hp1 hinv2
  have hpipe := mul_pipe_step q1.pcpi_mul
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := v1, pcpi_rs2 := v2 }
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := q2.core.exec.reg_op1, pcpi_rs2 := q2.core.exec.reg_op2 }
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := q2.core.exec.reg_op1, pcpi_rs2 := q2.core.exec.reg_op2 }
    hact1 rfl rfl hmul rfl rfl hmul
  rcases hpipe with ⟨_, ⟨hmr2, hmw2, hmwt2⟩, _⟩
  have hmul2Eq' : q2.pcpi_mul = picoFastMulEvalNext q1.pcpi_mul
      { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
      , pcpi_rs1 := v1, pcpi_rs2 := v2 } := by
    rw [hmul2Eq, hpv1, hpcpi1', hop1_1', hop2_1']
  have hmulOut2 : (picoFastMulEvalOut q2.pcpi_mul).pcpi_ready = 0#1 ∧
      (picoFastMulEvalOut q2.pcpi_mul).pcpi_wr = 0#1 ∧
      (picoFastMulEvalOut q2.pcpi_mul).pcpi_wait = 0#1 ∧
      (picoFastMulEvalOut q2.pcpi_mul).pcpi_rd = (picoFastMulEvalOut q2.pcpi_mul).pcpi_rd := by
    rw [hmul2Eq']; exact ⟨hmr2, hmw2, hmwt2, rfl⟩
  obtain ⟨q3, hstep3, hregs3, hmul3Eq, htr3, hcs3, hpv3, htc3, hto3, _, _, _,
      hls3, hsa3, hlb3, hrd3, hnpc3, hpcpi3, hall3, hdt3, hm3Eq⟩ :=
    mul_ldRs1_step cid q2 core shared (envs (t1 + 1)) (readys (t1 + 1)) nextPc 0#1 0#1
      (picoFastMulEvalOut q2.pcpi_mul).pcpi_rd
      (by rw [hregs2]; exact hregs) (by rw [hregs2]; exact hgm) (by rw [hregs2]; exact hem)
      htr2 hcs2 hls2 hsa2 hlb2 hnpc2 hto2 (by rw [htc2]; decide) hmulOut2 hnowr2 hm2ri
      hm2rd hm2wr hdt2 hall2.toStage2 hnoj2 htrap1_2 hecall0_2 hdec href (hcrbAny (t1 + 1))
      hmask0 hmc3Done
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
    bv1_ofBool_t] at hcs3 hpv3 hls3 hm3Eq
  rw [hpv2, htc2] at htc3
  simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte] at htc3
  rw [hm2pr] at hm3Eq
  have hrdata2 : (mkPicoCoreIn cid q2 shared (envs (t1 + 1)) (readys (t1 + 1))).mem_rdata =
      bioReadWord32 cid shared ((q2.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  rw [hrdata2] at hm3Eq
  rw [← hm3Eq] at hinv3
  have hpcpi3' : q3.core.exec.pcpi_insn = picoExpandRvc w := hpcpi3.trans hpcpi2'
  have hnoj3 : q3.core.dec.flow.instr_jal = 0#1 := by
    rw [hall3.2.2.2.2.2.2.1, ← hall1.2.2.2.2.2.2.1]; exact hnoj1
  have htrap1_3 : instrTrapEval q3.core.dec = 1#1 :=
    (instrTrapEval_of_stage2 hall3.toStage2).trans htrap1
  have hecall0_3 : q3.core.dec.flow.instr_ecall_ebreak = 0#1 := by
    rw [hall3.2.2.2.2.2.2.1]; exact hecall0
  -- Cycle 4 (`q3 → q4` at `t1 + 2`): `pcpi_ready = 1`, `mem_do_rinst := 1`
  obtain ⟨hmc4Done, hnowr3, hm3pr, hm3ri, hm3rd, hm3wr, hinv4⟩ :=
    mem_mul_aligned_step cid shared nextPc q3.core.mem q3.core.exec.reg_op1 q3.core.exec.reg_op2
      q3.core.mem.mem_wordsize (readys (t1 + 2)) 1#1 hevenNext hp1 hinv3
  have hpipe4 := mul_pipe_step q1.pcpi_mul
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := v1, pcpi_rs2 := v2 }
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := q2.core.exec.reg_op1, pcpi_rs2 := q2.core.exec.reg_op2 }
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := q3.core.exec.reg_op1, pcpi_rs2 := q3.core.exec.reg_op2 }
    hact1 rfl rfl hmul rfl rfl hmul
  rcases hpipe4 with ⟨_, _, ⟨hmr3, hmw3, hmwt3, hmrd3, hact4⟩⟩
  have hmul3Eq' : q3.pcpi_mul = picoFastMulEvalNext
      (picoFastMulEvalNext q1.pcpi_mul
        { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
        , pcpi_rs1 := v1, pcpi_rs2 := v2 })
      { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
      , pcpi_rs1 := q2.core.exec.reg_op1, pcpi_rs2 := q2.core.exec.reg_op2 } := by
    rw [hmul3Eq, hmul2Eq', hpv2, hpcpi2']
  have hmulOut3 : (picoFastMulEvalOut q3.pcpi_mul).pcpi_ready = 1#1 ∧
      (picoFastMulEvalOut q3.pcpi_mul).pcpi_wr = 1#1 ∧
      (picoFastMulEvalOut q3.pcpi_mul).pcpi_wait = 0#1 ∧
      (picoFastMulEvalOut q3.pcpi_mul).pcpi_rd = mulKindSpec k v1 v2 := by
    rw [hmul3Eq']; exact ⟨hmr3, hmw3, hmwt3, hmrd3⟩
  obtain ⟨q4, hstep4, hregs4, hmul4Eq, htr4, hcs4, hpv4, htc4, hto4, _, _, hrout4,
      hls4, hsa4, hlb4, hrd4, hnpc4, _, hall4, hdt4, hm4Eq⟩ :=
    mul_ldRs1_step cid q3 core shared (envs (t1 + 2)) (readys (t1 + 2)) nextPc 1#1 1#1
      (mulKindSpec k v1 v2)
      (by rw [hregs3, hregs2]; exact hregs) (by rw [hregs3, hregs2]; exact hgm)
      (by rw [hregs3, hregs2]; exact hem) htr3 hcs3 hls3 hsa3 hlb3 hnpc3 hto3
      (by rw [htc3]; decide) hmulOut3 hnowr3 hm3ri hm3rd hm3wr hdt3 hall3.toStage2
      hnoj3 htrap1_3 hecall0_3 hdec href (hcrbAny (t1 + 2)) hmask0 hmc4Done
  simp only [QuartzSimp.bv1_one_ne_zero, Bool.not_true, ↓reduceIte,
    bv1_ofBool_f] at hcs4 hpv4 hls4 hm4Eq
  rw [hpv3, htc3] at htc4
  simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte] at htc4
  rw [hm3pr] at hm4Eq
  have hrdata3 : (mkPicoCoreIn cid q3 shared (envs (t1 + 2)) (readys (t1 + 2))).mem_rdata =
      bioReadWord32 cid shared ((q3.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  rw [hrdata3] at hm4Eq
  rw [← hm4Eq] at hinv4
  have hact4' : q4.pcpi_mul.active = 0#2 := by
    rw [hmul4Eq, hmul3Eq', hpv3, hpcpi3']; exact hact4
  have hrun3 : runPicoCoreStream cid q1 shared envs readys t1 3 = (q4, shared) := by
    change runPicoCoreStream cid q1 shared envs readys t1 (1 + (1 + 1)) = (q4, shared)
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep2]; dsimp only
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep3]; dsimp only
    rw [runPicoCoreStream_one]; exact hstep4
  have hfmi4 : FetchMemInv cid shared nextPc q4.core.mem q4.core.dec q4.core.exec.pcpi_insn := by
    cases hinv4 with
    | waiting hst hval hins _ hri hrd hwr hsec hfw haddr hcl =>
      exact .fetching1 hst hval hins hri hrd hwr hsec (by rw [hp1]; exact hfw) haddr hdt4 hcl
        (fun h => absurd h (by rw [hp1]; decide))
    | done hst hval _ hri hrd hwr hsec hlmv hrq hphw =>
      exact .prefetchedRaw hp1 hst hval hri hrd hwr hsec hlmv hrq hdt4 hphw
  refine ⟨q4, hrun3,
    ⟨by rw [hregs4, hregs3, hregs2]; exact hregs,
     by rw [hregs4, hregs3, hregs2]; exact hgm,
     by rw [hregs4, hregs3, hregs2]; exact hem,
     hact4', htr4, hpv4, by rw [htc4]; decide, hto4⟩,
    hcs4, fetchNoQuantaRd_of_stage2 hall4.toStage2 hdec href,
    .normal hls4 hlb4 (hrd4.trans (hrd3.trans (hrd2.trans hrd1')))
      (by rw [hsa4, hrout4]; rfl) hnpc4 hevenNext hfmi4⟩

private theorem mul_cycles_234_unaligned_stream (cid : CoreId) (q1 : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t1 : Nat)
    {d : DecodedBioInstr} {k : MulKind} {rd : Reg} {v1 v2 nextPc : BitVec 32}
    (hevenNext : nextPc.getLsbD 0 = false) (hp1 : nextPc.getLsbD 1 = true)
    (hregs : absBioRegs q1.cpuregs.regs = core.regs)
    (hgm : q1.cpuregs.gpio_mask = core.gpioMask) (hem : q1.cpuregs.event_mask = core.eventMask)
    (hact1 : q1.pcpi_mul.active = 0#2)
    (htr1 : q1.core.exec.trap = 0#1) (hcs1 : q1.core.exec.cpu_state = cpuStateLdRs1)
    (hpv1 : q1.core.exec.pcpi_valid = 1#1) (htc1 : q1.core.exec.pcpi_timeout_counter = 0xf#4)
    (hto1 : q1.core.exec.pcpi_timeout = 0#1)
    (hls1 : q1.core.exec.latched_store = 0#1) (hsa1 : q1.core.exec.latched_stalu = 0#1)
    (hlb1 : q1.core.exec.latched_branch = 0#1) (hrd1' : q1.core.exec.latched_rd = rd.toBitVec5)
    (hnpc1 : q1.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hop1_1' : q1.core.exec.reg_op1 = v1) (hop2_1' : q1.core.exec.reg_op2 = v2)
    (hpcpi1' : q1.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hall1 : DecAllAgrees q1.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hdt1 : q1.core.dec.decoder_trigger = 0#1)
    (hnoj1 : q1.core.dec.flow.instr_jal = 0#1)
    (htrap1 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      1#1)
    (hecall0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_ecall_ebreak =
      0#1)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hcrbAny : ∀ t, checkReadBlock core shared (envs t) d = none)
    (hmask0 : bioFifoRdMask d = 0#4)
    (hmul : decodeMulKind (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      some k)
    (hm1st : q1.core.mem.mem_state = 1#2) (hm1val : q1.core.mem.mem_valid = 0#1)
    (hm1ins : q1.core.mem.mem_instr = 1#1) (hm1pr : q1.core.mem.mem_do_prefetch = 1#1)
    (hm1ri : q1.core.mem.mem_do_rinst = 0#1) (hm1rd : q1.core.mem.mem_do_rdata = 0#1)
    (hm1wr : q1.core.mem.mem_do_wdata = 0#1) (hm1sec : q1.core.mem.mem_la_secondword = 0#1)
    (hm1fw : q1.core.mem.mem_la_firstword_reg = 1#1) (hm1lmv : q1.core.mem.last_mem_valid = 0#1)
    (hm1phw : q1.core.mem.prefetched_high_word = 1#1)
    (hm1clr : q1.core.mem.clear_prefetched_high_word_q = 0#1)
    (hm1buf : q1.core.mem.mem_16bit_buffer = bioFetchHalf cid shared nextPc) :
    ∃ q4 : PicoRv32State,
      runPicoCoreStream cid q1 shared envs readys t1 3 = (q4, shared) ∧
      RegsAndMulInv q4 core ∧
      q4.core.exec.cpu_state = cpuStateFetch ∧
      FetchNoQuantaRd q4.core.dec ∧
      FetchWbState cid shared q4 rd (mulKindSpec k v1 v2) nextPc := by
  let w := picoLatchedWord cid shared (core.pc &&& ~~~1#32)
  have htrap1_1 : instrTrapEval q1.core.dec = 1#1 :=
    (instrTrapEval_of_stage2 hall1.toStage2).trans htrap1
  have hecall0_1 : q1.core.dec.flow.instr_ecall_ebreak = 0#1 := by
    rw [hall1.2.2.2.2.2.2.1]; exact hecall0
  -- Cycle 2 (`q1 → q2` at `t1`): `phwPending` hold (`mem_valid = 0#1` → `readys t1` irrelevant)
  have hp2 := mem_mul_unaligned_phw_hold cid shared nextPc q1.core.mem q1.core.exec.reg_op1
    q1.core.exec.reg_op2 (mkPicoCoreIn cid q1 shared (envs t1) true).mem_rdata
    q1.core.mem.mem_wordsize 0#1 hp1 hm1st hm1val hm1ins hm1pr hm1ri hm1rd hm1wr hm1sec
    hm1fw hm1lmv hm1phw hm1clr hm1buf
  dsimp only at hp2
  rcases hp2 with ⟨hmc2Done, hm2st, hm2val, hm2ins, hm2pr, hm2ri, hm2rd, hm2wr, hm2sec, hm2fw,
    hm2lmv, hm2phw, hm2clr, hm2buf⟩
  have hmulOut1 : (picoFastMulEvalOut q1.pcpi_mul).pcpi_ready = 0#1 ∧
      (picoFastMulEvalOut q1.pcpi_mul).pcpi_wr = 0#1 ∧
      (picoFastMulEvalOut q1.pcpi_mul).pcpi_wait = 0#1 ∧
      (picoFastMulEvalOut q1.pcpi_mul).pcpi_rd = (picoFastMulEvalOut q1.pcpi_mul).pcpi_rd := by
    simp [picoFastMulEvalOut, hact1]
  obtain ⟨q2, hstep2, hregs2, hmul2Eq, htr2, hcs2, hpv2, htc2, hto2, _, _, _,
      hls2, hsa2, hlb2, hrd2, hnpc2, hpcpi2, hall2, hdt2, hm2Eq⟩ :=
    mul_ldRs1_step cid q1 core shared (envs t1) true nextPc 0#1 0#1
      (picoFastMulEvalOut q1.pcpi_mul).pcpi_rd
      hregs hgm hem htr1 hcs1 hls1 hsa1 hlb1 hnpc1 hto1 (by rw [htc1]; decide) hmulOut1
      (Or.inl hm1val) hm1ri hm1rd hm1wr hdt1 hall1.toStage2 hnoj1 htrap1_1 hecall0_1 hdec href
      (hcrbAny t1) hmask0 hmc2Done
  have hstep2S : stepPicoCore cid q1 shared (envs t1) (readys t1) = (q2, shared) := by
    rw [stepPicoCore_memReady_irrel cid q1 shared (envs t1) (readys t1) hm1val]; exact hstep2
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
    bv1_ofBool_t] at hcs2 hpv2 hls2 hm2Eq
  rw [hpv1, htc1] at htc2
  simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte] at htc2
  rw [hm1pr] at hm2Eq
  rw [← hm2Eq] at hm2st hm2val hm2ins hm2pr hm2ri hm2rd hm2wr hm2sec hm2fw hm2lmv
  rw [← hm2Eq] at hm2phw hm2clr hm2buf
  have hpcpi2' : q2.core.exec.pcpi_insn = picoExpandRvc w := hpcpi2.trans hpcpi1'
  have hnoj2 : q2.core.dec.flow.instr_jal = 0#1 := by
    rw [hall2.2.2.2.2.2.2.1, ← hall1.2.2.2.2.2.2.1]; exact hnoj1
  have htrap1_2 : instrTrapEval q2.core.dec = 1#1 :=
    (instrTrapEval_of_stage2 hall2.toStage2).trans htrap1
  have hecall0_2 : q2.core.dec.flow.instr_ecall_ebreak = 0#1 := by
    rw [hall2.2.2.2.2.2.2.1]; exact hecall0
  -- Cycle 3 (`q2 → q3` at `t1 + 1`)
  have hp3 := mem_mul_unaligned_phw_hold cid shared nextPc q2.core.mem q2.core.exec.reg_op1
    q2.core.exec.reg_op2 (mkPicoCoreIn cid q2 shared (envs (t1 + 1)) true).mem_rdata
    q2.core.mem.mem_wordsize 0#1 hp1 hm2st hm2val hm2ins hm2pr hm2ri hm2rd hm2wr hm2sec
    hm2fw hm2lmv hm2phw hm2clr hm2buf
  dsimp only at hp3
  rcases hp3 with ⟨hmc3Done, hm3st, hm3val, hm3ins, hm3pr, hm3ri, hm3rd, hm3wr, hm3sec, hm3fw,
    hm3lmv, hm3phw, hm3clr, hm3buf⟩
  have hpipe := mul_pipe_step q1.pcpi_mul
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := v1, pcpi_rs2 := v2 }
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := q2.core.exec.reg_op1, pcpi_rs2 := q2.core.exec.reg_op2 }
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := q2.core.exec.reg_op1, pcpi_rs2 := q2.core.exec.reg_op2 }
    hact1 rfl rfl hmul rfl rfl hmul
  rcases hpipe with ⟨_, ⟨hmr2, hmw2, hmwt2⟩, _⟩
  have hmul2Eq' : q2.pcpi_mul = picoFastMulEvalNext q1.pcpi_mul
      { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
      , pcpi_rs1 := v1, pcpi_rs2 := v2 } := by
    rw [hmul2Eq, hpv1, hpcpi1', hop1_1', hop2_1']
  have hmulOut2 : (picoFastMulEvalOut q2.pcpi_mul).pcpi_ready = 0#1 ∧
      (picoFastMulEvalOut q2.pcpi_mul).pcpi_wr = 0#1 ∧
      (picoFastMulEvalOut q2.pcpi_mul).pcpi_wait = 0#1 ∧
      (picoFastMulEvalOut q2.pcpi_mul).pcpi_rd = (picoFastMulEvalOut q2.pcpi_mul).pcpi_rd := by
    rw [hmul2Eq']; exact ⟨hmr2, hmw2, hmwt2, rfl⟩
  obtain ⟨q3, hstep3, hregs3, hmul3Eq, htr3, hcs3, hpv3, htc3, hto3, _, _, _,
      hls3, hsa3, hlb3, hrd3, hnpc3, hpcpi3, hall3, hdt3, hm3Eq⟩ :=
    mul_ldRs1_step cid q2 core shared (envs (t1 + 1)) true nextPc 0#1 0#1
      (picoFastMulEvalOut q2.pcpi_mul).pcpi_rd
      (by rw [hregs2]; exact hregs) (by rw [hregs2]; exact hgm) (by rw [hregs2]; exact hem)
      htr2 hcs2 hls2 hsa2 hlb2 hnpc2 hto2 (by rw [htc2]; decide) hmulOut2 (Or.inl hm2val) hm2ri
      hm2rd hm2wr hdt2 hall2.toStage2 hnoj2 htrap1_2 hecall0_2 hdec href (hcrbAny (t1 + 1))
      hmask0 hmc3Done
  have hstep3S : stepPicoCore cid q2 shared (envs (t1 + 1)) (readys (t1 + 1)) = (q3, shared) := by
    rw [stepPicoCore_memReady_irrel cid q2 shared (envs (t1 + 1)) (readys (t1 + 1)) hm2val]
    exact hstep3
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
    bv1_ofBool_t] at hcs3 hpv3 hls3 hm3Eq
  rw [hpv2, htc2] at htc3
  simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte] at htc3
  rw [hm2pr] at hm3Eq
  rw [← hm3Eq] at hm3st hm3val hm3ins hm3pr hm3ri hm3rd hm3wr hm3sec hm3fw hm3lmv
  rw [← hm3Eq] at hm3phw hm3clr hm3buf
  have hpcpi3' : q3.core.exec.pcpi_insn = picoExpandRvc w := hpcpi3.trans hpcpi2'
  have hnoj3 : q3.core.dec.flow.instr_jal = 0#1 := by
    rw [hall3.2.2.2.2.2.2.1, ← hall1.2.2.2.2.2.2.1]; exact hnoj1
  have htrap1_3 : instrTrapEval q3.core.dec = 1#1 :=
    (instrTrapEval_of_stage2 hall3.toStage2).trans htrap1
  have hecall0_3 : q3.core.dec.flow.instr_ecall_ebreak = 0#1 := by
    rw [hall3.2.2.2.2.2.2.1]; exact hecall0
  -- Cycle 4 (`q3 → q4` at `t1 + 2`): `pcpi_ready = 1`, `mem_do_rinst := 1`
  have hp4 := mem_mul_unaligned_phw_hold cid shared nextPc q3.core.mem q3.core.exec.reg_op1
    q3.core.exec.reg_op2 (mkPicoCoreIn cid q3 shared (envs (t1 + 2)) true).mem_rdata
    q3.core.mem.mem_wordsize 1#1 hp1 hm3st hm3val hm3ins hm3pr hm3ri hm3rd hm3wr hm3sec
    hm3fw hm3lmv hm3phw hm3clr hm3buf
  dsimp only at hp4
  rcases hp4 with ⟨hmc4Done, hm4st, hm4val, hm4ins, _, hm4ri, hm4rd, hm4wr, hm4sec, hm4fw,
    hm4lmv, hm4phw, hm4clr, hm4buf⟩
  have hpipe4 := mul_pipe_step q1.pcpi_mul
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := v1, pcpi_rs2 := v2 }
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := q2.core.exec.reg_op1, pcpi_rs2 := q2.core.exec.reg_op2 }
    { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
    , pcpi_rs1 := q3.core.exec.reg_op1, pcpi_rs2 := q3.core.exec.reg_op2 }
    hact1 rfl rfl hmul rfl rfl hmul
  rcases hpipe4 with ⟨_, _, ⟨hmr3, hmw3, hmwt3, hmrd3, hact4⟩⟩
  have hmul3Eq' : q3.pcpi_mul = picoFastMulEvalNext
      (picoFastMulEvalNext q1.pcpi_mul
        { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
        , pcpi_rs1 := v1, pcpi_rs2 := v2 })
      { resetn := 1#1, pcpi_valid := 1#1, pcpi_insn := picoExpandRvc w
      , pcpi_rs1 := q2.core.exec.reg_op1, pcpi_rs2 := q2.core.exec.reg_op2 } := by
    rw [hmul3Eq, hmul2Eq', hpv2, hpcpi2']
  have hmulOut3 : (picoFastMulEvalOut q3.pcpi_mul).pcpi_ready = 1#1 ∧
      (picoFastMulEvalOut q3.pcpi_mul).pcpi_wr = 1#1 ∧
      (picoFastMulEvalOut q3.pcpi_mul).pcpi_wait = 0#1 ∧
      (picoFastMulEvalOut q3.pcpi_mul).pcpi_rd = mulKindSpec k v1 v2 := by
    rw [hmul3Eq']; exact ⟨hmr3, hmw3, hmwt3, hmrd3⟩
  obtain ⟨q4, hstep4, hregs4, hmul4Eq, htr4, hcs4, hpv4, htc4, hto4, _, _, hrout4,
      hls4, hsa4, hlb4, hrd4, hnpc4, _, hall4, hdt4, hm4Eq⟩ :=
    mul_ldRs1_step cid q3 core shared (envs (t1 + 2)) true nextPc 1#1 1#1
      (mulKindSpec k v1 v2)
      (by rw [hregs3, hregs2]; exact hregs) (by rw [hregs3, hregs2]; exact hgm)
      (by rw [hregs3, hregs2]; exact hem) htr3 hcs3 hls3 hsa3 hlb3 hnpc3 hto3
      (by rw [htc3]; decide) hmulOut3 (Or.inl hm3val) hm3ri hm3rd hm3wr hdt3 hall3.toStage2
      hnoj3 htrap1_3 hecall0_3 hdec href (hcrbAny (t1 + 2)) hmask0 hmc4Done
  have hstep4S : stepPicoCore cid q3 shared (envs (t1 + 2)) (readys (t1 + 2)) = (q4, shared) := by
    rw [stepPicoCore_memReady_irrel cid q3 shared (envs (t1 + 2)) (readys (t1 + 2)) hm3val]
    exact hstep4
  simp only [QuartzSimp.bv1_one_ne_zero, Bool.not_true, ↓reduceIte,
    bv1_ofBool_f, bv1_ofBool_t] at hcs4 hpv4 hls4 hm4Eq
  rw [hpv3, htc3] at htc4
  simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte] at htc4
  rw [hm3pr] at hm4Eq
  rw [← hm4Eq] at hm4st hm4val hm4ins hm4ri hm4rd hm4wr hm4sec hm4fw hm4lmv
  rw [← hm4Eq] at hm4phw hm4clr hm4buf
  have hact4' : q4.pcpi_mul.active = 0#2 := by
    rw [hmul4Eq, hmul3Eq', hpv3, hpcpi3']; exact hact4
  have hrun3 : runPicoCoreStream cid q1 shared envs readys t1 3 = (q4, shared) := by
    change runPicoCoreStream cid q1 shared envs readys t1 (1 + (1 + 1)) = (q4, shared)
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep2S]; dsimp only
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep3S]; dsimp only
    rw [runPicoCoreStream_one]; exact hstep4S
  refine ⟨q4, hrun3,
    ⟨by rw [hregs4, hregs3, hregs2]; exact hregs,
     by rw [hregs4, hregs3, hregs2]; exact hgm,
     by rw [hregs4, hregs3, hregs2]; exact hem,
     hact4', htr4, hpv4, by rw [htc4]; decide, hto4⟩,
    hcs4, fetchNoQuantaRd_of_stage2 hall4.toStage2 hdec href,
    .normal hls4 hlb4 (hrd4.trans (hrd3.trans (hrd2.trans hrd1')))
      (by rw [hsa4, hrout4]; rfl) hnpc4 hevenNext
      (.phwPending hp1 hm4st hm4val hm4ins hm4ri hm4rd hm4wr hm4sec hm4fw hm4lmv
        hm4phw hm4clr hm4buf hdt4)⟩

/-- Stream single-instruction refinement for all 4 `Zmmul` instructions (`MUL`, `MULH`, `MULHSU`,
`MULHU`) from `CleanBoundary.readyLdRs1` over arbitrary `(envs, readys)` (`tRd = t0`,
`tWb = t0 + 4`). -/
theorem mul_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {k : MulKind} {rd rs1 rs2 : Reg}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hpcpi : q.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared (envs t0) d = none)
    (hop : d.instr.op = mulKindToOp k rd rs1 rs2)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (hrs2 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs2
      = rs2.toBitVec5)
    (htrap1 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      1#1)
    (hecall0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_ecall_ebreak =
        0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hmul : decodeMulKind (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      some k) :
    ∃ k' tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k' tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k' = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let env := envs t0
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let evalRegs := buildKrakenEvalRegs cid core shared env d
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have heven0 : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
  have ⟨_, _, hrdEq⟩ := mul_is_32bit (picoLatchedWord_lo16 cid shared pc32) hmul hdec hop
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even heven0 hbd
  have hnpcMask : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq hevenNext
  have hmask0 : bioFifoRdMask d = 0#4 := mul_fifoRdMask_zero hop href
  have hsh1Eq : popMaskedFifos shared (bioFifoRdMask d) = shared := by
    rw [hmask0, popMaskedFifos_zero]
  have hcrbAny : ∀ t, checkReadBlock core shared (envs t) d = none := fun t =>
    (checkReadBlock_env_irrel core shared (envs t) env (bioRefinableInstr_noQuantaRd href)).trans
      hcrb
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd; rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have hr2Eq : d.raddr2 = rs2 := by
    have hp := picoDecode_ports_eq w hbd; rw [← hp.2.2.2.1, hrs2, reg_ofBitVec5_toBitVec5]
  have hnpc' : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 := by
    rw [hnpc, nextPc_of_decStage2 hs2 hdec]
  have ⟨hd_rd, _, _, _, hd_fl, _, _, _, _, _, _, hd_trap⟩ := decStage2_eq_all_fields hs2
  have htrap1q : instrTrapEval q.core.dec = 1#1 := hd_trap.trans htrap1
  have hecall0q : q.core.dec.flow.instr_ecall_ebreak = 0#1 := by rw [hd_fl]; exact hecall0
  have hjalr0q : q.core.dec.flow.instr_jalr = 0#1 := by rw [hd_fl]; exact hjalr0
  have hpr1 : q.core.mem.mem_do_prefetch = 1#1 := by rw [hpr, hjalr0q]; rfl
  -- Cycle 1 (`q → q1` at `t0`, `mem_valid = 0#1` → `readys t0` irrelevant)
  have hlaunch := mem_prefetch_launch cid shared nextPc q.core.mem q.core.exec.reg_op1
    q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata q.core.mem.mem_wordsize
    0#1 hevenNext hmst hmval hpr1 hri hmrd hmwr hsec hlmv (phwInv_of_phwInvNext hphw hdec)
  dsimp only at hlaunch
  rcases hlaunch with ⟨hmc1Done, _, _, hlaunchPhw, hlaunchF1⟩
  have hmulOut0 : (picoFastMulEvalOut q.pcpi_mul).pcpi_ready = 0#1 ∧
      (picoFastMulEvalOut q.pcpi_mul).pcpi_wr = 0#1 ∧
      (picoFastMulEvalOut q.pcpi_mul).pcpi_wait = 0#1 ∧
      (picoFastMulEvalOut q.pcpi_mul).pcpi_rd = (picoFastMulEvalOut q.pcpi_mul).pcpi_rd := by
    simp [picoFastMulEvalOut, hrm.2.2.2.1]
  obtain ⟨q1, hstep1, hregs1, hmul1Eq, htr1, hcs1, hpv1, htc1, hto1, hop1_1, hop2_1, _,
      hls1, hsa1, hlb1, hrd1, hnpc1, hpcpi1, hall1, hdt1, hm1Eq⟩ :=
    mul_ldRs1_step cid q core shared env true nextPc 0#1 0#1
      (picoFastMulEvalOut q.pcpi_mul).pcpi_rd
      hrm.1 hrm.2.1 hrm.2.2.1 hrm.2.2.2.2.1 hcs hst hsa hbr hnpc' hrm.2.2.2.2.2.2.2
      hrm.2.2.2.2.2.2.1 hmulOut0 (Or.inl hmval) hri hmrd hmwr hdt hs2 hnoj htrap1q hecall0q
      hdec href hcrb hmask0 hmc1Done
  have hstep1S : stepPicoCore cid q shared (envs t0) (readys t0) = (q1, shared) := by
    rw [stepPicoCore_memReady_irrel cid q shared (envs t0) (readys t0) hmval]; exact hstep1
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
    bv1_ofBool_t] at hcs1 hpv1 hls1 hm1Eq
  rw [hrm.2.2.2.2.2.1] at htc1
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte] at htc1
  have hact1 : q1.pcpi_mul.active = 0#2 := by
    rw [hmul1Eq]; simp [picoFastMulEvalNext, hrm.2.2.2.1, hrm.2.2.2.2.2.1]
  have hpcpi1' : q1.core.exec.pcpi_insn = picoExpandRvc w := hpcpi1.trans hpcpi
  have hop1_1' : q1.core.exec.reg_op1 = evalRegs.get rs1 := by rw [hop1_1, hr1Eq]
  have hop2_1' : q1.core.exec.reg_op2 = evalRegs.get rs2 := by rw [hop2_1, hr2Eq]
  have hrd1' : q1.core.exec.latched_rd = rd.toBitVec5 := hrd1.trans (hrd.trans (hd_rd.trans hrdDec))
  have hnoj1 : q1.core.dec.flow.instr_jal = 0#1 := by rw [hall1.2.2.2.2.2.2.1, ← hd_fl]; exact hnoj
  -- Cycles 2, 3, 4 on opaque `q1 → q4`
  have hrun4_post : ∃ q4 : PicoRv32State,
      runPicoCoreStream cid q shared envs readys t0 4 = (q4, shared) ∧
      RegsAndMulInv q4 core ∧
      q4.core.exec.cpu_state = cpuStateFetch ∧
      FetchNoQuantaRd q4.core.dec ∧
      FetchWbState cid shared q4 rd
        (mulKindSpec k (evalRegs.get rs1) (evalRegs.get rs2)) nextPc := by
    cases hp1 : nextPc.getLsbD 1 with
    | false =>
      have h1f := hlaunchF1 (fun h => absurd h.1 (by rw [hp1]; decide))
      rw [hpr1] at hm1Eq
      rw [← hm1Eq] at h1f
      rcases h1f with ⟨hm1st, hm1val, hm1ins, hm1pr, hm1ri, hm1rd, hm1wr, hm1sec, hm1fw, hm1addr,
        _, hm1cl, _⟩
      rw [hp1] at hm1fw
      obtain ⟨q4, hrun3, hrm4, hcs4, hnqr4, hwb4⟩ :=
        mul_cycles_234_aligned_stream cid q1 core shared envs readys (t0 + 1) hevenNext hp1
          (by rw [hregs1]; exact hrm.1) (by rw [hregs1]; exact hrm.2.1)
          (by rw [hregs1]; exact hrm.2.2.1) hact1 htr1 hcs1 hpv1 htc1 hto1 hls1 hsa1 hlb1 hrd1'
          hnpc1 hop1_1' hop2_1' hpcpi1' hall1 hdt1 hnoj1 htrap1 hecall0 hdec href hcrbAny hmask0
          hmul (.waiting hm1st hm1val hm1ins hm1pr hm1ri hm1rd hm1wr hm1sec hm1fw hm1addr hm1cl)
      refine ⟨q4, ?_, hrm4, hcs4, hnqr4, hwb4⟩
      change runPicoCoreStream cid q shared envs readys t0 (1 + 3) = (q4, shared)
      rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]; exact hrun3
    | true =>
      have hphw32 : q.core.mem.prefetched_high_word = 1#1 :=
        (phw_live_of_phwInvNext hphw hdec hp1).1
      have h1p := hlaunchPhw ⟨hp1, hphw32⟩
      rw [hpr1] at hm1Eq
      rw [← hm1Eq] at h1p
      rcases h1p with ⟨hm1st, hm1val, hm1ins, hm1pr, hm1ri, hm1rd, hm1wr, hm1sec, hm1fw, hm1lmv,
        hm1phw, hm1clr, hm1buf⟩
      obtain ⟨q4, hrun3, hrm4, hcs4, hnqr4, hwb4⟩ :=
        mul_cycles_234_unaligned_stream cid q1 core shared envs readys (t0 + 1) hevenNext hp1
          (by rw [hregs1]; exact hrm.1) (by rw [hregs1]; exact hrm.2.1)
          (by rw [hregs1]; exact hrm.2.2.1) hact1 htr1 hcs1 hpv1 htc1 hto1 hls1 hsa1 hlb1 hrd1'
          hnpc1 hop1_1' hop2_1' hpcpi1' hall1 hdt1 hnoj1 htrap1 hecall0 hdec href hcrbAny hmask0
          hmul hm1st hm1val hm1ins hm1pr hm1ri hm1rd hm1wr hm1sec hm1fw hm1lmv hm1phw hm1clr hm1buf
      refine ⟨q4, ?_, hrm4, hcs4, hnqr4, hwb4⟩
      change runPicoCoreStream cid q shared envs readys t0 (1 + 3) = (q4, shared)
      rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]; exact hrun3
  rcases hrun4_post with ⟨q4, hrun4, hrm4, hcs4, hnqr4, hwb4⟩
  let prod := mulKindSpec k (evalRegs.get rs1) (evalRegs.get rs2)
  have hdpNow : execBioDatapath cid shared evalRegs pc32 d =
      some (nextPc, d.rd.map (fun _ => prod), shared) := by
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_mul cid shared evalRegs pc32 d.size hop, hnpcMask]
  have hrdMatch : (d.rd = none ∧ rd = .x0) ∨
      (d.rd = some rd ∧ d.rd.map (fun _ => prod) = some prod) := by
    by_cases hrd0 : rd = .x0
    · subst hrd0; exact Or.inl ⟨hrdEq, rfl⟩
    · have hbeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
      have hne : d.rd = some rd := by rw [hrdEq, hbeq]; rfl
      exact Or.inr ⟨hne, by rw [hne]; rfl⟩
  have hpureDp : d.rd = some rd → hasSideEffectOrVolatileRead d = false →
      ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
        execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d) pc32 d =
          some (nextPc, some prod, sh') := by
    intro hrdS hpure sh' env'
    have hsrc1 : (opSrcRegs d.instr.op).1 = some rs1 := by rw [hop]; cases k <;> rfl
    have hsrc2 : (opSrcRegs d.instr.op).2 = some rs2 := by rw [hop]; cases k <;> rfl
    have hnv1 : isVolatileOrSideEffectReg d.raddr1 = false := by
      rw [hr1Eq]; exact (src_nonVolatile_of_pure hpure).1 rs1 hsrc1
    have hnv2 : isVolatileOrSideEffectReg d.raddr2 = false := by
      rw [hr2Eq]; exact (src_nonVolatile_of_pure hpure).2 rs2 hsrc2
    have hget1 := evalRegs_get_eq_of_nonVolatile_r1 cid core sh' shared env' env hnv1
    have hget2 := evalRegs_get_eq_of_nonVolatile_r2 cid core sh' shared env' env hnv2
    rw [hr1Eq] at hget1; rw [hr2Eq] at hget2
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_mul cid sh' _ pc32 d.size hop, hnpcMask, hget1, hget2, ← hrdEq, hrdS]
    rfl
  obtain ⟨k', q', hk', _, htMid, htHi, hbp, hrun, hrel⟩ :=
    writeback_dispatch_stream_explicit cid q q4 core shared shared envs readys t0 t0
      (by decide) (Nat.le_refl _) (by omega) htrap hpwb hdec href hcrb hsh1Eq.symm hrun4
      hrm4 hcs4 hnqr4 hwb4 hdpNow hrdMatch (fun _ => rfl) hnqrNext hpureDp
  exact ⟨k', t0, t0 + 4, q',
    streamStepContract_of_ldRs1 htrap hcs (by omega) htMid htHi hbp (fun _ => by omega), hrun, hrel⟩

/-- Stream refinement for `Zmmul` (backwards-compatible projection of
`mul_refines_stepCore_stream_explicit`). -/
theorem mul_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {k : MulKind} {rd rs1 rs2 : Reg}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hpcpi : q.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared (envs t0) d = none)
    (hop : d.instr.op = mulKindToOp k rd rs1 rs2)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (hrs2 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs2
      = rs2.toBitVec5)
    (htrap1 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      1#1)
    (hecall0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_ecall_ebreak =
        0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hmul : decodeMulKind (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      some k) :
    ∃ k' tRd tWb, ∃ q',
      k' ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k' ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k' = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k', tRd, tWb, q', hc, hrun, hrel⟩ :=
    mul_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs hst
      hsa hbr hnpc hrd hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href
      hnqrNext hcrb hop hrdDec hrs1 hrs2 htrap1 hecall0 hjalr0 hmul
  exact ⟨k', tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- Single-instruction refinement for all 4 `Zmmul` instructions (`MUL`, `MULH`, `MULHSU`,
`MULHU`) from `CleanBoundary.readyLdRs1` (constant `env`, `mem_ready = true` corollary of
`mul_refines_stepCore_stream`). -/
theorem mul_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {k : MulKind} {rd rs1 rs2 : Reg}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hpcpi : q.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared env d = none)
    (hop : d.instr.op = mulKindToOp k rd rs1 rs2)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (hrs2 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs2
      = rs2.toBitVec5)
    (htrap1 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      1#1)
    (hecall0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_ecall_ebreak =
        0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hmul : decodeMulKind (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      some k) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k' ≥ 1, ∃ q', runPicoCore cid q shared env k' = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k', _, _, q', hk', _, _, _, hrun, hrel⟩ :=
    mul_refines_stepCore_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hpwb hrm hcs hst hsa hbr hnpc hrd hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
      hsec hlmv hdt hphw hdec href hnqrNext hcrb hop hrdDec hrs1 hrs2 htrap1 hecall0 hjalr0 hmul
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k', hk', q', hrun, hrel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
