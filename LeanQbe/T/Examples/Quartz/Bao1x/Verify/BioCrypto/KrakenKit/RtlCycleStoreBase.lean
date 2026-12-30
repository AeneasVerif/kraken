/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleFlowBase

/-!
# Exact `qPicoRv32` RTL Cycle Lemma for Stores (`KrakenKit.RtlCycleStoreBase`)

Proves `store_exact_cycles`: under `runPicoCore` (`qPicoRv32.stepFn`, `mem_ready = true`), every
non-self-modifying store (`SB`, `SH`, `SW`, `C.SW`, `C.SWSP`) executes between consecutive
`ReadyBoundary` states in **exact** `5 + (if isUnaligned32At cid shared nextPc then 1 else 0)`
cycles — **100% independent of store address `addr`**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

@[expose] public section

/-- Shared state produced by a store of kind `k` writing `sval` to `addr`. -/
def storeWrittenShared (cid : CoreId) (sh : BioSharedState) (k : PicoStoreKind)
    (addr sval : BitVec 32) : BioSharedState :=
  match k with
  | .sb => bioWriteByte cid sh addr (sval.setWidth 8)
  | .sh => bioWriteHalf cid sh addr (sval.setWidth 16)
  | .sw => bioWriteWord32 cid sh addr sval

private theorem stmem_ws_eq {dec : PicoDecState} {k : PicoStoreKind} (ws : BitVec 2)
    (hfl : PicoStoreFlags dec k) :
    (if dec.mem.instr_sb != 0#1 then 2#2
     else if dec.mem.instr_sh != 0#1 then 1#2
     else if dec.mem.instr_sw != 0#1 then 0#2 else ws) = storeWordsize k := by
  rcases hfl with ⟨hsb, hsh, hsw⟩
  cases k <;> simp [storeWordsize, hsb, hsh, hsw, QuartzSimp.bv1_ofBool_ne_zero] <;> decide

private theorem store_stmem_done_3cyc (cid : CoreId) (core : BioCoreState) (sh1 : BioSharedState)
    (env : BioCoreEnv) (d : DecodedBioInstr) (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64)
    (pc32 w : BitVec 32) (evalRegs : RegFile 32)
    (hevenNext : (pc32 + BitVec.ofNat 32 d.size).getLsbD 0 = false)
    (hnpcMask : (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 d.size)
    (himm : (picoDecodeAll w).decoded_imm = imm64.toBitVec.setWidth 32)
    (hfl : PicoStoreFlags (picoDecodeAll w) k)
    (hnqrNext : NoQuantaRdAt cid sh1 (pc32 + BitVec.ofNat 32 d.size))
    (hnosm : InstrMemEqAt cid sh1
      (storeWrittenShared cid sh1 k (evalRegs.get rs1 + imm64.toBitVec.setWidth 32)
        (evalRegs.get rs2)) (pc32 + BitVec.ofNat 32 d.size))
    (qA : PicoRv32State) (hrmA : RegsAndMulInv qA core)
    (hcsA : qA.core.exec.cpu_state = cpuStateStmem)
    (hlsA : qA.core.exec.latched_store = 0#1) (hbrA : qA.core.exec.latched_branch = 0#1)
    (hnpcA : qA.core.exec.reg_next_pc_hi = (pc32 + BitVec.ofNat 32 d.size).extractLsb' 1 31)
    (hop1A : qA.core.exec.reg_op1 = evalRegs.get rs1)
    (hop2A : qA.core.exec.reg_op2 = evalRegs.get rs2)
    (hallA : DecAllAgrees qA.core.dec w) (_hdtA : qA.core.dec.decoder_trigger = 0#1)
    (hnqrA : FetchNoQuantaRd qA.core.dec)
    (hpaA : PrefetchActive cid sh1 (pc32 + BitVec.ofNat 32 d.size) qA.core.mem)
    (hmdA : (memCombEval
      { resetn := 1#1, mem := qA.core.mem
      , next_pc_hi := (pc32 + BitVec.ofNat 32 d.size).extractLsb' 1 31
      , reg_op1 := qA.core.exec.reg_op1, reg_op2 := qA.core.exec.reg_op2
      , latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata := bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
      }).mem_done = 1#1) :
    let nextPc := pc32 + BitVec.ofNat 32 d.size
    let sh2 := storeWrittenShared cid sh1 k (evalRegs.get rs1 + imm64.toBitVec.setWidth 32)
      (evalRegs.get rs2)
    ∃ qD : PicoRv32State,
      runPicoCore cid qA sh1 env 3 = (qD, sh2) ∧
      qD.core.dec.decoder_trigger = 1#1 ∧
      RegsAndMulInv qD { core with pc := nextPc } ∧
      qD.core.exec.cpu_state = cpuStateFetch ∧
      qD.core.exec.latched_store = 0#1 ∧
      qD.core.exec.latched_branch = 0#1 ∧
      qD.core.exec.reg_next_pc_hi = (nextPc &&& ~~~1#32).extractLsb' 1 31 ∧
      FetchMemInv cid sh2 (nextPc &&& ~~~1#32) qD.core.mem qD.core.dec qD.core.exec.pcpi_insn ∧
      FetchNoQuantaRd qD.core.dec := by
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
  let sval := evalRegs.get rs2
  let sh2 := storeWrittenShared cid sh1 k addr sval
  have hflA : PicoStoreFlags qA.core.dec k := by
    have hmemEq : qA.core.dec.mem = (picoDecodeAll w).mem := hallA.2.2.2.2.2.2.2.1
    rcases hfl with ⟨h1, h2, h3⟩
    exact ⟨(by
        rw [hmemEq]
        exact h1), (by
        rw [hmemEq]
        exact h2), (by
        rw [hmemEq]
        exact h3)⟩
  have ⟨hprA, hriA, _, hwrA0⟩ := hpaA.mem_flags
  -- Cycle A→B: prefetch finish + Stage-1 + `mem_do_wdata := 1`
  have ⟨_, _, _, hfrdA, _, _, _, hstA, hregsB, hshWrA⟩ :=
    nonFetchLdRs1_no_stall cid qA sh1 env true (by
      rw [hcsA]
      decide) (by
      rw [hcsA]
      decide) hnqrA
  have hnowrA := hpaA.no_bus_write (q := qA) (inp := mkPicoCoreIn cid qA sh1 env true) true
  have hstepA : stepPicoCore cid qA sh1 env true =
      ((picoRv32EvalStep qA (mkPicoCoreIn cid qA sh1 env true)).1, sh1) := by
    rw [stepPicoCore_eq_eval]
    dsimp only
    rw [hstA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowrA, hfrdA, popMaskedFifos_zero, hshWrA]
  have hpA := picoRv32EvalStep_stmem_proj cid qA sh1 env true hcsA
    hrmA.2.2.2.2.2.1 hrmA.2.2.2.2.2.2.1 hrmA.2.2.2.1
  rcases hpA with ⟨hpmB, htrB, hpvB, htcB, htoB, hcsB, hnpcB, hop1B, hop2B, hlsB, hlbB,
    hdecB, _, hmemB⟩
  have hwbA_np :
      (wbCombEval { resetn := 1#1, exec := qA.core.exec, dec := qA.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval, nextPc]
    rw [hbrA, hnpcA]
    simp
  have hrdataA : (mkPicoCoreIn cid qA sh1 env true).mem_rdata =
      bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  have hpsA := mem_prefetch_step cid sh1 nextPc qA.core.mem qA.core.exec.reg_op1
    qA.core.exec.reg_op2 (storeWordsize k) 0#1 0#1 0#1 1#1 hevenNext hpaA
  dsimp only at hpsA
  cases hpsA with
  | needSecond hmd0 _ _ => exact absurd (hmd0.symm.trans hmdA) (by decide)
  | done hdoneA _ hrlatA hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBrq hmBphw =>
    let qB := (picoRv32EvalStep qA (mkPicoCoreIn cid qA sh1 env true)).1
    have hrmB : RegsAndMulInv qB core :=
      ⟨(by
          rw [hregsB]
          exact hrmA.1), (by
          rw [hregsB]
          exact hrmA.2.1),
        (by
            rw [hregsB]
            exact hrmA.2.2.1), hpmB, htrB, hpvB, htcB, htoB⟩
    have hcsBEq : qB.core.exec.cpu_state = cpuStateStmem := by
      rw [hcsB]
      dsimp only [fsmExecMemEval]
      rw [hprA, hcsA]
      simp
    have hop1BEq : qB.core.exec.reg_op1 = addr := by
      rw [hop1B, hwbA_np, hbrA, bv1_ofBool_t, hrdataA]
      dsimp only [fsmExecMemEval]
      rw [hprA, hwrA0, hdoneA, hop1A, hallA.2.2.2.1, himm]
      simp [addr]
    have hop2BEq : qB.core.exec.reg_op2 = sval := hop2B.trans hop2A
    have hdecBS1 : DecStage1Agrees qB.core.dec (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qB]
      rw [hdecB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA, ← hrlatA]
      exact stepDecodeEval_stage1_agrees _ rfl (by
        dsimp only
        rw [hriA, hdoneA]
        rfl)
    have hdtB : qB.core.dec.decoder_trigger = 1#1 := by
      dsimp only [qB]
      rw [hdecB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA]
      dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hprA, hriA, hdoneA]
      rfl
    have hdptB : qB.core.dec.decoder_pseudo_trigger = 0#1 := by
      dsimp only [qB]
      rw [hdecB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA]
      dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hprA, hdoneA]
      rfl
    have hnqrB : FetchNoQuantaRd qB.core.dec :=
      dec_raddr_ne_20_of_stage1 hdecBS1 hnqrNext.1 hnqrNext.2
    have hmemBEq : qB.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        , mem := qA.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qA.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
            , reg_op1 := qA.core.exec.reg_op1, reg_op2 := qA.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata :=
              bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
        , next_mem_wordsize := storeWordsize k
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 1#1 } := by
      dsimp only [qB]
      rw [hmemB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hrmA.2.2.2.2.1]
      have hsL : ∀ inp : StepFsmIn, inp.mem_done = 1#1 → inp.mem.mem_do_wdata = 0#1 →
          (fsmExecMemEval inp).s_launch = 1#1 := fun inp hm hw => by
        dsimp only [fsmExecMemEval]
        rw [hm, hw]
        simp
      have hsWs : ∀ inp : StepFsmIn, inp.mem_done = 1#1 → inp.mem.mem_do_wdata = 0#1 →
          PicoStoreFlags inp.dec k → (fsmExecMemEval inp).s_ws = storeWordsize k :=
        fun inp hm hw hflI => by
          dsimp only [fsmExecMemEval]
          rw [hm, hw]
          simpa only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.or_true,
            Bool.not_false, Bool.and_true, ↓reduceIte] using
            stmem_ws_eq inp.mem.mem_wordsize hflI
      rw [hsL _ hdoneA hwrA0, hsWs _ hdoneA hwrA0 hflA, hdoneA]
      simp
    have hmBws : qB.core.mem.mem_wordsize = storeWordsize k := by
      rw [hmemBEq]
      rfl
    rw [← hmemBEq] at hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBrq hmBphw
    -- Cycle B→C: data-write bus launch + Stage-2 decode
    have ⟨_, _, _, hfrdB, _, _, _, hstB, hregsC, hshWrB⟩ :=
      nonFetchLdRs1_no_stall cid qB sh1 env true (by
        rw [hcsBEq]
        decide) (by
        rw [hcsBEq]
        decide)
        hnqrB
    have hnowrB : ((picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_valid != 0#1 &&
        !(picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_instr != 0#1 &&
        (picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_wstrb != 0#4 && true) =
        false := by
      dsimp only [picoRv32EvalStep]
      simp [hmBval]
    have hstepB : stepPicoCore cid qB sh1 env true =
        ((picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).1, sh1) := by
      rw [stepPicoCore_eq_eval]
      dsimp only
      rw [hstB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowrB, hfrdB, popMaskedFifos_zero, hshWrB]
    have hpB := picoRv32EvalStep_stmem_proj cid qB sh1 env true hcsBEq
      hrmB.2.2.2.2.2.1 hrmB.2.2.2.2.2.2.1 hrmB.2.2.2.1
    rcases hpB with ⟨hpmC, htrC, hpvC, htcC, htoC, hcsC, hnpcC, hop1C, hop2C, hlsC, hlbC,
      hdecC, hpcpiC, hmemC⟩
    have hbs := mem_store_bus_launch cid sh1 nextPc qB.core.mem
      (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
      addr sval (mkPicoCoreIn cid qB sh1 env true).mem_rdata k
      hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBws hmBphw
    dsimp only at hbs
    rcases hbs with ⟨hmcBDone, hmCst, hmCval, hmCins, hmCaddr, hmCwdata, hmCwstrb, hmCwstrbNz,
      hmCpr, hmCri, hmCrd, hmCwr, hmCsec, hmCfw, _, hmCphw⟩
    have hbrB : qB.core.exec.latched_branch = 0#1 := hlbB.trans hbrA
    have hmcBDone' : (memCombEval
        { resetn := 1#1, mem := qB.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
        , reg_op1 := qB.core.exec.reg_op1, reg_op2 := qB.core.exec.reg_op2
        , latched_branch := qB.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }).mem_done = 0#1 := by
      rw [hop1BEq, hop2BEq, hbrB, bv1_ofBool_t]
      exact hmcBDone
    let qC := (picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).1
    have hrmC : RegsAndMulInv qC core :=
      ⟨(by
          rw [hregsC]
          exact hrmB.1), (by
          rw [hregsC]
          exact hrmB.2.1),
        (by
            rw [hregsC]
            exact hrmB.2.2.1), hpmC, htrC, hpvC, htcC, htoC⟩
    have hcsCEq : qC.core.exec.cpu_state = cpuStateStmem := by
      rw [hcsC, hmcBDone']
      dsimp only [fsmExecMemEval]
      rw [hcsBEq]
      simp
    have hop1CEq : qC.core.exec.reg_op1 = addr := by
      rw [hop1C]
      dsimp only [fsmExecMemEval]
      rw [hmBwr, hop1BEq]
      simp
    have hop2CEq : qC.core.exec.reg_op2 = sval := hop2C.trans hop2BEq
    have hdecCS2 : DecStage2Agrees qC.core.dec (picoLatchedWord cid sh1 nextPc) ∧
        qC.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qC]
      rw [hdecC, hpcpiC]
      exact stepDecodeEval_stage2_agrees _ (picoLatchedWord cid sh1 nextPc) rfl (by simp [hmBri])
        hdtB hdptB hdecBS1 hmBrq
    have hdtC : qC.core.dec.decoder_trigger = 0#1 := by
      dsimp only [qC]
      rw [hdecC, hmcBDone']
      dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmBri]
      simp
    have hnqrC : FetchNoQuantaRd qC.core.dec := by
      dsimp only [NoQuantaRdAt] at hnqrNext
      rw [picoDecodeAll_eq_direct] at hnqrNext
      exact ⟨(by
          rw [hdecCS2.1.2.1]
          exact hnqrNext.1), (by
          rw [hdecCS2.1.2.2.1]
          exact hnqrNext.2)⟩
    have hmemCEq : qC.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata
        , mem := qB.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qB.core.mem
            , next_pc_hi :=
              (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
            , reg_op1 := addr, reg_op2 := sval, latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }
        , next_mem_wordsize := qB.core.mem.mem_wordsize
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 1#1 } := by
      dsimp only [qC]
      rw [hmemC, hmcBDone']
      have hsL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
          (fsmExecMemEval inp).s_launch = 0#1 := fun inp h => by
        dsimp only [fsmExecMemEval]
        rw [h]
        simp
      have hsWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
          (fsmExecMemEval inp).s_ws = inp.mem.mem_wordsize := fun inp h => by
        dsimp only [fsmExecMemEval]
        rw [h]
        simp
      rw [hsL0 _ hmBwr, hsWs0 _ hmBwr, hop1BEq, hop2BEq, hbrB, hrmB.2.2.2.2.1, bv1_ofBool_t,
        hmBpr, hmBri, hmBrd, hmBwr]
      simp
    rw [← hmemCEq] at hmCst hmCval hmCins hmCaddr hmCwdata hmCwstrb hmCwstrbNz hmCpr hmCri
    rw [← hmemCEq] at hmCrd hmCwr hmCsec hmCfw hmCphw
    -- Cycle C→D: bus write commits `sh2` + Stage-3 decode → `fetchWait` (`prefetchedStage2`)
    have ⟨_, _, _, hfrdC, _, _, _, hstC, hregsD, _⟩ :=
      nonFetchLdRs1_no_stall cid qC sh1 env true (by
        rw [hcsCEq]
        decide) (by
        rw [hcsCEq]
        decide)
        hnqrC
    have hshWrC2 : applyHwWriteOutputsFromCore sh2
        (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2 = sh2 := by
      let inpC := mkPicoCoreIn cid qC sh1 env true
      let wbC := wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }
      have hwenC : wbC.cpuregs_wen = 0#1 := by
        dsimp only [wbC, wbCombEval]
        rw [hcsCEq]
        simp [cpuStateStmem, cpuStateFetch]
      let regsInC : PicoRegsBioIn :=
        { reset_n := 1#1, wen := wbC.cpuregs_wen, ren1 := wbC.cpuregs_ren1
        , ren2 := wbC.cpuregs_ren2, waddr := wbC.cpuregs_waddr, raddr1 := wbC.cpuregs_raddr1
        , raddr2 := wbC.cpuregs_raddr2, wdata := wbC.cpuregs_wdata
        , regfifo_rdata_0 := inpC.regfifo_rdata_0, regfifo_rdata_1 := inpC.regfifo_rdata_1
        , regfifo_rdata_2 := inpC.regfifo_rdata_2, regfifo_rdata_3 := inpC.regfifo_rdata_3
        , gpio_pins := inpC.gpio_pins, aggregated_events := inpC.aggregated_events
        , core_id := inpC.core_id, clk_count := inpC.clk_count }
      rw [applyHwWriteOutputsFromCore_eq_regsOut]
      exact applyHwWriteOutputs_wen_zero sh2 qC.cpuregs regsInC hwenC
    have hbusWrEq : bioWriteMasked cid sh1
        ((qC.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        qC.core.mem.mem_wdata qC.core.mem.mem_wstrb = sh2 := by
      let mcInB : MemCombIn :=
        { resetn := 1#1, mem := qB.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
        , reg_op1 := addr, reg_op2 := sval, latched_branch := 0#1
        , mem_ready := 1#1, mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }
      rw [hmCaddr, bv32_align4_eq_extract_app, bioWriteMasked_align4, hmCwdata, hmCwstrb]
      have hms := memComb_store_eq cid sh1 mcInB k hmBws
      cases k <;> exact hms
    have hstepC : stepPicoCore cid qC sh1 env true =
        ((picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).1, sh2) := by
      rw [stepPicoCore_eq_eval]
      dsimp only
      rw [hstC]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [applyHwOutToShared]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcond : ((picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_valid != 0#1 &&
          !(picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_instr != 0#1 &&
          (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_wstrb != 0#4 && true) =
          true := by
        dsimp only [picoRv32EvalStep]
        have hnz : (qC.core.mem.mem_wstrb != 0#4) = true := by
          simp [bne, beq_false_of_ne hmCwstrbNz]
        simp [hmCval, hmCins, hnz]
      rw [hcond]
      simp only [↓reduceIte]
      have hbw : bioWriteMasked cid sh1
          (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_addr
          (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_wdata
          (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_wstrb = sh2 := hbusWrEq
      rw [hbw, hfrdC, popMaskedFifos_zero, hshWrC2]
    have hpC := picoRv32EvalStep_stmem_proj cid qC sh1 env true hcsCEq
      hrmC.2.2.2.2.2.1 hrmC.2.2.2.2.2.2.1 hrmC.2.2.2.1
    rcases hpC with ⟨hpmD, htrD, hpvD, htcD, htoD, hcsD, hnpcD, _, _, hlsD, hlbD,
      hdecD, hpcpiD, hmemD⟩
    have hbf := mem_store_bus_finish cid sh1 nextPc qC.core.mem
      (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
      addr sval (mkPicoCoreIn cid qC sh1 env true).mem_rdata qC.core.mem.mem_wordsize
      hmCst hmCval hmCpr hmCri hmCrd hmCwr hmCsec hmCfw hmCphw
    dsimp only at hbf
    rcases hbf with ⟨hmcCDone, hmDst, hmDval, hmDpr, hmDri, hmDrd, hmDwr, hmDsec, hmDlmv, hmDphw⟩
    have hbrC : qC.core.exec.latched_branch = 0#1 := hlbC.trans hbrB
    have hmcCDone' : (memCombEval
        { resetn := 1#1, mem := qC.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
        , reg_op1 := qC.core.exec.reg_op1, reg_op2 := qC.core.exec.reg_op2
        , latched_branch := qC.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }).mem_done = 1#1 := by
      rw [hop1CEq, hop2CEq, hbrC, bv1_ofBool_t]
      exact hmcCDone
    let qD := (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).1
    have hrmD : RegsAndMulInv qD { core with pc := nextPc } :=
      ⟨(by
          rw [hregsD]
          exact hrmC.1), (by
          rw [hregsD]
          exact hrmC.2.1),
        (by
            rw [hregsD]
            exact hrmC.2.2.1), hpmD, htrD, hpvD, htcD, htoD⟩
    have hcsDEq : qD.core.exec.cpu_state = cpuStateFetch := by
      rw [hcsD, hmcCDone']
      dsimp only [fsmExecMemEval]
      rw [hmCpr]
      rfl
    have hdecDAll : DecAllAgrees qD.core.dec (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qD]
      rw [hdecD]
      exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
        (by simp [hmCri]) (Or.inl hdtC) hdecCS2.1).1
    have hpcpiDEq : qD.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qD]
      rw [hpcpiD]
      exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
        (by simp [hmCri]) (Or.inl hdtC) hdecCS2.1).2.trans hdecCS2.2
    have hdtD : qD.core.dec.decoder_trigger = 1#1 := by
      dsimp only [qD]
      rw [hdecD, hmcCDone']
      dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmCpr]
      rfl
    have hdptD : qD.core.dec.decoder_pseudo_trigger = 1#1 := by
      dsimp only [qD]
      rw [hdecD, hmcCDone']
      dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmCpr]
      rfl
    have hnqrD : FetchNoQuantaRd qD.core.dec :=
      ⟨(by
          rw [hdecDAll.2.1]
          exact hnqrNext.1), (by
          rw [hdecDAll.2.2.1]
          exact hnqrNext.2)⟩
    have hmemDEq : qD.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata
        , mem := qC.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qC.core.mem
            , next_pc_hi :=
              (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
            , reg_op1 := addr, reg_op2 := sval, latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }
        , next_mem_wordsize := qC.core.mem.mem_wordsize
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [qD]
      rw [hmemD, hmcCDone']
      have hsL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
          (fsmExecMemEval inp).s_launch = 0#1 := fun inp h => by
        dsimp only [fsmExecMemEval]
        rw [h]
        simp
      have hsWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
          (fsmExecMemEval inp).s_ws = inp.mem.mem_wordsize := fun inp h => by
        dsimp only [fsmExecMemEval]
        rw [h]
        simp
      rw [hsL0 _ hmCwr, hsWs0 _ hmCwr, hop1CEq, hop2CEq, hbrC, hrmC.2.2.2.2.1, bv1_ofBool_t]
      simp
    rw [← hmemDEq] at hmDst hmDval hmDpr hmDri hmDrd hmDwr hmDsec hmDlmv hmDphw
    have hfmi1 : FetchMemInv cid sh1 nextPc qD.core.mem qD.core.dec qD.core.exec.pcpi_insn :=
      .prefetchedStage2 hmDst hmDval hmDpr hmDri hmDrd hmDwr hmDsec hmDlmv hdtD hdptD
        hdecDAll hpcpiDEq hmDphw
    refine ⟨qD, ?_, hdtD, hrmD, hcsDEq, hlsD.trans (hlsC.trans (hlsB.trans hlsA)),
      hlbD.trans hbrC, (by
          rw [hnpcMask]
          exact hnpcD.trans (hnpcC.trans (hnpcB.trans hnpcA))),
      (by
          rw [hnpcMask]
          exact fetchMemInv_of_mem hnosm hfmi1), hnqrD⟩
    rw [show (3 : Nat) = 1 + (1 + 1) from rfl, runPicoCore_add]
    change (let p := stepPicoCore cid qA sh1 env true; runPicoCore cid p.1 p.2 env (1 + 1)) = _
    rw [hstepA]
    dsimp only
    rw [runPicoCore_add]
    change (let p := stepPicoCore cid qB sh1 env true; runPicoCore cid p.1 p.2 env 1) = _
    rw [hstepB]
    exact hstepC

/-- Single-cycle `cpuStateStmem` prefetch advance when `nextPc` is an unaligned 32-bit instruction
(`mem_done = 0#1` → `fetching2` with `mem_la_secondword = 1#1` and `mem_done = 1#1` next cycle). -/
private theorem store_stmem_needSecond_step (cid : CoreId) (core : BioCoreState)
    (sh1 : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr} (rs1 rs2 : Reg)
    (pc32 nextPc w : BitVec 32) (evalRegs : RegFile 32) (q1 : PicoRv32State)
    (hevenNext : nextPc.getLsbD 0 = false)
    (hdec : bioDecode (bioFetchHalf cid sh1 pc32) (bioFetchWord32 cid sh1 pc32) = some d)
    (href : bioRefinableInstr d = true)
    (hrm1 : RegsAndMulInv q1 core) (hcs1 : q1.core.exec.cpu_state = cpuStateStmem)
    (hls1 : q1.core.exec.latched_store = 0#1) (hbr1 : q1.core.exec.latched_branch = 0#1)
    (hnpc1 : q1.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hop1 : q1.core.exec.reg_op1 = evalRegs.get rs1)
    (hop2 : q1.core.exec.reg_op2 = evalRegs.get rs2)
    (hall1 : DecAllAgrees q1.core.dec w) (hdt1 : q1.core.dec.decoder_trigger = 0#1)
    (hnqr1 : FetchNoQuantaRd q1.core.dec) (hpa1 : PrefetchActive cid sh1 nextPc q1.core.mem)
    (hmd0 : (memCombEval
      { resetn := 1#1, mem := q1.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
      , latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata := bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
      }).mem_done = 0#1)
    (hwEq : w = picoLatchedWord cid sh1 pc32) :
    ∃ q2 : PicoRv32State,
      stepPicoCore cid q1 sh1 env true = (q2, sh1) ∧
      RegsAndMulInv q2 core ∧ q2.core.exec.cpu_state = cpuStateStmem ∧
      q2.core.exec.latched_store = 0#1 ∧ q2.core.exec.latched_branch = 0#1 ∧
      q2.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q2.core.exec.reg_op1 = evalRegs.get rs1 ∧ q2.core.exec.reg_op2 = evalRegs.get rs2 ∧
      DecAllAgrees q2.core.dec w ∧ q2.core.dec.decoder_trigger = 0#1 ∧
      FetchNoQuantaRd q2.core.dec ∧ PrefetchActive cid sh1 nextPc q2.core.mem ∧
      (memCombEval
        { resetn := 1#1, mem := q2.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
        , reg_op1 := q2.core.exec.reg_op1, reg_op2 := q2.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid sh1 ((q2.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        }).mem_done = 1#1 := by
  have ⟨_, _, _, hfrd2, _, _, _, hst2, hregs2, hshWr2⟩ :=
    nonFetchLdRs1_no_stall cid q1 sh1 env true (by
      rw [hcs1]
      decide) (by
      rw [hcs1]
      decide) hnqr1
  have hnowr2 := hpa1.no_bus_write (q := q1) (inp := mkPicoCoreIn cid q1 sh1 env true) true
  have hstep2 : stepPicoCore cid q1 sh1 env true =
      ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1, sh1) := by
    rw [stepPicoCore_eq_eval]
    dsimp only
    rw [hst2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowr2, hfrd2, popMaskedFifos_zero, hshWr2]
  have hp2 := picoRv32EvalStep_stmem_proj cid q1 sh1 env true hcs1
    hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
  rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, hnpc2, hop1_2, hop2_2, hls2, hlb2,
    hdec2, _, hmem2⟩
  have hwb2_np :
      (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]
    rw [hbr1, hnpc1]
    simp
  have ⟨hpr1', hri1', hrd1', hwr1'⟩ := hpa1.mem_flags
  let q2 := (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1
  have hrm2 : RegsAndMulInv q2 core :=
    ⟨(by
        rw [hregs2]
        exact hrm1.1), (by
        rw [hregs2]
        exact hrm1.2.1),
      (by
          rw [hregs2]
          exact hrm1.2.2.1), hpm2, htr2, hpv2, htc2, hto2⟩
  have hcs2Eq : q2.core.exec.cpu_state = cpuStateStmem := by
    rw [hcs2]
    dsimp only [fsmExecMemEval]
    rw [hpr1', hcs1]
    simp
  have hop1_2Eq : q2.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1_2, hwb2_np, hbr1, bv1_ofBool_t]
    dsimp only [fsmExecMemEval, mkPicoCoreIn]
    rw [hpr1', hmd0, hop1]
    rfl
  have hall2 : DecAllAgrees q2.core.dec w := by
    dsimp only [q2]
    rw [hdec2, hwb2_np, hbr1, bv1_ofBool_t]
    exact (stepDecodeEval_idle_preserves_all rfl rfl rfl
      (by
        dsimp only [mkPicoCoreIn]
        rw [hmd0]
        simp) (Or.inl hdt1) hall1).1
  have hdt2 : q2.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q2]
    rw [hdec2, hwb2_np, hbr1, bv1_ofBool_t]
    dsimp only [stepDecodeEval, fsmExecMemEval, mkPicoCoreIn]
    rw [hpr1', hri1', hmd0]
    simp
  have hnqr2 : FetchNoQuantaRd q2.core.dec := by
    rw [hwEq] at hall2
    exact fetchNoQuantaRd_of_stage2 hall2.toStage2 hdec href
  have hps1 := mem_prefetch_step cid sh1 nextPc q1.core.mem q1.core.exec.reg_op1
    q1.core.exec.reg_op2 q1.core.mem.mem_wordsize 1#1 1#1 0#1 0#1 hevenNext hpa1
  dsimp only at hps1
  cases hps1 with
  | done hdone1 => exact absurd (hdone1.symm.trans hmd0) (by decide)
  | needSecond _ _ hpa2Fn =>
    have hm2Eq : q2.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        , mem := q1.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := q1.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
            , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata :=
                bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
        , next_mem_wordsize := q1.core.mem.mem_wordsize
        , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
      have hmd0' : (memCombEval
          { resetn := 1#1, mem := q1.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
          , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
          , latched_branch := q1.core.exec.latched_branch, mem_ready := BitVec.ofBool true
          , mem_rdata := (mkPicoCoreIn cid q1 sh1 env true).mem_rdata }).mem_done = 0#1 := by
        rw [hwb2_np, hbr1, bv1_ofBool_t]
        exact hmd0
      dsimp only [q2]
      rw [hmem2, hmd0']
      have hsL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
          (fsmExecMemEval inp).s_launch = 0#1 := fun inp hp hm => by
        dsimp only [fsmExecMemEval]
        rw [hp, hm]
        rfl
      have hsWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
          (fsmExecMemEval inp).s_ws = inp.mem.mem_wordsize := fun inp hp hm => by
        dsimp only [fsmExecMemEval]
        rw [hp, hm]
        rfl
      rw [hsL0 _ hpr1' rfl, hsWs0 _ hpr1' rfl, hwb2_np, hbr1, hrm1.2.2.2.2.1, bv1_ofBool_t,
        hpr1', hri1', hrd1', hwr1']
      simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hpa2Pair := hpa2Fn rfl rfl rfl rfl
    have hgen : ∀ (m : PicoMemState) (op1 op2 : BitVec 32),
        PrefetchActive cid sh1 nextPc m → m.mem_la_secondword = 1#1 →
        (memCombEval
          { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
          , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata := bioReadWord32 cid sh1 ((m.mem_addr_hi ++ 0#2).cast (by decide))
          }).mem_done = 1#1 := by
      intro m op1 op2 hpaM hsecM
      cases hpaM with
      | phwPending _ _ _ _ _ _ _ _ hsec0 => exact absurd (hsec0.symm.trans hsecM) (by decide)
      | fetching1 _ _ _ _ _ _ _ hsec0 => exact absurd (hsec0.symm.trans hsecM) (by decide)
      | fetching2 _ _ hstf hvalf _ hprf hrif hrdf hwrf hsecf _ _ hclf =>
        dsimp only [memCombEval]
        rcases hclf with hc0 | hc0 <;> simp [hc0, hstf, hvalf, hprf, hrif, hrdf, hwrf, hsecf]
    have hpa2 : PrefetchActive cid sh1 nextPc q2.core.mem := by
      rw [hm2Eq]
      exact hpa2Pair.1
    have hsec2 : q2.core.mem.mem_la_secondword = 1#1 := by
      rw [hm2Eq]
      exact hpa2Pair.2
    exact ⟨q2, hstep2, hrm2, hcs2Eq, hls2.trans hls1, hlb2.trans hbr1, hnpc2.trans hnpc1,
      hop1_2Eq, hop2_2.trans hop2, hall2, hdt2, hnqr2, hpa2,
      hgen q2.core.mem q2.core.exec.reg_op1 q2.core.exec.reg_op2 hpa2 hsec2⟩

/-- Exact `runPicoCore` cycle count for ALL store instructions (`SB`, `SH`, `SW`, `C.SW`, `C.SWSP`)
from `CleanBoundary.readyLdRs1`:
`5 + (if isUnaligned32At cid shared nextPc then 1 else 0)` cycles — **100% independent of store
address `addr`!** -/
theorem store_exact_cycles (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {k : PicoStoreKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1) (hmrd : q.core.mem.mem_do_rdata = 0#1)
    (hmwr : q.core.mem.mem_do_wdata = 0#1) (hsec : q.core.mem.mem_la_secondword = 0#1)
    (hlmv : q.core.mem.last_mem_valid = 0#1) (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared env d = none)
    (hop : d.instr.op = k.toOp rs1 rs2 imm64)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1 =
      rs1.toBitVec5)
    (hrs2 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs2 =
      rs2.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm =
      imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal =
      0#1)
    (hld0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu =
      0#1)
    (himm0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi
        =
      0#1)
    (hsh0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai =
      0#1)
    (hst1 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw = 1#1)
    (hfl : PicoStoreFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k)
    (hnosm :
      let pc32 := core.pc &&& ~~~1#32
      let nextPc := pc32 + BitVec.ofNat 32 d.size
      let sh1 := popMaskedFifos shared (bioFifoRdMask d)
      let evalRegs := buildKrakenEvalRegs cid core shared env d
      let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
      let sval := evalRegs.get rs2
      let sh2 := storeWrittenShared cid sh1 k addr sval
      bioReadWord32 cid sh2 nextPc = bioReadWord32 cid sh1 nextPc ∧
      bioReadWord32 cid sh2 (nextPc + 2#32) = bioReadWord32 cid sh1 (nextPc + 2#32) ∧
      bioReadWord32 cid sh2 (nextPc + 4#32) = bioReadWord32 cid sh1 (nextPc + 4#32)) :
    let (core', shared', _) := stepCore cid core shared env
    let kCyc := 5 + if isUnaligned32At cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
                    then 1 else 0
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env kCyc = (q', shared') ∧
      ReadyBoundary cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  let evalRegs := buildKrakenEvalRegs cid core shared env d
  let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
  let sval := evalRegs.get rs2
  let sh2 := storeWrittenShared cid sh1 k addr sval
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd
  have hnpcMask := bv32_even_mask_eq hevenNext
  have hp := picoDecode_ports_eq w hbd
  have hr1Eq : d.raddr1 = rs1 := by rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have hr2Eq : d.raddr2 = rs2 := by rw [← hp.2.2.2.1, hrs2, reg_ofBitVec5_toBitVec5]
  have hrdNone : d.rd = none := by
    rw [← hp.2.2.2.2.2.2.1]
    dsimp only [picoEffectiveRd]
    rw [hst1]
    simp
  have hnpc' : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 := by
    rw [hnpc, nextPc_of_decStage2 hs2 hdec]
  have ⟨_, _, _, _, hd_fl, hd_lui, hd_ld, hd_st, hd_immC, hd_shC, _, hd_trap⟩ :=
    decStage2_eq_all_fields hs2
  have hpr1 : q.core.mem.mem_do_prefetch = 1#1 := by
    rw [hpr, hd_fl, hjalr0]
    rfl
  have ⟨hstep1, hregs1⟩ := ldRs1_step_unblocked cid q core shared env hrm hcs hmval hs2 hnoj hdec
    href hcrb
  have ⟨_, _, _, _, _, hr1Val, hr2Val, _⟩ :=
    ldRs1_regs_and_stall cid q core shared env true hrm hcs hs2 hnoj hdec href
  have hp1 := picoRv32EvalStep_ldRs1_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp1 with ⟨hpm1, htr1, hpv1, htc1, hto1, hcs1, _, hnpc1, hop1_1, hop2_1,
    hls1, hlb1, _, _, _, _, _, _, hdec1, _, hmem1⟩
  have hwb1_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]
    rw [hbr, hnpc']
    simp
  have hlaunch := mem_prefetch_launch cid shared nextPc q.core.mem q.core.exec.reg_op1
    q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata q.core.mem.mem_wordsize
    1#1 hevenNext hmst hmval hpr1 hri hmrd hmwr hsec hlmv (phwInv_of_phwInvNext hphw hdec)
  dsimp only at hlaunch
  let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
  have hrm1 : RegsAndMulInv q1 core := by
    refine ⟨(by
        rw [hregs1]
        exact hrm.1), (by
        rw [hregs1]
        exact hrm.2.1),
      (by
          rw [hregs1]
          exact hrm.2.2.1), hpm1, htr1, ?_, htc1, hto1⟩
    rw [hpv1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0]
    exact hrm.2.2.2.2.2.1
  have hcs1Eq : q1.core.exec.cpu_state = cpuStateStmem := by
    rw [hcs1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0, hd_lui, hlui0, hd_ld, hld0, hd_immC, himm0, hd_shC, hsh0, hd_st, hst1]
    rfl
  have hls1Eq : q1.core.exec.latched_store = 0#1 := by
    rw [hls1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0]
    exact hst
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1_1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0, hd_lui, hlui0, hr1Val, hr1Eq]
    rfl
  have hop2Eq : q1.core.exec.reg_op2 = evalRegs.get rs2 := by
    rw [hop2_1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0, hd_lui, hlui0, hd_ld, hld0, hd_immC, himm0, hd_shC, hsh0, hr2Val, hr2Eq]
    rfl
  have hdec1All : DecAllAgrees q1.core.dec w := by
    dsimp only [q1]
    rw [hdec1]
    exact (stepDecodeEval_derived_agrees _ w rfl (by simp [hri]) (Or.inl hdt) hs2).1
  have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q1]
    rw [hdec1]
    dsimp only [stepDecodeEval]
    simp [hri]
  have hnqr1 : FetchNoQuantaRd q1.core.dec :=
    fetchNoQuantaRd_of_stage2 hdec1All.toStage2 hdec href
  have hmeq1 : InstrMemEqAt cid shared sh1 nextPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
      nextPc
  have hnqrNext1 : NoQuantaRdAt cid sh1 nextPc := by
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeq1]
    exact hnqrNext
  have hnosm' : InstrMemEqAt cid sh1 sh2 nextPc := hnosm
  have hnqrNext2 : NoQuantaRdAt cid sh2 nextPc := by
    dsimp only [NoQuantaRdAt] at hnqrNext1 ⊢
    rw [picoLatchedWord_eq_of_mem hnosm']
    exact hnqrNext1
  have hq1Mem : q1.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1
      , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata
      , mem := q.core.mem
      , mc := memCombEval
          { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
          , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }
      , next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    have hdoR : ∀ inp : StepFsmIn, inp.instr_trap = 0#1 → inp.dec.cls.is_lui_auipc_jal = 0#1 →
        inp.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 →
        inp.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1 →
        inp.dec.cls.is_slli_srli_srai = 0#1 → inp.dec.cls.is_sb_sh_sw = 1#1 →
        (fsmLdRs1Eval inp).do_rinst = 1#1 :=
      fun inp ht hl hld hi hs hstI => by
        dsimp only [fsmLdRs1Eval]
        rw [ht, hl, hld, hi, hs, hstI]
        rfl
    dsimp only [q1]
    rw [hmem1, hwb1_np, hbr, bv1_ofBool_t, hlaunch.1,
      hdoR _ (hd_trap.trans htrap0) (hd_lui.trans hlui0) (hd_ld.trans hld0) (hd_immC.trans himm0)
        (hd_shC.trans hsh0) (hd_st.trans hst1), hrm.2.2.2.2.1, hpr1, hmrd, hmwr]
    simp
  have hpa1 : PrefetchActive cid sh1 nextPc q1.core.mem := by
    rw [hq1Mem]
    exact prefetchActive_of_mem hmeq1 (hlaunch.2.2.1 rfl)
  have hsec1 : q1.core.mem.mem_la_secondword = 0#1 := by
    rw [hq1Mem]
    exact prefetch_secondword_of_launch cid shared nextPc q.core.mem q.core.exec.reg_op1
      q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata q.core.mem.mem_wordsize
      1#1 hevenNext hmst hmval hpr1 hri hmrd hmwr hsec hlmv (phwInv_of_phwInvNext hphw hdec)
  have hmd1 := prefetch_memDone_iff_not_u32 cid sh1 nextPc q1.core.mem q1.core.exec.reg_op1
    q1.core.exec.reg_op2 hpa1 hsec1
  have hreachD :
      ∃ qD : PicoRv32State,
        runPicoCore cid q shared env (4 + if isUnaligned32At cid shared nextPc then 1 else 0) =
          (qD, sh2) ∧
        qD.core.dec.decoder_trigger = 1#1 ∧
        RegsAndMulInv qD { core with pc := nextPc } ∧
        qD.core.exec.cpu_state = cpuStateFetch ∧ qD.core.exec.latched_store = 0#1 ∧
        qD.core.exec.latched_branch = 0#1 ∧
        qD.core.exec.reg_next_pc_hi = (nextPc &&& ~~~1#32).extractLsb' 1 31 ∧
        FetchMemInv cid sh2 (nextPc &&& ~~~1#32) qD.core.mem qD.core.dec qD.core.exec.pcpi_insn ∧
        FetchNoQuantaRd qD.core.dec := by
    cases hu : isUnaligned32At cid shared nextPc with
    | false =>
      rw [isUnaligned32At_of_mem hmeq1.1, hu] at hmd1
      obtain ⟨qD, hrun3, hdtD, hrmD, hcsD, hlsD, hlbD, hnpcD, hfmiD, hnqrD⟩ :=
        store_stmem_done_3cyc cid core sh1 env d k rs1 rs2 imm64 pc32 w evalRegs hevenNext hnpcMask
          himm hfl hnqrNext1 hnosm' q1 hrm1 hcs1Eq hls1Eq (hlb1.trans hbr) (hnpc1.trans hnpc')
          hop1Eq hop2Eq hdec1All hdt1 hnqr1 hpa1 hmd1
      refine ⟨qD, ?_, hdtD, hrmD, hcsD, hlsD, hlbD, hnpcD, hfmiD, hnqrD⟩
      rw [show (4 + if false = true then 1 else 0) = 1 + 3 from rfl, runPicoCore_add]
      change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env 3) = _
      rw [hstep1]
      exact hrun3
    | true =>
      rw [isUnaligned32At_of_mem hmeq1.1, hu] at hmd1
      have hmeqPc : InstrMemEqAt cid shared sh1 pc32 :=
        instrMemEqAt_of_all cid
          (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
          pc32
      obtain ⟨q2, hstep2, hrm2, hcs2Eq, hls2Eq, hlb2Eq, hnpc2Eq, hop1_2Eq, hop2_2Eq, hall2, hdt2,
          hnqr2, hpa2, hmd2⟩ :=
        store_stmem_needSecond_step cid core sh1 env rs1 rs2 pc32 nextPc w evalRegs q1 hevenNext
          (by
            rw [bioFetchHalf_eq_of_mem hmeqPc.1, bioFetchWord32_eq_of_mem hmeqPc]
            exact hdec)
          href hrm1 hcs1Eq hls1Eq (hlb1.trans hbr) (hnpc1.trans hnpc') hop1Eq hop2Eq hdec1All
          hdt1 hnqr1 hpa1 hmd1 (picoLatchedWord_eq_of_mem hmeqPc).symm
      obtain ⟨qD, hrun3, hdtD, hrmD, hcsD, hlsD, hlbD, hnpcD, hfmiD, hnqrD⟩ :=
        store_stmem_done_3cyc cid core sh1 env d k rs1 rs2 imm64 pc32 w evalRegs hevenNext hnpcMask
          himm hfl hnqrNext1 hnosm' q2 hrm2 hcs2Eq hls2Eq hlb2Eq hnpc2Eq hop1_2Eq hop2_2Eq hall2
          hdt2 hnqr2 hpa2 hmd2
      refine ⟨qD, ?_, hdtD, hrmD, hcsD, hlsD, hlbD, hnpcD, hfmiD, hnqrD⟩
      rw [show (4 + if true = true then 1 else 0) = 1 + (1 + 3) from rfl, runPicoCore_add]
      change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env (1 + 3)) = _
      rw [hstep1]
      dsimp only
      rw [runPicoCore_add]
      change (let p := stepPicoCore cid q1 sh1 env true; runPicoCore cid p.1 p.2 env 3) = _
      rw [hstep2]
      exact hrun3
  rcases hreachD with ⟨qD, hrunD, hdtD, hrmD, hcsD, hlsD, hlbD, hnpcD, hfmiD, hnqrD⟩
  obtain ⟨q', hrunFw, hrdy⟩ := fetchWait_exact_cycles cid qD { core with pc := nextPc } sh2 env
    htrap hpwb hrmD hcsD hlsD hlbD hnpcD hfmiD hnqrD (by
      dsimp only
      rw [hnpcMask]
      exact hnqrNext2)
  have hfw1 : fetchWaitCycles cid sh2 (nextPc &&& ~~~1#32) qD.core.mem qD.core.dec = 1 := by
    dsimp only [fetchWaitCycles]
    rw [hdtD]
    rfl
  rw [hfw1] at hrunFw
  have hdpStore : execBioDatapath cid sh1 evalRegs pc32 d = some (nextPc, none, sh2) := by
    let mcIn : MemCombIn :=
      { resetn := 1#1, mem := { q.core.mem with mem_wordsize := storeWordsize k }
      , next_pc_hi := 0#31, reg_op1 := addr, reg_op2 := sval, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := 0#32 }
    dsimp only [execBioDatapath]
    rw [hrdNone, datapath_store cid sh1 evalRegs pc32 d.size mcIn hop rfl rfl rfl, hnpcMask]
    have hms := memComb_store_eq cid sh1 mcIn k rfl
    cases k <;> (
      rw [hms]
      rfl)
  have hstepCoreEq :
      stepCore cid core shared env = ({ core with pc := nextPc }, sh2, .stepped) := by
    dsimp only [stepCore]
    rw [htrap, hpwb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdec]
    dsimp only
    rw [hcrb]
    dsimp only
    rw [hdpStore, hrdNone]
  dsimp only
  rw [hstepCoreEq]
  refine ⟨q', ?_, hrdy⟩
  have hk : (5 + if isUnaligned32At cid shared nextPc then 1 else 0) =
      (4 + if isUnaligned32At cid shared nextPc then 1 else 0) + 1 := by omega
  rw [hk, runPicoCore_add, hrunD]
  exact hrunFw

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
