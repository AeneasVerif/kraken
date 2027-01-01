/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleFlowBase

/-!
# Exact `qPicoRv32` RTL Cycle Lemmas for Loads & Stores (`KrakenKit.RtlCycleMemBase`)

Proves exact `runPicoCore` (`qPicoRv32.stepFn`, `mem_ready = true`) cycle counts between
consecutive `ReadyBoundary` states for all load (`LB`, `LH`, `LW`, `LBU`, `LHU`, `C.LW`, `C.LWSP`)
and store (`SB`, `SH`, `SW`, `C.SW`, `C.SWSP`) instructions:
- `load_exact_cycles`: `5 + (if isUnaligned32At cid shared nextPc then 1 else 0)` cycles
  (completely independent of load address `addr`!).
- `store_exact_cycles`: `5 + (if isUnaligned32At cid shared nextPc then 1 else 0)` cycles
  (completely independent of store address `addr`!).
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

/-! ## 1. Load Helpers & `load_exact_cycles` (`5 + u32(nextPc)`) -/

private theorem ldmem_ws_eq {dec : PicoDecState} {k : PicoLoadKind} (ws : BitVec 2)
    (hfl : PicoLoadFlags dec k) :
    (if (dec.mem.instr_lb != 0#1) || (dec.mem.instr_lbu != 0#1) then 2#2
     else if (dec.mem.instr_lh != 0#1) || (dec.mem.instr_lhu != 0#1) then 1#2
     else if dec.mem.instr_lw != 0#1 then 0#2 else ws) = loadWordsize k := by
  rcases hfl with ⟨hlb, hlh, hlw, hlbu, hlhu, _⟩
  cases k <;> simp [loadWordsize, hlb, hlh, hlw, hlbu, hlhu, QuartzSimp.bv1_ofBool_ne_zero]

private theorem ldmem_lval_eq {k : PicoLoadKind} (w : BitVec 32) :
    let isLu := BitVec.ofBool (k == .lbu || k == .lhu || k == .lw)
    let isLh := BitVec.ofBool (k == .lh)
    let isLb := BitVec.ofBool (k == .lb)
    let lLo8 := w.extractLsb' 0 8
    let lMid8 : BitVec 8 :=
      if (isLu != 0#1) || (isLh != 0#1) then w.extractLsb' 8 8
      else if isLb != 0#1 then (w.extractLsb' 7 1).signExtend 8 else 0#8
    let lHi16 : BitVec 16 :=
      if isLu != 0#1 then w.extractLsb' 16 16
      else if isLh != 0#1 then (w.extractLsb' 15 1).signExtend 16
      else if isLb != 0#1 then (w.extractLsb' 7 1).signExtend 16 else 0#16
    ((lHi16 ++ ((lMid8 ++ lLo8).cast (by decide) : BitVec 16)).cast (by decide) : BitVec 32) =
      picoLoadExtend k w := by
  have hred : ∀ (k : PicoLoadKind),
      (BitVec.ofBool (k == .lbu || k == .lhu || k == .lw) != 0#1) =
        (match k with | .lbu | .lhu | .lw => true | _ => false) ∧
      (BitVec.ofBool (k == .lh) != 0#1) = (match k with | .lh => true | _ => false) ∧
      (BitVec.ofBool (k == .lb) != 0#1) = (match k with | .lb => true | _ => false) := by
    intro k'
    cases k' <;> decide
  obtain ⟨hlu, hlh, hlb⟩ := hred k
  dsimp only [picoLoadExtend]
  rw [hlu, hlh, hlb]
  cases k <;> (
    simp only [Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
    by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · simp [h16, h8]
      · have hsub : i - 8 < 8 := by omega
        have hadd : 8 + (i - 8) = i := by omega
        simp [h16, h8, hsub, hadd]
        try
          intro h0
          simp [h0]
    · have hsub : i - 16 < 16 := by omega
      have h8 : ¬(i < 8) := by omega
      have hadd : 16 + (i - 16) = i := by omega
      simp [h16, h8, hsub, hadd]
      try
        intro h0
        simp [h0])

private theorem load_ldmem_done_3cyc (cid : CoreId) (core : BioCoreState) (sh1 : BioSharedState)
    (env : BioCoreEnv) (d : DecodedBioInstr) (k : PicoLoadKind) (rd rs1 : Reg) (imm64 : Int64)
    (pc32 w : BitVec 32) (evalRegs : RegFile 32)
    (hevenNext : (pc32 + BitVec.ofNat 32 d.size).getLsbD 0 = false)
    (hnpcMask : (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 d.size)
    (hrdEq : d.rd = if rd == .x0 then none else some rd)
    (hop : d.instr.op = k.toOp rd rs1 imm64)
    (himm : (picoDecodeAll w).decoded_imm = imm64.toBitVec.setWidth 32)
    (hfl : PicoLoadFlags (picoDecodeAll w) k)
    (hnqrNext : NoQuantaRdAt cid sh1 (pc32 + BitVec.ofNat 32 d.size))
    (qA : PicoRv32State) (hrmA : RegsAndMulInv qA core)
    (hcsA : qA.core.exec.cpu_state = cpuStateLdmem)
    (hbrA : qA.core.exec.latched_branch = 0#1) (hsaA : qA.core.exec.latched_stalu = 0#1)
    (hnpcA : qA.core.exec.reg_next_pc_hi = (pc32 + BitVec.ofNat 32 d.size).extractLsb' 1 31)
    (hrdA : qA.core.exec.latched_rd = rd.toBitVec5)
    (hop1A : qA.core.exec.reg_op1 = evalRegs.get rs1)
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
    ∃ qD : PicoRv32State,
      runPicoCore cid qA sh1 env 3 = (qD, sh1) ∧
      RegsAndMulInv qD core ∧ qD.core.exec.cpu_state = cpuStateFetch ∧
      qD.core.exec.latched_branch = 0#1 ∧ qD.core.dec.decoder_trigger = 1#1 ∧
      FetchNoQuantaRd qD.core.dec ∧
      ∃ wbVal?,
        execBioDatapath cid sh1 evalRegs pc32 d = some (nextPc, wbVal?, sh1) ∧
        (∀ r, d.rd = some r → wbVal? = some qD.core.exec.reg_out) ∧
        FetchWbState cid sh1 qD rd qD.core.exec.reg_out nextPc := by
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
  have hflA : PicoLoadFlags qA.core.dec k := by
    have hmemEq : qA.core.dec.mem = (picoDecodeAll w).mem := hallA.2.2.2.2.2.2.2.1
    have hclsEq : qA.core.dec.cls = (picoDecodeAll w).cls := hallA.2.2.2.2.2.2.2.2.2.2
    rcases hfl with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hmemEq ▸ h1, hmemEq ▸ h2, hmemEq ▸ h3, hmemEq ▸ h4, hmemEq ▸ h5, hclsEq ▸ h6⟩
  have ⟨hprA, hriA, hrdA0, _⟩ := hpaA.mem_flags
  -- Cycle A→B: prefetch finish + Stage-1 + `mem_do_rdata := 1`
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
  have hpA := picoRv32EvalStep_ldmem_proj cid qA sh1 env true hcsA
    hrmA.2.2.2.2.2.1 hrmA.2.2.2.2.2.2.1 hrmA.2.2.2.1
  rcases hpA with ⟨hpmB, htrB, hpvB, htcB, htoB, hcsB, hnpcB, hop1B, _, _, hsaB, hlbB,
    hluB, hlhB, hlbLoadB, hrdB, hdecB, _, hmemB⟩
  have hwbA_np :
      (wbCombEval { resetn := 1#1, exec := qA.core.exec, dec := qA.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval, nextPc]
    rw [hbrA, hnpcA]
    simp
  have hrdataA : (mkPicoCoreIn cid qA sh1 env true).mem_rdata =
      bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  have hpsA := mem_prefetch_step cid sh1 nextPc qA.core.mem qA.core.exec.reg_op1
    qA.core.exec.reg_op2 (loadWordsize k) 0#1 0#1 1#1 0#1 hevenNext hpaA
  dsimp only at hpsA
  cases hpsA with
  | needSecond hmd0 _ _ => exact absurd (hmd0.symm.trans hmdA) (by decide)
  | done hdoneA _ hrlatA hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBrq hmBphw =>
    let qB := (picoRv32EvalStep qA (mkPicoCoreIn cid qA sh1 env true)).1
    have hrmB : RegsAndMulInv qB core :=
      ⟨hregsB ▸ hrmA.1, hregsB ▸ hrmA.2.1, hregsB ▸ hrmA.2.2.1, hpmB, htrB, hpvB, htcB, htoB⟩
    have hcsBEq : qB.core.exec.cpu_state = cpuStateLdmem := by
      rw [hcsB]
      dsimp only [fsmExecMemEval]
      rw [hprA, hcsA]
      simp
    have hop1BEq : qB.core.exec.reg_op1 = addr := by
      rw [hop1B, hwbA_np, hbrA, bv1_ofBool_t, hrdataA]
      dsimp only [fsmExecMemEval]
      rw [hprA, hdoneA, hrdA0, hop1A, hallA.2.2.2.1, himm]
      rfl
    have hluBEq : qB.core.exec.latched_is_lu =
        BitVec.ofBool (k == .lbu || k == .lhu || k == .lw) := by
      rw [hluB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA]
      dsimp only [fsmExecMemEval]
      rw [hprA, hdoneA, hrdA0, hflA.2.2.2.2.2]
      rfl
    have hlhBEq : qB.core.exec.latched_is_lh = BitVec.ofBool (k == .lh) := by
      rw [hlhB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA]
      dsimp only [fsmExecMemEval]
      rw [hprA, hdoneA, hrdA0, hflA.2.1]
      rfl
    have hlbLoadBEq : qB.core.exec.latched_is_lb = BitVec.ofBool (k == .lb) := by
      rw [hlbLoadB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA]
      dsimp only [fsmExecMemEval]
      rw [hprA, hdoneA, hrdA0, hflA.1]
      rfl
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
        , next_mem_wordsize := loadWordsize k
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 1#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [qB]
      rw [hmemB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hrmA.2.2.2.2.1]
      have hlL : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 1#1 →
          inp.mem.mem_do_rdata = 0#1 → (fsmExecMemEval inp).l_launch = 1#1 := fun inp hp hm hr => by
        dsimp only [fsmExecMemEval]
        rw [hp, hm, hr]
        rfl
      have hlWs : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 1#1 →
          inp.mem.mem_do_rdata = 0#1 → PicoLoadFlags inp.dec k →
          (fsmExecMemEval inp).l_ws = loadWordsize k := fun inp hp hm hr hflI => by
        dsimp only [fsmExecMemEval]
        rw [hp, hm, hr]
        simpa only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.or_true,
          Bool.not_false, Bool.and_true, ↓reduceIte] using ldmem_ws_eq inp.mem.mem_wordsize hflI
      rw [hlL _ hprA hdoneA hrdA0, hlWs _ hprA hdoneA hrdA0 hflA, hdoneA]
      simp
    have hmBws : qB.core.mem.mem_wordsize = loadWordsize k := by
      rw [hmemBEq]
      rfl
    rw [← hmemBEq] at hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBrq hmBphw
    -- Cycle B→C: data-read bus launch + Stage-2 decode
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
    have hpB := picoRv32EvalStep_ldmem_proj cid qB sh1 env true hcsBEq
      hrmB.2.2.2.2.2.1 hrmB.2.2.2.2.2.2.1 hrmB.2.2.2.1
    rcases hpB with ⟨hpmC, htrC, hpvC, htcC, htoC, hcsC, hnpcC, hop1C, _, _, hsaC, hlbC,
      hluC, hlhC, hlbLoadC, hrdC, hdecC, hpcpiC, hmemC⟩
    have hbl := mem_load_bus_launch cid sh1 nextPc qB.core.mem
      (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
      addr qB.core.exec.reg_op2 (mkPicoCoreIn cid qB sh1 env true).mem_rdata (loadWordsize k)
      hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBphw
    dsimp only at hbl
    rcases hbl with ⟨hmcBDone, hmCst, hmCval, hmCins, hmCaddr, hmCwstrb, hmCws,
      hmCpr, hmCri, hmCrd, hmCwr, hmCsec, hmCfw, _, hmCphw⟩
    have hbrB : qB.core.exec.latched_branch = 0#1 := hlbB.trans hbrA
    have hmcBDone' : (memCombEval
        { resetn := 1#1, mem := qB.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
        , reg_op1 := qB.core.exec.reg_op1, reg_op2 := qB.core.exec.reg_op2
        , latched_branch := qB.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }).mem_done = 0#1 := by
      rw [hop1BEq, hbrB, bv1_ofBool_t]
      exact hmcBDone
    let qC := (picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).1
    have hrmC : RegsAndMulInv qC core :=
      ⟨hregsC ▸ hrmB.1, hregsC ▸ hrmB.2.1, hregsC ▸ hrmB.2.2.1, hpmC, htrC, hpvC, htcC, htoC⟩
    have hcsCEq : qC.core.exec.cpu_state = cpuStateLdmem := by
      rw [hcsC, hmcBDone']
      dsimp only [fsmExecMemEval]
      rw [hmBpr, hcsBEq]
      simp
    have hop1CEq : qC.core.exec.reg_op1 = addr := by
      rw [hop1C]
      dsimp only [fsmExecMemEval]
      rw [hmBrd, hop1BEq]
      simp
    have hluCEq : qC.core.exec.latched_is_lu =
        BitVec.ofBool (k == .lbu || k == .lhu || k == .lw) := by
      rw [hluC]
      dsimp only [fsmExecMemEval]
      rw [hmBrd, hluBEq]
      simp
    have hlhCEq : qC.core.exec.latched_is_lh = BitVec.ofBool (k == .lh) := by
      rw [hlhC]
      dsimp only [fsmExecMemEval]
      rw [hmBrd, hlhBEq]
      simp
    have hlbLoadCEq : qC.core.exec.latched_is_lb = BitVec.ofBool (k == .lb) := by
      rw [hlbLoadC]
      dsimp only [fsmExecMemEval]
      rw [hmBrd, hlbLoadBEq]
      simp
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
      rw [hmBpr, hmBri]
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
            , reg_op1 := addr, reg_op2 := qB.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }
        , next_mem_wordsize := loadWordsize k
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 1#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [qC]
      rw [hmemC, hmcBDone']
      have hlL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
          (fsmExecMemEval inp).l_launch = 0#1 := fun inp h => by
        dsimp only [fsmExecMemEval]
        rw [h]
        simp
      have hlWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
          (fsmExecMemEval inp).l_ws = inp.mem.mem_wordsize := fun inp h => by
        dsimp only [fsmExecMemEval]
        rw [h]
        simp
      rw [hlL0 _ hmBrd, hlWs0 _ hmBrd, hmBws, hop1BEq, hbrB, hrmB.2.2.2.2.1, bv1_ofBool_t,
        hmBpr, hmBri, hmBrd, hmBwr]
      simp
    rw [← hmemCEq] at hmCst hmCval hmCins hmCaddr hmCwstrb hmCws hmCpr hmCri hmCrd hmCwr
    rw [← hmemCEq] at hmCsec hmCfw hmCphw
    -- Cycle C→D: data-read bus finish + Stage-3 decode → `cpuStateFetch` (`prefetchedStage2`)
    have ⟨_, _, _, hfrdC, _, _, _, hstC, hregsD, hshWrC⟩ :=
      nonFetchLdRs1_no_stall cid qC sh1 env true (by
        rw [hcsCEq]
        decide) (by
        rw [hcsCEq]
        decide)
        hnqrC
    have hnowrC : ((picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_valid != 0#1 &&
        !(picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_instr != 0#1 &&
        (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_wstrb != 0#4 && true) =
        false := by
      dsimp only [picoRv32EvalStep]
      simp [hmCwstrb]
    have hstepC : stepPicoCore cid qC sh1 env true =
        ((picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).1, sh1) := by
      rw [stepPicoCore_eq_eval]
      dsimp only
      rw [hstC]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowrC, hfrdC, popMaskedFifos_zero, hshWrC]
    have hpC := picoRv32EvalStep_ldmem_proj cid qC sh1 env true hcsCEq
      hrmC.2.2.2.2.2.1 hrmC.2.2.2.2.2.2.1 hrmC.2.2.2.1
    rcases hpC with ⟨hpmD, htrD, hpvD, htcD, htoD, hcsD, hnpcD, _, hroutD, hlsD, hsaD, hlbD,
      _, _, _, hrdD, hdecD, hpcpiD, hmemD⟩
    have hbf := mem_load_bus_finish cid sh1 nextPc qC.core.mem
      (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
      addr qC.core.exec.reg_op2 (mkPicoCoreIn cid qC sh1 env true).mem_rdata (loadWordsize k)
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
      rw [hop1CEq, hbrC, bv1_ofBool_t]
      exact hmcCDone
    let qD := (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).1
    have hrmD : RegsAndMulInv qD core :=
      ⟨hregsD ▸ hrmC.1, hregsD ▸ hrmC.2.1, hregsD ▸ hrmC.2.2.1, hpmD, htrD, hpvD, htcD, htoD⟩
    have hcsDEq : qD.core.exec.cpu_state = cpuStateFetch := by
      rw [hcsD, hmcCDone']
      dsimp only [fsmExecMemEval]
      rw [hmCpr]
      rfl
    have hbrD : qD.core.exec.latched_branch = 0#1 := hlbD.trans hbrC
    have hsaD' : qD.core.exec.latched_stalu = 0#1 := hsaD.trans (hsaC.trans (hsaB.trans hsaA))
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
            , reg_op1 := addr, reg_op2 := qC.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }
        , next_mem_wordsize := loadWordsize k
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [qD]
      rw [hmemD, hmcCDone']
      have hlL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
          (fsmExecMemEval inp).l_launch = 0#1 := fun inp h => by
        dsimp only [fsmExecMemEval]
        rw [h]
        simp
      have hlWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
          (fsmExecMemEval inp).l_ws = inp.mem.mem_wordsize := fun inp h => by
        dsimp only [fsmExecMemEval]
        rw [h]
        simp
      rw [hlL0 _ hmCrd, hlWs0 _ hmCrd, hmCws, hop1CEq, hbrC, hrmC.2.2.2.2.1, bv1_ofBool_t]
      simp
    rw [← hmemDEq] at hmDst hmDval hmDpr hmDri hmDrd hmDwr hmDsec hmDlmv hmDphw
    let mcInC : MemCombIn :=
      { resetn := 1#1, mem := qC.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
      , reg_op1 := qC.core.exec.reg_op1, reg_op2 := qC.core.exec.reg_op2
      , latched_branch := qC.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }
    have hroutDEq : qD.core.exec.reg_out = picoLoadExtend k (memCombEval mcInC).mem_rdata_word := by
      rw [hroutD]
      dsimp only [fsmExecMemEval]
      rw [hluCEq, hlhCEq, hlbLoadCEq]
      exact ldmem_lval_eq _
    have hrdataC_eq : mcInC.mem_rdata = bioReadWord32 cid sh1 mcInC.reg_op1 := by
      dsimp only [mcInC, mkPicoCoreIn]
      rw [hmCaddr, bioReadWord32_of_extract, hop1CEq]
    have ⟨wbVal?, hdpLoad, hwbValEq⟩ := datapath_load cid sh1 evalRegs pc32 d.size mcInC
      hop hop1CEq hmCws hrdataC_eq
    refine ⟨qD, ?_, hrmD, hcsDEq, hbrD, hdtD, hnqrD, wbVal?, ?_, ?_, ?_⟩
    · rw [show (3 : Nat) = 1 + (1 + 1) from rfl, runPicoCore_add]
      change (let p := stepPicoCore cid qA sh1 env true; runPicoCore cid p.1 p.2 env (1 + 1)) = _
      rw [hstepA]
      dsimp only
      rw [runPicoCore_add]
      change (let p := stepPicoCore cid qB sh1 env true; runPicoCore cid p.1 p.2 env 1) = _
      rw [hstepB]
      exact hstepC
    · dsimp only [execBioDatapath]
      rw [hrdEq, hdpLoad, hnpcMask]
    · intro r hr
      rw [hroutDEq]
      exact hwbValEq r (by
        rw [← hrdEq]
        exact hr)
    · exact .normal hlsD hbrD (hrdD.trans (hrdC.trans (hrdB.trans hrdA)))
        (by
          rw [hsaD']
          rfl) (hnpcD.trans (hnpcC.trans (hnpcB.trans hnpcA))) hevenNext
        (.prefetchedStage2 hmDst hmDval hmDpr hmDri hmDrd hmDwr hmDsec hmDlmv hdtD hdptD
          hdecDAll hpcpiDEq hmDphw)

/-- Single-cycle `cpuStateLdmem` prefetch advance when `nextPc` is an unaligned 32-bit instruction
(`mem_done = 0#1` → `fetching2` with `mem_la_secondword = 1#1` and `mem_done = 1#1` next cycle). -/
private theorem load_ldmem_needSecond_step (cid : CoreId) (core : BioCoreState)
    (sh1 : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr} (rd rs1 : Reg)
    (pc32 nextPc w : BitVec 32) (evalRegs : RegFile 32) (q1 : PicoRv32State)
    (hevenNext : nextPc.getLsbD 0 = false)
    (hdec : bioDecode (bioFetchHalf cid sh1 pc32) (bioFetchWord32 cid sh1 pc32) = some d)
    (href : bioRefinableInstr d = true)
    (hrm1 : RegsAndMulInv q1 core) (hcs1 : q1.core.exec.cpu_state = cpuStateLdmem)
    (hbr1 : q1.core.exec.latched_branch = 0#1) (hsa1 : q1.core.exec.latched_stalu = 0#1)
    (hnpc1 : q1.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hrd1 : q1.core.exec.latched_rd = rd.toBitVec5)
    (hop1 : q1.core.exec.reg_op1 = evalRegs.get rs1)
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
      RegsAndMulInv q2 core ∧ q2.core.exec.cpu_state = cpuStateLdmem ∧
      q2.core.exec.latched_branch = 0#1 ∧ q2.core.exec.latched_stalu = 0#1 ∧
      q2.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q2.core.exec.latched_rd = rd.toBitVec5 ∧ q2.core.exec.reg_op1 = evalRegs.get rs1 ∧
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
  have hp2 := picoRv32EvalStep_ldmem_proj cid q1 sh1 env true hcs1
    hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
  rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, hnpc2, hop1_2, _, _, hsa2, hlb2,
    _, _, _, hrd2, hdec2, _, hmem2⟩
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
  have hcs2Eq : q2.core.exec.cpu_state = cpuStateLdmem := by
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
      have hlL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
          (fsmExecMemEval inp).l_launch = 0#1 := fun inp hp hm => by
        dsimp only [fsmExecMemEval]
        rw [hp, hm]
        rfl
      have hlWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
          (fsmExecMemEval inp).l_ws = inp.mem.mem_wordsize := fun inp hp hm => by
        dsimp only [fsmExecMemEval]
        rw [hp, hm]
        rfl
      rw [hlL0 _ hpr1' rfl, hlWs0 _ hpr1' rfl, hwb2_np, hbr1, hrm1.2.2.2.2.1, bv1_ofBool_t,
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
    exact ⟨q2, hstep2, hrm2, hcs2Eq, hlb2.trans hbr1, hsa2.trans hsa1, hnpc2.trans hnpc1,
      hrd2.trans hrd1, hop1_2Eq, hall2, hdt2, hnqr2, hpa2,
      hgen q2.core.mem q2.core.exec.reg_op1 q2.core.exec.reg_op2 hpa2 hsec2⟩

/-- Exact `runPicoCore` cycle count for ALL load instructions (`LB`, `LH`, `LW`, `LBU`, `LHU`,
`C.LW`, `C.LWSP`) from `CleanBoundary.readyLdRs1`:
`5 + (if isUnaligned32At cid shared nextPc then 1 else 0)` cycles — **100% independent of load
address `addr`!** -/
theorem load_exact_cycles (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {k : PicoLoadKind} {rd rs1 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hsa : q.core.exec.latched_stalu = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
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
    (hunblkW : ∀ r, d.rd = some r →
      checkWriteBlock (popMaskedFifos shared (bioFifoRdMask d)) env r = none)
    (hop : d.instr.op = k.toOp rd rs1 imm64)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd =
      rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1 =
      rs1.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm =
      imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal =
      0#1)
    (hld1 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu =
      1#1)
    (hfl : PicoLoadFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k) :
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
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd
  have hnpcMask := bv32_even_mask_eq hevenNext
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd
    rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have hrdEq : d.rd = if rd == .x0 then none else some rd := by
    dsimp only [bioDecode] at hdec
    cases h32 : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) <;> rw [h32] at hdec
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdec
      cases hd : decode16 .RV32 (bioFetchHalf cid shared pc32) with
      | none =>
        rw [hd] at hdec
        cases hdec
      | some ins =>
        rw [hd] at hdec
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
        subst hdec
        dsimp only at hop ⊢
        rw [hop]
        cases k <;> rfl
    · simp only [↓reduceIte] at hdec
      cases hd : decode32 .RV32 (bioFetchWord32 cid shared pc32) with
      | none =>
        rw [hd] at hdec
        cases hdec
      | some ins =>
        rw [hd] at hdec
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
        subst hdec
        dsimp only at hop ⊢
        rw [hop]
        cases k <;> rfl
  have hnpc' : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 := by
    rw [hnpc, nextPc_of_decStage2 hs2 hdec]
  have ⟨hd_rd, _, _, _, hd_fl, hd_lui, hd_ld, _, _, _, _, hd_trap⟩ := decStage2_eq_all_fields hs2
  have hpr1 : q.core.mem.mem_do_prefetch = 1#1 := by
    rw [hpr, hd_fl, hjalr0]
    rfl
  have ⟨hstep1, hregs1⟩ := ldRs1_step_unblocked cid q core shared env hrm hcs hmval hs2 hnoj hdec
    href hcrb
  have ⟨_, _, _, _, _, hr1Val, _, _⟩ :=
    ldRs1_regs_and_stall cid q core shared env true hrm hcs hs2 hnoj hdec href
  have hp1 := picoRv32EvalStep_ldRs1_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp1 with ⟨hpm1, htr1, hpv1, htc1, hto1, hcs1, _, hnpc1, hop1_1, _,
    _, hlb1, hrd1, _, hsa1, _, _, _, hdec1, _, hmem1⟩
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
  have hcs1Eq : q1.core.exec.cpu_state = cpuStateLdmem := by
    rw [hcs1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0, hd_lui, hlui0, hd_ld, hld1]
    rfl
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1_1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0, hd_lui, hlui0, hr1Val, hr1Eq]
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
        inp.dec.cls.is_lb_lh_lw_lbu_lhu = 1#1 → (fsmLdRs1Eval inp).do_rinst = 1#1 :=
      fun inp ht hl hld => by
        dsimp only [fsmLdRs1Eval]
        rw [ht, hl, hld]
        rfl
    dsimp only [q1]
    rw [hmem1, hwb1_np, hbr, bv1_ofBool_t, hlaunch.1,
      hdoR _ (hd_trap.trans htrap0) (hd_lui.trans hlui0) (hd_ld.trans hld1), hrm.2.2.2.2.1,
      hpr1, hmrd, hmwr]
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
          (qD, sh1) ∧
        RegsAndMulInv qD core ∧ qD.core.exec.cpu_state = cpuStateFetch ∧
        qD.core.exec.latched_branch = 0#1 ∧ qD.core.dec.decoder_trigger = 1#1 ∧
        FetchNoQuantaRd qD.core.dec ∧
        ∃ wbVal?,
          execBioDatapath cid sh1 evalRegs pc32 d = some (nextPc, wbVal?, sh1) ∧
          (∀ r, d.rd = some r → wbVal? = some qD.core.exec.reg_out) ∧
          FetchWbState cid sh1 qD rd qD.core.exec.reg_out nextPc := by
    cases hu : isUnaligned32At cid shared nextPc with
    | false =>
      rw [isUnaligned32At_of_mem hmeq1.1, hu] at hmd1
      obtain ⟨qD, hrun3, hrmD, hcsD, hbrD, hdtD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩ :=
        load_ldmem_done_3cyc cid core sh1 env d k rd rs1 imm64 pc32 w evalRegs hevenNext hnpcMask
          hrdEq hop himm hfl hnqrNext1 q1 hrm1 hcs1Eq (hlb1.trans hbr) (hsa1.trans hsa)
          (hnpc1.trans hnpc') (hrd1.trans (hrd.trans (hd_rd.trans hrdDec))) hop1Eq hdec1All hdt1
          hnqr1 hpa1 hmd1
      refine ⟨qD, ?_, hrmD, hcsD, hbrD, hdtD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩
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
      obtain ⟨q2, hstep2, hrm2, hcs2Eq, hlb2Eq, hsa2Eq, hnpc2Eq, hrd2Eq, hop1_2Eq, hall2, hdt2,
          hnqr2, hpa2, hmd2⟩ :=
        load_ldmem_needSecond_step cid core sh1 env rd rs1 pc32 nextPc w evalRegs q1 hevenNext
          (by
            rw [bioFetchHalf_eq_of_mem hmeqPc.1, bioFetchWord32_eq_of_mem hmeqPc]
            exact hdec)
          href hrm1 hcs1Eq (hlb1.trans hbr) (hsa1.trans hsa) (hnpc1.trans hnpc')
          (hrd1.trans (hrd.trans (hd_rd.trans hrdDec))) hop1Eq hdec1All hdt1 hnqr1 hpa1 hmd1
          (picoLatchedWord_eq_of_mem hmeqPc).symm
      obtain ⟨qD, hrun3, hrmD, hcsD, hbrD, hdtD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩ :=
        load_ldmem_done_3cyc cid core sh1 env d k rd rs1 imm64 pc32 w evalRegs hevenNext hnpcMask
          hrdEq hop himm hfl hnqrNext1 q2 hrm2 hcs2Eq hlb2Eq hsa2Eq hnpc2Eq hrd2Eq hop1_2Eq hall2
          hdt2 hnqr2 hpa2 hmd2
      refine ⟨qD, ?_, hrmD, hcsD, hbrD, hdtD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩
      rw [show (4 + if true = true then 1 else 0) = 1 + (1 + 3) from rfl, runPicoCore_add]
      change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env (1 + 3)) = _
      rw [hstep1]
      dsimp only
      rw [runPicoCore_add]
      change (let p := stepPicoCore cid q1 sh1 env true; runPicoCore cid p.1 p.2 env 3) = _
      rw [hstep2]
      exact hrun3
  rcases hreachD with ⟨qD, hrunD, hrmD, hcsD, hbrD, hdtD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩
  have hwbOk : checkWriteBlock sh1 env rd = none := checkWriteBlock_of_rdEq sh1 env hrdEq hunblkW
  have hrdMatch :
      (d.rd = none ∧ rd = .x0) ∨ (d.rd = some rd ∧ wbVal? = some qD.core.exec.reg_out) := by
    by_cases h0 : rd = .x0
    · subst h0
      exact Or.inl ⟨hrdEq, rfl⟩
    · have hbeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl h0 | rfl
      have hs : d.rd = some rd := by
        rw [hrdEq, hbeq]
        rfl
      exact Or.inr ⟨hs, hwbEq rd hs⟩
  have hsc := stepCore_eq_applyDeviceWrite_unblocked cid core shared env htrap hpwb hdec hcrb
    hdpL hrdMatch hwbOk
  obtain ⟨q', hrunWb, hrdy⟩ := fetchWb_commit_exact cid qD core sh1 env rd qD.core.exec.reg_out
    nextPc htrap hrmD hcsD hnqrD hwbD hnqrNext1 hwbOk
  have hfw1 : fetchWbCycles cid sh1 qD nextPc = 1 := by
    dsimp only [fetchWbCycles, fetchWaitCycles]
    rw [hbrD, hdtD]
    rfl
  rw [hfw1] at hrunWb
  dsimp only
  rw [hsc]
  refine ⟨q', ?_, hrdy⟩
  have hk : (5 + if isUnaligned32At cid shared nextPc then 1 else 0) =
      (4 + if isUnaligned32At cid shared nextPc then 1 else 0) + 1 := by omega
  rw [hk, runPicoCore_add, hrunD]
  exact hrunWb

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
