/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundnessBase
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Exact `qPicoRv32` RTL Cycle Lemmas for `JAL`, `ALU`, and `JALR`
(`KrakenKit.RtlCycleFlowBase`)

Proves exact `runPicoCore` (`qPicoRv32.stepFn`, `mem_ready = true`) cycle counts between
consecutive `ReadyBoundary` states for:
1. `jal_exact_cycles`: `3 + (if isUnaligned32At cid shared tgtPc then 1 else 0)`.
2. `alu_exact_cycles`: `3 + (if isUnaligned32At cid shared nextPc then 1 else 0)`.
3. `jalr_exact_cycles`: `6 + (if isUnaligned32At cid shared tgtPc then 1 else 0)`.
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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv32_bit1_extract bv32_getElem1_eq)

@[expose] public section

/-! ## 1. Shared Prefetch-Step `u32` Characterization & Writeback Helpers -/

private theorem lo2_zero16_f (h : BitVec 16) :
    (0#16 ++ h : BitVec 32).extractLsb' 0 2 = h.extractLsb' 0 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h16 : i < 16 := by omega
  simp [hi, h16]

/-- For any freshly-launched `PrefetchActive` state (`mem_la_secondword = 0#1`), `mem_done` on
the next `mem_ready = 1` cycle is `1#1` iff `isUnaligned32At cid shared nextPc = false`. -/
theorem prefetch_memDone_iff_not_u32 (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (op1 op2 : BitVec 32)
    (hpa : PrefetchActive cid shared nextPc m) (hsec0 : m.mem_la_secondword = 0#1) :
    (memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata :=
          bioReadWord32 cid shared ((m.mem_addr_hi ++ 0#2).cast (by decide)) }).mem_done =
      BitVec.ofBool (!isUnaligned32At cid shared nextPc) := by
  have hbit1 := bv32_bit1_extract nextPc
  cases hpa with
  | fetching2 _ _ _ _ _ _ _ _ _ hsec1 _ _ _ =>
    exact absurd (hsec0.symm.trans hsec1) (by decide)
  | phwPending h1 hst hval _ hpr hri hrd hwr hsec _ hlmv hphw hclr hbuf =>
    have h1' := bv32_getElem1_eq h1
    dsimp only [memCombEval, isUnaligned32At]
    cases h32 : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 == 3#2) <;>
      simp [hst, hval, hpr, hri, hrd, hwr, hsec, hphw, hclr, hbuf, hbit1, h1',
        lo2_zero16_f, h32, bv2_eq_13, bv2_ne_10]
  | fetching1 hst hval _ hpr hri hrd hwr hsec hfw haddr hcl hnophw =>
    have hrd_eq : bioReadWord32 cid shared (m.mem_addr_hi ++ 0#2 : BitVec 32) =
        bioReadWord32 cid shared nextPc := by
      rw [haddr]
      simpa using bioReadWord32_of_extract cid shared nextPc
    cases hp1 : nextPc.getLsbD 1 with
    | false =>
      have hp1' := bv32_getElem1_eq hp1
      dsimp only [memCombEval, isUnaligned32At]
      rcases hcl with h0 | h0 <;>
        simp [h0, hst, hval, hpr, hri, hrd, hwr, hsec, hbit1, hp1', bv2_eq_13, bv2_ne_10,
          ite_self]
    | true =>
      have hp1' := bv32_getElem1_eq hp1
      have hph0 : m.prefetched_high_word = 0#1 := hnophw hp1
      have hhi16 : (bioReadWord32 cid shared nextPc).extractLsb' 16 16 =
          bioFetchHalf cid shared nextPc := (bioReadHalf_of_unaligned hp1).symm
      dsimp only [memCombEval, isUnaligned32At]
      cases h32 : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 == 3#2) <;>
        simp [hst, hval, hpr, hri, hrd, hwr, hsec, hph0, hbit1, hp1', hrd_eq, hhi16,
          lo2_zero16_f, h32, bv2_eq_13, bv2_ne_10]

theorem prefetch_secondword_of_launch (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (op1 op2 rdata : BitVec 32) (nws : BitVec 2) (nextDoRinst : BitVec 1)
    (heven : nextPc.getLsbD 0 = false)
    (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
    (hphw : PhwInv cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := nextDoRinst
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    m'.mem_la_secondword = 0#1 := by
  have hl := mem_prefetch_launch cid shared nextPc m op1 op2 rdata nws nextDoRinst heven
    hst hval hpr hri hrd hwr hsec hlmv hphw
  dsimp only at hl ⊢
  by_cases h : nextPc.getLsbD 1 = true ∧ m.prefetched_high_word = 1#1
  · exact (hl.2.2.2.1 h).2.2.2.2.2.2.2.1
  · exact (hl.2.2.2.2 h).2.2.2.2.2.2.2.1

/-- `mem_la_secondword = 0#1` on `q1` produced by `ldRs1_step_to_exec_prefetch`. -/
theorem ldRs1_exec_prefetch_sec0 (cid : CoreId) (q q1 : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1) (hmrd : q.core.mem.mem_do_rdata = 0#1)
    (hmwr : q.core.mem.mem_do_wdata = 0#1) (hsec : q.core.mem.mem_la_secondword = 0#1)
    (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hcrb : checkReadBlock core shared env d = none)
    (hnotTrap : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hnotJalr : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hnotLd :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu =
        0#1)
    (hnotSt : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
      0#1)
    (hstep : stepPicoCore cid q shared env true = (q1, popMaskedFifos shared (bioFifoRdMask d))) :
    q1.core.mem.mem_la_secondword = 0#1 := by
  let pc32 := core.pc &&& ~~~1#32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  have hbd : bioDecode ((picoLatchedWord cid shared pc32).extractLsb' 0 16)
      (picoLatchedWord cid shared pc32) = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd
  have ⟨_, _, _, _, hd_fl, _, hd_ld, hd_st, _, _, _, hd_trap⟩ := decStage2_eq_all_fields hs2
  have hjalr0 : q.core.dec.flow.instr_jalr = 0#1 := by
    rw [hd_fl]
    exact hnotJalr
  have hpr1 : q.core.mem.mem_do_prefetch = 1#1 := by
    rw [hpr, hjalr0]
    rfl
  have hnpc' : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 := by
    rw [hnpc, nextPc_of_decStage2 hs2 hdec]
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]
    rw [hbr, hnpc']
    simp
  have ⟨hstepU, _⟩ := ldRs1_step_unblocked cid q core shared env hrm hcs hmval hs2 hnoj hdec
    href hcrb
  have hq1Eq : q1 = (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 :=
    (Prod.mk.inj (hstep.symm.trans hstepU)).1
  have hp := picoRv32EvalStep_ldRs1_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  have hlaunch := mem_prefetch_launch cid shared nextPc q.core.mem q.core.exec.reg_op1
    q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata q.core.mem.mem_wordsize
    1#1 hevenNext hmst hmval hpr1 hri hmrd hmwr hsec hlmv (phwInv_of_phwInvNext hphw hdec)
  have hdoR : ∀ inp : StepFsmIn, inp.instr_trap = 0#1 →
      inp.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 → inp.dec.cls.is_sb_sh_sw = 0#1 →
      inp.mem.mem_do_prefetch = 1#1 → (fsmLdRs1Eval inp).do_rinst = 1#1 := by
    intro inp ht hld hst hprI
    dsimp only [fsmLdRs1Eval]
    rw [ht, hld, hst, hprI]
    cases (inp.dec.cls.is_lui_auipc_jal != 0#1) <;>
      cases (inp.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) <;>
      cases (inp.dec.cls.is_slli_srli_srai != 0#1) <;> rfl
  rw [hq1Eq, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hwb_np, hbr, bv1_ofBool_t,
    hdoR _ (hd_trap.trans hnotTrap) (hd_ld.trans hnotLd) (hd_st.trans hnotSt) hpr1,
    hlaunch.1, hrm.2.2.2.2.1]
  simp only [hpr1, hmrd, hmwr, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
  exact prefetch_secondword_of_launch cid shared nextPc q.core.mem q.core.exec.reg_op1
    q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata q.core.mem.mem_wordsize
    1#1 hevenNext hmst hmval hpr1 hri hmrd hmwr hsec hlmv (phwInv_of_phwInvNext hphw hdec)

/-- Unified unblocked `stepCore` equation for any instruction writing `(rd, wdata, nextPc)` via
`applyDeviceWrite` (avoids 32-way `cases rd` splits!). -/
theorem stepCore_eq_applyDeviceWrite_unblocked (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {rd : Reg} {wdata nextPc : BitVec 32} {wbVal? : Option (BitVec 32)}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (hcrb : checkReadBlock core shared env d = none)
    (hdp : execBioDatapath cid (popMaskedFifos shared (bioFifoRdMask d))
      (buildKrakenEvalRegs cid core shared env d) (core.pc &&& ~~~1#32) d =
      some (nextPc, wbVal?, popMaskedFifos shared (bioFifoRdMask d)))
    (hrdMatch : (d.rd = none ∧ rd = .x0) ∨ (d.rd = some rd ∧ wbVal? = some wdata))
    (hwbOk : checkWriteBlock (popMaskedFifos shared (bioFifoRdMask d)) env rd = none) :
    let sh1 := popMaskedFifos shared (bioFifoRdMask d)
    let (core1, shared1) := applyDeviceWrite core sh1 rd wdata
    stepCore cid core shared env =
      ({ core1 with pc := nextPc, pendingWb := none }, shared1, .stepped) := by
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  dsimp only [stepCore]
  rw [htrap, hpwb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]
  dsimp only
  rw [hcrb]
  dsimp only
  rw [hdp]
  rcases hrdMatch with ⟨hrdN, rfl⟩ | ⟨hrdS, hwbS⟩
  · rw [hrdN]
    dsimp only
    cases core
    simp [applyDeviceWrite] at htrap hpwb ⊢
    exact htrap
  · rw [hrdS, hwbS]
    dsimp only
    rw [hwbOk]
    dsimp only
    have hpwb1 : (applyDeviceWrite core sh1 rd wdata).1.pendingWb = none := by
      cases rd <;> simpa [applyDeviceWrite] using hpwb
    cases h1 : (applyDeviceWrite core sh1 rd wdata).1
    rw [h1] at hpwb1
    dsimp only at hpwb1
    simp [hpwb1]

theorem checkWriteBlock_of_rdEq (sh : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {rd : Reg} (hrdEq : d.rd = if rd == .x0 then none else some rd)
    (hunblkW : ∀ r, d.rd = some r → checkWriteBlock sh env r = none) :
    checkWriteBlock sh env rd = none := by
  by_cases h0 : rd = .x0
  · subst h0
    rfl
  · have hbeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl h0 | rfl
    exact hunblkW rd (by
      rw [hrdEq, hbeq]
      rfl)

theorem rdMatch_of_rdEq {d : DecodedBioInstr} {rd : Reg} (wdata : BitVec 32)
    (hrdEq : d.rd = if rd == .x0 then none else some rd) :
    (d.rd = none ∧ rd = .x0) ∨ (d.rd = some rd ∧ d.rd.map (fun _ => wdata) = some wdata) := by
  by_cases h0 : rd = .x0
  · subst h0
    exact Or.inl ⟨hrdEq, rfl⟩
  · have hbeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl h0 | rfl
    have hs : d.rd = some rd := by
      rw [hrdEq, hbeq]
      rfl
    exact Or.inr ⟨hs, (by
        rw [hs]
        rfl)⟩

/-! ## 2. Exact `JAL` / `C.JAL` / `C.J` Cycle Count (`3 + u32(tgtPc)`) -/

/-- Exact `runPicoCore` cycle count for `JAL` / `C.JAL` / `C.J` from `CleanBoundary.readyJal`:
`3 + (if isUnaligned32At cid shared tgtPc then 1 else 0)` cycles. -/
theorem jal_exact_cycles (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    {d : DecodedBioInstr} {rd : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst0 : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 1#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (hop : d.instr.op = .JAL rd (.int64 imm64))
    (hwb : FetchWbState cid shared q rd
      (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32)
      (((core.pc &&& ~~~1#32) + imm64.toBitVec.setWidth 32) &&& ~~~1#32))
    (href : bioRefinableInstr d = true)
    (hnqrTgt : NoQuantaRdAt cid shared
      (((core.pc &&& ~~~1#32) + imm64.toBitVec.setWidth 32) &&& ~~~1#32))
    (hunblkW : ∀ r, d.rd = some r → checkWriteBlock shared env r = none) :
    let (core', shared', _) := stepCore cid core shared env
    let k := 3 + if isUnaligned32At cid shared core'.pc then 1 else 0
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env k = (q', shared') ∧
      ReadyBoundary cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let linkPc := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
  let tgtPc := (pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have hpx := picoDecode_exact w
  dsimp only [PicoDecodeExact] at hpx
  rw [hbd] at hpx
  rcases hpx with ⟨hports, hspec⟩
  have ⟨hjal1, himm⟩ : (picoDecodeAll w).flow.instr_jal = 1#1 ∧
      ((picoDecodeAll w).decoded_imm_j_hi ++ 0#1 : BitVec 32) = imm64.toBitVec.setWidth 32 := by
    cases hspec with
    | jal _ _ hop' _ himm' hjal1 =>
      rw [hop] at hop'
      cases hop'
      exact ⟨hjal1, himm'⟩
    | lui _ _ h _ _ _ _ _ _ _ _ _ _ | auipc _ _ h _ _ _ _ _ _ _ _ _ _ _
    | jalr _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ | fence _ _ h _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h
      cases h
    | branch k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h
      cases k <;> cases h
    | load k _ _ _ h _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h
      cases k <;> cases h
    | store k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h
      cases k <;> cases h
    | aluImm k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h
      cases k <;> cases h
    | shiftImm k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h
      cases k <;> cases h
    | aluReg k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h
      cases k <;> cases h
    | mul k _ _ _ h _ _ _ _ _ _ _ _ =>
      rw [hop] at h
      cases k <;> cases h
  have hren1 : d.ren1 = false := by
    have h := hports.2.2.2.2.1
    rw [hjal1] at h
    exact h.symm
  have ⟨hren2, hrdEq⟩ : d.ren2 = false ∧ d.rd = (if rd == .x0 then none else some rd) := by
    dsimp only [bioDecode] at hbd
    cases h32 : ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) <;> rw [h32] at hbd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      cases hd : decode16 .RV32 (w.extractLsb' 0 16) with
      | none =>
        rw [hd] at hbd
        cases hbd
      | some ins =>
        rw [hd] at hbd
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
        subst hbd
        dsimp only at hop ⊢
        rw [hop]
        exact ⟨rfl, rfl⟩
    · simp only [↓reduceIte] at hbd
      cases hd : decode32 .RV32 w with
      | none =>
        rw [hd] at hbd
        cases hbd
      | some ins =>
        rw [hd] at hbd
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
        subst hbd
        dsimp only at hop ⊢
        rw [hop]
        exact ⟨rfl, rfl⟩
  have hmask : bioFifoRdMask d = 0#4 := by
    dsimp only [bioFifoRdMask]
    rw [hren1, hren2]
    cases d.raddr1 <;> cases d.raddr2 <;> decide
  have hev : bioEventRd d = false := by
    dsimp only [bioEventRd]
    rw [hren1, hren2]
    rfl
  have hcrb : checkReadBlock core shared env d = none := by
    dsimp only [checkReadBlock, firstEmptyFifo]
    rw [bioRefinableInstr_noQuantaRd href, hmask, hev]
    simp
  have hdp : execBioDatapath cid shared (buildKrakenEvalRegs cid core shared env d) pc32 d =
      some (tgtPc, d.rd.map (fun _ => linkPc), shared) := by
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_jal cid shared _ pc32 d.size hop himm, himm]
  have hwbOk : checkWriteBlock shared env rd = none :=
    checkWriteBlock_of_rdEq shared env hrdEq hunblkW
  have hsc := stepCore_eq_applyDeviceWrite_unblocked cid core shared env htrap hpwb hdec hcrb
    (by
      rw [hmask, popMaskedFifos_zero]
      exact hdp) (rdMatch_of_rdEq linkPc hrdEq)
    (by
      rw [hmask, popMaskedFifos_zero]
      exact hwbOk)
  rw [hmask, popMaskedFifos_zero] at hsc
  have hcyc : fetchWbCycles cid shared q tgtPc =
      3 + if isUnaligned32At cid shared tgtPc then 1 else 0 := by
    dsimp only [fetchWbCycles]
    rw [hbr, hst0]
    cases isUnaligned32At cid shared tgtPc <;> rfl
  obtain ⟨q', hrun, hrdy⟩ := fetchWb_commit_exact cid q core shared env rd linkPc tgtPc htrap
    hrm hcs hnqr hwb hnqrTgt hwbOk
  rw [hcyc] at hrun
  dsimp only
  rw [hsc]
  exact ⟨q', hrun, hrdy⟩

/-! ## 3. Exact `ALU` / `FENCE` Cycle Count (`3 + u32(nextPc)`) -/

private theorem alu_exec_commit_helper (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr} {rd : Reg}
    {wdata : BitVec 32}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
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
    (hnotTrap : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hnotJalr : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hnotLd :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu =
        0#1)
    (hnotSt : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
      0#1)
    (hnotBr :
      (picoDecodeAll
        (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd =
      rd.toBitVec5)
    (haluEq :
      let pc32 := core.pc &&& ~~~1#32
      let w := picoLatchedWord cid shared pc32
      let evalRegs := buildKrakenEvalRegs cid core shared env d
      let decAll := picoDecodeAll w
      let bLui := decAll.cls.is_lui_auipc_jal != 0#1
      let bImm := !bLui && ((decAll.cls.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) ||
        (decAll.cls.is_slli_srli_srai != 0#1))
      let op1Exp := if bLui then (if decAll.flow.instr_lui != 0#1 then 0#32 else pc32)
                    else evalRegs.get d.raddr1
      let op2Exp :=
        if !bLui && !bImm then evalRegs.get d.raddr2
        else if bLui then decAll.decoded_imm
        else if decAll.cls.is_slli_srli_srai != 0#1 then decAll.decoded_rs2.setWidth 32
        else decAll.decoded_imm
      (picoAluEval decAll op1Exp op2Exp).alu_out = wdata)
    (hdpNow : execBioDatapath cid (popMaskedFifos shared (bioFifoRdMask d))
      (buildKrakenEvalRegs cid core shared env d) (core.pc &&& ~~~1#32) d =
      some ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size, d.rd.map (fun _ => wdata),
        popMaskedFifos shared (bioFifoRdMask d)))
    (hrdEq : d.rd = if rd == .x0 then none else some rd) :
    let (core', shared', _) := stepCore cid core shared env
    let k := 3 + if isUnaligned32At cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
                 then 1 else 0
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env k = (q', shared') ∧
      ReadyBoundary cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd
  have hmeq1 : InstrMemEqAt cid shared sh1 nextPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
      nextPc
  have hnqrNext1 : NoQuantaRdAt cid sh1 nextPc := by
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeq1]
    exact hnqrNext
  obtain ⟨q1, hstep1, hrm1, hcs1, hbr1, _, _, hnpc1, hrd1, hop1, hop2, hall1, hdt1, hnqr1,
      hpa1, _⟩ :=
    ldRs1_step_to_exec_prefetch cid q core shared env hrm hcs hst hbr hpc hnpc hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hcrb
      hnotTrap hnotJalr hnotLd hnotSt
  have hsec1 : q1.core.mem.mem_la_secondword = 0#1 :=
    ldRs1_exec_prefetch_sec0 cid q q1 core shared env hrm hcs hbr hnpc hnoj hs2 hmst hmval hpr
      hri hmrd hmwr hsec hlmv hphw hdec href hcrb hnotTrap hnotJalr hnotLd hnotSt hstep1
  have hnotBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
    rw [hall1.2.2.2.2.2.2.2.2.2.2]
    exact hnotBr
  have hnotJalr1 : q1.core.dec.flow.instr_jalr = 0#1 := by
    rw [hall1.2.2.2.2.2.2.1]
    exact hnotJalr
  obtain ⟨q2, hstep2, hrm2, hcs2, hbr2, hnqr2, hwb2⟩ :=
    exec_alu_step_to_fetchWb cid q1 core sh1 env nextPc rd hevenNext hrm1 hcs1 hbr1 hnpc1
      (hrd1.trans hrdDec) hnotBr1 hnotJalr1 hdt1 hnqr1 hpa1 hnqrNext1
  have halu2 : (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out =
      wdata := by
    rw [picoAluEval_of_decAll hall1, hop1, hop2]
    exact haluEq
  rw [halu2] at hwb2
  have hq2Eq : q2 = (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1 := by
    have ⟨_, _, _, _, _, _, _, hstF, _, _⟩ :=
      nonFetchLdRs1_no_stall cid q1 sh1 env true (by
        rw [hcs1]
        decide) (by
        rw [hcs1]
        decide) hnqr1
    rw [stepPicoCore_eq_eval] at hstep2
    dsimp only at hstep2
    rw [hstF] at hstep2
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
    exact (Prod.mk.inj hstep2).1.symm
  have hp2 := picoRv32EvalStep_exec_proj cid q1 sh1 env true hcs1
    hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
  rcases hp2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdec2, _, hmem2⟩
  have hwb1_np :
      (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval, nextPc, pc32]
    rw [hbr1, hnpc1]
    simp
  have hmd1 := prefetch_memDone_iff_not_u32 cid sh1 nextPc q1.core.mem q1.core.exec.reg_op1
    q1.core.exec.reg_op2 hpa1 hsec1
  have hfw2 : fetchWbCycles cid sh1 q2 nextPc =
      1 + if isUnaligned32At cid shared nextPc then 1 else 0 := by
    dsimp only [fetchWbCycles]
    rw [hbr2]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [fetchWaitCycles_of_mem hmeq1.1]
    have ⟨hpr1', hri1', hrd1', hwr1'⟩ := hpa1.mem_flags
    have huEq := isUnaligned32At_of_mem hmeq1.1
    cases hu : isUnaligned32At cid shared nextPc with
    | false =>
      rw [huEq, hu] at hmd1
      have hdt2 : q2.core.dec.decoder_trigger = 1#1 := by
        rw [hq2Eq, hdec2, hwb1_np, hbr1, bv1_ofBool_t]
        dsimp only [stepDecodeEval, fsmExecMemEval, mkPicoCoreIn]
        rw [hnotBr1, hri1', hmd1]
        rfl
      dsimp only [fetchWaitCycles]
      rw [hdt2]
      rfl
    | true =>
      rw [huEq, hu] at hmd1
      have hdt2 : q2.core.dec.decoder_trigger = 0#1 := by
        rw [hq2Eq, hdec2, hwb1_np, hbr1, bv1_ofBool_t]
        dsimp only [stepDecodeEval, fsmExecMemEval, mkPicoCoreIn]
        rw [hnotBr1, hri1', hmd1]
        rfl
      have hps := mem_prefetch_step cid sh1 nextPc q1.core.mem q1.core.exec.reg_op1
        q1.core.exec.reg_op2 q1.core.mem.mem_wordsize 1#1 1#1 0#1 0#1 hevenNext hpa1
      dsimp only at hps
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
        rw [hq2Eq, hmem2, hwb1_np, hbr1, bv1_ofBool_t, hrm1.2.2.2.2.1]
        have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 →
            (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp h => by
          dsimp only [fsmExecMemEval]
          rw [h]
          rfl
        rw [hser _ hnotBr1]
        dsimp only [mkPicoCoreIn]
        have hdone0 :
            (memCombEval
              { resetn := 1#1, mem := q1.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
              , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
              , latched_branch := 0#1, mem_ready := 1#1
              , mem_rdata :=
                  bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
            ).mem_done = 0#1 := hmd1
        simp only [hdone0, hpr1', hri1', hrd1', hwr1', QuartzSimp.bv1_zero_ne_zero,
          Bool.false_eq_true, ↓reduceIte]
      cases hps with
      | done hdone1 => exact absurd (hdone1.symm.trans hmd1) (by decide)
      | needSecond _ _ hpa2 =>
        have ⟨hp2a, hsec2⟩ := hpa2 rfl rfl rfl rfl
        have hmst2 : q2.core.mem.mem_state = 1#2 := by
          rw [hm2Eq]
          cases hp2a <;> assumption
        have hsec2' : q2.core.mem.mem_la_secondword = 1#1 := by
          rw [hm2Eq]
          exact hsec2
        dsimp only [fetchWaitCycles]
        rw [hdt2, hmst2, hsec2']
        rfl
  have hwbOk : checkWriteBlock sh1 env rd = none := checkWriteBlock_of_rdEq sh1 env hrdEq hunblkW
  have hsc := stepCore_eq_applyDeviceWrite_unblocked cid core shared env htrap hpwb hdec hcrb
    hdpNow (rdMatch_of_rdEq wdata hrdEq) hwbOk
  obtain ⟨q', hrunWb, hrdy⟩ := fetchWb_commit_exact cid q2 core sh1 env rd wdata nextPc
    htrap hrm2 hcs2 hnqr2 hwb2 hnqrNext1 hwbOk
  rw [hfw2] at hrunWb
  have hrunAll : runPicoCore cid q shared env
      (3 + if isUnaligned32At cid shared nextPc then 1 else 0) =
      (q', (applyDeviceWrite core sh1 rd wdata).2) := by
    have hk : (3 + if isUnaligned32At cid shared nextPc then 1 else 0) =
        1 + (1 + (1 + if isUnaligned32At cid shared nextPc then 1 else 0)) := by omega
    rw [hk, runPicoCore_add]
    change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env _) = _
    rw [hstep1]
    dsimp only
    rw [runPicoCore_add]
    change (let p := stepPicoCore cid q1 sh1 env true; runPicoCore cid p.1 p.2 env _) = _
    rw [hstep2]
    exact hrunWb
  dsimp only
  rw [hsc]
  exact ⟨q', hrunAll, hrdy⟩

/-- Exact `runPicoCore` cycle count for ALL 6 ALU-class `PicoOpSpec` families (`LUI`, `AUIPC`,
ALU-imm, shift-imm, ALU-reg, `FENCE`, 16-bit & 32-bit):
`3 + (if isUnaligned32At cid shared nextPc then 1 else 0)` cycles. -/
theorem alu_exact_cycles (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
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
    (hspec : PicoOpSpec (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
      (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) d.instr.op)
    (hnotOther :
      (∀ rd imm64, d.instr.op ≠ .JAL rd (.int64 imm64)) ∧
      (∀ rd rs1 imm64, d.instr.op ≠ .JALR rd rs1 (.int64 imm64)) ∧
      (∀ k rs1 rs2 imm64, d.instr.op ≠ PicoBranchKind.toOp k rs1 rs2 imm64) ∧
      (∀ k rd rs1 imm64, d.instr.op ≠ PicoLoadKind.toOp k rd rs1 imm64) ∧
      (∀ k rs1 rs2 imm64, d.instr.op ≠ PicoStoreKind.toOp k rs1 rs2 imm64) ∧
      (∀ k rd rs1 rs2, d.instr.op ≠ mulKindToOp k rd rs1 rs2)) :
    let (core', shared', _) := stepCore cid core shared env
    let k := 3 + if isUnaligned32At cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
                 then 1 else 0
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env k = (q', shared') ∧
      ReadyBoundary cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have hnpcMask := bv32_even_mask_eq (bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd)
  have hdisj := picoDecodeAll_stage1_disjoint w
  have hp := picoDecode_ports_eq w hbd
  cases hspec with
  | lui rd imm64 hop hrdDec himm htrap0 hlui _ hjalr0 hcls1 hbr0 hadd hsub =>
    have ⟨hld0, hst0⟩ := hdisj.1 hcls1
    have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
    refine alu_exec_commit_helper cid q core shared env (rd := rd)
      (wdata := (picoAluEval (picoDecodeAll w) 0#32 (picoDecodeAll w).decoded_imm).alu_out)
      htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
      hdt hphw hdec href hnqrNext hcrb hunblkW htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ hrdEq
    · dsimp only [w, pc32]
      rw [hcls1, hlui]
      rfl
    · dsimp only [execBioDatapath, w, pc32]
      rw [hrdEq, datapath_lui cid _ _ pc32 d.size hop himm hadd hsub, hnpcMask]
  | auipc rd imm64 hop hrdDec himm htrap0 hlui0 _ _ hjalr0 hcls1 hbr0 hadd hsub =>
    have ⟨hld0, hst0⟩ := hdisj.1 hcls1
    have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
    refine alu_exec_commit_helper cid q core shared env (rd := rd)
      (wdata := (picoAluEval (picoDecodeAll w) pc32 (picoDecodeAll w).decoded_imm).alu_out)
      htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
      hdt hphw hdec href hnqrNext hcrb hunblkW htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ hrdEq
    · dsimp only [w, pc32]
      rw [hcls1, hlui0]
      rfl
    · dsimp only [execBioDatapath, w, pc32]
      rw [hrdEq, datapath_auipc cid _ _ pc32 d.size hop himm hadd hsub, hnpcMask]
  | aluImm k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 _ hjalr0 hlui0 hld0 himmC hsh0 hbr0 hfl =>
    have hst0 := hdisj.2.1 himmC
    have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
    have hr1 : d.raddr1 = rs1 := by rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
    refine alu_exec_commit_helper cid q core shared env (rd := rd)
      (wdata := (picoAluEval (picoDecodeAll w)
        ((buildKrakenEvalRegs cid core shared env d).get rs1)
        (picoDecodeAll w).decoded_imm).alu_out)
      htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
      hdt hphw hdec href hnqrNext hcrb hunblkW htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ hrdEq
    · dsimp only [w, pc32]
      rw [hlui0, himmC, hsh0, hr1]
      rfl
    · dsimp only [execBioDatapath, w, pc32]
      rw [hrdEq, datapath_aluImm cid _ _ pc32 d.size hop himm hfl, hnpcMask]
  | shiftImm k rd rs1 sh hop hrdDec hrs1 hsh htrap0 _ hjalr0 hlui0 hld0 himm0 hshC hbr0 hfl =>
    have hst0 := hdisj.2.2 hshC
    have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
    have hr1 : d.raddr1 = rs1 := by rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
    refine alu_exec_commit_helper cid q core shared env (rd := rd)
      (wdata := (picoAluEval (picoDecodeAll w)
        ((buildKrakenEvalRegs cid core shared env d).get rs1)
        ((picoDecodeAll w).decoded_rs2.setWidth 32)).alu_out)
      htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
      hdt hphw hdec href hnqrNext hcrb hunblkW htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ hrdEq
    · dsimp only [w, pc32]
      rw [hlui0, himm0, hshC, hr1]
      rfl
    · dsimp only [execBioDatapath, w, pc32]
      rw [hrdEq, datapath_shiftImm cid _ _ pc32 d.size hop hsh hfl, hnpcMask]
  | aluReg k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap0 _ hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0 hfl =>
    have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
    have hr1 : d.raddr1 = rs1 := by rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
    have hr2 : d.raddr2 = rs2 := by rw [← hp.2.2.2.1, hrs2, reg_ofBitVec5_toBitVec5]
    refine alu_exec_commit_helper cid q core shared env (rd := rd)
      (wdata := (picoAluEval (picoDecodeAll w)
        ((buildKrakenEvalRegs cid core shared env d).get rs1)
        ((buildKrakenEvalRegs cid core shared env d).get rs2)).alu_out)
      htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
      hdt hphw hdec href hnqrNext hcrb hunblkW htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ hrdEq
    · dsimp only [w, pc32]
      rw [hlui0, himm0, hsh0, hr1, hr2]
      rfl
    · dsimp only [execBioDatapath, w, pc32]
      rw [hrdEq, datapath_aluReg cid _ _ pc32 d.size hop hfl, hnpcMask]
  | fence pred succ hop htrap0 _ _ hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0 =>
    have hrdNone : d.rd = none := by
      dsimp only [bioRefinableInstr] at href
      have hfe : isFenceOp d.instr.op = true := by
        rw [hop]
        rfl
      rw [hfe] at href
      cases h : d.rd with
      | none => rfl
      | some _ =>
        rw [h] at href
        simp at href
    have hrdDec : (picoDecodeAll w).decoded_rd = Reg.x0.toBitVec5 := by
      have heff : picoEffectiveRd (picoDecodeAll w) = none := hp.2.2.2.2.2.2.1.trans hrdNone
      dsimp only [picoEffectiveRd] at heff
      rw [hbr0, hst0] at heff
      simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_or] at heff
      cases h0 : ((picoDecodeAll w).decoded_rd == 0#5)
      · rw [h0] at heff
        simp at heff
      · exact of_decide_eq_true h0
    refine alu_exec_commit_helper cid q core shared env (rd := .x0)
      (wdata := (picoAluEval (picoDecodeAll w)
        ((buildKrakenEvalRegs cid core shared env d).get d.raddr1)
        ((buildKrakenEvalRegs cid core shared env d).get d.raddr2)).alu_out)
      htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
      hdt hphw hdec href hnqrNext hcrb hunblkW htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ hrdNone
    · dsimp only
      rw [hlui0, himm0, hsh0]
      rfl
    · dsimp only [execBioDatapath]
      rw [hop, hrdNone, datapath_fence cid _ _ pc32 d.size pred succ, hnpcMask]
      rfl
  | jal rd imm64 hop _ _ _ => exact absurd hop (hnotOther.1 rd imm64)
  | jalr rd rs1 imm64 hop _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hop (hnotOther.2.1 rd rs1 imm64)
  | branch k rs1 rs2 imm64 hop _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd hop (hnotOther.2.2.1 k rs1 rs2 imm64)
  | load k rd rs1 imm64 hop _ _ _ _ _ _ _ _ _ =>
    exact absurd hop (hnotOther.2.2.2.1 k rd rs1 imm64)
  | store k rs1 rs2 imm64 hop _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd hop (hnotOther.2.2.2.2.1 k rs1 rs2 imm64)
  | mul k rd rs1 rs2 hop _ _ _ _ _ _ _ _ =>
    exact absurd hop (hnotOther.2.2.2.2.2 k rd rs1 rs2)

/-! ## 4. Exact `JALR` / `C.JR` / `C.JALR` Cycle Count (`6 + u32(tgtPc)`) -/

private theorem mem_idle_noop_r (m : PicoMemState) (nextPcHi : BitVec 31)
    (op1 op2 rdata : BitVec 32) (nws : BitVec 2)
    (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
    (hcl : PhwClean m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧ m'.mem_state = 0#2 ∧ m'.mem_valid = 0#1 ∧
    m'.mem_do_prefetch = 0#1 ∧ m'.mem_do_rinst = 0#1 ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 ∧ PhwClean m' := by
  dsimp only
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1, mem_ready := 1#1
    , mem_rdata := rdata } =
    mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_use_prefetched_high_word = 0#1 ∧
      mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧ mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]
    dsimp only [memCombEval]
    rcases hcl with h0 | h0 <;> simp [h0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv]
  rcases hmc with ⟨hc0, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, PhwClean]

/-- Exact `runPicoCore` cycle count for `JALR` / `C.JR` / `C.JALR` from `CleanBoundary.readyLdRs1`:
`6 + (if isUnaligned32At cid shared tgtPc then 1 else 0)` cycles. -/
theorem jalr_exact_cycles (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {rd rs1 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hcm : q.core.exec.latched_compr = q.core.dec.compressed_instr)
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
    (hcrb : checkReadBlock core shared env d = none)
    (hunblkW : ∀ r, d.rd = some r →
      checkWriteBlock (popMaskedFifos shared (bioFifoRdMask d)) env r = none)
    (hop : d.instr.op = .JALR rd rs1 (.int64 imm64))
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd =
      rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1 =
      rs1.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm =
      imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      1#1)
    (hlui0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal =
      0#1)
    (hld0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu =
      0#1)
    (himmC : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi
        =
      1#1)
    (hsh0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai =
      0#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hadd : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal_jalr_addi_add_sub =
      1#1)
    (hsub : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).aluReg.instr_sub =
      0#1)
    (hnqrTgt : NoQuantaRdAt cid shared
      (((buildKrakenEvalRegs cid core shared env d).get rs1 + imm64.toBitVec.setWidth 32) &&&
        ~~~1#32)) :
    let (core', shared', _) := stepCore cid core shared env
    let k := 6 + if isUnaligned32At cid shared core'.pc then 1 else 0
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env k = (q', shared') ∧
      ReadyBoundary cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  let evalRegs := buildKrakenEvalRegs cid core shared env d
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have heven0 : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
  have ⟨hd_rd, _, _, hd_imm, hd_fl, hd_lui, hd_ld, hd_st, hd_immC, hd_shC, _, hd_trap⟩ :=
    decStage2_eq_all_fields hs2
  have hst0 := (picoDecodeAll_stage1_disjoint w).2.1 himmC
  have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd
    rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have hpr0 : q.core.mem.mem_do_prefetch = 0#1 := by
    rw [hpr, hd_fl, hjalr1]
    rfl
  have ⟨hstep1, hregs1⟩ := ldRs1_step_unblocked cid q core shared env hrm hcs hmval hs2 hnoj hdec
    href hcrb
  have ⟨_, _, _, _, _, hr1Val, _, _⟩ :=
    ldRs1_regs_and_stall cid q core shared env true hrm hcs hs2 hnoj hdec href
  have hp1 := picoRv32EvalStep_ldRs1_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp1 with ⟨hpm1, htr1, hpv1, htc1, hto1, hcs1, hpc1, _, hop1_1, hop2_1,
    _, hlb1, hrd1, hcm1, _, _, _, _, hdec1, _, hmem1⟩
  have hnoop1 := mem_idle_noop_r q.core.mem
    (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    q.core.exec.reg_op1 q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata
    q.core.mem.mem_wordsize hmst hmval hpr0 hri hmrd hmwr hsec hlmv hphw.1.1
  dsimp only at hnoop1
  rcases hnoop1 with ⟨hmc1Done, hm1st, hm1val, hm1pr, hm1ri, hm1rd, hm1wr, hm1sec, hm1lmv, hm1cl⟩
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
  have hcs1Eq : q1.core.exec.cpu_state = cpuStateExec := by
    rw [hcs1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0, hd_lui, hlui0, hd_ld, hld0, hd_st, hst0, hd_immC, himmC]
    rfl
  have hlb1Eq : q1.core.exec.latched_branch = 0#1 := hlb1.trans hbr
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1_1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0, hd_lui, hlui0, hr1Val, hr1Eq]
    rfl
  have hop2Eq : q1.core.exec.reg_op2 = (picoDecodeAll w).decoded_imm := by
    rw [hop2_1]
    dsimp only [fsmLdRs1Eval]
    rw [hd_trap, htrap0, hd_lui, hlui0, hd_ld, hld0, hd_immC, himmC, hd_shC, hsh0, hd_imm]
    rfl
  have hdec1All : DecAllAgrees q1.core.dec w := by
    dsimp only [q1]
    rw [hdec1]
    exact (stepDecodeEval_derived_agrees _ w rfl (by simp [hri]) (Or.inl hdt) hs2).1
  have hnqr1 : FetchNoQuantaRd q1.core.dec :=
    fetchNoQuantaRd_of_stage2 hdec1All.toStage2 hdec href
  have hmem1Eq : q1.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1
      , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata
      , mem := q.core.mem
      , mc := memCombEval
          { resetn := 1#1, mem := q.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
          , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }
      , next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q1]
    rw [hmem1, hbr, bv1_ofBool_t, hmc1Done, hrm.2.2.2.2.1]
    have hdo0 : ∀ inp : StepFsmIn, inp.instr_trap = 0#1 → inp.dec.cls.is_lui_auipc_jal = 0#1 →
        inp.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 →
        inp.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 →
        inp.mem.mem_do_prefetch = 0#1 → (fsmLdRs1Eval inp).do_rinst = 0#1 :=
      fun inp ht hl hld hi hp0 => by
        dsimp only [fsmLdRs1Eval]
        rw [ht, hl, hld, hi, hp0]
        rfl
    rw [hdo0 _ (hd_trap.trans htrap0) (hd_lui.trans hlui0) (hd_ld.trans hld0)
      (hd_immC.trans himmC) hpr0, hpr0, hmrd, hmwr]
    simp
  rw [← hmem1Eq] at hm1st hm1val hm1pr hm1ri hm1rd hm1wr hm1sec hm1lmv hm1cl
  have ⟨_, _, _, hfrd2, _, _, _, hst2, hregs2, hshWr2⟩ :=
    nonFetchLdRs1_no_stall cid q1 sh1 env true (by
      rw [hcs1Eq]
      decide) (by
      rw [hcs1Eq]
      decide)
      hnqr1
  have hnowr2 : ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).2.mem_wstrb != 0#4 && true) =
      false := by
    dsimp only [picoRv32EvalStep]
    simp [hm1val]
  have hstep2 : stepPicoCore cid q1 sh1 env true =
      ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1, sh1) := by
    rw [stepPicoCore_eq_eval]
    dsimp only
    rw [hst2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowr2, hfrd2, popMaskedFifos_zero, hshWr2]
  have hp2 := picoRv32EvalStep_exec_proj cid q1 sh1 env true hcs1Eq
    hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
  rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, hpc2, _, _, _, _, halu2,
    hls2, hsa2, hlb2, hrd2, hcm2, hdec2, _, hmem2⟩
  have hnoop2 := mem_idle_noop_r q1.core.mem
    (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
    q1.core.exec.reg_op1 q1.core.exec.reg_op2 (mkPicoCoreIn cid q1 sh1 env true).mem_rdata
    q1.core.mem.mem_wordsize hm1st hm1val hm1pr hm1ri hm1rd hm1wr hm1sec hm1lmv hm1cl
  dsimp only at hnoop2
  rcases hnoop2 with ⟨hmc2Done, hm2st, hm2val, hm2pr, hm2ri, hm2rd, hm2wr, hm2sec, hm2lmv, _⟩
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
  have hbr0_1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
    rw [hdec1All.2.2.2.2.2.2.2.2.2.2]
    exact hbr0
  have hjalr1_1 : q1.core.dec.flow.instr_jalr = 1#1 := by
    rw [hdec1All.2.2.2.2.2.2.1]
    exact hjalr1
  have hcs2Eq : q2.core.exec.cpu_state = cpuStateFetch := by
    rw [hcs2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1]
    rfl
  have hls2Eq : q2.core.exec.latched_store = 1#1 := by
    rw [hls2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1]
    rfl
  have hsa2Eq : q2.core.exec.latched_stalu = 1#1 := by
    rw [hsa2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1]
    rfl
  have hlb2Eq : q2.core.exec.latched_branch = 1#1 := by
    rw [hlb2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1, hjalr1_1]
    rfl
  have hrd2Eq : q2.core.exec.latched_rd = rd.toBitVec5 := by
    rw [hrd2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1, hrd1, hrd, hd_rd, hrdDec]
    rfl
  have hmem2Eq : q2.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1
      , mem_rdata := (mkPicoCoreIn cid q1 sh1 env true).mem_rdata
      , mem := q1.core.mem
      , mc := memCombEval
          { resetn := 1#1, mem := q1.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
          , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata := (mkPicoCoreIn cid q1 sh1 env true).mem_rdata }
      , next_mem_wordsize := q1.core.mem.mem_wordsize
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q2]
    rw [hmem2, hlb1Eq, bv1_ofBool_t, hmc2Done, hrm1.2.2.2.2.1]
    have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 →
        (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp h => by
      dsimp only [fsmExecMemEval]
      rw [h]
      rfl
    rw [hser _ hbr0_1, hm1pr, hm1ri, hm1rd, hm1wr]
    simp
  rw [← hmem2Eq] at hm2st hm2val hm2pr hm2ri hm2rd hm2wr hm2sec hm2lmv
  have hdt2 : q2.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q2]
    rw [hdec2]
    dsimp only [stepDecodeEval, fsmExecMemEval]
    simp [hbr0_1, hm1ri]
  have hnqr2 : FetchNoQuantaRd q2.core.dec := by
    dsimp only [q2, FetchNoQuantaRd]
    rw [hdec2]
    dsimp only [stepDecodeEval]
    simp [hm1ri, hnqr1.1, hnqr1.2]
  let linkPc := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
  let tgtPc := (evalRegs.get rs1 + imm64.toBitVec.setWidth 32) &&& ~~~1#32
  have htgtAlu :
      (picoAluEval (picoDecodeAll w) (evalRegs.get rs1) (picoDecodeAll w).decoded_imm).alu_out &&&
        ~~~1#32 = tgtPc := by
    dsimp only [tgtPc, picoAluEval, w, pc32]
    rw [hadd, hsub, himm]
    simp
  have hlink : (((q2.core.exec.reg_pc_hi ++ 0#1).cast (by decide) : BitVec 32) +
      (if q2.core.exec.latched_compr != 0#1 then 2#32 else 4#32)) = linkPc := by
    rw [hpc2, hpc1, hpc, bv32_even_hi_lo heven0, hcm2, hcm1, hcm, nextPc_of_decStage2 hs2 hdec]
    exact (bv32_even_mask_eq (bv32_add_sz_even heven0 hbd)).symm
  have htgt : q2.core.exec.alu_out_q &&& ~~~1#32 = tgtPc := by
    rw [halu2, picoAluEval_of_decAll hdec1All, hop1Eq, hop2Eq]
    exact htgtAlu
  have hwb2 : FetchWbState cid sh1 q2 rd linkPc tgtPc :=
    .jalr hls2Eq hlb2Eq hsa2Eq hrd2Eq hlink htgt hm2st hm2val hm2ri hm2pr hm2rd hm2wr hm2sec hm2lmv
      hdt2
  have hmeqT : InstrMemEqAt cid shared sh1 tgtPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
      tgtPc
  have hnqrTgt1 : NoQuantaRdAt cid sh1 tgtPc := by
    dsimp only [NoQuantaRdAt] at hnqrTgt ⊢
    rw [picoLatchedWord_eq_of_mem hmeqT]
    exact hnqrTgt
  have hwbOk : checkWriteBlock sh1 env rd = none := checkWriteBlock_of_rdEq sh1 env hrdEq hunblkW
  have hdpNow : execBioDatapath cid sh1 evalRegs pc32 d =
      some (tgtPc, d.rd.map (fun _ => linkPc), sh1) := by
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_jalr cid sh1 evalRegs pc32 d.size hop himm hadd hsub, htgtAlu]
  have hsc := stepCore_eq_applyDeviceWrite_unblocked cid core shared env htrap hpwb hdec hcrb
    hdpNow (rdMatch_of_rdEq linkPc hrdEq) hwbOk
  obtain ⟨q', hrunWb, hrdy⟩ := fetchWb_commit_exact cid q2 core sh1 env rd linkPc tgtPc
    htrap hrm2 hcs2Eq hnqr2 hwb2 hnqrTgt1 hwbOk
  have hcyc : fetchWbCycles cid sh1 q2 tgtPc =
      4 + if isUnaligned32At cid shared tgtPc then 1 else 0 := by
    dsimp only [fetchWbCycles]
    rw [hlb2Eq, hls2Eq, isUnaligned32At_of_mem hmeqT.1]
    cases isUnaligned32At cid shared tgtPc <;> rfl
  rw [hcyc] at hrunWb
  have hrunAll : runPicoCore cid q shared env
      (6 + if isUnaligned32At cid shared tgtPc then 1 else 0) =
      (q', (applyDeviceWrite core sh1 rd linkPc).2) := by
    have hk : (6 + if isUnaligned32At cid shared tgtPc then 1 else 0) =
        1 + (1 + (4 + if isUnaligned32At cid shared tgtPc then 1 else 0)) := by omega
    rw [hk, runPicoCore_add]
    change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env _) = _
    rw [hstep1]
    dsimp only
    rw [runPicoCore_add]
    change (let p := stepPicoCore cid q1 sh1 env true; runPicoCore cid p.1 p.2 env _) = _
    rw [hstep2]
    exact hrunWb
  dsimp only
  rw [hsc]
  exact ⟨q', hrunAll, hrdy⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
