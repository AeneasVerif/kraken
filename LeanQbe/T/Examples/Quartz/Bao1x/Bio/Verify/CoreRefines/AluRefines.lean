/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesStream

/-!
# M3 Shard 1: ALU, Shift, `LUI`, `AUIPC`, and `FENCE` Refinement (`AluRefines`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.AluRefines`)

Proves single-instruction multi-cycle refinement from `CleanBoundary.readyLdRs1` (unblocked read
phase) for all 6 ALU-class `PicoOpSpec` families (covering both 32-bit RV32I and 16-bit RV32C):
- `LUI` / `C.LUI`
- `AUIPC`
- `ADDI` / `SLTI` / `SLTIU` / `XORI` / `ORI` / `ANDI` (+ `C.ADDI`, `C.ADDI4SPN`, `C.ADDI16SP`,
  `C.LI`, `C.ANDI`, `C.NOP`)
- `SLLI` / `SRLI` / `SRAI` (+ `C.SLLI`, `C.SRLI`, `C.SRAI`)
- `ADD` / `SUB` / `SLL` / `SLT` / `SLTU` / `XOR` / `SRL` / `SRA` / `OR` / `AND` (+ `C.MV`,
  `C.ADD`, `C.SUB`, `C.XOR`, `C.OR`, `C.AND`)
- `FENCE` (`rd = x0` per `bioRefinableInstr`)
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

/-! ## 1. Shared ALU-Class & Stage-1 Disjointness Helpers -/

/-- `picoAluEval` depends only on the flag groups shared by `DecAllAgrees`. -/
theorem picoAluEval_of_decAll {dec : PicoDecState} {w : BitVec 32}
    (ha : DecAllAgrees dec w) (a b : BitVec 32) :
    picoAluEval dec a b = picoAluEval (picoDecodeAll w) a b := by
  rcases ha with ⟨_, _, _, _, _, _, hfl, _, hai, har, hcl⟩
  dsimp only [picoAluEval]
  rw [hfl, hai, har, hcl]

/-- Effective destination `rd` for non-branch, non-store instructions agrees with `d.rd`. -/
theorem alu_rd_match {w : BitVec 32} {d : DecodedBioInstr} {rd : Reg}
    (hbd : bioDecode (w.extractLsb' 0 16) w = some d)
    (hrd : (picoDecodeAll w).decoded_rd = rd.toBitVec5)
    (hbr : (picoDecodeAll w).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hst : (picoDecodeAll w).cls.is_sb_sh_sw = 0#1) :
    d.rd = (if rd == .x0 then none else some rd) := by
  have hp := picoDecode_ports_eq w hbd
  rcases hp with ⟨_, _, _, _, _, _, hrdp, _⟩
  rw [← hrdp]
  dsimp only [picoEffectiveRd]
  rw [hbr, hst, hrd]
  cases rd <;> rfl

/-- Stage-2 `decoded_rd`, `decoded_rs1`, `decoded_rs2`, `decoded_imm`, `flow`, `cls` fields match
`picoDecodeAll w`. -/
theorem decStage2_eq_all_fields {dec : PicoDecState} {w : BitVec 32}
    (hs2 : DecStage2Agrees dec w) :
    dec.decoded_rd = (picoDecodeAll w).decoded_rd ∧
    dec.decoded_rs1 = (picoDecodeAll w).decoded_rs1 ∧
    dec.decoded_rs2 = (picoDecodeAll w).decoded_rs2 ∧
    dec.decoded_imm = (picoDecodeAll w).decoded_imm ∧
    dec.flow = (picoDecodeAll w).flow ∧
    dec.cls.is_lui_auipc_jal = (picoDecodeAll w).cls.is_lui_auipc_jal ∧
    dec.cls.is_lb_lh_lw_lbu_lhu = (picoDecodeAll w).cls.is_lb_lh_lw_lbu_lhu ∧
    dec.cls.is_sb_sh_sw = (picoDecodeAll w).cls.is_sb_sh_sw ∧
    dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi =
      (picoDecodeAll w).cls.is_jalr_addi_slti_sltiu_xori_ori_andi ∧
    dec.cls.is_slli_srli_srai = (picoDecodeAll w).cls.is_slli_srli_srai ∧
    dec.cls.is_beq_bne_blt_bge_bltu_bgeu =
      (picoDecodeAll w).cls.is_beq_bne_blt_bge_bltu_bgeu ∧
    instrTrapEval dec = instrTrapEval (picoDecodeAll w) := by
  have htr := instrTrapEval_of_stage2 hs2
  rcases hs2 with ⟨h1, h2, h3, h4, _, _, h5, _, _, _, h6, h7, h10, h9, h8, h11, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htr⟩
  all_goals
    first | rw [h1, picoDecodeAll_eq_direct]; rfl
          | rw [h2, picoDecodeAll_eq_direct]; rfl
          | rw [h3, picoDecodeAll_eq_direct]; rfl
          | rw [h4, picoDecodeAll_eq_direct]; rfl
          | rw [h5, picoDecodeAll_eq_direct]; rfl
          | rw [h6, picoDecodeAll_eq_direct]; rfl
          | rw [h7, picoDecodeAll_eq_direct]; rfl
          | rw [h8, picoDecodeAll_eq_direct]; rfl
          | rw [h9, picoDecodeAll_eq_direct]; rfl
          | rw [h10, picoDecodeAll_eq_direct]; rfl
          | rw [h11, picoDecodeAll_eq_direct]; rfl

/-- Stage-1 opcode disjointness for every 32-bit or 16-bit instruction word `w`:
`is_lui_auipc_jal = 1` implies neither load nor store; `is_jalr_addi... = 1` or
`is_slli_srli_srai = 1` implies not store. -/
theorem picoDecodeAll_stage1_disjoint (w : BitVec 32) :
    ((picoDecodeAll w).cls.is_lui_auipc_jal = 1#1 →
      (picoDecodeAll w).cls.is_lb_lh_lw_lbu_lhu = 0#1 ∧
      (picoDecodeAll w).cls.is_sb_sh_sw = 0#1) ∧
    ((picoDecodeAll w).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 →
      (picoDecodeAll w).cls.is_sb_sh_sw = 0#1) ∧
    ((picoDecodeAll w).cls.is_slli_srli_srai = 1#1 →
      (picoDecodeAll w).cls.is_sb_sh_sw = 0#1) := by
  rw [picoDecodeAll_eq_direct]
  dsimp only [picoDecodeDirect, decodeStage2Eval, decodeStage1Eval]
  have haux : ∀ (q : BitVec 2) (op : BitVec 7) (f3_32 f3 : BitVec 3)
      (b12 cImmNz rdEq2 rdNe2 rdNe0 rs2Eq0 b11Not a10_2 nz58B : Bool)
      (f3_2 : BitVec 3) (f7_2 : BitVec 7),
      let isC := q != 3#2
      let q0 := q == 0#2; let q1 := q == 1#2; let q2 := q == 2#2
      let iLui := BitVec.ofBool (if isC then q1 && f3 == 3#3 && cImmNz && rdNe2 else op == 0x37#7)
      let iAui := BitVec.ofBool (if isC then false else op == 0x17#7)
      let iJal := BitVec.ofBool (if isC then (q1 && f3 == 1#3) || (q1 && f3 == 5#3)
                                 else op == 0x6f#7)
      let iJalr := BitVec.ofBool (if isC then
          (q2 && f3 == 4#3 && !b12 && rdNe0 && rs2Eq0) ||
          (q2 && f3 == 4#3 && b12 && rdNe0 && rs2Eq0)
        else op == 0x67#7 && f3_32 == 0#3)
      let iLd := BitVec.ofBool (if isC then (q0 && f3 == 2#3) || (q2 && f3 == 2#3 && rdNe0)
                                else op == 0x03#7)
      let iSt := BitVec.ofBool (if isC then (q0 && f3 == 6#3) || (q2 && f3 == 6#3)
                                else op == 0x23#7)
      let iAi := BitVec.ofBool (if isC then
          (q0 && f3 == 0#3 && nz58B) || (q1 && f3 == 0#3) ||
          (q1 && f3 == 2#3) || (q1 && f3 == 3#3 && cImmNz && rdEq2) ||
          (q1 && f3 == 4#3 && b11Not && !b12) || (q1 && f3 == 4#3 && a10_2) ||
          (q2 && f3 == 0#3 && !b12)
        else op == 0x13#7)
      let isLAJ := BitVec.ofBool ((iLui != 0#1) || (iAui != 0#1) || (iJal != 0#1))
      let isJAI := BitVec.ofBool ((iJalr != 0#1) ||
        ((iAi != 0#1) && ((f3_2 == 0#3) || (f3_2 == 2#3) || (f3_2 == 3#3) ||
          (f3_2 == 4#3) || (f3_2 == 6#3) || (f3_2 == 7#3))))
      let isSh := BitVec.ofBool
        (((iAi != 0#1) && (f3_2 == 1#3) && (f7_2 == 0#7)) ||
         ((iAi != 0#1) && (f3_2 == 5#3) && (f7_2 == 0#7)) ||
         ((iAi != 0#1) && (f3_2 == 5#3) && (f7_2 == 0x20#7)))
      (isLAJ = 1#1 → iLd = 0#1 ∧ iSt = 0#1) ∧
      (isJAI = 1#1 → iSt = 0#1) ∧
      (isSh = 1#1 → iSt = 0#1) := by
    intro q op f3_32 f3 b12 cImmNz rdEq2 rdNe2 rdNe0 rs2Eq0 b11Not a10_2 nz58B f3_2 f7_2
    by_cases hq : q = 3#2
    · subst hq
      have hop : ∀ (op : BitVec 7) (b : Bool),
          (BitVec.ofBool ((BitVec.ofBool (op == 0x37#7) != 0#1) ||
             (BitVec.ofBool (op == 0x17#7) != 0#1) ||
             (BitVec.ofBool (op == 0x6f#7) != 0#1)) = 1#1 →
             BitVec.ofBool (op == 0x03#7) = 0#1 ∧ BitVec.ofBool (op == 0x23#7) = 0#1) ∧
          (BitVec.ofBool ((BitVec.ofBool (op == 0x67#7 && b) != 0#1) ||
             (BitVec.ofBool (op == 0x13#7) != 0#1)) = 1#1 →
             BitVec.ofBool (op == 0x23#7) = 0#1) := by
        intro op b; revert op b; decide
      have ⟨h1, h2⟩ := hop op (f3_32 == 0#3)
      refine ⟨h1, ?_, ?_⟩
      · intro h; apply h2
        revert h; cases (op == 0x67#7 && f3_32 == 0#3) <;> cases (op == 0x13#7) <;> simp
      · intro h; apply h2
        revert h; cases (op == 0x67#7 && f3_32 == 0#3) <;> cases (op == 0x13#7) <;> simp
    · have hq3 : (q != 3#2) = true := by simp [bne, beq_false_of_ne hq]
      have hcf : ∀ (q : BitVec 2) (f3 : BitVec 3),
          q ≠ 3#2 →
          (((q == 1#2 && f3 == 3#3) || (q == 1#2 && f3 == 1#3) || (q == 1#2 && f3 == 5#3)) = true →
            ((q == 0#2 && f3 == 2#3) || (q == 2#2 && f3 == 2#3)) = false ∧
            ((q == 0#2 && f3 == 6#3) || (q == 2#2 && f3 == 6#3)) = false) ∧
          (((q == 2#2 && f3 == 4#3) || (q == 0#2 && f3 == 0#3) || (q == 1#2 && f3 == 0#3) ||
            (q == 1#2 && f3 == 2#3) || (q == 1#2 && f3 == 3#3) || (q == 1#2 && f3 == 4#3) ||
            (q == 2#2 && f3 == 0#3)) = true →
            ((q == 0#2 && f3 == 6#3) || (q == 2#2 && f3 == 6#3)) = false) := by
        intro q f3; revert q f3; decide
      have ⟨hc1, hc2⟩ := hcf q f3 hq
      simp only [hq3, ↓reduceIte, QuartzSimp.bv1_ofBool_ne_zero, Bool.or_false]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have h' : ((q == 1#2 && f3 == 3#3) || (q == 1#2 && f3 == 1#3) ||
            (q == 1#2 && f3 == 5#3)) = true := by
          revert h; cases (q == 1#2 && f3 == 3#3) <;> cases (q == 1#2 && f3 == 1#3) <;>
            cases (q == 1#2 && f3 == 5#3) <;> simp
        have ⟨hld, hst⟩ := hc1 h'
        constructor
        · revert hld; cases (q == 0#2 && f3 == 2#3) <;> cases (q == 2#2 && f3 == 2#3) <;> simp
        · rw [hst]; rfl
      · intro h
        have h' : ((q == 2#2 && f3 == 4#3) || (q == 0#2 && f3 == 0#3) || (q == 1#2 && f3 == 0#3) ||
            (q == 1#2 && f3 == 2#3) || (q == 1#2 && f3 == 3#3) || (q == 1#2 && f3 == 4#3) ||
            (q == 2#2 && f3 == 0#3)) = true := by
          revert h
          cases (q == 2#2 && f3 == 4#3) <;> cases (q == 0#2 && f3 == 0#3) <;>
            cases (q == 1#2 && f3 == 0#3) <;> cases (q == 1#2 && f3 == 2#3) <;>
            cases (q == 1#2 && f3 == 3#3) <;> cases (q == 1#2 && f3 == 4#3) <;>
            cases (q == 2#2 && f3 == 0#3) <;> simp
        rw [hc2 h']; rfl
      · intro h
        have h' : ((q == 2#2 && f3 == 4#3) || (q == 0#2 && f3 == 0#3) || (q == 1#2 && f3 == 0#3) ||
            (q == 1#2 && f3 == 2#3) || (q == 1#2 && f3 == 3#3) || (q == 1#2 && f3 == 4#3) ||
            (q == 2#2 && f3 == 0#3)) = true := by
          revert h
          cases (q == 0#2 && f3 == 0#3) <;> cases (q == 1#2 && f3 == 0#3) <;>
            cases (q == 1#2 && f3 == 2#3) <;> cases (q == 1#2 && f3 == 3#3) <;>
            cases (q == 1#2 && f3 == 4#3) <;> cases (q == 2#2 && f3 == 0#3) <;> simp
        rw [hc2 h']; rfl
  exact haux (w.extractLsb' 0 2) (w.extractLsb' 0 7) (w.extractLsb' 12 3)
    (w.extractLsb' 13 3) (w.extractLsb' 12 1 != 0#1)
    ((w.extractLsb' 12 1 != 0#1) || (w.extractLsb' 2 5 != 0#5))
    (w.extractLsb' 7 5 == 2#5) (w.extractLsb' 7 5 != 2#5)
    (w.extractLsb' 7 5 != 0#5) (w.extractLsb' 2 5 == 0#5)
    (!(w.extractLsb' 11 1 != 0#1)) (w.extractLsb' 10 2 == 2#2)
    (w.extractLsb' 5 8 != 0#8)
    ((picoExpandRvc w).extractLsb' 12 3) ((picoExpandRvc w).extractLsb' 25 7)

/-- Single unblocked `cpuStateLdRs1` cycle for any non-trap, non-`JALR`, non-load, non-store
instruction (`LUI`, `AUIPC`, ALU-imm, shift-imm, ALU-reg, `FENCE`, and branches!).
Pops `bioFifoRdMask d`, transitions to `cpuStateExec`, upgrades `DecStage2Agrees → DecAllAgrees`,
launches sequential prefetch (`PrefetchActive cid sh1 nextPc`), and computes exact `reg_op1` and
`reg_op2`. -/
theorem ldRs1_step_to_exec_prefetch (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (_hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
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
    (hcrb : checkReadBlock core shared env d = none)
    (hnotTrap : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
      = 0#1)
    (hnotJalr : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr
      = 0#1)
    (hnotLd :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu
      = 0#1)
    (hnotSt : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw
      = 0#1) :
    let pc32 := core.pc &&& ~~~1#32
    let nextPc := pc32 + BitVec.ofNat 32 d.size
    let w := picoLatchedWord cid shared pc32
    let sh1 := popMaskedFifos shared (bioFifoRdMask d)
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
    ∃ q1 : PicoRv32State,
      stepPicoCore cid q shared env true = (q1, sh1) ∧
      RegsAndMulInv q1 core ∧
      q1.core.exec.cpu_state = cpuStateExec ∧
      q1.core.exec.latched_branch = 0#1 ∧
      q1.core.exec.latched_stalu = q.core.exec.latched_stalu ∧
      q1.core.exec.reg_pc_hi = pc32.extractLsb' 1 31 ∧
      q1.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q1.core.exec.latched_rd = decAll.decoded_rd ∧
      q1.core.exec.reg_op1 = op1Exp ∧
      q1.core.exec.reg_op2 = op2Exp ∧
      DecAllAgrees q1.core.dec w ∧
      q1.core.dec.decoder_trigger = 0#1 ∧
      FetchNoQuantaRd q1.core.dec ∧
      PrefetchActive cid sh1 nextPc q1.core.mem ∧
      (nextPc.getLsbD 1 = true → q1.core.mem.mem_valid = 0#1) := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have heven0 : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even heven0 hbd
  have hszEq : (if q.core.dec.compressed_instr != 0#1 then (2#32 : BitVec 32) else 4#32) =
      BitVec.ofNat 32 d.size := nextPc_of_decStage2 hs2 hdec
  have hnpc' : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 := by
    rw [hnpc, hszEq]
  have ⟨hd_rd, _, hd_rs2, hd_imm, hd_fl, hd_lui, hd_ld, hd_st, hd_immC, hd_shC, _, hd_trap⟩ :=
    decStage2_eq_all_fields hs2
  have htrap0 : instrTrapEval q.core.dec = 0#1 := hd_trap.trans hnotTrap
  have hjalr0 : q.core.dec.flow.instr_jalr = 0#1 := by rw [hd_fl]; exact hnotJalr
  have hld0 : q.core.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 := hd_ld.trans hnotLd
  have hst0 : q.core.dec.cls.is_sb_sh_sw = 0#1 := hd_st.trans hnotSt
  have hpr1 : q.core.mem.mem_do_prefetch = 1#1 := by rw [hpr, hjalr0]; rfl
  have ⟨hstep, hregs'⟩ := ldRs1_step_unblocked cid q core shared env hrm hcs hmval hs2 hnoj hdec
    href hcrb
  have ⟨_, _, _, _, _, hr1Val, hr2Val, _⟩ :=
    ldRs1_regs_and_stall cid q core shared env true hrm hcs hs2 hnoj hdec href
  have hp := picoRv32EvalStep_ldRs1_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hpc', hnpc1', hop1', hop2',
    _, hlb', hrd', _, hlsa', _, _, _, hdec', _, hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc']; simp
  have hlaunch := mem_prefetch_launch cid shared nextPc q.core.mem q.core.exec.reg_op1
    q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata q.core.mem.mem_wordsize
    1#1 hevenNext hmst hmval hpr1 hri hmrd hmwr hsec hlmv (phwInv_of_phwInvNext hphw hdec)
  dsimp only at hlaunch
  rcases hlaunch with ⟨hmcDone, _, hpa1, hlaunchPhw, _⟩
  have hmcDone' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 0#1 := by
    rw [hwb_np, hbr, bv1_ofBool_t]; exact hmcDone
  have hl1_doRinst : ∀ inp : StepFsmIn, inp.instr_trap = 0#1 →
      inp.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 → inp.dec.cls.is_sb_sh_sw = 0#1 →
      inp.mem.mem_do_prefetch = 1#1 → (fsmLdRs1Eval inp).do_rinst = 1#1 := by
    intro inp ht hld hst hprI
    dsimp only [fsmLdRs1Eval]; rw [ht, hld, hst, hprI]
    cases (inp.dec.cls.is_lui_auipc_jal != 0#1) <;>
      cases (inp.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) <;>
      cases (inp.dec.cls.is_slli_srli_srai != 0#1) <;> rfl
  let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
  have hdecAll : DecAllAgrees q1.core.dec w := by
    dsimp only [q1]; rw [hdec']
    exact (stepDecodeEval_derived_agrees _ w rfl (by simp [hri]) (Or.inl hdt) hs2).1
  refine ⟨q1, hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
      by rw [hregs']; exact hrm.2.2.1, hpm', htr', ?_, htc', hto'⟩,
    ?_, hlb'.trans hbr, hlsa', hpc'.trans hpc, hnpc1'.trans hnpc',
    hrd'.trans (hrd.trans hd_rd), ?_, ?_, hdecAll, ?_,
    fetchNoQuantaRd_of_stage2 hdecAll.toStage2 hdec href, ?_, ?_⟩
  · rw [hpv']; dsimp only [fsmLdRs1Eval]; rw [htrap0]; exact hrm.2.2.2.2.2.1
  · rw [hcs']; dsimp only [fsmLdRs1Eval]; rw [htrap0, hld0, hst0]
    cases (q.core.dec.cls.is_lui_auipc_jal != 0#1) <;>
      cases (q.core.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) <;>
      cases (q.core.dec.cls.is_slli_srli_srai != 0#1) <;> rfl
  · rw [hop1']; dsimp only [fsmLdRs1Eval]
    rw [htrap0, hr1Val, hd_lui, hd_fl, hpc, bv32_even_hi_lo heven0]
    cases ((picoDecodeAll w).cls.is_lui_auipc_jal != 0#1) <;>
      cases ((picoDecodeAll w).flow.instr_lui != 0#1) <;> rfl
  · rw [hop2']; dsimp only [fsmLdRs1Eval]
    rw [htrap0, hr2Val, hd_lui, hd_ld, hnotLd, hd_immC, hd_shC, hd_imm, hd_rs2]
    cases ((picoDecodeAll w).cls.is_lui_auipc_jal != 0#1) <;>
      cases ((picoDecodeAll w).cls.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) <;>
      cases ((picoDecodeAll w).cls.is_slli_srli_srai != 0#1) <;> rfl
  · dsimp only [q1]; rw [hdec']; dsimp only [stepDecodeEval]; simp [hri]
  · dsimp only [q1]; rw [hmem', hmcDone']
    rw [hl1_doRinst _ htrap0 hld0 hst0 hpr1, hwb_np, hbr, hrm.2.2.2.2.1, bv1_ofBool_t]
    simp only [hpr1, hmrd, hmwr, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    have hmeq : InstrMemEqAt cid shared sh1 nextPc :=
      instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
        nextPc
    exact prefetchActive_of_mem hmeq (hpa1 rfl)
  · intro h1
    have hphw1 := (phw_live_of_phwInvNext hphw hdec h1).1
    dsimp only [q1]; rw [hmem', hmcDone']
    rw [hl1_doRinst _ htrap0 hld0 hst0 hpr1, hwb_np, hbr, hrm.2.2.2.2.1, bv1_ofBool_t]
    simp only [hpr1, hmrd, hmwr, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    exact (hlaunchPhw ⟨h1, hphw1⟩).2.1

/-! ## 2. Unified 2-Cycle ALU Refinement Core (`alu_class_refines`) -/

private theorem alu_class_refines (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    {rd : Reg} {wdata : BitVec 32}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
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
    (hnotTrap : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
      = 0#1)
    (hnotJalr : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr
      = 0#1)
    (hnotLd :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu
      = 0#1)
    (hnotSt : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw
      = 0#1)
    (hnotBr :
      (picoDecodeAll
        (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu
      = 0#1)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (haluEq :
      let pc32 := core.pc &&& ~~~1#32
      let w := picoLatchedWord cid shared pc32
      let evalRegs := buildKrakenEvalRegs cid core shared (envs t0) d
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
      (buildKrakenEvalRegs cid core shared (envs t0) d) (core.pc &&& ~~~1#32) d =
      some ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size, d.rd.map (fun _ => wdata),
        popMaskedFifos shared (bioFifoRdMask d)))
    (hpureDp : d.rd = some rd → hasSideEffectOrVolatileRead d = false →
      ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
        execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d)
          (core.pc &&& ~~~1#32) d =
          some ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size, some wdata, sh')) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd
  have ⟨q1, hstep1, hrm1, hcs1, hbr1, _, _, hnpc1, hrd1, hop1, hop2, hall1, hdt1, hnqr1,
      hpa1, _⟩ :=
    ldRs1_step_to_exec_prefetch cid q core shared (envs t0) hrm hcs hst hbr hpc hnpc hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hcrb
      hnotTrap hnotJalr hnotLd hnotSt
  have hstep1S : stepPicoCore cid q shared (envs t0) (readys t0) = (q1, sh1) := by
    rw [stepPicoCore_memReady_irrel cid q shared (envs t0) (readys t0) hmval]; exact hstep1
  have hnqrNextSh1 : NoQuantaRdAt cid sh1 nextPc := by
    have hmeq : InstrMemEqAt cid shared sh1 nextPc :=
      instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
        nextPc
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeq]; exact hnqrNext
  have hnotBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
    rw [hall1.2.2.2.2.2.2.2.2.2.2]; exact hnotBr
  have hnotJalr1 : q1.core.dec.flow.instr_jalr = 0#1 := by
    rw [hall1.2.2.2.2.2.2.1]; exact hnotJalr
  have ⟨q2, hstep2, hrm2, hcs2, _, hnqr2, hwb2⟩ :=
    exec_alu_step_to_fetchWb_any_mr cid q1 core sh1 (envs (t0 + 1)) (readys (t0 + 1)) nextPc rd
      hevenNext hrm1 hcs1 hbr1 hnpc1 (hrd1.trans hrdDec) hnotBr1 hnotJalr1 hdt1 hnqr1 hpa1
      hnqrNextSh1
  have halu2 : (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out =
      wdata := by
    rw [picoAluEval_of_decAll hall1, hop1, hop2]; exact haluEq
  rw [halu2] at hwb2
  have hrun2 : runPicoCoreStream cid q shared envs readys t0 2 = (q2, sh1) := by
    change runPicoCoreStream cid q shared envs readys t0 (1 + 1) = (q2, sh1)
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]; exact hstep2
  have hrdEq := alu_rd_match hbd hrdDec hnotBr hnotSt
  have hrdMatch : (d.rd = none ∧ rd = .x0) ∨
    (d.rd = some rd ∧ d.rd.map (fun _ => wdata) = some wdata) := by
    cases rd with
    | x0 => exact Or.inl ⟨hrdEq, rfl⟩
    | _ =>
      have hne : d.rd = some _ := hrdEq
      exact Or.inr ⟨hne, by rw [hne]; rfl⟩
  obtain ⟨k, q', hk, _, hmid, hhi, hbp, hrun, hrel⟩ :=
    writeback_dispatch_stream_explicit cid q q2 core shared sh1 envs readys t0 t0 (by decide)
      (Nat.le_refl _) (by omega) htrap hpwb hdec href hcrb rfl hrun2 hrm2 hcs2 hnqr2 hwb2 hdpNow
      hrdMatch (fun _ => rfl) hnqrNext hpureDp
  exact ⟨k, t0, t0 + 2, q',
    streamStepContract_of_ldRs1 htrap hcs (by omega) hmid hhi hbp (fun _ => by omega), hrun, hrel⟩

/-! ## 3. Per-Class ALU Refinement Theorems (`lui`, `auipc`, `aluImm`, `shiftImm`, `aluReg`,
`fence`) -/

private theorem alu_lui_refines (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    {rd : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    (hop : d.instr.op = .LUI rd (.int64 imm64))
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm
      = (imm64.toBitVec.setWidth 32) <<< 12)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hlui : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_lui = 1#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hcls1 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 1#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hadd : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal_jalr_addi_add_sub =
        1#1)
    (hsub : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).aluReg.instr_sub =
      0#1) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have ⟨hld0, hst0⟩ := (picoDecodeAll_stage1_disjoint w).1 hcls1
  have hnpcMask := bv32_even_mask_eq (bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd)
  have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
  let wdata := (picoAluEval (picoDecodeAll w) 0#32 (picoDecodeAll w).decoded_imm).alu_out
  refine alu_class_refines cid q core shared envs readys t0 (rd := rd) (wdata := wdata)
    htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
    hdt hphw hdec href hnqrNext hcrb htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ ?_
  · dsimp only [wdata]; rw [hcls1, hlui]; rfl
  · dsimp only [execBioDatapath]
    rw [hrdEq, datapath_lui cid _ _ pc32 d.size hop himm hadd hsub, hnpcMask]
  · intro hrdS _ sh' env'
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_lui cid _ _ pc32 d.size hop himm hadd hsub, hnpcMask, ← hrdEq, hrdS]
    rfl

private theorem alu_auipc_refines (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    {rd : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    (hop : d.instr.op = .AUIPC rd (.int64 imm64))
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm
      = (imm64.toBitVec.setWidth 32) <<< 12)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hlui0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_lui =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hcls1 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 1#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hadd : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal_jalr_addi_add_sub =
        1#1)
    (hsub : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).aluReg.instr_sub =
      0#1) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have ⟨hld0, hst0⟩ := (picoDecodeAll_stage1_disjoint w).1 hcls1
  have hnpcMask := bv32_even_mask_eq (bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd)
  have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
  let wdata := (picoAluEval (picoDecodeAll w) pc32 (picoDecodeAll w).decoded_imm).alu_out
  refine alu_class_refines cid q core shared envs readys t0 (rd := rd) (wdata := wdata)
    htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
    hdt hphw hdec href hnqrNext hcrb htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ ?_
  · dsimp only [wdata]; rw [hcls1, hlui0]; rfl
  · dsimp only [execBioDatapath]
    rw [hrdEq, datapath_auipc cid _ _ pc32 d.size hop himm hadd hsub, hnpcMask]
  · intro hrdS _ sh' env'
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_auipc cid _ _ pc32 d.size hop himm hadd hsub, hnpcMask, ← hrdEq, hrdS]
    rfl

private theorem alu_imm_refines (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    {k : PicoAluImmKind} {rd rs1 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    (hop : d.instr.op = k.toOp rd rs1 imm64)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm
      = imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (himmC : (picoDecodeAll
      (picoLatchedWord cid shared
        (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1)
    (hsh0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai = 0#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hfl : PicoAluImmFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have hst0 := (picoDecodeAll_stage1_disjoint w).2.1 himmC
  have hnpcMask := bv32_even_mask_eq (bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd)
  have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd
    rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  let wdata := (picoAluEval (picoDecodeAll w)
    ((buildKrakenEvalRegs cid core shared (envs t0) d).get rs1)
      (picoDecodeAll w).decoded_imm).alu_out
  refine alu_class_refines cid q core shared envs readys t0 (rd := rd) (wdata := wdata)
    htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
    hdt hphw hdec href hnqrNext hcrb htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ ?_
  · dsimp only [wdata]; rw [hlui0, himmC, hsh0, hr1Eq]; rfl
  · dsimp only [execBioDatapath]
    rw [hrdEq, datapath_aluImm cid _ _ pc32 d.size hop himm hfl, hnpcMask]
  · intro hrdS hpure sh' env'
    have hsrc1 : (opSrcRegs d.instr.op).1 = some rs1 := by rw [hop]; cases k <;> rfl
    have hnv : isVolatileOrSideEffectReg d.raddr1 = false := by
      rw [hr1Eq]; exact (src_nonVolatile_of_pure hpure).1 rs1 hsrc1
    have hget := evalRegs_get_eq_of_nonVolatile_r1 cid core sh' shared env' (envs t0) hnv
    rw [hr1Eq] at hget
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_aluImm cid _ _ pc32 d.size hop himm hfl, hnpcMask, hget, ← hrdEq, hrdS]
    rfl

private theorem alu_shiftImm_refines (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    {k : PicoShiftImmKind} {rd rs1 : Reg} {sh : BitVec 5}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    (hop : d.instr.op = k.toOp rd rs1 sh.toNat)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (hsh : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs2 = sh)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (himm0 : (picoDecodeAll
      (picoLatchedWord cid shared
        (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
    (hshC : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai = 1#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hfl : PicoShiftImmFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have hst0 := (picoDecodeAll_stage1_disjoint w).2.2 hshC
  have hnpcMask := bv32_even_mask_eq (bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd)
  have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd
    rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  let wdata := (picoAluEval (picoDecodeAll w)
    ((buildKrakenEvalRegs cid core shared (envs t0) d).get rs1)
    ((picoDecodeAll w).decoded_rs2.setWidth 32)).alu_out
  refine alu_class_refines cid q core shared envs readys t0 (rd := rd) (wdata := wdata)
    htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
    hdt hphw hdec href hnqrNext hcrb htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ ?_
  · dsimp only [wdata]; rw [hlui0, himm0, hshC, hr1Eq]; rfl
  · dsimp only [execBioDatapath]
    rw [hrdEq, datapath_shiftImm cid _ _ pc32 d.size hop hsh hfl, hnpcMask]
  · intro hrdS hpure sh' env'
    have hsrc1 : (opSrcRegs d.instr.op).1 = some rs1 := by rw [hop]; cases k <;> rfl
    have hnv : isVolatileOrSideEffectReg d.raddr1 = false := by
      rw [hr1Eq]; exact (src_nonVolatile_of_pure hpure).1 rs1 hsrc1
    have hget := evalRegs_get_eq_of_nonVolatile_r1 cid core sh' shared env' (envs t0) hnv
    rw [hr1Eq] at hget
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_shiftImm cid _ _ pc32 d.size hop hsh hfl, hnpcMask, hget, ← hrdEq, hrdS]
    rfl

private theorem alu_reg_refines (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    {k : PicoAluRegKind} {rd rs1 rs2 : Reg}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    (hop : d.instr.op = k.toOp rd rs1 rs2)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (hrs2 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs2
      = rs2.toBitVec5)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (himm0 : (picoDecodeAll
      (picoLatchedWord cid shared
        (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
    (hsh0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai = 0#1)
    (hst0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
      0#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hfl : PicoAluRegFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have hnpcMask := bv32_even_mask_eq (bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd)
  have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd
    rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have hr2Eq : d.raddr2 = rs2 := by
    have hp := picoDecode_ports_eq w hbd
    rw [← hp.2.2.2.1, hrs2, reg_ofBitVec5_toBitVec5]
  let wdata := (picoAluEval (picoDecodeAll w)
    ((buildKrakenEvalRegs cid core shared (envs t0) d).get rs1)
    ((buildKrakenEvalRegs cid core shared (envs t0) d).get rs2)).alu_out
  refine alu_class_refines cid q core shared envs readys t0 (rd := rd) (wdata := wdata)
    htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
    hdt hphw hdec href hnqrNext hcrb htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ ?_
  · dsimp only [wdata]; rw [hlui0, himm0, hsh0, hr1Eq, hr2Eq]; rfl
  · dsimp only [execBioDatapath]
    rw [hrdEq, datapath_aluReg cid _ _ pc32 d.size hop hfl, hnpcMask]
  · intro hrdS hpure sh' env'
    have hsrc1 : (opSrcRegs d.instr.op).1 = some rs1 := by rw [hop]; cases k <;> rfl
    have hsrc2 : (opSrcRegs d.instr.op).2 = some rs2 := by rw [hop]; cases k <;> rfl
    have hnv1 : isVolatileOrSideEffectReg d.raddr1 = false := by
      rw [hr1Eq]; exact (src_nonVolatile_of_pure hpure).1 rs1 hsrc1
    have hnv2 : isVolatileOrSideEffectReg d.raddr2 = false := by
      rw [hr2Eq]; exact (src_nonVolatile_of_pure hpure).2 rs2 hsrc2
    have hget1 := evalRegs_get_eq_of_nonVolatile_r1 cid core sh' shared env' (envs t0) hnv1
    have hget2 := evalRegs_get_eq_of_nonVolatile_r2 cid core sh' shared env' (envs t0) hnv2
    rw [hr1Eq] at hget1; rw [hr2Eq] at hget2
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_aluReg cid _ _ pc32 d.size hop hfl, hnpcMask, hget1, hget2, ← hrdEq, hrdS]
    rfl

private theorem alu_fence_refines (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    {pred succ : BitVec 4}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    (hop : d.instr.op = .FENCE pred succ)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (himm0 : (picoDecodeAll
      (picoLatchedWord cid shared
        (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
    (hsh0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai = 0#1)
    (hst0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
      0#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have hnpcMask := bv32_even_mask_eq (bv32_add_sz_even (bv32_mask_even_lsb0 core.pc) hbd)
  have hrdNone : d.rd = none := by
    dsimp only [bioRefinableInstr] at href
    have hfe : isFenceOp d.instr.op = true := by rw [hop]; rfl
    rw [hfe] at href
    cases h : d.rd
    · rfl
    · rw [h] at href; simp at href
  have hrdDec : (picoDecodeAll w).decoded_rd = Reg.x0.toBitVec5 := by
    have hp := picoDecode_ports_eq w hbd
    have heff : picoEffectiveRd (picoDecodeAll w) = none := hp.2.2.2.2.2.2.1.trans hrdNone
    dsimp only [picoEffectiveRd] at heff
    rw [hbr0, hst0] at heff
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_or] at heff
    cases h0 : ((picoDecodeAll w).decoded_rd == 0#5)
    · rw [h0] at heff; simp at heff
    · exact of_decide_eq_true h0
  let wdata := (picoAluEval (picoDecodeAll w)
    ((buildKrakenEvalRegs cid core shared (envs t0) d).get d.raddr1)
    ((buildKrakenEvalRegs cid core shared (envs t0) d).get d.raddr2)).alu_out
  refine alu_class_refines cid q core shared envs readys t0 (rd := .x0) (wdata := wdata)
    htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
    hdt hphw hdec href hnqrNext hcrb htrap0 hjalr0 hld0 hst0 hbr0 hrdDec ?_ ?_ ?_
  · dsimp only [wdata]; rw [hlui0, himm0, hsh0]; rfl
  · dsimp only [execBioDatapath]
    rw [hop, hrdNone, datapath_fence cid _ _ pc32 d.size pred succ, hnpcMask]
    rfl
  · intro hrdS; rw [hrdNone] at hrdS; cases hrdS

/-- **Master ALU-Class Refinement (`alu_spec_refines_stream`):** dispatches all 6 ALU-class
`PicoOpSpec` cases (`lui`, `auipc`, `aluImm`, `shiftImm`, `aluReg`, `fence`) from
`CleanBoundary.readyLdRs1` (unblocked read phase). -/
theorem alu_spec_refines_stream_explicit (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    (hspec : PicoOpSpec (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
      (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) d.instr.op)
    (hnotOther :
      (∀ rd imm64, d.instr.op ≠ .JAL rd (.int64 imm64)) ∧
      (∀ rd rs1 imm64, d.instr.op ≠ .JALR rd rs1 (.int64 imm64)) ∧
      (∀ k rs1 rs2 imm64, d.instr.op ≠ PicoBranchKind.toOp k rs1 rs2 imm64) ∧
      (∀ k rd rs1 imm64, d.instr.op ≠ PicoLoadKind.toOp k rd rs1 imm64) ∧
      (∀ k rs1 rs2 imm64, d.instr.op ≠ PicoStoreKind.toOp k rs1 rs2 imm64) ∧
      (∀ k rd rs1 rs2, d.instr.op ≠ mulKindToOp k rd rs1 rs2)) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  cases hspec with
  | lui rd imm64 hop hrdDec himm htrap0 hlui _ hjalr0 hcls1 hbr0 hadd hsub =>
    exact alu_lui_refines cid q core shared envs readys t0 htrap hpwb hrm hcs hst hbr hpc hnpc
      hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
      hop hrdDec himm htrap0 hlui hjalr0 hcls1 hbr0 hadd hsub
  | auipc rd imm64 hop hrdDec himm htrap0 hlui0 _ _ hjalr0 hcls1 hbr0 hadd hsub =>
    exact alu_auipc_refines cid q core shared envs readys t0 htrap hpwb hrm hcs hst hbr hpc hnpc
      hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
      hop hrdDec himm htrap0 hlui0 hjalr0 hcls1 hbr0 hadd hsub
  | aluImm k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 _ hjalr0 hlui0 hld0 himmC hsh0 hbr0 hfl =>
    exact alu_imm_refines cid q core shared envs readys t0 htrap hpwb hrm hcs hst hbr hpc hnpc
      hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
      hop hrdDec hrs1 himm htrap0 hjalr0 hlui0 hld0 himmC hsh0 hbr0 hfl
  | shiftImm k rd rs1 sh hop hrdDec hrs1 hsh htrap0 _ hjalr0 hlui0 hld0 himm0 hshC hbr0 hfl =>
    exact alu_shiftImm_refines cid q core shared envs readys t0 htrap hpwb hrm hcs hst hbr hpc
      hnpc hrd hnoj
      hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
      hop hrdDec hrs1 hsh htrap0 hjalr0 hlui0 hld0 himm0 hshC hbr0 hfl
  | aluReg k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap0 _ hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0 hfl =>
    exact alu_reg_refines cid q core shared envs readys t0 htrap hpwb hrm hcs hst hbr hpc hnpc
      hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
      hop hrdDec hrs1 hrs2 htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0 hfl
  | fence pred succ hop htrap0 _ _ hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0 =>
    exact alu_fence_refines cid q core shared envs readys t0 htrap hpwb hrm hcs hst hbr hpc hnpc
      hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
      hop htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0
  | jal rd imm64 hop _ _ _ => exact absurd hop (hnotOther.1 rd imm64)
  | jalr rd rs1 imm64 hop _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hop (hnotOther.2.1 rd rs1 imm64)
  | branch k rs1 rs2 imm64 hop _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd hop (hnotOther.2.2.1 k rs1 rs2 imm64)
  | load k rd rs1 imm64 hop _ _ _ _ _ _ _ _ _ =>
    exact absurd hop (hnotOther.2.2.2.1 k rd rs1 imm64)
  | store k rs1 rs2 imm64 hop _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd hop (hnotOther.2.2.2.2.1 k rs1 rs2 imm64)
  | mul k rd rs1 rs2 hop _ _ _ _ _ _ _ _ =>
    exact absurd hop (hnotOther.2.2.2.2.2 k rd rs1 rs2)

/-- **Master ALU-Class Refinement (`alu_spec_refines_stream`):** backwards-compatible projection of
`alu_spec_refines_stream_explicit`. -/
theorem alu_spec_refines_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    (hspec : PicoOpSpec (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
      (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) d.instr.op)
    (hnotOther :
      (∀ rd imm64, d.instr.op ≠ .JAL rd (.int64 imm64)) ∧
      (∀ rd rs1 imm64, d.instr.op ≠ .JALR rd rs1 (.int64 imm64)) ∧
      (∀ k rs1 rs2 imm64, d.instr.op ≠ PicoBranchKind.toOp k rs1 rs2 imm64) ∧
      (∀ k rd rs1 imm64, d.instr.op ≠ PicoLoadKind.toOp k rd rs1 imm64) ∧
      (∀ k rs1 rs2 imm64, d.instr.op ≠ PicoStoreKind.toOp k rs1 rs2 imm64) ∧
      (∀ k rd rs1 rs2, d.instr.op ≠ mulKindToOp k rd rs1 rs2)) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel⟩ :=
    alu_spec_refines_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs hst hbr
      hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext
      hcrb hspec hnotOther
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- **Master ALU-Class Refinement (`alu_spec_refines`):** constant-environment, zero-wait-state
specialization of `alu_spec_refines_stream`. -/
theorem alu_spec_refines (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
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
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, _, _, q', hk, _, _, _, hrun, hrel⟩ :=
    alu_spec_refines_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
      hdt hphw hdec href hnqrNext hcrb hspec hnotOther
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k, hk, q', hrun, hrel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
