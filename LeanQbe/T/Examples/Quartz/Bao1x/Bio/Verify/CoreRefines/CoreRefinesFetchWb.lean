/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesRel

/-!
# M3 Core Machinery: Fetch DAG, Writeback Commit/Stall, Read Phase & Wait-State Stuttering
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesFetchWb`)

Proves the shared transition theorems used by all M3 instruction-class refinement shards:
1. `fetchMem_advance_one` & `fetchWait_to_ready`: every `CleanBoundary.fetchWait` state advances
   along the 7-node fetch DAG in 1–5 cycles to `CleanBoundary.readyLdRs1` or
   `CleanBoundary.readyJal` with zero shared-state mutation.
2. `fetchWb_stall_eq`, `fetchWb_blocked_freeze`, & `fetchWb_commit`: unified writeback
   commit/stall theorems on `cpuStateFetch` for all three `FetchWbState` variants (`normal`,
   `jal`, `jalr`), bridging directly to `BioIsa.Step.{checkWriteBlock,applyDeviceWrite}`.
3. `ldRs1_regs_and_stall` & `ldRs1_blocked_freeze`: read-phase stall equivalence
   (`hwCoreStall ↔ checkReadBlock.isSome`), zero-drain stall freezing under `bioRefinableInstr`,
   and unblocked operand/FIFO-pop correspondence with `buildKrakenEvalRegs` and `popMaskedFifos`.
4. `stepPicoCore_wait_stutter`: arbitrary `mem_ready = false` bus wait-state stuttering.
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

/-! ## 1. Fast Ground `BitVec 1`/`BitVec 2` Simplification & Memory-Frame Helpers -/

theorem bv1_ofBool_f : BitVec.ofBool false = 0#1 := rfl
theorem bv1_ofBool_t : BitVec.ofBool true = 1#1 := rfl
theorem bv2_eq_00 : (0#2 == 0#2) = true := rfl
theorem bv2_eq_01 : (0#2 == 1#2) = false := rfl
theorem bv2_eq_02 : (0#2 == 2#2) = false := rfl
theorem bv2_eq_03 : (0#2 == 3#2) = false := rfl
theorem bv2_eq_10 : (1#2 == 0#2) = false := rfl
theorem bv2_eq_11 : (1#2 == 1#2) = true := rfl
theorem bv2_eq_12 : (1#2 == 2#2) = false := rfl
theorem bv2_eq_13 : (1#2 == 3#2) = false := rfl
theorem bv2_eq_20 : (2#2 == 0#2) = false := rfl
theorem bv2_eq_21 : (2#2 == 1#2) = false := rfl
theorem bv2_eq_22 : (2#2 == 2#2) = true := rfl
theorem bv2_eq_23 : (2#2 == 3#2) = false := rfl
theorem bv2_eq_30 : (3#2 == 0#2) = false := rfl
theorem bv2_eq_31 : (3#2 == 1#2) = false := rfl
theorem bv2_eq_32 : (3#2 == 2#2) = false := rfl
theorem bv2_eq_33 : (3#2 == 3#2) = true := rfl
theorem bv2_ne_00 : (0#2 != 0#2) = false := rfl
theorem bv2_ne_10 : (1#2 != 0#2) = true := rfl
theorem bv2_ne_20 : (2#2 != 0#2) = true := rfl
theorem bv2_ne_30 : (3#2 != 0#2) = true := rfl

private theorem bv32_extract_hi30_app (pc : BitVec 32) :
    (pc.extractLsb' 1 31).extractLsb' 1 30 ++ 0#2 = pc &&& ~~~3#32 := by
  have h := bv32_word_align_hi_eq pc
  have h0 : (0#1 : BitVec 1).setWidth 30 = 0#30 := rfl
  rw [h0, BitVec.add_zero, BitVec.cast_eq] at h; exact h

private theorem bv32_extract_hi30_app_lit (pc : BitVec 32) :
    (pc.extractLsb' 1 31).extractLsb' 1 30 ++ 0#2 = pc &&& 4294967292#32 :=
  bv32_extract_hi30_app pc

private theorem bv32_word_inc_lit {pc : BitVec 32}
    (h0 : pc.getLsbD 0 = false) (h1 : pc.getLsbD 1 = true) :
    (pc.extractLsb' 1 31).extractLsb' 1 30 + 1#30 ++ 0#2 = pc + 2#32 &&& 4294967292#32 := by
  simpa using bv32_word_inc_eq_add2_align4 h0 h1

private theorem bv32_getElem1_eq {pc : BitVec 32} {b : Bool} (h : pc.getLsbD 1 = b) :
    pc[1] = b := by
  rw [← BitVec.getLsbD_eq_getElem]; exact h

theorem applyHwOutToShared_no_bus_write (cid : CoreId) (shared : BioSharedState)
    (out : PicoRv32Out) (memReady : Bool)
    (hnow : ((out.mem_valid != 0#1) && !(out.mem_instr != 0#1) &&
             (out.mem_wstrb != 0#4) && memReady) = false) :
    applyHwOutToShared cid shared out false memReady =
      applyHwWriteOutputsFromCore (popMaskedFifos shared out.regfifo_rd) out := by
  dsimp only [applyHwOutToShared]
  rw [hnow]; rfl

/-- Agreement of two shared states on instruction words around `pc32`. -/
@[expose] def InstrMemEqAt (cid : CoreId) (sh1 sh2 : BioSharedState) (pc32 : BitVec 32) : Prop :=
  bioReadWord32 cid sh2 pc32 = bioReadWord32 cid sh1 pc32 ∧
  bioReadWord32 cid sh2 (pc32 + 2#32) = bioReadWord32 cid sh1 (pc32 + 2#32) ∧
  bioReadWord32 cid sh2 (pc32 + 4#32) = bioReadWord32 cid sh1 (pc32 + 4#32)

theorem instrMemEqAt_of_all (cid : CoreId) {sh1 sh2 : BioSharedState}
    (h : ∀ a, bioReadWord32 cid sh2 a = bioReadWord32 cid sh1 a) (pc32 : BitVec 32) :
    InstrMemEqAt cid sh1 sh2 pc32 :=
  ⟨h pc32, h (pc32 + 2#32), h (pc32 + 4#32)⟩

theorem bioFetchHalf_eq_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {pc32 : BitVec 32}
    (h : bioReadWord32 cid sh2 pc32 = bioReadWord32 cid sh1 pc32) :
    bioFetchHalf cid sh2 pc32 = bioFetchHalf cid sh1 pc32 := by
  dsimp only [bioFetchHalf, bioReadHalf]; rw [h]

theorem bioFetchWord32_eq_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {pc32 : BitVec 32}
    (h : InstrMemEqAt cid sh1 sh2 pc32) :
    bioFetchWord32 cid sh2 pc32 = bioFetchWord32 cid sh1 pc32 := by
  dsimp only [bioFetchWord32, bioReadHalf]; rw [h.1, h.2.1]

theorem picoLatchedWord_eq_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {pc32 : BitVec 32}
    (h : InstrMemEqAt cid sh1 sh2 pc32) :
    picoLatchedWord cid sh2 pc32 = picoLatchedWord cid sh1 pc32 := by
  dsimp only [picoLatchedWord]
  rw [bioFetchHalf_eq_of_mem h.1, bioFetchWord32_eq_of_mem h]

theorem phwInv_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {pc32 : BitVec 32}
    {m : PicoMemState} (heq : bioReadWord32 cid sh2 pc32 = bioReadWord32 cid sh1 pc32)
    (h : PhwInv cid sh1 pc32 m) : PhwInv cid sh2 pc32 m :=
  ⟨h.1, fun h1 hph => (h.2 h1 hph).trans (bioFetchHalf_eq_of_mem heq).symm⟩

theorem phwInvNext_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {pc32 : BitVec 32}
    {m : PicoMemState} (heq : InstrMemEqAt cid sh1 sh2 pc32)
    (h : PhwInvNext cid sh1 pc32 m) : PhwInvNext cid sh2 pc32 m := by
  dsimp only [PhwInvNext] at h ⊢
  rw [bioFetchHalf_eq_of_mem heq.1]
  have hnext : bioReadWord32 cid sh2 (pc32 + BitVec.ofNat 32
      (if (bioFetchHalf cid sh1 pc32).extractLsb' 0 2 == 3#2 then 4 else 2)) =
      bioReadWord32 cid sh1 (pc32 + BitVec.ofNat 32
      (if (bioFetchHalf cid sh1 pc32).extractLsb' 0 2 == 3#2 then 4 else 2)) := by
    cases ((bioFetchHalf cid sh1 pc32).extractLsb' 0 2 == 3#2)
    · exact heq.2.1
    · exact heq.2.2
  refine ⟨phwInv_of_mem hnext h.1, fun h1 => ?_⟩
  obtain ⟨hp, hc, hb⟩ := h.2 h1
  exact ⟨hp, hc, hb.trans (bioFetchHalf_eq_of_mem hnext).symm⟩

theorem fetchMemInv_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {pc32 : BitVec 32}
    {m : PicoMemState} {d : PicoDecState} {pi : BitVec 32}
    (heq : InstrMemEqAt cid sh1 sh2 pc32) (h : FetchMemInv cid sh1 pc32 m d pi) :
    FetchMemInv cid sh2 pc32 m d pi := by
  cases h with
  | idle hst hval hrd hwr hsec hlmv hdt hphw =>
    exact .idle hst hval hrd hwr hsec hlmv hdt (phwInv_of_mem heq.1 hphw)
  | phwPending h1 hst hval hins hri hrd hwr hsec hfw hlmv hphw hclr hbuf hdt =>
    exact .phwPending h1 hst hval hins hri hrd hwr hsec hfw hlmv hphw hclr
      (hbuf.trans (bioFetchHalf_eq_of_mem heq.1).symm) hdt
  | fetching1 hst hval hins hri hrd hwr hsec hfw haddr hdt hcl hnophw =>
    exact .fetching1 hst hval hins hri hrd hwr hsec hfw haddr hdt hcl hnophw
  | fetching2 h1 h32 hst hval hins hri hrd hwr hsec haddr hbuf hcl hdt =>
    exact .fetching2 h1 (by rw [bioFetchHalf_eq_of_mem heq.1]; exact h32)
      hst hval hins hri hrd hwr hsec haddr
      (hbuf.trans (bioFetchHalf_eq_of_mem heq.1).symm) hcl hdt
  | prefetchedRaw h1 hst hval hri hrd hwr hsec hlmv hrq hdt hphw =>
    exact .prefetchedRaw h1 hst hval hri hrd hwr hsec hlmv (hrq.trans heq.1.symm) hdt
      (phwInvNext_of_mem heq hphw)
  | prefetchedStage1 hst hval hpr hri hrd hwr hsec hlmv hdt hdpt hrq hs1 hphw =>
    rw [← picoLatchedWord_eq_of_mem heq] at hrq hs1
    exact .prefetchedStage1 hst hval hpr hri hrd hwr hsec hlmv hdt hdpt hrq hs1
      (phwInvNext_of_mem heq hphw)
  | prefetchedStage2 hst hval hpr hri hrd hwr hsec hlmv hdt hdpt hall hpcpi hphw =>
    rw [← picoLatchedWord_eq_of_mem heq] at hall hpcpi
    exact .prefetchedStage2 hst hval hpr hri hrd hwr hsec hlmv hdt hdpt hall hpcpi
      (phwInvNext_of_mem heq hphw)

theorem fetchWbState_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {q : PicoRv32State}
    {rd : Reg} {wdata nextPc : BitVec 32}
    (heq : InstrMemEqAt cid sh1 sh2 nextPc)
    (h : FetchWbState cid sh1 q rd wdata nextPc) :
    FetchWbState cid sh2 q rd wdata nextPc := by
  cases h with
  | normal hst hbr hrd hval hnpc heven hfmi =>
    exact .normal hst hbr hrd hval hnpc heven (fetchMemInv_of_mem heq hfmi)
  | jal hst hbr hrd hval hnpc heven hmst hmval hri hpr hmrd hmwr hsec hlmv hdt =>
    exact .jal hst hbr hrd hval hnpc heven hmst hmval hri hpr hmrd hmwr hsec hlmv hdt
  | jalr hst hbr hsa hrd hval htgt hmst hmval hri hpr hmrd hmwr hsec hlmv hdt =>
    exact .jalr hst hbr hsa hrd hval htgt hmst hmval hri hpr hmrd hmwr hsec hlmv hdt

theorem decStage1_of_all {d : PicoDecState} {m : BitVec 32} (ha : DecAllAgrees d m) :
    DecStage1Agrees d m := by
  rcases ha with ⟨hrd, hr1, hr2, _, himmj, hci, hfl, _, _, _, hcls⟩
  have heq : picoDecodeAll m = picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m) :=
    picoDecodeAll_eq_direct m
  rw [heq] at hrd hr1 hr2 himmj hci hfl hcls
  dsimp only [picoDecodeDirect] at hrd hr1 hr2 himmj hci hfl hcls
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, himmj, hrd, hr1, hr2, hci⟩
  · exact congrArg PicoInstrFlow.instr_lui hfl
  · exact congrArg PicoInstrFlow.instr_auipc hfl
  · exact congrArg PicoInstrFlow.instr_jal hfl
  · exact congrArg PicoInstrFlow.instr_jalr hfl
  · exact congrArg PicoClassFlags.is_beq_bne_blt_bge_bltu_bgeu hcls
  · exact congrArg PicoClassFlags.is_lb_lh_lw_lbu_lhu hcls
  · exact congrArg PicoClassFlags.is_sb_sh_sw hcls
  · exact congrArg PicoClassFlags.is_alu_reg_imm hcls
  · exact congrArg PicoClassFlags.is_alu_reg_reg hcls

theorem bv6_ne20_of_bv5_ne20 {x : BitVec 5} (hx : x ≠ 20#5) :
    ((0#1 ++ x).cast (by decide) : BitVec 6) ≠ 20#6 := by
  intro he; apply hx
  have h := congrArg (BitVec.extractLsb' 0 5) he
  rw [BitVec.cast_eq, extract_append_lo] at h; exact h

theorem fetchMemInv_no_data_write {cid : CoreId} {shared : BioSharedState} {pc32 : BitVec 32}
    {m : PicoMemState} {d : PicoDecState} {pi : BitVec 32}
    (hfmi : FetchMemInv cid shared pc32 m d pi) (memReady : Bool) :
    ((m.mem_valid != 0#1) && !(m.mem_instr != 0#1) &&
      (m.mem_wstrb != 0#4) && memReady) = false := by
  cases hfmi with
  | idle _ hval _ _ _ _ _ _ => simp [hval]
  | phwPending _ _ hval _ _ _ _ _ _ _ _ _ _ _ => simp [hval]
  | fetching1 _ _ hins _ _ _ _ _ _ _ _ _ => simp [hins]
  | fetching2 _ _ _ _ hins _ _ _ _ _ _ _ _ => simp [hins]
  | prefetchedRaw _ _ hval _ _ _ _ _ _ _ _ => simp [hval]
  | prefetchedStage1 _ hval _ _ _ _ _ _ _ _ _ _ _ => simp [hval]
  | prefetchedStage2 _ hval _ _ _ _ _ _ _ _ _ _ _ => simp [hval]

/-- Clean decomposition of `hwCoreStall` on `(picoRv32EvalStep q inp).2` into read-FIFO stall,
`hwWriteStall`, and `stalling_for_event`. -/
theorem hwCoreStall_of_evalStep (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (memReady : Bool) :
    let inp := mkPicoCoreIn cid q shared env memReady
    let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
    let regsIn : PicoRegsBioIn :=
      { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
      , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
      , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
      , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
      , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
      , aggregated_events := inp.aggregated_events, core_id := inp.core_id
      , clk_count := inp.clk_count }
    let rout := picoRegsBioEvalOut q.cpuregs regsIn
    hwCoreStall shared env (picoRv32EvalStep q inp).2 =
      ((rout.regfifo_rd.getLsbD 0 && !(shared.fifos.get ⟨0, by decide⟩).readable) ||
       (rout.regfifo_rd.getLsbD 1 && !(shared.fifos.get ⟨1, by decide⟩).readable) ||
       (rout.regfifo_rd.getLsbD 2 && !(shared.fifos.get ⟨2, by decide⟩).readable) ||
       (rout.regfifo_rd.getLsbD 3 && !(shared.fifos.get ⟨3, by decide⟩).readable) ||
       hwWriteStall shared env rout ||
       (rout.stalling_for_event != 0#1)) := by
  dsimp only [hwCoreStall, hwWriteStall, picoRv32EvalStep, mkPicoCoreIn]
  simp only [Bool.or_assoc]

/-- Whenever Stage-1 sets `instr_jal = 1#1`, `bioDecode` decodes the word to `.JAL rd (.int64
imm64)` with `rd = Reg.ofBitVec5 decoded_rd`, exact `size`, and exact jump immediate. -/
theorem bioDecode_of_instr_jal (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32)
    (dDec : PicoDecState)
    (hs1 : DecStage1Agrees dDec (picoLatchedWord cid shared pc32))
    (hjal : dDec.flow.instr_jal = 1#1) :
    ∃ (d : DecodedBioInstr) (rd : Reg) (imm64 : Int64),
      bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) = some d ∧
      d.instr.op = .JAL rd (.int64 imm64) ∧
      dDec.decoded_rd = rd.toBitVec5 ∧
      (if dDec.compressed_instr != 0#1 then (2#32 : BitVec 32) else 4#32) =
        BitVec.ofNat 32 d.size ∧
      ((dDec.decoded_imm_j_hi ++ 0#1).cast (by decide) : BitVec 32) =
        imm64.toBitVec.setWidth 32 := by
  let w := picoLatchedWord cid shared pc32
  have hex : PicoDecodeExact w := picoDecode_exact w
  dsimp only [PicoDecodeExact] at hex
  have heqDir : picoDecodeAll w = picoDecodeDirect (decodeStage1Eval w) (picoExpandRvc w) :=
    picoDecodeAll_eq_direct w
  have hjalAll : (picoDecodeAll w).flow.instr_jal = 1#1 := by
    rcases hs1 with ⟨_, _, hj, _⟩
    rw [heqDir]; exact hj.symm.trans hjal
  have hitrap : instrTrapEval (picoDecodeAll w) = 0#1 := by
    dsimp only [instrTrapEval]; rw [hjalAll]; simp [QuartzSimp.bv1_one_ne_zero]
  have hbd : bioDecode (w.extractLsb' 0 16) w =
      bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) :=
    bioDecode_picoLatchedWord cid shared pc32
  cases hdec : bioDecode (w.extractLsb' 0 16) w with
  | none =>
    rw [hdec] at hex
    exact absurd (hex.1.symm.trans hitrap) (by decide)
  | some d =>
    rw [hdec] at hex hbd
    rcases hex with ⟨hports, hspec⟩
    cases hspec with
    | jal rd imm64 hop hrdAll himmAll _ =>
      rcases hs1 with ⟨_, _, _, _, _, _, _, _, _, himmj, hrd, _, _, hci⟩
      have hrd' : dDec.decoded_rd = rd.toBitVec5 := by
        have h1 : (picoDecodeAll w).decoded_rd = rd.toBitVec5 := hrdAll
        rw [heqDir] at h1; exact hrd.trans h1
      have himm' : ((dDec.decoded_imm_j_hi ++ 0#1).cast (by decide) : BitVec 32) =
          imm64.toBitVec.setWidth 32 := by
        have h1 : ((picoDecodeAll w).decoded_imm_j_hi ++ 0#1 : BitVec 32) =
            imm64.toBitVec.setWidth 32 := himmAll
        rw [heqDir] at h1; rw [himmj, BitVec.cast_eq]; exact h1
      have hsz' : (if dDec.compressed_instr != 0#1 then (2#32 : BitVec 32) else 4#32) =
          BitVec.ofNat 32 d.size := by
        rcases hports with ⟨_, hsz, _⟩
        have hci' : dDec.compressed_instr = (picoDecodeAll w).compressed_instr := by
          rw [hci, heqDir]; rfl
        rw [hci', hsz]
        cases ((picoDecodeAll w).compressed_instr != 0#1) <;> rfl
      exact ⟨d, rd, imm64, hbd.symm, hop, hrd', hsz', himm'⟩
    | lui _ _ _ _ _ _ _ hj0 _ _ _ _ _ => exact absurd (hj0.symm.trans hjalAll) (by decide)
    | auipc _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ => exact absurd (hj0.symm.trans hjalAll) (by decide)
    | jalr _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ _ => exact absurd (hj0.symm.trans hjalAll) (by decide)
    | branch _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ _ =>
      exact absurd (hj0.symm.trans hjalAll) (by decide)
    | load _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ => exact absurd (hj0.symm.trans hjalAll) (by decide)
    | store _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ => exact absurd (hj0.symm.trans hjalAll) (by decide)
    | aluImm _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ =>
      exact absurd (hj0.symm.trans hjalAll) (by decide)
    | shiftImm _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ =>
      exact absurd (hj0.symm.trans hjalAll) (by decide)
    | aluReg _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ _ =>
      exact absurd (hj0.symm.trans hjalAll) (by decide)
    | mul _ _ _ _ _ _ _ _ _ _ hj0 _ _ => exact absurd (hj0.symm.trans hjalAll) (by decide)
    | fence _ _ _ _ _ hj0 _ _ _ _ _ _ _ => exact absurd (hj0.symm.trans hjalAll) (by decide)

/-! ## 2. O(1) `memCombEval` Evaluation Helpers & Factored 7-Case `fetchMem_advance_one` -/

/-- Outcome of one un-stalled `cpuStateFetch` cycle (`latched_branch = 0#1, memReady = true`)
from a `FetchMemInv` state at `pc32`. -/
@[expose] def FetchAdvancePost (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32)
    (q q' : PicoRv32State) : Prop :=
  q'.pcpi_mul.active = 0#2 ∧
  q'.core.exec.trap = 0#1 ∧
  q'.core.exec.pcpi_valid = 0#1 ∧
  q'.core.exec.pcpi_timeout_counter ≠ 0#4 ∧
  q'.core.exec.pcpi_timeout = 0#1 ∧
  (if q.core.dec.decoder_trigger == 0#1 then
    q'.core.exec.cpu_state = cpuStateFetch ∧
    q'.core.exec.latched_store = 0#1 ∧
    q'.core.exec.latched_branch = 0#1 ∧
    q'.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31 ∧
    FetchMemInv cid shared pc32 q'.core.mem q'.core.dec q'.core.exec.pcpi_insn ∧
    fetchRank q'.core.mem q'.core.dec < fetchRank q.core.mem q.core.dec ∧
    q'.core.dec.decoded_rs1 =
      (if q'.core.dec.decoder_trigger == 0#1 then q.core.dec.decoded_rs1
       else (picoDecodeAll (picoLatchedWord cid shared pc32)).decoded_rs1) ∧
    q'.core.dec.decoded_rs2 =
      (if q'.core.dec.decoder_trigger == 0#1 then q.core.dec.decoded_rs2
       else (picoDecodeAll (picoLatchedWord cid shared pc32)).decoded_rs2)
  else if q.core.dec.flow.instr_jal != 0#1 then
    q'.core.exec.cpu_state = cpuStateFetch ∧
    q'.core.exec.latched_store = 0#1 ∧
    q'.core.exec.latched_branch = 1#1 ∧
    q'.core.exec.reg_pc_hi = pc32.extractLsb' 1 31 ∧
    q'.core.exec.reg_next_pc_hi =
      (pc32 + ((q.core.dec.decoded_imm_j_hi ++ 0#1).cast (by decide) :
        BitVec 32)).extractLsb' 1 31 ∧
    q'.core.exec.latched_rd = q.core.dec.decoded_rd ∧
    q'.core.exec.latched_compr = q.core.dec.compressed_instr ∧
    q'.core.mem.mem_state = 0#2 ∧ q'.core.mem.mem_valid = 0#1 ∧
    q'.core.mem.mem_do_rinst = 1#1 ∧ q'.core.mem.mem_do_prefetch = 0#1 ∧
    q'.core.mem.mem_do_rdata = 0#1 ∧ q'.core.mem.mem_do_wdata = 0#1 ∧
    q'.core.mem.mem_la_secondword = 0#1 ∧ q'.core.mem.last_mem_valid = 0#1 ∧
    q'.core.dec.decoder_trigger = 0#1 ∧
    q'.core.dec.decoded_rs1 = q.core.dec.decoded_rs1 ∧
    q'.core.dec.decoded_rs2 = q.core.dec.decoded_rs2
  else
    q'.core.exec.cpu_state = cpuStateLdRs1 ∧
    q'.core.exec.latched_store = 0#1 ∧
    q'.core.exec.latched_stalu = 0#1 ∧
    q'.core.exec.latched_branch = 0#1 ∧
    q'.core.exec.reg_pc_hi = pc32.extractLsb' 1 31 ∧
    q'.core.exec.reg_next_pc_hi =
      (pc32 + (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31 ∧
    q'.core.exec.latched_rd = q.core.dec.decoded_rd ∧
    q'.core.exec.latched_compr = q.core.dec.compressed_instr ∧
    q'.core.dec.flow.instr_jal = 0#1 ∧
    DecStage2Agrees q'.core.dec (picoLatchedWord cid shared pc32) ∧
    q'.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid shared pc32) ∧
    q'.core.mem.mem_state = 0#2 ∧ q'.core.mem.mem_valid = 0#1 ∧
    q'.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)) ∧
    q'.core.mem.mem_do_rinst = 0#1 ∧
    q'.core.mem.mem_do_rdata = 0#1 ∧ q'.core.mem.mem_do_wdata = 0#1 ∧
    q'.core.mem.mem_la_secondword = 0#1 ∧ q'.core.mem.last_mem_valid = 0#1 ∧
    q'.core.dec.decoder_trigger = 0#1 ∧
    PhwInvNext cid shared pc32 q'.core.mem)

private theorem bv32_bit1_extract (pc32 : BitVec 32) :
    ((pc32.extractLsb' 1 31).extractLsb' 0 1 != 0#1) = pc32.getLsbD 1 := by
  rw [QuartzSimp.bv1_extract_eq_ofBool, QuartzSimp.bv1_ofBool_ne_zero]
  simp

private theorem lo2_of_app_zero16 (h : BitVec 16) :
    (0#16 ++ h : BitVec 32).extractLsb' 0 2 = h.extractLsb' 0 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h16 : i < 16 := by omega
  simp [hi, h16]

/-- General projection of `picoRv32EvalStep` in `cpuStateFetch` (works for BOTH
`latched_branch = 0#1` and `latched_branch = 1#1`!). -/
theorem picoRv32EvalStep_fetch_proj (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (memReady : Bool)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hpmul : q.pcpi_mul.active = 0#2) :
    let inp := mkPicoCoreIn cid q shared env memReady
    let q' := (picoRv32EvalStep q inp).1
    let npHi := (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    let mc := memCombEval
      { resetn := 1#1, mem := q.core.mem, next_pc_hi := npHi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool memReady
      , mem_rdata := inp.mem_rdata }
    let f := fsmFetchEval
      { resetn := 1#1, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
      , instr_trap := instrTrapEval q.core.dec
      , alu_out := (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out
      , alu_out_0 := (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0
      , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
      , cpuregs_rdata1 := 0#32, cpuregs_rdata2 := 0#32
      , pcpi_mul_wr := 0#1, pcpi_mul_rd := 0#32, pcpi_mul_wait := 0#1, pcpi_mul_ready := 0#1 }
    let defTrig := BitVec.ofBool ((q.core.mem.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
    let clr := mc.mem_done != 0#1
    let decOut := stepDecodeEval
      { resetn := 1#1, dec := q.core.dec, pcpi_insn := q.core.exec.pcpi_insn
      , mem_rdata_q := q.core.mem.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := defTrig
      , next_decoder_trigger := defTrig, next_decoder_pseudo := 0#1 }
    let memNext := stepMemIfEval
      { resetn := 1#1, trap := q.core.exec.trap
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata
      , mem := q.core.mem, mc := mc
      , next_mem_wordsize := 0#2
      , next_mem_do_prefetch := if clr then 0#1 else f.do_pref
      , next_mem_do_rinst := if clr then 0#1 else f.do_rinst
      , next_mem_do_rdata := if clr then 0#1 else q.core.mem.mem_do_rdata
      , next_mem_do_wdata := if clr then 0#1 else q.core.mem.mem_do_wdata }
    q'.pcpi_mul.active = 0#2 ∧
    q'.core.exec.trap = 0#1 ∧
    q'.core.exec.pcpi_valid = 0#1 ∧
    q'.core.exec.pcpi_timeout_counter ≠ 0#4 ∧
    q'.core.exec.pcpi_timeout = 0#1 ∧
    q'.core.exec.cpu_state = f.cpu_state ∧
    q'.core.exec.latched_store = 0#1 ∧
    q'.core.exec.latched_branch = f.jal ∧
    q'.core.exec.reg_pc_hi = f.cur_pc_hi ∧
    q'.core.exec.reg_next_pc_hi = f.next_pc_hi ∧
    q'.core.exec.latched_rd = q.core.dec.decoded_rd ∧
    q'.core.exec.latched_compr = q.core.dec.compressed_instr ∧
    q'.core.exec.pcpi_insn = decOut.pcpi_insn ∧
    q'.core.dec = decOut.dec ∧
    q'.core.mem = memNext := by
  dsimp only [picoRv32EvalStep, mkPicoCoreIn]
  let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
  let rdata := bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
  let mc := memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := wb.next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool memReady
    , mem_rdata := rdata }
  let alu := picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2
  let regsIn : PicoRegsBioIn :=
    { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata
    , regfifo_rdata_0 := (shared.fifos.get ⟨0, by decide⟩).peek
    , regfifo_rdata_1 := (shared.fifos.get ⟨1, by decide⟩).peek
    , regfifo_rdata_2 := (shared.fifos.get ⟨2, by decide⟩).peek
    , regfifo_rdata_3 := (shared.fifos.get ⟨3, by decide⟩).peek
    , gpio_pins := shared.gpio.visibleInPins, aggregated_events := shared.aggregatedEvents
    , core_id := BitVec.ofNat 2 cid.val, clk_count := env.clkCount }
  let regsOut := picoRegsBioEvalOut q.cpuregs regsIn
  let mulOut := picoFastMulEvalOut q.pcpi_mul
  have hfsm := stepCpuFsmEval_fetch_eq
    { resetn := 1#1, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
    , instr_trap := instrTrapEval q.core.dec
    , alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0
    , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
    , cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2
    , pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd
    , pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready }
    rfl hcs hpv hptc
  have hf_eq : fsmFetchEval
      { resetn := 1#1, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
      , instr_trap := instrTrapEval q.core.dec
      , alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0
      , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
      , cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2
      , pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd
      , pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready } =
      fsmFetchEval
      { resetn := 1#1, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
      , instr_trap := instrTrapEval q.core.dec
      , alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0
      , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
      , cpuregs_rdata1 := 0#32, cpuregs_rdata2 := 0#32
      , pcpi_mul_wr := 0#1, pcpi_mul_rd := 0#32, pcpi_mul_wait := 0#1, pcpi_mul_ready := 0#1 } :=
        rfl
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hfsm, hf_eq]
  have hmul : (picoFastMulEvalNext q.pcpi_mul
      { resetn := 1#1, pcpi_valid := q.core.exec.pcpi_valid
      , pcpi_insn := q.core.exec.pcpi_insn
      , pcpi_rs1 := q.core.exec.reg_op1, pcpi_rs2 := q.core.exec.reg_op2 }).active = 0#2 := by
    simp [picoFastMulEvalNext, hpmul, hpv]
  exact ⟨hmul, rfl, rfl, by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

/-- Compact summary of the `MemCombOut` fields consumed by `stepMemIfEval` and `stepDecodeEval`.
Computing this once per step avoids duplicating `memCombEval` 18× inside `stepMemIfEval`! -/
private structure MemCombSpec (mc : MemCombOut)
    (clr fw useP xfer mdone lrd lwr : BitVec 1) (laAddr rlat : BitVec 32) : Prop where
  hclr : mc.clear_prefetched_high_word = clr
  hfw : mc.mem_la_firstword = fw
  huse : mc.mem_la_use_prefetched_high_word = useP
  hxfer : mc.mem_xfer = xfer
  hdone : mc.mem_done = mdone
  hlrd : mc.mem_la_read = lrd
  hlwr : mc.mem_la_write = lwr
  haddr : mc.mem_la_addr = laAddr
  hrlat : mc.mem_rdata_latched = rlat

private theorem fetchMem_step_idle (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (pc32 : BitVec 32)
    (heven : pc32.getLsbD 0 = false)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hst : q.core.mem.mem_state = 0#2) (hval : q.core.mem.mem_valid = 0#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1) (hphw : PhwInv cid shared pc32 q.core.mem) :
    FetchAdvancePost cid shared pc32 q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
  rcases hphw with ⟨hcl, hphw⟩
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
    hpcpi', hdec', hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      pc32.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  have hpc_eq := bv32_even_hi_lo heven
  have hbit1 := bv32_bit1_extract pc32
  refine ⟨hpm', htr', hpv', htc', hto', ?_⟩
  simp only [hdt, beq_self_eq_true, ↓reduceIte]
  rw [hcs', hls', hlb', hnpc', hmem', hdec', hpcpi']
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem
    , next_pc_hi :=
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  cases hdo : ((q.core.mem.mem_do_prefetch != 0#1) || (q.core.mem.mem_do_rinst != 0#1))
  · have hri0 : q.core.mem.mem_do_rinst = 0#1 := by
      rcases QuartzSimp.bv1_cases q.core.mem.mem_do_rinst with h | h
      · exact h
      · rw [h] at hdo; simp at hdo
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
        mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
      rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
      rcases hcl with hcl0 | hcl0 <;>
        simp [hcl0, hwb_np, hst, hval, hrd, hwr, hsec, hlmv, hdo]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
    dsimp only [fsmFetchEval, stepMemIfEval]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcs, hbr, htrap, hnpc, hst, hval, hrd, hwr,
      hsec, hlmv, hdt, hdo, hpc_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00,
      QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
      Bool.false_and, Bool.and_false, Bool.or_false,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    refine ⟨?_, ?_, by simp [stepDecodeEval], by simp [stepDecodeEval]⟩
    · exact FetchMemInv.idle rfl rfl rfl rfl rfl rfl rfl ⟨Or.inr rfl, hphw⟩
    · simp [fetchRank, stepDecodeEval, hdt, hst, hri0]
  · have hri_cases := QuartzSimp.bv1_cases q.core.mem.mem_do_rinst
    cases hp1 : pc32.getLsbD 1
    · have hp1' := bv32_getElem1_eq hp1
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
          mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
          mc.mem_la_addr = pc32 &&& ~~~3#32 := by
        rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
        rcases hcl with hcl0 | hcl0 <;>
          simp [hcl0, hwb_np, hst, hval, hrd, hwr, hsec, hlmv, hdo, hbit1, hp1',
            bv32_extract_hi30_app_lit]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
      dsimp only [fsmFetchEval, stepMemIfEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hrd,
        hwr, hsec, hlmv, hdt, hdo, hpc_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.or_false,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      refine ⟨?_, ?_, by simp [stepDecodeEval], by simp [stepDecodeEval]⟩
      · refine FetchMemInv.fetching1 rfl rfl rfl rfl rfl rfl rfl (by simp [hp1'])
          (bv32_extract_align4_hi pc32) rfl (Or.inr rfl)
          (fun h => absurd h (by rw [hp1]; decide))
      · rcases hri_cases with hri | hri <;> simp [fetchRank, stepDecodeEval, hdt, hst, hri]
    · have hp1' := bv32_getElem1_eq hp1
      rcases QuartzSimp.bv1_cases q.core.mem.prefetched_high_word with hph | hph
      · have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
            mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
            mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
            mc.mem_la_addr = pc32 &&& ~~~3#32 := by
          rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
          simp [hwb_np, hst, hval, hrd, hwr, hsec, hlmv, hdo, hbit1, hp1', hph,
            bv32_extract_hi30_app_lit]
        rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
        dsimp only [fsmFetchEval, stepMemIfEval]
        simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hrd,
          hwr, hsec, hlmv, hdt, hdo, hpc_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00,
          QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
          Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
          Bool.or_false,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        refine ⟨?_, ?_, by simp [stepDecodeEval], by simp [stepDecodeEval]⟩
        · exact FetchMemInv.fetching1 rfl rfl rfl rfl rfl rfl rfl (by simp [hp1'])
            (bv32_extract_align4_hi pc32) rfl (Or.inr rfl) (fun _ => hph)
        · rcases hri_cases with hri | hri <;> simp [fetchRank, stepDecodeEval, hdt, hst, hri]
      · have hbuf : q.core.mem.mem_16bit_buffer = bioFetchHalf cid shared pc32 := hphw hp1 hph
        have hcl0 : q.core.mem.clear_prefetched_high_word_q = 0#1 :=
          hcl.resolve_left (by rw [hph]; decide)
        have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
            mc.mem_la_use_prefetched_high_word = 1#1 ∧ mc.mem_done = 0#1 ∧
            mc.mem_la_write = 0#1 := by
          rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
          simp [hcl0, hwb_np, hst, hval, hrd, hwr, hsec, hdo, hbit1, hp1', hph
            ]
        rcases hmc with ⟨hc0, hc1, hc2, hc4, hc6⟩
        dsimp only [fsmFetchEval, stepMemIfEval]
        simp only [hc0, hc1, hc2, hc4, hc6, hcs, hbr, htrap, hnpc, hst, hval, hrd, hwr, hsec,
          hlmv, hdt, hdo, hpc_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00,
          QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
          Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
          Bool.or_false,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        refine ⟨?_, ?_, by simp [stepDecodeEval], by simp [stepDecodeEval]⟩
        · exact FetchMemInv.phwPending hp1 rfl rfl rfl rfl rfl rfl rfl rfl rfl hph rfl hbuf rfl
        · rcases hri_cases with hri | hri <;> simp [fetchRank, stepDecodeEval, hdt, hst, hri]

private theorem fetchMem_step_phwPending (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (heven : pc32.getLsbD 0 = false)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (h1 : pc32.getLsbD 1 = true)
    (hst : q.core.mem.mem_state = 1#2) (hval : q.core.mem.mem_valid = 0#1)
    (hins : q.core.mem.mem_instr = 1#1) (hri : q.core.mem.mem_do_rinst = 1#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (_hfw : q.core.mem.mem_la_firstword_reg = 1#1)
    (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hphw : q.core.mem.prefetched_high_word = 1#1)
    (hclr : q.core.mem.clear_prefetched_high_word_q = 0#1)
    (hbuf : q.core.mem.mem_16bit_buffer = bioFetchHalf cid shared pc32)
    (hdt : q.core.dec.decoder_trigger = 0#1) :
    FetchAdvancePost cid shared pc32 q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
    hpcpi', hdec', hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      pc32.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  have hpc_eq := bv32_even_hi_lo heven
  have hbit1 := bv32_bit1_extract pc32
  have h1' := bv32_getElem1_eq h1
  refine ⟨hpm', htr', hpv', htc', hto', ?_⟩
  simp only [hdt, beq_self_eq_true, ↓reduceIte]
  rw [hcs', hls', hlb', hnpc', hmem', hdec', hpcpi']
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem
    , next_pc_hi :=
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  by_cases h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2
  · have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = true := by simp [h32]
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
        mc.mem_la_use_prefetched_high_word = 1#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
        mc.mem_la_addr = (pc32 + 2#32) &&& ~~~3#32 := by
      rw [← hmc_def]; dsimp only [memCombEval]
      simp [hwb_np, hbr, hst, hval, hri, hrd, hwr, hsec, hlmv, hphw, hclr, hbuf,
        hbit1, h1', lo2_of_app_zero16, hbeq, bv2_eq_10, bv2_eq_13, bv2_ne_10,
        bv32_word_inc_lit heven h1]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
    dsimp only [fsmFetchEval, stepMemIfEval]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hins, hri,
      hrd, hwr, hsec, hlmv, hphw, hbuf, hdt, hpc_eq,
      bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
      QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.or_false, Bool.or_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    refine ⟨?_, ?_, by simp [stepDecodeEval], by simp [stepDecodeEval]⟩
    · exact FetchMemInv.fetching2 h1 h32 rfl rfl rfl rfl rfl rfl rfl
        (bv32_extract_align4_hi (pc32 + 2#32)) rfl (Or.inr rfl) rfl
    · simp [fetchRank, stepDecodeEval, hdt, hst, hsec]
  · have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = false :=
      beq_false_of_ne h32
    have hne : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 != 3#2) = true := by
      simp [bne, hbeq]
    have hlw : (0#16 ++ bioFetchHalf cid shared pc32 : BitVec 32) =
        picoLatchedWord cid shared pc32 := by
      dsimp only [picoLatchedWord]; simp [h1, hne]
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
        mc.mem_la_use_prefetched_high_word = 1#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
        mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
        mc.mem_rdata_latched = picoLatchedWord cid shared pc32 := by
      rw [← hmc_def]; dsimp only [memCombEval]
      simp [hwb_np, hbr, hst, hval, hri, hrd, hwr, hsec, hlmv, hphw, hclr, hbuf,
        hbit1, h1', lo2_of_app_zero16, hbeq, bv2_eq_10, bv2_eq_13, bv2_ne_10,
        ← hlw]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
    dsimp only [fsmFetchEval, stepMemIfEval]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hri,
      hrd, hsec, hlmv, hbuf, hdt, hpc_eq,
      bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
      QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.or_false, Bool.or_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine FetchMemInv.prefetchedStage1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
      · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inl rfl)
      · exact stepDecodeEval_stage1_agrees _ rfl rfl
      · exact phwInvNext_of_compressed_unaligned cid shared heven h1 h32 _ (Or.inr rfl)
    · simp [fetchRank, stepDecodeEval, hdt, hst, hsec]
    · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]
    · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]

private theorem fetchMem_step_fetching1 (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (heven : pc32.getLsbD 0 = false)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hst : q.core.mem.mem_state = 1#2) (hval : q.core.mem.mem_valid = 1#1)
    (hins : q.core.mem.mem_instr = 1#1) (hri : q.core.mem.mem_do_rinst = 1#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1)
    (hfw : q.core.mem.mem_la_firstword_reg = BitVec.ofBool (pc32.getLsbD 1))
    (haddr : q.core.mem.mem_addr_hi = pc32.extractLsb' 2 30)
    (hdt : q.core.dec.decoder_trigger = 0#1) (hcl : PhwClean q.core.mem)
    (hnophw : pc32.getLsbD 1 = true → q.core.mem.prefetched_high_word = 0#1) :
    FetchAdvancePost cid shared pc32 q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
    hpcpi', hdec', hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      pc32.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  have hpc_eq := bv32_even_hi_lo heven
  have hbit1 := bv32_bit1_extract pc32
  have hrd_eq : (mkPicoCoreIn cid q shared env true).mem_rdata = bioReadWord32 cid shared pc32 := by
    dsimp only [mkPicoCoreIn]; rw [haddr, bioReadWord32_of_extract]
  refine ⟨hpm', htr', hpv', htc', hto', ?_⟩
  simp only [hdt, beq_self_eq_true, ↓reduceIte]
  rw [hcs', hls', hlb', hnpc', hmem', hdec', hpcpi']
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem
    , next_pc_hi :=
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  cases hp1 : pc32.getLsbD 1
  · have hp1' := bv32_getElem1_eq hp1
    have hlw : bioReadWord32 cid shared pc32 = picoLatchedWord cid shared pc32 := by
      dsimp only [picoLatchedWord]; simp [hp1', bioFetchWord32_of_aligned heven hp1]
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
        mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
        mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
        mc.mem_rdata_latched = picoLatchedWord cid shared pc32 := by
      rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
      rcases hcl with hcl0 | hcl0 <;>
        simp [hcl0, hwb_np, hst, hval, hri, hrd, hwr, hsec, hfw, hbit1, hp1', hrd_eq, hlw,
          bv2_eq_10, bv2_eq_13, bv2_ne_10, ite_self]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
    dsimp only [fsmFetchEval, stepMemIfEval]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hins, hri,
      hrd, hsec, hfw, hdt, hpc_eq, hrd_eq,
      bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
      QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.or_false, Bool.or_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine FetchMemInv.prefetchedStage1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
      · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inl rfl)
      · exact stepDecodeEval_stage1_agrees _ rfl rfl
      · by_cases h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2
        · exact phwInvNext_of_32_aligned cid shared heven hp1 h32 _ (Or.inr rfl)
        · have hlo2 : (bioReadWord32 cid shared pc32).extractLsb' 0 2 =
              (bioFetchHalf cid shared pc32).extractLsb' 0 2 := by
            dsimp only [bioFetchHalf]; rw [bioReadHalf_of_aligned hp1]
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have h16 : i < 16 := by omega
            simp [hi]
          have hne32 : ((bioReadWord32 cid shared pc32).extractLsb' 0 2 != 3#2) = true := by
            rw [hlo2]; simp [bne, beq_false_of_ne h32]
          exact phwInvNext_of_compressed_aligned cid shared heven hp1 h32 _ (by simp [hne32]) rfl
            (by simp [hne32])
    · simp [fetchRank, stepDecodeEval, hdt, hst, hsec]
    · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]
    · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]
  · have hp1' := bv32_getElem1_eq hp1
    have hph0 : q.core.mem.prefetched_high_word = 0#1 := hnophw hp1
    have hhi16 : (bioReadWord32 cid shared pc32).extractLsb' 16 16 =
        bioFetchHalf cid shared pc32 := (bioReadHalf_of_unaligned hp1).symm
    by_cases h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2
    · have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = true := by simp [h32]
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
          mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
          mc.mem_la_addr = (pc32 + 2#32) &&& ~~~3#32 := by
        rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
        simp [hwb_np, hst, hval, hri, hrd, hwr, hsec, hfw, hph0, hbit1, hp1', hrd_eq,
          hhi16, lo2_of_app_zero16, hbeq, bv2_eq_10, bv2_eq_13, bv2_ne_10, ite_self,
          bv32_word_inc_lit heven hp1]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
      dsimp only [fsmFetchEval, stepMemIfEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hins,
        hri, hrd, hwr, hfw, hdt, hpc_eq, hrd_eq, hhi16,
        bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
        Bool.false_and, Bool.and_false, Bool.and_true,
        Bool.or_false, Bool.or_true,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      refine ⟨?_, ?_, by simp [stepDecodeEval], by simp [stepDecodeEval]⟩
      · exact FetchMemInv.fetching2 hp1 h32 rfl rfl rfl rfl rfl rfl rfl
          (bv32_extract_align4_hi (pc32 + 2#32)) rfl (Or.inr rfl) rfl
      · simp [fetchRank, stepDecodeEval, hdt, hst, hsec]
    · have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = false :=
        beq_false_of_ne h32
      have hne : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 != 3#2) = true := by
        simp [bne, hbeq]
      have hlw : (0#16 ++ bioFetchHalf cid shared pc32 : BitVec 32) =
          picoLatchedWord cid shared pc32 := by
        dsimp only [picoLatchedWord]; simp [hp1', hne]
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
          mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
          mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
          mc.mem_rdata_latched = picoLatchedWord cid shared pc32 := by
        rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
        simp [hwb_np, hst, hval, hri, hrd, hwr, hsec, hfw, hph0, hbit1, hp1', hrd_eq,
          hhi16, lo2_of_app_zero16, hbeq, bv2_eq_10, bv2_eq_13, bv2_ne_10, ite_self,
          ← hlw]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
      dsimp only [fsmFetchEval, stepMemIfEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hins,
        hri, hrd, hsec, hfw, hdt, hpc_eq, hrd_eq,
        bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.or_false, Bool.or_true,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine FetchMemInv.prefetchedStage1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
        · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inl rfl)
        · exact stepDecodeEval_stage1_agrees _ rfl rfl
        · exact phwInvNext_of_compressed_unaligned cid shared heven hp1 h32 _ (Or.inr rfl)
      · simp [fetchRank, stepDecodeEval, hdt, hst, hsec]
      · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]
      · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]

private theorem fetchMem_step_fetching2 (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (heven : pc32.getLsbD 0 = false)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (h1 : pc32.getLsbD 1 = true)
    (h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2)
    (hst : q.core.mem.mem_state = 1#2) (hval : q.core.mem.mem_valid = 1#1)
    (hins : q.core.mem.mem_instr = 1#1) (hri : q.core.mem.mem_do_rinst = 1#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 1#1)
    (haddr : q.core.mem.mem_addr_hi = (pc32 + 2#32).extractLsb' 2 30)
    (hbuf : q.core.mem.mem_16bit_buffer = bioFetchHalf cid shared pc32)
    (hcl : PhwClean q.core.mem) (hdt : q.core.dec.decoder_trigger = 0#1) :
    FetchAdvancePost cid shared pc32 q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
    hpcpi', hdec', hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      pc32.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  have hpc_eq := bv32_even_hi_lo heven
  have hrd_eq : (mkPicoCoreIn cid q shared env true).mem_rdata =
      bioReadWord32 cid shared (pc32 + 2#32) := by
    dsimp only [mkPicoCoreIn]; rw [haddr, bioReadWord32_of_extract]
  have hlw : ((bioReadWord32 cid shared (pc32 + 2#32)).extractLsb' 0 16 ++
      bioFetchHalf cid shared pc32 : BitVec 32) =
      picoLatchedWord cid shared pc32 := by
    dsimp only [picoLatchedWord, bioFetchWord32]
    have hne : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 != 3#2) = false := by simp [h32]
    simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [bioReadHalf_add2_of_unaligned heven h1]; rfl
  refine ⟨hpm', htr', hpv', htc', hto', ?_⟩
  simp only [hdt, beq_self_eq_true, ↓reduceIte]
  rw [hcs', hls', hlb', hnpc', hmem', hdec', hpcpi']
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem
    , next_pc_hi :=
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
      mc.mem_rdata_latched = picoLatchedWord cid shared pc32 := by
    rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
    rcases hcl with hcl0 | hcl0 <;>
      simp [hcl0, hwb_np, hst, hval, hri, hrd, hwr, hsec, hbuf, hrd_eq, hlw,
        bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  dsimp only [fsmFetchEval, stepMemIfEval]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hins, hri,
    hrd, hsec, hdt, hpc_eq, hrd_eq,
    bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
    QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.or_false, Bool.or_true,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine FetchMemInv.prefetchedStage1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
    · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inl rfl)
    · exact stepDecodeEval_stage1_agrees _ rfl rfl
    · exact phwInvNext_of_32_unaligned cid shared heven h1 h32 _ rfl rfl rfl
  · simp [fetchRank, stepDecodeEval, hdt, hst, hsec]
  · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]
  · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]

private theorem fetchMem_step_prefetchedRaw (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (heven : pc32.getLsbD 0 = false)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (h1 : pc32.getLsbD 1 = false)
    (hst : q.core.mem.mem_state = 3#2) (hval : q.core.mem.mem_valid = 0#1)
    (hri : q.core.mem.mem_do_rinst = 1#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hrq : q.core.mem.mem_rdata_q = bioReadWord32 cid shared pc32)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared pc32 q.core.mem) :
    FetchAdvancePost cid shared pc32 q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
    hpcpi', hdec', hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      pc32.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  have hpc_eq := bv32_even_hi_lo heven
  have hbit1 := bv32_bit1_extract pc32
  have h1' := bv32_getElem1_eq h1
  have hlw : bioReadWord32 cid shared pc32 = picoLatchedWord cid shared pc32 := by
    dsimp only [picoLatchedWord]; simp [h1', bioFetchWord32_of_aligned heven h1]
  refine ⟨hpm', htr', hpv', htc', hto', ?_⟩
  simp only [hdt, beq_self_eq_true, ↓reduceIte]
  rw [hcs', hls', hlb', hnpc', hmem', hdec', hpcpi']
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem
    , next_pc_hi :=
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 1#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
      mc.mem_rdata_latched = picoLatchedWord cid shared pc32 := by
    rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
    rcases hcl with hcl0 | hcl0 <;>
      simp [hcl0, hwb_np, hst, hval, hri, hrd, hwr, hsec, hlmv, hrq, hbit1, h1', hlw,
        bv2_eq_30, bv2_ne_30]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  dsimp only [fsmFetchEval, stepMemIfEval]
  simp only [hc0, hc1, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hri,
    hsec, hlmv, hrq, hdt, hpc_eq, hlw,
    bv1_ofBool_f, bv1_ofBool_t, bv2_eq_30, bv2_eq_31, bv2_eq_32,
    QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.or_false, Bool.or_true,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine FetchMemInv.prefetchedStage1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
    · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inr rfl)
    · exact stepDecodeEval_stage1_agrees _ rfl rfl
    · exact ⟨⟨Or.inr rfl, hphw1⟩, fun h => let ⟨hp, _, hb⟩ := hphw2 h; ⟨hp, rfl, hb⟩⟩
  · simp [fetchRank, stepDecodeEval, hdt, hst]
  · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]
  · simp [stepDecodeEval, picoDecodeAll_eq_direct, picoDecodeDirect]

private theorem fetchMem_step_prefetchedStage1 (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (heven : pc32.getLsbD 0 = false)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hst : q.core.mem.mem_state = 0#2) (hval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = 0#1) (hri : q.core.mem.mem_do_rinst = 0#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 1#1) (hdpt : q.core.dec.decoder_pseudo_trigger = 0#1)
    (hrq : q.core.mem.mem_rdata_q = picoExpandRvc (picoLatchedWord cid shared pc32))
    (hs1 : DecStage1Agrees q.core.dec (picoLatchedWord cid shared pc32))
    (hphw : PhwInvNext cid shared pc32 q.core.mem) :
    FetchAdvancePost cid shared pc32 q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', hpc', hnpc', hlrd', hlcm',
    hpcpi', hdec', hmem'⟩
  have hpc_eq := bv32_even_hi_lo heven
  have hlsa' : (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1.core.exec.latched_stalu =
      0#1 := by
    dsimp only [picoRv32EvalStep]; rw [stepCpuFsmEval_fetch_eq _ rfl hcs hpv hptc]
  refine ⟨hpm', htr', hpv', htc', hto', ?_⟩
  simp only [hdt]
  rw [hcs', hls', hlsa', hlb', hpc', hnpc', hlrd', hlcm', hmem', hdec', hpcpi']
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem
    , next_pc_hi :=
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
      mc.mem_rdata_latched = q.core.mem.mem_rdata_q := by
    rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
    rcases hcl with hcl0 | hcl0 <;>
      simp [hcl0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  dsimp only [fsmFetchEval, stepMemIfEval]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hpr, hri,
    hrd, hwr, hsec, hlmv, hdt, hpc_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00,
    QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
    Bool.or_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, true_and]
  rcases QuartzSimp.bv1_cases q.core.dec.flow.instr_jal with hjal | hjal
  · simp only [hjal, QuartzSimp.bv1_zero_ne_zero, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, bv1_ofBool_f, true_and]
    have hs2 := stepDecodeEval_stage2_agrees
      { resetn := 1#1, dec := q.core.dec, pcpi_insn := q.core.exec.pcpi_insn
      , mem_rdata_q := q.core.mem.mem_rdata_q
      , mem_rdata_latched := q.core.mem.mem_rdata_q
      , mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }
      (picoLatchedWord cid shared pc32) rfl rfl hdt hdpt hs1 hrq
    refine ⟨by simp [stepDecodeEval, hjal], hs2.1, hs2.2, rfl, by simp [stepDecodeEval], ?_⟩
    exact ⟨⟨Or.inr rfl, hphw1⟩, fun hp1' => by
      obtain ⟨hph0, _, hbuf0⟩ := hphw2 hp1'; exact ⟨hph0, rfl, hbuf0⟩⟩
  · simp only [hjal, QuartzSimp.bv1_one_ne_zero, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, bv1_ofBool_t, true_and]
    exact ⟨by simp, by simp [stepDecodeEval], by simp [stepDecodeEval]⟩

private theorem fetchMem_step_prefetchedStage2 (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (heven : pc32.getLsbD 0 = false)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hst : q.core.mem.mem_state = 0#2) (hval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = 0#1) (hri : q.core.mem.mem_do_rinst = 0#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 1#1) (hdpt : q.core.dec.decoder_pseudo_trigger = 1#1)
    (hall : DecAllAgrees q.core.dec (picoLatchedWord cid shared pc32))
    (hpcpi : q.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid shared pc32))
    (hphw : PhwInvNext cid shared pc32 q.core.mem) :
    FetchAdvancePost cid shared pc32 q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', hpc', hnpc', hlrd', hlcm',
    hpcpi', hdec', hmem'⟩
  have hpc_eq := bv32_even_hi_lo heven
  have hlsa' : (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1.core.exec.latched_stalu =
      0#1 := by
    dsimp only [picoRv32EvalStep]; rw [stepCpuFsmEval_fetch_eq _ rfl hcs hpv hptc]
  refine ⟨hpm', htr', hpv', htc', hto', ?_⟩
  simp only [hdt]
  rw [hcs', hls', hlsa', hlb', hpc', hnpc', hlrd', hlcm', hmem', hdec', hpcpi']
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem
    , next_pc_hi :=
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
      mc.mem_rdata_latched = q.core.mem.mem_rdata_q := by
    rw [← hmc_def]; dsimp only [memCombEval]; rw [hbr]
    rcases hcl with hcl0 | hcl0 <;>
      simp [hcl0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  dsimp only [fsmFetchEval, stepMemIfEval]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcs, hbr, htrap, hnpc, hst, hval, hpr, hri,
    hrd, hwr, hsec, hlmv, hdt, hpc_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00,
    QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
    Bool.or_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, true_and]
  rcases QuartzSimp.bv1_cases q.core.dec.flow.instr_jal with hjal | hjal
  · simp only [hjal, QuartzSimp.bv1_zero_ne_zero, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, bv1_ofBool_f, true_and]
    have hd := stepDecodeEval_derived_agrees
      { resetn := 1#1, dec := q.core.dec, pcpi_insn := q.core.exec.pcpi_insn
      , mem_rdata_q := q.core.mem.mem_rdata_q
      , mem_rdata_latched := q.core.mem.mem_rdata_q
      , mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }
      (picoLatchedWord cid shared pc32) rfl rfl (Or.inr hdpt) hall.toStage2
    refine ⟨by simp [stepDecodeEval, hjal], hd.1.toStage2, hd.2.trans hpcpi,
      rfl, by simp [stepDecodeEval], ?_⟩
    exact ⟨⟨Or.inr rfl, hphw1⟩, fun hp1' => by
      obtain ⟨hph0, _, hbuf0⟩ := hphw2 hp1'; exact ⟨hph0, rfl, hbuf0⟩⟩
  · simp only [hjal, QuartzSimp.bv1_one_ne_zero, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, bv1_ofBool_t, true_and]
    exact ⟨by simp, by simp [stepDecodeEval], by simp [stepDecodeEval]⟩

/-- Core single-cycle advance of the 7-node `FetchMemInv` DAG during an un-stalled `cpuStateFetch`
cycle (`latched_branch = 0#1`, `memReady = true`). -/
theorem fetchMem_advance_one (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (pc32 : BitVec 32)
    (heven : pc32.getLsbD 0 = false)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2)
    (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hfmi : FetchMemInv cid shared pc32 q.core.mem q.core.dec q.core.exec.pcpi_insn) :
    FetchAdvancePost cid shared pc32 q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
  cases hfmi with
  | idle hst hval hrd hwr hsec hlmv hdt hphw =>
    exact fetchMem_step_idle cid q shared env pc32 heven hcs hbr htrap hnpc hpmul hpv hptc
      hst hval hrd hwr hsec hlmv hdt hphw
  | phwPending h1 hst hval hins hri hrd hwr hsec hfw hlmv hphw hclr hbuf hdt =>
    exact fetchMem_step_phwPending cid q shared env pc32 heven hcs hbr htrap hnpc hpmul hpv hptc
      h1 hst hval hins hri hrd hwr hsec hfw hlmv hphw hclr hbuf hdt
  | fetching1 hst hval hins hri hrd hwr hsec hfw haddr hdt hcl hnophw =>
    exact fetchMem_step_fetching1 cid q shared env pc32 heven hcs hbr htrap hnpc hpmul hpv hptc
      hst hval hins hri hrd hwr hsec hfw haddr hdt hcl hnophw
  | fetching2 h1 h32 hst hval hins hri hrd hwr hsec haddr hbuf hcl hdt =>
    exact fetchMem_step_fetching2 cid q shared env pc32 heven hcs hbr htrap hnpc hpmul hpv hptc
      h1 h32 hst hval hins hri hrd hwr hsec haddr hbuf hcl hdt
  | prefetchedRaw h1 hst hval hri hrd hwr hsec hlmv hrq hdt hphw =>
    exact fetchMem_step_prefetchedRaw cid q shared env pc32 heven hcs hbr htrap hnpc hpmul hpv hptc
      h1 hst hval hri hrd hwr hsec hlmv hrq hdt hphw
  | prefetchedStage1 hst hval hpr hri hrd hwr hsec hlmv hdt hdpt hrq hs1 hphw =>
    exact fetchMem_step_prefetchedStage1 cid q shared env pc32 heven hcs hbr htrap hnpc hpmul hpv
      hptc hst hval hpr hri hrd hwr hsec hlmv hdt hdpt hrq hs1 hphw
  | prefetchedStage2 hst hval hpr hri hrd hwr hsec hlmv hdt hdpt hall hpcpi hphw =>
    exact fetchMem_step_prefetchedStage2 cid q shared env pc32 heven hcs hbr htrap hnpc hpmul hpv
      hptc hst hval hpr hri hrd hwr hsec hlmv hdt hdpt hall hpcpi hphw

/-! ## 3. `fetchWait_to_ready` (1–5 Cycles From `fetchWait` to `readyLdRs1` / `readyJal`) -/

theorem fetchAdvancePost_to_cleanBoundary (cid : CoreId) (q q' : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (hregs : absBioRegs q'.cpuregs.regs = core.regs)
    (hgm : q'.cpuregs.gpio_mask = core.gpioMask)
    (hem : q'.cpuregs.event_mask = core.eventMask)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hnqrPc : NoQuantaRdAt cid shared (core.pc &&& ~~~1#32))
    (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
      q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hpost : FetchAdvancePost cid shared (core.pc &&& ~~~1#32) q q') :
    (q.core.dec.decoder_trigger = 0#1 ∧
      CleanBoundary cid q' core shared ∧
      fetchRank q'.core.mem q'.core.dec < fetchRank q.core.mem q.core.dec ∧
      q'.core.exec.cpu_state = cpuStateFetch ∧
      q'.core.exec.latched_store = 0#1 ∧
      q'.core.exec.latched_branch = 0#1 ∧
      q'.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 ∧
      FetchMemInv cid shared (core.pc &&& ~~~1#32)
        q'.core.mem q'.core.dec q'.core.exec.pcpi_insn ∧
      FetchNoQuantaRd q'.core.dec ∧
      RegsAndMulInv q' core) ∨
    (q.core.dec.decoder_trigger = 1#1 ∧
      (CleanBoundary cid q' core shared ∧
        (q'.core.exec.cpu_state = cpuStateLdRs1 ∨
         (q'.core.exec.cpu_state = cpuStateFetch ∧ q'.core.exec.latched_branch = 1#1)))) := by
  let pc32 := core.pc &&& ~~~1#32
  have heven : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
  rcases hpost with ⟨hpm', htr', hpv', htc', hto', hrest⟩
  have hrm' : RegsAndMulInv q' core := ⟨hregs, hgm, hem, hpm', htr', hpv', htc', hto'⟩
  rcases QuartzSimp.bv1_cases q.core.dec.decoder_trigger with hdt | hdt
  · simp only [hdt, beq_self_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨hcs', hls', hlb', hnpc', hfmi', hrk, hrs1', hrs2'⟩
    have hnqr' : FetchNoQuantaRd q'.core.dec := by
      rcases QuartzSimp.bv1_cases q'.core.dec.decoder_trigger with hdt' | hdt'
      · simp only [hdt', beq_self_eq_true, ↓reduceIte] at hrs1' hrs2'
        exact ⟨by rw [hrs1']; exact hnqr.1, by rw [hrs2']; exact hnqr.2⟩
      · simp only [hdt'] at hrs1' hrs2'
        exact ⟨by rw [hrs1']; exact hnqrPc.1, by rw [hrs2']; exact hnqrPc.2⟩
    exact Or.inl ⟨hdt, .fetchWait hrm' hcs' hls' hlb' hnpc' hfmi' hnqr',
      hrk, hcs', hls', hlb', hnpc', hfmi', hnqr', hrm'⟩
  · simp only [hdt] at hrest
    have hs1 : DecStage1Agrees q.core.dec (picoLatchedWord cid shared pc32) := by
      cases hfmi with
      | prefetchedStage1 _ _ _ _ _ _ _ _ _ _ _ hs1 _ => exact hs1
      | prefetchedStage2 _ _ _ _ _ _ _ _ _ _ hall _ _ => exact decStage1_of_all hall
      | idle _ _ _ _ _ _ hdt0 _ => exact absurd (hdt0.symm.trans hdt) (by decide)
      | phwPending _ _ _ _ _ _ _ _ _ _ _ _ _ hdt0 => exact absurd (hdt0.symm.trans hdt) (by decide)
      | fetching1 _ _ _ _ _ _ _ _ _ hdt0 _ _ => exact absurd (hdt0.symm.trans hdt) (by decide)
      | fetching2 _ _ _ _ _ _ _ _ _ _ _ _ hdt0 => exact absurd (hdt0.symm.trans hdt) (by decide)
      | prefetchedRaw _ _ _ _ _ _ _ _ _ hdt0 _ => exact absurd (hdt0.symm.trans hdt) (by decide)
    rcases QuartzSimp.bv1_cases q.core.dec.flow.instr_jal with hjal | hjal
    · simp only [hjal, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte] at hrest
      rcases hrest with ⟨hcs', hls', hlsa', hlb', hpc', hnpc', hlrd', hlcm', hnoj', hs2', hpcpi',
        hmst', hmval', hpr', hri', hmrd', hmwr', hsec', hlmv', hdt', hphw'⟩
      have hcb : CleanBoundary cid q' core shared := by
        have hcm_eq : q'.core.dec.compressed_instr = q.core.dec.compressed_instr := by
          rcases hs2' with ⟨_, _, _, _, _, hci2, _⟩
          rcases hs1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hci1⟩
          rw [hci2, hci1]; rfl
        have hrd_eq : q'.core.dec.decoded_rd = q.core.dec.decoded_rd := by
          rcases hs2' with ⟨hrd2, _⟩
          rcases hs1 with ⟨_, _, _, _, _, _, _, _, _, _, hrd1, _⟩
          rw [hrd2, hrd1]; rfl
        have hjalr_eq : q'.core.dec.flow.instr_jalr = q.core.dec.flow.instr_jalr := by
          rcases hs2' with ⟨_, _, _, _, _, _, hfl2, _⟩
          rcases hs1 with ⟨_, _, _, hjalr1, _⟩
          rw [hfl2, hjalr1]; rfl
        exact .readyLdRs1 hrm' hcs' hls' hlsa' hlb' hpc' (by rw [hcm_eq]; exact hnpc')
          (by rw [hrd_eq]; exact hlrd') (by rw [hcm_eq]; exact hlcm') hnoj' hs2' hpcpi'
          hmst' hmval' (by rw [hjalr_eq]; exact hpr') hri' hmrd' hmwr' hsec' hlmv' hdt' hphw'
      exact Or.inr ⟨hdt, hcb, Or.inl hcs'⟩
    · simp only [hjal, QuartzSimp.bv1_one_ne_zero, ↓reduceIte] at hrest
      rcases hrest with ⟨hcs', hls', hlb', hpc', hnpc', hlrd', hlcm',
        hmst', hmval', hri', hpr', hmrd', hmwr', hsec', hlmv', hdt', hrs1', hrs2'⟩
      obtain ⟨d, rd, imm64, hdec, hop, hrd_eq, hsz_eq, himm_eq⟩ :=
        bioDecode_of_instr_jal cid shared pc32 q.core.dec hs1 hjal
      have hnqr' : FetchNoQuantaRd q'.core.dec :=
        ⟨by rw [hrs1']; exact hnqr.1, by rw [hrs2']; exact hnqr.2⟩
      have hlink : (((q'.core.exec.reg_pc_hi ++ 0#1).cast (by decide) : BitVec 32) +
          (if q'.core.exec.latched_compr != 0#1 then 2#32 else 4#32)) =
          (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32 := by
        rw [hpc', bv32_even_hi_lo heven, hlcm', hsz_eq]
        have hsz_even : (BitVec.ofNat 32 d.size).getLsbD 0 = false := by
          rw [← hsz_eq]
          cases (q.core.dec.compressed_instr != 0#1) <;> decide
        exact (bv32_even_mask_eq (bv32_even_add_even_lsb0 heven hsz_even)).symm
      have hjal_even : (pc32 + imm64.toBitVec.setWidth 32).getLsbD 0 = false := by
        rw [← himm_eq]
        exact bv32_even_add_even_lsb0 heven (bv32_hi0_lsb0 _)
      have hnpc_eq : q'.core.exec.reg_next_pc_hi =
          ((pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32).extractLsb' 1 31 := by
        rw [hnpc', himm_eq, bv32_even_mask_eq hjal_even]
      have hwb : FetchWbState cid shared q' rd
          ((pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32)
          ((pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32) :=
        .jal hls' hlb' (hlrd'.trans hrd_eq) hlink hnpc_eq (bv32_mask_even_lsb0 _)
          hmst' hmval' hri' hpr' hmrd' hmwr' hsec' hlmv' hdt'
      exact Or.inr ⟨hdt, .readyJal hrm' hcs' hlb' hnqr' hdec hop hwb, Or.inr ⟨hcs', hlb'⟩⟩

theorem fetchWait_step_no_shared (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32) (memReady : Bool)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hfmi : FetchMemInv cid shared pc32 q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hnqr : FetchNoQuantaRd q.core.dec) :
    stepPicoCore cid q shared env memReady =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env memReady)).1, shared) ∧
    (picoRv32EvalStep q (mkPicoCoreIn cid q shared env memReady)).1.cpuregs = q.cpuregs := by
  let inp := mkPicoCoreIn cid q shared env memReady
  let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
  let regsIn : PicoRegsBioIn :=
    { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  have hwen0 : regsIn.wen = 0#1 := by dsimp only [regsIn, wb, wbCombEval]; rw [hst, hbr]; simp
  have hren1 : regsIn.ren1 = 0#1 := by dsimp only [regsIn, wb, wbCombEval]; rw [hcs]; decide
  have hren2 : regsIn.ren2 = 0#1 := by
    dsimp only [regsIn, wb, wbCombEval]; rw [hcs]; simp [cpuStateFetch, cpuStateLdRs1]
  have hra1 : regsIn.raddr1 ≠ 20#6 := bv6_ne20_of_bv5_ne20 hnqr.1
  have hra2 : regsIn.raddr2 ≠ 20#6 := bv6_ne20_of_bv5_ne20 hnqr.2
  have hzero := hwCoreStall_wen_zero_ren_zero q.cpuregs regsIn hwen0 hren1 hren2 hra1 hra2
  have hstF : hwCoreStall shared env (picoRv32EvalStep q inp).2 = false := by
    rw [hwCoreStall_of_evalStep]
    dsimp only [hwWriteStall]
    rw [hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2]
    simp
  have hmv : ((picoRv32EvalStep q inp).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q inp).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && memReady) = false :=
    fetchMemInv_no_data_write hfmi memReady
  constructor
  · rw [stepPicoCore_eq_eval]
    change (if hwCoreStall shared env (picoRv32EvalStep q inp).2 = true then q
      else (picoRv32EvalStep q inp).1,
      applyHwOutToShared cid shared (picoRv32EvalStep q inp).2
        (hwCoreStall shared env (picoRv32EvalStep q inp).2) memReady) = _
    rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ memReady hmv]
    have hrd0 : (picoRv32EvalStep q inp).2.regfifo_rd = 0#4 := hzero.1
    rw [hrd0, popMaskedFifos_zero, applyHwWriteOutputsFromCore_eq_regsOut]
    exact congrArg (Prod.mk _) (applyHwWriteOutputs_wen_zero shared q.cpuregs regsIn hwen0)
  · exact picoRegsBioEvalNext_wen_zero q.cpuregs regsIn rfl hwen0

/-- Every `CleanBoundary.fetchWait` state advances in `1 ≤ k ≤ 5` cycles of `runPicoCore`
(with zero shared-state change) to either `CleanBoundary.readyLdRs1` or
`CleanBoundary.readyJal`. -/
theorem fetchWait_to_ready (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
      q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hnqrPc : NoQuantaRdAt cid shared (core.pc &&& ~~~1#32)) :
    ∃ k : Nat, ∃ q' : PicoRv32State,
      0 < k ∧
      runPicoCore cid q shared env k = (q', shared) ∧
      CleanBoundary cid q' core shared ∧
      (q'.core.exec.cpu_state = cpuStateLdRs1 ∨
        (q'.core.exec.cpu_state = cpuStateFetch ∧ q'.core.exec.latched_branch = 1#1)) := by
  suffices h : ∀ bound : Nat, ∀ q : PicoRv32State,
      fetchRank q.core.mem q.core.dec ≤ bound →
      RegsAndMulInv q core →
      q.core.exec.cpu_state = cpuStateFetch →
      q.core.exec.latched_store = 0#1 →
      q.core.exec.latched_branch = 0#1 →
      q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 →
      FetchMemInv cid shared (core.pc &&& ~~~1#32) q.core.mem q.core.dec q.core.exec.pcpi_insn →
      FetchNoQuantaRd q.core.dec →
      ∃ k : Nat, ∃ q' : PicoRv32State,
        0 < k ∧
        runPicoCore cid q shared env k = (q', shared) ∧
        CleanBoundary cid q' core shared ∧
        (q'.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q'.core.exec.cpu_state = cpuStateFetch ∧ q'.core.exec.latched_branch = 1#1)) from
    h (fetchRank q.core.mem q.core.dec) q (Nat.le_refl _) hrm hcs hst hbr hnpc hfmi hnqr
  intro bound
  induction bound with
  | zero =>
    intro q hrk hrm hcs hst hbr hnpc hfmi hnqr
    have ⟨hstep1, hregs'⟩ :=
      fetchWait_step_no_shared cid q shared env (core.pc &&& ~~~1#32) true hcs hst hbr hfmi hnqr
    have hadv := fetchMem_advance_one cid q shared env (core.pc &&& ~~~1#32)
      (bv32_mask_even_lsb0 core.pc) hcs hbr hrm.2.2.2.2.1 hnpc hrm.2.2.2.1
      hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hfmi
    have hcb := fetchAdvancePost_to_cleanBoundary cid q _ core shared
      (by rw [hregs']; exact hrm.1) (by rw [hregs']; exact hrm.2.1)
      (by rw [hregs']; exact hrm.2.2.1) hnqr hnqrPc hfmi hadv
    rcases hcb with ⟨_, _, hlt, _⟩ | ⟨_, hcb, hstate⟩
    · omega
    · exact ⟨1, _, by decide, by rw [runPicoCore_one, hstep1], hcb, hstate⟩
  | succ b ih =>
    intro q hrk hrm hcs hst hbr hnpc hfmi hnqr
    have ⟨hstep1, hregs'⟩ :=
      fetchWait_step_no_shared cid q shared env (core.pc &&& ~~~1#32) true hcs hst hbr hfmi hnqr
    have hadv := fetchMem_advance_one cid q shared env (core.pc &&& ~~~1#32)
      (bv32_mask_even_lsb0 core.pc) hcs hbr hrm.2.2.2.2.1 hnpc hrm.2.2.2.1
      hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hfmi
    have hcb := fetchAdvancePost_to_cleanBoundary cid q _ core shared
      (by rw [hregs']; exact hrm.1) (by rw [hregs']; exact hrm.2.1)
      (by rw [hregs']; exact hrm.2.2.1) hnqr hnqrPc hfmi hadv
    rcases hcb with ⟨_, _, hlt, hcs', hls', hlb', hnpc', hfmi', hnqr', hrm'⟩ | ⟨_, hcb, hstate⟩
    · obtain ⟨k, q'', hk, hrun, hcb'', hst''⟩ :=
        ih _ (by omega) hrm' hcs' hls' hlb' hnpc' hfmi' hnqr'
      refine ⟨k + 1, q'', by omega, ?_, hcb'', hst''⟩
      simp only [runPicoCore, hstep1]
      exact hrun
    · exact ⟨1, _, by decide, by rw [runPicoCore_one, hstep1], hcb, hstate⟩

/-! ## 4. Unified Writeback Commit / Stall Theorem (`fetchWb_commit` / `fetchWb_blocked_freeze`) -/

/-- Exact `wbCombEval` port values on any `FetchWbState` in `cpuStateFetch`. -/
theorem wbComb_of_fetchWbState (cid : CoreId) (shared : BioSharedState) (q : PicoRv32State)
    (rd : Reg) (wdata nextPc : BitVec 32)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hwb : FetchWbState cid shared q rd wdata nextPc) :
    let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
    wb.cpuregs_wen = BitVec.ofBool (rd != .x0) ∧
    wb.cpuregs_ren1 = 0#1 ∧
    wb.cpuregs_ren2 = 0#1 ∧
    wb.cpuregs_waddr = (0#1 ++ rd.toBitVec5).cast (by decide) ∧
    wb.cpuregs_wdata = wdata := by
  have hne0 : (rd.toBitVec5 != 0#5) = (rd != .x0) := by cases rd <;> decide
  cases hwb with
  | normal hst hbr hrd hval _ _ _ =>
    dsimp only [wbCombEval]
    rw [hcs, hst, hbr, hrd, hval]
    simp [cpuStateFetch, cpuStateLdRs1, hne0]
  | jal hst hbr hrd hval _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only [wbCombEval]
    rw [hcs, hst, hbr, hrd, hval]
    simp [cpuStateFetch, cpuStateLdRs1, hne0]
  | jalr hst hbr _ hrd hval _ _ _ _ _ _ _ _ _ _ =>
    dsimp only [wbCombEval]
    rw [hcs, hst, hbr, hrd, hval]
    simp [cpuStateFetch, cpuStateLdRs1, hne0]

/-- Exact stall equivalence on any `FetchWbState` in `cpuStateFetch`:
`hwCoreStall shared env out = (checkWriteBlock shared env rd).isSome`. -/
theorem fetchWb_stall_eq (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (memReady : Bool) (rd : Reg) (wdata nextPc : BitVec 32)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hwb : FetchWbState cid shared q rd wdata nextPc) :
    let out := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env memReady)).2
    hwCoreStall shared env out = (checkWriteBlock shared env rd).isSome ∧
    out.regfifo_rd = 0#4 := by
  let inp := mkPicoCoreIn cid q shared env memReady
  let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
  let regsIn : PicoRegsBioIn :=
    { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  have ⟨hwen, hr1, hr2, hwa, _⟩ := wbComb_of_fetchWbState cid shared q rd wdata nextPc hcs hwb
  have hra1 : regsIn.raddr1 ≠ 20#6 := bv6_ne20_of_bv5_ne20 hnqr.1
  have hra2 : regsIn.raddr2 ≠ 20#6 := bv6_ne20_of_bv5_ne20 hnqr.2
  have ⟨hfrd, hev⟩ := picoRegsBio_ren_zero_no_read_stall q.cpuregs regsIn hr1 hr2
  have hws := hwWriteStall_eq_checkWriteBlock shared env q.cpuregs regsIn rd hwen hwa hra1 hra2
  constructor
  · rw [hwCoreStall_of_evalStep]
    rw [hfrd, hev]
    simp only [BitVec.getLsbD_zero, Bool.false_and, Bool.false_or, Bool.or_false,
      QuartzSimp.bv1_zero_ne_zero]
    exact hws
  · exact hfrd

/-- When `checkWriteBlock shared env rd = some _`, any `FetchWbState` freezes `(q, shared)`
identically on every `aclk` cycle (for any `memReady`). -/
theorem fetchWb_blocked_freeze (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (memReady : Bool) (rd : Reg) (wdata nextPc : BitVec 32)
    {reason : BlockReason}
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hwb : FetchWbState cid shared q rd wdata nextPc)
    (hblk : checkWriteBlock shared env rd = some reason) :
    stepPicoCore cid q shared env memReady = (q, shared) := by
  have ⟨hst, hfrd⟩ := fetchWb_stall_eq cid q shared env memReady rd wdata nextPc hcs hnqr hwb
  rw [hblk] at hst
  exact stepPicoCore_stalled_freeze cid q shared env memReady hst
    (by rw [hfrd]; simp) (by rw [hfrd]; simp) (by rw [hfrd]; simp) (by rw [hfrd]; simp)

/-- **Master Writeback Commit Theorem (`fetchWb_commit`):**
When `checkWriteBlock shared env rd = none`, one cycle of `stepPicoCore ... true` from ANY
`FetchWbState` (`normal`, `jal`, or `jalr`) commits `applyDeviceWrite core shared rd wdata` and
lands directly in `CleanBoundary` at `nextPc`! -/
theorem fetchWb_commit (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (wdata nextPc : BitVec 32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hwb : FetchWbState cid shared q rd wdata nextPc)
    (hnqrNext : q.core.exec.latched_branch = 0#1 → NoQuantaRdAt cid shared nextPc)
    (hunblk : checkWriteBlock shared env rd = none) :
    let (core1, shared1) := applyDeviceWrite core shared rd wdata
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env true = (q', shared1) ∧
      CleanBoundary cid q' { core1 with pc := nextPc, pendingWb := none } shared1 := by
  let inp := mkPicoCoreIn cid q shared env true
  let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
  let regsIn : PicoRegsBioIn :=
    { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  have ⟨hwen, _, _, hwa, hwd⟩ := wbComb_of_fetchWbState cid shared q rd wdata nextPc hcs hwb
  have ⟨hst, hfrd⟩ := fetchWb_stall_eq cid q shared env true rd wdata nextPc hcs hnqr hwb
  rw [hunblk] at hst
  dsimp only [Option.isSome] at hst
  have hmem_no_w : ((picoRv32EvalStep q inp).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q inp).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && true) = false := by
    cases hwb with
    | normal _ _ _ _ _ _ hfmi => exact fetchMemInv_no_data_write hfmi true
    | jal _ _ _ _ _ _ _ hmval _ _ _ _ _ _ _ => dsimp only [picoRv32EvalStep]; simp [hmval]
    | jalr _ _ _ _ _ _ _ hmval _ _ _ _ _ _ _ => dsimp only [picoRv32EvalStep]; simp [hmval]
  have ⟨hregs', hgm', hem', hsh'⟩ := picoRegsBio_write_eq_applyDeviceWrite core shared q.cpuregs
    regsIn rd wdata hrm.1 hrm.2.1 hrm.2.2.1 rfl hwen hwa hwd
  have hstep : stepPicoCore cid q shared env true =
      ((picoRv32EvalStep q inp).1, (applyDeviceWrite core shared rd wdata).2) := by
    rw [stepPicoCore_eq_eval]
    change (if hwCoreStall shared env (picoRv32EvalStep q inp).2 = true then q
      else (picoRv32EvalStep q inp).1,
      applyHwOutToShared cid shared (picoRv32EvalStep q inp).2
        (hwCoreStall shared env (picoRv32EvalStep q inp).2) true) = _
    rw [hst]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ true hmem_no_w, hfrd,
      popMaskedFifos_zero, applyHwWriteOutputsFromCore_eq_regsOut]
    exact congrArg (Prod.mk _) hsh'
  let q' := (picoRv32EvalStep q inp).1
  refine ⟨q', hstep, ?_⟩
  have hmeq : InstrMemEqAt cid shared (applyDeviceWrite core shared rd wdata).2 nextPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_applyDeviceWrite cid core shared rd wdata a)
      nextPc
  cases hwb with
  | normal _ hbr _ _ hnpc heven hfmi =>
    have hpc_eq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq heven
    have hadv := fetchMem_advance_one cid q shared env nextPc heven hcs hbr hrm.2.2.2.2.1
      hnpc hrm.2.2.2.1 hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hfmi
    have hcb0 := fetchAdvancePost_to_cleanBoundary cid q q'
      { (applyDeviceWrite core shared rd wdata).1 with pc := nextPc, pendingWb := none } shared
      hregs' hgm' hem' hnqr (by dsimp only; rw [hpc_eq]; exact hnqrNext hbr)
      (by dsimp only; rw [hpc_eq]; exact hfmi) (by dsimp only; rw [hpc_eq]; exact hadv)
    have hcb1 : CleanBoundary cid q'
        { (applyDeviceWrite core shared rd wdata).1 with pc := nextPc, pendingWb := none }
        shared := by
      rcases hcb0 with ⟨_, hcb, _⟩ | ⟨_, hcb, _⟩ <;> exact hcb
    cases hcb1 with
    | fetchWait hrm1 hcs1 hls1 hlb1 hnpc1 hfmi1 hnqr1 =>
      exact .fetchWait hrm1 hcs1 hls1 hlb1 hnpc1
        (fetchMemInv_of_mem (by rw [hpc_eq]; exact hmeq) hfmi1) hnqr1
    | readyLdRs1 hrm1 hcs1 hls1 hlsa1 hlb1 hpc1 hnpc1 hrd1 hcm1 hnoj1 hs21 hpcpi1
        hmst1 hmval1 hpr1 hri1 hmrd1 hmwr1 hsec1 hlmv1 hdt1 hphw1 =>
      have hmeq' : InstrMemEqAt cid shared (applyDeviceWrite core shared rd wdata).2
          (nextPc &&& ~~~1#32) := by rw [hpc_eq]; exact hmeq
      have hlw := picoLatchedWord_eq_of_mem hmeq'
      rw [← hlw] at hs21 hpcpi1
      exact .readyLdRs1 hrm1 hcs1 hls1 hlsa1 hlb1 hpc1 hnpc1 hrd1 hcm1 hnoj1 hs21 hpcpi1
        hmst1 hmval1 hpr1 hri1 hmrd1 hmwr1 hsec1 hlmv1 hdt1 (phwInvNext_of_mem hmeq' hphw1)
    | readyJal hrm1 hcs1 hlb1 hnqr1 hdec1 hop1 hwb1 =>
      have hmeq' : InstrMemEqAt cid shared (applyDeviceWrite core shared rd wdata).2
          (nextPc &&& ~~~1#32) := by rw [hpc_eq]; exact hmeq
      rw [← bioFetchHalf_eq_of_mem hmeq'.1, ← bioFetchWord32_eq_of_mem hmeq'] at hdec1
      exact .readyJal hrm1 hcs1 hlb1 hnqr1 hdec1 hop1
        (fetchWbState_of_mem (instrMemEqAt_of_all cid
          (fun a => bioReadWord32_applyDeviceWrite cid core shared rd wdata a) _) hwb1)
    | stalledPureWb hrm1 hcs1 hnqr1 hdec1 href1 hpure1 hrd1 hdp1 hnpc1 hwb1 =>
      have hmeq' : InstrMemEqAt cid shared (applyDeviceWrite core shared rd wdata).2
          (nextPc &&& ~~~1#32) := by rw [hpc_eq]; exact hmeq
      rw [← bioFetchHalf_eq_of_mem hmeq'.1, ← bioFetchWord32_eq_of_mem hmeq'] at hdec1
      exact .stalledPureWb hrm1 hcs1 hnqr1 hdec1 href1 hpure1 hrd1 hdp1 hnpc1
        (fetchWbState_of_mem (instrMemEqAt_of_all cid
          (fun a => bioReadWord32_applyDeviceWrite cid core shared rd wdata a) _) hwb1)
  | jal hst1 hbr _ _ hnpc heven hmst hmval hri hpr hmrd hmwr hsec hlmv hdt =>
    have hpc_eq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq heven
    have hpc_lo : ((nextPc.extractLsb' 1 31 ++ 0#1).cast (by decide) : BitVec 32) = nextPc :=
      bv32_even_hi_lo heven
    have hbit1 := bv32_bit1_extract nextPc
    have hp := picoRv32EvalStep_fetch_proj cid q shared env true
      hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
    rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
      hpcpi', hdec', hmem'⟩
    have hwb_np :
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
        nextPc.extractLsb' 1 31 := by
      dsimp only [wbCombEval]; rw [hst1, hnpc]; simp
    let mc := memCombEval
      { resetn := 1#1, mem := q.core.mem, next_pc_hi := wb.next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := inp.mem_rdata }
    have hmc : mc.clear_prefetched_high_word = 1#1 ∧
        mc.mem_la_firstword = BitVec.ofBool (nextPc.getLsbD 1) ∧
        mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
        mc.mem_la_addr = nextPc &&& ~~~3#32 := by
      dsimp only [mc, memCombEval, wb]
      simp [hwb_np, hbr, hmst, hmval, hri, hpr, hmrd, hmwr, hsec, hlmv, hbit1,
        bv32_extract_hi30_app_lit]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
    dsimp only [mc, wb, inp] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
    refine .fetchWait ⟨hregs', hgm', hem', hpm', htr', hpv', htc', hto'⟩ ?_ hls' ?_ ?_ ?_ ?_
    · rw [hcs']; dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
    · rw [hlb']; dsimp only [fsmFetchEval]; rw [hdt]; rfl
    · rw [hnpc']; dsimp only [fsmFetchEval]; rw [hdt, hst1, hbr, hnpc, hpc_lo, hpc_eq]; rfl
    · rw [hmem', hdec', hpcpi']
      dsimp only [fsmFetchEval, stepMemIfEval, stepDecodeEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      simp only [hbr, hmst, hmval, hri,
        hpr, hmrd, hmwr, hsec, hlmv, hdt, hrm.2.2.2.2.1, hpc_eq,
        bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.or_false, Bool.or_true,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact FetchMemInv.fetching1 rfl rfl rfl rfl rfl rfl rfl rfl
        (bv32_extract_align4_hi nextPc) rfl (Or.inl rfl) (fun _ => rfl)
    · rw [hdec']
      dsimp only [FetchNoQuantaRd, stepDecodeEval]
      simp only [hc4, hri, bv1_ofBool_f, QuartzSimp.bv1_zero_ne_zero,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hnqr
  | jalr hst1 hbr hsa _ _ htgt hmst hmval hri hpr hmrd hmwr hsec hlmv hdt =>
    have heven : nextPc.getLsbD 0 = false := by rw [← htgt]; exact bv32_mask_even_lsb0 _
    have hpc_eq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq heven
    have hp := picoRv32EvalStep_fetch_proj cid q shared env true
      hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
    rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
      hpcpi', hdec', hmem'⟩
    let mc := memCombEval
      { resetn := 1#1, mem := q.core.mem, next_pc_hi := wb.next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := inp.mem_rdata }
    have hmc : mc.clear_prefetched_high_word = 1#1 ∧ mc.mem_la_firstword = 0#1 ∧
        mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
      dsimp only [mc, memCombEval, wb]
      simp [hbr, hmst, hmval, hri, hpr, hmrd, hmwr, hsec, hlmv]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
    dsimp only [mc, wb, inp] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
    refine .fetchWait ⟨hregs', hgm', hem', hpm', htr', hpv', htc', hto'⟩ ?_ hls' ?_ ?_ ?_ ?_
    · rw [hcs']; dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
    · rw [hlb']; dsimp only [fsmFetchEval]; rw [hdt]; rfl
    · rw [hnpc']; dsimp only [fsmFetchEval]
      have hmask : (0xfffffffe#32 : BitVec 32) = ~~~1#32 := by decide
      simp only [hdt, hst1, hbr, hsa, hmask, htgt, hpc_eq,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
        Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    · rw [hmem', hdec', hpcpi']
      dsimp only [fsmFetchEval, stepMemIfEval, stepDecodeEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      simp only [hbr, hmst, hmval, hri, hpr, hmrd,
        hmwr, hsec, hlmv, hdt, hrm.2.2.2.2.1,
        bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.or_false,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact FetchMemInv.idle rfl rfl rfl rfl rfl rfl rfl (phwInv_of_zero _ _ _ _ rfl)
    · rw [hdec']
      dsimp only [FetchNoQuantaRd, stepDecodeEval]
      simp only [hc4, hri, bv1_ofBool_f, QuartzSimp.bv1_zero_ne_zero,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hnqr

/-! ## 5. Read-Phase (`cpuStateLdRs1`) Stall Equivalence & Operand Bridge -/

private theorem firstEmptyFifo_isSome_iff (shared : BioSharedState) (mask : BitVec 4) :
    (firstEmptyFifo shared mask).isSome =
      ((mask.getLsbD 0 && !(shared.fifos.get ⟨0, by decide⟩).readable) ||
       (mask.getLsbD 1 && !(shared.fifos.get ⟨1, by decide⟩).readable) ||
       (mask.getLsbD 2 && !(shared.fifos.get ⟨2, by decide⟩).readable) ||
       (mask.getLsbD 3 && !(shared.fifos.get ⟨3, by decide⟩).readable)) := by
  dsimp only [firstEmptyFifo]
  cases (mask.getLsbD 0 && !(shared.fifos.get ⟨0, by decide⟩).readable) <;>
    cases (mask.getLsbD 1 && !(shared.fifos.get ⟨1, by decide⟩).readable) <;>
    cases (mask.getLsbD 2 && !(shared.fifos.get ⟨2, by decide⟩).readable) <;>
    cases (mask.getLsbD 3 && !(shared.fifos.get ⟨3, by decide⟩).readable) <;> rfl

private theorem readBioReg_lt16_eq_get (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {r : Reg} (hr : r.toNat < 16) :
    readBioReg cid core shared env r = core.regs.get r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem regFile_get_set_same_ge16 (rf : RegFile 32) {r : Reg} (hr : 16 ≤ r.toNat)
    (v : BitVec 32) : (rf.set r v).get r = v := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem regFile_get_set_ne (rf : RegFile 32) {r1 r2 : Reg} (hne : r1 ≠ r2)
    (v : BitVec 32) : (rf.set r1 v).get r2 = rf.get r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

theorem buildKrakenEvalRegs_get_raddr1 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (d : DecodedBioInstr) :
    (buildKrakenEvalRegs cid core shared env d).get d.raddr1 =
      readBioReg cid core shared env d.raddr1 := by
  dsimp only [buildKrakenEvalRegs]
  by_cases h12 : d.raddr1 = d.raddr2
  · rw [h12]
    by_cases h2 : d.raddr2.toNat ≥ 16
    · simp only [h2, ↓reduceIte]
      exact regFile_get_set_same_ge16 _ h2 _
    · simp only [h2, ↓reduceIte]
      have hlt : d.raddr2.toNat < 16 := by omega
      rw [BioRegs.toRegFile_get_lt16 _ hlt, readBioReg_lt16_eq_get cid core shared env hlt]
  · by_cases h2 : d.raddr2.toNat ≥ 16
    · simp only [h2, ↓reduceIte]
      rw [regFile_get_set_ne _ (Ne.symm h12)]
      by_cases h1 : d.raddr1.toNat ≥ 16
      · simp only [h1, ↓reduceIte]; exact regFile_get_set_same_ge16 _ h1 _
      · simp only [h1, ↓reduceIte]
        have hlt : d.raddr1.toNat < 16 := by omega
        rw [BioRegs.toRegFile_get_lt16 _ hlt, readBioReg_lt16_eq_get cid core shared env hlt]
    · simp only [h2, ↓reduceIte]
      by_cases h1 : d.raddr1.toNat ≥ 16
      · simp only [h1, ↓reduceIte]; exact regFile_get_set_same_ge16 _ h1 _
      · simp only [h1, ↓reduceIte]
        have hlt : d.raddr1.toNat < 16 := by omega
        rw [BioRegs.toRegFile_get_lt16 _ hlt, readBioReg_lt16_eq_get cid core shared env hlt]

theorem buildKrakenEvalRegs_get_raddr2 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (d : DecodedBioInstr) :
    (buildKrakenEvalRegs cid core shared env d).get d.raddr2 =
      readBioReg cid core shared env d.raddr2 := by
  dsimp only [buildKrakenEvalRegs]
  by_cases h2 : d.raddr2.toNat ≥ 16
  · simp only [h2, ↓reduceIte]
    exact regFile_get_set_same_ge16 _ h2 _
  · simp only [h2, ↓reduceIte]
    have hlt2 : d.raddr2.toNat < 16 := by omega
    by_cases h1 : d.raddr1.toNat ≥ 16
    · simp only [h1, ↓reduceIte]
      have hne : d.raddr1 ≠ d.raddr2 := fun he => by rw [he] at h1; omega
      rw [regFile_get_set_ne _ hne, BioRegs.toRegFile_get_lt16 _ hlt2,
        readBioReg_lt16_eq_get cid core shared env hlt2]
    · simp only [h1, ↓reduceIte]
      rw [BioRegs.toRegFile_get_lt16 _ hlt2, readBioReg_lt16_eq_get cid core shared env hlt2]

/-- Exact read-phase port values & stall equivalence in `cpuStateLdRs1` under `bioRefinableInstr`.
-/
theorem ldRs1_regs_and_stall (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (memReady : Bool)
    {d : DecodedBioInstr}
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true) :
    let inp := mkPicoCoreIn cid q shared env memReady
    let ev := picoRv32EvalStep q inp
    let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
    let evalRegs := buildKrakenEvalRegs cid core shared env d
    wb.cpuregs_wen = 0#1 ∧
    ev.2.regfifo_rd = bioFifoRdMask d ∧
    ev.2.regfifo_wr = 0#4 ∧
    ev.2.quanta_halt = 0#1 ∧
    hwCoreStall shared env ev.2 = (checkReadBlock core shared env d).isSome ∧
    (if q.core.dec.decoded_rs1 != 0#5 then
       (picoRegsBioEvalOut q.cpuregs
         { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
         , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
         , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
         , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
         , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
         , aggregated_events := inp.aggregated_events, core_id := inp.core_id
         , clk_count := inp.clk_count }).rdata1 else 0#32) = evalRegs.get d.raddr1 ∧
    (if q.core.dec.decoded_rs2 != 0#5 then
       (picoRegsBioEvalOut q.cpuregs
         { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
         , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
         , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
         , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
         , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
         , aggregated_events := inp.aggregated_events, core_id := inp.core_id
         , clk_count := inp.clk_count }).rdata2 else 0#32) = evalRegs.get d.raddr2 ∧
    ev.1.cpuregs = q.cpuregs := by
  let inp := mkPicoCoreIn cid q shared env memReady
  let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
  let regsIn : PicoRegsBioIn :=
    { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have hp := picoDecode_ports_eq w hbd
  rcases hp with ⟨_, _, hr1p, hr2p, hren1p, hren2p, _, _⟩
  have hren2_eq : picoRen2 q.core.dec = d.ren2 := (picoRen2_of_stage2 hs2).trans hren2p
  rcases hs2 with ⟨_, hrs1_2, hrs2_2, _, _, _, hfl2, _, _, _, _, _, _, _, _, _, _, _⟩
  have hdt0 : (picoDecAfterS2 w).decoder_trigger = 0#1 := rfl
  have hrs1_eq : q.core.dec.decoded_rs1 = d.raddr1.toBitVec5 := by
    have ha : (picoDecodeAll w).decoded_rs1 = (picoDecAfterS2 w).decoded_rs1 := by
      simp only [picoDecodeAll, stepDecodeEval, hdt0]; rfl
    rw [hrs1_2, ← ha, ← hr1p, reg_toBitVec5_ofBitVec5]
  have hrs2_eq : q.core.dec.decoded_rs2 = d.raddr2.toBitVec5 := by
    have ha : (picoDecodeAll w).decoded_rs2 = (picoDecAfterS2 w).decoded_rs2 := by
      simp only [picoDecodeAll, stepDecodeEval, hdt0]; rfl
    rw [hrs2_2, ← ha, ← hr2p, reg_toBitVec5_ofBitVec5]
  have hren1_true : d.ren1 = true := by
    have hjalAll : (picoDecodeAll w).flow.instr_jal = 0#1 := by
      have ha : (picoDecodeAll w).flow = (picoDecAfterS2 w).flow := by
        simp only [picoDecodeAll, stepDecodeEval, hdt0]; rfl
      rw [ha, ← hfl2, hnoj]
    rw [← hren1p, hjalAll]; rfl
  have hwen : regsIn.wen = 0#1 := by
    dsimp only [regsIn, wb, wbCombEval]; rw [hcs]; simp [cpuStateLdRs1, cpuStateFetch]
  have hren1 : regsIn.ren1 = BitVec.ofBool d.ren1 := by
    dsimp only [regsIn, wb, wbCombEval]; rw [hcs, hren1_true]; decide
  have hren2 : regsIn.ren2 = BitVec.ofBool d.ren2 := by
    dsimp only [regsIn, wb, wbCombEval, picoRen2] at hren2_eq ⊢
    rw [hcs, ← hren2_eq]
    simp [cpuStateLdRs1]
  have hra1 : regsIn.raddr1 = (0#1 ++ d.raddr1.toBitVec5).cast (by decide) := by
    dsimp only [regsIn, wb, wbCombEval]; rw [hrs1_eq]
  have hra2 : regsIn.raddr2 = (0#1 ++ d.raddr2.toBitVec5).cast (by decide) := by
    dsimp only [regsIn, wb, wbCombEval]; rw [hrs2_eq]
  have hnq : bioQuantaRd d = false := by
    dsimp only [bioRefinableInstr] at href
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at href
    exact href.1.1.1.1
  have hfrd := picoRegsBio_regfifo_rd_eq_bioFifoRdMask q.cpuregs regsIn d hra1 hra2 hren1 hren2
  have hev := picoRegsBio_stalling_for_event_eq_bioEvent core shared q.cpuregs regsIn d
    hrm.2.2.1 rfl hra1 hra2 hren1 hren2
  have hwr0 : (picoRegsBioEvalOut q.cpuregs regsIn).regfifo_wr = 0#4 := by
    dsimp only [picoRegsBioEvalOut]; rw [hwen]; simp
  have hqh0 : (picoRegsBioEvalOut q.cpuregs regsIn).quanta_halt = 0#1 := by
    dsimp only [picoRegsBioEvalOut]
    rw [hwen, hra1, hra2, picoRegsBio_quantaRd_eq_bioQuantaRd d, hnq]; rfl
  have hstall : hwCoreStall shared env (picoRv32EvalStep q inp).2 =
      (checkReadBlock core shared env d).isSome := by
    rw [hwCoreStall_of_evalStep]
    dsimp only [hwWriteStall, checkReadBlock]
    rw [hfrd, hwr0, hqh0, hev, hnq]
    simp only [BitVec.getLsbD_zero, Bool.false_and, Bool.or_false,
      QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    rw [← firstEmptyFifo_isSome_iff]
    cases firstEmptyFifo shared (bioFifoRdMask d) with
    | some _ => simp
    | none =>
      cases (bioEventRd d && (core.eventMask != 0#32) &&
        ((core.eventMask &&& shared.aggregatedEvents) == 0#32)) <;> rfl
  have hwire : RegsBioEnvWired cid shared env regsIn :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrd1_val : (if q.core.dec.decoded_rs1 != 0#5 then
      (picoRegsBioEvalOut q.cpuregs regsIn).rdata1 else 0#32) =
      (buildKrakenEvalRegs cid core shared env d).get d.raddr1 := by
    dsimp only [picoRegsBioEvalOut]
    rw [hra1, picoRegsBioLookup_eq_readBioReg cid core shared env q.cpuregs regsIn
      hrm.1 hrm.2.1 hrm.2.2.1 hwire d.raddr1, hrs1_eq,
      buildKrakenEvalRegs_get_raddr1 cid core shared env d]
    cases d.raddr1 <;> rfl
  have hrd2_val : (if q.core.dec.decoded_rs2 != 0#5 then
      (picoRegsBioEvalOut q.cpuregs regsIn).rdata2 else 0#32) =
      (buildKrakenEvalRegs cid core shared env d).get d.raddr2 := by
    dsimp only [picoRegsBioEvalOut]
    rw [hra2, picoRegsBioLookup_eq_readBioReg cid core shared env q.cpuregs regsIn
      hrm.1 hrm.2.1 hrm.2.2.1 hwire d.raddr2, hrs2_eq,
      buildKrakenEvalRegs_get_raddr2 cid core shared env d]
    cases d.raddr2 <;> rfl
  have hcpuregs' : (picoRv32EvalStep q inp).1.cpuregs = q.cpuregs :=
    picoRegsBioEvalNext_wen_zero q.cpuregs regsIn rfl hwen
  exact ⟨hwen, hfrd, hwr0, hqh0, hstall, hrd1_val, hrd2_val, hcpuregs'⟩

private theorem bv4_onehot_unique (m : BitVec 4)
    (h1h : m = 0#4 ∨ m = 1#4 ∨ m = 2#4 ∨ m = 4#4 ∨ m = 8#4)
    (k1 k2 : Fin 4) (h1 : m.getLsbD k1.val = true) (h2 : m.getLsbD k2.val = true) :
    k1 = k2 := by
  rcases h1h with rfl | rfl | rfl | rfl | rfl <;>
    (revert k1 k2 h1 h2; decide)

private theorem bioFifoRdMask_r2_none (d : DecodedBioInstr) (h2 : regToFifo? d.raddr2 = none) :
    bioFifoRdMask d =
      match d.raddr1 with
      | .x16 => if d.ren1 then 0b0001#4 else 0#4
      | .x17 => if d.ren1 then 0b0010#4 else 0#4
      | .x18 => if d.ren1 then 0b0100#4 else 0#4
      | .x19 => if d.ren1 then 0b1000#4 else 0#4
      | _ => 0#4 := by
  dsimp only [bioFifoRdMask]
  cases hr2 : d.raddr2 <;> rw [hr2] at h2 <;> first | exact absurd h2 (by decide) | rfl

private theorem bioFifoRdMask_r1_none (d : DecodedBioInstr) (h1 : regToFifo? d.raddr1 = none) :
    bioFifoRdMask d =
      match d.raddr2 with
      | .x16 => if d.ren2 then 0b0001#4 else 0#4
      | .x17 => if d.ren2 then 0b0010#4 else 0#4
      | .x18 => if d.ren2 then 0b0100#4 else 0#4
      | .x19 => if d.ren2 then 0b1000#4 else 0#4
      | _ => 0#4 := by
  rcases d with ⟨ins, sz, r1, r2, e1, e2, rd⟩
  dsimp only [regToFifo?] at h1
  have hm1 : bioFifoRdMask ⟨ins, sz, r1, r2, e1, e2, rd⟩ =
      bioFifoRdMask ⟨ins, sz, .x0, r2, e1, e2, rd⟩ := by
    cases r1 <;> first | exact absurd h1 (by decide) | rfl
  rw [hm1]
  dsimp only [bioFifoRdMask]
  cases r2 <;> cases e2 <;> simp

private theorem reg_fifo_five (r : Reg) :
    r = .x16 ∨ r = .x17 ∨ r = .x18 ∨ r = .x19 ∨ regToFifo? r = none := by
  cases r <;> simp [regToFifo?]

private theorem bioFifoRdMask_onehot (d : DecodedBioInstr)
    (hnodual : (match regToFifo? d.raddr1, regToFifo? d.raddr2 with
      | some f1, some f2 => !(d.ren1 && d.ren2 && f1 != f2)
      | _, _ => true) = true) :
    let m := bioFifoRdMask d
    m = 0#4 ∨ m = 1#4 ∨ m = 2#4 ∨ m = 4#4 ∨ m = 8#4 := by
  rcases reg_fifo_five d.raddr1 with h1 | h1 | h1 | h1 | h1
  · rcases reg_fifo_five d.raddr2 with h2 | h2 | h2 | h2 | h2
    · dsimp only [bioFifoRdMask]; rw [h1, h2]; cases d.ren1 <;> cases d.ren2 <;> decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · rw [bioFifoRdMask_r2_none d h2, h1]; cases d.ren1 <;> decide
  · rcases reg_fifo_five d.raddr2 with h2 | h2 | h2 | h2 | h2
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2]; cases d.ren1 <;> cases d.ren2 <;> decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · rw [bioFifoRdMask_r2_none d h2, h1]; cases d.ren1 <;> decide
  · rcases reg_fifo_five d.raddr2 with h2 | h2 | h2 | h2 | h2
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2]; cases d.ren1 <;> cases d.ren2 <;> decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · rw [bioFifoRdMask_r2_none d h2, h1]; cases d.ren1 <;> decide
  · rcases reg_fifo_five d.raddr2 with h2 | h2 | h2 | h2 | h2
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2] at hnodual ⊢
      cases he1 : d.ren1 <;> cases he2 : d.ren2 <;> rw [he1, he2] at hnodual <;>
        first | exact absurd hnodual (by decide) | decide
    · dsimp only [bioFifoRdMask]; rw [h1, h2]; cases d.ren1 <;> cases d.ren2 <;> decide
    · rw [bioFifoRdMask_r2_none d h2, h1]; cases d.ren1 <;> decide
  · rw [bioFifoRdMask_r1_none d h1]
    cases d.raddr2 <;> cases d.ren2 <;> decide

/-- Under `bioRefinableInstr`, when `checkReadBlock core shared env d = some _`, every bit set in
`bioFifoRdMask d` points to an empty FIFO (no silicon E9.2a/E9.2b drain!). -/
theorem bioFifoRdMask_all_empty_of_readBlock (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) (d : DecodedBioInstr)
    (href : bioRefinableInstr d = true)
    (hblk : (checkReadBlock core shared env d).isSome = true) :
    ∀ k : FifoId, (bioFifoRdMask d).getLsbD k.val = true →
      (shared.fifos.get k).readable = false := by
  dsimp only [bioRefinableInstr] at href
  simp only [Bool.and_eq_true] at href
  rcases href with ⟨⟨⟨⟨hnq', _⟩, _⟩, hnodual⟩, hnoev⟩
  have hnq : bioQuantaRd d = false := by simpa using hnq'
  dsimp only [checkReadBlock] at hblk
  rw [hnq] at hblk
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hblk
  have hone := bioFifoRdMask_onehot d hnodual
  cases hf : firstEmptyFifo shared (bioFifoRdMask d) with
  | some fid =>
    have hf_empty : (bioFifoRdMask d).getLsbD fid.val = true ∧
        (shared.fifos.get fid).readable = false := by
      dsimp only [firstEmptyFifo] at hf
      split at hf
      · rename_i h; cases hf; simp at h; exact ⟨h.1, h.2⟩
      · split at hf
        · rename_i h; cases hf; simp at h; exact ⟨h.1, h.2⟩
        · split at hf
          · rename_i h; cases hf; simp at h; exact ⟨h.1, h.2⟩
          · split at hf
            · rename_i h; cases hf; simp at h; exact ⟨h.1, h.2⟩
            · cases hf
    intro k hk
    have hkeq : k = fid := bv4_onehot_unique (bioFifoRdMask d) hone k fid hk hf_empty.1
    rw [hkeq]; exact hf_empty.2
  | none =>
    rw [hf] at hblk
    have hev_true : bioEventRd d = true := by
      revert hblk
      cases bioEventRd d <;> simp
    have hmask0 : bioFifoRdMask d = 0#4 := by
      rw [hev_true, Bool.and_true] at hnoev
      simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hnoev
      exact hnoev
    intro k hk
    rw [hmask0] at hk
    simp at hk

/-- Read-phase blocked stall freezes `(q, shared)` identically (zero FIFO drain under
`bioRefinableInstr`)! -/
theorem ldRs1_blocked_freeze (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (memReady : Bool)
    {d : DecodedBioInstr} {reason : BlockReason}
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hblk : checkReadBlock core shared env d = some reason) :
    stepPicoCore cid q shared env memReady = (q, shared) := by
  have ⟨_, hfrd, _, _, hst, _, _, _⟩ :=
    ldRs1_regs_and_stall cid q core shared env memReady hrm hcs hs2 hnoj hdec href
  rw [hblk] at hst
  have hemp := bioFifoRdMask_all_empty_of_readBlock core shared env d href (by rw [hblk]; rfl)
  exact stepPicoCore_stalled_freeze cid q shared env memReady hst
    (fun h => hemp ⟨0, by decide⟩ (by rw [← hfrd]; exact h))
    (fun h => hemp ⟨1, by decide⟩ (by rw [← hfrd]; exact h))
    (fun h => hemp ⟨2, by decide⟩ (by rw [← hfrd]; exact h))
    (fun h => hemp ⟨3, by decide⟩ (by rw [← hfrd]; exact h))

/-! ## 6. Arbitrary Bus Wait-State Stuttering (`memReady = false`) -/

/-- When waiting on an active instruction-fetch bus transaction (`fetching1` or `fetching2` with
`mem_valid = 1, mem_instr = 1`), any `memReady = false` cycle stutters cleanly, preserving
`CleanBoundary.fetchWait` and leaving `shared` untouched. -/
theorem stepPicoCore_wait_stutter (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
      q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hbus : q.core.mem.mem_valid = 1#1 ∧ q.core.mem.mem_instr = 1#1) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env false = (q', shared) ∧
      CleanBoundary cid q' core shared := by
  have ⟨hstep, hregs'⟩ :=
    fetchWait_step_no_shared cid q shared env (core.pc &&& ~~~1#32) false hcs hst hbr hfmi hnqr
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1
  have hp := picoRv32EvalStep_fetch_proj cid q shared env false
    hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
    hpcpi', hdec', hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      (core.pc &&& ~~~1#32).extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  have hpc_lo := bv32_even_hi_lo (bv32_mask_even_lsb0 core.pc)
  have hbit1 := bv32_bit1_extract (core.pc &&& ~~~1#32)
  refine ⟨q', hstep, ?_⟩
  cases hfmi with
  | idle _ hval _ _ _ _ _ _ => exact absurd (hval.symm.trans hbus.1) (by decide)
  | phwPending _ _ hval _ _ _ _ _ _ _ _ _ _ _ => exact absurd (hval.symm.trans hbus.1) (by decide)
  | prefetchedRaw _ _ hval _ _ _ _ _ _ _ _ => exact absurd (hval.symm.trans hbus.1) (by decide)
  | prefetchedStage1 _ hval _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd (hval.symm.trans hbus.1) (by decide)
  | prefetchedStage2 _ hval _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd (hval.symm.trans hbus.1) (by decide)
  | fetching1 hmst hval hins hri hrd hwr hsec hfw haddr hdt hcl hnophw =>
    have huse_false : ((core.pc &&& ~~~1#32).getLsbD 1 &&
        (q.core.mem.prefetched_high_word != 0#1)) = false := by
      cases hp1 : (core.pc &&& ~~~1#32).getLsbD 1
      · rfl
      · simp [hnophw hp1]
    have huse_false' : ((core.pc &&& ~~~1#32)[1] &&
        (q.core.mem.prefetched_high_word != 0#1)) = false := by
      rw [← BitVec.getLsbD_eq_getElem]; exact huse_false
    have hbit1_lit : (((core.pc &&& 4294967294#32).extractLsb' 1 31).extractLsb' 0 1 != 0#1) =
        (core.pc &&& 4294967294#32)[1] := by
      have h := bv32_bit1_extract (core.pc &&& ~~~1#32)
      simpa using h
    have huse_false_lit : (core.pc[1] && (q.core.mem.prefetched_high_word != 0#1)) = false := by
      simpa using huse_false'
    let mc := memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧
        mc.mem_la_firstword = BitVec.ofBool ((core.pc &&& ~~~1#32).getLsbD 1) ∧
        mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
      dsimp only [mc, memCombEval]; rw [hbr]
      rcases hcl with hcl0 | hcl0 <;>
        simp [hcl0, hwb_np, hmst, hval, hri, hrd, hwr, hsec, hfw, hbit1_lit, huse_false_lit,
          bv2_eq_10, bv2_eq_13, bv2_ne_10]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
    dsimp only [mc] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
    refine .fetchWait ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
        by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩ ?_ hls' ?_ ?_ ?_ ?_
    · rw [hcs']; dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
    · rw [hlb']; dsimp only [fsmFetchEval]; rw [hdt]; rfl
    · rw [hnpc']; dsimp only [fsmFetchEval]; rw [hdt, hbr, hnpc, hpc_lo]; rfl
    · rw [hmem', hdec', hpcpi']
      dsimp only [fsmFetchEval, stepMemIfEval, stepDecodeEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      simp only [hbr, hrm.2.2.2.2.1, hmst, hval,
        hins, hri, hrd, hwr, hsec, hfw, hdt,
        bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.or_false, Bool.or_true,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self]
      exact FetchMemInv.fetching1 rfl rfl rfl rfl rfl rfl rfl rfl haddr rfl (Or.inr rfl) hnophw
    · rw [hdec']
      dsimp only [FetchNoQuantaRd, stepDecodeEval]
      simp only [hc4]
      simp only [hri, bv1_ofBool_f, QuartzSimp.bv1_zero_ne_zero,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hnqr
  | fetching2 h1 h32 hmst hval hins hri hrd hwr hsec haddr hbuf hcl hdt =>
    let mc := memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
        mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
      dsimp only [mc, memCombEval]; rw [hbr]
      rcases hcl with hcl0 | hcl0 <;>
        simp [hcl0, hwb_np, hmst, hval, hri, hrd, hwr, hsec,
          bv2_eq_10, bv2_eq_13, bv2_ne_10]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
    dsimp only [mc] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
    refine .fetchWait ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
        by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩ ?_ hls' ?_ ?_ ?_ ?_
    · rw [hcs']; dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
    · rw [hlb']; dsimp only [fsmFetchEval]; rw [hdt]; rfl
    · rw [hnpc']; dsimp only [fsmFetchEval]; rw [hdt, hbr, hnpc, hpc_lo]; rfl
    · rw [hmem', hdec', hpcpi']
      dsimp only [fsmFetchEval, stepMemIfEval, stepDecodeEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      simp only [hbr, hrm.2.2.2.2.1, hmst, hval,
        hins, hri, hrd, hwr, hsec, hdt,
        bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
        Bool.false_and, Bool.and_false, Bool.and_true,
        Bool.or_false, Bool.or_true,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact FetchMemInv.fetching2 h1 h32 rfl rfl rfl rfl rfl rfl rfl haddr hbuf (Or.inr rfl) rfl
    · rw [hdec']
      dsimp only [FetchNoQuantaRd, stepDecodeEval]
      simp only [hc4]
      simp only [hri, bv1_ofBool_f, QuartzSimp.bv1_zero_ne_zero,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hnqr

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
