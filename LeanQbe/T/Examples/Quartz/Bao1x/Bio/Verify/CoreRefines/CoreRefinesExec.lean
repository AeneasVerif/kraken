/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesFetchWb

/-!
# M3 Shared Execution Helpers: `PrefetchActive`, `ld_rs1`/`exec` Step Lemmas & Writeback Dispatch
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesExec`)

Provides the shared non-fetch execution machinery reused across all instruction-class shards
(`AluRefines`, `BranchJumpRefines`, `MulRefines`, `MemRefines`):
1. `PrefetchActive`: exact 3-state invariant (`phwPending`, `fetching1`, `fetching2`) for an
   in-flight sequential instruction prefetch overlapping `exec`/`ldmem`/`stmem`.
2. `mem_prefetch_launch` and `mem_prefetch_step`: O(1) `memCombEval` + `stepMemIfEval` proofs
   for launching and advancing sequential prefetch without duplicating case-splits per opcode.
3. `nonFetchLdRs1_no_stall`, `ldRs1_step_core_unblocked`, `picoRv32EvalStep_{ldRs1,exec}_proj`.
4. `writeback_dispatch`: unified `stepCore` writeback dispatch handling `d.rd = none`, unblocked
   `d.rd = some rd` (`fetchWb_commit`), blocked volatile/side-effecting writeback (`pendingWb`),
   and blocked pure-read writeback (`CleanBoundary.stalledPureWb`).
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

/-! ## 1. BitVec, `bioRefinableInstr`, and Pure-Read Independence Helpers -/

private theorem bv32_bit1_extract (pc : BitVec 32) :
    ((pc.extractLsb' 1 31).extractLsb' 0 1 != 0#1) = pc.getLsbD 1 := by
  rw [extract_extract pc (by decide), QuartzSimp.bv1_extract_eq_ofBool,
    QuartzSimp.bv1_ofBool_ne_zero]

private theorem bv32_getElem1_eq {pc : BitVec 32} {b : Bool} (h : pc.getLsbD 1 = b) :
    pc[1] = b := by
  rw [← BitVec.getLsbD_eq_getElem]; exact h

private theorem bv32_extract_hi30_app_lit (pc : BitVec 32) :
    (BitVec.extractLsb' 1 30 (BitVec.extractLsb' 1 31 pc) ++ 0#2) = pc &&& ~~~3#32 := by
  have h := bv32_word_align_hi_eq pc
  have h0 : (0#1 : BitVec 1).setWidth 30 = 0#30 := rfl
  rw [h0, BitVec.add_zero, BitVec.cast_eq] at h
  exact h

private theorem bv32_word_inc_lit {pc : BitVec 32}
    (h0 : pc.getLsbD 0 = false) (h1 : pc.getLsbD 1 = true) :
    ((BitVec.extractLsb' 1 30 (BitVec.extractLsb' 1 31 pc) + 1#30) ++ 0#2) =
      (pc + 2#32) &&& ~~~3#32 := by
  have h := bv32_word_inc_eq_add2_align4 h0 h1
  have h1s : (1#1 : BitVec 1).setWidth 30 = 1#30 := rfl
  rw [h1s, BitVec.cast_eq] at h
  exact h

private theorem lo2_of_app_zero16 (lo16 : BitVec 16) :
    (0#16 ++ lo16 : BitVec 32).extractLsb' 0 2 = lo16.extractLsb' 0 2 :=
  extract_append_lt 0#16 lo16 (by decide)

theorem bv32_add_sz_even {pc32 : BitVec 32} {d : DecodedBioInstr} {w : BitVec 32}
    (heven : pc32.getLsbD 0 = false)
    (hbd : bioDecode (w.extractLsb' 0 16) w = some d) :
    (pc32 + BitVec.ofNat 32 d.size).getLsbD 0 = false := by
  have hp := picoDecode_ports_eq w hbd
  rcases hp with ⟨_, hsz, _, _, _, _, _, _⟩
  rw [hsz]
  cases ((picoDecodeAll w).compressed_instr != 0#1)
  · exact bv32_even_add4_lsb0 heven
  · exact bv32_even_add2_lsb0 heven

theorem nextPc_of_decStage2 {cid : CoreId} {shared : BioSharedState} {pc32 : BitVec 32}
    {dec : PicoDecState} {d : DecodedBioInstr}
    (hs2 : DecStage2Agrees dec (picoLatchedWord cid shared pc32))
    (hdec : bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) = some d) :
    (if dec.compressed_instr != 0#1 then (2#32 : BitVec 32) else 4#32) =
      BitVec.ofNat 32 d.size := by
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have hp := picoDecode_ports_eq w hbd
  rcases hp with ⟨_, hsz, _, _, _, _, _, _⟩
  have hci : dec.compressed_instr = (picoDecodeAll w).compressed_instr := by
    rw [hs2.2.2.2.2.2.1, picoDecodeAll_eq_direct]; rfl
  rw [hci, hsz]
  cases ((picoDecodeAll w).compressed_instr != 0#1) <;> rfl

theorem phwInv_of_phwInvNext {cid : CoreId} {shared : BioSharedState} {pc32 : BitVec 32}
    {m : PicoMemState} {d : DecodedBioInstr}
    (hphw : PhwInvNext cid shared pc32 m)
    (hdec : bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) = some d) :
    PhwInv cid shared (pc32 + BitVec.ofNat 32 d.size) m := by
  have hsz : d.size = if (bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2 then 4 else 2 := by
    dsimp only [bioDecode] at hdec
    cases h32 : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) <;> rw [h32] at hdec
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      cases hd : decode16 .RV32 (bioFetchHalf cid shared pc32) with
      | none => rw [hd] at hdec; cases hdec
      | some ins =>
        rw [hd] at hdec
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
        subst hdec; rfl
    · simp only [↓reduceIte] at hdec ⊢
      cases hd : decode32 .RV32 (bioFetchWord32 cid shared pc32) with
      | none => rw [hd] at hdec; cases hdec
      | some ins =>
        rw [hd] at hdec
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
        subst hdec; rfl
  rw [hsz]
  exact hphw.1

theorem phw_live_of_phwInvNext {cid : CoreId} {shared : BioSharedState} {pc32 : BitVec 32}
    {m : PicoMemState} {d : DecodedBioInstr}
    (hphw : PhwInvNext cid shared pc32 m)
    (hdec : bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) = some d)
    (h1 : (pc32 + BitVec.ofNat 32 d.size).getLsbD 1 = true) :
    m.prefetched_high_word = 1#1 ∧ m.clear_prefetched_high_word_q = 0#1 ∧
    m.mem_16bit_buffer = bioFetchHalf cid shared (pc32 + BitVec.ofNat 32 d.size) := by
  have hsz : d.size = if (bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2 then 4 else 2 := by
    dsimp only [bioDecode] at hdec
    cases h32 : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) <;> rw [h32] at hdec
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      cases hd : decode16 .RV32 (bioFetchHalf cid shared pc32) with
      | none => rw [hd] at hdec; cases hdec
      | some ins =>
        rw [hd] at hdec
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
        subst hdec; rfl
    · simp only [↓reduceIte] at hdec ⊢
      cases hd : decode32 .RV32 (bioFetchWord32 cid shared pc32) with
      | none => rw [hd] at hdec; cases hdec
      | some ins =>
        rw [hd] at hdec
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
        subst hdec; rfl
  rw [hsz] at h1 ⊢
  exact hphw.2 h1

theorem fetchNoQuantaRd_of_stage2 {cid : CoreId} {shared : BioSharedState} {pc32 : BitVec 32}
    {dec : PicoDecState} {d : DecodedBioInstr}
    (hs2 : DecStage2Agrees dec (picoLatchedWord cid shared pc32))
    (hdec : bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) = some d)
    (href : bioRefinableInstr d = true) :
    FetchNoQuantaRd dec := by
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have hnq := dec_raddr_ne_20_of_bioDecode hbd href
  have h1 : dec.decoded_rs1 = (picoDecodeAll w).decoded_rs1 := by
    rw [hs2.2.1, picoDecodeAll_eq_direct]; rfl
  have h2 : dec.decoded_rs2 = (picoDecodeAll w).decoded_rs2 := by
    rw [hs2.2.2.1, picoDecodeAll_eq_direct]; rfl
  exact ⟨by rw [h1]; exact hnq.1, by rw [h2]; exact hnq.2⟩

theorem bioFifoRdMask_zero_of_pure {d : DecodedBioInstr}
    (hpure : hasSideEffectOrVolatileRead d = false) :
    bioFifoRdMask d = 0#4 := by
  dsimp only [hasSideEffectOrVolatileRead] at hpure
  have hne : (bioFifoRdMask d != 0#4) = false := by
    revert hpure; cases (bioFifoRdMask d != 0#4) <;> simp
  exact of_decide_eq_true (by simpa [bne] using hne)

theorem bioEventRd_false_of_pure {d : DecodedBioInstr}
    (hpure : hasSideEffectOrVolatileRead d = false) :
    bioEventRd d = false := by
  dsimp only [hasSideEffectOrVolatileRead] at hpure
  revert hpure; cases bioEventRd d <;> simp

theorem readBioReg_eq_of_nonVolatile (cid : CoreId) (core : BioCoreState)
    (sh1 sh2 : BioSharedState) (env1 env2 : BioCoreEnv) {r : Reg}
    (hnv : isVolatileOrSideEffectReg r = false) :
    readBioReg cid core sh1 env1 r = readBioReg cid core sh2 env2 r := by
  cases r <;> first | exact absurd hnv (by decide) | rfl

theorem evalRegs_get_eq_of_nonVolatile_r1 (cid : CoreId) (core : BioCoreState)
    (sh1 sh2 : BioSharedState) (env1 env2 : BioCoreEnv) {d : DecodedBioInstr}
    (hnv : isVolatileOrSideEffectReg d.raddr1 = false) :
    (buildKrakenEvalRegs cid core sh1 env1 d).get d.raddr1 =
      (buildKrakenEvalRegs cid core sh2 env2 d).get d.raddr1 := by
  rw [buildKrakenEvalRegs_get_raddr1, buildKrakenEvalRegs_get_raddr1]
  exact readBioReg_eq_of_nonVolatile cid core sh1 sh2 env1 env2 hnv

theorem evalRegs_get_eq_of_nonVolatile_r2 (cid : CoreId) (core : BioCoreState)
    (sh1 sh2 : BioSharedState) (env1 env2 : BioCoreEnv) {d : DecodedBioInstr}
    (hnv : isVolatileOrSideEffectReg d.raddr2 = false) :
    (buildKrakenEvalRegs cid core sh1 env1 d).get d.raddr2 =
      (buildKrakenEvalRegs cid core sh2 env2 d).get d.raddr2 := by
  rw [buildKrakenEvalRegs_get_raddr2, buildKrakenEvalRegs_get_raddr2]
  exact readBioReg_eq_of_nonVolatile cid core sh1 sh2 env1 env2 hnv

theorem src_nonVolatile_of_pure {d : DecodedBioInstr}
    (hpure : hasSideEffectOrVolatileRead d = false) :
    (∀ r, (opSrcRegs d.instr.op).1 = some r → isVolatileOrSideEffectReg r = false) ∧
    (∀ r, (opSrcRegs d.instr.op).2 = some r → isVolatileOrSideEffectReg r = false) := by
  dsimp only [hasSideEffectOrVolatileRead] at hpure
  constructor
  · intro r hr; rw [hr] at hpure
    cases hv : isVolatileOrSideEffectReg r <;> simp [hv] at hpure ⊢
  · intro r hr; rw [hr] at hpure
    cases hv : isVolatileOrSideEffectReg r <;> simp [hv] at hpure ⊢

theorem evalRegs_get_rs1_eq_of_dec {dec : PicoDecState} {d : DecodedBioInstr}
    {w : BitVec 32} {rs1 : Reg}
    (hall : DecAllAgrees dec w)
    (hbd : bioDecode (w.extractLsb' 0 16) w = some d)
    (hrs1 : dec.decoded_rs1 = rs1.toBitVec5) :
    d.raddr1 = rs1 := by
  have hp := picoDecode_ports_eq w hbd
  rcases hp with ⟨_, _, hr1p, _, _, _, _, _⟩
  rw [← hr1p, ← hall.2.1, hrs1, reg_ofBitVec5_toBitVec5]

theorem evalRegs_get_rs2_eq_of_dec {dec : PicoDecState} {d : DecodedBioInstr}
    {w : BitVec 32} {rs2 : Reg}
    (hall : DecAllAgrees dec w)
    (hbd : bioDecode (w.extractLsb' 0 16) w = some d)
    (hrs2 : dec.decoded_rs2 = rs2.toBitVec5) :
    d.raddr2 = rs2 := by
  have hp := picoDecode_ports_eq w hbd
  rcases hp with ⟨_, _, _, hr2p, _, _, _, _⟩
  rw [← hr2p, ← hall.2.2.1, hrs2, reg_ofBitVec5_toBitVec5]

/-! ## 2. Unified `stepCore` Writeback Dispatch (`writeback_dispatch`) -/

/-- Unified writeback dispatch from any `FetchWbState` reached in `kPre ≥ 1` cycles after the
read/execute/memory phases of a refinable instruction `d` at `pc32 = core.pc &&& ~~~1#32`.
Handles all 4 outcomes of `stepCore`: `d.rd = none`, unblocked `d.rd = some rd`, blocked
side-effecting/volatile writeback (`CoreBoundaryRel.pendingWb`), and blocked pure-read writeback
(`CleanBoundary.stalledPureWb`). -/
theorem writeback_dispatch (cid : CoreId) (q q2 : PicoRv32State) (core : BioCoreState)
    (shared sh1 : BioSharedState) (env : BioCoreEnv)
    {d : DecodedBioInstr} {rd : Reg} {wdata nextPc : BitVec 32} {wbVal? : Option (BitVec 32)}
    {kPre : Nat}
    (hkPre : kPre ≥ 1)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hcrb : checkReadBlock core shared env d = none)
    (hsh1 : sh1 = popMaskedFifos shared (bioFifoRdMask d))
    (hrun : runPicoCore cid q shared env kPre = (q2, sh1))
    (hrm2 : RegsAndMulInv q2 core)
    (hcs2 : q2.core.exec.cpu_state = cpuStateFetch)
    (hnqr2 : FetchNoQuantaRd q2.core.dec)
    (hwb2 : FetchWbState cid sh1 q2 rd wdata nextPc)
    (hdpNow : execBioDatapath cid sh1 (buildKrakenEvalRegs cid core shared env d)
      (core.pc &&& ~~~1#32) d = some (nextPc, wbVal?, sh1))
    (hrdMatch : (d.rd = none ∧ rd = .x0) ∨ (d.rd = some rd ∧ wbVal? = some wdata))
    (hnpcGuard : q2.core.exec.latched_branch = 0#1 →
      nextPc = (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hpureDp : d.rd = some rd → hasSideEffectOrVolatileRead d = false →
      ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
        execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d)
          (core.pc &&& ~~~1#32) d = some (nextPc, some wdata, sh')) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  have hnqrNextSh1 : q2.core.exec.latched_branch = 0#1 → NoQuantaRdAt cid sh1 nextPc := by
    intro hbr0
    rw [hnpcGuard hbr0]
    have hmeq : InstrMemEqAt cid shared sh1 ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) :=
      instrMemEqAt_of_all cid
        (fun a => by rw [hsh1]; exact bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a) _
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeq]
    exact hnqrNext
  dsimp only [stepCore]
  rw [htrap, hpwb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]
  dsimp only
  rw [hcrb]
  dsimp only
  rw [← hsh1, hdpNow]
  rcases hrdMatch with ⟨hrdN, rfl⟩ | ⟨hrdS, hwbS⟩
  · rw [hrdN]
    dsimp only
    have hcommit := fetchWb_commit cid q2 core sh1 env .x0 wdata nextPc
      hrm2 hcs2 hnqr2 hwb2 hnqrNextSh1 rfl
    rcases hcommit with ⟨q3, hstep3, hcb3⟩
    refine ⟨kPre + 1, by omega, q3, ?_, .clean rfl rfl ?_⟩
    · rw [runPicoCore_add, hrun]; exact hstep3
    · have hcoreEq : ({ (applyDeviceWrite core sh1 .x0 wdata).1 with
          pc := nextPc, pendingWb := none } : BioCoreState) =
          { pc := nextPc, regs := core.regs, gpioMask := core.gpioMask,
            eventMask := core.eventMask, trapped := false, pendingWb := none } := by
        cases core; simp [applyDeviceWrite] at htrap hpwb ⊢; exact htrap
      have hcb3' : CleanBoundary cid q3
          { (applyDeviceWrite core sh1 .x0 wdata).1 with pc := nextPc, pendingWb := none }
          (applyDeviceWrite core sh1 .x0 wdata).2 := hcb3
      rw [hcoreEq] at hcb3'
      exact hcb3'
  · rw [hrdS, hwbS]
    dsimp only
    cases hwbBlk : checkWriteBlock sh1 env rd with
    | none =>
      dsimp only
      have hcommit := fetchWb_commit cid q2 core sh1 env rd wdata nextPc
        hrm2 hcs2 hnqr2 hwb2 hnqrNextSh1 hwbBlk
      rcases hcommit with ⟨q3, hstep3, hcb3⟩
      have htr1 : (applyDeviceWrite core sh1 rd wdata).1.trapped = false := by
        cases rd <;> simpa [applyDeviceWrite] using htrap
      have hpwb1 : (applyDeviceWrite core sh1 rd wdata).1.pendingWb = none := by
        cases rd <;> simpa [applyDeviceWrite] using hpwb
      refine ⟨kPre + 1, by omega, q3, ?_, .clean htr1 hpwb1 ?_⟩
      · rw [runPicoCore_add, hrun]; exact hstep3
      · have hcoreEq : ({ (applyDeviceWrite core sh1 rd wdata).1 with
            pc := nextPc, pendingWb := none } : BioCoreState) =
            { (applyDeviceWrite core sh1 rd wdata).1 with pc := nextPc } := by
          cases h1 : (applyDeviceWrite core sh1 rd wdata).1
          rw [h1] at hpwb1; dsimp only at hpwb1; simp [hpwb1]
        have hcb3' : CleanBoundary cid q3
            { (applyDeviceWrite core sh1 rd wdata).1 with pc := nextPc, pendingWb := none }
            (applyDeviceWrite core sh1 rd wdata).2 := hcb3
        rw [hcoreEq] at hcb3'
        exact hcb3'
    | some reason =>
      dsimp only
      cases hpure : hasSideEffectOrVolatileRead d with
      | true =>
        simp only [↓reduceIte]
        have hrm2' : RegsAndMulInv q2
            { pc := core.pc, regs := core.regs, gpioMask := core.gpioMask,
              eventMask := core.eventMask, trapped := false,
              pendingWb := some { rd, wdata, nextPc } } := hrm2
        exact ⟨kPre, hkPre, q2, hrun, .pendingWb rfl rfl hrm2' hcs2 hnqr2 hwb2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmask0 : bioFifoRdMask d = 0#4 := bioFifoRdMask_zero_of_pure hpure
        have hshEq : sh1 = shared := by rw [hsh1, hmask0, popMaskedFifos_zero]
        subst hshEq
        exact ⟨kPre, hkPre, q2, hrun,
          .clean htrap hpwb
            (.stalledPureWb hrm2 hcs2 hnqr2 hdec href hpure hrdS (hpureDp hrdS hpure)
              hnpcGuard hwb2)⟩

/-! ## 3. `PrefetchActive` & Shared Prefetch Launch / Advance Lemmas -/

/-- Exact 3-state invariant for an in-flight sequential instruction prefetch of even address
`nextPc` (`mem_do_prefetch = 1#1, mem_do_rinst = 1#1`) overlapping `exec`/`ldmem`/`stmem`. -/
inductive PrefetchActive (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) : Prop where
  | phwPending
      (h1 : nextPc.getLsbD 1 = true)
      (hst : m.mem_state = 1#2) (hval : m.mem_valid = 0#1) (hins : m.mem_instr = 1#1)
      (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 1#1)
      (hlmv : m.last_mem_valid = 0#1)
      (hphw : m.prefetched_high_word = 1#1) (hclr : m.clear_prefetched_high_word_q = 0#1)
      (hbuf : m.mem_16bit_buffer = bioFetchHalf cid shared nextPc)
  | fetching1
      (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
      (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1)
      (hfw : m.mem_la_firstword_reg = BitVec.ofBool (nextPc.getLsbD 1))
      (haddr : m.mem_addr_hi = nextPc.extractLsb' 2 30)
      (hcl : PhwClean m)
      (hnophw : nextPc.getLsbD 1 = true → m.prefetched_high_word = 0#1)
  | fetching2
      (h1 : nextPc.getLsbD 1 = true)
      (h32 : (bioFetchHalf cid shared nextPc).extractLsb' 0 2 = 3#2)
      (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
      (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 1#1)
      (haddr : m.mem_addr_hi = (nextPc + 2#32).extractLsb' 2 30)
      (hbuf : m.mem_16bit_buffer = bioFetchHalf cid shared nextPc)
      (hcl : PhwClean m)

theorem prefetchActive_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {nextPc : BitVec 32}
    {m : PicoMemState} (hmem : InstrMemEqAt cid sh1 sh2 nextPc)
    (hpa : PrefetchActive cid sh1 nextPc m) :
    PrefetchActive cid sh2 nextPc m := by
  cases hpa with
  | phwPending h1 hst hval hins hpr hri hrd hwr hsec hfw hlmv hphw hclr hbuf =>
    exact .phwPending h1 hst hval hins hpr hri hrd hwr hsec hfw hlmv hphw hclr
      (hbuf.trans (bioFetchHalf_eq_of_mem hmem.1).symm)
  | fetching1 hst hval hins hpr hri hrd hwr hsec hfw haddr hcl hnophw =>
    exact .fetching1 hst hval hins hpr hri hrd hwr hsec hfw haddr hcl hnophw
  | fetching2 h1 h32 hst hval hins hpr hri hrd hwr hsec haddr hbuf hcl =>
    exact .fetching2 h1 (by rw [bioFetchHalf_eq_of_mem hmem.1]; exact h32)
      hst hval hins hpr hri hrd hwr hsec haddr
      (hbuf.trans (bioFetchHalf_eq_of_mem hmem.1).symm) hcl

theorem PrefetchActive.toFetchMemInv {cid : CoreId} {shared : BioSharedState} {nextPc : BitVec 32}
    {m : PicoMemState} {d : PicoDecState} {pcpi : BitVec 32}
    (hpa : PrefetchActive cid shared nextPc m) (hdt : d.decoder_trigger = 0#1) :
    FetchMemInv cid shared nextPc m d pcpi := by
  cases hpa with
  | phwPending h1 hst hval hins _ hri hrd hwr hsec hfw hlmv hphw hclr hbuf =>
    exact .phwPending h1 hst hval hins hri hrd hwr hsec hfw hlmv hphw hclr hbuf hdt
  | fetching1 hst hval hins _ hri hrd hwr hsec hfw haddr hcl hnophw =>
    exact .fetching1 hst hval hins hri hrd hwr hsec hfw haddr hdt hcl hnophw
  | fetching2 h1 h32 hst hval hins _ hri hrd hwr hsec haddr hbuf hcl =>
    exact .fetching2 h1 h32 hst hval hins hri hrd hwr hsec haddr hbuf hcl hdt

theorem PrefetchActive.no_bus_write {cid : CoreId} {shared : BioSharedState} {nextPc : BitVec 32}
    {q : PicoRv32State} {inp : PicoRv32In}
    (hpa : PrefetchActive cid shared nextPc q.core.mem) (memReady : Bool) :
    ((picoRv32EvalStep q inp).2.mem_valid != 0#1 &&
     !(picoRv32EvalStep q inp).2.mem_instr != 0#1 &&
     (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && memReady) = false := by
  dsimp only [picoRv32EvalStep]
  cases hpa with
  | phwPending _ _ hval _ _ _ _ _ _ _ _ _ _ _ => simp [hval]
  | fetching1 _ _ hins _ _ _ _ _ _ _ _ _ => simp [hins]
  | fetching2 _ _ _ _ hins _ _ _ _ _ _ _ _ => simp [hins]

theorem PrefetchActive.mem_flags {cid : CoreId} {shared : BioSharedState} {nextPc : BitVec 32}
    {m : PicoMemState} (hpa : PrefetchActive cid shared nextPc m) :
    m.mem_do_prefetch = 1#1 ∧ m.mem_do_rinst = 1#1 ∧
    m.mem_do_rdata = 0#1 ∧ m.mem_do_wdata = 0#1 := by
  cases hpa <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

/-- Launch sequential instruction prefetch of even `nextPc` from `readyLdRs1` idle `m`
(`mem_state = 0#2, mem_do_prefetch = 1#1, mem_do_rinst = 0#1`). Works for both `nextDoRinst = 1#1`
(ALU/Branch/Load/Store) and `nextDoRinst = 0#1` (Mul/Trap). -/
theorem mem_prefetch_launch (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (op1 op2 rdata : BitVec 32) (nws : BitVec 2) (nextDoRinst : BitVec 1)
    (heven : nextPc.getLsbD 0 = false)
    (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
    (hphw : PhwInv cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := nextDoRinst
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧ mc.mem_xfer = 0#1 ∧
    ((nextDoRinst = 1#1 → PrefetchActive cid shared nextPc m') ∧
     (nextPc.getLsbD 1 = true ∧ m.prefetched_high_word = 1#1 →
        m'.mem_state = 1#2 ∧ m'.mem_valid = 0#1 ∧ m'.mem_instr = 1#1 ∧
        m'.mem_do_prefetch = 1#1 ∧ m'.mem_do_rinst = nextDoRinst ∧
        m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
        m'.mem_la_secondword = 0#1 ∧ m'.mem_la_firstword_reg = 1#1 ∧
        m'.last_mem_valid = 0#1 ∧ m'.prefetched_high_word = 1#1 ∧
        m'.clear_prefetched_high_word_q = 0#1 ∧
        m'.mem_16bit_buffer = bioFetchHalf cid shared nextPc) ∧
     (¬(nextPc.getLsbD 1 = true ∧ m.prefetched_high_word = 1#1) →
        m'.mem_state = 1#2 ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 1#1 ∧
        m'.mem_do_prefetch = 1#1 ∧ m'.mem_do_rinst = nextDoRinst ∧
        m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
        m'.mem_la_secondword = 0#1 ∧
        m'.mem_la_firstword_reg = BitVec.ofBool (nextPc.getLsbD 1) ∧
        m'.mem_addr_hi = nextPc.extractLsb' 2 30 ∧
        m'.last_mem_valid = 0#1 ∧ PhwClean m' ∧
        (nextPc.getLsbD 1 = true → m'.prefetched_high_word = 0#1))) := by
  rcases hphw with ⟨hcl, hphw1⟩
  have hbit1 := bv32_bit1_extract nextPc
  let _ := heven
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := rdata } = mc
  cases hp1 : nextPc.getLsbD 1 with
  | false =>
    have hp1' := bv32_getElem1_eq hp1
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
        mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
        mc.mem_la_addr = nextPc &&& ~~~3#32 := by
      rw [← hmc_def]; dsimp only [memCombEval]
      rcases hcl with hcl0 | hcl0 <;>
        simp [hcl0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, hbit1, hp1',
          bv32_extract_hi30_app_lit]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
    refine ⟨hc4, hc3, ?_, ?_, ?_⟩
    · intro hri1
      dsimp only [stepMemIfEval]
      simp only [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
        hri1, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00, QuartzSimp.bv1_one_ne_zero,
        QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.true_and,
        Bool.or_false, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact .fetching1 rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hp1]; rfl)
        (bv32_extract_align4_hi nextPc) (Or.inr rfl) (fun h => absurd h (by rw [hp1]; decide))
    · intro h; exact absurd h.1 (by decide)
    · intro _
      dsimp only [stepMemIfEval]
      simp only [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
        bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00, bv2_eq_01, QuartzSimp.bv1_one_ne_zero,
        QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
        Bool.or_false, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, true_and]
      exact ⟨bv32_extract_align4_hi nextPc, Or.inr rfl, fun h => absurd h (by decide)⟩
  | true =>
    have hp1' := bv32_getElem1_eq hp1
    rcases QuartzSimp.bv1_cases m.prefetched_high_word with hph | hph
    · have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
          mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
          mc.mem_la_addr = nextPc &&& ~~~3#32 := by
        rw [← hmc_def]; dsimp only [memCombEval]
        simp [hph, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, hbit1, hp1',
          bv32_extract_hi30_app_lit]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
      refine ⟨hc4, hc3, ?_, ?_, ?_⟩
      · intro hri1
        dsimp only [stepMemIfEval]
        simp only [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
          hph, hri1, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00, QuartzSimp.bv1_one_ne_zero,
          QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.true_and,
          Bool.or_false, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact .fetching1 rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hp1]; rfl)
          (bv32_extract_align4_hi nextPc) (Or.inl rfl) (fun _ => rfl)
      · intro h; exact absurd (hph.symm.trans h.2) (by decide)
      · intro _
        dsimp only [stepMemIfEval]
        simp only [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
          hph, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00, bv2_eq_01, QuartzSimp.bv1_one_ne_zero,
          QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
          Bool.or_false, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, true_and]
        exact ⟨bv32_extract_align4_hi nextPc, Or.inl rfl, fun _ => trivial⟩
    · have hclr : m.clear_prefetched_high_word_q = 0#1 := by
        rcases hcl with h0 | h0
        · exact absurd (h0.symm.trans hph) (by decide)
        · exact h0
      have hbuf : m.mem_16bit_buffer = bioFetchHalf cid shared nextPc := hphw1 hp1 hph
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
          mc.mem_la_use_prefetched_high_word = 1#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
        rw [← hmc_def]; dsimp only [memCombEval]
        simp [hph, hclr, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, hbit1, hp1']
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
      refine ⟨hc4, hc3, ?_, ?_, ?_⟩
      · intro hri1
        dsimp only [stepMemIfEval]
        simp only [hc0, hc1, hc2, hc3, hc5, hc6, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
          hph, hbuf, hri1, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00, QuartzSimp.bv1_one_ne_zero,
          QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.true_and,
          Bool.or_false, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact .phwPending hp1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · intro _
        dsimp only [stepMemIfEval]
        simp only [hc0, hc1, hc2, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
          hph, hbuf, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00, bv2_eq_01,
          QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
          Bool.or_false, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, and_true]
      · intro hnot; exact absurd ⟨rfl, hph⟩ hnot

/-- Result of advancing an active sequential prefetch (`PrefetchActive`) by 1 `mem_ready = 1`
cycle during `exec`/`ldmem`/`stmem` (`latched_branch = 0#1`). -/
inductive PrefetchStepResult (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (mc : MemCombOut) (m' : PicoMemState) (ndp ndri ndrd ndwd : BitVec 1) : Prop where
  | done
      (hdone : mc.mem_done = 1#1)
      (hxfer : mc.mem_xfer = 1#1)
      (hrlat : mc.mem_rdata_latched = picoLatchedWord cid shared nextPc)
      (hst : m'.mem_state = 0#2) (hval : m'.mem_valid = 0#1)
      (hpr : m'.mem_do_prefetch = ndp) (hri : m'.mem_do_rinst = ndri)
      (hrd : m'.mem_do_rdata = ndrd) (hwr : m'.mem_do_wdata = ndwd)
      (hsec : m'.mem_la_secondword = 0#1) (hlmv : m'.last_mem_valid = 0#1)
      (hrq : m'.mem_rdata_q = picoExpandRvc (picoLatchedWord cid shared nextPc))
      (hphw : PhwInvNext cid shared nextPc m')
  | needSecond
      (hdone : mc.mem_done = 0#1)
      (hxfer : mc.mem_xfer = 1#1)
      (hpa : ndp = 1#1 → ndri = 1#1 → ndrd = 0#1 → ndwd = 0#1 →
        PrefetchActive cid shared nextPc m' ∧ m'.mem_la_secondword = 1#1)

/-- Single-cycle step of `memCombEval` + `stepMemIfEval` from any `PrefetchActive` state with
`mem_ready = 1#1` and `latched_branch = 0#1`. Parameterized over the FSM's next-flag outputs
`(nws, ndp, ndri, ndrd, ndwd)` so ALU, Branch, Load, and Store all share this single proof! -/
theorem mem_prefetch_step (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (op1 op2 : BitVec 32) (nws : BitVec 2) (ndp ndri ndrd ndwd : BitVec 1)
    (heven : nextPc.getLsbD 0 = false)
    (hpa : PrefetchActive cid shared nextPc m) :
    let rdata := bioReadWord32 cid shared ((m.mem_addr_hi ++ 0#2).cast (by decide))
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := ndp, next_mem_do_rinst := ndri
      , next_mem_do_rdata := ndrd, next_mem_do_wdata := ndwd }
    PrefetchStepResult cid shared nextPc mc m' ndp ndri ndrd ndwd := by
  dsimp only
  have hbit1 := bv32_bit1_extract nextPc
  cases hpa with
  | phwPending h1 hst hval hins hpr hri hrd hwr hsec hfw hlmv hphw hclr hbuf =>
    have h1' := bv32_getElem1_eq h1
    generalize hmc_def : memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1
      , mem_rdata := bioReadWord32 cid shared ((m.mem_addr_hi ++ 0#2).cast (by decide)) } = mc
    by_cases h32 : (bioFetchHalf cid shared nextPc).extractLsb' 0 2 = 3#2
    · have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
          mc.mem_la_use_prefetched_high_word = 1#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
          mc.mem_la_addr = (nextPc + 2#32) &&& ~~~3#32 := by
        rw [← hmc_def]; dsimp only [memCombEval]
        simp [hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, hphw, hclr, hbuf, hbit1, h1',
          lo2_of_app_zero16, h32, bv2_eq_10, bv2_eq_13, bv2_ne_10, bv32_word_inc_lit heven h1]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
      refine .needSecond hc4 hc3 (fun hp1 hr1 hd0 hw0 => ?_)
      dsimp only [stepMemIfEval]
      simp only [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hst, hval, hins, hpr, hri, hrd, hsec,
        hlmv, hphw, hbuf, hp1, hr1, hd0, hw0, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false,
        Bool.true_and, Bool.and_true, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨.fetching2 h1 h32 rfl rfl rfl rfl rfl rfl rfl rfl
        (bv32_extract_align4_hi (nextPc + 2#32)) rfl (Or.inr rfl), trivial⟩
    · have hbeq : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 == 3#2) = false :=
        beq_false_of_ne h32
      have hne : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 != 3#2) = true := by
        simp [bne, hbeq]
      have hlw : (0#16 ++ bioFetchHalf cid shared nextPc : BitVec 32) =
          picoLatchedWord cid shared nextPc := by
        dsimp only [picoLatchedWord]; simp [h1, hne]
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
          mc.mem_la_use_prefetched_high_word = 1#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
          mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
          mc.mem_rdata_latched = picoLatchedWord cid shared nextPc := by
        rw [← hmc_def]; dsimp only [memCombEval]
        simp [hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, hphw, hclr, hbuf, hbit1, h1',
          lo2_of_app_zero16, hbeq, bv2_eq_10, bv2_eq_13, bv2_ne_10, ← hlw]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
      dsimp only [stepMemIfEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hsec,
        hlmv, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
        Bool.true_and, Bool.and_true, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      refine .done hc4 hc3 hc7 rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inl rfl)
      · exact phwInvNext_of_compressed_unaligned cid shared heven h1 h32 _ (Or.inr rfl)
  | fetching1 hst hval hins hpr hri hrd hwr hsec hfw haddr hcl hnophw =>
    have hrd_eq : bioReadWord32 cid shared (m.mem_addr_hi ++ 0#2 : BitVec 32) =
        bioReadWord32 cid shared nextPc := by
      rw [haddr]; exact bioReadWord32_of_extract cid shared nextPc
    generalize hmc_def : memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1
      , mem_rdata := bioReadWord32 cid shared ((m.mem_addr_hi ++ 0#2).cast (by decide)) } = mc
    cases hp1 : nextPc.getLsbD 1 with
    | false =>
      have hp1' := bv32_getElem1_eq hp1
      have hlw : bioReadWord32 cid shared nextPc = picoLatchedWord cid shared nextPc := by
        dsimp only [picoLatchedWord]; simp [hp1', bioFetchWord32_of_aligned heven hp1]
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
          mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
          mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
          mc.mem_rdata_latched = picoLatchedWord cid shared nextPc := by
        rw [← hmc_def]; dsimp only [memCombEval]
        rcases hcl with hcl0 | hcl0 <;>
          simp [hcl0, hst, hval, hpr, hri, hrd, hwr, hsec, hfw, hbit1, hp1', hrd_eq, hlw,
            bv2_eq_10, bv2_eq_13, bv2_ne_10, ite_self]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
      dsimp only [stepMemIfEval]
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hsec,
        BitVec.cast_eq, hrd_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
        QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
        Bool.true_and, Bool.and_true, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      refine .done hc4 hc3 hc7 rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inl rfl)
      · by_cases h32 : (bioFetchHalf cid shared nextPc).extractLsb' 0 2 = 3#2
        · exact phwInvNext_of_32_aligned cid shared heven hp1 h32 _ (Or.inr rfl)
        · have hlo2 : (bioReadWord32 cid shared nextPc).extractLsb' 0 2 =
              (bioFetchHalf cid shared nextPc).extractLsb' 0 2 := by
            dsimp only [bioFetchHalf]; rw [bioReadHalf_of_aligned hp1]
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have h16 : i < 16 := by omega
            simp [hi]
          have hne32 : ((bioReadWord32 cid shared nextPc).extractLsb' 0 2 != 3#2) = true := by
            rw [hlo2, bne, beq_false_of_ne h32]; rfl
          exact phwInvNext_of_compressed_aligned cid shared heven hp1 h32 _
            (by dsimp only; simp [hne32]) rfl (by dsimp only; simp [hne32])
    | true =>
      have hp1' := bv32_getElem1_eq hp1
      have hph0 : m.prefetched_high_word = 0#1 := hnophw hp1
      have hhi16 : (bioReadWord32 cid shared nextPc).extractLsb' 16 16 =
          bioFetchHalf cid shared nextPc := (bioReadHalf_of_unaligned hp1).symm
      by_cases h32 : (bioFetchHalf cid shared nextPc).extractLsb' 0 2 = 3#2
      · have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
            mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 0#1 ∧
            mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
            mc.mem_la_addr = (nextPc + 2#32) &&& ~~~3#32 := by
          rw [← hmc_def]; dsimp only [memCombEval]
          simp [hst, hval, hpr, hri, hrd, hwr, hsec, hfw, hph0, hbit1, hp1', hrd_eq, hhi16,
            lo2_of_app_zero16, h32, bv2_eq_10, bv2_eq_13, bv2_ne_10, ite_self,
            bv32_word_inc_lit heven hp1]
        rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
        refine .needSecond hc4 hc3 (fun hp1f hr1f hd0 hw0 => ?_)
        dsimp only [stepMemIfEval]
        simp only [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hst, hval, hins, hpr, hri, hrd,
          BitVec.cast_eq, hrd_eq, hhi16, hp1f, hr1f, hd0, hw0, bv1_ofBool_f, bv1_ofBool_t,
          bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
          Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨.fetching2 hp1 h32 rfl rfl rfl rfl rfl rfl rfl rfl
          (bv32_extract_align4_hi (nextPc + 2#32)) rfl (Or.inr rfl), trivial⟩
      · have hbeq : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 == 3#2) = false :=
          beq_false_of_ne h32
        have hne : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 != 3#2) = true := by
          simp [bne, hbeq]
        have hlw : (0#16 ++ bioFetchHalf cid shared nextPc : BitVec 32) =
            picoLatchedWord cid shared nextPc := by
          dsimp only [picoLatchedWord]; simp [hp1', hne]
        have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
            mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
            mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
            mc.mem_rdata_latched = picoLatchedWord cid shared nextPc := by
          rw [← hmc_def]; dsimp only [memCombEval]
          simp [hst, hval, hpr, hri, hrd, hwr, hsec, hfw, hph0, hbit1, hp1', hrd_eq, hhi16,
            lo2_of_app_zero16, hbeq, bv2_eq_10, bv2_eq_13, bv2_ne_10, ite_self, ← hlw]
        rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
        dsimp only [stepMemIfEval]
        simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hsec,
          BitVec.cast_eq, hrd_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
          QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
          Bool.true_and, Bool.and_true, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        refine .done hc4 hc3 hc7 rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
        · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inl rfl)
        · exact phwInvNext_of_compressed_unaligned cid shared heven hp1 h32 _ (Or.inr rfl)
  | fetching2 h1 h32 hst hval hins hpr hri hrd hwr hsec haddr hbuf hcl =>
    have hrd_eq : bioReadWord32 cid shared (m.mem_addr_hi ++ 0#2 : BitVec 32) =
        bioReadWord32 cid shared (nextPc + 2#32) := by
      rw [haddr]; exact bioReadWord32_of_extract cid shared (nextPc + 2#32)
    have hlw : ((bioReadWord32 cid shared (nextPc + 2#32)).extractLsb' 0 16 ++
        bioFetchHalf cid shared nextPc : BitVec 32) = picoLatchedWord cid shared nextPc := by
      dsimp only [picoLatchedWord, bioFetchWord32]
      have hne : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 != 3#2) = false := by simp [h32]
      simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [bioReadHalf_add2_of_unaligned heven h1]; rfl
    generalize hmc_def : memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1
      , mem_rdata := bioReadWord32 cid shared ((m.mem_addr_hi ++ 0#2).cast (by decide)) } = mc
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
        mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
        mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
        mc.mem_rdata_latched = picoLatchedWord cid shared nextPc := by
      rw [← hmc_def]; dsimp only [memCombEval]
      rcases hcl with hcl0 | hcl0 <;>
        simp [hcl0, hst, hval, hpr, hri, hrd, hwr, hsec, hbuf, hrd_eq, hlw,
          bv2_eq_10, bv2_eq_13, bv2_ne_10]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
    dsimp only [stepMemIfEval]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hsec,
      BitVec.cast_eq, hrd_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
      QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
      Bool.and_true, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    refine .done hc4 hc3 hc7 rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
    · dsimp only; exact expandRvcMemEval_eq_picoExpandRvc _ rfl rfl (Or.inl rfl)
    · exact phwInvNext_of_32_unaligned cid shared heven h1 h32 _ rfl rfl rfl

/-! ## 4. Non-Fetch / Non-`ld_rs1` Stall-Free Step & Per-State Projections -/

/-- In any state other than `cpuStateFetch` and `cpuStateLdRs1` (`exec`, `ldmem`, `stmem`),
`wbCombEval` asserts `wen = ren1 = ren2 = 0`, so under `FetchNoQuantaRd` the core never stalls
and `cpuregs` is unchanged. -/
theorem nonFetchLdRs1_no_stall (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (memReady : Bool)
    (hneF : q.core.exec.cpu_state ≠ cpuStateFetch)
    (hneL : q.core.exec.cpu_state ≠ cpuStateLdRs1)
    (hnqr : FetchNoQuantaRd q.core.dec) :
    let inp := mkPicoCoreIn cid q shared env memReady
    let ev := picoRv32EvalStep q inp
    let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
    wb.cpuregs_wen = 0#1 ∧ wb.cpuregs_ren1 = 0#1 ∧ wb.cpuregs_ren2 = 0#1 ∧
    ev.2.regfifo_rd = 0#4 ∧ ev.2.regfifo_wr = 0#4 ∧
    ev.2.quanta_halt = 0#1 ∧ ev.2.stalling_for_event = 0#1 ∧
    hwCoreStall shared env ev.2 = false ∧
    ev.1.cpuregs = q.cpuregs ∧
    applyHwWriteOutputsFromCore shared ev.2 = shared := by
  have hbF : (q.core.exec.cpu_state == cpuStateFetch) = false := beq_false_of_ne hneF
  have hbL : (q.core.exec.cpu_state == cpuStateLdRs1) = false := beq_false_of_ne hneL
  let inp := mkPicoCoreIn cid q shared env memReady
  let wb := wbCombEval { resetn := inp.resetn, exec := q.core.exec, dec := q.core.dec }
  have hwen : wb.cpuregs_wen = 0#1 := by dsimp only [wb, wbCombEval]; simp [hbF]
  have hr1 : wb.cpuregs_ren1 = 0#1 := by dsimp only [wb, wbCombEval]; simp [hbL]
  have hr2 : wb.cpuregs_ren2 = 0#1 := by dsimp only [wb, wbCombEval]; simp [hbL]
  let regsIn : PicoRegsBioIn :=
    { reset_n := inp.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  have hna1 : regsIn.raddr1 ≠ 20#6 := by
    dsimp only [regsIn, wb, wbCombEval]; exact bv6_ne20_of_bv5_ne20 hnqr.1
  have hna2 : regsIn.raddr2 ≠ 20#6 := by
    dsimp only [regsIn, wb, wbCombEval]; exact bv6_ne20_of_bv5_ne20 hnqr.2
  have ⟨hfr, hfw, hqh, hse⟩ := hwCoreStall_wen_zero_ren_zero q.cpuregs regsIn hwen hr1 hr2 hna1 hna2
  have hst : hwCoreStall shared env (picoRv32EvalStep q inp).2 = false := by
    dsimp only [hwCoreStall, picoRv32EvalStep]
    change (((picoRegsBioEvalOut q.cpuregs regsIn).regfifo_rd.getLsbD 0 && _) || _ || _ || _ ||
      ((picoRegsBioEvalOut q.cpuregs regsIn).regfifo_wr.getLsbD 0 && _) || _ || _ || _ ||
      (((picoRegsBioEvalOut q.cpuregs regsIn).quanta_halt != 0#1) && !env.quantum) ||
      ((picoRegsBioEvalOut q.cpuregs regsIn).stalling_for_event != 0#1)) = false
    rw [hfr, hfw, hqh, hse]
    simp
  have hregNext : (picoRv32EvalStep q inp).1.cpuregs = q.cpuregs :=
    picoRegsBioEvalNext_wen_zero q.cpuregs regsIn rfl hwen
  have hshWr : applyHwWriteOutputsFromCore shared (picoRv32EvalStep q inp).2 = shared := by
    rw [applyHwWriteOutputsFromCore_eq_regsOut]
    exact applyHwWriteOutputs_wen_zero shared q.cpuregs regsIn hwen
  exact ⟨hwen, hr1, hr2, hfr, hfw, hqh, hse, hst, hregNext, hshWr⟩

/-- Exact unblocked single-cycle `stepPicoCore` equation in `cpuStateLdRs1` (with `mem_valid = 0`
so no bus write occurs, popping `bioFifoRdMask d` and leaving `cpuregs` unchanged). -/
theorem ldRs1_step_unblocked (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hval : q.core.mem.mem_valid = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hcrb : checkReadBlock core shared env d = none) :
    let inp := mkPicoCoreIn cid q shared env true
    let ev := picoRv32EvalStep q inp
    stepPicoCore cid q shared env true = (ev.1, popMaskedFifos shared (bioFifoRdMask d)) ∧
    ev.1.cpuregs = q.cpuregs := by
  have ⟨hwen, hfrd, _, _, hst, _, _, hregs'⟩ :=
    ldRs1_regs_and_stall cid q core shared env true hrm hcs hs2 hnoj hdec href
  rw [hcrb] at hst
  dsimp only [Option.isSome] at hst
  let inp := mkPicoCoreIn cid q shared env true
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
      (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && true) = false := by
    dsimp only [picoRv32EvalStep]; simp [hval]
  refine ⟨?_, hregs'⟩
  rw [stepPicoCore_eq_eval]
  dsimp only
  rw [hst]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd,
    applyHwWriteOutputsFromCore_eq_regsOut]
  exact congrArg (Prod.mk _)
    (applyHwWriteOutputs_wen_zero (popMaskedFifos shared (bioFifoRdMask d)) q.cpuregs regsIn hwen)

/-- Clean `picoRv32EvalStep` projection in `cpuStateLdRs1` with `pcpi_valid = 0`, `active = 0`,
`pcpi_timeout_counter = 0xf`, `pcpi_timeout = 0`. -/
theorem picoRv32EvalStep_ldRs1_proj (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (memReady : Bool)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hpmul : q.pcpi_mul.active = 0#2) :
    let inp := mkPicoCoreIn cid q shared env memReady
    let ex := q.core.exec; let d := q.core.dec; let m := q.core.mem
    let wb := wbCombEval { resetn := 1#1, exec := ex, dec := d }
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := wb.next_pc_hi
      , reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2
      , latched_branch := ex.latched_branch
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata }
    let regsOut := picoRegsBioEvalOut q.cpuregs
      { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
      , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
      , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
      , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
      , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
      , aggregated_events := inp.aggregated_events, core_id := inp.core_id
      , clk_count := inp.clk_count }
    let mulOut := picoFastMulEvalOut q.pcpi_mul
    let fsmIn : StepFsmIn :=
      { resetn := 1#1, exec := ex, dec := d, mem := m
      , instr_trap := instrTrapEval d
      , alu_out := (picoAluEval d ex.reg_op1 ex.reg_op2).alu_out
      , alu_out_0 := (picoAluEval d ex.reg_op1 ex.reg_op2).alu_out_0
      , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
      , cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2
      , pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd
      , pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready }
    let l1 := fsmLdRs1Eval fsmIn
    let q' := (picoRv32EvalStep q inp).1
    q'.pcpi_mul.active = 0#2 ∧
    q'.core.exec.trap = 0#1 ∧
    q'.core.exec.pcpi_valid = l1.pcpi_valid ∧
    q'.core.exec.pcpi_timeout_counter ≠ 0#4 ∧
    q'.core.exec.pcpi_timeout = 0#1 ∧
    q'.core.exec.cpu_state = l1.cpu_state ∧
    q'.core.exec.reg_pc_hi = ex.reg_pc_hi ∧
    q'.core.exec.reg_next_pc_hi = ex.reg_next_pc_hi ∧
    q'.core.exec.reg_op1 = l1.reg_op1 ∧
    q'.core.exec.reg_op2 = l1.reg_op2 ∧
    q'.core.exec.latched_store = l1.latched_store ∧
    q'.core.exec.latched_branch = ex.latched_branch ∧
    q'.core.exec.latched_rd = ex.latched_rd ∧
    q'.core.exec.latched_compr = ex.latched_compr ∧
    q'.core.exec.latched_stalu = ex.latched_stalu ∧
    q'.core.exec.latched_is_lu = ex.latched_is_lu ∧
    q'.core.exec.latched_is_lh = ex.latched_is_lh ∧
    q'.core.exec.latched_is_lb = ex.latched_is_lb ∧
    q'.core.dec = (stepDecodeEval
      { resetn := 1#1, dec := d, pcpi_insn := ex.pcpi_insn
      , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_trigger := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_pseudo := 0#1 }).dec ∧
    q'.core.exec.pcpi_insn = (stepDecodeEval
      { resetn := 1#1, dec := d, pcpi_insn := ex.pcpi_insn
      , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_trigger := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_pseudo := 0#1 }).pcpi_insn ∧
    q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := ex.trap
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata
      , mem := m, mc := mc, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := if mc.mem_done != 0#1 then 0#1 else m.mem_do_prefetch
      , next_mem_do_rinst := if mc.mem_done != 0#1 then 0#1 else l1.do_rinst
      , next_mem_do_rdata := if mc.mem_done != 0#1 then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata := if mc.mem_done != 0#1 then 0#1 else m.mem_do_wdata } := by
  dsimp only [picoRv32EvalStep]
  rw [stepCpuFsmEval_ldRs1_eq _ rfl hcs]
  dsimp only
  have hmul : (picoFastMulEvalNext q.pcpi_mul
      { resetn := 1#1, pcpi_valid := q.core.exec.pcpi_valid
      , pcpi_insn := q.core.exec.pcpi_insn
      , pcpi_rs1 := q.core.exec.reg_op1, pcpi_rs2 := q.core.exec.reg_op2 }).active = 0#2 := by
    simp [picoFastMulEvalNext, hpmul, hpv]
  have htc :
    (if (q.core.exec.pcpi_valid != 0#1) && !((picoFastMulEvalOut q.pcpi_mul).pcpi_wait != 0#1)
      then (if q.core.exec.pcpi_timeout_counter != 0#4 then q.core.exec.pcpi_timeout_counter - 1#4
            else q.core.exec.pcpi_timeout_counter)
      else 15#4) ≠ 0#4 := by simp [hpv]
  have htcF : (q.core.exec.pcpi_timeout_counter == 0#4) = false := beq_false_of_ne hptc
  have hto : BitVec.ofBool (q.core.exec.pcpi_timeout_counter == 0#4) = 0#1 := by rw [htcF]; rfl
  exact ⟨hmul, rfl, rfl, htc, hto, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Clean `picoRv32EvalStep` projection in `cpuStateExec` with `pcpi_valid = 0`, `active = 0`,
`pcpi_timeout_counter = 0xf`. -/
theorem picoRv32EvalStep_exec_proj (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (memReady : Bool)
    (hcs : q.core.exec.cpu_state = cpuStateExec)
    (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hpmul : q.pcpi_mul.active = 0#2) :
    let inp := mkPicoCoreIn cid q shared env memReady
    let ex := q.core.exec; let d := q.core.dec; let m := q.core.mem
    let wb := wbCombEval { resetn := 1#1, exec := ex, dec := d }
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := wb.next_pc_hi
      , reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2
      , latched_branch := ex.latched_branch
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata }
    let alu := picoAluEval d ex.reg_op1 ex.reg_op2
    let regsOut := picoRegsBioEvalOut q.cpuregs
      { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
      , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
      , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
      , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
      , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
      , aggregated_events := inp.aggregated_events, core_id := inp.core_id
      , clk_count := inp.clk_count }
    let mulOut := picoFastMulEvalOut q.pcpi_mul
    let fsmIn : StepFsmIn :=
      { resetn := 1#1, exec := ex, dec := d, mem := m
      , instr_trap := instrTrapEval d
      , alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0
      , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
      , cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2
      , pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd
      , pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready }
    let em := fsmExecMemEval fsmIn
    let q' := (picoRv32EvalStep q inp).1
    q'.pcpi_mul.active = 0#2 ∧
    q'.core.exec.trap = 0#1 ∧
    q'.core.exec.pcpi_valid = 0#1 ∧
    q'.core.exec.pcpi_timeout_counter ≠ 0#4 ∧
    q'.core.exec.pcpi_timeout = 0#1 ∧
    q'.core.exec.cpu_state = em.e_cpu_state ∧
    q'.core.exec.reg_pc_hi = ex.reg_pc_hi ∧
    q'.core.exec.reg_next_pc_hi = ex.reg_next_pc_hi ∧
    q'.core.exec.reg_op1 = ex.reg_op1 ∧
    q'.core.exec.reg_op2 = ex.reg_op2 ∧
    q'.core.exec.reg_out = em.e_reg_out ∧
    q'.core.exec.alu_out_q = alu.alu_out ∧
    q'.core.exec.latched_store = em.e_lat_store ∧
    q'.core.exec.latched_stalu = em.e_lat_stalu ∧
    q'.core.exec.latched_branch = em.e_lat_branch ∧
    q'.core.exec.latched_rd = em.e_lat_rd ∧
    q'.core.exec.latched_compr = ex.latched_compr ∧
    q'.core.dec = (stepDecodeEval
      { resetn := 1#1, dec := d, pcpi_insn := ex.pcpi_insn
      , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_trigger := em.e_dec_trig
      , next_decoder_pseudo := 0#1 }).dec ∧
    q'.core.exec.pcpi_insn = (stepDecodeEval
      { resetn := 1#1, dec := d, pcpi_insn := ex.pcpi_insn
      , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_trigger := em.e_dec_trig
      , next_decoder_pseudo := 0#1 }).pcpi_insn ∧
    q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := ex.trap
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata
      , mem := m, mc := mc, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := if mc.mem_done != 0#1 then 0#1 else m.mem_do_prefetch
      , next_mem_do_rinst :=
          if em.e_set_rinst != 0#1 then 1#1 else if mc.mem_done != 0#1 then 0#1 else m.mem_do_rinst
      , next_mem_do_rdata := if mc.mem_done != 0#1 then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata := if mc.mem_done != 0#1 then 0#1 else m.mem_do_wdata } := by
  dsimp only [picoRv32EvalStep]
  rw [stepCpuFsmEval_exec_eq _ rfl hcs hpv hptc]
  dsimp only
  have hmul : (picoFastMulEvalNext q.pcpi_mul
      { resetn := 1#1, pcpi_valid := q.core.exec.pcpi_valid
      , pcpi_insn := q.core.exec.pcpi_insn
      , pcpi_rs1 := q.core.exec.reg_op1, pcpi_rs2 := q.core.exec.reg_op2 }).active = 0#2 := by
    simp [picoFastMulEvalNext, hpmul, hpv]
  exact ⟨hmul, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- Single `cpuStateExec` cycle for non-branch, non-`JALR` ALU/shift/fence instructions with an
active sequential prefetch (`PrefetchActive`). Computes `alu_out_q = (picoAluEval ...).alu_out`
and lands in `cpuStateFetch` with `FetchWbState.normal` and `FetchNoQuantaRd`! -/
theorem exec_alu_step_to_fetchWb (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (nextPc : BitVec 32) (rd : Reg)
    (heven : nextPc.getLsbD 0 = false)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateExec)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = rd.toBitVec5)
    (hnotBr : q.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hnotJalr : q.core.dec.flow.instr_jalr = 0#1)
    (_hdt : q.core.dec.decoder_trigger = 0#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hpa : PrefetchActive cid shared nextPc q.core.mem)
    (hnqrNext : NoQuantaRdAt cid shared nextPc) :
    let aluOut := (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env true = (q', shared) ∧
      RegsAndMulInv q' core ∧
      q'.core.exec.cpu_state = cpuStateFetch ∧
      q'.core.exec.latched_branch = 0#1 ∧
      FetchNoQuantaRd q'.core.dec ∧
      FetchWbState cid shared q' rd aluOut nextPc := by
  have ⟨_, _, _, hfrd, _, _, _, hst, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q shared env true (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr := hpa.no_bus_write (q := q) (inp := mkPicoCoreIn cid q shared env true) true
  have hstep : stepPicoCore cid q shared env true =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1, shared) := by
    rw [stepPicoCore_eq_eval]
    dsimp only
    rw [hst]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_exec_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', _, hnpc', _, _, _, halu',
    hls', hsa', hlb', hrd', _, hdec', hpcpi', hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  have ⟨hpr1, hri1, hrd0, hwr0⟩ := hpa.mem_flags
  have hrdata : (mkPicoCoreIn cid q shared env true).mem_rdata =
      bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
  refine ⟨q', hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
      by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩, ?_, ?_, ?_, ?_⟩
  · rw [hcs']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
  · rw [hlb']; dsimp only [fsmExecMemEval]; rw [hnotBr, hnotJalr]; rfl
  · -- FetchNoQuantaRd q'.core.dec
    dsimp only [q']
    rw [hdec', hwb_np, hbr, bv1_ofBool_t, hrdata]
    have hps := mem_prefetch_step cid shared nextPc q.core.mem q.core.exec.reg_op1
      q.core.exec.reg_op2 q.core.mem.mem_wordsize 0#1 0#1 0#1 0#1 heven hpa
    dsimp only at hps
    generalize hmc_def : memCombEval
      { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata :=
        bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) } = mc
    rw [hmc_def] at hps
    cases hps with
    | done hdone _ hrlat _ _ _ _ _ _ _ _ _ _ =>
      apply dec_raddr_ne_20_of_stage1 _ hnqrNext.1 hnqrNext.2
      rw [← hrlat]
      exact stepDecodeEval_stage1_agrees _ rfl (by simp [hri1, hdone])
    | needSecond hdone _ _ =>
      dsimp only [FetchNoQuantaRd, stepDecodeEval]
      simp [hdone, hnqr.1, hnqr.2]
  · -- FetchWbState.normal
    have hls1 : q'.core.exec.latched_store = 1#1 := by
      rw [hls']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
    have hlb0 : q'.core.exec.latched_branch = 0#1 := by
      rw [hlb']; dsimp only [fsmExecMemEval]; rw [hnotBr, hnotJalr]; rfl
    have hsa1 : q'.core.exec.latched_stalu = 1#1 := by
      rw [hsa']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
    have hrd'eq : q'.core.exec.latched_rd = rd.toBitVec5 := by
      rw [hrd']; dsimp only [fsmExecMemEval]; rw [hnotBr]; exact hrd
    have hvalEq : (if q'.core.exec.latched_stalu != 0#1 then q'.core.exec.alu_out_q
        else q'.core.exec.reg_out) =
        (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out := by
      rw [hsa1, halu']; rfl
    refine .normal hls1 hlb0 hrd'eq hvalEq (hnpc'.trans hnpc) heven ?_
    dsimp only [q']
    rw [hmem', hdec', hpcpi', hwb_np, hbr, bv1_ofBool_t, hrdata]
    have htr0 : q.core.exec.trap = 0#1 := hrm.2.2.2.2.1
    rw [htr0]
    have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 →
        (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp h => by
      dsimp only [fsmExecMemEval]; rw [h]; rfl
    have hdtg : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 →
        (fsmExecMemEval inp).e_dec_trig =
          BitVec.ofBool ((inp.mem.mem_do_rinst != 0#1) && (inp.mem_done != 0#1)) := fun inp h => by
      dsimp only [fsmExecMemEval]; rw [h]; rfl
    rw [hser _ hnotBr, hdtg _ hnotBr]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    generalize hmc_def : memCombEval
      { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata :=
        bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) } = mc
    have hps := mem_prefetch_step cid shared nextPc q.core.mem q.core.exec.reg_op1
      q.core.exec.reg_op2 q.core.mem.mem_wordsize
      (if mc.mem_done != 0#1 then 0#1 else q.core.mem.mem_do_prefetch)
      (if mc.mem_done != 0#1 then 0#1 else q.core.mem.mem_do_rinst)
      (if mc.mem_done != 0#1 then 0#1 else q.core.mem.mem_do_rdata)
      (if mc.mem_done != 0#1 then 0#1 else q.core.mem.mem_do_wdata)
      heven hpa
    dsimp only at hps
    rw [hmc_def] at hps
    cases hps with
    | done hdone _ hrlat hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv hmrq hmphw =>
      have hs1 : DecStage1Agrees (stepDecodeEval
          { resetn := 1#1, dec := q.core.dec, pcpi_insn := q.core.exec.pcpi_insn
          , mem_rdata_q := q.core.mem.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
          , mem_do_rinst_done :=
              BitVec.ofBool ((q.core.mem.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
          , next_decoder_trigger :=
              BitVec.ofBool ((q.core.mem.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
          , next_decoder_pseudo := 0#1 }).dec (picoLatchedWord cid shared nextPc) := by
        rw [← hrlat]
        exact stepDecodeEval_stage1_agrees _ rfl (by simp [hri1, hdone])
      refine .prefetchedStage1 hmst hmval (by simpa [hdone] using hmpr)
        (by simpa [hdone] using hmri)
        (by simpa [hdone] using hmrd) (by simpa [hdone] using hmwr) hmsec hmlmv
        (by dsimp only [stepDecodeEval]; simp [hri1, hdone]) rfl hmrq hs1 hmphw
    | needSecond hdone _ hpa2 =>
      have hpa' := (hpa2 (by simpa [hdone] using hpr1) (by simpa [hdone] using hri1)
        (by simpa [hdone] using hrd0) (by simpa [hdone] using hwr0)).1
      exact hpa'.toFetchMemInv (by dsimp only [stepDecodeEval]; simp [hdone])

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
