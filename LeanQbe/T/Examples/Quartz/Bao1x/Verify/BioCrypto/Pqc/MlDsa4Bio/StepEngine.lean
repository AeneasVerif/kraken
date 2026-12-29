/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.StepEval
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Soundness of the Reflective RV32IMC + BIO Step Engine (`MlDsa4Bio.StepEngine`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

@[expose] public section

private theorem cmv_devWrite_rb {c : BioCoreState} {sh : BioSharedState}
    {dst rs : Reg} (hrs : rs.toNat < 16) :
    checkArchReadBlock c sh (.ADD dst .x0 rs) = none := by
  have ⟨hfm, hne30, _⟩ := pure_src_lt16 hrs
  simp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs, hfm, hne30,
    show fifoMaskOfReg .x0 = 0#4 from rfl, BitVec.zero_or, firstEmptyFifo,
    show (some Reg.x0 == some Reg.x30) = false from rfl, Bool.false_or, Bool.false_and]
  rfl

section
variable {img : BioCryptoImage} {minWrW maxWrW : Nat} {cid : CoreId}
  {s s' : DsaSymState} {io : DsaStepIo} {obs : BioObsStep} {popVal : BitVec 32}
  {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr} {op : DsaMiniOp}
  (hm : DsaSymMatches img minWrW maxWrW s c (sh.imems.get cid))
  (hnt : c.trapped = false) (hnp : c.pendingWb = none)
  (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = dsaImgHalfAt img s.pc)
  (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = dsaImgWord32At img s.pc)
  (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
    (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
  (hwf : bioWellFormedInstr d = true) (hng : decNoGpio d = true)
  (hnextPc : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
    BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32))
  (hregsOk : op.regsOk = true) (hopEq : op.toBioOp? = some d.instr.op)
  (hmaSpec : decodeMemAccessSpec (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) =
    op.expectedMemSpec)
  (heval : evalDsaOp img minWrW maxWrW s ⟨s.pc, d.size, op⟩ popVal = some (s', io, obs))

include hm hnt hnp hfh hfw hdec hwf hng hnextPc hregsOk hopEq hmaSpec heval

private theorem evalDsaOp_sound_io
    (hIsIo : match op with
      | .fifoPop .. | .fifoPush .. | .clkRead .. | .setEvMaskCmv ..
      | .evWait .. | .evSet .. | .evClr .. => True | _ => False) :
    DsaStepResult img minWrW maxWrW cid s' io obs c sh := by
  have hnextLt : (s.pc + d.size) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmaNone : op.expectedMemSpec = none → bioCoreMemAccess cid c sh = none := fun h => by
    simp only [bioCoreMemAccess, hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec, h]
  have hclean : ∀ e, stepCore cid c sh e = stepCoreCleanOp cid c sh e d.instr.op d.size :=
    fun e => stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf
  cases op with
  | fifoPop rd fid isCmv =>
    simp only [DsaMiniOp.regsOk, evalDsaOp, Bool.and_eq_true, decide_eq_true_eq,
      Option.some.injEq, Prod.mk.injEq] at hregsOk heval
    obtain ⟨hrd0, hrd16⟩ := hregsOk
    rcases heval with ⟨rfl, rfl, rfl⟩
    cases isCmv <;> simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    · refine ⟨fun hemp e => stepCore_fifoPop_blocked_empty e hnt hnp hdec hwf hopEq.symm hemp,
        fun rest hent clk => ?_⟩
      have hio := coreIoExec_fifoPop clk hnt hnp hdec hwf hopEq.symm hrd0 hrd16 hent
      dsimp only at hio
      rw [hnextPc] at hio
      have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
        rw [hclean, ← hopEq]
        exact congrArg (fun x => x.2.2) (stepCoreCleanOp_mv_popFifo_ok cid c sh _ fid rd d.size
          hrd0 hrd16 (by simp [BioFifo.readable, hent]))
      exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNone rfl) hm.2.2.1,
        dsaSymMatches_setRegOpt (some popVal) (fun _ h => Option.some.inj h) hm hrd0 hrd16 hnextLt,
        rfl, rfl, rfl⟩
    · refine ⟨fun hemp e => stepCore_cmv_fifoPop_blocked e hnt hnp hdec hwf hopEq.symm hemp,
        fun rest hent clk => ?_⟩
      have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                    regs := c.regs.set rd popVal },
           { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := fun e => by
        rw [stepCore_cmv_fifoPop_ok e hnt hnp hdec hwf hopEq.symm hrd0 hrd16 hent, hnextPc]
      have hco := coreObsExec_rw_obs (coreObsExec_of_step (ops := [.fifoPop fid popVal]) clk hnt
        hst (noGpioAccess_of_decNoGpio hnt hnp hdec hng) (sharedCommStateEq_refl _) rfl
        (fun _ _ => rfl) (hmaNone rfl)) hm.2.2.1
      exact ⟨_, _, hco,
        dsaSymMatches_setRegOpt (some popVal) (fun _ h => Option.some.inj h) hm hrd0 hrd16 hnextLt,
        rfl, rfl, rfl⟩
  | fifoPush fid rs isCmv =>
    have hrs : rs.toNat < 16 := by simpa [DsaMiniOp.regsOk] using hregsOk
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some v =>
      simp only [hgr, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      have hrv : c.regs.get rs = v := hm.2.2.2.2.2.2.1 rs hrs v hgr
      cases isCmv <;> simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
      · refine ⟨fun hf e => stepCore_fifoPush_blocked_full e hnt hnp hdec hwf hopEq.symm hrs hf,
          fun hw clk => ?_⟩
        have hio := coreIoExec_fifoPush clk hnt hnp hdec hwf hopEq.symm hrs hw
        dsimp only at hio
        rw [hnextPc, hrv] at hio
        have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
          rw [hclean, ← hopEq]
          exact congrArg (fun x => x.2.2) (stepCoreCleanOp_mv_pushFifo_ok cid c sh _ fid rs d.size
            hrs hw)
        exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNone rfl) hm.2.2.1,
          dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩
      · refine ⟨fun hf e => stepCore_cmv_fifoPush_blocked e hnt hnp hdec hwf hopEq.symm hrs hf,
          fun hw clk => ?_⟩
        have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) },
             { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }, .stepped) :=
          fun e => by
            rw [stepCore_cmv_fifoPush_ok e hnt hnp hdec hwf hopEq.symm hrs hw, hnextPc, hrv]
        have hco := coreObsExec_rw_obs (coreObsExec_of_step (ops := [.fifoPush fid v]) clk hnt
          hst (noGpioAccess_of_decNoGpio hnt hnp hdec hng) (sharedCommStateEq_refl _) rfl
          (fun _ _ => rfl) (hmaNone rfl)) hm.2.2.1
        exact ⟨_, _, hco, dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩
  | clkRead rd isCmv =>
    simp only [DsaMiniOp.regsOk, evalDsaOp, Bool.and_eq_true, decide_eq_true_eq,
      Option.some.injEq, Prod.mk.injEq] at hregsOk heval
    obtain ⟨hrd0, hrd16⟩ := hregsOk
    rcases heval with ⟨rfl, rfl, rfl⟩
    intro clk
    cases isCmv <;> simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    · have hio := coreIoExec_clkRead clk hnt hnp hdec hwf hopEq.symm hrd0 hrd16
      dsimp only at hio
      rw [hnextPc] at hio
      have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
        rw [hclean, ← hopEq, stepCoreCleanOp_readClkId cid c sh _ rd d.size hrd0 hrd16]
      exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNone rfl) hm.2.2.1,
        dsaSymMatches_setRegOpt none (fun _ h => nomatch h) hm hrd0 hrd16 hnextLt, rfl, rfl, rfl⟩
    · have hstep := stepCore_cmv_clkRead_ok { quantum := false, clkCount := clk } hnt hnp hdec hwf
        hopEq.symm hrd0 hrd16
      dsimp only at hstep
      rw [hnextPc] at hstep
      have hio : CoreIoExec cid c sh [clk]
          { c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                   regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ clk) }
          sh [.clkRead ((BitVec.ofNat 2 cid.val) ++ clk)] [c.pc] :=
        CoreIoExec.single (by
            rw [hstep]
            exact ⟨rfl, rfl⟩) hnt
          (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
            (by
              rw [hstep]
              rintro ⟨⟩)
            (by
              rw [hstep]
              rintro ⟨⟩))
          (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_decNoGpio hnt hnp hdec hng))
          (sharedCommStateEq_refl sh) rfl (fun _ _ => rfl)
      exact ⟨_, _, coreObsExec_of_io_single hio (by rw [hstep]) (hmaNone rfl) hm.2.2.1,
        dsaSymMatches_setRegOpt none (fun _ h => nomatch h) hm hrd0 hrd16 hnextLt, rfl, rfl, rfl⟩
  | setEvMaskCmv rs =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, evalDsaOp, decide_eq_true_eq,
      Option.some.injEq, Prod.mk.injEq] at hregsOk hopEq heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    intro clk
    have hio := coreIoExec_cmv_setEvMask clk hnt hnp hdec hwf hopEq.symm hregsOk
    dsimp only at hio
    rw [hnextPc] at hio
    have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
      rw [hclean, ← hopEq]
      exact stepCoreCleanOp_cmv_status (by decide) (cmv_devWrite_rb hregsOk) rfl
    refine ⟨_, _, coreObsExec_of_io_single hio hst (hmaNone rfl) hm.2.2.1,
      ⟨hm.1, hm.2.1, rfl, hnextLt, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
       fun r' hr' w hw => by
         cases r' <;> first | exact absurd hr' (by decide) | exact hm.2.2.2.2.2.2.1 _ hr' w hw,
       hm.2.2.2.2.2.2.2.1, fun w hw => hm.2.2.2.2.2.2.1 rs hregsOk w hw⟩,
      fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | evWait rd isCmv =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    obtain ⟨hrd0, hrd16⟩ := hregsOk
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hm32 : s.x27 with
    | none => simp [hm32] at heval
    | some m32 =>
      simp only [hm32, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      have hem : c.eventMask = m32 := hm.2.2.2.2.2.2.2.2 m32 hm32
      have hPack : ∀ clk
          (hio : CoreIoExec cid c sh [clk]
            { c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                     regs := c.regs.set rd sh.aggregatedEvents }
            sh [.evWait c.eventMask sh.aggregatedEvents] [c.pc]),
          (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped →
          ∃ c' sh', CoreObsExec cid c sh [clk] c' sh' [.evWait m32 sh.aggregatedEvents] [c.pc]
              [{ pc := BitVec.ofNat 32 s.pc, memAccess := none, status := some .stepped }] ∧
            DsaSymMatches img minWrW maxWrW
              { s.setReg rd none with pc := (s.pc + d.size) % 2 ^ 32 } c'
              (sh'.imems.get cid) ∧
            sh'.imems = sh.imems ∧ sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits :=
        fun clk hio hst =>
          ⟨_, _, coreObsExec_of_io_single (hem ▸ hio) hst (hmaNone rfl) hm.2.2.1,
            dsaSymMatches_setRegOpt (v := sh.aggregatedEvents) none (fun _ h => nomatch h) hm hrd0
              hrd16 hnextLt, rfl, rfl, rfl⟩
      cases isCmv <;> simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
      · refine ⟨fun hnz hz e => stepCore_evWait_blocked e hnt hnp hdec hwf hopEq.symm
            (hem ▸ hnz) (hem ▸ hz), fun hrdy clk => ?_⟩
        have hrdy' := hem ▸ hrdy
        have hio := coreIoExec_evWait clk hnt hnp hdec hwf hopEq.symm hrd0 hrd16 hrdy'
        dsimp only at hio
        rw [hnextPc] at hio
        exact hPack clk hio (by rw [hclean, ← hopEq,
          stepCoreCleanOp_eventWait_ok cid c sh _ rd d.size hrd0 hrd16 hrdy'])
      · refine ⟨fun hnz hz e => stepCore_cmv_evWait_blocked e hnt hnp hdec hwf hopEq.symm
            (hem ▸ hnz) (hem ▸ hz), fun hrdy clk => ?_⟩
        have hrdy' := hem ▸ hrdy
        have hio := coreIoExec_cmv_evWait clk hnt hnp hdec hwf hopEq.symm hrd0 hrd16 hrdy'
        dsimp only at hio
        rw [hnextPc] at hio
        exact hPack clk hio (by
          rw [hclean, ← hopEq]
          have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
            unfold checkArchReadBlock
            rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
              show firstEmptyFifo sh 0#4 = none from rfl,
              show archEventRd (.ADD rd .x0 .x30) = true from rfl]
            rcases hrdy' with h | h <;> simp [h]
          exact stepCoreCleanOp_cmv_status hrd0 hrb ((pure_rd_lt16_ne0 hrd0 hrd16).2.1 _ _))
  | evSet rs isCmv | evClr rs isCmv =>
    have hrs : rs.toNat < 16 := by simpa [DsaMiniOp.regsOk] using hregsOk
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some v =>
      simp only [hgr, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      have hrv := hm.2.2.2.2.2.2.1 rs hrs v hgr
      intro clk
      cases isCmv <;> simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
      · first
        | (have hio := coreIoExec_evSet clk hnt hnp hdec hwf hopEq.symm hrs
           dsimp only at hio
           rw [hnextPc, hrv] at hio
           exact ⟨_, _, coreObsExec_of_io_single hio (by rw [hclean, ← hopEq,
               stepCoreCleanOp_mv_deviceWrite cid c sh _ .x28 rs d.size (by decide) rfl hrs])
             (hmaNone rfl) hm.2.2.1, dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩)
        | (have hio := coreIoExec_evClr clk hnt hnp hdec hwf hopEq.symm hrs
           dsimp only at hio
           rw [hnextPc, hrv] at hio
           exact ⟨_, _, coreObsExec_of_io_single hio (by rw [hclean, ← hopEq,
               stepCoreCleanOp_mv_deviceWrite cid c sh _ .x29 rs d.size (by decide) rfl hrs])
             (hmaNone rfl) hm.2.2.1, dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩)
      · first
        | (have hio := coreIoExec_cmv_evSet clk hnt hnp hdec hwf hopEq.symm hrs
           dsimp only at hio
           rw [hnextPc, hrv] at hio
           exact ⟨_, _, coreObsExec_of_io_single hio (by
               rw [hclean, ← hopEq]
               exact stepCoreCleanOp_cmv_status (by decide) (cmv_devWrite_rb hrs) rfl)
             (hmaNone rfl) hm.2.2.1, dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩)
        | (have hio := coreIoExec_cmv_evClr clk hnt hnp hdec hwf hopEq.symm hrs
           dsimp only at hio
           rw [hnextPc, hrv] at hio
           exact ⟨_, _, coreObsExec_of_io_single hio (by
               rw [hclean, ← hopEq]
               exact stepCoreCleanOp_cmv_status (by decide) (cmv_devWrite_rb hrs) rfl)
             (hmaNone rfl) hm.2.2.1, dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩)
  | _ => exact hIsIo.elim

private theorem evalDsaOp_sound (hfit : img.imageBytes ≤ 4096) (h1024 : maxWrW ≤ 1024)
    (hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 s.pc) :
    DsaStepResult img minWrW maxWrW cid s' io obs c sh := by
  have hnextLt : (s.pc + d.size) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmaNone : op.expectedMemSpec = none → bioCoreMemAccess cid c sh = none := fun h => by
    simp only [bioCoreMemAccess, hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec, h]
  have hUn : ∀ {rs : Reg} {f : BitVec 32 → BitVec 32}, rs.toNat < 16 →
      ∀ w, (s.getReg rs).map f = some w → f (c.regs.get rs) = w := by
    intro rs f hrs w hw
    cases hgr : s.getReg rs with
    | none => simp [hgr] at hw
    | some rv =>
      simp only [hgr, Option.map_some, Option.some.injEq] at hw
      rw [← hw, hm.2.2.2.2.2.2.1 rs hrs rv hgr]
  have hBin : ∀ {r1 r2 : Reg} {f : BitVec 32 → BitVec 32 → BitVec 32},
      r1.toNat < 16 → r2.toNat < 16 →
      ∀ w, (match s.getReg r1, s.getReg r2 with
        | some v1, some v2 => some (f v1 v2) | _, _ => none) = some w →
      f (c.regs.get r1) (c.regs.get r2) = w := by
    intro r1 r2 f hr1 hr2 w hw
    cases hg1 : s.getReg r1 <;> cases hg2 : s.getReg r2 <;> simp only [hg1, hg2] at hw
    · cases hw
    · cases hw
    · cases hw
    · rw [← Option.some.inj hw, hm.2.2.2.2.2.2.1 r1 hr1 _ hg1, hm.2.2.2.2.2.2.1 r2 hr2 _ hg2]
  have hclean : ∀ e, stepCore cid c sh e =
      stepCoreCleanOp cid c sh e d.instr.op d.size :=
    fun e => stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf
  have hRegStep : ∀ {rd : Reg} {v : BitVec 32} {vo : Option (BitVec 32)},
      rd ≠ .x0 → rd.toNat < 16 → op.expectedMemSpec = none →
      (∀ e, stepCore cid c sh e =
        ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32), regs := c.regs.set rd v },
         sh, .stepped)) →
      (∀ w, vo = some w → v = w) →
      DsaStepResult img minWrW maxWrW cid
        { s.setReg rd vo with pc := (s.pc + d.size) % 2 ^ 32 }
        .pure { pc := BitVec.ofNat 32 s.pc, memAccess := none, status := some .stepped } c sh :=
    fun hrd0 hrd16 hma hst hv => by
      rw [← hm.2.2.1]
      exact pure_step_pack hnt hnp hdec hng hst (hmaNone hma)
        (dsaSymMatches_setRegOpt _ hv hm hrd0 hrd16 hnextLt)
  have hBranch : ∀ {r1 r2 : Reg} {imm : Int64} {cond : BitVec 32 → BitVec 32 → Bool},
      r1.toNat < 16 → r2.toNat < 16 → op.expectedMemSpec = none →
      (∀ v1 v2, s.getReg r1 = some v1 → s.getReg r2 = some v2 →
        ∀ e, stepCore cid c sh e =
          ({ c with pc := if cond v1 v2 then
              (BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
            else BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) }, sh, .stepped)) →
      (match s.getReg r1, s.getReg r2 with
        | some v1, some v2 =>
          some ({ s with pc := if cond v1 v2 then
              ((BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat
            else (s.pc + d.size) % 2 ^ 32 },
            DsaStepIo.pure,
            ({ pc := BitVec.ofNat 32 s.pc, memAccess := none,
               status := some .stepped } : BioObsStep))
        | _, _ => none) = some (s', io, obs) →
      DsaStepResult img minWrW maxWrW cid s' io obs c sh := by
    intro r1 r2 imm cond hr1 hr2 hma hst hev
    cases hg1 : s.getReg r1 <;> cases hg2 : s.getReg r2 <;> simp only [hg1, hg2] at hev
    · cases hev
    · cases hev
    · cases hev
    · rename_i v1 v2
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [← hm.2.2.1]
      refine pure_step_pack hnt hnp hdec hng (hst v1 v2 hg1 hg2) (hmaNone hma) ?_
      cases hc : cond v1 v2 with
      | true =>
        let tgt := (BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
        have hres := dsaSymMatches_pcOnly hm tgt.isLt
        rw [show BitVec.ofNat 32 tgt.toNat = tgt by simp [BitVec.ofNat_toNat]] at hres
        simp only [↓reduceIte, hm.2.2.1]
        exact hres
      | false => simpa [hc] using dsaSymMatches_pcOnly hm hnextLt
  have hAddr : ∀ {base : Reg} {off : Int64} {bv : BitVec 32},
      base.toNat < 16 → s.getReg base = some bv →
      (bv + off.toBitVec.setWidth 32).toNat % 4 = 0 →
      c.regs.get base + off.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (4 * ((bv + off.toBitVec.setWidth 32).toNat / 4)) := by
    intro base off bv hb hgb hmod
    rw [hm.2.2.2.2.2.2.1 base hb bv hgb]
    apply BitVec.eq_of_toNat_eq
    change (bv + off.toBitVec.setWidth 32).toNat =
      (4 * ((bv + off.toBitVec.setWidth 32).toNat / 4)) % 2 ^ 32
    omega
  cases op with
  | halt => simp [DsaMiniOp.toBioOp?] at hopEq
  | lui rd imm =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, evalDsaOp, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hregsOk hopEq heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng (c' := { writePureReg c rd
        (imm.toBitVec.setWidth 32 <<< 12) with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) })
      (fun e => by rw [hclean, ← hopEq, stepClean_lui _ _ _ _ _ _ _ hregsOk.1 hregsOk.2, hnextPc])
      (hmaNone rfl)
      (dsaSymMatches_setPureOpt _ (fun _ h => Option.some.inj h) hm hregsOk.1 hregsOk.2 hnextLt)
  | auipc rd imm =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, evalDsaOp, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hregsOk hopEq heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    exact hRegStep hregsOk.1 hregsOk.2 rfl
      (fun e => by
        rw [hclean, ← hopEq, stepClean_auipc _ _ _ _ _ _ _ hregsOk.1 hregsOk.2, hnextPc, hpcAl])
      (fun _ h => Option.some.inj h)
  | addi rd rs imm =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, evalDsaOp, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hregsOk hopEq heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng
      (c' := { writePureReg c rd (readPureReg c rs + imm.toBitVec.setWidth 32) with
               pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) })
      (fun e => by
        rw [hclean, ← hopEq,
          stepClean_addi _ _ _ _ _ _ _ _ hregsOk.1.1 hregsOk.1.2 hregsOk.2, hnextPc])
      (hmaNone rfl)
      (dsaSymMatches_setPureOpt _ (fun w hw => by
        cases hgr : s.getReg rs with
        | none => simp [hgr] at hw
        | some rv =>
          simp only [hgr, Option.map_some, Option.some.injEq] at hw
          rw [← hw, dsaSymMatches_readPure hm hregsOk.2 hgr]) hm hregsOk.1.1 hregsOk.1.2 hnextLt)
  | andi rd rs imm | sltiu rd rs imm =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, evalDsaOp, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hregsOk hopEq heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    exact hRegStep hregsOk.1.1 hregsOk.1.2 rfl (fun e => by
      first
      | rw [hclean, ← hopEq,
          stepClean_andi _ _ _ _ _ _ _ _ hregsOk.1.1 hregsOk.1.2 hregsOk.2, hnextPc]
      | rw [hclean, ← hopEq,
          stepClean_sltiu _ _ _ _ _ _ _ _ hregsOk.1.1 hregsOk.1.2 hregsOk.2, hnextPc])
      (hUn hregsOk.2)
  | srli rd rs shamt | slli rd rs shamt =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, evalDsaOp, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hregsOk hopEq heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    exact hRegStep hregsOk.1.1.1 hregsOk.1.1.2 rfl (fun e => by
      rw [hclean, ← hopEq, ← hnextPc]
      first
      | exact stepClean_shift_imm cid c sh e false rd rs shamt d.size
          hregsOk.1.1.1 hregsOk.1.1.2 hregsOk.1.2 hregsOk.2
      | exact stepClean_shift_imm cid c sh e true rd rs shamt d.size
          hregsOk.1.1.1 hregsOk.1.1.2 hregsOk.1.2 hregsOk.2) (hUn hregsOk.1.2)
  | add rd r1 r2 | sub rd r1 r2 =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, evalDsaOp, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hregsOk hopEq heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    exact hRegStep hregsOk.1.1.1 hregsOk.1.1.2 rfl (fun e => by
      rw [hclean, ← hopEq, ← hnextPc]
      first
      | exact stepClean_add_sub cid c sh e true rd r1 r2 d.size
          hregsOk.1.1.1 hregsOk.1.1.2 hregsOk.1.2 hregsOk.2
      | exact stepClean_add_sub cid c sh e false rd r1 r2 d.size
          hregsOk.1.1.1 hregsOk.1.1.2 hregsOk.1.2 hregsOk.2) (hBin hregsOk.1.2 hregsOk.2)
  | lw rd base off =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq] at hregsOk hopEq
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgb : s.getReg base with
    | none => simp [hgb] at heval
    | some bv =>
      rw [hgb] at heval
      let addr := bv + off.toBitVec.setWidth 32
      by_cases hal : (addr.toNat % 4 == 0 && decide (addr.toNat < 4096)) = true
      · simp only [addr] at hal
        simp only [hal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
        have hmaEq : bioCoreMemAccess cid c sh = some (false, addr, 4) := by
          simp only [bioCoreMemAccess, hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec,
            DsaMiniOp.expectedMemSpec]
          rw [bioGprVal_eq_get_lt16 c base hregsOk.2, hm.2.2.2.2.2.2.1 base hregsOk.2 bv hgb]
        rw [← hm.2.2.1]
        refine pure_step_pack hnt hnp hdec hng (fun e => by
            rw [hclean, ← hopEq,
              stepClean_lw _ _ _ _ _ _ _ _ (addr.toNat / 4) hregsOk.1.1 hregsOk.1.2 hregsOk.2
                (by
                    dsimp only [addr]
                    omega) (hAddr hregsOk.2 hgb hal.1), hnextPc]) hmaEq
          (dsaSymMatches_setRegOpt _ (fun w hw => by
            dsimp only [addr] at hw ⊢
            cases hlm : memLookup s.mem ((bv + off.toBitVec.setWidth 32).toNat / 4) with
            | some ov =>
              rw [hlm] at hw
              exact (hm.2.1 _ ov hlm).2.2 w hw
            | none =>
              rw [hlm] at hw
              by_cases hltImg : (bv + off.toBitVec.setWidth 32).toNat / 4 < img.imageBytes / 4
              · simp only [hltImg, ↓reduceIte, Option.some.injEq] at hw
                exact hw ▸ hm.1 _ hltImg hlm
              · simp only [hltImg, ↓reduceIte] at hw
                cases hw) hm hregsOk.1.1 hregsOk.1.2 hnextLt)
      · simp only [addr] at hal
        simp only [hal] at heval
        cases heval
  | sw rs base off =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq] at hregsOk hopEq
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgb : s.getReg base with
    | none => simp [hgb] at heval
    | some bv =>
      rw [hgb] at heval
      let addr := bv + off.toBitVec.setWidth 32
      let idx := addr.toNat / 4
      by_cases hal : (addr.toNat % 4 == 0 && decide (addr.toNat < 4096) &&
          decide (minWrW ≤ idx) && decide (idx < maxWrW)) = true
      · simp only [idx, addr] at hal
        simp only [hal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
        obtain ⟨⟨⟨hmod4, h4096⟩, hminW⟩, hmaxW⟩ := hal
        have hidx1024 : idx < 1024 := by
          dsimp only [idx, addr]
          omega
        have hmaEq : bioCoreMemAccess cid c sh = some (true, addr, 4) := by
          simp only [bioCoreMemAccess, hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec,
            DsaMiniOp.expectedMemSpec]
          rw [bioGprVal_eq_get_lt16 c base hregsOk.2, hm.2.2.2.2.2.2.1 base hregsOk.2 bv hgb]
        intro clk
        let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 idx) (c.regs.get rs)
        have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) },
             { sh with imems := sh.imems.set cid im' }, .stepped) := fun e => by
          rw [hclean, ← hopEq,
            stepClean_sw _ _ _ _ _ _ _ _ idx hregsOk.1 hregsOk.2 hidx1024
              (hAddr hregsOk.2 hgb hmod4), hnextPc]
        have hco := coreObsExec_of_step (ops := []) clk hnt hstep
          (noGpioAccess_of_decNoGpio hnt hnp hdec hng) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
          (fun o ho => Vec4.get_set_of_ne sh.imems ho.symm _) hmaEq
        refine ⟨_, _, coreObsExec_rw_obs hco hm.2.2.1, ?_, ?_,
          fun o ho => Vec4.get_set_of_ne sh.imems ho.symm _, rfl, rfl⟩
        · rw [Vec4.get_set_same]
          exact dsaSymMatches_writeMem (s.getReg rs)
            (fun w hw => hm.2.2.2.2.2.2.1 rs hregsOk.1 w hw) hm hfit hminW hmaxW h1024 hnextLt
        · intro w hout hw1024
          rw [Vec4.get_set_same]
          exact WordMem.readWord_writeWord_ne _ (fun hEq => by
            have hn := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx1024,
              Nat.mod_eq_of_lt hw1024] at hn
            dsimp only [idx, addr] at hn
            omega) _
      · simp only [idx, addr] at hal
        simp only [hal] at heval
        cases heval
  | jal rd imm =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, evalDsaOp, decide_eq_true_eq,
      Option.some.injEq, Prod.mk.injEq] at hregsOk hopEq heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    let tgt := (BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng (fun e => by
        rw [hclean, ← hopEq, stepClean_jal _ _ _ _ _ _ _ hregsOk, hnextPc, hpcAl])
      (hmaNone rfl) ?_
    by_cases h0 : rd = .x0
    · subst h0
      have hres := dsaSymMatches_pcOnly hm tgt.isLt
      rw [show BitVec.ofNat 32 tgt.toNat = tgt by simp [BitVec.ofNat_toNat]] at hres
      simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, hm.2.2.1]
      exact hres
    · have hres := dsaSymMatches_setRegOpt (some (BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32)))
        (fun _ h => Option.some.inj h) hm h0 hregsOk tgt.isLt
      rw [show BitVec.ofNat 32 tgt.toNat = tgt by simp [BitVec.ofNat_toNat]] at hres
      simp only [reg_beq_x0_false' h0, Bool.false_eq_true, ↓reduceIte, hm.2.2.1]
      exact hres
  | jalr rs =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, decide_eq_true_eq,
      Option.some.injEq] at hregsOk hopEq
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some rv =>
      simp only [hgr, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      let tgt := rv &&& ~~~1#32
      rw [← hm.2.2.1]
      refine pure_step_pack hnt hnp hdec hng (fun e => by
          rw [hclean, ← hopEq, stepClean_jalr_x0 _ _ _ _ _ _ hregsOk,
            hm.2.2.2.2.2.2.1 rs hregsOk rv hgr]) (hmaNone rfl) ?_
      have hres := dsaSymMatches_pcOnly hm tgt.isLt
      rwa [show BitVec.ofNat 32 tgt.toNat = tgt by simp [BitVec.ofNat_toNat]] at hres
  | beq r1 r2 imm | bne r1 r2 imm =>
    simp only [DsaMiniOp.regsOk, DsaMiniOp.toBioOp?, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq] at hregsOk hopEq
    exact hBranch hregsOk.1 hregsOk.2 rfl (fun v1 v2 hg1 hg2 e => by
      first
      | rw [hclean, ← hopEq, stepClean_beq _ _ _ _ _ _ _ _ hregsOk.1 hregsOk.2,
          hm.2.2.2.2.2.2.1 r1 hregsOk.1 v1 hg1, hm.2.2.2.2.2.2.1 r2 hregsOk.2 v2 hg2,
          hnextPc, hpcAl]
      | rw [hclean, ← hopEq, stepClean_bne _ _ _ _ _ _ _ _ hregsOk.1 hregsOk.2,
          hm.2.2.2.2.2.2.1 r1 hregsOk.1 v1 hg1, hm.2.2.2.2.2.2.1 r2 hregsOk.2 v2 hg2,
          hnextPc, hpcAl]) heval
  | fifoPop _ _ _ | fifoPush _ _ _ | clkRead _ _ | setEvMaskCmv _
  | evWait _ _ | evSet _ _ | evClr _ _ =>
    exact evalDsaOp_sound_io hm hnt hnp hfh hfw hdec hwf hng hnextPc hregsOk hopEq hmaSpec
      heval trivial

end

theorem evalDsaStep_sound {img : BioCryptoImage} {minWrW maxWrW : Nat} {cid : CoreId}
    {s s' : DsaSymState} {io : DsaStepIo} {obs : BioObsStep} {popVal : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState}
    (hfit : img.imageBytes ≤ 4096) (h1024 : maxWrW ≤ 1024)
    (heval : evalDsaStep img minWrW maxWrW s popVal = some (s', io, obs))
    (hm : DsaSymMatches img minWrW maxWrW s c (sh.imems.get cid)) :
    DsaStepResult img minWrW maxWrW cid s' io obs c sh := by
  unfold evalDsaStep at heval
  cases htr : s.trapped with
  | true => simp [htr] at heval
  | false =>
    simp only [htr, Bool.false_eq_true, ↓reduceIte] at heval
    have hnt : c.trapped = false := hm.2.2.2.2.1.trans htr
    have hnp : c.pendingWb = none := hm.2.2.2.2.2.1
    cases hlu : (memLookup s.mem (s.pc / 4) != none ||
        memLookup s.mem ((s.pc + 2) / 4) != none) with
    | true => simp [hlu] at heval
    | false =>
      simp only [hlu, Bool.false_eq_true, ↓reduceIte] at heval
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hlu
      cases hms : decodeDsaMiniStep img s.pc with
      | none => simp [hms] at heval
      | some ms =>
        rw [hms] at heval
        unfold decodeDsaMiniStep at hms
        by_cases hbd : (s.pc % 2 == 0 && s.pc + 4 ≤ 4 * (img.imageBytes / 4)) = true
        · simp only [hbd, ↓reduceIte] at hms
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbd
          obtain ⟨heven, hpcBd⟩ := hbd
          have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 s.pc :=
            hm.2.2.1 ▸ pc32_of_even_nat s.pc heven hm.2.2.2.1
          have hw0 := hm.1 (s.pc / 4) (by omega) hlu.1
          have hw1 := hm.1 ((s.pc + 2) / 4) (by omega) hlu.2
          have hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = dsaImgHalfAt img s.pc :=
            hpcAl ▸ bioFetchHalf_of_word heven (by omega) hw0
          have hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = dsaImgWord32At img s.pc :=
            hpcAl ▸ bioFetchWord32_of_words heven (by omega) hw0 hw1
          cases hdecRaw : bioDecode (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) with
          | none =>
            rw [hdecRaw] at hms
            by_cases hma0 : (decodeMemAccessSpec (dsaImgHalfAt img s.pc)
                (dsaImgWord32At img s.pc) == none) = true
            · simp only [hma0, ↓reduceIte, Option.some.injEq] at hms
              subst hms
              simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
              rcases heval with ⟨rfl, rfl, rfl⟩
              intro clk
              have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
                  (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by rw [hfh, hfw, hdecRaw]
              have hmaNone : bioCoreMemAccess cid c sh = none := by
                simp only [bioCoreMemAccess, hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw,
                  beq_iff_eq.mp hma0]
              have hobs : bioCoreObsTrace cid c sh (nonQuantumEnvs [clk]) =
                  [{ pc := BitVec.ofNat 32 s.pc, memAccess := none, status := some .trapped }] := by
                simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreObsTrace,
                  hmaNone, hm.2.2.1]
                unfold stepCore
                simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, ← hm.2.2.1, hdec]
              exact ⟨{ c with trapped := true }, sh,
                ⟨coreIoExec_halt_trap (cid := cid) clk hnt hnp hdec, hobs⟩,
                ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, rfl, hnp, hm.2.2.2.2.2.2.1,
                 hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩, rfl, rfl, rfl⟩
            · simp [hma0] at hms
          | some d =>
            rw [hdecRaw] at hms
            by_cases hwfAll : (bioWellFormedInstr d && decNoGpio d &&
                (d.size == 2 || d.size == 4)) = true
            · simp only [hwfAll, ↓reduceIte] at hms
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwfAll
              obtain ⟨⟨hwf, hng⟩, hsz⟩ := hwfAll
              cases hcl : classifyBioOp d.instr.op with
              | none => simp [hcl] at hms
              | some op =>
                rw [hcl] at hms
                by_cases hchk : (op.regsOk && decide (op.toBioOp? = some d.instr.op) &&
                    decodeMemAccessSpec (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) ==
                      op.expectedMemSpec) = true
                · simp only [hchk, ↓reduceIte, Option.some.injEq] at hms
                  subst hms
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
                  obtain ⟨⟨hregsOk, hopEq⟩, hmaSpec⟩ := hchk
                  have hnextPc : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
                      BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) := by
                    rw [hpcAl]
                    rcases hsz with h | h <;> (
                      rw [h]
                      wnf_omega)
                  exact evalDsaOp_sound hm hnt hnp hfh hfw (by rw [hfh, hfw, hdecRaw])
                    hwf hng hnextPc hregsOk hopEq hmaSpec heval hfit h1024 hpcAl
                · simp [hchk] at hms
            · simp [hwfAll] at hms
        · simp [hbd] at hms

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
