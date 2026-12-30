/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.StepEngineFifo
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Straight-Line Block Execution Lifter (`P256.Verify4Bio.StepEngineBlock`)

Dispatches `opToMegaMini?` onto the clean-op step lemmas of `StepEngineCore` and
`StepEngineFifo`, yielding `coreIoExec_of_megaBlock`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg fifoReg regToFifoId? bv32_even_and_not1)
open Kraken.RISCV

@[expose] public section

private theorem execMegaMini_inv_pres (cid : CoreId) (op : MegaMiniOp) (sz : Nat)
    (c : CSt) (im : Imem) (pops : L32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded cid im)
    (hpre : MegaMiniPre cid op c pops) :
    let (c', im', _, _) := execMegaMini op sz c im pops
    c'.trapped = false ∧ c'.pendingWb = none ∧ MegaImemLoaded cid im' := by
  have hsreg_inv : ∀ r v, ({ setSReg c r v with pc := c.pc + w32 sz }).trapped = false ∧
      ({ setSReg c r v with pc := c.pc + w32 sz }).pendingWb = none := fun r v => by
    cases r <;> exact ⟨hnt, hnp⟩
  cases op with
  | nop | fifoPush _ _ | fifoPushZero _ | lwFifo _ _ _ | evSet _ | evClr _ =>
    exact ⟨hnt, hnp, hld⟩
  | bin _ rd _ _ | imm _ rd _ _ | lw rd _ _ | lhu rd _ _ | fifoPop rd _ | fifoPopAdd rd _ _ =>
    exact ⟨(hsreg_inv rd _).1, (hsreg_inv rd _).2, hld⟩
  | sw _ _ _ => exact ⟨hnt, hnp, megaImemLoaded_writeWord_stack hld hpre⟩
  | sh _ _ _ => exact ⟨hnt, hnp, megaImemLoaded_writeHalf_stack hld hpre⟩
  | swFifo _ _ _ => exact ⟨hnt, hnp, megaImemLoaded_writeWord_stack hld hpre.2⟩

private theorem ioStep_pure_noMem {cid : CoreId} {c c' : CSt} {im : Imem} {sh : SSt}
    (him : sh.imems.get cid = im)
    (h : ∀ env, stepCore cid c sh env = (c', sh, .stepped)) :
    IoStepMatches cid .pure c sh (fun c1 im1 => c1 = c' ∧ im1 = im) := fun env =>
  ⟨c', im, by rw [h env, ← him, vec4_set_get_same], rfl, rfl⟩

private theorem ioStep_fifoPush_of_clean {cid : CoreId} {c c' : CSt} {im : Imem} {sh : SSt}
    {fid : FifoId} {v : W32} (him : sh.imems.get cid = im)
    (h : ∀ env, stepCore cid c sh env =
      if (sh.fifos.get fid).writable then
        (c', { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }, .stepped)
      else (c, sh, .blocked (.fifoFull fid))) :
    IoStepMatches cid (.fifoPush fid v) c sh (fun c1 im1 => c1 = c' ∧ im1 = im) :=
  ⟨fun hnw env => Or.inl (by simp only [h env, hnw, Bool.false_eq_true, ↓reduceIte]),
   fun hw env => ⟨c', by simp only [h env, hw, ↓reduceIte], rfl, him⟩⟩

private theorem ioStep_lwFifo_of_clean {cid : CoreId} {c : CSt} {im : Imem} {sh : SSt}
    {fid : FifoId} {v nextPc : W32}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (him : sh.imems.get cid = im)
    (h : ∀ env, stepCore cid c sh env =
      if (sh.fifos.get fid).writable then
        ({ c with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }, .stepped)
      else
        ({ c with pendingWb := some { rd := fifoReg fid, wdata := v, nextPc := nextPc } },
         sh, .blockedWriteback (.fifoFull fid))) :
    IoStepMatches cid (.fifoPush fid v) c sh
      (fun c1 im1 => c1 = { c with pc := nextPc } ∧ im1 = im) :=
  ⟨fun hnw env =>
    Or.inr ⟨{ c with pendingWb := some { rd := fifoReg fid, wdata := v, nextPc := nextPc } },
      by simp only [h env, hnw, Bool.false_eq_true, ↓reduceIte], rfl,
      him ▸ fifoPushLatched_of_pendingWb hnt hnp⟩,
   fun hw env => ⟨{ c with pc := nextPc }, by simp only [h env, hw, ↓reduceIte], rfl, him⟩⟩

private theorem ioStep_fifoPop_of_clean {cid : CoreId} {c : CSt} {c' : W32 → CSt}
    {im : Imem} {sh : SSt} {fid : FifoId} {v : W32} (him : sh.imems.get cid = im)
    (h : ∀ env, stepCore cid c sh env =
      if (sh.fifos.get fid).readable then
        (c' (sh.fifos.get fid).peek,
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)
      else (c, sh, .blocked (.fifoEmpty fid))) :
    IoStepMatches cid (.fifoPop fid v) c sh (fun c1 im1 => c1 = c' v ∧ im1 = im) :=
  ⟨fun hnr env => by simp only [h env, hnr, Bool.false_eq_true, ↓reduceIte],
   fun rest he env => by
    have hread : (sh.fifos.get fid).readable = true := by
      unfold BioFifo.readable
      rw [he]
      rfl
    have hpk : (sh.fifos.get fid).peek = v := by
      unfold BioFifo.peek
      rw [he]
    refine ⟨c' v, im, ?_, rfl, rfl⟩
    simp only [h env, hread, hpk, ↓reduceIte, ← him, vec4_set_get_same]⟩

private theorem some_of_ite_some {p : Prop} [Decidable p] {α : Type} {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h
    injection h with hab
    exact ⟨hp, hab⟩
  · rw [ite_eq_right hp] at h
    cases h

theorem noQuantumAccess_of_cleanOp {cid : CoreId} {c : CSt} {sh : SSt} {op : Operation} {sz : Nat}
    (hstep : stepCore cid c sh {} = stepCoreCleanOp cid c sh {} op sz)
    (hrd : opArchRd op ≠ some .x20) : NoQuantumAccess cid c sh := by
  apply noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30
  all_goals
    rw [hstep]
    unfold stepCoreCleanOp
    cases hrb : checkArchReadBlock c sh op with
    | some r =>
      unfold checkArchReadBlock at hrb
      cases hf : firstEmptyFifo sh (archFifoRdMask op) with
      | some fid => rw [hf] at hrb; cases hrb; simp
      | none =>
        rw [hf] at hrb
        by_cases he : (archEventRd op && (c.eventMask != 0#32) &&
            (c.eventMask &&& sh.aggregatedEvents == 0#32)) = true
        · rw [ite_eq_left he] at hrb; cases hrb; simp
        · rw [ite_eq_right he] at hrb; cases hrb
    | none =>
      dsimp only
      cases execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask op))
          (archEvalRegs cid c sh {} op) (c.pc &&& ~~~1#32) op sz (opArchRd op) with
      | none => simp
      | some res =>
        rcases res with ⟨npc, wb?, shM⟩
        cases hrdEq : opArchRd op with
        | none => simp
        | some rd =>
          cases wb? with
          | none => simp
          | some wdata =>
            have hne20 : rd ≠ .x20 := fun h => hrd (hrdEq.trans (congrArg some h))
            dsimp only
            cases hwb : checkWriteBlock shM {} rd with
            | none => simp
            | some r =>
              have hrne : r ≠ .quantum := by
                cases rd with
                | x20 => exact absurd rfl hne20
                | x16 | x17 | x18 | x19 =>
                  dsimp only [checkWriteBlock] at hwb
                  split at hwb
                  · cases hwb
                  · injection hwb with hr
                    subst hr
                    intro hc
                    cases hc
                | _ => cases hwb
              by_cases hv : archHasSideEffectOrVolatileRead op = true
              · simp [hv, hrne]
              · simp [hv, hrne]

private theorem opToMegaMini_ne_x20 {instrOp : Operation} {op' : MegaMiniOp}
    (h : opToMegaMini? instrOp = some op') : opArchRd instrOp ≠ some .x20 := by
  intro heq
  have hx20w : isWritableSReg .x20 = false := rfl
  have hx20f : regToFifoId? .x20 = none := rfl
  cases instrOp with
  | ADD rd rs1 rs2 =>
    dsimp only [opArchRd, bioDestReg] at heq
    cases rd <;> try cases heq
    dsimp only [opToMegaMini?] at h
    by_cases h1 : (rs1 == .x0) = true
    · rw [ite_eq_left h1] at h
      simp only [show (Reg.x20 == Reg.x28) = false from rfl,
        show (Reg.x20 == Reg.x29) = false from rfl, Bool.false_eq_true, ↓reduceIte, hx20f] at h
      cases hrf2 : regToFifoId? rs2 <;> simp [hrf2, hx20w] at h
    · rw [ite_eq_right h1] at h
      cases hrf2 : regToFifoId? rs2 <;> simp [hrf2, hx20w] at h
  | SUB rd _ _ | XOR rd _ _ | AND rd _ _ | OR rd _ _ | SLTU rd _ _ | SLL rd _ _ | SRL rd _ _
  | MUL rd _ _ | MULH rd _ _ | MULHSU rd _ _ | MULHU rd _ _
  | SLLI rd _ _ | SRLI rd _ _ | SRAI rd _ _ =>
    dsimp only [opArchRd, bioDestReg] at heq
    cases rd <;> try cases heq
    simp [opToMegaMini?, hx20w] at h
  | ADDI rd rs1 ce =>
    dsimp only [opArchRd, bioDestReg] at heq
    cases rd <;> try cases heq
    cases ce with
    | int64 imm =>
      dsimp only [opToMegaMini?] at h
      by_cases h0 : (imm == 0) = true
      · rw [ite_eq_left h0] at h
        simp only [show (Reg.x20 == Reg.x0) = false from rfl, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hx20f] at h
        cases hrf2 : regToFifoId? rs1 <;> simp [hrf2, hx20w] at h
      · rw [ite_eq_right h0] at h
        simp [hx20w] at h
    | _ => simp [opToMegaMini?] at h
  | ANDI rd _ ce | XORI rd _ ce | ORI rd _ ce | SLTIU rd _ ce | LUI rd ce | AUIPC rd ce =>
    dsimp only [opArchRd, bioDestReg] at heq
    cases rd <;> try cases heq
    cases ce <;> simp [opToMegaMini?, hx20w] at h
  | LW rd src =>
    dsimp only [opArchRd, bioDestReg] at heq
    cases rd <;> try cases heq
    rcases src with ⟨_, ce⟩
    cases ce <;> simp [opToMegaMini?, hx20f, hx20w] at h
  | LHU rd src =>
    dsimp only [opArchRd, bioDestReg] at heq
    cases rd <;> try cases heq
    rcases src with ⟨_, ce⟩
    cases ce <;> simp [opToMegaMini?, hx20w] at h
  | SW _ _ | SH _ _ =>
    dsimp only [opArchRd, bioDestReg] at heq
    cases heq
  | _ =>
    dsimp only [opToMegaMini?] at h
    cases h

private theorem ioStep_bin_helper {cid : CoreId} {pc sz : Nat} {bop : MegaBinOp}
    {rd rs1 rs2 : Reg} {c : CSt} {im : Imem} {sh : SSt}
    (hpc : c.pc = w32 pc)
    (hnextPc : ((w32 pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32 = w32 pc + w32 sz)
    (him : sh.imems.get cid = im)
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true)
    (hstepEq : ∀ env, stepCore cid c sh env =
      stepCoreCleanOp cid c sh env (mkMegaBinOp bop rd rs1 rs2) sz) :
    IoStepMatches cid .pure c sh
      (fun c1 im1 =>
        c1 = { setSReg c rd (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2)) with
               pc := c.pc + w32 sz } ∧
        im1 = im) :=
  ioStep_pure_noMem him fun env => by
    rw [hstepEq env, stepCoreCleanOp_sreg_bin cid c sh env bop rd rs1 rs2 sz hrd h1 h2,
      hpc, hnextPc]

private theorem ioStep_of_add (cid : CoreId) (pc sz : Nat) (rd rs1 rs2 : Reg)
    (op' : MegaMiniOp) (c : CSt) (im : Imem) (sh : SSt) (pops : L32)
    (hop : opToMegaMini? (.ADD rd rs1 rs2) = some op')
    (hpc : c.pc = w32 pc)
    (hnextPc : ((w32 pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32 = w32 pc + w32 sz)
    (him : sh.imems.get cid = im)
    (hstepEq : ∀ env, stepCore cid c sh env = stepCoreCleanOp cid c sh env (.ADD rd rs1 rs2) sz) :
    let (c', im', _, io) := execMegaMini op' sz c im pops
    IoStepMatches cid io c sh (fun c1 im1 => c1 = c' ∧ im1 = im') := by
  dsimp only [opToMegaMini?] at hop
  by_cases h10 : (rs1 == .x0) = true
  · rw [ite_eq_left h10] at hop
    have hrs1Eq := reg_beq_eq h10
    subst hrs1Eq
    by_cases h28 : (rd == .x28) = true
    · rw [ite_eq_left h28] at hop
      have hrdEq := reg_beq_eq h28
      subst hrdEq
      obtain ⟨hrs2, rfl⟩ := some_of_ite_some hop
      intro env
      rw [hstepEq, stepCoreCleanOp_evSet cid c sh env rs2 sz hrs2, hpc, hnextPc]
      exact ⟨_, rfl, rfl, him⟩
    · rw [ite_eq_right h28] at hop
      by_cases h29 : (rd == .x29) = true
      · rw [ite_eq_left h29] at hop
        have hrdEq := reg_beq_eq h29
        subst hrdEq
        obtain ⟨hrs2, rfl⟩ := some_of_ite_some hop
        intro env
        rw [hstepEq, stepCoreCleanOp_evClr cid c sh env rs2 sz hrs2, hpc, hnextPc]
        exact ⟨_, rfl, rfl, him⟩
      · rw [ite_eq_right h29] at hop
        cases hrf1 : regToFifoId? rd <;> cases hrf2 : regToFifoId? rs2 <;>
          rw [hrf1, hrf2] at hop <;> dsimp only at hop
        · obtain ⟨hw, rfl⟩ := some_of_ite_some hop
          simp only [Bool.and_eq_true] at hw
          exact ioStep_bin_helper (bop := .add) hpc hnextPc him hw.1 rfl hw.2 hstepEq
        · obtain ⟨hrdW, rfl⟩ := some_of_ite_some hop
          have hrfEq := regToFifoId?_eq_some hrf2
          subst hrfEq
          rename_i fid
          dsimp only [execMegaMini]
          exact ioStep_fifoPop_of_clean
            (c' := fun v => { setSReg c rd v with pc := c.pc + w32 sz }) him fun env => by
            rw [hstepEq, stepCoreCleanOp_fifoPop_add cid c sh env rd fid sz hrdW, hpc, hnextPc]
        · obtain ⟨hrs2, rfl⟩ := some_of_ite_some hop
          have hrfEq := regToFifoId?_eq_some hrf1
          subst hrfEq
          rename_i fid
          exact ioStep_fifoPush_of_clean him fun env => by
            rw [hstepEq, stepCoreCleanOp_fifoPush_add cid c sh env fid rs2 sz hrs2, hpc, hnextPc]
        · cases hop
  · rw [ite_eq_right h10] at hop
    cases hrf2 : regToFifoId? rs2 <;> rw [hrf2] at hop <;> dsimp only at hop
    · obtain ⟨hw, rfl⟩ := some_of_ite_some hop
      simp only [Bool.and_eq_true] at hw
      exact ioStep_bin_helper (bop := .add) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
    · obtain ⟨hw, rfl⟩ := some_of_ite_some hop
      simp only [Bool.and_eq_true] at hw
      have hrfEq := regToFifoId?_eq_some hrf2
      subst hrfEq
      rename_i fid
      dsimp only [execMegaMini]
      exact ioStep_fifoPop_of_clean
        (c' := fun v => { setSReg c rd (getSReg c rs1 + v) with pc := c.pc + w32 sz })
        him fun env => by
        rw [hstepEq, stepCoreCleanOp_fifoPopAdd cid c sh env rd rs1 fid sz hw.1 hw.2, hpc, hnextPc]

private theorem ioStep_of_addi (cid : CoreId) (pc sz : Nat) (rd rs1 : Reg) (imm : Int64)
    (op' : MegaMiniOp) (c : CSt) (im : Imem) (sh : SSt) (pops : L32)
    (hop : opToMegaMini? (.ADDI rd rs1 (.int64 imm)) = some op')
    (hpc : c.pc = w32 pc) (hpcEven : c.pc &&& ~~~1#32 = c.pc)
    (hnextPc : ((w32 pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32 = w32 pc + w32 sz)
    (him : sh.imems.get cid = im)
    (hstepEq : ∀ env, stepCore cid c sh env =
      stepCoreCleanOp cid c sh env (.ADDI rd rs1 (.int64 imm)) sz) :
    let (c', im', _, io) := execMegaMini op' sz c im pops
    IoStepMatches cid io c sh (fun c1 im1 => c1 = c' ∧ im1 = im') := by
  dsimp only [opToMegaMini?] at hop
  by_cases himm0 : (imm == 0) = true
  · rw [ite_eq_left himm0] at hop
    have himmEq : imm = 0 := by simpa [beq_iff_eq] using himm0
    subst himmEq
    by_cases hnop : (rd == .x0 && rs1 == .x0) = true
    · rw [ite_eq_left hnop] at hop
      simp only [Bool.and_eq_true] at hnop
      have hrd0 := reg_beq_eq hnop.1
      have hrs0 := reg_beq_eq hnop.2
      subst hrd0
      subst hrs0
      injection hop with h
      subst h
      exact ioStep_pure_noMem him fun env => by
        rw [hstepEq, stepCoreCleanOp_nop cid c sh env sz, hpc, hnextPc]
    · rw [ite_eq_right hnop] at hop
      cases hrf1 : regToFifoId? rd <;> cases hrf2 : regToFifoId? rs1 <;>
        rw [hrf1, hrf2] at hop <;> dsimp only at hop
      · obtain ⟨hw, rfl⟩ := some_of_ite_some hop
        simp only [Bool.and_eq_true] at hw
        exact ioStep_pure_noMem him fun env => by
          rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .addi rd rs1 0 sz
            (.ADDI rd rs1 (.int64 0)) hpcEven rfl hw.1 hw.2, hpc, hnextPc]
      · obtain ⟨hrdW, rfl⟩ := some_of_ite_some hop
        have hrfEq := regToFifoId?_eq_some hrf2
        subst hrfEq
        rename_i fid
        dsimp only [execMegaMini]
        exact ioStep_fifoPop_of_clean
          (c' := fun v => { setSReg c rd v with pc := c.pc + w32 sz }) him fun env => by
          rw [hstepEq, stepCoreCleanOp_fifoPop_addi cid c sh env rd fid sz hrdW, hpc, hnextPc]
      · by_cases hrs0 : (rs1 == .x0) = true
        · rw [ite_eq_left hrs0] at hop
          have hrsEq := reg_beq_eq hrs0
          subst hrsEq
          injection hop with h
          subst h
          have hrfEq := regToFifoId?_eq_some hrf1
          subst hrfEq
          rename_i fid
          dsimp only [execMegaMini]
          exact ioStep_fifoPush_of_clean him fun env => by
            rw [hstepEq, stepCoreCleanOp_fifoPush_addi cid c sh env fid .x0 sz rfl, hpc, hnextPc,
              show getSReg c .x0 = 0#32 from rfl]
        · rw [ite_eq_right hrs0] at hop
          obtain ⟨hrsS, rfl⟩ := some_of_ite_some hop
          have hrfEq := regToFifoId?_eq_some hrf1
          subst hrfEq
          rename_i fid
          exact ioStep_fifoPush_of_clean him fun env => by
            rw [hstepEq, stepCoreCleanOp_fifoPush_addi cid c sh env fid rs1 sz hrsS, hpc, hnextPc]
      · cases hop
  · rw [ite_eq_right himm0] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_pure_noMem him fun env => by
      rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .addi rd rs1 imm sz
        (.ADDI rd rs1 (.int64 imm)) hpcEven rfl hw.1 hw.2, hpc, hnextPc]

private theorem ioStep_of_opToMegaMini (cid : CoreId) (pc sz : Nat) (instrOp : Operation)
    (op' : MegaMiniOp) (c : CSt) (im : Imem) (sh : SSt) (pops : L32)
    (hop : opToMegaMini? instrOp = some op')
    (hpc : c.pc = w32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcEven : c.pc &&& ~~~1#32 = c.pc)
    (hnextPc : ((w32 pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32 = w32 pc + w32 sz)
    (him : sh.imems.get cid = im) (hpre : MegaMiniPre cid op' c pops)
    (hstepEq : ∀ env, stepCore cid c sh env = stepCoreCleanOp cid c sh env instrOp sz) :
    let (c', im', _, io) := execMegaMini op' sz c im pops
    IoStepMatches cid io c sh (fun c1 im1 => c1 = c' ∧ im1 = im') := by
  cases instrOp with
  | ADD rd rs1 rs2 =>
    exact ioStep_of_add cid pc sz rd rs1 rs2 op' c im sh pops hop hpc hnextPc him hstepEq
  | SUB rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .sub) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | XOR rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .xor) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | AND rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .and) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | OR rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .or) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | SLTU rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .sltu) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | SLL rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .sll) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | SRL rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .srl) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | MUL rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .mul) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | MULH rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .mulh) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | MULHSU rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .mulhsu) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | MULHU rd rs1 rs2 =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true] at hw
    exact ioStep_bin_helper (bop := .mulhu) hpc hnextPc him hw.1.1 hw.1.2 hw.2 hstepEq
  | ADDI rd rs1 ce =>
    cases ce with
    | int64 imm =>
      exact ioStep_of_addi cid pc sz rd rs1 imm op' c im sh pops hop hpc hpcEven hnextPc him hstepEq
    | _ => cases hop
  | ANDI rd rs1 ce =>
    cases ce with
    | int64 imm =>
      dsimp only [opToMegaMini?] at hop
      obtain ⟨hw, rfl⟩ := some_of_ite_some hop
      simp only [Bool.and_eq_true] at hw
      exact ioStep_pure_noMem him fun env => by
        rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .andi rd rs1 imm sz _ hpcEven
          rfl hw.1 hw.2, hpc, hnextPc]
    | _ => cases hop
  | XORI rd rs1 ce =>
    cases ce with
    | int64 imm =>
      dsimp only [opToMegaMini?] at hop
      obtain ⟨hw, rfl⟩ := some_of_ite_some hop
      simp only [Bool.and_eq_true] at hw
      exact ioStep_pure_noMem him fun env => by
        rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .xori rd rs1 imm sz _ hpcEven
          rfl hw.1 hw.2, hpc, hnextPc]
    | _ => cases hop
  | ORI rd rs1 ce =>
    cases ce with
    | int64 imm =>
      dsimp only [opToMegaMini?] at hop
      obtain ⟨hw, rfl⟩ := some_of_ite_some hop
      simp only [Bool.and_eq_true] at hw
      exact ioStep_pure_noMem him fun env => by
        rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .ori rd rs1 imm sz _ hpcEven
          rfl hw.1 hw.2, hpc, hnextPc]
    | _ => cases hop
  | SLTIU rd rs1 ce =>
    cases ce with
    | int64 imm =>
      dsimp only [opToMegaMini?] at hop
      obtain ⟨hw, rfl⟩ := some_of_ite_some hop
      simp only [Bool.and_eq_true] at hw
      exact ioStep_pure_noMem him fun env => by
        rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .sltiu rd rs1 imm sz _ hpcEven
          rfl hw.1 hw.2, hpc, hnextPc]
    | _ => cases hop
  | SLLI rd rs1 shamt =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ioStep_pure_noMem him fun env => by
      rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .slli rd rs1 (Int64.ofNat shamt) sz _
        hpcEven ⟨shamt, hw.1.1, rfl, rfl⟩ hw.1.2 hw.2, hpc, hnextPc]
  | SRLI rd rs1 shamt =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ioStep_pure_noMem him fun env => by
      rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .srli rd rs1 (Int64.ofNat shamt) sz _
        hpcEven ⟨shamt, hw.1.1, rfl, rfl⟩ hw.1.2 hw.2, hpc, hnextPc]
  | SRAI rd rs1 shamt =>
    dsimp only [opToMegaMini?] at hop
    obtain ⟨hw, rfl⟩ := some_of_ite_some hop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ioStep_pure_noMem him fun env => by
      rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .srai rd rs1 (Int64.ofNat shamt) sz _
        hpcEven ⟨shamt, hw.1.1, rfl, rfl⟩ hw.1.2 hw.2, hpc, hnextPc]
  | LUI rd ce =>
    cases ce with
    | int64 imm =>
      dsimp only [opToMegaMini?] at hop
      obtain ⟨hrdW, rfl⟩ := some_of_ite_some hop
      exact ioStep_pure_noMem him fun env => by
        rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .lui rd .x0 imm sz _ hpcEven
          ⟨rfl, rfl⟩ hrdW rfl, hpc, hnextPc]
    | _ => cases hop
  | AUIPC rd ce =>
    cases ce with
    | int64 imm =>
      dsimp only [opToMegaMini?] at hop
      obtain ⟨hrdW, rfl⟩ := some_of_ite_some hop
      exact ioStep_pure_noMem him fun env => by
        rw [hstepEq, stepCoreCleanOp_sreg_imm cid c sh env .auipc rd .x0 imm sz _ hpcEven
          ⟨rfl, rfl⟩ hrdW rfl, hpc, hnextPc]
    | _ => cases hop
  | LW rd src =>
    rcases src with ⟨base, ce⟩
    cases ce with
    | int64 ofs =>
      dsimp only [opToMegaMini?] at hop
      cases hrf : regToFifoId? rd <;> rw [hrf] at hop <;> dsimp only at hop
      · obtain ⟨hw, rfl⟩ := some_of_ite_some hop
        simp only [Bool.and_eq_true] at hw
        exact ioStep_pure_noMem him fun env => by
          rw [hstepEq, stepCoreCleanOp_sreg_lw cid c sh env rd base ofs sz hw.1 hw.2 hpre,
            him, hpc, hnextPc]
      · obtain ⟨hb, rfl⟩ := some_of_ite_some hop
        have hrfEq := regToFifoId?_eq_some hrf
        subst hrfEq
        rename_i fid
        exact ioStep_lwFifo_of_clean hnt hnp him fun env => by
          rw [hstepEq, stepCoreCleanOp_lwFifo cid c sh env fid base ofs sz hb hpre,
            him, hpc, hnextPc]
    | _ => cases hop
  | SW rs2 dst =>
    rcases dst with ⟨base, ce⟩
    cases ce with
    | int64 ofs =>
      dsimp only [opToMegaMini?] at hop
      cases hrf : regToFifoId? rs2 <;> rw [hrf] at hop <;> dsimp only at hop
      · obtain ⟨hw, rfl⟩ := some_of_ite_some hop
        simp only [Bool.and_eq_true] at hw
        intro env
        rw [hstepEq, stepCoreCleanOp_sreg_sw cid c sh env rs2 base ofs sz hw.1 hw.2
          (isMegaStackWordAddr_local hpre), him, hpc, hnextPc]
        exact ⟨_, _, rfl, rfl, rfl⟩
      · obtain ⟨hb, rfl⟩ := some_of_ite_some hop
        have hrfEq := regToFifoId?_eq_some hrf
        subst hrfEq
        rename_i fid
        refine ⟨fun hnr env => by
            rw [hstepEq, stepCoreCleanOp_swFifo cid c sh env fid base ofs sz hb
              (isMegaStackWordAddr_local hpre.2), hnr]
            rfl,
          fun rest he env => by
            have hread : (sh.fifos.get fid).readable = true := by
              unfold BioFifo.readable
              rw [he]
              rfl
            have hpk : (sh.fifos.get fid).peek = pops.headD 0#32 := by
              unfold BioFifo.peek
              rw [he]
            rw [hstepEq, stepCoreCleanOp_swFifo cid c sh env fid base ofs sz hb
              (isMegaStackWordAddr_local hpre.2), hread, hpk, him, hpc, hnextPc]
            exact ⟨_, _, rfl, rfl, rfl⟩⟩
    | _ => cases hop
  | LHU rd src =>
    rcases src with ⟨base, ce⟩
    cases ce with
    | int64 ofs =>
      dsimp only [opToMegaMini?] at hop
      obtain ⟨hw, rfl⟩ := some_of_ite_some hop
      simp only [Bool.and_eq_true] at hw
      exact ioStep_pure_noMem him fun env => by
        rw [hstepEq, stepCoreCleanOp_sreg_lhu cid c sh env rd base ofs sz hw.1 hw.2 hpre,
          him, hpc, hnextPc]
    | _ => cases hop
  | SH rs2 dst =>
    rcases dst with ⟨base, ce⟩
    cases ce with
    | int64 ofs =>
      dsimp only [opToMegaMini?] at hop
      obtain ⟨hw, rfl⟩ := some_of_ite_some hop
      simp only [Bool.and_eq_true] at hw
      intro env
      rw [hstepEq, stepCoreCleanOp_sreg_sh cid c sh env rs2 base ofs sz hw.1 hw.2
        (isMegaStackHalfAddr_local hpre), him, hpc, hnextPc]
      exact ⟨_, _, rfl, rfl, rfl⟩
    | _ => cases hop
  | _ => cases hop

private theorem step_of_decodeMegaMiniAt (cid : CoreId) (pc : Nat) (op : MegaMiniOp) (sz : Nat)
    (hdec : decodeMegaMiniAt cid pc = some (op, sz))
    (c : CSt) (im : Imem) (sh : SSt) (pops : L32)
    (hpc : c.pc = w32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hld : MegaImemLoaded cid im) (him : sh.imems.get cid = im)
    (hpre : MegaMiniPre cid op c pops) :
    let (c', im', _, io) := execMegaMini op sz c im pops
    c.pc = w32 pc ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im ∧
    c.pc.toNat < megaTextBytes cid ∧
    NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
    IoStepMatches cid io c sh (fun c1 im1 => c1 = c' ∧ im1 = im') ∧
    c'.pc = w32 (pc + sz) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    MegaImemLoaded cid im' := by
  unfold decodeMegaMiniAt at hdec
  by_cases hcond : (pc % 2 == 0 && pc < megaTextBytes cid &&
      (pc + 2 < megaTextBytes cid || (megaHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2)) = true
  · rw [ite_eq_left hcond] at hdec
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne] at hcond
    rcases hcond with ⟨⟨heven, hlt⟩, h16⟩
    cases hd : megaDecodeAt cid pc with
    | none =>
      rw [hd] at hdec
      cases hdec
    | some d =>
      rw [hd] at hdec
      dsimp only at hdec
      by_cases hwfng : (bioWellFormedInstr d && noGpioDecoded d) = true
      · rw [ite_eq_left hwfng] at hdec
        simp only [Bool.and_eq_true] at hwfng
        rcases hwfng with ⟨hwf, hng⟩
        cases hop : opToMegaMini? d.instr.op with
        | none =>
          rw [hop] at hdec
          cases hdec
        | some op' =>
          rw [hop] at hdec
          dsimp only at hdec
          injection hdec with hpair
          injection hpair with hopEq hszEq
          subst hopEq
          subst hszEq
          have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
          have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
              (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
            rw [hpc, bioDecode_mega cid hldSh heven hlt h16, hd]
          have htb := megaTextBytes_lt_0x1000 cid
          have hpcNat : c.pc.toNat < megaTextBytes cid := by
            rw [hpc]
            simp only [BitVec.toNat_ofNat]
            omega
          have hpcEven : c.pc &&& ~~~1#32 = c.pc := by
            rw [hpc]
            exact bv32_even_and_not1 heven (by omega)
          have hsz24 := bioDecode_size_2_or_4 hbioDec
          have ⟨hnextPc, hpcSum⟩ := pc_next_even cid heven hlt hsz24
          have hnq : NoQuantumAccess cid c sh :=
            noQuantumAccess_of_cleanOp
              (stepCore_eq_clean_of_wellFormed cid c sh {} hnt hnp hbioDec hwf)
              (opToMegaMini_ne_x20 hop)
          have hngA := noGpioAccess_of_decoded hnt hnp hbioDec hng
          have hinv := execMegaMini_inv_pres cid op' d.size c im pops hnt hnp hld hpre
          have hnext : (execMegaMini op' d.size c im pops).1.pc = w32 (pc + d.size) := by
            cases op' <;> simp only [execMegaMini, hpc, hpcSum]
          have hio := ioStep_of_opToMegaMini cid pc d.size d.instr.op op' c im sh pops
            hop hpc hnt hnp hpcEven hnextPc him hpre
            (fun env => stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf)
          exact ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, hio, hnext, hinv.1, hinv.2.1, hinv.2.2⟩
      · rw [ite_eq_right hwfng] at hdec
        cases hdec
  · rw [ite_eq_right hcond] at hdec
    cases hdec

/-- **Straight-Line Block Execution Lifter (`coreIoExec_of_megaBlock`):**
Any block verified by `decodeMegaBlock cid pc0 n = some ops` with `MegaBlockPre` executes
deterministically into `CoreIoExec cid ios`, preserving `trapped = false`, `pendingWb = none`,
and `MegaImemLoaded cid`. -/
theorem coreIoExec_of_megaBlock (cid : CoreId) (n pc0 : Nat)
    (ops : List (Nat × MegaMiniOp × Nat))
    (hblk : decodeMegaBlock cid pc0 n = some ops)
    (c0 : CSt) (im0 : Imem) (pops0 : L32)
    (hpc0 : c0.pc = w32 pc0) (hnt0 : c0.trapped = false) (hnp0 : c0.pendingWb = none)
    (hld0 : MegaImemLoaded cid im0)
    (hpre : MegaBlockPre cid ops c0 im0 pops0) :
    let (c', im', _, ios) := evalMegaBlock ops c0 im0 pops0
    CoreIoExec cid ios
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c' ∧ im = im' ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im) := by
  induction n generalizing pc0 ops c0 im0 pops0 with
  | zero =>
    unfold decodeMegaBlock at hblk
    injection hblk with hops
    subst hops
    exact .nil fun c im ⟨hc, him⟩ => ⟨hc, him, hc ▸ hnt0, hc ▸ hnp0, him ▸ hld0⟩
  | succ m ih =>
    unfold decodeMegaBlock at hblk
    cases h1 : decodeMegaMiniAt cid pc0 with
    | none =>
      rw [h1] at hblk
      cases hblk
    | some p1 =>
      rcases p1 with ⟨op, sz⟩
      rw [h1] at hblk
      dsimp only at hblk
      cases h2 : decodeMegaBlock cid (pc0 + sz) m with
      | none =>
        rw [h2] at hblk
        cases hblk
      | some rest =>
        rw [h2] at hblk
        injection hblk with hops
        subst hops
        rcases hpre with ⟨hpre1, hpreRest⟩
        dsimp only [evalMegaBlock]
        have hinv := execMegaMini_inv_pres cid op sz c0 im0 pops0 hnt0 hnp0 hld0 hpre1
        have hstep1 : ∀ c im sh, (c = c0 ∧ im = im0) → sh.imems.get cid = im →
            c.pc = w32 pc0 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im ∧
            c.pc.toNat < megaTextBytes cid ∧
            NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
            IoStepMatches cid (execMegaMini op sz c0 im0 pops0).2.2.2 c sh
              (fun c1 im1 => c1 = (execMegaMini op sz c0 im0 pops0).1 ∧
                im1 = (execMegaMini op sz c0 im0 pops0).2.1) := by
          intro c im sh ⟨rfl, rfl⟩ him
          have hs := step_of_decodeMegaMiniAt cid pc0 op sz h1 c im sh pops0
            hpc0 hnt0 hnp0 hld0 him hpre1
          exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩
        have hpc1 : (execMegaMini op sz c0 im0 pops0).1.pc = w32 (pc0 + sz) := by
          have hs := step_of_decodeMegaMiniAt cid pc0 op sz h1 c0 im0
            { imems := (⟨im0, im0, im0, im0⟩ : Vec4 Imem) } pops0 hpc0 hnt0 hnp0 hld0
            (by match cid with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl)
            hpre1
          exact hs.2.2.2.2.2.2.2.2.1
        exact .step hstep1 (ih (pc0 + sz) rest h2 _ _ _ hpc1 hinv.1 hinv.2.1 hinv.2.2 hpreRest)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
