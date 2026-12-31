/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.BioExec
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 3. One-Shot Pure-Span Lifter (`xyzzExec_of_ctReach`) -/

/-- Check that every `.fetch` PC in `L` is a valid instruction boundary and pure RV32IMC +
`{x26, x27}` scratch, and every `.store` targets the 260 B stack (`0x0efc..0x1000`). -/
noncomputable def checkLeakValidPure : LeakTrace 32 → Bool
  | [] => true
  | .fetch pc _ :: rest =>
    checkPcPure pc.toNat && isValidHalf (pc.toNat / 2) && checkLeakValidPure rest
  | .store a _ :: rest =>
    decide (0x0efc ≤ a.toNat ∧ a.toNat < 0x1000) && checkLeakValidPure rest
  | _ :: rest => checkLeakValidPure rest

theorem checkLeakValidPure_append (a b : LeakTrace 32) :
    checkLeakValidPure (a ++ b) = (checkLeakValidPure a && checkLeakValidPure b) := by
  induction a with
  | nil => simp [checkLeakValidPure]
  | cons e rest ih => cases e <;> simp [checkLeakValidPure, ih, Bool.and_assoc]

private theorem isRv32eScratch_not_gpio {r : Reg} (h : isRv32eScratchReg r = true) :
    r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := by
  cases r <;> first
    | exact absurd h (by decide)
    | exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem bioCoreGpioIrrel_pure {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) :
    BioCoreGpioIrrel 0 c sh := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  unfold opUsesOnlyRv32eScratchRegs at hop
  simp only [Bool.and_eq_true] at hop
  intro env g
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed 0 c { sh with gpio := g } env hnt hnp hdec hwf]
  have hRd : ∀ r : Reg, r ≠ .x21 →
      readBioReg 0 c { sh with gpio := g } env r = readBioReg 0 c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs 0 c { sh with gpio := g } env d.instr.op =
      archEvalRegs 0 c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2 <;>
      simp only [h1, h2] at hop ⊢
    · rw [hRd _ (isRv32eScratch_not_gpio hop.2).1]
    · rw [hRd _ (isRv32eScratch_not_gpio hop.1.2).1]
    · rw [hRd _ (isRv32eScratch_not_gpio hop.1.2).1, hRd _ (isRv32eScratch_not_gpio hop.2).1]
  have hWr : ∀ s a w strb, bioWriteMasked 0 { s with gpio := g } a w strb =
      { bioWriteMasked 0 s a w strb with gpio := g } :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hEff : ∀ s eff, evalBioEffects 0 { s with gpio := g } eff =
      (evalBioEffects 0 s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff => by
    induction eff generalizing s with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
        exact ih () s
    | nonmem_load _ _ _ _ ih => exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hDp : ∀ s er pc op sz rd?, execBioDatapathOp 0 { s with gpio := g } er pc op sz rd? =
      (execBioDatapathOp 0 s er pc op sz rd?).map fun p => (p.1, p.2.1, { p.2.2 with gpio := g }) :=
    fun s er pc op sz rd? => by
      simp only [execBioDatapathOp, hEff]
      cases evalBioEffects 0 s _ <;> try rfl
      cases op <;> simp [execMisalignedFallback, bioReadHalf, bioReadWord32, bioWriteHalf,
        bioWriteWord32, hWr]
  unfold stepCoreCleanOp
  change (match checkArchReadBlock c { sh with gpio := g } d.instr.op with | _ => _) = _
  rw [show checkArchReadBlock c { sh with gpio := g } d.instr.op =
        checkArchReadBlock c sh d.instr.op from rfl]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval, show popMaskedFifos { sh with gpio := g } (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl, hDp]
    cases execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 0 c sh env d.instr.op) (c.pc &&& ~~~1#32) d.instr.op d.size
        (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hrd : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata
      simp only [hrd, Option.map] at hop ⊢
      rw [show checkWriteBlock { shM with gpio := g } env rd = checkWriteBlock shM env rd by
        cases rd <;> rfl]
      cases checkWriteBlock shM env rd with
      | none =>
        have hng := isRv32eScratch_not_gpio hop.1.1
        cases rd <;> first | rfl | grind
      | some _ =>
        dsimp only
        split <;> rfl

private theorem checkPcPure_sound {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems)
    {pc : BitVec 32} (hpcLt : pc.toNat < 2780) (hpcEv : pc.toNat % 2 = 0)
    (hp : checkPcPure pc.toNat = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf 0 sh (pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (pc &&& ~~~1#32)) = some d ∧
      isPureRv32eScratchBioInstr d = true ∧
      pc.toNat + d.size ≤ 2780 := by
  have hsz := xyzzKgTextImg_size
  unfold checkPcPure at hp
  simp only [show (pc.toNat % 2 != 0 || pc.toNat + 2 > xyzzKgTextImg.size) = false by
    simp [hpcEv, show ¬ (pc.toNat + 2 > xyzzKgTextImg.size) by omega],
    Bool.false_eq_true, ↓reduceIte] at hp
  cases hdec : bioDecode (readU16LE xyzzKgTextImg pc.toNat)
      (if pc.toNat + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc.toNat
       else 0#16 ++ readU16LE xyzzKgTextImg pc.toNat) with
  | none =>
    rw [hdec] at hp
    cases hp
  | some d =>
    rw [hdec] at hp
    have hpcEq : BitVec.ofNat 32 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
    have hdec' := bioDecode_at_of_imem him (by omega) hpcEv hdec
    rw [hpcEq] at hdec'
    have hszOk : pc.toNat + d.size ≤ 2780 := by
      have hsp := (bioDecode_spec hdec).2.2.1
      rcases hsp with h2 | h4
      · omega
      · by_cases h4lt : pc.toNat + 4 ≤ xyzzKgTextImg.size
        · omega
        · exfalso
          have hpc2778 : pc.toNat = 2778 := by omega
          rw [hpc2778] at hdec
          simp only [show ¬ (2778 + 4 ≤ xyzzKgTextImg.size) by rw [hsz]; decide, ↓reduceIte] at hdec
          unfold bioDecode at hdec
          have hlo : readU16LE xyzzKgTextImg 2778 = textHalfAt 1389 := by
            simpa using textHalfAt_eq_readU16 (i := 1389) (by decide)
          rw [hlo, textHalf1389_not32] at hdec
          simp only [Bool.false_eq_true, ↓reduceIte] at hdec
          cases hd16 : decode16 .RV32 (textHalfAt 1389) with
          | none =>
            rw [hd16] at hdec
            cases hdec
          | some ins =>
            rw [hd16] at hdec
            dsimp only at hdec
            split at hdec
            · cases hdec
            · cases hdec
              cases h4
    exact ⟨d, hdec', hp, hszOk⟩

private noncomputable def effectsStackStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    effectsStackStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, effectsStackStores (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    0x0efc ≤ a.toNat ∧ a.toNat < 0x1000 ∧ ∀ m, effectsStackStores (ret m)
  | _ => True

private theorem evalBioEffects_stackStores (s : BioSharedState) (eff : Kraken.RISCV.Effects 32)
    (hloc : effectsStackStores eff) (him : XyzzKgImemLoaded s.imems)
    {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects 0 s eff = some (st', sh')) :
    sh'.extMem = s.extMem ∧ XyzzKgImemLoaded sh'.imems := by
  induction eff generalizing s with
  | done _ =>
    cases he
    exact ⟨rfl, him⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () s hloc him he
  | nonmem_load _ _ _ _ ih => exact ih _ _ s (hloc _ _) him he
  | nonmem_store _ a _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    have hWr : ∀ w strb, (bioWriteMasked 0 s a w strb).extMem = s.extMem ∧
        XyzzKgImemLoaded (bioWriteMasked 0 s a w strb).imems := fun w strb => by
      have ⟨hE, hI, _⟩ := bioWriteMasked_preserves_imem_and_ext s a w strb hloc.1 hloc.2.1
      exact ⟨hE, fun i hi => (hI i (by
        have hL := xyzzKgImemWords_length; change i < xyzzKgImemWords.length at hi; omega)).trans
        (him i hi)⟩
    split at he <;> try split at he
    all_goals
      have ⟨hE2, hI2⟩ := ih _ _ (hloc.2.2 _) (hWr _ _).2 he
      exact ⟨hE2.trans (hWr _ _).1, hI2⟩
  | _ => cases he

private theorem checkLeakValidPure_store {L : LeakTrace 32}
    (h : checkLeakValidPure L = true) {a : BitVec 32} {mw : MemWidth}
    (hm : .store a mw ∈ L) : 0x0efc ≤ a.toNat ∧ a.toNat < 0x1000 := by
  induction L with
  | nil => cases hm
  | cons e rest ih =>
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp only [checkLeakValidPure, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    · cases e <;> simp only [checkLeakValidPure, Bool.and_eq_true] at h
      all_goals exact ih (by first | exact h.2 | exact h) hrest

private theorem storeAddr_of_checkLeak_step
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32} {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch 0 xyzzKgTextImg 0#32 core sh ks)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 ks.pc = some (d.size, d.instr))
    (hpure : isPureRv32eScratchBioInstr d = true)
    (hszEven : d.size = 2 ∨ d.size = 4)
    (hstk : checkLeakValidPure
      (byteStepDelta Config.rv32imc CtProfile.bao1x xyzzKgTextImg 0#32 ks) = true) :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    ∀ (rs2 : Reg) (dst : MemExpr) (env : BioCoreEnv),
      (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
      let pc0 := core.pc &&& ~~~1#32
      let a := dst.eval (archEvalRegs 0 core sh env d.instr.op)
        ⟨Int64.ofBitVec (pc0.zeroExtend 64),
         Int64.ofBitVec (((pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩
      0x0efc ≤ a.toNat ∧ a.toNat < 0x1000 := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  intro rs2 dst env hstore
  have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  have hbaseSc : isRv32eScratchReg dst.base = true := by
    rcases hstore with h | h | h <;>
      (rw [h] at hopSc
       simp only [opUsesOnlyRv32eScratchRegs, opSrcRegs, opArchRd, Bool.and_eq_true] at hopSc
       exact hopSc.1.2)
  have hRead : ∀ r : Reg, isRv32eScratchReg r = true →
      readBioReg 0 core sh env r = ks.data.regs.get r := fun r hr => by
    by_cases h16 : r.toNat < 16
    · have : readBioReg 0 core sh env r = core.regs.get r := by
        cases r <;> first | rfl | exact absurd h16 (by decide)
      rw [this]
      exact (hrel.regsEq r h16).symm
    · cases r with
      | x26 => exact hrel.x26Eq.symm
      | x27 => exact hrel.x27Eq.symm
      | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
  have hSetBase (rf : RegFile 32)
      (hlt : dst.base.toNat < 16 → rf.get dst.base = ks.data.regs.get dst.base) :
      (if dst.base.toNat ≥ 16 then rf.set dst.base (readBioReg 0 core sh env dst.base) else rf).get
        dst.base = ks.data.regs.get dst.base := by
    by_cases h16' : dst.base.toNat ≥ 16
    · have hne0 : dst.base ≠ .x0 := fun h => by
        rw [h] at h16'
        exact absurd h16' (by decide)
      rw [ite_eq_left h16', RegFile.get_set_same _ hne0, hRead dst.base hbaseSc]
    · rw [ite_eq_right h16']
      exact hlt (by omega)
  have hBaseEq : (archEvalRegs 0 core sh env d.instr.op).get dst.base =
      ks.data.regs.get dst.base := by
    have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
      rcases hstore with h | h | h <;> simp [h, opSrcRegs]
    unfold archEvalRegs
    rw [hsrc]
    dsimp only
    have hlt0 : dst.base.toNat < 16 →
        core.regs.toRegFile.get dst.base = ks.data.regs.get dst.base :=
      fun h => by rw [BioRegs.toRegFile_get_lt16 _ h, (hrel.regsEq dst.base h).symm]
    by_cases heq : rs2 = dst.base
    · subst heq
      by_cases h16 : dst.base.toNat ≥ 16
      · have hne0 : dst.base ≠ .x0 := fun h => by
          rw [h] at h16
          exact absurd h16 (by decide)
        rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hRead dst.base hbaseSc]
      · rw [ite_eq_right h16, ite_eq_right h16]
        exact hlt0 (by omega)
    · by_cases h2 : rs2.toNat ≥ 16
      · rw [ite_eq_left h2, RegFile.get_set_of_ne _ heq]
        exact hSetBase _ hlt0
      · rw [ite_eq_right h2]
        exact hSetBase _ hlt0
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by
    have := hrel.pcEven
    wnf_omega
  have hpcSW : ks.pc.toBitVec.setWidth 32 = core.pc := by
    rw [hrel.pcEq, Int64.toBitVec_ofBitVec]
    wnf_omega
  have hNextEq : (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
      (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 d.size := by
    rw [hpcAl, hpcSW]
    have hev : (core.pc + BitVec.ofNat 32 d.size).getLsbD 0 = false := by
      have := hrel.pcEven
      rcases hszEven with h2 | h4
      · rw [h2]
        wnf_bv
      · rw [h4]
        wnf_bv
    wnf_omega
  let rngK : Std.Rco Int64 :=
    ⟨ks.pc, Int64.ofBitVec (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 d.size).zeroExtend 64)⟩
  have hRangeEq : (⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
      Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ : Std.Rco Int64) = rngK := by
    dsimp only [rngK]
    rw [hNextEq, hpcAl, ← hrel.pcEq]
  unfold byteStepDelta at hstk
  rw [hfd] at hstk
  dsimp only at hstk
  have hEvalEq : dst.eval (archEvalRegs 0 core sh env d.instr.op)
      ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
       Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
         BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ =
      dst.eval ks.data.regs rngK := by
    unfold MemExpr.eval
    rw [hBaseEq, hRangeEq]
  dsimp only
  rw [hEvalEq]
  rcases hstore with hop | hop | hop
  · exact checkLeakValidPure_store (mw := .W8) hstk
      (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])
  · exact checkLeakValidPure_store (mw := .W16) hstk
      (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])
  · exact checkLeakValidPure_store (mw := .W32) hstk
      (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])

private theorem bioCoreEnvIrrel_pure {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true)
    (e₁ e₂ : BioCoreEnv) :
    stepCore 0 c sh e₁ = stepCore 0 c sh e₂ := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  unfold opUsesOnlyRv32eScratchRegs at hop
  simp only [Bool.and_eq_true] at hop
  rw [stepCore_eq_clean_of_wellFormed 0 c sh e₁ hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed 0 c sh e₂ hnt hnp hdec hwf]
  have hRd : ∀ r : Reg, isRv32eScratchReg r = true →
      readBioReg 0 c sh e₁ r = readBioReg 0 c sh e₂ r := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  have hEval : archEvalRegs 0 c sh e₁ d.instr.op = archEvalRegs 0 c sh e₂ d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2 <;>
      simp only [h1, h2] at hop ⊢
    · rw [hRd _ hop.2]
    · rw [hRd _ hop.1.2]
    · rw [hRd _ hop.1.2, hRd _ hop.2]
  unfold stepCoreCleanOp
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval]
    cases execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 0 c sh e₂ d.instr.op) (c.pc &&& ~~~1#32) d.instr.op d.size
        (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hrd : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata
      simp only [hrd] at hop ⊢
      have hwb : checkWriteBlock shM e₁ rd = checkWriteBlock shM e₂ rd := by
        cases rd <;> first | rfl | exact absurd hop.1.1 (by decide)
      rw [hwb]

private theorem byteStepRel_exists_gen {img : ByteArray} {baseAddr : BitVec 32}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (h : byteStep1 Config.rv32imc img baseAddr ks Q) :
    ∃ ks', byteStepRel Config.rv32imc img baseAddr ks ks' ∧ Q ks' :=
  byteStepRel_exists h

private theorem stepCore_pure_imem_pre {img : ByteArray}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {Q : MachineState 32 → Prop} {d : DecodedBioInstr}
    (himg : img = xyzzKgTextImg)
    (him : XyzzKgImemLoaded sh.imems)
    (hrel : BioKrakenRelScratch 0 img 0#32 core sh ks)
    (hin : pcInImage 0#32 img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img 0#32 ks Q)
    (hstk : checkLeakValidPure
      (byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks) = true)
    (hv : isValidHalf (core.pc.toNat / 2) = true)
    (hdec : bioDecode (bioFetchHalf 0 sh (core.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (core.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true)
    (hszOk : core.pc.toNat + d.size ≤ 2780) :
    ∀ env : BioCoreEnv,
      (stepCore 0 core sh env).2.1.extMem = sh.extMem ∧
      XyzzKgImemLoaded (stepCore 0 core sh env).2.1.imems ∧
      StepPrecondStream 0 core sh env := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by
    have := hrel.pcEven
    wnf_omega
  have hpcEvNat : core.pc.toNat % 2 = 0 := by
    have := hrel.pcEven
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
    omega
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have href := bioWellFormedInstr_implies_refinable hwf
  have hsup := (bioDecode_spec hdec).1
  obtain ⟨ks0, hr0, _⟩ := byteStepRel_exists_gen hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr0
  have hfd' : fetchDecode Config.rv32imc img 0#32 ks.pc = some (d.size, d.instr) := by
    have hMatch : sz = d.size ∧ ins = d.instr := by
      have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
        rw [hrel.pcEq]
        wnf_omega
      have hdec0 : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) = some d :=
        by
        rwa [hpcAl] at hdec
      unfold fetchDecode at hfd
      rw [ite_eq_left hin] at hfd
      have halMod : ks.pc.toUInt64.toNat % Config.rv32imc.ialign = 0 := by
        rw [hpcNat]
        exact hpcEvNat
      rw [ite_eq_left halMod] at hfd
      have hsub0 : ks.pc.toUInt64.toNat - (0#32 : BitVec 32).toNat = core.pc.toNat := by
        rw [hpcNat]
        simp
      rw [hsub0] at hfd
      dsimp only at hfd
      subst himg
      obtain ⟨hloFn, hhiFn⟩ := bioFetch_eq_readU_of_imem him hrel.pcEven
      by_cases h2 : core.pc.toNat + 2 ≤ xyzzKgTextImg.size
      · rw [ite_eq_left h2] at hfd
        by_cases h32 : ((readU16LE xyzzKgTextImg core.pc.toNat).extractLsb' 0 2 == 3#2) = true
        · rw [ite_eq_left h32] at hfd
          by_cases h4 : core.pc.toNat + 4 ≤ xyzzKgTextImg.size
          · rw [ite_eq_left h4] at hfd
            dsimp only [Config.rv32imc, Config.hasExt32] at hfd
            rw [hloFn h2, hhiFn h4] at hdec0
            unfold bioDecode at hdec0
            simp only [h32, ↓reduceIte] at hdec0
            cases hd32 : decode32 .RV32 (readU32LE xyzzKgTextImg core.pc.toNat) with
            | none =>
              rw [hd32] at hfd
              cases hfd
            | some ins0 =>
              rw [hd32] at hfd hdec0
              dsimp only at hfd hdec0
              cases hfd
              cases hs0 : isBioSupportedOp ins.op with
              | false =>
                rw [hs0] at hdec0
                simp at hdec0
              | true =>
                rw [hs0] at hdec0
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hdec0
                subst hdec0
                exact ⟨rfl, rfl⟩
          · rw [ite_eq_right h4] at hfd
            cases hfd
        · rw [ite_eq_right h32] at hfd
          rw [hloFn h2] at hdec0
          unfold bioDecode at hdec0
          simp only [h32, Bool.false_eq_true, ↓reduceIte] at hdec0
          cases hd16 : decode16 .RV32 (readU16LE xyzzKgTextImg core.pc.toNat) with
          | none =>
            rw [hd16] at hfd
            cases hfd
          | some ins0 =>
            rw [hd16] at hfd hdec0
            dsimp only at hfd hdec0
            cases hfd
            cases hs0 : isBioSupportedOp ins.op with
            | false =>
              rw [hs0] at hdec0
              simp at hdec0
            | true =>
              rw [hs0] at hdec0
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec0
              subst hdec0
              exact ⟨rfl, rfl⟩
      · rw [ite_eq_right h2] at hfd
        cases hfd
    rcases hMatch with ⟨h1, h2⟩
    exact h1 ▸ h2 ▸ hfd
  subst himg
  have hStoreBnd := storeAddr_of_checkLeak_step hrel hfd' hpure (bioDecode_spec hdec).2.2.1 hstk
  intro env
  have hImAndExt : (stepCore 0 core sh env).2.1.extMem = sh.extMem ∧
      XyzzKgImemLoaded (stepCore 0 core sh env).2.1.imems := by
    rw [stepCore_eq_clean_of_wellFormed 0 core sh env hrel.notTrapped hrel.noPending hdec hwf]
    have hDev : ∀ c' s' rd w, (applyDeviceWrite c' s' rd w).2.extMem = s'.extMem ∧
        (applyDeviceWrite c' s' rd w).2.imems = s'.imems := fun _ _ rd _ => by
      cases rd <;> exact ⟨rfl, rfl⟩
    unfold stepCoreCleanOp
    cases checkArchReadBlock core sh d.instr.op with
    | some _ => exact ⟨rfl, him⟩
    | none =>
      dsimp only
      have hM : ∀ np wb shM, execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
          (archEvalRegs 0 core sh env d.instr.op) (core.pc &&& ~~~1#32) d.instr.op d.size
          (opArchRd d.instr.op) = some (np, wb, shM) →
          shM.extMem = sh.extMem ∧ XyzzKgImemLoaded shM.imems := by
        intro np wb shM hdp
        have hPop : (popMaskedFifos sh (archFifoRdMask d.instr.op)).extMem = sh.extMem ∧
            XyzzKgImemLoaded (popMaskedFifos sh (archFifoRdMask d.instr.op)).imems := ⟨rfl, him⟩
        have hWrOk : ∀ s a w strb, 0x0efc ≤ a.toNat → a.toNat < 0x1000 →
            s.extMem = sh.extMem → XyzzKgImemLoaded s.imems →
            (bioWriteMasked 0 s a w strb).extMem = sh.extMem ∧
            XyzzKgImemLoaded (bioWriteMasked 0 s a w strb).imems :=
              fun s a w strb hlo hhi he hi' => by
          have ⟨hE, hI, _⟩ := bioWriteMasked_preserves_imem_and_ext s a w strb hlo hhi
          exact ⟨hE.trans he, fun i hilt => (hI i (by
            have hL := xyzzKgImemWords_length
            change i < xyzzKgImemWords.length at hilt; omega)).trans (hi' i hilt)⟩
        have hStoreEff : ∀ {rf : RegFile 32} {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
            {ret : MachineData 32 → Effects 32},
            0x0efc ≤ addr.toNat → addr.toNat < 0x1000 → (∀ md, effectsStackStores (ret md)) →
            effectsStackStores
              (MachineData.store { regs := rf, dmem := ∅, csrs := {} } addr v ret) := by
          intro rf mw addr v ret hlo hhi hret
          unfold MachineData.store
          split
          · exact trivial
          · unfold Kraken.require_access
            dsimp only
            split
            all_goals cases Mem.loadInt (∅ : Mem 32) _ _ with
              | some _ => exact hret _
              | none => exact ⟨hlo, hhi, fun _ => hret _⟩
        unfold execBioDatapathOp at hdp
        dsimp only at hdp
        cases heff : evalBioEffects 0 (popMaskedFifos sh (archFifoRdMask d.instr.op)) _ with
        | some res =>
          rcases res with ⟨st', sh'⟩
          rw [heff] at hdp
          cases hdp
          refine evalBioEffects_stackStores _ _ ?_ hPop.2 heff
          cases hop : d.instr.op with
          | SB rs2 dst | SH rs2 dst | SW rs2 dst =>
            have ⟨hlo, hhi⟩ := hStoreBnd rs2 dst env (by simp [hop])
            rw [hop] at hlo hhi
            dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStoreEff hlo hhi (fun _ => trivial)
          | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
            unfold Operation.interp MachineData.load
            dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]
            split
            · exact trivial
            · unfold Kraken.require_access
              dsimp only
              split
              all_goals cases Mem.loadInt (∅ : Mem 32) _ _ <;>
                first | exact trivial | (intro _ _; exact trivial)
          | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _ | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _
          | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _
          | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _ | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
          | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _ | SRL _ _ _
          | SRA _ _ _ | OR _ _ _ | AND _ _ _ | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _
          | MULHU _ _ _ | FENCE _ _ =>
            unfold Operation.interp
            dsimp only [Config.bits, Xlen.bits]
            repeat split
            all_goals exact trivial
          | _ =>
            rw [hop] at hsup
            cases hsup
        | none =>
          rw [heff] at hdp
          cases hop : d.instr.op with
          | SH rs2 dst | SW rs2 dst =>
            have ⟨hlo, hhi⟩ := hStoreBnd rs2 dst env (by simp [hop])
            rw [hop] at hlo hhi hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            try unfold bioWriteHalf
            try unfold bioWriteWord32
            exact hWrOk _ _ _ _ hlo hhi hPop.1 hPop.2
          | _ =>
            rw [hop] at hdp
            simp only [execMisalignedFallback] at hdp
            cases hdp <;> exact hPop
      cases hdp : execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
          (archEvalRegs 0 core sh env d.instr.op) (core.pc &&& ~~~1#32) d.instr.op d.size
          (opArchRd d.instr.op) with
      | none => exact ⟨rfl, him⟩
      | some res =>
        rcases res with ⟨np, wb, shM⟩
        have ⟨hE, hI⟩ := hM np wb shM hdp
        cases opArchRd d.instr.op <;> cases wb <;> try exact ⟨hE, hI⟩
        rename_i rd wdata
        dsimp only
        cases checkWriteBlock shM env rd with
        | none =>
          dsimp only
          have ⟨hdE, hdI⟩ := hDev core shM rd wdata
          exact ⟨hdE.trans hE, hdI ▸ hI⟩
        | some _ =>
          dsimp only
          split <;> first | exact ⟨hE, hI⟩ | exact ⟨rfl, him⟩
  refine ⟨hImAndExt.1, hImAndExt.2, ?_⟩
  have hpcLt : core.pc.toNat < 2780 := by
    have := hin.2.2
    rw [xyzzKgTextImg_size] at this
    have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
      rw [hrel.pcEq]
      wnf_omega
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hNqrNext := noQuantaRdAt_next_of_valid him hpcLt hpcEvNat hv hdec
  have hdec0 : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) = some d := by
    rwa [hpcAl] at hdec
  unfold StepPrecondStream StepPrecond
  simp only [hrel.notTrapped, Bool.false_eq_true, ↓reduceIte, hrel.noPending, hpcAl, hdec0]
  refine ⟨⟨href, hNqrNext, fun k rs1 rs2 imm64 hop => ?_⟩, fun k rs1 rs2 imm64 hop _ => ?_⟩
  · have hEqEval : (buildKrakenEvalRegs 0 core sh env d).get rs1 =
        (archEvalRegs 0 core sh env d.instr.op).get rs1 := by
      have hsp := bioDecode_spec hdec
      have hsrc : opSrcRegs d.instr.op = (some rs1, some rs2) := by
        cases k <;> rw [hop] <;> rfl
      have hpm := hsp.2.1
      unfold portsMatchArchSrc at hpm
      rw [hsrc] at hpm
      unfold buildKrakenEvalRegs archEvalRegs
      rw [hsrc, (hpm.1 rs1 rfl).1, (hpm.2.1 rs2 rfl).1]
    have ⟨hlo, hhi⟩ : 0x0efc ≤ ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
        imm64.toBitVec.setWidth 32).toNat ∧
        ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
        imm64.toBitVec.setWidth 32).toNat < 0x1000 := by
      rw [hEqEval]
      have hB := hStoreBnd rs2 { base := rs1, offset := .int64 imm64 } env
        (by cases k <;> simp [PicoStoreKind.toOp, hop])
      simpa [MemExpr.eval, ConstExpr.interp!] using hB
    have hN0 : (core.pc + BitVec.ofNat 32 d.size).toNat < 0x0efc := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hN2 : (core.pc + BitVec.ofNat 32 d.size + 2#32).toNat < 0x0efc := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hN4 : (core.pc + BitVec.ofNat 32 d.size + 4#32).toNat < 0x0efc := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    cases k <;> dsimp only [bioWriteByte, bioWriteHalf, bioWriteWord32]
    all_goals
      exact ⟨(bioWriteMasked_preserves_imem_and_ext _ _ _ _ hlo hhi).2.2 _ hN0,
        (bioWriteMasked_preserves_imem_and_ext _ _ _ _ hlo hhi).2.2 _ hN2,
        (bioWriteMasked_preserves_imem_and_ext _ _ _ _ hlo hhi).2.2 _ hN4⟩
  · have hi : core.pc.toNat / 2 < 1390 := by omega
    have hpc2 : 2 * (core.pc.toNat / 2) = core.pc.toNat := by omega
    have hnotLast : core.pc.toNat / 2 + 1 < p256_1core_xyzz_kg.textHalfwords.length := by
      rw [textHalfs_length]
      by_cases hlt1389 : core.pc.toNat / 2 + 1 < 1390
      · exact hlt1389
      · exfalso
        have hi1389 : core.pc.toNat / 2 = 1389 := by omega
        have hdec0 : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) = some d :=
          by
          rwa [hpcAl] at hdec
        obtain ⟨hh, _⟩ := bioFetch_eq_readU_of_imem him hrel.pcEven
        have hsz := xyzzKgTextImg_size
        have h1 := textHalfAt_eq_readU16 (i := 1389) (by decide)
        rw [show 2 * 1389 = core.pc.toNat by omega] at h1
        rw [hh (by omega), h1] at hdec0
        have hd1389 : d.instr.op = .JALR .x0 .x7 (.int64 0) := by
          unfold bioDecode at hdec0
          rw [textHalf1389_not32] at hdec0
          simp only [Bool.false_eq_true, ↓reduceIte] at hdec0
          have h16 : decode16 .RV32 (textHalfAt 1389) = some ⟨.JALR .x0 .x7 (.int64 0)⟩ := by
            decide +kernel
          rw [h16] at hdec0
          dsimp only at hdec0
          have hsup1 : (!isBioSupportedOp (.JALR .x0 .x7 (.int64 0))) = false := rfl
          rw [hsup1] at hdec0
          simp only [Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hdec0
          rw [← hdec0]
        rw [hd1389] at hop
        cases k <;> cases hop
    have hbr := checkBoundsBranchSafe_at 0 p256_1core_xyzz_kg.textHalfwords (core.pc.toNat / 2)
      hv xyzzKg_boundsBranchSafe_ok hnotLast
    have hloAt : p256_1core_xyzz_kg.textHalfwords[core.pc.toNat / 2]'(by
        rw [textHalfs_length]; exact hi) = textHalfAt (core.pc.toNat / 2) := by
      simp [textHalfAt, textHalfs_length, hi]
    have hhiAt : p256_1core_xyzz_kg.textHalfwords[core.pc.toNat / 2 + 1]'hnotLast =
        textHalfAt (core.pc.toNat / 2 + 1) := by simp [textHalfAt, hnotLast]
    have hofNatPc : BitVec.ofNat 32 core.pc.toNat = core.pc := BitVec.eq_of_toNat_eq (by simp)
    dsimp only [Nat.sub_zero] at hbr
    rw [hloAt, hhiAt, hpc2, hofNatPc] at hbr
    have hdecImg : bioDecode (textHalfAt (core.pc.toNat / 2))
        ((textHalfAt (core.pc.toNat / 2 + 1) ++ textHalfAt (core.pc.toNat / 2)).cast (by decide)) =
        some d := by
      obtain ⟨hh, hw4⟩ := bioFetch_eq_readU_of_imem him hrel.pcEven
      have hsz := xyzzKgTextImg_size
      have h4 : core.pc.toNat / 2 + 1 < 1390 := by
        rw [textHalfs_length] at hnotLast
        exact hnotLast
      have hdec0 : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) = some d :=
        by
        rwa [hpcAl] at hdec
      rw [hh (by omega), hw4 (by omega), ← hpc2, textHalfAt_eq_readU16 hi,
        textWordAt_eq_readU32 h4] at hdec0
      exact hdec0
    rw [hdecImg] at hbr
    dsimp only at hbr
    have hbrParts : ((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat < 2780 ∧
        isValidHalf (((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat / 2) = true ∧
        (((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 4 = 2 →
          checkNoQuantaWord
            (0#16 ++ (xyzzKgImemWords[(core.pc.toNat + d.size) / 4]?.getD 0#32).extractLsb' 16 16) =
              true) := by
      cases k <;> rw [hop] at hbr <;> exact hbr
    have htgtEv : ((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 := by wnf_omega
    refine ⟨noQuantaRdAt_of_valid him hbrParts.1 htgtEv hbrParts.2.1, fun hodd => ?_⟩
    have hmod2 : ((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 4 = 2 := by
      have : ((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).getLsbD 1 = true := hodd
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at this
      omega
    have hnextDiv : (core.pc + BitVec.ofNat 32 d.size).toNat / 4 = (core.pc.toNat + d.size) / 4 :=
      by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hnextLt959 : (core.pc + BitVec.ofNat 32 d.size).toNat / 4 < 959 := by omega
    rw [bioReadWord32_imem_word him hnextLt959]
    have hget : xyzzKgImemWords[(core.pc.toNat + d.size) / 4]?.getD 0#32 =
        xyzzKgImemWords[(core.pc + BitVec.ofNat 32 d.size).toNat / 4]'(by
          rw [xyzzKgImemWords_length]; exact hnextLt959) := by
      rw [← hnextDiv, List.getElem?_eq_getElem (by rw [xyzzKgImemWords_length]; exact hnextLt959)]
      rfl
    have hck := hbrParts.2.2 hmod2
    rw [hget] at hck
    exact noQuantaRdWord_of_check hck

private theorem eventually_ct_leak_ext {img : ByteArray} {baseAddr : BitVec 32}
    {Q : MachineStateCT 32 → Prop} {st₀ : MachineStateCT 32}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q st₀) :
    ∃ stF Ls, Q stF ∧ stF.leak = st₀.leak ++ Ls := by
  induction hev with
  | done s hq => exact ⟨s, [], hq, by simp⟩
  | step s midP hs _ ih =>
    have hs1 := (byteStepCT_iff_byteStep1_delta ..).mp hs
    by_cases hin : pcInImage baseAddr img.size s.ms.pc
    · obtain ⟨s1, _, hm1⟩ := byteStepRel_exists hs1
      obtain ⟨stF, Ls, hqF, hLk⟩ := ih
        ⟨s1, s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms⟩ hm1
      exact ⟨stF, byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms ++ Ls, hqF, by
        simpa [List.append_assoc] using hLk⟩
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms = [] := by
        unfold byteStepDelta fetchDecode
        rw [ite_eq_right hin]
      have hm : midP s := by
        unfold byteStep1 stepB at hs1
        rw [ite_eq_right hin] at hs1
        simpa [Kraken.Effects.All, hΔnil] using hs1
      exact ih s hm

private theorem byteStepCT_to_byteStep1 {img : ByteArray} {baseAddr : BitVec 32}
    {s : MachineStateCT 32} {P : MachineStateCT 32 → Prop}
    (h : byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr s P) :
    byteStep1 Config.rv32imc img baseAddr s.ms
      (fun ms' => P ⟨ms',
        s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms⟩) :=
  (byteStepCT_iff_byteStep1_delta ..).mp h

private theorem pure_ct_to_xyzzExec_aux {img : ByteArray}
    {st₀ : MachineStateCT 32} {Q : MachineStateCT 32 → Prop}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) Q st₀) :
    ∀ {c₀ : BioCoreState} {sh₀ : BioSharedState} {k₀ L : LeakTrace 32}
      {P : MachineState 32 → Prop},
      img = xyzzKgTextImg →
      st₀.leak = k₀ →
      (∀ st, Q st → P st.ms ∧ st.leak = k₀ ++ L) →
      checkLeakValidPure L = true →
      BioKrakenRelScratch 0 img 0#32 c₀ sh₀ st₀.ms →
      BioLocalSramDom st₀.ms.data.dmem →
      XyzzKgImemLoaded sh₀.imems →
      ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (ks₁ : MachineState 32),
        (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
          XyzzExec c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak L)) ∧
        BioKrakenRelScratch 0 img 0#32 c₁ sh₁ ks₁ ∧
        XyzzKgImemLoaded sh₁.imems ∧
        sh₁.fifos = sh₀.fifos ∧
        P ks₁ := by
  induction hev with
  | done s hq =>
    intro c₀ sh₀ k₀ L P _ hlk hQ _ hrel _ him₀
    obtain ⟨hP, hLk⟩ := hQ s hq
    have hLnil : L = [] := by
      have h1 : k₀ ++ L = k₀ ++ [] := by rw [List.append_nil, ← hLk, hlk]
      exact List.append_cancel_left h1
    subst hLnil
    exact ⟨c₀, sh₀, s.ms, fun clks hcl => by
      cases clks with
      | nil => exact XyzzExec.refl him₀
      | cons _ _ => simp [fetchPcsOfLeak] at hcl,
      hrel, him₀, rfl, hP⟩
  | step s midP hs hcont ih =>
    intro c₀ sh₀ k₀ L P himg hlk hQ hps hrel hloc him₀
    have hs1 := byteStepCT_to_byteStep1 hs
    by_cases hin : pcInImage 0#32 img.size s.ms.pc
    · let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 s.ms
      obtain ⟨ks0, hr0, hmid0⟩ := byteStepRel_exists_gen hs1
      obtain ⟨sf, Ls, hqf, hLkSf⟩ := eventually_ct_leak_ext (hcont _ hmid0)
      have hLkEq := (hQ sf hqf).2
      rw [hlk, List.append_assoc] at hLkSf
      have hLsplit : L = Δ ++ Ls := List.append_cancel_left (hLkEq.symm.trans hLkSf)
      have hpsSplit : checkLeakValidPure Δ = true ∧ checkLeakValidPure Ls = true := by
        rw [hLsplit, checkLeakValidPure_append, Bool.and_eq_true] at hps
        exact hps
      have hΔpc : fetchPcsOfLeak Δ = [c₀.pc] := by
        have h1 := fetchPcsOfLeak_byteStepDelta_inImage (prof := CtProfile.bao1x) hin hr0
        have hpcw : s.ms.pc.toBitVec.setWidth 32 = c₀.pc := by
          rw [hrel.pcEq, Int64.toBitVec_ofBitVec]
          wnf_omega
        rw [h1, hpcw]
      have hpcNat : s.ms.pc.toUInt64.toNat = c₀.pc.toNat := by
        rw [hrel.pcEq]
        wnf_omega
      have hpcLt : c₀.pc.toNat < 2780 := by
        have := hin.2.2
        rw [himg, xyzzKgTextImg_size] at this
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hpcEvNat : c₀.pc.toNat % 2 = 0 := by
        have := hrel.pcEven
        simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
        omega
      have hpcBoth : checkPcPure c₀.pc.toNat = true ∧ isValidHalf (c₀.pc.toNat / 2) = true := by
        obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr0
        have hΔp := hpsSplit.1
        dsimp only [Δ] at hΔp
        unfold byteStepDelta at hΔp
        rw [hfd] at hΔp
        simp only [checkLeakValidPure, Bool.and_eq_true] at hΔp
        have hpcw : s.ms.pc.toBitVec.setWidth 32 = c₀.pc := by
          rw [hrel.pcEq, Int64.toBitVec_ofBitVec]
          wnf_omega
        rw [hpcw] at hΔp
        exact hΔp.1
      obtain ⟨d, hdec, hpure, hszOk⟩ := checkPcPure_sound him₀ hpcLt hpcEvNat hpcBoth.1
      have hpcMask : c₀.pc &&& ~~~1#32 = c₀.pc := by
        have := hrel.pcEven
        wnf_omega
      have hdec' : bioDecode (bioFetchHalf 0 sh₀ c₀.pc) (bioFetchWord32 0 sh₀ c₀.pc) = some d := by
        rwa [hpcMask] at hdec
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel hin hs1
        (by rw [hdec']; exact hpure)
      rcases hsim with ⟨hstepped, hfif, hgp, hevb, hfev, hflt, hirq, himOth, _, ks1, hdom1,
        hrel1, hmid1⟩
      let c1 := (stepCore 0 c₀ sh₀ {}).1
      let sh1 := (stepCore 0 c₀ sh₀ {}).2.1
      have hstepDet : ∀ env : BioCoreEnv, stepCore 0 c₀ sh₀ env = (c1, sh1, .stepped) :=
        fun env => by
        rw [bioCoreEnvIrrel_pure hrel.notTrapped hrel.noPending hdec hpure env {}]
        cases hr : stepCore 0 c₀ sh₀ {} with
        | mk cx p =>
          rcases p with ⟨shx, stx⟩
          have : stx = .stepped := by simpa [hr] using hstepped
          subst this
          simp [c1, sh1, hr]
      have hImPre :=
        stepCore_pure_imem_pre himg him₀ hrel hin hs1 hpsSplit.1 hpcBoth.2 hdec hpure hszOk
      have hext1 : sh1.extMem = sh₀.extMem := (hImPre {}).1
      have him1 : XyzzKgImemLoaded sh1.imems := (hImPre {}).2.1
      have hpre : ∀ e, StepPrecondStream 0 c₀ sh₀ e := fun e => (hImPre e).2.2
      have hloc1 : BioLocalSramDom ks1.data.dmem := fun a ha => hloc a ((hdom1 a).mp ha)
      obtain ⟨c2, sh2, ks2, hEx2, hrel2, him2, hfif2, hP2⟩ :=
        ih ⟨ks1, s.leak ++ Δ⟩ hmid1 (k₀ := k₀ ++ Δ) (L := Ls) (P := P) himg
          (by rw [hlk]) (fun st hq => by
            obtain ⟨hp', hlk'⟩ := hQ st hq
            exact ⟨hp', by simpa [hLsplit, List.append_assoc] using hlk'⟩)
          hpsSplit.2 hrel1 hloc1 him1
      refine ⟨c2, sh2, ks2, fun clks hcl => ?_, hrel2, him2, hfif2.trans hfif, hP2⟩
      rw [hLsplit, fetchPcsOfLeak_append, hΔpc] at hcl ⊢
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have hio1 : CoreIoExec 0 c₀ sh₀ [clk] c1 sh1 [] [c₀.pc] :=
          CoreIoExec.single (by rw [hstepDet]; exact ⟨rfl, rfl⟩) hrel.notTrapped
            (noQuantumAccess_of_stepCore_nonQuantum 0 c₀ sh₀ clk
              (by rw [hstepDet]; intro h; cases h) (by rw [hstepDet]; intro h; cases h))
            (bioCoreGpioIrrel_pure hrel.notTrapped hrel.noPending hdec hpure)
            ⟨hfif, hevb, hfev, hext1, hflt, hirq⟩ hgp himOth
        have hx1 : XyzzExec c₀ sh₀ [clk] c1 sh1 [] [c₀.pc] :=
          XyzzExec.single hio1 him₀ him1 hpre
        have hx2 := hEx2 rest (by simp at hcl; exact hcl)
        simpa using hx1.trans hx2
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 s.ms = [] := by
        unfold byteStepDelta fetchDecode
        rw [ite_eq_right hin]
      have hm : midP s := by
        unfold byteStep1 stepB at hs1
        rw [ite_eq_right hin] at hs1
        simpa [Kraken.Effects.All, hΔnil] using hs1
      exact ih s hm himg hlk hQ hps hrel hloc him₀

/-- **One-Shot Pure-Span Lifter (`xyzzExec_of_ctReach`):**
Lifts any `CtReach` execution over `xyzzKgTextImg` with valid-boundary pure RV32IMC + `{x26, x27}`
instructions and stack-only stores (`checkLeakValidPure L = true`) directly into `XyzzExec` while
preserving `XyzzRel` and `sh.fifos`. -/
theorem xyzzExec_of_ctReach
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs₀ regs₁ : RegFile 32} {st₀ st₁ : Fin 65 → BitVec 32}
    {pc₀ pc₁ : Nat} {L : LeakTrace 32}
    (hrel₀ : XyzzRel c₀ sh₀ regs₀ st₀ pc₀)
    (hreach : CtReach ⟨⟨regs₀, mkXyzzKgMem st₀, {}⟩, Int64.ofNat pc₀⟩
      ⟨⟨regs₁, mkXyzzKgMem st₁, {}⟩, Int64.ofNat pc₁⟩ L)
    (hstk : checkLeakValidPure L = true)
    (hpc₁Lt : pc₁ < 2780) (hpc₁Ev : pc₁ % 2 = 0) :
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak L)) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ pc₁ ∧
      sh₁.fifos = sh₀.fifos := by
  obtain ⟨c₁, sh₁, ks₁, hEx, hrel₁, him₁, hfif₁, hksEq⟩ :=
    pure_ct_to_xyzzExec_aux (P := fun ms => ms = ⟨⟨regs₁, mkXyzzKgMem st₁, {}⟩, Int64.ofNat pc₁⟩)
      (hreach.toEventually []) rfl rfl (fun _ h => h) hstk
      hrel₀.toKraken (bioLocalSramDom_mkXyzzKgMem st₀) hrel₀.1
  subst hksEq
  refine ⟨c₁, sh₁, hEx, ?_, hfif₁⟩
  have hpc1 : c₁.pc = BitVec.ofNat 32 pc₁ := by
    have heq := hrel₁.pcEq
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg (fun x : Int64 => x.toBitVec.toNat) heq
    have h2 : (Int64.ofNat pc₁).toBitVec = BitVec.ofNat 64 pc₁ := rfl
    rw [h2, Int64.toBitVec_ofBitVec] at h1
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
    omega
  exact ⟨him₁, hrel₁.notTrapped, hrel₁.noPending, hpc1, hpc₁Lt, hpc₁Ev,
    fun r hr => (hrel₁.regsEq r hr).symm, hrel₁.x26Eq.symm, hrel₁.x27Eq.symm,
    readBioWords_of_bioMemAgrees_mkXyzzKgMem hrel₁.memEq⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
