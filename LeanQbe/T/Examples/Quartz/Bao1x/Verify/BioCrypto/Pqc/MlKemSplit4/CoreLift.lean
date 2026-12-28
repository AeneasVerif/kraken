/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.SessionProg
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Per-Core Execution Lifting for All 24 `k4_split4` / `k4_row4` Binaries (`MlKemSplit4.CoreLift`)

Lifts `SessionProg` symbolic execution onto real `BioIsa.stepCore` + `CoreObsExec` across all 24
SHA-256-pinned 4-Bio ML-KEM binaries.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `SymStateMatches` Update Helpers -/

private theorem getReg_lt16 {s : SymCoreState} {r : Reg} {v : BitVec 32}
    (h : s.getReg r = some v) : r.toNat < 16 := by
  cases r <;> first | decide | cases h

private theorem symStateMatches_getReg {fam lvl cid s c im r v}
    (hm : SymStateMatches fam lvl cid s c im) (h : s.getReg r = some v) :
    c.regs.get r = v ∧ r.toNat < 16 :=
  ⟨hm.regs r v h, getReg_lt16 h⟩

private theorem setReg_getReg (s : SymCoreState) (r r' : Reg) (ov : Option (BitVec 32)) :
    (s.setReg r ov).getReg r' =
      if r' = r ∧ (r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x14)
      then ov else s.getReg r' := by
  cases r <;> cases r' <;> rfl

private theorem setReg_fields (s : SymCoreState) (r : Reg) (ov : Option (BitVec 32)) :
    (s.setReg r ov).trapped = s.trapped ∧ (s.setReg r ov).evMask = s.evMask ∧
    (∀ sl, (s.setReg r ov).getSp sl = s.getSp sl) := by
  cases r <;> exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem setSp_fields (s : SymCoreState) (sl : Fin 4) (ov : Option (BitVec 32)) :
    (s.setSp sl ov).trapped = s.trapped ∧ (s.setSp sl ov).evMask = s.evMask ∧
    (∀ r, (s.setSp sl ov).getReg r = s.getReg r) := by
  rcases sl with ⟨k, hk⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, fun r => by cases r <;> rfl⟩

private theorem symStateMatches_setRegOpt {fam lvl cid s c im r v pc'} (ov : Option (BitVec 32))
    (hov : ∀ w, ov = some w → v = w)
    (hm : SymStateMatches fam lvl cid s c im) (hr0 : r ≠ .x0) (hr16 : r.toNat < 16) :
    SymStateMatches fam lvl cid { s.setReg r ov with pc := pc' }
      { c with pc := BitVec.ofNat 32 pc', regs := c.regs.set r v } im :=
  have hf := setReg_fields s r ov
  { imem := hm.imem
    pc := rfl
    trapped := hm.trapped.trans hf.1.symm
    pending := hm.pending
    regs := fun r' w hw => by
      have hw : (s.setReg r ov).getReg r' = some w := by cases r' <;> exact hw
      rw [setReg_getReg] at hw
      split at hw
      · next h =>
        rw [h.1, BioRegs.get_set_same _ hr0 hr16]
        exact hov w hw
      · next h =>
        by_cases heq : r' = r
        · subst heq
          cases r' <;> simp_all [SymCoreState.getReg]
        · rw [BioRegs.get_set_of_ne _ (Ne.symm heq)]
          exact hm.regs r' w hw
    evMask := fun w hw => hm.evMask w (hf.2.1 ▸ hw)
    sp := fun sl w hw => hm.sp sl w (hf.2.2 sl ▸ hw) }

private theorem symStateMatches_setReg {fam lvl cid s c im r v pc'}
    (hm : SymStateMatches fam lvl cid s c im) (hr0 : r ≠ .x0) (hr16 : r.toNat < 16) :
    SymStateMatches fam lvl cid { s.setReg r (some v) with pc := pc' }
      { c with pc := BitVec.ofNat 32 pc', regs := c.regs.set r v } im :=
  symStateMatches_setRegOpt (some v) (fun _ h => Option.some.inj h) hm hr0 hr16

private theorem symStateMatches_write_stack {fam lvl cid s c im v pc'} (sl : Fin 4)
    (hm : SymStateMatches fam lvl cid s c im)
    (hfit : (mlkem4BioImg fam lvl cid).imageBytes ≤ 4096)
    (hge : (mlkem4BioImg fam lvl cid).imageBytes / 4 ≤ (4096 - mlkem4BioStackBytes fam lvl) / 4)
    (hlt : (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 < 1024) :
    let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
    let im' := im.writeWord (BitVec.ofNat 10 (spW + spSlotDelta sl)) v
    SymStateMatches fam lvl cid { s.setSp sl (some v) with pc := pc' }
      { c with pc := BitVec.ofNat 32 pc' } im' := by
  let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
  have hdl : ∀ j : Fin 4, spSlotDelta j < 12 := by decide
  have hdinj : ∀ a b : Fin 4, spSlotDelta a = spSlotDelta b → a = b := by decide
  have hf := setSp_fields s sl (some v)
  refine
    { imem := imemMatchesBioImg_writeWord_stack hm.imem hfit (by omega)
        (by have := hdl sl; omega) v
      pc := rfl
      trapped := hm.trapped.trans hf.1.symm
      pending := hm.pending
      regs := fun r w hw => hm.regs r w (hf.2.2 r ▸ hw)
      evMask := fun w hw => hm.evMask w (hf.2.1 ▸ hw)
      sp := fun j w hw => ?_ }
  by_cases hjeq : j = sl
  · subst hjeq
    have hv : w = v := by
      rcases j with ⟨k, hk⟩
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact (Option.some.inj hw).symm
    subst hv
    exact WordMem.readWord_writeWord_same _ _ _
  · have hne : BitVec.ofNat 10 (spW + spSlotDelta sl) ≠ BitVec.ofNat 10 (spW + spSlotDelta j) := by
      intro hbv
      have hn := congrArg BitVec.toNat hbv
      have hsl := hdl sl
      have hjl := hdl j
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spW + spSlotDelta sl < 1024),
        Nat.mod_eq_of_lt (by omega : spW + spSlotDelta j < 1024)] at hn
      exact hjeq (hdinj _ _ (by omega)).symm
    rw [WordMem.readWord_writeWord_ne _ hne]
    have hget : s.getSp j = some w := by
      rcases sl with ⟨a, ha⟩
      rcases j with ⟨b, hb⟩
      match a, ha, b, hb with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hjeq
      | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => exact hw
    exact hm.sp j w hget

/-! ## 2. Exact `evalSymStep` & Indexed Per-Step Soundness (All 24 Binaries) -/

/-- Unified per-step postcondition for `evalSymStep_sound` and `mlkem4Bio_step_at_sound`. -/
abbrev EvalStepPost (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (s' : SymCoreState) (io : SessionIoKind) (obs : BioObsStep)
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  let spSecBase := (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12
  match io with
  | .pure =>
    ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [] [c.pc] [obs] ∧
      SymStateMatches fam lvl cid s' c' (sh'.imems.get cid) ∧
      (∀ w, spSecBase ≤ w → w < 1024 →
        (sh'.imems.get cid).readWord (BitVec.ofNat 10 w) =
          (sh.imems.get cid).readWord (BitVec.ofNat 10 w)) ∧
      (∀ o, o ≠ cid → sh'.imems.get o = sh.imems.get o) ∧
      sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits
  | .fifoPop fid cmd =>
    ((sh.fifos.get fid).entries = [] →
      ∀ e, stepCore cid c sh e = (c, sh, .blocked (.fifoEmpty fid))) ∧
    (∀ rest, (sh.fifos.get fid).entries = cmd :: rest →
      ∀ clk : BitVec 30, ∃ c',
        let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
        CoreObsExec cid c sh [clk] c' sh' [.fifoPop fid cmd] [c.pc] [obs] ∧
        SymStateMatches fam lvl cid s' c' (sh'.imems.get cid))
  | .evSet m24 =>
    ∀ clk : BitVec 30, ∃ c',
      let sh' := { sh with eventBits := sh.eventBits ||| m24 }
      CoreObsExec cid c sh [clk] c' sh' [.evSet m24] [c.pc] [obs] ∧
      SymStateMatches fam lvl cid s' c' (sh'.imems.get cid)
  | .evClr m24 =>
    ∀ clk : BitVec 30, ∃ c',
      let sh' := { sh with eventBits := sh.eventBits &&& ~~~m24 }
      CoreObsExec cid c sh [clk] c' sh' [.evClr m24] [c.pc] [obs] ∧
      SymStateMatches fam lvl cid s' c' (sh'.imems.get cid)
  | .evWait m32 =>
    c.eventMask = m32 ∧ m32 ≠ 0#32 ∧
    ((m32 &&& sh.aggregatedEvents) = 0#32 →
      ∀ e, stepCore cid c sh e = (c, sh, .blocked .event)) ∧
    ((m32 &&& sh.aggregatedEvents) ≠ 0#32 →
      ∀ clk : BitVec 30, ∃ c',
        CoreObsExec cid c sh [clk] c' sh [.evWait m32 sh.aggregatedEvents] [c.pc] [obs] ∧
        SymStateMatches fam lvl cid s' c' (sh.imems.get cid))
  | .halt =>
    ∀ clk : BitVec 30,
      CoreObsExec cid c sh [clk] { c with trapped := true } sh [.halt] [c.pc] [obs] ∧
      SymStateMatches fam lvl cid s' { c with trapped := true } (sh.imems.get cid)

private theorem dec_of_chk {img : BioCryptoImage} {pc sz : Nat} {expOp : Operation}
    {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = bioImgHalfAt img pc)
    (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = bioImgWord32At img pc)
    (hchk : (match bioDecode (bioImgHalfAt img pc) (bioImgWord32At img pc) with
      | none => false
      | some d => d.size == sz && decide (d.instr.op = expOp) &&
          bioWellFormedInstr d && decNoGpio d) = true) :
    ∃ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d ∧
      d.size = sz ∧ d.instr.op = expOp ∧ bioWellFormedInstr d = true ∧
      decNoGpio d = true := by
  cases hd : bioDecode (bioImgHalfAt img pc) (bioImgWord32At img pc) with
  | none =>
    rw [hd] at hchk
    cases hchk
  | some d =>
    rw [hd] at hchk
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq] at hchk
    exact ⟨d, by rw [hfh, hfw, hd], hchk⟩

private theorem pure_reg_step {fam lvl cid s c sh rd v ma} {ms : MiniStep} {d}
    (hm : SymStateMatches fam lvl cid s c (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcC : c.pc = BitVec.ofNat 32 ms.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hdng : decNoGpio d = true)
    (hma : bioCoreMemAccess cid c sh = ma)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
      ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                regs := c.regs.set rd v }, sh, .stepped)) :
    EvalStepPost fam lvl cid { s.setReg rd (some v) with pc := (ms.pc + ms.sz) % 2 ^ 32 } .pure
      { pc := BitVec.ofNat 32 ms.pc, memAccess := ma, status := some .stepped } c sh := fun clk =>
  ⟨_, sh,
    (by
      simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
        (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl (fun _ _ => rfl) hma),
    symStateMatches_setReg hm hrd0 hrd16, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

private theorem bioCoreMemAccess_eq {cid c sh img pc isWr base off width b}
    (hnt : c.trapped = false)
    (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = bioImgHalfAt img pc)
    (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = bioImgWord32At img pc)
    (hmaSpec : decodeMemAccessSpec (bioImgHalfAt img pc) (bioImgWord32At img pc) =
      some (isWr, BitVec.ofNat 5 base.toNat, off, width))
    (hb16 : base.toNat < 16) (hregB : c.regs.get base = b) :
    bioCoreMemAccess cid c sh = some (isWr, b + off, width) := by
  unfold bioCoreMemAccess
  rw [hnt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hfh, hfw, hmaSpec]
  simp only [bioGprVal_eq_get_lt16 _ _ hb16, hregB]

private theorem evalSymStep_sw_sound {fam lvl cid s s' io obs c sh}
    {cmds cmds' : List (BitVec 32)} {ms : MiniStep} {rs base : Reg} {off : Int64}
    {d : DecodedBioInstr}
    (hm : SymStateMatches fam lvl cid s c (sh.imems.get cid))
    (hfit : (mlkem4BioImg fam lvl cid).imageBytes ≤ 4096)
    (hstkDiv4 : mlkem4BioStackBytes fam lvl % 4 = 0)
    (hspGe : (mlkem4BioImg fam lvl cid).imageBytes / 4 ≤ (4096 - mlkem4BioStackBytes fam lvl) / 4)
    (hspLt : (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 < 1024)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcC : c.pc = BitVec.ofNat 32 ms.pc)
    (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
    (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) =
      bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc)
    (hmaSpec : decodeMemAccessSpec (bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
      (bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc) =
      some (true, BitVec.ofNat 5 base.toNat, off.toBitVec.setWidth 32, 4))
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hdsz : d.size = ms.sz) (hdop : d.instr.op = .SW rs ⟨base, .int64 off⟩)
    (hdwf : bioWellFormedInstr d = true) (hdng : decNoGpio d = true)
    (hnpcEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 ms.sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32))
    (heval : (match s.getReg rs, s.getReg base with
      | some v, some b =>
        let addr := b + off.toBitVec.setWidth 32
        let sp0 := mlkem4BioSp0 fam lvl
        let slot? : Option (Fin 4) :=
          if addr == sp0 then some 0
          else if addr == sp0 + 8#32 then some 1
          else if addr == sp0 + 12#32 then some 2
          else if addr == sp0 + 44#32 then some 3
          else none
        match slot? with
        | none => none
        | some sl =>
          some ({ s.setSp sl (some v) with pc := (ms.pc + ms.sz) % 2 ^ 32 }, cmds, .pure,
            { pc := BitVec.ofNat 32 ms.pc, memAccess := some (true, addr, 4),
              status := some .stepped })
      | _, _ => none) = some (s', cmds', io, obs)) :
    EvalStepPost fam lvl cid s' io obs c sh := by
  cases hgr : s.getReg rs with
  | none => simp [hgr] at heval
  | some v =>
    cases hgb : s.getReg base with
    | none => simp [hgr, hgb] at heval
    | some b =>
      rw [hgr, hgb] at heval
      dsimp only at heval
      have ⟨hregV, hv16⟩ := symStateMatches_getReg hm hgr
      have ⟨hregB, hb16⟩ := symStateMatches_getReg hm hgb
      generalize haddrDef : b + off.toBitVec.setWidth 32 = addr at heval
      let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
      have hspEq : mlkem4BioSp0 fam lvl = BitVec.ofNat 32 (4 * spW) := by
        unfold mlkem4BioSp0
        congr 1
        omega
      have hslot : ∃ sl : Fin 4, addr = BitVec.ofNat 32 (4 * (spW + spSlotDelta sl)) ∧
          s' = { s.setSp sl (some v) with pc := (ms.pc + ms.sz) % 2 ^ 32 } ∧
          cmds' = cmds ∧ io = .pure ∧
          obs = { pc := BitVec.ofNat 32 ms.pc, memAccess := some (true, addr, 4),
                  status := some .stepped } := by
        have hmk : ∀ (sl : Fin 4) (δ : BitVec 32),
            δ = BitVec.ofNat 32 (4 * spSlotDelta sl) → addr = mlkem4BioSp0 fam lvl + δ →
            addr = BitVec.ofNat 32 (4 * (spW + spSlotDelta sl)) := fun sl δ hδ ha => by
          rw [ha, hspEq, hδ]
          wnf_omega
        by_cases h0 : addr = mlkem4BioSp0 fam lvl
        · subst h0
          simp only [beq_self_eq_true, ↓reduceIte] at heval
          cases heval
          exact ⟨0, hmk 0 0#32 rfl (by simp), rfl, rfl, rfl, rfl⟩
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at heval
          by_cases h8 : addr = mlkem4BioSp0 fam lvl + 8#32
          · subst h8
            simp only [beq_self_eq_true, ↓reduceIte] at heval
            cases heval
            exact ⟨1, hmk 1 8#32 rfl rfl, rfl, rfl, rfl, rfl⟩
          · simp only [beq_false_of_ne h8, Bool.false_eq_true, ↓reduceIte] at heval
            by_cases h12 : addr = mlkem4BioSp0 fam lvl + 12#32
            · subst h12
              simp only [beq_self_eq_true, ↓reduceIte] at heval
              cases heval
              exact ⟨2, hmk 2 12#32 rfl rfl, rfl, rfl, rfl, rfl⟩
            · simp only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte] at heval
              by_cases h44 : addr = mlkem4BioSp0 fam lvl + 44#32
              · subst h44
                simp only [beq_self_eq_true, ↓reduceIte] at heval
                cases heval
                exact ⟨3, hmk 3 44#32 rfl rfl, rfl, rfl, rfl, rfl⟩
              · simp only [beq_false_of_ne h44, Bool.false_eq_true, ↓reduceIte] at heval
                cases heval
      rcases hslot with ⟨sl, haddrEq, rfl, rfl, rfl, rfl⟩
      have hdelLt : spSlotDelta sl < 12 := (by decide : ∀ j : Fin 4, spSlotDelta j < 12) sl
      intro clk
      have hma : bioCoreMemAccess cid c sh = some (true, addr, 4) := by
        rw [← haddrDef]
        exact bioCoreMemAccess_eq hnt hfh hfw hmaSpec hb16 hregB
      let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 (spW + spSlotDelta sl)) v
      let sh' := { sh with imems := sh.imems.set cid im' }
      have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) }, sh', .stepped) :=
        fun e => by
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
            stepCoreCleanOp_sw_local cid c sh e rs base off d.size hv16 hb16
              (spW + spSlotDelta sl) (by omega) (by rw [hregB, haddrDef]; exact haddrEq),
            hdsz, hnpcEq, hregV]
      refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) }, sh',
        (by
          simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
            (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
            (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im') hma),
        (by
          rw [show sh'.imems.get cid = im' from Vec4.get_set_same _ _ _]
          exact symStateMatches_write_stack sl hm hfit hspGe hspLt),
        fun w hgeW hwLt => by
          rw [Vec4.get_set_same]
          exact imem_readWord_writeWord_secret_frame _ (by omega) hwLt v,
        fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im', rfl, rfl⟩

private theorem evalSymStep_devWr_sound {fam lvl cid s s' io obs c sh}
    {cmds cmds' : List (BitVec 32)} {ms : MiniStep} {k : Fin 3} {rs : Reg} {isCmv : Bool}
    {d : DecodedBioInstr}
    (hm : SymStateMatches fam lvl cid s c (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcC : c.pc = BitVec.ofNat 32 ms.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hdsz : d.size = ms.sz)
    (hdop : d.instr.op = if isCmv then .ADD (devWrReg k) .x0 rs
      else .ADDI (devWrReg k) rs (.int64 0))
    (hdwf : bioWellFormedInstr d = true) (hdng : decNoGpio d = true)
    (hma : bioCoreMemAccess cid c sh = none)
    (hnpcEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 ms.sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32))
    (heval : (match s.getReg rs with
      | none => none
      | some v =>
        let npc := (ms.pc + ms.sz) % 2 ^ 32
        let ob : BioObsStep :=
          { pc := BitVec.ofNat 32 ms.pc, memAccess := none, status := some .stepped }
        match k.val with
        | 0 => some ({ s with evMask := some v, pc := npc }, cmds, .pure, ob)
        | 1 => some ({ s with pc := npc }, cmds, .evSet (v.extractLsb' 0 24), ob)
        | _ => some ({ s with pc := npc }, cmds, .evClr (v.extractLsb' 0 24), ob)) =
        some (s', cmds', io, obs)) :
    EvalStepPost fam lvl cid s' io obs c sh := by
  cases hgr : s.getReg rs with
  | none => simp [hgr] at heval
  | some v =>
    rw [hgr] at heval
    have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
    have hstepOf : ∀ (dst : Reg) (hdst : dst = .x27 ∨ dst = .x28 ∨ dst = .x29),
        d.instr.op = (if isCmv then .ADD dst .x0 rs else .ADDI dst rs (.int64 0)) →
        ∀ e : BioCoreEnv, stepCore cid c sh e =
          match dst with
          | .x27 => ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32), eventMask := v },
              sh, .stepped)
          | .x28 => ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) },
              { sh with eventBits := sh.eventBits ||| v.extractLsb' 0 24 }, .stepped)
          | .x29 => ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) },
              { sh with eventBits := sh.eventBits &&& ~~~(v.extractLsb' 0 24) }, .stepped)
          | _ => (c, sh, .stepped) := fun dst hdst hdop' e => by
      rcases hdst with rfl | rfl | rfl <;> (
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop',
          stepCoreCleanOp_mv_devWr cid c sh e _ rs d.size isCmv (by simp) hrs16,
          hdsz, hnpcEq, hreg])
    rcases k with ⟨kv, hkv⟩
    have hk3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · simp only [devWrReg] at hdop heval
      cases heval
      intro clk
      refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32), eventMask := v }, sh,
        (by
          simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt (hstepOf .x27 (.inl rfl) hdop)
            (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl (fun _ _ => rfl) hma),
        { hm with pc := rfl, trapped := hm.trapped, evMask := fun _ hw => Option.some.inj hw },
        fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    · simp only [devWrReg] at hdop heval
      cases heval
      intro clk
      refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) },
        (by
          simpa [hpcC] using coreObsExec_of_step (ops := [.evSet (v.extractLsb' 0 24)]) clk hnt
            (hstepOf .x28 (.inr (.inl rfl)) hdop) (noGpio_of_dec hnt hnp hdec hdng)
            (sharedCommStateEq_refl _) rfl (fun _ _ => rfl) hma),
        { hm with pc := rfl, trapped := hm.trapped }⟩
    · simp only [devWrReg] at hdop heval
      cases heval
      intro clk
      refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) },
        (by
          simpa [hpcC] using coreObsExec_of_step (ops := [.evClr (v.extractLsb' 0 24)]) clk hnt
            (hstepOf .x29 (.inr (.inr rfl)) hdop) (noGpio_of_dec hnt hnp hdec hdng)
            (sharedCommStateEq_refl _) rfl (fun _ _ => rfl) hma),
        { hm with pc := rfl, trapped := hm.trapped }⟩

/-- Soundness of one symbolic step `evalSymStep` against real `BioIsa.stepCore` across ALL 24
binaries. -/
theorem evalSymStep_sound {fam : MlKem4BioFamily} {lvl : MlKemSecLevel} {cid : CoreId}
    {ms : MiniStep} {s s' : SymCoreState} {cmds cmds' : List (BitVec 32)}
    {io : SessionIoKind} {obs : BioObsStep}
    (hchk : checkMiniStep (mlkem4BioImg fam lvl cid) ms = true)
    (hrok : ms.regsOk = true)
    (heval : evalSymStep (mlkem4BioImg fam lvl cid) (mlkem4BioSp0 fam lvl) ms s cmds =
      some (s', cmds', io, obs))
    {c : BioCoreState} {sh : BioSharedState}
    (hm : SymStateMatches fam lvl cid s c (sh.imems.get cid)) :
    EvalStepPost fam lvl cid s' io obs c sh := by
  have hlay := mlkem4Bio_layout_and_tables_cert fam lvl cid
  have hfit : (mlkem4BioImg fam lvl cid).imageBytes ≤ 4096 := by omega
  have hdiv : (mlkem4BioImg fam lvl cid).imageBytes % 4 = 0 := hlay.2.2.2.2.2.2.2.1
  have hstkDiv4 : mlkem4BioStackBytes fam lvl % 4 = 0 := by cases fam <;> cases lvl <;> decide
  have hspGe : (mlkem4BioImg fam lvl cid).imageBytes / 4 ≤
      (4096 - mlkem4BioStackBytes fam lvl) / 4 := by omega
  have hspLt : (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 < 1024 := by
    cases fam <;> cases lvl <;> decide
  unfold checkMiniStep at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hpcEv, hpcBd, hmaSpec, hdecChk⟩
  unfold evalSymStep at heval
  have hntS : s.trapped = false ∧ s.pc = ms.pc := by
    revert heval
    cases ht : s.trapped <;> cases he : (s.pc != ms.pc) <;> simp_all
  have hnt : c.trapped = false := hm.trapped.trans hntS.1
  have hnp : c.pendingWb = none := hm.pending
  have hpcC : c.pc = BitVec.ofNat 32 ms.pc := hm.pc.trans (congrArg _ hntS.2)
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 ms.pc :=
    hpcC ▸ pc32_of_even_nat ms.pc hpcEv (by omega)
  have hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) =
      bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc :=
    hpc32 ▸ bioFetchHalf_of_imem hm.imem hfit hdiv hpcEv (by omega)
  have hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) =
      bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc :=
    hpc32 ▸ bioFetchWord32_of_imem hm.imem hfit hdiv hpcEv hpcBd
  have hmaNone : ms.op.expectedMemSpec = none → bioCoreMemAccess cid c sh = none := fun hn => by
    unfold bioCoreMemAccess
    rw [hnt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfh, hfw, hmaSpec, hn]
  unfold MiniStep.regsOk at hrok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrok
  have hszEv : ms.sz % 2 = 0 := by rcases hrok.1 with h | h <;> omega
  have hszLt : ms.pc + ms.sz < 2 ^ 32 := by rcases hrok.1 with h | h <;> omega
  have hnpcEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 ms.sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) :=
    hpc32 ▸ pc_add_sz_even ms.pc ms.sz hpcEv hszEv hszLt
  simp only [hntS.1, hntS.2, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at heval
  cases hop : ms.op with
  | lui rd imm =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases heval
    exact pure_reg_step hm hnt hnp hpcC hdec hdng (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
      hrok.2.1 hrok.2.2 fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_lui cid c sh e rd imm d.size hrok.2.1 hrok.2.2, hdsz, hnpcEq]
  | auipc rd imm =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases heval
    exact pure_reg_step hm hnt hnp hpcC hdec hdng (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
      hrok.2.1 hrok.2.2 fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_auipc cid c sh e rd imm d.size hrok.2.1 hrok.2.2, hdsz, hnpcEq, hpc32]
  | immAlu k rd rs imm =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some a =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      exact pure_reg_step hm hnt hnp hpcC hdec hdng
        (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrok.2.1 hrok.2.2.1 fun e => by
          rcases k with ⟨kv, hkv⟩
          have hk3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
          rcases hk3 with rfl | rfl | rfl <;> (
            have hcl := stepCoreCleanOp_imm_alu cid c sh e ⟨_, hkv⟩ rd rs imm d.size
              hrok.2.1 hrok.2.2.1 hrs16
            simp only [] at hcl hdop ⊢
            rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
              hdsz, hnpcEq, hreg])
  | immShift isL rd rs shamt =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some a =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      exact pure_reg_step hm hnt hnp hpcC hdec hdng
        (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrok.2.1 hrok.2.2.1 fun e => by
          have hcl := stepCoreCleanOp_imm_shift cid c sh e isL rd rs shamt d.size hrok.2.1
            hrok.2.2.1 hrs16 hrok.2.2.2.2
          dsimp only at hcl
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
            hdsz, hnpcEq, hreg]
  | regAlu isAdd rd r1 r2 =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr1 : s.getReg r1 with
    | none => simp [hgr1] at heval
    | some a =>
      cases hgr2 : s.getReg r2 with
      | none => simp [hgr1, hgr2] at heval
      | some b =>
        rw [hgr1, hgr2] at heval
        cases heval
        have ⟨hreg1, hr116⟩ := symStateMatches_getReg hm hgr1
        have ⟨hreg2, hr216⟩ := symStateMatches_getReg hm hgr2
        exact pure_reg_step hm hnt hnp hpcC hdec hdng
          (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrok.2.1 hrok.2.2.1 fun e => by
            have hcl := stepCoreCleanOp_reg_alu cid c sh e isAdd rd r1 r2 d.size hrok.2.1
              hrok.2.2.1 hr116 hr216
            dsimp only at hcl
            rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
              hdsz, hnpcEq, hreg1, hreg2]
  | lw rd base off =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgb : s.getReg base with
    | none => simp [hgb] at heval
    | some b =>
      rw [hgb] at heval
      dsimp only at heval
      have ⟨hregB, hb16⟩ := symStateMatches_getReg hm hgb
      generalize haddrDef : b + off.toBitVec.setWidth 32 = addr at heval
      have hval : ∃ v,
          (if addr == mlkem4BioSp0 fam lvl then s.sp0
           else if (addr.toNat % 4 == 0) = true ∧
              addr.toNat + 4 ≤ (mlkem4BioImg fam lvl cid).imageBytes
           then some (bioImgWordAt (mlkem4BioImg fam lvl cid) (addr.toNat / 4))
           else none) = some v ∧
          bioReadWord32 cid sh addr = v ∧ isAligned .W32 addr = true := by
        by_cases hsp : addr = mlkem4BioSp0 fam lvl
        · simp only [hsp, beq_self_eq_true, ↓reduceIte] at heval ⊢
          cases hsp0 : s.sp0 with
          | none => simp [hsp0] at heval
          | some v =>
            refine ⟨v, rfl, ?_, by
              unfold mlkem4BioSp0 isAligned
              cases fam <;> cases lvl <;> decide⟩
            have haddrEq : mlkem4BioSp0 fam lvl =
                BitVec.ofNat 32 (4 * ((4096 - mlkem4BioStackBytes fam lvl) / 4)) := by
              unfold mlkem4BioSp0
              congr 1
              omega
              
            rw [haddrEq, bioReadWord32_local_at cid sh _ (by omega)]
            exact hm.sp 0 v hsp0
        · simp only [beq_false_of_ne hsp, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hal : (addr.toNat % 4 == 0) = true ∧
              addr.toNat + 4 ≤ (mlkem4BioImg fam lvl cid).imageBytes
          · simp only [hal]
            have hmod : addr.toNat % 4 = 0 := beq_iff_eq.mp hal.1
            refine ⟨bioImgWordAt (mlkem4BioImg fam lvl cid) (addr.toNat / 4), rfl, ?_,
              by unfold isAligned; rw [show addr.extractLsb' 0 2 = 0#2 from by wnf_omega]; rfl⟩
            have haddrEq : addr = BitVec.ofNat 32 (4 * (addr.toNat / 4)) := by
              have hlt32 : addr.toNat < 2 ^ 32 := addr.isLt
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            have hloc := bioReadWord32_local_at cid sh (addr.toNat / 4) (by omega)
            rw [← haddrEq] at hloc
            exact hloc.trans (hm.imem (addr.toNat / 4) (by omega))
          · simp only [hal] at heval
            cases heval
      rcases hval with ⟨v, hvEq, hread, hal⟩
      rw [hvEq] at heval
      cases heval
      have hma : bioCoreMemAccess cid c sh = some (false, addr, 4) := by
        rw [← haddrDef]
        exact bioCoreMemAccess_eq hnt hfh hfw (by simpa [hop, MiniOp.expectedMemSpec] using hmaSpec)
          hb16 hregB
      exact pure_reg_step hm hnt hnp hpcC hdec hdng hma hrok.2.1 hrok.2.2.1 fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_lw_local cid c sh e rd base off d.size hrok.2.1 hrok.2.2.1 hb16
            (by rwa [hregB, haddrDef]), hdsz, hnpcEq, hregB, haddrDef, hread]
  | lhu rd base off =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgb : s.getReg base with
    | none => simp [hgb] at heval
    | some b =>
      rw [hgb] at heval
      dsimp only at heval
      have ⟨hregB, hb16⟩ := symStateMatches_getReg hm hgb
      generalize haddrDef : b + off.toBitVec.setWidth 32 = addr at heval
      have hcond : (addr.toNat % 2 == 0) = true ∧
          addr.toNat + 2 ≤ (mlkem4BioImg fam lvl cid).imageBytes := by
        by_cases hc : (addr.toNat % 2 == 0) = true ∧
            addr.toNat + 2 ≤ (mlkem4BioImg fam lvl cid).imageBytes
        · exact hc
        · simp only [hc, ↓reduceIte] at heval
          cases heval
      simp only [hcond] at heval
      cases heval
      have hmod2 : addr.toNat % 2 = 0 := beq_iff_eq.mp hcond.1
      have hread : bioReadHalf cid sh addr =
          bioImgHalfAt (mlkem4BioImg fam lvl cid) addr.toNat := by
        have hloc := bioReadHalf_of_imem hm.imem hfit hdiv hmod2 hcond.2
        rwa [show BitVec.ofNat 32 addr.toNat = addr by wnf_omega] at hloc
      have hal : isAligned .W16 addr = true := by
        unfold isAligned
        dsimp only
        rw [show addr.getLsbD 0 = false from by wnf_omega]
        rfl
      have hma : bioCoreMemAccess cid c sh = some (false, addr, 2) := by
        rw [← haddrDef]
        exact bioCoreMemAccess_eq hnt hfh hfw (by simpa [hop, MiniOp.expectedMemSpec] using hmaSpec)
          hb16 hregB
      exact pure_reg_step hm hnt hnp hpcC hdec hdng hma hrok.2.1 hrok.2.2.1 fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_lhu_local cid c sh e rd base off d.size hrok.2.1 hrok.2.2.1 hb16
            (by rwa [hregB, haddrDef]), hdsz, hnpcEq, hregB, haddrDef, hread]
  | sw rs base off =>
    simp only [hop, MiniOp.toBioOp?] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    exact evalSymStep_sw_sound hm hfit hstkDiv4 hspGe hspLt hnt hnp hpcC hfh hfw
      (by simpa [hop, MiniOp.expectedMemSpec] using hmaSpec) hdec hdsz hdop hdwf hdng hnpcEq heval
  | jal rd imm =>
    simp only [hop, MiniOp.toBioOp?, decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases heval
    intro clk
    have htgtEq : BitVec.ofNat 32
        (((BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat) =
        (BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by wnf_omega
    have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
        (if rd == .x0 then
          { c with pc := (BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 }
         else
          { c with pc := (BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32,
                   regs := c.regs.set rd (BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32)) },
         sh, .stepped) := fun e => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
        stepCoreCleanOp_jal cid c sh e rd imm d.size hrok.2, hdsz, hnpcEq, hpc32]
    refine ⟨if rd == .x0 then
        { c with pc := (BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 }
      else
        { c with pc := (BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32,
                 regs := c.regs.set rd (BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32)) }, sh,
      (by
        simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
          (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
          (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))),
      ?_, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    by_cases hrd0 : rd = .x0
    · subst hrd0
      simp only [show (Reg.x0 == .x0) = true from rfl, ↓reduceIte]
      exact { hm with pc := htgtEq.symm }
    · simp only [(pure_rd_lt16_ne0 hrd0 hrok.2).1, Bool.false_eq_true, ↓reduceIte]
      have hm' := symStateMatches_setReg (pc' :=
        ((BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat)
        (v := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32)) hm hrd0 hrok.2
      rwa [htgtEq] at hm'
  | jalr rs =>
    simp only [hop, MiniOp.toBioOp?] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some v =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      intro clk
      have htgtEq : BitVec.ofNat 32 (v &&& ~~~1#32).toNat = v &&& ~~~1#32 := by wnf_omega
      have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := v &&& ~~~1#32 }, sh, .stepped) := fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_jr cid c sh e rs d.size hrs16, hreg]
      refine ⟨{ c with pc := v &&& ~~~1#32 }, sh,
        (by
          simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
            (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
            (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))),
        { hm with pc := htgtEq.symm, trapped := hnt }, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | fifoPop rd fid =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases cmds with
    | nil => cases heval
    | cons cmd restCmd =>
      cases heval
      refine ⟨fun hemp e => stepCore_fifoPop_blocked_empty e hnt hnp hdec hdwf hdop hemp,
        fun rest hent clk => ?_⟩
      have hio := coreIoExec_fifoPop clk hnt hnp hdec hdwf hdop hrok.2.1 hrok.2.2 hent
      rw [hdsz, hnpcEq] at hio
      refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                       regs := c.regs.set rd cmd },
        ⟨hio, ?_⟩, symStateMatches_setReg hm hrok.2.1 hrok.2.2⟩
      have hhr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
      have hhv : (sh.fifos.get fid).pop.1 = cmd := by
        cases hf : sh.fifos.get fid with
        | mk es lr =>
          simp only [hf] at hent
          simp [BioFifo.pop, hent]
      have hsc : stepCore cid c sh { quantum := false, clkCount := clk } =
          ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                    regs := c.regs.set rd cmd },
           { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := by
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hdwf, hdop]
        have hok := stepCoreCleanOp_mv_popFifo_ok cid c sh { quantum := false, clkCount := clk }
          fid rd d.size hrok.2.1 hrok.2.2 hhr
        dsimp only at hok
        rw [hhv, hdsz, hnpcEq] at hok
        rwa [hdsz]
      rw [bioCoreObsTrace_single_eq clk hsc (hmaNone (by simp [hop, MiniOp.expectedMemSpec])), hpcC]
  | devWr k rs isCmv =>
    simp only [hop, MiniOp.toBioOp?] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    exact evalSymStep_devWr_sound hm hnt hnp hpcC hdec hdsz hdop hdwf hdng
      (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hnpcEq (by rwa [hntS.1])
  | evWait rd =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, decide_eq_true_eq] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgm : s.evMask with
    | none => simp [hgm] at heval
    | some m =>
      rw [hgm] at heval
      by_cases hm0 : m = 0#32
      · simp [hm0] at heval
      · simp [hm0] at heval
        rcases heval with ⟨rfl, rfl, rfl, rfl⟩
        have hcm : c.eventMask = m := hm.evMask m hgm
        refine ⟨hcm, hm0, fun hblk e => by
            rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop]
            exact stepCoreCleanOp_cmv_evWait_blocked cid c sh e rd d.size (hcm ▸ hm0) (hcm ▸ hblk),
          fun hrdy clk => ?_⟩
        have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                      regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := fun e => by
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
            stepCoreCleanOp_cmv_evWait_ok cid c sh e rd d.size hrok.2.1 hrok.2.2
              (.inr (hcm ▸ hrdy)), hdsz, hnpcEq]
        refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                         regs := c.regs.set rd sh.aggregatedEvents },
          (by
            simpa [hpcC] using coreObsExec_of_step (ops := [.evWait m sh.aggregatedEvents]) clk hnt
              hstep (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
              (fun _ _ => rfl) (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))),
          symStateMatches_setRegOpt none (fun _ h => nomatch h) hm hrok.2.1 hrok.2.2⟩
  | halt =>
    simp only [hop, MiniOp.toBioOp?] at hdecChk heval
    have hdecNone : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
      rw [hfh, hfw]
      cases hd : bioDecode (bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
          (bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc) with
      | none => rfl
      | some _ =>
        rw [hd] at hdecChk
        cases hdecChk
    cases heval
    intro clk
    refine ⟨⟨coreIoExec_halt_trap clk hnt hnp hdecNone, ?_⟩, { hm with pc := hpcC, trapped := rfl }⟩
    have hst : stepCore cid c sh { quantum := false, clkCount := clk } =
        ({ c with trapped := true }, sh, .trapped) := by
      unfold stepCore
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecNone]
    rw [bioCoreObsTrace_single_eq clk hst (hmaNone (by simp [hop, MiniOp.expectedMemSpec])), hpcC]

private theorem runSymPrefix_isSome_le {fam lvl cid} {n k : Nat} (hle : k ≤ n)
    (h : (runSymPrefix fam lvl cid n).isSome = true) :
    (runSymPrefix fam lvl cid k).isSome = true := by
  induction n with
  | zero => exact (show k = 0 by omega) ▸ h
  | succ m ih =>
    by_cases hkm : k ≤ m
    · apply ih hkm
      unfold runSymPrefix at h
      cases hm : runSymPrefix fam lvl cid m with
      | none =>
        rw [hm] at h
        cases h
      | some _ => rfl
    · exact (show k = m + 1 by omega) ▸ h

/-- **Indexed Per-Step Soundness (`mlkem4Bio_step_at_sound`, All 24 Binaries):** -/
theorem mlkem4Bio_step_at_sound (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    {k : Nat} (hk : k < mlkem4BioSessionLen fam cid) {c : BioCoreState} {sh : BioSharedState}
    (hm : SymStateMatches fam lvl cid (symStateAt fam lvl cid k) c (sh.imems.get cid)) :
    let info := symStepInfoAt fam lvl cid k
    EvalStepPost fam lvl cid (symStateAt fam lvl cid (k + 1)) info.1 info.2 c sh := by
  have hcert := mlkem4BioSessionProg_cert fam lvl cid
  have hsym := mlkem4Bio_symTrace_cert fam lvl cid
  have hsome1 := runSymPrefix_isSome_le (by omega : k + 1 ≤ mlkem4BioSessionLen fam cid) hsym.1
  have hsome0 := runSymPrefix_isSome_le (by omega : k ≤ mlkem4BioSessionLen fam cid) hsym.1
  cases hr0 : runSymPrefix fam lvl cid k with
  | none =>
    rw [hr0] at hsome0
    cases hsome0
  | some p0 =>
    rcases p0 with ⟨s0, cmds0, tr0⟩
    have hltLen : k < (mlkem4BioSessionProg fam lvl cid).length := by omega
    have hmsEq : (mlkem4BioSessionProg fam lvl cid)[k]? =
        some ((mlkem4BioSessionProg fam lvl cid)[k]'hltLen) := List.getElem?_eq_getElem hltLen
    have hchk : checkMiniStep (mlkem4BioImg fam lvl cid)
        ((mlkem4BioSessionProg fam lvl cid)[k]'hltLen) = true :=
      List.all_eq_true.mp hcert.1 _ (List.getElem_mem hltLen)
    have hrok : ((mlkem4BioSessionProg fam lvl cid)[k]'hltLen).regsOk = true :=
      List.all_eq_true.mp hcert.2.1 _ (List.getElem_mem hltLen)
    cases hev : evalSymStep (mlkem4BioImg fam lvl cid) (mlkem4BioSp0 fam lvl)
        ((mlkem4BioSessionProg fam lvl cid)[k]'hltLen) s0 cmds0 with
    | none =>
      unfold runSymPrefix at hsome1
      rw [hr0, hmsEq] at hsome1
      dsimp only at hsome1
      rw [hev] at hsome1
      cases hsome1
    | some p1 =>
      rcases p1 with ⟨s1, cmds1, io1, obs1⟩
      have hr1 : runSymPrefix fam lvl cid (k + 1) = some (s1, cmds1, tr0 ++ [(io1, obs1)]) := by
        unfold runSymPrefix
        rw [hr0, hmsEq]
        dsimp only
        rw [hev]
      have hs0Eq : symStateAt fam lvl cid k = s0 := by
        unfold symStateAt
        rw [hr0]
      have hs1Eq : symStateAt fam lvl cid (k + 1) = s1 := by
        unfold symStateAt
        rw [hr1]
      have hinfoEq : symStepInfoAt fam lvl cid k = (io1, obs1) := by
        unfold symStepInfoAt
        rw [hr1]
        simp [List.getLast?_append]
      rw [hs0Eq] at hm
      dsimp only
      rw [hinfoEq, hs1Eq]
      exact evalSymStep_sound hchk hrok hev hm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4
