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
SHA-256-pinned 4-Bio ML-KEM binaries, proving exact transitions, `fifoPop`/`evWait` blocking, IMEM
preservation, and secret-SRAM `[sp₀ + 48 .. 4096)` framing.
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

private theorem symStateMatches_getReg {fam lvl cid s c im r v}
    (hm : SymStateMatches fam lvl cid s c im) (h : s.getReg r = some v) :
    c.regs.get r = v ∧ r.toNat < 16 := by
  cases r with
  | x0 =>
    cases h
    exact ⟨rfl, by decide⟩
  | x1 => exact ⟨hm.2.2.2.2.1 v h, by decide⟩
  | x2 => exact ⟨hm.2.2.2.2.2.1 v h, by decide⟩
  | x3 => exact ⟨hm.2.2.2.2.2.2.1 v h, by decide⟩
  | x5 => exact ⟨hm.2.2.2.2.2.2.2.1 v h, by decide⟩
  | x6 => exact ⟨hm.2.2.2.2.2.2.2.2.1 v h, by decide⟩
  | x7 => exact ⟨hm.2.2.2.2.2.2.2.2.2.1 v h, by decide⟩
  | x14 => exact ⟨hm.2.2.2.2.2.2.2.2.2.2.1 v h, by decide⟩
  | _ => cases h

private theorem symStateMatches_setRegOpt {fam lvl cid s c im r v pc'} (ov : Option (BitVec 32))
    (hov : ∀ w, ov = some w → v = w)
    (hm : SymStateMatches fam lvl cid s c im) (hr0 : r ≠ .x0) (hr16 : r.toNat < 16) :
    SymStateMatches fam lvl cid { s.setReg r ov with pc := pc' }
      { c with pc := BitVec.ofNat 32 pc', regs := c.regs.set r v } im := by
  cases r <;> first
    | exact absurd rfl hr0
    | exact absurd hr16 (by decide)
    | refine ⟨hm.1, rfl, hm.2.2.1, hm.2.2.2.1,
        fun w hw => by first | exact hov w hw | exact hm.2.2.2.2.1 w hw,
        fun w hw => by first | exact hov w hw | exact hm.2.2.2.2.2.1 w hw,
        fun w hw => by first | exact hov w hw | exact hm.2.2.2.2.2.2.1 w hw,
        fun w hw => by first | exact hov w hw | exact hm.2.2.2.2.2.2.2.1 w hw,
        fun w hw => by first | exact hov w hw | exact hm.2.2.2.2.2.2.2.2.1 w hw,
        fun w hw => by first | exact hov w hw | exact hm.2.2.2.2.2.2.2.2.2.1 w hw,
        fun w hw => by first | exact hov w hw | exact hm.2.2.2.2.2.2.2.2.2.2.1 w hw,
        hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem symStateMatches_setReg {fam lvl cid s c im r v pc'}
    (hm : SymStateMatches fam lvl cid s c im) (hr0 : r ≠ .x0) (hr16 : r.toNat < 16) :
    SymStateMatches fam lvl cid { s.setReg r (some v) with pc := pc' }
      { c with pc := BitVec.ofNat 32 pc', regs := c.regs.set r v } im :=
  symStateMatches_setRegOpt (some v) (fun _ h => Option.some.inj h) hm hr0 hr16

private theorem symStateMatches_setReg_none {fam lvl cid s c im r v pc'}
    (hm : SymStateMatches fam lvl cid s c im) (hr0 : r ≠ .x0) (hr16 : r.toNat < 16) :
    SymStateMatches fam lvl cid { s.setReg r none with pc := pc' }
      { c with pc := BitVec.ofNat 32 pc', regs := c.regs.set r v } im :=
  symStateMatches_setRegOpt none (fun _ h => nomatch h) hm hr0 hr16

private theorem symStateMatches_write_stack {fam lvl cid s c im v pc' delta}
    (hm : SymStateMatches fam lvl cid s c im)
    (hfit : (mlkem4BioImg fam lvl cid).imageBytes ≤ 4096)
    (hge : (mlkem4BioImg fam lvl cid).imageBytes / 4 ≤ (4096 - mlkem4BioStackBytes fam lvl) / 4)
    (hlt : (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 < 1024)
    (hdel : delta = 0 ∨ delta = 2 ∨ delta = 3 ∨ delta = 11) :
    let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
    let im' := im.writeWord (BitVec.ofNat 10 (spW + delta)) v
    let s' : SymCoreState := match delta with
      | 0 => { s with sp0 := some v, pc := pc' }
      | 2 => { s with sp8 := some v, pc := pc' }
      | 3 => { s with sp12 := some v, pc := pc' }
      | _ => { s with sp44 := some v, pc := pc' }
    SymStateMatches fam lvl cid s' { c with pc := BitVec.ofNat 32 pc' } im' := by
  dsimp only
  let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
  have hdelLt : delta < 12 := by rcases hdel with rfl | rfl | rfl | rfl <;> decide
  have him' : ImemMatchesBioImg (mlkem4BioImg fam lvl cid)
      (im.writeWord (BitVec.ofNat 10 (spW + delta)) v) :=
    imemMatchesBioImg_writeWord_stack hm.1 hfit (by omega) (by omega) v
  have hne : ∀ a b : Nat, a ≠ b → a < 12 → b < 12 →
      BitVec.ofNat 10 (spW + a) ≠ BitVec.ofNat 10 (spW + b) := fun a b hab ha hb hEq => by
    have hn := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spW + a < 1024),
      Nat.mod_eq_of_lt (by omega : spW + b < 1024)] at hn
    omega
  have hne0 : ∀ a : Nat, a ≠ 0 → a < 12 →
      BitVec.ofNat 10 (spW + a) ≠ BitVec.ofNat 10 spW := fun a ha hltA => by
    simpa [Nat.add_zero] using hne a 0 ha hltA (by decide)
  rcases hdel with rfl | rfl | rfl | rfl <;>
    refine ⟨him', rfl, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1,
      fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  all_goals
    first
    | (rw [Option.some.inj hw]
       exact WordMem.readWord_writeWord_same _ _ _)
    | (rw [WordMem.readWord_writeWord_ne _ (hne _ _ (by decide) (by decide) (by decide))]
       first
       | exact hm.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw
       | exact hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw
       | exact hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw
       | exact hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w hw)
    | (rw [WordMem.readWord_writeWord_ne _ (hne0 _ (by decide) (by decide))]
       exact hm.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw)

/-! ## 2. Exact `evalSymStep` & Indexed Per-Step Soundness (All 24 Binaries) -/

/-- Soundness of one symbolic step `evalSymStep` against real `BioIsa.stepCore` across ALL 24
binaries: proves exact `CoreObsExec` (`CoreIoExec` + `(pc, memAccess, status)` `BioObsStep`),
exact blocking behavior for `fifoPop`/`evWait`, `SymStateMatches` preservation, IMEM
preservation, and secret-SRAM `[sp₀ + 48 .. 4096)` preservation! -/
private theorem dec_of_chk {img : BioCryptoImage} {pc sz : Nat} {expOp : Kraken.RISCV.Operation}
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

private theorem pure_reg_step {fam lvl cid s c sh rd v} {ms : MiniStep} {d}
    (hm : SymStateMatches fam lvl cid s c (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcC : c.pc = BitVec.ofNat 32 ms.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hdng : decNoGpio d = true)
    (hma : bioCoreMemAccess cid c sh = none)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
      ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                regs := c.regs.set rd v }, sh, .stepped)) :
    ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [] [c.pc]
        [{ pc := BitVec.ofNat 32 ms.pc, memAccess := none, status := some .stepped }] ∧
      SymStateMatches fam lvl cid
        { s.setReg rd (some v) with pc := (ms.pc + ms.sz) % 2 ^ 32 } c' (sh'.imems.get cid) ∧
      (∀ w, (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 ≤ w → w < 1024 →
        (sh'.imems.get cid).readWord (BitVec.ofNat 10 w) =
          (sh.imems.get cid).readWord (BitVec.ofNat 10 w)) ∧
      (∀ o, o ≠ cid → sh'.imems.get o = sh.imems.get o) ∧
      sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits := fun clk =>
  ⟨_, sh,
    by
      simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
        (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
        (fun _ _ => rfl) hma,
    symStateMatches_setReg hm hrd0 hrd16,
    fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

private abbrev EvalStepPost (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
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

private theorem evalSymStep_mem_sound {fam : MlKem4BioFamily} {lvl : MlKemSecLevel} {cid : CoreId}
    {ms : MiniStep} {s s' : SymCoreState} {cmds cmds' : List (BitVec 32)}
    {io : SessionIoKind} {obs : BioObsStep} {c : BioCoreState} {sh : BioSharedState}
    (hm : SymStateMatches fam lvl cid s c (sh.imems.get cid))
    (hfit : (mlkem4BioImg fam lvl cid).imageBytes ≤ 4096)
    (hdiv : (mlkem4BioImg fam lvl cid).imageBytes % 4 = 0)
    (hstkDiv4 : mlkem4BioStackBytes fam lvl % 4 = 0)
    (hspGe : (mlkem4BioImg fam lvl cid).imageBytes / 4 ≤
      (4096 - mlkem4BioStackBytes fam lvl) / 4)
    (hspLt : (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 < 1024)
    (hmaSpec : decodeMemAccessSpec (bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
      (bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc) = ms.op.expectedMemSpec)
    (hdecChk : (match ms.op.toBioOp? with
      | none => match bioDecode (bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
          (bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc) with
        | none => ms.sz == 2 | some _ => false
      | some expOp => match bioDecode (bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
          (bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc) with
        | none => false
        | some d => d.size == ms.sz && decide (d.instr.op = expOp) &&
            bioWellFormedInstr d && decNoGpio d) = true)
    (hrok : ms.regsOk = true)
    (hntS : s.trapped = false ∧ s.pc = ms.pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcC : c.pc = BitVec.ofNat 32 ms.pc)
    (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
    (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) =
      bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc)
    (hnpcEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 ms.sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32))
    (heval : evalSymStep (mlkem4BioImg fam lvl cid) (mlkem4BioSp0 fam lvl) ms s cmds =
      some (s', cmds', io, obs))
    (hmem : match ms.op with | .lw _ _ _ | .lhu _ _ _ | .sw _ _ _ => True | _ => False) :
    EvalStepPost fam lvl cid s' io obs c sh := by
  unfold EvalStepPost
  unfold evalSymStep at heval
  unfold MiniStep.regsOk at hrok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrok
  simp only [hntS.1, hntS.2, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at heval
  dsimp only
  cases hop : ms.op with
  | lw rd base off =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _⟩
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
            refine ⟨v, rfl, ?_, ?_⟩
            · have haddrEq : mlkem4BioSp0 fam lvl =
                  BitVec.ofNat 32 (4 * ((4096 - mlkem4BioStackBytes fam lvl) / 4)) := by
                unfold mlkem4BioSp0
                congr 1
                omega
              rw [haddrEq, bioReadWord32_local_at cid sh _ (by omega)]
              exact hm.2.2.2.2.2.2.2.2.2.2.2.2.1 v hsp0
            · unfold mlkem4BioSp0 isAligned
              cases fam <;> cases lvl <;> decide
        · simp only [beq_false_of_ne hsp, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hal : (addr.toNat % 4 == 0) = true ∧
              addr.toNat + 4 ≤ (mlkem4BioImg fam lvl cid).imageBytes
          · simp only [hal]
            have hmod : addr.toNat % 4 = 0 := beq_iff_eq.mp hal.1
            refine ⟨bioImgWordAt (mlkem4BioImg fam lvl cid) (addr.toNat / 4), rfl, ?_, ?_⟩
            · have haddrEq : addr = BitVec.ofNat 32 (4 * (addr.toNat / 4)) := by
                have hlt32 : addr.toNat < 2 ^ 32 := addr.isLt
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega)]
                omega
              have hloc := bioReadWord32_local_at cid sh (addr.toNat / 4) (by omega)
              rw [← haddrEq] at hloc
              exact hloc.trans (hm.1 (addr.toNat / 4) (by omega))
            · unfold isAligned
              rw [show addr.extractLsb' 0 2 = 0#2 from by wnf_omega]
              rfl
          · simp only [hal] at heval
            cases heval
      rcases hval with ⟨v, hvEq, hread, hal⟩
      rw [hvEq] at heval
      cases heval
      intro clk
      have hma : bioCoreMemAccess cid c sh = some (false, addr, 4) := by
        unfold bioCoreMemAccess
        rw [hnt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfh, hfw, hmaSpec]
        simp only [hop, MiniOp.expectedMemSpec, bioGprVal_eq_get_lt16 _ _ hb16, hregB, haddrDef]
      have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                    regs := c.regs.set rd v }, sh, .stepped) := fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_lw_local cid c sh e rd base off d.size hrd0 hrd16 hb16
            (by rwa [hregB, haddrDef]), hdsz, hnpcEq, hregB, haddrDef, hread]
      refine ⟨_, sh, ?_, symStateMatches_setReg hm hrd0 hrd16,
        fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
        (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
        (fun _ _ => rfl) hma
  | lhu rd base off =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _⟩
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
        have haddrEq : addr = BitVec.ofNat 32 addr.toNat := by wnf_omega
        have hloc := bioReadHalf_of_imem hm.1 hfit hdiv hmod2 hcond.2
        rw [← haddrEq] at hloc
        exact hloc
      have hal : isAligned .W16 addr = true := by
        unfold isAligned
        dsimp only
        rw [show addr.getLsbD 0 = false from by wnf_omega]
        rfl
      intro clk
      have hma : bioCoreMemAccess cid c sh = some (false, addr, 2) := by
        unfold bioCoreMemAccess
        rw [hnt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfh, hfw, hmaSpec]
        simp only [hop, MiniOp.expectedMemSpec, bioGprVal_eq_get_lt16 _ _ hb16, hregB, haddrDef]
      have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                    regs := c.regs.set rd
                      ((bioImgHalfAt (mlkem4BioImg fam lvl cid) addr.toNat).zeroExtend 32) },
           sh, .stepped) := fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_lhu_local cid c sh e rd base off d.size hrd0 hrd16 hb16
            (by rwa [hregB, haddrDef]), hdsz, hnpcEq, hregB, haddrDef, hread]
      refine ⟨_, sh, ?_, symStateMatches_setReg hm hrd0 hrd16,
        fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
        (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
        (fun _ _ => rfl) hma
  | sw rs base off =>
    simp only [hop, MiniOp.toBioOp?] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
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
        have hslot : ∃ delta : Nat, (delta = 0 ∨ delta = 2 ∨ delta = 3 ∨ delta = 11) ∧
            addr = BitVec.ofNat 32 (4 * (spW + delta)) ∧
            (s' = match delta with
              | 0 => { s with sp0 := some v, pc := (ms.pc + ms.sz) % 2 ^ 32 }
              | 2 => { s with sp8 := some v, pc := (ms.pc + ms.sz) % 2 ^ 32 }
              | 3 => { s with sp12 := some v, pc := (ms.pc + ms.sz) % 2 ^ 32 }
              | _ => { s with sp44 := some v, pc := (ms.pc + ms.sz) % 2 ^ 32 }) ∧
            cmds' = cmds ∧ io = .pure ∧
            obs = { pc := BitVec.ofNat 32 ms.pc,
                    memAccess := some (true, addr, 4), status := some .stepped } := by
          by_cases h0 : addr = mlkem4BioSp0 fam lvl
          · subst h0
            simp only [beq_self_eq_true, ↓reduceIte] at heval
            cases heval
            exact ⟨0, .inl rfl, by rw [hspEq, Nat.add_zero], by simp [hntS.1], rfl, rfl, rfl⟩
          · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at heval
            by_cases h8 : addr = mlkem4BioSp0 fam lvl + 8#32
            · subst h8
              simp only [beq_self_eq_true, ↓reduceIte] at heval
              cases heval
              refine ⟨2, .inr (.inl rfl), ?_, by simp [hntS.1], rfl, rfl, rfl⟩
              rw [hspEq]
              wnf_omega
            · simp only [beq_false_of_ne h8, Bool.false_eq_true, ↓reduceIte] at heval
              by_cases h12 : addr = mlkem4BioSp0 fam lvl + 12#32
              · subst h12
                simp only [beq_self_eq_true, ↓reduceIte] at heval
                cases heval
                refine ⟨3, .inr (.inr (.inl rfl)), ?_, by simp [hntS.1], rfl, rfl, rfl⟩
                rw [hspEq]
                wnf_omega
              · simp only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte] at heval
                by_cases h44 : addr = mlkem4BioSp0 fam lvl + 44#32
                · subst h44
                  simp only [beq_self_eq_true, ↓reduceIte] at heval
                  cases heval
                  refine ⟨11, .inr (.inr (.inr rfl)), ?_, by simp [hntS.1], rfl, rfl, rfl⟩
                  rw [hspEq]
                  wnf_omega
                · simp only [beq_false_of_ne h44, Bool.false_eq_true, ↓reduceIte] at heval
                  cases heval
        rcases hslot with ⟨delta, hdel, haddrEq, rfl, rfl, rfl, rfl⟩
        have hdelLt : delta < 12 := by rcases hdel with rfl | rfl | rfl | rfl <;> decide
        intro clk
        have hma : bioCoreMemAccess cid c sh = some (true, addr, 4) := by
          unfold bioCoreMemAccess
          rw [hnt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hfh, hfw, hmaSpec]
          simp only [hop, MiniOp.expectedMemSpec, bioGprVal_eq_get_lt16 _ _ hb16, hregB, haddrDef]
        let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 (spW + delta)) v
        let sh' := { sh with imems := sh.imems.set cid im' }
        have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) }, sh', .stepped) :=
          fun e => by
            rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf,
              hdop, stepCoreCleanOp_sw_local cid c sh e rs base off d.size hv16 hb16
                (spW + delta) (by omega)
                (by
                  rw [hregB, haddrDef]
                  exact haddrEq),
              hdsz, hnpcEq, hregV]
        refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) }, sh',
          ?_, ?_, fun w hgeW hwLt => ?_,
          fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im', rfl, rfl⟩
        · simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
            (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
            (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im') hma
        · rw [show sh'.imems.get cid = im' from Vec4.get_set_same _ _ _]
          rcases hdel with rfl | rfl | rfl | rfl <;>
            exact symStateMatches_write_stack (v := v) (pc' := (ms.pc + ms.sz) % 2 ^ 32)
              hm hfit hspGe hspLt (by simp)
        · rw [Vec4.get_set_same]
          exact imem_readWord_writeWord_secret_frame _ (by omega) hwLt v
  | _ => simp [hop] at hmem

private theorem evalSymStep_bio_sound {fam : MlKem4BioFamily} {lvl : MlKemSecLevel} {cid : CoreId}
    {ms : MiniStep} {s s' : SymCoreState} {cmds cmds' : List (BitVec 32)}
    {io : SessionIoKind} {obs : BioObsStep} {c : BioCoreState} {sh : BioSharedState}
    (hm : SymStateMatches fam lvl cid s c (sh.imems.get cid))
    (hdecChk : (match ms.op.toBioOp? with
      | none => match bioDecode (bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
          (bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc) with
        | none => ms.sz == 2 | some _ => false
      | some expOp => match bioDecode (bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
          (bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc) with
        | none => false
        | some d => d.size == ms.sz && decide (d.instr.op = expOp) &&
            bioWellFormedInstr d && decNoGpio d) = true)
    (hrok : ms.regsOk = true)
    (hntS : s.trapped = false ∧ s.pc = ms.pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcC : c.pc = BitVec.ofNat 32 ms.pc)
    (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc)
    (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) =
      bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc)
    (hmaNone : ms.op.expectedMemSpec = none → bioCoreMemAccess cid c sh = none)
    (hnpcEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 ms.sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32))
    (heval : evalSymStep (mlkem4BioImg fam lvl cid) (mlkem4BioSp0 fam lvl) ms s cmds =
      some (s', cmds', io, obs))
    (hbio : match ms.op with
      | .halt | .fifoPop _ _ | .setEvMask _ _ | .evWait _ | .evSet _ _ | .evClr _ => True
      | _ => False) :
    EvalStepPost fam lvl cid s' io obs c sh := by
  unfold EvalStepPost
  unfold evalSymStep at heval
  unfold MiniStep.regsOk at hrok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrok
  simp only [hntS.1, hntS.2, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at heval
  dsimp only
  cases hop : ms.op with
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
    refine ⟨⟨coreIoExec_halt_trap clk hnt hnp hdecNone, ?_⟩,
      ⟨hm.1, hpcC, rfl, hnp, hm.2.2.2.2⟩⟩
    have hst : stepCore cid c sh { quantum := false, clkCount := clk } =
        ({ c with trapped := true }, sh, .trapped) := by
      unfold stepCore
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecNone]
    rw [bioCoreObsTrace_single_eq clk hst (hmaNone (by simp [hop, MiniOp.expectedMemSpec])), hpcC]
  | fifoPop rd fid =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases cmds with
    | nil => cases heval
    | cons cmd restCmd =>
      cases heval
      dsimp only
      refine ⟨fun hemp e =>
        stepCore_fifoPop_blocked_empty e hnt hnp hdec hdwf hdop hemp,
        fun rest hent clk => ?_⟩
      have hio := coreIoExec_fifoPop clk hnt hnp hdec hdwf hdop hrd0 hrd16 hent
      rw [hdsz, hnpcEq] at hio
      refine ⟨_, ⟨hio, ?_⟩, symStateMatches_setReg hm hrd0 hrd16⟩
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
          fid rd d.size hrd0 hrd16 hhr
        dsimp only at hok
        rw [hhv, hdsz, hnpcEq] at hok
        rw [hdsz]
        exact hok
      rw [bioCoreObsTrace_single_eq clk hsc (hmaNone (by simp [hop, MiniOp.expectedMemSpec])),
        hpcC]
  | setEvMask rs isCmv =>
    have hto : (MiniOp.setEvMask rs isCmv).toBioOp? =
        some (if isCmv then .ADD .x27 .x0 rs else .ADDI .x27 rs (.int64 0)) := by
      cases isCmv <;> rfl
    simp only [hop, hto] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some v =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      intro clk
      have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32), eventMask := v },
           sh, .stepped) := fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_mv_devWr cid c sh e .x27 rs d.size isCmv (.inl rfl) hrs16,
          hdsz, hnpcEq, hreg]
      refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32), eventMask := v },
        sh, ?_, ?_, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      · simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
          (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
          (fun _ _ => rfl) (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
      · exact ⟨hm.1, rfl, hnt, hnp, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.2.2.2.2.1, fun w hw => Option.some.inj hw,
          hm.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | evWait rd =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgm : s.evMask with
    | none => simp [hgm] at heval
    | some m =>
      rw [hgm] at heval
      by_cases hm0 : m = 0#32
      · simp [hm0] at heval
      · simp [hm0] at heval
        rcases heval with ⟨rfl, rfl, rfl, rfl⟩
        have hcm : c.eventMask = m := hm.2.2.2.2.2.2.2.2.2.2.2.1 m hgm
        refine ⟨hcm, hm0, fun hblk e => ?_, fun hrdy clk => ?_⟩
        · rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop]
          exact stepCoreCleanOp_cmv_evWait_blocked cid c sh e rd d.size (hcm ▸ hm0) (hcm ▸ hblk)
        · have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
              ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                        regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := fun e => by
            rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf,
              hdop, stepCoreCleanOp_cmv_evWait_ok cid c sh e rd d.size hrd0 hrd16
                (.inr (hcm ▸ hrdy)), hdsz, hnpcEq]
          refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32),
                           regs := c.regs.set rd sh.aggregatedEvents },
            ?_, symStateMatches_setReg_none hm hrd0 hrd16⟩
          simpa [hpcC] using coreObsExec_of_step (ops := [.evWait m sh.aggregatedEvents]) clk hnt
            hstep (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
            (fun _ _ => rfl) (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
  | evSet rs isCmv =>
    have hto : (MiniOp.evSet rs isCmv).toBioOp? =
        some (if isCmv then .ADD .x28 .x0 rs else .ADDI .x28 rs (.int64 0)) := by
      cases isCmv <;> rfl
    simp only [hop, hto] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some v =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      intro clk
      have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) },
           { sh with eventBits := sh.eventBits ||| v.extractLsb' 0 24 }, .stepped) := fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_mv_devWr cid c sh e .x28 rs d.size isCmv (.inr (.inl rfl)) hrs16,
          hdsz, hnpcEq, hreg]
      refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) }, ?_,
        ⟨hm.1, rfl, hnt, hnp, hm.2.2.2.2⟩⟩
      simpa [hpcC] using coreObsExec_of_step (ops := [.evSet (v.extractLsb' 0 24)]) clk hnt hstep
        (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
        (fun _ _ => rfl) (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
  | evClr rs =>
    simp only [hop, MiniOp.toBioOp?] at hdecChk heval hrok
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some v =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      intro clk
      have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) },
           { sh with eventBits := sh.eventBits &&& ~~~(v.extractLsb' 0 24) }, .stepped) :=
        fun e => by
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf]
          have hcl := stepCoreCleanOp_mv_devWr cid c sh e .x29 rs d.size true
            (.inr (.inr rfl)) hrs16
          simp only [↓reduceIte] at hcl
          rw [hdop, hcl, hdsz, hnpcEq, hreg]
      refine ⟨{ c with pc := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) }, ?_,
        ⟨hm.1, rfl, hnt, hnp, hm.2.2.2.2⟩⟩
      simpa [hpcC] using coreObsExec_of_step (ops := [.evClr (v.extractLsb' 0 24)]) clk hnt hstep
        (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
        (fun _ _ => rfl) (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
  | _ => simp [hop] at hbio

theorem evalSymStep_sound {fam : MlKem4BioFamily} {lvl : MlKemSecLevel} {cid : CoreId}
    {ms : MiniStep} {s s' : SymCoreState} {cmds cmds' : List (BitVec 32)}
    {io : SessionIoKind} {obs : BioObsStep}
    (hchk : checkMiniStep (mlkem4BioImg fam lvl cid) ms = true)
    (hrok : ms.regsOk = true)
    (heval : evalSymStep (mlkem4BioImg fam lvl cid) (mlkem4BioSp0 fam lvl) ms s cmds =
      some (s', cmds', io, obs))
    {c : BioCoreState} {sh : BioSharedState}
    (hm : SymStateMatches fam lvl cid s c (sh.imems.get cid)) :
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
        SymStateMatches fam lvl cid s' { c with trapped := true } (sh.imems.get cid) := by
  have hlay := mlkem4Bio_layout_and_tables_cert fam lvl cid
  have hfit : (mlkem4BioImg fam lvl cid).imageBytes ≤ 4096 := by omega
  have hdiv : (mlkem4BioImg fam lvl cid).imageBytes % 4 = 0 := hlay.2.2.2.2.2.2.2.1
  have hstk : (mlkem4BioImg fam lvl cid).peakStackBytes = mlkem4BioStackBytes fam lvl := hlay.1
  have hstkDiv4 : mlkem4BioStackBytes fam lvl % 4 = 0 := by cases fam <;> cases lvl <;> decide
  have hspGe : (mlkem4BioImg fam lvl cid).imageBytes / 4 ≤
      (4096 - mlkem4BioStackBytes fam lvl) / 4 := by omega
  have hspLt : (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 < 1024 := by
    cases fam <;> cases lvl <;> decide
  unfold checkMiniStep at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hpcEv, hpcBd, hmaSpec, hdecChk⟩
  have hevalOrig := heval
  have hrokOrig := hrok
  unfold evalSymStep at heval
  have hntS : s.trapped = false ∧ s.pc = ms.pc := by
    revert heval
    cases ht : s.trapped <;> cases he : (s.pc != ms.pc) <;> simp_all
  have hnt : c.trapped = false := hm.2.2.1.trans hntS.1
  have hnp : c.pendingWb = none := hm.2.2.2.1
  have hpcC : c.pc = BitVec.ofNat 32 ms.pc := hm.2.1.trans (congrArg _ hntS.2)
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 ms.pc := by
    rw [hpcC]
    exact pc32_of_even_nat ms.pc hpcEv (by omega)
  have hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) =
      bioImgHalfAt (mlkem4BioImg fam lvl cid) ms.pc := by
    rw [hpc32]
    exact bioFetchHalf_of_imem hm.1 hfit hdiv hpcEv (by omega)
  have hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) =
      bioImgWord32At (mlkem4BioImg fam lvl cid) ms.pc := by
    rw [hpc32]
    exact bioFetchWord32_of_imem hm.1 hfit hdiv hpcEv hpcBd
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
      BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32) := by
    rw [hpc32]
    exact pc_add_sz_even ms.pc ms.sz hpcEv hszEv hszLt
  simp only [hntS.1, hntS.2, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at heval
  dsimp only
  cases hop : ms.op with
  | halt | fifoPop _ _ | setEvMask _ _ | evWait _ | evSet _ _ | evClr _ =>
    have h := evalSymStep_bio_sound hm hdecChk hrokOrig hntS hnt hnp hpcC hfh hfw hmaNone hnpcEq
      hevalOrig (by simp [hop])
    cases io <;> exact h
  | lui rd imm =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases heval
    exact pure_reg_step hm hnt hnp hpcC hdec hdng (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
      hrd0 hrd16 fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_lui cid c sh e rd imm d.size hrd0 hrd16, hdsz, hnpcEq]
  | auipc rd imm =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases heval
    exact pure_reg_step hm hnt hnp hpcC hdec hdng (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
      hrd0 hrd16 fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop,
          stepCoreCleanOp_auipc cid c sh e rd imm d.size hrd0 hrd16, hdsz, hnpcEq, hpc32]
  | addi rd rs imm =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some a =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      exact pure_reg_step hm hnt hnp hpcC hdec hdng
        (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrd0 hrd16 fun e => by
          have hcl := stepCoreCleanOp_imm_alu cid c sh e ⟨0, by decide⟩ rd rs imm d.size
            hrd0 hrd16 hrs16
          change stepCoreCleanOp cid c sh e (.ADDI rd rs imm) d.size = _ at hcl
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
            hdsz, hnpcEq, hreg]
          rfl
  | andi rd rs imm =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some a =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      exact pure_reg_step hm hnt hnp hpcC hdec hdng
        (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrd0 hrd16 fun e => by
          have hcl := stepCoreCleanOp_imm_alu cid c sh e ⟨1, by decide⟩ rd rs imm d.size
            hrd0 hrd16 hrs16
          change stepCoreCleanOp cid c sh e (.ANDI rd rs imm) d.size = _ at hcl
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
            hdsz, hnpcEq, hreg]
          rfl
  | xori rd rs imm =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some a =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      exact pure_reg_step hm hnt hnp hpcC hdec hdng
        (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrd0 hrd16 fun e => by
          have hcl := stepCoreCleanOp_imm_alu cid c sh e ⟨2, by decide⟩ rd rs imm d.size
            hrd0 hrd16 hrs16
          change stepCoreCleanOp cid c sh e (.XORI rd rs imm) d.size = _ at hcl
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
            hdsz, hnpcEq, hreg]
          rfl
  | slli rd rs shamt =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _, hsh32⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some a =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      exact pure_reg_step hm hnt hnp hpcC hdec hdng
        (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrd0 hrd16 fun e => by
          have hcl := stepCoreCleanOp_imm_shift cid c sh e true rd rs shamt d.size
            hrd0 hrd16 hrs16 hsh32
          simp only [↓reduceIte] at hcl
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
            hdsz, hnpcEq, hreg]
  | srli rd rs shamt =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _, hsh32⟩
    obtain ⟨d, hdec, hdsz, hdop, hdwf, hdng⟩ := dec_of_chk hfh hfw hdecChk
    cases hgr : s.getReg rs with
    | none => simp [hgr] at heval
    | some a =>
      rw [hgr] at heval
      cases heval
      have ⟨hreg, hrs16⟩ := symStateMatches_getReg hm hgr
      exact pure_reg_step hm hnt hnp hpcC hdec hdng
        (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrd0 hrd16 fun e => by
          have hcl := stepCoreCleanOp_imm_shift cid c sh e false rd rs shamt d.size
            hrd0 hrd16 hrs16 hsh32
          simp only [Bool.false_eq_true, ↓reduceIte] at hcl
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
            hdsz, hnpcEq, hreg]
  | add rd r1 r2 =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _, _⟩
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
          (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrd0 hrd16 fun e => by
            have hcl := stepCoreCleanOp_reg_alu cid c sh e true rd r1 r2 d.size
              hrd0 hrd16 hr116 hr216
            simp only [↓reduceIte] at hcl
            rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
              hdsz, hnpcEq, hreg1, hreg2]
  | sll rd r1 r2 =>
    simp only [hop, MiniOp.toBioOp?, Bool.and_eq_true, and_assoc,
      decide_eq_true_eq] at hdecChk heval hrok
    rcases hrok.2 with ⟨hrd0, hrd16, _, _⟩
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
          (hmaNone (by simp [hop, MiniOp.expectedMemSpec])) hrd0 hrd16 fun e => by
            have hcl := stepCoreCleanOp_reg_alu cid c sh e false rd r1 r2 d.size
              hrd0 hrd16 hr116 hr216
            simp only [Bool.false_eq_true, ↓reduceIte] at hcl
            rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hdwf, hdop, hcl,
              hdsz, hnpcEq, hreg1, hreg2]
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
                 regs := c.regs.set rd (BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32)) },
      sh, ?_, ?_, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    · simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
        (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
        (fun _ _ => rfl) (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
    · by_cases hrd0 : rd = .x0
      · subst hrd0
        simp only [show (Reg.x0 == .x0) = true from rfl, ↓reduceIte]
        exact ⟨hm.1, htgtEq.symm, hm.2.2.1, hnp, hm.2.2.2.2⟩
      · have hrdBeq : (rd == .x0) = false := (pure_rd_lt16_ne0 hrd0 hrok.2).1
        simp only [hrdBeq, Bool.false_eq_true, ↓reduceIte]
        have hm' := symStateMatches_setReg (pc' :=
          ((BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat)
          (v := BitVec.ofNat 32 ((ms.pc + ms.sz) % 2 ^ 32)) hm hrd0 hrok.2
        rw [htgtEq] at hm'
        exact hm'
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
      refine ⟨{ c with pc := v &&& ~~~1#32 }, sh, ?_, ⟨hm.1, htgtEq.symm, hnt, hnp, hm.2.2.2.2⟩,
        fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      simpa [hpcC] using coreObsExec_of_step (ops := []) clk hnt hstep
        (noGpio_of_dec hnt hnp hdec hdng) (sharedCommStateEq_refl _) rfl
        (fun _ _ => rfl) (hmaNone (by simp [hop, MiniOp.expectedMemSpec]))
  | lw _ _ _ | lhu _ _ _ | sw _ _ _ =>
    have h := evalSymStep_mem_sound hm hfit hdiv hstkDiv4 hspGe hspLt hmaSpec hdecChk hrokOrig hntS
      hnt hnp hpcC hfh hfw hnpcEq hevalOrig (by simp [hop])
    cases io <;> exact h

private theorem runSymPrefix_isSome_le {fam lvl cid} {n k : Nat} (hle : k ≤ n)
    (h : (runSymPrefix fam lvl cid n).isSome = true) :
    (runSymPrefix fam lvl cid k).isSome = true := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact h
  | succ m ih =>
    by_cases hkm : k ≤ m
    · apply ih hkm
      unfold runSymPrefix at h
      cases hm : runSymPrefix fam lvl cid m with
      | none =>
        rw [hm] at h
        cases h
      | some _ => rfl
    · have : k = m + 1 := by omega
      subst this
      exact h

/-- **Indexed Per-Step Soundness (`mlkem4Bio_step_at_sound`, All 24 Binaries):**
At any step `k < mlkem4BioSessionLen fam cid` for ANY `(fam, lvl, cid)`, a concrete core
matching `symStateAt fam lvl cid k` executes the exact `BioIsa.stepCore` transition classified
by `symStepInfoAt fam lvl cid k`, advancing to `symStateAt fam lvl cid (k + 1)` with exact
`CoreObsExec` (`CoreIoExec` + `BioObsStep`), preserving IMEM and all secret SRAM payloads! -/
theorem mlkem4Bio_step_at_sound (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    {k : Nat} (hk : k < mlkem4BioSessionLen fam cid) {c : BioCoreState} {sh : BioSharedState}
    (hm : SymStateMatches fam lvl cid (symStateAt fam lvl cid k) c (sh.imems.get cid)) :
    let info := symStepInfoAt fam lvl cid k
    let spSecBase := (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12
    match info.1 with
    | .pure =>
      ∀ clk : BitVec 30, ∃ c' sh',
        CoreObsExec cid c sh [clk] c' sh' [] [c.pc] [info.2] ∧
        SymStateMatches fam lvl cid (symStateAt fam lvl cid (k + 1)) c' (sh'.imems.get cid) ∧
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
          CoreObsExec cid c sh [clk] c' sh' [.fifoPop fid cmd] [c.pc] [info.2] ∧
          SymStateMatches fam lvl cid (symStateAt fam lvl cid (k + 1)) c' (sh'.imems.get cid))
    | .evSet m24 =>
      ∀ clk : BitVec 30, ∃ c',
        let sh' := { sh with eventBits := sh.eventBits ||| m24 }
        CoreObsExec cid c sh [clk] c' sh' [.evSet m24] [c.pc] [info.2] ∧
        SymStateMatches fam lvl cid (symStateAt fam lvl cid (k + 1)) c' (sh'.imems.get cid)
    | .evClr m24 =>
      ∀ clk : BitVec 30, ∃ c',
        let sh' := { sh with eventBits := sh.eventBits &&& ~~~m24 }
        CoreObsExec cid c sh [clk] c' sh' [.evClr m24] [c.pc] [info.2] ∧
        SymStateMatches fam lvl cid (symStateAt fam lvl cid (k + 1)) c' (sh'.imems.get cid)
    | .evWait m32 =>
      c.eventMask = m32 ∧ m32 ≠ 0#32 ∧
      ((m32 &&& sh.aggregatedEvents) = 0#32 →
        ∀ e, stepCore cid c sh e = (c, sh, .blocked .event)) ∧
      ((m32 &&& sh.aggregatedEvents) ≠ 0#32 →
        ∀ clk : BitVec 30, ∃ c',
          CoreObsExec cid c sh [clk] c' sh [.evWait m32 sh.aggregatedEvents] [c.pc] [info.2] ∧
          SymStateMatches fam lvl cid (symStateAt fam lvl cid (k + 1)) c' (sh.imems.get cid))
    | .halt =>
      ∀ clk : BitVec 30,
        CoreObsExec cid c sh [clk] { c with trapped := true } sh [.halt] [c.pc] [info.2] ∧
        SymStateMatches fam lvl cid (symStateAt fam lvl cid (k + 1))
          { c with trapped := true } (sh.imems.get cid) := by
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
      dsimp only
      cases io1 <;> exact evalSymStep_sound hchk hrok hev hm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4
