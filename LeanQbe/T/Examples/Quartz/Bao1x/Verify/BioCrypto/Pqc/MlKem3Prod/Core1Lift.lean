/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core1Common
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BIO IO Rules, Exact-PC Scratch Lifter & SWAR Math Bridge (`MlKem3Prod.Core1Lift`)

1. Clean 1-step `CoreIoExec` rules for compressed `c.mv` (`ADD rd, x0, rs`) and `{x26, x27}`
   scratch FIFO/event ops (`coreIoExec_cmv_fifoPush`, `coreIoExec_cmv_fifoPop`,
   `coreIoExec_cmv_evSet`, `coreIoExec_cmv_setEvMask`, `coreIoExec_cmv_evWait`,
   `stepCore_cmv_evWait_blocked`, `coreIoExec_addi_fifoPop_x26`,
   `coreIoExec_addi_fifoPush_scratch`).
2. Exact-PC pure-scratch `CoreIoExec` lifter (`coreIoExec_of_eventually_subimage_pcs`) that
   checks `checkBioImageOffsetScratch` strictly at executed instruction offsets (immune to
   mid-32-bit-instruction upper-halfword false positives).
3. Zero-Kraken-TCB architectural loop invariant `MlKemCoreInv` and SWAR / Plantard math bridge
   to `Pqc.Math.{MlKemPlantardMath, MlKemNttMath, MlKemParamMath}` & `BoringSsl.Ref.MlKem768`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Extended 1-Step BIO IO `CoreIoExec` Rules (`c.mv` & `{x26, x27}` Scratch) -/

private theorem reg_beq_false {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | exact absurd rfl h | rfl

private theorem execBioDatapathOp_cmv (cid : CoreId) (sh : BioSharedState) (rf : RegFile 32)
    (pc : BitVec 32) (rd rs : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc (.ADD rd .x0 rs) sz (some rd) =
      some (((pc + BitVec.ofNat 32 sz) &&& ~~~1#32), some (rf.get rs), sh) := by
  unfold execBioDatapathOp Operation.interp MachineData.setReg
  dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, Option.map, isFenceOp,
    Bool.false_eq_true, ↓reduceIte]
  rw [show rf.get .x0 = 0#32 from rfl, BitVec.zero_add, RegFile.get_set_same _ hrd0]
  congr 2
  generalize pc + BitVec.ofNat 32 sz = a
  wnf_omega

private theorem execBioDatapathOp_addi0 (cid : CoreId) (sh : BioSharedState) (rf : RegFile 32)
    (pc : BitVec 32) (rd rs : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc (.ADDI rd rs (.int64 0)) sz (some rd) =
      some (((pc + BitVec.ofNat 32 sz) &&& ~~~1#32), some (rf.get rs), sh) := by
  unfold execBioDatapathOp Operation.interp MachineData.setReg
  dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.interp!, evalBioEffects,
    Option.map, isFenceOp, Bool.false_eq_true, ↓reduceIte]
  rw [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero,
    RegFile.get_set_same _ hrd0]
  congr 2
  generalize pc + BitVec.ofNat 32 sz = a
  wnf_omega

private theorem reg_lt16_write_ok {r : Reg} (hr : r.toNat < 16) :
    (∀ sh env, checkWriteBlock sh env r = none) ∧
    (r ≠ .x0 → ∀ c s v, applyDeviceWrite c s r v = ({ c with regs := c.regs.set r v }, s)) := by
  constructor
  · intro sh env; cases r <;> first | rfl | exact absurd hr (by decide)
  · intro hne c s v; cases r <;> first | exact absurd rfl hne | rfl | exact absurd hr (by decide)

private theorem coreIoExec_of_gpioIndep_step {cid : CoreId} {c c₁ : BioCoreState}
    {sh sh₁ : BioSharedState} {clk : BitVec 30} {ops : List BioIoOp}
    (hnt : c.trapped = false)
    (hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e = (c₁, { sh₁ with gpio := g }, .stepped))
    (hcomm : SharedCommStateEq sh₁ (applyBioIoOps sh ops))
    (hgpio : sh₁.gpio = sh.gpio)
    (hoth : ∀ o : CoreId, o ≠ cid → sh₁.imems.get o = sh.imems.get o) :
    CoreIoExec cid c sh [clk] c₁ sh₁ ops [c.pc] := by
  have h0 : ∀ e, stepCore cid c sh e = (c₁, sh₁, .stepped) := fun e => by
    have h := hstep sh.gpio e
    have hs : { sh with gpio := sh.gpio } = sh := by cases sh; rfl
    have hs1 : { sh₁ with gpio := sh.gpio } = sh₁ := by cases sh₁; simp_all
    rwa [hs, hs1] at h
  exact CoreIoExec.single (by rw [h0]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [h0]; intro h; cases h) (by rw [h0]; intro h; cases h))
    (fun env g => by dsimp only; rw [h0 env, hstep g env]) hcomm hgpio hoth

/-- Helper: `stepCoreCleanOp` for `c.mv rd, rs` (`ADD rd x0 rs`) pushing `rs < 16` to FIFO `fid`. -/
private theorem stepClean_cmv_fifoPush (cid : CoreId) (c : BioCoreState) (s : BioSharedState)
    (e : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : rs.toNat < 16) (hw : (s.fifos.get fid).writable = true) :
    stepCoreCleanOp cid c s e (.ADD (fifoReg fid) .x0 rs) sz =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
       { s with fifos := s.fifos.set fid ((s.fifos.get fid).push (c.regs.get rs)) }, .stepped) := by
  have hlt16 : ¬ (rs.toNat ≥ 16) := by omega
  have hsrc : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 ∧
      archEventRd (.ADD (fifoReg fid) .x0 rs) = false := by
    cases rs <;> first | exact ⟨rfl, rfl⟩ | exact absurd hrs (by decide)
  have hrb : checkArchReadBlock c s (.ADD (fifoReg fid) .x0 rs) = none := by
    unfold checkArchReadBlock; rw [hsrc.1, hsrc.2]; rfl
  have hev : archEvalRegs cid c s e (.ADD (fifoReg fid) .x0 rs) = c.regs.toRegFile := by
    unfold archEvalRegs; simp only [opSrcRegs, show ¬ ((Reg.x0).toNat ≥ 16) by decide,
      hlt16, ↓reduceIte]
  have hpop : popMaskedFifos s (archFifoRdMask (.ADD (fifoReg fid) .x0 rs)) = s := by
    rw [hsrc.1]; unfold popMaskedFifos; cases s; rfl
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    unfold stepCoreCleanOp; dsimp only [fifoReg] at hrb hpop hev ⊢
    rw [hrb, hpop, hev, show opArchRd (.ADD _ .x0 rs) = some _ from rfl,
      execBioDatapathOp_cmv _ _ _ _ _ _ _ (by decide), BioRegs.toRegFile_get_lt16 _ hrs]
    dsimp only [checkWriteBlock]; rw [hw]; rfl

/-- 1-step BIO IO rule for compressed **`c.mv x(16+fid), rs`** (`ADD (fifoReg fid) x0 rs`,
`rs < 16`) when FIFO `fid` is writable. -/
theorem coreIoExec_cmv_fifoPush {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] :=
  coreIoExec_of_gpioIndep_step hnt
    (fun g e => by
      rw [stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } e hnt hnp hdec hwf, hop]
      exact stepClean_cmv_fifoPush cid c { sh with gpio := g } e fid rs d.size hrs hw)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv rd, x(16+fid)`** (`rd ∈ x1..x15`) when non-empty. -/
theorem coreIoExec_cmv_fifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] :=
  coreIoExec_of_gpioIndep_step hnt
    (fun g e => by
      let s := { sh with gpio := g }
      have hr : (s.fifos.get fid).readable = true := by simp [s, BioFifo.readable, hent]
      have hpk : (s.fifos.get fid).peek = v := by
        change (sh.fifos.get fid).peek = v
        cases hf : sh.fifos.get fid; simp_all [BioFifo.peek]
      have ⟨hcw, hwr⟩ := reg_lt16_write_ok hrd16
      rw [stepCore_eq_clean_of_wellFormed cid c s e hnt hnp hdec hwf, hop]
      have hpop : ∀ (rs : Reg) (msk : BitVec 4),
          archFifoRdMask (.ADD rd .x0 rs) = msk →
          firstEmptyFifo s msk = none →
          archEventRd (.ADD rd .x0 rs) = false →
          popMaskedFifos s msk =
            { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } →
          rs.toNat ≥ 16 → rs ≠ .x0 → readBioReg cid c s e rs = v →
          stepCoreCleanOp cid c s e (.ADD rd .x0 rs) d.size =
            ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                      regs := c.regs.set rd v },
             { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }, .stepped) := by
        intro rs msk hmsk hfe hev hpf hrs16 hrs0 hrv
        have hrb : checkArchReadBlock c s (.ADD rd .x0 rs) = none := by
          unfold checkArchReadBlock; rw [hmsk, hfe, hev]; rfl
        have hget : (archEvalRegs cid c s e (.ADD rd .x0 rs)).get rs = v := by
          unfold archEvalRegs
          simp only [opSrcRegs, show ¬ ((Reg.x0).toNat ≥ 16) by decide, hrs16, ↓reduceIte,
            RegFile.get_set_same _ hrs0]
          exact hrv
        unfold stepCoreCleanOp; dsimp only
        rw [hrb, hmsk, hpf, show opArchRd (.ADD rd .x0 rs) = some rd by
            simp [opArchRd, bioDestReg, reg_beq_false hrd0],
          execBioDatapathOp_cmv _ _ _ _ _ _ _ hrd0]; dsimp only
        rw [hget, hcw]; dsimp only; rw [hwr hrd0]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact hpop .x16 0b0001#4 rfl (by unfold firstEmptyFifo; rw [hr]; rfl) rfl rfl
                  (by decide) (by decide) hpk
      | 1, _ => exact hpop .x17 0b0010#4 rfl (by unfold firstEmptyFifo; rw [hr]; rfl) rfl rfl
                  (by decide) (by decide) hpk
      | 2, _ => exact hpop .x18 0b0100#4 rfl (by unfold firstEmptyFifo; rw [hr]; rfl) rfl rfl
                  (by decide) (by decide) hpk
      | 3, _ => exact hpop .x19 0b1000#4 rfl (by unfold firstEmptyFifo; rw [hr]; rfl) rfl rfl
                  (by decide) (by decide) hpk)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv x28, rs`** (`evSet`, `rs < 16`). -/
theorem coreIoExec_cmv_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x28 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (c.regs.get rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits ||| m24 } [.evSet m24] [c.pc] :=
  coreIoExec_of_gpioIndep_step hnt
    (fun g e => by
      let s := { sh with gpio := g }
      rw [stepCore_eq_clean_of_wellFormed cid c s e hnt hnp hdec hwf, hop]
      have hsrc : archFifoRdMask (.ADD .x28 .x0 rs) = 0#4 ∧
          archEventRd (.ADD .x28 .x0 rs) = false := by
        cases rs <;> first | exact ⟨rfl, rfl⟩ | exact absurd hrs (by decide)
      have hrb : checkArchReadBlock c s (.ADD .x28 .x0 rs) = none := by
        unfold checkArchReadBlock; rw [hsrc.1, hsrc.2]; rfl
      have hev : archEvalRegs cid c s e (.ADD .x28 .x0 rs) = c.regs.toRegFile := by
        unfold archEvalRegs; simp only [opSrcRegs, show ¬ ((Reg.x0).toNat ≥ 16) by decide,
          show ¬ (rs.toNat ≥ 16) by omega, ↓reduceIte]
      have hpop : popMaskedFifos s (archFifoRdMask (.ADD .x28 .x0 rs)) = s := by
        rw [hsrc.1]; unfold popMaskedFifos; rfl
      unfold stepCoreCleanOp; dsimp only
      rw [hrb, hpop, hev, show opArchRd (.ADD .x28 .x0 rs) = some .x28 from rfl,
        execBioDatapathOp_cmv _ _ _ _ _ _ _ (by decide), BioRegs.toRegFile_get_lt16 _ hrs]
      rfl)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv x27, rs`** (`setEvMask`, `rs < 16`). -/
theorem coreIoExec_cmv_setEvMask {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x27 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, eventMask := c.regs.get rs }
      sh [] [c.pc] :=
  coreIoExec_of_gpioIndep_step hnt
    (fun g e => by
      let s := { sh with gpio := g }
      rw [stepCore_eq_clean_of_wellFormed cid c s e hnt hnp hdec hwf, hop]
      have hsrc : archFifoRdMask (.ADD .x27 .x0 rs) = 0#4 ∧
          archEventRd (.ADD .x27 .x0 rs) = false := by
        cases rs <;> first | exact ⟨rfl, rfl⟩ | exact absurd hrs (by decide)
      have hrb : checkArchReadBlock c s (.ADD .x27 .x0 rs) = none := by
        unfold checkArchReadBlock; rw [hsrc.1, hsrc.2]; rfl
      have hev : archEvalRegs cid c s e (.ADD .x27 .x0 rs) = c.regs.toRegFile := by
        unfold archEvalRegs; simp only [opSrcRegs, show ¬ ((Reg.x0).toNat ≥ 16) by decide,
          show ¬ (rs.toNat ≥ 16) by omega, ↓reduceIte]
      have hpop : popMaskedFifos s (archFifoRdMask (.ADD .x27 .x0 rs)) = s := by
        rw [hsrc.1]; unfold popMaskedFifos; rfl
      unfold stepCoreCleanOp; dsimp only
      rw [hrb, hpop, hev, show opArchRd (.ADD .x27 .x0 rs) = some .x27 from rfl,
        execBioDatapathOp_cmv _ _ _ _ _ _ _ (by decide), BioRegs.toRegFile_get_lt16 _ hrs]
      rfl)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv rd, x30`** (`evWait`, `rd ∈ x1..x15`) when ready. -/
theorem coreIoExec_cmv_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] :=
  coreIoExec_of_gpioIndep_step hnt
    (fun g e => by
      let s := { sh with gpio := g }
      have hag : s.aggregatedEvents = sh.aggregatedEvents := rfl
      have ⟨hcw, hwr⟩ := reg_lt16_write_ok hrd16
      rw [stepCore_eq_clean_of_wellFormed cid c s e hnt hnp hdec hwf, hop]
      have hrb : checkArchReadBlock c s (.ADD rd .x0 .x30) = none := by
        unfold checkArchReadBlock
        rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
          show firstEmptyFifo s 0#4 = none from rfl,
          show archEventRd (.ADD rd .x0 .x30) = true from rfl, hag]
        rcases hready with h0 | hnz
        · rw [h0]; rfl
        · rw [beq_false_of_ne hnz, Bool.and_false]; rfl
      have hpop : popMaskedFifos s (archFifoRdMask (.ADD rd .x0 .x30)) = s := by
        rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl]; unfold popMaskedFifos; rfl
      have hget : (archEvalRegs cid c s e (.ADD rd .x0 .x30)).get .x30 = sh.aggregatedEvents := by
        unfold archEvalRegs
        simp only [opSrcRegs, show ¬ ((Reg.x0).toNat ≥ 16) by decide,
          show (Reg.toNat .x30 ≥ 16) by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]
        exact hag
      unfold stepCoreCleanOp; dsimp only
      rw [hrb, hpop, show opArchRd (.ADD rd .x0 .x30) = some rd by
          simp [opArchRd, bioDestReg, reg_beq_false hrd0],
        execBioDatapathOp_cmv _ _ _ _ _ _ _ hrd0]; dsimp only
      rw [hget, hcw]; dsimp only; rw [hwr hrd0])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Blocking lemma for compressed **`c.mv rd, x30`** when event is not set. -/
theorem stepCore_cmv_evWait_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore cid c sh env = (c, sh, .blocked .event) := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = some .event := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show firstEmptyFifo sh 0#4 = none from rfl,
      show archEventRd (.ADD rd .x0 .x30) = true from rfl,
      bne_iff_ne.mpr hm, beq_iff_eq.mpr he]
    rfl
  unfold stepCoreCleanOp; dsimp only; rw [hrb]

/-- 1-step BIO IO rule for **`addi x26, x(16+fid), 0`** (FIFO pop into scratch `x26`). -/
theorem coreIoExec_addi_fifoPop_x26 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI .x26 (fifoReg fid) (.int64 0))
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, gpioMask := v }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] :=
  coreIoExec_of_gpioIndep_step hnt
    (fun g e => by
      let s := { sh with gpio := g }
      have hr : (s.fifos.get fid).readable = true := by simp [s, BioFifo.readable, hent]
      have hpk : (s.fifos.get fid).peek = v := by
        change (sh.fifos.get fid).peek = v
        cases hf : sh.fifos.get fid; simp_all [BioFifo.peek]
      rw [stepCore_eq_clean_of_wellFormed cid c s e hnt hnp hdec hwf, hop]
      have hpop : ∀ (rs : Reg) (msk : BitVec 4),
          archFifoRdMask (.ADDI .x26 rs (.int64 0)) = msk →
          firstEmptyFifo s msk = none →
          archEventRd (.ADDI .x26 rs (.int64 0)) = false →
          popMaskedFifos s msk =
            { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } →
          rs.toNat ≥ 16 → rs ≠ .x0 → readBioReg cid c s e rs = v →
          stepCoreCleanOp cid c s e (.ADDI .x26 rs (.int64 0)) d.size =
            ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                      gpioMask := v },
             { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }, .stepped) := by
        intro rs msk hmsk hfe hev hpf hrs16 hrs0 hrv
        have hrb : checkArchReadBlock c s (.ADDI .x26 rs (.int64 0)) = none := by
          unfold checkArchReadBlock; rw [hmsk, hfe, hev]; rfl
        have hget : (archEvalRegs cid c s e (.ADDI .x26 rs (.int64 0))).get rs = v := by
          unfold archEvalRegs
          simp only [opSrcRegs, hrs16, ↓reduceIte, RegFile.get_set_same _ hrs0]
          exact hrv
        unfold stepCoreCleanOp; dsimp only
        rw [hrb, hmsk, hpf, show opArchRd (.ADDI .x26 rs (.int64 0)) = some .x26 from rfl,
          execBioDatapathOp_addi0 _ _ _ _ _ _ _ (by decide)]; dsimp only
        rw [hget]; rfl
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact hpop .x16 0b0001#4 rfl (by unfold firstEmptyFifo; rw [hr]; rfl) rfl rfl
                  (by decide) (by decide) hpk
      | 1, _ => exact hpop .x17 0b0010#4 rfl (by unfold firstEmptyFifo; rw [hr]; rfl) rfl rfl
                  (by decide) (by decide) hpk
      | 2, _ => exact hpop .x18 0b0100#4 rfl (by unfold firstEmptyFifo; rw [hr]; rfl) rfl rfl
                  (by decide) (by decide) hpk
      | 3, _ => exact hpop .x19 0b1000#4 rfl (by unfold firstEmptyFifo; rw [hr]; rfl) rfl rfl
                  (by decide) (by decide) hpk)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for **`addi x(16+fid), x26/x27, 0`** (FIFO push from scratch `x26`/`x27`). -/
theorem coreIoExec_addi_fifoPush_scratch {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI (fifoReg fid) rs (.int64 0))
    (hrs : rs = .x26 ∨ rs = .x27) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := if rs = .x26 then c.gpioMask else c.eventMask
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] :=
  coreIoExec_of_gpioIndep_step hnt
    (fun g e => by
      let s := { sh with gpio := g }
      rw [stepCore_eq_clean_of_wellFormed cid c s e hnt hnp hdec hwf, hop]
      have hpush : ∀ (rd : Reg), rd ≠ .x0 → checkWriteBlock s e rd = none →
          applyDeviceWrite c s rd (if rs = .x26 then c.gpioMask else c.eventMask) =
            (c, { s with fifos := s.fifos.set fid ((s.fifos.get fid).push
              (if rs = .x26 then c.gpioMask else c.eventMask)) }) →
          stepCoreCleanOp cid c s e (.ADDI rd rs (.int64 0)) d.size =
            ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
             { s with fifos := s.fifos.set fid ((s.fifos.get fid).push
                 (if rs = .x26 then c.gpioMask else c.eventMask)) }, .stepped) := by
        intro rd hrd0 hcw hwr
        have ⟨hmsk, hev, hget⟩ : archFifoRdMask (.ADDI rd rs (.int64 0)) = 0#4 ∧
            archEventRd (.ADDI rd rs (.int64 0)) = false ∧
            (archEvalRegs cid c s e (.ADDI rd rs (.int64 0))).get rs =
              if rs = .x26 then c.gpioMask else c.eventMask := by
          rcases hrs with rfl | rfl
          · refine ⟨rfl, rfl, ?_⟩
            unfold archEvalRegs; simp [opSrcRegs]; rfl
          · refine ⟨rfl, rfl, ?_⟩
            unfold archEvalRegs; simp [opSrcRegs]; rfl
        have hrb : checkArchReadBlock c s (.ADDI rd rs (.int64 0)) = none := by
          unfold checkArchReadBlock; rw [hmsk, hev]; rfl
        have hpf : popMaskedFifos s (archFifoRdMask (.ADDI rd rs (.int64 0))) = s := by
          rw [hmsk]; unfold popMaskedFifos; rfl
        unfold stepCoreCleanOp; dsimp only
        rw [hrb, hpf, show opArchRd (.ADDI rd rs (.int64 0)) = some rd by
            simp [opArchRd, bioDestReg, reg_beq_false hrd0],
          execBioDatapathOp_addi0 _ _ _ _ _ _ _ hrd0]; dsimp only
        rw [hget, hcw]; dsimp only; rw [hwr]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact hpush .x16 (by decide)
                  (by unfold checkWriteBlock; dsimp only; rw [hw]; rfl) rfl
      | 1, _ => exact hpush .x17 (by decide)
                  (by unfold checkWriteBlock; dsimp only; rw [hw]; rfl) rfl
      | 2, _ => exact hpush .x18 (by decide)
                  (by unfold checkWriteBlock; dsimp only; rw [hw]; rfl) rfl
      | 3, _ => exact hpush .x19 (by decide)
                  (by unfold checkWriteBlock; dsimp only; rw [hw]; rfl) rfl)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-! ## 2. Exact-PC Pure-Scratch `CoreIoExec` Lifter (`coreIoExec_of_eventually_subimage_pcs`) -/

/-- Every event emitted in a `CtProfile.bao1x` leakage suffix `L` is pure RV32IMC+`{x26, x27}`
at each executed `.fetch` offset inside `subr` and targets local SRAM `< 0x1000` at every `.store`.
Avoids false positives from mid-32-bit-instruction upper halfwords! -/
def LeakPureScratchLocal (subr : ByteArray) (subrBase : BitVec 32) (L : LeakTrace 32) : Prop :=
  ∀ e ∈ L, match e with
    | .fetch pc _ =>
      pcInImage subrBase subr.size (Int64.ofBitVec (pc.zeroExtend 64)) →
      checkBioImageOffsetScratch subr (pc.toNat - subrBase.toNat) = true
    | .store addr _ => addr.toNat < 0x1000
    | _ => True

private theorem bioFetch_eq_readU_subr {cid : CoreId} {subr : ByteArray} {subrBase : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid subr subrBase core sh ks)
    (hin : pcInImage subrBase subr.size ks.pc) :
    subrBase.toNat ≤ core.pc.toNat ∧
    (core.pc.toNat - subrBase.toNat + 2 ≤ subr.size →
      bioFetchHalf cid sh core.pc = readU16LE subr (core.pc.toNat - subrBase.toNat)) ∧
    (core.pc.toNat - subrBase.toNat + 4 ≤ subr.size →
      bioFetchWord32 cid sh core.pc = readU32LE subr (core.pc.toNat - subrBase.toNat)) := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; wnf_omega
  have hle : subrBase.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
  have hbo := hrel.codeEq.1
  let off := core.pc.toNat - subrBase.toNat
  have hRB : ∀ k, off + k < subr.size →
      bioReadByte cid sh (core.pc + BitVec.ofNat 32 k) = (byteAt subr (off + k)).toBitVec :=
    fun k hk => by
      have ha : core.pc + BitVec.ofNat 32 k = subrBase + BitVec.ofNat 32 (off + k) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; exact hrel.codeEq.2.2 (off + k) hk
  have hReadH : ∀ a : BitVec 32, a.getLsbD 0 = false →
      bioReadHalf cid sh a = bioReadByte cid sh (a + 1#32) ++ bioReadByte cid sh a := by
    intro a ha
    have hwa : bioReadWord32 cid sh (a + 1#32) = bioReadWord32 cid sh a := by
      unfold bioReadWord32 routeAddr
      rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_bv]
    have hmod0 : a.toNat % 2 = 0 := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at ha; omega
    have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
      rw [hbit1, show (a.extractLsb' 0 2).toNat = a.toNat % 4 by simp [BitVec.extractLsb']]
      by_cases h1b : (a.toNat / 2) % 2 = 1 <;> simp [h1b] <;> omega
    have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
      rw [hbit1]
      have haLt := a.isLt
      have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
        omega
      rw [hex]; by_cases h1b : (a.toNat / 2) % 2 = 1 <;> simp [h1b] <;> omega
    unfold bioReadHalf bioReadByte; rw [hwa, hl0, hl1]
    cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)
  refine ⟨hle, fun h2 => ?_, fun h4 => ?_⟩
  · have h0 : bioReadByte cid sh core.pc = (byteAt subr off).toBitVec := by
      simpa using hRB 0 (by omega)
    unfold bioFetchHalf readU16LE
    rw [hReadH core.pc hrel.pcEven, show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
      hRB 1 (by omega), h0]
  · have h0 : bioReadByte cid sh core.pc = (byteAt subr off).toBitVec := by
      simpa using hRB 0 (by omega)
    have he2 : (core.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
    unfold bioFetchWord32 readU32LE
    rw [hReadH core.pc hrel.pcEven, hReadH (core.pc + 2#32) he2,
      show core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_omega,
      show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
      hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]
    wnf_omega

private theorem bioDecode_pure_of_checkOffset {cid : CoreId} {subr : ByteArray}
    {subrBase : BitVec 32} {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid subr subrBase core sh ks)
    (hin : pcInImage subrBase subr.size ks.pc)
    (hstep : byteStep1 Config.rv32imc subr subrBase ks Q)
    (hchk : checkBioImageOffsetScratch subr (core.pc.toNat - subrBase.toNat) = true) :
    match bioDecode (bioFetchHalf cid sh core.pc) (bioFetchWord32 cid sh core.pc) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none => False := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨_, _, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by rw [hrel.pcEq]; wnf_omega
  obtain ⟨_, hloFn, hw32Fn⟩ := bioFetch_eq_readU_subr hrel hin
  unfold fetchDecode at hfd
  simp only [hin, ↓reduceIte, hpcNat] at hfd
  unfold checkBioImageOffsetScratch at hchk
  split at hfd
  · split at hfd
    · rename_i _ h2
      rw [ite_eq_left h2] at hchk
      by_cases h32 :
          ((readU16LE subr (core.pc.toNat - subrBase.toNat)).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hfd hchk
        split at hfd
        · rename_i h4
          rw [ite_eq_left h4] at hchk
          cases hd32 : decode32 .RV32 (readU32LE subr (core.pc.toNat - subrBase.toNat)) with
          | none => rw [hd32] at hfd; cases hfd
          | some _ =>
            rw [hd32] at hchk
            rw [hloFn h2, hw32Fn h4]
            cases hb : bioDecode (readU16LE subr (core.pc.toNat - subrBase.toNat))
                (readU32LE subr (core.pc.toNat - subrBase.toNat)) with
            | none => simp [hb] at hchk
            | some d => simpa [hb] using hchk
        · cases hfd
      · rw [ite_eq_right h32] at hfd hchk
        cases hd16 : decode16 .RV32 (readU16LE subr (core.pc.toNat - subrBase.toNat)) with
        | none => simp [Config.rv32imc, hd16] at hfd
        | some _ =>
          rw [hd16] at hchk
          rw [hloFn h2, show bioDecode (readU16LE subr (core.pc.toNat - subrBase.toNat))
              (bioFetchWord32 cid sh core.pc) =
            bioDecode (readU16LE subr (core.pc.toNat - subrBase.toNat))
              (0#16 ++ readU16LE subr (core.pc.toNat - subrBase.toNat)) by
            unfold bioDecode; simp [Bool.eq_false_iff.mpr h32]]
          cases hb : bioDecode (readU16LE subr (core.pc.toNat - subrBase.toNat))
              (0#16 ++ readU16LE subr (core.pc.toNat - subrBase.toNat)) with
          | none => simp [hb] at hchk
          | some d => simpa [hb] using hchk
    · cases hfd
  · cases hfd

private def effLocalStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ k | .require_write_access _ k | .require_exec_access _ k =>
    effLocalStores (k ())
  | .nonmem_load _ _ _ k => ∀ v m, effLocalStores (k v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ k => a.toNat < 0x1000 ∧ ∀ m, effLocalStores (k m)
  | _ => True

private theorem evalBioEffects_extMem_of_local (cid : CoreId) (s : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) (hl : effLocalStores eff)
    {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects cid s eff = some (st', sh')) : sh'.extMem = s.extMem := by
  have hLocalWr : ∀ s a w strb, a.toNat < 0x1000 →
      (bioWriteMasked cid s a w strb).extMem = s.extMem := fun s a _ _ ha => by
    unfold bioWriteMasked routeAddr
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    dsimp only; rw [htop]; rfl
  induction eff generalizing s with
  | done _ => cases he; rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () s hl he
  | nonmem_load _ _ _ _ ih => exact ih _ _ s (hl _ _) he
  | nonmem_store _ _ _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    split at he <;> try split at he
    all_goals exact (ih _ _ (hl.2 _) he).trans (hLocalWr _ _ _ _ hl.1)
  | _ => cases he

private theorem effLocalStores_req {ctor a n k}
    (hc : ∀ sp c, effLocalStores (c ()) → effLocalStores (ctor sp c))
    (hk : effLocalStores (k ())) : effLocalStores (Kraken.require_access ctor a n k) := by
  unfold Kraken.require_access; dsimp only
  split
  · exact hc _ _ hk
  · exact hc _ _ (hc _ _ hk)

private theorem stepCore_extMem_of_localLeak {cid : CoreId} {subr : ByteArray}
    {subrBase : BitVec 32} {core : BioCoreState} {sh : BioSharedState} {env : BioCoreEnv}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid subr subrBase core sh ks)
    (hin : pcInImage subrBase subr.size ks.pc)
    (hstep : byteStep1 Config.rv32imc subr subrBase ks Q)
    (hbio : match bioDecode (bioFetchHalf cid sh core.pc) (bioFetchWord32 cid sh core.pc) with
            | some d => isPureRv32eScratchBioInstr d = true
            | none => False)
    (hloc : ∀ a mw, .store a mw ∈ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks →
      a.toNat < 0x1000) :
    (stepCore cid core sh env).2.1.extMem = sh.extMem := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by have := hrel.pcEven; wnf_omega
  cases hdec : bioDecode (bioFetchHalf cid sh core.pc) (bioFetchWord32 cid sh core.pc) with
  | none => rw [hdec] at hbio; exact hbio.elim
  | some d =>
    rw [hdec] at hbio
    have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hbio
    have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
    have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true :=
      ((Bool.and_eq_true _ _).mp hbio).2
    have ⟨hszM, hmatch⟩ : d.size = sz ∧ d.instr = ins := by
      have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by rw [hrel.pcEq]; wnf_omega
      obtain ⟨_, hloFn, hw32Fn⟩ := bioFetch_eq_readU_subr hrel hin
      unfold fetchDecode at hfd; simp only [hin, ↓reduceIte, hpcNat] at hfd
      split at hfd
      · split at hfd
        · rename_i _ h2
          by_cases h32 :
              ((readU16LE subr (core.pc.toNat - subrBase.toNat)).extractLsb' 0 2 == 3#2) = true
          · rw [ite_eq_left h32] at hfd
            split at hfd
            · rename_i h4
              unfold bioDecode at hdec; rw [hloFn h2, hw32Fn h4, ite_eq_left h32] at hdec
              cases hd32 : decode32 .RV32 (readU32LE subr (core.pc.toNat - subrBase.toNat)) with
              | none => simp [Config.rv32imc, hd32] at hfd
              | some ins0 =>
                simp [Config.rv32imc, hd32] at hfd
                rcases hfd with ⟨rfl, rfl⟩
                rw [hd32] at hdec; dsimp only at hdec
                cases hs0 : isBioSupportedOp ins0.op <;> rw [hs0] at hdec
                · cases hdec
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hdec
                  subst hdec; exact ⟨rfl, rfl⟩
            · cases hfd
          · rw [ite_eq_right h32] at hfd
            unfold bioDecode at hdec; rw [hloFn h2, ite_eq_right h32] at hdec
            cases hd16 : decode16 .RV32 (readU16LE subr (core.pc.toNat - subrBase.toNat)) with
            | none => simp [Config.rv32imc, hd16] at hfd
            | some ins0 =>
              simp [Config.rv32imc, hd16] at hfd
              rcases hfd with ⟨rfl, rfl⟩
              rw [hd16] at hdec; dsimp only at hdec
              cases hs0 : isBioSupportedOp ins0.op <;> rw [hs0] at hdec
              · cases hdec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hdec
                subst hdec; exact ⟨rfl, rfl⟩
        · cases hfd
      · cases hfd
    letI : Kraken.Labels := ⟨fun _ => none⟩
    have hΔ : byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks =
        .fetch (ks.pc.toBitVec.setWidth 32) sz ::
          d.instr.op.leakEvents Config.rv32imc CtProfile.bao1x
            ⟨ks.pc, Int64.ofBitVec
              (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)⟩ ks.data := by
      unfold byteStepDelta; rw [hfd, hmatch]
    have hLocalWr : ∀ s a w strb, a.toNat < 0x1000 →
        (bioWriteMasked cid s a w strb).extMem = s.extMem := fun s a _ _ ha => by
      unfold bioWriteMasked routeAddr
      have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
      dsimp only; rw [htop]; rfl
    have hStoreAddr : ∀ (rs2 : Reg) (dst : MemExpr) (mw : MemWidth),
        d.instr.op.ctClass = .memStore dst mw →
        (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
        (dst.eval (archEvalRegs cid core sh env d.instr.op)
          ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
           Int64.ofBitVec
             ((((core.pc &&& ~~~1#32) +
               BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩).toNat <
          0x1000 := by
      intro rs2 dst mw hcls hst
      have hmem : .store (dst.eval ks.data.regs
          ⟨ks.pc, Int64.ofBitVec
            (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)⟩) mw ∈
          byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks := by
        rw [hΔ]; exact List.mem_cons_of_mem _ (by simp [Operation.leakEvents, hcls])
      have hlt := hloc _ mw hmem
      have hbaseSc : isRv32eScratchReg dst.base = true := by
        rcases hst with hop | hop | hop <;>
          (rw [hop] at hopSc; unfold opUsesOnlyRv32eScratchRegs at hopSc;
           simp only [opSrcRegs, Bool.and_eq_true] at hopSc; exact hopSc.1.2)
      have hRdSc : ∀ r : Reg, isRv32eScratchReg r = true →
          readBioReg cid core sh env r = ks.data.regs.get r := fun r hr => by
        by_cases h16 : r.toNat < 16
        · have hrg : readBioReg cid core sh env r = core.regs.get r := by
            cases r <;> first | rfl | exact absurd h16 (by decide)
          rw [hrg]; exact (hrel.regsEq r h16).symm
        · cases r with
          | x26 => exact hrel.x26Eq.symm
          | x27 => exact hrel.x27Eq.symm
          | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
      have hbaseEq : (archEvalRegs cid core sh env d.instr.op).get dst.base =
          ks.data.regs.get dst.base := by
        have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
          rcases hst with hop | hop | hop <;> simp [hop, opSrcRegs]
        unfold archEvalRegs; rw [hsrc]; dsimp only
        have h1 : ∀ rf : RegFile 32,
            (if dst.base.toNat ≥ 16 then
              rf.set dst.base (readBioReg cid core sh env dst.base)
             else rf).get dst.base =
            if dst.base.toNat ≥ 16 then ks.data.regs.get dst.base else rf.get dst.base :=
            fun rf => by
          by_cases h16 : dst.base.toNat ≥ 16
          · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
            rw [ite_eq_left h16, ite_eq_left h16, RegFile.get_set_same _ hne0, hRdSc _ hbaseSc]
          · rw [ite_eq_right h16, ite_eq_right h16]
        by_cases heq : rs2 = dst.base
        · subst heq; rw [h1]
          by_cases h16 : dst.base.toNat ≥ 16
          · rw [ite_eq_left h16]
          · rw [ite_eq_right h16, h1, ite_eq_right h16,
              BioRegs.toRegFile_get_lt16 _ (by omega), (hrel.regsEq _ (by omega)).symm]
        · by_cases h16_2 : rs2.toNat ≥ 16
          · rw [ite_eq_left h16_2, RegFile.get_set_of_ne _ heq, h1]
            by_cases h16 : dst.base.toNat ≥ 16
            · rw [ite_eq_left h16]
            · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega),
                (hrel.regsEq _ (by omega)).symm]
          · rw [ite_eq_right h16_2, h1]
            by_cases h16 : dst.base.toNat ≥ 16
            · rw [ite_eq_left h16]
            · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega),
                (hrel.regsEq _ (by omega)).symm]
      have hNextEq : (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
          (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz := by
        rw [hpcAl, hszM, hrel.pcEq,
          show (Int64.ofBitVec (core.pc.zeroExtend 64)).toBitVec.setWidth 32 = core.pc by wnf_omega]
        have hsz2 : sz = 2 ∨ sz = 4 := by have := (bioDecode_spec hdec).2.2.1; omega
        have := hrel.pcEven; rcases hsz2 with rfl | rfl <;> wnf_bv
      have hme : dst.eval (archEvalRegs cid core sh env d.instr.op)
          ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
           Int64.ofBitVec
             ((((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ =
          dst.eval ks.data.regs
            ⟨ks.pc, Int64.ofBitVec
              (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)⟩ := by
        unfold MemExpr.eval; rw [hbaseEq, hNextEq, hpcAl, ← hrel.pcEq]
      rwa [hme]
    have hDevExt : ∀ c' sh' rd w, (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem :=
      fun _ _ rd _ => by cases rd <;> rfl
    rw [stepCore_eq_clean_of_wellFormed cid core sh env
      hrel.notTrapped hrel.noPending (by rwa [hpcAl]) hwf]
    unfold stepCoreCleanOp
    cases checkArchReadBlock core sh d.instr.op with
    | some _ => rfl
    | none =>
      dsimp only
      have hM : ∀ nextPc wbVal? shM,
          execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
            (archEvalRegs cid core sh env d.instr.op) (core.pc &&& ~~~1#32)
            d.instr.op d.size (opArchRd d.instr.op) = some (nextPc, wbVal?, shM) →
          shM.extMem = sh.extMem := by
        intro nextPc wbVal? shM hdp
        have hPop : (popMaskedFifos sh (archFifoRdMask d.instr.op)).extMem = sh.extMem := rfl
        have hStLoc : ∀ {rf : RegFile 32} {mw : MemWidth} {a : BitVec 32} {v : mw.type}
            {ret : MachineData 32 → Kraken.RISCV.Effects 32}, a.toNat < 0x1000 →
            (∀ md, effLocalStores (ret md)) →
            effLocalStores (MachineData.store { regs := rf, dmem := ∅, csrs := {} } a v ret) := by
          intro rf mw a v ret ha hret; unfold MachineData.store; split
          · exact trivial
          · refine effLocalStores_req (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _ with
            | some _ => exact hret _
            | none => exact ⟨ha, fun _ => hret _⟩
        unfold execBioDatapathOp at hdp; dsimp only at hdp
        cases heff : evalBioEffects cid (popMaskedFifos sh (archFifoRdMask d.instr.op)) _ with
        | some res =>
          rcases res with ⟨st', sh'⟩; rw [heff] at hdp; cases hdp
          refine (evalBioEffects_extMem_of_local cid _ _ ?_ heff).trans hPop
          cases hop : d.instr.op with
          | SB rs2 dst =>
            have hL := hStoreAddr rs2 dst .W8 (by rw [hop]; rfl) (Or.inl hop)
            rw [hop] at hL; dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStLoc hL (fun _ => trivial)
          | SH rs2 dst =>
            have hL := hStoreAddr rs2 dst .W16 (by rw [hop]; rfl) (Or.inr (Or.inl hop))
            rw [hop] at hL; dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStLoc hL (fun _ => trivial)
          | SW rs2 dst =>
            have hL := hStoreAddr rs2 dst .W32 (by rw [hop]; rfl) (Or.inr (Or.inr hop))
            rw [hop] at hL; dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStLoc hL (fun _ => trivial)
          | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
            unfold Operation.interp MachineData.load
            dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]
            split
            · exact trivial
            · refine effLocalStores_req (fun _ _ h => h) ?_
              cases Mem.loadInt (∅ : Mem 32) _ _ with
              | some _ => exact trivial
              | none => intro _ _; exact trivial
          | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
          | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
          | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
          | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
          | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
          | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
          | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | FENCE _ _ =>
            unfold Operation.interp; dsimp only [Config.bits, Xlen.bits]
            repeat split
            all_goals exact trivial
          | _ => rw [hop] at hsup; cases hsup
        | none =>
          rw [heff] at hdp
          cases hop : d.instr.op with
          | SH rs2 dst =>
            have hL := hStoreAddr rs2 dst .W16 (by rw [hop]; rfl) (Or.inr (Or.inl hop))
            rw [hop] at hL hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩; exact (hLocalWr _ _ _ _ hL).trans hPop
          | SW rs2 dst =>
            have hL := hStoreAddr rs2 dst .W32 (by rw [hop]; rfl) (Or.inr (Or.inr hop))
            rw [hop] at hL hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩; exact (hLocalWr _ _ _ _ hL).trans hPop
          | _ =>
            rw [hop] at hdp
            simp only [execMisalignedFallback] at hdp
            cases hdp <;> exact hPop
      cases hdp : execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
          (archEvalRegs cid core sh env d.instr.op) (core.pc &&& ~~~1#32)
          d.instr.op d.size (opArchRd d.instr.op) with
      | none => rfl
      | some res =>
        rcases res with ⟨nextPc, wbVal?, shM⟩
        have hMeq := hM nextPc wbVal? shM hdp
        cases opArchRd d.instr.op <;> cases wbVal? <;> try exact hMeq
        rename_i rd wdata; dsimp only
        cases checkWriteBlock shM env rd with
        | none => dsimp only; rw [hDevExt, hMeq]
        | some _ => dsimp only; split <;> first | exact hMeq | rfl

private theorem bioCoreGpioIrrel_of_pureScratch {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) : BioCoreGpioIrrel cid c sh := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  have hng : ∀ r : Reg, isRv32eScratchReg r = true →
      r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := fun r hr => by
    cases r <;> first | exact absurd hr (by decide) | exact by decide
  intro env g
  let sh' : BioSharedState := { sh with gpio := g }
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed cid c sh' env hnt hnp hdec hwf]
  have hRdReg : ∀ r : Reg, r ≠ .x21 → readBioReg cid c sh' env r = readBioReg cid c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  unfold opUsesOnlyRv32eScratchRegs at hop; simp only [Bool.and_eq_true] at hop
  have hEval : archEvalRegs cid c sh' env d.instr.op = archEvalRegs cid c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2
    · simp only [h1, h2]
    · rename_i r2; rw [h2] at hop; simp only [h1, h2, hRdReg r2 (hng r2 hop.2).1]
    · rename_i r1; rw [h1] at hop; simp only [h1, h2, hRdReg r1 (hng r1 hop.1.2).1]
    · rename_i r1 r2; rw [h1, h2] at hop
      simp only [h1, h2, hRdReg r1 (hng r1 hop.1.2).1, hRdReg r2 (hng r2 hop.2).1]
  have hWr : ∀ s a w strb, bioWriteMasked cid { s with gpio := g } a w strb =
      { bioWriteMasked cid s a w strb with gpio := g } := fun s a _ _ => by
    cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hEff : ∀ s eff, evalBioEffects cid { s with gpio := g } eff =
      (evalBioEffects cid s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff => by
    induction eff generalizing s with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () s
    | nonmem_load _ _ _ _ ih => exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hDp : ∀ s er pc op sz rd?, execBioDatapathOp cid { s with gpio := g } er pc op sz rd? =
      (execBioDatapathOp cid s er pc op sz rd?).map fun p =>
        (p.1, p.2.1, { p.2.2 with gpio := g }) :=
    fun s er pc op sz rd? => by
      simp only [execBioDatapathOp, hEff]; cases evalBioEffects cid s _ <;> try rfl
      cases op <;> simp [execMisalignedFallback, bioReadHalf,
        show ∀ a, bioReadWord32 cid { s with gpio := g } a = bioReadWord32 cid s a from
          fun _ => rfl,
        bioWriteHalf, bioWriteWord32, hWr]
  have hDw : ∀ s rd w, (rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
      applyDeviceWrite c { s with gpio := g } rd w =
        ((applyDeviceWrite c s rd w).1, { (applyDeviceWrite c s rd w).2 with gpio := g }) :=
    fun _ rd _ h => by cases rd <;> first | rfl | grind
  have hCw : ∀ s rd, checkWriteBlock { s with gpio := g } env rd = checkWriteBlock s env rd :=
    fun _ rd => by cases rd <;> rfl
  unfold stepCoreCleanOp
  change (match checkArchReadBlock c sh' d.instr.op with | _ => _) = _
  rw [show checkArchReadBlock c sh' d.instr.op = checkArchReadBlock c sh d.instr.op from rfl]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval, show popMaskedFifos sh' (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl, hDp]
    cases execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs cid c sh env d.instr.op) (c.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hRdOpt : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata; simp only [Option.map]; rw [hRdOpt] at hop; rw [hCw]
      cases checkWriteBlock shM env rd with
      | none => simp [hDw shM rd wdata (hng rd hop.1.1)]
      | some _ => dsimp only; split <;> rfl

private theorem eventually_byteStepCT_leak_prefix {subr : ByteArray} {subrBase : BitVec 32}
    {st : MachineStateCT 32} {P : MachineStateCT 32 → Prop}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) P st) :
    ∃ st' tail, st'.leak = st.leak ++ tail ∧ P st' := by
  induction hev with
  | done x hx => exact ⟨x, [], by simp, hx⟩
  | step x _ hs _ ih =>
    obtain ⟨y, _, hmy⟩ := byteStepRel_exists ((byteStepCT_iff_byteStep1_delta ..).mp hs)
    obtain ⟨z, t, hzt, hz⟩ := ih _ hmy
    exact ⟨z, byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase x.ms ++ t,
      by simpa [List.append_assoc] using hzt, hz⟩

private theorem coreIoExec_of_kraken_ct_pcs_aux
    {cid : CoreId} {subr : ByteArray} {subrBase : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid subr subrBase core₀ sh₀ ks₀)
    (hLP : LeakPureScratchLocal subr subrBase L)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid subr subrBase core' sh' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  generalize hst₀ : (⟨ks₀, k₀⟩ : MachineStateCT 32) = st₀ at hev
  generalize hQ :
    (fun st : MachineStateCT 32 => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) = Q at hev
  induction hev generalizing core₀ sh₀ ks₀ k₀ L with
  | done st hq =>
    cases hst₀; subst hQ
    rcases hq with ⟨hpc, hP, hLk⟩
    have hLnil : L = [] := by
      have h := congrArg List.length hLk; simp at h; exact h
    subst hLnil
    exact ⟨core₀, sh₀, ks₀,
      (fun clks hl => by cases clks with | nil => exact CoreIoExec.refl .. | cons _ _ => cases hl),
      hrel₀, hpc, hP, (fun _ => Iff.rfl), ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | step st midP hstep hcont ih =>
    cases hst₀; subst hQ
    have hstep1 : byteStep1 Config.rv32imc subr subrBase ks₀
        (fun ms' =>
          midP ⟨ms', k₀ ++ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks₀⟩) :=
      (byteStepCT_iff_byteStep1_delta ..).mp hstep
    let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks₀
    by_cases hin : pcInImage subrBase subr.size ks₀.pc
    · obtain ⟨ks1', hr1, hmid1'⟩ := byteStepRel_exists hstep1
      obtain ⟨sf, L', hsf, _, _, hLk⟩ := eventually_byteStepCT_leak_prefix (hcont _ hmid1')
      have hLEq : L = Δ ++ L' := by
        have h := hLk.symm.trans hsf; simpa [List.append_assoc, Δ] using h
      have hΔLeak : LeakPureScratchLocal subr subrBase Δ :=
        fun e he => hLP e (hLEq ▸ List.mem_append_left L' he)
      have hL'Leak : LeakPureScratchLocal subr subrBase L' :=
        fun e he => hLP e (hLEq ▸ List.mem_append_right Δ he)
      obtain ⟨sz, _, _, hΔeq, _⟩ := byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr1
      have hpcEq32 : ks₀.pc.toBitVec.setWidth 32 = core₀.pc := by rw [hrel₀.pcEq]; wnf_omega
      have hchk : checkBioImageOffsetScratch subr (core₀.pc.toNat - subrBase.toNat) = true :=
        hΔLeak (.fetch core₀.pc sz)
          (by change _ ∈ byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks₀
              rw [hΔeq, hpcEq32]; exact List.mem_cons_self ..)
          (hrel₀.pcEq ▸ hin)
      have hbio := bioDecode_pure_of_checkOffset hrel₀ hin hstep1 hchk
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1 hbio
      have hext := stepCore_extMem_of_localLeak (env := {}) hrel₀ hin hstep1 hbio
        (fun a mw hm => hΔLeak _ hm)
      have hΔpc : fetchPcsOfLeak Δ = [core₀.pc] := by
        rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hpcEq32]
      rcases hst : stepCore cid core₀ sh₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim hext; rw [hst] at hsim hext
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff, ks1, hdom1, hrel1, hmid1⟩
      have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := by have := hrel₀.pcEven; wnf_omega
      have ⟨hirr, hnog⟩ : (∀ env, stepCore cid core₀ sh₀ env = (c1, sh1, .stepped)) ∧
          BioCoreGpioIrrel cid core₀ sh₀ := by
        cases hdec :
            bioDecode (bioFetchHalf cid sh₀ core₀.pc) (bioFetchWord32 cid sh₀ core₀.pc) with
        | none => rw [hdec] at hbio; exact hbio.elim
        | some d =>
          rw [hdec] at hbio
          refine ⟨fun env => by
              rw [← hst]
              exact stepCore_env_irrelevant_of_pureRv32eScratch cid core₀ sh₀ env {}
                hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hbio,
            bioCoreGpioIrrel_of_pureScratch hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hbio⟩
      have hnoq : NoQuantumAccess cid core₀ sh₀ :=
        noQuantumAccess_of_stepCore_nonQuantum cid core₀ sh₀ 0#30
          (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
      have hEqQ :
          (fun st : MachineStateCT 32 => st.ms.pc = ra ∧ P st.ms ∧ st.leak = (k₀ ++ Δ) ++ L') =
          (fun st : MachineStateCT 32 => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) := by
        funext s; rw [List.append_assoc, ← hLEq]
      obtain ⟨core', sh', ks', hExec, hrel', hpc', hP', hdom', hoff'⟩ :=
        ih ⟨ks1, k₀ ++ Δ⟩ hmid1 hrel1 hL'Leak rfl hEqQ
      refine ⟨core', sh', ks', fun clks hcl => ?_, hrel', hpc', hP',
        (fun a => (hdom' a).trans (hdom1 a)),
        ⟨fun a hna hf =>
            (hoff'.1 a (fun h => hna ((hdom1 a).mp h)) (hflt ▸ hf)).trans (hoff.1 a hna hf),
         fun w hw => (hoff'.2.1 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.1 w hw),
         fun w hw => (hoff'.2.2 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.2 w hw)⟩⟩
      rw [hLEq, fetchPcsOfLeak_append, hΔpc] at hcl ⊢
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have h1 : CoreIoExec cid core₀ sh₀ [clk] c1 sh1 [] [core₀.pc] :=
          CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩) hrel₀.notTrapped hnoq hnog
            ⟨hfif, hevb, hfev, hext, hflt, hirq⟩ hgp him
        simpa using h1.trans (hExec rest (by simp at hcl; exact hcl))
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks₀ = [] := by
        unfold byteStepDelta fetchDecode; simp [hin]
      have hmid : midP ⟨ks₀, k₀⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All] at hstep1
        rwa [hΔnil, List.append_nil] at hstep1
      exact ih ⟨ks₀, k₀⟩ hmid hrel₀ hLP rfl rfl

/-- **Exact-PC Sub-Image `Eventually` → `SeqCore.CoreIoExec` Lifter:**
Lifts ANY `Eventually (byteStepCT .rv32imc CtProfile.bao1x subr subrBase)` proof into `CoreIoExec`
preserving `BioKrakenRelScratch` on the full enclosing image `img`, requiring purity strictly at
executed PCs (`LeakPureScratchLocal`, immune to mid-32-bit-instruction upper-halfword false
positives!). -/
theorem coreIoExec_of_eventually_subimage_pcs
    {cid : CoreId} {img subr : ByteArray} {baseAddr subrBase : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hLP : LeakPureScratchLocal subr subrBase L)
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ sh₀ ks₀)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid img baseAddr core' sh' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  have hrelSub : BioKrakenRelScratch cid subr subrBase core₀ sh₀ ks₀ :=
    ⟨⟨hrel₀.notTrapped, hrel₀.noPending, hrel₀.pcEven, hrel₀.pcEq, hrel₀.regsEq,
      hrel₀.memEq, hrel₀.memDom, bioCodeMatchesImage_of_subImageAt hrel₀.codeEq hsub,
      fun a ha hr => hrel₀.codeDisj a ha
        ⟨by have := hsub.2.1; omega, by have := hsub.2.2.1; omega⟩⟩,
     hrel₀.x26Eq, hrel₀.x27Eq⟩
  obtain ⟨core', sh', ks', hExec, hrelSub', hpc', hP', hdom', hoff'⟩ :=
    coreIoExec_of_kraken_ct_pcs_aux hrelSub hLP hev
  have hflt : sh'.filter = sh₀.filter :=
    (hExec (List.replicate (fetchPcsOfLeak L).length 0#30) List.length_replicate).comm_eq.2.2.2.2.1
  have hcode' : bioCodeMatchesImage cid sh' img baseAddr := by
    refine ⟨hrel₀.codeEq.1, fun off hoff => hflt ▸ hrel₀.codeEq.2.1 off hoff, fun off hoff => ?_⟩
    have hnot : baseAddr + BitVec.ofNat 32 off ∉ ks₀.data.dmem := fun hm =>
      hrel₀.codeDisj _ hm
        ⟨by have := hrel₀.codeEq.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        by have := hrel₀.codeEq.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
    exact (hoff'.1 _ hnot (hrel₀.codeEq.2.1 off hoff)).trans (hrel₀.codeEq.2.2 off hoff)
  exact ⟨core', sh', ks', hExec,
    ⟨⟨hrelSub'.notTrapped, hrelSub'.noPending, hrelSub'.pcEven, hrelSub'.pcEq, hrelSub'.regsEq,
      hrelSub'.memEq, hrelSub'.memDom, hcode', fun a ha => hrel₀.codeDisj a ((hdom' a).mp ha)⟩,
     hrelSub'.x26Eq, hrelSub'.x27Eq⟩,
    hpc', hP', hdom', hoff'⟩

/-! ## 3. Zero-Kraken-TCB Architectural Invariant `MlKemCoreInv` & SWAR Polynomial Helpers -/

/-- Pack 256 natural coefficients into 128 32-bit little-endian SWAR words (`lo = c[2i]`,
`hi = c[2i+1]`). -/
def polyToSwarWords (p : List Nat) : List (BitVec 32) :=
  (List.range 128).map fun i =>
    BitVec.ofNat 16 (p.getD (2 * i + 1) 0) ++ BitVec.ofNat 16 (p.getD (2 * i) 0)

/-- Unpack 128 32-bit SWAR words back into 256 natural coefficients `< 65536`. -/
def swarWordsToPoly (ws : List (BitVec 32)) : List Nat :=
  (ws.map fun w => [(w.extractLsb' 0 16).toNat, (w.extractLsb' 16 16).toNat]).flatten

theorem polyToSwarWords_length (p : List Nat) : (polyToSwarWords p).length = 128 := by
  simp [polyToSwarWords]

theorem swarWordsToPoly_length (ws : List (BitVec 32)) :
    (swarWordsToPoly ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp [swarWordsToPoly] at ih ⊢; omega

/-- Pure zero-Kraken-TCB architectural loop invariant for BaoWeb ML-KEM-768 cores (`cid ∈ {0,1,2}`)
at `.L_cmd_loop` (`pc = 0x20#32`). -/
def MlKemCoreInv (cid : CoreId) (img : BioCryptoImage) (roBase : BitVec 32)
    (c : BioCoreState) (sh : BioSharedState) (phase : Nat)
    (polyA vecBuf : List (BitVec 32)) : Prop :=
  c.pc = 0x20#32 ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.regs.X2 = spInit ∧ c.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
  c.regs.X4 = mlkemQInv32Bv ∧ c.regs.X8 = roBase ∧ c.regs.X9 = mlkemMask16Bv ∧
  ImemMatchesImage (sh.imems.get cid) img ∧
  (phase = 0 ∨ phase = 3) ∧
  bioReadWord32 cid sh spInit = BitVec.ofNat 32 phase ∧
  polyA.length = 128 ∧ vecBuf.length = 128 ∧
  readBioWords cid sh polyABase 128 = polyA ∧
  readBioWords cid sh vecBufBase 128 = vecBuf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
