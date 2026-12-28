/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeFreeze
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# P-256 Montgomery Multiplier Building Blocks (`E14_P2_STEP` & `.Le14_mont_red4`)

Exact `XyzzExec` machine-code proofs for the two core building blocks of `fe_mul` (`E14_MUL_SH_4X`
+ `E14_MUL_USE_X18`) in `p256_1core_xyzz_kg`:
1. **`e14P2Step_exec`**: generic 33/34-instruction 4-limb CIOS inner step `E14_P2_STEP`,
   instantiated across all 7 loop steps (`j = 1..7`) of Pass 1 and Pass 2.
2. **`montRed4_exec`**: `.Le14_mont_red4` (`0x460..0x55c`, 66 steps), computing exact
   `montRed4 (S + 2^256 * w8_prev)` (`2^128 * (W_lo8 + 2^256 * w8) = S + 2^256 * w8_prev +
     Q * p256`)
   with 8 FIFO0 pops, 8 FIFO0 pushes, and 1 FIFO2 pop (`a1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Reusable Single-Step BIO IO & Arithmetic Helpers -/

/-- Single 4-byte `add rd, rs1, x(16+fid)` step helper via `checkBioIoOp`. -/
theorem xyzz_step_add_fifoPop_chk {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc sz : Nat}
    {fid : FifoId} {rd rs1 : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (hchk : checkBioIoOp pc sz (.ADD rd rs1 (fifoReg fid)) = true)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hrs1Sc : isRv32eScratchReg rs1 = true) (hnextLt : pc + sz < 2780)
    (hrel : XyzzRel c sh regs st pc) (hent : (sh.fifos.get fid).entries = v :: rest) :
    let res := regs.get rs1 + v
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let c' := { writeScratchReg c rd res with pc := BitVec.ofNat 32 (pc + sz) }
    (∀ clk : BitVec 30, XyzzExec c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c' sh' (regs.set rd res) st (pc + sz) ∧
      (sh'.fifos.get fid).entries = rest ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  obtain ⟨hv, d, hdec, hsz, hop, hwf⟩ := bioIoOp_of_check hchk
  have hpopR : ((sh.fifos.get fid).pop.2).entries = rest := by
    cases hf : sh.fifos.get fid with
    | mk es lr =>
      simp only [hf] at hent
      simp [BioFifo.pop, hent]
  have h1 := xyzz_step_add_fifoPop (d := d) (fid := fid) (rd := rd) (rs1 := rs1) (v := v)
    (rest := rest) 0#30 hrel hv hdec hwf hop hrd0 hrdSc hrs1Sc hent (by rw [hsz]; exact hnextLt)
  rw [hsz] at h1
  refine ⟨fun clk => ?_, h1.2, by simp [Vec4.get_set_same, hpopR],
    fun f hf => by simp [Vec4.get_set_of_ne _ hf.symm]⟩
  have hclk := (xyzz_step_add_fifoPop (d := d) (fid := fid) (rd := rd) (rs1 := rs1) (v := v)
    (rest := rest) clk hrel hv hdec hwf hop hrd0 hrdSc hrs1Sc hent
    (by rw [hsz]; exact hnextLt)).1
  simpa [hsz] using hclk

/-- Single 4-byte `addi rd, x(16+fid), 0` step helper via `checkBioIoOp`. -/
theorem xyzz_step_addi_fifoPop_chk {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc sz : Nat}
    {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (hchk : checkBioIoOp pc sz (.ADDI rd (fifoReg fid) (.int64 0)) = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hnextLt : pc + sz < 2780)
    (hrel : XyzzRel c sh regs st pc) (hent : (sh.fifos.get fid).entries = v :: rest) :
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let c' := { c with pc := BitVec.ofNat 32 (pc + sz), regs := c.regs.set rd v }
    (∀ clk : BitVec 30, XyzzExec c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c' sh' (regs.set rd v) st (pc + sz) ∧
      (sh'.fifos.get fid).entries = rest ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  obtain ⟨hv, d, hdec, hsz, hop, hwf⟩ := bioIoOp_of_check hchk
  have hpopR : ((sh.fifos.get fid).pop.2).entries = rest := by
    cases hf : sh.fifos.get fid with
    | mk es lr =>
      simp only [hf] at hent
      simp [BioFifo.pop, hent]
  have h1 := xyzz_step_addi_fifoPop (d := d) (fid := fid) (rd := rd) (v := v)
    (rest := rest) 0#30 hrel hv hdec hwf hop hrd0 hrd16 hent (by rw [hsz]; exact hnextLt)
  rw [hsz] at h1
  refine ⟨fun clk => ?_, h1.2, by simp [Vec4.get_set_same, hpopR],
    fun f hf => by simp [Vec4.get_set_of_ne _ hf.symm]⟩
  have hclk := (xyzz_step_addi_fifoPop (d := d) (fid := fid) (rd := rd) (v := v)
    (rest := rest) clk hrel hv hdec hwf hop hrd0 hrd16 hent (by rw [hsz]; exact hnextLt)).1
  simpa [hsz] using hclk

/-- Single 2-byte `addi x(16+fid), x0, 0` (`mv x18, zero`) step helper via `checkBioIoOp`. -/
theorem xyzz_step_fifoPush_zero_chk {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat} {fid : FifoId}
    (hchk : checkBioIoOp pc 2 (.ADDI (fifoReg fid) .x0 (.int64 0)) = true)
    (hnextLt : pc + 2 < 2780)
    (hrel : XyzzRel c sh regs st pc) (hw : (sh.fifos.get fid).writable = true) :
    let sh' := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push 0#32) }
    let c' := { c with pc := BitVec.ofNat 32 (pc + 2) }
    (∀ clk : BitVec 30, XyzzExec c sh [clk] c' sh' [.fifoPush fid 0#32] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c' sh' regs st (pc + 2) ∧
      (sh'.fifos.get fid).entries = (sh.fifos.get fid).entries ++ [0#32] ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  obtain ⟨hv, d, hdec, hsz, hop, hwf⟩ := bioIoOp_of_check hchk
  have hpushE : ((sh.fifos.get fid).push 0#32).entries =
      (sh.fifos.get fid).entries ++ [0#32] := by
    unfold BioFifo.push
    rw [ite_eq_left hw]
  have h1 := xyzz_step_fifoPush_zero (d := d) (fid := fid) 0#30 hrel hv hdec hwf hop hw
    (by rw [hsz]; exact hnextLt)
  rw [hsz] at h1
  refine ⟨fun clk => ?_, h1.2, by simp [Vec4.get_set_same, hpushE],
    fun f hf => by simp [Vec4.get_set_of_ne _ hf.symm]⟩
  have hclk := (xyzz_step_fifoPush_zero (d := d) (fid := fid) clk hrel hv hdec hwf hop hw
    (by rw [hsz]; exact hnextLt)).1
  simpa [hsz] using hclk

/-- Lift any `execPureBlock` directly to `XyzzExec` at explicit end PC `pcEnd`. -/
theorem xyzz_exec_pureBlock {c : BioCoreState} {sh : BioSharedState}
    {regs regs' : RegFile 32} {st st' : Fin 65 → BitVec 32}
    {pc pcEnd : Nat} {block : List (Nat × Instr)} {L : LeakTrace 32}
    (hrel : XyzzRel c sh regs st pc)
    (hpcEv : pc % 2 = 0) (hend : pc + instrsBytes block = pcEnd)
    (hendLt : pcEnd < 2780) (hendEv : pcEnd % 2 = 0)
    (hchk : checkHalfSpecs pc block = true)
    (hpure : checkPcsValidPureFast (blockPcs pc block) = true)
    (hex : execPureBlock regs st pc block = some (regs', st', L)) :
    ∃ c' sh',
      (∀ clks : List (BitVec 30), clks.length = block.length →
        XyzzExec c sh clks c' sh' [] ((blockPcs pc block).map (BitVec.ofNat 32))) ∧
      XyzzRel c' sh' regs' st' pcEnd ∧
      sh'.fifos = sh.fifos := by
  have hleak := execPureBlock_leak_spec (by omega) hpure hex
  have hct := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) hpcEv (by omega) hchk hex) rfl (by rw [hend]) rfl
  obtain ⟨c', sh', hEx, hrel', hfif⟩ := xyzzExec_of_ctReach hrel hct hleak.1 hendLt hendEv
  refine ⟨c', sh', fun clks hcl => ?_, hrel', hfif⟩
  have h := hEx clks (by rw [hleak.2.2, hcl])
  rw [hleak.2.1] at h
  exact h

/-- Unsigned 32×32 → 64-bit multiply identity for RV32M `MUL` + `MULHU`. -/
theorem mul32_spec (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 *
      (BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64)).toNat =
      a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hprodLt : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 64 := by omega
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := BitVec.toNat_mul a b
  have hhi : (BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64)).toNat =
      (a.toNat * b.toNat) / 2 ^ 32 := by
    have hza : (a.zeroExtend 64).toNat = a.toNat := by
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans ha (by omega : 2 ^ 32 < 2 ^ 64))]
    have hzb : (b.zeroExtend 64).toNat = b.toNat := by
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans hb (by omega : 2 ^ 32 < 2 ^ 64))]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul,
      hza, hzb, Nat.mod_eq_of_lt hprodLt, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hlo, hhi]
  have := Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 32)
  omega

/-- Single `E14_WMAC_A0` pure arithmetic spec: `wdst' + 2^32 * cout' = wdst + ai * b + cin`. -/
noncomputable def wmacStep (ai b wdst cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := ai * b
  let hi := BitVec.extractLsb' 32 32 (ai.zeroExtend 64 * b.zeroExtend 64)
  let t := lo + cin
  let w' := wdst + t
  let c1 := if BitVec.ult t cin then 1#32 else 0#32
  let c2 := if BitVec.ult w' t then 1#32 else 0#32
  (w', hi + c1 + c2)

theorem wmacStep_spec {ai b wdst cin w' cout : BitVec 32}
    (heq : wmacStep ai b wdst cin = (w', cout)) :
    w'.toNat + 2 ^ 32 * cout.toNat = wdst.toNat + ai.toNat * b.toNat + cin.toNat := by
  unfold wmacStep at heq
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  have hm := mul32_spec ai b
  have h1 := adc32_spec (ai * b) cin
  have h2 := adc32_spec wdst (ai * b + cin)
  have ha := ai.isLt
  have hb := b.isLt
  have hw := wdst.isLt
  have hc := cin.isLt
  have htotLt : ai.toNat * b.toNat + wdst.toNat + cin.toNat < 2 ^ 64 := by
    have hprod : ai.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc1le := h1.1
  have hc2le := h2.1
  have hsumLt : (BitVec.extractLsb' 32 32 (ai.zeroExtend 64 * b.zeroExtend 64)).toNat +
      (if BitVec.ult (ai * b + cin) cin then 1#32 else 0#32).toNat +
      (if BitVec.ult (wdst + (ai * b + cin)) (ai * b + cin) then 1#32 else 0#32).toNat < 2 ^ 32 :=
        by
    omega
  have hcout : ((BitVec.extractLsb' 32 32 (ai.zeroExtend 64 * b.zeroExtend 64) +
      (if BitVec.ult (ai * b + cin) cin then 1#32 else 0#32)) +
      (if BitVec.ult (wdst + (ai * b + cin)) (ai * b + cin) then 1#32 else 0#32)).toNat =
      (BitVec.extractLsb' 32 32 (ai.zeroExtend 64 * b.zeroExtend 64)).toNat +
      (if BitVec.ult (ai * b + cin) cin then 1#32 else 0#32).toNat +
      (if BitVec.ult (wdst + (ai * b + cin)) (ai * b + cin) then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  rw [hcout]
  omega

theorem instrsBytes_append (a b : List (Nat × Instr)) :
    instrsBytes (a ++ b) = instrsBytes a + instrsBytes b := by
  induction a with
  | nil => simp [instrsBytes]
  | cons hd tl ih =>
    simp only [List.cons_append, instrsBytes, ih, Nat.add_assoc]

/-- Generic 8-instruction `E14_WMAC_A0` instruction list (`szAdd5 ∈ {2, 4}`). -/
noncomputable def e14WmacSpecs (ai wdst cin cout : Reg) (szAdd5 : Nat) : List (Nat × Instr) :=
  [ (4, ⟨.MUL .x13 ai .x10⟩)
  , (4, ⟨.MULHU cout ai .x10⟩)
  , (2, ⟨.ADD .x13 .x13 cin⟩)
  , (2, ⟨.ADD wdst wdst .x13⟩)
  , (4, ⟨.SLTU .x15 .x13 cin⟩)
  , (4, ⟨.SLTU .x13 wdst .x13⟩)
  , (szAdd5, ⟨.ADD cout cout .x15⟩)
  , (2, ⟨.ADD cout cout .x13⟩) ]

theorem e14WmacSpecs_bytes (ai wdst cin cout : Reg) (szAdd5 : Nat) :
    instrsBytes (e14WmacSpecs ai wdst cin cout szAdd5) = 22 + szAdd5 := by
  simp only [e14WmacSpecs, instrsBytes]
  omega

theorem execPureBlock_e14Wmac (regs : RegFile 32) (st : Fin 65 → BitVec 32)
    (pc szAdd5 : Nat) (ai wdst cin cout : Reg) (aiV bV wV cinV w' cout' : BitVec 32)
    (hdist : ai ≠ .x13 ∧ ai ≠ .x15 ∧ ai ≠ wdst ∧ ai ≠ cout ∧
      wdst ≠ .x0 ∧ wdst ≠ .x10 ∧ wdst ≠ .x13 ∧ wdst ≠ .x15 ∧ wdst ≠ cin ∧ wdst ≠ cout ∧
      cin ≠ .x13 ∧ cin ≠ .x15 ∧ cin ≠ cout ∧
      cout ≠ .x0 ∧ cout ≠ .x10 ∧ cout ≠ .x13 ∧ cout ≠ .x15)
    (hai : regs.get ai = aiV) (hb : regs.get .x10 = bV)
    (hw : regs.get wdst = wV) (hcin : regs.get cin = cinV)
    (hstep : wmacStep aiV bV wV cinV = (w', cout')) :
    ∃ r' L',
      execPureBlock regs st pc (e14WmacSpecs ai wdst cin cout szAdd5) = some (r', st, L') ∧
      r'.get wdst = w' ∧ r'.get cout = cout' ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x15 → r ≠ wdst → r ≠ cout → r'.get r = regs.get r) := by
  unfold wmacStep at hstep
  rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
  have h1 : cout ≠ .x13 := hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 : cout ≠ ai := hdist.2.2.2.1.symm
  have h3 : cout ≠ .x10 := hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h4 : cout ≠ cin := hdist.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have h5 : cout ≠ wdst := hdist.2.2.2.2.2.2.2.2.2.1.symm
  have h6 : cout ≠ .x15 := hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h7 : wdst ≠ .x13 := hdist.2.2.2.2.2.2.1
  have h8 : wdst ≠ .x15 := hdist.2.2.2.2.2.2.2.1
  have h9 : wdst ≠ cin := hdist.2.2.2.2.2.2.2.2.1
  have h10 : cin ≠ .x13 := hdist.2.2.2.2.2.2.2.2.2.2.1
  have h11 : cin ≠ .x15 := hdist.2.2.2.2.2.2.2.2.2.2.2.1
  have h12 : ai ≠ .x13 := hdist.1
  have h13 : cout ≠ .x0 := hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h14 : wdst ≠ .x0 := hdist.2.2.2.2.1
  simp only [e14WmacSpecs, execPureBlock, execPureOp,
    RegFile.get_set_same, RegFile.get_set_of_ne, hai, hb, hw, hcin,
    h1, h1.symm, h4, h5, h5.symm, h6.symm,
    h7, h7.symm, h8.symm, h9, h10.symm, h12.symm,
    h13, h14, ne_eq, reduceCtorEq, not_false_eq_true]
  refine ⟨_, _, rfl, ?_, ?_, fun r hr13 hr15 hrw hrc => ?_⟩
  · rw [RegFile.get_set_of_ne _ h5, RegFile.get_set_of_ne _ h5,
      RegFile.get_set_of_ne _ h7.symm, RegFile.get_set_of_ne _ h8.symm,
      RegFile.get_set_same _ h14]
  · rw [RegFile.get_set_same _ h13]
  · rw [RegFile.get_set_of_ne _ (Ne.symm hrc), RegFile.get_set_of_ne _ (Ne.symm hrc),
      RegFile.get_set_of_ne _ (Ne.symm hr13), RegFile.get_set_of_ne _ (Ne.symm hr15),
      RegFile.get_set_of_ne _ (Ne.symm hrw), RegFile.get_set_of_ne _ (Ne.symm hr13),
      RegFile.get_set_of_ne _ (Ne.symm hrc), RegFile.get_set_of_ne _ (Ne.symm hr13)]

/-! ## 2. Generic `E14_P2_STEP` (`e14P2Step_exec`, 33 Steps + Optional Trailing `LW`) -/

/-- Pure 4-limb CIOS multiply-accumulate step over 4-limb `A = (a0,a1,a2,a3)`, 1-limb `b`,
incoming FIFO0 word `wj`, and 4 rolling accumulator limbs `(w0, w1, w2, w3)`. -/
noncomputable def cios4Step (a0 a1 a2 a3 b wj w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo0 := a0 * b
  let hi0 := BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * b.zeroExtend 64)
  let t0 := lo0 + wj
  let c0a := if BitVec.ult t0 lo0 then 1#32 else 0#32
  let sOut := t0 + w0
  let c0b := if BitVec.ult sOut w0 then 1#32 else 0#32
  let c0 := hi0 + c0a + c0b
  let (w1', c1) := wmacStep a1 b w1 c0
  let (w2', c2) := wmacStep a2 b w2 c1
  let (w3', w0') := wmacStep a3 b w3 c2
  (sOut, w1', w2', w3', w0')

theorem cios4Step_spec {a0 a1 a2 a3 b wj w0 w1 w2 w3 sOut w1' w2' w3' w0' : BitVec 32}
    (heq : cios4Step a0 a1 a2 a3 b wj w0 w1 w2 w3 = (sOut, w1', w2', w3', w0')) :
    sOut.toNat + 2 ^ 32 * w1'.toNat + 2 ^ 64 * w2'.toNat + 2 ^ 96 * w3'.toNat +
      2 ^ 128 * w0'.toNat =
      wj.toNat + w0.toNat + 2 ^ 32 * w1.toNat + 2 ^ 64 * w2.toNat + 2 ^ 96 * w3.toNat +
        (a0.toNat + 2 ^ 32 * a1.toNat + 2 ^ 64 * a2.toNat + 2 ^ 96 * a3.toNat) * b.toNat := by
  unfold cios4Step at heq
  dsimp only at heq
  obtain ⟨w1r, c1r, h1r⟩ : ∃ x y, wmacStep a1 b w1
      (BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * b.zeroExtend 64) +
        (if BitVec.ult (a0 * b + wj) (a0 * b) then 1#32 else 0#32) +
        (if BitVec.ult (a0 * b + wj + w0) w0 then 1#32 else 0#32)) = (x, y) := ⟨_, _, rfl⟩
  obtain ⟨w2r, c2r, h2r⟩ : ∃ x y, wmacStep a2 b w2 c1r = (x, y) := ⟨_, _, rfl⟩
  obtain ⟨w3r, w0r, h3r⟩ : ∃ x y, wmacStep a3 b w3 c2r = (x, y) := ⟨_, _, rfl⟩
  rw [h1r] at heq
  dsimp only at heq
  rw [h2r] at heq
  dsimp only at heq
  rw [h3r] at heq
  rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨rfl, hrest3⟩
  rcases Prod.mk.inj hrest3 with ⟨rfl, rfl⟩
  have hm0 := mul32_spec a0 b
  have ha0 := adc32_spec (a0 * b) wj
  have hb0 := adc32_spec (a0 * b + wj) w0
  have hs1 := wmacStep_spec h1r
  have hs2 := wmacStep_spec h2r
  have hs3 := wmacStep_spec h3r
  have ha0lt := a0.isLt
  have hblt := b.isLt
  have hwjlt := wj.isLt
  have hw0lt := w0.isLt
  have htotLt : a0.toNat * b.toNat + wj.toNat + w0.toNat < 2 ^ 64 := by
    have hprod : a0.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc0a := ha0.1
  have hc0b := hb0.1
  have hca_eq : (if BitVec.ult (a0 * b + wj) (a0 * b) then 1#32 else 0#32).toNat =
      (if BitVec.ult (a0 * b + wj) wj then 1#32 else 0#32).toNat := by
    have h1 := adc32_spec (a0 * b) wj
    have h2 := adc32_spec wj (a0 * b)
    rw [BitVec.add_comm wj (a0 * b)] at h2
    omega
  have hsumLt : (BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * b.zeroExtend 64)).toNat +
      (if BitVec.ult (a0 * b + wj) (a0 * b) then 1#32 else 0#32).toNat +
      (if BitVec.ult (a0 * b + wj + w0) w0 then 1#32 else 0#32).toNat < 2 ^ 32 := by omega
  have hc0n : ((BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * b.zeroExtend 64) +
      (if BitVec.ult (a0 * b + wj) (a0 * b) then 1#32 else 0#32)) +
      (if BitVec.ult (a0 * b + wj + w0) w0 then 1#32 else 0#32)).toNat =
      (BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * b.zeroExtend 64)).toNat +
      (if BitVec.ult (a0 * b + wj) (a0 * b) then 1#32 else 0#32).toNat +
      (if BitVec.ult (a0 * b + wj + w0) w0 then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  rw [hc0n, hca_eq] at hs1
  have hmul : (a0.toNat + 2 ^ 32 * a1.toNat + 2 ^ 64 * a2.toNat + 2 ^ 96 * a3.toNat) * b.toNat =
      a0.toNat * b.toNat + 2 ^ 32 * (a1.toNat * b.toNat) + 2 ^ 64 * (a2.toNat * b.toNat) +
        2 ^ 96 * (a3.toNat * b.toNat) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [hmul]
  lia

/-- Instruction list for the 27-instruction pure tail of `E14_P2_STEP` after pushing `s_out`. -/
noncomputable def e14P2TailSpecs (w0 w1 w2 w3 : Reg) (szAdd5 : Nat) : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .x13 .x14 w0⟩)
  , (2, ⟨.ADD .x1 .x1 .x15⟩)
  , (2, ⟨.ADD .x1 .x1 .x13⟩) ] ++
  e14WmacSpecs .x9 w1 .x1 .x14 2 ++
  e14WmacSpecs .x3 w2 .x14 .x1 2 ++
  e14WmacSpecs .x4 w3 .x1 w0 szAdd5

/-- Exact PC trace of one `E14_P2_STEP` (33 instructions, 102 bytes when `szAdd5 = 4`,
100 bytes when `szAdd5 = 2`). -/
noncomputable def e14P2StepPcs (pc0 : Nat) (w0 w1 w2 w3 : Reg) (szAdd5 : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc0, BitVec.ofNat 32 (pc0 + 4), BitVec.ofNat 32 (pc0 + 8),
   BitVec.ofNat 32 (pc0 + 12), BitVec.ofNat 32 (pc0 + 16), BitVec.ofNat 32 (pc0 + 18)] ++
  (blockPcs (pc0 + 20) (e14P2TailSpecs w0 w1 w2 w3 szAdd5)).map (BitVec.ofNat 32)

theorem e14P2StepPcs_length (pc0 : Nat) (w0 w1 w2 w3 : Reg) (szAdd5 : Nat) :
    (e14P2StepPcs pc0 w0 w1 w2 w3 szAdd5).length = 33 := by
  simp [e14P2StepPcs, blockPcs_length, e14P2TailSpecs, e14WmacSpecs]

/-- Generic `XyzzExec` spec for one `E14_P2_STEP` (`pc0` → `pc0 + 98 + szAdd5`, 33 steps):
pops `wj` from FIFO0, pushes `sOut` to FIFO0, updates `(w1, w2, w3, w0) ← (w1', w2', w3', w0')`
according to `cios4Step`, and preserves `(s0, s1, gp, tp, a0, a1, a2, sp, x27)`. -/
theorem e14P2Step_exec {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc0 szAdd5 : Nat} {w0 w1 w2 w3 : Reg}
    {wj : BitVec 32} {f0Rest : List (BitVec 32)}
    (hsz : szAdd5 = 2 ∨ szAdd5 = 4) (hpcEv : pc0 % 2 = 0) (hfit : pc0 + 98 + szAdd5 < 2780)
    (hwPerm :
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      (w0 = .x5 ∨ w0 = .x6 ∨ w0 = .x7 ∨ w0 = .x26) ∧
      (w1 = .x5 ∨ w1 = .x6 ∨ w1 = .x7 ∨ w1 = .x26) ∧
      (w2 = .x5 ∨ w2 = .x6 ∨ w2 = .x7 ∨ w2 = .x26) ∧
      (w3 = .x5 ∨ w3 = .x6 ∨ w3 = .x7 ∨ w3 = .x26))
    (hpre : checkHalfSpecs pc0
      [(4, ⟨.MUL .x13 .x8 .x10⟩), (4, ⟨.MULHU .x1 .x8 .x10⟩)] = true)
    (hio1 : checkBioIoOp (pc0 + 8) 4 (.ADD .x14 .x13 .x16) = true)
    (hmid : checkHalfSpecs (pc0 + 12)
      [(4, ⟨.SLTU .x15 .x14 .x13⟩), (2, ⟨.ADD .x14 .x14 w0⟩)] = true)
    (hio2 : checkBioIoOp (pc0 + 18) 2 (.ADD .x16 .x0 .x14) = true)
    (htail : checkHalfSpecs (pc0 + 20) (e14P2TailSpecs w0 w1 w2 w3 szAdd5) = true)
    (hpPre : checkPcsValidPureFast [pc0, pc0 + 4] = true)
    (hpMid : checkPcsValidPureFast [pc0 + 12, pc0 + 16] = true)
    (hpTail : checkPcsValidPureFast (blockPcs (pc0 + 20) (e14P2TailSpecs w0 w1 w2 w3 szAdd5)) =
      true)
    (hrel : XyzzRel c sh regs st pc0)
    (hf0 : (sh.fifos.get 0).entries = wj :: f0Rest)
    (hf0Len : f0Rest.length < bioFifoDepth) :
    let (sOut, w1', w2', w3', w0') := cios4Step (regs.get .x8) (regs.get .x9) (regs.get .x3)
      (regs.get .x4) (regs.get .x10) wj (regs.get w0) (regs.get w1) (regs.get w2) (regs.get w3)
    ∃ c' sh' r',
      (∀ clks : List (BitVec 30), clks.length = 33 →
        XyzzExec c sh clks c' sh' [.fifoPop 0 wj, .fifoPush 0 sOut]
          (e14P2StepPcs pc0 w0 w1 w2 w3 szAdd5)) ∧
      XyzzRel c' sh' r' st (pc0 + 98 + szAdd5) ∧
      r'.get w1 = w1' ∧ r'.get w2 = w2' ∧ r'.get w3 = w3' ∧ r'.get w0 = w0' ∧
      (∀ r : Reg, r = .x2 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 ∨
        r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x27 → r'.get r = regs.get r) ∧
      (sh'.fifos.get 0).entries = f0Rest ++ [sOut] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh'.fifos.get fid = sh.fifos.get fid) := by
  obtain ⟨h01, h02, h03, h12, h13, h23, hw0c, hw1c, hw2c, hw3c⟩ := hwPerm
  have hne : ∀ u : Reg, (u = .x5 ∨ u = .x6 ∨ u = .x7 ∨ u = .x26) →
      u ≠ .x0 ∧ u ≠ .x1 ∧ u ≠ .x2 ∧ u ≠ .x3 ∧ u ≠ .x4 ∧ u ≠ .x8 ∧ u ≠ .x9 ∧
      u ≠ .x10 ∧ u ≠ .x11 ∧ u ≠ .x12 ∧ u ≠ .x13 ∧ u ≠ .x14 ∧ u ≠ .x15 ∧ u ≠ .x27 := fun u hu => by
    rcases hu with rfl | rfl | rfl | rfl <;> decide
  have h0ne := hne w0 hw0c
  have h1ne := hne w1 hw1c
  have h2ne := hne w2 hw2c
  have h3ne := hne w3 hw3c
  obtain ⟨a0, ha0⟩ : ∃ v, regs.get .x8 = v := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ v, regs.get .x9 = v := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ v, regs.get .x3 = v := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ v, regs.get .x4 = v := ⟨_, rfl⟩
  obtain ⟨bv, hbv⟩ : ∃ v, regs.get .x10 = v := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v, regs.get w0 = v := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, regs.get w1 = v := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, regs.get w2 = v := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v, regs.get w3 = v := ⟨_, rfl⟩
  obtain ⟨lo0, hlo0⟩ : ∃ v, a0 * bv = v := ⟨_, rfl⟩
  obtain ⟨hi0, hhi0⟩ : ∃ v, BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * bv.zeroExtend 64) = v :=
    ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ v, lo0 + wj = v := ⟨_, rfl⟩
  obtain ⟨c0a, hc0a⟩ : ∃ v, (if BitVec.ult t0 lo0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨sOut, hsOut⟩ : ∃ v, t0 + v0 = v := ⟨_, rfl⟩
  obtain ⟨c0b, hc0b⟩ : ∃ v, (if BitVec.ult sOut v0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ v, hi0 + c0a + c0b = v := ⟨_, rfl⟩
  obtain ⟨w1', c1, hwm1⟩ : ∃ x y, wmacStep a1 bv v1 c0 = (x, y) := ⟨_, _, rfl⟩
  obtain ⟨w2', c2, hwm2⟩ : ∃ x y, wmacStep a2 bv v2 c1 = (x, y) := ⟨_, _, rfl⟩
  obtain ⟨w3', w0', hwm3⟩ : ∃ x y, wmacStep a3 bv v3 c2 = (x, y) := ⟨_, _, rfl⟩
  have hcios : cios4Step a0 a1 a2 a3 bv wj v0 v1 v2 v3 = (sOut, w1', w2', w3', w0') := by
    unfold cios4Step
    simp only [hlo0, hhi0, ht0, hc0a, hsOut, hc0b, hc0, hwm1, hwm2, hwm3]
  -- 1. Pure pre (2 instrs, pc0..pc0+8)
  let bPre : List (Nat × Instr) := [(4, ⟨.MUL .x13 .x8 .x10⟩), (4, ⟨.MULHU .x1 .x8 .x10⟩)]
  have hexPre : ∃ r1 L1, execPureBlock regs st pc0 bPre = some (r1, st, L1) ∧
      r1.get .x13 = lo0 ∧ r1.get .x1 = hi0 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r1.get r = regs.get r) := by
    simp only [bPre, execPureBlock, execPureOp, RegFile.get_set_of_ne, ha0, hbv, hlo0, hhi0,
      ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h1 h13 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1), RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨r1, L1, hxPre, hr1_13, hr1_1, hp1⟩ := hexPre
  obtain ⟨c1s, sh1, hEx1, hrel1, hfif1⟩ := xyzz_exec_pureBlock (pcEnd := pc0 + 8) hrel hpcEv
    (by simp [instrsBytes]) (by omega) (by omega) hpre hpPre hxPre
  -- 2. FIFO0 pop `add a4, a3, x16` (pc0+8..pc0+12)
  obtain ⟨hPop, hrel2, hf0_2, hoth2⟩ := xyzz_step_add_fifoPop_chk (fid := 0) hio1
    (by decide) (by decide) (by decide) (by omega) hrel1 (by rw [hfif1]; exact hf0)
  rw [hr1_13, ht0] at hPop hrel2
  have hpc12 : pc0 + 8 + 4 = pc0 + 12 := by omega
  rw [hpc12] at hPop hrel2
  let r2 := r1.set .x14 t0
  -- 3. Pure mid (2 instrs, pc0+12..pc0+18)
  let bMid : List (Nat × Instr) := [(4, ⟨.SLTU .x15 .x14 .x13⟩), (2, ⟨.ADD .x14 .x14 w0⟩)]
  have hr2_w0 : r2.get w0 = v0 := by
    rw [RegFile.get_set_of_ne _ h0ne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hp1 w0 h0ne.2.1 h0ne.2.2.2.2.2.2.2.2.2.2.1, hv0]
  have hexMid : ∃ r3 L3, execPureBlock r2 st (pc0 + 12) bMid = some (r3, st, L3) ∧
      r3.get .x14 = sOut ∧ r3.get .x15 = c0a ∧
      (∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r3.get r = r2.get r) := by
    simp only [bMid, execPureBlock, execPureOp, r2, RegFile.get_set_same, RegFile.get_set_of_ne,
      hr1_13, hc0a, h0ne.2.2.2.2.2.2.2.2.2.2.2.1.symm, h0ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      ne_eq, reduceCtorEq, not_false_eq_true]
    have hw0_1 : r1.get w0 = v0 := by
      rw [hp1 w0 h0ne.2.1 h0ne.2.2.2.2.2.2.2.2.2.2.1, hv0]
    rw [hw0_1, hsOut]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], fun r h14 h15 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h15)]
  obtain ⟨r3, L3, hxMid, hr3_14, hr3_15, hp3⟩ := hexMid
  obtain ⟨c3s, sh3, hEx3, hrel3, hfif3⟩ := xyzz_exec_pureBlock (pcEnd := pc0 + 18) hrel2 (by omega)
    (by simp [instrsBytes]) (by omega) (by omega) hmid hpMid hxMid
  -- 4. FIFO0 push `mv x16, a4` (pc0+18..pc0+20)
  have hw0f : (sh3.fifos.get 0).writable = true := by
    simp only [BioFifo.writable, hfif3, hf0_2, decide_eq_true_eq]
    exact hf0Len
  obtain ⟨hPush, hrel4, hf0_4, hoth4⟩ := xyzz_step_mv_fifoPush (fid := 0) hio2
    (by decide) (by omega) hrel3 hw0f
  rw [hr3_14] at hPush hrel4 hf0_4 hoth4
  have hpc20 : pc0 + 18 + 2 = pc0 + 20 := by omega
  rw [hpc20] at hPush hrel4
  -- 5. Pure tail (27 instrs = carry3 + wmac1 + wmac2 + wmac3, pc0+20..pc0+98+szAdd5)
  let bC0 : List (Nat × Instr) :=
    [(4, ⟨.SLTU .x13 .x14 w0⟩), (2, ⟨.ADD .x1 .x1 .x15⟩), (2, ⟨.ADD .x1 .x1 .x13⟩)]
  have hp3all : ∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r3.get r = regs.get r :=
    fun r h1 h13 h14 h15 => by
      rw [hp3 r h14 h15, RegFile.get_set_of_ne _ (Ne.symm h14), hp1 r h1 h13]
  have hr3_1 : r3.get .x1 = hi0 := by
    rw [hp3 .x1 (by decide) (by decide), RegFile.get_set_of_ne _ (by decide), hr1_1]
  have hexC0 : ∃ r4 L4, execPureBlock r3 st (pc0 + 20) bC0 = some (r4, st, L4) ∧
      r4.get .x1 = c0 ∧ (∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r4.get r = r3.get r) := by
    have hr3_w0 : r3.get w0 = v0 := by
      rw [hp3all w0 h0ne.2.1 h0ne.2.2.2.2.2.2.2.2.2.2.1 h0ne.2.2.2.2.2.2.2.2.2.2.2.1
        h0ne.2.2.2.2.2.2.2.2.2.2.2.2.1, hv0]
    simp only [bC0, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hr3_14, hr3_w0, hr3_1, hr3_15, hc0b, hc0, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same], fun r h1 h13 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h1), RegFile.get_set_of_ne _ (Ne.symm h1),
      RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨r4, L4, hxC0, hr4_1, hp4⟩ := hexC0
  have hp4all : ∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r4.get r = regs.get r :=
    fun r h1 h13 h14 h15 => by rw [hp4 r h1 h13, hp3all r h1 h13 h14 h15]
  obtain ⟨r5, L5, hxW1, hr5_w1, hr5_14, hp5⟩ := execPureBlock_e14Wmac r4 st (pc0 + 28) 2
    .x9 w1 .x1 .x14 a1 bv v1 c0 w1' c1
    (by
      refine ⟨by decide, by decide, h1ne.2.2.2.2.2.2.1.symm, by decide,
        h1ne.1, h1ne.2.2.2.2.2.2.2.1, h1ne.2.2.2.2.2.2.2.2.2.2.1,
        h1ne.2.2.2.2.2.2.2.2.2.2.2.2.1, h1ne.2.1, h1ne.2.2.2.2.2.2.2.2.2.2.2.1,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    (by rw [hp4all .x9 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hp4all .x10 (by decide) (by decide) (by decide) (by decide), hbv])
    (by rw [hp4all w1 h1ne.2.1 h1ne.2.2.2.2.2.2.2.2.2.2.1 h1ne.2.2.2.2.2.2.2.2.2.2.2.1
      h1ne.2.2.2.2.2.2.2.2.2.2.2.2.1, hv1])
    hr4_1 hwm1
  obtain ⟨r6, L6, hxW2, hr6_w2, hr6_1, hp6⟩ := execPureBlock_e14Wmac r5 st (pc0 + 52) 2
    .x3 w2 .x14 .x1 a2 bv v2 c1 w2' c2
    (by
      refine ⟨by decide, by decide, h2ne.2.2.2.1.symm, by decide,
        h2ne.1, h2ne.2.2.2.2.2.2.2.1, h2ne.2.2.2.2.2.2.2.2.2.2.1,
        h2ne.2.2.2.2.2.2.2.2.2.2.2.2.1, h2ne.2.2.2.2.2.2.2.2.2.2.2.1, h2ne.2.1,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    (by rw [hp5 .x3 (by decide) (by decide) h1ne.2.2.2.1.symm (by decide),
      hp4all .x3 (by decide) (by decide) (by decide) (by decide), ha2])
    (by rw [hp5 .x10 (by decide) (by decide) h1ne.2.2.2.2.2.2.2.1.symm (by decide),
      hp4all .x10 (by decide) (by decide) (by decide) (by decide), hbv])
    (by rw [hp5 w2 h2ne.2.2.2.2.2.2.2.2.2.2.1 h2ne.2.2.2.2.2.2.2.2.2.2.2.2.1 h12.symm
      h2ne.2.2.2.2.2.2.2.2.2.2.2.1,
      hp4all w2 h2ne.2.1 h2ne.2.2.2.2.2.2.2.2.2.2.1 h2ne.2.2.2.2.2.2.2.2.2.2.2.1
      h2ne.2.2.2.2.2.2.2.2.2.2.2.2.1, hv2])
    hr5_14 hwm2
  obtain ⟨r7, L7, hxW3, hr7_w3, hr7_w0, hp7⟩ := execPureBlock_e14Wmac r6 st (pc0 + 76) szAdd5
    .x4 w3 .x1 w0 a3 bv v3 c2 w3' w0'
    (by
      refine ⟨by decide, by decide, h3ne.2.2.2.2.1.symm, h0ne.2.2.2.2.1.symm,
        h3ne.1, h3ne.2.2.2.2.2.2.2.1, h3ne.2.2.2.2.2.2.2.2.2.2.1,
        h3ne.2.2.2.2.2.2.2.2.2.2.2.2.1, h3ne.2.1, h03.symm,
        by decide, by decide, h0ne.2.1.symm,
        h0ne.1, h0ne.2.2.2.2.2.2.2.1, h0ne.2.2.2.2.2.2.2.2.2.2.1,
        h0ne.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (by rw [hp6 .x4 (by decide) (by decide) h2ne.2.2.2.2.1.symm (by decide),
      hp5 .x4 (by decide) (by decide) h1ne.2.2.2.2.1.symm (by decide),
      hp4all .x4 (by decide) (by decide) (by decide) (by decide), ha3])
    (by rw [hp6 .x10 (by decide) (by decide) h2ne.2.2.2.2.2.2.2.1.symm (by decide),
      hp5 .x10 (by decide) (by decide) h1ne.2.2.2.2.2.2.2.1.symm (by decide),
      hp4all .x10 (by decide) (by decide) (by decide) (by decide), hbv])
    (by rw [hp6 w3 h3ne.2.2.2.2.2.2.2.2.2.2.1 h3ne.2.2.2.2.2.2.2.2.2.2.2.2.1 h23.symm h3ne.2.1,
      hp5 w3 h3ne.2.2.2.2.2.2.2.2.2.2.1 h3ne.2.2.2.2.2.2.2.2.2.2.2.2.1 h13.symm
        h3ne.2.2.2.2.2.2.2.2.2.2.2.1,
      hp4all w3 h3ne.2.1 h3ne.2.2.2.2.2.2.2.2.2.2.1 h3ne.2.2.2.2.2.2.2.2.2.2.2.1
        h3ne.2.2.2.2.2.2.2.2.2.2.2.2.1, hv3])
    hr6_1 hwm3
  have hbC0 : instrsBytes bC0 = 8 := rfl
  have happ1 := execPureBlock_append_at (by rw [hbC0]) hxC0 hxW1
  have happ2 := execPureBlock_append_at
    (by rw [instrsBytes_append, hbC0, e14WmacSpecs_bytes]) happ1 hxW2
  have happ3 := execPureBlock_append_at
    (by rw [instrsBytes_append, instrsBytes_append, hbC0, e14WmacSpecs_bytes, e14WmacSpecs_bytes])
    happ2 hxW3
  have htailSpec : e14P2TailSpecs w0 w1 w2 w3 szAdd5 =
      ((bC0 ++ e14WmacSpecs .x9 w1 .x1 .x14 2) ++ e14WmacSpecs .x3 w2 .x14 .x1 2) ++
        e14WmacSpecs .x4 w3 .x1 w0 szAdd5 := by
    simp only [e14P2TailSpecs, bC0, List.append_assoc]
  rw [← htailSpec] at happ3
  have htailBytes : pc0 + 20 + instrsBytes (e14P2TailSpecs w0 w1 w2 w3 szAdd5) =
      pc0 + 98 + szAdd5 := by
    rw [htailSpec, instrsBytes_append, instrsBytes_append, instrsBytes_append,
      hbC0, e14WmacSpecs_bytes, e14WmacSpecs_bytes, e14WmacSpecs_bytes]
    omega
  obtain ⟨cF, shF, hExF, hrelF, hfifF⟩ := xyzz_exec_pureBlock hrel4 (by omega)
    htailBytes hfit (by rcases hsz with rfl | rfl <;> omega) htail hpTail happ3
  have hnotW : ∀ r : Reg, r = .x2 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 ∨
      r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x27 →
      ∀ u : Reg, u = .x5 ∨ u = .x6 ∨ u = .x7 ∨ u = .x26 → r ≠ u := fun r hr u hu => by
    rcases hu with rfl | rfl | rfl | rfl <;>
      (rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hpresF : ∀ r : Reg, r = .x2 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 ∨
      r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x27 → r7.get r = regs.get r := by
    intro r hr
    have h1 : r ≠ .x1 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h13 : r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h14 : r ≠ .x14 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h15 : r ≠ .x15 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hp7 r h13 h15 (hnotW r hr w3 hw3c) (hnotW r hr w0 hw0c),
        hp6 r h13 h15 (hnotW r hr w2 hw2c) h1,
        hp5 r h13 h15 (hnotW r hr w1 hw1c) h14,
        hp4all r h1 h13 h14 h15]
  rw [ha0, ha1, ha2, ha3, hbv, hv0, hv1, hv2, hv3, hcios]
  refine ⟨cF, shF, r7, fun clks hcl => ?_, hrelF, ?_, ?_, hr7_w3, hr7_w0, hpresF,
    by rw [hfifF, hf0_4, hfif3, hf0_2],
    fun fid hne => by rw [hfifF, hoth4 fid hne, hfif3, hoth2 fid hne, hfif1]⟩
  · have hsp : clks = clks.take 2 ++ [clks[2]'(by omega)] ++ (clks.drop 3).take 2 ++
        [clks[5]'(by omega)] ++ clks.drop 6 := by
      have h1' := (List.take_append_drop 2 clks).symm
      have hd1 : clks.drop 2 = clks[2]'(by omega) :: clks.drop 3 :=
        List.drop_eq_getElem_cons (by omega)
      have h2' := (List.take_append_drop 2 (clks.drop 3)).symm
      have hd2 : clks.drop 5 = clks[5]'(by omega) :: clks.drop 6 :=
        List.drop_eq_getElem_cons (by omega)
      simp only [List.drop_drop, show (3 : Nat) + 2 = 5 from rfl] at h2'
      rw [hd2] at h2'
      rw [h2'] at hd1
      rw [hd1] at h1'
      simpa only [List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using h1'
    rw [hsp]
    have e1 := hEx1 (clks.take 2) (by simp [hcl])
    have e2 := hPop (clks[2]'(by omega))
    have e3 := hEx3 ((clks.drop 3).take 2) (by simp [hcl])
    have e4 := hPush (clks[5]'(by omega))
    have e5 := hExF (clks.drop 6) (by simp [hcl, e14P2TailSpecs, e14WmacSpecs])
    have hcomp := (((e1.trans e2).trans e3).trans e4).trans e5
    have hPrePcs : (blockPcs pc0 bPre).map (BitVec.ofNat 32) =
        [BitVec.ofNat 32 pc0, BitVec.ofNat 32 (pc0 + 4)] := rfl
    have hMidPcs : (blockPcs (pc0 + 12) bMid).map (BitVec.ofNat 32) =
        [BitVec.ofNat 32 (pc0 + 12), BitVec.ofNat 32 (pc0 + 16)] := by
      simp [bMid, blockPcs, show pc0 + 12 + 4 = pc0 + 16 by omega]
    rw [hPrePcs, hMidPcs] at hcomp
    simp only [List.nil_append, List.append_nil, List.append_assoc] at hcomp
    have hPcsEq : [BitVec.ofNat 32 pc0, BitVec.ofNat 32 (pc0 + 4)] ++
        ([BitVec.ofNat 32 (pc0 + 8)] ++ ([BitVec.ofNat 32 (pc0 + 12), BitVec.ofNat 32 (pc0 + 16)] ++
          ([BitVec.ofNat 32 (pc0 + 18)] ++
            (blockPcs (pc0 + 20) (e14P2TailSpecs w0 w1 w2 w3 szAdd5)).map (BitVec.ofNat 32)))) =
        e14P2StepPcs pc0 w0 w1 w2 w3 szAdd5 := by
      simp only [e14P2StepPcs, List.cons_append, List.nil_append]
    rw [hPcsEq] at hcomp
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcomp
  · rw [hp7 w1 h1ne.2.2.2.2.2.2.2.2.2.2.1 h1ne.2.2.2.2.2.2.2.2.2.2.2.2.1 h13 h01.symm,
        hp6 w1 h1ne.2.2.2.2.2.2.2.2.2.2.1 h1ne.2.2.2.2.2.2.2.2.2.2.2.2.1 h12 h1ne.2.1, hr5_w1]
  · rw [hp7 w2 h2ne.2.2.2.2.2.2.2.2.2.2.1 h2ne.2.2.2.2.2.2.2.2.2.2.2.2.1 h23 h02.symm, hr6_w2]

/-! ## 3. 4-Limb P-256 Montgomery Reduction `.Le14_mont_red4` (`0x460..0x55c`, 66 Steps) -/

private theorem p256_formula_int :
    (p256 : Int) = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by
  have := p256_formula
  omega

private theorem evalWords32_4_lt (a b c d : BitVec 32) : evalWords32 [a, b, c, d] < 2 ^ 128 := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  simp only [evalWords32, LimbGrind.evalRadix, List.map]
  omega

private theorem montRed4_poly_int
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w8p
     q3 c3 w0 c4 w1 c5 w2 c6 w3 c7 w4 c8 w5 c9 w6 c10 w7 c11 b11 : Int)
    (h0I : q3 + 2 ^ 32 * c3 = s0 + s3)
    (h4I : w0 + 2 ^ 32 * c4 = s4 + s1 + c3)
    (h5I : w1 + 2 ^ 32 * c5 = s5 + s2 + c4)
    (h6I : w2 + 2 ^ 32 * c6 = s6 + q3 + s0 + c5)
    (h7I : w3 + 2 ^ 32 * c7 + s0 = s7 + 2 ^ 32 + s1 + c6 + 2 ^ 32 * w8p)
    (h8I : w4 + 2 ^ 32 * c8 + s1 + 1 = s8 + c7 + 2 ^ 32 + s2 + s0)
    (h9I : w5 + 2 ^ 32 * c9 + s2 + 1 = s9 + c8 + 2 ^ 32 + q3 + s1)
    (h10I : w6 + 2 ^ 32 * c10 + q3 + 1 = s10 + c9 + 2 ^ 32 + s2)
    (h11I : w7 + 2 ^ 32 * c11 + 1 = s11 + c10 + q3 + 2 ^ 32 * b11) :
    2 ^ 128 * (w0 + 2 ^ 32 * (w1 + 2 ^ 32 * (w2 + 2 ^ 32 * (w3 + 2 ^ 32 *
      (w4 + 2 ^ 32 * (w5 + 2 ^ 32 * (w6 + 2 ^ 32 * w7)))))) + 2 ^ 256 * c11) =
    (s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * (s3 + 2 ^ 32 * (s4 + 2 ^ 32 *
      (s5 + 2 ^ 32 * (s6 + 2 ^ 32 * (s7 + 2 ^ 32 * (s8 + 2 ^ 32 * (s9 + 2 ^ 32 *
        (s10 + 2 ^ 32 * s11))))))))))) + 2 ^ 256 * w8p +
      (s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * q3))) *
        (2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1) + 2 ^ 128 * (2 ^ 256 * b11) := by
  have h0 : s0 + s3 - q3 = 2 ^ 32 * c3 := by omega
  have hw0 : w0 = s4 + s1 + c3 - 2 ^ 32 * c4 := by omega
  have hw1 : w1 = s5 + s2 + c4 - 2 ^ 32 * c5 := by omega
  have hw2 : w2 = s6 + q3 + s0 + c5 - 2 ^ 32 * c6 := by omega
  have hw3 : w3 = s7 + 2 ^ 32 + s1 + c6 + 2 ^ 32 * w8p - s0 - 2 ^ 32 * c7 := by omega
  have hw4 : w4 = s8 + c7 + 2 ^ 32 + s2 + s0 - s1 - 1 - 2 ^ 32 * c8 := by omega
  have hw5 : w5 = s9 + c8 + 2 ^ 32 + q3 + s1 - s2 - 1 - 2 ^ 32 * c9 := by omega
  have hw6 : w6 = s10 + c9 + 2 ^ 32 + s2 - q3 - 1 - 2 ^ 32 * c10 := by omega
  have hw7 : w7 = s11 + c10 + q3 + 2 ^ 32 * b11 - 1 - 2 ^ 32 * c11 := by omega
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  grind

/-- Pure 12-limb arithmetic specification of `.Le14_mont_red4`:
`2^128 * (evalWords32 [w0..w7] + 2^256 * w8.toNat) =
 evalWords32 [s0..s11] + 2^256 * w8p.toNat + montQ4(S) * p256`. -/
theorem montRed4_limbs_arith
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w8p : BitVec 32}
    {q3 c3 w0 c4 w1 c5 w2 c6 w3 c7 w4 c8 w5 c9 w6 c10 w7 c11 b11 : BitVec 32}
    (_hw8p : w8p.toNat ≤ 2)
    (hq3 : q3 = s0 + s3) (hc3 : c3 = if BitVec.ult q3 s0 then 1#32 else 0#32)
    (hL4 : w0.toNat + 2 ^ 32 * c4.toNat = s4.toNat + s1.toNat + c3.toNat ∧ c4.toNat ≤ 2)
    (hL5 : w1.toNat + 2 ^ 32 * c5.toNat = s5.toNat + s2.toNat + c4.toNat ∧ c5.toNat ≤ 2)
    (hL6 : w2.toNat + 2 ^ 32 * c6.toNat = s6.toNat + q3.toNat + s0.toNat + c5.toNat ∧ c6.toNat ≤ 3)
    (hL7 : w3.toNat + 2 ^ 32 * c7.toNat + s0.toNat =
      s7.toNat + 2 ^ 32 + s1.toNat + c6.toNat + 2 ^ 32 * w8p.toNat ∧ c7.toNat ≤ 5)
    (hL8 : w4.toNat + 2 ^ 32 * c8.toNat + s1.toNat + 1 =
      s8.toNat + c7.toNat + 2 ^ 32 + s2.toNat + s0.toNat ∧ c8.toNat ≤ 4)
    (hL9 : w5.toNat + 2 ^ 32 * c9.toNat + s2.toNat + 1 =
      s9.toNat + c8.toNat + 2 ^ 32 + q3.toNat + s1.toNat ∧ c9.toNat ≤ 4)
    (hL10 : w6.toNat + 2 ^ 32 * c10.toNat + q3.toNat + 1 =
      s10.toNat + c9.toNat + 2 ^ 32 + s2.toNat ∧ c10.toNat ≤ 3)
    (hL11 : w7.toNat + 2 ^ 32 * c11.toNat + 1 =
      s11.toNat + c10.toNat + q3.toNat + 2 ^ 32 * b11.toNat ∧ c11.toNat ≤ 2 ∧ b11.toNat ≤ 1) :
    b11.toNat ≤ c11.toNat ∧
    evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 2 ^ 256 * (c11 - b11).toNat =
      montRed4 (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] +
        2 ^ 256 * w8p.toNat) := by
  have hp := p256_formula
  have hc3s : c3.toNat ≤ 1 ∧ q3.toNat + 2 ^ 32 * c3.toNat = s0.toNat + s3.toNat := by
    rw [hc3, hq3, BitVec.add_comm s0 s3, Nat.add_comm s0.toNat s3.toNat]
    exact adc32_spec s3 s0
  have hQeq : montQ4 (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] +
      2 ^ 256 * w8p.toNat) = evalWords32 [s0, s1, s2, q3] := by
    have hsplit : evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] =
        evalWords32 [s0, s1, s2, s3] + 2 ^ 128 * evalWords32 [s4, s5, s6, s7, s8, s9, s10, s11] :=
          by
      have h := evalWords32_append [s0, s1, s2, s3] [s4, s5, s6, s7, s8, s9, s10, s11]
      have hlen : 32 * ([s0, s1, s2, s3] : List (BitVec 32)).length = 128 := by simp
      rw [hlen] at h
      exact h
    have hlt128 : evalWords32 [s0, s1, s2, s3] < 2 ^ 128 := evalWords32_4_lt s0 s1 s2 s3
    have hpow256 : (2 : Nat) ^ 128 * 2 ^ 128 = 2 ^ 256 :=
      (Nat.pow_add 2 128 128).symm.trans (congrArg (2 ^ ·) (by decide))
    have hmod128 : (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] +
        2 ^ 256 * w8p.toNat) % 2 ^ 128 = evalWords32 [s0, s1, s2, s3] := by
      rw [hsplit, show evalWords32 [s0, s1, s2, s3] +
          2 ^ 128 * evalWords32 [s4, s5, s6, s7, s8, s9, s10, s11] + 2 ^ 256 * w8p.toNat =
          evalWords32 [s0, s1, s2, s3] +
            2 ^ 128 * (evalWords32 [s4, s5, s6, s7, s8, s9, s10, s11] + 2 ^ 128 * w8p.toNat) by
        rw [Nat.mul_add, ← Nat.mul_assoc, hpow256, Nat.add_assoc],
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt128]
    have hq3m : q3.toNat = (s3.toNat + s0.toNat) % 2 ^ 32 := by
      rw [hq3, BitVec.toNat_add, Nat.add_comm]
    have hql := montQ4_limbs s0.isLt s1.isLt s2.isLt s3.isLt
    rw [← hq3m] at hql
    unfold montQ4 at hql ⊢
    rw [hmod128]
    have hltR : LimbGrind.evalRadix (2 ^ 32) [s0.toNat, s1.toNat, s2.toNat, s3.toNat] < 2 ^ 128 :=
      hlt128
    rw [Nat.mod_eq_of_lt hltR] at hql
    simpa only [evalWords32, List.map] using hql
  have hex := montRed4_exact
    (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] + 2 ^ 256 * w8p.toNat)
  rw [hQeq] at hex
  have htele : 2 ^ 128 * (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 2 ^ 256 * c11.toNat) =
      evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] + 2 ^ 256 * w8p.toNat +
        evalWords32 [s0, s1, s2, q3] * p256 + 2 ^ 128 * (2 ^ 256 * b11.toNat) := by
    have hpI := p256_formula_int
    have hpoly := montRed4_poly_int
      s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat
      s8.toNat s9.toNat s10.toNat s11.toNat w8p.toNat
      q3.toNat c3.toNat w0.toNat c4.toNat w1.toNat c5.toNat w2.toNat c6.toNat
      w3.toNat c7.toNat w4.toNat c8.toNat w5.toNat c9.toNat w6.toNat c10.toNat
      w7.toNat c11.toNat b11.toNat
      (by exact_mod_cast hc3s.2) (by exact_mod_cast hL4.1) (by exact_mod_cast hL5.1)
      (by exact_mod_cast hL6.1) (by exact_mod_cast hL7.1) (by exact_mod_cast hL8.1)
      (by exact_mod_cast hL9.1) (by exact_mod_cast hL10.1) (by exact_mod_cast hL11.1)
    apply Int.ofNat.inj
    simp only [evalWords32, LimbGrind.evalRadix, List.map, Nat.mul_zero, Nat.add_zero,
      Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, hpI]
    exact hpoly
  have hcancel : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 2 ^ 256 * c11.toNat =
      montRed4 (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] +
        2 ^ 256 * w8p.toNat) + 2 ^ 256 * b11.toNat := by
    apply Nat.mul_left_cancel (Nat.two_pow_pos 128)
    rw [htele, ← hex, Nat.mul_add]
  clear htele hex hQeq hp hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hc3s hq3 hc3
  have hble : b11.toNat ≤ c11.toNat := by
    have hWlt : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] < 2 ^ 256 := evalWords32_8_lt rfl
    by_cases hle : b11.toNat ≤ c11.toNat
    · exact hle
    · exfalso
      have hge : c11.toNat + 1 ≤ b11.toNat := by omega
      have hmul := Nat.mul_le_mul_left (2 ^ 256) hge
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  have hsub : (c11 - b11).toNat = c11.toNat - b11.toNat := by
    have := c11.isLt
    simp only [BitVec.toNat_sub]
    omega
  refine ⟨hble, ?_⟩
  rw [hsub]
  have hmulSub : 2 ^ 256 * (c11.toNat - b11.toNat) = 2 ^ 256 * c11.toNat - 2 ^ 256 * b11.toNat :=
    Nat.mul_sub_left_distrib _ _ _
  have hle256 : 2 ^ 256 * b11.toNat ≤ 2 ^ 256 * c11.toNat := Nat.mul_le_mul_left _ hble
  omega

/-- Pure-block instruction sequences inside `.Le14_mont_red4`. -/
noncomputable def mr4L4PostSpecs : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .x1 .x13 .x1⟩), (4, ⟨.ADD .x1 .x1 .x14⟩) ]

noncomputable def mr4L6PreSpecs : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .x14 .x13 .x4⟩), (4, ⟨.ADD .x13 .x13 .x8⟩), (4, ⟨.SLTU .x15 .x13 .x8⟩),
    (2, ⟨.ADD .x14 .x14 .x15⟩), (2, ⟨.ADD .x13 .x13 .x1⟩), (4, ⟨.SLTU .x1 .x13 .x1⟩) ]

noncomputable def mr4L7PreSpecs : List (Nat × Instr) :=
  [ (4, ⟨.SUB .x10 .x13 .x8⟩), (4, ⟨.SLTU .x15 .x13 .x8⟩), (4, ⟨.XORI .x15 .x15 (.int64 1)⟩),
    (4, ⟨.ADD .x10 .x10 .x9⟩), (4, ⟨.SLTU .x14 .x10 .x9⟩), (2, ⟨.ADD .x15 .x15 .x14⟩),
    (2, ⟨.ADD .x10 .x10 .x1⟩), (4, ⟨.SLTU .x1 .x10 .x1⟩), (4, ⟨.XORI .x13 .x9 (.int64 (-1))⟩),
    (2, ⟨.ADD .x1 .x1 .x15⟩), (2, ⟨.ADD .x1 .x1 .x27⟩) ]

noncomputable def mr4L8Specs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x5 .x5 .x1⟩), (4, ⟨.SLTU .x1 .x5 .x1⟩), (4, ⟨.ADD .x5 .x5 .x13⟩),
    (4, ⟨.SLTU .x14 .x5 .x13⟩), (2, ⟨.ADD .x1 .x1 .x14⟩), (2, ⟨.ADD .x5 .x5 .x3⟩),
    (4, ⟨.SLTU .x14 .x5 .x3⟩), (2, ⟨.ADD .x1 .x1 .x14⟩), (2, ⟨.ADD .x5 .x5 .x8⟩),
    (4, ⟨.SLTU .x14 .x5 .x8⟩), (4, ⟨.XORI .x13 .x3 (.int64 (-1))⟩), (2, ⟨.ADD .x1 .x1 .x14⟩),
    (2, ⟨.ADD .x6 .x6 .x1⟩), (4, ⟨.SLTU .x1 .x6 .x1⟩) ]

noncomputable def mr4L9Specs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x6 .x6 .x13⟩), (4, ⟨.SLTU .x14 .x6 .x13⟩), (2, ⟨.ADD .x1 .x1 .x14⟩),
    (2, ⟨.ADD .x6 .x6 .x4⟩), (4, ⟨.SLTU .x14 .x6 .x4⟩), (2, ⟨.ADD .x1 .x1 .x14⟩),
    (2, ⟨.ADD .x6 .x6 .x9⟩), (4, ⟨.SLTU .x14 .x6 .x9⟩), (4, ⟨.XORI .x13 .x4 (.int64 (-1))⟩),
    (2, ⟨.ADD .x1 .x1 .x14⟩), (2, ⟨.ADD .x7 .x7 .x1⟩), (4, ⟨.SLTU .x1 .x7 .x1⟩) ]

noncomputable def mr4L10Specs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x7 .x7 .x13⟩), (4, ⟨.SLTU .x14 .x7 .x13⟩), (2, ⟨.ADD .x1 .x1 .x14⟩),
    (2, ⟨.ADD .x7 .x7 .x3⟩), (4, ⟨.SLTU .x14 .x7 .x3⟩), (2, ⟨.ADD .x1 .x1 .x14⟩),
    (2, ⟨.ADD .x26 .x26 .x1⟩), (4, ⟨.SLTU .x1 .x26 .x1⟩) ]

noncomputable def mr4L11Specs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x26 .x26 .x4⟩), (4, ⟨.SLTU .x14 .x26 .x4⟩), (4, ⟨.SLTIU .x15 .x26 (.int64 1)⟩),
    (2, ⟨.ADD .x1 .x1 .x14⟩), (2, ⟨.ADDI .x26 .x26 (.int64 (-1))⟩) ]

theorem mr4_all_checks :
    checkBioIoOp 0x460 2 (.ADD .x8 .x0 .x16) = true ∧
    checkBioIoOp 0x462 2 (.ADD .x9 .x0 .x16) = true ∧
    checkBioIoOp 0x464 4 (.ADDI .x3 .x16 (.int64 0)) = true ∧
    checkBioIoOp 0x468 4 (.ADD .x4 .x8 .x16) = true ∧
    checkHalfSpecs 0x46c [(4, ⟨.SLTU .x1 .x4 .x8⟩)] = true ∧
    checkBioIoOp 0x470 4 (.ADD .x13 .x9 .x16) = true ∧
    checkHalfSpecs 0x474 [(4, ⟨.SLTU .x14 .x13 .x9⟩), (2, ⟨.ADD .x13 .x13 .x1⟩)] = true ∧
    checkBioIoOp 0x47a 2 (.ADD .x16 .x0 .x13) = true ∧
    checkHalfSpecs 0x47c mr4L4PostSpecs = true ∧
    checkBioIoOp 0x484 4 (.ADD .x13 .x3 .x16) = true ∧
    checkHalfSpecs 0x488 [(4, ⟨.SLTU .x14 .x13 .x3⟩), (2, ⟨.ADD .x13 .x13 .x1⟩)] = true ∧
    checkBioIoOp 0x48e 2 (.ADD .x16 .x0 .x13) = true ∧
    checkHalfSpecs 0x490 mr4L4PostSpecs = true ∧
    checkBioIoOp 0x498 4 (.ADD .x13 .x4 .x16) = true ∧
    checkHalfSpecs 0x49c mr4L6PreSpecs = true ∧
    checkBioIoOp 0x4b0 2 (.ADD .x16 .x0 .x13) = true ∧
    checkHalfSpecs 0x4b2 [(2, ⟨.ADD .x1 .x1 .x14⟩)] = true ∧
    checkBioIoOp 0x4b4 4 (.ADDI .x13 .x16 (.int64 0)) = true ∧
    checkHalfSpecs 0x4b8 mr4L7PreSpecs = true ∧
    checkBioIoOp 0x4dc 2 (.ADD .x16 .x0 .x10) = true ∧
    checkHalfSpecs 0x4de mr4L8Specs = true ∧
    checkBioIoOp 0x508 2 (.ADD .x16 .x0 .x5) = true ∧
    checkHalfSpecs 0x50a mr4L9Specs = true ∧
    checkBioIoOp 0x52c 2 (.ADD .x16 .x0 .x6) = true ∧
    checkHalfSpecs 0x52e mr4L10Specs = true ∧
    checkBioIoOp 0x544 2 (.ADD .x16 .x0 .x7) = true ∧
    checkHalfSpecs 0x546 mr4L11Specs = true ∧
    checkBioIoOp 0x554 2 (.ADD .x16 .x0 .x26) = true ∧
    checkBioIoOp 0x556 2 (.ADD .x11 .x0 .x18) = true ∧
    checkHalfSpecs 0x558 [(4, ⟨.SUB .x27 .x1 .x15⟩)] = true := by
  decide +kernel

/-- Exact secret-independent PC trace of `.Le14_mont_red4` (`0x460..0x55c`, 86 steps). -/
noncomputable def montRed4Pcs : List (BitVec 32) :=
  [0x460#32, 0x462#32, 0x464#32, 0x468#32, 0x46c#32,
   0x470#32, 0x474#32, 0x478#32, 0x47a#32, 0x47c#32, 0x480#32,
   0x484#32, 0x488#32, 0x48c#32, 0x48e#32, 0x490#32, 0x494#32,
   0x498#32] ++
  (blockPcs 0x49c mr4L6PreSpecs).map (BitVec.ofNat 32) ++
  [0x4b0#32, 0x4b2#32, 0x4b4#32] ++
  (blockPcs 0x4b8 mr4L7PreSpecs).map (BitVec.ofNat 32) ++
  [0x4dc#32] ++
  (blockPcs 0x4de mr4L8Specs).map (BitVec.ofNat 32) ++
  [0x508#32] ++
  (blockPcs 0x50a mr4L9Specs).map (BitVec.ofNat 32) ++
  [0x52c#32] ++
  (blockPcs 0x52e mr4L10Specs).map (BitVec.ofNat 32) ++
  [0x544#32] ++
  (blockPcs 0x546 mr4L11Specs).map (BitVec.ofNat 32) ++
  [0x554#32, 0x556#32, 0x558#32]

theorem montRed4Pcs_length : montRed4Pcs.length = 84 := by
  unfold montRed4Pcs
  simp only [List.length_append, List.length_map, blockPcs_length, List.length_cons,
    List.length_nil]
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
