/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.GpioPulseProg
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Wave-3 Top-Level Bridge: Cycle-Accurate `qPicoRv32` Execution of `GpioPulseProg`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreGpioBridge`)

Composes W2-C's Layer L3 refinement (`qPicoRv32_reset_and_run_refines`,
`qPicoRv32_refines_bioCoreSteps_constEnv`) directly with W2-E's Layer L5 `GpioPulseProg`:
- `noQuantaRdAt_of_local_word` & `stepPrecond_of_nonStore_local_word`: shared local-IMEM
  `StepPrecond` helpers for all Layer L5 firmware → `qPicoRv32` bridges.
- `qPicoRv32_exec_gpioPulseProg`: from-reset (`resetn = 0#1`) cycle-accurate `qPicoRv32`
  execution across arbitrary `n` quanta matching `gpioPulseExpectedOut` on every quantum.
- `qPicoRv32_gpioPulse_blocks_without_quantum`: `x20` quantum-barrier blocking on `qPicoRv32`.

Re-exported by `TopCoreProgramBridge` and `TopSummary`. Strictly Tier-0 (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

public section

/-! ## 1. Shared Local-IMEM `NoQuantaRdAt`, `StepPrecond`, & `bioCoreSteps` Helpers -/

private theorem bv32_mul4_even (idx : Nat) :
    (BitVec.ofNat 32 (4 * idx)).getLsbD 0 = false ∧
    (BitVec.ofNat 32 (4 * idx)).getLsbD 1 = false := by
  constructor
  · simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
    have hm : (4 * idx % 2 ^ 32) % 2 = 0 := by omega
    simp [hm]
  · simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two]
    have hm : (4 * idx % 2 ^ 32 / 2) % 2 = 0 := by omega
    simp [hm]

private theorem picoLatchedWord_of_local_word (cid : CoreId) (sh : BioSharedState)
    (idx : Nat) (w : BitVec 32) (hlt : idx < 1024)
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w) :
    picoLatchedWord cid sh (BitVec.ofNat 32 (4 * idx)) = w := by
  have ⟨h0, h1⟩ := bv32_mul4_even idx
  have hmask : BitVec.ofNat 32 (4 * idx) &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) :=
    bv32_even_mask_eq h0
  have hfw := (fetch_local_word cid sh idx w hlt hw).2
  rw [hmask] at hfw
  dsimp only [picoLatchedWord]
  rw [h1, Bool.false_and]
  exact hfw

theorem noQuantaRdAt_of_local_word (cid : CoreId) (sh : BioSharedState)
    (idx : Nat) (w : BitVec 32) (hlt : idx < 1024)
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (h1 : (picoDecodeAll w).decoded_rs1 ≠ 20#5)
    (h2 : (picoDecodeAll w).decoded_rs2 ≠ 20#5) :
    NoQuantaRdAt cid sh (BitVec.ofNat 32 (4 * idx)) := by
  unfold NoQuantaRdAt
  rw [picoLatchedWord_of_local_word cid sh idx w hlt hw]
  exact ⟨h1, h2⟩

theorem stepPrecond_of_nonStore_local_word (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (idx : Nat) (w : BitVec 32) (d : DecodedBioInstr)
    (hlt : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d)
    (href : bioRefinableInstr d = true)
    (hnqr : NoQuantaRdAt cid sh (BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 d.size))
    (hnotSt : ∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64) :
    StepPrecond cid c sh env := by
  have ⟨hfh, hfw⟩ := fetch_local_word cid sh idx w hlt hw
  have hmask : BitVec.ofNat 32 (4 * idx) &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) :=
    bv32_even_mask_eq (bv32_mul4_even idx).1
  dsimp only [StepPrecond]
  rw [hnt, hnp, hpc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hfh, hfw, hdec, hmask]
  exact ⟨href, hnqr, fun k rs1 rs2 imm64 hop => absurd hop (hnotSt k rs1 rs2 imm64)⟩

private theorem bioCoreSteps_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e1 e2 : List BioCoreEnv) :
    bioCoreSteps cid c sh (e1 ++ e2) =
      let (c1, sh1) := bioCoreSteps cid c sh e1
      bioCoreSteps cid c1 sh1 e2 := by
  induction e1 generalizing c sh with
  | nil => rfl
  | cons env rest ih =>
    simp only [List.cons_append, bioCoreSteps]
    exact ih _ _

private theorem traceStepPrecond_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e1 e2 : List BioCoreEnv)
    (h1 : TraceStepPrecond cid c sh e1)
    (h2 : let (c1, sh1) := bioCoreSteps cid c sh e1; TraceStepPrecond cid c1 sh1 e2) :
    TraceStepPrecond cid c sh (e1 ++ e2) := by
  induction e1 generalizing c sh with
  | nil => exact h2
  | cons env rest ih =>
    rcases h1 with ⟨hp, hr⟩
    exact ⟨hp, ih _ _ hr h2⟩

private theorem bioCoreSteps_cons (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rest : List BioCoreEnv) :
    bioCoreSteps cid c sh (env :: rest) =
      let (c1, sh1, _) := stepCore cid c sh env
      bioCoreSteps cid c1 sh1 rest := rfl

private theorem bv32_or_and_not_top (a m : BitVec 32) : (a ||| m) &&& ~~~m = a &&& ~~~m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_and_not_or_top (a m : BitVec 32) : (a &&& ~~~m) ||| m = a ||| m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_and_not_and_not_top (a m : BitVec 32) :
    (a &&& ~~~m) &&& ~~~m = a &&& ~~~m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_or_and_self_top (a m : BitVec 32) : (a ||| m) &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_and_not_and_self_top (a m : BitVec 32) : (a &&& ~~~m) &&& m = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_and_self_top (m : BitVec 32) : m &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and]; cases m.getLsbD i <;> rfl

private theorem bv32_and_not_zero_top (m : BitVec 32) : m &&& ~~~0#32 = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.not_false, Bool.and_true]

/-! ## 2. Deliverable 2.1: Cycle-Accurate `qPicoRv32` Execution of `GpioPulseProg` (`<= std3`) -/

/-- Single-core `BioCoreEnv` schedule for the `q`-th quantum half-period of `gpioPulseProg`:
- Even `q`: `mv x22, a0` (`quantum = false`) then `mv x20, zero` release (`quantum = true`).
- Odd `q`: `mv x23, zero` (`quantum = false`), `mv x20, zero` release (`quantum = true`), then
  `j loop` (`quantum = false`). -/
@[expose] def gpioPulseQuantumEnvs (q : Nat) : List BioCoreEnv :=
  if q % 2 == 0 then
    [{ quantum := false }, { quantum := true }]
  else
    [{ quantum := false }, { quantum := true }, { quantum := false }]

/-- Full single-core `BioCoreEnv` schedule for `gpioPulseProg`: 2 setup instructions (`mv x26, a0`,
`mv x24, a0`) followed by `n` quantum half-periods (`q = 0, ..., n - 1`). -/
@[expose] def gpioPulseCoreEnvs (n : Nat) : List BioCoreEnv :=
  [{ quantum := false }, { quantum := false }] ++ (List.range n).flatMap gpioPulseQuantumEnvs

private theorem gpioPulseCoreEnvs_succ (n : Nat) :
    gpioPulseCoreEnvs (n + 1) = gpioPulseCoreEnvs n ++ gpioPulseQuantumEnvs n := by
  unfold gpioPulseCoreEnvs
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

private theorem gpioPulse_step_core_pc0 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    stepCore cid c sh env = ({ c with pc := 4#32, gpioMask := c.regs.X10 }, sh, .stepped) ∧
    StepPrecond cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[0]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[0]'(by decide)) =
      some ⟨⟨.ADDI .x26 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x26⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 0 _ _ (by omega) hnt hnp hpc (him 0 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x26 .a0 4 (by decide) rfl (by decide)]
    simp only [hpc]; rfl
  · exact stepPrecond_of_nonStore_local_word cid c sh env 0 _ _ (by omega) hnt hnp hpc
      (him 0 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 1 _ (by omega) (him 1 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpioPulse_step_core_pc4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore cid c sh env =
      ({ c with pc := 8#32 },
       { sh with gpio := sh.gpio.withDir (sh.gpio.dir ||| (c.gpioMask &&& c.regs.X10)) },
       .stepped) ∧
    StepPrecond cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[1]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[1]'(by decide)) =
      some ⟨⟨.ADDI .x24 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x24⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 1 _ _ (by omega) hnt hnp hpc (him 1 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x24 .a0 4 (by decide) rfl (by decide)]
    simp only [hpc]; rfl
  · exact stepPrecond_of_nonStore_local_word cid c sh env 1 _ _ (by omega) hnt hnp hpc
      (him 1 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 2 _ (by omega) (him 2 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpioPulse_step_core_pc8 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32) :
    stepCore cid c sh env =
      ({ c with pc := 12#32 },
       { sh with gpio := sh.gpio.withOut (sh.gpio.out ||| (c.gpioMask &&& c.regs.X10)) },
       .stepped) ∧
    StepPrecond cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[2]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[2]'(by decide)) =
      some ⟨⟨.ADDI .x22 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x22⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 2 _ _ (by omega) hnt hnp hpc (him 2 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x22 .a0 4 (by decide) rfl (by decide)]
    simp only [hpc]; rfl
  · exact stepPrecond_of_nonStore_local_word cid c sh env 2 _ _ (by omega) hnt hnp hpc
      (him 2 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 3 _ (by omega) (him 3 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpioPulse_step_core_pc12 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32) :
    (env.quantum = false → stepCore cid c sh env = (c, sh, .blocked .quantum)) ∧
    (env.quantum = true → stepCore cid c sh env = ({ c with pc := 16#32 }, sh, .stepped)) ∧
    StepPrecond cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[3]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[3]'(by decide)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ := rfl
  have hclean := stepCore_eq_clean_of_word cid c sh env 3 _ _ (by omega) hnt hnp hpc
    (him 3 (by decide)) hdec rfl
  refine ⟨fun hq => by rw [hclean]; exact stepCoreCleanOp_waitQuantum_block cid c sh env 4 hq,
    fun hq => by
      rw [hclean, stepCoreCleanOp_waitQuantum_release cid c sh env 4 hq]; simp only [hpc]; rfl,
    stepPrecond_of_nonStore_local_word cid c sh env 3 _ _ (by omega) hnt hnp hpc
      (him 3 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 4 _ (by omega) (him 4 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h)⟩

private theorem gpioPulse_step_core_pc16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32) :
    stepCore cid c sh env =
      ({ c with pc := 20#32 },
       { sh with gpio := sh.gpio.withOut (sh.gpio.out &&& ~~~(c.gpioMask &&& ~~~0#32)) },
       .stepped) ∧
    StepPrecond cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[4]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[4]'(by decide)) =
      some ⟨⟨.ADDI .x23 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x23⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 4 _ _ (by omega) hnt hnp hpc (him 4 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x23 .x0 4 (by decide) rfl (by decide)]
    simp only [hpc]; rfl
  · exact stepPrecond_of_nonStore_local_word cid c sh env 4 _ _ (by omega) hnt hnp hpc
      (him 4 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 5 _ (by omega) (him 5 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpioPulse_step_core_pc20 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32) :
    (env.quantum = false → stepCore cid c sh env = (c, sh, .blocked .quantum)) ∧
    (env.quantum = true → stepCore cid c sh env = ({ c with pc := 24#32 }, sh, .stepped)) ∧
    StepPrecond cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[5]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[5]'(by decide)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ := rfl
  have hclean := stepCore_eq_clean_of_word cid c sh env 5 _ _ (by omega) hnt hnp hpc
    (him 5 (by decide)) hdec rfl
  refine ⟨fun hq => by rw [hclean]; exact stepCoreCleanOp_waitQuantum_block cid c sh env 4 hq,
    fun hq => by
      rw [hclean, stepCoreCleanOp_waitQuantum_release cid c sh env 4 hq]; simp only [hpc]; rfl,
    stepPrecond_of_nonStore_local_word cid c sh env 5 _ _ (by omega) hnt hnp hpc
      (him 5 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 6 _ (by omega) (him 6 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h)⟩

private theorem gpioPulse_step_core_pc24 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnqr28 : NoQuantaRdAt cid sh 28#32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 24#32) :
    stepCore cid c sh env = ({ c with pc := 8#32 }, sh, .stepped) ∧
    StepPrecond cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[6]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[6]'(by decide)) =
      some ⟨⟨.JAL .x0 (.int64 (-16))⟩, 4, .x31, .x17, false, false, none⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 6 _ _ (by omega) hnt hnp hpc (him 6 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_jal_x0 cid c sh env (-16) 4]
    simp only [hpc]; rfl
  · exact stepPrecond_of_nonStore_local_word cid c sh env 6 _ _ (by omega) hnt hnp hpc
      (him 6 (by decide)) hdec rfl hnqr28 (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpio_withOut_withOut (g : GpioState) (a b : BitVec 32) :
    (g.withOut a).withOut b = g.withOut b := by
  unfold GpioState.withOut; cases g.snapOut <;> rfl

private theorem gpio_withDir_out (g : GpioState) (d : BitVec 32) :
    (g.withDir d).out = g.out := by
  unfold GpioState.withDir; cases g.snapOut <;> rfl

private theorem gpio_withOut_out (g : GpioState) (v : BitVec 32) :
    (g.withOut v).out = v := by
  unfold GpioState.withOut; cases g.snapOut <;> rfl

private theorem gpio_withOut_dir (g : GpioState) (v : BitVec 32) :
    (g.withOut v).dir = g.dir := by
  unfold GpioState.withOut; cases g.snapOut <;> rfl

private theorem gpio_withDir_dir (g : GpioState) (d : BitVec 32) :
    (g.withDir d).dir = d := by
  unfold GpioState.withDir; cases g.snapOut <;> rfl

private theorem gpioPulse_core_loop_inv (cid : CoreId) (c0 : BioCoreState) (sh0 : BioSharedState)
    (mask : BitVec 32) (n : Nat)
    (him : gpioPulseImemLoaded (sh0.imems.get cid))
    (hnqr28 : NoQuantaRdAt cid sh0 28#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0#32)
    (ha0 : c0.regs.X10 = mask) :
    let (cN, shN) := bioCoreSteps cid c0 sh0 (gpioPulseCoreEnvs n)
    TraceStepPrecond cid c0 sh0 (gpioPulseCoreEnvs n) ∧
    cN = { c0 with pc := if n % 2 == 0 then 8#32 else 16#32, gpioMask := mask } ∧
    shN = { sh0 with
      gpio :=
        let gDir := sh0.gpio.withDir (sh0.gpio.dir ||| mask)
        if n = 0 then gDir
        else gDir.withOut (gpioPulseExpectedOut sh0.gpio.out mask (n - 1)) } := by
  induction n with
  | zero =>
    have h0 := gpioPulse_step_core_pc0 cid c0 sh0 { quantum := false } him hnt hnp hpc
    let c1 : BioCoreState := { c0 with pc := 4#32, gpioMask := mask }
    have h0' : stepCore cid c0 sh0 { quantum := false } = (c1, sh0, .stepped) := by
      rw [h0.1, ha0]
    have h1 := gpioPulse_step_core_pc4 cid c1 sh0 { quantum := false } him hnt hnp rfl
    have h1' : stepCore cid c1 sh0 { quantum := false } =
        ({ c0 with pc := 8#32, gpioMask := mask },
         { sh0 with gpio := sh0.gpio.withDir (sh0.gpio.dir ||| mask) }, .stepped) := by
      rw [h1.1]; dsimp only [c1]; rw [ha0, bv32_and_self_top]
    rw [show gpioPulseCoreEnvs 0 = [{ quantum := false }, { quantum := false }] from rfl]
    have hPre0 : TraceStepPrecond cid c0 sh0 [{ quantum := false }, { quantum := false }] := by
      dsimp only [TraceStepPrecond]; rw [h0']; exact ⟨h0.2, h1.2, trivial⟩
    have hBio0 : bioCoreSteps cid c0 sh0 [{ quantum := false }, { quantum := false }] =
        ({ c0 with pc := 8#32, gpioMask := mask },
         { sh0 with gpio := sh0.gpio.withDir (sh0.gpio.dir ||| mask) }) := by
      dsimp only [bioCoreSteps]; rw [h0']; dsimp only; rw [h1']
    rw [hBio0]
    exact ⟨hPre0, rfl, rfl⟩
  | succ k ih =>
    rcases hStepK : bioCoreSteps cid c0 sh0 (gpioPulseCoreEnvs k) with ⟨cK, shK⟩
    rw [hStepK] at ih
    dsimp only at ih
    rcases ih with ⟨hPreK, hCK, hShK⟩
    have himK : gpioPulseImemLoaded (shK.imems.get cid) := by rw [hShK]; exact him
    have hnqrK : NoQuantaRdAt cid shK 28#32 := by
      have himsEq : shK.imems = sh0.imems := by rw [hShK]
      have hfltEq : shK.filter = sh0.filter := by rw [hShK]
      have hextEq : shK.extMem = sh0.extMem := by rw [hShK]
      unfold NoQuantaRdAt picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf bioReadWord32
        at hnqr28 ⊢
      rw [himsEq, hfltEq, hextEq]
      exact hnqr28
    have hntK : cK.trapped = false := by rw [hCK]; exact hnt
    have hnpK : cK.pendingWb = none := by rw [hCK]; exact hnp
    have ha0K : cK.regs.X10 = mask := by rw [hCK]; exact ha0
    have hgmK : cK.gpioMask = mask := by rw [hCK]
    rw [gpioPulseCoreEnvs_succ, bioCoreSteps_append, hStepK]
    dsimp only
    by_cases hev : k % 2 = 0
    · have hbev : (k % 2 == 0) = true := beq_iff_eq.mpr hev
      have hbodd : ((k + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hpcK : cK.pc = 8#32 := by rw [hCK, hbev]; rfl
      have h8 := gpioPulse_step_core_pc8 cid cK shK { quantum := false } himK hntK hnpK hpcK
      let g1 := (sh0.gpio.withDir (sh0.gpio.dir ||| mask)).withOut (sh0.gpio.out ||| mask)
      let sh1 : BioSharedState := { sh0 with gpio := g1 }
      have hSh1Eq :
          { shK with gpio := shK.gpio.withOut (shK.gpio.out ||| (cK.gpioMask &&& cK.regs.X10)) } =
            sh1 := by
        rw [hShK, hgmK, ha0K, bv32_and_self_top]
        cases k with
        | zero => simp only [↓reduceIte, gpio_withDir_out, g1, sh1]
        | succ m =>
          have hmOdd : (m % 2 == 0) = false := beq_false_of_ne (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpio_withOut_out,
            gpio_withOut_withOut, gpioPulseExpectedOut, hmOdd, Bool.false_eq_true,
            bv32_and_not_or_top, g1, sh1]
      have h8' : stepCore cid cK shK { quantum := false } =
          ({ cK with pc := 12#32 }, sh1, .stepped) := by rw [h8.1, hSh1Eq]
      have him1 : gpioPulseImemLoaded (sh1.imems.get cid) := him
      have h12 := gpioPulse_step_core_pc12 cid { cK with pc := 12#32 } sh1 { quantum := true }
        him1 hntK hnpK rfl
      have h12' := h12.2.1 rfl
      have hPreQ : TraceStepPrecond cid cK shK (gpioPulseQuantumEnvs k) := by
        dsimp only [gpioPulseQuantumEnvs]
        rw [hbev]; simp only [↓reduceIte, TraceStepPrecond, h8']
        exact ⟨h8.2, h12.2.2, trivial⟩
      have hStepsQ : bioCoreSteps cid cK shK (gpioPulseQuantumEnvs k) =
          ({ c0 with pc := 16#32, gpioMask := mask }, sh1) := by
        dsimp only [gpioPulseQuantumEnvs]
        rw [hbev]; simp only [↓reduceIte, bioCoreSteps, h8', h12']
        rw [hCK]
      rw [hStepsQ]
      refine ⟨traceStepPrecond_append cid c0 sh0 _ _ hPreK (by rw [hStepK]; exact hPreQ),
        by simp [hbodd], ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpioPulseExpectedOut, hbev,
        g1, sh1]
    · have hbev : (k % 2 == 0) = false := beq_false_of_ne hev
      have hbevn : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      have hpcK : cK.pc = 16#32 := by rw [hCK, hbev]; rfl
      have h16 := gpioPulse_step_core_pc16 cid cK shK { quantum := false } himK hntK hnpK hpcK
      let g1 := (sh0.gpio.withDir (sh0.gpio.dir ||| mask)).withOut (sh0.gpio.out &&& ~~~mask)
      let sh1 : BioSharedState := { sh0 with gpio := g1 }
      have hSh1Eq :
          { shK with gpio := shK.gpio.withOut (shK.gpio.out &&& ~~~(cK.gpioMask &&& ~~~0#32)) } =
            sh1 := by
        rw [hShK, hgmK, bv32_and_not_zero_top]
        cases k with
        | zero => exact absurd rfl hev
        | succ m =>
          have hmEv : (m % 2 == 0) = true := beq_iff_eq.mpr (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpio_withOut_out,
            gpio_withOut_withOut, gpioPulseExpectedOut, hmEv, bv32_or_and_not_top, g1, sh1]
      have h16' : stepCore cid cK shK { quantum := false } =
          ({ cK with pc := 20#32 }, sh1, .stepped) := by rw [h16.1, hSh1Eq]
      have him1 : gpioPulseImemLoaded (sh1.imems.get cid) := him
      have h20 := gpioPulse_step_core_pc20 cid { cK with pc := 20#32 } sh1 { quantum := true }
        him1 hntK hnpK rfl
      have h20' := h20.2.1 rfl
      have h24 := gpioPulse_step_core_pc24 cid { cK with pc := 24#32 } sh1 { quantum := false }
        him1 (by
          unfold NoQuantaRdAt picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf bioReadWord32
            at hnqr28 ⊢
          exact hnqr28)
        hntK hnpK rfl
      have hPreQ : TraceStepPrecond cid cK shK (gpioPulseQuantumEnvs k) := by
        dsimp only [gpioPulseQuantumEnvs]
        rw [hbev]; simp only [Bool.false_eq_true, ↓reduceIte, TraceStepPrecond, h16', h20']
        exact ⟨h16.2, h20.2.2, h24.2, trivial⟩
      have hStepsQ : bioCoreSteps cid cK shK (gpioPulseQuantumEnvs k) =
          ({ c0 with pc := 8#32, gpioMask := mask }, sh1) := by
        dsimp only [gpioPulseQuantumEnvs]
        rw [hbev]; simp only [Bool.false_eq_true, ↓reduceIte, bioCoreSteps, h16', h20', h24.1]
        rw [hCK]
      rw [hStepsQ]
      refine ⟨traceStepPrecond_append cid c0 sh0 _ _ hPreK (by rw [hStepK]; exact hPreQ),
        by simp [hbevn], ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpioPulseExpectedOut, hbev,
        Bool.false_eq_true, g1, sh1]

/-- **End-to-End Cycle-Accurate `qPicoRv32` Execution of `GpioPulseProg`
(`qPicoRv32_exec_gpioPulseProg`, `<= std3`):**
Composes `qPicoRv32_reset_and_run_refines` (1,202-FF silicon-exact Quartz core from hardware
reset `resetn = 0#1`) directly with `GpioPulseProg`:
for ANY core `cid`, ANY quantum count `n`, ANY symbolic pin mask `mask : BitVec 32` in unreset
register `a0`, and ANY initial `shared₀` holding `gpioPulseWords` with `NoQuantaRdAt` at `0x1C`:
1. Fabricated `qPicoRv32` executes `gpioPulseCoreEnvs n` from hardware reset into exact
   `CoreBoundaryRel`-related `(q', core', shared')`.
2. For EVERY quantum `q < n`, fabricated `qPicoRv32` reaches `(qQ, shQ)` with
   `shQ.gpio.out = gpioPulseExpectedOut shared₀.gpio.out mask q`, masked pins alternating
   HIGH/LOW (`if q % 2 == 0 then mask else 0#32`), and unmasked pins `~mask` strictly preserved.
3. Final `shared'.gpio.dir = shared₀.gpio.dir ||| mask`, `core'.gpioMask = mask`, zero trap,
   and all other BIO shared state (`imems`, `fifos`, `extMem`, `filter`, `eventBits`, `fifoEvents`,
   `irqCfg`) is completely framed. -/
theorem qPicoRv32_exec_gpioPulseProg (cid : CoreId) (q0 : PicoRv32State) (core0 : BioCoreState)
    (shared0 : BioSharedState) (startupEnv : BioCoreEnv) (rstInp : PicoRv32In)
    (mask : BitVec 32) (n : Nat)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (ha0 : core0.regs.X10 = mask)
    (him : gpioPulseImemLoaded (shared0.imems.get cid))
    (hnqr28 : NoQuantaRdAt cid shared0 28#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let coreRst := BioCoreState.reset core0
    let (core', shared') := bioCoreSteps cid coreRst shared0 (gpioPulseCoreEnvs n)
    (∃ (counts : List Nat) (q' : PicoRv32State),
      counts.length = (gpioPulseCoreEnvs n).length ∧
      (∀ c ∈ counts, c ≥ 1) ∧
      runPicoCoreTrace cid qRst shared0
        ((startupEnv, true) :: expandStepEnvs (gpioPulseCoreEnvs n) counts) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared') ∧
    (∀ q : Nat, q < n →
      let (coreQ, sharedQ) := bioCoreSteps cid coreRst shared0 (gpioPulseCoreEnvs (q + 1))
      ∃ (countsQ : List Nat) (qQ : PicoRv32State),
        countsQ.length = (gpioPulseCoreEnvs (q + 1)).length ∧
        (∀ c ∈ countsQ, c ≥ 1) ∧
        runPicoCoreTrace cid qRst shared0
          ((startupEnv, true) :: expandStepEnvs (gpioPulseCoreEnvs (q + 1)) countsQ) =
          (qQ, sharedQ) ∧
        CoreBoundaryRel cid qQ coreQ sharedQ ∧
        sharedQ.gpio.out = gpioPulseExpectedOut shared0.gpio.out mask q ∧
        (sharedQ.gpio.out &&& mask = if q % 2 == 0 then mask else 0#32) ∧
        (sharedQ.gpio.out &&& ~~~mask = shared0.gpio.out &&& ~~~mask)) ∧
    core'.gpioMask = mask ∧
    core'.trapped = false ∧
    shared'.gpio.dir = shared0.gpio.dir ||| mask ∧
    shared'.imems = shared0.imems ∧
    shared'.fifos = shared0.fifos ∧
    shared'.extMem = shared0.extMem ∧
    shared'.filter = shared0.filter ∧
    shared'.eventBits = shared0.eventBits ∧
    shared'.fifoEvents = shared0.fifoEvents ∧
    shared'.irqCfg = shared0.irqCfg := by
  have hnqrPc0 : NoQuantaRdAt cid shared0 0#32 :=
    noQuantaRdAt_of_local_word cid shared0 0 _ (by omega) (him 0 (by decide))
      (by decide) (by decide)
  have ha0Rst : (BioCoreState.reset core0).regs.X10 = mask := ha0
  have hInvN := gpioPulse_core_loop_inv cid (BioCoreState.reset core0) shared0 mask n him hnqr28
    rfl rfl rfl ha0Rst
  dsimp only at hInvN ⊢
  obtain ⟨hPreN, hCN, hShN⟩ := hInvN
  have hRefN := qPicoRv32_reset_and_run_refines cid q0 core0 shared0 startupEnv rstInp
    (gpioPulseCoreEnvs n) hregs0 hnqr0Dec hrst hnqrPc0 hPreN
  have hdirN : (bioCoreSteps cid (BioCoreState.reset core0) shared0
      (gpioPulseCoreEnvs n)).2.gpio.dir = shared0.gpio.dir ||| mask := by
    rw [hShN]
    cases n with
    | zero => exact gpio_withDir_dir _ _
    | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte, gpio_withOut_dir, gpio_withDir_dir]
  refine ⟨hRefN, ?_, by rw [hCN], by rw [hCN]; rfl, hdirN, by rw [hShN], by rw [hShN],
    by rw [hShN], by rw [hShN], by rw [hShN], by rw [hShN], by rw [hShN]⟩
  intro q _
  have hInvQ := gpioPulse_core_loop_inv cid (BioCoreState.reset core0) shared0 mask (q + 1)
    him hnqr28 rfl rfl rfl ha0Rst
  dsimp only at hInvQ
  obtain ⟨hPreQ, _, hShQ⟩ := hInvQ
  obtain ⟨countsQ, qQ, hlenQ, hposQ, hrunQ, hrelQ⟩ :=
    qPicoRv32_reset_and_run_refines cid q0 core0 shared0 startupEnv rstInp
      (gpioPulseCoreEnvs (q + 1)) hregs0 hnqr0Dec hrst hnqrPc0 hPreQ
  have houtQ : (bioCoreSteps cid (BioCoreState.reset core0) shared0
      (gpioPulseCoreEnvs (q + 1))).2.gpio.out =
      gpioPulseExpectedOut shared0.gpio.out mask q := by
    rw [hShQ]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpio_withOut_out]
  refine ⟨countsQ, qQ, hlenQ, hposQ, hrunQ, hrelQ, houtQ, ?_, ?_⟩
  · rw [houtQ]; unfold gpioPulseExpectedOut
    cases (q % 2 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact bv32_and_not_and_self_top _ _
    · simp only [↓reduceIte]; exact bv32_or_and_self_top _ _
  · rw [houtQ]; unfold gpioPulseExpectedOut
    cases (q % 2 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact bv32_and_not_and_not_top _ _
    · simp only [↓reduceIte]; exact bv32_or_and_not_top _ _

private theorem runPicoCore_freeze (cid : CoreId) (q : PicoRv32State) (sh : BioSharedState)
    (env : BioCoreEnv) (hfrz : stepPicoCore cid q sh env true = (q, sh)) :
    ∀ t : Nat, runPicoCore cid q sh env t = (q, sh)
  | 0 => rfl
  | t + 1 => by simp only [runPicoCore, hfrz]; exact runPicoCore_freeze cid q sh env hfrz t

private theorem runPicoCore_shared_traj_add (cid : CoreId) (q q1 : PicoRv32State)
    (sh : BioSharedState) (env : BioCoreEnv) (k1 : Nat)
    (hpre : ∀ t ≤ k1, (runPicoCore cid q sh env t).2 = sh)
    (hat : runPicoCore cid q sh env k1 = (q1, sh))
    (hpost : ∀ t : Nat, (runPicoCore cid q1 sh env t).2 = sh) :
    ∀ t : Nat, (runPicoCore cid q sh env t).2 = sh := by
  intro t
  by_cases hle : t ≤ k1
  · exact hpre t hle
  · have hEq : t = k1 + (t - k1) := by omega
    rw [hEq, runPicoCore_add, hat]
    exact hpost (t - k1)

private theorem fetchWait_to_ready_traj (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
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
      (∀ t ≤ k, (runPicoCore cid q shared env t).2 = shared) ∧
      runPicoCore cid q shared env k = (q', shared) ∧
      CleanBoundary cid q' core shared ∧
      (q'.core.exec.cpu_state = cpuStateLdRs1 ∨
        (q'.core.exec.cpu_state = cpuStateFetch ∧ q'.core.exec.latched_branch = 1#1)) := by
  suffices h : ∀ bound : Nat, ∀ q : PicoRv32State,
      fetchRank q.core.mem q.core.dec ≤ bound →
      RegsAndMulInv q core → q.core.exec.cpu_state = cpuStateFetch →
      q.core.exec.latched_store = 0#1 → q.core.exec.latched_branch = 0#1 →
      q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 →
      FetchMemInv cid shared (core.pc &&& ~~~1#32) q.core.mem q.core.dec q.core.exec.pcpi_insn →
      FetchNoQuantaRd q.core.dec →
      ∃ k : Nat, ∃ q' : PicoRv32State,
        0 < k ∧
        (∀ t ≤ k, (runPicoCore cid q shared env t).2 = shared) ∧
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
    · refine ⟨1, _, by decide, fun t ht => ?_, by rw [runPicoCore_one, hstep1], hcb, hstate⟩
      match t, ht with
      | 0, _ => rfl
      | 1, _ => simp only [runPicoCore, hstep1]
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
    · obtain ⟨k, q'', hk, htraj, hrun, hcb'', hst''⟩ :=
        ih _ (by omega) hrm' hcs' hls' hlb' hnpc' hfmi' hnqr'
      refine ⟨k + 1, q'', by omega, fun t ht => ?_, ?_, hcb'', hst''⟩
      · cases t with
        | zero => rfl
        | succ s => simp only [runPicoCore, hstep1]; exact htraj s (by omega)
      · simp only [runPicoCore, hstep1]; exact hrun
    · refine ⟨1, _, by decide, fun t ht => ?_, by rw [runPicoCore_one, hstep1], hcb, hstate⟩
      match t, ht with
      | 0, _ => rfl
      | 1, _ => simp only [runPicoCore, hstep1]

private theorem readyClean_waitQuantum_shared_const (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv)
    (hcb : CleanBoundary cid q core shared)
    (hnotW : q.core.exec.cpu_state = cpuStateLdRs1 ∨
      (q.core.exec.cpu_state = cpuStateFetch ∧
        (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)))
    (hw : picoLatchedWord cid shared (core.pc &&& ~~~1#32) = 0x0000_0A13#32)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + 4#32))
    (hq : env.quantum = false) :
    ∀ t : Nat, (runPicoCore cid q shared env t).2 = shared := by
  have hblk : checkWriteBlock shared env .x20 = some .quantum := by
    simp [checkWriteBlock, hq]
  cases hcb with
  | fetchWait _ hcs hst hbr _ _ _ =>
    rcases hnotW with h1 | ⟨_, h1 | h1⟩
    · rw [hcs] at h1; exact absurd h1 (by decide)
    · rw [hst] at h1; exact absurd h1 (by decide)
    · rw [hbr] at h1; exact absurd h1 (by decide)
  | readyJal _ _ _ _ hdec' hop _ =>
    rw [hdec] at hdec'; cases hdec'; cases hop
  | stalledPureWb _ hcs hnqr hdec' _ _ hrdEq _ _ hwb =>
    rw [hdec] at hdec'; cases hdec'; cases hrdEq
    have hfrz := fetchWb_blocked_freeze cid q shared env true .x20 _ _ hcs hnqr hwb hblk
    intro t; rw [runPicoCore_freeze cid q shared env hfrz t]
  | readyLdRs1 hrm hcs hst _ hbr hpc hnpc hrd _ hnoj hs2 _ hmst hmval hpr hri hmrd hmwr
      hsec hlmv hdt hphw =>
    let d0 : DecodedBioInstr :=
      ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩
    have hdecW : bioDecode ((picoLatchedWord cid shared (core.pc &&& ~~~1#32)).extractLsb' 0 16)
        (picoLatchedWord cid shared (core.pc &&& ~~~1#32)) = some d0 := by
      rw [bioDecode_picoLatchedWord]; exact hdec
    have hcrb : checkReadBlock core shared env d0 = none := by
      simp [d0, checkReadBlock, firstEmptyFifo, bioQuantaRd, bioFifoRdMask, bioEventRd,
        show (Reg.x0 == Reg.x20) = false from rfl, show (Reg.x0 == Reg.x30) = false from rfl]
    have ⟨q1, hstep1, hrm1, hcs1, hbr1, _, _, hnpc1, hrd1, _, _, hall1, hdt1, hnqr1, hpa1, _⟩ :=
      ldRs1_step_to_exec_prefetch cid q core shared env hrm hcs hst hbr hpc hnpc hrd hnoj hs2
        hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec (by decide) hcrb
        (by rw [hw]; decide) (by rw [hw]; decide) (by rw [hw]; decide) (by rw [hw]; decide)
    have hsh1 : popMaskedFifos shared (bioFifoRdMask d0) = shared := by
      simp [d0, bioFifoRdMask, popMaskedFifos_zero]
    rw [hsh1] at hstep1 hpa1
    have hnotBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
      rw [hall1.2.2.2.2.2.2.2.2.2.2, hw]; decide
    have hnotJalr1 : q1.core.dec.flow.instr_jalr = 0#1 := by
      rw [hall1.2.2.2.2.2.2.1, hw]; decide
    have hrd20 : q1.core.exec.latched_rd = Reg.x20.toBitVec5 := by
      rw [hrd1, hw]; decide
    have hevenNext : ((core.pc &&& ~~~1#32) + 4#32).getLsbD 0 = false := by
      have h0 : ((core.pc &&& ~~~1#32) : BitVec 32).getLsbD 0 = false :=
        bv32_mask_even_lsb0 core.pc
      have h4 : (4#32 : BitVec 32).getLsbD 0 = false := rfl
      have hlsb : ∀ a b : BitVec 32, a.getLsbD 0 = false → b.getLsbD 0 = false →
          (a + b).getLsbD 0 = false := by
        intro a b ha hb
        simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_zero, decide_eq_false_iff_not]
          at ha hb ⊢
        omega
      exact hlsb _ _ h0 h4
    have ⟨q2, hstep2, _, hcs2, _, hnqr2, hwb2⟩ :=
      exec_alu_step_to_fetchWb_any_mr cid q1 core shared env true ((core.pc &&& ~~~1#32) + 4#32)
        .x20 hevenNext hrm1 hcs1 hbr1 hnpc1 hrd20 hnotBr1 hnotJalr1 hdt1 hnqr1 hpa1 hnqrNext
    have hfrz := fetchWb_blocked_freeze cid q2 shared env true .x20 _ _ hcs2 hnqr2 hwb2 hblk
    intro t
    cases t with
    | zero => rfl
    | succ t1 =>
      simp only [runPicoCore, hstep1]
      cases t1 with
      | zero => rfl
      | succ t2 =>
        simp only [runPicoCore, hstep2]
        rw [runPicoCore_freeze cid q2 shared env hfrz t2]

/-- **Quantum-Barrier Blocking on Fabricated `qPicoRv32` with Full Trajectory Exclusion
(`qPicoRv32_gpioPulse_blocks_without_quantum`):**
At either `mv x20, zero` barrier (`pc = 12#32` or `pc = 20#32`), while `env.quantum = false`:
1. Every architectural prefix `j ≤ m` leaves `(core, shared)` completely unchanged.
2. **Every hardware cycle `t : Nat` forever** on fabricated `qPicoRv32` leaves `shared` completely
   untouched (`∀ t : Nat, (runPicoCore cid q shared env t).2 = shared`).
3. There exists `K ≥ m` reaching a `CoreBoundaryRel`-related `q'` at `(core, shared)`. -/
theorem qPicoRv32_gpioPulse_blocks_without_quantum (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv) (m : Nat)
    (hrel : CoreBoundaryRel cid q core shared)
    (him : gpioPulseImemLoaded (shared.imems.get cid))
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = 12#32 ∨ core.pc = 20#32)
    (hq : env.quantum = false) :
    bioCoreSteps cid core shared (List.replicate m env) = (core, shared) ∧
    (∀ j ≤ m, bioCoreSteps cid core shared (List.replicate j env) = (core, shared)) ∧
    (∀ t : Nat, (runPicoCore cid q shared env t).2 = shared) ∧
    ∃ K ≥ m, ∃ q', runPicoCore cid q shared env K = (q', shared) ∧
      CoreBoundaryRel cid q' core shared := by
  have h1 : stepCore cid core shared env = (core, shared, .blocked .quantum) ∧
      StepPrecond cid core shared env := by
    rcases hpc with h12 | h20
    · have h := gpioPulse_step_core_pc12 cid core shared env him hnt hnp h12
      exact ⟨h.1 hq, h.2.2⟩
    · have h := gpioPulse_step_core_pc20 cid core shared env him hnt hnp h20
      exact ⟨h.1 hq, h.2.2⟩
  have hStepsAll : ∀ j : Nat,
      bioCoreSteps cid core shared (List.replicate j env) = (core, shared) ∧
      TraceStepPrecond cid core shared (List.replicate j env) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, trivial⟩
    | succ k ih =>
      simp only [List.replicate_succ, bioCoreSteps, TraceStepPrecond, h1.1]
      exact ⟨ih.1, h1.2, ih.2⟩
  have hWordDec :
      picoLatchedWord cid shared (core.pc &&& ~~~1#32) = 0x0000_0A13#32 ∧
      bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
        (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ ∧
      NoQuantaRdAt cid shared (core.pc &&& ~~~1#32) ∧
      NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + 4#32) := by
    rcases hpc with h12 | h20
    · rw [h12]
      have hmask : (12#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 3) := by decide
      have hnext : BitVec.ofNat 32 (4 * 3) + 4#32 = BitVec.ofNat 32 (4 * 4) := by decide
      rw [hmask, hnext]
      have hw3 := picoLatchedWord_of_local_word cid shared 3 _ (by omega) (him 3 (by decide))
      have hw3' : picoLatchedWord cid shared (BitVec.ofNat 32 (4 * 3)) = 0x0000_0A13#32 := hw3
      refine ⟨hw3', ?_,
        noQuantaRdAt_of_local_word cid shared 3 _ (by omega) (him 3 (by decide)) (by decide)
          (by decide),
        noQuantaRdAt_of_local_word cid shared 4 _ (by omega) (him 4 (by decide)) (by decide)
          (by decide)⟩
      rw [← bioDecode_picoLatchedWord, hw3']; rfl
    · rw [h20]
      have hmask : (20#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 5) := by decide
      have hnext : BitVec.ofNat 32 (4 * 5) + 4#32 = BitVec.ofNat 32 (4 * 6) := by decide
      rw [hmask, hnext]
      have hw5 := picoLatchedWord_of_local_word cid shared 5 _ (by omega) (him 5 (by decide))
      have hw5' : picoLatchedWord cid shared (BitVec.ofNat 32 (4 * 5)) = 0x0000_0A13#32 := hw5
      refine ⟨hw5', ?_,
        noQuantaRdAt_of_local_word cid shared 5 _ (by omega) (him 5 (by decide)) (by decide)
          (by decide),
        noQuantaRdAt_of_local_word cid shared 6 _ (by omega) (him 6 (by decide)) (by decide)
          (by decide)⟩
      rw [← bioDecode_picoLatchedWord, hw5']; rfl
  have hTraj : ∀ t : Nat, (runPicoCore cid q shared env t).2 = shared := by
    cases hrel with
    | trapped htr => rw [hnt] at htr; cases htr
    | pendingWb _ hpw => rw [hnp] at hpw; cases hpw
    | clean _ _ hcb =>
      cases hcb with
      | fetchWait hrm hcs hst hbr hnpc hfmi hnqr =>
        obtain ⟨k1, q1, _, hpre, hat, hcb1, hst1⟩ :=
          fetchWait_to_ready_traj cid q core shared env hrm hcs hst hbr hnpc hfmi hnqr
            hWordDec.2.2.1
        have hnotW : q1.core.exec.cpu_state = cpuStateLdRs1 ∨
            (q1.core.exec.cpu_state = cpuStateFetch ∧
              (q1.core.exec.latched_store = 1#1 ∨ q1.core.exec.latched_branch = 1#1)) := by
          rcases hst1 with h1' | ⟨h1', h2'⟩
          · exact Or.inl h1'
          · exact Or.inr ⟨h1', Or.inr h2'⟩
        exact runPicoCore_shared_traj_add cid q q1 shared env k1 hpre hat
          (readyClean_waitQuantum_shared_const cid q1 core shared env hcb1 hnotW
            hWordDec.1 hWordDec.2.1 hWordDec.2.2.2 hq)
      | readyLdRs1 hrm hcs hst hsa hbr hpc' hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd
          hmwr hsec hlmv hdt hphw =>
        exact readyClean_waitQuantum_shared_const cid q core shared env
          (.readyLdRs1 hrm hcs hst hsa hbr hpc' hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd
            hmwr hsec hlmv hdt hphw)
          (Or.inl hcs) hWordDec.1 hWordDec.2.1 hWordDec.2.2.2 hq
      | readyJal hrm hcs hbr hnqr hdec' hop hwb =>
        exact readyClean_waitQuantum_shared_const cid q core shared env
          (.readyJal hrm hcs hbr hnqr hdec' hop hwb) (Or.inr ⟨hcs, Or.inr hbr⟩)
          hWordDec.1 hWordDec.2.1 hWordDec.2.2.2 hq
      | stalledPureWb hrm hcs hnqr hdec' href hpure hrdEq hdp hnpc hwb =>
        have hnotW : q.core.exec.cpu_state = cpuStateLdRs1 ∨
            (q.core.exec.cpu_state = cpuStateFetch ∧
              (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)) := by
          cases hwb with
          | normal hst _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inl hst⟩
          | jal _ hbr _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inr hbr⟩
          | jalr hst _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inl hst⟩
        exact readyClean_waitQuantum_shared_const cid q core shared env
          (.stalledPureWb hrm hcs hnqr hdec' href hpure hrdEq hdp hnpc hwb) hnotW
          hWordDec.1 hWordDec.2.1 hWordDec.2.2.2 hq
  have hRef := qPicoRv32_refines_bioCoreSteps_constEnv cid q core shared env m hrel (hStepsAll m).2
  rw [(hStepsAll m).1] at hRef
  exact ⟨(hStepsAll m).1, fun j _ => (hStepsAll j).1, hTraj, hRef⟩

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_exec_gpioPulseProg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_gpioPulseProg

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_gpioPulse_blocks_without_quantum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_gpioPulse_blocks_without_quantum

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
