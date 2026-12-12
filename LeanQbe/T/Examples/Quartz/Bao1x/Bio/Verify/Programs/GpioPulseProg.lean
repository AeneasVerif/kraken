/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Parser

/-!
# Layer L5: Parameterized Quantum-Timed GPIO Square-Wave Firmware (`Programs.GpioPulseProg`)

Verifies an errata-free BIO firmware program that configures a symbolic pin mask (`x26`),
enables output direction on those pins (`x24`), and generates a hardware-quantum-paced
square wave alternating `x22` (masked set) and `x23` (masked clear-on-0) synchronized to
`x20` (`wait_quantum()`).

Main symbolic theorems (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`):
- `gpioPulseProg_wellFormed`: assembled program passes both `checkBioWords` (Tier 2, zero
  E1–E9 errata) and `checkBioRefinableWords` (Tier 1 hardware-refinement precondition).
- `gpioPulseProg_blocks_without_quantum`: at both HIGH and LOW quantum barriers, arbitrary
  sequences of non-quantum `coreStep` events block with `.blocked .quantum` and leave the
  entire `BioSystem` unchanged (enforcing strictly 1 toggle per quantum).
- `gpioPulseProg_n_quanta_spec`: for arbitrary `n : Nat`, arbitrary core `cid`, arbitrary
  pin `mask : BitVec 32`, and arbitrary unrelated GPIO pins, FIFOs, events, external memory,
  filter config, and other cores' state, proves the exact pin-output trace across all `n`
  quantum ticks (both unsnapped and quantum-snapped `padOut`) plus full framing of `~mask`
  and all other BIO state.
- `gpioPulseProg_nonvacuous_witness`: concrete end-to-end witness instantiating the spec.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

open Kraken.RISCV
open Kraken.RISCV.Parser
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Firmware Program & Static Errata-Freedom -/

/-- Canonical BIO quantum-timed square-wave firmware parameterized by pin mask in `a0`:
- `0x00`: `mv x26, a0`   — latch per-core `gpio_mask := mask`
- `0x04`: `mv x24, a0`   — enable output direction on masked pins (`gpio.dir |= mask`)
- `0x08`: `mv x22, a0`   — drive masked pins HIGH (`gpio.out |= mask`)
- `0x0C`: `mv x20, zero` — wait for 1 quantum tick (holds HIGH)
- `0x10`: `mv x23, zero` — drive masked pins LOW via clear-on-0 (`gpio.out &= ~mask`)
- `0x14`: `mv x20, zero` — wait for 1 quantum tick (holds LOW)
- `0x18`: `j  loop`      — jump back to `0x08` (`JAL x0, -16`). -/
@[expose] def gpioPulseProg : Kraken.RISCV.Program := ⸨prog|
  mv  x26, a0
  mv  x24, a0
loop:
  mv  x22, a0
  mv  x20, zero
  mv  x23, zero
  mv  x20, zero
  j   loop
⸩

/-- Assembled 32-bit machine words for `gpioPulseProg` starting at `0x00`. -/
@[expose] def gpioPulseWords : List (BitVec 32) := bioAssembleWords! gpioPulseProg

/-- Expected GPIO output word on quantum index `q` (`0`-indexed):
even quanta drive masked pins HIGH (`out₀ ||| mask`); odd quanta drive them LOW
(`out₀ &&& ~~~mask`), preserving all unmasked pins `~mask`. -/
@[expose] def gpioPulseExpectedOut (out₀ mask : BitVec 32) (q : Nat) : BitVec 32 :=
  if q % 2 == 0 then out₀ ||| mask else out₀ &&& ~~~mask

/-- Predicate asserting that core instruction memory `im` holds `gpioPulseWords` at `0..6`. -/
@[expose] def gpioPulseImemLoaded (im : Imem) : Prop :=
  ∀ (i : Nat) (h : i < gpioPulseWords.length),
    im.readWord (BitVec.ofNat 10 i) = gpioPulseWords[i]

/-- Any initial instruction memory loaded with `gpioPulseWords` at word `0` satisfies
`gpioPulseImemLoaded`. -/
theorem gpioPulseImemLoaded_loadWords (im : Imem) :
    gpioPulseImemLoaded (im.loadWords 0#10 gpioPulseWords) := by
  intro i hi
  have hlen : gpioPulseWords.length = 7 := rfl
  rw [hlen] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-- **Static Well-Formedness (`gpioPulseProg_wellFormed`):**
`gpioPulseProg` assembles cleanly into 7 words with zero E1–E9 silicon errata
(`checkBioWords = true` and `checkBioRefinableWords = true`). -/
theorem gpioPulseProg_wellFormed :
    (bioAssembleWords gpioPulseProg).isSome = true ∧
    gpioPulseWords.length = 7 ∧
    checkBioWords gpioPulseWords = true ∧
    checkBioRefinableWords gpioPulseWords = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. BitVec Mask-Isolation Algebra & Local Step Helpers -/

private theorem bv_or_and_not (a m : BitVec 32) : (a ||| m) &&& ~~~m = a &&& ~~~m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv_and_not_or (a m : BitVec 32) : (a &&& ~~~m) ||| m = a ||| m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv_and_not_and_not (a m : BitVec 32) : (a &&& ~~~m) &&& ~~~m = a &&& ~~~m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv_or_and_self (a m : BitVec 32) : (a ||| m) &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv_and_not_and_self (a m : BitVec 32) : (a &&& ~~~m) &&& m = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv_and_self (m : BitVec 32) : m &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and]; cases m.getLsbD i <;> rfl

private theorem bv_and_not_zero (m : BitVec 32) : m &&& ~~~(0#32) = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.not_false, Bool.and_true]

private theorem gpioPulseExpectedOut_unmasked (out₀ mask : BitVec 32) (q : Nat) :
    gpioPulseExpectedOut out₀ mask q &&& ~~~mask = out₀ &&& ~~~mask := by
  unfold gpioPulseExpectedOut
  cases h : (q % 2 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_and_not_and_not out₀ mask
  · simp only [↓reduceIte]; exact bv_or_and_not out₀ mask

private theorem gpioPulseExpectedOut_masked (out₀ mask : BitVec 32) (q : Nat) :
    gpioPulseExpectedOut out₀ mask q &&& mask = if q % 2 == 0 then mask else 0#32 := by
  unfold gpioPulseExpectedOut
  cases h : (q % 2 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_and_not_and_self out₀ mask
  · simp only [↓reduceIte]; exact bv_or_and_self out₀ mask

private theorem singleBit4_getLsbD (cid j : CoreId) :
    (1#4 <<< cid.val).getLsbD j.val = decide (j = cid) := by
  rcases cid with ⟨ni, hi⟩; rcases j with ⟨nj, hj⟩
  match ni, hi, nj, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
    simp only [Fin.mk.injEq]; rfl

private theorem vec4_set_get_self {α : Type} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem runTrace_cons (s : BioSystem) (ev : BioEvent) (evs : List BioEvent) :
    runTrace s (ev :: evs) = runTrace (stepSystem s ev).1 evs := rfl

private theorem runTrace_append (s : BioSystem) (evs₁ evs₂ : List BioEvent) :
    runTrace s (evs₁ ++ evs₂) = runTrace (runTrace s evs₁) evs₂ :=
  List.foldl_append

private theorem bioSystemSteps_of_runTrace (s : BioSystem) (evs : List BioEvent) :
    BioSystemSteps evs s (runTrace s evs) := by
  induction evs generalizing s with
  | nil => exact .nil s
  | cons ev rest ih => exact .cons rfl (ih (stepSystem s ev).1)

private theorem stepCoreCleanOp_jal_x0 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (ofs : Int64) (sz : Nat) :
    let pc32 := core.pc &&& ~~~1#32
    let tgt32 := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.JAL .x0 (.int64 ofs)) sz =
      ({ core with pc := tgt32 }, shared, .stepped) := by
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock core shared (.JAL .x0 (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; rfl
  have hmask : archFifoRdMask (.JAL .x0 (.int64 ofs)) = 0#4 := rfl
  have hrd : opArchRd (.JAL .x0 (.int64 ofs)) = none := rfl
  rw [hrb, hmask, show popMaskedFifos shared 0#4 = shared from rfl, hrd]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget,
    MachineData.setReg, evalBioEffects]
  have hadd :
      (Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64) + ofs).toBitVec.setWidth 32 =
        (core.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have hlo : ∀ (x y : BitVec 64), (x + y).setWidth 32 = x.setWidth 32 + y.setWidth 32 := by
      intro x y; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
      have hdiv : (2 ^ 32 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 32, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod]
    have hsw := congrArg (fun z => z.getLsbD i)
      (hlo ((core.pc &&& ~~~1#32).setWidth 64) ofs.toBitVec)
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at hsw
    rw [hsw]
    have hsw2 : ((core.pc &&& ~~~1#32).setWidth 64).setWidth 32 = core.pc &&& ~~~1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
    rw [hsw2]
  have hpc :
      (Int64.ofBitVec ((((Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64) +
        ofs).toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 := by
    rw [hadd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

/-! ## 3. Per-Instruction Stepping Lemmas for `gpioPulseProg` -/

private theorem bv32_append_halves (w : BitVec 32) :
    w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h16 : i < 16
  · simp only [h16, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
      Nat.zero_add, ↓reduceIte]
  · have hsub : 16 + (i - 16) = i := by omega
    simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb',
      show i - 16 < 16 by omega, decide_true, Bool.true_and, hsub]

private theorem gpioPulse_fetch_word {cid : CoreId} {shared : BioSharedState}
    (him : gpioPulseImemLoaded (shared.imems.get cid))
    (idx : Nat) (hidx : idx < 7)
    (pc : BitVec 32) (hpc : pc = BitVec.ofNat 32 (4 * idx)) :
    bioFetchHalf cid shared (pc &&& ~~~1#32) = (gpioPulseWords[idx]'(hidx)).extractLsb' 0 16 ∧
    bioFetchWord32 cid shared (pc &&& ~~~1#32) = gpioPulseWords[idx]'(hidx) := by
  subst hpc
  have hw : (shared.imems.get cid).readWord (BitVec.ofNat 10 idx) = gpioPulseWords[idx]'(hidx) :=
    him idx hidx
  have hpc_even : BitVec.ofNat 32 (4 * idx) &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) := by
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  have hlt0 : (BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]; omega
  have hlt2 : (BitVec.ofNat 32 (4 * idx) + 2#32).toNat < 0x1000 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hidx0 : (BitVec.ofNat 32 (4 * idx)).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  have hidx2 : (BitVec.ofNat 32 (4 * idx) + 2#32).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  have hb0 : (BitVec.ofNat 32 (4 * idx)).getLsbD 1 = false := by
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  have hb2 : (BitVec.ofNat 32 (4 * idx) + 2#32).getLsbD 1 = true := by
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  have hr0 : bioReadWord32 cid shared (BitVec.ofNat 32 (4 * idx)) = gpioPulseWords[idx]'(hidx) := by
    unfold bioReadWord32
    rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt0, hidx0]
    exact hw
  have hr2 : bioReadWord32 cid shared (BitVec.ofNat 32 (4 * idx) + 2#32) =
      gpioPulseWords[idx]'(hidx) := by
    unfold bioReadWord32
    rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt2, hidx2]
    exact hw
  rw [hpc_even]
  unfold bioFetchHalf bioFetchWord32 bioReadHalf
  rw [hb0, hb2, hr0, hr2]
  dsimp only
  exact ⟨rfl, bv32_append_halves _⟩

private theorem gpioPulse_step_pc0 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    stepCore cid c sh env =
      ({ c with pc := 4#32, gpioMask := c.regs.X10 }, sh, .stepped) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 0 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x26 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x26⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x26 .a0 4 (by decide) rfl (by decide)]
  simp only [hpc]; rfl

private theorem gpioPulse_step_pc4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore cid c sh env =
      ({ c with pc := 8#32 },
       { sh with gpio := sh.gpio.withDir (sh.gpio.dir ||| (c.gpioMask &&& c.regs.X10)) },
       .stepped) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 1 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x24 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x24⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x24 .a0 4 (by decide) rfl (by decide)]
  simp only [hpc]; rfl

private theorem gpioPulse_step_pc8 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32) :
    stepCore cid c sh env =
      ({ c with pc := 12#32 },
       { sh with gpio := sh.gpio.withOut (sh.gpio.out ||| (c.gpioMask &&& c.regs.X10)) },
       .stepped) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 2 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x22 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x22⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x22 .a0 4 (by decide) rfl (by decide)]
  simp only [hpc]; rfl

private theorem gpioPulse_step_pc12_block (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32)
    (hq : env.quantum = false) :
    stepCore cid c sh env = (c, sh, .blocked .quantum) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 3 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  exact stepCoreCleanOp_waitQuantum_block cid c sh env 4 hq

private theorem gpioPulse_step_pc12_release (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32)
    (hq : env.quantum = true) :
    stepCore cid c sh env = ({ c with pc := 16#32 }, sh, .stepped) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 3 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  rw [stepCoreCleanOp_waitQuantum_release cid c sh env 4 hq]
  simp only [hpc]; rfl

private theorem gpioPulse_step_pc16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32) :
    stepCore cid c sh env =
      ({ c with pc := 20#32 },
       { sh with gpio := sh.gpio.withOut (sh.gpio.out &&& ~~~(c.gpioMask &&& ~~~0#32)) },
       .stepped) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 4 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x23 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x23⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x23 .x0 4 (by decide) rfl (by decide)]
  simp only [hpc]; rfl

private theorem gpioPulse_step_pc20_block (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32)
    (hq : env.quantum = false) :
    stepCore cid c sh env = (c, sh, .blocked .quantum) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 5 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  exact stepCoreCleanOp_waitQuantum_block cid c sh env 4 hq

private theorem gpioPulse_step_pc20_release (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32)
    (hq : env.quantum = true) :
    stepCore cid c sh env = ({ c with pc := 24#32 }, sh, .stepped) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 5 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  rw [stepCoreCleanOp_waitQuantum_release cid c sh env 4 hq]
  simp only [hpc]; rfl

private theorem gpioPulse_step_pc24 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 24#32) :
    stepCore cid c sh env = ({ c with pc := 8#32 }, sh, .stepped) := by
  have ⟨hfh, hfw⟩ := gpioPulse_fetch_word him 6 (by omega) c.pc hpc
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.JAL .x0 (.int64 (-16))⟩, 4, .x31, .x17, false, false, none⟩ := by
    rw [hfh, hfw]; rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec rfl]
  rw [stepCoreCleanOp_jal_x0 cid c sh env (-16) 4]
  simp only [hpc]; rfl

/-! ## 4. Quantum-Barrier Blocking & Single-Core Quantum-Tick Release -/

private theorem releaseQuantumCore_ne (sys : BioSystem) (cid j : CoreId)
    (clkCounts : Vec4 (BitVec 30)) (hne : j ≠ cid) :
    releaseQuantumCore sys (1#4 <<< cid.val) clkCounts j = sys := by
  unfold releaseQuantumCore
  rw [singleBit4_getLsbD cid j, decide_eq_false hne]
  rfl

private theorem stepSystem_quantumTick_single (sys : BioSystem) (cid : CoreId)
    (clkCounts : Vec4 (BitVec 30)) (c' : BioCoreState) (sh' : BioSharedState)
    (hen : sys.coreEnabled.get cid = true)
    (hwait : isWaitingQuantum cid (sys.cores.get cid)
               { sys.shared with
                 gpio := updateGpioSnap sys.shared.gpio (1#4 <<< cid.val) } = true)
    (hrel : stepCore cid (sys.cores.get cid)
              { sys.shared with
                gpio := updateGpioSnap sys.shared.gpio (1#4 <<< cid.val) }
              { quantum := true, clkCount := clkCounts.get cid } = (c', sh', .stepped)) :
    (stepSystem sys (.quantumTick (1#4 <<< cid.val) clkCounts)).1 =
      { sys with
        cores := sys.cores.set cid c'
        quantumEpoch := sys.quantumEpoch.set cid (sys.quantumEpoch.get cid + 1)
        shared := sh' } := by
  have hhit : releaseQuantumCore
      { sys with shared := { sys.shared with
          gpio := updateGpioSnap sys.shared.gpio (1#4 <<< cid.val) } }
      (1#4 <<< cid.val) clkCounts cid =
      { sys with
        cores := sys.cores.set cid c'
        quantumEpoch := sys.quantumEpoch.set cid (sys.quantumEpoch.get cid + 1)
        shared := sh' } := by
    unfold releaseQuantumCore
    rw [singleBit4_getLsbD cid cid, decide_eq_true rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hen, hwait, hrel]
  dsimp only at hhit
  unfold stepSystem; dsimp only
  have hfin : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
    rcases cid with ⟨ni, hi⟩
    match ni, hi with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  rcases hfin with rfl | rfl | rfl | rfl
  · change releaseQuantumCore
      (releaseQuantumCore
        (releaseQuantumCore
          (releaseQuantumCore _ (1#4 <<< (0 : CoreId).val) clkCounts 0)
          (1#4 <<< (0 : CoreId).val) clkCounts 1)
        (1#4 <<< (0 : CoreId).val) clkCounts 2)
      (1#4 <<< (0 : CoreId).val) clkCounts 3 = _
    rw [hhit, releaseQuantumCore_ne _ 0 1 _ (by decide),
      releaseQuantumCore_ne _ 0 2 _ (by decide), releaseQuantumCore_ne _ 0 3 _ (by decide)]
  · change releaseQuantumCore
      (releaseQuantumCore
        (releaseQuantumCore
          (releaseQuantumCore _ (1#4 <<< (1 : CoreId).val) clkCounts 0)
          (1#4 <<< (1 : CoreId).val) clkCounts 1)
        (1#4 <<< (1 : CoreId).val) clkCounts 2)
      (1#4 <<< (1 : CoreId).val) clkCounts 3 = _
    rw [releaseQuantumCore_ne _ 1 0 _ (by decide), hhit,
      releaseQuantumCore_ne _ 1 2 _ (by decide), releaseQuantumCore_ne _ 1 3 _ (by decide)]
  · change releaseQuantumCore
      (releaseQuantumCore
        (releaseQuantumCore
          (releaseQuantumCore _ (1#4 <<< (2 : CoreId).val) clkCounts 0)
          (1#4 <<< (2 : CoreId).val) clkCounts 1)
        (1#4 <<< (2 : CoreId).val) clkCounts 2)
      (1#4 <<< (2 : CoreId).val) clkCounts 3 = _
    rw [releaseQuantumCore_ne _ 2 0 _ (by decide), releaseQuantumCore_ne _ 2 1 _ (by decide),
      hhit, releaseQuantumCore_ne _ 2 3 _ (by decide)]
  · change releaseQuantumCore
      (releaseQuantumCore
        (releaseQuantumCore
          (releaseQuantumCore _ (1#4 <<< (3 : CoreId).val) clkCounts 0)
          (1#4 <<< (3 : CoreId).val) clkCounts 1)
        (1#4 <<< (3 : CoreId).val) clkCounts 2)
      (1#4 <<< (3 : CoreId).val) clkCounts 3 = _
    rw [releaseQuantumCore_ne _ 3 0 _ (by decide), releaseQuantumCore_ne _ 3 1 _ (by decide),
      releaseQuantumCore_ne _ 3 2 _ (by decide), hhit]

/-- **Quantum-Barrier Blocking Theorem (`gpioPulseProg_blocks_without_quantum`):**
When core `cid` is at either `mv x20, zero` barrier (`pc = 12#32` after HIGH or `pc = 20#32`
after LOW), ANY number `m : Nat` of non-quantum `.coreStep cid` events all return
`.blocked .quantum` and leave the entire `BioSystem` completely unchanged. -/
theorem gpioPulseProg_blocks_without_quantum (sys : BioSystem) (cid : CoreId) (m : Nat)
    (clk : BitVec 30)
    (hen : sys.coreEnabled.get cid = true)
    (him : gpioPulseImemLoaded (sys.shared.imems.get cid))
    (hnt : (sys.cores.get cid).trapped = false)
    (hnp : (sys.cores.get cid).pendingWb = none)
    (hpc : (sys.cores.get cid).pc = 12#32 ∨ (sys.cores.get cid).pc = 20#32) :
    stepSystem sys (.coreStep cid clk) = (sys, some (.blocked .quantum)) ∧
    runTrace sys (List.replicate m (.coreStep cid clk)) = sys := by
  have h1 : stepSystem sys (.coreStep cid clk) = (sys, some (.blocked .quantum)) := by
    unfold stepSystem
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hpc with h12 | h20
    · rw [gpioPulse_step_pc12_block cid _ _ _ him hnt hnp h12 rfl, vec4_set_get_self]
    · rw [gpioPulse_step_pc20_block cid _ _ _ him hnt hnp h20 rfl, vec4_set_get_self]
  refine ⟨h1, ?_⟩
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, runTrace_cons, h1]
    exact ih

/-! ## 5. Symbolic `n`-Quanta Square-Wave Trace & Frame Theorem -/

/-- Events for the `q`-th quantum half-period (`0`-indexed) of `gpioPulseProg` on core `cid`:
- Even `q`: `mv x22, a0` (set HIGH), followed by `.quantumTick` (releases `mv x20, zero`).
- Odd `q`: `mv x23, zero` (clear LOW), followed by `.quantumTick` (releases `mv x20, zero`),
  followed by `j loop` (returns to `pc = 8#32`). -/
@[expose] def gpioPulseQuantumEvs (cid : CoreId) (q : Nat) : List BioEvent :=
  if q % 2 == 0 then
    [.coreStep cid, .quantumTick (1#4 <<< cid.val)]
  else
    [.coreStep cid, .quantumTick (1#4 <<< cid.val), .coreStep cid]

/-- Complete `BioEvent` trace for setup (`mv x26, a0; mv x24, a0`) followed by `n` quantum
half-periods (`q = 0, 1, ..., n - 1`). -/
@[expose] def gpioPulseEvents (cid : CoreId) (n : Nat) : List BioEvent :=
  [.coreStep cid, .coreStep cid] ++ (List.range n).flatMap (gpioPulseQuantumEvs cid)

private theorem gpioPulseEvents_succ (cid : CoreId) (n : Nat) :
    gpioPulseEvents cid (n + 1) = gpioPulseEvents cid n ++ gpioPulseQuantumEvs cid n := by
  unfold gpioPulseEvents
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]

/-- Internal invariant maintained after setup and `n` quantum half-periods of `gpioPulseProg`. -/
private structure GpioLoopInv (cid : CoreId) (s0 : BioSystem) (mask : BitVec 32)
    (n : Nat) (s : BioSystem) : Prop where
  coreEq : s.cores.get cid = { s0.cores.get cid with
    pc := if n % 2 == 0 then 8#32 else 16#32
    gpioMask := mask }
  otherCores : ∀ c' : CoreId, c' ≠ cid → s.cores.get c' = s0.cores.get c'
  enabledEq : s.coreEnabled = s0.coreEnabled
  epochSelf : s.quantumEpoch.get cid = s0.quantumEpoch.get cid + n
  epochOther : ∀ c' : CoreId, c' ≠ cid → s.quantumEpoch.get c' = s0.quantumEpoch.get c'
  gpioOut : s.shared.gpio.out =
    if n = 0 then s0.shared.gpio.out else gpioPulseExpectedOut s0.shared.gpio.out mask (n - 1)
  gpioDir : s.shared.gpio.dir = s0.shared.gpio.dir ||| mask
  gpioOutSnapped : n > 0 →
    (s0.shared.gpio.snapOut = false ∨ s0.shared.gpio.snapOutWhich = cid) →
    s.shared.gpio.outSnapped = gpioPulseExpectedOut s0.shared.gpio.out mask (n - 1)
  gpioDirSnapped :
    (s0.shared.gpio.snapOut = false ∨ (n > 0 ∧ s0.shared.gpio.snapOutWhich = cid)) →
    s.shared.gpio.dirSnapped = s0.shared.gpio.dir ||| mask
  gpioInvEq : s.shared.gpio.outInvert = s0.shared.gpio.outInvert ∧
    s.shared.gpio.oeInvert = s0.shared.gpio.oeInvert ∧
    s.shared.gpio.inInvert = s0.shared.gpio.inInvert ∧
    s.shared.gpio.snapOut = s0.shared.gpio.snapOut ∧
    s.shared.gpio.snapOutWhich = s0.shared.gpio.snapOutWhich ∧
    s.shared.gpio.snapIn = s0.shared.gpio.snapIn ∧
    s.shared.gpio.snapInWhich = s0.shared.gpio.snapInWhich ∧
    s.shared.gpio.rawInPins = s0.shared.gpio.rawInPins
  fifosEq : s.shared.fifos = s0.shared.fifos
  eventBitsEq : s.shared.eventBits = s0.shared.eventBits
  fifoEventsEq : s.shared.fifoEvents = s0.shared.fifoEvents
  imemsEq : s.shared.imems = s0.shared.imems
  extMemEq : s.shared.extMem = s0.shared.extMem
  filterEq : s.shared.filter = s0.shared.filter
  irqCfgEq : s.shared.irqCfg = s0.shared.irqCfg

private theorem gpioPulse_setup_inv (s0 : BioSystem) (cid : CoreId) (mask : BitVec 32)
    (hen : s0.coreEnabled.get cid = true)
    (him : gpioPulseImemLoaded (s0.shared.imems.get cid))
    (hnt : (s0.cores.get cid).trapped = false)
    (hnp : (s0.cores.get cid).pendingWb = none)
    (hpc : (s0.cores.get cid).pc = 0#32)
    (ha0 : (s0.cores.get cid).regs.X10 = mask) :
    GpioLoopInv cid s0 mask 0 (runTrace s0 (gpioPulseEvents cid 0)) := by
  change GpioLoopInv cid s0 mask 0
    (stepSystem (stepSystem s0 (.coreStep cid)).1 (.coreStep cid)).1
  let c1 : BioCoreState := { s0.cores.get cid with pc := 4#32, gpioMask := mask }
  let c2 : BioCoreState := { s0.cores.get cid with pc := 8#32, gpioMask := mask }
  have hs1 : (stepSystem s0 (.coreStep cid)).1 = { s0 with cores := s0.cores.set cid c1 } := by
    unfold stepSystem
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [gpioPulse_step_pc0 cid _ _ _ him hnt hnp hpc, ha0]
  rw [hs1]
  have hs2 :
      (stepSystem { s0 with cores := s0.cores.set cid c1 } (.coreStep cid)).1 =
      { s0 with
        cores := s0.cores.set cid c2
        shared := { s0.shared with
          gpio := s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask) } } := by
    unfold stepSystem
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [gpioPulse_step_pc4 cid c1 s0.shared _ him hnt hnp rfl]
    dsimp only [c1, c2]
    rw [ha0, bv_and_self, vec4_set_set_same]
  rw [hs2]
  have hwd :
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).out = s0.shared.gpio.out ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).dir = s0.shared.gpio.dir ||| mask ∧
      (s0.shared.gpio.snapOut = false →
        (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).dirSnapped =
          s0.shared.gpio.dir ||| mask) ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).outInvert = s0.shared.gpio.outInvert ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).oeInvert = s0.shared.gpio.oeInvert ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).inInvert = s0.shared.gpio.inInvert ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).snapOut = s0.shared.gpio.snapOut ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).snapOutWhich =
        s0.shared.gpio.snapOutWhich ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).snapIn = s0.shared.gpio.snapIn ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).snapInWhich =
        s0.shared.gpio.snapInWhich ∧
      (s0.shared.gpio.withDir (s0.shared.gpio.dir ||| mask)).rawInPins =
        s0.shared.gpio.rawInPins := by
    unfold GpioState.withDir
    cases s0.shared.gpio.snapOut
    · exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, (fun h => by cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨Vec4.get_set_same _ _ _, fun c' hne => Vec4.get_set_of_ne _ hne.symm _,
    rfl, rfl, fun _ _ => rfl, hwd.1, hwd.2.1, fun h => by omega,
    fun h => h.elim hwd.2.2.1 (fun ⟨hgt, _⟩ => by omega),
    ⟨hwd.2.2.2.1, hwd.2.2.2.2.1, hwd.2.2.2.2.2.1, hwd.2.2.2.2.2.2.1, hwd.2.2.2.2.2.2.2.1,
     hwd.2.2.2.2.2.2.2.2.1, hwd.2.2.2.2.2.2.2.2.2.1, hwd.2.2.2.2.2.2.2.2.2.2⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem updateGpioSnap_withOut_props (g : GpioState) (v : BitVec 32) (cid : CoreId) :
    let g' := updateGpioSnap (g.withOut v) (1#4 <<< cid.val)
    g'.out = v ∧ g'.dir = g.dir ∧
    ((g.snapOut = false ∨ g.snapOutWhich = cid) → g'.outSnapped = v) ∧
    ((g.snapOut = false → g.dirSnapped = g.dir) →
      (g.snapOut = false ∨ g.snapOutWhich = cid) → g'.dirSnapped = g.dir) ∧
    g'.outInvert = g.outInvert ∧ g'.oeInvert = g.oeInvert ∧
    g'.inInvert = g.inInvert ∧ g'.snapOut = g.snapOut ∧
    g'.snapOutWhich = g.snapOutWhich ∧ g'.snapIn = g.snapIn ∧
    g'.snapInWhich = g.snapInWhich ∧ g'.rawInPins = g.rawInPins := by
  dsimp only [GpioState.withOut, updateGpioSnap]
  cases hso : g.snapOut
  · cases hsi : (1#4 <<< cid.val).getLsbD g.snapInWhich.val <;>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsi,
        implies_true, and_self, and_true, true_and] <;>
      exact fun hd _ => hd trivial
  · cases hsw : (1#4 <<< cid.val).getLsbD g.snapOutWhich.val
    · have hne : g.snapOutWhich ≠ cid := by
        rw [singleBit4_getLsbD cid g.snapOutWhich] at hsw; exact of_decide_eq_false hsw
      cases hsi : (1#4 <<< cid.val).getLsbD g.snapInWhich.val <;>
        simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, hsw, hsi,
          and_self, and_true, true_and] <;>
        exact ⟨fun h => absurd (h.resolve_left (by simp)) hne,
          fun _ h => absurd (h.resolve_left (by simp)) hne⟩
    · cases hsi : (1#4 <<< cid.val).getLsbD g.snapInWhich.val <;>
        simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, hsw, hsi,
          implies_true, and_self]

private theorem gpioPulse_step_quantum_inv {cid : CoreId} {s0 s : BioSystem} {mask : BitVec 32}
    {n : Nat}
    (hen : s0.coreEnabled.get cid = true)
    (him : gpioPulseImemLoaded (s0.shared.imems.get cid))
    (hnt : (s0.cores.get cid).trapped = false)
    (hnp : (s0.cores.get cid).pendingWb = none)
    (ha0 : (s0.cores.get cid).regs.X10 = mask)
    (hinv : GpioLoopInv cid s0 mask n s) :
    GpioLoopInv cid s0 mask (n + 1) (runTrace s (gpioPulseQuantumEvs cid n)) := by
  have hen' : s.coreEnabled.get cid = true := by rw [hinv.enabledEq]; exact hen
  have him' : gpioPulseImemLoaded (s.shared.imems.get cid) := by rw [hinv.imemsEq]; exact him
  have hnt' : (s.cores.get cid).trapped = false := by rw [hinv.coreEq]; exact hnt
  have hnp' : (s.cores.get cid).pendingWb = none := by rw [hinv.coreEq]; exact hnp
  have ha0' : (s.cores.get cid).regs.X10 = mask := by rw [hinv.coreEq]; exact ha0
  have hgm' : (s.cores.get cid).gpioMask = mask := by rw [hinv.coreEq]
  have hout_or : s.shared.gpio.out ||| mask = s0.shared.gpio.out ||| mask := by
    rw [hinv.gpioOut]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]; unfold gpioPulseExpectedOut
      cases ((n - 1) % 2 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_and_not_or _ _
      · simp only [↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_or]
        cases (s0.shared.gpio.out).getLsbD i <;> cases mask.getLsbD i <;> rfl
  have hout_and : s.shared.gpio.out &&& ~~~mask = s0.shared.gpio.out &&& ~~~mask := by
    rw [hinv.gpioOut]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]; exact gpioPulseExpectedOut_unmasked _ _ _
  have hdirSn_of_ns :
      s.shared.gpio.snapOut = false → s.shared.gpio.dirSnapped = s.shared.gpio.dir := by
    intro hns
    rw [hinv.gpioDir]
    exact hinv.gpioDirSnapped (Or.inl (by rw [← hinv.gpioInvEq.2.2.2.1]; exact hns))
  have hpar : ((n + 1) % 2 == 0) = !(n % 2 == 0) := by
    cases Nat.mod_two_eq_zero_or_one n with
    | inl h => simp [Nat.add_mod, h]
    | inr h => simp [Nat.add_mod, h]
  unfold gpioPulseQuantumEvs
  cases hmod : (n % 2 == 0)
  · -- Odd `n`: LOW phase (`pc = 16 -> 20 -> quantumTick -> 24 -> 8`)
    have hpc16 : (s.cores.get cid).pc = 16#32 := by rw [hinv.coreEq, hmod]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, runTrace_cons]
    have hstep1 : (stepSystem s (.coreStep cid)).1 =
        { s with
          cores := s.cores.set cid { s.cores.get cid with pc := 20#32 }
          shared := { s.shared with
            gpio := s.shared.gpio.withOut (s0.shared.gpio.out &&& ~~~mask) } } := by
      unfold stepSystem
      simp only [hen', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [gpioPulse_step_pc16 cid _ _ _ him' hnt' hnp' hpc16, hgm', bv_and_not_zero, hout_and]
    rw [hstep1]
    let g1 := s.shared.gpio.withOut (s0.shared.gpio.out &&& ~~~mask)
    let g2 := updateGpioSnap g1 (1#4 <<< cid.val)
    let s1 : BioSystem :=
      { s with
        cores := s.cores.set cid { s.cores.get cid with pc := 20#32 }
        shared := { s.shared with gpio := g1 } }
    have hwait : isWaitingQuantum cid (s1.cores.get cid)
        { s1.shared with gpio := g2 } = true := by
      unfold isWaitingQuantum
      simp only [s1, Vec4.get_set_same]
      rw [gpioPulse_step_pc20_block cid { s.cores.get cid with pc := 20#32 }
        { s.shared with gpio := g2 } { quantum := false } him' hnt' hnp' rfl rfl]
    have hrel : stepCore cid (s1.cores.get cid) { s1.shared with gpio := g2 }
        { quantum := true, clkCount := (Vec4.replicate 0#30).get cid } =
        ({ s.cores.get cid with pc := 24#32 }, { s1.shared with gpio := g2 }, .stepped) := by
      simp only [s1, Vec4.get_set_same]
      rw [gpioPulse_step_pc20_release cid { s.cores.get cid with pc := 20#32 }
        { s.shared with gpio := g2 } _ him' hnt' hnp' rfl rfl]
    have hqt := stepSystem_quantumTick_single s1 cid (Vec4.replicate 0#30)
      { s.cores.get cid with pc := 24#32 } { s1.shared with gpio := g2 }
      (by exact hen') hwait hrel
    change (stepSystem (stepSystem s1 (.quantumTick (1#4 <<< cid.val))).1 (.coreStep cid)).1
      |> GpioLoopInv cid s0 mask (n + 1)
    rw [hqt]
    have hstep3 :
        (stepSystem
          { s1 with
            cores := s1.cores.set cid { s.cores.get cid with pc := 24#32 }
            quantumEpoch := s1.quantumEpoch.set cid (s1.quantumEpoch.get cid + 1)
            shared := { s1.shared with gpio := g2 } }
          (.coreStep cid)).1 =
        { s with
          cores := s.cores.set cid { s.cores.get cid with pc := 8#32 }
          quantumEpoch := s.quantumEpoch.set cid (s.quantumEpoch.get cid + 1)
          shared := { s.shared with gpio := g2 } } := by
      unfold stepSystem
      simp only [s1, hen', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
      rw [gpioPulse_step_pc24 cid { s.cores.get cid with pc := 24#32 }
        { s.shared with gpio := g2 } _ him' hnt' hnp' rfl,
        vec4_set_set_same, vec4_set_set_same]
    rw [hstep3]
    have hgp := updateGpioSnap_withOut_props s.shared.gpio (s0.shared.gpio.out &&& ~~~mask) cid
    have hpar' : ((n + 1) % 2 == 0) = true := by rw [hpar, hmod]; rfl
    have hexp :
        gpioPulseExpectedOut s0.shared.gpio.out mask n = s0.shared.gpio.out &&& ~~~mask := by
      unfold gpioPulseExpectedOut; simp only [hmod, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, hinv.enabledEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hinv.fifosEq, hinv.eventBitsEq, hinv.fifoEventsEq, hinv.imemsEq,
      hinv.extMemEq, hinv.filterEq, hinv.irqCfgEq⟩
    · rw [Vec4.get_set_same, hinv.coreEq, hpar']; rfl
    · intro c' hne; rw [Vec4.get_set_of_ne _ hne.symm]; exact hinv.otherCores c' hne
    · rw [Vec4.get_set_same, hinv.epochSelf]; omega
    · intro c' hne; rw [Vec4.get_set_of_ne _ hne.symm]; exact hinv.epochOther c' hne
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hexp]
      exact hgp.1
    · rw [hgp.2.1, hinv.gpioDir]
    · intro _ hsn; simp only [Nat.add_sub_cancel, hexp]
      exact hgp.2.2.1 (hsn.imp (fun h => by rw [hinv.gpioInvEq.2.2.2.1]; exact h)
                               (fun h => by rw [hinv.gpioInvEq.2.2.2.2.1]; exact h))
    · intro hsn
      rw [← hinv.gpioDir]
      exact hgp.2.2.2.1 hdirSn_of_ns
        (hsn.imp (fun h => by rw [hinv.gpioInvEq.2.2.2.1]; exact h)
                 (fun ⟨_, h⟩ => by rw [hinv.gpioInvEq.2.2.2.2.1]; exact h))
    · exact ⟨hgp.2.2.2.2.1.trans hinv.gpioInvEq.1,
        hgp.2.2.2.2.2.1.trans hinv.gpioInvEq.2.1,
        hgp.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.1,
        hgp.2.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.2.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2.2.2.2.trans hinv.gpioInvEq.2.2.2.2.2.2.2⟩
  · -- Even `n`: HIGH phase (`pc = 8 -> 12 -> quantumTick -> 16`)
    have hpc8 : (s.cores.get cid).pc = 8#32 := by rw [hinv.coreEq, hmod]; rfl
    simp only [↓reduceIte, runTrace_cons]
    have hstep1 : (stepSystem s (.coreStep cid)).1 =
        { s with
          cores := s.cores.set cid { s.cores.get cid with pc := 12#32 }
          shared := { s.shared with
            gpio := s.shared.gpio.withOut (s0.shared.gpio.out ||| mask) } } := by
      unfold stepSystem
      simp only [hen', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [gpioPulse_step_pc8 cid _ _ _ him' hnt' hnp' hpc8, hgm', ha0', bv_and_self, hout_or]
    rw [hstep1]
    let g1 := s.shared.gpio.withOut (s0.shared.gpio.out ||| mask)
    let g2 := updateGpioSnap g1 (1#4 <<< cid.val)
    let s1 : BioSystem :=
      { s with
        cores := s.cores.set cid { s.cores.get cid with pc := 12#32 }
        shared := { s.shared with gpio := g1 } }
    have hwait : isWaitingQuantum cid (s1.cores.get cid)
        { s1.shared with gpio := g2 } = true := by
      unfold isWaitingQuantum
      simp only [s1, Vec4.get_set_same]
      rw [gpioPulse_step_pc12_block cid { s.cores.get cid with pc := 12#32 }
        { s.shared with gpio := g2 } { quantum := false } him' hnt' hnp' rfl rfl]
    have hrel : stepCore cid (s1.cores.get cid) { s1.shared with gpio := g2 }
        { quantum := true, clkCount := (Vec4.replicate 0#30).get cid } =
        ({ s.cores.get cid with pc := 16#32 }, { s1.shared with gpio := g2 }, .stepped) := by
      simp only [s1, Vec4.get_set_same]
      rw [gpioPulse_step_pc12_release cid { s.cores.get cid with pc := 12#32 }
        { s.shared with gpio := g2 } _ him' hnt' hnp' rfl rfl]
    have hqt := stepSystem_quantumTick_single s1 cid (Vec4.replicate 0#30)
      { s.cores.get cid with pc := 16#32 } { s1.shared with gpio := g2 }
      (by exact hen') hwait hrel
    change GpioLoopInv cid s0 mask (n + 1)
      (stepSystem s1 (.quantumTick (1#4 <<< cid.val))).1
    rw [hqt]
    have hgp := updateGpioSnap_withOut_props s.shared.gpio (s0.shared.gpio.out ||| mask) cid
    have hpar' : ((n + 1) % 2 == 0) = false := by rw [hpar, hmod]; rfl
    have hexp : gpioPulseExpectedOut s0.shared.gpio.out mask n = s0.shared.gpio.out ||| mask := by
      unfold gpioPulseExpectedOut; simp only [hmod, ↓reduceIte]
    refine ⟨?_, ?_, hinv.enabledEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hinv.fifosEq, hinv.eventBitsEq, hinv.fifoEventsEq, hinv.imemsEq,
      hinv.extMemEq, hinv.filterEq, hinv.irqCfgEq⟩
    · rw [Vec4.get_set_same, hinv.coreEq, hpar']; rfl
    · intro c' hne
      simp only [s1]
      rw [Vec4.get_set_of_ne _ hne.symm, Vec4.get_set_of_ne _ hne.symm]
      exact hinv.otherCores c' hne
    · rw [Vec4.get_set_same, hinv.epochSelf]; omega
    · intro c' hne; rw [Vec4.get_set_of_ne _ hne.symm]; exact hinv.epochOther c' hne
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hexp]
      exact hgp.1
    · rw [hgp.2.1, hinv.gpioDir]
    · intro _ hsn; simp only [Nat.add_sub_cancel, hexp]
      exact hgp.2.2.1 (hsn.imp (fun h => by rw [hinv.gpioInvEq.2.2.2.1]; exact h)
                               (fun h => by rw [hinv.gpioInvEq.2.2.2.2.1]; exact h))
    · intro hsn
      rw [← hinv.gpioDir]
      exact hgp.2.2.2.1 hdirSn_of_ns
        (hsn.imp (fun h => by rw [hinv.gpioInvEq.2.2.2.1]; exact h)
                 (fun ⟨_, h⟩ => by rw [hinv.gpioInvEq.2.2.2.2.1]; exact h))
    · exact ⟨hgp.2.2.2.2.1.trans hinv.gpioInvEq.1,
        hgp.2.2.2.2.2.1.trans hinv.gpioInvEq.2.1,
        hgp.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.1,
        hgp.2.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2.2.2.1.trans hinv.gpioInvEq.2.2.2.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2.2.2.2.trans hinv.gpioInvEq.2.2.2.2.2.2.2⟩

private theorem gpioPulse_loop_inv (s0 : BioSystem) (cid : CoreId) (mask : BitVec 32) (n : Nat)
    (hen : s0.coreEnabled.get cid = true)
    (him : gpioPulseImemLoaded (s0.shared.imems.get cid))
    (hnt : (s0.cores.get cid).trapped = false)
    (hnp : (s0.cores.get cid).pendingWb = none)
    (hpc : (s0.cores.get cid).pc = 0#32)
    (ha0 : (s0.cores.get cid).regs.X10 = mask) :
    GpioLoopInv cid s0 mask n (runTrace s0 (gpioPulseEvents cid n)) := by
  induction n with
  | zero => exact gpioPulse_setup_inv s0 cid mask hen him hnt hnp hpc ha0
  | succ k ih =>
    rw [gpioPulseEvents_succ, runTrace_append]
    exact gpioPulse_step_quantum_inv hen him hnt hnp ha0 ih

/-- **Parameterized `n`-Quanta GPIO Square-Wave Specification (`gpioPulseProg_n_quanta_spec`):**
For ANY core `cid : CoreId`, ANY quantum count `n : Nat`, ANY pin `mask : BitVec 32`, and
ANY initial `BioSystem` state (arbitrary unrelated GPIO pins `~mask`, arbitrary GPIO
inversion/snap mode, arbitrary FIFOs, events, external memory, filter config, IRQ config,
and arbitrary state of the other 3 cores):
1. `BioSystemSteps (gpioPulseEvents cid n) s0 s_n` reaches `s_n`.
2. **Exact per-quantum output trace (`∀ q < n`):** after quantum `q` (`q = 0, 1, ..., n - 1`),
   the GPIO output equals `gpioPulseExpectedOut out₀ mask q` (masked pins alternate
   HIGH on even `q`, LOW on odd `q`), all unmasked pins `~mask` strictly equal `out₀ &&& ~~~mask`,
   `padOut` matches `gpioPulseExpectedOut out₀ mask q ^^^ outInvert` whenever unsnapped or
   snapped to `cid`, and `quantumEpoch.get cid` advances by exactly `q + 1`.
3. **Full state framing:** `gpio.dir = dir₀ ||| mask` (unmasked direction bits preserved),
   `fifos`, `eventBits`, `fifoEvents`, `imems`, `extMem`, `filter`, `irqCfg`, and all other
   cores' architectural states & quantum epochs are completely unchanged! -/
theorem gpioPulseProg_n_quanta_spec (s0 : BioSystem) (cid : CoreId) (mask : BitVec 32) (n : Nat)
    (hen : s0.coreEnabled.get cid = true)
    (him : gpioPulseImemLoaded (s0.shared.imems.get cid))
    (hnt : (s0.cores.get cid).trapped = false)
    (hnp : (s0.cores.get cid).pendingWb = none)
    (hpc : (s0.cores.get cid).pc = 0#32)
    (ha0 : (s0.cores.get cid).regs.X10 = mask) :
    let sN := runTrace s0 (gpioPulseEvents cid n)
    BioSystemSteps (gpioPulseEvents cid n) s0 sN ∧
    -- Exact per-quantum pin trace for every `q < n`
    (∀ q : Nat, q < n →
      let sQ := runTrace s0 (gpioPulseEvents cid (q + 1))
      sQ.shared.gpio.out = gpioPulseExpectedOut s0.shared.gpio.out mask q ∧
      (sQ.shared.gpio.out &&& mask = if q % 2 == 0 then mask else 0#32) ∧
      (sQ.shared.gpio.out &&& ~~~mask = s0.shared.gpio.out &&& ~~~mask) ∧
      ((s0.shared.gpio.snapOut = false ∨ s0.shared.gpio.snapOutWhich = cid) →
        sQ.shared.gpio.padOut = gpioPulseExpectedOut s0.shared.gpio.out mask q ^^^
          s0.shared.gpio.outInvert) ∧
      sQ.quantumEpoch.get cid = s0.quantumEpoch.get cid + q + 1) ∧
    -- Final GPIO direction, mask, epoch, and complete frame
    sN.quantumEpoch.get cid = s0.quantumEpoch.get cid + n ∧
    (sN.cores.get cid).gpioMask = mask ∧
    (sN.cores.get cid).trapped = false ∧
    sN.shared.gpio.dir = s0.shared.gpio.dir ||| mask ∧
    (sN.shared.gpio.dir &&& ~~~mask = s0.shared.gpio.dir &&& ~~~mask) ∧
    sN.shared.fifos = s0.shared.fifos ∧
    sN.shared.eventBits = s0.shared.eventBits ∧
    sN.shared.fifoEvents = s0.shared.fifoEvents ∧
    sN.shared.imems = s0.shared.imems ∧
    sN.shared.extMem = s0.shared.extMem ∧
    sN.shared.filter = s0.shared.filter ∧
    sN.shared.irqCfg = s0.shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid →
      sN.cores.get c' = s0.cores.get c' ∧
      sN.quantumEpoch.get c' = s0.quantumEpoch.get c') := by
  have hN := gpioPulse_loop_inv s0 cid mask n hen him hnt hnp hpc ha0
  refine ⟨bioSystemSteps_of_runTrace s0 _, ?_, hN.epochSelf, ?_, ?_, hN.gpioDir, ?_,
    hN.fifosEq, hN.eventBitsEq, hN.fifoEventsEq, hN.imemsEq, hN.extMemEq, hN.filterEq, hN.irqCfgEq,
    fun c' hne => ⟨hN.otherCores c' hne, hN.epochOther c' hne⟩⟩
  · intro q _
    have hQ := gpioPulse_loop_inv s0 cid mask (q + 1) hen him hnt hnp hpc ha0
    have hout : (runTrace s0 (gpioPulseEvents cid (q + 1))).shared.gpio.out =
        gpioPulseExpectedOut s0.shared.gpio.out mask q := by
      have h := hQ.gpioOut
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
      exact h
    refine ⟨hout, ?_, ?_, ?_, by rw [hQ.epochSelf]; omega⟩
    · rw [hout]; exact gpioPulseExpectedOut_masked _ _ _
    · rw [hout]; exact gpioPulseExpectedOut_unmasked _ _ _
    · intro hsn
      unfold GpioState.padOut
      rw [hQ.gpioInvEq.2.2.2.1, hQ.gpioInvEq.1]
      cases hso : s0.shared.gpio.snapOut
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hout]
      · simp only [↓reduceIte]
        have hsn' := hQ.gpioOutSnapped (by omega) hsn
        simp only [Nat.add_sub_cancel] at hsn'
        rw [hsn']
  · rw [hN.coreEq]
  · rw [hN.coreEq]; exact hnt
  · rw [hN.gpioDir]; exact bv_or_and_not _ _

/-! ## 6. Concrete Non-Vacuity Witness -/

/-- **Non-Vacuity Witness (`gpioPulseProg_nonvacuous_witness`):**
Instantiates `gpioPulseProg_n_quanta_spec` on Core 0 with `mask = 0x0000_0005#32`, unmasked
background pins `0x0000_00F0#32`, `snapOut = true` on Core 0, and `n = 4` quanta, verifying
the alternating `0xF5 → 0xF0 → 0xF5 → 0xF0` `padOut` trace and blocking on `x20`. -/
theorem gpioPulseProg_nonvacuous_witness :
    let sInit := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 gpioPulseWords)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4)
      , .host (.configGpio 0#32 0#32 0#32 true 0 false 0) ]
    let c0 := { sInit.cores.get 0 with regs := (sInit.cores.get 0).regs.set .a0 0x0000_0005#32 }
    let s0 : BioSystem :=
      { sInit with
        cores := sInit.cores.set 0 c0
        shared := { sInit.shared with
          gpio := { sInit.shared.gpio with out := 0x0000_00F0#32, outSnapped := 0x0000_00F0#32 } } }
    let sQ (k : Nat) := runTrace s0 (gpioPulseEvents 0 (k + 1))
    (sQ 0).shared.gpio.padOut = 0x0000_00F5#32 ∧
    (sQ 1).shared.gpio.padOut = 0x0000_00F0#32 ∧
    (sQ 2).shared.gpio.padOut = 0x0000_00F5#32 ∧
    (sQ 3).shared.gpio.padOut = 0x0000_00F0#32 ∧
    (sQ 3).quantumEpoch.get 0 = 4 ∧
    (sQ 3).shared.gpio.dir = 0x0000_0005#32 := by
  dsimp only
  let sInit := runTrace BioSystem.init
    [ .host (.loadImem 0 0#10 gpioPulseWords)
    , .host (.setCoreCtrl 0b0001#4 0b0001#4)
    , .host (.configGpio 0#32 0#32 0#32 true 0 false 0) ]
  let c0 := { sInit.cores.get 0 with regs := (sInit.cores.get 0).regs.set .a0 0x0000_0005#32 }
  let s0 : BioSystem :=
    { sInit with
      cores := sInit.cores.set 0 c0
      shared := { sInit.shared with
        gpio := { sInit.shared.gpio with out := 0x0000_00F0#32, outSnapped := 0x0000_00F0#32 } } }
  have hspec := gpioPulseProg_n_quanta_spec s0 0 0x0000_0005#32 4
    (by decide) (gpioPulseImemLoaded_loadWords _) (by decide) rfl (by decide) (by decide)
  have h0 := (hspec.2.1 0 (by omega)).2.2.2.1 (Or.inr rfl)
  have h1 := (hspec.2.1 1 (by omega)).2.2.2.1 (Or.inr rfl)
  have h2 := (hspec.2.1 2 (by omega)).2.2.2.1 (Or.inr rfl)
  have h3 := (hspec.2.1 3 (by omega)).2.2.2.1 (Or.inr rfl)
  have hep := hspec.2.2.1
  have hdir := hspec.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [hep]; decide
  · rw [hdir]; decide

/-! ## 7. Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.gpioPulseProg_wellFormed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gpioPulseProg_wellFormed

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.gpioPulseProg_blocks_without_quantum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gpioPulseProg_blocks_without_quantum

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.gpioPulseProg_n_quanta_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gpioPulseProg_n_quanta_spec

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.gpioPulseProg_nonvacuous_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gpioPulseProg_nonvacuous_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs
