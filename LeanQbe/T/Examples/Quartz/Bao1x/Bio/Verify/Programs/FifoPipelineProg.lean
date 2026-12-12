/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
import Kraken.RISCV.Parser
import Kraken.RISCV.Regs

/-!
# Layer L5: 2-Core FIFO Producer-Consumer Transform Pipeline (`Programs.FifoPipelineProg`)

Verifies a two-core BIO streaming pipeline combining device FIFO synchronization (`x16..x18`)
with a pure RV32E+Zmmul compute kernel lifted directly from `Kraken.RISCV.byteStep1 .rv32imc`
via `BioIsa.KrakenBridge`:
- **Core 0 (`fifoPipeCore0Prog`):** pops `x` from FIFO 0 (`x16`), computes `y = a * x + b`
  using `MUL` + `ADD` in `x1..x15` (proven via `KrakenBridge.bioCore_runs_of_kraken_eventually`
  and `KrakenBridge.stepCore_simulates_byteStep1`), pushes `y` to FIFO 1 (`x17`), and loops.
- **Core 1 (`fifoPipeCore1Prog`):** pops `y` from FIFO 1 (`x17`), applies stage-2 XOR mask
  `y' = y ^^^ c` (`c = 0#32` yields pure forwarding `a * x + b`), pushes `y'` to FIFO 2 (`x18`),
  and loops.

Main symbolic theorems (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`):
- `fifoPipeline_wellFormed`: both cores pass `checkBioWords = true` and
  `checkBioRefinableWords = true`, and Core 0's `MUL`+`ADD` compute slice passes
  `checkBioPureRv32eWords = true`.
- `fifoPipeCore0_compute_via_kraken`: lifts Core 0's `MUL` + `ADD` kernel directly from
  `Kraken.RISCV.Eventually (byteStep1 .rv32imc ...)` into `BioCoreSteps` via
  `KrakenBridge.bioCore_runs_of_kraken_eventually`.
- `fifoPipeline_single_word_spec`: proves FIFO-1 empty blocking before Core 0 pushes, single-word
  end-to-end transform `x ↦ (a * x + b) ^^^ c` across Core 0 + Core 1 via `BioSystemSteps`,
  and full framing of FIFO 3, GPIO, events, `imems`, `extMem`, `filter`, `irqCfg`, cores 2–3.
- `fifoPipeline_bounded_batch_spec`: for arbitrary `xs : List (BitVec 32)` with
  `xs.length ≤ bioFifoDepth`, proves Core 0 + Core 1 drain FIFO 0 through FIFO 1 into FIFO 2
  with exact contents `xs.map (fun x => (a * x + b) ^^^ c)` and clean empty-FIFO blocking.
- `fifoPipeline_stream_spec`: for completely unbounded `xs : List (BitVec 32)` (arbitrary length)
  and arbitrary `(a, b)`, proves streaming `xs` through the 2-core pipeline produces
  `xs.map (fun x => a * x + b)` with zero dropped or duplicated words.
- `fifoPipeline_nonvacuous_witness`: concrete end-to-end witness.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

open Kraken.RISCV
open Kraken.RISCV.Parser
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Two-Core Firmware Programs & Static Errata-Freedom -/

/-- Core 0 (Zmmul affine transform stage): given coefficients `a1 = a`, `a2 = b`, pops `x`
from FIFO 0 (`x16`), computes `a3 = a * x + b` (`MUL` + `ADD`), pushes to FIFO 1 (`x17`),
and loops back to `0x00`. -/
@[expose] def fifoPipeCore0Prog : Kraken.RISCV.Program := ⸨prog|
loop0:
  mv  a0, x16
  mul a3, a1, a0
  add a3, a3, a2
  mv  x17, a3
  j   loop0
⸩

/-- Core 1 (stage-2 XOR/forward consumer): given key `a1 = c` (`0#32` for identity forwarding),
pops `y` from FIFO 1 (`x17`), computes `a0 = y ^^^ c`, pushes to FIFO 2 (`x18`), and loops. -/
@[expose] def fifoPipeCore1Prog : Kraken.RISCV.Program := ⸨prog|
loop1:
  mv  a0, x17
  xor a0, a0, a1
  mv  x18, a0
  j   loop1
⸩

/-- Assembled 32-bit instruction words for Core 0 (`fifoPipeCore0Prog`, 5 words). -/
@[expose] def fifoPipeCore0Words : List (BitVec 32) := bioAssembleWords! fifoPipeCore0Prog

/-- Assembled 32-bit instruction words for Core 1 (`fifoPipeCore1Prog`, 4 words). -/
@[expose] def fifoPipeCore1Words : List (BitVec 32) := bioAssembleWords! fifoPipeCore1Prog

/-- Pure RV32E+Zmmul compute slice of Core 0 at `baseAddr = 4#32`
(`mul a3, a1, a0; add a3, a3, a2`). -/
@[expose] def fifoPipeCore0ComputeWords : List (BitVec 32) :=
  (fifoPipeCore0Words.drop 1).take 2

/-- Little-endian byte image of Core 0's compute slice (8 bytes at `baseAddr = 4#32`). -/
@[expose] def fifoPipeCore0ComputeImg : ByteArray :=
  bioWordsToBytes fifoPipeCore0ComputeWords

/-- Predicate: `im` holds `fifoPipeCore0Words` at words `0..4`. -/
@[expose] def fifoPipeCore0ImemLoaded (im : Imem) : Prop :=
  ∀ (i : Nat) (h : i < fifoPipeCore0Words.length),
    im.readWord (BitVec.ofNat 10 i) = fifoPipeCore0Words[i]

/-- Predicate: `im` holds `fifoPipeCore1Words` at words `0..3`. -/
@[expose] def fifoPipeCore1ImemLoaded (im : Imem) : Prop :=
  ∀ (i : Nat) (h : i < fifoPipeCore1Words.length),
    im.readWord (BitVec.ofNat 10 i) = fifoPipeCore1Words[i]

/-- Any `im` loaded with `fifoPipeCore0Words` at word `0` satisfies `fifoPipeCore0ImemLoaded`. -/
theorem fifoPipeCore0ImemLoaded_loadWords (im : Imem) :
    fifoPipeCore0ImemLoaded (im.loadWords 0#10 fifoPipeCore0Words) := by
  intro i hi
  have hlen : fifoPipeCore0Words.length = 5 := rfl
  rw [hlen] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

/-- Any `im` loaded with `fifoPipeCore1Words` at word `0` satisfies `fifoPipeCore1ImemLoaded`. -/
theorem fifoPipeCore1ImemLoaded_loadWords (im : Imem) :
    fifoPipeCore1ImemLoaded (im.loadWords 0#10 fifoPipeCore1Words) := by
  intro i hi
  have hlen : fifoPipeCore1Words.length = 4 := rfl
  rw [hlen] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- **Static Well-Formedness (`fifoPipeline_wellFormed`):**
Both Core 0 and Core 1 assemble cleanly, pass Tier-2 `checkBioWords = true` and Tier-1
`checkBioRefinableWords = true`, and Core 0's `MUL`+`ADD` compute slice passes Tier-3
`checkBioPureRv32eWords = true` for `KrakenBridge` lifting. -/
theorem fifoPipeline_wellFormed :
    (bioAssembleWords fifoPipeCore0Prog).isSome = true ∧
    (bioAssembleWords fifoPipeCore1Prog).isSome = true ∧
    fifoPipeCore0Words.length = 5 ∧
    fifoPipeCore1Words.length = 4 ∧
    checkBioWords fifoPipeCore0Words = true ∧
    checkBioWords fifoPipeCore1Words = true ∧
    checkBioRefinableWords fifoPipeCore0Words = true ∧
    checkBioRefinableWords fifoPipeCore1Words = true ∧
    checkBioPureRv32eWords fifoPipeCore0ComputeWords = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Local Helpers & Core 0 Compute Kernel via `KrakenBridge` (`MUL` + `ADD`) -/

private theorem bv32_append_halves_fp (w : BitVec 32) :
    w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h16 : i < 16
  · simp only [h16, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
      Nat.zero_add, ↓reduceIte]
  · have hsub : 16 + (i - 16) = i := by omega
    simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb',
      show i - 16 < 16 by omega, decide_true, Bool.true_and, hsub]

private theorem int64_toUInt64_toNat_zeroExtend_fp (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toUInt64.toNat = a.toNat := by
  have ha := a.isLt
  change (a.setWidth 64).toNat = a.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by omega)

private theorem int64_setWidth32_zeroExtend_fp (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem mod_two_zero_of_even_fp {a : BitVec 32} (h : a.getLsbD 0 = false) :
    a.toNat % 2 = 0 := by
  rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h; omega

private theorem vec4_set_get_self_fp {α : Type} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_set_set_same_fp {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem bioSystemSteps_append {evs₁ evs₂ : List BioEvent} {s0 s1 s2 : BioSystem}
    (h1 : BioSystemSteps evs₁ s0 s1) (h2 : BioSystemSteps evs₂ s1 s2) :
    BioSystemSteps (evs₁ ++ evs₂) s0 s2 := by
  induction h1 with
  | nil _ => exact h2
  | cons hstep _ ih => exact .cons hstep (ih h2)

private theorem stepCoreCleanOp_mul_add_preserves_shared (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (op : Operation) (sz : Nat)
    (rd rs1 rs2 : Reg) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16)
    (hop : op = .MUL rd rs1 rs2 ∨ op = .ADD rd rs1 rs2) :
    (stepCoreCleanOp cid c sh env op sz).2.1 = sh := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false := by
    cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock sh env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, (applyDeviceWrite c sh rd w).2 = sh := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hchk : ∀ op : Operation, opSrcRegs op = (some rs1, some rs2) → opArchRd op = some rd →
      (op = .MUL rd rs1 rs2 ∨ op = .ADD rd rs1 rs2) →
      (stepCoreCleanOp cid c sh env op sz).2.1 = sh := by
    intro op hsrc hord hop'
    have hrb : checkArchReadBlock c sh op = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      rw [hsrc]; simp only [hm1, hm2, he1, he2]; rfl
    have ham : archFifoRdMask op = 0#4 := by
      unfold archFifoRdMask; rw [hsrc]; dsimp only; rw [hm1, hm2]; rfl
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hord]
    rcases hop' with rfl | rfl <;> (
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
      simp only [Option.map_some, hcw, hdw])
  rcases hop with rfl | rfl
  · exact hchk _ rfl (by dsimp only [opArchRd, bioDestReg]; simp [hrdne]) (Or.inl rfl)
  · exact hchk _ rfl (by dsimp only [opArchRd, bioDestReg]; simp [hrdne]) (Or.inr rfl)

private theorem core0ComputeImg_size : fifoPipeCore0ComputeImg.size = 8 := rfl

private theorem core0ComputeImg_pure : BioImagePureRv32e fifoPipeCore0ComputeImg 4#32 := by
  unfold BioImagePureRv32e
  intro pc heven hin
  dsimp only
  intro _
  have hpc0 := int64_toUInt64_toNat_zeroExtend_fp pc
  have hge : 4 ≤ pc.toNat := by
    have := hin.2.1; rw [hpc0] at this; exact this
  have hlt : pc.toNat < 12 := by
    have := hin.2.2; rw [hpc0, core0ComputeImg_size] at this
    change pc.toNat < 4 + 8 at this; omega
  have hmod := mod_two_zero_of_even_fp heven
  have hcases : pc.toNat = 4 ∨ pc.toNat = 6 ∨ pc.toNat = 8 ∨ pc.toNat = 10 := by omega
  have hsub4 : ∀ n : Nat, n - (4#32).toNat = n - 4 := fun _ => rfl
  rcases hcases with h | h | h | h
  · rw [h, hsub4]; rw [ite_eq_left (by decide)]; intro _ _; rfl
  · rw [h, hsub4]; rw [ite_eq_right (by decide)]; intro _; rfl
  · rw [h, hsub4]; rw [ite_eq_left (by decide)]; intro _ _; rfl
  · rw [h, hsub4]; rw [ite_eq_right (by decide)]; intro _; rfl

private theorem core0Compute_codeMatches {sh : BioSharedState}
    (him : fifoPipeCore0ImemLoaded (sh.imems.get 0)) :
    bioCodeMatchesImage 0 sh fifoPipeCore0ComputeImg 4#32 := by
  have hw1 : (sh.imems.get 0).readWord 1#10 = fifoPipeCore0Words[1]'(by decide) :=
    him 1 (by decide)
  have hw2 : (sh.imems.get 0).readWord 2#10 = fifoPipeCore0Words[2]'(by decide) :=
    him 2 (by decide)
  refine ⟨by rw [core0ComputeImg_size]; decide, ?_, ?_⟩
  · intro off hoff
    rw [core0ComputeImg_size] at hoff; left
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro off hoff
    rw [core0ComputeImg_size] at hoff
    have hread : ∀ (a : BitVec 32) (widx : BitVec 10) (w : BitVec 32),
        a.toNat < 0x1000 → a.extractLsb' 2 10 = widx →
        (sh.imems.get 0).readWord widx = w →
        bioReadWord32 0 sh a = w := fun a widx w hlt hidx hw => by
      unfold bioReadWord32
      rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt, hidx]; exact hw
    match off, hoff with
    | 0, _ => unfold bioReadByte; rw [hread _ 1#10 _ (by decide) rfl hw1]; rfl
    | 1, _ => unfold bioReadByte; rw [hread _ 1#10 _ (by decide) rfl hw1]; rfl
    | 2, _ => unfold bioReadByte; rw [hread _ 1#10 _ (by decide) rfl hw1]; rfl
    | 3, _ => unfold bioReadByte; rw [hread _ 1#10 _ (by decide) rfl hw1]; rfl
    | 4, _ => unfold bioReadByte; rw [hread _ 2#10 _ (by decide) rfl hw2]; rfl
    | 5, _ => unfold bioReadByte; rw [hread _ 2#10 _ (by decide) rfl hw2]; rfl
    | 6, _ => unfold bioReadByte; rw [hread _ 2#10 _ (by decide) rfl hw2]; rfl
    | 7, _ => unfold bioReadByte; rw [hread _ 2#10 _ (by decide) rfl hw2]; rfl

private theorem mkCore0KrakenRel {c : BioCoreState} {sh : BioSharedState}
    (him : fifoPipeCore0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    BioKrakenRel 0 fifoPipeCore0ComputeImg 4#32 c sh
      ⟨{ regs := c.regs.toRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 4⟩ := by
  refine ⟨hnt, hnp, by rw [hpc]; decide, by rw [hpc]; rfl, ?_, ?_, ?_,
    core0Compute_codeMatches him, ?_⟩
  · intro r hr; exact BioRegs.toRegFile_get_lt16 c.regs hr
  · intro _ _ hg; dsimp only at hg; rw [Std.ExtHashMap.get?_eq_getElem?] at hg; simp at hg
  · intro _ hm; dsimp only at hm; simp at hm
  · intro _ hm; dsimp only at hm; simp at hm

private theorem core0Compute_kraken_steps (regs₀ : BioRegs) (x a b : BitVec 32)
    (hx : regs₀.X10 = x) (ha : regs₀.X11 = a) (hb : regs₀.X12 = b) :
    byteStep1 Config.rv32imc fifoPipeCore0ComputeImg 4#32
      ⟨{ regs := regs₀.toRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 4⟩
      (· = ⟨{ regs := regs₀.toRegFile.set .a3 (a * x), dmem := ∅, csrs := {} }, Int64.ofNat 8⟩) ∧
    byteStep1 Config.rv32imc fifoPipeCore0ComputeImg 4#32
      ⟨{ regs := regs₀.toRegFile.set .a3 (a * x), dmem := ∅, csrs := {} }, Int64.ofNat 8⟩
      (· = ⟨{ regs := (regs₀.toRegFile.set .a3 (a * x)).set .a3 (a * x + b),
              dmem := ∅, csrs := {} }, Int64.ofNat 12⟩) := by
  have hdec0 : decode32 .RV32 (readU32LE fifoPipeCore0ComputeImg 0) =
      some ⟨.MUL .a3 .a1 .a0⟩ := by decide
  have hdec4 : decode32 .RV32 (readU32LE fifoPipeCore0ComputeImg 4) =
      some ⟨.ADD .a3 .a3 .a2⟩ := by decide
  refine ⟨?_, ?_⟩
  · refine byteStep1_of_fetch32
      (show pcInImage 4#32 8 (Int64.ofNat 4) by decide)
      (show (Int64.ofNat 4).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 4).toUInt64.toNat - (4#32).toNat + 4 ≤ 8 by decide)
      (by rw [show (Int64.ofNat 4).toUInt64.toNat - (4#32).toNat = 0 from rfl]; exact hdec0) ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All]
    rw [BioRegs.toRegFile_get_lt16 _ (by decide), BioRegs.toRegFile_get_lt16 _ (by decide)]
    dsimp only [BioRegs.get]; rw [hx, ha]; rfl
  · refine byteStep1_of_fetch32
      (show pcInImage 4#32 8 (Int64.ofNat 8) by decide)
      (show (Int64.ofNat 8).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 8).toUInt64.toNat - (4#32).toNat + 4 ≤ 8 by decide)
      (by rw [show (Int64.ofNat 8).toUInt64.toNat - (4#32).toNat = 4 from rfl]; exact hdec4) ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All]
    rw [RegFile.get_set_same (r := .a3) _ (by decide), RegFile.get_set_of_ne _ (by decide),
      BioRegs.toRegFile_get_lt16 _ (by decide)]
    dsimp only [BioRegs.get]; rw [hb]; rfl

/-- **`KrakenBridge` Compute Kernel Theorem (`fifoPipeCore0_compute_via_kraken`):**
Lifts Core 0's pure RV32E+Zmmul affine kernel (`mul a3, a1, a0; add a3, a3, a2` at `pc = 4..12`)
from `Kraken.RISCV.Eventually (byteStep1 .rv32imc ...)` directly into `BioCoreSteps` via
`KrakenBridge.bioCore_runs_of_kraken_eventually`, computing `a3 = a * x + b` while framing
all other architectural registers and ALL BIO device state! -/
theorem fifoPipeCore0_compute_via_kraken (x a b : BitVec 32)
    (core₀ : BioCoreState) (shared₀ : BioSharedState)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 4#32)
    (hx : core₀.regs.X10 = x) (ha : core₀.regs.X11 = a) (hb : core₀.regs.X12 = b)
    (him : fifoPipeCore0ImemLoaded (shared₀.imems.get 0)) :
    ∃ n core' shared',
      BioCoreSteps 0 n core₀ shared₀ core' shared' ∧
      core' = { core₀ with pc := 12#32, regs := core₀.regs.set .a3 (a * x + b) } ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧
      shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ 0 → shared'.imems.get c' = shared₀.imems.get c') := by
  have hrel₀ := mkCore0KrakenRel him hnt hnp hpc
  have ⟨hstep0, hstep1⟩ := core0Compute_kraken_steps core₀.regs x a b hx ha hb
  have hev : Eventually (byteStep1 Config.rv32imc fifoPipeCore0ComputeImg 4#32)
      (fun ks => ks.pc = Int64.ofNat 12 ∧
        ks = ⟨{ regs := (core₀.regs.toRegFile.set .a3 (a * x)).set .a3 (a * x + b),
                dmem := ∅, csrs := {} }, Int64.ofNat 12⟩)
      ⟨{ regs := core₀.regs.toRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 4⟩ :=
    .step _ _ hstep0 fun _ h1 => by
      subst h1; exact .step _ _ hstep1 fun _ h2 => by subst h2; exact .done _ ⟨rfl, rfl⟩
  obtain ⟨n, core', shared', ks', hsteps, hrel', _, rfl,
    hgm, hem, hfif, hgp, hevb, hfev, hflt, hirq, him'⟩ :=
    bioCore_runs_of_kraken_eventually hrel₀ core0ComputeImg_pure hev
  have hpc' : core'.pc = 12#32 := by
    have h := congrArg (fun z : Int64 => z.toBitVec.setWidth 32) hrel'.pcEq
    rw [int64_setWidth32_zeroExtend_fp] at h; exact h.symm
  have hregs' : core'.regs = core₀.regs.set .a3 (a * x + b) := by
    apply BioRegs.ext; intro r hr
    have h := (hrel'.regsEq r hr).symm
    by_cases hr13 : r = .a3
    · subst hr13
      rw [h, RegFile.get_set_same _ (by decide), BioRegs.get_set_same _ (by decide) (by decide)]
    · rw [h, RegFile.get_set_of_ne _ (Ne.symm hr13), RegFile.get_set_of_ne _ (Ne.symm hr13),
          BioRegs.toRegFile_get_lt16 _ hr, BioRegs.get_set_of_ne _ (Ne.symm hr13)]
  have hcore' : core' = { core₀ with pc := 12#32, regs := core₀.regs.set .a3 (a * x + b) } := by
    cases core'; cases core₀
    dsimp only at hnt hnp hgm hem hpc' hregs'
    have hnt' := hrel'.notTrapped; have hnp' := hrel'.noPending
    dsimp only at hnt' hnp'
    congr 1; exact hnt'.trans hnt.symm; exact hnp'.trans hnp.symm
  exact ⟨n, core', shared', hsteps, hcore', hfif, hgp, hevb, hfev, hflt, hirq, him'⟩

/-! ## 3. Device-Register, `XOR`, and Jump Steps for Core 0 and Core 1 -/

private theorem stepCoreCleanOp_jal_x0_fp (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (ofs : Int64) (sz : Nat) :
    let pc32 := core.pc &&& ~~~1#32
    let tgt32 := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.JAL .x0 (.int64 ofs)) sz =
      ({ core with pc := tgt32 }, shared, .stepped) := by
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock core shared (.JAL .x0 (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  rw [hrb, show archFifoRdMask (.JAL .x0 (.int64 ofs)) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl,
      show opArchRd (.JAL .x0 (.int64 ofs)) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget,
    MachineData.setReg, evalBioEffects]
  have hadd :
      (Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64) + ofs).toBitVec.setWidth 32 =
        (core.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have hlo : ∀ (u v : BitVec 64), (u + v).setWidth 32 = u.setWidth 32 + v.setWidth 32 := by
      intro u v; apply BitVec.eq_of_toNat_eq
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

private theorem stepCoreCleanOp_xor_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.XOR rd rs1 rs2) sz =
      ({ core with
          pc := nextPc
          regs := core.regs.set rd (core.regs.get rs1 ^^^ core.regs.get rs2) },
       shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false := by
    cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.XOR rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (.XOR rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have hev : archEvalRegs cid core shared env (.XOR rd rs1 rs2) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.XOR rd rs1 rs2) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2, hcw, hdw]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

private theorem fetch_local_word_fp (cid : CoreId) (sh : BioSharedState)
    (idx : Nat) (w : BitVec 32) (hlt : idx < 1024)
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (4 * idx) &&& ~~~1#32) = w.extractLsb' 0 16 ∧
    bioFetchWord32 cid sh (BitVec.ofNat 32 (4 * idx) &&& ~~~1#32) = w := by
  have hpc_even : BitVec.ofNat 32 (4 * idx) &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases h0 : i = 0
    · subst h0
      have hm : (4 * idx) % 2 = 0 := by omega
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_zero, hm]; decide
    · have h1 : (1#32).getLsbD i = false := by
        have hpow : 2 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i); omega
        have hdiv : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show 1 % 2 ^ 32 = 1 from rfl, hdiv]; rfl
      simp only [hi, decide_true, h1, Bool.not_false, Bool.and_true]
  have hlt0 : (BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]; omega
  have hlt2 : (BitVec.ofNat 32 (4 * idx) + 2#32).toNat < 0x1000 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hidx0 : (BitVec.ofNat 32 (4 * idx)).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hidx2 : (BitVec.ofNat 32 (4 * idx) + 2#32).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]; omega
  have hb0 : (BitVec.ofNat 32 (4 * idx)).getLsbD 1 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two]
    have hm : (4 * idx % 2 ^ 32 / 2) % 2 = 0 := by omega
    simp [hm]
  have hb2 : (BitVec.ofNat 32 (4 * idx) + 2#32).getLsbD 1 = true := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.testBit,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.one_and_eq_mod_two]
    have h2 : (4 * idx + 2) % 4294967296 / 2 % 2 = 1 := by omega
    simpa [show (2 : Nat) ^ 32 = 4294967296 from rfl,
      show 4 * idx % 4294967296 = 4 * idx by omega] using h2
  have hr0 : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) = w := by
    unfold bioReadWord32; rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt0, hidx0]; exact hw
  have hr2 : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx) + 2#32) = w := by
    unfold bioReadWord32; rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt2, hidx2]; exact hw
  rw [hpc_even]
  unfold bioFetchHalf bioFetchWord32 bioReadHalf
  rw [hb0, hb2, hr0, hr2]
  dsimp only
  exact ⟨rfl, bv32_append_halves_fp w⟩

private theorem stepCore_eq_clean_of_word (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (idx : Nat) (w : BitVec 32) (d : DecodedBioInstr)
    (hlt : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d) (hwf : bioWellFormedInstr d = true) :
    stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size := by
  have ⟨hfh, hfw⟩ := fetch_local_word_fp cid sh idx w hlt hw
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, hfh, hfw]; exact hdec
  exact stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec' hwf

private theorem core0_step_pc0_empty (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hempty : (sh.fifos.get 0).readable = false) :
    stepCore 0 c sh env = (c, sh, .blocked (.fifoEmpty 0)) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 0 _
    ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩
    (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  exact stepCoreCleanOp_mv_popFifo_empty 0 c sh env 0 .a0 4 hempty

private theorem core0_step_pc0_ok (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hread : (sh.fifos.get 0).readable = true) :
    let (v, f') := (sh.fifos.get 0).pop
    stepCore 0 c sh env =
      ({ c with pc := 4#32, regs := c.regs.set .a0 v },
       { sh with fifos := sh.fifos.set 0 f' }, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 0 _
    ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩
    (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 0 c sh env (.ADDI .a0 .x16 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 0 c sh env 0 .a0 4 (by decide) (by decide) hread
  dsimp only; rw [hcl, hpc]; rfl

private theorem core0_step_pc12_ok (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32)
    (hw : (sh.fifos.get 1).writable = true) :
    stepCore 0 c sh env =
      ({ c with pc := 16#32 },
       { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push c.regs.X13) }, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 3 _
    ⟨⟨.ADDI .x17 .a3 (.int64 0)⟩, 4, .a3, .x0, true, false, some .x17⟩
    (by omega) hnt hnp hpc (him 3 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 0 c sh env (.ADDI .x17 .a3 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 0 c sh env 1 .a3 4 (by decide) hw
  dsimp only; rw [hcl, hpc]; rfl

private theorem core0_step_pc16 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32) :
    stepCore 0 c sh env = ({ c with pc := 0#32 }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 4 _
    ⟨⟨.JAL .x0 (.int64 (-16))⟩, 4, .x31, .x17, false, false, none⟩
    (by omega) hnt hnp hpc (him 4 (by decide)) rfl rfl,
    stepCoreCleanOp_jal_x0_fp 0 c sh env (-16) 4]
  simp only [hpc]; rfl

private theorem core1_step_pc0_empty (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore1ImemLoaded (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hempty : (sh.fifos.get 1).readable = false) :
    stepCore 1 c sh env = (c, sh, .blocked (.fifoEmpty 1)) := by
  rw [stepCore_eq_clean_of_word 1 c sh env 0 _
    ⟨⟨.ADDI .a0 .x17 (.int64 0)⟩, 4, .x17, .x0, true, false, some .a0⟩
    (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  exact stepCoreCleanOp_mv_popFifo_empty 1 c sh env 1 .a0 4 hempty

private theorem core1_step_pc0_ok (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore1ImemLoaded (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hread : (sh.fifos.get 1).readable = true) :
    let (v, f') := (sh.fifos.get 1).pop
    stepCore 1 c sh env =
      ({ c with pc := 4#32, regs := c.regs.set .a0 v },
       { sh with fifos := sh.fifos.set 1 f' }, .stepped) := by
  rw [stepCore_eq_clean_of_word 1 c sh env 0 _
    ⟨⟨.ADDI .a0 .x17 (.int64 0)⟩, 4, .x17, .x0, true, false, some .a0⟩
    (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 1 c sh env (.ADDI .a0 .x17 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 1 c sh env 1 .a0 4 (by decide) (by decide) hread
  dsimp only; rw [hcl, hpc]; rfl

private theorem core1_step_pc4 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore1ImemLoaded (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore 1 c sh env =
      ({ c with pc := 8#32, regs := c.regs.set .a0 (c.regs.X10 ^^^ c.regs.X11) },
       sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 1 c sh env 1 _
    ⟨⟨.XOR .a0 .a0 .a1⟩, 4, .a0, .a1, true, true, some .a0⟩
    (by omega) hnt hnp hpc (him 1 (by decide)) rfl rfl,
    stepCoreCleanOp_xor_lt16 1 c sh env .a0 .a0 .a1 4
      (by decide) (by decide) (by decide) (by decide)]
  simp only [hpc]; rfl

private theorem core1_step_pc8_ok (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore1ImemLoaded (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32)
    (hw : (sh.fifos.get 2).writable = true) :
    stepCore 1 c sh env =
      ({ c with pc := 12#32 },
       { sh with fifos := sh.fifos.set 2 ((sh.fifos.get 2).push c.regs.X10) }, .stepped) := by
  rw [stepCore_eq_clean_of_word 1 c sh env 2 _
    ⟨⟨.ADDI .x18 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x18⟩
    (by omega) hnt hnp hpc (him 2 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 1 c sh env (.ADDI .x18 .a0 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 1 c sh env 2 .a0 4 (by decide) hw
  dsimp only; rw [hcl, hpc]; rfl

private theorem core1_step_pc12 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : fifoPipeCore1ImemLoaded (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32) :
    stepCore 1 c sh env = ({ c with pc := 0#32 }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 1 c sh env 3 _
    ⟨⟨.JAL .x0 (.int64 (-12))⟩, 4, .x31, .x21, false, false, none⟩
    (by omega) hnt hnp hpc (him 3 (by decide)) rfl rfl,
    stepCoreCleanOp_jal_x0_fp 1 c sh env (-12) 4]
  simp only [hpc]; rfl

/-! ## 4. Single-Word, Bounded-Batch, and Arbitrary-Stream Pipeline Specifications -/

/-- Frame predicate capturing all BIO state untouched by the 2-core FIFO 0→1→2 pipeline:
FIFO 3, GPIO, events, FIFO-event triggers, private IMEMs, external BDMA memory, BDMA filter,
IRQ config, core enables, quantum epochs, and cores 2–3. -/
@[expose] def FifoPipeFrame (s0 s1 : BioSystem) : Prop :=
  s1.shared.fifos.get 3 = s0.shared.fifos.get 3 ∧
  s1.shared.gpio = s0.shared.gpio ∧
  s1.shared.eventBits = s0.shared.eventBits ∧
  s1.shared.fifoEvents = s0.shared.fifoEvents ∧
  s1.shared.imems = s0.shared.imems ∧
  s1.shared.extMem = s0.shared.extMem ∧
  s1.shared.filter = s0.shared.filter ∧
  s1.shared.irqCfg = s0.shared.irqCfg ∧
  s1.coreEnabled = s0.coreEnabled ∧
  s1.quantumEpoch = s0.quantumEpoch ∧
  (∀ cid : CoreId, cid ≠ 0 → cid ≠ 1 → s1.cores.get cid = s0.cores.get cid)

private theorem FifoPipeFrame.refl (s : BioSystem) : FifoPipeFrame s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem FifoPipeFrame.trans {s0 s1 s2 : BioSystem}
    (h1 : FifoPipeFrame s0 s1) (h2 : FifoPipeFrame s1 s2) : FifoPipeFrame s0 s2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   fun c h0 h1' => (h2.2.2.2.2.2.2.2.2.2.2 c h0 h1').trans (h1.2.2.2.2.2.2.2.2.2.2 c h0 h1')⟩

/-- Pipeline readiness precondition for Core 0 (`a1 = a, a2 = b`) and Core 1 (`a1 = c`). -/
@[expose] def FifoPipeReady (s : BioSystem) (a b c : BitVec 32) : Prop :=
  s.coreEnabled.get 0 = true ∧ s.coreEnabled.get 1 = true ∧
  fifoPipeCore0ImemLoaded (s.shared.imems.get 0) ∧
  fifoPipeCore1ImemLoaded (s.shared.imems.get 1) ∧
  (s.cores.get 0).trapped = false ∧ (s.cores.get 0).pendingWb = none ∧
  (s.cores.get 0).pc = 0#32 ∧
  (s.cores.get 0).regs.X11 = a ∧ (s.cores.get 0).regs.X12 = b ∧
  (s.cores.get 1).trapped = false ∧ (s.cores.get 1).pendingWb = none ∧
  (s.cores.get 1).pc = 0#32 ∧ (s.cores.get 1).regs.X11 = c

private theorem step_core0_one_word {s0 : BioSystem} {a b c x : BitVec 32}
    {rest0 : List (BitVec 32)}
    (hrdy : FifoPipeReady s0 a b c)
    (hf0 : (s0.shared.fifos.get 0).entries = x :: rest0)
    (hf1w : (s0.shared.fifos.get 1).writable = true) :
    ∃ evs s1,
      BioSystemSteps evs s0 s1 ∧ FifoPipeReady s1 a b c ∧
      (s1.shared.fifos.get 0).entries = rest0 ∧
      (s1.shared.fifos.get 1).entries = (s0.shared.fifos.get 1).entries ++ [a * x + b] ∧
      s1.shared.fifos.get 2 = s0.shared.fifos.get 2 ∧ FifoPipeFrame s0 s1 := by
  rcases hrdy with ⟨hen0, hen1, him0, him1, hnt0, hnp0, hpc0, ha, hb, hnt1, hnp1, hpc1, hc⟩
  have hread0 : (s0.shared.fifos.get 0).readable = true := by
    unfold BioFifo.readable; rw [hf0]; rfl
  let c0_1 : BioCoreState :=
    { s0.cores.get 0 with pc := 4#32, regs := (s0.cores.get 0).regs.set .a0 x }
  let sh_1 : BioSharedState :=
    { s0.shared with fifos := s0.shared.fifos.set 0 { entries := rest0, lastRead := x } }
  let s1 : BioSystem := { s0 with cores := s0.cores.set 0 c0_1, shared := sh_1 }
  have hs1 : (stepSystem s0 (.coreStep 0)).1 = s1 := by
    unfold stepSystem
    simp only [hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [core0_step_pc0_ok _ _ _ him0 hnt0 hnp0 hpc0 hread0]
    dsimp only [BioFifo.pop]; rw [hf0]
  have hrel1 := mkCore0KrakenRel (c := c0_1) (sh := sh_1) him0 hnt0 hnp0 rfl
  have ⟨hkstep0, hkstep1⟩ := core0Compute_kraken_steps c0_1.regs x a b rfl ha hb
  have hdec4 : bioDecode (bioFetchHalf 0 sh_1 (4#32 &&& ~~~1#32))
      (bioFetchWord32 0 sh_1 (4#32 &&& ~~~1#32)) =
      some ⟨⟨.MUL .a3 .a1 .a0⟩, 4, .a1, .a0, true, true, some .a3⟩ := by
    have ⟨hfh, hfw⟩ := fetch_local_word_fp 0 sh_1 1 _ (by omega) (him0 1 (by decide))
    rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl, hfh, hfw]; rfl
  have hbio4 : match bioDecode (bioFetchHalf 0 sh_1 c0_1.pc) (bioFetchWord32 0 sh_1 c0_1.pc) with
      | some d => isPureRv32eBioInstr d = true | none => False := by
    have h4 : (4#32 &&& ~~~1#32) = 4#32 := rfl
    change match bioDecode (bioFetchHalf 0 sh_1 4#32) (bioFetchWord32 0 sh_1 4#32) with
      | some d => isPureRv32eBioInstr d = true | none => False
    rw [← h4, hdec4]; rfl
  have hsim0 := stepCore_simulates_byteStep1 (env := {}) hrel1
    (show pcInImage 4#32 8 (Int64.ofNat 4) by decide) hkstep0 hbio4
  have hsh_mul : (stepCore 0 c0_1 sh_1 {}).2.1 = sh_1 := by
    rw [stepCore_eq_clean_of_wellFormed 0 c0_1 sh_1 {} hnt0 hnp0 hdec4 rfl]
    exact stepCoreCleanOp_mul_add_preserves_shared 0 c0_1 sh_1 {} _ 4 .a3 .a1 .a0
      (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
  rcases hres0 : stepCore 0 c0_1 sh_1 {} with ⟨c0_2, sh_2, st_2⟩
  dsimp only at hsim0; rw [hres0] at hsim0 hsh_mul; dsimp only at hsh_mul; subst hsh_mul
  rcases hsim0 with ⟨rfl, _, _, _, _, _, _, _, _, _, _, hrel2, rfl⟩
  let s2 : BioSystem := { s0 with cores := s0.cores.set 0 c0_2, shared := sh_1 }
  have hs2 : (stepSystem s1 (.coreStep 0)).1 = s2 := by
    unfold stepSystem
    simp only [s1, hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same,
      hres0, vec4_set_set_same_fp]; rfl
  have hpc2 : c0_2.pc = 8#32 := by
    have h := congrArg (fun z : Int64 => z.toBitVec.setWidth 32) hrel2.pcEq
    rw [int64_setWidth32_zeroExtend_fp] at h; exact h.symm
  have hdec8 : bioDecode (bioFetchHalf 0 sh_1 (c0_2.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh_1 (c0_2.pc &&& ~~~1#32)) =
      some ⟨⟨.ADD .a3 .a3 .a2⟩, 4, .a3, .a2, true, true, some .a3⟩ := by
    have ⟨hfh, hfw⟩ := fetch_local_word_fp 0 sh_1 2 _ (by omega) (him0 2 (by decide))
    rw [hpc2, show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl, hfh, hfw]; rfl
  have hbio8 : match bioDecode (bioFetchHalf 0 sh_1 c0_2.pc) (bioFetchWord32 0 sh_1 c0_2.pc) with
      | some d => isPureRv32eBioInstr d = true | none => False := by
    have h8 : c0_2.pc &&& ~~~1#32 = c0_2.pc := by rw [hpc2]; rfl
    rw [← h8, hdec8]; rfl
  have hsim1 := stepCore_simulates_byteStep1 (env := {}) hrel2
    (show pcInImage 4#32 8 (Int64.ofNat 8) by decide) hkstep1 hbio8
  have hsh_add : (stepCore 0 c0_2 sh_1 {}).2.1 = sh_1 := by
    rw [stepCore_eq_clean_of_wellFormed 0 c0_2 sh_1 {} hrel2.notTrapped hrel2.noPending hdec8 rfl]
    exact stepCoreCleanOp_mul_add_preserves_shared 0 c0_2 sh_1 {} _ 4 .a3 .a3 .a2
      (by decide) (by decide) (by decide) (by decide) (Or.inr rfl)
  rcases hres1 : stepCore 0 c0_2 sh_1 {} with ⟨c0_3, sh_3m, st_3⟩
  dsimp only at hsim1; rw [hres1] at hsim1 hsh_add; dsimp only at hsh_add; subst hsh_add
  rcases hsim1 with ⟨rfl, _, _, _, _, _, _, _, _, _, _, hrel3, rfl⟩
  let s3 : BioSystem := { s0 with cores := s0.cores.set 0 c0_3, shared := sh_1 }
  have hs3 : (stepSystem s2 (.coreStep 0)).1 = s3 := by
    unfold stepSystem
    simp only [s2, hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same,
      hres1, vec4_set_set_same_fp]; rfl
  have hpc3 : c0_3.pc = 12#32 := by
    have h := congrArg (fun z : Int64 => z.toBitVec.setWidth 32) hrel3.pcEq
    rw [int64_setWidth32_zeroExtend_fp] at h; exact h.symm
  have ha3_3 : c0_3.regs.X13 = a * x + b := by
    have h := hrel3.regsEq .a3 (by decide)
    rw [RegFile.get_set_same (r := .a3) _ (by decide)] at h; exact h.symm
  have ha1_3 : c0_3.regs.X11 = a := by
    have h := hrel3.regsEq .a1 (by decide)
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        BioRegs.toRegFile_get_lt16 _ (by decide)] at h
    exact h.symm.trans ha
  have ha2_3 : c0_3.regs.X12 = b := by
    have h := hrel3.regsEq .a2 (by decide)
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        BioRegs.toRegFile_get_lt16 _ (by decide)] at h
    exact h.symm.trans hb
  have hf1w_1 : (sh_1.fifos.get 1).writable = true := by
    simp only [sh_1, Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1)]; exact hf1w
  let c0_4 : BioCoreState := { c0_3 with pc := 16#32 }
  let sh_4 : BioSharedState :=
    { sh_1 with fifos := sh_1.fifos.set 1 ((sh_1.fifos.get 1).push (a * x + b)) }
  let s4 : BioSystem := { s0 with cores := s0.cores.set 0 c0_4, shared := sh_4 }
  have hs4 : (stepSystem s3 (.coreStep 0)).1 = s4 := by
    unfold stepSystem
    simp only [s3, hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [core0_step_pc12_ok c0_3 sh_1 _ him0 hrel3.notTrapped hrel3.noPending hpc3 hf1w_1,
        ha3_3, vec4_set_set_same_fp]
  let c0_5 : BioCoreState := { c0_3 with pc := 0#32 }
  let s5 : BioSystem := { s0 with cores := s0.cores.set 0 c0_5, shared := sh_4 }
  have hs5 : (stepSystem s4 (.coreStep 0)).1 = s5 := by
    unfold stepSystem
    simp only [s4, hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [core0_step_pc16 c0_4 sh_4 _ him0 hrel3.notTrapped hrel3.noPending rfl,
        vec4_set_set_same_fp]
  have hoc5 : ∀ c' : CoreId, c' ≠ 0 → s5.cores.get c' = s0.cores.get c' := fun c' hne =>
    Vec4.get_set_of_ne _ hne.symm _
  have hf1_eq :
      (s5.shared.fifos.get 1).entries = (s0.shared.fifos.get 1).entries ++ [a * x + b] := by
    change ((sh_1.fifos.set 1 ((sh_1.fifos.get 1).push (a * x + b))).get 1).entries = _
    rw [Vec4.get_set_same]; unfold BioFifo.push; simp only [hf1w_1, ↓reduceIte]
    change ((s0.shared.fifos.set 0 _).get 1).entries ++ [a * x + b] = _
    rw [Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1)]
  refine ⟨_, s5, .cons hs1 (.cons hs2 (.cons hs3 (.cons hs4 (.cons hs5 (.nil s5))))),
    ?_, ?_, hf1_eq, ?_, ?_⟩
  · refine ⟨hen0, hen1, him0, him1,
      by simp only [s5, Vec4.get_set_same]; exact hrel3.notTrapped,
      by simp only [s5, Vec4.get_set_same]; exact hrel3.noPending,
      by simp only [s5, Vec4.get_set_same]; rfl,
      by simp only [s5, Vec4.get_set_same]; exact ha1_3,
      by simp only [s5, Vec4.get_set_same]; exact ha2_3,
      by rw [hoc5 1 (by decide)]; exact hnt1,
      by rw [hoc5 1 (by decide)]; exact hnp1,
      by rw [hoc5 1 (by decide)]; exact hpc1,
      by rw [hoc5 1 (by decide)]; exact hc⟩
  · change ((sh_1.fifos.set 1 _).get 0).entries = rest0
    rw [Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 0)]
    change ((s0.shared.fifos.set 0 { entries := rest0, lastRead := x }).get 0).entries = rest0
    rw [Vec4.get_set_same]
  · change (sh_1.fifos.set 1 _).get 2 = _
    rw [Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 2)]
    exact Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2) _
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun cid h0 _ => hoc5 cid h0⟩
    change (sh_1.fifos.set 1 _).get 3 = _
    rw [Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 3)]
    exact Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3) _

private theorem step_core1_one_word {s0 : BioSystem} {a b c y : BitVec 32}
    {rest1 : List (BitVec 32)}
    (hrdy : FifoPipeReady s0 a b c)
    (hf1 : (s0.shared.fifos.get 1).entries = y :: rest1)
    (hf2w : (s0.shared.fifos.get 2).writable = true) :
    ∃ evs s1,
      BioSystemSteps evs s0 s1 ∧ FifoPipeReady s1 a b c ∧
      s1.shared.fifos.get 0 = s0.shared.fifos.get 0 ∧
      (s1.shared.fifos.get 1).entries = rest1 ∧
      (s1.shared.fifos.get 2).entries = (s0.shared.fifos.get 2).entries ++ [y ^^^ c] ∧
      FifoPipeFrame s0 s1 := by
  rcases hrdy with ⟨hen0, hen1, him0, him1, hnt0, hnp0, hpc0, ha, hb, hnt1, hnp1, hpc1, hc⟩
  have hread1 : (s0.shared.fifos.get 1).readable = true := by
    unfold BioFifo.readable; rw [hf1]; rfl
  let c1_1 : BioCoreState :=
    { s0.cores.get 1 with pc := 4#32, regs := (s0.cores.get 1).regs.set .a0 y }
  let sh_1 : BioSharedState :=
    { s0.shared with fifos := s0.shared.fifos.set 1 { entries := rest1, lastRead := y } }
  let s1 : BioSystem := { s0 with cores := s0.cores.set 1 c1_1, shared := sh_1 }
  have hs1 : (stepSystem s0 (.coreStep 1)).1 = s1 := by
    unfold stepSystem
    simp only [hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [core1_step_pc0_ok _ _ _ him1 hnt1 hnp1 hpc1 hread1]
    dsimp only [BioFifo.pop]; rw [hf1]
  let c1_2 : BioCoreState := { c1_1 with pc := 8#32, regs := c1_1.regs.set .a0 (y ^^^ c) }
  let s2 : BioSystem := { s0 with cores := s0.cores.set 1 c1_2, shared := sh_1 }
  have hs2 : (stepSystem s1 (.coreStep 1)).1 = s2 := by
    unfold stepSystem
    simp only [s1, hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [core1_step_pc4 c1_1 sh_1 _ him1 hnt1 hnp1 rfl, vec4_set_set_same_fp]
    dsimp only [c1_1, c1_2, s2, BioRegs.set]; rw [hc]
  have hf2w_1 : (sh_1.fifos.get 2).writable = true := by
    simp only [sh_1, Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 2)]; exact hf2w
  let c1_3 : BioCoreState := { c1_2 with pc := 12#32 }
  let sh_3 : BioSharedState :=
    { sh_1 with fifos := sh_1.fifos.set 2 ((sh_1.fifos.get 2).push (y ^^^ c)) }
  let s3 : BioSystem := { s0 with cores := s0.cores.set 1 c1_3, shared := sh_3 }
  have hs3 : (stepSystem s2 (.coreStep 1)).1 = s3 := by
    unfold stepSystem
    simp only [s2, hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [core1_step_pc8_ok c1_2 sh_1 _ him1 hnt1 hnp1 rfl hf2w_1, vec4_set_set_same_fp]
    dsimp only [c1_2, c1_3, sh_3, s3, BioRegs.set]
  let c1_4 : BioCoreState := { c1_2 with pc := 0#32 }
  let s4 : BioSystem := { s0 with cores := s0.cores.set 1 c1_4, shared := sh_3 }
  have hs4 : (stepSystem s3 (.coreStep 1)).1 = s4 := by
    unfold stepSystem
    simp only [s3, hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [core1_step_pc12 c1_3 sh_3 _ him1 hnt1 hnp1 rfl, vec4_set_set_same_fp]
  have hoc4 : ∀ c' : CoreId, c' ≠ 1 → s4.cores.get c' = s0.cores.get c' := fun c' hne =>
    Vec4.get_set_of_ne _ hne.symm _
  have hf2_eq : (s4.shared.fifos.get 2).entries = (s0.shared.fifos.get 2).entries ++ [y ^^^ c] := by
    change ((sh_1.fifos.set 2 ((sh_1.fifos.get 2).push (y ^^^ c))).get 2).entries = _
    rw [Vec4.get_set_same]; unfold BioFifo.push; simp only [hf2w_1, ↓reduceIte]
    change ((s0.shared.fifos.set 1 _).get 2).entries ++ [y ^^^ c] = _
    rw [Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 2)]
  refine ⟨_, s4, .cons hs1 (.cons hs2 (.cons hs3 (.cons hs4 (.nil s4)))), ?_, ?_, ?_, hf2_eq, ?_⟩
  · refine ⟨hen0, hen1, him0, him1,
      by rw [hoc4 0 (by decide)]; exact hnt0,
      by rw [hoc4 0 (by decide)]; exact hnp0,
      by rw [hoc4 0 (by decide)]; exact hpc0,
      by rw [hoc4 0 (by decide)]; exact ha,
      by rw [hoc4 0 (by decide)]; exact hb,
      by simp only [s4, Vec4.get_set_same]; exact hnt1,
      by simp only [s4, Vec4.get_set_same]; exact hnp1,
      by simp only [s4, Vec4.get_set_same]; rfl,
      by simp only [s4, Vec4.get_set_same]; exact hc⟩
  · change (sh_1.fifos.set 2 _).get 0 = _
    rw [Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 0)]
    exact Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 0) _
  · change ((sh_1.fifos.set 2 _).get 1).entries = rest1
    rw [Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 1)]
    change ((s0.shared.fifos.set 1 { entries := rest1, lastRead := y }).get 1).entries = rest1
    rw [Vec4.get_set_same]
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun cid _ h1 => hoc4 cid h1⟩
    change (sh_1.fifos.set 2 _).get 3 = _
    rw [Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 3)]
    exact Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 3) _

/-- **Single-Word 2-Core Pipeline Specification (`fifoPipeline_single_word_spec`):**
For ANY symbolic word `x` and coefficients `(a, b, c)` (when FIFO 0 holds `x :: rest`, FIFO 1
is initially empty, and FIFO 2 is writable):
1. Attempting to step Core 1 before Core 0 pushes returns `.blocked (.fifoEmpty 1)` with zero
   state change.
2. Core 0 + Core 1 execute a `BioSystemSteps` trace (with Core 0's `MUL`+`ADD` compute kernel
   lifted through `KrakenBridge`!) transforming `x` into `(a * x + b) ^^^ c`, dequeuing `x`
   from FIFO 0, leaving FIFO 1 empty, appending `(a * x + b) ^^^ c` to FIFO 2, preserving
   pipeline readiness, and framing all unrelated BIO state (`FifoPipeFrame`). -/
theorem fifoPipeline_single_word_spec (s0 : BioSystem) (a b c x : BitVec 32)
    (rest0 : List (BitVec 32))
    (hrdy : FifoPipeReady s0 a b c)
    (hf0 : (s0.shared.fifos.get 0).entries = x :: rest0)
    (hf1 : (s0.shared.fifos.get 1).entries = [])
    (hf2w : (s0.shared.fifos.get 2).writable = true) :
    stepSystem s0 (.coreStep 1) = (s0, some (.blocked (.fifoEmpty 1))) ∧
    ∃ evs s',
      BioSystemSteps evs s0 s' ∧ FifoPipeReady s' a b c ∧
      (s'.shared.fifos.get 0).entries = rest0 ∧
      (s'.shared.fifos.get 1).entries = [] ∧
      (s'.shared.fifos.get 2).entries = (s0.shared.fifos.get 2).entries ++ [(a * x + b) ^^^ c] ∧
      FifoPipeFrame s0 s' := by
  have hblk1 : stepSystem s0 (.coreStep 1) = (s0, some (.blocked (.fifoEmpty 1))) := by
    have hempty : (s0.shared.fifos.get 1).readable = false := by
      unfold BioFifo.readable; rw [hf1]; rfl
    unfold stepSystem
    simp only [hrdy.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [core1_step_pc0_empty _ _ _ hrdy.2.2.2.1 hrdy.2.2.2.2.2.2.2.2.2.1
      hrdy.2.2.2.2.2.2.2.2.2.2.1 hrdy.2.2.2.2.2.2.2.2.2.2.2.1 hempty, vec4_set_get_self_fp]
  have hf1w : (s0.shared.fifos.get 1).writable = true := by
    unfold BioFifo.writable; rw [hf1]; decide
  obtain ⟨evs0, s1, hst0, hrdy1, hf0_1, hf1_1, hf2_1, hfr1⟩ :=
    step_core0_one_word hrdy hf0 hf1w
  have hf1_1' : (s1.shared.fifos.get 1).entries = [a * x + b] := by rw [hf1_1, hf1]; rfl
  obtain ⟨evs1, s2, hst1, hrdy2, hf0_2, hf1_2, hf2_2, hfr2⟩ :=
    step_core1_one_word hrdy1 hf1_1' (by rw [hf2_1]; exact hf2w)
  exact ⟨hblk1, evs0 ++ evs1, s2, bioSystemSteps_append hst0 hst1, hrdy2,
    by rw [hf0_2]; exact hf0_1, hf1_2, by rw [hf2_2, hf2_1], hfr1.trans hfr2⟩

/-- **Bounded-Batch In-FIFO Pipeline Specification (`fifoPipeline_bounded_batch_spec`):**
For ANY symbolic list `xs : List (BitVec 32)` with `xs.length ≤ bioFifoDepth` (9) queued in
FIFO 0 (and FIFOs 1, 2 initially empty), Core 0 + Core 1 drain FIFO 0 completely through
FIFO 1 into FIFO 2 with exact contents `xs.map (fun x => (a * x + b) ^^^ c)`, after which
both Core 0 and Core 1 cleanly block on their empty input FIFOs. -/
theorem fifoPipeline_bounded_batch_spec (s0 : BioSystem) (a b c : BitVec 32)
    (xs : List (BitVec 32))
    (hrdy : FifoPipeReady s0 a b c)
    (hbound : xs.length ≤ bioFifoDepth)
    (hf0 : (s0.shared.fifos.get 0).entries = xs)
    (hf1 : (s0.shared.fifos.get 1).entries = [])
    (hf2 : (s0.shared.fifos.get 2).entries = []) :
    ∃ evs s',
      BioSystemSteps evs s0 s' ∧ FifoPipeReady s' a b c ∧
      (s'.shared.fifos.get 0).entries = [] ∧
      (s'.shared.fifos.get 1).entries = [] ∧
      (s'.shared.fifos.get 2).entries = xs.map (fun x => (a * x + b) ^^^ c) ∧
      stepSystem s' (.coreStep 0) = (s', some (.blocked (.fifoEmpty 0))) ∧
      stepSystem s' (.coreStep 1) = (s', some (.blocked (.fifoEmpty 1))) ∧
      FifoPipeFrame s0 s' := by
  have hgen : ∀ (ys acc : List (BitVec 32)) (s : BioSystem),
      FifoPipeReady s a b c → acc.length + ys.length ≤ bioFifoDepth →
      (s.shared.fifos.get 0).entries = ys → (s.shared.fifos.get 1).entries = [] →
      (s.shared.fifos.get 2).entries = acc →
      ∃ evs s',
        BioSystemSteps evs s s' ∧ FifoPipeReady s' a b c ∧
        (s'.shared.fifos.get 0).entries = [] ∧ (s'.shared.fifos.get 1).entries = [] ∧
        (s'.shared.fifos.get 2).entries = acc ++ ys.map (fun x => (a * x + b) ^^^ c) ∧
        FifoPipeFrame s s' := by
    intro ys
    induction ys with
    | nil =>
      intro acc s hr _ hf0' hf1' hf2'
      exact ⟨[], s, .nil s, hr, hf0', hf1', by rw [hf2']; simp, FifoPipeFrame.refl s⟩
    | cons x rest ih =>
      intro acc s hr hlen hf0' hf1' hf2'
      have hf2w : (s.shared.fifos.get 2).writable = true := by
        unfold BioFifo.writable; rw [hf2']
        have : acc.length < bioFifoDepth := by simp only [List.length_cons] at hlen; omega
        exact decide_eq_true this
      obtain ⟨_, evs1, s1, hst1, hr1, hf0_1, hf1_1, hf2_1, hfr1⟩ :=
        fifoPipeline_single_word_spec s a b c x rest hr hf0' hf1' hf2w
      have hf2_1' : (s1.shared.fifos.get 2).entries = acc ++ [(a * x + b) ^^^ c] := by
        rw [hf2_1, hf2']
      have hlen1 : (acc ++ [(a * x + b) ^^^ c]).length + rest.length ≤ bioFifoDepth := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
      obtain ⟨evs2, s2, hst2, hr2, hf0_2, hf1_2, hf2_2, hfr2⟩ :=
        ih (acc ++ [(a * x + b) ^^^ c]) s1 hr1 hlen1 hf0_1 hf1_1 hf2_1'
      exact ⟨evs1 ++ evs2, s2, bioSystemSteps_append hst1 hst2, hr2, hf0_2, hf1_2,
        by rw [hf2_2, List.append_assoc]; rfl, hfr1.trans hfr2⟩
  obtain ⟨evs, s', hst, hr', hf0', hf1', hf2', hfr'⟩ :=
    hgen xs [] s0 hrdy (by simpa using hbound) hf0 hf1 hf2
  have hblk0 : stepSystem s' (.coreStep 0) = (s', some (.blocked (.fifoEmpty 0))) := by
    have hempty : (s'.shared.fifos.get 0).readable = false := by
      unfold BioFifo.readable; rw [hf0']; rfl
    unfold stepSystem
    simp only [hr'.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [core0_step_pc0_empty _ _ _ hr'.2.2.1 hr'.2.2.2.2.1 hr'.2.2.2.2.2.1
      hr'.2.2.2.2.2.2.1 hempty, vec4_set_get_self_fp]
  have hblk1 : stepSystem s' (.coreStep 1) = (s', some (.blocked (.fifoEmpty 1))) := by
    have hempty : (s'.shared.fifos.get 1).readable = false := by
      unfold BioFifo.readable; rw [hf1']; rfl
    unfold stepSystem
    simp only [hr'.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [core1_step_pc0_empty _ _ _ hr'.2.2.2.1 hr'.2.2.2.2.2.2.2.2.2.1
      hr'.2.2.2.2.2.2.2.2.2.2.1 hr'.2.2.2.2.2.2.2.2.2.2.2.1 hempty, vec4_set_get_self_fp]
  exact ⟨evs, s', hst, hr', hf0', hf1', by simpa using hf2', hblk0, hblk1, hfr'⟩

/-- Streaming relation capturing an arbitrary-length host-fed stream `xs` through the 2-core
BIO pipeline: for each input `x ∈ xs`, host pushes `x` to FIFO 0, Core 0 + Core 1 execute a
`BioSystemSteps` run, and host observes & pops the produced output `y ∈ ys` from FIFO 2. -/
inductive FifoPipelineStream :
    List (BitVec 32) → List (BitVec 32) → BioSystem → BioSystem → Prop where
  | nil (s : BioSystem) : FifoPipelineStream [] [] s s
  | cons {x y : BitVec 32} {xs ys : List (BitVec 32)} {s0 s1 s2 s3 s4 : BioSystem}
      {evs : List BioEvent} :
      (stepSystem s0 (.host (.pushFifo 0 x))).1 = s1 →
      BioSystemSteps evs s1 s2 →
      hostPeekFifo s2 2 = y →
      (stepSystem s2 (.host (.popFifo 2))).1 = s3 →
      FifoPipelineStream xs ys s3 s4 →
      FifoPipelineStream (x :: xs) (y :: ys) s0 s4

private theorem fifoPipeline_stream_aux (a b : BitVec 32) (xs : List (BitVec 32)) :
    ∀ (s0 : BioSystem),
      FifoPipeReady s0 a b 0#32 →
      (s0.shared.fifos.get 0).entries = [] → (s0.shared.fifos.get 1).entries = [] →
      (s0.shared.fifos.get 2).entries = [] →
      ∃ s',
        FifoPipelineStream xs (xs.map (fun x => a * x + b)) s0 s' ∧
        FifoPipeReady s' a b 0#32 ∧
        (s'.shared.fifos.get 0).entries = [] ∧ (s'.shared.fifos.get 1).entries = [] ∧
        (s'.shared.fifos.get 2).entries = [] ∧ FifoPipeFrame s0 s' := by
  induction xs with
  | nil =>
    intro s0 hrdy hf0 hf1 hf2
    exact ⟨s0, .nil s0, hrdy, hf0, hf1, hf2, FifoPipeFrame.refl s0⟩
  | cons x rest ih =>
    intro s0 hrdy hf0 hf1 hf2
    let s1 := (stepSystem s0 (.host (.pushFifo 0 x))).1
    have hf0w : (s0.shared.fifos.get 0).writable = true := by
      unfold BioFifo.writable; rw [hf0]; decide
    have hf0_1 : (s1.shared.fifos.get 0).entries = [x] := by
      simp only [s1, stepSystem, applyHostAction, Vec4.get_set_same, BioFifo.push, hf0w,
        ↓reduceIte, hf0]; rfl
    have hf1_1 : (s1.shared.fifos.get 1).entries = [] := by
      simp only [s1, stepSystem, applyHostAction,
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hf1]
    have hf2_1 : (s1.shared.fifos.get 2).entries = [] := by
      simp only [s1, stepSystem, applyHostAction,
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2), hf2]
    have hfr01 : FifoPipeFrame s0 s1 :=
      ⟨by simp only [s1, stepSystem, applyHostAction,
            Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3)],
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    obtain ⟨_, evs, s2, hst, hrdy2, hf0_2, hf1_2, hf2_2, hfr12⟩ :=
      fifoPipeline_single_word_spec s1 a b 0#32 x [] hrdy hf0_1 hf1_1
        (by unfold BioFifo.writable; rw [hf2_1]; decide)
    have hf2_2' : (s2.shared.fifos.get 2).entries = [a * x + b] := by
      rw [hf2_2, hf2_1, BitVec.xor_zero]; rfl
    have hpeek : hostPeekFifo s2 2 = a * x + b := by
      unfold hostPeekFifo BioFifo.peek; rw [hf2_2']
    let s3 := (stepSystem s2 (.host (.popFifo 2))).1
    have hf0_3 : (s3.shared.fifos.get 0).entries = [] := by
      simp only [s3, stepSystem, applyHostAction,
        Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 0), hf0_2]
    have hf1_3 : (s3.shared.fifos.get 1).entries = [] := by
      simp only [s3, stepSystem, applyHostAction,
        Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 1), hf1_2]
    have hf2_3 : (s3.shared.fifos.get 2).entries = [] := by
      simp only [s3, stepSystem, applyHostAction, Vec4.get_set_same, BioFifo.pop, hf2_2']
    have hfr23 : FifoPipeFrame s2 s3 :=
      ⟨by simp only [s3, stepSystem, applyHostAction,
            Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 3)],
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    obtain ⟨s', hstr, hrdy', hf0', hf1', hf2', hfr3'⟩ := ih s3 hrdy2 hf0_3 hf1_3 hf2_3
    exact ⟨s', .cons rfl hst hpeek rfl hstr, hrdy', hf0', hf1', hf2',
      (hfr01.trans hfr12).trans (hfr23.trans hfr3')⟩

/-- **Arbitrary-Length Symbolic Stream Specification (`fifoPipeline_stream_spec`):**
For **ANY** symbolic stream `xs : List (BitVec 32)` (no length limit — arbitrarily longer than
the 9-word hardware FIFO depth!) and **ANY** coefficients `(a, b)` (with Core 1 forwarding
`c = 0#32`), Core 0 (`MUL`+`ADD` via `KrakenBridge`) + Core 1 transform every element of `xs`
into `xs.map (fun x => a * x + b)` with zero dropped or duplicated words, clean FIFO-empty
blocking at start and end, and full framing (`FifoPipeFrame`)! -/
theorem fifoPipeline_stream_spec (s0 : BioSystem) (a b : BitVec 32) (xs : List (BitVec 32))
    (hrdy : FifoPipeReady s0 a b 0#32)
    (hf0 : (s0.shared.fifos.get 0).entries = [])
    (hf1 : (s0.shared.fifos.get 1).entries = [])
    (hf2 : (s0.shared.fifos.get 2).entries = []) :
    stepSystem s0 (.coreStep 0) = (s0, some (.blocked (.fifoEmpty 0))) ∧
    stepSystem s0 (.coreStep 1) = (s0, some (.blocked (.fifoEmpty 1))) ∧
    ∃ s',
      FifoPipelineStream xs (xs.map (fun x => a * x + b)) s0 s' ∧
      FifoPipeReady s' a b 0#32 ∧
      (s'.shared.fifos.get 0).entries = [] ∧
      (s'.shared.fifos.get 1).entries = [] ∧
      (s'.shared.fifos.get 2).entries = [] ∧
      FifoPipeFrame s0 s' := by
  have hblk0 : stepSystem s0 (.coreStep 0) = (s0, some (.blocked (.fifoEmpty 0))) := by
    have hempty : (s0.shared.fifos.get 0).readable = false := by
      unfold BioFifo.readable; rw [hf0]; rfl
    unfold stepSystem
    simp only [hrdy.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [core0_step_pc0_empty _ _ _ hrdy.2.2.1 hrdy.2.2.2.2.1 hrdy.2.2.2.2.2.1
      hrdy.2.2.2.2.2.2.1 hempty, vec4_set_get_self_fp]
  have hblk1 : stepSystem s0 (.coreStep 1) = (s0, some (.blocked (.fifoEmpty 1))) := by
    have hempty : (s0.shared.fifos.get 1).readable = false := by
      unfold BioFifo.readable; rw [hf1]; rfl
    unfold stepSystem
    simp only [hrdy.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [core1_step_pc0_empty _ _ _ hrdy.2.2.2.1 hrdy.2.2.2.2.2.2.2.2.2.1
      hrdy.2.2.2.2.2.2.2.2.2.2.1 hrdy.2.2.2.2.2.2.2.2.2.2.2.1 hempty, vec4_set_get_self_fp]
  exact ⟨hblk0, hblk1, fifoPipeline_stream_aux a b xs s0 hrdy hf0 hf1 hf2⟩

/-! ## 5. Concrete Non-Vacuity Witness -/

/-- **Non-Vacuity Witness (`fifoPipeline_nonvacuous_witness`):**
Instantiates `fifoPipeline_stream_spec` on a 3-element stream `[2, 5, 10]` with affine map
`x ↦ 3 * x + 7`, producing the exact stream `[13, 22, 37]` across Core 0 (`MUL`+`ADD` via
`KrakenBridge`) and Core 1 (`XOR 0`). -/
theorem fifoPipeline_nonvacuous_witness :
    let sInit := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 fifoPipeCore0Words)
      , .host (.loadImem 1 0#10 fifoPipeCore1Words)
      , .host (.setCoreCtrl 0b0011#4 0b0011#4) ]
    let c0 := { sInit.cores.get 0 with
      regs := ((sInit.cores.get 0).regs.set .a1 3#32).set .a2 7#32 }
    let c1 := { sInit.cores.get 1 with
      regs := (sInit.cores.get 1).regs.set .a1 0#32 }
    let s0 : BioSystem :=
      { sInit with cores := (sInit.cores.set 0 c0).set 1 c1 }
    ∃ s',
      FifoPipelineStream [2#32, 5#32, 10#32] [13#32, 22#32, 37#32] s0 s' ∧
      (s'.shared.fifos.get 0).entries = [] ∧
      (s'.shared.fifos.get 1).entries = [] ∧
      (s'.shared.fifos.get 2).entries = [] := by
  dsimp only
  let sInit := runTrace BioSystem.init
    [ .host (.loadImem 0 0#10 fifoPipeCore0Words)
    , .host (.loadImem 1 0#10 fifoPipeCore1Words)
    , .host (.setCoreCtrl 0b0011#4 0b0011#4) ]
  let c0 := { sInit.cores.get 0 with
    regs := ((sInit.cores.get 0).regs.set .a1 3#32).set .a2 7#32 }
  let c1 := { sInit.cores.get 1 with
    regs := (sInit.cores.get 1).regs.set .a1 0#32 }
  let s0 : BioSystem :=
    { sInit with cores := (sInit.cores.set 0 c0).set 1 c1 }
  have hrdy : FifoPipeReady s0 3#32 7#32 0#32 :=
    ⟨by decide, by decide, fifoPipeCore0ImemLoaded_loadWords _,
     fifoPipeCore1ImemLoaded_loadWords _, by decide, rfl, by decide,
     by decide, by decide, by decide, rfl, by decide, by decide⟩
  obtain ⟨_, _, s', hstr, _, hf0, hf1, hf2, _⟩ :=
    fifoPipeline_stream_spec s0 3#32 7#32 [2#32, 5#32, 10#32] hrdy rfl rfl rfl
  have hmap : [2#32, 5#32, 10#32].map (fun x => 3#32 * x + 7#32) = [13#32, 22#32, 37#32] := rfl
  rw [hmap] at hstr
  exact ⟨s', hstr, hf0, hf1, hf2⟩

/-! ## 6. Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.fifoPipeline_wellFormed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fifoPipeline_wellFormed

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.fifoPipeCore0_compute_via_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fifoPipeCore0_compute_via_kraken

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.fifoPipeline_single_word_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fifoPipeline_single_word_spec

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.fifoPipeline_stream_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fifoPipeline_stream_spec

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs
