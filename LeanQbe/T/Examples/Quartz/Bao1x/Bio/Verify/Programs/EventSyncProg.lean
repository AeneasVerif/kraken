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
import Kraken.RISCV.Regs

/-!
# Layer L5: Parameterized Cross-Core Event Synchronization (`Programs.EventSyncProg`)

Verifies a two-core BIO producer-consumer barrier handshake parameterized by an arbitrary
symbolic 32-bit payload `v : BitVec 32` and an arbitrary software event bit `e : Fin 24`:
- **Core 0 (`eventSyncCore0Prog`):** pushes `v` to FIFO 0 (`x16`), computes `1 <<< e`, and
  signals event bit `e` via `x28`.
- **Core 1 (`eventSyncCore1Prog`):** computes `1 <<< e`, sets `event_mask := 1 <<< e` (`x27`),
  blocks on `x30` until bit `e` asserts, clears/consumes bit `e` (`x29`), and pops `v` from
  FIFO 0 (`x16`) into `a0`.

Main symbolic theorems (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`):
- `eventSyncProg_wellFormed`: both cores pass `checkBioWords = true` and
  `checkBioRefinableWords = true`.
- `eventSyncProg_blocks_before_signal`: proves Core 1 stays blocked with `.blocked .event`
  and zero state change across arbitrary `k : Nat` steps until event bit `e` is set (even
  after Core 0 pushes `v` to FIFO 0 and regardless of dynamic FIFO-level event bits `[31:24]`).
- `eventSyncProg_handshake_spec`: for arbitrary `v : BitVec 32`, `e : Fin 24`, arbitrary
  premature Core 1 polling counts `k₁, k₂ : Nat`, and arbitrary background event bits, FIFOs
  `1..3`, GPIO, memory, and cores `2..3`, proves Core 1 wakes once Core 0 signals, consumes
  bit `e` (restoring `eventBits`), receives exact `v` in `a0`, and frames all other state.
- `eventSyncProg_nonvacuous_witness`: concrete end-to-end witness.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

open Kraken.RISCV
open Kraken.RISCV.Parser
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Two-Core Firmware Programs & Static Errata-Freedom -/

/-- Core 0 (producer/signaller): given `a0 = v` and `a1 = e.val`, pushes `v` to FIFO 0 (`x16`),
computes `t0 := 1 <<< e`, and signals event bit `e` (`x28`). -/
@[expose] def eventSyncCore0Prog : Kraken.RISCV.Program := ⸨prog|
  mv   x16, a0
  addi t0, zero, 1
  sll  t0, t0, a1
  mv   x28, t0
⸩

/-- Core 1 (barrier waiter/consumer): given `a1 = e.val`, computes `t0 := 1 <<< e`, masks
`x27 := t0`, waits on `x30`, clears bit `e` (`x29`), and pops `v` from FIFO 0 into `a0`. -/
@[expose] def eventSyncCore1Prog : Kraken.RISCV.Program := ⸨prog|
  addi t0, zero, 1
  sll  t0, t0, a1
  mv   x27, t0
  mv   a2, x30
  mv   x29, t0
  mv   a0, x16
⸩

/-- Assembled 32-bit machine words for Core 0 (`eventSyncCore0Prog`, 4 words). -/
@[expose] def eventSyncCore0Words : List (BitVec 32) := bioAssembleWords! eventSyncCore0Prog

/-- Assembled 32-bit machine words for Core 1 (`eventSyncCore1Prog`, 6 words). -/
@[expose] def eventSyncCore1Words : List (BitVec 32) := bioAssembleWords! eventSyncCore1Prog

/-- Predicate: `im` holds `eventSyncCore0Words` at words `0..3`. -/
@[expose] def eventSyncCore0ImemLoaded (im : Imem) : Prop :=
  ∀ (i : Nat) (h : i < eventSyncCore0Words.length),
    im.readWord (BitVec.ofNat 10 i) = eventSyncCore0Words[i]

/-- Predicate: `im` holds `eventSyncCore1Words` at words `0..5`. -/
@[expose] def eventSyncCore1ImemLoaded (im : Imem) : Prop :=
  ∀ (i : Nat) (h : i < eventSyncCore1Words.length),
    im.readWord (BitVec.ofNat 10 i) = eventSyncCore1Words[i]

/-- Any `im` loaded with `eventSyncCore0Words` at word `0` satisfies `eventSyncCore0ImemLoaded`. -/
theorem eventSyncCore0ImemLoaded_loadWords (im : Imem) :
    eventSyncCore0ImemLoaded (im.loadWords 0#10 eventSyncCore0Words) := by
  intro i hi
  have hlen : eventSyncCore0Words.length = 4 := rfl
  rw [hlen] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Any `im` loaded with `eventSyncCore1Words` at word `0` satisfies `eventSyncCore1ImemLoaded`. -/
theorem eventSyncCore1ImemLoaded_loadWords (im : Imem) :
    eventSyncCore1ImemLoaded (im.loadWords 0#10 eventSyncCore1Words) := by
  intro i hi
  have hlen : eventSyncCore1Words.length = 6 := rfl
  rw [hlen] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- **Static Well-Formedness (`eventSyncProg_wellFormed`):**
Both Core 0 and Core 1 assemble cleanly with zero E1–E9 errata (`checkBioWords = true` and
`checkBioRefinableWords = true`). -/
theorem eventSyncProg_wellFormed :
    (bioAssembleWords eventSyncCore0Prog).isSome = true ∧
    (bioAssembleWords eventSyncCore1Prog).isSome = true ∧
    eventSyncCore0Words.length = 4 ∧
    eventSyncCore1Words.length = 6 ∧
    checkBioWords eventSyncCore0Words = true ∧
    checkBioWords eventSyncCore1Words = true ∧
    checkBioRefinableWords eventSyncCore0Words = true ∧
    checkBioRefinableWords eventSyncCore1Words = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. BitVec Event-Mask Algebra & Clean Step Lemmas -/

private theorem one_shiftLeft_getLsbD (e : Fin 24) (i : Nat) (hi : i < 32) :
    (1#32 <<< e.val).getLsbD i = decide (i = e.val) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hge : e.val ≤ i
  · by_cases heq : i = e.val
    · subst heq
      simp only [hi, decide_true, Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false,
        Nat.sub_self]
      rfl
    · have hpos : 0 < i - e.val := by omega
      have hpow : 2 ≤ 2 ^ (i - e.val) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i - e.val); omega
      have hdiv : 1 / 2 ^ (i - e.val) = 0 := Nat.div_eq_of_lt (by omega)
      have h1 : (1#32).getLsbD (i - e.val) = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show 1 % 2 ^ 32 = 1 from rfl, hdiv]; rfl
      simp only [hi, decide_true, Bool.true_and, h1, Bool.and_false, heq, decide_false]
  · have hne : i ≠ e.val := by omega
    simp only [hi, decide_true, Bool.true_and, hne, decide_false,
      show i < e.val by omega, Bool.not_true, Bool.false_and]

private theorem eventMask_ne_zero (e : Fin 24) : (1#32 <<< e.val) ≠ 0#32 := by
  intro h
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD e.val) h
  rw [one_shiftLeft_getLsbD e e.val (by omega), decide_eq_true rfl, BitVec.getLsbD_zero] at hb
  cases hb

private theorem eventMask_and_agg_zero (sh : BioSharedState) (e : Fin 24)
    (hclr : sh.eventBits.getLsbD e.val = false) :
    (1#32 <<< e.val) &&& sh.aggregatedEvents = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, one_shiftLeft_getLsbD e i hi, BitVec.getLsbD_zero]
  by_cases heq : i = e.val
  · subst heq
    simp only [decide_true, Bool.true_and]
    unfold BioSharedState.aggregatedEvents
    rw [BitVec.getLsbD_append]
    simp only [e.isLt, ↓reduceIte, hclr]
  · simp only [heq, decide_false, Bool.false_and]

private theorem eventMask_and_agg_ne_zero (sh : BioSharedState) (e : Fin 24) :
    let ev' := sh.eventBits ||| (1#32 <<< e.val).extractLsb' 0 24
    let sh' := { sh with eventBits := ev' }
    (1#32 <<< e.val) &&& sh'.aggregatedEvents ≠ 0#32 ∧
    sh'.aggregatedEvents.getLsbD e.val = true := by
  dsimp only
  have hbit :
      ({ sh with eventBits :=
          sh.eventBits ||| (1#32 <<< e.val).extractLsb' 0 24 }).aggregatedEvents.getLsbD e.val =
      true := by
    unfold BioSharedState.aggregatedEvents
    rw [BitVec.getLsbD_append]
    simp only [e.isLt, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', Nat.zero_add,
      one_shiftLeft_getLsbD e e.val (by omega), decide_true, Bool.true_and, Bool.or_true]
  refine ⟨?_, hbit⟩
  intro h
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD e.val) h
  rw [BitVec.getLsbD_and, one_shiftLeft_getLsbD e e.val (by omega), decide_eq_true rfl,
      hbit, BitVec.getLsbD_zero] at hb
  cases hb

private theorem eventBits_set_clear_restore (eb : BitVec 24) (e : Fin 24)
    (hclr : eb.getLsbD e.val = false) :
    (eb ||| (1#32 <<< e.val).extractLsb' 0 24) &&& ~~~((1#32 <<< e.val).extractLsb' 0 24) = eb := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
    one_shiftLeft_getLsbD e i (by omega)]
  by_cases heq : i = e.val
  · subst heq
    simp only [decide_true, Bool.or_true, Bool.not_true, Bool.and_false]
    exact hclr.symm
  · simp [heq]

private theorem vec4_set_get_self_ev {α : Type} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_set_set_same_ev {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem bv32_append_halves_ev (w : BitVec 32) :
    w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h16 : i < 16
  · simp only [h16, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
      Nat.zero_add, ↓reduceIte]
  · have hsub : 16 + (i - 16) = i := by omega
    simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb',
      show i - 16 < 16 by omega, decide_true, Bool.true_and, hsub]

private theorem fetch_local_word_ev (cid : CoreId) (sh : BioSharedState)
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
  rw [hpc_even]; unfold bioFetchHalf bioFetchWord32 bioReadHalf
  rw [hb0, hb2, hr0, hr2]; dsimp only
  exact ⟨rfl, bv32_append_halves_ev w⟩

private theorem stepCore_eq_clean_of_word_ev (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (idx : Nat) (w : BitVec 32) (d : DecodedBioInstr)
    (hlt : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d) (hwf : bioWellFormedInstr d = true) :
    stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size := by
  have ⟨hfh, hfw⟩ := fetch_local_word_ev cid sh idx w hlt hw
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, hfh, hfw]; exact hdec
  exact stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec' hwf

private theorem stepCoreCleanOp_addi_x0 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.ADDI rd .x0 (.int64 imm)) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd (imm.toBitVec.setWidth 32) },
       shared, .stepped) := by
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.ADDI rd .x0 (.int64 imm)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADDI rd .x0 (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl]
  have hev : archEvalRegs cid core shared env (.ADDI rd .x0 (.int64 imm)) = core.regs.toRegFile :=
    rfl
  rw [hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
    opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADDI rd .x0 (.int64 imm)) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ (by decide : (Reg.x0).toNat < 16), BioRegs.get_x0,
    BitVec.zero_add, hcw, hdw]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

private theorem stepCoreCleanOp_sll_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let sh := (core.regs.get rs2).toNat % 32
    stepCoreCleanOp cid core shared env (.SLL rd rs1 rs2) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd (core.regs.get rs1 <<< sh) },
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
  have hrb : checkArchReadBlock core shared (.SLL rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (.SLL rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have hev : archEvalRegs cid core shared env (.SLL rd rs1 rs2) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    Config.bits, Xlen.bits]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.SLL rd rs1 rs2) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2, hcw, hdw]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

/-! ## 3. Barrier Blocking & End-to-End Cross-Core Handshake Theorems -/

private theorem runTrace_cons_ev (s : BioSystem) (ev : BioEvent) (evs : List BioEvent) :
    runTrace s (ev :: evs) = runTrace (stepSystem s ev).1 evs := rfl

private theorem bioSystemSteps_of_runTrace_ev (s : BioSystem) (evs : List BioEvent) :
    BioSystemSteps evs s (runTrace s evs) := by
  induction evs generalizing s with
  | nil => exact .nil s
  | cons ev rest ih => exact .cons rfl (ih (stepSystem s ev).1)

/-- **Pre-Signal Barrier Blocking Theorem (`eventSyncProg_blocks_before_signal`):**
Whenever Core 1 is at `pc = 12#32` (`mv a2, x30`) with `eventMask = 1#32 <<< e.val` (`e : Fin 24`)
and event bit `e` has not yet been set (`eventBits.getLsbD e.val = false`), ANY number `k : Nat`
of Core-1 steps all return `.blocked .event` and leave the entire `BioSystem` strictly unchanged
(regardless of `fifos` and dynamic FIFO-level triggers `fifoEvents`!). -/
theorem eventSyncProg_blocks_before_signal (s : BioSystem) (e : Fin 24) (k : Nat)
    (clk : BitVec 30)
    (hen1 : s.coreEnabled.get 1 = true)
    (him1 : eventSyncCore1ImemLoaded (s.shared.imems.get 1))
    (hnt1 : (s.cores.get 1).trapped = false)
    (hnp1 : (s.cores.get 1).pendingWb = none)
    (hpc1 : (s.cores.get 1).pc = 12#32)
    (hmask : (s.cores.get 1).eventMask = 1#32 <<< e.val)
    (hclr : s.shared.eventBits.getLsbD e.val = false) :
    stepSystem s (.coreStep 1 clk) = (s, some (.blocked .event)) ∧
    runTrace s (List.replicate k (.coreStep 1 clk)) = s := by
  have h1 : stepSystem s (.coreStep 1 clk) = (s, some (.blocked .event)) := by
    unfold stepSystem
    simp only [hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [stepCore_eq_clean_of_word_ev 1 (s.cores.get 1) s.shared _ 3 _
      ⟨⟨.ADDI .a2 .x30 (.int64 0)⟩, 4, .x30, .x0, true, false, some .a2⟩
      (by omega) hnt1 hnp1 hpc1 (him1 3 (by decide)) rfl rfl]
    rw [stepCoreCleanOp_eventWait_block 1 _ _ _ .a2 4
      (by rw [hmask]; exact eventMask_ne_zero e)
      (by rw [hmask]; exact eventMask_and_agg_zero s.shared e hclr),
      vec4_set_get_self_ev]
  refine ⟨h1, ?_⟩
  induction k with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, runTrace_cons_ev, h1]; exact ih

/-- Complete interleaved handshake trace with `k₁` premature Core 1 polls before Core 0
starts and `k₂` additional polls after Core 0 pushes `v` to FIFO 0 (before signaling `x28`). -/
@[expose] def eventSyncHandshakeEvs (k₁ k₂ : Nat) : List BioEvent :=
  -- Core 1 setup (`addi; sll; mv x27, t0`) + `k₁` blocked polls on `x30`
  List.replicate 3 (.coreStep 1) ++ List.replicate k₁ (.coreStep 1) ++
  -- Core 0 pushes `v` to FIFO 0 and computes `1 <<< e` (not yet signaled!) + `k₂` blocked polls
  List.replicate 3 (.coreStep 0) ++ List.replicate k₂ (.coreStep 1) ++
  -- Core 0 signals bit `e` (`x28`), then Core 1 wakes (`x30`), clears (`x29`), pops `v` (`x16`)
  [.coreStep 0] ++ List.replicate 3 (.coreStep 1)

/-- Frame predicate capturing all BIO state untouched by the Core 0 ↔ Core 1 event handshake. -/
@[expose] def EventSyncFrame (s0 s1 : BioSystem) : Prop :=
  s1.shared.fifos.get 1 = s0.shared.fifos.get 1 ∧
  s1.shared.fifos.get 2 = s0.shared.fifos.get 2 ∧
  s1.shared.fifos.get 3 = s0.shared.fifos.get 3 ∧
  s1.shared.gpio = s0.shared.gpio ∧
  s1.shared.fifoEvents = s0.shared.fifoEvents ∧
  s1.shared.imems = s0.shared.imems ∧
  s1.shared.extMem = s0.shared.extMem ∧
  s1.shared.filter = s0.shared.filter ∧
  s1.shared.irqCfg = s0.shared.irqCfg ∧
  s1.coreEnabled = s0.coreEnabled ∧
  s1.quantumEpoch = s0.quantumEpoch ∧
  (∀ cid : CoreId, cid ≠ 0 → cid ≠ 1 → s1.cores.get cid = s0.cores.get cid)

/-- **Parameterized Cross-Core Event Synchronization Handshake (`eventSyncProg_handshake_spec`):**
For ANY symbolic payload `v : BitVec 32`, ANY event bit `e : Fin 24`, ANY premature poll counts
`k₁ k₂ : Nat`, and ANY initial `BioSystem` where bit `e` is initially clear and FIFO 0 is empty:
1. `BioSystemSteps (eventSyncHandshakeEvs k₁ k₂) s0 sFinal` reaches `sFinal`.
2. Core 1 blocks on `.event` across all `k₁` polls before Core 0 runs AND all `k₂` polls even
   after Core 0 has pushed `v` to FIFO 0 (until Core 0 writes `x28`).
3. Once Core 0 signals bit `e` (`x28`), Core 1 wakes up observing bit `e` set in `a2`, clears
   bit `e` (restoring `eventBits = s0.shared.eventBits`), pops exact `v` into `a0`, empties
   FIFO 0 (`lastRead = v`), and frames all other BIO state (`EventSyncFrame`)! -/
theorem eventSyncProg_handshake_spec (s0 : BioSystem) (v : BitVec 32) (e : Fin 24)
    (k₁ k₂ : Nat)
    (hen0 : s0.coreEnabled.get 0 = true) (hen1 : s0.coreEnabled.get 1 = true)
    (him0 : eventSyncCore0ImemLoaded (s0.shared.imems.get 0))
    (him1 : eventSyncCore1ImemLoaded (s0.shared.imems.get 1))
    (hnt0 : (s0.cores.get 0).trapped = false) (hnp0 : (s0.cores.get 0).pendingWb = none)
    (hpc0 : (s0.cores.get 0).pc = 0#32)
    (hv : (s0.cores.get 0).regs.X10 = v) (he0 : (s0.cores.get 0).regs.X11 = BitVec.ofNat 32 e.val)
    (hnt1 : (s0.cores.get 1).trapped = false) (hnp1 : (s0.cores.get 1).pendingWb = none)
    (hpc1 : (s0.cores.get 1).pc = 0#32) (he1 : (s0.cores.get 1).regs.X11 = BitVec.ofNat 32 e.val)
    (hclr : s0.shared.eventBits.getLsbD e.val = false)
    (hf0 : (s0.shared.fifos.get 0).entries = []) :
    let sFinal := runTrace s0 (eventSyncHandshakeEvs k₁ k₂)
    BioSystemSteps (eventSyncHandshakeEvs k₁ k₂) s0 sFinal ∧
    (sFinal.cores.get 0).pc = 16#32 ∧ (sFinal.cores.get 0).trapped = false ∧
    (sFinal.cores.get 1).pc = 24#32 ∧ (sFinal.cores.get 1).trapped = false ∧
    ((sFinal.cores.get 1).regs.get .a2).getLsbD e.val = true ∧
    (sFinal.cores.get 1).regs.get .a0 = v ∧
    sFinal.shared.eventBits = s0.shared.eventBits ∧
    (sFinal.shared.fifos.get 0).entries = [] ∧
    (sFinal.shared.fifos.get 0).lastRead = v ∧
    EventSyncFrame s0 sFinal := by
  have heMod : (BitVec.ofNat 32 e.val).toNat % 32 = e.val := by
    simp only [BitVec.toNat_ofNat]; have := e.isLt; omega
  let m : BitVec 32 := 1#32 <<< e.val
  -- Phase 1: Core 1 setup (`addi t0, zero, 1; sll t0, t0, a1; mv x27, t0`)
  let c1_1 : BioCoreState :=
    { s0.cores.get 1 with pc := 4#32, regs := (s0.cores.get 1).regs.set .t0 1#32 }
  let c1_2 : BioCoreState := { c1_1 with pc := 8#32, regs := c1_1.regs.set .t0 m }
  let c1_3 : BioCoreState := { c1_2 with pc := 12#32, eventMask := m }
  let s1 : BioSystem := { s0 with cores := s0.cores.set 1 c1_3 }
  have hp1 : runTrace s0 (List.replicate 3 (.coreStep 1)) = s1 := by
    change (stepSystem (stepSystem (stepSystem s0 (.coreStep 1)).1
      (.coreStep 1)).1 (.coreStep 1)).1 = s1
    have h1 : (stepSystem s0 (.coreStep 1)).1 = { s0 with cores := s0.cores.set 1 c1_1 } := by
      unfold stepSystem; simp only [hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [stepCore_eq_clean_of_word_ev 1 _ _ _ 0 _
        ⟨⟨.ADDI .t0 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .t0⟩
        (by omega) hnt1 hnp1 hpc1 (him1 0 (by decide)) rfl rfl]
      rw [stepCoreCleanOp_addi_x0 1 _ _ _ .t0 1 4 (by decide) (by decide), hpc1]; rfl
    rw [h1]
    have h2 : (stepSystem { s0 with cores := s0.cores.set 1 c1_1 } (.coreStep 1)).1 =
        { s0 with cores := s0.cores.set 1 c1_2 } := by
      unfold stepSystem
      simp only [hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
      rw [stepCore_eq_clean_of_word_ev 1 c1_1 _ _ 1 _
        ⟨⟨.SLL .t0 .t0 .a1⟩, 4, .t0, .a1, true, true, some .t0⟩
        (by omega) hnt1 hnp1 rfl (him1 1 (by decide)) rfl rfl]
      rw [stepCoreCleanOp_sll_lt16 1 c1_1 _ _ .t0 .t0 .a1 4
        (by decide) (by decide) (by decide) (by decide), vec4_set_set_same_ev]
      dsimp only [c1_1, c1_2, m, BioRegs.get, BioRegs.set]; rw [he1, heMod]; rfl
    rw [h2]
    unfold stepSystem
    simp only [hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [stepCore_eq_clean_of_word_ev 1 c1_2 _ _ 2 _
      ⟨⟨.ADDI .x27 .t0 (.int64 0)⟩, 4, .t0, .x0, true, false, some .x27⟩
      (by omega) hnt1 hnp1 rfl (him1 2 (by decide)) rfl rfl]
    rw [stepCoreCleanOp_mv_deviceWrite 1 c1_2 _ _ .x27 .t0 4 (by decide) rfl (by decide),
      vec4_set_set_same_ev]
    dsimp only [applyDeviceWrite, c1_2, c1_3, s1, BioRegs.get, BioRegs.set]; rfl
  -- Phase 2: `k₁` premature Core 1 polls block with zero state change
  have hp2 : runTrace s1 (List.replicate k₁ (.coreStep 1)) = s1 :=
    (eventSyncProg_blocks_before_signal s1 e k₁ 0#30 hen1 him1
      (by simp only [s1, Vec4.get_set_same]; exact hnt1)
      (by simp only [s1, Vec4.get_set_same]; exact hnp1)
      (by simp only [s1, Vec4.get_set_same]; rfl)
      (by simp only [s1, Vec4.get_set_same]; rfl) hclr).2
  -- Phase 3: Core 0 pushes `v` to FIFO 0 and computes `1 <<< e` (not yet signaled!)
  have hf0w : (s0.shared.fifos.get 0).writable = true := by
    unfold BioFifo.writable; rw [hf0]; decide
  let sh2 : BioSharedState :=
    { s0.shared with
      fifos := s0.shared.fifos.set 0
        { entries := [v], lastRead := (s0.shared.fifos.get 0).lastRead } }
  let c0_1 : BioCoreState := { s0.cores.get 0 with pc := 4#32 }
  let c0_2 : BioCoreState := { c0_1 with pc := 8#32, regs := c0_1.regs.set .t0 1#32 }
  let c0_3 : BioCoreState := { c0_2 with pc := 12#32, regs := c0_2.regs.set .t0 m }
  let s2 : BioSystem := { s1 with cores := s1.cores.set 0 c0_3, shared := sh2 }
  have hs1_c0 : s1.cores.get 0 = s0.cores.get 0 :=
    Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0) _
  have hp3 : runTrace s1 (List.replicate 3 (.coreStep 0)) = s2 := by
    change (stepSystem (stepSystem (stepSystem s1 (.coreStep 0)).1
      (.coreStep 0)).1 (.coreStep 0)).1 = s2
    have h1 : (stepSystem s1 (.coreStep 0)).1 =
        { s1 with cores := s1.cores.set 0 c0_1, shared := sh2 } := by
      unfold stepSystem
      simp only [s1, hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs1_c0]
      rw [stepCore_eq_clean_of_word_ev 0 (s0.cores.get 0) s0.shared _ 0 _
        ⟨⟨.ADDI .x16 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x16⟩
        (by omega) hnt0 hnp0 hpc0 (him0 0 (by decide)) rfl rfl]
      have hcl : stepCoreCleanOp 0 (s0.cores.get 0) s0.shared {}
          (.ADDI .x16 .a0 (.int64 0)) 4 = _ :=
        stepCoreCleanOp_mv_pushFifo_ok 0 (s0.cores.get 0) s0.shared {} 0 .a0 4 (by decide) hf0w
      dsimp only; rw [hcl, hpc0]
      dsimp only [BioRegs.get, BioFifo.push, sh2, c0_1]
      rw [hv, hf0w]; simp only [↓reduceIte, hf0]; rfl
    rw [h1]
    have h2 : (stepSystem { s1 with cores := s1.cores.set 0 c0_1, shared := sh2 }
        (.coreStep 0)).1 = { s1 with cores := s1.cores.set 0 c0_2, shared := sh2 } := by
      unfold stepSystem
      simp only [s1, hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
      rw [stepCore_eq_clean_of_word_ev 0 c0_1 sh2 _ 1 _
        ⟨⟨.ADDI .t0 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .t0⟩
        (by omega) hnt0 hnp0 rfl (him0 1 (by decide)) rfl rfl]
      rw [stepCoreCleanOp_addi_x0 0 c0_1 sh2 _ .t0 1 4 (by decide) (by decide),
        vec4_set_set_same_ev]
      dsimp only [c0_1, c0_2]; rfl
    rw [h2]
    unfold stepSystem
    simp only [s1, hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [stepCore_eq_clean_of_word_ev 0 c0_2 sh2 _ 2 _
      ⟨⟨.SLL .t0 .t0 .a1⟩, 4, .t0, .a1, true, true, some .t0⟩
      (by omega) hnt0 hnp0 rfl (him0 2 (by decide)) rfl rfl]
    rw [stepCoreCleanOp_sll_lt16 0 c0_2 sh2 _ .t0 .t0 .a1 4
      (by decide) (by decide) (by decide) (by decide), vec4_set_set_same_ev]
    dsimp only [c0_2, c0_1, c0_3, s2, m, BioRegs.get, BioRegs.set]; rw [he0, heMod]; rfl
  -- Phase 4: `k₂` additional Core 1 polls STILL block even after FIFO 0 holds `v`!
  have hs2_c1 : s2.cores.get 1 = c1_3 := by
    simp only [s2, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1), s1, Vec4.get_set_same]
  have hp4 : runTrace s2 (List.replicate k₂ (.coreStep 1)) = s2 :=
    (eventSyncProg_blocks_before_signal s2 e k₂ 0#30 hen1 him1
      (by rw [hs2_c1]; exact hnt1) (by rw [hs2_c1]; exact hnp1)
      (by rw [hs2_c1]) (by rw [hs2_c1]) hclr).2
  -- Phase 5: Core 0 signals event bit `e` via `x28`
  let evSet : BitVec 24 := s0.shared.eventBits ||| m.extractLsb' 0 24
  let sh3 : BioSharedState := { sh2 with eventBits := evSet }
  let c0_4 : BioCoreState := { c0_3 with pc := 16#32 }
  let s3 : BioSystem := { s2 with cores := s2.cores.set 0 c0_4, shared := sh3 }
  have hp5 : (stepSystem s2 (.coreStep 0)).1 = s3 := by
    unfold stepSystem
    simp only [s2, s1, hen0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [stepCore_eq_clean_of_word_ev 0 c0_3 sh2 _ 3 _
      ⟨⟨.ADDI .x28 .t0 (.int64 0)⟩, 4, .t0, .x0, true, false, some .x28⟩
      (by omega) hnt0 hnp0 rfl (him0 3 (by decide)) rfl rfl]
    rw [stepCoreCleanOp_mv_deviceWrite 0 c0_3 sh2 _ .x28 .t0 4 (by decide) rfl (by decide),
      vec4_set_set_same_ev]
    dsimp only [applyDeviceWrite, c0_3, c0_4, sh2, sh3, s3, evSet, BioRegs.get, BioRegs.set]; rfl
  -- Phase 6: Core 1 wakes (`x30`), clears bit `e` (`x29`), pops `v` (`x16`)
  have ⟨haggNz, haggBit⟩ := eventMask_and_agg_ne_zero sh2 e
  let c1_4 : BioCoreState :=
    { c1_3 with pc := 16#32, regs := c1_3.regs.set .a2 sh3.aggregatedEvents }
  let c1_5 : BioCoreState := { c1_4 with pc := 20#32 }
  let sh4 : BioSharedState := { sh2 with eventBits := s0.shared.eventBits }
  let c1_6 : BioCoreState := { c1_5 with pc := 24#32, regs := c1_5.regs.set .a0 v }
  let sh5 : BioSharedState :=
    { sh4 with fifos := sh4.fifos.set 0 { entries := [], lastRead := v } }
  let s4 : BioSystem := { s3 with cores := s3.cores.set 1 c1_6, shared := sh5 }
  have hs3_c1 : s3.cores.get 1 = c1_3 := by
    simp only [s3, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1), hs2_c1]
  have hp6 : runTrace s3 (List.replicate 3 (.coreStep 1)) = s4 := by
    change (stepSystem (stepSystem (stepSystem s3 (.coreStep 1)).1
      (.coreStep 1)).1 (.coreStep 1)).1 = s4
    have h1 : (stepSystem s3 (.coreStep 1)).1 = { s3 with cores := s3.cores.set 1 c1_4 } := by
      unfold stepSystem
      simp only [s3, s2, s1, hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs3_c1]
      rw [stepCore_eq_clean_of_word_ev 1 c1_3 sh3 _ 3 _
        ⟨⟨.ADDI .a2 .x30 (.int64 0)⟩, 4, .x30, .x0, true, false, some .a2⟩
        (by omega) hnt1 hnp1 rfl (him1 3 (by decide)) rfl rfl]
      rw [stepCoreCleanOp_eventWait_ok 1 c1_3 sh3 _ .a2 4 (by decide) (by decide)
        (Or.inr haggNz)]
      dsimp only [c1_3, c1_4]; rfl
    rw [h1]
    have h2 : (stepSystem { s3 with cores := s3.cores.set 1 c1_4 } (.coreStep 1)).1 =
        { s3 with cores := s3.cores.set 1 c1_5, shared := sh4 } := by
      unfold stepSystem
      simp only [s3, s2, s1, hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
      rw [stepCore_eq_clean_of_word_ev 1 c1_4 sh3 _ 4 _
        ⟨⟨.ADDI .x29 .t0 (.int64 0)⟩, 4, .t0, .x0, true, false, some .x29⟩
        (by omega) hnt1 hnp1 rfl (him1 4 (by decide)) rfl rfl]
      rw [stepCoreCleanOp_mv_deviceWrite 1 c1_4 sh3 _ .x29 .t0 4 (by decide) rfl (by decide),
        vec4_set_set_same_ev]
      dsimp only [applyDeviceWrite, sh3, sh4, sh2, c1_4, c1_5, c1_3, c1_2, BioRegs.get,
        BioRegs.set, evSet]
      rw [eventBits_set_clear_restore s0.shared.eventBits e hclr]; rfl
    rw [h2]
    have hf0r : (sh4.fifos.get 0).readable = true := by
      unfold BioFifo.readable; simp only [sh4, sh2, Vec4.get_set_same]; rfl
    unfold stepSystem
    simp only [s3, s2, s1, hen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    rw [stepCore_eq_clean_of_word_ev 1 c1_5 sh4 _ 5 _
      ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩
      (by omega) hnt1 hnp1 rfl (him1 5 (by decide)) rfl rfl]
    have hcl : stepCoreCleanOp 1 c1_5 sh4 {} (.ADDI .a0 .x16 (.int64 0)) 4 = _ :=
      stepCoreCleanOp_mv_popFifo_ok 1 c1_5 sh4 {} 0 .a0 4 (by decide) (by decide) hf0r
    dsimp only; rw [hcl, vec4_set_set_same_ev]
    dsimp only [sh4, sh2, sh5, BioFifo.pop, c1_5, c1_6, s4]
    rw [Vec4.get_set_same]; rfl
  -- Combine all 6 phases
  have hrun : runTrace s0 (eventSyncHandshakeEvs k₁ k₂) = s4 := by
    unfold eventSyncHandshakeEvs
    simp only [runTrace, List.foldl_append]
    change runTrace (runTrace (runTrace (runTrace (runTrace
      (runTrace s0 (List.replicate 3 (.coreStep 1)))
      (List.replicate k₁ (.coreStep 1)))
      (List.replicate 3 (.coreStep 0)))
      (List.replicate k₂ (.coreStep 1)))
      [.coreStep 0]) (List.replicate 3 (.coreStep 1)) = s4
    rw [hp1, hp2, hp3, hp4]
    change runTrace (stepSystem s2 (.coreStep 0)).1 (List.replicate 3 (.coreStep 1)) = s4
    rw [hp5, hp6]
  have hs4_c0 : s4.cores.get 0 = c0_4 := by
    simp only [s4, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), s3, Vec4.get_set_same]
  have hs4_c1 : s4.cores.get 1 = c1_6 := by simp only [s4, Vec4.get_set_same]
  refine ⟨bioSystemSteps_of_runTrace_ev s0 _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun, hs4_c0]
  · rw [hrun, hs4_c0]; exact hnt0
  · rw [hrun, hs4_c1]
  · rw [hrun, hs4_c1]; exact hnt1
  · rw [hrun, hs4_c1]; exact haggBit
  · rw [hrun, hs4_c1]; rfl
  · rw [hrun]
  · rw [hrun]; change ((sh4.fifos.set 0 { entries := [], lastRead := v }).get 0).entries = []
    rw [Vec4.get_set_same]
  · rw [hrun]; change ((sh4.fifos.set 0 { entries := [], lastRead := v }).get 0).lastRead = v
    rw [Vec4.get_set_same]
  · rw [hrun]
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · change (sh4.fifos.set 0 _).get 1 = _
      rw [Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1)]
      exact Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1) _
    · change (sh4.fifos.set 0 _).get 2 = _
      rw [Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2)]
      exact Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2) _
    · change (sh4.fifos.set 0 _).get 3 = _
      rw [Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3)]
      exact Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3) _
    · intro cid h0 h1
      simp only [s4, s3, s2, s1]
      rw [Vec4.get_set_of_ne _ h1.symm, Vec4.get_set_of_ne _ h0.symm,
          Vec4.get_set_of_ne _ h0.symm, Vec4.get_set_of_ne _ h1.symm]

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Initial `BioSystem` for the concrete non-vacuity witness (`v = 0xCAFE_BABE`, `e = 7`,
background sticky event bit `0` set). -/
@[expose] def eventSyncWitnessS0 : BioSystem :=
  let sInit := runTrace BioSystem.init
    [ .host (.loadImem 0 0#10 eventSyncCore0Words)
    , .host (.loadImem 1 0#10 eventSyncCore1Words)
    , .host (.setEvents 0x00_0001#24)
    , .host (.setCoreCtrl 0b0011#4 0b0011#4) ]
  let c0 := { sInit.cores.get 0 with
    regs := ((sInit.cores.get 0).regs.set .a0 0xCAFE_BABE#32).set .a1 7#32 }
  let c1 := { sInit.cores.get 1 with
    regs := (sInit.cores.get 1).regs.set .a1 7#32 }
  { sInit with cores := (sInit.cores.set 0 c0).set 1 c1 }

/-- **Non-Vacuity Witness (`eventSyncProg_nonvacuous_witness`):**
Instantiates `eventSyncProg_handshake_spec` with payload `v = 0xCAFE_BABE#32`, event bit `e = 7`,
background sticky event bit `0` (`0x00_0001#24`), and `k₁ = 2`, `k₂ = 3` blocked polls! -/
theorem eventSyncProg_nonvacuous_witness :
    let sF := runTrace eventSyncWitnessS0 (eventSyncHandshakeEvs 2 3)
    (sF.cores.get 1).regs.get .a0 = 0xCAFE_BABE#32 ∧
    ((sF.cores.get 1).regs.get .a2).getLsbD 7 = true ∧
    sF.shared.eventBits = 0x00_0001#24 ∧
    (sF.shared.fifos.get 0).entries = [] := by
  have hs := eventSyncProg_handshake_spec eventSyncWitnessS0 0xCAFE_BABE#32 ⟨7, by decide⟩ 2 3
    (by decide) (by decide)
    (eventSyncCore0ImemLoaded_loadWords _) (eventSyncCore1ImemLoaded_loadWords _)
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) rfl
  refine ⟨hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.1, ?_, hs.2.2.2.2.2.2.2.2.1⟩
  rw [hs.2.2.2.2.2.2.2.1]; decide

/-! ## 5. Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.eventSyncProg_wellFormed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventSyncProg_wellFormed

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.eventSyncProg_blocks_before_signal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventSyncProg_blocks_before_signal

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.eventSyncProg_handshake_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventSyncProg_handshake_spec

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.eventSyncProg_nonvacuous_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventSyncProg_nonvacuous_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs
