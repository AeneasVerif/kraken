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
import LeanQbe.T.OpsLemmas

/-!
# Layer L5: Parameterized BDMA Filtered Memory Access & Isolation (`Programs.BdmaFilterProg`)

Verifies an errata-free BIO BDMA store-then-load firmware program (`sw a1, 0(a0); lw a2, 0(a0)`)
parameterized by an arbitrary symbolic aligned address `addr : BitVec 32`, arbitrary payload
`val : BitVec 32`, arbitrary host-programmed `FilterConfig`, and arbitrary protected memory
predicate `Protected : BitVec 30 → Prop`.

Main symbolic theorems (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`):
- `bdmaFilterProg_wellFormed`: passes Tier-1 `checkBioRefinableWords`, Tier-2 `checkBioWords`,
  and Tier-3 `checkBioPureRv32eWords`.
- `bdmaFilterProg_allowed_writes_target`: when `addr` is in the `mem` (`0x6000_0000/29`) or
  `peri` (`0x4000_0000/29`) BDMA window and inside any enabled host-programmed filter range
  slot `k : Fin 4`, external memory at `addr` updates to `val`, all other words are strictly
  unchanged, `lw` reads back `val`, and all other BIO state is framed.
- `bdmaFilterProg_disallowed_preserves_protected`: when `disableFilterMem = false` (for ANY
  `disableFilterPeri`, matching silicon erratum E11) and `addr` is outside all 4 filter ranges
  with `gutter ∉ Protected`, every word in `Protected` (and every non-gutter word) is strictly
  unchanged, `gutter` receives the redirected write `val`, and `lw` reads back `val` from the
  gutter.
- `bdmaFilterProg_unmapped_decerr_isolated`: for any aligned unmapped BDMA address, the write
  is dropped (`extMem` completely unchanged), the load returns `0#32`, and the core does not
  trap.
- `bdmaFilterProg_nonvacuous_witness`: concrete end-to-end witness covering allowed `mem`,
  disallowed `mem`, disallowed `peri` with `disableFilterPeri = true`, and unmapped `DECERR`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

open Kraken.RISCV
open Kraken.RISCV.Parser
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. BDMA Firmware Program & Static Errata-Freedom -/

/-- Parameterized BDMA store-and-readback firmware (`a0 = addr`, `a1 = val`):
- `0x00`: `sw a1, 0(a0)` — store `val` through BDMA crossbar + `axil_filter`
- `0x04`: `lw a2, 0(a0)` — load back from `addr` into `a2`. -/
@[expose] def bdmaFilterProg : Kraken.RISCV.Program := ⸨prog|
  sw  a1, 0(a0)
  lw  a2, 0(a0)
⸩

/-- Assembled 32-bit machine words for `bdmaFilterProg` (2 words). -/
@[expose] def bdmaFilterWords : List (BitVec 32) := bioAssembleWords! bdmaFilterProg

/-- Predicate: `im` holds `bdmaFilterWords` at words `0..1`. -/
@[expose] def bdmaFilterImemLoaded (im : Imem) : Prop :=
  ∀ (i : Nat) (h : i < bdmaFilterWords.length),
    im.readWord (BitVec.ofNat 10 i) = bdmaFilterWords[i]

/-- Any `im` loaded with `bdmaFilterWords` at word `0` satisfies `bdmaFilterImemLoaded`. -/
theorem bdmaFilterImemLoaded_loadWords (im : Imem) :
    bdmaFilterImemLoaded (im.loadWords 0#10 bdmaFilterWords) := by
  intro i hi
  have hlen : bdmaFilterWords.length = 2 := rfl
  rw [hlen] at hi
  match i, hi with
  | 0, _ | 1, _ => rfl

/-- **Static Well-Formedness (`bdmaFilterProg_wellFormed`):**
`bdmaFilterProg` assembles cleanly into 2 words satisfying Tier-1 `checkBioRefinableWords`,
Tier-2 `checkBioWords`, and Tier-3 `checkBioPureRv32eWords`. -/
theorem bdmaFilterProg_wellFormed :
    (bioAssembleWords bdmaFilterProg).isSome = true ∧
    bdmaFilterWords.length = 2 ∧
    checkBioWords bdmaFilterWords = true ∧
    checkBioRefinableWords bdmaFilterWords = true ∧
    checkBioPureRv32eWords bdmaFilterWords = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Whether `addr` lies in the BDMA AXI memory (`0x6000_0000/29`) or AHB peripheral
(`0x4000_0000/29`) aperture. -/
@[expose] def isBdmaWindowAddr (addr : BitVec 32) : Prop :=
  addr.extractLsb' 29 3 = 0b011#3 ∨ addr.extractLsb' 29 3 = 0b010#3

/-- Gutter address selected by `axil_filter` for an address in the BDMA `mem` or `peri` window. -/
@[expose] def bdmaGutterOf (cfg : FilterConfig) (addr : BitVec 32) : BitVec 32 :=
  if addr.extractLsb' 29 3 == 0b011#3 then cfg.memGutter else cfg.periGutter

/-- Frame predicate for all BIO state other than `extMem` and core `cid`. -/
@[expose] def BdmaProgFrame (cid : CoreId) (s0 s1 : BioSystem) : Prop :=
  s1.shared.imems = s0.shared.imems ∧
  s1.shared.fifos = s0.shared.fifos ∧
  s1.shared.gpio = s0.shared.gpio ∧
  s1.shared.eventBits = s0.shared.eventBits ∧
  s1.shared.fifoEvents = s0.shared.fifoEvents ∧
  s1.shared.filter = s0.shared.filter ∧
  s1.shared.irqCfg = s0.shared.irqCfg ∧
  s1.coreEnabled = s0.coreEnabled ∧
  s1.quantumEpoch = s0.quantumEpoch ∧
  (∀ c' : CoreId, c' ≠ cid → s1.cores.get c' = s0.cores.get c')

/-! ## 2. Alignment, Word-Write, and Clean `SW`/`LW` Step Helpers -/

private theorem bv32_append_halves_bd (w : BitVec 32) :
    w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h16 : i < 16
  · simp only [h16, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
      Nat.zero_add, ↓reduceIte]
  · have hsub : 16 + (i - 16) = i := by omega
    simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb',
      show i - 16 < 16 by omega, decide_true, Bool.true_and, hsub]

private theorem vec4_set_set_same_bd {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem aligned_and_not_three {addr : BitVec 32} (hal : isAligned .W32 addr = true) :
    addr &&& ~~~3#32 = addr := by
  have h02 : addr.extractLsb' 0 2 = 0#2 := by
    unfold isAligned at hal; exact beq_iff_eq.mp hal
  have hb0 : addr.getLsbD 0 = false := by
    have h := congrArg (fun x : BitVec 2 => x.getLsbD 0) h02
    simp only [BitVec.getLsbD_extractLsb', show 0 < 2 by decide, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_zero] at h
    exact h
  have hb1 : addr.getLsbD 1 = false := by
    have h := congrArg (fun x : BitVec 2 => x.getLsbD 1) h02
    simp only [BitVec.getLsbD_extractLsb', show 1 < 2 by decide, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_zero] at h
    exact h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hlt2 : i < 2
  · have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [hb0, Bool.false_and]
    · simp only [hb1, Bool.false_and]
  · have hdiv : 3 / 2 ^ i = 0 := by
      apply Nat.div_eq_of_lt
      have : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega
      omega
    have h3 : (3#32).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show 3 % 2 ^ 32 = 3 from rfl, hdiv]; rfl
    simp only [hi, decide_true, h3, Bool.not_false, Bool.and_true]

private theorem mergeWordMask_allOnes (old v : BitVec 32) :
    mergeWordMask old v 0b1111#4 = v := by
  unfold mergeWordMask
  simp only [show (0b1111#4).getLsbD 0 = true from rfl,
    show (0b1111#4).getLsbD 1 = true from rfl,
    show (0b1111#4).getLsbD 2 = true from rfl,
    show (0b1111#4).getLsbD 3 = true from rfl, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h24 : i < 24
  · simp only [h24, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      by_cases h8 : i < 8
      · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
          Nat.zero_add]
      · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega,
          decide_true, Bool.true_and, show 8 + (i - 8) = i by omega]
    · simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega,
        decide_true, Bool.true_and, show 16 + (i - 16) = i by omega]
  · simp only [h24, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega,
      decide_true, Bool.true_and, show 24 + (i - 24) = i by omega]

private theorem writeMasked_full {n : Nat} (m : WordMem n) (a : BitVec n) (v : BitVec 32) :
    m.writeMasked a v 0b1111#4 = m.writeWord a v := by
  unfold WordMem.writeMasked
  simp only [show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    mergeWordMask_allOnes]

private theorem top3_ne_zero_nibble {addr : BitVec 32} (hw : isBdmaWindowAddr addr) :
    (addr.extractLsb' 28 4 == 0#4) = false := by
  apply beq_false_of_ne; intro heq
  rcases hw with hmem | hperi
  · have hb := congrArg (fun x : BitVec 4 => x.getLsbD 1) heq
    have hb2 := congrArg (fun x : BitVec 3 => x.getLsbD 0) hmem
    simp at hb hb2; rw [hb] at hb2; cases hb2
  · have hb := congrArg (fun x : BitVec 4 => x.getLsbD 2) heq
    have hb2 := congrArg (fun x : BitVec 3 => x.getLsbD 1) hperi
    simp at hb hb2; rw [hb] at hb2; cases hb2

private theorem filterAllows_of_range {cfg : FilterConfig} {addr : BitVec 32} {k : Fin 4}
    (hmatch : filterRangeMatches (cfg.rangeAt k) (addr.extractLsb' 12 20) = true) :
    filterAllows cfg addr = true := by
  unfold filterAllows
  rcases k with ⟨nk, hk⟩
  match nk, hk with
  | 0, _ => change filterRangeMatches cfg.r0 _ = true at hmatch; simp [hmatch]
  | 1, _ => change filterRangeMatches cfg.r1 _ = true at hmatch; simp [hmatch]
  | 2, _ => change filterRangeMatches cfg.r2 _ = true at hmatch; simp [hmatch]
  | 3, _ => change filterRangeMatches cfg.r3 _ = true at hmatch; simp [hmatch]

private theorem filterAllows_false_of_all_denied {cfg : FilterConfig} {addr : BitVec 32}
    (hdis : cfg.disableFilterMem = false)
    (hnone : ∀ k : Fin 4, filterRangeMatches (cfg.rangeAt k) (addr.extractLsb' 12 20) = false) :
    filterAllows cfg addr = false := by
  unfold filterAllows
  have h0 : filterRangeMatches cfg.r0 (addr.extractLsb' 12 20) = false := hnone 0
  have h1 : filterRangeMatches cfg.r1 (addr.extractLsb' 12 20) = false := hnone 1
  have h2 : filterRangeMatches cfg.r2 (addr.extractLsb' 12 20) = false := hnone 2
  have h3 : filterRangeMatches cfg.r3 (addr.extractLsb' 12 20) = false := hnone 3
  simp [hdis, h0, h1, h2, h3]

private theorem mem_loadInt_empty_none_4_bd (addr : BitVec 32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

private theorem stepCoreCleanOp_sw_aligned_bd (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rs2 base : Reg) (sz : Nat)
    (h1 : base.toNat < 16) (h2 : rs2.toNat < 16)
    (hal : isAligned .W32 (core.regs.get base) = true) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.SW rs2 { base := base, offset := .int64 0 }) sz =
      ({ core with pc := nextPc },
       bioWriteWord32 cid shared (core.regs.get base) (core.regs.get rs2), .stepped) := by
  have hm1 : fifoMaskOfReg base = 0#4 := by cases base <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some base == some .x30) = false := by
    cases base <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false := by
    cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hrb :
      checkArchReadBlock core shared (.SW rs2 { base := base, offset := .int64 0 }) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have hmask : archFifoRdMask (.SW rs2 { base := base, offset := .int64 0 }) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have heval : archEvalRegs cid core shared env (.SW rs2 { base := base, offset := .int64 0 }) =
      core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(base.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, hmask, show popMaskedFifos shared 0#4 = shared from rfl, heval]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.store, MemExpr.eval, ConstExpr.interp!,
    MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, Config.bits, Xlen.bits]
  simp only [BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hal,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hreq : ∀ (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32),
      evalBioEffects cid shared (Kraken.require_access .require_write_access a b ok) =
        evalBioEffects cid shared (ok ()) := fun _ _ _ => by
    dsimp only [Kraken.require_access]; split <;> rfl
  rw [hreq, mem_loadInt_empty_none_4_bd]
  dsimp only [evalBioEffects]
  simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

private theorem stepCoreCleanOp_lw_aligned_bd (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd base : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : base.toNat < 16)
    (hal : isAligned .W32 (core.regs.get base) = true) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.LW rd { base := base, offset := .int64 0 }) sz =
      ({ core with
          pc := nextPc
          regs := core.regs.set rd (bioReadWord32 cid shared (core.regs.get base)) },
       shared, .stepped) := by
  have hm1 : fifoMaskOfReg base = 0#4 := by cases base <;> first | rfl | exact absurd h1 (by decide)
  have he1 : (some base == some .x30) = false := by
    cases base <;> first | rfl | exact absurd h1 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb :
      checkArchReadBlock core shared (.LW rd { base := base, offset := .int64 0 }) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have hmask : archFifoRdMask (.LW rd { base := base, offset := .int64 0 }) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have heval : archEvalRegs cid core shared env (.LW rd { base := base, offset := .int64 0 }) =
      core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(base.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, hmask, show popMaskedFifos shared 0#4 = shared from rfl, heval]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.load, MemExpr.eval, ConstExpr.interp!,
    MachineData.setReg, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
    Config.bits, Xlen.bits]
  simp only [BioRegs.toRegFile_get_lt16 _ h1,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hal,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hreq : ∀ (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32),
      evalBioEffects cid shared (Kraken.require_access .require_read_access a b ok) =
        evalBioEffects cid shared (ok ()) := fun _ _ _ => by
    dsimp only [Kraken.require_access]; split <;> rfl
  rw [hreq, mem_loadInt_empty_none_4_bd]
  dsimp only [evalBioEffects]
  simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, hrdne, Option.map_some,
    show isFenceOp (.LW rd { base := base, offset := .int64 0 }) = false from rfl,
    RegFile.get_set_same _ hrd0 _, hcw, hdw]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc, show ∀ x : BitVec 32, x.signExtend 32 = x from fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]

private theorem fetch_bdma_word (cid : CoreId) (sh : BioSharedState) (idx : Nat) (hidx : idx < 2)
    (him : bdmaFilterImemLoaded (sh.imems.get cid)) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (4 * idx) &&& ~~~1#32) =
      (bdmaFilterWords[idx]'(hidx)).extractLsb' 0 16 ∧
    bioFetchWord32 cid sh (BitVec.ofNat 32 (4 * idx) &&& ~~~1#32) =
      bdmaFilterWords[idx]'(hidx) := by
  have hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = bdmaFilterWords[idx]'(hidx) :=
    him idx hidx
  match idx, hidx with
  | 0, _ =>
    have hr0 : bioReadWord32 cid sh 0#32 = bdmaFilterWords[0]'(by decide) := by
      unfold bioReadWord32; rw [routeAddr_localRam_of_lt_0x1000 _ _ (by decide)]; exact hw
    have hr2 : bioReadWord32 cid sh (0#32 + 2#32) = bdmaFilterWords[0]'(by decide) := by
      unfold bioReadWord32; rw [routeAddr_localRam_of_lt_0x1000 _ _ (by decide)]; exact hw
    change bioFetchHalf cid sh 0#32 = _ ∧ bioFetchWord32 cid sh 0#32 = _
    unfold bioFetchHalf bioFetchWord32 bioReadHalf
    rw [hr0, hr2]; exact ⟨rfl, bv32_append_halves_bd _⟩
  | 1, _ =>
    have hr0 : bioReadWord32 cid sh 4#32 = bdmaFilterWords[1]'(by decide) := by
      unfold bioReadWord32; rw [routeAddr_localRam_of_lt_0x1000 _ _ (by decide)]; exact hw
    have hr2 : bioReadWord32 cid sh (4#32 + 2#32) = bdmaFilterWords[1]'(by decide) := by
      unfold bioReadWord32; rw [routeAddr_localRam_of_lt_0x1000 _ _ (by decide)]; exact hw
    change bioFetchHalf cid sh 4#32 = _ ∧ bioFetchWord32 cid sh 4#32 = _
    unfold bioFetchHalf bioFetchWord32 bioReadHalf
    rw [hr0, hr2]; exact ⟨rfl, bv32_append_halves_bd _⟩

/-- Unified 2-step execution lemma for `bdmaFilterProg` (`sw a1, 0(a0); lw a2, 0(a0)`) on any
aligned address `addr` that does NOT route into local IMEM (i.e. `routeAddr ≠ .localRam`),
so `imems` is strictly preserved across the store. -/
private theorem bdmaFilterProg_exec_two_steps (s0 : BioSystem) (cid : CoreId)
    (addr val : BitVec 32)
    (hen : s0.coreEnabled.get cid = true)
    (him : bdmaFilterImemLoaded (s0.shared.imems.get cid))
    (hnt : (s0.cores.get cid).trapped = false)
    (hnp : (s0.cores.get cid).pendingWb = none)
    (hpc : (s0.cores.get cid).pc = 0#32)
    (ha0 : (s0.cores.get cid).regs.X10 = addr)
    (ha1 : (s0.cores.get cid).regs.X11 = val)
    (hal : isAligned .W32 addr = true)
    (hsh_imem : (bioWriteWord32 cid s0.shared addr val).imems = s0.shared.imems) :
    let sh1 := bioWriteWord32 cid s0.shared addr val
    let c2 := { s0.cores.get cid with
      pc := 8#32
      regs := (s0.cores.get cid).regs.set .a2 (bioReadWord32 cid sh1 addr) }
    let s2 : BioSystem := { s0 with cores := s0.cores.set cid c2, shared := sh1 }
    runTrace s0 [.coreStep cid, .coreStep cid] = s2 ∧
    BioSystemSteps [.coreStep cid, .coreStep cid] s0 s2 := by
  dsimp only
  let sh1 := bioWriteWord32 cid s0.shared addr val
  let c1 : BioCoreState := { s0.cores.get cid with pc := 4#32 }
  let c2 : BioCoreState :=
    { s0.cores.get cid with
      pc := 8#32
      regs := (s0.cores.get cid).regs.set .a2 (bioReadWord32 cid sh1 addr) }
  let s1 : BioSystem := { s0 with cores := s0.cores.set cid c1, shared := sh1 }
  let s2 : BioSystem := { s0 with cores := s0.cores.set cid c2, shared := sh1 }
  have hs1 : (stepSystem s0 (.coreStep cid)).1 = s1 := by
    unfold stepSystem; simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ⟨hfh, hfw⟩ := fetch_bdma_word cid s0.shared 0 (by omega) him
    have hdec : bioDecode (bioFetchHalf cid s0.shared ((s0.cores.get cid).pc &&& ~~~1#32))
        (bioFetchWord32 cid s0.shared ((s0.cores.get cid).pc &&& ~~~1#32)) =
        some ⟨⟨.SW .a1 { base := .a0, offset := .int64 0 }⟩, 4, .a0, .a1, true, true, none⟩ := by
      rw [hpc, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl, hfh, hfw]; rfl
    rw [stepCore_eq_clean_of_wellFormed cid _ _ _ hnt hnp hdec rfl]
    rw [stepCoreCleanOp_sw_aligned_bd cid _ _ _ .a1 .a0 4 (by decide) (by decide)
      (by dsimp only [BioRegs.get]; rw [ha0]; exact hal)]
    dsimp only [BioRegs.get, c1, sh1, s1]; rw [hpc, ha0, ha1]; rfl
  have him1 : bdmaFilterImemLoaded (sh1.imems.get cid) := by rw [hsh_imem]; exact him
  have hs2 : (stepSystem s1 (.coreStep cid)).1 = s2 := by
    unfold stepSystem
    simp only [s1, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
    have ⟨hfh, hfw⟩ := fetch_bdma_word cid sh1 1 (by omega) him1
    have hdec : bioDecode (bioFetchHalf cid sh1 (c1.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh1 (c1.pc &&& ~~~1#32)) =
        some ⟨⟨.LW .a2 { base := .a0, offset := .int64 0 }⟩, 4, .a0, .x0,
              true, false, some .a2⟩ := by
      change bioDecode (bioFetchHalf cid sh1 (4#32 &&& ~~~1#32))
        (bioFetchWord32 cid sh1 (4#32 &&& ~~~1#32)) = _
      rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl, hfh, hfw]; rfl
    rw [stepCore_eq_clean_of_wellFormed cid c1 sh1 _ hnt hnp hdec rfl]
    rw [stepCoreCleanOp_lw_aligned_bd cid c1 sh1 _ .a2 .a0 4 (by decide) (by decide) (by decide)
      (by dsimp only [c1, BioRegs.get]; rw [ha0]; exact hal), vec4_set_set_same_bd]
    dsimp only [c1, c2, BioRegs.get]; rw [ha0]; rfl
  have hrun : runTrace s0 [.coreStep cid, .coreStep cid] = s2 := by
    change (stepSystem (stepSystem s0 (.coreStep cid)).1 (.coreStep cid)).1 = s2
    rw [hs1, hs2]
  exact ⟨hrun, .cons hs1 (.cons hs2 (.nil s2))⟩

/-! ## 3. Symbolic Allowed-Access, Disallowed-Isolation, and Unmapped-DECERR Theorems -/

/-- **BDMA Allowed Write & Readback Theorem (`bdmaFilterProg_allowed_writes_target`):**
For ANY core `cid`, ANY aligned `addr` in the BDMA `mem` (`0x6000_0000/29`) or `peri`
(`0x4000_0000/29`) window, and ANY symbolic payload `val : BitVec 32`: whenever `addr` lies
inside an enabled host-programmed filter range slot `k : Fin 4`:
- External memory at `addr[31:2]` updates to `val`,
- Every other external memory address `w ≠ addr[31:2]` is strictly unchanged,
- Core `cid` reads back exact `val` into `a2` with `pc = 8#32`, `trapped = false`, and
- All other BIO state (`BdmaProgFrame`) is strictly preserved! -/
theorem bdmaFilterProg_allowed_writes_target (s0 : BioSystem) (cid : CoreId)
    (addr val : BitVec 32) (k : Fin 4)
    (hen : s0.coreEnabled.get cid = true)
    (him : bdmaFilterImemLoaded (s0.shared.imems.get cid))
    (hnt : (s0.cores.get cid).trapped = false)
    (hnp : (s0.cores.get cid).pendingWb = none)
    (hpc : (s0.cores.get cid).pc = 0#32)
    (ha0 : (s0.cores.get cid).regs.X10 = addr)
    (ha1 : (s0.cores.get cid).regs.X11 = val)
    (hal : isAligned .W32 addr = true)
    (hwin : isBdmaWindowAddr addr)
    (hmatch : filterRangeMatches (s0.shared.filter.rangeAt k) (addr.extractLsb' 12 20) = true) :
    let sFinal := runTrace s0 [.coreStep cid, .coreStep cid]
    BioSystemSteps [.coreStep cid, .coreStep cid] s0 sFinal ∧
    sFinal.shared.extMem.readWord (addr.extractLsb' 2 30) = val ∧
    (∀ w : BitVec 30, w ≠ addr.extractLsb' 2 30 →
      sFinal.shared.extMem.readWord w = s0.shared.extMem.readWord w) ∧
    (sFinal.cores.get cid).regs.get .a2 = val ∧
    (sFinal.cores.get cid).pc = 8#32 ∧
    (sFinal.cores.get cid).trapped = false ∧
    BdmaProgFrame cid s0 sFinal := by
  have halign : addr &&& ~~~3#32 = addr := aligned_and_not_three hal
  have hne0 : (addr.extractLsb' 28 4 == 0#4) = false := top3_ne_zero_nibble hwin
  have hall : filterAllows s0.shared.filter addr = true := filterAllows_of_range hmatch
  have hroute :
      routeAddr s0.shared.filter addr = .bdmaMem addr false ∨
      routeAddr s0.shared.filter addr = .bdmaPeri addr false := by
    unfold routeAddr; dsimp only; rw [halign, hne0]
    rcases hwin with hmem | hperi
    · left; rw [hmem, show (0b011#3 == 0b010#3) = false from rfl,
        show (0b011#3 == 0b011#3) = true from rfl, hall]; rfl
    · right; rw [hperi, show (0b010#3 == 0b010#3) = true from rfl, hall]; rfl
  have hwr : bioWriteWord32 cid s0.shared addr val =
      { s0.shared with extMem := s0.shared.extMem.writeWord (addr.extractLsb' 2 30) val } := by
    unfold bioWriteWord32 bioWriteMasked
    rcases hroute with hr | hr <;> (rw [hr]; simp only [writeMasked_full])
  have hrd : bioReadWord32 cid (bioWriteWord32 cid s0.shared addr val) addr = val := by
    rw [hwr]; unfold bioReadWord32
    rcases hroute with hr | hr <;> (rw [hr]; exact WordMem.readWord_writeWord_same _ _ _)
  have ⟨hrun, hsteps⟩ := bdmaFilterProg_exec_two_steps s0 cid addr val hen him hnt hnp hpc
    ha0 ha1 hal (by rw [hwr])
  dsimp only
  rw [hrun]
  refine ⟨hsteps, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hwr]; exact WordMem.readWord_writeWord_same _ _ _
  · intro w hne; simp only [hwr]; exact WordMem.readWord_writeWord_ne _ hne.symm val
  · simp only [Vec4.get_set_same, hrd]; exact BioRegs.get_set_same _ (by decide) (by decide) _
  · simp only [Vec4.get_set_same]
  · simp only [Vec4.get_set_same]; exact hnt
  · refine ⟨by rw [hwr], by rw [hwr], by rw [hwr], by rw [hwr], by rw [hwr],
      by rw [hwr], by rw [hwr], rfl, rfl, fun c' hne => Vec4.get_set_of_ne _ hne.symm _⟩

/-- **BDMA Disallowed Isolation & Gutter-Redirection Theorem
(`bdmaFilterProg_disallowed_preserves_protected`):**
For ANY core `cid`, ANY `FilterConfig` with `disableFilterMem = false` (and arbitrary
`disableFilterPeri`, matching silicon erratum E11!), ANY protected word-address set
`Protected : BitVec 30 → Prop`, and ANY aligned `addr` in the BDMA `mem` or `peri` window
outside ALL 4 host-programmed filter ranges, assuming `gutter ∉ Protected`:
- **Protected isolation:** EVERY word in `Protected` is strictly unchanged!
- **Exact non-gutter preservation:** EVERY word `w ≠ gutter[31:2]` is strictly unchanged!
- **Gutter redirection:** `gutter[31:2]` receives `val`, and `lw` reads back `val` from the
  gutter with zero trap!
- All other BIO state (`BdmaProgFrame`) is strictly preserved! -/
theorem bdmaFilterProg_disallowed_preserves_protected (s0 : BioSystem) (cid : CoreId)
    (Protected : BitVec 30 → Prop) (addr val : BitVec 32)
    (hen : s0.coreEnabled.get cid = true)
    (him : bdmaFilterImemLoaded (s0.shared.imems.get cid))
    (hnt : (s0.cores.get cid).trapped = false)
    (hnp : (s0.cores.get cid).pendingWb = none)
    (hpc : (s0.cores.get cid).pc = 0#32)
    (ha0 : (s0.cores.get cid).regs.X10 = addr)
    (ha1 : (s0.cores.get cid).regs.X11 = val)
    (hal : isAligned .W32 addr = true)
    (hwin : isBdmaWindowAddr addr)
    (hdis : s0.shared.filter.disableFilterMem = false)
    (hdeny : ∀ k : Fin 4,
      filterRangeMatches (s0.shared.filter.rangeAt k) (addr.extractLsb' 12 20) = false)
    (hgutter : ¬ Protected ((bdmaGutterOf s0.shared.filter addr).extractLsb' 2 30)) :
    let gutter := bdmaGutterOf s0.shared.filter addr
    let sFinal := runTrace s0 [.coreStep cid, .coreStep cid]
    BioSystemSteps [.coreStep cid, .coreStep cid] s0 sFinal ∧
    (∀ w : BitVec 30, Protected w →
      sFinal.shared.extMem.readWord w = s0.shared.extMem.readWord w) ∧
    (∀ w : BitVec 30, w ≠ gutter.extractLsb' 2 30 →
      sFinal.shared.extMem.readWord w = s0.shared.extMem.readWord w) ∧
    sFinal.shared.extMem.readWord (gutter.extractLsb' 2 30) = val ∧
    (sFinal.cores.get cid).regs.get .a2 = val ∧
    (sFinal.cores.get cid).pc = 8#32 ∧
    (sFinal.cores.get cid).trapped = false ∧
    BdmaProgFrame cid s0 sFinal := by
  have halign : addr &&& ~~~3#32 = addr := aligned_and_not_three hal
  have hfl : filterAllows s0.shared.filter (addr &&& ~~~3#32) = false := by
    rw [halign]; exact filterAllows_false_of_all_denied hdis hdeny
  let gutter := bdmaGutterOf s0.shared.filter addr
  have hroute :
      routeAddr s0.shared.filter addr = .bdmaMem gutter true ∨
      routeAddr s0.shared.filter addr = .bdmaPeri gutter true := by
    rcases hwin with hmem | hperi
    · left
      have hg : gutter = s0.shared.filter.memGutter := by
        dsimp only [gutter, bdmaGutterOf]; rw [hmem]; rfl
      rw [hg]
      exact routeAddr_filtered_mem_gutter s0.shared.filter addr (by rw [halign]; exact hmem) hfl
    · right
      have hg : gutter = s0.shared.filter.periGutter := by
        dsimp only [gutter, bdmaGutterOf]; rw [hperi]; rfl
      rw [hg]
      exact routeAddr_filtered_peri_gutter s0.shared.filter addr (by rw [halign]; exact hperi) hfl
  have hwr : bioWriteWord32 cid s0.shared addr val =
      { s0.shared with extMem := s0.shared.extMem.writeWord (gutter.extractLsb' 2 30) val } := by
    unfold bioWriteWord32 bioWriteMasked
    rcases hroute with hr | hr <;> (rw [hr]; simp only [writeMasked_full])
  have hrd : bioReadWord32 cid (bioWriteWord32 cid s0.shared addr val) addr = val := by
    rw [hwr]; unfold bioReadWord32
    rcases hroute with hr | hr <;> (rw [hr]; exact WordMem.readWord_writeWord_same _ _ _)
  have ⟨hrun, hsteps⟩ := bdmaFilterProg_exec_two_steps s0 cid addr val hen him hnt hnp hpc
    ha0 ha1 hal (by rw [hwr])
  dsimp only
  rw [hrun]
  refine ⟨hsteps, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hne : gutter.extractLsb' 2 30 ≠ w := fun heq => hgutter (heq ▸ hw)
    simp only [hwr]; exact WordMem.readWord_writeWord_ne _ hne val
  · intro w hne; simp only [hwr]; exact WordMem.readWord_writeWord_ne _ hne.symm val
  · simp only [hwr]; exact WordMem.readWord_writeWord_same _ _ _
  · simp only [Vec4.get_set_same, hrd]; exact BioRegs.get_set_same _ (by decide) (by decide) _
  · simp only [Vec4.get_set_same]
  · simp only [Vec4.get_set_same]; exact hnt
  · refine ⟨by rw [hwr], by rw [hwr], by rw [hwr], by rw [hwr], by rw [hwr],
      by rw [hwr], by rw [hwr], rfl, rfl, fun c' hne => Vec4.get_set_of_ne _ hne.symm _⟩

/-- **Unmapped BDMA `DECERR` Isolation Theorem (`bdmaFilterProg_unmapped_decerr_isolated`):**
For ANY aligned unmapped BDMA address (`addr[31:28] ≠ 0`, `addr[31:29] ∉ {0b010, 0b011}`),
`bdmaFilterProg` drops the store (leaving the ENTIRE `extMem` strictly unchanged), reads `0#32`
into `a2`, and does not trap! -/
theorem bdmaFilterProg_unmapped_decerr_isolated (s0 : BioSystem) (cid : CoreId)
    (addr val : BitVec 32)
    (hen : s0.coreEnabled.get cid = true)
    (him : bdmaFilterImemLoaded (s0.shared.imems.get cid))
    (hnt : (s0.cores.get cid).trapped = false)
    (hnp : (s0.cores.get cid).pendingWb = none)
    (hpc : (s0.cores.get cid).pc = 0#32)
    (ha0 : (s0.cores.get cid).regs.X10 = addr)
    (ha1 : (s0.cores.get cid).regs.X11 = val)
    (hal : isAligned .W32 addr = true)
    (hne0 : addr.extractLsb' 28 4 ≠ 0#4)
    (hneP : addr.extractLsb' 29 3 ≠ 0b010#3)
    (hneM : addr.extractLsb' 29 3 ≠ 0b011#3) :
    let sFinal := runTrace s0 [.coreStep cid, .coreStep cid]
    BioSystemSteps [.coreStep cid, .coreStep cid] s0 sFinal ∧
    sFinal.shared.extMem = s0.shared.extMem ∧
    (sFinal.cores.get cid).regs.get .a2 = 0#32 ∧
    (sFinal.cores.get cid).pc = 8#32 ∧
    (sFinal.cores.get cid).trapped = false ∧
    BdmaProgFrame cid s0 sFinal := by
  have halign : addr &&& ~~~3#32 = addr := aligned_and_not_three hal
  have hroute : routeAddr s0.shared.filter addr = .bdmaUnmapped := by
    unfold routeAddr; dsimp only
    rw [halign, beq_false_of_ne hne0, beq_false_of_ne hneP, beq_false_of_ne hneM]; rfl
  have hwr : bioWriteWord32 cid s0.shared addr val = s0.shared :=
    bioWriteMasked_unmapped_noop cid s0.shared addr val 0b1111#4 hroute
  have hrd : bioReadWord32 cid (bioWriteWord32 cid s0.shared addr val) addr = 0#32 := by
    rw [hwr]; exact bioReadWord32_unmapped_zero cid s0.shared addr hroute
  have ⟨hrun, hsteps⟩ := bdmaFilterProg_exec_two_steps s0 cid addr val hen him hnt hnp hpc
    ha0 ha1 hal (by rw [hwr])
  dsimp only
  rw [hrun]
  refine ⟨hsteps, by rw [hwr], ?_, ?_, ?_, ?_⟩
  · simp only [Vec4.get_set_same, hrd]; exact BioRegs.get_set_same _ (by decide) (by decide) _
  · simp only [Vec4.get_set_same]
  · simp only [Vec4.get_set_same]; exact hnt
  · refine ⟨by rw [hwr], by rw [hwr], by rw [hwr], by rw [hwr], by rw [hwr],
      by rw [hwr], by rw [hwr], rfl, rfl, fun c' hne => Vec4.get_set_of_ne _ hne.symm _⟩

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Host filter config for the non-vacuity witness: whitelist `[0x6001_0000, 0x6001_2000)`,
gutters `0x6000_0F00` (mem) / `0x4000_0F00` (peri), `disableFilterMem = false`, and
`disableFilterPeri = true` (exercising silicon erratum E11!). -/
@[expose] def bdmaWitnessFilter : FilterConfig :=
  { r0 := { base := 0x60010#20, length := 2#20 }
    memGutter := 0x6000_0F00#32
    periGutter := 0x4000_0F00#32
    disableFilterMem := false
    disableFilterPeri := true }

/-- Build a witness `BioSystem` with `bdmaFilterProg` loaded on Core 0 and `a0 = addr, a1 = val`. -/
@[expose] def bdmaWitnessS0 (addr val : BitVec 32) : BioSystem :=
  let sInit := runTrace BioSystem.init
    [ .host (.loadImem 0 0#10 bdmaFilterWords)
    , .host (.configFilter bdmaWitnessFilter)
    , .host (.writeExtWord ((0x6002_0000#32).extractLsb' 2 30) 0x5555_AAAA#32)
    , .host (.writeExtWord ((0x4002_0000#32).extractLsb' 2 30) 0xAAAA_5555#32)
    , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
  let c0 := { sInit.cores.get 0 with
    regs := ((sInit.cores.get 0).regs.set .a0 addr).set .a1 val }
  { sInit with cores := sInit.cores.set 0 c0 }

/-- **Non-Vacuity Witness (`bdmaFilterProg_nonvacuous_witness`):**
Instantiates all three symbolic BDMA theorems on `bdmaWitnessFilter`:
1. Allowed `0x6001_0004` writes `0x1122_3344` and reads it back.
2. Disallowed `0x6002_0000` preserves protected `0x5555_AAAA` and redirects to `memGutter`.
3. Disallowed `0x4002_0000` (despite `disableFilterPeri = true`!) preserves protected
   `0xAAAA_5555` and redirects to `periGutter`.
4. Unmapped `0x2000_0000` drops the write and reads `0#32` with zero trap. -/
theorem bdmaFilterProg_nonvacuous_witness :
    let sAllow := runTrace (bdmaWitnessS0 0x6001_0004#32 0x1122_3344#32)
      [.coreStep 0, .coreStep 0]
    let sDenyM := runTrace (bdmaWitnessS0 0x6002_0000#32 0xDEAD_BEEF#32)
      [.coreStep 0, .coreStep 0]
    let sDenyP := runTrace (bdmaWitnessS0 0x4002_0000#32 0xFEED_FACE#32)
      [.coreStep 0, .coreStep 0]
    let sUnmap := runTrace (bdmaWitnessS0 0x2000_0000#32 0xBAD0_C0DE#32)
      [.coreStep 0, .coreStep 0]
    sAllow.shared.extMem.readWord ((0x6001_0004#32).extractLsb' 2 30) = 0x1122_3344#32 ∧
    (sAllow.cores.get 0).regs.get .a2 = 0x1122_3344#32 ∧
    sDenyM.shared.extMem.readWord ((0x6002_0000#32).extractLsb' 2 30) = 0x5555_AAAA#32 ∧
    sDenyM.shared.extMem.readWord ((0x6000_0F00#32).extractLsb' 2 30) = 0xDEAD_BEEF#32 ∧
    sDenyP.shared.extMem.readWord ((0x4002_0000#32).extractLsb' 2 30) = 0xAAAA_5555#32 ∧
    sDenyP.shared.extMem.readWord ((0x4000_0F00#32).extractLsb' 2 30) = 0xFEED_FACE#32 ∧
    sUnmap.shared.extMem.readWord ((0x6002_0000#32).extractLsb' 2 30) = 0x5555_AAAA#32 ∧
    (sUnmap.cores.get 0).regs.get .a2 = 0#32 := by
  have hAllow := bdmaFilterProg_allowed_writes_target
    (bdmaWitnessS0 0x6001_0004#32 0x1122_3344#32) 0 0x6001_0004#32 0x1122_3344#32 0
    (by decide) (bdmaFilterImemLoaded_loadWords _) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) (by decide)
  have hDenyM := bdmaFilterProg_disallowed_preserves_protected
    (bdmaWitnessS0 0x6002_0000#32 0xDEAD_BEEF#32) 0
    (fun w => w = (0x6002_0000#32).extractLsb' 2 30) 0x6002_0000#32 0xDEAD_BEEF#32
    (by decide) (bdmaFilterImemLoaded_loadWords _) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) (by decide)
    (fun k => by rcases k with ⟨nk, hk⟩; match nk, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
    (by decide)
  have hDenyP := bdmaFilterProg_disallowed_preserves_protected
    (bdmaWitnessS0 0x4002_0000#32 0xFEED_FACE#32) 0
    (fun w => w = (0x4002_0000#32).extractLsb' 2 30) 0x4002_0000#32 0xFEED_FACE#32
    (by decide) (bdmaFilterImemLoaded_loadWords _) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide)
    (fun k => by rcases k with ⟨nk, hk⟩; match nk, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
    (by decide)
  have hUnmap := bdmaFilterProg_unmapped_decerr_isolated
    (bdmaWitnessS0 0x2000_0000#32 0xBAD0_C0DE#32) 0 0x2000_0000#32 0xBAD0_C0DE#32
    (by decide) (bdmaFilterImemLoaded_loadWords _) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hAllow.2.1, hAllow.2.2.2.1, ?_, ?_, ?_, ?_, ?_, hUnmap.2.2.1⟩
  · rw [hDenyM.2.1 _ rfl]; decide
  · exact hDenyM.2.2.2.1
  · rw [hDenyP.2.1 _ rfl]; decide
  · exact hDenyP.2.2.2.1
  · rw [hUnmap.2.1]; decide

/-! ## 5. Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.bdmaFilterProg_wellFormed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bdmaFilterProg_wellFormed

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.bdmaFilterProg_allowed_writes_target'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bdmaFilterProg_allowed_writes_target

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.bdmaFilterProg_disallowed_preserves_protected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bdmaFilterProg_disallowed_preserves_protected

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.bdmaFilterProg_unmapped_decerr_isolated'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bdmaFilterProg_unmapped_decerr_isolated

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.bdmaFilterProg_nonvacuous_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bdmaFilterProg_nonvacuous_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs
