/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon
import Kraken.RISCV.Regs

/-!
# Per-Core Symbolic Execution & `KrakenBridge` Lifts (`FiveCore.FiveCoreBioCoreProofs`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`)
per-core symbolic execution of all four Baochip-1x BIO PicoRV32 coprocessor programs
(`bioProg0Words..bioProg3Words`) on `BioIsa.Step.stepCore`:

- **IMEM Predicates:** `bioProgImemLoaded`, `AllBioProgsLoaded`, `loadAllBioProgsImems`.
- **`KrakenBridge` Arithmetic Kernel Lifts:** `bioProg0_mul_kernel_via_kraken` (`3 * x + 1`)
  and `bioProg2_mul_kernel_via_kraken` (`5 * y1 + 7`), lifted directly through
  `BioIsa.KrakenBridge.stepCore_simulates_byteStep1`.
- **Per-Core Symbolic Execution:** `bioProg0_ready_step`, `bioProg0_compute_steps`,
  `bioProg1_compute_steps`, `bioProg2_compute_steps`, `bioProg3_compute_steps` (for ANY
  `x : BitVec 32` and ANY `clkCount : BitVec 30`, extracting hardware `core_id = 3` from
  `x31` via two `srli 15`, plus permanent zero-side-effect parking at `beq x0, x0, 0`).

Imported publicly by `FiveCoreBioIsaProof` for 4-core arbitrary-interleaving `BioSystem`
invariant, safety, constructive reachability, and 4-core necessity proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

@[expose] public section

/-! ## 1. IMEM Loaded Predicates & Shared Helpers -/

/-- Predicate: `im` holds all instruction words of `bioProgWords cid` at `0..len-1`. -/
def bioProgImemLoaded (cid : CoreId) (im : Imem) : Prop :=
  ∀ (i : Nat) (h : i < (bioProgWords cid).length),
    im.readWord (BitVec.ofNat 10 i) = (bioProgWords cid)[i]

/-- Predicate: all four BIO cores' IMEMs hold `bioProg0Words..bioProg3Words`. -/
def AllBioProgsLoaded (imems : Vec4 Imem) : Prop :=
  ∀ cid : CoreId, bioProgImemLoaded cid (imems.get cid)

theorem bioProgImemLoaded_loadWords (cid : CoreId) (im : Imem) :
    bioProgImemLoaded cid (im.loadWords 0#10 (bioProgWords cid)) := by
  intro i hi
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change i < 7 at hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | 1, _ =>
    change i < 4 at hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | 2, _ =>
    change i < 6 at hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  | 3, _ =>
    change i < 8 at hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- Load all four BIO firmware programs at word `0` of `initRams`. -/
def loadAllBioProgsImems (initRams : Vec4 Imem) : Vec4 Imem :=
  ⟨ (initRams.get 0).loadWords 0#10 bioProg0Words
  , (initRams.get 1).loadWords 0#10 bioProg1Words
  , (initRams.get 2).loadWords 0#10 bioProg2Words
  , (initRams.get 3).loadWords 0#10 bioProg3Words ⟩

theorem allBioProgsLoaded_loadAll (initRams : Vec4 Imem) :
    AllBioProgsLoaded (loadAllBioProgsImems initRams) := by
  intro cid
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact bioProgImemLoaded_loadWords 0 (initRams.get 0)
  | 1, _ => exact bioProgImemLoaded_loadWords 1 (initRams.get 1)
  | 2, _ => exact bioProgImemLoaded_loadWords 2 (initRams.get 2)
  | 3, _ => exact bioProgImemLoaded_loadWords 3 (initRams.get 3)

/-- Core 0 pure RV32E+Zmmul compute slice (`pc = 8..20`, 3 words = 12 bytes). -/
def bioProg0MulWords : List (BitVec 32) := (bioProg0Words.drop 2).take 3

/-- Little-endian byte image of Core 0's pure RV32E+Zmmul compute slice at `baseAddr = 8#32`. -/
def bioProg0MulImg : ByteArray := bioWordsToBytes bioProg0MulWords

/-- Core 2 pure RV32E+Zmmul compute slice (`pc = 4..16`, 3 words = 12 bytes). -/
def bioProg2MulWords : List (BitVec 32) := (bioProg2Words.drop 1).take 3

/-- Little-endian byte image of Core 2's pure RV32E+Zmmul compute slice at `baseAddr = 4#32`. -/
def bioProg2MulImg : ByteArray := bioWordsToBytes bioProg2MulWords

end

/-! ### Private `stepCoreCleanOp` & BitVec Helpers -/

private theorem int64_setWidth32_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem nextPc_roundtrip (pc32 : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 = (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem pc_roundtrip (pc32 : BitVec 32) :
    (Int64.ofBitVec ((pc32 &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      pc32 &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

public theorem cid3_srli15_srli15 (clk : BitVec 30) :
    (((3#2 ++ clk : BitVec 32).ushiftRight 15).ushiftRight 15) = 3#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (((3#2 ++ clk : BitVec 32) >>> 15) >>> 15).getLsbD i = (3#32).getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  by_cases h0 : i = 0
  · subst h0
    simp only [Nat.add_zero, BitVec.getLsbD_append, show ¬(15 + 15 < 30) by omega, ↓reduceIte]
    rfl
  · by_cases h1 : i = 1
    · subst h1
      simp only [BitVec.getLsbD_append, show ¬(15 + (15 + 1) < 30) by omega, ↓reduceIte]
      rfl
    · have hge : 32 ≤ 15 + (15 + i) := by omega
      have h3 : (3#32).getLsbD i = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 4 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega
        have hdiv : 3 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [show 3 % 2 ^ 32 = 3 from rfl, hdiv]
      have hhi : (3#2 ++ clk : BitVec 32).getLsbD (15 + (15 + i)) = false := by
        have hlt := (3#2 ++ clk : BitVec 32).isLt
        have hpow : 2 ^ 32 ≤ 2 ^ (15 + (15 + i)) := Nat.pow_le_pow_right (by omega) hge
        have hdiv : (3#2 ++ clk : BitVec 32).toNat / 2 ^ (15 + (15 + i)) = 0 :=
          Nat.div_eq_of_lt (by omega)
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
      rw [h3, hhi]

private theorem stepCoreCleanOp_addi_x0_dev (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hnb : checkWriteBlock shared env rd = none) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (c1, sh1) := applyDeviceWrite core shared rd (imm.toBitVec.setWidth 32)
    stepCoreCleanOp cid core shared env (.ADDI rd .x0 (.int64 imm)) sz =
      ({ c1 with pc := nextPc }, sh1, .stepped) := by
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hrb : checkArchReadBlock core shared (.ADDI rd .x0 (.int64 imm)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  have hrd_eq : opArchRd (.ADDI rd .x0 (.int64 imm)) = some rd := by
    dsimp only [opArchRd, bioDestReg]; simp [hrdne]
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADDI rd .x0 (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl,
      show archEvalRegs cid core shared env (.ADDI rd .x0 (.int64 imm)) = core.regs.toRegFile
        from rfl, hrd_eq]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
    Config.bits, Xlen.bits]
  simp only [show isFenceOp (.ADDI rd .x0 (.int64 imm)) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ (by decide : (Reg.x0).toNat < 16),
    BioRegs.get_x0, BitVec.zero_add, Option.map_some, hnb, nextPc_roundtrip]

private theorem stepCoreCleanOp_addi_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.ADDI rd rs1 (.int64 imm)) sz =
      ({ core with
          pc := nextPc
          regs := core.regs.set rd (core.regs.get rs1 + imm.toBitVec.setWidth 32) },
       shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.ADDI rd rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have ham : archFifoRdMask (.ADDI rd rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have hev : archEvalRegs cid core shared env (.ADDI rd rs1 (.int64 imm)) =
      core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
    opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADDI rd rs1 (.int64 imm)) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ hrs1, hcw, hdw, nextPc_roundtrip]

private theorem stepCoreCleanOp_xori_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.XORI rd rs1 (.int64 imm)) sz =
      ({ core with
          pc := nextPc
          regs := core.regs.set rd (core.regs.get rs1 ^^^ imm.toBitVec.setWidth 32) },
       shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.XORI rd rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have ham : archFifoRdMask (.XORI rd rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have hev : archEvalRegs cid core shared env (.XORI rd rs1 (.int64 imm)) =
      core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
    opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.XORI rd rs1 (.int64 imm)) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ hrs1, hcw, hdw, nextPc_roundtrip]

private theorem stepCoreCleanOp_mul_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.MUL rd rs1 rs2) sz =
      ({ core with
          pc := nextPc
          regs := core.regs.set rd (core.regs.get rs1 * core.regs.get rs2) },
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
  have hrb : checkArchReadBlock core shared (.MUL rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (.MUL rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have hev : archEvalRegs cid core shared env (.MUL rd rs1 rs2) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.MUL rd rs1 rs2) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2, hcw, hdw, nextPc_roundtrip]

private theorem stepCoreCleanOp_add_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.ADD rd rs1 rs2) sz =
      ({ core with
          pc := nextPc
          regs := core.regs.set rd (core.regs.get rs1 + core.regs.get rs2) },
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
  have hrb : checkArchReadBlock core shared (.ADD rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (.ADD rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have hev : archEvalRegs cid core shared env (.ADD rd rs1 rs2) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADD rd rs1 rs2) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2, hcw, hdw, nextPc_roundtrip]

private theorem stepCoreCleanOp_srli_x31 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (sh sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hsh : sh < 32) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ env.clkCount
    stepCoreCleanOp cid core shared env (.SRLI rd .x31 sh) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd (clkId.ushiftRight sh) },
       shared, .stepped) := by
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.SRLI rd .x31 sh) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  have hget31 : (archEvalRegs cid core shared env (.SRLI rd .x31 sh)).get .x31 =
      (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show Reg.toNat .x31 ≥ 16 from by decide, ↓reduceIte]
    rw [RegFile.get_set_same _ (by decide)]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.SRLI rd .x31 sh) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    Config.bits, Xlen.bits]
  rw [show decide (sh < 32) = true from decide_eq_true hsh]
  dsimp only [MachineData.setReg, evalBioEffects]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.SRLI rd .x31 sh) = false from rfl, RegFile.get_set_same _ hrd0 _,
    hget31, hcw, hdw, nextPc_roundtrip]

private theorem stepCoreCleanOp_srli_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 : Reg) (sh sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) (hsh : sh < 32) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.SRLI rd rs1 sh) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd ((core.regs.get rs1).ushiftRight sh) },
       shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.SRLI rd rs1 sh) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have ham : archFifoRdMask (.SRLI rd rs1 sh) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have hev : archEvalRegs cid core shared env (.SRLI rd rs1 sh) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    Config.bits, Xlen.bits]
  rw [show decide (sh < 32) = true from decide_eq_true hsh]
  dsimp only [MachineData.setReg, evalBioEffects]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.SRLI rd rs1 sh) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ hrs1, hcw, hdw, nextPc_roundtrip]

private theorem stepCoreCleanOp_beq_x0_x0_zero (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (sz : Nat) :
    stepCoreCleanOp cid core shared env (.BEQ .x0 .x0 (.int64 0)) sz =
      ({ core with pc := core.pc &&& ~~~1#32 }, shared, .stepped) := by
  have hrb : checkArchReadBlock core shared (.BEQ .x0 .x0 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.BEQ .x0 .x0 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl,
      show opArchRd (.BEQ .x0 .x0 (.int64 0)) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
  have h0 : (archEvalRegs cid core shared env (.BEQ .x0 .x0 (.int64 0))).get .x0 = 0#32 := by
    dsimp only [archEvalRegs, opSrcRegs]; rfl
  have hidem : (core.pc &&& ~~~1#32) &&& ~~~1#32 = core.pc &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and]
    cases core.pc.getLsbD i <;> cases (~~~1#32).getLsbD i <;> rfl
  rw [h0]
  simp only [beq_self_eq_true, ↓reduceIte, Int64.add_zero, int64_setWidth32_zeroExtend, hidem]
  dsimp only [evalBioEffects]
  rw [pc_roundtrip]

/-! ### Private `KrakenBridge` Kernel Lifting Helpers -/

private theorem bioProg0MulImg_size : bioProg0MulImg.size = 12 := rfl
private theorem bioProg2MulImg_size : bioProg2MulImg.size = 12 := rfl

private theorem bioReadWord32_local (cid : CoreId) (sh : BioSharedState)
    (a : BitVec 32) (widx : BitVec 10) (w : BitVec 32)
    (hlt : a.toNat < 0x1000) (hidx : a.extractLsb' 2 10 = widx)
    (hw : (sh.imems.get cid).readWord widx = w) :
    bioReadWord32 cid sh a = w := by
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt, hidx]; exact hw

private theorem bioProg0Mul_codeMatches {sh : BioSharedState}
    (him : bioProgImemLoaded 0 (sh.imems.get 0)) :
    bioCodeMatchesImage 0 sh bioProg0MulImg 8#32 := by
  have hw2 : (sh.imems.get 0).readWord 2#10 = 0x00300593#32 := him 2 (by decide)
  have hw3 : (sh.imems.get 0).readWord 3#10 = 0x02b50533#32 := him 3 (by decide)
  have hw4 : (sh.imems.get 0).readWord 4#10 = 0x00150513#32 := him 4 (by decide)
  refine ⟨by rw [bioProg0MulImg_size]; decide, ?_, ?_⟩
  · intro off hoff; rw [bioProg0MulImg_size] at hoff; left
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro off hoff; rw [bioProg0MulImg_size] at hoff
    match off, hoff with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      unfold bioReadByte; rw [bioReadWord32_local 0 sh _ 2#10 _ (by decide) rfl hw2]; rfl
    | 4, _ | 5, _ | 6, _ | 7, _ =>
      unfold bioReadByte; rw [bioReadWord32_local 0 sh _ 3#10 _ (by decide) rfl hw3]; rfl
    | 8, _ | 9, _ | 10, _ | 11, _ =>
      unfold bioReadByte; rw [bioReadWord32_local 0 sh _ 4#10 _ (by decide) rfl hw4]; rfl

private theorem bioProg2Mul_codeMatches {sh : BioSharedState}
    (him : bioProgImemLoaded 2 (sh.imems.get 2)) :
    bioCodeMatchesImage 2 sh bioProg2MulImg 4#32 := by
  have hw1 : (sh.imems.get 2).readWord 1#10 = 0x00500593#32 := him 1 (by decide)
  have hw2 : (sh.imems.get 2).readWord 2#10 = 0x02b50533#32 := him 2 (by decide)
  have hw3 : (sh.imems.get 2).readWord 3#10 = 0x00750513#32 := him 3 (by decide)
  refine ⟨by rw [bioProg2MulImg_size]; decide, ?_, ?_⟩
  · intro off hoff; rw [bioProg2MulImg_size] at hoff; left
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro off hoff; rw [bioProg2MulImg_size] at hoff
    match off, hoff with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      unfold bioReadByte; rw [bioReadWord32_local 2 sh _ 1#10 _ (by decide) rfl hw1]; rfl
    | 4, _ | 5, _ | 6, _ | 7, _ =>
      unfold bioReadByte; rw [bioReadWord32_local 2 sh _ 2#10 _ (by decide) rfl hw2]; rfl
    | 8, _ | 9, _ | 10, _ | 11, _ =>
      unfold bioReadByte; rw [bioReadWord32_local 2 sh _ 3#10 _ (by decide) rfl hw3]; rfl

private theorem mkKrakenRel_emptyDmem {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState}
    (hcode : bioCodeMatchesImage cid sh img base)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = base) (heven : base.getLsbD 0 = false) :
    BioKrakenRel cid img base c sh
      ⟨{ regs := c.regs.toRegFile, dmem := ∅, csrs := {} },
       Int64.ofBitVec (base.zeroExtend 64)⟩ := by
  refine ⟨hnt, hnp, by rw [hpc]; exact heven, by rw [hpc], ?_, ?_, ?_, hcode, ?_⟩
  · intro r hr; exact BioRegs.toRegFile_get_lt16 c.regs hr
  · intro _ _ hg; dsimp only at hg; rw [Std.ExtHashMap.get?_eq_getElem?] at hg; simp at hg
  · intro _ hm; dsimp only at hm; simp at hm
  · intro _ hm; dsimp only at hm; simp at hm

private theorem coreState_of_krakenRel {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c0 c' : BioCoreState} {sh' : BioSharedState} {ks' : Kraken.RISCV.MachineState 32}
    {pc' : BitVec 32} {regs' : BioRegs}
    (hnt0 : c0.trapped = false) (hnp0 : c0.pendingWb = none)
    (hrel : BioKrakenRel cid img base c' sh' ks')
    (hgm : c'.gpioMask = c0.gpioMask) (hem : c'.eventMask = c0.eventMask)
    (hpcK : ks'.pc = Int64.ofBitVec (pc'.zeroExtend 64))
    (hregsK : ∀ r : Reg, r.toNat < 16 → ks'.data.regs.get r = regs'.get r) :
    c' = { c0 with pc := pc', regs := regs' } := by
  have hpc' : c'.pc = pc' := by
    have h := congrArg (fun z : Int64 => z.toBitVec.setWidth 32) (hrel.pcEq.symm.trans hpcK)
    rw [int64_setWidth32_zeroExtend, int64_setWidth32_zeroExtend] at h; exact h
  have hregs' : c'.regs = regs' := by
    apply BioRegs.ext; intro r hr
    exact (hrel.regsEq r hr).symm.trans (hregsK r hr)
  cases c'; cases c0
  dsimp only at hnt0 hnp0 hgm hem hpc' hregs'
  have hnt' := hrel.notTrapped; have hnp' := hrel.noPending
  dsimp only at hnt' hnp'
  congr 1; exact hnt'.trans hnt0.symm; exact hnp'.trans hnp0.symm

/-! ## 2. `KrakenBridge` Lifts & Per-Core Symbolic Execution -/

public section

/-- **`KrakenBridge` Lift for Core 0's `3 * x + 1` Kernel (`bioProg0_mul_kernel_via_kraken`):**
Lifts `addi a1, x0, 3; mul a0, a0, a1; addi a0, a0, 1` (`pc = 8#32 → 20#32`) directly from
`Kraken.RISCV.byteStep1 .rv32imc` through `BioIsa.KrakenBridge.stepCore_simulates_byteStep1`,
for ANY `x : BitVec 32` and ANY per-step environments `e0 e1 e2 : BioCoreEnv`. -/
theorem bioProg0_mul_kernel_via_kraken (x : BitVec 32) (e0 e1 e2 : BioCoreEnv)
    (core₀ : BioCoreState) (shared₀ : BioSharedState)
    (him : bioProgImemLoaded 0 (shared₀.imems.get 0))
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 8#32) (hx : core₀.regs.X10 = x) :
    let core' := { core₀ with
      pc := 20#32
      regs := (core₀.regs.set .a1 3#32).set .a0 (bioCore0Spec x) }
    bioCoreRunEnvs 0 core₀ shared₀ [e0, e1, e2] = (core', shared₀) ∧
    BioCoreSteps 0 3 core₀ shared₀ core' shared₀ := by
  have hrel0 := mkKrakenRel_emptyDmem (bioProg0Mul_codeMatches him) hnt hnp hpc (by decide)
  let rf0 := core₀.regs.toRegFile
  let rf1 := rf0.set .a1 3#32
  let rf2 := rf1.set .a0 (x * 3#32)
  let rf3 := rf2.set .a0 (x * 3#32 + 1#32)
  let ks0 : Kraken.RISCV.MachineState 32 := ⟨{ regs := rf0, dmem := ∅, csrs := {} }, Int64.ofNat 8⟩
  let ks1 : Kraken.RISCV.MachineState 32 := ⟨{ regs := rf1, dmem := ∅, csrs := {} }, Int64.ofNat 12⟩
  let ks2 : Kraken.RISCV.MachineState 32 := ⟨{ regs := rf2, dmem := ∅, csrs := {} }, Int64.ofNat 16⟩
  let ks3 : Kraken.RISCV.MachineState 32 := ⟨{ regs := rf3, dmem := ∅, csrs := {} }, Int64.ofNat 20⟩
  have hks0 : byteStep1 Config.rv32imc bioProg0MulImg 8#32 ks0 (· = ks1) := by
    refine byteStep1_of_fetch32 (show pcInImage 8#32 12 (Int64.ofNat 8) by decide)
      (show (Int64.ofNat 8).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 8).toUInt64.toNat - (8#32).toNat + 4 ≤ 12 by decide)
      (show decode32 .RV32 (readU32LE bioProg0MulImg 0) = some ⟨.ADDI .a1 .x0 (.int64 3)⟩ by decide)
      ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      ConstExpr.interp!, Kraken.Effects.All]
    rw [BioRegs.toRegFile_get_lt16 _ (by decide : (Reg.x0).toNat < 16)]; rfl
  have hks1 : byteStep1 Config.rv32imc bioProg0MulImg 8#32 ks1 (· = ks2) := by
    refine byteStep1_of_fetch32 (show pcInImage 8#32 12 (Int64.ofNat 12) by decide)
      (show (Int64.ofNat 12).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 12).toUInt64.toNat - (8#32).toNat + 4 ≤ 12 by decide)
      (show decode32 .RV32 (readU32LE bioProg0MulImg 4) = some ⟨.MUL .a0 .a0 .a1⟩ by decide) ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All]
    rw [RegFile.get_set_of_ne _ (by decide), BioRegs.toRegFile_get_lt16 _ (by decide),
      RegFile.get_set_same _ (by decide)]
    dsimp only [BioRegs.get]; rw [hx]; rfl
  have hks2 : byteStep1 Config.rv32imc bioProg0MulImg 8#32 ks2 (· = ks3) := by
    refine byteStep1_of_fetch32 (show pcInImage 8#32 12 (Int64.ofNat 16) by decide)
      (show (Int64.ofNat 16).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 16).toUInt64.toNat - (8#32).toNat + 4 ≤ 12 by decide)
      (show decode32 .RV32 (readU32LE bioProg0MulImg 8) = some ⟨.ADDI .a0 .a0 (.int64 1)⟩ by decide)
      ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      ConstExpr.interp!, Kraken.Effects.All]
    rw [RegFile.get_set_same _ (by decide)]; rfl
  -- Step 1 (`pc = 8#32`: `addi a1, x0, 3`) via `stepCore_simulates_byteStep1`
  have hdec0 : bioDecode (bioFetchHalf 0 shared₀ core₀.pc) (bioFetchWord32 0 shared₀ core₀.pc) =
      some ⟨⟨.ADDI .a1 .x0 (.int64 3)⟩, 4, .x0, .x3, true, false, some .a1⟩ := by
    have ⟨hfh, hfw⟩ := fetch_local_word 0 shared₀ 2 _ (by omega) (him 2 (by decide))
    rw [hpc, show (8#32 : BitVec 32) = (BitVec.ofNat 32 (4 * 2) &&& ~~~1#32) from rfl, hfh, hfw]
    rfl
  have hsim0 := stepCore_simulates_byteStep1 (env := e0) hrel0
    (show pcInImage 8#32 12 (Int64.ofNat 8) by decide) hks0 (by rw [hdec0]; rfl)
  have hsh0 : (stepCore 0 core₀ shared₀ e0).2.1 = shared₀ := by
    rw [stepCore_eq_clean_of_word 0 core₀ shared₀ e0 2 _
          ⟨⟨.ADDI .a1 .x0 (.int64 3)⟩, 4, .x0, .x3, true, false, some .a1⟩
          (by omega) hnt hnp hpc (him 2 (by decide)) rfl rfl,
        stepCoreCleanOp_addi_lt16 0 core₀ shared₀ e0 .a1 .x0 3 4
          (by decide) (by decide) (by decide)]
  rcases hr0 : stepCore 0 core₀ shared₀ e0 with ⟨c1, sh1, st1⟩
  dsimp only at hsim0; rw [hr0] at hsim0 hsh0; dsimp only at hsh0; subst sh1
  rcases hsim0 with ⟨rfl, hgm1, hem1, _, _, _, _, _, _, _, _, hrel1, rfl⟩
  have hpc1 : c1.pc = 12#32 := by
    have h := congrArg (fun z : Int64 => z.toBitVec.setWidth 32) hrel1.pcEq
    rw [int64_setWidth32_zeroExtend] at h; exact h.symm
  -- Step 2 (`pc = 12#32`: `mul a0, a0, a1`) via `stepCore_simulates_byteStep1`
  have hdec1 : bioDecode (bioFetchHalf 0 shared₀ c1.pc) (bioFetchWord32 0 shared₀ c1.pc) =
      some ⟨⟨.MUL .a0 .a0 .a1⟩, 4, .a0, .a1, true, true, some .a0⟩ := by
    have ⟨hfh, hfw⟩ := fetch_local_word 0 shared₀ 3 _ (by omega) (him 3 (by decide))
    rw [hpc1, show (12#32 : BitVec 32) = (BitVec.ofNat 32 (4 * 3) &&& ~~~1#32) from rfl, hfh, hfw]
    rfl
  have hsim1 := stepCore_simulates_byteStep1 (env := e1) hrel1
    (show pcInImage 8#32 12 (Int64.ofNat 12) by decide) hks1 (by rw [hdec1]; rfl)
  have hsh1 : (stepCore 0 c1 shared₀ e1).2.1 = shared₀ := by
    rw [stepCore_eq_clean_of_word 0 c1 shared₀ e1 3 _
          ⟨⟨.MUL .a0 .a0 .a1⟩, 4, .a0, .a1, true, true, some .a0⟩
          (by omega) hrel1.notTrapped hrel1.noPending hpc1 (him 3 (by decide)) rfl rfl,
        stepCoreCleanOp_mul_lt16 0 c1 shared₀ e1 .a0 .a0 .a1 4
          (by decide) (by decide) (by decide) (by decide)]
  rcases hr1 : stepCore 0 c1 shared₀ e1 with ⟨c2, sh2, st2⟩
  dsimp only at hsim1; rw [hr1] at hsim1 hsh1; dsimp only at hsh1; subst sh2
  rcases hsim1 with ⟨rfl, hgm2, hem2, _, _, _, _, _, _, _, _, hrel2, rfl⟩
  have hpc2 : c2.pc = 16#32 := by
    have h := congrArg (fun z : Int64 => z.toBitVec.setWidth 32) hrel2.pcEq
    rw [int64_setWidth32_zeroExtend] at h; exact h.symm
  -- Step 3 (`pc = 16#32`: `addi a0, a0, 1`) via `stepCore_simulates_byteStep1`
  have hdec2 : bioDecode (bioFetchHalf 0 shared₀ c2.pc) (bioFetchWord32 0 shared₀ c2.pc) =
      some ⟨⟨.ADDI .a0 .a0 (.int64 1)⟩, 4, .a0, .x1, true, false, some .a0⟩ := by
    have ⟨hfh, hfw⟩ := fetch_local_word 0 shared₀ 4 _ (by omega) (him 4 (by decide))
    rw [hpc2, show (16#32 : BitVec 32) = (BitVec.ofNat 32 (4 * 4) &&& ~~~1#32) from rfl, hfh, hfw]
    rfl
  have hsim2 := stepCore_simulates_byteStep1 (env := e2) hrel2
    (show pcInImage 8#32 12 (Int64.ofNat 16) by decide) hks2 (by rw [hdec2]; rfl)
  have hsh2 : (stepCore 0 c2 shared₀ e2).2.1 = shared₀ := by
    rw [stepCore_eq_clean_of_word 0 c2 shared₀ e2 4 _
          ⟨⟨.ADDI .a0 .a0 (.int64 1)⟩, 4, .a0, .x1, true, false, some .a0⟩
          (by omega) hrel2.notTrapped hrel2.noPending hpc2 (him 4 (by decide)) rfl rfl,
        stepCoreCleanOp_addi_lt16 0 c2 shared₀ e2 .a0 .a0 1 4 (by decide) (by decide) (by decide)]
  rcases hr2 : stepCore 0 c2 shared₀ e2 with ⟨c3, sh3, st3⟩
  dsimp only at hsim2; rw [hr2] at hsim2 hsh2; dsimp only at hsh2; subst sh3
  rcases hsim2 with ⟨rfl, hgm3, hem3, _, _, _, _, _, _, _, _, hrel3, rfl⟩
  have hc3 : c3 = { core₀ with
      pc := 20#32, regs := (core₀.regs.set .a1 3#32).set .a0 (bioCore0Spec x) } := by
    refine coreState_of_krakenRel hnt hnp hrel3 (hgm3.trans (hgm2.trans hgm1))
      (hem3.trans (hem2.trans hem1)) rfl fun r hr => ?_
    dsimp only [ks3, rf3, rf2, rf1, rf0]
    by_cases hr10 : r = .a0
    · subst hr10
      rw [RegFile.get_set_same _ (by decide), BioRegs.get_set_same _ (by decide) (by decide)]
      unfold bioCore0Spec; rw [BitVec.mul_comm]
    · rw [RegFile.get_set_of_ne _ (Ne.symm hr10), RegFile.get_set_of_ne _ (Ne.symm hr10),
        BioRegs.get_set_of_ne _ (Ne.symm hr10)]
      by_cases hr11 : r = .a1
      · subst hr11
        rw [RegFile.get_set_same _ (by decide), BioRegs.get_set_same _ (by decide) (by decide)]
      · rw [RegFile.get_set_of_ne _ (Ne.symm hr11), BioRegs.toRegFile_get_lt16 _ hr,
          BioRegs.get_set_of_ne _ (Ne.symm hr11)]
  subst hc3
  exact ⟨by simp only [bioCoreRunEnvs, hr0, hr1, hr2],
         .step e0 hr0 (.step e1 hr1 (.step e2 hr2 (.zero _ _)))⟩

/-- **`KrakenBridge` Lift for Core 2's `5 * y1 + 7` Kernel (`bioProg2_mul_kernel_via_kraken`):**
Lifts `addi a1, x0, 5; mul a0, a0, a1; addi a0, a0, 7` (`pc = 4#32 → 16#32`) directly from
`Kraken.RISCV.byteStep1 .rv32imc` through `BioIsa.KrakenBridge.stepCore_simulates_byteStep1`,
for ANY `y1 : BitVec 32` and ANY per-step environments `e0 e1 e2 : BioCoreEnv`. -/
theorem bioProg2_mul_kernel_via_kraken (y1 : BitVec 32) (e0 e1 e2 : BioCoreEnv)
    (core₀ : BioCoreState) (shared₀ : BioSharedState)
    (him : bioProgImemLoaded 2 (shared₀.imems.get 2))
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 4#32) (hy1 : core₀.regs.X10 = y1) :
    let core' := { core₀ with
      pc := 16#32
      regs := (core₀.regs.set .a1 5#32).set .a0 (bioCore2Spec y1) }
    bioCoreRunEnvs 2 core₀ shared₀ [e0, e1, e2] = (core', shared₀) ∧
    BioCoreSteps 2 3 core₀ shared₀ core' shared₀ := by
  have hrel0 := mkKrakenRel_emptyDmem (bioProg2Mul_codeMatches him) hnt hnp hpc (by decide)
  let rf0 := core₀.regs.toRegFile
  let rf1 := rf0.set .a1 5#32
  let rf2 := rf1.set .a0 (y1 * 5#32)
  let rf3 := rf2.set .a0 (y1 * 5#32 + 7#32)
  let ks0 : Kraken.RISCV.MachineState 32 := ⟨{ regs := rf0, dmem := ∅, csrs := {} }, Int64.ofNat 4⟩
  let ks1 : Kraken.RISCV.MachineState 32 := ⟨{ regs := rf1, dmem := ∅, csrs := {} }, Int64.ofNat 8⟩
  let ks2 : Kraken.RISCV.MachineState 32 := ⟨{ regs := rf2, dmem := ∅, csrs := {} }, Int64.ofNat 12⟩
  let ks3 : Kraken.RISCV.MachineState 32 := ⟨{ regs := rf3, dmem := ∅, csrs := {} }, Int64.ofNat 16⟩
  have hks0 : byteStep1 Config.rv32imc bioProg2MulImg 4#32 ks0 (· = ks1) := by
    refine byteStep1_of_fetch32 (show pcInImage 4#32 12 (Int64.ofNat 4) by decide)
      (show (Int64.ofNat 4).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 4).toUInt64.toNat - (4#32).toNat + 4 ≤ 12 by decide)
      (show decode32 .RV32 (readU32LE bioProg2MulImg 0) = some ⟨.ADDI .a1 .x0 (.int64 5)⟩ by decide)
      ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      ConstExpr.interp!, Kraken.Effects.All]
    rw [BioRegs.toRegFile_get_lt16 _ (by decide : (Reg.x0).toNat < 16)]; rfl
  have hks1 : byteStep1 Config.rv32imc bioProg2MulImg 4#32 ks1 (· = ks2) := by
    refine byteStep1_of_fetch32 (show pcInImage 4#32 12 (Int64.ofNat 8) by decide)
      (show (Int64.ofNat 8).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 8).toUInt64.toNat - (4#32).toNat + 4 ≤ 12 by decide)
      (show decode32 .RV32 (readU32LE bioProg2MulImg 4) = some ⟨.MUL .a0 .a0 .a1⟩ by decide) ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All]
    rw [RegFile.get_set_of_ne _ (by decide), BioRegs.toRegFile_get_lt16 _ (by decide),
      RegFile.get_set_same _ (by decide)]
    dsimp only [BioRegs.get]; rw [hy1]; rfl
  have hks2 : byteStep1 Config.rv32imc bioProg2MulImg 4#32 ks2 (· = ks3) := by
    refine byteStep1_of_fetch32 (show pcInImage 4#32 12 (Int64.ofNat 12) by decide)
      (show (Int64.ofNat 12).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 12).toUInt64.toNat - (4#32).toNat + 4 ≤ 12 by decide)
      (show decode32 .RV32 (readU32LE bioProg2MulImg 8) = some ⟨.ADDI .a0 .a0 (.int64 7)⟩ by decide)
      ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      ConstExpr.interp!, Kraken.Effects.All]
    rw [RegFile.get_set_same _ (by decide)]; rfl
  have hdec0 : bioDecode (bioFetchHalf 2 shared₀ core₀.pc) (bioFetchWord32 2 shared₀ core₀.pc) =
      some ⟨⟨.ADDI .a1 .x0 (.int64 5)⟩, 4, .x0, .x5, true, false, some .a1⟩ := by
    have ⟨hfh, hfw⟩ := fetch_local_word 2 shared₀ 1 _ (by omega) (him 1 (by decide))
    rw [hpc, show (4#32 : BitVec 32) = (BitVec.ofNat 32 (4 * 1) &&& ~~~1#32) from rfl, hfh, hfw]
    rfl
  have hsim0 := stepCore_simulates_byteStep1 (env := e0) hrel0
    (show pcInImage 4#32 12 (Int64.ofNat 4) by decide) hks0 (by rw [hdec0]; rfl)
  have hsh0 : (stepCore 2 core₀ shared₀ e0).2.1 = shared₀ := by
    rw [stepCore_eq_clean_of_word 2 core₀ shared₀ e0 1 _
          ⟨⟨.ADDI .a1 .x0 (.int64 5)⟩, 4, .x0, .x5, true, false, some .a1⟩
          (by omega) hnt hnp hpc (him 1 (by decide)) rfl rfl,
        stepCoreCleanOp_addi_lt16 2 core₀ shared₀ e0 .a1 .x0 5 4
          (by decide) (by decide) (by decide)]
  rcases hr0 : stepCore 2 core₀ shared₀ e0 with ⟨c1, sh1, st1⟩
  dsimp only at hsim0; rw [hr0] at hsim0 hsh0; dsimp only at hsh0; subst sh1
  rcases hsim0 with ⟨rfl, hgm1, hem1, _, _, _, _, _, _, _, _, hrel1, rfl⟩
  have hpc1 : c1.pc = 8#32 := by
    have h := congrArg (fun z : Int64 => z.toBitVec.setWidth 32) hrel1.pcEq
    rw [int64_setWidth32_zeroExtend] at h; exact h.symm
  have hdec1 : bioDecode (bioFetchHalf 2 shared₀ c1.pc) (bioFetchWord32 2 shared₀ c1.pc) =
      some ⟨⟨.MUL .a0 .a0 .a1⟩, 4, .a0, .a1, true, true, some .a0⟩ := by
    have ⟨hfh, hfw⟩ := fetch_local_word 2 shared₀ 2 _ (by omega) (him 2 (by decide))
    rw [hpc1, show (8#32 : BitVec 32) = (BitVec.ofNat 32 (4 * 2) &&& ~~~1#32) from rfl, hfh, hfw]
    rfl
  have hsim1 := stepCore_simulates_byteStep1 (env := e1) hrel1
    (show pcInImage 4#32 12 (Int64.ofNat 8) by decide) hks1 (by rw [hdec1]; rfl)
  have hsh1 : (stepCore 2 c1 shared₀ e1).2.1 = shared₀ := by
    rw [stepCore_eq_clean_of_word 2 c1 shared₀ e1 2 _
          ⟨⟨.MUL .a0 .a0 .a1⟩, 4, .a0, .a1, true, true, some .a0⟩
          (by omega) hrel1.notTrapped hrel1.noPending hpc1 (him 2 (by decide)) rfl rfl,
        stepCoreCleanOp_mul_lt16 2 c1 shared₀ e1 .a0 .a0 .a1 4
          (by decide) (by decide) (by decide) (by decide)]
  rcases hr1 : stepCore 2 c1 shared₀ e1 with ⟨c2, sh2, st2⟩
  dsimp only at hsim1; rw [hr1] at hsim1 hsh1; dsimp only at hsh1; subst sh2
  rcases hsim1 with ⟨rfl, hgm2, hem2, _, _, _, _, _, _, _, _, hrel2, rfl⟩
  have hpc2 : c2.pc = 12#32 := by
    have h := congrArg (fun z : Int64 => z.toBitVec.setWidth 32) hrel2.pcEq
    rw [int64_setWidth32_zeroExtend] at h; exact h.symm
  have hdec2 : bioDecode (bioFetchHalf 2 shared₀ c2.pc) (bioFetchWord32 2 shared₀ c2.pc) =
      some ⟨⟨.ADDI .a0 .a0 (.int64 7)⟩, 4, .a0, .x7, true, false, some .a0⟩ := by
    have ⟨hfh, hfw⟩ := fetch_local_word 2 shared₀ 3 _ (by omega) (him 3 (by decide))
    rw [hpc2, show (12#32 : BitVec 32) = (BitVec.ofNat 32 (4 * 3) &&& ~~~1#32) from rfl, hfh, hfw]
    rfl
  have hsim2 := stepCore_simulates_byteStep1 (env := e2) hrel2
    (show pcInImage 4#32 12 (Int64.ofNat 12) by decide) hks2 (by rw [hdec2]; rfl)
  have hsh2 : (stepCore 2 c2 shared₀ e2).2.1 = shared₀ := by
    rw [stepCore_eq_clean_of_word 2 c2 shared₀ e2 3 _
          ⟨⟨.ADDI .a0 .a0 (.int64 7)⟩, 4, .a0, .x7, true, false, some .a0⟩
          (by omega) hrel2.notTrapped hrel2.noPending hpc2 (him 3 (by decide)) rfl rfl,
        stepCoreCleanOp_addi_lt16 2 c2 shared₀ e2 .a0 .a0 7 4 (by decide) (by decide) (by decide)]
  rcases hr2 : stepCore 2 c2 shared₀ e2 with ⟨c3, sh3, st3⟩
  dsimp only at hsim2; rw [hr2] at hsim2 hsh2; dsimp only at hsh2; subst sh3
  rcases hsim2 with ⟨rfl, hgm3, hem3, _, _, _, _, _, _, _, _, hrel3, rfl⟩
  have hc3 : c3 = { core₀ with
      pc := 16#32, regs := (core₀.regs.set .a1 5#32).set .a0 (bioCore2Spec y1) } := by
    refine coreState_of_krakenRel hnt hnp hrel3 (hgm3.trans (hgm2.trans hgm1))
      (hem3.trans (hem2.trans hem1)) rfl fun r hr => ?_
    dsimp only [ks3, rf3, rf2, rf1, rf0]
    by_cases hr10 : r = .a0
    · subst hr10
      rw [RegFile.get_set_same _ (by decide), BioRegs.get_set_same _ (by decide) (by decide)]
      unfold bioCore2Spec; rw [BitVec.mul_comm]
    · rw [RegFile.get_set_of_ne _ (Ne.symm hr10), RegFile.get_set_of_ne _ (Ne.symm hr10),
        BioRegs.get_set_of_ne _ (Ne.symm hr10)]
      by_cases hr11 : r = .a1
      · subst hr11
        rw [RegFile.get_set_same _ (by decide), BioRegs.get_set_same _ (by decide) (by decide)]
      · rw [RegFile.get_set_of_ne _ (Ne.symm hr11), BioRegs.toRegFile_get_lt16 _ hr,
          BioRegs.get_set_of_ne _ (Ne.symm hr11)]
  subst hc3
  exact ⟨by simp only [bioCoreRunEnvs, hr0, hr1, hr2],
         .step e0 hr0 (.step e1 hr1 (.step e2 hr2 (.zero _ _)))⟩

/-- **Core 0 READY Step (`bioProg0_ready_step`):**
From reset (`pc = 0#32`) with `bioProg0Words` in `imems[0]`, one `stepCore` sets
`eventBits.getLsbD 1 = true` and advances `pc = 4#32` without modifying any FIFO, GPIO,
IMEM, or `extMem` (for ANY `env : BioCoreEnv`). -/
theorem bioProg0_ready_step (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    let sh' := { sh with eventBits := sh.eventBits ||| 2#24 }
    stepCore 0 c sh env = ({ c with pc := 4#32 }, sh', .stepped) ∧
    sh'.eventBits.getLsbD 1 = true ∧
    sh'.fifos = sh.fifos ∧ sh'.gpio = sh.gpio ∧
    sh'.imems = sh.imems ∧ sh'.extMem = sh.extMem := by
  have hstep : stepCore 0 c sh env =
      ({ c with pc := 4#32 }, { sh with eventBits := sh.eventBits ||| 2#24 }, .stepped) := by
    rw [stepCore_eq_clean_of_word 0 c sh env 0 _
          ⟨⟨.ADDI .x28 .x0 (.int64 2)⟩, 4, .x0, .x2, true, false, some .x28⟩
          (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl,
        stepCoreCleanOp_addi_x0_dev 0 c sh env .x28 2 4 (by decide) rfl]
    simp only [hpc]; rfl
  refine ⟨hstep, ?_, rfl, rfl, rfl, rfl⟩
  simp only [BitVec.getLsbD_or, show (2#24).getLsbD 1 = true from rfl, Bool.or_true]

end

/-! ### Per-Instruction Stepping Lemmas (Cores 0..3) -/

public section

theorem bioProg0_step_pc4_empty (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32)
    (hempty : (sh.fifos.get 0).readable = false) :
    stepCore 0 c sh env = (c, sh, .blocked (.fifoEmpty 0)) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 1 _
        ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 1 (by decide)) rfl rfl]
  exact stepCoreCleanOp_mv_popFifo_empty 0 c sh env 0 .a0 4 hempty

theorem bioProg0_step_pc4_ok (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32)
    (hread : (sh.fifos.get 0).readable = true) :
    let (v, f') := (sh.fifos.get 0).pop
    stepCore 0 c sh env =
      ({ c with pc := 8#32, regs := c.regs.set .a0 v },
       { sh with fifos := sh.fifos.set 0 f' }, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 1 _
        ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 1 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 0 c sh env (.ADDI .a0 .x16 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 0 c sh env 0 .a0 4 (by decide) (by decide) hread
  dsimp only; rw [hcl, hpc]; rfl

theorem bioProg0_step_pc8 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32) :
    stepCore 0 c sh env = ({ c with pc := 12#32, regs := c.regs.set .a1 3#32 }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 2 _
        ⟨⟨.ADDI .a1 .x0 (.int64 3)⟩, 4, .x0, .x3, true, false, some .a1⟩
        (by omega) hnt hnp hpc (him 2 (by decide)) rfl rfl,
      stepCoreCleanOp_addi_lt16 0 c sh env .a1 .x0 3 4 (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg0_step_pc12 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32) :
    stepCore 0 c sh env =
      ({ c with pc := 16#32, regs := c.regs.set .a0 (c.regs.X10 * c.regs.X11) }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 3 _
        ⟨⟨.MUL .a0 .a0 .a1⟩, 4, .a0, .a1, true, true, some .a0⟩
        (by omega) hnt hnp hpc (him 3 (by decide)) rfl rfl,
      stepCoreCleanOp_mul_lt16 0 c sh env .a0 .a0 .a1 4
        (by decide) (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg0_step_pc16 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32) :
    stepCore 0 c sh env =
      ({ c with pc := 20#32, regs := c.regs.set .a0 (c.regs.X10 + 1#32) }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 4 _
        ⟨⟨.ADDI .a0 .a0 (.int64 1)⟩, 4, .a0, .x1, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 4 (by decide)) rfl rfl,
      stepCoreCleanOp_addi_lt16 0 c sh env .a0 .a0 1 4 (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg0_step_pc20_ok (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32)
    (hw : (sh.fifos.get 1).writable = true) :
    stepCore 0 c sh env =
      ({ c with pc := 24#32 },
       { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push c.regs.X10) }, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 5 _
        ⟨⟨.ADDI .x17 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x17⟩
        (by omega) hnt hnp hpc (him 5 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 0 c sh env (.ADDI .x17 .a0 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 0 c sh env 1 .a0 4 (by decide) hw
  dsimp only; rw [hcl, hpc]; rfl

theorem bioProg0_step_pc24 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 24#32) :
    stepCore 0 c sh env = (c, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 0 c sh env 6 _
        ⟨⟨.BEQ .x0 .x0 (.int64 0)⟩, 4, .x0, .x0, true, true, none⟩
        (by omega) hnt hnp hpc (him 6 (by decide)) rfl rfl,
      stepCoreCleanOp_beq_x0_x0_zero 0 c sh env 4]
  have hpc' : { c with pc := c.pc &&& ~~~1#32 } = c := by
    cases c; dsimp only at hpc ⊢; subst hpc; rfl
  rw [hpc']

theorem bioProg1_step_pc0_empty (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : bioProgImemLoaded 1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hempty : (sh.fifos.get 1).readable = false) :
    stepCore 1 c sh env = (c, sh, .blocked (.fifoEmpty 1)) := by
  rw [stepCore_eq_clean_of_word 1 c sh env 0 _
        ⟨⟨.ADDI .a0 .x17 (.int64 0)⟩, 4, .x17, .x0, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  exact stepCoreCleanOp_mv_popFifo_empty 1 c sh env 1 .a0 4 hempty

theorem bioProg1_step_pc0_ok (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : bioProgImemLoaded 1 (sh.imems.get 1))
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

theorem bioProg1_step_pc4 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore 1 c sh env =
      ({ c with pc := 8#32, regs := c.regs.set .a0 (c.regs.X10 ^^^ 0x4A#32) }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 1 c sh env 1 _
        ⟨⟨.XORI .a0 .a0 (.int64 0x4A)⟩, 4, .a0, .a0, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 1 (by decide)) rfl rfl,
      stepCoreCleanOp_xori_lt16 1 c sh env .a0 .a0 0x4A 4 (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg1_step_pc8_ok (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 1 (sh.imems.get 1))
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

theorem bioProg1_step_pc12 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32) :
    stepCore 1 c sh env = (c, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 1 c sh env 3 _
        ⟨⟨.BEQ .x0 .x0 (.int64 0)⟩, 4, .x0, .x0, true, true, none⟩
        (by omega) hnt hnp hpc (him 3 (by decide)) rfl rfl,
      stepCoreCleanOp_beq_x0_x0_zero 1 c sh env 4]
  have hpc' : { c with pc := c.pc &&& ~~~1#32 } = c := by
    cases c; dsimp only at hpc ⊢; subst hpc; rfl
  rw [hpc']

theorem bioProg2_step_pc0_empty (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : bioProgImemLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hempty : (sh.fifos.get 2).readable = false) :
    stepCore 2 c sh env = (c, sh, .blocked (.fifoEmpty 2)) := by
  rw [stepCore_eq_clean_of_word 2 c sh env 0 _
        ⟨⟨.ADDI .a0 .x18 (.int64 0)⟩, 4, .x18, .x0, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  exact stepCoreCleanOp_mv_popFifo_empty 2 c sh env 2 .a0 4 hempty

theorem bioProg2_step_pc0_ok (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : bioProgImemLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hread : (sh.fifos.get 2).readable = true) :
    let (v, f') := (sh.fifos.get 2).pop
    stepCore 2 c sh env =
      ({ c with pc := 4#32, regs := c.regs.set .a0 v },
       { sh with fifos := sh.fifos.set 2 f' }, .stepped) := by
  rw [stepCore_eq_clean_of_word 2 c sh env 0 _
        ⟨⟨.ADDI .a0 .x18 (.int64 0)⟩, 4, .x18, .x0, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 2 c sh env (.ADDI .a0 .x18 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 2 c sh env 2 .a0 4 (by decide) (by decide) hread
  dsimp only; rw [hcl, hpc]; rfl

theorem bioProg2_step_pc4 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore 2 c sh env = ({ c with pc := 8#32, regs := c.regs.set .a1 5#32 }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 2 c sh env 1 _
        ⟨⟨.ADDI .a1 .x0 (.int64 5)⟩, 4, .x0, .x5, true, false, some .a1⟩
        (by omega) hnt hnp hpc (him 1 (by decide)) rfl rfl,
      stepCoreCleanOp_addi_lt16 2 c sh env .a1 .x0 5 4 (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg2_step_pc8 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32) :
    stepCore 2 c sh env =
      ({ c with pc := 12#32, regs := c.regs.set .a0 (c.regs.X10 * c.regs.X11) }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 2 c sh env 2 _
        ⟨⟨.MUL .a0 .a0 .a1⟩, 4, .a0, .a1, true, true, some .a0⟩
        (by omega) hnt hnp hpc (him 2 (by decide)) rfl rfl,
      stepCoreCleanOp_mul_lt16 2 c sh env .a0 .a0 .a1 4
        (by decide) (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg2_step_pc12 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32) :
    stepCore 2 c sh env =
      ({ c with pc := 16#32, regs := c.regs.set .a0 (c.regs.X10 + 7#32) }, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 2 c sh env 3 _
        ⟨⟨.ADDI .a0 .a0 (.int64 7)⟩, 4, .a0, .x7, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 3 (by decide)) rfl rfl,
      stepCoreCleanOp_addi_lt16 2 c sh env .a0 .a0 7 4 (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg2_step_pc16_ok (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32)
    (hw : (sh.fifos.get 3).writable = true) :
    stepCore 2 c sh env =
      ({ c with pc := 20#32 },
       { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push c.regs.X10) }, .stepped) := by
  rw [stepCore_eq_clean_of_word 2 c sh env 4 _
        ⟨⟨.ADDI .x19 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x19⟩
        (by omega) hnt hnp hpc (him 4 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 2 c sh env (.ADDI .x19 .a0 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 2 c sh env 3 .a0 4 (by decide) hw
  dsimp only; rw [hcl, hpc]; rfl

theorem bioProg2_step_pc20 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32) :
    stepCore 2 c sh env = (c, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 2 c sh env 5 _
        ⟨⟨.BEQ .x0 .x0 (.int64 0)⟩, 4, .x0, .x0, true, true, none⟩
        (by omega) hnt hnp hpc (him 5 (by decide)) rfl rfl,
      stepCoreCleanOp_beq_x0_x0_zero 2 c sh env 4]
  have hpc' : { c with pc := c.pc &&& ~~~1#32 } = c := by
    cases c; dsimp only at hpc ⊢; subst hpc; rfl
  rw [hpc']

theorem bioProg3_step_pc0_empty (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hempty : (sh.fifos.get 3).readable = false) :
    stepCore 3 c sh env = (c, sh, .blocked (.fifoEmpty 3)) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 0 _
        ⟨⟨.ADDI .a0 .x19 (.int64 0)⟩, 4, .x19, .x0, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  exact stepCoreCleanOp_mv_popFifo_empty 3 c sh env 3 .a0 4 hempty

theorem bioProg3_step_pc0_ok (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hread : (sh.fifos.get 3).readable = true) :
    let (v, f') := (sh.fifos.get 3).pop
    stepCore 3 c sh env =
      ({ c with pc := 4#32, regs := c.regs.set .a0 v },
       { sh with fifos := sh.fifos.set 3 f' }, .stepped) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 0 _
        ⟨⟨.ADDI .a0 .x19 (.int64 0)⟩, 4, .x19, .x0, true, false, some .a0⟩
        (by omega) hnt hnp hpc (him 0 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 3 c sh env (.ADDI .a0 .x19 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 3 c sh env 3 .a0 4 (by decide) (by decide) hread
  dsimp only; rw [hcl, hpc]; rfl

theorem bioProg3_step_pc4 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore 3 c sh env =
      ({ c with pc := 8#32, regs := c.regs.set .a1 ((3#2 ++ env.clkCount).ushiftRight 15) },
       sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 1 _
        ⟨⟨.SRLI .a1 .x31 15⟩, 4, .x31, .x15, true, false, some .a1⟩
        (by omega) hnt hnp hpc (him 1 (by decide)) rfl rfl,
      stepCoreCleanOp_srli_x31 3 c sh env .a1 15 4 (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg3_step_pc8 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32) :
    stepCore 3 c sh env =
      ({ c with pc := 12#32, regs := c.regs.set .a1 (c.regs.X11.ushiftRight 15) },
       sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 2 _
        ⟨⟨.SRLI .a1 .a1 15⟩, 4, .a1, .x15, true, false, some .a1⟩
        (by omega) hnt hnp hpc (him 2 (by decide)) rfl rfl,
      stepCoreCleanOp_srli_lt16 3 c sh env .a1 .a1 15 4
        (by decide) (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg3_step_pc12 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32) :
    stepCore 3 c sh env =
      ({ c with pc := 16#32, regs := c.regs.set .a0 (c.regs.X10 + c.regs.X11) },
       sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 3 _
        ⟨⟨.ADD .a0 .a0 .a1⟩, 4, .a0, .a1, true, true, some .a0⟩
        (by omega) hnt hnp hpc (him 3 (by decide)) rfl rfl,
      stepCoreCleanOp_add_lt16 3 c sh env .a0 .a0 .a1 4
        (by decide) (by decide) (by decide) (by decide), hpc]
  rfl

theorem bioProg3_step_pc16_ok (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32)
    (hw : (sh.fifos.get 0).writable = true) :
    stepCore 3 c sh env =
      ({ c with pc := 20#32 },
       { sh with fifos := sh.fifos.set 0 ((sh.fifos.get 0).push c.regs.X10) }, .stepped) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 4 _
        ⟨⟨.ADDI .x16 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x16⟩
        (by omega) hnt hnp hpc (him 4 (by decide)) rfl rfl]
  have hcl : stepCoreCleanOp 3 c sh env (.ADDI .x16 .a0 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 3 c sh env 0 .a0 4 (by decide) hw
  dsimp only; rw [hcl, hpc]; rfl

theorem bioProg3_step_pc20 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32) :
    stepCore 3 c sh env =
      ({ c with pc := 24#32 }, { sh with eventBits := sh.eventBits ||| 1#24 }, .stepped) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 5 _
        ⟨⟨.ADDI .x28 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .x28⟩
        (by omega) hnt hnp hpc (him 5 (by decide)) rfl rfl,
      stepCoreCleanOp_addi_x0_dev 3 c sh env .x28 1 4 (by decide) rfl]
  simp only [hpc]; rfl

theorem bioProg3_step_pc24 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 24#32) :
    stepCore 3 c sh env =
      ({ c with pc := 28#32 },
       { sh with gpio := sh.gpio.withOut (sh.gpio.out ||| (c.gpioMask &&& 1#32)) },
       .stepped) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 6 _
        ⟨⟨.ADDI .x22 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .x22⟩
        (by omega) hnt hnp hpc (him 6 (by decide)) rfl rfl,
      stepCoreCleanOp_addi_x0_dev 3 c sh env .x22 1 4 (by decide) rfl]
  simp only [hpc]; rfl

theorem bioProg3_step_pc28 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 28#32) :
    stepCore 3 c sh env = (c, sh, .stepped) := by
  rw [stepCore_eq_clean_of_word 3 c sh env 7 _
        ⟨⟨.BEQ .x0 .x0 (.int64 0)⟩, 4, .x0, .x0, true, true, none⟩
        (by omega) hnt hnp hpc (him 7 (by decide)) rfl rfl,
      stepCoreCleanOp_beq_x0_x0_zero 3 c sh env 4]
  have hpc' : { c with pc := c.pc &&& ~~~1#32 } = c := by
    cases c; dsimp only at hpc ⊢; subst hpc; rfl
  rw [hpc']

end

private theorem bioCoreRunEnvs_park {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (hstep : ∀ env, stepCore cid c sh env = (c, sh, .stepped)) (envs : List BioCoreEnv) :
    bioCoreRunEnvs cid c sh envs = (c, sh) := by
  induction envs with
  | nil => rfl
  | cons e rest ih => simp only [bioCoreRunEnvs, hstep e]; exact ih

private theorem bioCoreRunEnvs_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es1 es2 : List BioCoreEnv) :
    bioCoreRunEnvs cid c sh (es1 ++ es2) =
      let (c1, sh1) := bioCoreRunEnvs cid c sh es1
      bioCoreRunEnvs cid c1 sh1 es2 := by
  induction es1 generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreRunEnvs]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact ih c' sh'

private theorem bioCoreSteps_append {cid : CoreId} {m n : Nat}
    {c0 c1 c2 : BioCoreState} {sh0 sh1 sh2 : BioSharedState}
    (h1 : BioCoreSteps cid m c0 sh0 c1 sh1) (h2 : BioCoreSteps cid n c1 sh1 c2 sh2) :
    BioCoreSteps cid (m + n) c0 sh0 c2 sh2 := by
  induction h1 with
  | zero _ _ => simpa using h2
  | step env hs _ ih => rw [Nat.succ_add]; exact .step env hs (ih h2)

public section

/-- **Core 0 Compute & Park (`bioProg0_compute_steps`):**
From `pc = 4#32`: blocks cleanly while FIFO 0 is empty; once `FIFO 0 = [x]` and FIFO 1 is
writable, 5 steps pop `x`, compute `y0 = bioCore0Spec x = 3 * x + 1` (via `KrakenBridge`),
push `y0` to FIFO 1, and park permanently at `pc = 24#32` (`beq x0, x0, 0`) with zero side
effects, for ANY `x : BitVec 32` and ANY per-step `BioCoreEnv`s. -/
theorem bioProg0_compute_steps (x : BitVec 32) (e0 e1 e2 e3 e4 : BioCoreEnv)
    (c : BioCoreState) (sh : BioSharedState)
    (him : bioProgImemLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32)
    (hf0 : (sh.fifos.get 0).entries = [x]) (hf1w : (sh.fifos.get 1).writable = true) :
    (∀ shE env, bioProgImemLoaded 0 (shE.imems.get 0) → (shE.fifos.get 0).readable = false →
      stepCore 0 c shE env = (c, shE, .blocked (.fifoEmpty 0))) ∧
    let c' := { c with
      pc := 24#32
      regs := ((c.regs.set .a0 x).set .a1 3#32).set .a0 (bioCore0Spec x) }
    let sh' := { sh with
      fifos := (sh.fifos.set 0 { entries := [], lastRead := x }).set 1
        ((sh.fifos.get 1).push (bioCore0Spec x)) }
    bioCoreRunEnvs 0 c sh [e0, e1, e2, e3, e4] = (c', sh') ∧
    BioCoreSteps 0 5 c sh c' sh' ∧
    (∀ envP, stepCore 0 c' sh' envP = (c', sh', .stepped)) ∧
    (∀ envs, bioCoreRunEnvs 0 c' sh' envs = (c', sh')) := by
  have hread0 : (sh.fifos.get 0).readable = true := by unfold BioFifo.readable; rw [hf0]; rfl
  let c1 : BioCoreState := { c with pc := 8#32, regs := c.regs.set .a0 x }
  let sh1 : BioSharedState :=
    { sh with fifos := sh.fifos.set 0 { entries := [], lastRead := x } }
  have hs0 : stepCore 0 c sh e0 = (c1, sh1, .stepped) := by
    rw [bioProg0_step_pc4_ok c sh e0 him hnt hnp hpc hread0]
    simp only [hf0]; rfl
  have ⟨hrunK, hstepsK⟩ :=
    bioProg0_mul_kernel_via_kraken x e1 e2 e3 c1 sh1 him hnt hnp rfl rfl
  let c4 : BioCoreState :=
    { c1 with pc := 20#32, regs := (c1.regs.set .a1 3#32).set .a0 (bioCore0Spec x) }
  have hf1w1 : (sh1.fifos.get 1).writable = true := by
    simp only [sh1, Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1)]; exact hf1w
  let c5 : BioCoreState := { c4 with pc := 24#32 }
  let sh5 : BioSharedState :=
    { sh1 with fifos := sh1.fifos.set 1 ((sh.fifos.get 1).push (bioCore0Spec x)) }
  have hs4 : stepCore 0 c4 sh1 e4 = (c5, sh5, .stepped) := by
    rw [bioProg0_step_pc20_ok c4 sh1 e4 him hnt hnp rfl hf1w1]
    simp only [sh1, Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1)]
    rfl
  have hpark : ∀ envP, stepCore 0 c5 sh5 envP = (c5, sh5, .stepped) := fun envP =>
    bioProg0_step_pc24 c5 sh5 envP him hnt hnp rfl
  refine ⟨fun shE env himE hempty => bioProg0_step_pc4_empty c shE env himE hnt hnp hpc hempty,
    ?_, ?_, hpark, bioCoreRunEnvs_park hpark⟩
  · change (let (c1', sh1', _) := stepCore 0 c sh e0
            bioCoreRunEnvs 0 c1' sh1' ([e1, e2, e3] ++ [e4])) = (c5, sh5)
    rw [hs0]; dsimp only
    rw [bioCoreRunEnvs_append, hrunK]; dsimp only
    change bioCoreRunEnvs 0 c4 sh1 [e4] = (c5, sh5)
    simp only [bioCoreRunEnvs, hs4]
  · exact .step e0 hs0 (bioCoreSteps_append hstepsK (.step e4 hs4 (.zero c5 sh5)))

/-- **Core 1 Compute & Park (`bioProg1_compute_steps`):**
From reset (`pc = 0#32`): blocks cleanly while FIFO 1 is empty; once `FIFO 1 = [y0]` and
FIFO 2 is writable, 3 steps pop `y0`, compute `y1 = bioCore1Spec y0 = y0 ^^^ 0x4A`, push
`y1` to FIFO 2, and park permanently at `pc = 12#32` (`beq x0, x0, 0`), for ANY `y0` and
ANY `BioCoreEnv`s. -/
theorem bioProg1_compute_steps (y0 : BitVec 32) (e0 e1 e2 : BioCoreEnv)
    (c : BioCoreState) (sh : BioSharedState)
    (him : bioProgImemLoaded 1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hf1 : (sh.fifos.get 1).entries = [y0]) (hf2w : (sh.fifos.get 2).writable = true) :
    (∀ shE env, bioProgImemLoaded 1 (shE.imems.get 1) → (shE.fifos.get 1).readable = false →
      stepCore 1 c shE env = (c, shE, .blocked (.fifoEmpty 1))) ∧
    let c' := { c with pc := 12#32, regs := (c.regs.set .a0 y0).set .a0 (bioCore1Spec y0) }
    let sh' := { sh with
      fifos := (sh.fifos.set 1 { entries := [], lastRead := y0 }).set 2
        ((sh.fifos.get 2).push (bioCore1Spec y0)) }
    bioCoreRunEnvs 1 c sh [e0, e1, e2] = (c', sh') ∧
    BioCoreSteps 1 3 c sh c' sh' ∧
    (∀ envP, stepCore 1 c' sh' envP = (c', sh', .stepped)) ∧
    (∀ envs, bioCoreRunEnvs 1 c' sh' envs = (c', sh')) := by
  have hread1 : (sh.fifos.get 1).readable = true := by unfold BioFifo.readable; rw [hf1]; rfl
  let c1 : BioCoreState := { c with pc := 4#32, regs := c.regs.set .a0 y0 }
  let sh1 : BioSharedState :=
    { sh with fifos := sh.fifos.set 1 { entries := [], lastRead := y0 } }
  have hs0 : stepCore 1 c sh e0 = (c1, sh1, .stepped) := by
    rw [bioProg1_step_pc0_ok c sh e0 him hnt hnp hpc hread1]
    simp only [hf1]; rfl
  let c2 : BioCoreState := { c1 with pc := 8#32, regs := c1.regs.set .a0 (bioCore1Spec y0) }
  have hs1 : stepCore 1 c1 sh1 e1 = (c2, sh1, .stepped) := by
    rw [bioProg1_step_pc4 c1 sh1 e1 him hnt hnp rfl]; rfl
  have hf2w1 : (sh1.fifos.get 2).writable = true := by
    simp only [sh1, Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 2)]; exact hf2w
  let c3 : BioCoreState := { c2 with pc := 12#32 }
  let sh3 : BioSharedState :=
    { sh1 with fifos := sh1.fifos.set 2 ((sh.fifos.get 2).push (bioCore1Spec y0)) }
  have hs2 : stepCore 1 c2 sh1 e2 = (c3, sh3, .stepped) := by
    rw [bioProg1_step_pc8_ok c2 sh1 e2 him hnt hnp rfl hf2w1]
    simp only [sh1, Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 2)]; rfl
  have hpark : ∀ envP, stepCore 1 c3 sh3 envP = (c3, sh3, .stepped) := fun envP =>
    bioProg1_step_pc12 c3 sh3 envP him hnt hnp rfl
  exact ⟨fun shE env himE hempty => bioProg1_step_pc0_empty c shE env himE hnt hnp hpc hempty,
    by simp only [bioCoreRunEnvs, hs0, hs1, hs2]; rfl,
    .step e0 hs0 (.step e1 hs1 (.step e2 hs2 (.zero c3 sh3))),
    hpark, bioCoreRunEnvs_park hpark⟩

/-- **Core 2 Compute & Park (`bioProg2_compute_steps`):**
From reset (`pc = 0#32`): blocks cleanly while FIFO 2 is empty; once `FIFO 2 = [y1]` and
FIFO 3 is writable, 5 steps pop `y1`, compute `y2 = bioCore2Spec y1 = 5 * y1 + 7` (via
`KrakenBridge`), push `y2` to FIFO 3, and park permanently at `pc = 20#32` (`beq x0, x0, 0`),
for ANY `y1 : BitVec 32` and ANY `BioCoreEnv`s. -/
theorem bioProg2_compute_steps (y1 : BitVec 32) (e0 e1 e2 e3 e4 : BioCoreEnv)
    (c : BioCoreState) (sh : BioSharedState)
    (him : bioProgImemLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hf2 : (sh.fifos.get 2).entries = [y1]) (hf3w : (sh.fifos.get 3).writable = true) :
    (∀ shE env, bioProgImemLoaded 2 (shE.imems.get 2) → (shE.fifos.get 2).readable = false →
      stepCore 2 c shE env = (c, shE, .blocked (.fifoEmpty 2))) ∧
    let c' := { c with
      pc := 20#32
      regs := ((c.regs.set .a0 y1).set .a1 5#32).set .a0 (bioCore2Spec y1) }
    let sh' := { sh with
      fifos := (sh.fifos.set 2 { entries := [], lastRead := y1 }).set 3
        ((sh.fifos.get 3).push (bioCore2Spec y1)) }
    bioCoreRunEnvs 2 c sh [e0, e1, e2, e3, e4] = (c', sh') ∧
    BioCoreSteps 2 5 c sh c' sh' ∧
    (∀ envP, stepCore 2 c' sh' envP = (c', sh', .stepped)) ∧
    (∀ envs, bioCoreRunEnvs 2 c' sh' envs = (c', sh')) := by
  have hread2 : (sh.fifos.get 2).readable = true := by unfold BioFifo.readable; rw [hf2]; rfl
  let c1 : BioCoreState := { c with pc := 4#32, regs := c.regs.set .a0 y1 }
  let sh1 : BioSharedState :=
    { sh with fifos := sh.fifos.set 2 { entries := [], lastRead := y1 } }
  have hs0 : stepCore 2 c sh e0 = (c1, sh1, .stepped) := by
    rw [bioProg2_step_pc0_ok c sh e0 him hnt hnp hpc hread2]
    simp only [hf2]; rfl
  have ⟨hrunK, hstepsK⟩ :=
    bioProg2_mul_kernel_via_kraken y1 e1 e2 e3 c1 sh1 him hnt hnp rfl rfl
  let c4 : BioCoreState :=
    { c1 with pc := 16#32, regs := (c1.regs.set .a1 5#32).set .a0 (bioCore2Spec y1) }
  have hf3w1 : (sh1.fifos.get 3).writable = true := by
    simp only [sh1, Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 3)]; exact hf3w
  let c5 : BioCoreState := { c4 with pc := 20#32 }
  let sh5 : BioSharedState :=
    { sh1 with fifos := sh1.fifos.set 3 ((sh.fifos.get 3).push (bioCore2Spec y1)) }
  have hs4 : stepCore 2 c4 sh1 e4 = (c5, sh5, .stepped) := by
    rw [bioProg2_step_pc16_ok c4 sh1 e4 him hnt hnp rfl hf3w1]
    simp only [sh1, Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 3)]; rfl
  have hpark : ∀ envP, stepCore 2 c5 sh5 envP = (c5, sh5, .stepped) := fun envP =>
    bioProg2_step_pc20 c5 sh5 envP him hnt hnp rfl
  refine ⟨fun shE env himE hempty => bioProg2_step_pc0_empty c shE env himE hnt hnp hpc hempty,
    ?_, ?_, hpark, bioCoreRunEnvs_park hpark⟩
  · change (let (c1', sh1', _) := stepCore 2 c sh e0
            bioCoreRunEnvs 2 c1' sh1' ([e1, e2, e3] ++ [e4])) = (c5, sh5)
    rw [hs0]; dsimp only
    rw [bioCoreRunEnvs_append, hrunK]; dsimp only
    change bioCoreRunEnvs 2 c4 sh1 [e4] = (c5, sh5)
    simp only [bioCoreRunEnvs, hs4]
  · exact .step e0 hs0 (bioCoreSteps_append hstepsK (.step e4 hs4 (.zero c5 sh5)))

/-- **Core 3 Compute, Hardware `core_id` Read, Signal & Park (`bioProg3_compute_steps`):**
From reset (`pc = 0#32`, `gpioMask = bioGpioMaskReset`): blocks cleanly while FIFO 3 is
empty; once `FIFO 3 = [y2]` and FIFO 0 is writable, 7 steps pop `y2`, extract hardware
`core_id = 3` from `x31` via two `srli 15` (for ANY `e1.clkCount : BitVec 30`), compute
`y3 = bioCore3Spec y2 = y2 + 3`, push `y3` to FIFO 0, set `event[0] = 1` & `gpio.out[0] = 1`,
and park permanently at `pc = 28#32` (`beq x0, x0, 0`). -/
theorem bioProg3_compute_steps (y2 : BitVec 32) (e0 e1 e2 e3 e4 e5 e6 : BioCoreEnv)
    (c : BioCoreState) (sh : BioSharedState)
    (him : bioProgImemLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hgm : c.gpioMask = bioGpioMaskReset)
    (hf3 : (sh.fifos.get 3).entries = [y2]) (hf0w : (sh.fifos.get 0).writable = true) :
    (∀ shE env, bioProgImemLoaded 3 (shE.imems.get 3) → (shE.fifos.get 3).readable = false →
      stepCore 3 c shE env = (c, shE, .blocked (.fifoEmpty 3))) ∧
    let c' := { c with
      pc := 28#32
      regs := ((c.regs.set .a0 y2).set .a1 3#32).set .a0 (bioCore3Spec y2) }
    let sh' := { sh with
      fifos := (sh.fifos.set 3 { entries := [], lastRead := y2 }).set 0
        ((sh.fifos.get 0).push (bioCore3Spec y2))
      eventBits := sh.eventBits ||| 1#24
      gpio := sh.gpio.withOut (sh.gpio.out ||| 1#32) }
    bioCoreRunEnvs 3 c sh [e0, e1, e2, e3, e4, e5, e6] = (c', sh') ∧
    BioCoreSteps 3 7 c sh c' sh' ∧
    sh'.eventBits.getLsbD 0 = true ∧
    sh'.gpio.out.getLsbD 0 = true ∧
    (∀ envP, stepCore 3 c' sh' envP = (c', sh', .stepped)) ∧
    (∀ envs, bioCoreRunEnvs 3 c' sh' envs = (c', sh')) := by
  have hread3 : (sh.fifos.get 3).readable = true := by unfold BioFifo.readable; rw [hf3]; rfl
  let c1 : BioCoreState := { c with pc := 4#32, regs := c.regs.set .a0 y2 }
  let sh1 : BioSharedState :=
    { sh with fifos := sh.fifos.set 3 { entries := [], lastRead := y2 } }
  have hs0 : stepCore 3 c sh e0 = (c1, sh1, .stepped) := by
    rw [bioProg3_step_pc0_ok c sh e0 him hnt hnp hpc hread3]
    simp only [hf3]; rfl
  let c2 : BioCoreState :=
    { c1 with pc := 8#32, regs := c1.regs.set .a1 ((3#2 ++ e1.clkCount).ushiftRight 15) }
  have hs1 : stepCore 3 c1 sh1 e1 = (c2, sh1, .stepped) :=
    bioProg3_step_pc4 c1 sh1 e1 him hnt hnp rfl
  let c3 : BioCoreState := { c1 with pc := 12#32, regs := c1.regs.set .a1 3#32 }
  have hs2 : stepCore 3 c2 sh1 e2 = (c3, sh1, .stepped) := by
    rw [bioProg3_step_pc8 c2 sh1 e2 him hnt hnp rfl]
    dsimp only [c2, c3, BioRegs.set]; rw [cid3_srli15_srli15]
  let c4 : BioCoreState := { c3 with pc := 16#32, regs := c3.regs.set .a0 (bioCore3Spec y2) }
  have hs3 : stepCore 3 c3 sh1 e3 = (c4, sh1, .stepped) := by
    rw [bioProg3_step_pc12 c3 sh1 e3 him hnt hnp rfl]; rfl
  have hf0w1 : (sh1.fifos.get 0).writable = true := by
    simp only [sh1, Vec4.get_set_of_ne _ (by decide : (3 : FifoId) ≠ 0)]; exact hf0w
  let c5 : BioCoreState := { c4 with pc := 20#32 }
  let sh5 : BioSharedState :=
    { sh1 with fifos := sh1.fifos.set 0 ((sh.fifos.get 0).push (bioCore3Spec y2)) }
  have hs4 : stepCore 3 c4 sh1 e4 = (c5, sh5, .stepped) := by
    rw [bioProg3_step_pc16_ok c4 sh1 e4 him hnt hnp rfl hf0w1]
    simp only [sh1, Vec4.get_set_of_ne _ (by decide : (3 : FifoId) ≠ 0)]; rfl
  let c6 : BioCoreState := { c4 with pc := 24#32 }
  let sh6 : BioSharedState := { sh5 with eventBits := sh.eventBits ||| 1#24 }
  have hs5 : stepCore 3 c5 sh5 e5 = (c6, sh6, .stepped) :=
    bioProg3_step_pc20 c5 sh5 e5 him hnt hnp rfl
  let c7 : BioCoreState := { c4 with pc := 28#32 }
  let sh7 : BioSharedState :=
    { sh6 with gpio := sh.gpio.withOut (sh.gpio.out ||| 1#32) }
  have hs6 : stepCore 3 c6 sh6 e6 = (c7, sh7, .stepped) := by
    rw [bioProg3_step_pc24 c6 sh6 e6 him hnt hnp rfl]
    have hmask1 : c6.gpioMask &&& 1#32 = 1#32 := by
      change c.gpioMask &&& 1#32 = 1#32; rw [hgm]; rfl
    rw [hmask1]
  have hpark : ∀ envP, stepCore 3 c7 sh7 envP = (c7, sh7, .stepped) := fun envP =>
    bioProg3_step_pc28 c7 sh7 envP him hnt hnp rfl
  have hgpioOut : sh7.gpio.out = sh.gpio.out ||| 1#32 := by
    dsimp only [sh7, GpioState.withOut]; cases sh.gpio.snapOut <;> rfl
  refine ⟨fun shE env himE hempty => bioProg3_step_pc0_empty c shE env himE hnt hnp hpc hempty,
    by simp only [bioCoreRunEnvs, hs0, hs1, hs2, hs3, hs4, hs5, hs6]; rfl,
    .step e0 hs0 (.step e1 hs1 (.step e2 hs2 (.step e3 hs3
      (.step e4 hs4 (.step e5 hs5 (.step e6 hs6 (.zero c7 sh7))))))),
    by simp only [BitVec.getLsbD_or, show (1#24).getLsbD 0 = true from rfl, Bool.or_true],
    by rw [hgpioOut, BitVec.getLsbD_or, show (1#32).getLsbD 0 = true from rfl, Bool.or_true],
    hpark, bioCoreRunEnvs_park hpark⟩


end

/-! ## 3. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg0_mul_kernel_via_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg0_mul_kernel_via_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg2_mul_kernel_via_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg2_mul_kernel_via_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg0_ready_step'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg0_ready_step

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg0_compute_steps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg0_compute_steps

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg1_compute_steps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg1_compute_steps

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg2_compute_steps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg2_compute_steps

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg3_compute_steps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProg3_compute_steps


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
