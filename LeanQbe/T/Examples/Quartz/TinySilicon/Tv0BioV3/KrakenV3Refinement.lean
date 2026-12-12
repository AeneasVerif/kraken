/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Decode
public import Kraken.RISCV.Semantics
public import Kraken.RISCV.Regs
public import Kraken.RISCV.ByteSem
public import Kraken.OmniSemantics
public import Kraken.Mem
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3Refinement
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Complete End-to-End Refinement from `TV0Bio v3` Quartz RTL to Kraken `RV32IMC`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.KrakenV3Refinement`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` `bv_decide`, `0` `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]` via `#guard_msgs #print axioms`) end-to-end refinement
connecting ALL THREE synthesizable Quartz RTL blocks (**`qRvcDecomp` + `qTv0CoreV3` + `qMulUnit`**)
directly to **`Kraken.RISCV`** with **`rv32imcCfg`** (`xlen := .RV32, hasM := true, hasC := true`):

1. **`rv32imcCfg` & `isTv0V3Rv32emInstr`:**
   Covers ALL 10 RV32EC opcode families PLUS `MUL`, `MULH`, `MULHSU`, `MULHU` over `x0..x15`.
2. **Exact Hardware Handshake (`qTv0CoreV3MulExec`):**
   Probes `qTv0CoreV3` (`en = 0#1`) for `mulReq`; when asserted, launches our actual synthesizable
   32-cycle constant-time **`qMulUnit`** (`mulStep` + 32× `mulRun` + done sample) and feeds
   `mulOut.result` back into `qTv0CoreV3.interp` (`en = 1#1`), preserving `mst.busy = 0#1`!
3. **`qTv0CoreV3_refines_kraken_exec`:**
   Direct single-step refinement of `qTv0CoreV3` + `qMulUnit` against `Kraken.RISCV.execDecoded
   rv32imcCfg` across ALL RV32EC + `MUL`/`MULH`/`MULHSU`/`MULHU` instructions (composing
   `MulUnit.qMulUnit_32cyc_exact` and `CoreV3Refinement.qTv0CoreV3_refines_spec`!).
4. **`qTv0CoreV3_refines_kraken_step1`:**
   Complete Harvard byte-fetching refinement composing `qRvcDecomp` + `qTv0CoreV3` + `qMulUnit`
   directly against `Kraken.RISCV.byteStep1 rv32imcCfg`.
5. **`qTv0CoreV3_eventually_refines_kraken`:**
   Multi-step `Eventually` transfer theorem lifting ANY Kraken `RV32IMC` program correctness proof
   directly onto a finite execution trace of `qRvcDecomp` + `qTv0CoreV3` + `qMulUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.KrakenV3Refinement

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
  (AluOp BranchOp instrOpcode instrRd instrFunct3 instrRs1 instrRs2 instrFunct7
   immI immS immB immU immJ opcLui opcAuipc opcJal opcJalr opcBranch opcOpImm opcOp)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec (Tv0ArchState Tv0MemOp)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3Refinement

@[expose] public section

/-! ## 1. `RV32IMC` Configuration, Instruction Filter, & Quartz Hardware Composition -/

/-- Kraken RISC-V configuration matching `TV0Bio v3` (`RV32IMC`: 32-bit, with M and C). -/
abbrev rv32imcCfg : Kraken.RISCV.Config :=
  { xlen := .RV32, hasM := true, hasC := true }

/-- Computable RV32M multiply filter (`MUL`, `MULH`, `MULHSU`, `MULHU` over `x0..x15`). -/
def isTv0V3MulInstrBool (ins : Kraken.RISCV.Instr) : Bool :=
  match ins.op with
  | .MUL rd rs1 rs2 | .MULH rd rs1 rs2 | .MULHSU rd rs1 rs2 | .MULHU rd rs1 rs2 =>
      isRv32eReg rd && isRv32eReg rs1 && isRv32eReg rs2
  | _ => false

/-- Computable RV32EM instruction filter: all RV32E base instructions (`isTv0Rv32eInstrBool`)
PLUS `MUL`, `MULH`, `MULHSU`, `MULHU` with registers in `x0..x15`. -/
def isTv0V3Rv32emInstrBool (ins : Kraken.RISCV.Instr) : Bool :=
  isTv0Rv32eInstrBool ins || isTv0V3MulInstrBool ins

/-- Proposition asserting that `ins` is a legal RV32EM instruction supported by `TV0Bio v3`. -/
def isTv0V3Rv32emInstr (ins : Kraken.RISCV.Instr) : Prop :=
  isTv0V3Rv32emInstrBool ins = true

/-- Idle input vector for stepping `qMulUnit` during its 32 constant-time shift-and-add cycles. -/
def mulIdleIn : MulIn where
  rstN  := 1#1
  start := 0#1
  f3    := 0#2
  opA   := 0#32
  opB   := 0#32

/-- Exact hardware composition of synthesizable Quartz **`qTv0CoreV3`** and **`qMulUnit`**:
1. Probes `qTv0CoreV3` with `en = 0#1` to inspect combinational `mulReq`/`mulF3`/`mulOpA`/`mulOpB`.
2. If `mulReq = 1#1`, launches `qMulUnit` (`start = 1#1`), steps it for 32 constant-time cycles,
   samples `(mst', mulOut)` on the done cycle, and commits `qTv0CoreV3` with `en = 1#1` and
   `mulResult := mulOut.result`.
3. Otherwise commits `qTv0CoreV3` in 1 cycle with `en = 1#1`, `mulResult := 0#32`, keeping `mst`. -/
def qTv0CoreV3MulExec
    (st : tv0CoreStateTy.interp) (mst : MulState)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × MulState × Tv0CoreV3Out :=
  let probeIn : Tv0CoreV3In :=
    { rstN := 1#1, en := 0#1, instr := word, instrValid := valid, isComp := isComp
    , rdata := rdata, mulResult := 0#32, bioIn := bioIn, cycleCnt := cyc }
  let probeOut := Tv0CoreV3Out.ofQ (qTv0CoreV3.interp (st, probeIn.toQ)).2
  if probeOut.mulReq == 1#1 then
    let startIn : MulIn :=
      { rstN := 1#1, start := 1#1, f3 := probeOut.mulF3
      , opA := probeOut.mulOpA, opB := probeOut.mulOpB }
    let mst1 := (mulStep mst startIn).1
    let mst33 := mulRun (fun _ => mulIdleIn) 32 mst1
    let (mst', mulOut) := mulStep mst33 mulIdleIn
    let commitIn : Tv0CoreV3In :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulResult := mulOut.result, bioIn := bioIn, cycleCnt := cyc }
    let res := qTv0CoreV3.interp (st, commitIn.toQ)
    (res.1, mst', Tv0CoreV3Out.ofQ res.2)
  else
    let commitIn : Tv0CoreV3In :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulResult := 0#32, bioIn := bioIn, cycleCnt := cyc }
    let res := qTv0CoreV3.interp (st, commitIn.toQ)
    (res.1, mst, Tv0CoreV3Out.ofQ res.2)

/-- Complete Harvard step of synthesizable Quartz **`qRvcDecomp` + `qTv0CoreV3` + `qMulUnit`**
over instruction image `(img, baseAddr)` and byte data memory `dmem`:
- Inside `[baseAddr, baseAddr + img.size)`: fetches via `qTv0Fetch` (`qRvcDecomp`), reads data bus
  via `memWord32`, executes `qTv0CoreV3MulExec`, and updates `dmem` via `applyTv0MemOp`.
- Outside `[baseAddr, baseAddr + img.size)`: stutters `qTv0CoreV3` with `en = 0#1`. -/
noncomputable def qTv0V3HarvardStep (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreStateTy.interp) (mst : MulState) (dmem : Mem 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × MulState × Mem 32 :=
  let pc := (coreStateToArch st).pc
  if Kraken.RISCV.pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) then
    let (word, valid, isComp) := qTv0Fetch img baseAddr pc
    let rdata := memWord32 dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0CoreV3MulExec st mst word valid isComp rdata bioIn cyc
    (res.1, res.2.1, applyTv0MemOp dmem (coreV3OutToMemOp res.2.2))
  else
    let inp : Tv0CoreV3In :=
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, mulResult := 0#32, bioIn := bioIn, cycleCnt := cyc }
    let res := qTv0CoreV3.interp (st, inp.toQ)
    (res.1, mst, dmem)

/-- Multi-step execution of our synthesizable Quartz `qRvcDecomp` + `qTv0CoreV3` + `qMulUnit`
Harvard machine driven by an arbitrary external `(bioIn, cycleCnt)` stream. -/
noncomputable def qTv0V3HarvardRun (img : ByteArray) (baseAddr : BitVec 32)
    (bioStream : Nat → BitVec 8 × BitVec 32) :
    Nat → tv0CoreStateTy.interp × MulState × Mem 32 →
      tv0CoreStateTy.interp × MulState × Mem 32
  | 0, cur => cur
  | n + 1, cur =>
    let nxt := qTv0V3HarvardStep img baseAddr cur.1 cur.2.1 cur.2.2
                 (bioStream 0).1 (bioStream 0).2
    qTv0V3HarvardRun img baseAddr (fun k => bioStream (k + 1)) n nxt

/-- Predicate asserting that the instruction fetched at `pc` from `(img, baseAddr)` (if inside the
image and decodable) satisfies `isTv0V3Rv32emInstr`. -/
def fetchedIsTv0V3Rv32em (img : ByteArray) (baseAddr : BitVec 32) (pc : Int64) : Prop :=
  Kraken.RISCV.pcInImage baseAddr img.size pc →
  let off := pc.toUInt64.toNat - baseAddr.toNat
  let lo16 := Kraken.RISCV.readU16LE img off
  if lo16.extractLsb' 0 2 == 3#2 then
    ∀ ins, Kraken.RISCV.decode32 .RV32 (Kraken.RISCV.readU32LE img off) = some ins →
      isTv0V3Rv32emInstr ins
  else
    ∀ ins, Kraken.RISCV.decode16 .RV32 lo16 = some ins →
      isTv0V3Rv32emInstr ins

/-- Whole-image RV32EM predicate: every reachable instruction in `(img, baseAddr)` satisfies
`isTv0V3Rv32emInstr`. -/
def imageIsTv0V3Rv32em (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ pc : Int64, fetchedIsTv0V3Rv32em img baseAddr pc

end

/-! ## 2. Base RV32E Equivalence & `RV32M` Multiply Helper Lemmas (`<= std3`) -/

public section

private noncomputable def optIsV3Mul : Option Kraken.RISCV.Instr → Bool
  | some ins => isTv0V3MulInstrBool ins
  | none => false

private theorem decode32_not_amo_or_sys_v3 (word : BitVec 32) :
    optIsV3Mul (Kraken.RISCV.decodeAmo word) = false ∧
    optIsV3Mul (Kraken.RISCV.decodeSystem word) = false := by
  constructor
  · dsimp only [Kraken.RISCV.decodeAmo]
    simp only [apply_ite optIsV3Mul, optIsV3Mul.eq_1, optIsV3Mul.eq_2,
      isTv0V3MulInstrBool, ite_self]
  · dsimp only [Kraken.RISCV.decodeSystem]
    simp only [apply_ite optIsV3Mul, optIsV3Mul.eq_1, optIsV3Mul.eq_2,
      isTv0V3MulInstrBool, ite_self]

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

private theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨
    x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  revert x; decide

private theorem rv32imcCfg_ialign : rv32imcCfg.ialign = 2 := rfl

private theorem isRv32eReg_iff_lt16 (r : BitVec 5) :
    isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r) = true ↔ r.toNat < 16 := by
  have hToNat : (Kraken.RISCV.Reg.ofBitVec5 r).toNat = r.toNat := by
    revert r; decide
  simp [isRv32eReg, hToNat]

private theorem isLegalReg_of_lt16 (r : BitVec 5) (h : r.toNat < 16) :
    Spec.isLegalReg r = true := by
  simp [Spec.isLegalReg, Spec.isGprIdx, h]

private theorem rvRd_eq (w : BitVec 32) : Kraken.RISCV.rvRd w = instrRd w := rfl
private theorem rvRs1_eq (w : BitVec 32) : Kraken.RISCV.rvRs1 w = instrRs1 w := rfl
private theorem rvRs2_eq (w : BitVec 32) : Kraken.RISCV.rvRs2 w = instrRs2 w := rfl
private theorem rvFunct3_eq (w : BitVec 32) : Kraken.RISCV.rvFunct3 w = instrFunct3 w := rfl
private theorem rvFunct7_eq (w : BitVec 32) : Kraken.RISCV.rvFunct7 w = instrFunct7 w := rfl

private theorem int64_zext32_toUInt64_toNat (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  have h : (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toBitVec = x.setWidth 64 := rfl
  rw [show (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat =
      (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toBitVec.toNat from rfl, h]
  simp only [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem bv32_getLsbD0_iff_mod2 (x : BitVec 32) :
    x.getLsbD 0 = false ↔ x.toNat % 2 = 0 := by
  simp only [BitVec.getLsbD, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]

private theorem bv32_add_even (a b : BitVec 32)
    (ha : a.getLsbD 0 = false) (hb : b.getLsbD 0 = false) :
    (a + b).getLsbD 0 = false := by
  rw [bv32_getLsbD0_iff_mod2] at ha hb ⊢
  rw [BitVec.toNat_add]; omega

private theorem pcNextSeq_even (s : Tv0ArchState) (hEv : s.pc.getLsbD 0 = false) (ic : Bool) :
    (s.pc + if ic then 2#32 else 4#32).getLsbD 0 = false := by
  apply bv32_add_even _ _ hEv
  cases ic <;> decide

private theorem reg_ofBitVec5_eq_ofFin (r : BitVec 5) (h : r.toNat < 16) :
    Kraken.RISCV.Reg.ofBitVec5 r = Kraken.RISCV.Reg.ofFin ⟨r.toNat, by omega⟩ := by
  revert r h; decide

private theorem bv5_lt16_cases (x : BitVec 5) (hx : x.toNat < 16) :
    x = 0#5 ∨ x = 1#5 ∨ x = 2#5 ∨ x = 3#5 ∨ x = 4#5 ∨ x = 5#5 ∨ x = 6#5 ∨ x = 7#5 ∨
    x = 8#5 ∨ x = 9#5 ∨ x = 10#5 ∨ x = 11#5 ∨ x = 12#5 ∨ x = 13#5 ∨ x = 14#5 ∨ x = 15#5 := by
  revert x hx; decide

private theorem readRegBio_eq_kraken {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    (hRel : archRel s kst) (bioIn : BitVec 8) (cyc : BitVec 32)
    (r : BitVec 5) (hr : r.toNat < 16) :
    Spec.readRegBio s bioIn cyc r = kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 r) := by
  unfold Spec.readRegBio
  simp only [hr, ↓reduceDIte]
  rw [reg_ofBitVec5_eq_ofFin r hr]
  by_cases h0 : (r == 0#5) = true
  · have hr0 : r = 0#5 := beq_iff_eq.mp h0
    subst hr0; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact hRel.2.2.2 ⟨r.toNat, hr⟩

private theorem regFile_get_set_fin16 (rf : Kraken.RISCV.RegFile 32)
    (rd : BitVec 5) (hrd : rd.toNat < 16) (v : BitVec 32) (i : Fin 16) :
    (rf.set (Kraken.RISCV.Reg.ofBitVec5 rd) v).get (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩) =
      if rd == 0#5 then rf.get (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩)
      else if i.val == rd.toNat then v
      else rf.get (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩) := by
  rcases i with ⟨iv, hiv⟩
  have hrdCases := bv5_lt16_cases rd hrd
  have hiCases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7 ∨
      iv = 8 ∨ iv = 9 ∨ iv = 10 ∨ iv = 11 ∨ iv = 12 ∨ iv = 13 ∨ iv = 14 ∨ iv = 15 := by omega
  rcases hrdCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem archRel_writeRegBio {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    (hRel : archRel s kst) (rd : BitVec 5) (hrd : rd.toNat < 16) (v nextPc : BitVec 32)
    (hEv : nextPc.getLsbD 0 = false) (dmem' : Mem 32) :
    archRel
      { Spec.writeRegBio { s with qwaitReq := false } rd v with pc := nextPc }
      ⟨{ kst.data with regs := kst.data.regs.set (Kraken.RISCV.Reg.ofBitVec5 rd) v,
                        dmem := dmem' },
        Int64.ofBitVec (nextPc.zeroExtend 64)⟩ := by
  refine ⟨?_, hEv, rfl, ?_⟩
  · unfold Spec.writeRegBio
    by_cases h0 : (rd == 0#5) = true
    · simp [h0, hRel.1]
    · simp [h0, hrd, hRel.1]
  · intro i
    rw [regFile_get_set_fin16 kst.data.regs rd hrd v i]
    unfold Spec.writeRegBio
    by_cases h0 : (rd == 0#5) = true
    · simp only [h0, ↓reduceIte]; exact hRel.2.2.2 i
    · simp only [h0, hrd, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : (i.val == rd.toNat) = true
      · simp [hi]
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]; exact hRel.2.2.2 i

private theorem execDecoded_nextPc_eq (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (hRel : archRel s kst) (isComp : BitVec 1) :
    Int64.ofBitVec
      (((kst.pc.toBitVec.setWidth 32) +
        BitVec.ofNat 32 (if isComp == 1#1 then 2 else 4)).zeroExtend 64) =
    Int64.ofBitVec ((s.pc + if isComp == 1#1 then 2#32 else 4#32).zeroExtend 64) := by
  have hPc32 : kst.pc.toBitVec.setWidth 32 = s.pc := by
    rw [hRel.2.2.1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (Int64.ofBitVec (s.pc.zeroExtend 64)).toBitVec = s.pc.zeroExtend 64 := rfl
    rw [h1]; simp [hi]
  rw [hPc32]
  rcases bv1_cases isComp with rfl | rfl <;> rfl

/-- On every base RV32E instruction (`isTv0Rv32eInstr ins`), `execDecoded rv32imcCfg` is
definitionally identical to `execDecoded rv32icCfg`. -/
private theorem kraken_execDecoded_rv32imc_eq_rv32ic_of_rv32e
    (kst : Kraken.RISCV.MachineState 32) (sz : Nat) (ins : Kraken.RISCV.Instr)
    (hRv32e : isTv0Rv32eInstr ins) :
    Kraken.RISCV.execDecoded rv32imcCfg kst sz ins .done =
      Kraken.RISCV.execDecoded rv32icCfg kst sz ins .done := by
  rcases ins with ⟨op⟩
  cases op <;> try rfl
  all_goals simp [isTv0Rv32eInstr, isTv0Rv32eInstrBool] at hRv32e

private theorem ite_eq_right {α : Type} {c : Bool} {t f : α} (h : ¬(c = true)) :
    (if c = true then t else f) = f := by
  cases c
  · rfl
  · exact absurd rfl h

/-- Every 32-bit word that decodes to a base RV32E instruction under `Kraken.RISCV.decode32 .RV32`
is neither a `Zbb` op nor an `RV32M` multiply op. -/
private theorem decode32_rv32e_no_zbb_no_mul (word : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hDec : Kraken.RISCV.decode32 .RV32 word = some ins) (hRv32e : isTv0Rv32eInstr ins) :
    (instrOpcode word = opcOpImm →
      isZbbImmOp (instrFunct3 word) (instrFunct7 word) (instrRs2 word) = false) ∧
    (instrOpcode word = opcOp →
      isZbbRegOp (instrFunct3 word) (instrFunct7 word) = false) ∧
    (instrOpcode word = opcOp →
      isRv32mMulOp (instrFunct3 word) (instrFunct7 word) = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hOpc
    unfold Kraken.RISCV.decode32 at hDec
    have hOpEq : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opImm := hOpc
    rw [hOpEq] at hDec
    simp only [show (Kraken.RISCV.opImm == Kraken.RISCV.opLui) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opAuipc) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opJal) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opJalr) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opBranch) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opLoad) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opStore) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opImm) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec
    unfold Kraken.RISCV.decodeOpImm at hDec
    dsimp only at hDec
    rw [rvFunct3_eq, rvFunct7_eq] at hDec
    rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · rw [hf3]; rfl
    · rw [hf3] at hDec ⊢
      by_cases hf7 : (instrFunct7 word == 0#7) = true
      · rw [beq_iff_eq.mp hf7]; rfl
      · simp [hf7] at hDec
    · rw [hf3]; rfl
    · rw [hf3]; rfl
    · rw [hf3]; rfl
    · rw [hf3] at hDec ⊢
      by_cases hf70 : (instrFunct7 word == 0#7) = true
      · rw [beq_iff_eq.mp hf70]; rfl
      · by_cases hf720 : (instrFunct7 word == 0b0100000#7) = true
        · rw [beq_iff_eq.mp hf720]; rfl
        · simp [hf70, hf720] at hDec
    · rw [hf3]; rfl
    · rw [hf3]; rfl
  · intro hOpc
    unfold Kraken.RISCV.decode32 at hDec
    have hOpEq : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opReg := hOpc
    rw [hOpEq] at hDec
    simp only [show (Kraken.RISCV.opReg == Kraken.RISCV.opLui) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opAuipc) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opJal) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opJalr) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opBranch) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opLoad) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opStore) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opImm) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opImm32) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opReg) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec
    unfold Kraken.RISCV.decodeOpReg at hDec
    dsimp only at hDec
    rw [rvFunct3_eq, rvFunct7_eq] at hDec
    by_cases hf70 : (instrFunct7 word == 0#7) = true
    · rw [beq_iff_eq.mp hf70]; rfl
    · rw [ite_eq_right hf70] at hDec
      by_cases hf720 : (instrFunct7 word == 0b0100000#7) = true
      · rw [beq_iff_eq.mp hf720] at hDec ⊢
        simp only [show (0b0100000#7 == 0b0100000#7) = true from rfl, ↓reduceIte] at hDec
        rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
        · rw [hf3]; rfl
        · simp [hf3] at hDec
        · simp [hf3] at hDec
        · simp [hf3] at hDec
        · simp [hf3] at hDec
        · rw [hf3]; rfl
        · simp [hf3] at hDec
        · simp [hf3] at hDec
      · rw [ite_eq_right hf720] at hDec
        by_cases hf71 : (instrFunct7 word == 1#7) = true
        · rw [beq_iff_eq.mp hf71]; rfl
        · simp [hf71] at hDec
  · intro hOpc
    unfold Kraken.RISCV.decode32 at hDec
    have hOpEq : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opReg := hOpc
    rw [hOpEq] at hDec
    simp only [show (Kraken.RISCV.opReg == Kraken.RISCV.opLui) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opAuipc) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opJal) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opJalr) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opBranch) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opLoad) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opStore) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opImm) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opImm32) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opReg) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec
    unfold Kraken.RISCV.decodeOpReg at hDec
    dsimp only at hDec
    rw [rvFunct3_eq, rvFunct7_eq] at hDec
    by_cases hf70 : (instrFunct7 word == 0#7) = true
    · rw [beq_iff_eq.mp hf70]; rfl
    · rw [ite_eq_right hf70] at hDec
      by_cases hf720 : (instrFunct7 word == 0b0100000#7) = true
      · rw [beq_iff_eq.mp hf720]; rfl
      · rw [ite_eq_right hf720] at hDec
        by_cases hf71 : (instrFunct7 word == 1#7) = true
        · simp only [hf71, ↓reduceIte] at hDec
          rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;>
            (simp [hf3] at hDec; subst hDec;
             simp [isTv0Rv32eInstr, isTv0Rv32eInstrBool] at hRv32e)
        · simp [hf71] at hDec

private theorem tv0V3StepWithMul_mul_eq (s : Tv0ArchState) (word : BitVec 32) (ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc mulRes : BitVec 32)
    (hHalt : s.halted = false)
    (hOpc : instrOpcode word = opcOp)
    (hF7 : instrFunct7 word = 1#7)
    (hF3 : (instrFunct3 word == 0#3 || instrFunct3 word == 1#3 ||
            instrFunct3 word == 2#3 || instrFunct3 word == 3#3) = true)
    (hr1 : Spec.isLegalReg (instrRs1 word) = true)
    (hr2 : Spec.isLegalReg (instrRs2 word) = true)
    (hrd : Spec.isLegalReg (instrRd word) = true) :
    tv0V3StepWithMul s word true ic rdata bioIn cyc mulRes =
      ( { Spec.writeRegBio { s with qwaitReq := false } (instrRd word) mulRes with
            pc := s.pc + if ic then 2#32 else 4#32 }
      , {}
      , { req := true
        , f3  := (instrFunct3 word).extractLsb' 0 2
        , opA := Spec.readRegBio s bioIn cyc (instrRs1 word)
        , opB := Spec.readRegBio s bioIn cyc (instrRs2 word) } ) := by
  unfold tv0V3StepWithMul
  have hMul : isRv32mMulOp (instrFunct3 word) (instrFunct7 word) = true := by
    unfold isRv32mMulOp; rw [hF7]; simpa using hF3
  simp only [hHalt, hOpc, hMul, hr1, hr2, hrd,
    show (opcOp == opcLui) = false from rfl, show (opcOp == opcAuipc) = false from rfl,
    show (opcOp == opcJal) = false from rfl, show (opcOp == opcJalr) = false from rfl,
    show (opcOp == opcBranch) = false from rfl, show (opcOp == Spec.opcLoad) = false from rfl,
    show (opcOp == Spec.opcStore) = false from rfl, show (opcOp == opcOpImm) = false from rfl,
    show (opcOp == opcOp) = true from rfl,
    Bool.not_true, Bool.and_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem kraken_rvMulh_eq (a b : BitVec 32) :
    Kraken.RISCV.rvMulh a b = rvMulh32 a b := by
  unfold Kraken.RISCV.rvMulh rvMulh32
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_mul, BitVec.toInt_ofInt,
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)]

private theorem kraken_rvMulhsu_eq (a b : BitVec 32) :
    Kraken.RISCV.rvMulhsu a b = rvMulhsu32 a b := by
  unfold Kraken.RISCV.rvMulhsu rvMulhsu32
  congr 1
  apply BitVec.eq_of_toInt_eq
  have hZext : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    have hb := b.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * b.toNat < 2 ^ 64 by omega, ↓reduceIte]
  rw [BitVec.toInt_mul, BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by decide), hZext]

/-- Single-step refinement of `SpecV3.tv0V3Step` (with `rvMulEval`) to
`Kraken.RISCV.execDecoded rv32imcCfg` across ALL RV32E + `MUL`/`MULH`/`MULHSU`/`MULHU` ops! -/
theorem tv0V3Step_refines_kraken_exec
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst)
    (hDec : Kraken.RISCV.decode32 .RV32 word = some ins)
    (hRv32em : isTv0V3Rv32emInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let v1 := Spec.readRegBio s bioIn cyc (instrRs1 word)
    let v2 := Spec.readRegBio s bioIn cyc (instrRs2 word)
    let mulRes := rvMulEval ((instrFunct3 word).extractLsb' 0 2) v1 v2
    let res := tv0V3StepWithMul s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc mulRes
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.1 ∧ post kst' := by
  dsimp only
  by_cases hBase : isTv0Rv32eInstrBool ins = true
  · -- All 10 base RV32E opcode families: delegate cleanly to Tv0Bio.KrakenRefinement!
    have hBaseP : isTv0Rv32eInstr ins := hBase
    have hExec2 : (Kraken.RISCV.execDecoded rv32icCfg kst
        (if isComp == 1#1 then 2 else 4) ins .done).All post := by
      rw [← kraken_execDecoded_rv32imc_eq_rv32ic_of_rv32e kst _ ins hBaseP]
      exact hExec
    have ⟨hNoZI, hNoZR, hNoM⟩ := decode32_rv32e_no_zbb_no_mul word ins hDec hBaseP
    have hEqV2 := tv0V3StepWithMul_eq_v2_of_base s word true (isComp == 1#1)
      (memWord32 kst.data.dmem (Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word)
        (instrFunct3 word))
      bioIn cyc
      (rvMulEval ((instrFunct3 word).extractLsb' 0 2)
        (Spec.readRegBio s bioIn cyc (instrRs1 word))
        (Spec.readRegBio s bioIn cyc (instrRs2 word)))
      hNoZI hNoZR hNoM
    dsimp only at hEqV2
    rw [hEqV2.1, hEqV2.2.1]
    exact tv0Step_refines_kraken_execDecoded s kst word isComp ins post bioIn cyc
      hRel hDec hBaseP hExec2
  · -- Remaining 4 RV32M instructions: MUL, MULH, MULHSU, MULHU!
    have hBaseF : isTv0Rv32eInstrBool ins = false := Bool.eq_false_iff.mpr hBase
    have hIsM : isTv0V3MulInstrBool ins = true := by
      unfold isTv0V3Rv32emInstr isTv0V3Rv32emInstrBool at hRv32em
      simpa [hBaseF] using hRv32em
    -- Extract opcode = OP, funct7 = 1, funct3 ∈ {0, 1, 2, 3} from decode32 .RV32 word = some ins.
    have hOpReg : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opReg := by
      unfold Kraken.RISCV.decode32 at hDec
      dsimp only at hDec
      by_cases h1 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opLui) = true
      · simp [h1] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
      rw [ite_eq_right h1] at hDec
      by_cases h2 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opAuipc) = true
      · simp [h2] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
      rw [ite_eq_right h2] at hDec
      by_cases h3 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opJal) = true
      · simp [h3] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
      rw [ite_eq_right h3] at hDec
      by_cases h4 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opJalr) = true
      · simp only [h4, ↓reduceIte] at hDec
        by_cases hf : (Kraken.RISCV.rvFunct3 word == 0#3) = true
        · simp [hf] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
        · simp [hf] at hDec
      rw [ite_eq_right h4] at hDec
      by_cases h5 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opBranch) = true
      · simp only [h5, ↓reduceIte] at hDec
        unfold Kraken.RISCV.decodeBranch at hDec
        rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
          (simp [hf] at hDec; try (subst hDec; simp [isTv0V3MulInstrBool] at hIsM))
      rw [ite_eq_right h5] at hDec
      by_cases h6 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opLoad) = true
      · simp only [h6, ↓reduceIte] at hDec
        unfold Kraken.RISCV.decodeLoad at hDec
        rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
          (simp [hf] at hDec; try (subst hDec; simp [isTv0V3MulInstrBool] at hIsM))
      rw [ite_eq_right h6] at hDec
      by_cases h7 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opStore) = true
      · simp only [h7, ↓reduceIte] at hDec
        unfold Kraken.RISCV.decodeStore at hDec
        rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
          (simp [hf] at hDec; try (subst hDec; simp [isTv0V3MulInstrBool] at hIsM))
      rw [ite_eq_right h7] at hDec
      by_cases h8 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
      · simp only [h8, ↓reduceIte] at hDec
        unfold Kraken.RISCV.decodeOpImm at hDec
        dsimp only at hDec
        rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf
        · simp [hf] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
        · simp only [hf] at hDec
          by_cases hf7 : (Kraken.RISCV.rvFunct7 word == 0#7) = true
          · simp [hf7] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
          · simp [hf7] at hDec
        · simp [hf] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
        · simp [hf] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
        · simp [hf] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
        · simp only [hf] at hDec
          by_cases hf70 : (Kraken.RISCV.rvFunct7 word == 0#7) = true
          · simp [hf70] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
          · by_cases hf720 : (Kraken.RISCV.rvFunct7 word == 0b0100000#7) = true
            · simp [hf70, hf720] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
            · simp [hf70, hf720] at hDec
        · simp [hf] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
        · simp [hf] at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM
      rw [ite_eq_right h8] at hDec
      by_cases h9 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm32) = true
      · simp [h9, Kraken.RISCV.decodeOpImm32] at hDec
      rw [ite_eq_right h9] at hDec
      by_cases h10 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg) = true
      · exact beq_iff_eq.mp h10
      rw [ite_eq_right h10] at hDec
      by_cases h11 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg32) = true
      · simp [h11, Kraken.RISCV.decodeOpReg32] at hDec
      rw [ite_eq_right h11] at hDec
      by_cases h12 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opMiscMem) = true
      · simp only [h12, ↓reduceIte] at hDec
        unfold Kraken.RISCV.decodeMiscMem at hDec
        dsimp only at hDec
        repeat
          (split at hDec <;>
            first
            | (simp at hDec; subst hDec; simp [isTv0V3MulInstrBool] at hIsM)
            | cases hDec
            | skip)
      rw [ite_eq_right h12] at hDec
      by_cases hAmo : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opAmo) = true
      · exfalso
        simp only [hAmo, ↓reduceIte] at hDec
        have hF := (decode32_not_amo_or_sys_v3 word).1
        rw [hDec] at hF
        simp only [optIsV3Mul] at hF
        exact absurd hIsM (by rw [hF]; decide)
      rw [ite_eq_right hAmo] at hDec
      by_cases h13 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opSystem) = true
      · exfalso
        simp only [h13, ↓reduceIte] at hDec
        have hF := (decode32_not_amo_or_sys_v3 word).2
        rw [hDec] at hF
        simp only [optIsV3Mul] at hF
        exact absurd hIsM (by rw [hF]; decide)
      · simp [h13] at hDec
    have hDecReg : Kraken.RISCV.decodeOpReg word = some ins := by
      unfold Kraken.RISCV.decode32 at hDec
      rw [hOpReg] at hDec
      simpa [show (Kraken.RISCV.opReg == Kraken.RISCV.opLui) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opAuipc) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opJal) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opJalr) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opBranch) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opLoad) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opStore) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opImm) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opImm32) = false from rfl,
        show (Kraken.RISCV.opReg == Kraken.RISCV.opReg) = true from rfl] using hDec
    unfold Kraken.RISCV.decodeOpReg at hDecReg
    dsimp only at hDecReg
    rw [rvFunct3_eq, rvFunct7_eq] at hDecReg
    by_cases hf70 : (instrFunct7 word == 0#7) = true
    · simp only [hf70, ↓reduceIte] at hDecReg
      rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;>
        (simp [hf3] at hDecReg; subst hDecReg; simp [isTv0V3MulInstrBool] at hIsM)
    rw [ite_eq_right hf70] at hDecReg
    by_cases hf720 : (instrFunct7 word == 0b0100000#7) = true
    · simp only [hf720, ↓reduceIte] at hDecReg
      rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;>
        (simp [hf3] at hDecReg; try (subst hDecReg; simp [isTv0V3MulInstrBool] at hIsM))
    rw [ite_eq_right hf720] at hDecReg
    by_cases hf71 : (instrFunct7 word == 1#7) = true
    · have hF7 : instrFunct7 word = 1#7 := beq_iff_eq.mp hf71
      simp only [hf71, ↓reduceIte] at hDecReg
      rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
      all_goals
        simp [hf3] at hDecReg; subst hDecReg
        try (simp [isTv0V3MulInstrBool] at hIsM; done)
      all_goals
        simp only [isTv0V3MulInstrBool, Bool.and_eq_true] at hIsM
        have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hIsM.1.1
        have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hIsM.1.2
        have hrs2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hIsM.2
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
          Kraken.Effects.All] at hExec
        rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq, rvRs1_eq, rvRs2_eq,
          ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1,
          ← readRegBio_eq_kraken hRel bioIn cyc _ hrs2] at hExec
        rw [tv0V3StepWithMul_mul_eq s word (isComp == 1#1) _ bioIn cyc _ hRel.1 hOpReg hF7
          (by rw [hf3]; rfl) (isLegalReg_of_lt16 _ hrs1) (isLegalReg_of_lt16 _ hrs2)
          (isLegalReg_of_lt16 _ hrd)]
        dsimp only
        rw [hf3]
        try rw [kraken_rvMulh_eq] at hExec
        try rw [kraken_rvMulhsu_eq] at hExec
        exact ⟨_, archRel_writeRegBio hRel _ hrd _ _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem,
          rfl, hExec⟩
    · simp [hf71] at hDecReg

/-! ## 3. Master All-Cases `execDecoded`, `byteStep1`, & Multi-Step `Eventually` Refinement -/

/-- Exact combinational independence of `Tv0CoreV3Out` from `(en, mulResult)`: probing `qTv0CoreV3`
with `en = 0#1, mulResult = 0#32` yields the exact same output bundle as committing with
`en = 1#1, mulResult = mr`. -/
private theorem qTv0CoreV3_out_indep_en_mulRes
    (st : tv0CoreStateTy.interp) (rn : BitVec 1) (word : BitVec 32)
    (iv ic : BitVec 1) (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32)
    (en1 en2 : BitVec 1) (mr1 mr2 : BitVec 32) :
    (qTv0CoreV3.interp (st,
      ( { rstN := rn, en := en1, instr := word, instrValid := iv, isComp := ic
        , rdata := rdata, mulResult := mr1
        , bioIn := bioIn, cycleCnt := cyc } : Tv0CoreV3In).toQ)).2 =
    (qTv0CoreV3.interp (st,
      ( { rstN := rn, en := en2, instr := word, instrValid := iv, isComp := ic
        , rdata := rdata, mulResult := mr2
        , bioIn := bioIn, cycleCnt := cyc } : Tv0CoreV3In).toQ)).2 := by
  rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
  dsimp only [qTv0CoreV3, QFns.interp, qTv0CoreV3Body, Tv0CoreV3In.toQ,
    QEExpr.interp, QExpr.interp, QPath.get, QType.structGetAt]
  rfl

/-- **Master All-Cases Single-Step Quartz RTL Core + Multiplier Refinement
(`qTv0CoreV3_refines_kraken_exec`, `<= std3`):**
For EVERY Quartz core state `st`, idle `MulUnit` state `mst` (`mst.busy = 0#1`), Kraken state `kst`,
instruction word `word`, compression bit `isComp`, decoded RV32EM instruction `ins`, and
postcondition `post`, executing our ACTUAL synthesizable Quartz **`qTv0CoreV3` + `qMulUnit`** RTL
(`qTv0CoreV3MulExec`, composing `qMulUnit_32cyc_exact`!) refines
`Kraken.RISCV.execDecoded rv32imcCfg` and preserves `mst'.busy = 0#1`. -/
theorem qTv0CoreV3_refines_kraken_exec
    (st : tv0CoreStateTy.interp) (mst : MulState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel (coreStateToArch st) kst)
    (hMulIdle : mst.busy = 0#1)
    (hDec : Kraken.RISCV.decode32 .RV32 word = some ins)
    (hRv32em : isTv0V3Rv32emInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0CoreV3MulExec st mst word 1#1 isComp rdata bioIn cyc
    ∃ kst',
      archRel (coreStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem (coreV3OutToMemOp res.2.2) ∧
      post kst' := by
  have hHalt0 : st.2.2.1 = 0#1 := by
    rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
    have hF : (hlt == 1#1) = false := hRel.1
    rcases bv1_cases hlt with rfl | rfl
    · rfl
    · simp at hF
  dsimp only [qTv0CoreV3MulExec]
  let rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
  let probeIn : Tv0CoreV3In :=
    { rstN := 1#1, en := 0#1, instr := word, instrValid := 1#1, isComp := isComp
    , rdata := rdata, mulResult := 0#32, bioIn := bioIn, cycleCnt := cyc }
  let probeOut := Tv0CoreV3Out.ofQ (qTv0CoreV3.interp (st, probeIn.toQ)).2
  -- Relate probeOut to SpecV3's Tv0MulReq via qTv0CoreV3_refines_spec + output independence.
  have hProbeSpec := qTv0CoreV3_refines_spec st
    { rstN := 1#1, en := 1#1, instr := word, instrValid := 1#1, isComp := isComp
    , rdata := rdata, mulResult := 0#32, bioIn := bioIn, cycleCnt := cyc }
    rfl rfl hHalt0 rfl
  have hProbeEq : probeOut = Tv0CoreV3Out.ofQ (qTv0CoreV3.interp (st,
      ( { rstN := 1#1, en := 1#1, instr := word, instrValid := 1#1, isComp := isComp
        , rdata := rdata, mulResult := 0#32
        , bioIn := bioIn, cycleCnt := cyc } : Tv0CoreV3In).toQ)).2 :=
    congrArg Tv0CoreV3Out.ofQ (qTv0CoreV3_out_indep_en_mulRes st 1#1 word 1#1 isComp rdata bioIn cyc
      0#1 1#1 0#32 0#32)
  have hSpec := tv0V3Step_refines_kraken_exec (coreStateToArch st) kst word isComp
    ins post bioIn cyc hRel hDec hRv32em hExec
  dsimp only [rdata, coreDataAddr] at hProbeSpec hProbeEq hSpec ⊢
  by_cases hMulFlag : (probeOut.mulReq == 1#1) = true
  · -- MUL/MULH/MULHSU/MULHU: compose qMulUnit_32cyc_exact + qTv0CoreV3_refines_spec!
    have hMulFlag' :
        ((Tv0CoreV3Out.ofQ (qTv0CoreV3.interp (st,
          ( { rstN := 1#1, en := 0#1, instr := word, instrValid := 1#1, isComp := isComp
            , rdata := memWord32 kst.data.dmem
                (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
                (instrFunct3 word)
            , mulResult := 0#32, bioIn := bioIn, cycleCnt := cyc } : Tv0CoreV3In).toQ)).2).mulReq
          == 1#1) = true := hMulFlag
    simp only [hMulFlag', ↓reduceIte]
    have hMul32 := qMulUnit_32cyc_exact mst probeOut.mulF3 probeOut.mulOpA probeOut.mulOpB
      (fun _ => mulIdleIn) mulIdleIn hMulIdle (fun _ _ => rfl) rfl
    dsimp only at hMul32
    obtain ⟨_, _, hResEq, hBusy0⟩ := hMul32
    have hReqSpec := hProbeSpec.2.2.1
    rw [← hProbeEq] at hReqSpec
    have hSpecReqTrue : (tv0V3StepWithMul (coreStateToArch st) word true (isComp == 1#1)
        (memWord32 kst.data.dmem
          (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
          (instrFunct3 word))
        bioIn cyc 0#32).2.2.req = true := by
      have htmp := congrArg Tv0MulReq.req hReqSpec
      dsimp only [coreV3OutToMulReq] at htmp
      rw [hMulFlag] at htmp
      exact htmp.symm
    have hReqFields :
        probeOut.mulF3 = (instrFunct3 word).extractLsb' 0 2 ∧
        probeOut.mulOpA = Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) ∧
        probeOut.mulOpB = Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs2 word) := by
      have hSpecFields :
          (tv0V3StepWithMul (coreStateToArch st) word true (isComp == 1#1)
            (memWord32 kst.data.dmem
              (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
              (instrFunct3 word))
            bioIn cyc 0#32).2.2 =
          { req := true
          , f3  := (instrFunct3 word).extractLsb' 0 2
          , opA := Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word)
          , opB := Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs2 word) } := by
        unfold tv0V3StepWithMul at hSpecReqTrue ⊢
        simp only [hRel.1, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h1 : (instrOpcode word == opcLui) = true
        · simp only [h1, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h2 : (instrOpcode word == opcAuipc) = true
        · simp only [h2, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h3 : (instrOpcode word == opcJal) = true
        · simp only [h3, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h4 : (instrOpcode word == opcJalr) = true
        · simp only [h4, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h4, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h5 : (instrOpcode word == opcBranch) = true
        · simp only [h5, ↓reduceIte] at hSpecReqTrue
          split at hSpecReqTrue
          · cases hSpecReqTrue
          · split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h5, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h6 : (instrOpcode word == Spec.opcLoad) = true
        · simp only [h6, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h6, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h7 : (instrOpcode word == Spec.opcStore) = true
        · simp only [h7, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h7, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h8 : (instrOpcode word == opcOpImm) = true
        · simp only [h8, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h8, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h9 : (instrOpcode word == opcOp) = true
        · simp only [h9, ↓reduceIte] at hSpecReqTrue ⊢
          split at hSpecReqTrue
          · cases hSpecReqTrue
          · rename_i hcond; simp only [hcond]
            split at hSpecReqTrue
            · rename_i hm; simp [hm]
            · cases hSpecReqTrue
        · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue
          by_cases h10 : (instrOpcode word == Spec.opcMiscM) = true
          · simp only [h10, ↓reduceIte] at hSpecReqTrue
            split at hSpecReqTrue <;> cases hSpecReqTrue
          · simp [h10] at hSpecReqTrue
      rw [hSpecFields] at hReqSpec
      exact ⟨congrArg Tv0MulReq.f3 hReqSpec, congrArg Tv0MulReq.opA hReqSpec,
        congrArg Tv0MulReq.opB hReqSpec⟩
    let mulResFinal := (mulStep (mulRun (fun _ => mulIdleIn) 32
      (mulStep mst { rstN := 1#1, start := 1#1, f3 := probeOut.mulF3
                   , opA := probeOut.mulOpA, opB := probeOut.mulOpB }).1) mulIdleIn).2.result
    have hResVal : mulResFinal =
        rvMulEval ((instrFunct3 word).extractLsb' 0 2)
          (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word))
          (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs2 word)) :=
      hResEq.trans (by rw [hReqFields.1, hReqFields.2.1, hReqFields.2.2])
    have hCommit := qTv0CoreV3_refines_spec st
      { rstN := 1#1, en := 1#1, instr := word, instrValid := 1#1, isComp := isComp
      , rdata := rdata, mulResult := mulResFinal, bioIn := bioIn, cycleCnt := cyc }
      rfl rfl hHalt0 rfl
    dsimp only [rdata, coreDataAddr, mulResFinal, probeOut, probeIn] at hCommit hResVal hBusy0
    obtain ⟨kst', hR', hD', hP'⟩ := hSpec
    refine ⟨kst', ?_, hBusy0, ?_, hP'⟩
    · rw [hCommit.1, hResVal]; exact hR'
    · rw [hCommit.2.1, hResVal]; exact hD'
  · -- Non-MUL instruction: 1-cycle CoreV3 commit, MulUnit untouched!
    have hMulFlagF : (probeOut.mulReq == 1#1) = false := Bool.eq_false_iff.mpr hMulFlag
    have hMulFlagF' :
        ((Tv0CoreV3Out.ofQ (qTv0CoreV3.interp (st,
          ( { rstN := 1#1, en := 0#1, instr := word, instrValid := 1#1, isComp := isComp
            , rdata := memWord32 kst.data.dmem
                (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
                (instrFunct3 word)
            , mulResult := 0#32, bioIn := bioIn, cycleCnt := cyc } : Tv0CoreV3In).toQ)).2).mulReq
          == 1#1) = false := hMulFlagF
    simp only [hMulFlagF', Bool.false_eq_true, ↓reduceIte]
    have hNoMul : (tv0V3StepWithMul (coreStateToArch st) word true (isComp == 1#1)
        (memWord32 kst.data.dmem
          (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
          (instrFunct3 word))
        bioIn cyc 0#32).2.2.req = false := by
      have hm := congrArg Tv0MulReq.req hProbeSpec.2.2.1
      dsimp only [coreV3OutToMulReq] at hm
      rw [← hProbeEq] at hm
      exact hm.symm.trans hMulFlagF
    have hIndepMul : ∀ mr1 mr2 : BitVec 32,
        (tv0V3StepWithMul (coreStateToArch st) word true (isComp == 1#1)
          (memWord32 kst.data.dmem
            (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
            (instrFunct3 word))
          bioIn cyc mr1).2.2.req = false →
        tv0V3StepWithMul (coreStateToArch st) word true (isComp == 1#1)
          (memWord32 kst.data.dmem
            (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
            (instrFunct3 word))
          bioIn cyc mr1 =
        tv0V3StepWithMul (coreStateToArch st) word true (isComp == 1#1)
          (memWord32 kst.data.dmem
            (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
            (instrFunct3 word))
          bioIn cyc mr2 := by
      intro mr1 mr2 hnr
      unfold tv0V3StepWithMul at hnr ⊢
      simp only [hRel.1, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hnr ⊢
      by_cases h1 : (instrOpcode word == opcLui) = true; · simp [h1]
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      by_cases h2 : (instrOpcode word == opcAuipc) = true; · simp [h2]
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      by_cases h3 : (instrOpcode word == opcJal) = true; · simp [h3]
      simp only [h3, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      by_cases h4 : (instrOpcode word == opcJalr) = true; · simp [h4]
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      by_cases h5 : (instrOpcode word == opcBranch) = true; · simp [h5]
      simp only [h5, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      by_cases h6 : (instrOpcode word == Spec.opcLoad) = true; · simp [h6]
      simp only [h6, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      by_cases h7 : (instrOpcode word == Spec.opcStore) = true; · simp [h7]
      simp only [h7, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      by_cases h8 : (instrOpcode word == opcOpImm) = true; · simp [h8]
      simp only [h8, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      by_cases h9 : (instrOpcode word == opcOp) = true
      · simp only [h9, ↓reduceIte] at hnr ⊢
        by_cases hMul : isRv32mMulOp (instrFunct3 word) (instrFunct7 word) = true
        · simp only [hMul, Bool.not_true, Bool.and_false, Bool.or_false, ↓reduceIte] at hnr ⊢
          by_cases hBad : (!Spec.isLegalReg (instrRs1 word) || !Spec.isLegalReg (instrRs2 word) ||
              !Spec.isLegalReg (instrRd word)) = true
          · simp [hBad]
          · simp [hBad] at hnr
        · simp [hMul]
      · simp [h9]
    have hStepEq := hIndepMul 0#32
      (rvMulEval ((instrFunct3 word).extractLsb' 0 2)
        (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word))
        (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs2 word))) hNoMul
    rw [← hStepEq] at hSpec
    obtain ⟨kst', hR', hD', hP'⟩ := hSpec
    refine ⟨kst', ?_, hMulIdle, ?_, hP'⟩
    · rw [hProbeSpec.1]; exact hR'
    · rw [hProbeSpec.2.1]; exact hD'

/-- **Master All-Cases Harvard Byte-Fetching Refinement
(`qTv0CoreV3_refines_kraken_step1`, `<= std3`):**
Executing our synthesizable Quartz **`qRvcDecomp` + `qTv0CoreV3` + `qMulUnit`** Harvard machine
(`qTv0V3HarvardStep`) refines `Kraken.RISCV.byteStep1 rv32imcCfg img baseAddr` across 16-bit
compressed instructions, 32-bit base RV32E instructions, 32-cycle `RV32M` multiply instructions,
and out-of-image stutters, preserving `mst'.busy = 0#1`. -/
theorem qTv0CoreV3_refines_kraken_step1
    (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreStateTy.interp) (mst : MulState) (kst : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel (coreStateToArch st) kst)
    (hMulIdle : mst.busy = 0#1)
    (hRv32em : fetchedIsTv0V3Rv32em img baseAddr kst.pc)
    (hStep : Kraken.RISCV.byteStep1 rv32imcCfg img baseAddr kst post) :
    let res := qTv0V3HarvardStep img baseAddr st mst kst.data.dmem bioIn cyc
    ∃ kst', archRel (coreStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ post kst' := by
  unfold Kraken.RISCV.byteStep1 Kraken.RISCV.stepB at hStep
  rw [rv32imcCfg_ialign] at hStep
  dsimp only [rv32imcCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits] at hStep
  unfold qTv0V3HarvardStep
  dsimp only
  rw [← hRel.2.2.1]
  by_cases hIn : Kraken.RISCV.pcInImage baseAddr img.size kst.pc
  · simp only [hIn, ↓reduceIte] at hStep ⊢
    have hPcNat : kst.pc.toUInt64.toNat = (coreStateToArch st).pc.toNat := by
      rw [hRel.2.2.1]; exact int64_zext32_toUInt64_toNat _
    have hAl : kst.pc.toUInt64.toNat % 2 = 0 := by
      rw [hPcNat]; exact (bv32_getLsbD0_iff_mod2 _).mp hRel.2.1
    simp only [hAl, ↓reduceIte] at hStep
    by_cases h2 : kst.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
    · simp only [h2, ↓reduceIte] at hStep
      have hFet := hRv32em hIn
      dsimp only at hFet
      unfold qTv0Fetch
      dsimp only
      rw [← hPcNat]
      generalize kst.pc.toUInt64.toNat - baseAddr.toNat = off at hStep hFet ⊢
      generalize Kraken.RISCV.readU16LE img off = lo16 at hStep hFet ⊢
      by_cases h32 : (lo16.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at hStep hFet ⊢
        by_cases h4 : off + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hStep
          cases hDec : Kraken.RISCV.decode32 .RV32 (Kraken.RISCV.readU32LE img off) with
          | none => rw [hDec] at hStep; exact hStep.elim
          | some ins =>
            rw [hDec] at hStep
            exact qTv0CoreV3_refines_kraken_exec st mst kst
              (Kraken.RISCV.readU32LE img off) 0#1 ins post bioIn cyc
              hRel hMulIdle hDec (hFet ins hDec) hStep
        · simp only [h4, ↓reduceIte, Kraken.Effects.All] at hStep
      · simp only [h32] at hStep hFet ⊢
        cases hDec16 : Kraken.RISCV.decode16 .RV32 lo16 with
        | none => rw [hDec16] at hStep; exact hStep.elim
        | some ins =>
          rw [hDec16] at hStep
          have hInsOk : isTv0V3Rv32emInstr ins := hFet ins hDec16
          unfold Kraken.RISCV.decode16 at hDec16
          cases hExp : Kraken.RISCV.expandRvc .RV32 lo16 with
          | none => simp [hExp] at hDec16
          | some w =>
            simp only [hExp, Option.bind_some] at hDec16
            have ⟨hVal, hW⟩ := kraken_expandRvc_implies_qRvcDecomp lo16 w hExp
            rw [hVal, hW]
            exact qTv0CoreV3_refines_kraken_exec st mst kst w 1#1 ins post
              bioIn cyc hRel hMulIdle hDec16 hInsOk hStep
    · simp only [h2, ↓reduceIte, Kraken.Effects.All] at hStep
  · simp only [hIn, ↓reduceIte, Kraken.Effects.All] at hStep
    simp only [hIn, ↓reduceIte]
    have hStut := qTv0CoreV3_stutter_disabled st
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, mulResult := 0#32, bioIn := bioIn, cycleCnt := cyc } rfl rfl
    rw [hStut]
    exact ⟨kst, hRel, hMulIdle, rfl, hStep⟩

/-- **Master Multi-Step `Eventually` Transfer (`qTv0CoreV3_eventually_refines_kraken`):**
By structural induction on `Eventually (byteStep1 rv32imcCfg img baseAddr) Q kst₀`, ANY multi-step
program correctness proof in Kraken `RV32IMC` transfers directly onto a finite multi-step execution
trace (`qTv0V3HarvardRun`) of our synthesizable Quartz **`qRvcDecomp` + `qTv0CoreV3` + `qMulUnit`**
RTL for every external `(bioIn, cycleCnt)` stream! -/
theorem qTv0CoreV3_eventually_refines_kraken
    (img : ByteArray) (baseAddr : BitVec 32)
    (Q : Kraken.RISCV.MachineState 32 → Prop)
    (kst₀ : Kraken.RISCV.MachineState 32)
    (hImg : imageIsTv0V3Rv32em img baseAddr)
    (hEv : Eventually (Kraken.RISCV.byteStep1 rv32imcCfg img baseAddr) Q kst₀) :
    ∀ (st₀ : tv0CoreStateTy.interp) (mst₀ : MulState)
      (bioStream : Nat → BitVec 8 × BitVec 32),
      archRel (coreStateToArch st₀) kst₀ →
      mst₀.busy = 0#1 →
      ∃ (n : Nat) (kst' : Kraken.RISCV.MachineState 32),
        let res := qTv0V3HarvardRun img baseAddr bioStream n (st₀, mst₀, kst₀.data.dmem)
        archRel (coreStateToArch res.1) kst' ∧
        res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ Q kst' := by
  induction hEv with
  | done kst hQ =>
    intro st₀ mst₀ bioStream hRel hMulIdle
    exact ⟨0, kst, hRel, hMulIdle, rfl, hQ⟩
  | step kst mid hStep _ ih =>
    intro st₀ mst₀ bioStream hRel hMulIdle
    obtain ⟨kst₁, hRel₁, hIdle₁, hDmem₁, hMid⟩ :=
      qTv0CoreV3_refines_kraken_step1 img baseAddr st₀ mst₀ kst mid
        (bioStream 0).1 (bioStream 0).2 hRel hMulIdle (hImg kst.pc) hStep
    let nxt := qTv0V3HarvardStep img baseAddr st₀ mst₀ kst.data.dmem
                 (bioStream 0).1 (bioStream 0).2
    obtain ⟨n, kst', hRel', hIdle', hDmem', hQ⟩ :=
      ih kst₁ hMid nxt.1 nxt.2.1 (fun k => bioStream (k + 1)) hRel₁ hIdle₁
    refine ⟨n + 1, kst', ?_⟩
    dsimp only [qTv0V3HarvardRun]
    have hTriple :
        qTv0V3HarvardStep img baseAddr st₀ mst₀ kst.data.dmem
          (bioStream 0).1 (bioStream 0).2 =
        (nxt.1, nxt.2.1, kst₁.data.dmem) :=
      Prod.ext rfl (Prod.ext rfl hDmem₁.symm)
    rw [hTriple]
    exact ⟨hRel', hIdle', hDmem', hQ⟩

/-- info:
'LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.KrakenV3Refinement.tv0V3Step_refines_kraken_exec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tv0V3Step_refines_kraken_exec

/-- info:
'LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.KrakenV3Refinement.qTv0CoreV3_refines_kraken_exec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qTv0CoreV3_refines_kraken_exec

/-- info:
'LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.KrakenV3Refinement.qTv0CoreV3_refines_kraken_step1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qTv0CoreV3_refines_kraken_step1

#assert_std3 qTv0CoreV3_eventually_refines_kraken

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.KrakenV3Refinement
