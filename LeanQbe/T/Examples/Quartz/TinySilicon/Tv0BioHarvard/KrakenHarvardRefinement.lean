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
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivSlim
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardRefinement
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardSpecBridge
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Refinement from `TV0Bio-Harvard` Quartz RTL to Kraken `RV32IMC + Zbb 1.0 + Zifencei`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardRefinement`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` `bv_decide`, `0` `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]` via `#assert_std3` + `#guard_msgs #print axioms`)
end-to-end refinement connecting ALL THREE synthesizable Quartz RTL blocks
(**`qRvcDecomp` + `qTv0CoreHarvard` + `qFastMulDiv4` / `qFastMulDiv2`**) directly to
**`Kraken.RISCV.byteStep1 .rv32imczbb`** (`RV32IMC + Zbb 1.0 + Zifencei`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardRefinement

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
  (instrOpcode instrRd instrFunct3 instrRs1 instrRs2 instrFunct7 immI immB immJ
   opcLui opcAuipc opcJal opcJalr opcBranch opcOpImm opcOp)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec (Tv0ArchState Tv0MemOp)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivSlim
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardRefinement
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardSpecBridge

@[expose] public section

-- Re-export spec bridge symbols & theorem.
export LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardSpecBridge
  (rv32imcbkcCfg isTv0HarvardMulDivBool isTv0HarvardZbbBool isTv0HarvardFenceIBool
   isTv0HarvardInstrBool isTv0HarvardInstr tv0HarvardStep_refines_kraken_exec)

/-! ## 1. Parameterized Quartz Hardware Composition (`qFastMulDiv4` & `qFastMulDiv2`) -/

/-- Data-bus address presented by `qTv0CoreHarvard` for a load instruction `word` in state `st`. -/
def coreHarvardDataAddr (st : tv0CoreHarvardStateTy.interp) (bioIn : BitVec 24) (cyc : BitVec 32)
    (word : BitVec 32) : BitVec 32 :=
  Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc (instrRs1 word) +
    immI word

/-- Exact hardware composition of synthesizable Quartz **`qTv0CoreHarvard`** and
**`qFastMulDiv4`** (`useFastMul2 = false`) or **`qFastMulDiv2`** (`useFastMul2 = true`). -/
def qTv0HarvardExec (useFastMul2 : Bool)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDivState)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 24) (cyc : BitVec 32) :
    tv0CoreHarvardStateTy.interp × MulDivState × Tv0CoreHarvardOut :=
  let probeIn : Tv0CoreHarvardIn :=
    { rstN := 1#1, en := 0#1, instr := word, instrValid := valid, isComp := isComp
    , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
    , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
    , csrKnown := 0#1, csrRdata := 0#32 }
  let probeOut := Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2
  if probeOut.mulDivReq == 1#1 then
    let step := if useFastMul2 then mulDiv2Step else mulDiv4Step
    let cycles :=
      if probeOut.mulDivIsClmul == 1#1 then 8
      else if probeOut.mulDivF3.getLsbD 2 then 32
      else (if useFastMul2 then 2 else 4)
    let startIn : MulDivIn :=
      { rstN := 1#1, start := 1#1, isClmul := probeOut.mulDivIsClmul, f3 := probeOut.mulDivF3
      , opA := probeOut.mulDivOpA, opB := probeOut.mulDivOpB }
    let mst1 := (step mst startIn).1
    let mstN := mulDivRun step cycles mst1
    let (mst', mdOut) := step mstN mulDivIdleIn
    let commitIn : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulDivResult := mdOut.result, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvard.interp (st, commitIn.toQ)
    (res.1, mst', Tv0CoreHarvardOut.ofQ res.2)
  else
    let commitIn : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvard.interp (st, commitIn.toQ)
    (res.1, mst, Tv0CoreHarvardOut.ofQ res.2)

/-- Complete Harvard byte-fetching step of **`qRvcDecomp` + `qTv0CoreHarvard` + `qFastMulDiv4/2`**
over instruction image `(img, baseAddr)` and byte data memory `dmem`. -/
noncomputable def qTv0HarvardStep (useFastMul2 : Bool) (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDivState) (dmem : Mem 32)
    (bioIn : BitVec 24) (cyc : BitVec 32) :
    tv0CoreHarvardStateTy.interp × MulDivState × Mem 32 :=
  let pc := (coreHarvardStateToArch st).pc
  if Kraken.RISCV.pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) then
    let (word, valid, isComp) := qTv0Fetch img baseAddr pc
    let rdata := memWord32 dmem (coreHarvardDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0HarvardExec useFastMul2 st mst word valid isComp rdata bioIn cyc
    (res.1, res.2.1, applyTv0MemOp dmem (coreHarvardOutToEffects res.2.2).memOp)
  else
    let inp : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    (res.1, mst, dmem)

/-- Multi-step execution of our synthesizable Quartz Harvard machine. -/
noncomputable def qTv0HarvardRun (useFastMul2 : Bool) (img : ByteArray) (baseAddr : BitVec 32)
    (bioStream : Nat → BitVec 24 × BitVec 32) :
    Nat → tv0CoreHarvardStateTy.interp × MulDivState × Mem 32 →
      tv0CoreHarvardStateTy.interp × MulDivState × Mem 32
  | 0, cur => cur
  | n + 1, cur =>
    let nxt := qTv0HarvardStep useFastMul2 img baseAddr cur.1 cur.2.1 cur.2.2
                 (bioStream 0).1 (bioStream 0).2
    qTv0HarvardRun useFastMul2 img baseAddr (fun k => bioStream (k + 1)) n nxt

/-- Predicate asserting that the instruction fetched at `pc` satisfies `isTv0HarvardInstr`. -/
def fetchedIsTv0Harvard (img : ByteArray) (baseAddr : BitVec 32) (pc : Int64) : Prop :=
  Kraken.RISCV.pcInImage baseAddr img.size pc →
  let off := pc.toUInt64.toNat - baseAddr.toNat
  let lo16 := Kraken.RISCV.readU16LE img off
  if lo16.extractLsb' 0 2 == 3#2 then
    ∀ ins, Kraken.RISCV.decode32With rv32imcbkcCfg (Kraken.RISCV.readU32LE img off) = some ins →
      isTv0HarvardInstr ins
  else
    ∀ ins, Kraken.RISCV.decode16 .RV32 lo16 = some ins →
      isTv0HarvardInstr ins

/-- Whole-image predicate: every decodable instruction in `(img, baseAddr)` satisfies
`isTv0HarvardInstr`. -/
def imageIsTv0Harvard (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ pc : Int64, fetchedIsTv0Harvard img baseAddr pc

/-- `Opt 9` `C1` (`20`-bit `pcHi`, `2 MB` XIP Flash address space) single-step PC bound:
sequential step stays within `[0, 2 MB)` and any `JAL`/`JALR`/`BRANCH` target lies in
`[0, 2 MB)` (`bits [31:21] = 0`). -/
def coreXip2MbOk (st : tv0CoreHarvardStateTy.interp) (word : BitVec 32) (isComp : BitVec 1)
    (bioIn : BitVec 24) (cyc : BitVec 32) : Prop :=
  st.2.1.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20 ∧
  (instrOpcode word = opcJal →
    ((coreHarvardStateToArch st).pc + immJ word).extractLsb' 21 11 = 0#11) ∧
  (instrOpcode word = opcJalr →
    ((Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc
      (instrRs1 word) + immI word) &&& 0xFFFFFFFE#32).extractLsb' 21 11 = 0#11) ∧
  (instrOpcode word = opcBranch →
    ((coreHarvardStateToArch st).pc + immB word).extractLsb' 21 11 = 0#11)

/-- Single-fetch `2 MB` XIP bound for `byteStep1` (`qTv0Harvard*_refines_kraken_step1`). -/
def fetchedXip2MbOk (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreHarvardStateTy.interp) (kst : Kraken.RISCV.MachineState 32)
    (bioIn : BitVec 24) (cyc : BitVec 32) : Prop :=
  Kraken.RISCV.pcInImage baseAddr img.size kst.pc →
  let off := kst.pc.toUInt64.toNat - baseAddr.toNat
  let lo16 := Kraken.RISCV.readU16LE img off
  if lo16.extractLsb' 0 2 == 3#2 then
    off + 4 ≤ img.size →
      coreXip2MbOk st (Kraken.RISCV.readU32LE img off) 0#1 bioIn cyc
  else
    ∀ w, Kraken.RISCV.expandRvc .RV32 lo16 = some w →
      coreXip2MbOk st w 1#1 bioIn cyc

/-- Multi-step `2 MB` XIP invariant for `Eventually` trace transfer (`imageXip2MbOk`). -/
def imageXip2MbOk (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ (st : tv0CoreHarvardStateTy.interp) (kst : Kraken.RISCV.MachineState 32)
    (bioIn : BitVec 24) (cyc : BitVec 32),
    archRel (coreHarvardStateToArch st) kst →
    fetchedXip2MbOk img baseAddr st kst bioIn cyc

/-! ## 2. Master Quartz-to-Kraken Single-Step, Byte-Fetch, & Multi-Step Theorems (`<= std3`) -/

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide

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

/-- Combinational independence of `Tv0CoreHarvardOut` from `(en, mulDivResult)`. -/
private theorem qTv0CoreHarvard_out_indep_en_md
    (st : tv0CoreHarvardStateTy.interp) (rn : BitVec 1) (word : BitVec 32)
    (iv ic : BitVec 1) (rdata : BitVec 32) (bioIn : BitVec 24) (cyc : BitVec 32)
    (en1 en2 : BitVec 1) (mr1 mr2 : BitVec 32) :
    (qTv0CoreHarvard.interp (st,
      ({ rstN := rn, en := en1, instr := word, instrValid := iv, isComp := ic
       , rdata := rdata, mulDivResult := mr1, bioIn := bioIn, cycleCnt := cyc
       , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
       , csrKnown := 0#1, csrRdata := 0#32 } :
       Tv0CoreHarvardIn).toQ)).2 =
    (qTv0CoreHarvard.interp (st,
      ({ rstN := rn, en := en2, instr := word, instrValid := iv, isComp := ic
       , rdata := rdata, mulDivResult := mr2, bioIn := bioIn, cycleCnt := cyc
       , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
       , csrKnown := 0#1, csrRdata := 0#32 } :
       Tv0CoreHarvardIn).toQ)).2 := by
  rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
  dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
    QEExpr.interp, QExpr.interp, QPath.get, QType.structGetAt]
  rfl

private noncomputable def optIsHarvardInstr : Option Kraken.RISCV.Instr → Bool
  | some ins => isTv0HarvardInstrBool ins
  | none => false

private theorem decodeSystem_not_harvard (word : BitVec 32) :
    optIsHarvardInstr (Kraken.RISCV.decodeSystem word) = false := by
  dsimp only [Kraken.RISCV.decodeSystem]
  simp only [apply_ite optIsHarvardInstr, optIsHarvardInstr.eq_1, optIsHarvardInstr.eq_2,
    isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool, isTv0HarvardFenceIBool,
    isTv0HarvardZbbBool, Bool.or_self, ite_self]

private theorem opt_orElse_cases_k {α : Type} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | some y => left; exact h
  | none => right; exact h

private theorem bv5_bit4_zero_of_isRv32eReg (r : BitVec 5)
    (h : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r) = true) : r.extractLsb' 4 1 = 0#1 := by
  revert r h; decide

private noncomputable def optInstrBioCompat (word : BitVec 32) : Option Kraken.RISCV.Instr → Bool
  | some ins =>
      (!isTv0HarvardInstrBool ins) ||
      ((Kraken.RISCV.rvOpcode word == opcLui || Kraken.RISCV.rvOpcode word == opcAuipc ||
        Kraken.RISCV.rvOpcode word == opcJal || Kraken.RISCV.rvOpcode word == Spec.opcMiscM) ||
       ((Kraken.RISCV.rvOpcode word == opcJalr || Kraken.RISCV.rvOpcode word == Spec.opcLoad ||
         Kraken.RISCV.rvOpcode word == opcOpImm) &&
        (Kraken.RISCV.rvRs1 word).extractLsb' 4 1 == 0#1) ||
       ((Kraken.RISCV.rvRs1 word).extractLsb' 4 1 == 0#1 &&
        (Kraken.RISCV.rvRs2 word).extractLsb' 4 1 == 0#1))
  | none => true

private theorem bv5_rv32e_imp_b4 (r : BitVec 5) :
    (!isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r) || (r.extractLsb' 4 1 == 0#1)) = true := by
  revert r; decide

private theorem optCompat_pair (r1 r2 : BitVec 5) (a : Bool) :
    (!(isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) && isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r2)) ||
      (a || ((r1.extractLsb' 4 1 == 0#1) && (r2.extractLsb' 4 1 == 0#1)))) = true := by
  have h1 := bv5_rv32e_imp_b4 r1; have h2 := bv5_rv32e_imp_b4 r2
  cases hr1 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) <;>
    cases hr2 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r2) <;>
    simp_all

private theorem optCompat_pair_rev (r1 r2 : BitVec 5) (a : Bool) :
    (!(isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r2) && isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1)) ||
      (a || ((r1.extractLsb' 4 1 == 0#1) && (r2.extractLsb' 4 1 == 0#1)))) = true := by
  have h1 := bv5_rv32e_imp_b4 r1; have h2 := bv5_rv32e_imp_b4 r2
  cases hr1 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) <;>
    cases hr2 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r2) <;>
    simp_all

private theorem optCompat_triple (rd r1 r2 : BitVec 5) (a : Bool) :
    (!(isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 rd) && isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) &&
       isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r2)) ||
      (a || ((r1.extractLsb' 4 1 == 0#1) && (r2.extractLsb' 4 1 == 0#1)))) = true := by
  have h1 := bv5_rv32e_imp_b4 r1; have h2 := bv5_rv32e_imp_b4 r2
  cases hrd : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 rd) <;>
    cases hr1 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) <;>
    cases hr2 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r2) <;>
    simp_all

private theorem optCompat_one (rd r1 : BitVec 5) (a b : Bool) :
    (!(isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 rd) && isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1)) ||
      ((a || (true && (r1.extractLsb' 4 1 == 0#1))) || b)) = true := by
  have h1 := bv5_rv32e_imp_b4 r1
  cases hrd : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 rd) <;>
    cases hr1 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) <;>
    simp_all

private theorem optCompat_one_sh (rd r1 : BitVec 5) (sh a b : Bool) :
    (!(isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 rd) && isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) &&
       sh) ||
      ((a || (true && (r1.extractLsb' 4 1 == 0#1))) || b)) = true := by
  have h1 := bv5_rv32e_imp_b4 r1
  cases hrd : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 rd) <;>
    cases hr1 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) <;>
    cases sh <;> simp_all

private theorem optCompat_zexth (rd r1 r2 : BitVec 5) (hr2 : r2 = 0#5) (a : Bool) :
    (!(isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 rd) && isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1)) ||
      (a || ((r1.extractLsb' 4 1 == 0#1) && (r2.extractLsb' 4 1 == 0#1)))) = true := by
  have h1 := bv5_rv32e_imp_b4 r1; subst hr2
  cases hrd : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 rd) <;>
    cases hr1 : isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r1) <;>
    simp_all

private theorem optInstrBioCompat_decode32 (word : BitVec 32) :
    optInstrBioCompat word (Kraken.RISCV.decode32 .RV32 word) = true := by
  unfold Kraken.RISCV.decode32
  dsimp only
  by_cases h1 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opLui) = true
  · simp [h1, optInstrBioCompat, show (Kraken.RISCV.rvOpcode word == opcLui) = true from h1]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opAuipc) = true
  · simp [h2, optInstrBioCompat, show (Kraken.RISCV.rvOpcode word == opcAuipc) = true from h2]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opJal) = true
  · simp [h3, optInstrBioCompat, show (Kraken.RISCV.rvOpcode word == opcJal) = true from h3]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opJalr) = true
  · simp only [h4, ↓reduceIte, apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1,
      optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool,
      isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false,
      show (Kraken.RISCV.rvOpcode word == opcJalr) = true from h4, Bool.true_or,
      optCompat_one, ite_self]
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opBranch) = true
  · simp only [h5, ↓reduceIte, Kraken.RISCV.decodeBranch, apply_ite (optInstrBioCompat word),
      optInstrBioCompat.eq_1, optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
      isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false,
      optCompat_pair, ite_self]
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opLoad) = true
  · simp only [h6, ↓reduceIte, Kraken.RISCV.decodeLoad, apply_ite (optInstrBioCompat word),
      optInstrBioCompat.eq_1, optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
      isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false,
      show (Kraken.RISCV.rvOpcode word == Spec.opcLoad) = true from h6,
      Bool.true_or, Bool.or_true, optCompat_one, ite_self]
  simp only [h6, Bool.false_eq_true, ↓reduceIte]
  by_cases h7 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opStore) = true
  · simp only [h7, ↓reduceIte, Kraken.RISCV.decodeStore, apply_ite (optInstrBioCompat word),
      optInstrBioCompat.eq_1, optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
      isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false,
      optCompat_pair_rev, ite_self]
  simp only [h7, Bool.false_eq_true, ↓reduceIte]
  by_cases h8 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
  · simp only [h8, ↓reduceIte, Kraken.RISCV.decodeOpImm, apply_ite (optInstrBioCompat word),
      optInstrBioCompat.eq_1, optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
      isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false,
      show (Kraken.RISCV.rvOpcode word == opcOpImm) = true from h8,
      Bool.or_true, optCompat_one, ite_self]
  simp only [h8, Bool.false_eq_true, ↓reduceIte]
  by_cases h8w : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm32) = true
  · simp [h8w, Kraken.RISCV.decodeOpImm32, optInstrBioCompat]
  simp only [h8w, Bool.false_eq_true, ↓reduceIte]
  by_cases h9 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg) = true
  · simp only [h9, ↓reduceIte, Kraken.RISCV.decodeOpReg, apply_ite (optInstrBioCompat word),
      optInstrBioCompat.eq_1, optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
      isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false,
      Bool.false_or, optCompat_triple, ite_self]
  simp only [h9, Bool.false_eq_true, ↓reduceIte]
  by_cases h9w : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg32) = true
  · simp [h9w, Kraken.RISCV.decodeOpReg32, optInstrBioCompat]
  simp only [h9w, Bool.false_eq_true, ↓reduceIte]
  by_cases h10 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opMiscMem) = true
  · simp only [h10, ↓reduceIte, Kraken.RISCV.decodeMiscMem, apply_ite (optInstrBioCompat word),
      optInstrBioCompat.eq_1, optInstrBioCompat.eq_2,
      show (Kraken.RISCV.rvOpcode word == Spec.opcMiscM) = true from h10,
      Bool.or_true, Bool.true_or, ite_self]
  simp only [h10, Bool.false_eq_true, ↓reduceIte]
  by_cases h11 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opAmo) = true
  · simp only [h11, ↓reduceIte, Kraken.RISCV.decodeAmo, apply_ite (optInstrBioCompat word),
      optInstrBioCompat.eq_1, optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
      isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false,
      Bool.not_false, Bool.true_or, ite_self]
  simp only [h11, Bool.false_eq_true, ↓reduceIte]
  by_cases h12 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opSystem) = true
  · simp only [h12, ↓reduceIte]
    have hF := decodeSystem_not_harvard word
    cases hSys : Kraken.RISCV.decodeSystem word with
    | none => rfl
    | some i => rw [hSys] at hF; simp [optInstrBioCompat, optIsHarvardInstr] at hF ⊢; simp [hF]
  · simp [h12, optInstrBioCompat]

private theorem optInstrBioCompat_ext (word : BitVec 32) :
    optInstrBioCompat word (Kraken.RISCV.decode32Zbb .RV32 word) = true ∧
    optInstrBioCompat word (Kraken.RISCV.decode32Zba word) = true ∧
    optInstrBioCompat word (Kraken.RISCV.decode32Zbs .RV32 word) = true ∧
    optInstrBioCompat word (Kraken.RISCV.decode32Zbkb .RV32 word) = true ∧
    optInstrBioCompat word (Kraken.RISCV.decode32Zbkc word) = true ∧
    optInstrBioCompat word (Kraken.RISCV.decode32Zicond word) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Kraken.RISCV.decode32Zbb; dsimp only
    by_cases hR : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg) = true
    · by_cases hr2 : (Kraken.RISCV.rvRs2 word == 0#5) = true
      · simp only [hR, hr2, ↓reduceIte, Bool.and_true, apply_ite (optInstrBioCompat word),
          optInstrBioCompat.eq_1, optInstrBioCompat.eq_2, isTv0HarvardInstrBool,
          isTv0Rv32eInstrBool, isTv0HarvardMulDivBool, isTv0HarvardZbbBool,
          isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or,
          optCompat_triple, optCompat_zexth _ _ _ (beq_iff_eq.mp hr2), ite_self]
      · simp only [hR, hr2, ↓reduceIte, Bool.and_false, Bool.false_eq_true,
          apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1, optInstrBioCompat.eq_2,
          isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool, isTv0HarvardZbbBool,
          isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or, optCompat_triple, ite_self]
    simp only [hR, Bool.false_eq_true, ↓reduceIte]
    by_cases hR32 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg32) = true
    · simp [hR32, optInstrBioCompat]
    simp only [hR32, Bool.false_eq_true, ↓reduceIte]
    by_cases hI : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
    · simp only [hI, ↓reduceIte, apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1,
        optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool,
        isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or,
        show (Kraken.RISCV.rvOpcode word == opcOpImm) = true from hI, Bool.or_true,
        optCompat_one, optCompat_one_sh, ite_self]
    · simp [hI, optInstrBioCompat]
  · unfold Kraken.RISCV.decode32Zba; dsimp only
    simp only [apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1, optInstrBioCompat.eq_2,
      isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool, isTv0HarvardZbbBool,
      isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or, optCompat_triple, ite_self]
  · unfold Kraken.RISCV.decode32Zbs; dsimp only
    by_cases hR : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg) = true
    · simp only [hR, ↓reduceIte, apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1,
        optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool,
        isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or,
        optCompat_triple, ite_self]
    simp only [hR, Bool.false_eq_true, ↓reduceIte]
    by_cases hI : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
    · simp only [hI, ↓reduceIte, apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1,
        optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool,
        isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or,
        show (Kraken.RISCV.rvOpcode word == opcOpImm) = true from hI, Bool.or_true,
        optCompat_one_sh, ite_self]
    · simp [hI, optInstrBioCompat]
  · unfold Kraken.RISCV.decode32Zbkb; dsimp only
    by_cases hR : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg &&
        Kraken.RISCV.rvFunct7 word == 4#7) = true
    · by_cases hr2 : (Kraken.RISCV.rvRs2 word == 0#5) = true
      · simp only [hR, hr2, ↓reduceIte, apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1,
          optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false,
          Bool.false_or, optCompat_triple, optCompat_zexth _ _ _ (beq_iff_eq.mp hr2), ite_self]
      · simp only [hR, hr2, ↓reduceIte, Bool.false_eq_true, apply_ite (optInstrBioCompat word),
          optInstrBioCompat.eq_1, optInstrBioCompat.eq_2, isTv0HarvardInstrBool,
          isTv0Rv32eInstrBool, isTv0HarvardMulDivBool, isTv0HarvardZbbBool,
          isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or, optCompat_triple, ite_self]
    simp only [hR, Bool.false_eq_true, ↓reduceIte]
    by_cases hI : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
    · simp only [hI, ↓reduceIte, apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1,
        optInstrBioCompat.eq_2, isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool,
        isTv0HarvardZbbBool, isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or,
        show (Kraken.RISCV.rvOpcode word == opcOpImm) = true from hI, Bool.or_true,
        optCompat_one, ite_self]
    · simp [hI, optInstrBioCompat]
  · unfold Kraken.RISCV.decode32Zbkc; dsimp only
    simp only [apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1, optInstrBioCompat.eq_2,
      isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool, isTv0HarvardZbbBool,
      isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or, optCompat_triple, ite_self]
  · unfold Kraken.RISCV.decode32Zicond; dsimp only
    simp only [apply_ite (optInstrBioCompat word), optInstrBioCompat.eq_1, optInstrBioCompat.eq_2,
      isTv0HarvardInstrBool, isTv0Rv32eInstrBool, isTv0HarvardMulDivBool, isTv0HarvardZbbBool,
      isTv0HarvardFenceIBool, Bool.or_false, Bool.false_or, optCompat_triple, ite_self]

private theorem decode32With_isTv0Harvard_coreBioCompat
    (st : tv0CoreHarvardStateTy.interp) (bioIn : BitVec 24)
    (word : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hDec : Kraken.RISCV.decode32With rv32imcbkcCfg word = some ins)
    (hLegal : isTv0HarvardInstr ins) :
    coreBioCompat st bioIn word := by
  have hOk : optInstrBioCompat word (some ins) = true := by
    unfold Kraken.RISCV.decode32With at hDec
    dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, ↓reduceIte] at hDec
    obtain ⟨hZbb, hZba, hZbs, hZbkb, hZbkc, hZic⟩ := optInstrBioCompat_ext word
    rcases opt_orElse_cases_k hDec with h | hDec; · rw [← h]; exact optInstrBioCompat_decode32 word
    rcases opt_orElse_cases_k hDec with h | hDec; · rw [← h]; exact hZbb
    rcases opt_orElse_cases_k hDec with h | hDec; · rw [← h]; exact hZba
    rcases opt_orElse_cases_k hDec with h | hDec; · rw [← h]; exact hZbs
    rcases opt_orElse_cases_k hDec with h | hDec; · rw [← h]; exact hZbkb
    rcases opt_orElse_cases_k hDec with h | h
    · rw [← h]; exact hZbkc
    · rw [← h]; exact hZic
  dsimp only [optInstrBioCompat] at hOk
  unfold isTv0HarvardInstr at hLegal
  simp only [hLegal, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hOk
  rcases hOk with ((((h | h) | h) | h) | ⟨((h | h) | h), hr1⟩) | ⟨hr1, hr2⟩
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl h, hr1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl h), hr1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr h), hr1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hr1, hr2⟩))

/-- **Master Single-Step Hardware Theorem (`qTv0Harvard_refines_kraken_exec`, `<= std3`):**
Composes synthesizable Quartz **`qTv0CoreHarvard`** + **`qFastMulDiv4`** (`useFastMul2 = false`)
or **`qFastMulDiv2`** (`useFastMul2 = true`) directly against `Kraken.RISCV.execDecoded .rv32imcbkc`
across ALL RV32EC + ALL 8 `RV32M` + ALL 18 `Zbb` + 3 `Zba` + 8 `Zbs` + 5 `Zbkb` + 2 `Zbkc` +
2 `Zicond` + `FENCE` + `FENCE.I`, preserving `mst'.busy = 0#1`! -/
theorem qTv0Harvard_refines_kraken_exec (useFastMul2 : Bool)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDivState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hRel : archRel (coreHarvardStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hDec : Kraken.RISCV.decode32With rv32imcbkcCfg word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hXip : coreXip2MbOk st word isComp bioIn cyc)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let rdata := memWord32 kst.data.dmem (coreHarvardDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0HarvardExec useFastMul2 st mst word 1#1 isComp rdata bioIn cyc
    ∃ kst', archRel (coreHarvardStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem (coreHarvardOutToEffects res.2.2).memOp ∧
      post kst' := by
  have hBioCompat : coreBioCompat st bioIn word :=
    decode32With_isTv0Harvard_coreBioCompat st bioIn word ins hDec hLegal
  have hNoSys : instrOpcode word ≠ 0x73#7 := by
    intro hS
    have hOp : Kraken.RISCV.rvOpcode word = 0x73#7 := hS
    unfold Kraken.RISCV.decode32With at hDec
    dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc] at hDec
    simp only [Kraken.RISCV.decode32, Kraken.RISCV.decode32Zbb,
      Kraken.RISCV.decode32Zba, Kraken.RISCV.decode32Zbs, Kraken.RISCV.decode32Zbkb,
      Kraken.RISCV.decode32Zbkc, Kraken.RISCV.decode32Zicond, hOp] at hDec
    dsimp only [Kraken.RISCV.opLui, Kraken.RISCV.opAuipc, Kraken.RISCV.opJal, Kraken.RISCV.opJalr,
      Kraken.RISCV.opBranch, Kraken.RISCV.opLoad, Kraken.RISCV.opStore, Kraken.RISCV.opImm,
      Kraken.RISCV.opReg, Kraken.RISCV.opImm32, Kraken.RISCV.opReg32, Kraken.RISCV.opMiscMem,
      Kraken.RISCV.opAmo, Kraken.RISCV.opSystem] at hDec
    simp (config := { ground := true }) only [↓reduceIte, Bool.false_and, Bool.false_eq_true,
      Option.orElse_eq_orElse] at hDec
    have hF := decodeSystem_not_harvard word
    cases hSys : Kraken.RISCV.decodeSystem word with
    | none => simp [hSys] at hDec
    | some i =>
      simp [hSys] at hDec; subst hDec
      rw [hSys] at hF
      simp only [optIsHarvardInstr] at hF
      unfold isTv0HarvardInstr at hLegal
      exact absurd hLegal (by rw [hF]; decide)
  have hHalt0 : st.2.2.1 = 0#1 := by
    rcases st with ⟨_, _, hlt, _, _, _, _, _, ⟨⟩⟩
    have h := hRel.1; unfold coreHarvardStateToArch at h; dsimp only at h ⊢
    rcases bv1_cases hlt with rfl | rfl
    · rfl
    · exact absurd h (by decide)
  have hSpec := tv0HarvardStep_refines_kraken_exec (coreHarvardStateToArch st) kst word isComp ins
    post (bioIn.extractLsb' 0 8) cyc hRel hDec hLegal hExec
  dsimp only [qTv0HarvardExec]
  let rdata := memWord32 kst.data.dmem (coreHarvardDataAddr st bioIn cyc word) (instrFunct3 word)
  let probeIn : Tv0CoreHarvardIn :=
    { rstN := 1#1, en := 0#1, instr := word, instrValid := 1#1, isComp := isComp
    , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
    , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
    , csrKnown := 0#1, csrRdata := 0#32 }
  let probeOut := Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2
  have hProbeEq : Tv0CoreHarvardOut.ofQ
      (qTv0CoreHarvard.interp (st, { probeIn with en := 1#1 }.toQ)).2 = probeOut :=
    congrArg Tv0CoreHarvardOut.ofQ
      (qTv0CoreHarvard_out_indep_en_md st 1#1 word 1#1 isComp rdata bioIn cyc 1#1 0#1 0#32 0#32)
  have hProbeSpec := qTv0CoreHarvard_refines_spec st { probeIn with en := 1#1 }
    rfl rfl hHalt0 rfl rfl hNoSys hBioCompat hXip.1 hXip.2
  dsimp only at hProbeSpec
  by_cases hMdFlag : (probeOut.mulDivReq == 1#1) = true
  · rw [ite_eq_left (show ((Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st,
        ({ rstN := 1#1, en := 0#1, instr := word, instrValid := 1#1, isComp := isComp
         , rdata := memWord32 kst.data.dmem (coreHarvardDataAddr st bioIn cyc word)
                      (instrFunct3 word)
         , mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
         , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
         , csrKnown := 0#1, csrRdata := 0#32 } :
         Tv0CoreHarvardIn).toQ)).2).mulDivReq == 1#1) = true from hMdFlag)]
    have hReqFields :
        (probeOut.mulDivIsClmul == 1#1) = isHarvardClmul (instrFunct3 word) (instrFunct7 word) ∧
        probeOut.mulDivF3 = instrFunct3 word ∧
        probeOut.mulDivOpA =
          Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc (instrRs1 word) ∧
        probeOut.mulDivOpB =
          Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc
            (instrRs2 word) := by
      have hReqSpec := congrArg HarvardStepEffects.mulDiv hProbeSpec.2.1
      rw [hProbeEq] at hReqSpec
      dsimp only [coreHarvardOutToEffects] at hReqSpec
      have hSpecReqTrue : (tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) word true
          (isComp == 1#1) rdata (bioIn.extractLsb' 0 8) cyc 0#32).2.mulDiv.req = true := by
        rw [← congrArg Tv0HarvardMulDivReq.req hReqSpec]; exact hMdFlag
      have hSpecFields : (tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) word true
          (isComp == 1#1) rdata (bioIn.extractLsb' 0 8) cyc 0#32).2.mulDiv =
          { req := true
          , isClmul := isHarvardClmul (instrFunct3 word) (instrFunct7 word)
          , f3 := instrFunct3 word
          , opA := Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc
                     (instrRs1 word)
          , opB := Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc
                     (instrRs2 word) } := by
        unfold tv0HarvardStepWithMulDiv at hSpecReqTrue ⊢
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
          · split at hSpecReqTrue <;> cases hSpecReqTrue
          · cases hSpecReqTrue
        simp only [h5, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h6 : (instrOpcode word == Spec.opcLoad) = true
        · simp only [h6, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h6, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h7 : (instrOpcode word == Spec.opcStore) = true
        · simp only [h7, ↓reduceIte] at hSpecReqTrue; split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h7, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h8 : (instrOpcode word == opcOpImm) = true
        · simp only [h8, ↓reduceIte] at hSpecReqTrue
          split at hSpecReqTrue; · cases hSpecReqTrue
          split at hSpecReqTrue; · cases hSpecReqTrue
          split at hSpecReqTrue <;> cases hSpecReqTrue
        simp only [h8, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue ⊢
        by_cases h9 : (instrOpcode word == opcOp) = true
        · simp only [h9, ↓reduceIte] at hSpecReqTrue ⊢
          by_cases hM : (isHarvardMulDiv (instrFunct7 word) ||
              isHarvardClmul (instrFunct3 word) (instrFunct7 word)) = true
          · simp only [hM, ↓reduceIte] at hSpecReqTrue ⊢
            by_cases hok : (Spec.isLegalReg (instrRd word) && Spec.isLegalReg (instrRs1 word) &&
                Spec.isLegalReg (instrRs2 word)) = true
            · simp [hok]
            · simp [hok] at hSpecReqTrue
          · simp only [hM, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue
            split at hSpecReqTrue
            · split at hSpecReqTrue <;> cases hSpecReqTrue
            · split at hSpecReqTrue <;> cases hSpecReqTrue
        · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hSpecReqTrue
          by_cases h10 : (instrOpcode word == Spec.opcMiscM) = true
          · simp only [h10, ↓reduceIte] at hSpecReqTrue
            split at hSpecReqTrue; · cases hSpecReqTrue
            split at hSpecReqTrue <;> cases hSpecReqTrue
          · simp [h10] at hSpecReqTrue
      rw [hSpecFields] at hReqSpec
      exact ⟨congrArg Tv0HarvardMulDivReq.isClmul hReqSpec,
        congrArg Tv0HarvardMulDivReq.f3 hReqSpec,
        congrArg Tv0HarvardMulDivReq.opA hReqSpec,
        congrArg Tv0HarvardMulDivReq.opB hReqSpec⟩
    have hExact :
        let step := if useFastMul2 then mulDiv2Step else mulDiv4Step
        let cycles :=
          if probeOut.mulDivIsClmul == 1#1 then 8
          else if probeOut.mulDivF3.getLsbD 2 then 32
          else (if useFastMul2 then 2 else 4)
        let st1 := (step mst { rstN := 1#1, start := 1#1, isClmul := probeOut.mulDivIsClmul
                             , f3 := probeOut.mulDivF3
                             , opA := probeOut.mulDivOpA, opB := probeOut.mulDivOpB }).1
        let (mst', mdOut) := step (mulDivRun step cycles st1) mulDivIdleIn
        mdOut.result = rvMulDivClmulEval (probeOut.mulDivIsClmul == 1#1) probeOut.mulDivF3
          probeOut.mulDivOpA probeOut.mulDivOpB ∧
        mst'.busy = 0#1 := by
      cases useFastMul2
      · have h4 := qFastMulDiv4_exact_kraken mst probeOut.mulDivIsClmul probeOut.mulDivF3
          probeOut.mulDivOpA probeOut.mulDivOpB hIdle
        exact ⟨h4.2.2.1, h4.2.2.2⟩
      · have h2 := qFastMulDiv2_exact_kraken mst probeOut.mulDivIsClmul probeOut.mulDivF3
          probeOut.mulDivOpA probeOut.mulDivOpB hIdle
        exact ⟨h2.2.2.1, h2.2.2.2⟩
    dsimp only at hExact
    have hResVal :
        ((if useFastMul2 then mulDiv2Step else mulDiv4Step)
          (mulDivRun (if useFastMul2 then mulDiv2Step else mulDiv4Step)
            (if probeOut.mulDivIsClmul == 1#1 then 8
             else if probeOut.mulDivF3.getLsbD 2 then 32
             else (if useFastMul2 then 2 else 4))
            ((if useFastMul2 then mulDiv2Step else mulDiv4Step) mst
              { rstN := 1#1, start := 1#1, isClmul := probeOut.mulDivIsClmul
              , f3 := probeOut.mulDivF3
              , opA := probeOut.mulDivOpA, opB := probeOut.mulDivOpB }).1)
          mulDivIdleIn).2.result =
        rvMulDivClmulEval (isHarvardClmul (instrFunct3 word) (instrFunct7 word)) (instrFunct3 word)
          (Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc (instrRs1 word))
          (Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc
            (instrRs2 word)) :=
      hExact.1.trans (by rw [hReqFields.1, hReqFields.2.1, hReqFields.2.2.1, hReqFields.2.2.2])
    have hCommit := qTv0CoreHarvard_refines_spec_muldiv st
      { rstN := 1#1, en := 1#1, instr := word, instrValid := 1#1, isComp := isComp
      , rdata := rdata, mulDivResult := _, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
      rfl rfl hHalt0 rfl rfl hNoSys hBioCompat hXip.1 hXip.2 hResVal
    dsimp only [rdata, coreHarvardDataAddr, probeOut, probeIn] at hCommit hSpec ⊢
    obtain ⟨kst', hR', hD', hP'⟩ := hSpec
    refine ⟨kst', ?_, hExact.2, ?_, hP'⟩
    · rw [hCommit.1]; exact hR'
    · rw [hCommit.2.1]; exact hD'
  · have hMdFlagF : (probeOut.mulDivReq == 1#1) = false := Bool.eq_false_iff.mpr hMdFlag
    rw [ite_eq_right (show ¬(((Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st,
        ({ rstN := 1#1, en := 0#1, instr := word, instrValid := 1#1, isComp := isComp
         , rdata := memWord32 kst.data.dmem (coreHarvardDataAddr st bioIn cyc word)
                      (instrFunct3 word)
         , mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
         , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
         , csrKnown := 0#1, csrRdata := 0#32 } :
         Tv0CoreHarvardIn).toQ)).2).mulDivReq == 1#1) = true) from hMdFlag)]
    have hNoMd : (tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) word true (isComp == 1#1)
        rdata (bioIn.extractLsb' 0 8) cyc 0#32).2.mulDiv.req = false := by
      have hm := congrArg (fun e => e.mulDiv.req) hProbeSpec.2.1
      dsimp only [coreHarvardOutToEffects] at hm
      rw [hProbeEq] at hm
      exact hm.symm.trans hMdFlagF
    have hIndep : ∀ mr1 mr2 : BitVec 32,
        (tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) word true (isComp == 1#1)
          rdata (bioIn.extractLsb' 0 8) cyc mr1).2.mulDiv.req = false →
        tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) word true (isComp == 1#1)
          rdata (bioIn.extractLsb' 0 8) cyc mr1 =
        tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) word true (isComp == 1#1)
          rdata (bioIn.extractLsb' 0 8) cyc mr2 := by
      intro mr1 mr2 hnr
      unfold tv0HarvardStepWithMulDiv at hnr ⊢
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
        by_cases hM : (isHarvardMulDiv (instrFunct7 word) ||
            isHarvardClmul (instrFunct3 word) (instrFunct7 word)) = true
        · simp only [hM, ↓reduceIte] at hnr ⊢
          by_cases hok : (Spec.isLegalReg (instrRd word) && Spec.isLegalReg (instrRs1 word) &&
              Spec.isLegalReg (instrRs2 word)) = true
          · simp [hok] at hnr
          · simp [hok]
        · simp [hM]
      · simp [h9]
    have hStepEq := hIndep 0#32
      (rvMulDivClmulEval (isHarvardClmul (instrFunct3 word) (instrFunct7 word)) (instrFunct3 word)
        (Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc (instrRs1 word))
        (Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc
          (instrRs2 word))) hNoMd
    dsimp only [tv0HarvardStep, rdata, coreHarvardDataAddr, probeIn] at hSpec hStepEq hProbeSpec ⊢
    rw [← hStepEq] at hSpec
    obtain ⟨kst', hR', hD', hP'⟩ := hSpec
    refine ⟨kst', ?_, hIdle, ?_, hP'⟩
    · rw [hProbeSpec.1]; exact hR'
    · rw [hProbeSpec.2.1]; exact hD'

/-- **Master All-Cases Harvard Byte-Fetching Theorem
(`qTv0Harvard_refines_kraken_step1`, `<= std3`):**
Composes synthesizable Quartz **`qRvcDecomp` + `qTv0CoreHarvard` + `qFastMulDiv4`/`qFastMulDiv2`**
directly against **`Kraken.RISCV.byteStep1 .rv32imcbkc`**! -/
theorem qTv0Harvard_refines_kraken_step1 (useFastMul2 : Bool)
    (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDivState) (kst : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hRel : archRel (coreHarvardStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hLegal : fetchedIsTv0Harvard img baseAddr kst.pc)
    (hXip : fetchedXip2MbOk img baseAddr st kst bioIn cyc)
    (hStep : Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr kst post) :
    let res := qTv0HarvardStep useFastMul2 img baseAddr st mst kst.data.dmem bioIn cyc
    ∃ kst', archRel (coreHarvardStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ post kst' := by
  unfold Kraken.RISCV.byteStep1 Kraken.RISCV.stepB at hStep
  dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.hasExt32,
    Kraken.RISCV.Config.ialign, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits] at hStep
  unfold qTv0HarvardStep
  dsimp only
  rw [← hRel.2.2.1]
  by_cases hIn : Kraken.RISCV.pcInImage baseAddr img.size kst.pc
  · simp only [hIn, ↓reduceIte] at hStep ⊢
    have hPcNat : kst.pc.toUInt64.toNat = (coreHarvardStateToArch st).pc.toNat := by
      rw [hRel.2.2.1]; exact int64_zext32_toUInt64_toNat _
    have hAl : kst.pc.toUInt64.toNat % 2 = 0 := by
      rw [hPcNat]; exact (bv32_getLsbD0_iff_mod2 _).mp hRel.2.1
    simp only [hAl, ↓reduceIte] at hStep
    by_cases h2 : kst.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
    · simp only [h2, ↓reduceIte] at hStep
      have hFet := hLegal hIn
      have hXipIn := hXip hIn
      dsimp only at hFet hXipIn
      unfold qTv0Fetch
      dsimp only
      rw [← hPcNat]
      generalize kst.pc.toUInt64.toNat - baseAddr.toNat = off at hStep hFet hXipIn ⊢
      generalize Kraken.RISCV.readU16LE img off = lo16 at hStep hFet hXipIn ⊢
      by_cases h32 : (lo16.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at hStep hFet hXipIn ⊢
        by_cases h4 : off + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hStep
          cases hDec : Kraken.RISCV.decode32With rv32imcbkcCfg (Kraken.RISCV.readU32LE img off) with
          | none => rw [hDec] at hStep; exact hStep.elim
          | some ins =>
            rw [hDec] at hStep
            exact qTv0Harvard_refines_kraken_exec useFastMul2 st mst kst
              (Kraken.RISCV.readU32LE img off) 0#1 ins post bioIn cyc
              hRel hIdle hDec (hFet ins hDec) (hXipIn h4) hStep
        · simp only [h4, ↓reduceIte, Kraken.Effects.All] at hStep
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hStep hFet hXipIn ⊢
        cases hDec16 : Kraken.RISCV.decode16 .RV32 lo16 with
        | none => rw [hDec16] at hStep; exact hStep.elim
        | some ins =>
          rw [hDec16] at hStep
          have hInsOk : isTv0HarvardInstr ins := hFet ins hDec16
          unfold Kraken.RISCV.decode16 at hDec16
          cases hExp : Kraken.RISCV.expandRvc .RV32 lo16 with
          | none => simp [hExp] at hDec16
          | some w =>
            simp only [hExp, Option.bind_some] at hDec16
            have ⟨hVal, hW⟩ := kraken_expandRvc_implies_qRvcDecomp lo16 w hExp
            rw [hVal, hW]
            have hDecW : Kraken.RISCV.decode32With rv32imcbkcCfg w = some ins :=
              Kraken.RISCV.decode32With_of_decode32 rv32imcbkcCfg w ins hDec16
            exact qTv0Harvard_refines_kraken_exec useFastMul2 st mst kst w 1#1 ins post
              bioIn cyc hRel hIdle hDecW hInsOk (hXipIn w hExp) hStep
    · simp only [h2, ↓reduceIte, Kraken.Effects.All] at hStep
  · simp only [hIn, ↓reduceIte, Kraken.Effects.All] at hStep
    simp only [hIn, ↓reduceIte]
    have hStut := qTv0CoreHarvard_stutter_disabled st
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 } rfl rfl
    rw [hStut]
    exact ⟨kst, hRel, hIdle, rfl, hStep⟩

/-- **Master Multi-Step `Eventually` Transfer
(`qTv0Harvard_eventually_refines_kraken`, `<= std3`):**
Lifts ANY multi-step program correctness proof in `Kraken.RISCV.byteStep1 .rv32imcbkc` directly
onto a finite execution trace of our synthesizable Quartz **`qRvcDecomp` + `qTv0CoreHarvard` +
`qFastMulDiv4`/`qFastMulDiv2`** RTL! -/
theorem qTv0Harvard_eventually_refines_kraken (useFastMul2 : Bool)
    (img : ByteArray) (baseAddr : BitVec 32)
    (Q : Kraken.RISCV.MachineState 32 → Prop)
    (kst₀ : Kraken.RISCV.MachineState 32)
    (hImg : imageIsTv0Harvard img baseAddr)
    (hImgXip : imageXip2MbOk img baseAddr)
    (hEv : Eventually (Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr) Q kst₀) :
    ∀ (st₀ : tv0CoreHarvardStateTy.interp) (mst₀ : MulDivState)
      (bioStream : Nat → BitVec 24 × BitVec 32),
      archRel (coreHarvardStateToArch st₀) kst₀ →
      mst₀.busy = 0#1 →
      ∃ (n : Nat) (kst' : Kraken.RISCV.MachineState 32),
        let res := qTv0HarvardRun useFastMul2 img baseAddr bioStream n (st₀, mst₀, kst₀.data.dmem)
        archRel (coreHarvardStateToArch res.1) kst' ∧
        res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ Q kst' := by
  induction hEv with
  | done kst hQ =>
    intro st₀ mst₀ bioStream hRel hIdle
    exact ⟨0, kst, hRel, hIdle, rfl, hQ⟩
  | step kst mid hStep _ ih =>
    intro st₀ mst₀ bioStream hRel hIdle
    obtain ⟨kst₁, hRel₁, hIdle₁, hDmem₁, hMid⟩ :=
      qTv0Harvard_refines_kraken_step1 useFastMul2 img baseAddr st₀ mst₀ kst mid
        (bioStream 0).1 (bioStream 0).2 hRel hIdle (hImg kst.pc)
        (hImgXip st₀ kst (bioStream 0).1 (bioStream 0).2 hRel) hStep
    let nxt := qTv0HarvardStep useFastMul2 img baseAddr st₀ mst₀ kst.data.dmem
                 (bioStream 0).1 (bioStream 0).2
    obtain ⟨n, kst', hRel', hIdle', hDmem', hQ⟩ :=
      ih kst₁ hMid nxt.1 nxt.2.1 (fun k => bioStream (k + 1)) hRel₁ hIdle₁
    refine ⟨n + 1, kst', ?_⟩
    dsimp only [qTv0HarvardRun]
    have hTriple :
        qTv0HarvardStep useFastMul2 img baseAddr st₀ mst₀ kst.data.dmem
          (bioStream 0).1 (bioStream 0).2 =
        (nxt.1, nxt.2.1, kst₁.data.dmem) :=
      Prod.ext rfl (Prod.ext rfl hDmem₁.symm)
    rw [hTriple]
    exact ⟨hRel', hIdle', hDmem', hQ⟩

#assert_std3 qTv0Harvard_refines_kraken_exec
#assert_std3 qTv0Harvard_refines_kraken_step1
#assert_std3 qTv0Harvard_eventually_refines_kraken

/-! ## 3. Shipped RTL Composition
(`qRvcZcbDecomp` + `qTv0CoreHarvard` + `qFastMulDiv32Slim`/`8Slim`) -/

/-- Whenever Kraken RV32C expands `lo16` to `w`, our shipped `qRvcZcbDecomp` (which extends
`qRvcDecomp` with all 11 RV32 `Zcb` opcodes) produces identical `(1#1, w)` (`<= std3`). -/
theorem kraken_expandRvc_implies_qRvcZcbDecomp (lo16 : BitVec 16) (w : BitVec 32)
    (hExp : Kraken.RISCV.expandRvc .RV32 lo16 = some w) :
    let o := RvcOut.ofQ ((qRvcZcbDecomp (var := QType.interp) (fn := QType.interpFn)).interp lo16)
    o.valid = 1#1 ∧ o.instr32 = w := by
  have hBase := kraken_expandRvc_implies_qRvcDecomp lo16 w hExp
  have hRvc := qRvcDecomp_eq_spec lo16
  have hSpec : Spec.rvcExpand lo16 = some w := by
    cases hS : Spec.rvcExpand lo16 with
    | none =>
      rw [hS] at hRvc
      dsimp only at hBase hRvc
      rw [hBase.1] at hRvc
      exact absurd hRvc (by decide)
    | some w' =>
      rw [hS] at hRvc
      dsimp only at hBase hRvc
      rw [hRvc.2.symm.trans hBase.2]
  have hZcbSpec := rvcZcbExpand_extends_rvc lo16 w hSpec
  have hEq := qRvcZcbDecomp_eq_spec lo16
  rw [hZcbSpec] at hEq
  exact hEq

/-- Shipped Harvard fetch helper instantiating **`qRvcZcbDecomp`** (exact RTL decompressor). -/
def qTv0HarvardZcbFetch (img : ByteArray) (baseAddr pc : BitVec 32) :
    BitVec 32 × BitVec 1 × BitVec 1 :=
  let off := pc.toNat - baseAddr.toNat
  let lo16 := Kraken.RISCV.readU16LE img off
  if lo16.extractLsb' 0 2 == 3#2 then
    (Kraken.RISCV.readU32LE img off, 1#1, 0#1)
  else
    let o := RvcOut.ofQ ((qRvcZcbDecomp (var := QType.interp) (fn := QType.interpFn)).interp lo16)
    (o.instr32, o.valid, 1#1)

/-- Exact shipped hardware composition of synthesizable Quartz **`qTv0CoreHarvard`** and
**`qFastMulDiv32Slim`** (`useMul8 = false`, default Pass 0 tapeout RTL) or
**`qFastMulDiv8Slim`** (`useMul8 = true`, Pass 1 fast-mul RTL). -/
def qTv0HarvardSlimExec (useMul8 : Bool)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 24) (cyc : BitVec 32) :
    tv0CoreHarvardStateTy.interp × MulDiv8State × Tv0CoreHarvardOut :=
  let probeIn : Tv0CoreHarvardIn :=
    { rstN := 1#1, en := 0#1, instr := word, instrValid := valid, isComp := isComp
    , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
    , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
    , csrKnown := 0#1, csrRdata := 0#32 }
  let probeOut := Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2
  if probeOut.mulDivReq == 1#1 then
    let startIn : MulDivIn :=
      { rstN := 1#1, start := 1#1, isClmul := probeOut.mulDivIsClmul, f3 := probeOut.mulDivF3
      , opA := probeOut.mulDivOpA, opB := probeOut.mulDivOpB }
    let (mst', mdOut) :=
      if useMul8 then
        let cycles :=
          if probeOut.mulDivIsClmul == 1#1 then 8
          else if probeOut.mulDivF3.getLsbD 2 then 32
          else 8
        mulDiv8SlimStep (mulDiv8SlimRun cycles (mulDiv8SlimStep mst startIn).1) mulDivIdleIn
      else
        mulDiv32SlimStep (mulDiv32SlimRun 32 (mulDiv32SlimStep mst startIn).1) mulDivIdleIn
    let commitIn : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulDivResult := mdOut.result, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvard.interp (st, commitIn.toQ)
    (res.1, mst', Tv0CoreHarvardOut.ofQ res.2)
  else
    let commitIn : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvard.interp (st, commitIn.toQ)
    (res.1, mst, Tv0CoreHarvardOut.ofQ res.2)

/-- Complete shipped Harvard step of **`qRvcZcbDecomp` + `qTv0CoreHarvard` +
`qFastMulDiv32Slim`/`8Slim`** over instruction image `(img, baseAddr)` and data memory `dmem`. -/
noncomputable def qTv0HarvardSlimStep (useMul8 : Bool) (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State) (dmem : Mem 32)
    (bioIn : BitVec 24) (cyc : BitVec 32) :
    tv0CoreHarvardStateTy.interp × MulDiv8State × Mem 32 :=
  let pc := (coreHarvardStateToArch st).pc
  if Kraken.RISCV.pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) then
    let (word, valid, isComp) := qTv0HarvardZcbFetch img baseAddr pc
    let rdata := memWord32 dmem (coreHarvardDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0HarvardSlimExec useMul8 st mst word valid isComp rdata bioIn cyc
    (res.1, res.2.1, applyTv0MemOp dmem (coreHarvardOutToEffects res.2.2).memOp)
  else
    let inp : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    (res.1, mst, dmem)

/-- Multi-step execution of the exact shipped Quartz Harvard machine. -/
noncomputable def qTv0HarvardSlimRun (useMul8 : Bool) (img : ByteArray) (baseAddr : BitVec 32)
    (bioStream : Nat → BitVec 24 × BitVec 32) :
    Nat → tv0CoreHarvardStateTy.interp × MulDiv8State × Mem 32 →
      tv0CoreHarvardStateTy.interp × MulDiv8State × Mem 32
  | 0, cur => cur
  | n + 1, cur =>
    let nxt := qTv0HarvardSlimStep useMul8 img baseAddr cur.1 cur.2.1 cur.2.2
                 (bioStream 0).1 (bioStream 0).2
    qTv0HarvardSlimRun useMul8 img baseAddr (fun k => bioStream (k + 1)) n nxt

/-- Exact hardware equivalence between `qTv0HarvardSlimExec` (shipped `qFastMulDiv32Slim` /
`qFastMulDiv8Slim`) and `qTv0HarvardExec false` (`qFastMulDiv4`), preserving `mst'.busy = 0#1`. -/
theorem qTv0HarvardSlimExec_eq_exec4 (useMul8 : Bool)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State) (mst4 : MulDivState)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 24) (cyc : BitVec 32)
    (hIdle : mst.busy = 0#1) (hIdle4 : mst4.busy = 0#1) :
    let rSlim := qTv0HarvardSlimExec useMul8 st mst word valid isComp rdata bioIn cyc
    let r4 := qTv0HarvardExec false st mst4 word valid isComp rdata bioIn cyc
    rSlim.1 = r4.1 ∧ rSlim.2.2 = r4.2.2 ∧ rSlim.2.1.busy = 0#1 := by
  dsimp only [qTv0HarvardSlimExec, qTv0HarvardExec]
  generalize hP : Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st,
    ({ rstN := 1#1, en := 0#1, instr := word, instrValid := valid, isComp := isComp
     , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
     , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
     , csrKnown := 0#1, csrRdata := 0#32 } : Tv0CoreHarvardIn).toQ)).2 = probeOut
  by_cases hMd : (probeOut.mulDivReq == 1#1) = true
  · rw [ite_eq_left hMd, ite_eq_left hMd]
    have h4 := qFastMulDiv4_exact_kraken mst4 probeOut.mulDivIsClmul probeOut.mulDivF3
      probeOut.mulDivOpA probeOut.mulDivOpB hIdle4
    cases useMul8
    · have h32 := qFastMulDiv32Slim_exact_kraken mst probeOut.mulDivIsClmul probeOut.mulDivF3
        probeOut.mulDivOpA probeOut.mulDivOpB hIdle
      dsimp only at h32 h4 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h32.2.2.1, ← h4.2.2.1]
      exact ⟨rfl, rfl, h32.2.2.2⟩
    · have h8 := qFastMulDiv8Slim_exact_kraken mst probeOut.mulDivIsClmul probeOut.mulDivF3
        probeOut.mulDivOpA probeOut.mulDivOpB hIdle
      dsimp only at h8 h4 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h8.2.2.1, ← h4.2.2.1]
      exact ⟨rfl, rfl, h8.2.2.2⟩
  · rw [ite_eq_right hMd, ite_eq_right hMd]
    exact ⟨rfl, rfl, hIdle⟩

/-- **Shipped-RTL Single-Step Theorem (`qTv0HarvardSlim_refines_kraken_exec`, `<= std3`):**
Composes the EXACT shipped synthesizable Quartz **`qTv0CoreHarvard` + `qFastMulDiv32Slim` /
`qFastMulDiv8Slim`** directly against `Kraken.RISCV.execDecoded .rv32imcbkc`! -/
theorem qTv0HarvardSlim_refines_kraken_exec (useMul8 : Bool)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hRel : archRel (coreHarvardStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hDec : Kraken.RISCV.decode32With rv32imcbkcCfg word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hXip : coreXip2MbOk st word isComp bioIn cyc)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let rdata := memWord32 kst.data.dmem (coreHarvardDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0HarvardSlimExec useMul8 st mst word 1#1 isComp rdata bioIn cyc
    ∃ kst', archRel (coreHarvardStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem (coreHarvardOutToEffects res.2.2).memOp ∧
      post kst' := by
  let rdata := memWord32 kst.data.dmem (coreHarvardDataAddr st bioIn cyc word) (instrFunct3 word)
  have hEq := qTv0HarvardSlimExec_eq_exec4 useMul8 st mst mulDivStateReset word 1#1 isComp
    rdata bioIn cyc hIdle rfl
  obtain ⟨kst', hR', _, hD', hP'⟩ :=
    qTv0Harvard_refines_kraken_exec false st mulDivStateReset kst word isComp ins post
      bioIn cyc hRel rfl hDec hLegal hXip hExec
  dsimp only [rdata] at hEq hR' hD' ⊢
  rw [hEq.1, hEq.2.1]
  exact ⟨kst', hR', hEq.2.2, hD', hP'⟩

/-- **Shipped-RTL Byte-Fetch Theorem (`qTv0HarvardSlim_refines_kraken_step1`, `<= std3`):**
Composes the EXACT shipped synthesizable Quartz **`qRvcZcbDecomp` + `qTv0CoreHarvard` +
`qFastMulDiv32Slim` / `qFastMulDiv8Slim`** directly against `Kraken.RISCV.byteStep1 .rv32imcbkc`! -/
theorem qTv0HarvardSlim_refines_kraken_step1 (useMul8 : Bool)
    (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State) (kst : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hRel : archRel (coreHarvardStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hLegal : fetchedIsTv0Harvard img baseAddr kst.pc)
    (hXip : fetchedXip2MbOk img baseAddr st kst bioIn cyc)
    (hStep : Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr kst post) :
    let res := qTv0HarvardSlimStep useMul8 img baseAddr st mst kst.data.dmem bioIn cyc
    ∃ kst', archRel (coreHarvardStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ post kst' := by
  unfold Kraken.RISCV.byteStep1 Kraken.RISCV.stepB at hStep
  dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.hasExt32,
    Kraken.RISCV.Config.ialign, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits] at hStep
  unfold qTv0HarvardSlimStep
  dsimp only
  rw [← hRel.2.2.1]
  by_cases hIn : Kraken.RISCV.pcInImage baseAddr img.size kst.pc
  · simp only [hIn, ↓reduceIte] at hStep ⊢
    have hPcNat : kst.pc.toUInt64.toNat = (coreHarvardStateToArch st).pc.toNat := by
      rw [hRel.2.2.1]; exact int64_zext32_toUInt64_toNat _
    have hAl : kst.pc.toUInt64.toNat % 2 = 0 := by
      rw [hPcNat]; exact (bv32_getLsbD0_iff_mod2 _).mp hRel.2.1
    simp only [hAl, ↓reduceIte] at hStep
    by_cases h2 : kst.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
    · simp only [h2, ↓reduceIte] at hStep
      have hFet := hLegal hIn
      have hXipIn := hXip hIn
      dsimp only at hFet hXipIn
      unfold qTv0HarvardZcbFetch
      dsimp only
      rw [← hPcNat]
      generalize kst.pc.toUInt64.toNat - baseAddr.toNat = off at hStep hFet hXipIn ⊢
      generalize Kraken.RISCV.readU16LE img off = lo16 at hStep hFet hXipIn ⊢
      by_cases h32 : (lo16.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at hStep hFet hXipIn ⊢
        by_cases h4 : off + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hStep
          cases hDec : Kraken.RISCV.decode32With rv32imcbkcCfg (Kraken.RISCV.readU32LE img off) with
          | none => rw [hDec] at hStep; exact hStep.elim
          | some ins =>
            rw [hDec] at hStep
            exact qTv0HarvardSlim_refines_kraken_exec useMul8 st mst kst
              (Kraken.RISCV.readU32LE img off) 0#1 ins post bioIn cyc
              hRel hIdle hDec (hFet ins hDec) (hXipIn h4) hStep
        · simp only [h4, ↓reduceIte, Kraken.Effects.All] at hStep
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hStep hFet hXipIn ⊢
        cases hDec16 : Kraken.RISCV.decode16 .RV32 lo16 with
        | none => rw [hDec16] at hStep; exact hStep.elim
        | some ins =>
          rw [hDec16] at hStep
          have hInsOk : isTv0HarvardInstr ins := hFet ins hDec16
          unfold Kraken.RISCV.decode16 at hDec16
          cases hExp : Kraken.RISCV.expandRvc .RV32 lo16 with
          | none => simp [hExp] at hDec16
          | some w =>
            simp only [hExp, Option.bind_some] at hDec16
            have ⟨hVal, hW⟩ := kraken_expandRvc_implies_qRvcZcbDecomp lo16 w hExp
            rw [hVal, hW]
            have hDecW : Kraken.RISCV.decode32With rv32imcbkcCfg w = some ins :=
              Kraken.RISCV.decode32With_of_decode32 rv32imcbkcCfg w ins hDec16
            exact qTv0HarvardSlim_refines_kraken_exec useMul8 st mst kst w 1#1 ins post
              bioIn cyc hRel hIdle hDecW hInsOk (hXipIn w hExp) hStep
    · simp only [h2, ↓reduceIte, Kraken.Effects.All] at hStep
  · simp only [hIn, ↓reduceIte, Kraken.Effects.All] at hStep
    simp only [hIn, ↓reduceIte]
    have hStut := qTv0CoreHarvard_stutter_disabled st
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 } rfl rfl
    rw [hStut]
    exact ⟨kst, hRel, hIdle, rfl, hStep⟩

/-- **Shipped-RTL Multi-Step `Eventually` Transfer (`qTv0HarvardSlim_eventually_refines_kraken`,
`<= std3`):** Lifts ANY multi-step program correctness proof in `Kraken.RISCV.byteStep1 .rv32imcbkc`
directly onto a finite execution trace of the EXACT shipped synthesizable Quartz
**`qRvcZcbDecomp` + `qTv0CoreHarvard` + `qFastMulDiv32Slim` / `qFastMulDiv8Slim`** RTL! -/
theorem qTv0HarvardSlim_eventually_refines_kraken (useMul8 : Bool)
    (img : ByteArray) (baseAddr : BitVec 32)
    (Q : Kraken.RISCV.MachineState 32 → Prop)
    (kst₀ : Kraken.RISCV.MachineState 32)
    (hImg : imageIsTv0Harvard img baseAddr)
    (hImgXip : imageXip2MbOk img baseAddr)
    (hEv : Eventually (Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr) Q kst₀) :
    ∀ (st₀ : tv0CoreHarvardStateTy.interp) (mst₀ : MulDiv8State)
      (bioStream : Nat → BitVec 24 × BitVec 32),
      archRel (coreHarvardStateToArch st₀) kst₀ →
      mst₀.busy = 0#1 →
      ∃ (n : Nat) (kst' : Kraken.RISCV.MachineState 32),
        let res := qTv0HarvardSlimRun useMul8 img baseAddr bioStream n (st₀, mst₀, kst₀.data.dmem)
        archRel (coreHarvardStateToArch res.1) kst' ∧
        res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ Q kst' := by
  induction hEv with
  | done kst hQ =>
    intro st₀ mst₀ bioStream hRel hIdle
    exact ⟨0, kst, hRel, hIdle, rfl, hQ⟩
  | step kst mid hStep _ ih =>
    intro st₀ mst₀ bioStream hRel hIdle
    obtain ⟨kst₁, hRel₁, hIdle₁, hDmem₁, hMid⟩ :=
      qTv0HarvardSlim_refines_kraken_step1 useMul8 img baseAddr st₀ mst₀ kst mid
        (bioStream 0).1 (bioStream 0).2 hRel hIdle (hImg kst.pc)
        (hImgXip st₀ kst (bioStream 0).1 (bioStream 0).2 hRel) hStep
    let nxt := qTv0HarvardSlimStep useMul8 img baseAddr st₀ mst₀ kst.data.dmem
                 (bioStream 0).1 (bioStream 0).2
    obtain ⟨n, kst', hRel', hIdle', hDmem', hQ⟩ :=
      ih kst₁ hMid nxt.1 nxt.2.1 (fun k => bioStream (k + 1)) hRel₁ hIdle₁
    refine ⟨n + 1, kst', ?_⟩
    dsimp only [qTv0HarvardSlimRun]
    have hTriple :
        qTv0HarvardSlimStep useMul8 img baseAddr st₀ mst₀ kst.data.dmem
          (bioStream 0).1 (bioStream 0).2 =
        (nxt.1, nxt.2.1, kst₁.data.dmem) :=
      Prod.ext rfl (Prod.ext rfl hDmem₁.symm)
    rw [hTriple]
    exact ⟨hRel', hIdle', hDmem', hQ⟩

#assert_std3 kraken_expandRvc_implies_qRvcZcbDecomp
#assert_std3 qTv0HarvardSlimExec_eq_exec4
#assert_std3 qTv0HarvardSlim_refines_kraken_exec
#assert_std3 qTv0HarvardSlim_refines_kraken_step1
#assert_std3 qTv0HarvardSlim_eventually_refines_kraken

/-! ## 4. Pass 2A Shipped Core-Shared `HC36_cin` RTL Composition
(`qRvcZcbDecomp` + `qFastMulDiv8SlimPre` + `qTv0CoreHarvardShared` + `qFastMulDiv8SlimPost`) -/

/-- One active cycle of the Pass 2A Core-shared `HC36_cin` `M8Slim` loop:
`qFastMulDiv8SlimPre` → `qTv0CoreHarvardShared` (`mulAddSum`) → `qFastMulDiv8SlimPost`. -/
def qTv0HarvardSharedMulStep
    (st : tv0CoreHarvardStateTy.interp) (probeIn : Tv0CoreHarvardIn) (mst : MulDiv8State) :
    MulDiv8State × MulDivOut :=
  let pre := MulAddReqBundle.ofQ
    ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp mst.toQ)
  let ma : CoreMulAddIn :=
    { mulAddReq := pre.mulAddReq, mulAddA := pre.mulAddA
    , mulAddB := pre.mulAddB, mulAddCin := pre.mulAddCin }
  let sum36 := (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma.toQ))).2.2.1
  let shIn : MulDivSharedIn :=
    { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32
    , extSum := sum36, extNegB := 0#32 }
  let r := (qFastMulDiv8SlimPost (var := QType.interp) (fn := QType.interpFn)).interp
    (mst.toQ, shIn.toQ)
  (MulDiv8State.ofQ r.1, MulDivOut.ofQ r.2)

/-- `k` active cycles of `qTv0HarvardSharedMulStep`. -/
def qTv0HarvardSharedMulRun (st : tv0CoreHarvardStateTy.interp) (probeIn : Tv0CoreHarvardIn) :
    Nat → MulDiv8State → MulDiv8State
  | 0, mst => mst
  | k + 1, mst => qTv0HarvardSharedMulRun st probeIn k (qTv0HarvardSharedMulStep st probeIn mst).1

/-- Exact Pass 2A shipped hardware composition of synthesizable Quartz **`qTv0CoreHarvardShared`**
and Core-shared `HC36_cin` **`qFastMulDiv8SlimPre`/`qFastMulDiv8SlimPost`** (`8`-cycle
`MUL*`/`CLMUL*`, `32`-cycle `DIV*`/`REM*`, `0` extra FFs). -/
def qTv0HarvardSharedSlimExec
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 24) (cyc : BitVec 32) :
    tv0CoreHarvardStateTy.interp × MulDiv8State × Tv0CoreHarvardOut :=
  let probeIn : Tv0CoreHarvardIn :=
    { rstN := 1#1, en := 0#1, instr := word, instrValid := valid, isComp := isComp
    , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
    , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
    , csrKnown := 0#1, csrRdata := 0#32 }
  let pre0 := MulAddReqBundle.ofQ
    ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp mst.toQ)
  let ma0 : CoreMulAddIn :=
    { mulAddReq := pre0.mulAddReq, mulAddA := pre0.mulAddA
    , mulAddB := pre0.mulAddB, mulAddCin := pre0.mulAddCin }
  let probeRes := qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))
  let probeOut := Tv0CoreHarvardOut.ofQ probeRes.2.1
  if probeOut.mulDivReq == 1#1 then
    let startShIn : MulDivSharedIn :=
      { rstN := 1#1, start := 1#1, isClmul := probeOut.mulDivIsClmul, f3 := probeOut.mulDivF3
      , opA := probeOut.mulDivOpA, opB := probeOut.mulDivOpB
      , extSum := probeRes.2.2.1, extNegB := probeRes.2.2.2.2.1 }
    let mst1 := MulDiv8State.ofQ
      ((qFastMulDiv8SlimPost (var := QType.interp) (fn := QType.interpFn)).interp
        (mst.toQ, startShIn.toQ)).1
    let cycles :=
      if probeOut.mulDivIsClmul == 1#1 then 8
      else if probeOut.mulDivF3.getLsbD 2 then 32
      else 8
    let mstN := qTv0HarvardSharedMulRun st probeIn cycles mst1
    -- Pass-5 exact shipped done-cycle commit: `mulPre(mstN)` folds final sign restoration onto
    -- `CoreHarvard`'s `qHcAdder36Cin` (`mulDivResult := 0#32`, `maDone.mulAddReq = 1#1`)!
    let preDone := MulAddReqBundle.ofQ
      ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp mstN.toQ)
    let maDone : CoreMulAddIn :=
      { mulAddReq := preDone.mulAddReq, mulAddA := preDone.mulAddA
      , mulAddB := preDone.mulAddB, mulAddCin := preDone.mulAddCin }
    let commitIn : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvardShared.interp (st, (commitIn.toQ, maDone.toQ))
    let doneShIn : MulDivSharedIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32
      , extSum := res.2.2.1, extNegB := 0#32 }
    let mst' := MulDiv8State.ofQ
      ((qFastMulDiv8SlimPost (var := QType.interp) (fn := QType.interpFn)).interp
        (mstN.toQ, doneShIn.toQ)).1
    (res.1, mst', Tv0CoreHarvardOut.ofQ res.2.1)
  else
    let commitIn : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvardShared.interp (st, (commitIn.toQ, ma0.toQ))
    (res.1, mst, Tv0CoreHarvardOut.ofQ res.2.1)

/-- Complete Pass 2A shipped Harvard step of **`qRvcZcbDecomp` + `qFastMulDiv8SlimPre` +
`qTv0CoreHarvardShared` + `qFastMulDiv8SlimPost`** over `(img, baseAddr)` and `dmem`. -/
noncomputable def qTv0HarvardSharedSlimStep (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State) (dmem : Mem 32)
    (bioIn : BitVec 24) (cyc : BitVec 32) :
    tv0CoreHarvardStateTy.interp × MulDiv8State × Mem 32 :=
  let pc := (coreHarvardStateToArch st).pc
  if Kraken.RISCV.pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) then
    let (word, valid, isComp) := qTv0HarvardZcbFetch img baseAddr pc
    let rdata := memWord32 dmem (coreHarvardDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0HarvardSharedSlimExec st mst word valid isComp rdata bioIn cyc
    (res.1, res.2.1, applyTv0MemOp dmem (coreHarvardOutToEffects res.2.2).memOp)
  else
    let inp : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    let res := qTv0CoreHarvardShared.interp (st, (inp.toQ, coreMulAddIdle.toQ))
    (res.1, mst, dmem)

/-- Multi-step execution of the Pass 2A shipped Core-shared `HC36_cin` Harvard machine. -/
noncomputable def qTv0HarvardSharedSlimRun (img : ByteArray) (baseAddr : BitVec 32)
    (bioStream : Nat → BitVec 24 × BitVec 32) :
    Nat → tv0CoreHarvardStateTy.interp × MulDiv8State × Mem 32 →
      tv0CoreHarvardStateTy.interp × MulDiv8State × Mem 32
  | 0, cur => cur
  | n + 1, cur =>
    let nxt := qTv0HarvardSharedSlimStep img baseAddr cur.1 cur.2.1 cur.2.2
                 (bioStream 0).1 (bioStream 0).2
    qTv0HarvardSharedSlimRun img baseAddr (fun k => bioStream (k + 1)) n nxt

private theorem qFastMulDiv8SlimPre_req_eq (mst : MulDiv8State) :
    (MulAddReqBundle.ofQ
      ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp
        mst.toQ)).mulAddReq = mst.busy := by
  rcases mst with ⟨busy, cnt, f3Lo, negOut, remNeg, divByZero, isDiv, isClmul, aMag, accHi, accLo⟩
  rfl

private theorem qTv0HarvardSharedMulStep_eq (st : tv0CoreHarvardStateTy.interp)
    (probeIn : Tv0CoreHarvardIn) (mst : MulDiv8State) (hBusy : mst.busy = 1#1) :
    qTv0HarvardSharedMulStep st probeIn mst = mulDiv8SlimStep mst mulDivIdleIn := by
  dsimp only [qTv0HarvardSharedMulStep, mulDiv8SlimStep]
  let pre := MulAddReqBundle.ofQ
    ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp mst.toQ)
  let ma : CoreMulAddIn :=
    { mulAddReq := pre.mulAddReq, mulAddA := pre.mulAddA
    , mulAddB := pre.mulAddB, mulAddCin := pre.mulAddCin }
  have hReq : ma.mulAddReq = 1#1 := (qFastMulDiv8SlimPre_req_eq mst).trans hBusy
  have hSum := qTv0CoreHarvardShared_mulAddSum_busy st probeIn ma hReq
  have hSh := qFastMulDiv8SlimShared_eq_slim8 mst mulDivIdleIn
    (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma.toQ))).2.2.1 0#32
    ⟨fun _ => hSum, fun h0 => absurd (hBusy.symm.trans h0) (by decide)⟩
  dsimp only [mulDivIdleIn] at hSh ⊢
  rw [hSh]

private theorem qTv0HarvardSharedMulRun_eq (st : tv0CoreHarvardStateTy.interp)
    (probeIn : Tv0CoreHarvardIn) (n : Nat) (hn : n ≤ 32) (mst : MulDiv8State)
    (hBusy : mst.busy = 1#1) (hCnt : mst.cnt = BitVec.ofNat 6 n) :
    qTv0HarvardSharedMulRun st probeIn n mst = mulDiv8SlimRun n mst ∧
    (mulDiv8SlimRun n mst).busy = 1#1 ∧ (mulDiv8SlimRun n mst).cnt = 0#6 := by
  induction n generalizing mst with
  | zero => exact ⟨rfl, hBusy, hCnt⟩
  | succ k ih =>
    have hStep := qTv0HarvardSharedMulStep_eq st probeIn mst hBusy
    have hNe : mst.cnt ≠ 0#6 := by
      rw [hCnt]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; omega
    have hSub : mst.cnt - 1#6 = BitVec.ofNat 6 k := by
      rw [hCnt]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hCt := qFastMulDiv8Slim_step_ct mst mst mulDivIdleIn mulDivIdleIn
      rfl rfl rfl rfl rfl rfl
    clear hCt
    have hBusy1 : (mulDiv8SlimStep mst mulDivIdleIn).1.busy = 1#1 ∧
        (mulDiv8SlimStep mst mulDivIdleIn).1.cnt = BitVec.ofNat 6 k := by
      rcases mst with ⟨b, c, fl, ng, rn, dz, id, cl, am, ah, al⟩
      dsimp only at hBusy hCnt hNe hSub ⊢; subst hBusy
      have hcz : (c == 0#6) = false := by
        cases h : (c == 0#6)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hNe
      dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
        QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ,
        MulDivIn.toQ, MulDiv8State.qtype, QType.default, QType.defaultStruct,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
        show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
        show BitVec.ofBool true = 1#1 from rfl, show BitVec.ofBool false = 0#1 from rfl,
        Bool.false_eq_true, ↓reduceIte, hSub, and_self]
    dsimp only [qTv0HarvardSharedMulRun, mulDiv8SlimRun]
    rw [hStep]
    exact ih (by omega) _ hBusy1.1 hBusy1.2

private theorem bv36_lo32_add_cin (x : BitVec 32) (c : BitVec 1) :
    (((0#4 ++ x : BitVec 36) + 0#36 + c.zeroExtend 36).extractLsb' 0 32) =
      x + (0#31 ++ c) := by
  have hx := x.isLt
  have hc : c = 0#1 ∨ c = 1#1 := by revert c; decide
  rcases hc with rfl | rfl <;>
    (apply BitVec.eq_of_toNat_eq;
     simp only [show (0#1 : BitVec 1).zeroExtend 36 = 0#36 from rfl,
       show (1#1 : BitVec 1).zeroExtend 36 = 1#36 from rfl,
       BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add,
       BitVec.toNat_append, BitVec.toNat_ofNat,
       Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or, Nat.add_zero];
     omega)

private theorem qFastMulDiv8SlimPre_done_sum_eq (mst : MulDiv8State)
    (hCnt : mst.cnt = 0#6) :
    let pre := MulAddReqBundle.ofQ
      ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp mst.toQ)
    (pre.mulAddA + pre.mulAddB + pre.mulAddCin.zeroExtend 36).extractLsb' 0 32 =
      (mulDiv8SlimStep mst mulDivIdleIn).2.result := by
  rcases mst with ⟨busy, cnt, f3Lo, negOut, remNeg, divByZero, isDiv, isClmul, aMag, accHi, accLo⟩
  dsimp only at hCnt ⊢; subst hCnt
  dsimp only [qFastMulDiv8SlimPre, mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn,
    MulAddReqBundle.ofQ, MulAddReqBundle.qtype, MulDivOut.ofQ, MulDivOut.qtype,
    MulDiv8State.toQ, MulDivIn.toQ, MulDiv8State.qtype, QType.default, QType.defaultStruct,
    QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp only [show (0#6 == 0#6) = true from rfl, show BitVec.ofBool true = 1#1 from rfl,
    show (1#1 != 0#1) = true from rfl, ↓reduceIte, BitVec.cast_eq]
  rw [bv36_lo32_add_cin]
  have hf : f3Lo = 0#2 ∨ f3Lo = 1#2 ∨ f3Lo = 2#2 ∨ f3Lo = 3#2 := by revert f3Lo; decide
  have hb1 : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
  have h0a : ∀ b : BitVec 1, (0#1 &&& b) = 0#1 := by decide
  have h1a : ∀ b : BitVec 1, (1#1 &&& b) = b := by decide
  generalize BitVec.ofBool (accLo == 0#32) = loZ
  rcases hb1 isDiv with rfl | rfl <;> rcases hb1 isClmul with rfl | rfl <;>
    rcases hb1 divByZero with rfl | rfl <;> rcases hb1 negOut with rfl | rfl <;>
    rcases hb1 remNeg with rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    simp (config := { ground := true }) only [↓reduceIte, h0a, h1a, BitVec.add_zero]

set_option maxHeartbeats 400000 in
/-- Exact hardware equivalence between Pass 2A/5 shipped `qTv0HarvardSharedSlimExec` (Core-shared
`qHcAdder36Cin` including folded done-cycle sign restoration!) and `qTv0HarvardSlimExec true`
(`qFastMulDiv8Slim`) (`<= std3`). -/
theorem qTv0HarvardSharedSlimExec_eq_slim8
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 24) (cyc : BitVec 32)
    (hIdle : mst.busy = 0#1) :
    qTv0HarvardSharedSlimExec st mst word valid isComp rdata bioIn cyc =
      qTv0HarvardSlimExec true st mst word valid isComp rdata bioIn cyc := by
  dsimp only [qTv0HarvardSharedSlimExec, qTv0HarvardSlimExec]
  have hPre0 : (MulAddReqBundle.ofQ
      ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp
        mst.toQ)).mulAddReq = 0#1 :=
    (qFastMulDiv8SlimPre_req_eq mst).trans hIdle
  let probeIn : Tv0CoreHarvardIn :=
    { rstN := 1#1, en := 0#1, instr := word, instrValid := valid, isComp := isComp
    , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
    , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
    , csrKnown := 0#1, csrRdata := 0#32 }
  let pre0 := MulAddReqBundle.ofQ
    ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp mst.toQ)
  let ma0 : CoreMulAddIn :=
    { mulAddReq := pre0.mulAddReq, mulAddA := pre0.mulAddA
    , mulAddB := pre0.mulAddB, mulAddCin := pre0.mulAddCin }
  have hProbeBase := qTv0CoreHarvardShared_eq_base st probeIn ma0 hPre0
  have hProbeOut :
      Tv0CoreHarvardOut.ofQ (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))).2.1 =
      Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2 :=
    congrArg (fun p => Tv0CoreHarvardOut.ofQ p.2) hProbeBase
  change (let probeRes := qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))
    let probeOut := Tv0CoreHarvardOut.ofQ probeRes.2.1
    if probeOut.mulDivReq == 1#1 then _ else _) = _
  by_cases hMd :
      ((Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2).mulDivReq == 1#1) =
        true
  · have hMdS : ((Tv0CoreHarvardOut.ofQ
        (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))).2.1).mulDivReq == 1#1) =
        true := by rw [hProbeOut]; exact hMd
    have hMulShape :
        word.extractLsb' 0 7 = 51#7 ∧
        (word.extractLsb' 25 7 = 1#7 ∨
          (word.extractLsb' 25 7 = 5#7 ∧
           (word.extractLsb' 12 3 = 1#3 ∨ word.extractLsb' 12 3 = 3#3))) ∧
        (Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2).mulDivOpA =
          readRegBio24 st bioIn cyc (word.extractLsb' 15 5) ∧
        (Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2).mulDivOpB =
          readRegBio24 st bioIn cyc (word.extractLsb' 20 5) := by
      have hMd1' : (Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2).mulDivReq =
          1#1 := beq_iff_eq.mp hMd
      have hAnd1 : ∀ x y : BitVec 1, (x &&& y) = 1#1 → x = 1#1 ∧ y = 1#1 := by decide
      have hOr1 : ∀ x y : BitVec 1, (x ||| y) = 1#1 → x = 1#1 ∨ y = 1#1 := by decide
      have hOfB : ∀ b : Bool, BitVec.ofBool b = 1#1 → b = true := by decide
      have hOutStep : ∀ (m : BitVec 1) (v : BitVec 32), m = 1#1 →
          (if (m != 0#1) = true then v else 0#32) = v := by
        intro m v hm; subst hm; rfl
      rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
      dsimp only [probeIn, qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, qTv0CoreHarvardCore,
        Tv0CoreHarvardIn.toQ, Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default,
        QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp] at hMd1' ⊢
      have hOpc1 := (hAnd1 _ _ (hAnd1 _ _ hMd1').2).1
      have hF71 := (hAnd1 _ _ (hAnd1 _ _ (hAnd1 _ _ hMd1').2).2).1
      refine ⟨beq_iff_eq.mp (hOfB _ hOpc1), ?_, ?_, ?_⟩
      · rcases hOr1 _ _ hF71 with h1 | h53
        · exact Or.inl (beq_iff_eq.mp (hOfB _ h1))
        · have h5 := (hAnd1 _ _ h53).1
          have h3 := (hAnd1 _ _ h53).2
          rcases hOr1 _ _ h3 with h3a | h3b
          · exact Or.inr ⟨beq_iff_eq.mp (hOfB _ h5), Or.inl (beq_iff_eq.mp (hOfB _ h3a))⟩
          · exact Or.inr ⟨beq_iff_eq.mp (hOfB _ h5), Or.inr (beq_iff_eq.mp (hOfB _ h3b))⟩
      · exact (hOutStep _ _ hMd1').trans
          (StructuralDatapath.qReadRegBioOneHot24_eq_spec _ _ _ _ _ _ _)
      · exact (hOutStep _ _ hMd1').trans
          (StructuralDatapath.qReadRegBioOneHot24_eq_spec _ _ _ _ _ _ _)
    have hStartSum :
        (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))).2.2.1.extractLsb' 0 32 =
        0#32 - (Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2).mulDivOpA := by
      rw [hMulShape.2.2.1]
      exact qTv0CoreHarvardShared_mulAddSum_start st probeIn ma0 hPre0 hMulShape.1 hMulShape.2.1
    dsimp only
    rw [ite_eq_left hMdS, ite_eq_left hMd, hProbeOut]
    let probeOut := Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, probeIn.toQ)).2
    let startIn : MulDivIn :=
      { rstN := 1#1, start := 1#1, isClmul := probeOut.mulDivIsClmul, f3 := probeOut.mulDivF3
      , opA := probeOut.mulDivOpA, opB := probeOut.mulDivOpB }
    have hStartEq := qFastMulDiv8SlimShared_eq_slim8 mst startIn
      (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))).2.2.1
      (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))).2.2.2.2.1
      ⟨fun h1 => absurd (hIdle.symm.trans h1) (by decide), fun _ => hStartSum⟩
    let startShIn1 : MulDivSharedIn :=
      { rstN := 1#1, start := 1#1, isClmul := probeOut.mulDivIsClmul
      , f3 := probeOut.mulDivF3, opA := probeOut.mulDivOpA, opB := probeOut.mulDivOpB
      , extSum := (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))).2.2.1
      , extNegB := (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))).2.2.2.2.1 }
    have hMst1 : MulDiv8State.ofQ
        ((qFastMulDiv8SlimPost (var := QType.interp) (fn := QType.interpFn)).interp
          (mst.toQ, startShIn1.toQ)).1 =
        (mulDiv8SlimStep mst startIn).1 := by
      dsimp only [mulDiv8SlimStep, startShIn1]
      exact congrArg (fun p => MulDiv8State.ofQ p.1) hStartEq
    rw [hMst1]
    let cycles := if probeOut.mulDivIsClmul == 1#1 then 8
      else if probeOut.mulDivF3.getLsbD 2 then 32 else 8
    have hCycLe : cycles ≤ 32 := by
      dsimp only [cycles]
      split
      · omega
      · split <;> omega
    have hMst1Status : (mulDiv8SlimStep mst startIn).1.busy = 1#1 ∧
        (mulDiv8SlimStep mst startIn).1.cnt = BitVec.ofNat 6 cycles := by
      rcases mst with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
      dsimp only at hIdle ⊢; subst hIdle
      dsimp only [mulDiv8SlimStep, startIn, qFastMulDiv8Slim, QFns.interp, QEExpr.interp,
        QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ,
        MulDivIn.toQ, MulDiv8State.qtype, QType.default, QType.defaultStruct,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      simp only [show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
        show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
        show BitVec.ofBool false = 0#1 from rfl, show BitVec.ofBool true = 1#1 from rfl,
        Bool.false_eq_true, ↓reduceIte, true_and]
      dsimp only [cycles]
      have hClm : probeOut.mulDivIsClmul = 0#1 ∨ probeOut.mulDivIsClmul = 1#1 := by
        generalize probeOut.mulDivIsClmul = x; revert x; decide
      have hF3 : probeOut.mulDivF3 = 0#3 ∨ probeOut.mulDivF3 = 1#3 ∨ probeOut.mulDivF3 = 2#3 ∨
          probeOut.mulDivF3 = 3#3 ∨ probeOut.mulDivF3 = 4#3 ∨ probeOut.mulDivF3 = 5#3 ∨
          probeOut.mulDivF3 = 6#3 ∨ probeOut.mulDivF3 = 7#3 := by
        generalize probeOut.mulDivF3 = f; revert f; decide
      rcases hClm with hC | hC <;> rcases hF3 with hF | hF | hF | hF | hF | hF | hF | hF <;>
        rw [hC, hF] <;> rfl
    obtain ⟨hRunEq, hRunBusy, hRunCnt⟩ :=
      qTv0HarvardSharedMulRun_eq st probeIn cycles hCycLe _ hMst1Status.1 hMst1Status.2
    rw [hRunEq]
    simp only [↓reduceIte]
    generalize hMstN :
      mulDiv8SlimRun cycles (mulDiv8SlimStep mst startIn).1 = mstN at hRunBusy hRunCnt ⊢
    let preDone := MulAddReqBundle.ofQ
      ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp mstN.toQ)
    let maDone : CoreMulAddIn :=
      { mulAddReq := preDone.mulAddReq, mulAddA := preDone.mulAddA
      , mulAddB := preDone.mulAddB, mulAddCin := preDone.mulAddCin }
    let commitIn0 : Tv0CoreHarvardIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
    have hReqDone : maDone.mulAddReq = 1#1 := (qFastMulDiv8SlimPre_req_eq mstN).trans hRunBusy
    have hDoneSumBusy := qTv0CoreHarvardShared_mulAddSum_busy st commitIn0 maDone hReqDone
    have hPostDone := qFastMulDiv8SlimShared_eq_slim8 mstN mulDivIdleIn
      (qTv0CoreHarvardShared.interp (st, (commitIn0.toQ, maDone.toQ))).2.2.1 0#32
      ⟨fun _ => hDoneSumBusy, fun h0 => absurd (hRunBusy.symm.trans h0) (by decide)⟩
    let doneShIn : MulDivSharedIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32
      , extSum := (qTv0CoreHarvardShared.interp (st, (commitIn0.toQ, maDone.toQ))).2.2.1
      , extNegB := 0#32 }
    have hMstDoneEq : MulDiv8State.ofQ
        ((qFastMulDiv8SlimPost (var := QType.interp) (fn := QType.interpFn)).interp
          (mstN.toQ, doneShIn.toQ)).1 =
        (mulDiv8SlimStep mstN mulDivIdleIn).1 := by
      dsimp only [mulDiv8SlimStep, mulDivIdleIn, doneShIn] at hPostDone ⊢
      exact congrArg (fun p => MulDiv8State.ofQ p.1) hPostDone
    have hResSum := qFastMulDiv8SlimPre_done_sum_eq mstN hRunCnt
    have hCommitDone := qTv0CoreHarvardShared_mulDone_eq st commitIn0 maDone hReqDone
      hMulShape.1 hMulShape.2.1
    dsimp only [maDone, preDone] at hCommitDone hResSum
    rw [hResSum] at hCommitDone
    have hC1 := congrArg Prod.fst hCommitDone
    have hC2 := congrArg (fun p => Tv0CoreHarvardOut.ofQ p.2) hCommitDone
    dsimp only [commitIn0] at hC1 hC2 hMstDoneEq ⊢
    rw [hC1, hC2, hMstDoneEq]
  · have hMdSF : ¬(((Tv0CoreHarvardOut.ofQ
        (qTv0CoreHarvardShared.interp (st, (probeIn.toQ, ma0.toQ))).2.1).mulDivReq == 1#1) =
        true) := by rw [hProbeOut]; exact hMd
    dsimp only
    rw [ite_eq_right hMdSF, ite_eq_right hMd]
    have hCommitBase := qTv0CoreHarvardShared_eq_base st
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := rdata, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 } ma0 hPre0
    dsimp only at hCommitBase
    have hC1 := congrArg Prod.fst hCommitBase
    have hC2 := congrArg (fun p => Tv0CoreHarvardOut.ofQ p.2) hCommitBase
    dsimp only at hC1 hC2
    rw [hC1, hC2]

/-- **Pass 2A Shipped-RTL Single-Step Theorem (`qTv0HarvardSharedSlim_refines_kraken_exec`,
`<= std3`):** Composes the EXACT shipped synthesizable Quartz **`qTv0CoreHarvardShared` +
`qFastMulDiv8SlimPre` + `qFastMulDiv8SlimPost`** directly against
`Kraken.RISCV.execDecoded .rv32imcbkc`! -/
theorem qTv0HarvardSharedSlim_refines_kraken_exec
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hRel : archRel (coreHarvardStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hDec : Kraken.RISCV.decode32With rv32imcbkcCfg word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hXip : coreXip2MbOk st word isComp bioIn cyc)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let rdata := memWord32 kst.data.dmem (coreHarvardDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0HarvardSharedSlimExec st mst word 1#1 isComp rdata bioIn cyc
    ∃ kst', archRel (coreHarvardStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem (coreHarvardOutToEffects res.2.2).memOp ∧
      post kst' := by
  dsimp only
  rw [qTv0HarvardSharedSlimExec_eq_slim8 st mst word 1#1 isComp _ bioIn cyc hIdle]
  exact qTv0HarvardSlim_refines_kraken_exec true st mst kst word isComp ins post bioIn cyc
    hRel hIdle hDec hLegal hXip hExec

/-- **Pass 2A Shipped-RTL Byte-Fetch Theorem (`qTv0HarvardSharedSlim_refines_kraken_step1`,
`<= std3`):** Composes the EXACT shipped synthesizable Quartz **`qRvcZcbDecomp` +
`qFastMulDiv8SlimPre` + `qTv0CoreHarvardShared` + `qFastMulDiv8SlimPost`** directly against
`Kraken.RISCV.byteStep1 .rv32imcbkc`! -/
theorem qTv0HarvardSharedSlim_refines_kraken_step1
    (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State) (kst : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hRel : archRel (coreHarvardStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hLegal : fetchedIsTv0Harvard img baseAddr kst.pc)
    (hXip : fetchedXip2MbOk img baseAddr st kst bioIn cyc)
    (hStep : Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr kst post) :
    let res := qTv0HarvardSharedSlimStep img baseAddr st mst kst.data.dmem bioIn cyc
    ∃ kst', archRel (coreHarvardStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ post kst' := by
  have hStepEq : qTv0HarvardSharedSlimStep img baseAddr st mst kst.data.dmem bioIn cyc =
      qTv0HarvardSlimStep true img baseAddr st mst kst.data.dmem bioIn cyc := by
    unfold qTv0HarvardSharedSlimStep qTv0HarvardSlimStep
    dsimp only
    split
    · rw [qTv0HarvardSharedSlimExec_eq_slim8 _ _ _ _ _ _ _ _ hIdle]
    · have hB := qTv0CoreHarvardShared_eq_base st
        { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
        , rdata := 0#32, mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
        , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
        , csrKnown := 0#1, csrRdata := 0#32 } coreMulAddIdle rfl
      dsimp only at hB
      have hB1 := congrArg Prod.fst hB
      exact Prod.ext hB1 rfl
  dsimp only
  rw [hStepEq]
  exact qTv0HarvardSlim_refines_kraken_step1 true img baseAddr st mst kst post bioIn cyc
    hRel hIdle hLegal hXip hStep

/-- **Pass 2A Shipped-RTL Multi-Step `Eventually` Transfer
(`qTv0HarvardSharedSlim_eventually_refines_kraken`, `<= std3`):** Lifts ANY multi-step program
correctness proof in `Kraken.RISCV.byteStep1 .rv32imcbkc` directly onto a finite execution trace of
the EXACT Pass 2A shipped synthesizable Quartz **`qRvcZcbDecomp` + `qFastMulDiv8SlimPre` +
`qTv0CoreHarvardShared` + `qFastMulDiv8SlimPost`** RTL! -/
theorem qTv0HarvardSharedSlim_eventually_refines_kraken
    (img : ByteArray) (baseAddr : BitVec 32)
    (Q : Kraken.RISCV.MachineState 32 → Prop)
    (kst₀ : Kraken.RISCV.MachineState 32)
    (hImg : imageIsTv0Harvard img baseAddr)
    (hImgXip : imageXip2MbOk img baseAddr)
    (hEv : Eventually (Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr) Q kst₀) :
    ∀ (st₀ : tv0CoreHarvardStateTy.interp) (mst₀ : MulDiv8State)
      (bioStream : Nat → BitVec 24 × BitVec 32),
      archRel (coreHarvardStateToArch st₀) kst₀ →
      mst₀.busy = 0#1 →
      ∃ (n : Nat) (kst' : Kraken.RISCV.MachineState 32),
        let res := qTv0HarvardSharedSlimRun img baseAddr bioStream n (st₀, mst₀, kst₀.data.dmem)
        archRel (coreHarvardStateToArch res.1) kst' ∧
        res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ Q kst' := by
  induction hEv with
  | done kst hQ =>
    intro st₀ mst₀ bioStream hRel hIdle
    exact ⟨0, kst, hRel, hIdle, rfl, hQ⟩
  | step kst mid hStep _ ih =>
    intro st₀ mst₀ bioStream hRel hIdle
    obtain ⟨kst₁, hRel₁, hIdle₁, hDmem₁, hMid⟩ :=
      qTv0HarvardSharedSlim_refines_kraken_step1 img baseAddr st₀ mst₀ kst mid
        (bioStream 0).1 (bioStream 0).2 hRel hIdle (hImg kst.pc)
        (hImgXip st₀ kst (bioStream 0).1 (bioStream 0).2 hRel) hStep
    let nxt := qTv0HarvardSharedSlimStep img baseAddr st₀ mst₀ kst.data.dmem
                 (bioStream 0).1 (bioStream 0).2
    obtain ⟨n, kst', hRel', hIdle', hDmem', hQ⟩ :=
      ih kst₁ hMid nxt.1 nxt.2.1 (fun k => bioStream (k + 1)) hRel₁ hIdle₁
    refine ⟨n + 1, kst', ?_⟩
    dsimp only [qTv0HarvardSharedSlimRun]
    have hTriple :
        qTv0HarvardSharedSlimStep img baseAddr st₀ mst₀ kst.data.dmem
          (bioStream 0).1 (bioStream 0).2 =
        (nxt.1, nxt.2.1, kst₁.data.dmem) :=
      Prod.ext rfl (Prod.ext rfl hDmem₁.symm)
    rw [hTriple]
    exact ⟨hRel', hIdle', hDmem', hQ⟩

/-! ## 5. Non-Vacuous End-to-End `Zcb` Refinement (R31 `CRITICAL-2`, All 11 Opcodes, `<= std3`) -/

private def zcbWordDecodesOk (w : BitVec 32) : Bool :=
  match Kraken.RISCV.decode32With rv32imcbkcCfg w with
  | some ins => isTv0HarvardInstrBool ins
  | none => false

private theorem zcb_c_lbu_ok (r1 rd : BitVec 3) (b5 b6 : BitVec 1) :
    zcbWordDecodesOk (Spec.encI ((0#10 ++ b5) ++ b6) (1#2 ++ r1) 4#3 (1#2 ++ rd) Spec.opcLoad) =
      true := by revert r1 rd b5 b6; decide
private theorem zcb_c_lhu_ok (r1 rd : BitVec 3) (b5 : BitVec 1) :
    zcbWordDecodesOk (Spec.encI ((0#10 ++ b5) ++ 0#1) (1#2 ++ r1) 5#3 (1#2 ++ rd) Spec.opcLoad) =
      true := by revert r1 rd b5; decide
private theorem zcb_c_lh_ok (r1 rd : BitVec 3) (b5 : BitVec 1) :
    zcbWordDecodesOk (Spec.encI ((0#10 ++ b5) ++ 0#1) (1#2 ++ r1) 1#3 (1#2 ++ rd) Spec.opcLoad) =
      true := by revert r1 rd b5; decide
private theorem zcb_c_sb_ok (r1 r2 : BitVec 3) (b5 b6 : BitVec 1) :
    zcbWordDecodesOk (Spec.encS ((0#10 ++ b5) ++ b6) (1#2 ++ r2) (1#2 ++ r1) 0#3 Spec.opcStore) =
      true := by revert r1 r2 b5 b6; decide
private theorem zcb_c_sh_ok (r1 r2 : BitVec 3) (b5 : BitVec 1) :
    zcbWordDecodesOk (Spec.encS ((0#10 ++ b5) ++ 0#1) (1#2 ++ r2) (1#2 ++ r1) 1#3 Spec.opcStore) =
      true := by revert r1 r2 b5; decide
private theorem zcb_c_mul_ok (r1 r2 : BitVec 3) :
    zcbWordDecodesOk (Spec.encR 0x01#7 (1#2 ++ r2) (1#2 ++ r1) 0#3 (1#2 ++ r1) opcOp) =
      true := by revert r1 r2; decide
private theorem zcb_c_zextb_ok (r1 : BitVec 3) :
    zcbWordDecodesOk (Spec.encI 0x0FF#12 (1#2 ++ r1) 7#3 (1#2 ++ r1) opcOpImm) =
      true := by revert r1; decide
private theorem zcb_c_sextb_ok (r1 : BitVec 3) :
    zcbWordDecodesOk (Spec.encI 0x604#12 (1#2 ++ r1) 1#3 (1#2 ++ r1) opcOpImm) =
      true := by revert r1; decide
private theorem zcb_c_zexth_ok (r1 : BitVec 3) :
    zcbWordDecodesOk (Spec.encR 0x04#7 0#5 (1#2 ++ r1) 4#3 (1#2 ++ r1) opcOp) =
      true := by revert r1; decide
private theorem zcb_c_sexth_ok (r1 : BitVec 3) :
    zcbWordDecodesOk (Spec.encI 0x605#12 (1#2 ++ r1) 1#3 (1#2 ++ r1) opcOpImm) =
      true := by revert r1; decide
private theorem zcb_c_not_ok (r1 : BitVec 3) :
    zcbWordDecodesOk (Spec.encI 0xFFF#12 (1#2 ++ r1) 4#3 (1#2 ++ r1) opcOpImm) =
      true := by revert r1; decide

private theorem zcbWordDecodesOk_elim {w : BitVec 32} (h : zcbWordDecodesOk w = true) :
    ∃ ins, Kraken.RISCV.decode32With rv32imcbkcCfg w = some ins ∧ isTv0HarvardInstr ins := by
  unfold zcbWordDecodesOk at h
  cases hD : Kraken.RISCV.decode32With rv32imcbkcCfg w with
  | none => rw [hD] at h; cases h
  | some ins => rw [hD] at h; exact ⟨ins, rfl, h⟩

private theorem rvcExpand_none_of_q0_f3_4 (lo16 : BitVec 16)
    (hq : lo16.extractLsb' 0 2 = 0#2) (hf3 : lo16.extractLsb' 13 3 = 4#3) :
    Spec.rvcExpand lo16 = none := by
  dsimp only [Spec.rvcExpand]; rw [hq, hf3]; rfl

private theorem rvcExpand_none_of_q1_zcb (lo16 : BitVec 16)
    (hq : lo16.extractLsb' 0 2 = 1#2) (hf3 : lo16.extractLsb' 13 3 = 4#3)
    (hb12 : lo16.extractLsb' 12 1 = 1#1) (hsub : lo16.extractLsb' 10 2 = 3#2)
    (hop : lo16.extractLsb' 5 2 = 2#2 ∨ lo16.extractLsb' 5 2 = 3#2) :
    Spec.rvcExpand lo16 = none := by
  dsimp only [Spec.rvcExpand]
  rcases hop with hop | hop <;> (rw [hq, hf3, hb12, hsub, hop]; rfl)

/-- **Non-Vacuous `Zcb` Decoding & Legality Theorem (`zcbExpand_decodes_in_kraken`, `<= std3`):**
For EVERY `lo16 : BitVec 16` expanding under `zcbExpand` (covering all `11` ratified RV32 `Zcb`
opcodes across all `{x8..x15}` register & immediate combinations):
1. `lo16[1:0] ≠ 3#2` (strictly compressed 16-bit halfword).
2. `rvcZcbExpand lo16 = some w` (disjoint from base RV32C).
3. `Kraken.RISCV.decode32With rv32imcbkcCfg w = some ins` with `isTv0HarvardInstr ins` (100%
   non-vacuous in Kraken!). -/
theorem zcbExpand_decodes_in_kraken (lo16 : BitVec 16) (w : BitVec 32)
    (hZcb : zcbExpand lo16 = some w) :
    lo16.extractLsb' 0 2 ≠ 3#2 ∧ rvcZcbExpand lo16 = some w ∧
    ∃ ins, Kraken.RISCV.decode32With rv32imcbkcCfg w = some ins ∧ isTv0HarvardInstr ins := by
  have hQ0 : ∀ q : BitVec 2, q = 0#2 ∨ q = 1#2 ∨ q = 2#2 ∨ q = 3#2 := by decide
  have hB1 : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
  have hB2 : ∀ b : BitVec 2, b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by decide
  have hB3 : ∀ b : BitVec 3, b = 0#3 ∨ b = 1#3 ∨ b = 2#3 ∨ b = 3#3 ∨
      b = 4#3 ∨ b = 5#3 ∨ b = 6#3 ∨ b = 7#3 := by decide
  unfold zcbExpand at hZcb
  dsimp only at hZcb
  rcases hQ0 (lo16.extractLsb' 0 2) with hq | hq | hq | hq
  · rw [hq] at hZcb
    simp only [show (0#2 == 0#2) = true from rfl, ↓reduceIte] at hZcb
    split at hZcb
    · rename_i hf3; have hf3' := beq_iff_eq.mp hf3
      have hRvcNone := rvcExpand_none_of_q0_f3_4 lo16 hq hf3'
      have hRvcZcb : rvcZcbExpand lo16 = some w := by
        unfold rvcZcbExpand; rw [hRvcNone]; unfold zcbExpand; dsimp only
        rw [hq, hf3']; simp only [show (0#2 == 0#2) = true from rfl,
          show (4#3 == 4#3) = true from rfl, ↓reduceIte]; exact hZcb
      refine ⟨by rw [hq]; decide, hRvcZcb, ?_⟩
      split at hZcb
      · rcases hB2 (lo16.extractLsb' 10 2) with hs | hs | hs | hs <;> rw [hs] at hZcb
        · simp only [show (0#2 == 0#2) = true from rfl, ↓reduceIte, Option.some.injEq] at hZcb
          subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_lbu_ok _ _ _ _)
        · simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
            Bool.false_eq_true, ↓reduceIte] at hZcb
          rcases hB1 (lo16.extractLsb' 6 1) with h6 | h6 <;> rw [h6] at hZcb
          · simp only [show (0#1 == 0#1) = true from rfl, ↓reduceIte, Option.some.injEq] at hZcb
            subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_lhu_ok _ _ _)
          · simp only [show (1#1 == 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at hZcb
            subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_lh_ok _ _ _)
        · simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
            show (2#2 == 2#2) = true from rfl, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hZcb
          subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_sb_ok _ _ _ _)
        · simp only [show (3#2 == 0#2) = false from rfl, show (3#2 == 1#2) = false from rfl,
            show (3#2 == 2#2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hZcb
          rcases hB1 (lo16.extractLsb' 6 1) with h6 | h6 <;> rw [h6] at hZcb
          · simp only [show (0#1 == 0#1) = true from rfl, ↓reduceIte, Option.some.injEq] at hZcb
            subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_sh_ok _ _ _)
          · simp only [show (1#1 == 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hZcb
            cases hZcb
      · cases hZcb
    · cases hZcb
  · rw [hq] at hZcb
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hZcb
    split at hZcb
    · rename_i hf3; have hf3' := beq_iff_eq.mp hf3
      split at hZcb
      · rename_i hb12; have hb12' := beq_iff_eq.mp hb12
        split at hZcb
        · rename_i hsub; have hsub' := beq_iff_eq.mp hsub
          rcases hB2 (lo16.extractLsb' 5 2) with hop | hop | hop | hop <;> rw [hop] at hZcb
          · simp only [show (0#2 == 2#2) = false from rfl, show (0#2 == 3#2) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at hZcb; cases hZcb
          · simp only [show (1#2 == 2#2) = false from rfl, show (1#2 == 3#2) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] at hZcb; cases hZcb
          · simp only [show (2#2 == 2#2) = true from rfl, ↓reduceIte, Option.some.injEq] at hZcb
            subst hZcb
            have hRn := rvcExpand_none_of_q1_zcb lo16 hq hf3' hb12' hsub' (Or.inl hop)
            refine ⟨by rw [hq]; decide, ?_, zcbWordDecodesOk_elim (zcb_c_mul_ok _ _)⟩
            unfold rvcZcbExpand; rw [hRn]; unfold zcbExpand; dsimp only
            rw [hq, hf3', hb12', hsub', hop]; rfl
          · simp only [show (3#2 == 2#2) = false from rfl, show (3#2 == 3#2) = true from rfl,
              Bool.false_eq_true, ↓reduceIte] at hZcb
            have hRn := rvcExpand_none_of_q1_zcb lo16 hq hf3' hb12' hsub' (Or.inr hop)
            have hRvcZcb : rvcZcbExpand lo16 = some w := by
              unfold rvcZcbExpand; rw [hRn]; unfold zcbExpand; dsimp only
              rw [hq, hf3', hb12', hsub', hop]
              simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
                show (4#3 == 4#3) = true from rfl, show (1#1 == 1#1) = true from rfl,
                show (3#2 == 3#2) = true from rfl, show (3#2 == 2#2) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]; exact hZcb
            refine ⟨by rw [hq]; decide, hRvcZcb, ?_⟩
            rcases hB3 (lo16.extractLsb' 2 3) with hr2 | hr2 | hr2 | hr2 | hr2 | hr2 | hr2 | hr2 <;>
              rw [hr2] at hZcb
            · simp only [show (0#3 == 0#3) = true from rfl, ↓reduceIte, Option.some.injEq] at hZcb
              subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_zextb_ok _)
            · simp only [show (1#3 == 0#3) = false from rfl, show (1#3 == 1#3) = true from rfl,
                Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hZcb
              subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_sextb_ok _)
            · simp only [show (2#3 == 0#3) = false from rfl, show (2#3 == 1#3) = false from rfl,
                show (2#3 == 2#3) = true from rfl, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hZcb
              subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_zexth_ok _)
            · simp only [show (3#3 == 0#3) = false from rfl, show (3#3 == 1#3) = false from rfl,
                show (3#3 == 2#3) = false from rfl, show (3#3 == 3#3) = true from rfl,
                Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hZcb
              subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_sexth_ok _)
            · simp (config := { ground := true }) only [Bool.false_eq_true, ↓reduceIte] at hZcb
              cases hZcb
            · simp (config := { ground := true }) only [Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hZcb
              subst hZcb; exact zcbWordDecodesOk_elim (zcb_c_not_ok _)
            · simp (config := { ground := true }) only [Bool.false_eq_true, ↓reduceIte] at hZcb
              cases hZcb
            · simp (config := { ground := true }) only [Bool.false_eq_true, ↓reduceIte] at hZcb
              cases hZcb
        · cases hZcb
      · cases hZcb
    · cases hZcb
  · rw [hq] at hZcb
    simp (config := { ground := true }) only [Bool.false_eq_true, ↓reduceIte] at hZcb; cases hZcb
  · rw [hq] at hZcb
    simp (config := { ground := true }) only [Bool.false_eq_true, ↓reduceIte] at hZcb; cases hZcb

/-- **R31 `CRITICAL-2 #2` Non-Vacuous End-to-End `Zcb` Refinement Theorem
(`qTv0HarvardSharedSlim_zcb_refines_spec`, `<= std3`):**
For ALL `11` ratified RV32 `Zcb` compressed opcodes (`C.LBU`, `C.LHU`, `C.LH`, `C.SB`, `C.SH`,
`C.MUL`, `C.ZEXT.B`, `C.SEXT.B`, `C.ZEXT.H`, `C.SEXT.H`, `C.NOT`), executing the EXACT shipped
synthesizable Quartz RTL (**`qRvcZcbDecomp` + `qFastMulDiv8SlimPre` + `qTv0CoreHarvardShared` +
`qFastMulDiv8SlimPost`**) via `qTv0HarvardSharedSlimStep` produces the exact architectural state
and data-memory transition of executing `Kraken.RISCV.execDecoded .rv32imcbkc` (with `len = 2`)
on `zcbExpand lo16` — 100% non-vacuous (discharged directly via `zcbExpand_decodes_in_kraken`,
never via `hStep.elim`!). -/
theorem qTv0HarvardSharedSlim_zcb_refines_spec
    (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreHarvardStateTy.interp) (mst : MulDiv8State) (kst : Kraken.RISCV.MachineState 32)
    (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hRel : archRel (coreHarvardStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hIn : Kraken.RISCV.pcInImage baseAddr img.size kst.pc)
    (hZcb : zcbExpand (Kraken.RISCV.readU16LE img (kst.pc.toUInt64.toNat - baseAddr.toNat)) =
      some w)
    (hDec : Kraken.RISCV.decode32With rv32imcbkcCfg w = some ins)
    (hXip : coreXip2MbOk st w 1#1 bioIn cyc)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst 2 ins .done).All post) :
    let res := qTv0HarvardSharedSlimStep img baseAddr st mst kst.data.dmem bioIn cyc
    ∃ kst', archRel (coreHarvardStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ post kst' := by
  have hPcNat : kst.pc.toUInt64.toNat = (coreHarvardStateToArch st).pc.toNat := by
    rw [hRel.2.2.1]; exact int64_zext32_toUInt64_toNat _
  let off := (coreHarvardStateToArch st).pc.toNat - baseAddr.toNat
  let lo16 := Kraken.RISCV.readU16LE img off
  have hZcb' : zcbExpand lo16 = some w := by
    dsimp only [lo16, off]; rw [← hPcNat]; exact hZcb
  obtain ⟨hNot32, hRvcZcb, ⟨ins', hDec', hLegal'⟩⟩ := zcbExpand_decodes_in_kraken lo16 w hZcb'
  have hInsEq : ins' = ins := Option.some.inj (hDec'.symm.trans hDec)
  have hLegal : isTv0HarvardInstr ins := hInsEq ▸ hLegal'
  have hDecomp := qRvcZcbDecomp_eq_spec lo16
  rw [hRvcZcb] at hDecomp
  dsimp only at hDecomp
  have hNot32B : (lo16.extractLsb' 0 2 == 3#2) = false := beq_false_of_ne hNot32
  have hFetch :
      qTv0HarvardZcbFetch img baseAddr (coreHarvardStateToArch st).pc = (w, 1#1, 1#1) := by
    unfold qTv0HarvardZcbFetch
    change (if (lo16.extractLsb' 0 2 == 3#2) = true then _ else _) = (w, 1#1, 1#1)
    rw [hNot32B]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext hDecomp.2 (Prod.ext hDecomp.1 rfl)
  have hIn' :
      Kraken.RISCV.pcInImage baseAddr img.size
        (Int64.ofBitVec ((coreHarvardStateToArch st).pc.zeroExtend 64)) :=
    hRel.2.2.1 ▸ hIn
  unfold qTv0HarvardSharedSlimStep
  dsimp only
  simp only [hIn', ↓reduceIte, hFetch]
  exact qTv0HarvardSharedSlim_refines_kraken_exec st mst kst w 1#1 ins post bioIn cyc
    hRel hIdle hDec hLegal hXip hExec

/-- Concrete non-vacuity check verifying all 11 ratified RV32 `Zcb` encodings expand via
`zcbExpand` and decode to legal `isTv0HarvardInstr` Kraken instructions (`<= std3`). -/
theorem zcb_all11_nonvacuous_in_kraken :
    (∀ lo16 ∈ ([0x8060#16, 0x8420#16, 0x8460#16, 0x8860#16, 0x8C20#16,
                0x9C45#16, 0x9C61#16, 0x9C65#16, 0x9C69#16, 0x9C6D#16, 0x9C75#16] :
                List (BitVec 16)),
      ∃ w ins, zcbExpand lo16 = some w ∧
        Kraken.RISCV.decode32With rv32imcbkcCfg w = some ins ∧ isTv0HarvardInstr ins) := by
  have hAll :
      ∀ x ∈ ([0x8060#16, 0x8420#16, 0x8460#16, 0x8860#16, 0x8C20#16,
              0x9C45#16, 0x9C61#16, 0x9C65#16, 0x9C69#16, 0x9C6D#16, 0x9C75#16] :
              List (BitVec 16)), (zcbExpand x).isSome = true := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold zcbExpand; simp (config := { ground := true }) only [↓reduceIte, Option.isSome])
  intro lo16 hMem
  have hS := hAll lo16 hMem
  cases hZ : zcbExpand lo16 with
  | none => rw [hZ] at hS; cases hS
  | some w =>
    obtain ⟨_, _, ins, hDec, hLeg⟩ := zcbExpand_decodes_in_kraken lo16 w hZ
    exact ⟨w, ins, rfl, hDec, hLeg⟩

#assert_std3 qTv0HarvardSharedSlimExec_eq_slim8
#assert_std3 qTv0HarvardSharedSlim_refines_kraken_exec
#assert_std3 qTv0HarvardSharedSlim_refines_kraken_step1
#assert_std3 qTv0HarvardSharedSlim_eventually_refines_kraken
#assert_std3 zcbExpand_decodes_in_kraken
#assert_std3 qTv0HarvardSharedSlim_zcb_refines_spec
#assert_std3 zcb_all11_nonvacuous_in_kraken

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardRefinement
