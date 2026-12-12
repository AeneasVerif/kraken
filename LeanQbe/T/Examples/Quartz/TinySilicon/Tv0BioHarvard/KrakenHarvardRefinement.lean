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
  (instrOpcode instrRd instrFunct3 instrRs1 instrRs2 instrFunct7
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

/-- Exact hardware composition of synthesizable Quartz **`qTv0CoreHarvard`** and
**`qFastMulDiv4`** (`useFastMul2 = false`) or **`qFastMulDiv2`** (`useFastMul2 = true`). -/
def qTv0HarvardExec (useFastMul2 : Bool)
    (st : tv0CoreStateTy.interp) (mst : MulDivState)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × MulDivState × Tv0CoreHarvardOut :=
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
    (st : tv0CoreStateTy.interp) (mst : MulDivState) (dmem : Mem 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × MulDivState × Mem 32 :=
  let pc := (coreStateToArch st).pc
  if Kraken.RISCV.pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) then
    let (word, valid, isComp) := qTv0Fetch img baseAddr pc
    let rdata := memWord32 dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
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
    (bioStream : Nat → BitVec 8 × BitVec 32) :
    Nat → tv0CoreStateTy.interp × MulDivState × Mem 32 →
      tv0CoreStateTy.interp × MulDivState × Mem 32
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
    (st : tv0CoreStateTy.interp) (rn : BitVec 1) (word : BitVec 32)
    (iv ic : BitVec 1) (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32)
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

/-- **Master Single-Step Hardware Theorem (`qTv0Harvard_refines_kraken_exec`, `<= std3`):**
Composes synthesizable Quartz **`qTv0CoreHarvard`** + **`qFastMulDiv4`** (`useFastMul2 = false`)
or **`qFastMulDiv2`** (`useFastMul2 = true`) directly against `Kraken.RISCV.execDecoded .rv32imcbkc`
across ALL RV32EC + ALL 8 `RV32M` + ALL 18 `Zbb` + 3 `Zba` + 8 `Zbs` + 5 `Zbkb` + 2 `Zbkc` +
2 `Zicond` + `FENCE` + `FENCE.I`, preserving `mst'.busy = 0#1`! -/
theorem qTv0Harvard_refines_kraken_exec (useFastMul2 : Bool)
    (st : tv0CoreStateTy.interp) (mst : MulDivState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel (coreStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hDec : Kraken.RISCV.decode32With rv32imcbkcCfg word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0HarvardExec useFastMul2 st mst word 1#1 isComp rdata bioIn cyc
    ∃ kst', archRel (coreStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem (coreHarvardOutToEffects res.2.2).memOp ∧
      post kst' := by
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
    have h := hRel.1; unfold coreStateToArch at h; dsimp only at h ⊢
    rcases bv1_cases hlt with rfl | rfl
    · rfl
    · exact absurd h (by decide)
  have hSpec := tv0HarvardStep_refines_kraken_exec (coreStateToArch st) kst word isComp ins post
    bioIn cyc hRel hDec hLegal hExec
  dsimp only [qTv0HarvardExec]
  let rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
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
    rfl rfl hHalt0 rfl rfl hNoSys
  dsimp only at hProbeSpec
  by_cases hMdFlag : (probeOut.mulDivReq == 1#1) = true
  · rw [ite_eq_left (show ((Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st,
        ({ rstN := 1#1, en := 0#1, instr := word, instrValid := 1#1, isComp := isComp
         , rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
         , mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
         , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
         , csrKnown := 0#1, csrRdata := 0#32 } :
         Tv0CoreHarvardIn).toQ)).2).mulDivReq == 1#1) = true from hMdFlag)]
    have hReqFields :
        (probeOut.mulDivIsClmul == 1#1) = isHarvardClmul (instrFunct3 word) (instrFunct7 word) ∧
        probeOut.mulDivF3 = instrFunct3 word ∧
        probeOut.mulDivOpA = Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) ∧
        probeOut.mulDivOpB = Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs2 word) := by
      have hReqSpec := congrArg HarvardStepEffects.mulDiv hProbeSpec.2.1
      rw [hProbeEq] at hReqSpec
      dsimp only [coreHarvardOutToEffects] at hReqSpec
      have hSpecReqTrue : (tv0HarvardStepWithMulDiv (coreStateToArch st) word true (isComp == 1#1)
          rdata bioIn cyc 0#32).2.mulDiv.req = true := by
        rw [← congrArg Tv0HarvardMulDivReq.req hReqSpec]; exact hMdFlag
      have hSpecFields : (tv0HarvardStepWithMulDiv (coreStateToArch st) word true (isComp == 1#1)
          rdata bioIn cyc 0#32).2.mulDiv =
          { req := true
          , isClmul := isHarvardClmul (instrFunct3 word) (instrFunct7 word)
          , f3 := instrFunct3 word
          , opA := Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word)
          , opB := Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs2 word) } := by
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
          (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word))
          (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs2 word)) :=
      hExact.1.trans (by rw [hReqFields.1, hReqFields.2.1, hReqFields.2.2.1, hReqFields.2.2.2])
    have hCommit := qTv0CoreHarvard_refines_spec_muldiv st
      { rstN := 1#1, en := 1#1, instr := word, instrValid := 1#1, isComp := isComp
      , rdata := rdata, mulDivResult := _, bioIn := bioIn, cycleCnt := cyc
      , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
      , csrKnown := 0#1, csrRdata := 0#32 }
      rfl rfl hHalt0 rfl rfl hNoSys hResVal
    dsimp only [rdata, coreDataAddr, probeOut, probeIn] at hCommit hSpec ⊢
    obtain ⟨kst', hR', hD', hP'⟩ := hSpec
    refine ⟨kst', ?_, hExact.2, ?_, hP'⟩
    · rw [hCommit.1]; exact hR'
    · rw [hCommit.2.1]; exact hD'
  · have hMdFlagF : (probeOut.mulDivReq == 1#1) = false := Bool.eq_false_iff.mpr hMdFlag
    rw [ite_eq_right (show ¬(((Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st,
        ({ rstN := 1#1, en := 0#1, instr := word, instrValid := 1#1, isComp := isComp
         , rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
         , mulDivResult := 0#32, bioIn := bioIn, cycleCnt := cyc
         , irqTake := 0#1, trapTarget := 0#32, dbgEn := 0#1, mepc := 0#32
         , csrKnown := 0#1, csrRdata := 0#32 } :
         Tv0CoreHarvardIn).toQ)).2).mulDivReq == 1#1) = true) from hMdFlag)]
    have hNoMd : (tv0HarvardStepWithMulDiv (coreStateToArch st) word true (isComp == 1#1)
        rdata bioIn cyc 0#32).2.mulDiv.req = false := by
      have hm := congrArg (fun e => e.mulDiv.req) hProbeSpec.2.1
      dsimp only [coreHarvardOutToEffects] at hm
      rw [hProbeEq] at hm
      exact hm.symm.trans hMdFlagF
    have hIndep : ∀ mr1 mr2 : BitVec 32,
        (tv0HarvardStepWithMulDiv (coreStateToArch st) word true (isComp == 1#1)
          rdata bioIn cyc mr1).2.mulDiv.req = false →
        tv0HarvardStepWithMulDiv (coreStateToArch st) word true (isComp == 1#1)
          rdata bioIn cyc mr1 =
        tv0HarvardStepWithMulDiv (coreStateToArch st) word true (isComp == 1#1)
          rdata bioIn cyc mr2 := by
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
        (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word))
        (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs2 word))) hNoMd
    dsimp only [tv0HarvardStep, rdata, coreDataAddr, probeIn] at hSpec hStepEq hProbeSpec ⊢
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
    (st : tv0CoreStateTy.interp) (mst : MulDivState) (kst : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel (coreStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hLegal : fetchedIsTv0Harvard img baseAddr kst.pc)
    (hStep : Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr kst post) :
    let res := qTv0HarvardStep useFastMul2 img baseAddr st mst kst.data.dmem bioIn cyc
    ∃ kst', archRel (coreStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ post kst' := by
  unfold Kraken.RISCV.byteStep1 Kraken.RISCV.stepB at hStep
  dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.hasExt32,
    Kraken.RISCV.Config.ialign, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits] at hStep
  unfold qTv0HarvardStep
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
      have hFet := hLegal hIn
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
          cases hDec : Kraken.RISCV.decode32With rv32imcbkcCfg (Kraken.RISCV.readU32LE img off) with
          | none => rw [hDec] at hStep; exact hStep.elim
          | some ins =>
            rw [hDec] at hStep
            exact qTv0Harvard_refines_kraken_exec useFastMul2 st mst kst
              (Kraken.RISCV.readU32LE img off) 0#1 ins post bioIn cyc
              hRel hIdle hDec (hFet ins hDec) hStep
        · simp only [h4, ↓reduceIte, Kraken.Effects.All] at hStep
      · simp only [h32] at hStep hFet ⊢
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
              bioIn cyc hRel hIdle hDecW hInsOk hStep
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
    (hEv : Eventually (Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr) Q kst₀) :
    ∀ (st₀ : tv0CoreStateTy.interp) (mst₀ : MulDivState)
      (bioStream : Nat → BitVec 8 × BitVec 32),
      archRel (coreStateToArch st₀) kst₀ →
      mst₀.busy = 0#1 →
      ∃ (n : Nat) (kst' : Kraken.RISCV.MachineState 32),
        let res := qTv0HarvardRun useFastMul2 img baseAddr bioStream n (st₀, mst₀, kst₀.data.dmem)
        archRel (coreStateToArch res.1) kst' ∧
        res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ Q kst' := by
  induction hEv with
  | done kst hQ =>
    intro st₀ mst₀ bioStream hRel hIdle
    exact ⟨0, kst, hRel, hIdle, rfl, hQ⟩
  | step kst mid hStep _ ih =>
    intro st₀ mst₀ bioStream hRel hIdle
    obtain ⟨kst₁, hRel₁, hIdle₁, hDmem₁, hMid⟩ :=
      qTv0Harvard_refines_kraken_step1 useFastMul2 img baseAddr st₀ mst₀ kst mid
        (bioStream 0).1 (bioStream 0).2 hRel hIdle (hImg kst.pc) hStep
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
  have hStep : (qRvcZcbDecomp (var := QType.interp) (fn := QType.interpFn)).interp lo16 =
      (let base := (qRvcDecomp (var := QType.interp) (fn := QType.interpFn)).interp lo16
       let zcb := (qZcbSubFn (var := QType.interp) (fn := QType.interpFn)).interp lo16
       if (base.1 != 0#1) = true then base else zcb) := by
    unfold qRvcZcbDecomp
    rw [bindQFns_interp, bindQFns_interp]
    rfl
  dsimp only
  rw [hStep]
  generalize (qRvcDecomp (var := QType.interp) (fn := QType.interpFn)).interp lo16 = base at hBase ⊢
  rcases base with ⟨bv, bi, ⟨⟩⟩
  dsimp only [RvcOut.ofQ] at hBase ⊢
  rcases hBase with ⟨hv, hi⟩
  subst hv; subst hi
  exact ⟨rfl, rfl⟩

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
    (st : tv0CoreStateTy.interp) (mst : MulDiv8State)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × MulDiv8State × Tv0CoreHarvardOut :=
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
    (st : tv0CoreStateTy.interp) (mst : MulDiv8State) (dmem : Mem 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × MulDiv8State × Mem 32 :=
  let pc := (coreStateToArch st).pc
  if Kraken.RISCV.pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) then
    let (word, valid, isComp) := qTv0HarvardZcbFetch img baseAddr pc
    let rdata := memWord32 dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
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
    (bioStream : Nat → BitVec 8 × BitVec 32) :
    Nat → tv0CoreStateTy.interp × MulDiv8State × Mem 32 →
      tv0CoreStateTy.interp × MulDiv8State × Mem 32
  | 0, cur => cur
  | n + 1, cur =>
    let nxt := qTv0HarvardSlimStep useMul8 img baseAddr cur.1 cur.2.1 cur.2.2
                 (bioStream 0).1 (bioStream 0).2
    qTv0HarvardSlimRun useMul8 img baseAddr (fun k => bioStream (k + 1)) n nxt

/-- Exact hardware equivalence between `qTv0HarvardSlimExec` (shipped `qFastMulDiv32Slim` /
`qFastMulDiv8Slim`) and `qTv0HarvardExec false` (`qFastMulDiv4`), preserving `mst'.busy = 0#1`. -/
theorem qTv0HarvardSlimExec_eq_exec4 (useMul8 : Bool)
    (st : tv0CoreStateTy.interp) (mst : MulDiv8State) (mst4 : MulDivState)
    (word : BitVec 32) (valid isComp : BitVec 1)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32)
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
    (st : tv0CoreStateTy.interp) (mst : MulDiv8State) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel (coreStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hDec : Kraken.RISCV.decode32With rv32imcbkcCfg word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
    let res := qTv0HarvardSlimExec useMul8 st mst word 1#1 isComp rdata bioIn cyc
    ∃ kst', archRel (coreStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem (coreHarvardOutToEffects res.2.2).memOp ∧
      post kst' := by
  let rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
  have hEq := qTv0HarvardSlimExec_eq_exec4 useMul8 st mst mulDivStateReset word 1#1 isComp
    rdata bioIn cyc hIdle rfl
  obtain ⟨kst', hR', _, hD', hP'⟩ :=
    qTv0Harvard_refines_kraken_exec false st mulDivStateReset kst word isComp ins post
      bioIn cyc hRel rfl hDec hLegal hExec
  dsimp only [rdata] at hEq hR' hD' ⊢
  rw [hEq.1, hEq.2.1]
  exact ⟨kst', hR', hEq.2.2, hD', hP'⟩

/-- **Shipped-RTL Byte-Fetch Theorem (`qTv0HarvardSlim_refines_kraken_step1`, `<= std3`):**
Composes the EXACT shipped synthesizable Quartz **`qRvcZcbDecomp` + `qTv0CoreHarvard` +
`qFastMulDiv32Slim` / `qFastMulDiv8Slim`** directly against `Kraken.RISCV.byteStep1 .rv32imcbkc`! -/
theorem qTv0HarvardSlim_refines_kraken_step1 (useMul8 : Bool)
    (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreStateTy.interp) (mst : MulDiv8State) (kst : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel (coreStateToArch st) kst)
    (hIdle : mst.busy = 0#1)
    (hLegal : fetchedIsTv0Harvard img baseAddr kst.pc)
    (hStep : Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr kst post) :
    let res := qTv0HarvardSlimStep useMul8 img baseAddr st mst kst.data.dmem bioIn cyc
    ∃ kst', archRel (coreStateToArch res.1) kst' ∧
      res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ post kst' := by
  unfold Kraken.RISCV.byteStep1 Kraken.RISCV.stepB at hStep
  dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.hasExt32,
    Kraken.RISCV.Config.ialign, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits] at hStep
  unfold qTv0HarvardSlimStep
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
      have hFet := hLegal hIn
      dsimp only at hFet
      unfold qTv0HarvardZcbFetch
      dsimp only
      rw [← hPcNat]
      generalize kst.pc.toUInt64.toNat - baseAddr.toNat = off at hStep hFet ⊢
      generalize Kraken.RISCV.readU16LE img off = lo16 at hStep hFet ⊢
      by_cases h32 : (lo16.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at hStep hFet ⊢
        by_cases h4 : off + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hStep
          cases hDec : Kraken.RISCV.decode32With rv32imcbkcCfg (Kraken.RISCV.readU32LE img off) with
          | none => rw [hDec] at hStep; exact hStep.elim
          | some ins =>
            rw [hDec] at hStep
            exact qTv0HarvardSlim_refines_kraken_exec useMul8 st mst kst
              (Kraken.RISCV.readU32LE img off) 0#1 ins post bioIn cyc
              hRel hIdle hDec (hFet ins hDec) hStep
        · simp only [h4, ↓reduceIte, Kraken.Effects.All] at hStep
      · simp only [h32] at hStep hFet ⊢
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
              bioIn cyc hRel hIdle hDecW hInsOk hStep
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
    (hEv : Eventually (Kraken.RISCV.byteStep1 rv32imcbkcCfg img baseAddr) Q kst₀) :
    ∀ (st₀ : tv0CoreStateTy.interp) (mst₀ : MulDiv8State)
      (bioStream : Nat → BitVec 8 × BitVec 32),
      archRel (coreStateToArch st₀) kst₀ →
      mst₀.busy = 0#1 →
      ∃ (n : Nat) (kst' : Kraken.RISCV.MachineState 32),
        let res := qTv0HarvardSlimRun useMul8 img baseAddr bioStream n (st₀, mst₀, kst₀.data.dmem)
        archRel (coreStateToArch res.1) kst' ∧
        res.2.1.busy = 0#1 ∧ kst'.data.dmem = res.2.2 ∧ Q kst' := by
  induction hEv with
  | done kst hQ =>
    intro st₀ mst₀ bioStream hRel hIdle
    exact ⟨0, kst, hRel, hIdle, rfl, hQ⟩
  | step kst mid hStep _ ih =>
    intro st₀ mst₀ bioStream hRel hIdle
    obtain ⟨kst₁, hRel₁, hIdle₁, hDmem₁, hMid⟩ :=
      qTv0HarvardSlim_refines_kraken_step1 useMul8 img baseAddr st₀ mst₀ kst mid
        (bioStream 0).1 (bioStream 0).2 hRel hIdle (hImg kst.pc) hStep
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

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardRefinement
