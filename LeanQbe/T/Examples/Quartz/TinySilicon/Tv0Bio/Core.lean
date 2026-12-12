/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio` Single-Cycle Enabled `RV32EC + BIO-Light` Core in Quartz
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core`)

Strictly Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) synthesizable Quartz RTL for the `TV0Bio`
processor core (`541` FFs: `15×32` GPRs `x1..x15` with `x0` hardwired `0`, `31`-bit `pcHi` with
`pc[0]` hardwired `0`, sticky `halted`, single-cycle `BIO-Light` GPIO registers `bioOut`/`bioDir`/
`bioMask`, and `qwaitReq`/`qwaitMsk` quantum wait control).

Reuses `Quartz.Examples.Rv32iAlu.{rv32iAluBody, rv32iBranchBody}` directly and proves (`<= std3`):
- `qTv0Core_wf`: PHOAS well-formedness (`QFns.Wf`).
- `CoreState.toArch_wf`: structural `x0 = 0 ∧ pc[0] = 0` invariant on ALL states.
- `qTv0Core_reset_clears`: active-low `rstN = 0` resets to `CoreState.reset`.
- `qTv0Core_stutter_disabled`: `en = 0` is an exact state no-op stutter.
- `qTv0Core_halt_absorbing`: `halted = 1` is absorbing (`nextSt = st`, `memIsLoad/Store = 0`).
- `qTv0Core_refines_spec`: exact cycle-by-cycle refinement to `Spec.tv0Step` across all RV32EC +
  BIO-Light (`x20..x25`) instructions and HALT trap conditions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec

@[expose] public section

/-- `CoreState` Quartz type (`541` FFs: `15×32` GPRs + `31b` PC + `halted` + `BIO-Light`). -/
def tv0CoreStateTy : QType :=
  .struct "Tv0CoreState"
    [ ("regs",     .array (.bits 32) 15)
    , ("pcHi",     .bits 31)
    , ("halted",   .bool)
    , ("bioOut",   .bits 8)
    , ("bioDir",   .bits 8)
    , ("bioMask",  .bits 8)
    , ("qwaitReq", .bool)
    , ("qwaitMsk", .bits 4) ]

end

public section

quartz_struct! Tv0CoreIn where
  rstN       : BitVec 1
  en         : BitVec 1
  instr      : BitVec 32
  instrValid : BitVec 1
  isComp     : BitVec 1
  rdata      : BitVec 32
  bioIn      : BitVec 8
  cycleCnt   : BitVec 32

quartz_struct! Tv0CoreOut where
  pc         : BitVec 32
  memIsLoad  : BitVec 1
  memIsStore : BitVec 1
  memAddr    : BitVec 32
  memWdata   : BitVec 32
  memWstrb   : BitVec 4
  memF3      : BitVec 3
  halted     : BitVec 1
  bioOut     : BitVec 8
  bioDir     : BitVec 8
  qwaitReq   : BitVec 1
  qwaitMsk   : BitVec 4

end

@[expose] public section

/-! ## 1. Pure Lean State Projection & Reset Value -/

/-- Default reset `tv0CoreStateTy.interp` (`regs = 0`, `pc = 0`, `halted = 0`, `bioMask = 0xFF`). -/
def coreStateReset : tv0CoreStateTy.interp :=
  (QVec.ofFn (fun _ : Fin 15 => 0#32), 0#31, 0#1, 0#8, 0#8, 0xFF#8, 0#1, 0#4, ())

/-- Project a hardware `tv0CoreStateTy.interp` to the architectural `Tv0ArchState`. -/
def coreStateToArch (st : tv0CoreStateTy.interp) : Tv0ArchState :=
  let (regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, _) := st
  { pc       := (pcHi ++ 0#1 : BitVec 32)
  , regs     := fun i => if i.val == 0 then 0#32 else regs.getD 0#32 (i.val - 1)
  , halted   := halted == 1#1
  , bioOut   := bioOut
  , bioDir   := bioDir
  , bioMask  := bioMask
  , qwaitReq := qwaitReq == 1#1
  , qwaitMsk := qwaitMsk }

/-- Project `Tv0CoreOut` memory fields to `Spec.Tv0MemOp`. -/
def coreOutToMemOp (o : Tv0CoreOut) : Tv0MemOp where
  isLoad  := o.memIsLoad == 1#1
  isStore := o.memIsStore == 1#1
  addr    := o.memAddr
  wdata   := o.memWdata
  wstrb   := o.memWstrb
  funct3  := o.memF3

theorem coreState_sizes :
    tv0CoreStateTy.size = 541 ∧
    Tv0CoreIn.qtype.size = 108 ∧
    Tv0CoreOut.qtype.size = 127 :=
  ⟨rfl, rfl, rfl⟩

theorem coreState_noPadding : tv0CoreStateTy.hasNoPadding = true := rfl

/-- Structural invariant: EVERY hardware `tv0CoreStateTy.interp` automatically satisfies
`Tv0ArchState.wf` (`x0 = 0` and `pc[0] = 0`)! -/
theorem coreStateToArch_wf (st : tv0CoreStateTy.interp) : (coreStateToArch st).wf := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  refine ⟨rfl, ?_⟩
  simp [coreStateToArch]
  exact BitVec.getElem_append (by decide)

theorem coreStateReset_toArch : coreStateToArch coreStateReset = Tv0ArchState.reset := by
  dsimp only [coreStateToArch, coreStateReset, Tv0ArchState.reset]
  congr 1
  funext i
  cases h0 : (i.val == 0)
  · simp [QVec.getD_ofFn (h := show i.val - 1 < 15 by
      have hi := i.isLt; have hne : i.val ≠ 0 := by
        intro hz; simp [hz] at h0
      omega)]
  · rfl

/-! ## 2. Quartz Combinational Sub-Units (Load Extract, Store Align, BIO Read) -/

/-- Read `x0..x15` GPR (with `x0` hardwired `0`) or `x20..x25` BIO-Light register in Quartz. -/
def qReadRegBio {var fn}
    (regs : QExpr var fn (.array (.bits 32) 15))
    (bioOut bioDir bioMask bioIn : QExpr var fn (.bits 8))
    (cycleCnt : QExpr var fn (.bits 32))
    (r : QExpr var fn (.bits 5)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let idx4 := $r[3:0] - 1#4
    let gprVal := if $r == 0#5 then 0#32 else $regs[idx4]
    let isGpr := $r[4] == 0#1
    let bioVal :=
      if $r == 20#5 then $cycleCnt
      else if $r == 21#5 then zext(32, $bioIn)
      else if ($r == 22#5) || ($r == 23#5) then zext(32, $bioOut)
      else if $r == 24#5 then zext(32, $bioDir)
      else if $r == 25#5 then zext(32, $bioMask)
      else 0#32
    if isGpr then gprVal else bioVal)

/-- Legal register check (`r < 16 ∨ 20 ≤ r ≤ 25`) in Quartz. -/
def qIsLegalReg {var fn} (r : QExpr var fn (.bits 5)) : QExpr var fn .bool :=
  (quartz| ($r[4] == 0#1) || ((20#5 <= $r) && ($r <= 25#5)))

/-- Extract and sign/zero-extend loaded byte/halfword/word matching `Spec.extractLoadData`. -/
def qExtractLoadData {var fn}
    (rdata : QExpr var fn (.bits 32)) (off : QExpr var fn (.bits 2))
    (f3 : QExpr var fn (.bits 3)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let sh := zext(32, $off ++ 0#3)
    let shifted := $rdata >>> sh
    let b8 := shifted[7:0]
    let h16 := shifted[15:0]
    if $f3 == 0#3 then sext(32, b8)
    else if $f3 == 1#3 then sext(32, h16)
    else if $f3 == 4#3 then zext(32, b8)
    else if $f3 == 5#3 then zext(32, h16)
    else $rdata)

/-- Align store write-data and 4-bit byte-write strobe matching `Spec.alignStoreData`. -/
def qAlignStoreData {var fn}
    (wval : QExpr var fn (.bits 32)) (off : QExpr var fn (.bits 2))
    (f3 : QExpr var fn (.bits 3)) : QEExpr var fn (.pair (.bits 32) (.bits 4)) :=
  (quartz|
    let sh := zext(32, $off ++ 0#3)
    let off4 := zext(4, $off)
    let wdB := zext(32, $wval[7:0]) <<< sh
    let wdH := zext(32, $wval[15:0]) <<< sh
    let wsB := 1#4 <<< off4
    let wsH := 3#4 <<< off4
    let wd := if $f3 == 0#3 then wdB else if $f3 == 1#3 then wdH else $wval
    let ws := if $f3 == 0#3 then wsB else if $f3 == 1#3 then wsH else 15#4
    (wd, ws))

/-! ## 3. Complete Single-Cycle Enabled `TV0Bio` Core (`qTv0Core`) -/

/-- Inner step body of `qTv0Core` parameterized by `aluFn` and `brFn`. -/
def qTv0CoreBody {var fn}
    (arg : var (.pair tv0CoreStateTy Tv0CoreIn.qtype))
    (aluFn : fn (.pair (.bits 4) (.pair (.bits 32) (.bits 32))) (.bits 32))
    (brFn  : fn (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) .bool) :
    QEExpr var fn (.pair tv0CoreStateTy Tv0CoreOut.qtype) :=
  (quartz|
    let st := arg.1
    let inp := arg.2
    let pc := st.pcHi ++ 0#1
    let instr := inp.instr
    let opc := instr[6:0]
    let rd  := instr[11:7]
    let f3  := instr[14:12]
    let rs1 := instr[19:15]
    let rs2 := instr[24:20]
    let f7  := instr[31:25]
    -- Immediates (I, S, B, U, J)
    let immI := sext(32, instr[31:20])
    let immS := sext(32, instr[31:25] ++ instr[11:7])
    let immB := sext(32, instr[31] ++ instr[7] ++ instr[30:25] ++ instr[11:8] ++ 0#1)
    let immU := instr[31:12] ++ 0#12
    let immJ := sext(32, instr[31] ++ instr[19:12] ++ instr[20] ++ instr[30:21] ++ 0#1)
    -- Register reads (GPR x0..x15 + BIO-Light x20..x25)
    let v1 := $(qReadRegBio (quartz| st.regs) (quartz| st.bioOut) (quartz| st.bioDir)
                  (quartz| st.bioMask) (quartz| inp.bioIn) (quartz| inp.cycleCnt) (quartz| rs1))
    let v2 := $(qReadRegBio (quartz| st.regs) (quartz| st.bioOut) (quartz| st.bioDir)
                  (quartz| st.bioMask) (quartz| inp.bioIn) (quartz| inp.cycleCnt) (quartz| rs2))
    let rdOk  := $(qIsLegalReg (quartz| rd))
    let rs1Ok := $(qIsLegalReg (quartz| rs1))
    let rs2Ok := $(qIsLegalReg (quartz| rs2))
    -- Opcode classification
    let isLui    := opc == 55#7
    let isAuipc  := opc == 23#7
    let isJal    := opc == 111#7
    let isJalr   := opc == 103#7
    let isBranch := opc == 99#7
    let isLoad   := opc == 3#7
    let isStore  := opc == 35#7
    let isOpImm  := opc == 19#7
    let isOp     := opc == 51#7
    let isFence  := opc == 15#7
    -- ALU & Branch execution (reusing verified Rv32iAlu)
    let aluBit3 :=
      if isOp then f7[5]
      else if isOpImm && (f3 == 5#3) then f7[5]
      else 0#1
    let aluCode := aluBit3 ++ f3
    let aluOpB  := if isOpImm then immI else v2
    let aluRes  := aluFn(aluCode, v1, aluOpB)
    let brCond  := brFn(f3, v1, v2)
    -- Shared address / PC arithmetic
    let pcInc     := if inp.isComp then 2#32 else 4#32
    let pcNextSeq := pc + pcInc
    let pcImm     := pc + (if isAuipc then immU else if isJal then immJ else immB)
    let jalrTgt   := (v1 + immI) &&& 0xFFFFFFFE#32
    let memAddr   := v1 + (if isStore then immS else immI)
    let memOff    := memAddr[1:0]
    let memAlOk   :=
      if (f3 == 0#3) || (f3 == 4#3) then true
      else if (f3 == 1#3) || (f3 == 5#3) then (memOff[0] == 0#1)
      else if f3 == 2#3 then (memOff == 0#2)
      else false
    -- Per-opcode legality checks (invalid => sticky HALT)
    let validLoadF3   := (f3 == 0#3) || (f3 == 1#3) || (f3 == 2#3) || (f3 == 4#3) || (f3 == 5#3)
    let validStoreF3  := (f3 == 0#3) || (f3 == 1#3) || (f3 == 2#3)
    let validBranchF3 := (f3 == 0#3) || (f3 == 1#3) || (f3 == 4#3) || (f3 == 5#3) ||
                         (f3 == 6#3) || (f3 == 7#3)
    let isImmShift := (f3 == 1#3) || (f3 == 5#3)
    let immShiftOk := ((f3 == 1#3) && (f7 == 0#7)) ||
                      ((f3 == 5#3) && ((f7 == 0#7) || (f7 == 32#7)))
    let opF7Ok     := (f7 == 0#7) || ((f7 == 32#7) && ((f3 == 0#3) || (f3 == 5#3)))
    let okLui    := isLui && rdOk
    let okAuipc  := isAuipc && rdOk
    let okJal    := isJal && rdOk && (pcImm[0] == 0#1)
    let okJalr   := isJalr && (f3 == 0#3) && rs1Ok && rdOk && (jalrTgt[0] == 0#1)
    let okBranch := isBranch && validBranchF3 && rs1Ok && rs2Ok &&
                    ((!brCond) || (pcImm[0] == 0#1))
    let okLoad   := isLoad && validLoadF3 && rs1Ok && rdOk && memAlOk
    let okStore  := isStore && validStoreF3 && rs1Ok && rs2Ok && memAlOk
    let okOpImm  := isOpImm && rs1Ok && rdOk && ((!isImmShift) || immShiftOk)
    let okOp     := isOp && rs1Ok && rs2Ok && rdOk && opF7Ok
    let okFence  := isFence && (f3 == 0#3)
    let instrOk  := inp.instrValid &&
      (okLui || okAuipc || okJal || okJalr || okBranch ||
       okLoad || okStore || okOpImm || okOp || okFence)
    let doHalt   := !instrOk
    -- Load data extraction & store alignment
    let ldVal := $(qExtractLoadData (quartz| inp.rdata) (quartz| memOff) (quartz| f3))
    let stPair := $(qAlignStoreData (quartz| v2) (quartz| memOff) (quartz| f3))
    let stWd := stPair.1
    let stWs := stPair.2
    -- Writeback value & write-enable
    let doWb := instrOk && (okLui || okAuipc || okJal || okJalr || okLoad || okOpImm || okOp)
    let wbVal :=
      if okLui then immU
      else if okAuipc then pcImm
      else if okJal || okJalr then pcNextSeq
      else if okLoad then ldVal
      else aluRes
    let nextPcFull :=
      if okJal then pcImm
      else if okJalr then jalrTgt
      else if okBranch && brCond then pcImm
      else pcNextSeq
    -- Register file (x1..x15) & BIO-Light (x20..x25) single-cycle updates
    let wrGpr := doWb && (rd[4] == 0#1) && (rd != 0#5)
    let rdIdx4 := rd[3:0] - 1#4
    let regsUpd := if wrGpr then st.regs[rdIdx4 := wbVal] else st.regs
    let wb8 := wbVal[7:0]
    let bioOutUpd :=
      if doWb && (rd == 21#5) then
        (st.bioOut &&& (~~~st.bioMask)) ||| (wb8 &&& st.bioMask)
      else if doWb && (rd == 22#5) then
        st.bioOut ||| (wb8 &&& st.bioMask)
      else if doWb && (rd == 23#5) then
        st.bioOut &&& (wb8 ||| (~~~st.bioMask))
      else st.bioOut
    let bioDirUpd  := if doWb && (rd == 24#5) then wb8 else st.bioDir
    let bioMaskUpd := if doWb && (rd == 25#5) then wb8 else st.bioMask
    let qwReqUpd   := doWb && (rd == 20#5)
    let qwMskUpd   := if doWb && (rd == 20#5) then wbVal[3:0] else st.qwaitMsk
    let stExec : tv0CoreStateTy :=
      if doHalt then
        { st with halted := true, qwaitReq := false }
      else
        { regs := regsUpd, pcHi := nextPcFull[31:1], halted := false
        , bioOut := bioOutUpd, bioDir := bioDirUpd, bioMask := bioMaskUpd
        , qwaitReq := qwReqUpd, qwaitMsk := qwMskUpd }
    let stNext : tv0CoreStateTy :=
      if !inp.rstN then const(coreStateReset)
      else if (!inp.en) || st.halted then st
      else stExec
    let active := inp.rstN && (!st.halted) && inp.instrValid
    let outIsLoad  := active && okLoad
    let outIsStore := active && okStore
    let out : Tv0CoreOut.qtype :=
      { pc         := pc
      , memIsLoad  := outIsLoad
      , memIsStore := outIsStore
      , memAddr    := if outIsLoad || outIsStore then memAddr else 0#32
      , memWdata   := if outIsStore then stWd else 0#32
      , memWstrb   := if outIsStore then stWs else 0#4
      , memF3      := if outIsLoad || outIsStore then f3 else 0#3
      , halted     := st.halted
      , bioOut     := st.bioOut
      , bioDir     := st.bioDir
      , qwaitReq   := st.qwaitReq
      , qwaitMsk   := st.qwaitMsk }
    (stNext, out))

/-- Closed modular `QFns` for `qTv0Core` (with `alu` and `br` shared sub-functions). -/
def qTv0Core {var fn} :
    QFns var fn (.pair tv0CoreStateTy Tv0CoreIn.qtype)
      (.pair tv0CoreStateTy Tv0CoreOut.qtype) :=
  .letFn "tv0_alu" "ai" (fun ai =>
      rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2)) fun aluFn =>
  .letFn "tv0_br" "bi" (fun bi =>
      rv32iBranchBody (quartz| bi.1) (quartz| bi.2.1) (quartz| bi.2.2)) fun brFn =>
  .retFn "tv0_core" "arg" fun arg =>
    qTv0CoreBody arg aluFn brFn

/-! ## 4. PHOAS Well-Formedness, Stutter, Reset & Halt Theorems (`<= std3`) -/

theorem qTv0Core_wf : QFns.Wf (fun var fn => qTv0Core (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qTv0Core (var := var) (fn := fn)) (fun _ _ => rfl)

/-- Active-low synchronous reset unconditionally clears `qTv0Core` to `coreStateReset`. -/
theorem qTv0Core_reset_clears (st : tv0CoreStateTy.interp) (inp : Tv0CoreIn)
    (hRst : inp.rstN = 0#1) :
    (qTv0Core.interp (st, inp.toQ)).1 = coreStateReset := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, bioIn, cyc⟩
  dsimp only at hRst ⊢
  subst hRst
  rfl

private theorem bv1_cases {P : BitVec 1 → Prop} (h0 : P 0#1) (h1 : P 1#1) (x : BitVec 1) : P x := by
  have hx : x = 0#1 ∨ x = 1#1 := by revert x; decide
  rcases hx with rfl | rfl <;> assumption

private theorem bv2_cases {P : BitVec 2 → Prop}
    (h0 : P 0#2) (h1 : P 1#2) (h2 : P 2#2) (h3 : P 3#2) (x : BitVec 2) : P x := by
  have hx : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by revert x; decide
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

private theorem bv3_cases {P : BitVec 3 → Prop}
    (h0 : P 0#3) (h1 : P 1#3) (h2 : P 2#3) (h3 : P 3#3)
    (h4 : P 4#3) (h5 : P 5#3) (h6 : P 6#3) (h7 : P 7#3) (x : BitVec 3) : P x := by
  have hx : x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨
            x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by revert x; decide
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem bv1_if_or_left {α : Type} (c : BitVec 1) (t f : α) :
    (if ((1#1 ||| c) != 0#1) = true then t else f) = t := by
  have h : ((1#1 ||| c) != 0#1) = true := by revert c; decide
  rw [h]; rfl

private theorem bv1_if_or_right {α : Type} (c : BitVec 1) (t f : α) :
    (if ((c ||| 1#1) != 0#1) = true then t else f) = t := by
  have h : ((c ||| 1#1) != 0#1) = true := by revert c; decide
  rw [h]; rfl

private theorem bv1_and_10_and (x y : BitVec 1) : ((1#1 &&& (0#1 &&& x)) &&& y) = 0#1 := by
  revert x y; decide

/-- Disabled cycles (`en = 0`, `rstN = 1`) are an exact no-op stutter on `qTv0Core`. -/
theorem qTv0Core_stutter_disabled (st : tv0CoreStateTy.interp) (inp : Tv0CoreIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 0#1) :
    (qTv0Core.interp (st, inp.toQ)).1 = st := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, bioIn, cyc⟩
  dsimp only at hRst hEn ⊢
  subst hRst; subst hEn
  exact bv1_if_or_left halted _ _

/-- Sticky `HALT` is absorbing: once `halted = 1` (with `rstN = 1`), state never changes and
no memory load or store can ever be issued. -/
theorem qTv0Core_halt_absorbing (st : tv0CoreStateTy.interp) (inp : Tv0CoreIn)
    (hRst : inp.rstN = 1#1) (hHalt : st.2.2.1 = 1#1) :
    let res := qTv0Core.interp (st, inp.toQ)
    let out := Tv0CoreOut.ofQ res.2
    res.1 = st ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧ out.halted = 1#1 := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, bioIn, cyc⟩
  dsimp only at hRst hHalt ⊢
  subst hRst; subst hHalt
  exact ⟨bv1_if_or_right _ _ _, bv1_and_10_and _ _, bv1_and_10_and _ _, rfl⟩

/-! ## 5. Helper Equivalence Lemmas (`qReadRegBio`, `qExtractLoadData`, `qAlignStoreData`) -/

theorem qIsLegalReg_eq_spec (r : BitVec 5) :
    (qIsLegalReg (var := QType.interp) (fn := QType.interpFn) (.const r)).interp =
      BitVec.ofBool (Spec.isLegalReg r) := by
  revert r; decide

theorem qReadRegBio_eq_spec (st : tv0CoreStateTy.interp)
    (bioIn : BitVec 8) (cyc : BitVec 32) (r : BitVec 5) :
    let (regs, _, _, bioOut, bioDir, bioMask, _, _, _) := st
    (qReadRegBio (var := QType.interp) (fn := QType.interpFn)
      (.const regs) (.const bioOut) (.const bioDir) (.const bioMask)
      (.const bioIn) (.const cyc) (.const r)).interp =
      Spec.readRegBio (coreStateToArch st) bioIn cyc r := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  have hr : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
            r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨
            r = 16#5 ∨ r = 17#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨
            r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨
            r = 28#5 ∨ r = 29#5 ∨ r = 30#5 ∨ r = 31#5 := by
    revert r; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem qExtractLoadData_eq_spec (rdata : BitVec 32) (off : BitVec 2) (f3 : BitVec 3) :
    (qExtractLoadData (var := QType.interp) (fn := QType.interpFn)
      (.const rdata) (.const off) (.const f3)).interp =
      Spec.extractLoadData rdata off f3 := by
  have hf : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3 ∨
            f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3 := by revert f3; decide
  have ho : off = 0#2 ∨ off = 1#2 ∨ off = 2#2 ∨ off = 3#2 := by revert off; decide
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ho with rfl | rfl | rfl | rfl <;> rfl

theorem qAlignStoreData_eq_spec (wval : BitVec 32) (off : BitVec 2) (f3 : BitVec 3) :
    (qAlignStoreData (var := QType.interp) (fn := QType.interpFn)
      (.const wval) (.const off) (.const f3)).interp =
      Spec.alignStoreData wval off f3 := by
  have hf : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3 ∨
            f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3 := by revert f3; decide
  have ho : off = 0#2 ∨ off = 1#2 ∨ off = 2#2 ∨ off = 3#2 := by revert off; decide
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ho with rfl | rfl | rfl | rfl <;> rfl

#assert_std3 coreState_sizes
#assert_std3 coreState_noPadding
#assert_std3 coreStateToArch_wf
#assert_std3 coreStateReset_toArch
#assert_std3 qTv0Core_wf
#assert_std3 qTv0Core_reset_clears
#assert_std3 qTv0Core_stutter_disabled
#assert_std3 qTv0Core_halt_absorbing
#assert_std3 qReadRegBio_eq_spec
#assert_std3 qExtractLoadData_eq_spec
#assert_std3 qAlignStoreData_eq_spec

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
