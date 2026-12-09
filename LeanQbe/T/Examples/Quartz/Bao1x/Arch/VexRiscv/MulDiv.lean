/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv RV32M `MulPlugin` & `DivPlugin` V2
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv`)

Clean 3-tier (`QExpr` / `QEExpr` / `QFns`) Quartz V2 staging module owning **exact `352` FF**:
- `DivRegsState` (`136` FF): `rs2` (`32`), `rs1` (`32`), `divResult` (`32`), `needRevert` (`1`),
  `divDone` (`1`), `counter` (`6`), `accumulator` (`32`).
- `MulStage1State` (`132` FF): `mulHH` (`32`), `mulHL` (`34`), `mulLH` (`34`), `mulLL` (`32`).
- `MulWbState` (`84` FF): `mulLow` (`52`) + `mulHH` (`32`).

Preserves EVERY Spec §5 CEC guardrail:
1. The **4 explicit `16×16` partial-product lanes (`mulLaneLL`, `mulLaneLH`, `mulLaneHL`,
`mulLaneHH`)**
   remain cleanly separated in `mulStage1Next` so `cec_hyb_cli --art-cut` stays ~2 s.
2. `div` keeps the `counter == 33 → 0` wrap and ungated `cntAt32` set of `divDone`.

Strictly RTL + `.Wf` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, `352` FF Exact) -/

public section

-- Iterative restoring divider owned registers (`136` FF exact).
quartz_struct! DivRegsState where
  rs2         : BitVec 32
  rs1         : BitVec 32
  divResult   : BitVec 32
  needRevert  : BitVec 1
  divDone     : BitVec 1
  counter     : BitVec 6
  accumulator : BitVec 32

-- Stage-1 Karatsuba partial-product register bank (`132` FF exact).
quartz_struct! MulStage1State where
  mulHH : BitVec 32
  mulHL : BitVec 34
  mulLH : BitVec 34
  mulLL : BitVec 32

-- Stage-2→WriteBack Karatsuba accumulator register bank (`84` FF exact).
quartz_struct! MulWbState where
  mulLow : BitVec 52
  mulHH  : BitVec 32

-- Unified `MulDiv` owned state (`136 + 132 + 84 = 352` FF exact).
quartz_struct! MulDivState where
  div       : DivRegsState
  mulStage1 : MulStage1State
  mulWb     : MulWbState

-- Divider sign-normalization bundle produced by `divSigns`.
quartz_struct! DivSignsOut where
  rs1Abs        : BitVec 32
  rs2Abs        : BitVec 32
  needRevLaunch : BitVec 1

-- Divider control phase flags produced by `divPhase`.
quartz_struct! DivPhaseOut where
  iterating : BitVec 1
  launch    : BitVec 1
  cntAt32   : BitVec 1

-- `DivRegs` step input bundle (explicit top-level `rst`).
quartz_struct! DivRegsIn where
  rst         : BitVec 1
  wbStuck     : BitVec 1
  memValid    : BitVec 1
  memIsDiv    : BitVec 1
  memInst13   : BitVec 1
  exIsDiv     : BitVec 1
  exInst13    : BitVec 1
  exRs1Signed : BitVec 1
  exRs2Signed : BitVec 1
  exRs1       : BitVec 32
  exRs2       : BitVec 32

-- `DivRegs` output bundle.
quartz_struct! DivRegsOut where
  divResult : BitVec 32
  divDone   : BitVec 1

-- Unified `MulDiv` input bundle (explicit top-level `rst`).
quartz_struct! MulDivIn where
  div      : DivRegsIn
  memStuck : BitVec 1
  exMulOp  : MulOp
  wbMulOp  : MulOp

-- Unified `MulDiv` output bundle.
quartz_struct! MulDivOut where
  divResult : BitVec 32
  divDone   : BitVec 1
  mulResult : BitVec 32

quartz_struct! MulWbResultIn where
  op     : MulOp
  mulLow : BitVec 52
  mulHH  : BitVec 32

end

@[expose] public section

/-! ## 2. Tier-1 Leaf Combinators (`QExpr`): 4 Explicit `16×16` Partial-Product Lanes -/

section MulLanes
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Operand-A signedness from `MulOp` (`mulh` / `mulhsu` → signed). -/
@[reducible] def mulSignA (op : QExpr var fn MulOp.qtype) : QExpr var fn .bool :=
  (quartz| match $op with | MulOp.mulh | MulOp.mulhsu => true | _ => false)

/-- Operand-B signedness from `MulOp` (`mulh` → signed). -/
@[reducible] def mulSignB (op : QExpr var fn MulOp.qtype) : QExpr var fn .bool :=
  (quartz| match $op with | MulOp.mulh => true | _ => false)

/-- 17-bit conditionally sign-extended upper halfword `{sgn && hi16[15], hi16}`. -/
@[reducible] def mulExt17 (sgn : QExpr var fn .bool) (hi16 : QExpr var fn (.bits 16)) :
    QExpr var fn (.bits 17) :=
  (quartz| ($sgn && $hi16[15]) ++ $hi16)

/-- Explicit 16×16 unsigned low×low partial-product lane (`32` bits). -/
@[reducible] def mulLaneLL (aLo bLo : QExpr var fn (.bits 16)) : QExpr var fn (.bits 32) :=
  (quartz| mul(32, $aLo, $bLo))

/-- Explicit 16×17 unsigned×signed low×high partial-product lane (`34` bits). -/
@[reducible] def mulLaneLH (aLo : QExpr var fn (.bits 16)) (b17 : QExpr var fn (.bits 17)) :
    QExpr var fn (.bits 34) :=
  (quartz| mul(34, zext(34, $aLo), sext(34, $b17)))

/-- Explicit 17×16 signed×unsigned high×low partial-product lane (`34` bits). -/
@[reducible] def mulLaneHL (a17 : QExpr var fn (.bits 17)) (bLo : QExpr var fn (.bits 16)) :
    QExpr var fn (.bits 34) :=
  (quartz| mul(34, sext(34, $a17), zext(34, $bLo)))

/-- Explicit 17×17 signed×signed high×high partial-product lane (`32` bits). -/
@[reducible] def mulLaneHH (a17 b17 : QExpr var fn (.bits 17)) : QExpr var fn (.bits 32) :=
  (quartz| mul(32, sext(32, $a17), sext(32, $b17)))

/-- Stage-2 52-bit Karatsuba low accumulation: `zext52(ll) + sext52(lh << 16) + sext52(hl << 16)`.
-/
@[reducible] def mulLowAdd (p : QExpr var fn MulStage1State.qtype) : QExpr var fn (.bits 52) :=
  (quartz| zext(52, ($p).mulLL) + sext(52, ($p).mulLH ++ 0#16) + sext(52, ($p).mulHL ++ 0#16))

end MulLanes

/-! ## 3. Tier-2 Kernels (`QEExpr`): Multiplier Stages & Decomposed Divider -/

/-- Stage-1 multiplier next-state preserving all 4 explicit `16×16` partial-product lanes. -/
def mulStage1Next {var fn}
    (memStuck : QExpr var fn .bool) (op : QExpr var fn MulOp.qtype)
    (rs1 rs2 : QExpr var fn (.bits 32)) (cur : QExpr var fn MulStage1State.qtype) :
    QEExpr var fn MulStage1State.qtype :=
  (quartz|
    let r1  := $rs1; let r2 := $rs2
    let aLo := r1[15:0]; let bLo := r2[15:0]
    let sA  := $mulSignA($op)
    let sB  := $mulSignB($op)
    let a17 := $mulExt17(sA, r1[31:16])
    let b17 := $mulExt17(sB, r2[31:16])
    let nxt : MulStage1State.qtype := {
      mulHH := $mulLaneHH(a17, b17),
      mulHL := $mulLaneHL(a17, bLo),
      mulLH := $mulLaneLH(aLo, b17),
      mulLL := $mulLaneLL(aLo, bLo)
    }
    if !$memStuck then nxt else $cur)

/-- Stage-2 multiplier next-state (`!wbStuck`-gated `mulLow` + `mulHH`). -/
def mulStage2Next {var fn}
    (wbStuck : QExpr var fn .bool)
    (s1 : QExpr var fn MulStage1State.qtype) (cur : QExpr var fn MulWbState.qtype) :
    QEExpr var fn MulWbState.qtype :=
  (quartz|
    let s1 := $s1
    let nxt : MulWbState.qtype := { mulLow := $mulLowAdd(s1), mulHH := s1.mulHH }
    if !$wbStuck then nxt else $cur)

/-- Stage-3 WriteBack 64-bit completion selecting low (`mul`) or high (`mulh*`). -/
def mulWbResultCore {var fn} (op : QExpr var fn MulOp.qtype)
    (mulLow : QExpr var fn (.bits 52)) (mulHH : QExpr var fn (.bits 32)) :
    QEExpr var fn (.bits 32) :=
  (quartz|
    let full64 := sext(64, $mulLow) + ($mulHH ++ 0#32)
    match $op with
    | MulOp.mul => full64[31:0]
    | _         => full64[63:32])

/-- Divider launch sign normalization (`rs1Abs`, `rs2Abs`, `needRevLaunch`). -/
def divSigns {var fn} (inp : QExpr var fn DivRegsIn.qtype) : QEExpr var fn DivSignsOut.qtype :=
  (quartz|
    let inp := $inp
    let rs1Neg    := inp.exIsDiv && inp.exRs1[31] && inp.exRs1Signed
    let rs2Neg    := inp.exRs2[31] && inp.exRs2Signed
    let rs1Abs    := if rs1Neg then -inp.exRs1 else inp.exRs1
    let rs2Abs    := if rs2Neg then -inp.exRs2 else inp.exRs2
    let divZeroOk := !(inp.exRs2 == 0#32 && inp.exRs2Signed && !inp.exInst13)
    let needRev   := (rs1Neg ^^^ (rs2Neg && !inp.exInst13)) && divZeroOk
    { rs1Abs := rs1Abs, rs2Abs := rs2Abs, needRevLaunch := needRev : DivSignsOut.qtype })

/-- Divider control phase flags (`iterating`, `launch`, `cntAt32`). -/
def divPhase {var fn} (st : QExpr var fn DivRegsState.qtype) (inp : QExpr var fn DivRegsIn.qtype) :
    QEExpr var fn DivPhaseOut.qtype :=
  (quartz|
    let st := $st; let inp := $inp
    let iterating := inp.memValid && inp.memIsDiv && !st.divDone
    let launch    := !(inp.wbStuck || iterating)
    let cntAt32   := st.counter == 32#6
    { iterating := iterating, launch := launch, cntAt32 := cntAt32 : DivPhaseOut.qtype })

/-- 1-bit restoring unsigned division iteration returning `(nextAcc, quotBit)`. -/
def divStep {var fn} (rs2 acc : QExpr var fn (.bits 32)) (rs1Msb : QExpr var fn .bool) :
    QEExpr var fn (.pair (.bits 32) .bool) :=
  (quartz|
    let remSh  := $acc ++ $rs1Msb
    let diff   := remSh - zext(33, $rs2)
    let borrow := diff[32]
    let nextAcc := if borrow then remSh[31:0] else diff[31:0]
    (nextAcc, !borrow))

/-- Restoring division signed post-processor (`isRem ? rem : quot`, two's-complement if `needRev`).
-/
def divPost {var fn} (needRev isRem : QExpr var fn .bool)
    (rem quot : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let mag := if $isRem then $rem else $quot
    if $needRev then ~~~mag + 1#32 else mag)

/-- Iterative divider owned-register step (`136` FF, explicit `rst`).
Preserves Spec §5 `counter == 33 → 0` wrap and ungated `cntAt32` set of `divDone`. -/
def stepDivRegs {var fn}
    (st : QExpr var fn DivRegsState.qtype) (inp : QExpr var fn DivRegsIn.qtype) :
    QEExpr var fn (.pair DivRegsState.qtype DivRegsOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let ph := $(divPhase (quartz| st) (quartz| inp))
    let sg := $(divSigns (quartz| inp))
    let (accStep, qBit) := $(divStep (quartz| st.rs2) (quartz| st.accumulator) (quartz| st.rs1[31]))
    let postRes :=
      $(divPost (quartz| st.needRevert) (quartz| inp.memInst13) (quartz| st.accumulator) (quartz|
        st.rs1))
    let cntInc  := if st.counter == 33#6 then 0#6 else st.counter + 1#6
    let st' : DivRegsState.qtype := {
      rs2         := if ph.launch then sg.rs2Abs else st.rs2,
      rs1         :=
        if ph.launch then sg.rs1Abs else if ph.iterating then st.rs1[30:0] ++ qBit else st.rs1,
      divResult   := if ph.iterating && ph.cntAt32 then postRes else st.divResult,
      needRevert  := if ph.launch then sg.needRevLaunch else st.needRevert,
      divDone     := if ph.launch then false else if ph.cntAt32 then true else st.divDone,
      counter     :=
        if inp.rst || ph.launch then 0#6 else if ph.iterating then cntInc else st.counter,
      accumulator := if ph.launch then 0#32 else if ph.iterating then accStep else st.accumulator
    }
    let out : DivRegsOut.qtype := { divResult := st.divResult, divDone := st.divDone }
    (st', out))

/-- Unified `MulDiv` step (`352` FF exact). -/
def stepMulDiv {var fn}
    (st : QExpr var fn MulDivState.qtype) (inp : QExpr var fn MulDivIn.qtype) :
    QEExpr var fn (.pair MulDivState.qtype MulDivOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp; let dIn := inp.div
    let (div', divOut) := $(stepDivRegs (quartz| st.div) (quartz| dIn))
    let m1' := $(mulStage1Next (quartz| inp.memStuck) (quartz| inp.exMulOp)
                  (quartz| dIn.exRs1) (quartz| dIn.exRs2) (quartz| st.mulStage1))
    let mWb' := $(mulStage2Next (quartz| dIn.wbStuck) (quartz| st.mulStage1) (quartz| st.mulWb))
    let mulRes :=
      $(mulWbResultCore (quartz| inp.wbMulOp) (quartz| st.mulWb.mulLow) (quartz| st.mulWb.mulHH))
    let st' : MulDivState.qtype := { div := div', mulStage1 := m1', mulWb := mWb' }
    let out : MulDivOut.qtype := {
      divResult := divOut.divResult, divDone := divOut.divDone, mulResult := mulRes
    }
    (st', out))

/-! ## 4. Tier-3 `QCombModule`/`QSeqModule` Exports & `.Wf` Proofs (`<= std3`) -/

def qMulWbResult : QCombModule MulWbResultIn.qtype (.bits 32) :=
  mkCombE "mul_wb_result" fun x =>
    mulWbResultCore (quartz| x.op) (quartz| x.mulLow) (quartz| x.mulHH)

def qDivRegs : QSeqModule DivRegsIn.qtype DivRegsState.qtype DivRegsOut.qtype :=
  mkSeq "div_regs" (quartz|
    fn step_div_regs (arg : .pair DivRegsState.qtype DivRegsIn.qtype) :
        .pair DivRegsState.qtype DivRegsOut.qtype :=
      $(stepDivRegs (quartz| arg.1) (quartz| arg.2)))

def qMulDiv : QSeqModule MulDivIn.qtype MulDivState.qtype MulDivOut.qtype :=
  mkSeq "mul_div" (quartz|
    fn step_mul_div (arg : .pair MulDivState.qtype MulDivIn.qtype) :
        .pair MulDivState.qtype MulDivOut.qtype :=
      $(stepMulDiv (quartz| arg.1) (quartz| arg.2)))

theorem mulDiv_layout_checks :
    DivRegsState.qtype.size = 136 ∧
    MulStage1State.qtype.size = 132 ∧
    MulWbState.qtype.size = 84 ∧
    MulDivState.qtype.size = 352 ∧
    MulDivState.qtype.hasNoPadding = true := by
  decide

theorem qMulWbResult_wf : qMulWbResult.Wf := by
  dsimp only [QCombModule.Wf, qMulWbResult, mkCombE, mulWbResultCore]
  quartz_wf

theorem qDivRegs_wf : qDivRegs.Wf := by
  dsimp only [QSeqModule.Wf, qDivRegs, mkSeq, stepDivRegs, divPhase, divSigns, divStep, divPost]
  quartz_wf

theorem qMulDiv_wf : qMulDiv.Wf := by
  dsimp only [QSeqModule.Wf, qMulDiv, mkSeq, stepMulDiv, stepDivRegs,
    divPhase, divSigns, divStep, divPost, mulStage1Next, mulStage2Next, mulWbResultCore]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
