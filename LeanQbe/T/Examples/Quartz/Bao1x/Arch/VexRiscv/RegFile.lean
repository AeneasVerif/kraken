/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv WriteBack Stage, Hazard Bypass & Architectural RegFile
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile`)

Pure architectural Quartz V2 RTL specification for the `1,063`-flop VexRiscv register file,
writeback bypass buffer, and boot `x0` clear flag (split cleanly out of `Pipeline.lean` per
Spec v2 §2, §4, §5):

- **State (`RegFileState`, `1,063` FF, `hasNoPadding = true`):**
  - `bootX0Clr` (`1` FF): owned here per Spec v2 §4 (`bootX0Clr' := rst`; clears `regFile[0] := 0`).
  - `wbBuf` (`38` FF): 1-cycle WriteBack hazard bypass buffer (`valid`, `address`, `data`).
  - `regFile` (`1,024` FF): `32 × 32`-bit architectural register file (`QVec (BitVec 32) 32`).
- **Wave-2 `wbStageComb` (`QEExpr`):**
  - Exact silicon writeback mux (`AES > MUL > Load/SC.W > ALU/Shift/CSR/DIV`, preserving the
    ungated `wbIsAes` mux per Spec v2 §5), plus `wbRedo`, `wbExc`, `wbStuck`, `wbFire`.
- **Wave-3/4 Unified `resolveOperand` (`QFns` / `QCombModule`):**
  - Combines RAW hazard detection + `regFile[rsAddr]` read + 4-tier age-ordered forwarding
    (`Ex > Mem > WB > wbBuf > RegFile`) in one reusable `QFns` module.
- **Wave-4 `regFileNext` (`QEExpr`, explicit top-level `rst : .bool`):**
  - Updates `bootX0Clr`, `wbBuf`, and `regFile` bit-for-bit with VexRiscv silicon.

Strictly RTL + `.Wf` proofs only (functional/invariant proofs live in
`LeanQbe.T.Examples.Quartz.Bao1x.Verify/`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

-- 1. Architectural State & Interface Types (`quartz_struct!`, camelCase)

quartz_struct! WbBypassBufRec where
  valid   : BitVec 1
  address : BitVec 5
  data    : BitVec 32

quartz_struct! RegFileStateRec where
  bootX0Clr : BitVec 1
  wbBuf     : WbBypassBufRec
  regFile   : QVec (BitVec 32) 32

quartz_struct! WbStageInRec where
  wbValid         : BitVec 1
  wbFunct3        : BitVec 3
  wbRfData        : BitVec 32
  wbIsAes         : BitVec 1
  wbAesCalc       : BitVec 32
  wbIsMul         : BitVec 1
  wbMulLow        : BitVec 52
  wbMulHh         : BitVec 32
  wbMemEn         : BitVec 1
  wbMemLrsc       : BitVec 1
  wbMemWr         : BitVec 1
  dcWbData        : BitVec 32
  dcWbExclOk      : BitVec 1
  dcRedo          : BitVec 1
  dcWbAccErr      : BitVec 1
  dcWbMmuExc      : BitVec 1
  dcWbUnalign     : BitVec 1
  wbIsDbusSharing : BitVec 1
  dcWbHalt        : BitVec 1
  wbRfWe          : BitVec 1

quartz_struct! WbStageOutRec where
  wbFinal : BitVec 32
  wbRedo  : BitVec 1
  wbExc   : BitVec 1
  wbStuck : BitVec 1
  wbFire  : BitVec 1

quartz_struct! BypassTapRec where
  valid      : BitVec 1
  rfWr       : BitVec 1
  bypassable : BitVec 1
  rd         : BitVec 5
  data       : BitVec 32

quartz_struct! WbTapRec where
  valid : BitVec 1
  rfWr  : BitVec 1
  rd    : BitVec 5
  data  : BitVec 32

quartz_struct! ResolveOperandInRec where
  state  : RegFileStateRec
  rsUse  : BitVec 1
  rsAddr : BitVec 5
  ex     : BypassTapRec
  mem    : BypassTapRec
  wb     : WbTapRec

quartz_struct! ResolveOperandOutRec where
  hazard : BitVec 1
  value  : BitVec 32

quartz_struct! RegFileNextInRec where
  rst     : BitVec 1
  wbRd    : BitVec 5
  wbFinal : BitVec 32
  wbFire  : BitVec 1

quartz_struct! RegFileStepInRec where
  rst  : BitVec 1
  wbRd : BitVec 5
  wb   : WbStageInRec

end

@[expose] public section

abbrev WbBypassBuf       : QType := WbBypassBufRec.qtype
abbrev RegFileState      : QType := RegFileStateRec.qtype
abbrev WbStageIn         : QType := WbStageInRec.qtype
abbrev WbStageOut        : QType := WbStageOutRec.qtype
abbrev BypassTap         : QType := BypassTapRec.qtype
abbrev WbTap             : QType := WbTapRec.qtype
abbrev ResolveOperandIn  : QType := ResolveOperandInRec.qtype
abbrev ResolveOperandOut : QType := ResolveOperandOutRec.qtype
abbrev RegFileNextIn     : QType := RegFileNextInRec.qtype
abbrev RegFileStepIn     : QType := RegFileStepInRec.qtype

-- 2. Wave-2 WriteBack Stage Combinational Kernel (`QEExpr`)

/-- WriteBack stage result selection and commit/exception/stall flags.
    Preserves silicon priority `AES > MUL > Load/SC.W > ALU/Shift/CSR/DIV`,
    including the ungated `wbIsAes` mux (Spec v2 §5). -/
def wbStageComb {var : QType → Type} {fn : QType → QType → Type}
    (inp : QExpr var fn WbStageIn) : QEExpr var fn WbStageOut :=
  (quartz|
    let i := $inp
    let f3Lo2  := (i.wbFunct3)[1:0]
    let isUns  := (i.wbFunct3)[2]
    let mulRes := if f3Lo2 == 0#2 then (i.wbMulLow)[31:0]
                  else (sext(32, (i.wbMulLow)[51:32]) + i.wbMulHh)
    let byte0  := $qMux4((i.wbRfData)[1:0], (i.dcWbData)[7:0], (i.dcWbData)[15:8],
                         (i.dcWbData)[23:16], (i.dcWbData)[31:24])
    let half0  := (if (i.wbRfData)[1] then (i.dcWbData)[31:24] else (i.dcWbData)[15:8]) ++ byte0
    let lbRes  := if isUns then zext(32, byte0) else sext(32, byte0)
    let lhRes  := if isUns then zext(32, half0) else sext(32, half0)
    let ldRes  := match f3Lo2 with
                  | 0#2 => lbRes
                  | 1#2 => lhRes
                  | _   => (i.dcWbData)[31:16] ++ half0
    let memRes := if i.wbMemLrsc && i.wbMemWr then zext(32, !i.dcWbExclOk) else ldRes
    let wbMemEn := i.wbValid && i.wbMemEn
    let wbFinal := if i.wbIsAes then i.wbAesCalc
                   else if i.wbValid && i.wbIsMul then mulRes
                   else if wbMemEn then memRes else i.wbRfData
    let wbRedo  := wbMemEn && i.dcRedo
    let wbExc   := wbMemEn && !i.dcRedo && (i.dcWbAccErr || i.dcWbMmuExc || i.dcWbUnalign)
    let wbStuck := i.dcWbHalt && (wbMemEn || i.wbIsDbusSharing)
    let wbFire  := i.wbRfWe && i.wbValid && !(wbRedo || wbStuck || wbExc)
    { wbFinal := wbFinal
    , wbRedo  := wbRedo
    , wbExc   := wbExc
    , wbStuck := wbStuck
    , wbFire  := wbFire : WbStageOut })

-- 3. Wave-3/4 Unified Operand Resolution (`QEExpr` + `QFns` / `QCombModule`)

/-- Unified RAW hazard check + `regFile[rsAddr]` read + 4-tier age-ordered forwarding
    (`Ex > Mem > WB > wbBuf > RegFile`). -/
def resolveOperandBody {var : QType → Type} {fn : QType → QType → Type}
    (inp : QExpr var fn ResolveOperandIn) : QEExpr var fn ResolveOperandOut :=
  (quartz|
    let i   := $inp
    let st  := i.state
    let buf := st.wbBuf
    let rf  := st.regFile
    let ex  := i.ex
    let mem := i.mem
    let wb  := i.wb
    let addr := i.rsAddr
    let exW  := ex.valid && ex.rfWr
    let memW := mem.valid && mem.rfWr
    let hazard := i.rsUse &&
      ((exW && !ex.bypassable && (ex.rd == addr)) ||
       (memW && !mem.bypassable && (mem.rd == addr)))
    let hitEx  := exW && ex.bypassable && (ex.rd == addr)
    let hitMem := memW && mem.bypassable && (mem.rd == addr)
    let hitWb  := wb.valid && wb.rfWr && (wb.rd == addr)
    let hitBuf := buf.valid && (buf.address == addr)
    let rfData := rf[addr]
    let value  := if hitEx then ex.data
                  else if hitMem then mem.data
                  else if hitWb then wb.data
                  else if hitBuf then buf.data
                  else rfData
    { hazard := hazard, value := value : ResolveOperandOut })

/-- Standalone unified RAW-hazard + RegFile-read + 4-tier forwarder (`QFns` / `QCombModule`). -/
def resolveOperand : QCombModule ResolveOperandIn ResolveOperandOut where
  name := "vex_resolve_operand"
  body := fun _ _ => (quartz|
    fn vex_resolve_operand(arg : ResolveOperandIn) : ResolveOperandOut :=
      $(resolveOperandBody (quartz| arg)))

-- 4. Wave-4 Pure Next-State Stepper (`QEExpr`, explicit top-level `rst : .bool`)

/-- Pure next-state stepper for `RegFileState` (`1,063` FF) with explicit top-level `rst`. -/
def regFileNext {var : QType → Type} {fn : QType → QType → Type}
    (rst : QExpr var fn .bool) (st : QExpr var fn RegFileState)
    (wbRd : QExpr var fn (.bits 5)) (wbFinal : QExpr var fn (.bits 32))
    (wbFire : QExpr var fn .bool) : QEExpr var fn RegFileState :=
  (quartz|
    let r    := $rst
    let s    := $st
    let rd   := $wbRd
    let dat  := $wbFinal
    let fire := $wbFire
    let rf     := s.regFile
    let clr    := s.bootX0Clr
    let wrAddr := if clr then 0#5 else rd
    let wrData := if clr then 0#32 else dat
    let rfUpd  := rf[wrAddr := wrData]
    let rfNext := if clr || fire then rfUpd else rf
    let bufNxt : WbBypassBuf := { valid := !r && fire, address := rd, data := dat }
    { bootX0Clr := r
    , wbBuf     := bufNxt
    , regFile   := rfNext : RegFileState })

-- 5. Standalone Module Wrappers (`QCombModule` / `QSeqModule`)

/-- Standalone WriteBack stage combinational unit (`QCombModule`). -/
def qWbStageComb : QCombModule WbStageIn WbStageOut :=
  mkCombE "vex_wb_stage_comb" fun inpVar => (quartz|
    let i : WbStageIn := $(.var inpVar)
    $wbStageComb(i))

/-- Standalone `1,063`-FF `RegFileState` next-state stepper (`QSeqModule`). -/
def qRegFileNext : QSeqModule RegFileNextIn RegFileState WbBypassBuf :=
  mkSeq "vex_regfile_next_1063" fun {_ _} => (quartz|
    fn vex_regfile_next_1063(arg) :=
      let (st, inp) := arg
      let nxt := $regFileNext(inp.rst, st, inp.wbRd, inp.wbFinal, inp.wbFire)
      (nxt, st.wbBuf))

/-- Standalone `1,063`-FF combined WriteBack + RegFile step (`QSeqModule`). -/
def qRegFileStep : QSeqModule RegFileStepIn RegFileState WbStageOut :=
  mkSeq "vex_regfile_step_1063" fun {_ _} => (quartz|
    fn vex_regfile_step_1063(arg) :=
      let (st, inp) := arg
      let wbo := $wbStageComb(inp.wb)
      let nxt := $regFileNext(inp.rst, st, inp.wbRd, wbo.wbFinal, wbo.wbFire)
      (nxt, wbo))

-- 6. Flop Accounting & Zero-Axiom `.Wf` Certificates (`<= std3`)

theorem regFileState_dims :
    RegFileState.size = 1063 ∧
    WbBypassBuf.size = 38 ∧
    RegFileState.hasNoPadding = true ∧
    WbBypassBuf.hasNoPadding = true := by decide

theorem wbStageComb_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {i1 i2 : _} (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (wbStageComb i1) (wbStageComb i2) := by
  unfold wbStageComb
  refine .letE _ hi fun _ _ => ?_
  quartz_wf_core

theorem resolveOperandBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {i1 i2 : _} (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (resolveOperandBody i1) (resolveOperandBody i2) := by
  unfold resolveOperandBody
  refine .letE _ hi fun _ _ => ?_
  quartz_wf_core

theorem regFileNext_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {r1 r2 s1 s2 rd1 rd2 d1 d2 f1 f2 : _}
    (hr : QExprRel Γv Γf r1 r2) (hs : QExprRel Γv Γf s1 s2)
    (hrd : QExprRel Γv Γf rd1 rd2) (hd : QExprRel Γv Γf d1 d2)
    (hf : QExprRel Γv Γf f1 f2) :
    QEExprRel Γv Γf (regFileNext r1 s1 rd1 d1 f1) (regFileNext r2 s2 rd2 d2 f2) := by
  unfold regFileNext
  refine .letE _ hr fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hrd.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hd.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hf.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h =>
      h)) fun _ _ => ?_
  quartz_wf_core

theorem qWbStageComb_wf : qWbStageComb.Wf := by
  dsimp only [QCombModule.Wf, qWbStageComb, mkCombE, wbStageComb]; quartz_wf

theorem resolveOperand_wf : resolveOperand.Wf := by
  dsimp only [QCombModule.Wf, resolveOperand, resolveOperandBody]; quartz_wf

theorem qRegFileNext_wf : qRegFileNext.Wf := by
  dsimp only [QSeqModule.Wf, qRegFileNext, mkSeq, regFileNext]; quartz_wf

theorem qRegFileStep_wf : qRegFileStep.Wf := by
  dsimp only [QSeqModule.Wf, qRegFileStep, mkSeq, wbStageComb, regFileNext]; quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
