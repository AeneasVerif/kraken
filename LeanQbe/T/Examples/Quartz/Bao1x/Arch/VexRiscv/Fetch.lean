/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Fetch, IBus-Response Classification & RVC Decompressor Frontend
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch`)

Pure architectural Quartz V2 RTL specification for the `120`-flop VexRiscv instruction-fetch
and RVC halfword-stitching frontend (split cleanly out of `Pipeline.lean` per Spec v2 §2):

- **State (`120` FF total, `hasNoPadding = true`):**
  - `FetchState` (`68` FF): `booted`, `inc`, `pcReg`, `s1InValid`, `s2Valid`, `s2Pc`.
  - `DecompState` (`52` FF): `decodePc`, `bufData`, `bufValid`, `bufValidLatch`,
    `throw2Latch`, `throw2Reg` (`injectInst` moves to `DebugAclkState` in Stage 3).
- **Wave-2 Combinational Kernels (`QEExpr`):**
  - `ibusRspClass`: exact priority `mmuRefilling > mmuException > cacheMiss > error > ok`.
  - `rvcStitcher`: bit-exact 16/32-bit RVC halfword stitching + debug instruction injection mux.
  - `nextPc`: exact priority `jumpPc > redoPc > pcStepped`.
- **Wave-4 Next-State Steppers (`QEExpr`, explicit top-level `rst : .bool`):**
  - `fetchNext` (`68` FF) and `decompNext` (`52` FF).

Strictly RTL + `.Wf` proofs only (functional/invariant proofs live in
`LeanQbe.T.Examples.Quartz.Bao1x.Verify/`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

-- 1. Architectural State & Interface Types (`quartz_struct!`, camelCase)

quartz_struct! FetchStateRec where
  booted    : BitVec 1
  inc       : BitVec 1
  pcReg     : BitVec 32
  s1InValid : BitVec 1
  s2Valid   : BitVec 1
  s2Pc      : BitVec 32

quartz_struct! DecompStateRec where
  decodePc      : BitVec 32
  bufData       : BitVec 16
  bufValid      : BitVec 1
  bufValidLatch : BitVec 1
  throw2Latch   : BitVec 1
  throw2Reg     : BitVec 1

quartz_struct! FetchDecompStateRec where
  fetch  : FetchStateRec
  decomp : DecompStateRec

quartz_struct! IbusRspInRec where
  s2Valid      : BitVec 1
  mmuRefilling : BitVec 1
  mmuException : BitVec 1
  cacheMiss    : BitVec 1
  error        : BitVec 1

quartz_struct! IbusRspOutRec where
  s2Halt        : BitVec 1
  redoFetch     : BitVec 1
  ibusExc       : BitVec 1
  decompInValid : BitVec 1

quartz_struct! RvcStitchOutRec where
  decompOutValid : BitVec 1
  throw2         : BitVec 1
  bufFill        : BitVec 1
  nextThrow2     : BitVec 1
  injectedDecode : BitVec 1
  decodeIsValid  : BitVec 1
  decodeIsRvc    : BitVec 1
  decodeInst     : BitVec 32

quartz_struct! NextPcInRec where
  pcReg     : BitVec 32
  inc       : BitVec 1
  s2Pc      : BitVec 32
  throw2Reg : BitVec 1
  redoFetch : BitVec 1
  jumpValid : BitVec 1
  jumpPc    : BitVec 32

quartz_struct! FetchStepInRec where
  icPrefetchHalt : BitVec 1
  throw2Reg      : BitVec 1
  decIsStuck     : BitVec 1
  decFlushNext   : BitVec 1
  nextThrow2     : BitVec 1
  s2Halt         : BitVec 1
  mmuIbusBusy    : BitVec 1
  fetcherHalt    : BitVec 1
  ibusFlush      : BitVec 1
  redoFetch      : BitVec 1
  jumpValid      : BitVec 1
  jumpPc         : BitVec 32

quartz_struct! DecompStepInRec where
  icData         : BitVec 32
  decIsStuck     : BitVec 1
  decRemoveIt    : BitVec 1
  decFlushNext   : BitVec 1
  decIsFiring    : BitVec 1
  jumpValid      : BitVec 1
  jumpPc         : BitVec 32
  decompInValid  : BitVec 1
  decompOutValid : BitVec 1
  throw2         : BitVec 1
  bufFill        : BitVec 1
  nextThrow2     : BitVec 1
  injectedDecode : BitVec 1
  decodeIsRvc    : BitVec 1

quartz_struct! FetchModInRec where
  rst      : BitVec 1
  resetVec : BitVec 32
  step     : FetchStepInRec

quartz_struct! DecompModInRec where
  rst      : BitVec 1
  resetVec : BitVec 32
  step     : DecompStepInRec

end

@[expose] public section

abbrev FetchState       : QType := FetchStateRec.qtype
abbrev DecompState      : QType := DecompStateRec.qtype
abbrev FetchDecompState : QType := FetchDecompStateRec.qtype
abbrev IbusRspIn        : QType := IbusRspInRec.qtype
abbrev IbusRspOut       : QType := IbusRspOutRec.qtype
abbrev RvcStitchOut     : QType := RvcStitchOutRec.qtype
abbrev NextPcIn         : QType := NextPcInRec.qtype
abbrev FetchStepIn      : QType := FetchStepInRec.qtype
abbrev DecompStepIn     : QType := DecompStepInRec.qtype
abbrev FetchModIn       : QType := FetchModInRec.qtype
abbrev DecompModIn      : QType := DecompModInRec.qtype

-- 2. Wave-2 Combinational Kernels (`QEExpr`)

/-- Classify an instruction-cache response with exact silicon priority
    `mmuRefilling > mmuException > cacheMiss > error > ok`. -/
def ibusRspClass {var : QType → Type} {fn : QType → QType → Type}
    (s2Valid mmuRefilling mmuException cacheMiss error : QExpr var fn .bool) :
    QEExpr var fn IbusRspOut :=
  (quartz|
    let s2v := $s2Valid
    let ref := $mmuRefilling
    let mmu := $mmuException
    let mis := $cacheMiss
    let err := $error
    let s2Halt    := s2v && (ref || mmu || mis || err)
    let redoFetch := s2v && (ref || (!mmu && mis))
    let ibusExc   := s2v && !ref && (mmu || (!mis && err))
    let decompIn  := s2v && !s2Halt
    { s2Halt        := s2Halt
    , redoFetch     := redoFetch
    , ibusExc       := ibusExc
    , decompInValid := decompIn : IbusRspOut })

/-- RVC 16/32-bit halfword stitcher and debug instruction-injection mux
    (bit-exact with VexRiscv `IBusCachedPlugin` + `Decompressor` + `DebugPlugin`). -/
def rvcStitcher {var : QType → Type} {fn : QType → QType → Type}
    (rvcFn : fn (.bits 16) (.bits 32))
    (decomp : QExpr var fn DecompState)
    (s2PcB1 decompInValid : QExpr var fn .bool)
    (rspInst : QExpr var fn (.bits 32))
    (injectFsm : QExpr var fn (.bits 3))
    (injectInst : QExpr var fn (.bits 32))
    (stepInhibit : QExpr var fn .bool) : QEExpr var fn RvcStitchOut :=
  (quartz|
    let dec     := $decomp
    let pcB1    := $s2PcB1
    let dInV    := $decompInValid
    let inst    := $rspInst
    let injFsm  := $injectFsm
    let injInst := $injectInst
    let stInh   := $stepInhibit
    let isLowRvc  := inst[1:0] != 3#2
    let isHighRvc := inst[17:16] != 3#2
    let throw2    := dec.throw2Reg || pcB1
    let unaligned := throw2 || dec.bufValid
    let injDec    := injFsm != 0#3
    let useBuf    := if dInV then dec.bufValid else dec.bufValidLatch
    let useThrow2 := if dInV then throw2 else dec.throw2Latch
    let raw32     := if useBuf then inst[15:0] ++ dec.bufData
                     else inst[31:16] ++ (if useThrow2 then inst[31:16] else inst[15:0])
    let isRvc     := raw32[1:0] != 3#2
    let exp32     := $rvcFn(raw32[15:0])
    let decInst   := if injDec then injInst else (if isRvc then exp32 else raw32)
    let outValid  := dInV && !(throw2 && !dec.bufValid && !isHighRvc)
    let bufFill   := (!unaligned && isLowRvc && !isHighRvc)
                  || (dec.bufValid && !isHighRvc)
                  || (throw2 && !isRvc && !isHighRvc)
    let nxtThrow2 := (!unaligned && isLowRvc && isHighRvc)
                  || (dec.bufValid && isHighRvc)
    let decValid  := !stInh && ((injFsm == 2#3) || (injFsm == 3#3) || outValid)
    { decompOutValid := outValid
    , throw2         := throw2
    , bufFill        := bufFill
    , nextThrow2     := nxtThrow2
    , injectedDecode := injDec
    , decodeIsValid  := decValid
    , decodeIsRvc    := isRvc
    , decodeInst     := decInst : RvcStitchOut })

/-- Compute next fetch PC with exact silicon priority `jumpPc > redoPc > pcStepped`. -/
def nextPc {var : QType → Type} {fn : QType → QType → Type}
    (pcReg : QExpr var fn (.bits 32)) (inc : QExpr var fn .bool)
    (s2Pc : QExpr var fn (.bits 32)) (throw2Reg : QExpr var fn .bool)
    (redoFetch jumpValid : QExpr var fn .bool)
    (jumpPc : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let pc   := $pcReg
    let incF := $inc
    let s2   := $s2Pc
    let t2   := $throw2Reg
    let redo := $redoFetch
    let jmpV := $jumpValid
    let jmpP := $jumpPc
    let pcIncAdd  := pc + (0#29 ++ incF ++ 0b00#2)
    let pcStepped := if incF then (pcIncAdd[31:2] ++ false ++ pcIncAdd[0]) else pcIncAdd
    let redoPc    := s2[31:2] ++ (s2[1] || t2) ++ s2[0]
    if jmpV then jmpP else if redo then redoPc else pcStepped)

-- 3. Wave-4 Pure Next-State Steppers (`QEExpr`, explicit top-level `rst : .bool`)

/-- Pure next-state stepper for `FetchState` (`68` FF) with explicit top-level `rst`. -/
def fetchNext {var : QType → Type} {fn : QType → QType → Type}
    (rst : QExpr var fn .bool) (resetVec : QExpr var fn (.bits 32))
    (st : QExpr var fn FetchState) (inp : QExpr var fn FetchStepIn) :
    QEExpr var fn FetchState :=
  (quartz|
    let r   := $rst
    let rvc := $resetVec
    let f   := $st
    let i   := $inp
    let s1OutRdy    :=
      !i.decIsStuck && ((!f.s2Valid) || i.decFlushNext || !i.nextThrow2) && !i.s2Halt
    let s1InRdy     := s1OutRdy && !i.mmuIbusBusy
    let fetchOutRdy := s1InRdy && !i.icPrefetchHalt
    let fetchOutVal := !i.fetcherHalt && f.booted
    let corr        := i.redoFetch || i.jumpValid
    let pcSel       := $nextPc(f.pcReg, f.inc, f.s2Pc, i.throw2Reg, i.redoFetch, i.jumpValid,
      i.jumpPc)
    let nxtInc      := if r || (!fetchOutVal && fetchOutRdy) then false
                       else if fetchOutVal && fetchOutRdy then true
                       else if corr || s1InRdy then false else f.inc
    let pcEn        := f.booted && (fetchOutRdy || corr || s1InRdy)
    { booted    := !r
    , inc       := nxtInc
    , pcReg     := if r then rvc else if pcEn then (pcSel[31:1] ++ false) else f.pcReg
    , s1InValid := if r then false
                   else if s1InRdy then (fetchOutVal && !i.icPrefetchHalt)
                   else !i.ibusFlush && f.s1InValid
    , s2Valid   := if r then false
                   else if s1OutRdy then (f.s1InValid && !i.mmuIbusBusy && !i.ibusFlush)
                   else !i.ibusFlush && f.s2Valid
    , s2Pc      := if s1OutRdy then f.pcReg else f.s2Pc : FetchState })

/-- Pure next-state stepper for `DecompState` (`52` FF) with explicit top-level `rst`. -/
def decompNext {var : QType → Type} {fn : QType → QType → Type}
    (rst : QExpr var fn .bool) (resetVec : QExpr var fn (.bits 32))
    (st : QExpr var fn DecompState) (inp : QExpr var fn DecompStepIn) :
    QEExpr var fn DecompState :=
  (quartz|
    let r   := $rst
    let rvc := $resetVec
    let s   := $st
    let i   := $inp
    let outRdy       := !i.decIsStuck
    let clrDecomp    := r || i.decRemoveIt || (i.decFlushNext && outRdy)
    let inFireOutRdy := outRdy && i.decompInValid
    let pcStep       := if i.decodeIsRvc then 2#32 else 4#32
    let nxtDecodePc  := if r then rvc
                        else if i.jumpValid && (outRdy || i.decRemoveIt) then i.jumpPc
                        else if i.decIsFiring && !i.injectedDecode then (s.decodePc + pcStep)
                        else s.decodePc
    let icHi         := (i.icData)[31:16]
    { decodePc      := nxtDecodePc
    , bufData       := if inFireOutRdy then icHi else s.bufData
    , bufValid      := if clrDecomp then false else if inFireOutRdy then i.bufFill else s.bufValid
    , bufValidLatch := if i.decompInValid then s.bufValid else s.bufValidLatch
    , throw2Latch   := if i.decompInValid then i.throw2 else s.throw2Latch
    , throw2Reg     := if clrDecomp then false
                       else if i.decompOutValid && outRdy then i.nextThrow2 else s.throw2Reg
    : DecompState })

-- 4. Standalone Module Wrappers (`QCombModule` / `QSeqModule`)

/-- Standalone IBus response classifier (`QCombModule`). -/
def qIbusRspClass : QCombModule IbusRspIn IbusRspOut :=
  mkCombE "vex_ibus_rsp_class" fun inpVar => (quartz|
    let i : IbusRspIn := $(.var inpVar)
    $ibusRspClass(i.s2Valid, i.mmuRefilling, i.mmuException, i.cacheMiss, i.error))

/-- Standalone next-PC selector (`QCombModule`). -/
def qNextPc : QCombModule NextPcIn (.bits 32) :=
  mkCombE "vex_next_pc" fun inpVar => (quartz|
    let i : NextPcIn := $(.var inpVar)
    $nextPc(i.pcReg, i.inc, i.s2Pc, i.throw2Reg, i.redoFetch, i.jumpValid, i.jumpPc))

/-- Standalone `68`-FF `FetchState` stepper (`QSeqModule`). -/
def qFetchStep : QSeqModule FetchModIn FetchState FetchState :=
  mkSeq "vex_fetch_68" fun {_ _} => (quartz|
    fn vex_fetch_68(arg) :=
      let (st, inp) := arg
      let nxt := $fetchNext(inp.rst, inp.resetVec, st, inp.step)
      (nxt, st))

/-- Standalone `52`-FF `DecompState` stepper (`QSeqModule`). -/
def qDecompStep : QSeqModule DecompModIn DecompState DecompState :=
  mkSeq "vex_decomp_52" fun {_ _} => (quartz|
    fn vex_decomp_52(arg) :=
      let (st, inp) := arg
      let nxt := $decompNext(inp.rst, inp.resetVec, st, inp.step)
      (nxt, st))

-- 5. Flop Accounting & Zero-Axiom `.Wf` Certificates (`<= std3`)

theorem fetchState_dims :
    FetchState.size = 68 ∧
    DecompState.size = 52 ∧
    FetchDecompState.size = 120 ∧
    FetchState.hasNoPadding = true ∧
    DecompState.hasNoPadding = true ∧
    FetchDecompState.hasNoPadding = true := by decide

theorem qIbusRspClass_wf : qIbusRspClass.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem qNextPc_wf : qNextPc.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem qFetchStep_wf : qFetchStep.Wf := QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qDecompStep_wf : qDecompStep.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
