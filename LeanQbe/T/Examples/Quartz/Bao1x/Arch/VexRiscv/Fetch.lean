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
set_option maxRecDepth 200000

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

theorem ibusRspClass_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {v1 v2 r1 r2 m1 m2 c1 c2 e1 e2 : _}
    (hv : QExprRel Γv Γf v1 v2) (hr : QExprRel Γv Γf r1 r2)
    (hm : QExprRel Γv Γf m1 m2) (hc : QExprRel Γv Γf c1 c2)
    (he : QExprRel Γv Γf e1 e2) :
    QEExprRel Γv Γf (ibusRspClass v1 r1 m1 c1 e1) (ibusRspClass v2 r2 m2 c2 e2) := by
  unfold ibusRspClass
  refine .letE _ hv fun _ _ =>
    .letE _ (hr.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hm.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hc.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (he.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h =>
      h)) fun _ _ => ?_
  quartz_wf_core

theorem rvcStitcher_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {rvc1 : fn1 (.bits 16) (.bits 32)} {rvc2 : fn2 (.bits 16) (.bits 32)}
    (hrvc : (⟨(.bits 16, .bits 32), (rvc1, rvc2)⟩ : _) ∈ Γf)
    {d1 d2 b1 b2 iv1 iv2 ri1 ri2 if1 if2 ii1 ii2 si1 si2 : _}
    (hd : QExprRel Γv Γf d1 d2) (hb : QExprRel Γv Γf b1 b2)
    (hiv : QExprRel Γv Γf iv1 iv2) (hri : QExprRel Γv Γf ri1 ri2)
    (hif : QExprRel Γv Γf if1 if2) (hii : QExprRel Γv Γf ii1 ii2)
    (hsi : QExprRel Γv Γf si1 si2) :
    QEExprRel Γv Γf
      (rvcStitcher rvc1 d1 b1 iv1 ri1 if1 ii1 si1)
      (rvcStitcher rvc2 d2 b2 iv2 ri2 if2 ii2 si2) := by
  unfold rvcStitcher
  refine .letE _ hd fun _ _ =>
    .letE _ (hb.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hiv.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hri.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hif.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (hii.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (hsi.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))) (fun _ h => h)) fun _ _ => ?_
  repeat first
    | intro _ _ | assumption | exact hrvc
    | apply QEExprRel.ret | apply QEExprRel.letE | apply QEExprRel.bind
    | apply QEExprRel.ite | apply QEExprRel.case | apply QEExprRel.upd
    | apply QExprRel.const | apply QExprRel.var | apply QExprRel.get
    | apply QExprRel.unop | apply QExprRel.binop | apply QExprRel.ite
    | apply QExprRel.call | apply List.Mem.head | apply List.Mem.tail

theorem nextPc_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {p1 p2 i1 i2 s1 s2 t1 t2 r1 r2 jv1 jv2 jp1 jp2 : _}
    (hp : QExprRel Γv Γf p1 p2) (hi : QExprRel Γv Γf i1 i2)
    (hs : QExprRel Γv Γf s1 s2) (ht : QExprRel Γv Γf t1 t2)
    (hr : QExprRel Γv Γf r1 r2) (hjv : QExprRel Γv Γf jv1 jv2)
    (hjp : QExprRel Γv Γf jp1 jp2) :
    QEExprRel Γv Γf (nextPc p1 i1 s1 t1 r1 jv1 jp1) (nextPc p2 i2 s2 t2 r2 jv2 jp2) := by
  unfold nextPc
  refine .letE _ hp fun _ _ =>
    .letE _ (hi.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (ht.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hr.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h => h)) fun _ _ =>
    .letE _ (hjv.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (hjp.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf_core

theorem fetchNext_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {r1 r2 rv1 rv2 s1 s2 i1 i2 : _}
    (hr : QExprRel Γv Γf r1 r2) (hrv : QExprRel Γv Γf rv1 rv2)
    (hs : QExprRel Γv Γf s1 s2) (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (fetchNext r1 rv1 s1 i1) (fetchNext r2 rv2 s2 i2) := by
  unfold fetchNext nextPc
  refine .letE _ hr fun _ _ =>
    .letE _ (hrv.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hi.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf_core

theorem decompNext_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {r1 r2 rv1 rv2 s1 s2 i1 i2 : _}
    (hr : QExprRel Γv Γf r1 r2) (hrv : QExprRel Γv Γf rv1 rv2)
    (hs : QExprRel Γv Γf s1 s2) (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (decompNext r1 rv1 s1 i1) (decompNext r2 rv2 s2 i2) := by
  unfold decompNext
  refine .letE _ hr fun _ _ =>
    .letE _ (hrv.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hi.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf_core

theorem qIbusRspClass_wf : qIbusRspClass.Wf := by
  dsimp only [QCombModule.Wf, qIbusRspClass, mkCombE, ibusRspClass]; quartz_wf

theorem qNextPc_wf : qNextPc.Wf := by
  dsimp only [QCombModule.Wf, qNextPc, mkCombE, nextPc]; quartz_wf

theorem qFetchStep_wf : qFetchStep.Wf := by
  dsimp only [QSeqModule.Wf, qFetchStep, mkSeq, fetchNext, nextPc]; quartz_wf

theorem qDecompStep_wf : qDecompStep.Wf := by
  dsimp only [QSeqModule.Wf, qDecompStep, mkSeq, decompNext]; quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
