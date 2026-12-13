/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Sim.LimbSpec
public import LeanQbe.T.Frontend.C0.ToFlat
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# QuartzSim Named-SSA `LFn → TFlatFn` Compiler (`Quartz.Sim.LowerTFlat`)

Zero-closure, branchless straight-line named-SSA (`Frontend.C0.LExpr`) to scope-checked
`LeanQbe.T.TFlatFn` compiler for `WordModule` and multi-clock / async-reset / ICG `SimModule`
(`<= std3`, `0` `sorry`, `0` warnings):
- **Non-overlapping `LVar` ID bands**:
  - IDs `0 .. 3`: ABI parameters `(pIn, pSt, pOut, pFourth)`.
  - IDs `16 .. 16 + totalSlots - 1`: slot value registers (`slotLVar s`), matching input slots
    `0 .. In.length - 1`, register slots `In.length .. In.length + Reg.length - 1`, and statement
    slots `In.length + Reg.length + k`.
  - IDs `16 + totalSlots .. 16 + totalSlots + Reg.length - 1`: coincident NBA next-state staging
    registers (`nbaLVar totalSlots k`).
  - IDs `≥ 16 + 2 * totalSlots + 16`: statement-local scratch temporaries (`tmpLVar tid`), never
    overlapping parameters, slot registers, or NBA staging registers.
- **Exported Lowering Entrypoints (`≤ 4` `i64` args, `0` stack spills on SysV x64 & AAPCS64)**:
  - `compileWordStep`: `fn(pIn, pSt, pOut, pTmp) -> i64` (`WordModule.step`).
  - `compileSimEvalComb`: `fn(pIn, pSt, pOut) -> i64` (`SimModule.evalComb`, clockless T2 path).
  - `compileSimApplyAsyncResets`: `fn(pIn, pSt) -> i64` (`SimModule.applyAsyncResets`, non-zero
    async reset seeds).
  - `compileSimTickMask`: `fn(pIn, pSt, pOut, domMask) -> i64` (`SimModule.stepMask`, coincident
    multi-domain NBA + async-reset precedence + split-bank ICG stutter).
  - `mkSimRunTraceFn`: multi-cycle trace runner `fn(pInTrace, pSt, pOutTrace, nCycles) -> i64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Sim

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Quartz.Backend

@[expose] public section

/-! ## 1. Non-Overlapping Named-SSA `LVar` & `LExpr` Builders -/

/-- Parameter `LVar` at fixed ID `0 .. 3`. -/
@[reducible] def paramLVar (id : Nat) (nm : String) : LVar :=
  { id, name := nm, ty := i64 }

/-- Parameter `LArg` at fixed ID `0 .. 3`. -/
@[reducible] def paramLArg (id : Nat) : LArg :=
  .var id i64

/-- Slot register `LVar` at non-overlapping ID `16 + slot`. -/
@[reducible] def slotLVar (slot : Nat) : LVar :=
  { id := 16 + slot, name := "", ty := i64 }

/-- Slot register `LArg` at non-overlapping ID `16 + slot`. -/
@[reducible] def slotLArg (slot : Nat) : LArg :=
  .var (16 + slot) i64

/-- Coincident NBA next-state staging `LVar` at ID `16 + totalSlots + regIdx`. -/
@[reducible] def nbaLVar (totalSlots regIdx : Nat) : LVar :=
  { id := 16 + totalSlots + regIdx, name := "", ty := i64 }

/-- Coincident NBA next-state staging `LArg` at ID `16 + totalSlots + regIdx`. -/
@[reducible] def nbaLArg (totalSlots regIdx : Nat) : LArg :=
  .var (16 + totalSlots + regIdx) i64

/-- Statement-local scratch temporary `LVar` at ID `tid` (`tid ≥ tmpBaseOf totalSlots`). -/
@[reducible] def tmpLVar (tid : Nat) (ty : Ty := i64) : LVar :=
  { id := tid, name := "", ty }

/-- Statement-local scratch temporary `LArg` at ID `tid`. -/
@[reducible] def tmpLArg (tid : Nat) (ty : Ty := i64) : LArg :=
  .var tid ty

/-- 64-bit immediate `LArg`. -/
@[reducible] def imm64Arg (v : BitVec 64) : LArg :=
  .imm i64 v

/-- First scratch temporary ID strictly above all parameter, slot, and NBA staging IDs. -/
def tmpBaseOf (totalSlots : Nat) : Nat :=
  16 + 2 * totalSlots + 16

/-- Emit a single-result `LExpr.let_` instruction. -/
def mkLet1 {sig : List Ty} {rt : Ty} (code : OpCode sig [rt]) (args : List LArg)
    (dst : LVar) (k : LExpr) : LExpr :=
  .let_ { rs := [rt], sig, code, args } [dst] k

/-! ## 2. Memory Load / Store Builders over `array64` Buffers -/

/-- Load `count` consecutive 64-bit words from `basePtr + 8 * idx` into `slotLVar (slot0 + idx)`. -/
def emitLoadSlots (basePtr : LArg) (slot0 : Nat) :
    (idx count tmpId : Nat) → LExpr → LExpr
  | _, 0, _, k => k
  | idx, rem + 1, tmpId, k =>
    let dst := slotLVar (slot0 + idx)
    if idx == 0 then
      .load i64 basePtr dst (emitLoadSlots basePtr slot0 1 rem tmpId k)
    else
      mkLet1 (.add i64) [basePtr, imm64Arg (BitVec.ofNat 64 (8 * idx))] (tmpLVar tmpId i64) <|
        .load i64 (tmpLArg tmpId i64) dst (emitLoadSlots basePtr slot0 (idx + 1) rem tmpId k)

/-- Store `args` (`List LArg`, each `i64`) consecutively into `basePtr + 8 * idx`. -/
def emitStoreArgs (basePtr : LArg) :
    (idx : Nat) → List LArg → Nat → LExpr → LExpr
  | _, [], _, k => k
  | idx, a :: rest, tmpId, k =>
    if idx == 0 then
      .store i64 a basePtr (emitStoreArgs basePtr 1 rest tmpId k)
    else
      mkLet1 (.add i64) [basePtr, imm64Arg (BitVec.ofNat 64 (8 * idx))] (tmpLVar tmpId i64) <|
        .store i64 a (tmpLArg tmpId i64) (emitStoreArgs basePtr (idx + 1) rest tmpId k)

/-! ## 3. All-20 `WordOp` Zero-Closure Straight-Line `LExpr` Lowering -/

/-- Emit 64-bit sign-extension of the low `w` bits of `src` into `dst` (`limb64Sext64 w`),
using scratch temporary `tmpId` (1 temp consumed). -/
def emitSext64LExpr (w : Nat) (src : LArg) (dst : LVar) (tmpId : Nat) (k : LExpr) : LExpr :=
  let pad := imm64Arg (BitVec.ofNat 64 (64 - w))
  mkLet1 (.shl i64) [src, pad] (tmpLVar tmpId i64) <|
    mkLet1 (.ashr i64) [tmpLArg tmpId i64, pad] dst k

/-- Emit 64-bit concatenation `(hi <<< w2) ||| lo` (`limb64Concat w2`), using scratch `tmpId`. -/
def emitConcatLExpr (w2 : Nat) (hi lo : LArg) (dst : LVar) (tmpId : Nat) (k : LExpr) : LExpr :=
  if w2 < 64 then
    mkLet1 (.shl i64) [hi, imm64Arg (BitVec.ofNat 64 w2)] (tmpLVar tmpId i64) <|
      mkLet1 (.or i64) [tmpLArg tmpId i64, lo] dst k
  else
    mkLet1 (.copy i64) [lo] dst k

/-- Emit unrolled `n`-fold bit replication (`limb64Rep ew n`), using scratch temps `≥ tmpId`. -/
def emitRepLExpr (ew : Nat) : Nat → LArg → LVar → Nat → LExpr → LExpr
  | 0, _, dst, _, k =>
    mkLet1 (.copy i64) [imm64Arg 0#64] dst k
  | j + 1, src, dst, tmpId, k =>
    emitRepLExpr ew j src (tmpLVar tmpId i64) (tmpId + 2) <|
      emitConcatLExpr (ew * j) src (tmpLArg tmpId i64) dst (tmpId + 1) k

/-- Emit straight-line QBE `LExpr` instructions computing `evalLimbModel` of `op` into `dst`,
using only scratch temporaries `≥ tmpId`. -/
def emitWordOpLExpr (op : WordOp) (dst : LVar) (tmpId : Nat) (k : LExpr) : LExpr :=
  match op with
  | .const _ val =>
    mkLet1 (.copy i64) [imm64Arg (limb64Const val)] dst k
  | .not w a =>
    mkLet1 (.not i64) [slotLArg a] (tmpLVar tmpId i64) <|
      mkLet1 (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w)] dst k
  | .and _ a b =>
    mkLet1 (.and i64) [slotLArg a, slotLArg b] dst k
  | .or _ a b =>
    mkLet1 (.or i64) [slotLArg a, slotLArg b] dst k
  | .xor _ a b =>
    mkLet1 (.xor i64) [slotLArg a, slotLArg b] dst k
  | .add w a b =>
    mkLet1 (.add i64) [slotLArg a, slotLArg b] (tmpLVar tmpId i64) <|
      mkLet1 (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w)] dst k
  | .sub w a b =>
    mkLet1 (.sub i64) [slotLArg a, slotLArg b] (tmpLVar tmpId i64) <|
      mkLet1 (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w)] dst k
  | .mul w a b =>
    mkLet1 (.mul i64) [slotLArg a, slotLArg b] (tmpLVar tmpId i64) <|
      mkLet1 (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w)] dst k
  | .shl w _ a s =>
    mkLet1 (.cmp .ult i64) [slotLArg s, imm64Arg (BitVec.ofNat 64 w)] (tmpLVar tmpId .bool) <|
      mkLet1 (.shl i64) [slotLArg a, slotLArg s] (tmpLVar (tmpId + 1) i64) <|
        mkLet1 (.and i64) [tmpLArg (tmpId + 1) i64, imm64Arg (topMask64 w)]
            (tmpLVar (tmpId + 2) i64) <|
          mkLet1 (.select i64) [tmpLArg tmpId .bool, tmpLArg (tmpId + 2) i64, imm64Arg 0#64]
            dst k
  | .lshr w _ a s =>
    mkLet1 (.cmp .ult i64) [slotLArg s, imm64Arg (BitVec.ofNat 64 w)] (tmpLVar tmpId .bool) <|
      mkLet1 (.lshr i64) [slotLArg a, slotLArg s] (tmpLVar (tmpId + 1) i64) <|
        mkLet1 (.select i64) [tmpLArg tmpId .bool, tmpLArg (tmpId + 1) i64, imm64Arg 0#64]
          dst k
  | .ashr w _ a s =>
    if w == 0 then
      mkLet1 (.copy i64) [imm64Arg 0#64] dst k
    else
      emitSext64LExpr w (slotLArg a) (tmpLVar tmpId i64) (tmpId + 1) <|
        mkLet1 (.cmp .ult i64) [slotLArg s, imm64Arg (BitVec.ofNat 64 w)]
            (tmpLVar (tmpId + 2) .bool) <|
          mkLet1 (.select i64) [tmpLArg (tmpId + 2) .bool, slotLArg s, imm64Arg 63#64]
              (tmpLVar (tmpId + 3) i64) <|
            mkLet1 (.ashr i64) [tmpLArg tmpId i64, tmpLArg (tmpId + 3) i64]
                (tmpLVar (tmpId + 4) i64) <|
              mkLet1 (.and i64) [tmpLArg (tmpId + 4) i64, imm64Arg (topMask64 w)] dst k
  | .eq _ a b =>
    mkLet1 (.cmp .eq i64) [slotLArg a, slotLArg b] (tmpLVar tmpId .bool) <|
      mkLet1 (.ofBool 64) [tmpLArg tmpId .bool] dst k
  | .ult _ a b =>
    mkLet1 (.cmp .ult i64) [slotLArg a, slotLArg b] (tmpLVar tmpId .bool) <|
      mkLet1 (.ofBool 64) [tmpLArg tmpId .bool] dst k
  | .slt w a b =>
    if w == 0 then
      mkLet1 (.copy i64) [imm64Arg 0#64] dst k
    else
      emitSext64LExpr w (slotLArg a) (tmpLVar tmpId i64) (tmpId + 1) <|
        emitSext64LExpr w (slotLArg b) (tmpLVar (tmpId + 2) i64) (tmpId + 3) <|
          mkLet1 (.cmp .slt i64) [tmpLArg tmpId i64, tmpLArg (tmpId + 2) i64]
              (tmpLVar (tmpId + 4) .bool) <|
            mkLet1 (.ofBool 64) [tmpLArg (tmpId + 4) .bool] dst k
  | .extract _ lo len a =>
    if lo < 64 then
      mkLet1 (.lshr i64) [slotLArg a, imm64Arg (BitVec.ofNat 64 lo)] (tmpLVar tmpId i64) <|
        mkLet1 (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 len)] dst k
    else
      mkLet1 (.copy i64) [imm64Arg 0#64] dst k
  | .concat _ w2 hi lo =>
    emitConcatLExpr w2 (slotLArg hi) (slotLArg lo) dst tmpId k
  | .zext _ w' a =>
    mkLet1 (.and i64) [slotLArg a, imm64Arg (topMask64 w')] dst k
  | .sext aw w' a =>
    if aw == 0 then
      mkLet1 (.copy i64) [imm64Arg 0#64] dst k
    else
      emitSext64LExpr aw (slotLArg a) (tmpLVar tmpId i64) (tmpId + 1) <|
        mkLet1 (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w')] dst k
  | .rep ew n a =>
    emitRepLExpr ew n (slotLArg a) dst tmpId k
  | .ite _ c t f =>
    mkLet1 (.cmp .eq i64) [slotLArg c, imm64Arg 1#64] (tmpLVar tmpId .bool) <|
      mkLet1 (.select i64) [tmpLArg tmpId .bool, slotLArg t, slotLArg f] dst k

/-- Fold `emitWordOpLExpr` over `ops`, binding `slotLVar (slotCur + j)` sequentially. -/
def emitWordOpsLExpr : Nat → List WordOp → Nat → LExpr → LExpr
  | _, [], _, k => k
  | slotCur, op :: rest, tmpId, k =>
    emitWordOpLExpr op (slotLVar slotCur) tmpId (emitWordOpsLExpr (slotCur + 1) rest tmpId k)

/-! ## 4. Multi-Clock Coincident NBA, Async-Reset Precedence, & Split-Bank ICG Builders -/

/-- Emit clockless async-reset update for register `k` into `nbaLVar totalSlots k`. -/
def emitAsyncResetReg (regDescs : Array RegDesc) (totalSlots regBaseSlot k w tmpId : Nat)
    (cont : LExpr) : LExpr :=
  let curArg := slotLArg (regBaseSlot + k)
  let dst := nbaLVar totalSlots k
  match regDescs[k]? with
  | none => mkLet1 (.copy i64) [curArg] dst cont
  | some rd =>
    match rd.asyncReset? with
    | none => mkLet1 (.copy i64) [curArg] dst cont
    | some ar =>
      let rstTarget : BitVec 64 := if ar.activeLow then 0#64 else 1#64
      let rstVal64 : BitVec 64 := encode64 (ar.resetVal w)
      mkLet1 (.cmp .eq i64) [slotLArg ar.rstSlot, imm64Arg rstTarget] (tmpLVar tmpId .bool) <|
        mkLet1 (.select i64) [tmpLArg tmpId .bool, imm64Arg rstVal64, curArg] dst cont

/-- Emit clockless async-reset updates across all registers in `ws`. -/
def emitAsyncResetRegs (regDescs : Array RegDesc) (totalSlots regBaseSlot : Nat) :
    List Nat → Nat → Nat → LExpr → LExpr
  | [], _, _, cont => cont
  | w :: ws, k, tmpId, cont =>
    emitAsyncResetReg regDescs totalSlots regBaseSlot k w tmpId <|
      emitAsyncResetRegs regDescs totalSlots regBaseSlot ws (k + 1) tmpId cont

/-- Apply optional async-reset override over `clkCand` into `dst` (`dfrbp`/`dfstp` precedence). -/
def emitAsyncOverride (ar? : Option AsyncReset) (w : Nat) (clkCand : LArg) (dst : LVar)
    (tmpId : Nat) (cont : LExpr) : LExpr :=
  match ar? with
  | none => mkLet1 (.copy i64) [clkCand] dst cont
  | some ar =>
    let rstTarget : BitVec 64 := if ar.activeLow then 0#64 else 1#64
    let rstVal64 : BitVec 64 := encode64 (ar.resetVal w)
    mkLet1 (.cmp .eq i64) [slotLArg ar.rstSlot, imm64Arg rstTarget] (tmpLVar tmpId .bool) <|
      mkLet1 (.select i64) [tmpLArg tmpId .bool, imm64Arg rstVal64, clkCand] dst cont

/-- Emit coincident multi-domain NBA next-state value for register `k` into
`nbaLVar totalSlots k` (`evalDomainNextAux`), enforcing async-reset precedence over
`(domMaskHas && domainIcgEnabled)`. -/
def emitDomainNextReg (domains : Array ClockDomain) (regDescs : Array RegDesc)
    (domMaskArg : LArg) (totalSlots regBaseSlot k w tmpId : Nat) (cont : LExpr) : LExpr :=
  let curArg := slotLArg (regBaseSlot + k)
  let dst := nbaLVar totalSlots k
  match regDescs[k]? with
  | none => mkLet1 (.copy i64) [curArg] dst cont
  | some rd =>
    match domains[rd.domainId]? with
    | none =>
      emitAsyncOverride rd.asyncReset? w curArg dst tmpId cont
    | some dom =>
      if rd.domainId < 64 then
        mkLet1 (.lshr i64) [domMaskArg, imm64Arg (BitVec.ofNat 64 rd.domainId)]
            (tmpLVar tmpId i64) <|
          mkLet1 (.and i64) [tmpLArg tmpId i64, imm64Arg 1#64] (tmpLVar (tmpId + 1) i64) <|
            mkLet1 (.cmp .eq i64) [tmpLArg (tmpId + 1) i64, imm64Arg 1#64]
                (tmpLVar (tmpId + 2) .bool) <|
              match dom.icgEnSlot? with
              | none =>
                mkLet1 (.select i64)
                    [tmpLArg (tmpId + 2) .bool, slotLArg rd.nextSlot, curArg]
                    (tmpLVar (tmpId + 3) i64) <|
                  emitAsyncOverride rd.asyncReset? w (tmpLArg (tmpId + 3) i64) dst
                    (tmpId + 4) cont
              | some icgSlot =>
                mkLet1 (.cmp .eq i64) [slotLArg icgSlot, imm64Arg 1#64]
                    (tmpLVar (tmpId + 3) .bool) <|
                  mkLet1 (.and .bool) [tmpLArg (tmpId + 2) .bool, tmpLArg (tmpId + 3) .bool]
                      (tmpLVar (tmpId + 4) .bool) <|
                    mkLet1 (.select i64)
                        [tmpLArg (tmpId + 4) .bool, slotLArg rd.nextSlot, curArg]
                        (tmpLVar (tmpId + 5) i64) <|
                      emitAsyncOverride rd.asyncReset? w (tmpLArg (tmpId + 5) i64) dst
                        (tmpId + 6) cont
      else
        emitAsyncOverride rd.asyncReset? w curArg dst tmpId cont

/-- Emit coincident multi-domain NBA next-state values across all registers in `ws`. -/
def emitDomainNextRegs (domains : Array ClockDomain) (regDescs : Array RegDesc)
    (domMaskArg : LArg) (totalSlots regBaseSlot : Nat) :
    List Nat → Nat → Nat → LExpr → LExpr
  | [], _, _, cont => cont
  | w :: ws, k, tmpId, cont =>
    emitDomainNextReg domains regDescs domMaskArg totalSlots regBaseSlot k w tmpId <|
      emitDomainNextRegs domains regDescs domMaskArg totalSlots regBaseSlot ws (k + 1) tmpId cont

/-- Collect NBA staging `LArg`s for `k .. k + ws.length - 1`. -/
def nbaLArgs (totalSlots : Nat) : List Nat → Nat → List LArg
  | [], _ => []
  | _ :: ws, k => nbaLArg totalSlots k :: nbaLArgs totalSlots ws (k + 1)

/-- Collect output port `LArg`s aligned with `Out : List Nat`. -/
def outPortLArgs (ports : Array PortDesc) : List Nat → Nat → List LArg
  | [], _ => []
  | _ :: ws, k =>
    let s := match ports[k]? with | some p => p.slot | none => 0
    slotLArg s :: outPortLArgs ports ws (k + 1)

/-- Collect output/next-register slot `LArg`s from a raw `Array Nat` aligned with `ws`. -/
def slotArrayLArgs (slots : Array Nat) : List Nat → Nat → List LArg
  | [], _ => []
  | _ :: ws, k => slotLArg (slots.getD k 0) :: slotArrayLArgs slots ws (k + 1)

/-! ## 5. Complete `LFn → LeanQbe.T.TFlatFn` Lowering Entrypoints -/

/-- Scope-check and lower a named-SSA `(name, params, body)` triple into a core
`LeanQbe.T.TFlatFn` with zero exits. -/
def finishSimLFn (name : Sym) (params : List LVar) (body : LExpr) :
    Except String LeanQbe.T.TFlatFn := do
  let c0 := ({} : LFlatCtx).pushVars params
  let tf ← lExprToTFlat c0 [i64] body
  let as := params.map (·.ty)
  if tf.wfCheck (pushTypes as []) [] then
    pure { name, as, rs := [i64], body := tf }
  else
    throw s!"finishSimLFn: wfCheck failed on '{name}'"

/-- Build the named-SSA `LExpr` body for `WordModule.step` (`(pIn, pSt, pOut, pTmp) -> 1#64`). -/
def wordStepLExpr {In Reg Out : List Nat} (wm : WordModule In Reg Out) : LExpr :=
  let nIn := In.length
  let nReg := Reg.length
  let baseSlot := nIn + nReg
  let totalSlots := baseSlot + wm.stmts.size
  let t0 := tmpBaseOf totalSlots
  emitLoadSlots (paramLArg 0) 0 0 nIn t0 <|
    emitLoadSlots (paramLArg 1) nIn 0 nReg t0 <|
      emitWordOpsLExpr baseSlot wm.stmts.toList t0 <|
        emitStoreArgs (paramLArg 2) 0 (slotArrayLArgs wm.outSlots Out 0) t0 <|
          emitStoreArgs (paramLArg 1) 0 (slotArrayLArgs wm.nextRegSlots Reg 0) t0 <|
            .ret [i64] [imm64Arg 1#64]

/-- Compile any `WordModule In Reg Out` single-step kernel into a scope-checked `TFlatFn`
with signature `(pIn: i64, pSt: i64, pOut: i64, pTmp: i64) -> i64`. -/
def compileWordStep {In Reg Out : List Nat} (name : Sym) (wm : WordModule In Reg Out) :
    Except String LeanQbe.T.TFlatFn :=
  let params := [paramLVar 0 "pIn", paramLVar 1 "pSt", paramLVar 2 "pOut", paramLVar 3 "pTmp"]
  finishSimLFn name params (wordStepLExpr wm)

/-- Build the named-SSA `LExpr` body for clockless `SimModule.evalComb`
(`(pIn, pSt, pOut) -> 1#64`). -/
def simEvalCombLExpr {In Reg Out : List Nat} (sm : SimModule In Reg Out) : LExpr :=
  let nIn := In.length
  let nReg := Reg.length
  let baseSlot := nIn + nReg
  let totalSlots := baseSlot + sm.stmts.size
  let t0 := tmpBaseOf totalSlots
  emitLoadSlots (paramLArg 0) 0 0 nIn t0 <|
    emitLoadSlots (paramLArg 1) nIn 0 nReg t0 <|
      emitWordOpsLExpr baseSlot sm.stmts.toList t0 <|
        emitStoreArgs (paramLArg 2) 0 (outPortLArgs sm.outPorts Out 0) t0 <|
          .ret [i64] [imm64Arg 1#64]

/-- Compile clockless combinational evaluation (`qz_eval_comb`) into a `TFlatFn`
with signature `(pIn: i64, pSt: i64, pOut: i64) -> i64`. -/
def compileSimEvalComb {In Reg Out : List Nat} (name : Sym) (sm : SimModule In Reg Out) :
    Except String LeanQbe.T.TFlatFn :=
  let params := [paramLVar 0 "pIn", paramLVar 1 "pSt", paramLVar 2 "pOut"]
  finishSimLFn name params (simEvalCombLExpr sm)

/-- Build the named-SSA `LExpr` body for clockless `SimModule.applyAsyncResets`
(`(pIn, pSt) -> 1#64`). -/
def simApplyAsyncResetsLExpr {In Reg Out : List Nat} (sm : SimModule In Reg Out) : LExpr :=
  let nIn := In.length
  let nReg := Reg.length
  let baseSlot := nIn + nReg
  let totalSlots := baseSlot + sm.stmts.size
  let t0 := tmpBaseOf totalSlots
  emitLoadSlots (paramLArg 0) 0 0 nIn t0 <|
    emitLoadSlots (paramLArg 1) nIn 0 nReg t0 <|
      emitWordOpsLExpr baseSlot sm.stmts.toList t0 <|
        emitAsyncResetRegs sm.regs totalSlots nIn Reg 0 t0 <|
          emitStoreArgs (paramLArg 1) 0 (nbaLArgs totalSlots Reg 0) t0 <|
            .ret [i64] [imm64Arg 1#64]

/-- Compile clockless async-reset assertion (`qz_apply_async_resets`) into a `TFlatFn`
with signature `(pIn: i64, pSt: i64) -> i64`. -/
def compileSimApplyAsyncResets {In Reg Out : List Nat} (name : Sym)
    (sm : SimModule In Reg Out) : Except String LeanQbe.T.TFlatFn :=
  let params := [paramLVar 0 "pIn", paramLVar 1 "pSt"]
  finishSimLFn name params (simApplyAsyncResetsLExpr sm)

/-- Build the named-SSA `LExpr` body for `SimModule.stepMask` (`qz_tick_domains_mask`,
`(pIn, pSt, pOut, domMask) -> 1#64`). -/
def simTickMaskLExpr {In Reg Out : List Nat} (sm : SimModule In Reg Out) : LExpr :=
  let nIn := In.length
  let nReg := Reg.length
  let baseSlot := nIn + nReg
  let totalSlots := baseSlot + sm.stmts.size
  let t0 := tmpBaseOf totalSlots
  emitLoadSlots (paramLArg 0) 0 0 nIn t0 <|
    emitLoadSlots (paramLArg 1) nIn 0 nReg t0 <|
      emitWordOpsLExpr baseSlot sm.stmts.toList t0 <|
        emitStoreArgs (paramLArg 2) 0 (outPortLArgs sm.outPorts Out 0) t0 <|
          emitDomainNextRegs sm.domains sm.regs (paramLArg 3) totalSlots nIn Reg 0 t0 <|
            emitStoreArgs (paramLArg 1) 0 (nbaLArgs totalSlots Reg 0) t0 <|
              .ret [i64] [imm64Arg 1#64]

/-- Compile coincident multi-domain NBA `qz_tick_domains_mask` into a `TFlatFn`
with signature `(pIn: i64, pSt: i64, pOut: i64, domMask: i64) -> i64`. -/
def compileSimTickMask {In Reg Out : List Nat} (name : Sym) (sm : SimModule In Reg Out) :
    Except String LeanQbe.T.TFlatFn :=
  let params := [paramLVar 0 "pIn", paramLVar 1 "pSt", paramLVar 2 "pOut", paramLVar 3 "domMask"]
  finishSimLFn name params (simTickMaskLExpr sm)

/-! ## 6. Multi-Cycle Trace Runner Kernel (`mkSimRunTraceFn`) -/

/-- Generic QBE-IR multi-cycle trace runner `traceFnName(pInTrace, pSt, pOutTrace, nCycles) -> i64`
stepping `nCycles` cycles under fixed domain mask `domMask` by calling
`tickFnName(pInCur, pSt, pOutCur, domMask)` and advancing `pInCur += inByteStride`,
`pOutCur += outByteStride`. -/
def mkSimRunTraceBody (tickFnName : Sym) (inByteStride outByteStride : BitVec 64)
    (domMask : BitVec 64) : Func [i64, i64, i64, i64] [i64] :=
  fun V L (pIn0, pSt, pOut0, nCycles, ()) =>
    .group (sig := [[], [i64, i64, i64]])
      (fun (done, lp, ()) =>
        .cons
          (fun () => .ret (.imm 1#64, ()))
          (.cons
            (fun (t, pInCur, pOutCur, ()) =>
              .let_ (op2 (.cmp .ult i64) (.var t) (.var nCycles)) fun (more, ()) =>
              .jnz (.var more)
                (.call tickFnName (as := [i64, i64, i64, i64]) (bs := [i64])
                  (.var pInCur, .var pSt, .var pOutCur, .imm domMask, ()) fun _ =>
                 .let_ (op2 (.add i64) (.var pInCur) (.imm inByteStride)) fun (pInNext, ()) =>
                 .let_ (op2 (.add i64) (.var pOutCur) (.imm outByteStride)) fun (pOutNext, ()) =>
                 .let_ (op2 (.add i64) (.var t) (.imm 1#64)) fun (t1, ()) =>
                 .jump lp (.var t1, .var pInNext, .var pOutNext, ()))
                (.jump done ()))
            .nil))
      (fun (_, lp, ()) => .jump lp (.imm 0#64, .var pIn0, .var pOut0, ()))

/-- Package `mkSimRunTraceBody` as a named `LeanQbe.T.Fn`. -/
def mkSimRunTraceFn (traceFnName tickFnName : Sym) (inWords outWords : Nat)
    (domMask : BitVec 64 := 1#64) : Fn :=
  ⟨traceFnName, [i64, i64, i64, i64], [i64],
    mkSimRunTraceBody tickFnName
      (BitVec.ofNat 64 (8 * inWords)) (BitVec.ofNat 64 (8 * outWords)) domMask⟩

end

/-! ## 7. Structural Well-Formedness (`Fn.Wf`) of Lowered Functions -/

public section

theorem finishSimLFn_wf {name : Sym} {params : List LVar} {body : LExpr}
    {tf : LeanQbe.T.TFlatFn} (h : finishSimLFn name params body = .ok tf) :
    tf.toFn.Wf ∧ tf.wfCheck = true ∧
      tf.name = name ∧ tf.as = params.map (·.ty) ∧ tf.rs = [i64] := by
  dsimp only [finishSimLFn] at h
  cases he : lExprToTFlat (({} : LFlatCtx).pushVars params) [i64] body with
  | error _ => simp [he, Bind.bind, Except.bind] at h
  | ok rawTf =>
    simp only [he, Bind.bind, Except.bind] at h
    split at h
    · rename_i hchk
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨Func.wf_of_denote rawTf rfl, hchk, rfl, rfl, rfl⟩
    · cases h

theorem mkSimRunTraceFn_wf (traceFnName tickFnName : Sym) (inWords outWords : Nat)
    (domMask : BitVec 64 := 1#64) :
    (mkSimRunTraceFn traceFnName tickFnName inWords outWords domMask).Wf :=
  Func.wf_of_reify rfl

#assert_std3 compileWordStep
#assert_std3 compileSimEvalComb
#assert_std3 compileSimApplyAsyncResets
#assert_std3 compileSimTickMask
#assert_std3 finishSimLFn_wf
#assert_std3 mkSimRunTraceFn_wf

end

end LeanQbe.T.Examples.Quartz.Sim
