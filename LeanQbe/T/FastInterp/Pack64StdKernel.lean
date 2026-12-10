/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.ByteArrayLE
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.MemKernel
public import LeanQbe.T.FastInterp.MemKernelLin
public import LeanQbe.T.FastInterp.LimbAddKernel
public import LeanQbe.T.FastInterp.ScanKernel
public import LeanQbe.T.FastInterp.ScanKernelLin
public import LeanQbe.T.FastInterp.Leb128Kernel
public import LeanQbe.T.FastInterp.MemBitKernel
public import LeanQbe.T.FastInterp.Pack64Closure
public import LeanQbe.T.FastInterp.IndirectScanKernel
public import LeanQbe.T.FastInterp.Pack64StdKernelIndExt
public import LeanQbe.T.FastInterp.SortShiftKernel
public import LeanQbe.T.FastInterp.Pack64Float64
public import LeanQbe.T.FastInterp.AddMulKernel

/-!
# Unified Pure-Bytecode Stdlib Kernel Side-Table, Validator & Codec (`Pack64StdKernel`)

M1-clean (0 proof imports, 0 `unsafe`, 0 `@[extern]`) unified dispatch side-table routing all 9
verified pure-Lean stdlib kernels (`subop = 0..8`) through ONE secondary opcode
(`stdKernelOpcode := 130`) so `Pack64VMStep`'s primary dispatch table stays `<= 42` arms:
* `subop = 0`: `MemKernel` (`memzero`/`memset`/`memcpy` 1/4/8-byte counted loops)
* `subop = 1`: `LimbAddKernel` (`mpn_add_n` conditional/unconditional carry-chain loops)
* `subop = 2`: `ScanKernel` (`scanU64AndNz`, `scanU8SkipWs`, `scanU8ParseDec`, `scanU8WsRot`,
  `scanU32OrEq`, `scanU32ShlEq`)
* `subop = 3`: `Leb128Kernel` (ULEB128 / SLEB128 varint decoder loops)
* `subop = 4`: `MemBitKernel` (`InvExpr`/`cmpI` word-copy, word-wise bitwise update & scan loops)
* `subop = 5`: `NatGcdKernel` (relocation-invariant 7-fn Lehmer `bn_nat_gcd` closure)
* `subop = 6`: `IndirectScanKernel` (`u32U8`, `i32AbsScan`, `i32AbsClear`, `u32U32Count`,
  `link32U8`)
* `subop = 7`: `SortShiftKernel` (insertion-sort shift loop)
* `subop = 8`: `Pack64Float64` (`f64u_add` / `f64u_mul` IEEE-754 canonical software float64)

Also provides the flat little-endian binary codec (`encodeStdKernelEntry` / `decodeStdKernelEntry`
/ `packStdKernelFlat`) shared between `.p64` serialization and the V6 cold kernel decoder.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Unified Opcode `130` & Side-Table Descriptor -/

@[expose] public section

/-- Unified secondary opcode routing all 9 verified stdlib kernels (`130`, `subop = 0..8`). -/
abbrev stdKernelOpcode : UInt8 := 130

abbrev stdSubMem : UInt8 := 0
abbrev stdSubLimbAdd : UInt8 := 1
abbrev stdSubScan : UInt8 := 2
abbrev stdSubLeb128 : UInt8 := 3
abbrev stdSubMemBit : UInt8 := 4
abbrev stdSubIndirectScan : UInt8 := 6
abbrev stdSubSortShift : UInt8 := 7
abbrev stdSubFloat64 : UInt8 := 8
abbrev stdSubAddMul : UInt8 := 9

/-- Tagged descriptor covering all verified pure-Lean stdlib kernels (`subop = 0..9`). -/
inductive StdKernelDesc where
  | mem (d : MemKernelDesc)
  | limbAdd (d : LimbAddDesc)
  | scan (d : ScanKernelDesc)
  | leb128 (d : Leb128KernelDesc)
  | memBit (d : MemBitKernelDesc)
  | indirectScan (d : IndirectScanDesc)
  | sortShift (d : SortShiftDesc)
  | float64 (op : Float64Op)
  | addMul (d : AddMulDesc)
  deriving DecidableEq, Repr, BEq

instance : Inhabited StdKernelDesc := ⟨.float64 .add⟩

/-- Side-table entry pairing an owning function index with a verified `StdKernelDesc`. -/
structure StdKernelEntry where
  fnIdx : UInt32
  desc : StdKernelDesc
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Sub-opcode byte (`0..9`) packed into `b1` of an opcode `130` word. -/
@[inline] def StdKernelDesc.subop : StdKernelDesc → UInt8
  | .mem _ => stdSubMem
  | .limbAdd _ => stdSubLimbAdd
  | .scan _ => stdSubScan
  | .leb128 _ => stdSubLeb128
  | .memBit _ => stdSubMemBit
  | .indirectScan _ => stdSubIndirectScan
  | .sortShift _ => stdSubSortShift
  | .float64 _ => stdSubFloat64
  | .addMul _ => stdSubAddMul

/-- Function-relative header offset of a `StdKernelDesc`. -/
@[inline] def StdKernelDesc.headerOff : StdKernelDesc → Nat
  | .mem d => d.headerOff
  | .limbAdd d => d.headerOff
  | .scan d => d.headerOff
  | .leb128 d => d.headerOff
  | .memBit d => d.headerOff
  | .indirectScan d => d.headerOff
  | .sortShift d => d.headerOff
  | .float64 _ => 0
  | .addMul d => d.headerOff

/-- Function-relative exit offsets reachable from a `StdKernelDesc` (empty for whole-fn return). -/
@[inline] def StdKernelDesc.exitOffs : StdKernelDesc → List Nat
  | .mem d => [d.exitOff]
  | .limbAdd d => [d.exitOff]
  | .scan (.u64AndNz d) => [d.foundOff, d.exitOff]
  | .scan (.u8Ws d) => [d.eofOff, d.nonWsOff]
  | .scan (.u8Dec d) => [d.nonDigOff, d.ovfOff, d.eofOff]
  | .scan (.u8WsRot d) => [d.eofOff, d.nonWsOff]
  | .scan (.u32OrEq d) => [d.exitOff]
  | .scan (.u32ShlEq d) => [d.foundOff, d.exitOff]
  | .leb128 d => [d.doneOff, d.failOff]
  | .memBit d =>
    match d.op with
    | .bitScan _ _ _ fOff => [d.exitOff, fOff]
    | _ => [d.exitOff]
  | .indirectScan d => d.exitOffs
  | .sortShift d => [d.exitOff]
  | .float64 _ => []
  | .addMul d => [d.exitOff]

/-! ## 2. Liveness & Bounds Predicates for `LimbAddKernel` and `ScanKernel` -/

/-- Check all slots referenced by `LimbAddDesc` are `< ns`. -/
def limbAddSlotsInBounds (ns : Nat) (d : LimbAddDesc) : Bool :=
  decide (d.sIdx.toNat < ns) &&
  decide (d.sLim.toNat < ns) &&
  decide (d.sAbase.toNat < ns) &&
  decide (d.sBbase.toNat < ns) &&
  decide (d.sObase.toNat < ns) &&
  decide (d.sCarry.toNat < ns) &&
  (match d.sAlen? with | none => true | some s => decide (s.toNat < ns)) &&
  (match d.sBlen? with | none => true | some s => decide (s.toNat < ns))

/-- Check all input slots read by `LimbAddDesc` are live at `d.headerOff`. -/
def limbAddSlotsLive (row : Array Bool) (d : LimbAddDesc) : Bool :=
  row.getD d.sIdx.toNat false &&
  row.getD d.sLim.toNat false &&
  row.getD d.sAbase.toNat false &&
  row.getD d.sBbase.toNat false &&
  row.getD d.sObase.toNat false &&
  row.getD d.sCarry.toNat false &&
  (match d.sAlen? with | none => true | some s => row.getD s.toNat false) &&
  (match d.sBlen? with | none => true | some s => row.getD s.toNat false)

/-- Check every non-`sIdx`/non-`sCarry` slot live at `d.exitOff` is also live at `d.headerOff`. -/
def limbAddExitLiveSubHdr (ns : Nat) (hdrRow exitRow : Array Bool) (d : LimbAddDesc) : Bool :=
  allBelow ns fun u =>
    !exitRow.getD u false || u == d.sIdx.toNat || u == d.sCarry.toNat ||
      hdrRow.getD u false

/-- Check all slots referenced by `ScanKernelDesc` are `< ns`. -/
def scanSlotsInBounds (ns : Nat) : ScanKernelDesc → Bool
  | .u64AndNz d =>
    decide (d.sIdx.toNat < ns) && decide (d.sLim.toNat < ns) &&
    decide (d.sBase.toNat < ns) && decide (d.sMask.toNat < ns) &&
    decide (d.sVal.toNat < ns)
  | .u8Ws d | .u8WsRot d =>
    decide (d.sP.toNat < ns) && decide (d.sEnd.toNat < ns) &&
    (match d.sC? with | none => true | some s => decide (s.toNat < ns)) &&
    (match d.sP1? with | none => true | some s => decide (s.toNat < ns))
  | .u8Dec d =>
    decide (d.sP.toNat < ns) && decide (d.sEnd.toNat < ns) &&
    decide (d.sVal.toNat < ns) && decide (d.sC.toNat < ns) &&
    decide (d.sD.toNat < ns)
  | .u32OrEq d =>
    decide (d.sIdx.toNat < ns) && decide (d.sLim.toNat < ns) &&
    decide (d.sBase.toNat < ns) && decide (d.sTarget.toNat < ns) &&
    decide (d.sAcc.toNat < ns)
  | .u32ShlEq d =>
    decide (d.sIdx.toNat < ns) && decide (d.sLim.toNat < ns) &&
    decide (d.sBase.toNat < ns) && decide (d.sTarget.toNat < ns)

/-- Check all input slots read at loop entry by `ScanKernelDesc` are live at `headerOff`. -/
def scanSlotsLive (row : Array Bool) : ScanKernelDesc → Bool
  | .u64AndNz d =>
    row.getD d.sIdx.toNat false && row.getD d.sLim.toNat false &&
    row.getD d.sBase.toNat false && row.getD d.sMask.toNat false
  | .u8Ws d | .u8WsRot d =>
    row.getD d.sP.toNat false && row.getD d.sEnd.toNat false
  | .u8Dec d =>
    row.getD d.sP.toNat false && row.getD d.sEnd.toNat false &&
    row.getD d.sVal.toNat false
  | .u32OrEq d =>
    row.getD d.sIdx.toNat false && row.getD d.sLim.toNat false &&
    row.getD d.sBase.toNat false && row.getD d.sTarget.toNat false &&
    row.getD d.sAcc.toNat false
  | .u32ShlEq d =>
    row.getD d.sIdx.toNat false && row.getD d.sLim.toNat false &&
    row.getD d.sBase.toNat false && row.getD d.sTarget.toNat false

def optSlotEq (s? : Option Slot) (u : Nat) : Bool :=
  match s? with
  | none => false
  | some s => u == s.toNat

/-- Check exit-to-header liveness propagation for every exit of `ScanKernelDesc`. -/
def scanExitLiveSubHdr (ns : Nat) (liveIn : Array (Array Bool)) : ScanKernelDesc → Bool
  | .u64AndNz d =>
    let hdr := liveIn.getD d.headerOff #[]
    let rF := liveIn.getD d.foundOff #[]
    let rE := liveIn.getD d.exitOff #[]
    allBelow ns (fun u => !rF.getD u false || u == d.sIdx.toNat || u == d.sVal.toNat ||
      hdr.getD u false) &&
    allBelow ns (fun u => !rE.getD u false || u == d.sIdx.toNat || u == d.sVal.toNat ||
      hdr.getD u false)
  | .u8Ws d =>
    let hdr := liveIn.getD d.headerOff #[]
    let rEof := liveIn.getD d.eofOff #[]
    let rNw := liveIn.getD d.nonWsOff #[]
    allBelow ns (fun u => !rEof.getD u false || hdr.getD u false) &&
    allBelow ns (fun u => !rNw.getD u false || u == d.sP.toNat ||
      optSlotEq d.sC? u || optSlotEq d.sP1? u || hdr.getD u false)
  | .u8Dec d =>
    let hdr := liveIn.getD d.headerOff #[]
    let rNd := liveIn.getD d.nonDigOff #[]
    let rOv := liveIn.getD d.ovfOff #[]
    let rEo := liveIn.getD d.eofOff #[]
    let okWr (row : Array Bool) : Bool :=
      allBelow ns fun u =>
        !row.getD u false || u == d.sP.toNat || u == d.sVal.toNat ||
          u == d.sC.toNat || u == d.sD.toNat || hdr.getD u false
    let okEo : Bool :=
      if d.isRotated then okWr rEo
      else allBelow ns fun u =>
        !rEo.getD u false || u == d.sP.toNat || u == d.sVal.toNat || hdr.getD u false
    okWr rNd && okWr rOv && okEo
  | .u8WsRot _ | .u32OrEq _ | .u32ShlEq _ => true

/-! ## 3. Per-Word Translation Validator (`checkStdKernelWord`) -/

/-- Validate that all exit offsets in `offs` lie within `fn` and `P.code` and uniquely map to
`fnIdx`. -/
def checkStdExits (P : Prog) (fnIdx : Nat) (fn : FnInfo) (offs : List Nat) : Bool :=
  offs.all fun ex =>
    decide (ex < fn.codeLen.toNat) &&
    decide (fn.entry.toNat + ex < P.code.size) &&
    checkFnEntryUnique P fnIdx (fn.entry.toNat + ex)

/-- Validate one opcode `130` (`stdKernelOpcode`) word at `pc` against `P` and `desc`. -/
def checkStdKernelWord (P : Prog) (fnIdx : Nat) (fn : FnInfo) (pc : Nat)
    (desc : StdKernelDesc) : Bool :=
  match desc with
  | .float64 op =>
    P.wf && progClosed P &&
    decide (pc = fn.entry.toNat) &&
    checkFloat64Canon P fnIdx op
  | _ =>
    P.wf && progClosed P &&
    decide (pc = fn.entry.toNat + desc.headerOff) &&
    checkFnEntryUnique P fnIdx pc &&
    checkStdExits P fnIdx fn desc.exitOffs &&
    let slice := extractSlice P.code fn
    let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
    match desc with
    | .mem d =>
      decide (checkMemKernelAt P.fns fn slice liveIn d.headerOff = some d)
    | .limbAdd d =>
      decide (checkLimbAddAt fn slice liveIn d.headerOff = some d) &&
      limbAddSlotsInBounds fn.numSlots.toNat d &&
      limbAddSlotsLive (liveIn.getD d.headerOff #[]) d &&
      limbAddExitLiveSubHdr fn.numSlots.toNat (liveIn.getD d.headerOff #[])
        (liveIn.getD d.exitOff #[]) d
    | .scan d =>
      decide (checkScanKernelAt fn slice liveIn d.headerOff = some d) &&
      scanSlotsInBounds fn.numSlots.toNat d &&
      scanSlotsLive (liveIn.getD d.headerOff #[]) d &&
      scanExitLiveSubHdr fn.numSlots.toNat liveIn d
    | .leb128 d =>
      decide (checkLeb128KernelAt P.fns fn slice liveIn d.headerOff = some d)
    | .memBit d =>
      decide (checkMemBitKernelAt P.fns fn slice liveIn d.headerOff = some d)
    | .indirectScan d =>
      decide (checkIndirectScanAt fn slice liveIn d.headerOff = some d)
    | .sortShift d =>
      decide (checkSortShiftAt fn slice liveIn d.headerOff = some d)
    | .addMul d =>
      decide (checkAddMulAt P.fns fn slice liveIn d.headerOff = some d)
    | .float64 _ => false

/-! ## 4. Single-Pass Untrusted Program Recognizer (`recognizeProgStdKernels`) -/

@[inline] def isAddMulUmul64Instr : Instr → Bool
  | .umulw _ _ _ _ 64 0xffffffffffffffff => true
  | _ => false

/-- Recognize all stdlib kernel families (`subop = 0..9`) in one shared per-function `liveIn`
pass, skipping any PC already claimed in `skipPcs`. -/
def recognizeProgStdKernels (P : Prog) (skipPcs : Array Bool) :
    Array (Nat × StdKernelEntry) := Id.run do
  if !(P.wf && progClosed P) then return #[]
  let mut out : Array (Nat × StdKernelEntry) := #[]
  for fnIdx in [:P.fns.size] do
    if fnIdx < 65536 then
      let fn := P.fns[fnIdx]!
      let ent := fn.entry.toNat
      let f64Op? := recognizeFloat64Fn P fnIdx
      if ent < P.code.size && !skipPcs.getD ent false && out.size < 65535 then
        match f64Op? with
        | some op => out := out.push (ent, ⟨UInt32.ofNat fnIdx, .float64 op⟩)
        | none => pure ()
      let slice := extractSlice P.code fn
      let hasLeb := slice.any isLeb128TriggerInstr
      let hasAddMul := slice.any isAddMulUmul64Instr
      let hasAdd := slice.any isAddc64Instr
      let hasScan := slice.any isScanSeedInstr
      let hasSort := slice.any isSortShiftSeedInstr
      let hasInd := slice.any isIndirectScanSeedInstr
      let hasMem := slice.any isMemStoreInstr
      let hasBit := slice.any isMemBitTriggerInstr
      if hasLeb || hasAddMul || hasAdd || hasScan || hasSort || hasInd || hasMem || hasBit then
        let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
        for st in [:slice.size] do
          let pc := ent + st
          if pc < P.code.size && !skipPcs.getD pc false && out.size < 65535 then
            let cand? : Option StdKernelDesc :=
              if hasLeb then
                match checkLeb128KernelAt P.fns fn slice liveIn st with
                | some d => some (.leb128 d)
                | none => none
              else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasAddMul then
                  match checkAddMulAt P.fns fn slice liveIn st with
                  | some d => some (.addMul d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasAdd then
                  match checkLimbAddAt fn slice liveIn st with
                  | some d => some (.limbAdd d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasScan then
                  match checkScanKernelAt fn slice liveIn st with
                  | some d => some (.scan d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasSort then
                  match checkSortShiftAt fn slice liveIn st with
                  | some d => some (.sortShift d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasInd then
                  match checkIndirectScanAt fn slice liveIn st with
                  | some d => some (.indirectScan d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasMem then
                  match checkMemKernelAt P.fns fn slice liveIn st with
                  | some d => some (.mem d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasBit then
                  match checkMemBitKernelAt P.fns fn slice liveIn st with
                  | some d => some (.memBit d)
                  | none => none
                else none
            match cand? with
            | some desc =>
              if !(st == 0 && f64Op?.isSome) &&
                  checkStdKernelWord P fnIdx fn pc desc then
                out := out.push (pc, ⟨UInt32.ofNat fnIdx, desc⟩)
            | none => pure ()
  return out

/-! ## 5. Flat Little-Endian Binary Codec (Shared by `.p64` and V6 C Decoder) -/

def skPushU16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

def skPushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  skPushU16 (skPushU16 b v.toUInt16) (v >>> 16).toUInt16

def skPushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  skPushU32 (skPushU32 b v.toUInt32) (v >>> 32).toUInt32

def skRdU8 (b : ByteArray) (o : Nat) : Option (UInt8 × Nat) :=
  if h : o < b.size then some (b[o]'h, o + 1) else none

def skRdU16 (b : ByteArray) (o : Nat) : Option (UInt16 × Nat) :=
  if h : o + 1 < b.size then
    let v := (b[o]'(by omega)).toUInt16 ||| ((b[o + 1]'h).toUInt16 <<< 8)
    some (v, o + 2)
  else none

def skRdU32 (b : ByteArray) (o : Nat) : Option (UInt32 × Nat) :=
  match skRdU16 b o with
  | none => none
  | some (lo, o1) =>
    match skRdU16 b o1 with
    | none => none
    | some (hi, o2) => some (lo.toUInt32 ||| (hi.toUInt32 <<< 16), o2)

def skRdU64 (b : ByteArray) (o : Nat) : Option (UInt64 × Nat) :=
  match skRdU32 b o with
  | none => none
  | some (lo, o1) =>
    match skRdU32 b o1 with
    | none => none
    | some (hi, o2) => some (lo.toUInt64 ||| (hi.toUInt64 <<< 32), o2)

def encMemWidth : MemWidth → UInt8
  | .w1 => 0 | .w4 => 1 | .w8 => 2

def decMemWidth : UInt8 → Option MemWidth
  | 0 => some .w1 | 1 => some .w4 | 2 => some .w8 | _ => none

def encInvExpr (out : ByteArray) : InvExpr → ByteArray
  | .slot s => skPushU16 (out.push 0) s
  | .const c => skPushU64 (out.push 1) c
  | .mulI e imm mask => encInvExpr (skPushU64 (skPushU64 (out.push 2) imm) mask) e
  | .subI e imm mask => encInvExpr (skPushU64 (skPushU64 (out.push 3) imm) mask) e
  | .addI e imm mask => encInvExpr (skPushU64 (skPushU64 (out.push 4) imm) mask) e
  | .load8 sPtr disp => skPushU64 (skPushU16 (out.push 5) sPtr) disp

def decInvExpr (b : ByteArray) : Nat → Nat → Option (InvExpr × Nat)
  | 0, _ => none
  | fuel + 1, o =>
    match skRdU8 b o with
    | none => none
    | some (tag, o1) =>
      match tag.toNat with
      | 0 => (skRdU16 b o1).map fun (s, o2) => (.slot s, o2)
      | 1 => (skRdU64 b o1).map fun (c, o2) => (.const c, o2)
      | 2 =>
        match skRdU64 b o1 with
        | none => none
        | some (imm, o2) =>
          match skRdU64 b o2 with
          | none => none
          | some (mask, o3) =>
            (decInvExpr b fuel o3).map fun (e, o4) => (.mulI e imm mask, o4)
      | 3 =>
        match skRdU64 b o1 with
        | none => none
        | some (imm, o2) =>
          match skRdU64 b o2 with
          | none => none
          | some (mask, o3) =>
            (decInvExpr b fuel o3).map fun (e, o4) => (.subI e imm mask, o4)
      | 4 =>
        match skRdU64 b o1 with
        | none => none
        | some (imm, o2) =>
          match skRdU64 b o2 with
          | none => none
          | some (mask, o3) =>
            (decInvExpr b fuel o3).map fun (e, o4) => (.addI e imm mask, o4)
      | 5 =>
        match skRdU16 b o1 with
        | none => none
        | some (sPtr, o2) =>
          (skRdU64 b o2).map fun (disp, o3) => (.load8 sPtr disp, o3)
      | _ => none

def encBitAddr (out : ByteArray) (a : BitAddrSpec) : ByteArray :=
  let fl : UInt8 := (if a.off?.isSome then 1 else 0) ||| (if a.off32 then 2 else 0)
  let o := encInvExpr (skPushU64 (out.push fl) a.disp) a.base
  match a.off? with
  | none => o
  | some e => encInvExpr o e

def decBitAddr (b : ByteArray) (o : Nat) : Option (BitAddrSpec × Nat) :=
  match skRdU8 b o with
  | none => none
  | some (fl, o1) =>
    match skRdU64 b o1 with
    | none => none
    | some (disp, o2) =>
      match decInvExpr b 16 o2 with
      | none => none
      | some (base, o3) =>
        if (fl &&& 1) != 0 then
          (decInvExpr b 16 o3).map fun (off, o4) =>
            ({ base := base, off? := some off, off32 := (fl &&& 2) != 0, disp := disp }, o4)
        else
          some ({ base := base, off? := none, off32 := (fl &&& 2) != 0, disp := disp }, o3)

/-- Encode one `StdKernelEntry` into flat little-endian bytes. -/
def encodeStdKernelEntry (out : ByteArray) (ent : StdKernelEntry) : ByteArray :=
  let o := (skPushU32 out ent.fnIdx).push ent.desc.subop
  match ent.desc with
  | .mem d =>
    let opKind : UInt8 := match d.op with
      | .memset (.const _) => 0 | .memset (.slot _) => 1 | .memcpy _ => 2
    let (srcHasOff, srcOff32, valOrSrcBase, srcOff, valOrSrcDisp) :
        Bool × Bool × Slot × Slot × UInt64 :=
      match d.op with
      | .memset (.const v) => (false, false, 0, 0, v)
      | .memset (.slot s) => (false, false, s, 0, 0)
      | .memcpy src => (src.sOff?.isSome, src.off32, src.sBase, src.sOff?.getD 0, src.disp)
    let (limIsImm, sLim, limImm) : Bool × Slot × UInt64 := match d.lim with
      | .slot s => (false, s, 0) | .imm v => (true, 0, v)
    let (hasFix, sFix, fixVal) : Bool × Slot × UInt64 := match d.constFixup? with
      | none => (false, 0, 0) | some (s, v) => (true, s, v)
    let fl : UInt8 :=
      (if d.inclusive then 1 else 0) ||| (if d.idx32 then 2 else 0) |||
      (if d.isRotated then 4 else 0) ||| (if d.sDstIdx?.isSome then 8 else 0) |||
      (if hasFix then 16 else 0) ||| (if limIsImm then 32 else 0) |||
      (if d.dst.sOff?.isSome then 64 else 0) ||| (if d.dst.off32 then 128 else 0)
    let fl2 : UInt8 :=
      (if srcHasOff then 1 else 0) ||| (if srcOff32 then 2 else 0) |||
      (if d.dstIdxSub1 then 4 else 0)
    let o := (((o.push (encMemWidth d.width)).push opKind).push fl).push fl2
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sIdx) (d.sDstIdx?.getD 0)) sLim) sFix
    let o := skPushU64 (skPushU64 o limImm) fixVal
    let o := skPushU64 (skPushU16 (skPushU16 o d.dst.sBase) (d.dst.sOff?.getD 0)) d.dst.disp
    let o := skPushU64 (skPushU16 (skPushU16 o valOrSrcBase) srcOff) valOrSrcDisp
    skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.bodyOff))
      (UInt32.ofNat d.exitOff)
  | .limbAdd d =>
    let fl : UInt8 := (if d.sAlen?.isSome then 1 else 0) ||| (if d.sBlen?.isSome then 2 else 0)
    let o := o.push fl
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sIdx) d.sLim) d.sAbase)
      (d.sAlen?.getD 0)
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sBbase) (d.sBlen?.getD 0)) d.sObase)
      d.sCarry
    skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .scan (.u64AndNz d) =>
    let o := (o.push 0).push (if d.idx32 then 1 else 0)
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sIdx) d.sLim) d.sBase)
      d.sMask) d.sVal
    skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.foundOff))
      (UInt32.ofNat d.exitOff)
  | .scan (.u8Ws d) =>
    let fl : UInt8 := (if d.sC?.isSome then 1 else 0) ||| (if d.sP1?.isSome then 2 else 0)
    let o := (o.push 1).push fl
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sP) d.sEnd) (d.sC?.getD 0))
      (d.sP1?.getD 0)
    skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.eofOff))
      (UInt32.ofNat d.nonWsOff)
  | .scan (.u8Dec d) =>
    let o := (o.push 2).push (if d.isRotated then 1 else 0)
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sP) d.sEnd) d.sVal)
      d.sC) d.sD
    let o := skPushU64 o d.lim
    skPushU32 (skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff))
      (UInt32.ofNat d.nonDigOff)) (UInt32.ofNat d.ovfOff)) (UInt32.ofNat d.eofOff)
  | .scan (.u8WsRot d) =>
    let fl : UInt8 := (if d.sC?.isSome then 1 else 0) ||| (if d.sP1?.isSome then 2 else 0)
    let o := (o.push 3).push fl
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sP) d.sEnd) (d.sC?.getD 0))
      (d.sP1?.getD 0)
    skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.eofOff))
      (UInt32.ofNat d.nonWsOff)
  | .scan (.u32OrEq d) =>
    let o := (o.push 4).push (if d.idx32 then 1 else 0)
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sIdx) d.sLim) d.sBase)
      d.sTarget) d.sAcc
    skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .scan (.u32ShlEq d) =>
    let fl : UInt8 :=
      (if d.idx32 then 1 else 0) ||| (if d.isRotated then 2 else 0) |||
      (if d.postInc then 4 else 0)
    let o := ((o.push 5).push fl).push d.sh
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sIdx) d.sLim) d.sBase) d.sTarget
    let o := skPushU64 o d.maskSh
    skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.foundOff))
      (UInt32.ofNat d.exitOff)
  | .leb128 d =>
    let fl : UInt8 :=
      (if d.ptrCmpGe then 1 else 0) ||| (if d.isRotated then 2 else 0) |||
      (if d.signExt then 4 else 0)
    let o := o.push fl
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sPtr) d.sEnd) d.sAcc) d.sSh
    let o := skPushU64 (skPushU16 (skPushU16 (skPushU16 o d.sByte) d.sLo) d.sTmp) d.maxShift
    skPushU32 (skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff))
      (UInt32.ofNat d.contOff)) (UInt32.ofNat d.doneOff)) (UInt32.ofNat d.failOff)
  | .memBit d =>
    let (opKind, opSub) : UInt8 × UInt8 := match d.op with
      | .memcpy _ => (0, 0)
      | .bitUnary op _ _ => (1, match op with | .and => 0 | .or => 1 | .xor => 2)
      | .bitBinary op _ _ => (2, match op with | .and => 0 | .or => 1 | .xor => 2)
      | .bitScan p _ _ _ =>
        (3, match p with | .andNz => 0 | .andZero => 1 | .eqVal => 2 | .neVal => 3)
    let (limIsImm, sLim, limImm) : Bool × Slot × UInt64 := match d.lim with
      | .slot s => (false, s, 0) | .imm v => (true, 0, v)
    let fl : UInt8 :=
      (if d.dst?.isSome then 1 else 0) ||| (if limIsImm then 2 else 0) |||
      (if d.inclusive then 4 else 0) ||| (if d.idx32 then 8 else 0) |||
      (if d.isRotated then 16 else 0)
    let o := (((o.push (encMemWidth d.width)).push opKind).push opSub).push fl
    let o := skPushU64 (skPushU16 (skPushU16 o d.sIdx) sLim) limImm
    let o := skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff))
      (UInt32.ofNat d.bodyOff)) (UInt32.ofNat d.exitOff)
    let o := match d.dst? with | none => o | some dst => encBitAddr o dst
    match d.op with
    | .memcpy src => encBitAddr o src
    | .bitUnary _ src mask => encInvExpr (encBitAddr o src) mask
    | .bitBinary _ srcA srcB => encBitAddr (encBitAddr o srcA) srcB
    | .bitScan _ arr arg fOff => skPushU32 (encInvExpr (encBitAddr o arr) arg) (UInt32.ofNat fOff)
  | .indirectScan (.u32U8 d) =>
    let fl : UInt8 :=
      (if d.idx32 then 1 else 0) ||| (if d.sOff?.isSome then 2 else 0) |||
      (if d.sVal?.isSome then 4 else 0)
    let o := ((o.push 0).push fl).push d.cmpKind
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sIdx)
      d.sLim) d.sArr) d.sTbl) d.sCand) (d.sOff?.getD 0)) (d.sVal?.getD 0)
    let o := skPushU64 o d.imm
    skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.foundOff))
      (UInt32.ofNat d.exitOff)
  | .indirectScan (.i32AbsScan d) =>
    match d.watchSkip? with
    | some ws =>
      let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16
        (skPushU16 (skPushU16 (skPushU16 (o.push 6) ws.sP) ws.sQ) ws.sEnd) ws.sWstk) ws.sVals)
        ws.sW0) ws.sCref) ws.sBlk) ws.sVptr) ws.sBv
      let o := skPushU64 (skPushU64 o ws.binMask) ws.litMask
      skPushU32 (skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat ws.headerOff))
        (UInt32.ofNat ws.largeUnsatOff)) (UInt32.ofNat ws.binUnsatOff)) (UInt32.ofNat ws.endOff)
    | none =>
      let o := (o.push 1).push (if d.sUnit?.isSome then 1 else 0)
      let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16
        (skPushU16 (skPushU16 (skPushU16 o d.sP) d.sVb) d.sLit32) d.sLit) d.sSign)
        d.sIdx) d.sVal) d.sValOut) (d.sUnit?.getD 0)
      skPushU32 (skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff))
        (UInt32.ofNat d.nonNegOff)) (UInt32.ofNat d.zeroOff)) (UInt32.ofNat d.failOff)
  | .indirectScan (.i32AbsClear d) =>
    match d.ext? with
    | some e => encodeIndExt o e
    | none =>
      let o := skPushU16 (skPushU16 (skPushU16 (o.push 2) d.sP) d.sEnd) d.sVb
      skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .indirectScan (.u32U32Count d) =>
    match d.watchCount? with
    | some wc =>
      let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (o.push 5) wc.sIdx) wc.sLim) wc.sBase)
        wc.sCnt
      let o := skPushU64 (skPushU64 o wc.maskBit) wc.maskCnt
      skPushU32 (skPushU32 o (UInt32.ofNat wc.headerOff)) (UInt32.ofNat wc.exitOff)
    | none =>
      let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16
        (skPushU16 (skPushU16 (o.push 3) d.sIdx) d.sLim) d.sBase1) d.sOff1) d.sBound)
        d.sBase2) d.sOff2) d.sAcc
      let o := skPushU64 (skPushU64 o d.imm) d.maskAcc
      skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitSkipOff))
        (UInt32.ofNat d.exitHitOff)
  | .indirectScan (.link32U8 d) =>
    let fl : UInt8 :=
      (if d.isTopTested then 1 else 0) ||| (if d.sBv?.isSome then 2 else 0) |||
      (if d.sPv?.isSome then 4 else 0) ||| (if d.sBvv?.isSome then 8 else 0) |||
      (if d.sSkip?.isSome then 16 else 0)
    let o := (o.push 4).push fl
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16 (skPushU16
      (skPushU16 o d.sW) d.sPrev) d.sVis) d.sLink) d.sTbl) d.sNxt) d.sWb) d.sP0) d.sP1
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o (d.sBv?.getD 0)) (d.sPv?.getD 0))
      (d.sBvv?.getD 0)) (d.sSkip?.getD 0)
    let o := skPushU64 (skPushU64 (skPushU64 o d.mask) d.imm) d.sent
    skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.breakOff))
      (UInt32.ofNat d.endOff)
  | .sortShift d =>
    match d.heapSiftUp? with
    | some h =>
      let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 (o.push 0xff) h.sPp) h.sHp) h.sP) h.sPv
      let o := skPushU32 (skPushU32 o (UInt32.ofNat h.headerOff)) 0xffffffff
      let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o h.sPs) h.sSc) h.sNvars) h.sVsc
      skPushU32 o (UInt32.ofNat h.exitOff)
    | none =>
      let o :=
        skPushU16 (skPushU16 (skPushU16 (skPushU16 (o.push d.sh) d.sJ) d.sBase) d.sVal) d.sKey
      skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .float64 op =>
    o.push (match op with | .add => 0 | .mul => 1)
  | .addMul d =>
    let fl : UInt8 :=
      (if d.isAddMul then 1 else 0) ||| (if d.unroll4 then 2 else 0) |||
      (if d.hasZeroInit then 4 else 0)
    let o := o.push fl
    let o := skPushU16 (skPushU16 (skPushU16 (skPushU16 o d.sIdx) d.sLim) d.sB) d.sO
    let o := skPushU16 (skPushU16 (skPushU16 o d.sMul) d.sCarry) d.sZero
    skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)

/-- Pack a single `StdKernelEntry` into a fresh `ByteArray` (invoked once per entry by V6). -/
def packStdKernelFlat (ent : StdKernelEntry) : ByteArray :=
  encodeStdKernelEntry ByteArray.empty ent

/-- Decode one `StdKernelEntry` starting at byte offset `o` in `b`. -/
def decodeStdKernelEntry (b : ByteArray) (o : Nat) : Option (StdKernelEntry × Nat) := do
  let (fnIdx, o) ← skRdU32 b o
  let (subop, o) ← skRdU8 b o
  match subop.toNat with
  | 0 =>
    let (wb, o) ← skRdU8 b o; let w ← decMemWidth wb
    let (opKind, o) ← skRdU8 b o; let (fl, o) ← skRdU8 b o; let (fl2, o) ← skRdU8 b o
    let (sIdx, o) ← skRdU16 b o; let (sDstIdx, o) ← skRdU16 b o; let (sLim, o) ← skRdU16 b o
    let (sFix, o) ← skRdU16 b o; let (limImm, o) ← skRdU64 b o; let (fixVal, o) ← skRdU64 b o
    let (dstBase, o) ← skRdU16 b o; let (dstOff, o) ← skRdU16 b o; let (dstDisp, o) ← skRdU64 b o
    let (valOrSrcBase, o) ← skRdU16 b o; let (srcOff, o) ← skRdU16 b o
    let (valOrSrcDisp, o) ← skRdU64 b o; let (hdr, o) ← skRdU32 b o; let (body, o) ← skRdU32 b o
    let (ex, o) ← skRdU32 b o
    let op : MemKernelOp ← match opKind.toNat with
      | 0 => some (.memset (.const valOrSrcDisp))
      | 1 => some (.memset (.slot valOrSrcBase))
      | 2 => some (.memcpy {
          sBase := valOrSrcBase, sOff? := if (fl2 &&& 1) != 0 then some srcOff else none
          off32 := (fl2 &&& 2) != 0, disp := valOrSrcDisp })
      | _ => none
    let desc : MemKernelDesc := {
      width := w, op := op
      dst := { sBase := dstBase, sOff? := if (fl &&& 64) != 0 then some dstOff else none
               off32 := (fl &&& 128) != 0, disp := dstDisp }
      sIdx := sIdx, sDstIdx? := if (fl &&& 8) != 0 then some sDstIdx else none
      lim := if (fl &&& 32) != 0 then .imm limImm else .slot sLim
      inclusive := (fl &&& 1) != 0, idx32 := (fl &&& 2) != 0
      constFixup? := if (fl &&& 16) != 0 then some (sFix, fixVal) else none
      headerOff := hdr.toNat, bodyOff := body.toNat, exitOff := ex.toNat
      isRotated := (fl &&& 4) != 0, dstIdxSub1 := (fl2 &&& 4) != 0 }
    pure (⟨fnIdx, .mem desc⟩, o)
  | 1 =>
    let (fl, o) ← skRdU8 b o; let (sIdx, o) ← skRdU16 b o; let (sLim, o) ← skRdU16 b o
    let (sAbase, o) ← skRdU16 b o; let (sAlen, o) ← skRdU16 b o; let (sBbase, o) ← skRdU16 b o
    let (sBlen, o) ← skRdU16 b o; let (sObase, o) ← skRdU16 b o; let (sCarry, o) ← skRdU16 b o
    let (hdr, o) ← skRdU32 b o; let (ex, o) ← skRdU32 b o
    pure (⟨fnIdx, .limbAdd {
      sIdx := sIdx, sLim := sLim, sAbase := sAbase
      sAlen? := if (fl &&& 1) != 0 then some sAlen else none
      sBbase := sBbase, sBlen? := if (fl &&& 2) != 0 then some sBlen else none
      sObase := sObase, sCarry := sCarry, headerOff := hdr.toNat, exitOff := ex.toNat }⟩, o)
  | 2 =>
    let (sk, o) ← skRdU8 b o
    match sk.toNat with
    | 0 =>
      let (i32, o) ← skRdU8 b o; let (sIdx, o) ← skRdU16 b o; let (sLim, o) ← skRdU16 b o
      let (sBase, o) ← skRdU16 b o; let (sMask, o) ← skRdU16 b o; let (sVal, o) ← skRdU16 b o
      let (hdr, o) ← skRdU32 b o; let (fnd, o) ← skRdU32 b o; let (ex, o) ← skRdU32 b o
      pure (⟨fnIdx, .scan (.u64AndNz {
        sIdx := sIdx, sLim := sLim, sBase := sBase, sMask := sMask, sVal := sVal
        idx32 := i32 != 0, headerOff := hdr.toNat, foundOff := fnd.toNat, exitOff := ex.toNat })⟩,
        o)
    | 1 =>
      let (fl, o) ← skRdU8 b o; let (sP, o) ← skRdU16 b o; let (sEnd, o) ← skRdU16 b o
      let (sC, o) ← skRdU16 b o; let (sP1, o) ← skRdU16 b o; let (hdr, o) ← skRdU32 b o
      let (eof, o) ← skRdU32 b o; let (nw, o) ← skRdU32 b o
      pure (⟨fnIdx, .scan (.u8Ws {
        sP := sP, sEnd := sEnd, sC? := if (fl &&& 1) != 0 then some sC else none
        sP1? := if (fl &&& 2) != 0 then some sP1 else none
        headerOff := hdr.toNat, eofOff := eof.toNat, nonWsOff := nw.toNat })⟩, o)
    | 2 =>
      let (rot, o) ← skRdU8 b o; let (sP, o) ← skRdU16 b o; let (sEnd, o) ← skRdU16 b o
      let (sVal, o) ← skRdU16 b o; let (sC, o) ← skRdU16 b o; let (sD, o) ← skRdU16 b o
      let (lim, o) ← skRdU64 b o; let (hdr, o) ← skRdU32 b o; let (nd, o) ← skRdU32 b o
      let (ov, o) ← skRdU32 b o; let (eof, o) ← skRdU32 b o
      pure (⟨fnIdx, .scan (.u8Dec {
        sP := sP, sEnd := sEnd, sVal := sVal, sC := sC, sD := sD, lim := lim
        isRotated := rot != 0, headerOff := hdr.toNat, nonDigOff := nd.toNat
        ovfOff := ov.toNat, eofOff := eof.toNat })⟩, o)
    | 3 =>
      let (fl, o) ← skRdU8 b o; let (sP, o) ← skRdU16 b o; let (sEnd, o) ← skRdU16 b o
      let (sC, o) ← skRdU16 b o; let (sP1, o) ← skRdU16 b o; let (hdr, o) ← skRdU32 b o
      let (eof, o) ← skRdU32 b o; let (nw, o) ← skRdU32 b o
      pure (⟨fnIdx, .scan (.u8WsRot {
        sP := sP, sEnd := sEnd, sC? := if (fl &&& 1) != 0 then some sC else none
        sP1? := if (fl &&& 2) != 0 then some sP1 else none
        headerOff := hdr.toNat, eofOff := eof.toNat, nonWsOff := nw.toNat })⟩, o)
    | 4 =>
      let (i32, o) ← skRdU8 b o; let (sIdx, o) ← skRdU16 b o; let (sLim, o) ← skRdU16 b o
      let (sBase, o) ← skRdU16 b o; let (sTgt, o) ← skRdU16 b o; let (sAcc, o) ← skRdU16 b o
      let (hdr, o) ← skRdU32 b o; let (ex, o) ← skRdU32 b o
      pure (⟨fnIdx, .scan (.u32OrEq {
        sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTgt, sAcc := sAcc
        idx32 := i32 != 0, headerOff := hdr.toNat, exitOff := ex.toNat })⟩, o)
    | 5 =>
      let (fl, o) ← skRdU8 b o; let (sh, o) ← skRdU8 b o; let (sIdx, o) ← skRdU16 b o
      let (sLim, o) ← skRdU16 b o; let (sBase, o) ← skRdU16 b o; let (sTgt, o) ← skRdU16 b o
      let (maskSh, o) ← skRdU64 b o; let (hdr, o) ← skRdU32 b o; let (fnd, o) ← skRdU32 b o
      let (ex, o) ← skRdU32 b o
      pure (⟨fnIdx, .scan (.u32ShlEq {
        sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTgt
        sh := sh, maskSh := maskSh, idx32 := (fl &&& 1) != 0, isRotated := (fl &&& 2) != 0
        headerOff := hdr.toNat, foundOff := fnd.toNat, exitOff := ex.toNat
        postInc := (fl &&& 4) != 0 })⟩, o)
    | _ => none
  | 3 =>
    let (fl, o) ← skRdU8 b o; let (sPtr, o) ← skRdU16 b o; let (sEnd, o) ← skRdU16 b o
    let (sAcc, o) ← skRdU16 b o; let (sSh, o) ← skRdU16 b o; let (sByte, o) ← skRdU16 b o
    let (sLo, o) ← skRdU16 b o; let (sTmp, o) ← skRdU16 b o; let (maxSh, o) ← skRdU64 b o
    let (hdr, o) ← skRdU32 b o; let (cont, o) ← skRdU32 b o; let (dn, o) ← skRdU32 b o
    let (flOff, o) ← skRdU32 b o
    pure (⟨fnIdx, .leb128 {
      sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh
      sByte := sByte, sLo := sLo, sTmp := sTmp, maxShift := maxSh
      ptrCmpGe := (fl &&& 1) != 0, isRotated := (fl &&& 2) != 0, signExt := (fl &&& 4) != 0
      headerOff := hdr.toNat, contOff := cont.toNat, doneOff := dn.toNat, failOff := flOff.toNat
    }⟩, o)
  | 4 =>
    let (wb, o) ← skRdU8 b o
    let w ← decMemWidth wb
    let (opKind, o) ← skRdU8 b o
    let (opSub, o) ← skRdU8 b o
    let (fl, o) ← skRdU8 b o
    let (sIdx, o) ← skRdU16 b o
    let (sLim, o) ← skRdU16 b o
    let (limImm, o) ← skRdU64 b o
    let (hdr, o) ← skRdU32 b o
    let (body, o) ← skRdU32 b o
    let (ex, o) ← skRdU32 b o
    let (dst?, o) ← if (fl &&& 1) != 0 then
      (decBitAddr b o).map fun (d, o') => (some d, o')
    else some (none, o)
    let decBitOp : UInt8 → Option BitOp
      | 0 => some .and | 1 => some .or | 2 => some .xor | _ => none
    let decPred : UInt8 → Option BitScanPred
      | 0 => some .andNz | 1 => some .andZero | 2 => some .eqVal | 3 => some .neVal | _ => none
    let (op, o) ← match opKind.toNat with
      | 0 => (decBitAddr b o).map fun (src, o') => (MemBitOp.memcpy src, o')
      | 1 => do
        let bop ← decBitOp opSub
        let (src, o1) ← decBitAddr b o
        let (mask, o2) ← decInvExpr b 16 o1
        pure (MemBitOp.bitUnary bop src mask, o2)
      | 2 => do
        let bop ← decBitOp opSub
        let (srcA, o1) ← decBitAddr b o
        let (srcB, o2) ← decBitAddr b o1
        pure (MemBitOp.bitBinary bop srcA srcB, o2)
      | 3 => do
        let pr ← decPred opSub
        let (arr, o1) ← decBitAddr b o
        let (arg, o2) ← decInvExpr b 16 o1
        let (fOff, o3) ← skRdU32 b o2
        pure (MemBitOp.bitScan pr arr arg fOff.toNat, o3)
      | _ => none
    pure (⟨fnIdx, .memBit {
      width := w, op := op, dst? := dst?, sIdx := sIdx
      lim := if (fl &&& 2) != 0 then .imm limImm else .slot sLim
      inclusive := (fl &&& 4) != 0, idx32 := (fl &&& 8) != 0, isRotated := (fl &&& 16) != 0
      headerOff := hdr.toNat, bodyOff := body.toNat, exitOff := ex.toNat
    }⟩, o)
  | 6 =>
    let (ik, o) ← skRdU8 b o
    match ik.toNat with
    | 0 =>
      let (fl, o) ← skRdU8 b o
      let (cmpKind, o) ← skRdU8 b o
      let (sIdx, o) ← skRdU16 b o
      let (sLim, o) ← skRdU16 b o
      let (sArr, o) ← skRdU16 b o
      let (sTbl, o) ← skRdU16 b o
      let (sCand, o) ← skRdU16 b o
      let (sOff, o) ← skRdU16 b o
      let (sVal, o) ← skRdU16 b o
      let (imm, o) ← skRdU64 b o
      let (hdr, o) ← skRdU32 b o
      let (fnd, o) ← skRdU32 b o
      let (ex, o) ← skRdU32 b o
      pure (⟨fnIdx, .indirectScan (.u32U8 {
        sIdx := sIdx, sLim := sLim, sArr := sArr, sTbl := sTbl, sCand := sCand
        sOff? := if (fl &&& 2) != 0 then some sOff else none
        sVal? := if (fl &&& 4) != 0 then some sVal else none
        cmpKind := cmpKind, imm := imm, idx32 := (fl &&& 1) != 0
        headerOff := hdr.toNat, foundOff := fnd.toNat, exitOff := ex.toNat
      })⟩, o)
    | 1 =>
      let (fl, o) ← skRdU8 b o; let (sP, o) ← skRdU16 b o; let (sVb, o) ← skRdU16 b o
      let (sLit32, o) ← skRdU16 b o; let (sLit, o) ← skRdU16 b o; let (sSign, o) ← skRdU16 b o
      let (sIdx, o) ← skRdU16 b o; let (sVal, o) ← skRdU16 b o; let (sValOut, o) ← skRdU16 b o
      let (sUnit, o) ← skRdU16 b o; let (hdr, o) ← skRdU32 b o; let (nn, o) ← skRdU32 b o
      let (zr, o) ← skRdU32 b o; let (flOff, o) ← skRdU32 b o
      pure (⟨fnIdx, .indirectScan (.i32AbsScan {
        sP := sP, sVb := sVb, sLit32 := sLit32, sLit := sLit, sSign := sSign
        sIdx := sIdx, sVal := sVal, sValOut := sValOut
        sUnit? := if (fl &&& 1) != 0 then some sUnit else none
        headerOff := hdr.toNat, nonNegOff := nn.toNat, zeroOff := zr.toNat, failOff := flOff.toNat
      })⟩, o)
    | 2 =>
      let (sP, o) ← skRdU16 b o; let (sEnd, o) ← skRdU16 b o; let (sVb, o) ← skRdU16 b o
      let (hdr, o) ← skRdU32 b o; let (ex, o) ← skRdU32 b o
      pure (⟨fnIdx, .indirectScan (.i32AbsClear {
        sP := sP, sEnd := sEnd, sVb := sVb, headerOff := hdr.toNat, exitOff := ex.toNat
      })⟩, o)
    | 3 =>
      let (sIdx, o) ← skRdU16 b o; let (sLim, o) ← skRdU16 b o; let (sB1, o) ← skRdU16 b o
      let (sO1, o) ← skRdU16 b o; let (sBnd, o) ← skRdU16 b o; let (sB2, o) ← skRdU16 b o
      let (sO2, o) ← skRdU16 b o; let (sAcc, o) ← skRdU16 b o; let (imm, o) ← skRdU64 b o
      let (maskAcc, o) ← skRdU64 b o; let (hdr, o) ← skRdU32 b o; let (exS, o) ← skRdU32 b o
      let (exH, o) ← skRdU32 b o
      pure (⟨fnIdx, .indirectScan (.u32U32Count {
        sIdx := sIdx, sLim := sLim, sBase1 := sB1, sOff1 := sO1, sBound := sBnd
        sBase2 := sB2, sOff2 := sO2, sAcc := sAcc, imm := imm, maskAcc := maskAcc
        headerOff := hdr.toNat, exitSkipOff := exS.toNat, exitHitOff := exH.toNat
      })⟩, o)
    | 4 =>
      let (fl, o) ← skRdU8 b o; let (sW, o) ← skRdU16 b o; let (sPrev, o) ← skRdU16 b o
      let (sVis, o) ← skRdU16 b o; let (sLink, o) ← skRdU16 b o; let (sTbl, o) ← skRdU16 b o
      let (sNxt, o) ← skRdU16 b o; let (sWb, o) ← skRdU16 b o; let (sP0, o) ← skRdU16 b o
      let (sP1, o) ← skRdU16 b o; let (sBv, o) ← skRdU16 b o; let (sPv, o) ← skRdU16 b o
      let (sBvv, o) ← skRdU16 b o; let (sSkip, o) ← skRdU16 b o; let (mask, o) ← skRdU64 b o
      let (imm, o) ← skRdU64 b o; let (sent, o) ← skRdU64 b o; let (hdr, o) ← skRdU32 b o
      let (brk, o) ← skRdU32 b o; let (endOff, o) ← skRdU32 b o
      pure (⟨fnIdx, .indirectScan (.link32U8 {
        sW := sW, sPrev := sPrev, sVis := sVis, sLink := sLink, sTbl := sTbl
        sNxt := sNxt, sWb := sWb, sP0 := sP0, sP1 := sP1
        sBv? := if (fl &&& 2) != 0 then some sBv else none
        sPv? := if (fl &&& 4) != 0 then some sPv else none
        sBvv? := if (fl &&& 8) != 0 then some sBvv else none
        sSkip? := if (fl &&& 16) != 0 then some sSkip else none
        mask := mask, imm := imm, sent := sent, isTopTested := (fl &&& 1) != 0
        headerOff := hdr.toNat, breakOff := brk.toNat, endOff := endOff.toNat
      })⟩, o)
    | 5 =>
      let (sIdx, o) ← skRdU16 b o; let (sLim, o) ← skRdU16 b o; let (sBase, o) ← skRdU16 b o
      let (sCnt, o) ← skRdU16 b o; let (maskBit, o) ← skRdU64 b o; let (maskCnt, o) ← skRdU64 b o
      let (hdr, o) ← skRdU32 b o; let (ex, o) ← skRdU32 b o
      pure (⟨fnIdx, .indirectScan (.u32U32Count (IndU32U32CountDesc.ofWatchCount {
        sIdx := sIdx, sLim := sLim, sBase := sBase, sCnt := sCnt, maskBit := maskBit
        maskCnt := maskCnt, headerOff := hdr.toNat, exitOff := ex.toNat }))⟩, o)
    | 6 =>
      let (sP, o) ← skRdU16 b o; let (sQ, o) ← skRdU16 b o; let (sEnd, o) ← skRdU16 b o
      let (sWstk, o) ← skRdU16 b o; let (sVals, o) ← skRdU16 b o; let (sW0, o) ← skRdU16 b o
      let (sCref, o) ← skRdU16 b o; let (sBlk, o) ← skRdU16 b o; let (sVptr, o) ← skRdU16 b o
      let (sBv, o) ← skRdU16 b o; let (binMask, o) ← skRdU64 b o; let (litMask, o) ← skRdU64 b o
      let (hdr, o) ← skRdU32 b o; let (lu, o) ← skRdU32 b o; let (bu, o) ← skRdU32 b o
      let (en, o) ← skRdU32 b o
      pure (⟨fnIdx, .indirectScan (.i32AbsScan (IndI32AbsScanDesc.ofWatchSkip {
        sP := sP, sQ := sQ, sEnd := sEnd, sWstk := sWstk, sVals := sVals, sW0 := sW0
        sCref := sCref, sBlk := sBlk, sVptr := sVptr, sBv := sBv, binMask := binMask
        litMask := litMask, headerOff := hdr.toNat, largeUnsatOff := lu.toNat
        binUnsatOff := bu.toNat, endOff := en.toNat }))⟩, o)
    | n =>
      let (e, o) ← decodeIndExt n b o
      pure (⟨fnIdx, .indirectScan (.i32AbsClear (IndI32AbsClearDesc.ofExt e))⟩, o)
  | 7 =>
    let (sh, o) ← skRdU8 b o; let (sJ, o) ← skRdU16 b o; let (sBase, o) ← skRdU16 b o
    let (sVal, o) ← skRdU16 b o; let (sKey, o) ← skRdU16 b o; let (hdr, o) ← skRdU32 b o
    let (ex, o) ← skRdU32 b o
    if sh == 0xff then
      if ex != 0xffffffff then none
      else
        let (sPs, o) ← skRdU16 b o; let (sSc, o) ← skRdU16 b o
        let (sNvars, o) ← skRdU16 b o; let (sVsc, o) ← skRdU16 b o
        let (realEx, o) ← skRdU32 b o
        pure (⟨fnIdx, .sortShift (SortShiftDesc.ofHeapSiftUp {
          sP := sVal, sPp := sJ, sPv := sKey, sHp := sBase,
          sPs := sPs, sSc := sSc, sNvars := sNvars, sVsc := sVsc,
          headerOff := hdr.toNat, exitOff := realEx.toNat
        })⟩, o)
    else
      pure (⟨fnIdx, .sortShift {
        sJ := sJ, sBase := sBase, sVal := sVal, sKey := sKey, sh := sh
        headerOff := hdr.toNat, exitOff := ex.toNat
      }⟩, o)
  | 8 =>
    let (opB, o) ← skRdU8 b o
    match opB.toNat with
    | 0 => pure (⟨fnIdx, .float64 .add⟩, o)
    | 1 => pure (⟨fnIdx, .float64 .mul⟩, o)
    | _ => none
  | 9 =>
    let (fl, o) ← skRdU8 b o; let (sIdx, o) ← skRdU16 b o; let (sLim, o) ← skRdU16 b o
    let (sB, o) ← skRdU16 b o; let (sO, o) ← skRdU16 b o; let (sMul, o) ← skRdU16 b o
    let (sCarry, o) ← skRdU16 b o; let (sZero, o) ← skRdU16 b o; let (hdr, o) ← skRdU32 b o
    let (ex, o) ← skRdU32 b o
    pure (⟨fnIdx, .addMul {
      sIdx := sIdx, sLim := sLim, sB := sB, sO := sO
      sMul := sMul, sCarry := sCarry, sZero := sZero
      isAddMul := (fl &&& 1) != 0, unroll4 := (fl &&& 2) != 0, hasZeroInit := (fl &&& 4) != 0
      headerOff := hdr.toNat, exitOff := ex.toNat
    }⟩, o)
  | _ => none

/-- Decode `cnt` sequential `StdKernelEntry` records starting at offset `o`. -/
def decodeStdKernelsLoop (b : ByteArray) (cnt idx o : Nat) (acc : Array StdKernelEntry) :
    Option (Array StdKernelEntry × Nat) :=
  if idx < cnt then
    match decodeStdKernelEntry b o with
    | none => none
    | some (ent, o') => decodeStdKernelsLoop b cnt (idx + 1) o' (acc.push ent)
  else
    some (acc, o)
termination_by cnt - idx

end

/-! ## 6. Soundness Extraction Helpers for `Pack64StdKernelLemmas` -/

public section

theorem checkStdExits_mem {P : Prog} {fnIdx : Nat} {fn : FnInfo} {offs : List Nat}
    (h : checkStdExits P fnIdx fn offs = true) {ex : Nat} (hmem : ex ∈ offs) :
    ex < fn.codeLen.toNat ∧ fn.entry.toNat + ex < P.code.size ∧
      checkFnEntryUnique P fnIdx (fn.entry.toNat + ex) = true := by
  have hall := List.all_eq_true.mp h ex hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall; exact ⟨hall.1.1, hall.1.2, hall.2⟩

theorem checkStdKernelWord_mem {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : MemKernelDesc} (h : checkStdKernelWord P fnIdx fn pc (.mem d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkMemKernelAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2⟩

theorem checkStdKernelWord_limbAdd {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : LimbAddDesc} (h : checkStdKernelWord P fnIdx fn pc (.limbAdd d) = true) :
    let slice := extractSlice P.code fn
    let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkLimbAddAt fn slice liveIn d.headerOff = some d ∧
    limbAddSlotsInBounds fn.numSlots.toNat d = true ∧
    limbAddSlotsLive (liveIn.getD d.headerOff #[]) d = true ∧
    limbAddExitLiveSubHdr fn.numSlots.toNat (liveIn.getD d.headerOff #[])
      (liveIn.getD d.exitOff #[]) d = true := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

theorem checkStdKernelWord_scan {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : ScanKernelDesc} (h : checkStdKernelWord P fnIdx fn pc (.scan d) = true) :
    let slice := extractSlice P.code fn
    let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧
    checkStdExits P fnIdx fn (StdKernelDesc.scan d).exitOffs = true ∧
    checkScanKernelAt fn slice liveIn d.headerOff = some d ∧
    scanSlotsInBounds fn.numSlots.toNat d = true ∧
    scanSlotsLive (liveIn.getD d.headerOff #[]) d = true ∧
    scanExitLiveSubHdr fn.numSlots.toNat liveIn d = true := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2, h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

theorem checkStdKernelWord_leb128 {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : Leb128KernelDesc} (h : checkStdKernelWord P fnIdx fn pc (.leb128 d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ checkStdExits P fnIdx fn [d.doneOff, d.failOff] = true ∧
    checkLeb128KernelAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem checkStdKernelWord_memBit {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : MemBitKernelDesc} (h : checkStdKernelWord P fnIdx fn pc (.memBit d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧
    checkStdExits P fnIdx fn (StdKernelDesc.memBit d).exitOffs = true ∧
    checkMemBitKernelAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem checkStdKernelWord_indirectScan {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : IndirectScanDesc} (h : checkStdKernelWord P fnIdx fn pc (.indirectScan d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ checkStdExits P fnIdx fn d.exitOffs = true ∧
    checkIndirectScanAt fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem checkStdKernelWord_sortShift {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : SortShiftDesc} (h : checkStdKernelWord P fnIdx fn pc (.sortShift d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkSortShiftAt fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2⟩

theorem checkStdKernelWord_float64 {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {op : Float64Op} (h : checkStdKernelWord P fnIdx fn pc (.float64 op) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat ∧
    checkFloat64Canon P fnIdx op = true := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem checkStdKernelWord_addMul {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : AddMulDesc} (h : checkStdKernelWord P fnIdx fn pc (.addMul d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkAddMulAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2⟩

/-- Out-of-line borrowed-descriptor linear executor for `StdKernelDesc` (`opcode 130`).
Borrows `desc` (`@&`), threads `hi` and `mem` linearly through all mutating and frame-writing
kernels (`0 lean_inc` on `desc` / `v_mem` / `v_hi`), and returns relative exit PC on `.ok`. -/
@[expose, noinline] def execStdKernelHi (desc : @& StdKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  match desc with
  | .mem d =>
    match execMemKernelHi d hi mem hhi with
    | .ok _ hi' mem' => .ok d.exitOff hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .limbAdd d =>
    if System.Platform.numBits == 64 then
      match execLimbAddHi d hi mem hhi with
      | .ok _ hi' mem' => .ok d.exitOff hi' mem'
      | .fallback hi' mem' => .fallback hi' mem'
    else .fallback hi mem
  | .scan d =>
    if System.Platform.numBits == 64 then
      execScanKernelHiLin d hi mem hhi
    else .fallback hi mem
  | .leb128 d =>
    match execLeb128KernelHiLin d hi mem hhi with
    | .ok ex hi' mem' => .ok (d.exitOff ex) hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .memBit d =>
    match execMemBitKernelHi d hi mem hhi with
    | .ok ex hi' mem' => .ok (d.targetOff ex) hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .indirectScan d =>
    execIndirectScanHi d hi mem hhi
  | .sortShift d =>
    match execSortShiftHi d hi mem hhi with
    | .ok _ hi' mem' => .ok d.exitOff hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .addMul d =>
    execAddMulHiCPS d hi mem hhi
      (fun hi' mem' _ => .ok d.exitOff hi' mem')
      (fun hi' mem' _ _ _ => .fallback hi' mem')
  | .float64 _ => .fallback hi mem

public theorem execStdKernelHi_addMul_eq (d : AddMulDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execStdKernelHi (.addMul d) hi mem hhi =
      match execAddMulHi d hi mem hhi with
      | some (hi', mem') => .ok d.exitOff hi' mem'
      | none => .fallback hi mem := by
  unfold execStdKernelHi; dsimp only; rw [execAddMulHiCPS_eq]; unfold addMulOutDispatch
  cases execAddMulHi d hi mem hhi <;> rfl

public theorem execStdKernelHi_fallback_eq {desc : StdKernelDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} (h : execStdKernelHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  cases desc with
  | mem d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execMemKernelHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execMemKernelHi_fallback_eq hsub
  | limbAdd d =>
    dsimp only [execStdKernelHi] at h; by_cases h64 : (System.Platform.numBits == 64) = true <;>
      simp only [h64, ↓reduceIte, Bool.false_eq_true] at h
    · cases hsub : execLimbAddHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
      exact execLimbAddHi_fallback_eq hsub
    · cases h; exact ⟨rfl, rfl⟩
  | scan d =>
    dsimp only [execStdKernelHi] at h; by_cases h64 : (System.Platform.numBits == 64) = true <;>
      simp only [h64, ↓reduceIte, Bool.false_eq_true] at h
    · exact execScanKernelHiLin_fallback_eq h
    · cases h; exact ⟨rfl, rfl⟩
  | leb128 d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execLeb128KernelHiLin d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execLeb128KernelHiLin_fallback_eq hsub
  | memBit d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execMemBitKernelHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execMemBitKernelHi_fallback_eq hsub
  | indirectScan d => dsimp only [execStdKernelHi] at h; exact execIndirectScanHi_fallback_eq h
  | sortShift d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execSortShiftHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execSortShiftHi_fallback_eq hsub
  | addMul d =>
    rw [execStdKernelHi_addMul_eq] at h
    cases hsub : execAddMulHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact ⟨rfl, rfl⟩
  | float64 _ => dsimp only [execStdKernelHi] at h; cases h; exact ⟨rfl, rfl⟩

/-! ## Zero-Allocation CPS Flat-Frame Executor for `IndirectScanDesc` (`subop = 6`) -/

/-- Non-CPS zero-allocation specialized Mode D2 (`kitten_flip_literal`) loop returning the updated
frame `ByteArray` directly (`Frame.get hi' d.sVis == vis0` iff fallback). -/
@[expose] def indLink32U8D2HiFast (d : @& IndLink32U8Desc) (link tbl skipVal sz : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (fuel : UInt32) (w prev vis : UInt64) : ByteArray :=
  if h0 : fuel == 0 then hi
  else if w == d.sent then
    let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hsW
    let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hsPrev
    (indSetSz hiSz hlim r2.1 r2.2 d.sVis vis hsVis).1
  else
    let wp0 := (w <<< 1) &&& 0xffffffff
    let p0 := link + (wp0 <<< 2)
    if h0a : indAddr4Ok sz p0 then
      let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h0a)) hsz
      let wp1 := (wp0 + 1) &&& 0xffffffff
      let p1 := link + (wp1 <<< 2)
      if h1a : indAddr4Ok sz p1 then
        let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1a)) hsz
        let vis1 := vis + 1
        let bv := wb &&& d.mask
        if bv == skipVal then
          let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hsW
          let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hsPrev
          let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis vis1 hsVis
          let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt nxt hsNxt
          let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb wb hsWb
          let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 p0 hsP0
          (indSetSz hiSz hlim r6.1 r6.2 d.sP1 p1 hsP1).1
        else
          let pv := tbl + bv
          if h2a : indAddr1Ok sz pv then
            let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
            if bvv != d.imm then
              let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hsW
              let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hsPrev
              let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis vis1 hsVis
              let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt nxt hsNxt
              let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb wb hsWb
              let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 p0 hsP0
              (indSetSz hiSz hlim r6.1 r6.2 d.sP1 p1 hsP1).1
            else
              indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim
                hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz (fuel - 1) nxt w vis1
          else hi
      else hi
    else hi
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

public theorem indLink32U8D2HiFast_size (d : IndLink32U8Desc) (link tbl skipVal sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (fuel : UInt32) (w prev vis : UInt64) :
    (indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz fuel w prev vis).size = hiSz := by
  rw [indLink32U8D2HiFast]
  by_cases h0 : (fuel == 0) = true
  · rw [dite_eq_left h0]; exact hhiSz
  · rw [dite_eq_right h0]
    split
    · exact (indSetSz hiSz hlim _ _ d.sVis _ hsVis).2
    · dsimp only; split
      · split
        · split
          · exact (indSetSz hiSz hlim _ _ d.sP1 _ hsP1).2
          · split
            · split
              · exact (indSetSz hiSz hlim _ _ d.sP1 _ hsP1).2
              · exact indLink32U8D2HiFast_size d link tbl skipVal sz mem hsz hszEq hiSz hlim
                  hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz (fuel - 1) _ _ _
            · exact hhiSz
        · exact hhiSz
      · exact hhiSz
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

@[expose] def IndLink32U8D2HiSpec (d : IndLink32U8Desc) (link tbl skipVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64) (fuel : UInt32) (w prev vis : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) : Prop :=
  let visF := Frame.get hi' d.sVis (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
    (by rw [hsz']; exact hlim)
  let wF := Frame.get hi' d.sW (by unfold Frame.SlotOk; rw [hsz']; exact hsW)
    (by rw [hsz']; exact hlim)
  (visF = vis0 → hi' = hi ∧
    indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz fuel.toNat w prev vis =
      none) ∧
  (visF ≠ vis0 →
    match indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
        fuel.toNat w prev vis with
    | none => False
    | some r =>
      r.isEnd = (wF == d.sent) ∧
      if r.isEnd then
        let r1 := indSetSz hiSz hlim hi hhiSz d.sW r.w hsW
        let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev r.prev hsPrev
        hi' = (indSetSz hiSz hlim r2.1 r2.2 d.sVis r.vis hsVis).1
      else
        let r1 := indSetSz hiSz hlim hi hhiSz d.sW r.w hsW
        let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev r.prev hsPrev
        let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis r.vis hsVis
        let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt r.nxt hsNxt
        let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb r.wb hsWb
        let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 r.p0 hsP0
        hi' = (indSetSz hiSz hlim r6.1 r6.2 d.sP1 r.p1 hsP1).1)

public theorem indLink32U8D2HiFast_spec (d : IndLink32U8Desc)
    (hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1)
    (hWNe : d.sW ≠ d.sPrev ∧ d.sW ≠ d.sVis ∧ d.sW ≠ d.sNxt ∧ d.sW ≠ d.sWb ∧
      d.sW ≠ d.sP0 ∧ d.sW ≠ d.sP1)
    (link tbl skipVal sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64)
    (hvis0Get : Frame.get hi d.sVis (by unfold Frame.SlotOk; rw [hhiSz]; exact hsVis)
      (by rw [hhiSz]; exact hlim) = vis0)
    (fuel : UInt32) (steps : Nat) (hstepBound : steps + fuel.toNat ≤ 65536)
    (w prev vis : UInt64) (hvisEq : vis = vis0 + UInt64.ofNat steps)
    (hStart : steps = 0 → w ≠ d.sent) :
    IndLink32U8D2HiSpec d link tbl skipVal mem hsz hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz vis0 fuel w prev vis
      (indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz fuel w prev vis)
      (indLink32U8D2HiFast_size d link tbl skipVal sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz fuel w prev vis) := by
  have hUnf := indLink32U8D2HiFast.eq_1 d link tbl skipVal sz mem hsz hszEq hiSz hlim
    hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz fuel w prev vis
  unfold IndLink32U8D2HiSpec; dsimp only
  by_cases h0 : (fuel == 0) = true
  · simp only [dite_eq_left h0] at hUnf
    have hf : fuel.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    simp only [hUnf, hvis0Get, hf]; exact ⟨fun _ => ⟨trivial, rfl⟩, fun h => absurd rfl h⟩
  · simp only [dite_eq_right h0] at hUnf
    have hfEq : fuel.toNat = (fuel - 1).toNat + 1 := ind_u32_sub1_eq h0
    by_cases hsent : (w == d.sent) = true
    · simp only [ite_eq_left hsent] at hUnf
      simp only [hUnf, indSetSz_get_self, indSetSz_get_other hWNe.2.1.symm (hs2 := hsW),
        indSetSz_get_other hWNe.1.symm (hs2 := hsW)]
      have hpos : 1 ≤ steps := by
        cases steps with
        | zero => exact absurd (beq_iff_eq.mp hsent) (hStart rfl)
        | succ _ => omega
      have hvisNe : vis ≠ vis0 := hvisEq ▸ ind_vis_add_ne hpos (by omega)
      have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
          fuel.toNat w prev vis = some ⟨true, w, prev, vis, 0, 0, 0, 0, 0, 0, 0⟩ := by
        rw [hfEq]; conv => lhs; unfold indLink32U8Core
        simp only [Bool.true_and, hsent, ↓reduceIte]
      rw [hcore]; refine ⟨fun h => absurd h hvisNe, fun _ => ?_⟩
      simp only [hsent, ↓reduceIte, and_self]
    · simp only [ite_eq_right hsent] at hUnf
      have hvis1Eq : vis + 1 = vis0 + UInt64.ofNat (steps + 1) := by
        rw [hvisEq]; apply UInt64.toNat.inj
        have h1u : (1 : UInt64).toNat = 1 := rfl
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat', h1u]
        rw [Nat.mod_eq_of_lt (a := steps) (by omega),
          Nat.mod_eq_of_lt (a := steps + 1) (by omega),
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hvis1Ne : vis + 1 ≠ vis0 := hvis1Eq ▸ ind_vis_add_ne (by omega) (by omega)
      let wp0 := (w <<< 1) &&& 0xffffffff
      let p0 := link + (wp0 <<< 2)
      by_cases h0a : indAddr4Ok sz p0 = true
      · rw [dite_eq_left h0a] at hUnf
        let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h0a)) hsz
        let wp1 := (wp0 + 1) &&& 0xffffffff
        let p1 := link + (wp1 <<< 2)
        by_cases h1a : indAddr4Ok sz p1 = true
        · rw [dite_eq_left h1a] at hUnf
          let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1a)) hsz
          let bv := wb &&& d.mask
          by_cases hsk : (bv == skipVal) = true
          · rw [ite_eq_left hsk] at hUnf
            simp only [hUnf, indSetSz_get_self,
              indSetSz_get_other hVisNe.2.2.2.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.1.symm (hs2 := hsVis),
              indSetSz_get_other hWNe.2.2.2.2.2.symm (hs2 := hsW),
              indSetSz_get_other hWNe.2.2.2.2.1.symm (hs2 := hsW),
              indSetSz_get_other hWNe.2.2.2.1.symm (hs2 := hsW),
              indSetSz_get_other hWNe.2.2.1.symm (hs2 := hsW),
              indSetSz_get_other hWNe.2.1.symm (hs2 := hsW),
              indSetSz_get_other hWNe.1.symm (hs2 := hsW)]
            have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
                fuel.toNat w prev vis =
                some ⟨false, w, prev, vis + 1, nxt, wb, p0, p1, bv, 0, 0⟩ := by
              rw [hfEq]; conv => lhs; unfold indLink32U8Core
              simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
              rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), ite_eq_left hsk]
            rw [hcore]; refine ⟨fun h => absurd h hvis1Ne, fun _ => ?_⟩
            exact ⟨(Bool.eq_false_iff.mpr hsent).symm, rfl⟩
          · rw [ite_eq_right hsk] at hUnf
            let pv := tbl + bv
            by_cases h2a : indAddr1Ok sz pv = true
            · rw [dite_eq_left h2a] at hUnf
              let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
              have h2a' : indAddr1Ok mem.size.toUInt64 pv = true := by rw [← hszEq]; exact h2a
              by_cases hne : (bvv != d.imm) = true
              · rw [ite_eq_left hne] at hUnf
                simp only [hUnf, indSetSz_get_self,
                  indSetSz_get_other hVisNe.2.2.2.symm (hs2 := hsVis),
                  indSetSz_get_other hVisNe.2.2.1.symm (hs2 := hsVis),
                  indSetSz_get_other hVisNe.2.1.symm (hs2 := hsVis),
                  indSetSz_get_other hVisNe.1.symm (hs2 := hsVis),
                  indSetSz_get_other hWNe.2.2.2.2.2.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.2.2.2.2.1.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.2.2.2.1.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.2.2.1.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.2.1.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.1.symm (hs2 := hsW)]
                have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem
                    hsz fuel.toNat w prev vis =
                    some ⟨false, w, prev, vis + 1, nxt, wb, p0, p1, bv, pv, bvv⟩ := by
                  rw [hfEq]; conv => lhs; unfold indLink32U8Core
                  simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
                  rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), ite_eq_right hsk,
                    dite_eq_left h2a', ite_eq_left hne]
                rw [hcore]; refine ⟨fun h => absurd h hvis1Ne, fun _ => ?_⟩
                exact ⟨(Bool.eq_false_iff.mpr hsent).symm, rfl⟩
              · rw [ite_eq_right hne] at hUnf
                have hrec := indLink32U8D2HiFast_spec d hVisNe hWNe link tbl skipVal sz mem hsz
                  hszEq hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz vis0 hvis0Get
                  (fuel - 1) (steps + 1) (by omega) nxt w (vis + 1) hvis1Eq (fun h => by omega)
                have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem
                    hsz fuel.toNat w prev vis =
                    indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
                      (fuel - 1).toNat nxt w (vis + 1) := by
                  rw [hfEq]; conv => lhs; unfold indLink32U8Core
                  simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
                  rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), ite_eq_right hsk,
                    dite_eq_left h2a', ite_eq_right hne]
                unfold IndLink32U8D2HiSpec at hrec; simp only [hUnf, hcore]; exact hrec
            · rw [dite_eq_right h2a] at hUnf
              have h2a' : ¬ indAddr1Ok mem.size.toUInt64 pv = true := by rw [← hszEq]; exact h2a
              have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem
                  hsz fuel.toNat w prev vis = none := by
                rw [hfEq]; conv => lhs; unfold indLink32U8Core
                simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
                rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), ite_eq_right hsk,
                  dite_eq_right h2a']
              simp only [hUnf, hvis0Get, hcore]
              exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
        · rw [dite_eq_right h1a] at hUnf
          have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
              fuel.toNat w prev vis = none := by
            rw [hfEq]; conv => lhs; unfold indLink32U8Core
            simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
            rw [dite_eq_left (hszEq ▸ h0a), dite_eq_right (hszEq ▸ h1a)]
          simp only [hUnf, hvis0Get, hcore]
          exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
      · rw [dite_eq_right h0a] at hUnf
        have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
            fuel.toNat w prev vis = none := by
          rw [hfEq]; conv => lhs; unfold indLink32U8Core
          simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_right (hszEq ▸ h0a)]
        simp only [hUnf, hvis0Get, hcore]
        exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

@[expose, inline] def execIndU32U8HiCPS {α : Type} (d : @& IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndU32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndU32U8Hi d hi mem hhi = .fallback hi' mem' → α) : α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sIdx
      (fun h => kFail hi mem (by unfold execIndU32U8Hi; simp only [hsz, h, ↓reduceDIte]))
      fun i0 hsIdx hi0 =>
    withIndSlotU hi hhi d.sLim
      (fun h => kFail hi mem (by unfold execIndU32U8Hi; simp only [hsz, hsIdx, h, ↓reduceDIte]))
      fun lim hsLim hlim =>
    withIndSlotU hi hhi d.sArr (fun h => kFail hi mem (by
        unfold execIndU32U8Hi; simp only [hsz, hsIdx, hsLim, h, ↓reduceDIte])) fun arr hsArr harr =>
    withIndSlotU hi hhi d.sTbl (fun h => kFail hi mem (by
        unfold execIndU32U8Hi; simp only [hsz, hsIdx, hsLim, hsArr, h, ↓reduceDIte]))
      fun tbl hsTbl htbl =>
    if hsCandU : indSlotByteOkU hi.usize d.sCand.toUSize then
      have hsCand : d.sCand.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsCandU
      let runWithOff (off : UInt64)
          (hoff : (d.sOff? = none ∧ off = 0) ∨
            (∃ (sO : Slot) (hO : sO.toNat * 8 + 7 < hi.size),
              d.sOff? = some sO ∧ off = Frame.get hi sO hO hhi)) : α :=
        let failA (hN : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
            mem hsz i0 = none) : α :=
          kFail hi mem (by
            unfold execIndU32U8Hi
            rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
            · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                ← harr, ← htbl, hso] at hN ⊢; rw [hN]
            · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                ← harr, ← htbl, hso, hO] at hN ⊢; rw [hN])
        let finishA (found : Bool) (iF candF vF : UInt64)
            (hO' : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
              mem hsz i0 = some (found, iF, candF, vF)) : α :=
          match hsv : d.sVal? with
          | none =>
            let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hsIdx
            let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hsCand
            let ex := if found then d.foundOff else d.exitOff
            kOk (USize.ofNat ex) r2.1 mem ⟨ex, rfl, by
              unfold execIndU32U8Hi
              rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
              · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                  ← harr, ← htbl, hso] at hO' ⊢; rw [hO']; dsimp only; rw [hsv]
              · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                  ← harr, ← htbl, hso, hO] at hO' ⊢; rw [hO']; dsimp only; rw [hsv]⟩
          | some sV =>
            if hsVU : indSlotByteOkU hi.usize sV.toUSize then
              have hsV : sV.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsVU
              let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hsIdx
              let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hsCand
              let r3 := indSetSz hi.size hhi r2.1 r2.2 sV vF hsV
              let ex := if found then d.foundOff else d.exitOff
              kOk (USize.ofNat ex) r3.1 mem ⟨ex, rfl, by
                unfold execIndU32U8Hi
                rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
                · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                    ← harr, ← htbl, hso] at hO' ⊢
                  rw [hO']; dsimp only; rw [hsv]; dsimp only; rw [dite_eq_left hsV]
                · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                    ← harr, ← htbl, hso, hO] at hO' ⊢
                  rw [hO']; dsimp only; rw [hsv]; dsimp only; rw [dite_eq_left hsV]⟩
            else kFail hi mem (by
              have hnv : ¬ sV.toNat * 8 + 7 < hi.size :=
                fun h => hsVU ((indSlotByteOkU_iff hhi).mpr h)
              unfold execIndU32U8Hi
              rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
              · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                  ← harr, ← htbl, hso] at hO' ⊢
                rw [hO']; dsimp only; rw [hsv]; dsimp only; exact dite_eq_right hnv
              · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                  ← harr, ← htbl, hso, hO] at hO' ⊢
                rw [hO']; dsimp only; rw [hsv]; dsimp only; exact dite_eq_right hnv)
        if hfast : i0 < lim && lim < 0xffffffffffffffff then
          have ⟨hlti, hlimMax⟩ : i0 < lim ∧ lim < 0xffffffffffffffff := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hfast
          let szU64 := mem.usize.toUInt64
          have hszEq := ind_usize_toUInt64 hsz
          let iF := indU32U8IdxFast d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
            szU64 mem hsz hszEq i0
          have hsp := indU32U8IdxFast_spec d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
            szU64 mem hsz hszEq i0 hlti hlimMax
          if hlt : iF < lim then
            let a4 := indU32Addr arr (if d.sOff?.isSome then off + iF else iF)
            have h4 := hsp.1 hlt
            let candF := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
            have h1 := hsp.2.1 hlt h4
            let vF := ld1 mem (tbl + candF).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
            finishA true iF candF vF (hsp.2.2.1 hlt h4 h1)
          else if heq : iF == lim then
            have hlimEq : iF = lim := beq_iff_eq.mp heq
            let a4 := indU32Addr arr (if d.sOff?.isSome then off + (lim - 1) else lim - 1)
            have h4 := hsp.2.2.2.1 hlimEq
            let candF := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
            have h1 := hsp.2.2.2.2.1 hlimEq h4
            let vF := ld1 mem (tbl + candF).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
            finishA false lim candF vF (hsp.2.2.2.2.2.1 hlimEq h4 h1)
          else failA (hsp.2.2.2.2.2.2 hlt (fun h => heq (beq_iff_eq.mpr h)))
        else
          match hm : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
              mem hsz i0 with
          | none => failA hm
          | some (found, iF, candF, vF) => finishA found iF candF vF hm
      match hso : d.sOff? with
      | none => runWithOff 0 (Or.inl ⟨hso, rfl⟩)
      | some sO =>
        withIndSlotU hi hhi sO
          (fun h => kFail hi mem (by
            unfold execIndU32U8Hi
            simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, hso, h]))
          fun off hO hv => runWithOff off (Or.inr ⟨sO, hO, hso, hv⟩)
    else kFail hi mem (by
      have hn : ¬ d.sCand.toNat * 8 + 7 < hi.size :=
        fun h => hsCandU ((indSlotByteOkU_iff hhi).mpr h)
      unfold execIndU32U8Hi; simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hn, ↓reduceDIte])
  else kFail hi mem (by unfold execIndU32U8Hi; simp only [hsz, ↓reduceDIte])

@[expose, noinline] def indI32AbsScanCoreCold (vb : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (p0 lit320 : UInt64) :
    Option (IndAbsExit × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz 65536 p0 lit320

@[expose, inline] def execIndI32AbsScanHiCPS {α : Type} (d : @& IndI32AbsScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndI32AbsScanHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndI32AbsScanHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sP
      (fun h => kFail hi mem (by unfold execIndI32AbsScanHi; simp only [hsz, h, ↓reduceDIte]))
      fun p0 hsP hp0 =>
    withIndSlotU hi hhi d.sVb
      (fun h => kFail hi mem (by unfold execIndI32AbsScanHi; simp only [hsz, hsP, h, ↓reduceDIte]))
      fun vb hsVb hvb =>
    withIndSlotU hi hhi d.sLit32
      (fun h => kFail hi mem (by
        unfold execIndI32AbsScanHi; simp only [hsz, hsP, hsVb, h, ↓reduceDIte]))
      fun lit320 hsL32 hlit320 =>
    if hsLitU : indSlotByteOkU hi.usize d.sLit.toUSize then
      if hsSignU : indSlotByteOkU hi.usize d.sSign.toUSize then
        if hsIdxU : indSlotByteOkU hi.usize d.sIdx.toUSize then
          if hsValOutU : indSlotByteOkU hi.usize d.sValOut.toUSize then
            have hsLit : d.sLit.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsLitU
            have hsSign : d.sSign.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsSignU
            have hsIdx : d.sIdx.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsIdxU
            have hsValOut : d.sValOut.toNat * 8 + 7 < hi.size :=
              (indSlotByteOkU_iff hhi).mp hsValOutU
            let runAbs (hasUnit : Bool) (unitVal : UInt64)
                (huEq : (d.sUnit? = none ∧ hasUnit = false) ∨
                  (∃ (sU : Slot) (hU : sU.toNat * 8 + 7 < hi.size),
                    d.sUnit? = some sU ∧ hasUnit = true ∧
                    unitVal = Frame.get hi sU hU hhi)) : α :=
              let failAbs (hN : indI32AbsScanCore vb (if hasUnit then some unitVal else none)
                  mem hsz 65536 p0 lit320 = none) : α :=
                kFail hi mem (by
                  unfold execIndI32AbsScanHi
                  rcases huEq with ⟨hsu, rfl⟩ | ⟨sU, hU, hsu, rfl, rfl⟩
                  · simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                      ← hp0, ← hvb, ← hlit320, hsu, Bool.false_eq_true, ↓reduceIte] at hN ⊢
                    rw [hN]
                  · simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                      ← hp0, ← hvb, ← hlit320, hsu, hU, ↓reduceIte] at hN ⊢
                    rw [hN])
              let finishAbs (ex : IndAbsExit) (pF lit32F litF signF idxF valOutF : UInt64)
                  (hO : indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz
                    65536 p0 lit320 = some (ex, pF, lit32F, litF, signF, idxF, valOutF)) : α :=
                let r1 := indSetSz hi.size hhi hi rfl d.sLit32 lit32F hsL32
                let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sLit litF hsLit
                let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sSign signF hsSign
                let r4 := indSetSz hi.size hhi r3.1 r3.2 d.sIdx idxF hsIdx
                let r5 := indSetSz hi.size hhi r4.1 r4.2 d.sValOut valOutF hsValOut
                let r6 := indSetSz hi.size hhi r5.1 r5.2 d.sP pF hsP
                have hBase : execIndI32AbsScanHi d hi mem hhi =
                    match ex with
                    | .nonNeg => .ok d.nonNegOff r6.1 mem
                    | .zero =>
                      .ok d.zeroOff (indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hsL32).1 mem
                    | .fail =>
                      .ok d.failOff
                        (indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hsL32).1 mem := by
                  unfold execIndI32AbsScanHi
                  rcases huEq with ⟨hsu, rfl⟩ | ⟨sU, hU, hsu, rfl, rfl⟩
                  · simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                      ← hp0, ← hvb, ← hlit320, hsu, Bool.false_eq_true, ↓reduceIte] at hO ⊢
                    rw [hO]; dsimp only; cases ex <;> rfl
                  · simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                      ← hp0, ← hvb, ← hlit320, hsu, hU, ↓reduceIte] at hO ⊢
                    rw [hO]; dsimp only; cases ex <;> rfl
                match ex with
                | .nonNeg => kOk (USize.ofNat d.nonNegOff) r6.1 mem ⟨d.nonNegOff, rfl, hBase⟩
                | .zero =>
                  let r7 := indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hsL32
                  kOk (USize.ofNat d.zeroOff) r7.1 mem ⟨d.zeroOff, rfl, hBase⟩
                | .fail =>
                  let r7 := indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hsL32
                  kOk (USize.ofNat d.failOff) r7.1 mem ⟨d.failOff, rfl, hBase⟩
              if hpMax : p0 < 0xfffffffffff00000 then
                let szU64 := mem.usize.toUInt64
                have hszEq := ind_usize_toUInt64 hsz
                let pF := indI32AbsScanPtrFast vb szU64 hasUnit unitVal mem hsz hszEq 65536
                  p0 lit320
                have hsp := indI32AbsScanPtrFast_spec vb szU64 hasUnit unitVal mem hsz hszEq
                  65536 p0 lit320 p0 lit320 (UInt64.le_refl p0) (by
                    have : p0.toNat < 0xfffffffffff00000 := hpMax
                    have h65 : (65536 : UInt32).toNat = 65536 := rfl; omega)
                  (fun _ => rfl) (fun h => absurd rfl h) (fun h => absurd rfl h)
                if hfail : pF == 0xffffffffffffffff then
                  failAbs (hsp.1 (beq_iff_eq.mp hfail))
                else
                  have hneF : pF ≠ 0xffffffffffffffff := fun h => hfail (beq_iff_eq.mpr h)
                  have h4F := hsp.2.1 hneF
                  let lit32F := if hpeq : pF == p0 then lit320
                    else ld4 mem pF.toUSize
                      (indAddr4Ok_lt hsz (hszEq ▸ h4F (by simpa using hpeq))) hsz
                  let lit := indSext32 lit32F
                  let sign := indAshr63 lit
                  let idx := vb + ((lit ^^^ sign) - sign)
                  have h1F := hsp.2.2.1 hneF h4F
                  let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1F))
                  let valOut := (indSext8 raw ^^^ sign) - sign
                  let p1 := pF + 4
                  have hEq := hsp.2.2.2 hneF h4F h1F
                  if hneg : indIsNeg64 valOut then
                    if hu : hasUnit && unitVal == 0 - lit then
                      finishAbs .fail p1 (0 - lit) lit sign idx valOut (by
                        have h65 : (65536 : UInt32).toNat = 65536 := rfl
                        rw [h65] at hEq; rw [hEq, ite_eq_left hneg, ite_eq_left hu])
                    else
                      finishAbs .zero p1 0 lit sign idx valOut (by
                        have h65 : (65536 : UInt32).toNat = 65536 := rfl
                        rw [h65] at hEq; rw [hEq, ite_eq_left hneg, ite_eq_right hu])
                  else
                    finishAbs .nonNeg p1 lit32F lit sign idx valOut (by
                      have h65 : (65536 : UInt32).toNat = 65536 := rfl
                      rw [h65] at hEq; rw [hEq, ite_eq_right hneg])
              else
                match hm : indI32AbsScanCoreCold vb hasUnit unitVal mem hsz p0 lit320 with
                | none => failAbs hm
                | some (ex, pF, l32, l, s, ix, vo) => finishAbs ex pF l32 l s ix vo hm
            match hsu : d.sUnit? with
            | none => runAbs false 0 (Or.inl ⟨hsu, rfl⟩)
            | some sU =>
              withIndSlotU hi hhi sU
                (fun h => kFail hi mem (by
                  unfold execIndI32AbsScanHi
                  simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                    hsu, h]))
                fun u hU hv => runAbs true u (Or.inr ⟨sU, hU, hsu, rfl, hv⟩)
          else kFail hi mem (by
            have hn : ¬ d.sValOut.toNat * 8 + 7 < hi.size :=
              fun h => hsValOutU ((indSlotByteOkU_iff hhi).mpr h)
            have hsLit := (indSlotByteOkU_iff hhi).mp hsLitU
            have hsSign := (indSlotByteOkU_iff hhi).mp hsSignU
            have hsIdx := (indSlotByteOkU_iff hhi).mp hsIdxU
            unfold execIndI32AbsScanHi
            simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hn, ↓reduceDIte])
        else kFail hi mem (by
          have hn : ¬ d.sIdx.toNat * 8 + 7 < hi.size :=
            fun h => hsIdxU ((indSlotByteOkU_iff hhi).mpr h)
          have hsLit := (indSlotByteOkU_iff hhi).mp hsLitU
          have hsSign := (indSlotByteOkU_iff hhi).mp hsSignU
          unfold execIndI32AbsScanHi
          simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hn, ↓reduceDIte])
      else kFail hi mem (by
        have hn : ¬ d.sSign.toNat * 8 + 7 < hi.size :=
          fun h => hsSignU ((indSlotByteOkU_iff hhi).mpr h)
        have hsLit := (indSlotByteOkU_iff hhi).mp hsLitU
        unfold execIndI32AbsScanHi
        simp only [hsz, hsP, hsVb, hsL32, hsLit, hn, ↓reduceDIte])
    else kFail hi mem (by
      have hn : ¬ d.sLit.toNat * 8 + 7 < hi.size :=
        fun h => hsLitU ((indSlotByteOkU_iff hhi).mpr h)
      unfold execIndI32AbsScanHi; simp only [hsz, hsP, hsVb, hsL32, hn, ↓reduceDIte])
  else kFail hi mem (by unfold execIndI32AbsScanHi; simp only [hsz, ↓reduceDIte])

@[expose, inline] def execIndI32AbsClearHiCPS {α : Type} (d : @& IndI32AbsClearDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndI32AbsClearHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndI32AbsClearHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sP
      (fun h => kFail hi mem (by unfold execIndI32AbsClearHi; simp only [hsz, h, ↓reduceDIte]))
      fun p0 hsP hp0 =>
    withIndSlotU hi hhi d.sEnd
      (fun h => kFail hi mem (by unfold execIndI32AbsClearHi; simp only [hsz, hsP, h, ↓reduceDIte]))
      fun pEnd hsEnd hpEnd =>
    withIndSlotU hi hhi d.sVb
      (fun h => kFail hi mem (by
        unfold execIndI32AbsClearHi; simp only [hsz, hsP, hsEnd, h, ↓reduceDIte]))
      fun vb hsVb hvb =>
    let szU64 := mem.usize.toUInt64
    have hszEq : szU64 = mem.size.toUInt64 := ind_usize_toUInt64 hsz
    if hord : p0 < pEnd && pEnd ≤ szU64 && ((pEnd - p0) &&& 3) == 0 then
      have hord' : (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true :=
        hszEq ▸ hord
      have hparts : p0 < pEnd ∧ pEnd.toNat ≤ mem.size ∧ (pEnd.toNat - p0.toNat) % 4 = 0 := by
        have husz : USize.size ≤ 2 ^ 64 := USize.size_le
        have hszNat : mem.size.toUInt64.toNat = mem.size := by
          rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hord'
        have hlt : p0 < pEnd := hord'.1.1
        have hle : p0 ≤ pEnd := UInt64.le_of_lt hlt
        have hend : pEnd.toNat ≤ mem.size := by
          have : pEnd.toNat ≤ mem.size.toUInt64.toNat := hord'.1.2; omega
        have hsub : (pEnd - p0).toNat = pEnd.toNat - p0.toNat := UInt64.toNat_sub_of_le pEnd p0 hle
        have hm4 : (pEnd.toNat - p0.toNat) % 4 = 0 := by
          have heq := congrArg UInt64.toNat hord'.2
          rw [UInt64.toNat_and, hsub] at heq
          change ((pEnd.toNat - p0.toNat) &&& (2 ^ 2 - 1)) = 0 at heq
          rwa [Nat.and_two_pow_sub_one_eq_mod] at heq
        exact ⟨hlt, hend, hm4⟩
      if hchk : indAbsClearCheck p0 pEnd vb mem hsz hparts.2.1 p0 hparts.2.2 then
        let mem' := indAbsClearExec pEnd vb p0 mem hsz hparts.2.1 hparts.2.2
          (indAbsClearSafe_init p0 pEnd vb mem hsz hparts.2.1 hparts.2.2 hchk)
        let hi' := Frame.set hi d.sP pEnd hsP hhi
        kOk (USize.ofNat d.exitOff) hi' mem' ⟨d.exitOff, rfl, by
          unfold execIndI32AbsClearHi
          simp only [hsz, hsP, hsEnd, hsVb, ↓reduceDIte, ← hp0, ← hpEnd, ← hvb, hord']
          exact dite_eq_left hchk⟩
      else kFail hi mem (by
        unfold execIndI32AbsClearHi
        simp only [hsz, hsP, hsEnd, hsVb, ↓reduceDIte, ← hp0, ← hpEnd, ← hvb, hord']
        exact dite_eq_right hchk)
    else kFail hi mem (by
      have hno : ¬ (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true :=
        hszEq ▸ hord
      unfold execIndI32AbsClearHi
      simp only [hsz, hsP, hsEnd, hsVb, ↓reduceDIte, ← hp0, ← hpEnd, ← hvb]
      exact dite_eq_right hno)
  else kFail hi mem (by unfold execIndI32AbsClearHi; simp only [hsz, ↓reduceDIte])

@[expose, inline] def execIndU32U32CountHiCPS {α : Type} (d : @& IndU32U32CountDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndU32U32CountHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndU32U32CountHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sIdx (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, h, ↓reduceDIte])) fun i0 hsIdx hi0 =>
    withIndSlotU hi hhi d.sLim (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, hsIdx, h, ↓reduceDIte])) fun lim hsLim hlim =>
    withIndSlotU hi hhi d.sBase1 (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, hsIdx, hsLim, h, ↓reduceDIte]))
      fun b1 hsB1 hb1 =>
    withIndSlotU hi hhi d.sOff1 (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, hsIdx, hsLim, hsB1, h, ↓reduceDIte]))
      fun o1 hsO1 ho1 =>
    withIndSlotU hi hhi d.sBound (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, hsIdx, hsLim, hsB1, hsO1, h, ↓reduceDIte]))
      fun bnd hsBnd hbnd =>
    withIndSlotU hi hhi d.sBase2 (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi
        simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, h, ↓reduceDIte])) fun b2 hsB2 hb2 =>
    withIndSlotU hi hhi d.sOff2 (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi
        simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, h, ↓reduceDIte])) fun o2 hsO2 ho2 =>
    withIndSlotU hi hhi d.sAcc (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi
        simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, h, ↓reduceDIte]))
      fun acc0 hsAcc hacc =>
    if hdisj : d.sIdx != d.sAcc then
      have hneS : d.sIdx ≠ d.sAcc := bne_iff_ne.mp hdisj
      let szU64 := mem.usize.toUInt64
      have hszEq := ind_usize_toUInt64 hsz
      let hi' := indU32U32CountHiFast d.sIdx d.sAcc b1 o1 bnd b2 o2 d.imm d.maskAcc lim szU64
        mem hsz hszEq hi.size hhi hsIdx hsAcc hi rfl i0 acc0
      have hsz' := indU32U32CountHiFast_size d.sIdx d.sAcc b1 o1 bnd b2 o2 d.imm d.maskAcc lim szU64
        mem hsz hszEq hi.size hhi hsIdx hsAcc hi rfl i0 acc0
      have hsp := indU32U32CountHiFast_spec d.sIdx d.sAcc hneS b1 o1 bnd b2 o2 d.imm d.maskAcc lim
        szU64 mem hsz hszEq hi.size hhi hsIdx hsAcc hi rfl i0 i0 acc0 hi0.symm (UInt64.le_refl i0)
      let iF := Frame.get hi' d.sIdx (by unfold Frame.SlotOk; rw [hsz']; exact hsIdx)
        (by rw [hsz']; exact hhi)
      if hsame : iF == i0 then
        kFail hi' mem (by
          have ⟨hhiEq, hN⟩ := hsp.1 (beq_iff_eq.mp hsame)
          dsimp only [hi']; rw [hhiEq]; unfold execIndU32U32CountHi
          simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc, ↓reduceDIte,
            ← hi0, ← hlim, ← hb1, ← ho1, ← hbnd, ← hb2, ← ho2, ← hacc, hN])
      else
        have hneF : iF ≠ i0 := fun h => hsame (beq_iff_eq.mpr h)
        have h1 := hsp.2.1 hneF
        let c := ld4 mem (indU32Addr b1 (o1 + (iF - 1))).toUSize
          (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz
        let ex := if c < bnd then d.exitHitOff else d.exitSkipOff
        kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, by
          have hm := hsp.2.2 hneF h1
          unfold execIndU32U32CountHi
          simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc, ↓reduceDIte,
            ← hi0, ← hlim, ← hb1, ← ho1, ← hbnd, ← hb2, ← ho2, ← hacc]
          cases hcore : indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hsz i0 acc0 with
          | none => simp only [hcore] at hm
          | some val =>
            rcases val with ⟨hitC, iC, accC⟩
            simp only [hcore] at hm
            rcases hm with ⟨hHitEq, hHiEq⟩
            have hHit' : hitC = decide (c < bnd) := hHitEq
            have hEx : (if hitC then d.exitHitOff else d.exitSkipOff) = ex := by
              rw [hHit']; dsimp only [ex]
              by_cases hc : c < bnd <;> simp [hc]
            have hOkEq : ∀ {a b : Nat} {x y : ByteArray}, a = b → x = y →
                KernelLinOut.ok a x mem = KernelLinOut.ok b y mem := by
              intro _ _ _ _ h1 h2; rw [h1, h2]
            exact hOkEq hEx hHiEq.symm⟩
    else
      match hm : indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hsz i0 acc0 with
      | none => kFail hi mem (by
        unfold execIndU32U32CountHi
        simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc, ↓reduceDIte,
          ← hi0, ← hlim, ← hb1, ← ho1, ← hbnd, ← hb2, ← ho2, ← hacc, hm])
      | some (hit, iF, accF) =>
        let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hsIdx
        let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sAcc accF hsAcc
        let ex := if hit then d.exitHitOff else d.exitSkipOff
        kOk (USize.ofNat ex) r2.1 mem ⟨ex, rfl, by
          unfold execIndU32U32CountHi
          simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc, ↓reduceDIte,
            ← hi0, ← hlim, ← hb1, ← ho1, ← hbnd, ← hb2, ← ho2, ← hacc, hm]; rfl⟩
  else kFail hi mem (by unfold execIndU32U32CountHi; simp only [hsz, ↓reduceDIte])

@[expose, noinline] def execIndLink32U8HiOut (d : @& IndLink32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  execIndLink32U8Hi d hi mem hhi

@[expose, inline] def execIndLink32U8ColdCPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  match hm : execIndLink32U8HiOut d hi mem hhi with
  | .ok ex hi' mem' => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, hm⟩
  | .fallback hi' mem' => kFail hi' mem' hm

private theorem execIndLink32U8ColdCPS_eq {α : Type} {d : IndLink32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size}
    {kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α}
    {kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α} :
    execIndLink32U8ColdCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndLink32U8ColdCPS execIndLink32U8HiOut
  split
  · exact indLinOutDispatch_okEx kOk kFail _
  · exact indLinOutDispatch_fallback kOk kFail _

@[expose, inline] def execIndLink32U8HiCPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sW
      (fun h => kFail hi mem (by unfold execIndLink32U8Hi; simp only [hsz, h, ↓reduceDIte]))
      fun w0 hsW hw0 =>
    withIndSlotU hi hhi d.sPrev
      (fun h => kFail hi mem (by unfold execIndLink32U8Hi; simp only [hsz, hsW, h, ↓reduceDIte]))
      fun prev0 hsPrev hprev0 =>
    withIndSlotU hi hhi d.sVis
      (fun h => kFail hi mem (by
        unfold execIndLink32U8Hi; simp only [hsz, hsW, hsPrev, h, ↓reduceDIte]))
      fun vis0 hsVis hvis0 =>
    withIndSlotU hi hhi d.sLink
      (fun h => kFail hi mem (by
        unfold execIndLink32U8Hi; simp only [hsz, hsW, hsPrev, hsVis, h, ↓reduceDIte]))
      fun link hsLink hlink =>
    withIndSlotU hi hhi d.sTbl
      (fun h => kFail hi mem (by
        unfold execIndLink32U8Hi; simp only [hsz, hsW, hsPrev, hsVis, hsLink, h, ↓reduceDIte]))
      fun tbl hsTbl htbl =>
    if hsNxtU : indSlotByteOkU hi.usize d.sNxt.toUSize then
      if hsWbU : indSlotByteOkU hi.usize d.sWb.toUSize then
        if hsP0U : indSlotByteOkU hi.usize d.sP0.toUSize then
          if hsP1U : indSlotByteOkU hi.usize d.sP1.toUSize then
            have hsNxt : d.sNxt.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsNxtU
            have hsWb : d.sWb.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsWbU
            have hsP0 : d.sP0.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsP0U
            have hsP1 : d.sP1.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsP1U
            let szU64 := mem.usize.toUInt64
            have hszEq := ind_usize_toUInt64 hsz
            let kColdLink (_ : Unit) : α := execIndLink32U8ColdCPS d hi mem hhi kOk kFail
            if htop : d.isTopTested then
              if hsent0 : w0 == d.sent then
                match hsk : d.sSkip? with
                | none =>
                  let r1 := indSetSz hi.size hhi hi rfl d.sW w0 hsW
                  let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sPrev prev0 hsPrev
                  let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sVis vis0 hsVis
                  kOk (USize.ofNat d.endOff) r3.1 mem ⟨d.endOff, rfl, by
                    unfold execIndLink32U8Hi
                    simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hsP1,
                      ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk, htop]
                    have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent none mem hsz
                        65536 w0 prev0 vis0 =
                        some ⟨true, w0, prev0, vis0, 0, 0, 0, 0, 0, 0, 0⟩ := by
                      rw [show (65536 : Nat) = 65535 + 1 from rfl]; unfold indLink32U8Core
                      simp [hsent0]
                    rw [hcore]; simp; rfl⟩
                | some sSk =>
                  withIndSlotU hi hhi sSk
                    (fun h => kFail hi mem (by
                      unfold execIndLink32U8Hi
                      simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hsP1,
                        ↓reduceDIte, hsk, h]))
                    fun _ hSk _ =>
                    let r1 := indSetSz hi.size hhi hi rfl d.sW w0 hsW
                    let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sPrev prev0 hsPrev
                    let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sVis vis0 hsVis
                    kOk (USize.ofNat d.endOff) r3.1 mem ⟨d.endOff, rfl, by
                      unfold execIndLink32U8Hi
                      simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hsP1,
                        ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk, hSk, htop]
                      have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent
                          (some (Frame.get hi sSk hSk hhi)) mem hsz 65536 w0 prev0 vis0 =
                          some ⟨true, w0, prev0, vis0, 0, 0, 0, 0, 0, 0, 0⟩ := by
                        rw [show (65536 : Nat) = 65535 + 1 from rfl]; unfold indLink32U8Core
                        simp [hsent0]
                      rw [hcore]; simp; rfl⟩
              else
                match hsk : d.sSkip? with
                | none => kColdLink ()
                | some sSk =>
                  withIndSlotU hi hhi sSk
                    (fun h => kFail hi mem (by
                      unfold execIndLink32U8Hi
                      simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hsP1,
                        ↓reduceDIte, hsk, h]))
                    fun sk hSk hskv =>
                  match hBv : d.sBv? with
                  | some _ => kColdLink ()
                  | none => match hPv : d.sPv? with
                    | some _ => kColdLink ()
                    | none => match hBvv : d.sBvv? with
                      | some _ => kColdLink ()
                      | none =>
                        if hdisj : d.sVis != d.sNxt && d.sVis != d.sWb && d.sVis != d.sP0 &&
                            d.sVis != d.sP1 && d.sW != d.sPrev && d.sW != d.sVis &&
                            d.sW != d.sNxt && d.sW != d.sWb && d.sW != d.sP0 && d.sW != d.sP1 then
                          have hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧
                              d.sVis ≠ d.sP1 := by
                            simp only [Bool.and_eq_true, bne_iff_ne] at hdisj
                            exact ⟨hdisj.1.1.1.1.1.1.1.1.1, hdisj.1.1.1.1.1.1.1.1.2,
                              hdisj.1.1.1.1.1.1.1.2, hdisj.1.1.1.1.1.1.2⟩
                          have hWNe : d.sW ≠ d.sPrev ∧ d.sW ≠ d.sVis ∧ d.sW ≠ d.sNxt ∧
                              d.sW ≠ d.sWb ∧ d.sW ≠ d.sP0 ∧ d.sW ≠ d.sP1 := by
                            simp only [Bool.and_eq_true, bne_iff_ne] at hdisj
                            exact ⟨hdisj.1.1.1.1.1.2, hdisj.1.1.1.1.2, hdisj.1.1.1.2,
                              hdisj.1.1.2, hdisj.1.2, hdisj.2⟩
                          let hi' := indLink32U8D2HiFast d link tbl sk szU64 mem hsz hszEq hi.size
                            hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi rfl 65536 w0 prev0 vis0
                          have hsz' := indLink32U8D2HiFast_size d link tbl sk szU64 mem hsz hszEq
                            hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi rfl 65536
                            w0 prev0 vis0
                          have hsp := indLink32U8D2HiFast_spec d hVisNe hWNe link tbl sk szU64 mem
                            hsz hszEq hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi rfl vis0
                            hvis0.symm 65536 0 (by decide) w0 prev0 vis0 (by simp)
                            (fun _ h => hsent0 (beq_iff_eq.mpr h))
                          if hsame : Frame.get hi' d.sVis
                              (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
                              (by rw [hsz']; exact hhi) == vis0 then
                            kFail hi' mem (by
                              have ⟨hhiEq, hN⟩ := hsp.1 (beq_iff_eq.mp hsame)
                              have h65 : (65536 : UInt32).toNat = 65536 := rfl
                              rw [h65] at hN; dsimp only [hi']; rw [hhiEq]
                              unfold execIndLink32U8Hi
                              simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0,
                                hsP1, ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk,
                                hSk, ← hskv, htop, hN])
                          else
                            have hneV : Frame.get hi' d.sVis
                                (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
                                (by rw [hsz']; exact hhi) ≠ vis0 :=
                              fun h => hsame (beq_iff_eq.mpr h)
                            let isEnd := Frame.get hi' d.sW
                              (by unfold Frame.SlotOk; rw [hsz']; exact hsW)
                              (by rw [hsz']; exact hhi) == d.sent
                            let ex := if isEnd then d.endOff else d.breakOff
                            kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, by
                              have hm := hsp.2 hneV
                              have h65 : (65536 : UInt32).toNat = 65536 := rfl
                              rw [h65] at hm
                              unfold execIndLink32U8Hi
                              simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0,
                                hsP1, ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk,
                                hSk, ← hskv, htop]
                              cases hcore : indLink32U8Core true link tbl d.mask d.imm d.sent
                                  (some sk) mem hsz 65536 w0 prev0 vis0 with
                              | none => simp only [hcore] at hm
                              | some val =>
                                simp only [hcore] at hm
                                rcases hm with ⟨hEnd, hHi⟩
                                have hOkEq : ∀ {a b : Nat} {x y : ByteArray}, a = b → x = y →
                                    KernelLinOut.ok a x mem = KernelLinOut.ok b y mem := by
                                  intro _ _ _ _ h1 h2; rw [h1, h2]
                                by_cases hEndB : isEnd = true
                                · have hEx : d.endOff = ex := (ite_eq_left hEndB).symm
                                  dsimp only [isEnd] at hEndB; rw [hEndB] at hEnd
                                  simp only [hEnd, Bool.and_self, ↓reduceIte] at hHi ⊢
                                  exact hOkEq hEx hHi.symm
                                · have hEx : d.breakOff = ex := (ite_eq_right hEndB).symm
                                  have hEndF : isEnd = false := Bool.eq_false_iff.mpr hEndB
                                  dsimp only [isEnd] at hEndF; rw [hEndF] at hEnd
                                  simp only [hEnd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                                    at hHi ⊢
                                  have hOpt : (indSlotOptOk hi.size d.sBv? &&
                                      indSlotOptOk hi.size d.sPv? &&
                                      indSlotOptOk hi.size d.sBvv?) = true := by
                                    simp [hBv, hPv, hBvv, indSlotOptOk]
                                  rw [dite_eq_left hOpt]
                                  split
                                  · split
                                    · split
                                      · exact hOkEq hEx hHi.symm
                                      · next h => rw [hBv] at h; cases h
                                    · next h => rw [hPv] at h; cases h
                                  · next h => rw [hBvv] at h; cases h⟩
                        else kColdLink ()
            else
              have htopF : d.isTopTested = false := Bool.eq_false_iff.mpr htop
              match hsk : d.sSkip? with
              | some _ => kColdLink ()
              | none =>
                match hBv : d.sBv? with
                | none => kColdLink ()
                | some sBv => match hPv : d.sPv? with
                  | none => kColdLink ()
                  | some sPv => match hBvv : d.sBvv? with
                    | none => kColdLink ()
                    | some sBvv =>
                      if hOptU : indSlotByteOkU hi.usize sBv.toUSize &&
                          indSlotByteOkU hi.usize sPv.toUSize &&
                          indSlotByteOkU hi.usize sBvv.toUSize &&
                          d.sVis != d.sNxt && d.sVis != d.sWb && d.sVis != d.sP0 &&
                          d.sVis != d.sP1 && d.sVis != sBv && d.sVis != sPv && d.sVis != sBvv then
                        have hP : (sBv.toNat * 8 + 7 < hi.size ∧ sPv.toNat * 8 + 7 < hi.size ∧
                            sBvv.toNat * 8 + 7 < hi.size) ∧
                            (d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1 ∧
                            d.sVis ≠ sBv ∧ d.sVis ≠ sPv ∧ d.sVis ≠ sBvv) := by
                          simp only [Bool.and_eq_true, bne_iff_ne, indSlotByteOkU_iff hhi] at hOptU
                          exact ⟨⟨hOptU.1.1.1.1.1.1.1.1.1, hOptU.1.1.1.1.1.1.1.1.2,
                            hOptU.1.1.1.1.1.1.1.2⟩,
                            ⟨hOptU.1.1.1.1.1.1.2, hOptU.1.1.1.1.1.2, hOptU.1.1.1.1.2,
                            hOptU.1.1.1.2, hOptU.1.1.2, hOptU.1.2, hOptU.2⟩⟩
                        let hi' := indLink32U8D1HiFast d sBv sPv sBvv link tbl szU64 mem hsz hszEq
                          hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hP.1.1 hP.1.2.1
                          hP.1.2.2 hi rfl 65536 w0 prev0 vis0
                        have hsz' := indLink32U8D1HiFast_size d sBv sPv sBvv link tbl szU64 mem
                          hsz hszEq hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hP.1.1
                          hP.1.2.1 hP.1.2.2 hi rfl 65536 w0 prev0 vis0
                        have hsp := indLink32U8D1HiFast_spec d sBv sPv sBvv hP.2 link tbl szU64
                          mem hsz hszEq hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hP.1.1
                          hP.1.2.1 hP.1.2.2 hi rfl vis0 hvis0.symm 65536 0 (by decide)
                          w0 prev0 vis0 (by simp)
                        if hsame : Frame.get hi' d.sVis
                            (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
                            (by rw [hsz']; exact hhi) == vis0 then
                          kFail hi' mem (by
                            have ⟨hhiEq, hN⟩ := hsp.1 (beq_iff_eq.mp hsame)
                            have h65 : (65536 : UInt32).toNat = 65536 := rfl
                            rw [h65] at hN; dsimp only [hi']; rw [hhiEq]
                            unfold execIndLink32U8Hi
                            simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0,
                              hsP1, ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk,
                              htopF, hN])
                        else
                          have hneV : Frame.get hi' d.sVis
                              (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
                              (by rw [hsz']; exact hhi) ≠ vis0 :=
                            fun h => hsame (beq_iff_eq.mpr h)
                          let isEnd := Frame.get hi' sBvv
                            (by unfold Frame.SlotOk; rw [hsz']; exact hP.1.2.2)
                            (by rw [hsz']; exact hhi) == d.imm
                          let ex := if isEnd then d.endOff else d.breakOff
                          kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, by
                            have hm := hsp.2 hneV
                            have h65 : (65536 : UInt32).toNat = 65536 := rfl
                            rw [h65] at hm
                            unfold execIndLink32U8Hi
                            simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0,
                              hsP1, ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk,
                              htopF]
                            cases hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none
                                mem hsz 65536 w0 prev0 vis0 with
                            | none => simp only [hcore] at hm
                            | some val =>
                              simp only [hcore] at hm
                              rcases hm with ⟨hEnd, hHi⟩
                              have hOpt : (indSlotOptOk hi.size d.sBv? &&
                                  indSlotOptOk hi.size d.sPv? &&
                                  indSlotOptOk hi.size d.sBvv?) = true := by
                                simp [indSlotOptOk, hBv, hPv, hBvv, hP.1.1, hP.1.2.1, hP.1.2.2]
                              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                              rw [dite_eq_left hOpt]
                              have hEx : (if val.isEnd then d.endOff else d.breakOff) = ex := by
                                dsimp only [ex, isEnd]; rw [hEnd]
                              have hOkEq : ∀ {a b : Nat} {x y : ByteArray}, a = b → x = y →
                                  KernelLinOut.ok a x mem = KernelLinOut.ok b y mem := by
                                intro _ _ _ _ h1 h2; rw [h1, h2]
                              have hSetC : ∀ {r1 r2 : { out : ByteArray // out.size = hi.size }},
                                  r1 = r2 → ∀ s v hs, indSetSz hi.size hhi r1.1 r1.2 s v hs =
                                    indSetSz hi.size hhi r2.1 r2.2 s v hs := by
                                intro _ _ hr; subst hr; intro _ _ _; rfl
                              refine hOkEq hEx (Eq.trans (congrArg Subtype.val ?_) hHi.symm)
                              split
                              · next h => rw [hBvv] at h; cases h
                              · next _ h3 =>
                                rw [hBvv] at h3; cases h3
                                refine hSetC ?_ sBvv val.bvv _
                                split
                                · next h => rw [hPv] at h; cases h
                                · next _ h2 =>
                                  rw [hPv] at h2; cases h2
                                  refine hSetC ?_ sPv val.pv _
                                  split
                                  · next h => rw [hBv] at h; cases h
                                  · next _ h1 => rw [hBv] at h1; cases h1; rfl⟩
                      else kColdLink ()
          else kFail hi mem (by
            have hn : ¬ d.sP1.toNat * 8 + 7 < hi.size :=
              fun h => hsP1U ((indSlotByteOkU_iff hhi).mpr h)
            have hsNxt := (indSlotByteOkU_iff hhi).mp hsNxtU
            have hsWb := (indSlotByteOkU_iff hhi).mp hsWbU
            have hsP0 := (indSlotByteOkU_iff hhi).mp hsP0U
            unfold execIndLink32U8Hi
            simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hn, ↓reduceDIte])
        else kFail hi mem (by
          have hn : ¬ d.sP0.toNat * 8 + 7 < hi.size :=
            fun h => hsP0U ((indSlotByteOkU_iff hhi).mpr h)
          have hsNxt := (indSlotByteOkU_iff hhi).mp hsNxtU
          have hsWb := (indSlotByteOkU_iff hhi).mp hsWbU
          unfold execIndLink32U8Hi
          simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hn, ↓reduceDIte])
      else kFail hi mem (by
        have hn : ¬ d.sWb.toNat * 8 + 7 < hi.size :=
          fun h => hsWbU ((indSlotByteOkU_iff hhi).mpr h)
        have hsNxt := (indSlotByteOkU_iff hhi).mp hsNxtU
        unfold execIndLink32U8Hi
        simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hn, ↓reduceDIte])
    else kFail hi mem (by
      have hn : ¬ d.sNxt.toNat * 8 + 7 < hi.size :=
        fun h => hsNxtU ((indSlotByteOkU_iff hhi).mpr h)
      unfold execIndLink32U8Hi
      simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hn, ↓reduceDIte])
  else kFail hi mem (by unfold execIndLink32U8Hi; simp only [hsz, ↓reduceDIte])

/-- Borrowed CPS helper for `.link32U8` (exported for zero-RC `stepPackStdIndLinkK`). -/
@[expose, inline] def execIndirectScanLinkCPS {α : Type} (dl : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧
        execIndirectScanHi (.link32U8 dl) hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndirectScanHi (.link32U8 dl) hi mem hhi = .fallback hi' mem' → α) : α :=
  execIndLink32U8HiCPS dl hi mem hhi kOk kFail

/-- Zero-allocation, pure-`USize` CPS flat-frame executor for `IndirectScanDesc` (`subop = 6`).
Inlines into 6-arg `stepPackLimbStdK` and delegates loops to non-CPS single-return helpers
(`0` heap allocations, `O(1)` stack depth). -/
@[expose, inline] def execIndirectScanHiCPS {α : Type} (desc : @& IndirectScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndirectScanHi desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndirectScanHi desc hi mem hhi = .fallback hi' mem' → α) : α :=
  match desc with
  | .u32U8 d => execIndU32U8HiCPS d hi mem hhi kOk kFail
  | .i32AbsScan d =>
    match hw : d.watchSkip? with
    | some ws =>
      execIndWatchSkipHiCPS ws hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, hw, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, hw, h]))
    | none =>
      execIndI32AbsScanHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, hw, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, hw, h]))
  | .i32AbsClear d =>
    match he : d.ext? with
    | some e =>
      execIndExtHiCPS e hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, he, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, he, h]))
    | none =>
      execIndI32AbsClearHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, he, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, he, h]))
  | .u32U32Count d =>
    match hw : d.watchCount? with
    | some wc =>
      execIndWatchCountHiCPS wc hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, hw, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, hw, h]))
    | none =>
      execIndU32U32CountHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, hw, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, hw, h]))
  | .link32U8 d => execIndLink32U8HiCPS d hi mem hhi kOk kFail

private theorem dite_eq_const {p : Prop} [Decidable p] {α : Type} {x : α}
    {t : p → α} {e : ¬ p → α} (ht : ∀ h, t h = x) (he : ∀ h, e h = x) :
    dite p t e = x := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h

public theorem execIndLink32U8HiCPS_eq {α : Type} (d : IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α) :
    execIndLink32U8HiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  have hOk := fun {exitOffU hi' mem'} h =>
    indLinOutDispatch_okEx kOk kFail (exitOffU := exitOffU) (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  rcases d with ⟨sW, sPrev, sVis, sLink, sTbl, sNxt, sWb, sP0, sP1, sBv?, sPv?, sBvv?, sSkip?,
    mask, imm, sent, isTopTested, headerOff, breakOff, endOff⟩
  unfold execIndLink32U8HiCPS
  refine dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const (fun _ =>
      dite_eq_const (fun _ => dite_eq_const (fun _ => ?_) (fun _ => ?_)) (fun _ => ?_))
      (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)
  · cases sSkip? with
    | none => exact hOk _
    | some _ => exact withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => hOk _
  · cases sSkip? with
    | none => exact execIndLink32U8ColdCPS_eq
    | some _ =>
      refine withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => ?_
      cases sBv? with | some _ => exact execIndLink32U8ColdCPS_eq | none =>
      cases sPv? with | some _ => exact execIndLink32U8ColdCPS_eq | none =>
      cases sBvv? with | some _ => exact execIndLink32U8ColdCPS_eq | none =>
      exact dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ => hOk _))
        (fun _ => execIndLink32U8ColdCPS_eq)
  · cases sSkip? with
    | some _ => exact execIndLink32U8ColdCPS_eq
    | none =>
      cases sBv? with | none => exact execIndLink32U8ColdCPS_eq | some _ =>
      cases sPv? with | none => exact execIndLink32U8ColdCPS_eq | some _ =>
      cases sBvv? with | none => exact execIndLink32U8ColdCPS_eq | some _ =>
      exact dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ => hOk _))
        (fun _ => execIndLink32U8ColdCPS_eq)

public theorem execIndirectScanHiCPS_eq {α : Type} (desc : IndirectScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndirectScanHi desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndirectScanHi desc hi mem hhi = .fallback hi' mem' → α) :
    execIndirectScanHiCPS desc hi mem hhi kOk kFail =
      indLinOutDispatch (execIndirectScanHi desc hi mem hhi) kOk kFail := by
  have hOk := fun {exitOffU hi' mem'} h =>
    indLinOutDispatch_okEx kOk kFail (exitOffU := exitOffU) (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  cases desc with
  | u32U8 d =>
    rcases d with ⟨sIdx, sLim, sArr, sTbl, sCand, sOff?, sVal?, cmpKind, imm, idx32, hOff, fOff,
      eOff⟩
    dsimp only [execIndirectScanHiCPS]; unfold execIndU32U8HiCPS
    refine dite_eq_const (fun _ =>
      withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      dite_eq_const (fun _ => ?_) (fun _ => hFl _)) (fun _ => hFl _)
    cases sOff? with
    | none =>
      refine dite_eq_const (fun _ => dite_eq_const (fun _ => ?_)
        (fun _ => dite_eq_const (fun _ => ?_) (fun _ => hFl _))) (fun _ => ?_)
      · cases sVal? with
        | none => exact hOk _
        | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
      · cases sVal? with
        | none => exact hOk _
        | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
      · split
        · exact hFl _
        · cases sVal? with
          | none => exact hOk _
          | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
    | some _ =>
      refine withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        dite_eq_const (fun _ => dite_eq_const (fun _ => ?_)
          (fun _ => dite_eq_const (fun _ => ?_) (fun _ => hFl _))) (fun _ => ?_)
      · cases sVal? with
        | none => exact hOk _
        | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
      · cases sVal? with
        | none => exact hOk _
        | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
      · split
        · exact hFl _
        · cases sVal? with
          | none => exact hOk _
          | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
  | i32AbsScan d =>
    rcases d with ⟨sP, sVb, sLit32, sLit, sSign, sIdx, sVal, sValOut, sUnit?, hOff, nOff, zOff,
      fOff, ws?⟩
    cases ws? with
    | some ws =>
      dsimp only [execIndirectScanHiCPS]
      exact execIndWatchSkipHiCPS_eq ws hi mem hhi _ _
    | none =>
      dsimp only [execIndirectScanHiCPS]; unfold execIndI32AbsScanHiCPS
      refine dite_eq_const (fun _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const
          (fun _ => ?_) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _))
        (fun _ => hFl _)
      cases sUnit? with
      | none =>
        refine dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ =>
          dite_eq_const (fun _ => dite_eq_const (fun _ => hOk _) (fun _ => hOk _))
            (fun _ => hOk _))) (fun _ => ?_)
        split
        · exact hFl _
        · next ex _ _ _ _ _ _ _ => cases ex <;> exact hOk _
      | some _ =>
        refine withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
          dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ =>
            dite_eq_const (fun _ => dite_eq_const (fun _ => hOk _) (fun _ => hOk _))
              (fun _ => hOk _))) (fun _ => ?_)
        split
        · exact hFl _
        · next ex _ _ _ _ _ _ _ => cases ex <;> exact hOk _
  | i32AbsClear d =>
    rcases d with ⟨sP, sEnd, sVb, hOff, eOff, ext?⟩
    cases ext? with
    | some e =>
      dsimp only [execIndirectScanHiCPS]
      exact execIndExtHiCPS_eq e hi mem hhi _ _
    | none =>
      dsimp only [execIndirectScanHiCPS]; unfold execIndI32AbsClearHiCPS
      exact dite_eq_const (fun _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        dite_eq_const (fun _ => dite_eq_const (fun _ => hOk _) (fun _ => hFl _)) (fun _ => hFl _))
        (fun _ => hFl _)
  | u32U32Count d =>
    rcases d with ⟨sIdx, sLim, sB1, sO1, sBnd, sB2, sO2, sAcc, imm, maskAcc, hOff, exS, exH, wc?⟩
    cases wc? with
    | some wc =>
      dsimp only [execIndirectScanHiCPS]
      exact execIndWatchCountHiCPS_eq wc hi mem hhi _ _
    | none =>
      dsimp only [execIndirectScanHiCPS]; unfold execIndU32U32CountHiCPS
      refine dite_eq_const (fun _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ => hOk _)) (fun _ => ?_))
        (fun _ => hFl _)
      split; exact hFl _; exact hOk _
  | link32U8 d => exact execIndLink32U8HiCPS_eq d hi mem hhi kOk kFail

end

end LeanQbe.T.FastInterp
