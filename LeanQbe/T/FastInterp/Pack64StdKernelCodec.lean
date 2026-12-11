/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.ByteArrayLE
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.MemKernel
public import LeanQbe.T.FastInterp.LimbAddKernel
public import LeanQbe.T.FastInterp.ScanKernel
public import LeanQbe.T.FastInterp.Leb128Kernel
public import LeanQbe.T.FastInterp.MemBitKernel
public import LeanQbe.T.FastInterp.IndirectScanKernel
public import LeanQbe.T.FastInterp.Pack64StdKernelIndExt
public import LeanQbe.T.FastInterp.SortShiftKernel
public import LeanQbe.T.FastInterp.Pack64Float64
public import LeanQbe.T.FastInterp.AddMulKernel
public import LeanQbe.T.FastInterp.MemSoaKernel

/-!
# Unified Stdlib Kernel Descriptors & Flat Little-Endian Codec (`Pack64StdKernelCodec`)

M1-clean (`0` proof imports, `0` `unsafe`, `0` `@[extern]`) unified opcode `130` (`stdKernelOpcode`)
descriptor definition (`StdKernelDesc`, `StdKernelEntry`, `subop = 0..4, 6..10`) and flat
little-endian binary codec (`encodeStdKernelEntry`, `packStdKernelFlat`, `decodeStdKernelEntry`,
`decodeStdKernelsLoop`) shared between `.p64` serialization and the V6 cold kernel decoder.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Unified Opcode `130` & Side-Table Descriptor -/

@[expose] public section

/-- Unified secondary opcode routing all 10 verified stdlib kernels (`130`, `subop = 0..10`). -/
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
abbrev stdSubMemSoa : UInt8 := 10

/-- Tagged descriptor covering all verified pure-Lean stdlib kernels (`subop = 0..10`). -/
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
  | memSoa (d : MemSoaDesc)
  deriving DecidableEq, Repr, BEq

instance : Inhabited StdKernelDesc := ⟨.float64 .add⟩

/-- Side-table entry pairing an owning function index with a verified `StdKernelDesc`. -/
structure StdKernelEntry where
  fnIdx : UInt32
  desc : StdKernelDesc
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Sub-opcode byte (`0..10`) packed into `b1` of an opcode `130` word. -/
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
  | .memSoa _ => stdSubMemSoa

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
  | .memSoa d => d.headerOff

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
  | .memSoa d => [d.exitOff]

/-! ## 2. Flat Little-Endian Binary Codec (Shared by `.p64` and V6 C Decoder) -/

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

def encMemAddr (out : ByteArray) (a : MemAddrSpec) : ByteArray :=
  let fl : UInt8 := (if a.sOff?.isSome then 1 else 0) ||| (if a.off32 then 2 else 0)
  skPushU64 (skPushU16 (skPushU16 (out.push fl) a.sBase) (a.sOff?.getD 0)) a.disp

def decMemAddr (b : ByteArray) (o : Nat) : Option (MemAddrSpec × Nat) := do
  let (fl, o) ← skRdU8 b o
  let (sBase, o) ← skRdU16 b o
  let (sOff, o) ← skRdU16 b o
  let (disp, o) ← skRdU64 b o
  pure ({
    sBase := sBase
    sOff? := if (fl &&& 1) != 0 then some sOff else none
    off32 := (fl &&& 2) != 0
    disp := disp }, o)

def encSoaStream (out : ByteArray) (s : SoaStreamDesc) : ByteArray :=
  encMemAddr (encMemAddr (out.push (encMemWidth s.width)) s.src) s.dst

def decSoaStream (b : ByteArray) (o : Nat) : Option (SoaStreamDesc × Nat) := do
  let (wb, o) ← skRdU8 b o
  let w ← decMemWidth wb
  let (src, o) ← decMemAddr b o
  let (dst, o) ← decMemAddr b o
  pure ({ width := w, src := src, dst := dst }, o)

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
      | .copyFill _ (.const _) => 3 | .copyFill _ (.slot _) => 4
    let (srcHasOff, srcOff32, valOrSrcBase, srcOff, valOrSrcDisp) :
        Bool × Bool × Slot × Slot × UInt64 :=
      match d.op with
      | .memset (.const v) => (false, false, 0, 0, v)
      | .memset (.slot s) => (false, false, s, 0, 0)
      | .memcpy src | .copyFill src _ =>
        (src.sOff?.isSome, src.off32, src.sBase, src.sOff?.getD 0, src.disp)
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
    let o := skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.bodyOff))
      (UInt32.ofNat d.exitOff)
    match d.op with
    | .copyFill _ (.const c) => skPushU64 o c
    | .copyFill _ (.slot s) => skPushU16 o s
    | _ => o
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
      (if d.signExt then 4 else 0) ||| (if d.zeroInit then 8 else 0)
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
  | .memSoa d =>
    let (limIsImm, sLim, limImm) : Bool × Slot × UInt64 := match d.lim with
      | .slot s => (false, s, 0) | .imm v => (true, 0, v)
    let fl : UInt8 :=
      (if d.inclusive then 1 else 0) ||| (if d.idx32 then 2 else 0) |||
      (if d.isRotated then 4 else 0) ||| (if d.sDstIdx?.isSome then 8 else 0) |||
      (if limIsImm then 16 else 0) ||| (if d.s2?.isSome then 32 else 0) |||
      (if d.s3?.isSome then 64 else 0)
    let o := o.push fl
    let o := skPushU16 (skPushU16 (skPushU16 o d.sIdx) (d.sDstIdx?.getD 0)) sLim
    let o := skPushU64 o limImm
    let o := skPushU32 (skPushU32 (skPushU32 o (UInt32.ofNat d.headerOff))
      (UInt32.ofNat d.bodyOff)) (UInt32.ofNat d.exitOff)
    let o := encSoaStream (encSoaStream o d.s0) d.s1
    let o := match d.s2? with | none => o | some s2 => encSoaStream o s2
    match d.s3? with | none => o | some s3 => encSoaStream o s3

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
    let srcSpec : MemAddrSpec := {
      sBase := valOrSrcBase, sOff? := if (fl2 &&& 1) != 0 then some srcOff else none
      off32 := (fl2 &&& 2) != 0, disp := valOrSrcDisp }
    let (op, o) ← match opKind.toNat with
      | 0 => some (MemKernelOp.memset (.const valOrSrcDisp), o)
      | 1 => some (MemKernelOp.memset (.slot valOrSrcBase), o)
      | 2 => some (MemKernelOp.memcpy srcSpec, o)
      | 3 => (skRdU64 b o).map fun (c, o') => (MemKernelOp.copyFill srcSpec (.const c), o')
      | 4 => (skRdU16 b o).map fun (s, o') => (MemKernelOp.copyFill srcSpec (.slot s), o')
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
      zeroInit := (fl &&& 8) != 0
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
  | 10 =>
    let (fl, o) ← skRdU8 b o
    if (fl &&& 64) != 0 && (fl &&& 32) == 0 then none
    else
      let (sIdx, o) ← skRdU16 b o
      let (sDstIdx, o) ← skRdU16 b o
      let (sLim, o) ← skRdU16 b o
      let (limImm, o) ← skRdU64 b o
      let (hdr, o) ← skRdU32 b o
      let (body, o) ← skRdU32 b o
      let (ex, o) ← skRdU32 b o
      let (s0, o) ← decSoaStream b o
      let (s1, o) ← decSoaStream b o
      let (s2?, o) ← if (fl &&& 32) != 0 then
        (decSoaStream b o).map fun (s, o') => (some s, o')
      else some (none, o)
      let (s3?, o) ← if (fl &&& 64) != 0 then
        (decSoaStream b o).map fun (s, o') => (some s, o')
      else some (none, o)
      pure (⟨fnIdx, .memSoa {
        s0 := s0, s1 := s1, s2? := s2?, s3? := s3?
        sIdx := sIdx, sDstIdx? := if (fl &&& 8) != 0 then some sDstIdx else none
        lim := if (fl &&& 16) != 0 then .imm limImm else .slot sLim
        inclusive := (fl &&& 1) != 0, idx32 := (fl &&& 2) != 0, isRotated := (fl &&& 4) != 0
        headerOff := hdr.toNat, bodyOff := body.toNat, exitOff := ex.toNat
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

end LeanQbe.T.FastInterp
