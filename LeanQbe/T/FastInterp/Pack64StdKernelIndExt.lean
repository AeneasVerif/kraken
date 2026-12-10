/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.IndirectScanKernel

/-!
# Codec & Outlined CPS Executor for Extended Indirect Kernels (`Pack64StdKernelIndExt`)

Standalone M1-clean runtime helper for `Pack64StdKernel` providing:
- Flat little-endian binary codec (`encodeIndExt` / `decodeIndExt`, `subop = 6`, `ik = 7..12`)
- Outlined (`@[noinline]`) flat-frame executor `execIndExtHiOut` + CPS bridge `execIndExtHiCPS`
  and equivalence `execIndExtHiCPS_eq` for all 6 `IndExtDesc` variants (`u32ByteScatter`,
  `u32Chase`, `u32PathCompress`, `u32PathCompress2`, `u32MaxSkip`, `u32MaxGuard`), keeping
  `stepPackStdIndScanK` compact in L1i inside `Pack64VM.c`.
-/

namespace LeanQbe.T.FastInterp
set_option autoImplicit false
@[expose] public section

/-! ## 1. Binary Codec (`subop = 6`, `ik = 7..13`) -/

def extPushU16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

def extPushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  extPushU16 (extPushU16 b v.toUInt16) (v >>> 16).toUInt16

def extPushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  extPushU32 (extPushU32 b v.toUInt32) (v >>> 32).toUInt32

def extRdU8 (b : ByteArray) (o : Nat) : Option (UInt8 × Nat) :=
  if h : o < b.size then some (b[o]'h, o + 1) else none

def extRdU16 (b : ByteArray) (o : Nat) : Option (UInt16 × Nat) :=
  if h : o + 1 < b.size then
    some ((b[o]'(by omega)).toUInt16 ||| ((b[o + 1]'h).toUInt16 <<< 8), o + 2)
  else none

def extRdU32 (b : ByteArray) (o : Nat) : Option (UInt32 × Nat) :=
  match extRdU16 b o with
  | none => none
  | some (lo, o1) =>
    match extRdU16 b o1 with
    | none => none
    | some (hi, o2) => some (lo.toUInt32 ||| (hi.toUInt32 <<< 16), o2)

def extRdU64 (b : ByteArray) (o : Nat) : Option (UInt64 × Nat) :=
  match extRdU32 b o with
  | none => none
  | some (lo, o1) =>
    match extRdU32 b o1 with
    | none => none
    | some (hi, o2) => some (lo.toUInt64 ||| (hi.toUInt64 <<< 32), o2)

/-- Encode an `IndExtDesc` payload (starting with `ik ∈ 7..13`) onto `o`. -/
def encodeIndExt (o : ByteArray) : IndExtDesc → ByteArray
  | .u32ByteScatter d =>
    let fl : UInt8 := (if d.idx32 then 1 else 0) ||| (if d.sOff?.isSome then 2 else 0)
    let o := (o.push 7).push fl
    let o := extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16 o
      d.sIdx) d.sLim) d.sSrc) d.sDst) d.sTmp) d.sVal) (d.sOff?.getD 0)
    let o := extPushU64 o d.imm
    extPushU32 (extPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .u32Chase d =>
    let o := extPushU16 (extPushU16 (extPushU16 (o.push 8) d.sBase) d.sX) d.sP
    extPushU32 (extPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .u32PathCompress d =>
    let o := extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16 (o.push 9) d.sBase)
      d.sRoot) d.sX) d.sP) d.sNext
    extPushU32 (extPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .u32PathCompress2 d =>
    let o := extPushU16 (extPushU16 (extPushU16 (extPushU16 (o.push 10) d.sBase)
      d.sRoot) d.sX) d.sAddr
    extPushU32 (extPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .u32MaxSkip d =>
    let fl : UInt8 := (if d.idx32 then 1 else 0) ||| (if d.sOff?.isSome then 2 else 0)
    let o := ((o.push 11).push fl).push d.sh
    let o := extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16
      (extPushU16 (extPushU16 o d.sIdx) d.sLim) d.sArr) d.sSkip) d.sTbl) d.sMax) d.sTmp)
      d.sCmp) (d.sOff?.getD 0)
    extPushU32 (extPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)
  | .u32MaxGuard d =>
    let fl : UInt8 := if d.idx32 then 1 else 0
    let o := ((o.push 12).push fl).push d.sh
    let o := extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16 (extPushU16
      (extPushU16 (extPushU16 o d.sIdx) d.sLim) d.sArr) d.sVals) d.sTbl) d.sBest) d.sMax)
      d.sTmp) d.sCmp
    extPushU32 (extPushU32 o (UInt32.ofNat d.headerOff)) (UInt32.ofNat d.exitOff)

/-- Decode an `IndExtDesc` payload for `ik ∈ 7..13`. -/
def decodeIndExt (ik : Nat) (b : ByteArray) (o : Nat) : Option (IndExtDesc × Nat) := do
  match ik with
  | 7 =>
    let (fl, o) ← extRdU8 b o
    let (sIdx, o) ← extRdU16 b o; let (sLim, o) ← extRdU16 b o
    let (sSrc, o) ← extRdU16 b o; let (sDst, o) ← extRdU16 b o
    let (sTmp, o) ← extRdU16 b o; let (sVal, o) ← extRdU16 b o
    let (sOff, o) ← extRdU16 b o; let (imm, o) ← extRdU64 b o
    let (hdr, o) ← extRdU32 b o; let (ex, o) ← extRdU32 b o
    pure (.u32ByteScatter ⟨sIdx, sLim, sSrc, sDst, sTmp, sVal,
      if (fl &&& 2) != 0 then some sOff else none, imm, (fl &&& 1) != 0,
      hdr.toNat, ex.toNat⟩, o)
  | 8 =>
    let (sBase, o) ← extRdU16 b o; let (sX, o) ← extRdU16 b o; let (sP, o) ← extRdU16 b o
    let (hdr, o) ← extRdU32 b o; let (ex, o) ← extRdU32 b o
    pure (.u32Chase ⟨sBase, sX, sP, hdr.toNat, ex.toNat⟩, o)
  | 9 =>
    let (sBase, o) ← extRdU16 b o; let (sRoot, o) ← extRdU16 b o
    let (sX, o) ← extRdU16 b o; let (sP, o) ← extRdU16 b o; let (sNext, o) ← extRdU16 b o
    let (hdr, o) ← extRdU32 b o; let (ex, o) ← extRdU32 b o
    pure (.u32PathCompress ⟨sBase, sRoot, sX, sP, sNext, hdr.toNat, ex.toNat⟩, o)
  | 10 =>
    let (sBase, o) ← extRdU16 b o; let (sRoot, o) ← extRdU16 b o
    let (sX, o) ← extRdU16 b o; let (sAddr, o) ← extRdU16 b o
    let (hdr, o) ← extRdU32 b o; let (ex, o) ← extRdU32 b o
    pure (.u32PathCompress2 ⟨sBase, sRoot, sX, sAddr, hdr.toNat, ex.toNat⟩, o)
  | 11 =>
    let (fl, o) ← extRdU8 b o; let (sh, o) ← extRdU8 b o
    let (sIdx, o) ← extRdU16 b o; let (sLim, o) ← extRdU16 b o
    let (sArr, o) ← extRdU16 b o; let (sSkip, o) ← extRdU16 b o
    let (sTbl, o) ← extRdU16 b o; let (sMax, o) ← extRdU16 b o
    let (sTmp, o) ← extRdU16 b o; let (sCmp, o) ← extRdU16 b o
    let (sOff, o) ← extRdU16 b o
    let (hdr, o) ← extRdU32 b o; let (ex, o) ← extRdU32 b o
    pure (.u32MaxSkip ⟨sIdx, sLim, sArr, sSkip, sTbl, sMax, sTmp, sCmp,
      if (fl &&& 2) != 0 then some sOff else none, sh, (fl &&& 1) != 0,
      hdr.toNat, ex.toNat⟩, o)
  | 12 =>
    let (fl, o) ← extRdU8 b o; let (sh, o) ← extRdU8 b o
    let (sIdx, o) ← extRdU16 b o; let (sLim, o) ← extRdU16 b o
    let (sArr, o) ← extRdU16 b o; let (sVals, o) ← extRdU16 b o
    let (sTbl, o) ← extRdU16 b o; let (sBest, o) ← extRdU16 b o
    let (sMax, o) ← extRdU16 b o; let (sTmp, o) ← extRdU16 b o
    let (sCmp, o) ← extRdU16 b o
    let (hdr, o) ← extRdU32 b o; let (ex, o) ← extRdU32 b o
    pure (.u32MaxGuard ⟨sIdx, sLim, sArr, sVals, sTbl, sBest, sMax, sTmp, sCmp,
      sh, (fl &&& 1) != 0, hdr.toNat, ex.toNat⟩, o)
  | _ => none

/-! ## 2. Outlined Flat-Frame Executor (`execIndExtHiOut` / `execIndExtHiCPS`) -/

/-- Outlined (`@[noinline]`) dispatcher for `IndExtDesc` keeping `stepPackStdIndScanK`
compact in L1i and `runPackedLoop` unperturbed in `Pack64VM.c`. -/
@[noinline] def execIndExtHiOut (e : @& IndExtDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  execIndExtHi e hi mem hhi

/-- Unified CPS flat-frame executor for `IndExtDesc`. -/
@[inline] def execIndExtHiCPS {α : Type} (e : @& IndExtDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndExtHi e hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndExtHi e hi mem hhi = .fallback hi' mem' → α) : α :=
  match hm : execIndExtHiOut e hi mem hhi with
  | .ok ex hi' mem' => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, hm⟩
  | .fallback hi' mem' => kFail hi' mem' hm

end

public theorem execIndExtHiCPS_eq {α : Type} (e : IndExtDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndExtHi e hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndExtHi e hi mem hhi = .fallback hi' mem' → α) :
    execIndExtHiCPS e hi mem hhi kOk kFail =
      indLinOutDispatch (execIndExtHi e hi mem hhi) kOk kFail := by
  dsimp only [execIndExtHiCPS, execIndExtHiOut]
  split
  · exact indLinOutDispatch_okEx kOk kFail _
  · exact indLinOutDispatch_fallback kOk kFail _

end LeanQbe.T.FastInterp
