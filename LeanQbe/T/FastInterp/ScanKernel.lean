/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.Fuse

/-!
# Generic Pure-Lean Byte/Word Scan Kernels (`LeanQbe.T.FastInterp.ScanKernel`)

Standalone M1-clean (zero proof imports, zero `@[extern]`, zero `unsafe`, zero `partial`)
generic stdlib byte/word scan kernels:
1. `scanU64AndNz`: linear 64-bit word bitmask scan
   `do { v = mem64[base + i*8] & mask; if (v != 0) goto found; i = step(i); } while (i < lim);`
   (recognizes Arisca `ar_apply` bitmask scan and any generic `u64` masked linear search).
2. `scanU8SkipWs`: ASCII whitespace skip (`' '` / `'\t'..'\r'`)
   `while (p != end) { c = mem8[p]; if (c == 32 || (c - 9) < 5) p++; else break; }`
   (recognizes LRAT `lb_parse_dimacs_header` / `lb_parse_dimacs_body` whitespace loops).
3. `scanU8ParseDec`: ASCII unsigned base-10 digit parser with overflow limit (`strtoul`-style)
   `while (p != end) { c = mem8[p]; d = c - '0'; if (d >= 10) break; val = val*10 + d;`
   `if (val >= lim) goto ovf; p++; }`
   (recognizes LRAT `lb_parse_dimacs_header` / `lb_parse_dimacs_body` decimal loops).

Provides:
- Scalar descriptors `ScanU64AndNzDesc`, `ScanU8WsDesc`, `ScanU8DecDesc`, and `ScanKernelDesc`.
- Abstract `Mem 64` / `AVM.State` semantics (`execScanU64AVM`, `execScanU8WsAVM`,
  `execScanU8DecAVM`).
- Zero-bounds-check tail-recursive pure-Lean `ByteArray` kernels (`scanU64AndNz`, `scanU8SkipWs`,
  `scanU8ParseDec`) guarded by `O(1)` up-front bounds/wrap checks.
- Abstract-frame (`execScan*Frame`) and flat-frame (`execScan*Hi`) executors ready for `Pack64VM`.
- Decidable structural recognizers (`checkScanU64AndNzAt`, `checkScanU8WsAt`, `checkScanU8DecAt`,
  `checkScanKernelAt`, `recognizeFnScanKernels`, `recognizeProgScanKernels`).
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false

@[expose] public section

/-! ## 1. Descriptors & Core Predicates -/

/-- Verified descriptor for a generic 64-bit word bitmask scan loop (`scanU64AndNz`). -/
structure ScanU64AndNzDesc where
  sIdx : Slot
  sLim : Slot
  sBase : Slot
  sMask : Slot
  sVal : Slot
  idx32 : Bool
  headerOff : Nat
  foundOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified descriptor for a generic ASCII whitespace skip loop (`scanU8SkipWs`). -/
structure ScanU8WsDesc where
  sP : Slot
  sEnd : Slot
  sC? : Option Slot
  sP1? : Option Slot
  headerOff : Nat
  eofOff : Nat
  nonWsOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Exit reason for `scanU8ParseDec`. -/
inductive ScanDecExit where
  | nonDig
  | ovf
  | eof
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified descriptor for a generic ASCII unsigned decimal digit parser (`scanU8ParseDec`). -/
structure ScanU8DecDesc where
  sP : Slot
  sEnd : Slot
  sVal : Slot
  sC : Slot
  sD : Slot
  lim : UInt64
  isRotated : Bool
  headerOff : Nat
  nonDigOff : Nat
  ovfOff : Nat
  eofOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified descriptor for `scanU32OrEq`:
`do { v = mem32[base + i*4]; acc |= (v == target); i = step(i); } while (i < lim);` -/
structure ScanU32OrEqDesc where
  sIdx : Slot
  sLim : Slot
  sBase : Slot
  sTarget : Slot
  sAcc : Slot
  idx32 : Bool
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified descriptor for `scanU32ShlEq`:
linear `u32` scan searching for `((mem32[base + i*4] <<< sh) &&& maskSh) == target`. -/
structure ScanU32ShlEqDesc where
  sIdx : Slot
  sLim : Slot
  sBase : Slot
  sTarget : Slot
  sh : UInt8
  maskSh : UInt64
  idx32 : Bool
  isRotated : Bool
  headerOff : Nat
  foundOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Unified generic `ScanKernel` descriptor for `Pack64` side-table attachment. -/
inductive ScanKernelDesc where
  | u64AndNz (d : ScanU64AndNzDesc)
  | u8Ws (d : ScanU8WsDesc)
  | u8Dec (d : ScanU8DecDesc)
  | u8WsRot (d : ScanU8WsDesc)
  | u32OrEq (d : ScanU32OrEqDesc)
  | u32ShlEq (d : ScanU32ShlEqDesc)
  deriving DecidableEq, Repr, BEq

/-- Header offset of any `ScanKernelDesc`. -/
@[inline] def ScanKernelDesc.headerOff : ScanKernelDesc → Nat
  | .u64AndNz d => d.headerOff
  | .u8Ws d => d.headerOff
  | .u8Dec d => d.headerOff
  | .u8WsRot d => d.headerOff
  | .u32OrEq d => d.headerOff
  | .u32ShlEq d => d.headerOff

/-- Resolved 32-bit element byte address `base + (i <<< 2)`. -/
@[inline] def scanU32Addr (base i : UInt64) : UInt64 :=
  base + (i <<< 2)

/-- Resolved 64-bit byte address `base + (i <<< 3)` for `scanU64AndNz`. -/
@[inline] def scanU64Addr (base i : UInt64) : UInt64 :=
  base + (i <<< 3)

/-- Single index increment for `scanU64AndNz` (`32`-bit masked when `idx32 = true`). -/
@[inline] def stepScanIdx (idx32 : Bool) (i : UInt64) : UInt64 :=
  if idx32 then (i + 1) &&& 0xffffffff else i + 1

/-- Wrap-free precondition for `scanU64AndNz`: guarantees `stepScanIdx` never wraps around on
iteration `0` or any subsequent iteration `< lim`. -/
def scanIdxNoWrap (idx32 : Bool) (i0 lim : UInt64) : Prop :=
  if idx32 then i0 < 0xffffffff ∧ lim ≤ 0xffffffff else i0 < 0xffffffffffffffff

/-- Executable `Bool` check for `scanIdxNoWrap`. -/
@[inline] def scanIdxNoWrapB (idx32 : Bool) (i0 lim : UInt64) : Bool :=
  if idx32 then i0 < 0xffffffff && lim ≤ 0xffffffff else i0 < 0xffffffffffffffff

/-- ASCII whitespace predicate matching `' '` (`0x20`) and `'\t'..'\r'` (`9..13`). -/
@[inline] def isAsciiWs (c : UInt64) : Bool :=
  c == 0x20 || (c - 9) < 5

/-! ## 2. Abstract `Mem 64` / `AVM.State` Reference Semantics -/

/-- Abstract `Mem 64` loop for `scanU64AndNz` over remaining iterations `n` while `i < lim`.
Returns `some (found, iFinal, valFinal)` or `none` iff an active 8-byte load traps. -/
def scanU64LoopMem64 (idx32 : Bool) (base mask lim : UInt64) (m : Mem 64) :
    Nat → UInt64 → Option (Bool × UInt64 × UInt64)
  | 0, i => some (false, i, 0)
  | n + 1, i =>
    if i < lim then
      match AVM.memLoad m 8 false (scanU64Addr base i) 0xffffffffffffffff with
      | none => none
      | some w =>
        let v := w &&& mask
        if v != 0 then
          some (true, i, v)
        else
          scanU64LoopMem64 idx32 base mask lim m n (stepScanIdx idx32 i)
    else
      some (false, i, 0)

/-- Whole rotated macro-op transition in `AVM.State` for `scanU64AndNz` from
`fnEntry + desc.headerOff`. -/
def execScanU64AVM (desc : ScanU64AndNzDesc) (fnEntry : Nat) (s : AVM.State) :
    Option AVM.State :=
  let i0 := AVM.frameGet s.frame desc.sIdx
  let lim := AVM.frameGet s.frame desc.sLim
  let base := AVM.frameGet s.frame desc.sBase
  let mask := AVM.frameGet s.frame desc.sMask
  match AVM.memLoad s.mem 8 false (scanU64Addr base i0) 0xffffffffffffffff with
  | none => none
  | some w0 =>
    let v0 := w0 &&& mask
    if v0 != 0 then
      let f1 := AVM.frameSet s.frame desc.sVal v0
      some { s with pc := fnEntry + desc.foundOff, frame := f1 }
    else
      let i1 := stepScanIdx desc.idx32 i0
      if i1 < lim then
        let n := lim.toNat - i1.toNat
        match scanU64LoopMem64 desc.idx32 base mask lim s.mem n i1 with
        | none => none
        | some (found, iFinal, vFinal) =>
          let f1 := AVM.frameSet s.frame desc.sIdx iFinal
          let f2 := AVM.frameSet f1 desc.sVal vFinal
          let nextOff := if found then desc.foundOff else desc.exitOff
          some { s with pc := fnEntry + nextOff, frame := f2 }
      else
        let f1 := AVM.frameSet s.frame desc.sIdx i1
        let f2 := AVM.frameSet f1 desc.sVal 0
        some { s with pc := fnEntry + desc.exitOff, frame := f2 }

/-- Abstract `Mem 64` loop for `scanU8SkipWs` over `n` fuel steps from `p` up to `pEnd`.
Returns `some (isEof, pFinal, lastC, lastP1)` or `none` iff an active 1-byte load traps. -/
def scanU8WsLoopMem64 (pEnd : UInt64) (m : Mem 64) :
    Nat → UInt64 → UInt64 → UInt64 → Option (Bool × UInt64 × UInt64 × UInt64)
  | 0, p, lastC, lastP1 => some (true, p, lastC, lastP1)
  | n + 1, p, lastC, lastP1 =>
    if p == pEnd then
      some (true, p, lastC, lastP1)
    else
      match AVM.memLoad m 1 false p 0xff with
      | none => none
      | some c =>
        let p1 := p + 1
        if isAsciiWs c then
          scanU8WsLoopMem64 pEnd m n p1 c p1
        else
          some (false, p, c, p1)

/-- Optionally set slot `s?` to `v` in an abstract frame `f`. -/
@[inline] def frameSetOpt (f : List UInt64) (s? : Option Slot) (v : UInt64) : List UInt64 :=
  match s? with
  | none => f
  | some s => AVM.frameSet f s v

/-- Whole macro-op transition in `AVM.State` for `scanU8SkipWs` from `fnEntry + desc.headerOff`
(valid whenever `p0 ≤ pEnd`). -/
def execScanU8WsAVM (desc : ScanU8WsDesc) (fnEntry : Nat) (s : AVM.State) :
    Option AVM.State :=
  let p0 := AVM.frameGet s.frame desc.sP
  let pEnd := AVM.frameGet s.frame desc.sEnd
  let c0 := match desc.sC? with | some sc => AVM.frameGet s.frame sc | none => 0
  let p10 := match desc.sP1? with | some sp1 => AVM.frameGet s.frame sp1 | none => 0
  let n := pEnd.toNat - p0.toNat
  match scanU8WsLoopMem64 pEnd s.mem n p0 c0 p10 with
  | none => none
  | some (isEof, pFinal, lastC, lastP1) =>
    let f1 := AVM.frameSet s.frame desc.sP pFinal
    let f2 := frameSetOpt f1 desc.sC? lastC
    let f3 := frameSetOpt f2 desc.sP1? lastP1
    let nextOff := if isEof then desc.eofOff else desc.nonWsOff
    some { s with pc := fnEntry + nextOff, frame := f3 }

/-- Abstract `Mem 64` loop for `scanU8ParseDec` over `n` fuel steps (top-tested `[p, pEnd)`). -/
def scanU8DecLoopMem64 (pEnd lim : UInt64) (m : Mem 64) :
    Nat → UInt64 → UInt64 → UInt64 → UInt64 →
    Option (ScanDecExit × UInt64 × UInt64 × UInt64 × UInt64)
  | 0, p, val, lastC, lastD => some (.eof, p, val, lastC, lastD)
  | n + 1, p, val, lastC, lastD =>
    if p == pEnd then
      some (.eof, p, val, lastC, lastD)
    else
      match AVM.memLoad m 1 false p 0xff with
      | none => none
      | some c =>
        let d := c - 48
        if d < 10 then
          let val' := val * 10 + d
          if val' < lim then
            scanU8DecLoopMem64 pEnd lim m n (p + 1) val' c d
          else
            some (.ovf, p, val', c, d)
        else
          some (.nonDig, p, val, c, d)

/-- Whole macro-op transition in `AVM.State` for `scanU8ParseDec` from `fnEntry + desc.headerOff`
(valid whenever `p0 < pEnd` if `isRotated` else `p0 ≤ pEnd`). -/
def execScanU8DecAVM (desc : ScanU8DecDesc) (fnEntry : Nat) (s : AVM.State) :
    Option AVM.State :=
  let p0 := AVM.frameGet s.frame desc.sP
  let pEnd := AVM.frameGet s.frame desc.sEnd
  let val0 := AVM.frameGet s.frame desc.sVal
  let c0 := AVM.frameGet s.frame desc.sC
  let d0 := AVM.frameGet s.frame desc.sD
  let n := pEnd.toNat - p0.toNat
  match scanU8DecLoopMem64 pEnd desc.lim s.mem n p0 val0 c0 d0 with
  | none => none
  | some (ex, pFinal, valFinal, lastC, lastD) =>
    let f1 := AVM.frameSet s.frame desc.sP pFinal
    let f2 := AVM.frameSet f1 desc.sVal valFinal
    let f3 := AVM.frameSet f2 desc.sC lastC
    let f4 := AVM.frameSet f3 desc.sD lastD
    let nextOff := match ex with
      | .nonDig => desc.nonDigOff
      | .ovf => desc.ovfOff
      | .eof => desc.eofOff
    some { s with pc := fnEntry + nextOff, frame := f4 }

/-- Unified `AVM.State` transition for any `ScanKernelDesc`. -/
def execScanKernelAVM (desc : ScanKernelDesc) (fnEntry : Nat) (s : AVM.State) :
    Option AVM.State :=
  match desc with
  | .u64AndNz d => execScanU64AVM d fnEntry s
  | .u8Ws d => execScanU8WsAVM d fnEntry s
  | .u8Dec d => execScanU8DecAVM d fnEntry s
  | .u8WsRot d => execScanU8WsAVM d fnEntry s
  | .u32OrEq _ => none
  | .u32ShlEq _ => none

/-! ## 3. Zero-Bounds-Check Pure-Lean `ByteArray` Scan Kernels -/

/-- `O(1)` unboxed single 8-byte access range check `[addr, addr + 8) ⊆ [0, sz)`. -/
@[inline] def scanAddr8OkU64 (sz addr : UInt64) : Bool :=
  addr ≤ sz && 8 ≤ sz - addr

/-- `O(1)` unboxed 8-byte word array range check `[base, base + hi * 8) ⊆ [0, sz)`
when `lo < hi`. -/
@[inline] def scanRange8OkU64 (sz lo hi base : UInt64) : Bool :=
  !(lo < hi) || (base ≤ sz && hi ≤ ((sz - base) >>> 3))

/-- `O(1)` up-front bounds & wrap-free guard for `scanU64AndNz`. -/
@[inline] def checkScanU64Bounds (idx32 : Bool) (i0 lim base : UInt64) (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz := mem.size.toUInt64
    scanIdxNoWrapB idx32 i0 lim &&
      scanAddr8OkU64 sz (scanU64Addr base i0) &&
      scanRange8OkU64 sz (i0 + 1) lim base
  else
    false

/-- `O(1)` up-front bounds guard for `scanU8SkipWs` (`p0 ≤ pEnd ≤ mem.size < USize.size`). -/
@[inline] def checkScanU8WsBounds (p0 pEnd : UInt64) (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    p0 ≤ pEnd && pEnd ≤ mem.size.toUInt64
  else
    false

/-- `O(1)` up-front bounds guard for `scanU8ParseDec`. -/
@[inline] def checkScanU8DecBounds (isRotated : Bool) (p0 pEnd : UInt64) (mem : ByteArray) :
    Bool :=
  if _hsz : mem.size < USize.size then
    (if isRotated then p0 < pEnd else p0 ≤ pEnd) && pEnd ≤ mem.size.toUInt64
  else
    false

/-- `O(1)` unboxed single 4-byte access range check `[addr, addr + 4) ⊆ [0, sz)`. -/
@[inline] def scanAddr4OkU64 (sz addr : UInt64) : Bool :=
  addr ≤ sz && 4 ≤ sz - addr

/-- `O(1)` unboxed 4-byte word array range check `[base, base + hi * 4) ⊆ [0, sz)`
when `lo < hi`. -/
@[inline] def scanRange4OkU64 (sz lo hi base : UInt64) : Bool :=
  !(lo < hi) || (base ≤ sz && hi ≤ ((sz - base) >>> 2))

/-- `O(1)` up-front bounds guard for rotated `scanU8SkipWsRot` (`p0 < pEnd ≤ mem.size`). -/
@[inline] def checkScanU8WsRotBounds (p0 pEnd : UInt64) (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    p0 < pEnd && pEnd ≤ mem.size.toUInt64
  else
    false

/-- `O(1)` up-front bounds & wrap-free guard for `scanU32OrEq`. -/
@[inline] def checkScanU32OrEqBounds (idx32 : Bool) (i0 lim base : UInt64) (mem : ByteArray) :
    Bool :=
  if _hsz : mem.size < USize.size then
    let sz := mem.size.toUInt64
    scanIdxNoWrapB idx32 i0 lim &&
      scanAddr4OkU64 sz (scanU32Addr base i0) &&
      scanRange4OkU64 sz (i0 + 1) lim base
  else
    false

/-- `O(1)` up-front bounds & wrap-free guard for `scanU32ShlEq`. -/
@[inline] def checkScanU32ShlEqBounds (idx32 isRotated : Bool) (i0 lim base : UInt64)
    (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz := mem.size.toUInt64
    if isRotated then
      scanIdxNoWrapB idx32 i0 lim &&
        scanAddr4OkU64 sz (scanU32Addr base i0) &&
        scanRange4OkU64 sz (i0 + 1) lim base
    else
      !(i0 < lim) || ((!idx32 || lim ≤ 0xffffffff) && scanRange4OkU64 sz i0 lim base)
  else
    false

end

public theorem scanAddr4OkU64_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : scanAddr4OkU64 memSize.toUInt64 addr = true) :
    addr.toUSize.toNat + 3 < memSize := by
  unfold scanAddr4OkU64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hle : addr.toNat ≤ memSize := by
    have : addr.toNat ≤ memSize.toUInt64.toNat := hok.1; omega
  have hdiff : (memSize.toUInt64 - addr).toNat = memSize - addr.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
  have h4 : 4 ≤ (memSize.toUInt64 - addr).toNat := hok.2
  have hltUsz : addr.toNat < USize.size := by omega
  have hUsz : addr.toUSize.toNat = addr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]
  omega

public theorem scanRange4_addr_ok {i lim base : UInt64} {memSize : Nat}
    (hfit : base.toNat + lim.toNat * 4 ≤ memSize) (hsz : memSize < USize.size)
    (hlt : i < lim) :
    (scanU32Addr base i).toUSize.toNat + 3 < memSize := by
  have hltNat : i.toNat < lim.toNat := hlt
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hshl2 : (i <<< 2).toNat = i.toNat * 4 := by
    have hm : UInt64.toNat 2 % 64 = 2 := by decide
    rw [UInt64.toNat_shiftLeft, hm]
    simp only [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have haddrNat : (scanU32Addr base i).toNat = base.toNat + i.toNat * 4 := by
    unfold scanU32Addr
    rw [UInt64.toNat_add, hshl2, Nat.mod_eq_of_lt (by omega)]
  have hsum_ltUsz : base.toNat + i.toNat * 4 < USize.size := by omega
  have haddrUsz : (scanU32Addr base i).toUSize.toNat = base.toNat + i.toNat * 4 := by
    rw [UInt64.toNat_toUSize, haddrNat, Nat.mod_eq_of_lt hsum_ltUsz]
  omega

public theorem scanRange4OkU64_fit {memSize : Nat} {lo hi base : UInt64}
    (hsz : memSize < USize.size) (hlt : lo < hi)
    (hok : scanRange4OkU64 memSize.toUInt64 lo hi base = true) :
    base.toNat + hi.toNat * 4 ≤ memSize := by
  have hltD : decide (lo < hi) = true := decide_eq_true hlt
  unfold scanRange4OkU64 at hok
  simp only [hltD, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hbNat : base.toNat ≤ memSize.toUInt64.toNat := hok.1
  have hsub : (memSize.toUInt64 - base).toNat = memSize - base.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
  have hshr : ((memSize.toUInt64 - base) >>> 2).toNat = (memSize - base.toNat) / 4 := by
    have hm : UInt64.toNat 2 % 64 = 2 := by decide
    rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
  have hhiNat : hi.toNat ≤ ((memSize.toUInt64 - base) >>> 2).toNat := hok.2
  omega

@[expose] public section

end

public theorem scanAddr8OkU64_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : scanAddr8OkU64 memSize.toUInt64 addr = true) :
    addr.toUSize.toNat + 7 < memSize := by
  unfold scanAddr8OkU64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hle : addr.toNat ≤ memSize := by
    have : addr.toNat ≤ memSize.toUInt64.toNat := hok.1; omega
  have hdiff : (memSize.toUInt64 - addr).toNat = memSize - addr.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
  have h8 : 8 ≤ (memSize.toUInt64 - addr).toNat := hok.2
  have hltUsz : addr.toNat < USize.size := by omega
  have hUsz : addr.toUSize.toNat = addr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]
  omega

public theorem scanRange8_addr_ok {i lim base : UInt64} {memSize : Nat}
    (hfit : base.toNat + lim.toNat * 8 ≤ memSize) (hsz : memSize < USize.size)
    (hlt : i < lim) :
    (scanU64Addr base i).toUSize.toNat + 7 < memSize := by
  have hltNat : i.toNat < lim.toNat := hlt
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hshl3 : (i <<< 3).toNat = i.toNat * 8 := by
    have hm : UInt64.toNat 3 % 64 = 3 := by decide
    rw [UInt64.toNat_shiftLeft, hm]
    simp only [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have haddrNat : (scanU64Addr base i).toNat = base.toNat + i.toNat * 8 := by
    unfold scanU64Addr
    rw [UInt64.toNat_add, hshl3, Nat.mod_eq_of_lt (by omega)]
  have hsum_ltUsz : base.toNat + i.toNat * 8 < USize.size := by omega
  have haddrUsz : (scanU64Addr base i).toUSize.toNat = base.toNat + i.toNat * 8 := by
    rw [UInt64.toNat_toUSize, haddrNat, Nat.mod_eq_of_lt hsum_ltUsz]
  omega

public theorem scanU8_ptr_lt {p pEnd : UInt64} {memSize : Nat}
    (hsz : memSize < USize.size) (hlt : p < pEnd) (hend : pEnd.toNat ≤ memSize) :
    p.toUSize.toNat < memSize := by
  have hltNat : p.toNat < pEnd.toNat := hlt
  have hltUsz : p.toNat < USize.size := by omega
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]
  omega

@[expose] public section

/-- Tail-recursive zero-bounds-check `ByteArray` loop for `scanU64AndNz` over `[i, lim)`. -/
def scanU64AndNzCore (base mask lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (i : UInt64) : Bool × UInt64 × UInt64 :=
  if hlt : i < lim then
    let addr := scanU64Addr base i
    let w := ld8 mem addr.toUSize (scanRange8_addr_ok hfit hsz hlt) hsz
    let v := w &&& mask
    if v != 0 then
      (true, i, v)
    else
      scanU64AndNzCore base mask lim mem hsz hfit (i + 1)
  else
    (false, i, 0)
termination_by lim.toNat - i.toNat
decreasing_by
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

/-- Pure-Lean zero-bounds-check `scanU64AndNz` kernel over `ByteArray`.
Returns `none` iff the `O(1)` up-front bounds/wrap check fails; otherwise returns
`some (found, iFinal, valFinal)`. -/
@[inline] def scanU64AndNz (idx32 : Bool) (i0 lim base mask : UInt64) (mem : @& ByteArray) :
    Option (Bool × UInt64 × UInt64) :=
  if hchk : checkScanU64Bounds idx32 i0 lim base mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size
      · exact h
      · simp [checkScanU64Bounds, h] at hchk
    have hparts : scanIdxNoWrapB idx32 i0 lim = true ∧
        scanAddr8OkU64 mem.size.toUInt64 (scanU64Addr base i0) = true ∧
        scanRange8OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
      simpa [checkScanU64Bounds, hsz, Bool.and_eq_true, and_assoc] using hchk
    let addr0 := scanU64Addr base i0
    let w0 := ld8 mem addr0.toUSize (scanAddr8OkU64_lt hsz hparts.2.1) hsz
    let v0 := w0 &&& mask
    if v0 != 0 then
      some (true, i0, v0)
    else
      let i1 := i0 + 1
      if hlt : i1 < lim then
        have hfit : base.toNat + lim.toNat * 8 ≤ mem.size := by
          have hok := hparts.2.2
          have hltD : decide (i0 + 1 < lim) = true := decide_eq_true hlt
          unfold scanRange8OkU64 at hok
          simp only [hltD, Bool.not_true, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hok
          have husz : USize.size ≤ 2 ^ 64 := USize.size_le
          have hszNat : mem.size.toUInt64.toNat = mem.size := by
            rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          have hbNat : base.toNat ≤ mem.size.toUInt64.toNat := hok.1
          have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
            rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
          have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat =
              (mem.size - base.toNat) / 8 := by
            have hm : UInt64.toNat 3 % 64 = 3 := by decide
            rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
          have hhiNat : lim.toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hok.2
          omega
        some (scanU64AndNzCore base mask lim mem hsz hfit i1)
      else
        some (false, i1, 0)
  else
    none

/-- Tail-recursive zero-bounds-check `ByteArray` loop for `scanU8SkipWs` over `[p, pEnd)`. -/
def scanU8SkipWsCore (pEnd : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (p lastC lastP1 : UInt64) : Bool × UInt64 × UInt64 × UInt64 :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let p1 := p + 1
    if isAsciiWs c then
      scanU8SkipWsCore pEnd mem hsz hend p1 c p1
    else
      (false, p, c, p1)
  else
    (true, p, lastC, lastP1)
termination_by pEnd.toNat - p.toNat
decreasing_by
  have hltNat : p.toNat < pEnd.toNat := hlt
  have hno : p.toNat + 1 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
  have hstep : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

/-- Pure-Lean zero-bounds-check `scanU8SkipWs` kernel over `ByteArray`.
Returns `none` iff `p0 > pEnd` or `pEnd > mem.size`; otherwise returns
`some (isEof, pFinal, lastC, lastP1)`. -/
@[inline] def scanU8SkipWs (p0 pEnd cInit p1Init : UInt64) (mem : @& ByteArray) :
    Option (Bool × UInt64 × UInt64 × UInt64) :=
  if hchk : checkScanU8WsBounds p0 pEnd mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size
      · exact h
      · simp [checkScanU8WsBounds, h] at hchk
    have hend : pEnd.toNat ≤ mem.size := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      have hszNat : mem.size.toUInt64.toNat = mem.size := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      simp only [checkScanU8WsBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
        decide_eq_true_eq] at hchk
      have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
      omega
    some (scanU8SkipWsCore pEnd mem hsz hend p0 cInit p1Init)
  else
    none

/-- Tail-recursive zero-bounds-check `ByteArray` loop for `scanU8ParseDec` over `[p, pEnd)`. -/
def scanU8ParseDecCore (pEnd lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (p val lastC lastD : UInt64) : ScanDecExit × UInt64 × UInt64 × UInt64 × UInt64 :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let d := c - 48
    if d < 10 then
      let val' := val * 10 + d
      if val' < lim then
        scanU8ParseDecCore pEnd lim mem hsz hend (p + 1) val' c d
      else
        (.ovf, p, val', c, d)
    else
      (.nonDig, p, val, c, d)
  else
    (.eof, p, val, lastC, lastD)
termination_by pEnd.toNat - p.toNat
decreasing_by
  have hltNat : p.toNat < pEnd.toNat := hlt
  have hno : p.toNat + 1 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
  have hstep : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

/-- Pure-Lean zero-bounds-check `scanU8ParseDec` kernel over `ByteArray`.
Returns `none` iff the `O(1)` up-front bounds guard fails; otherwise returns
`some (exitKind, pFinal, valFinal, lastC, lastD)`. -/
@[inline] def scanU8ParseDec (isRotated : Bool) (p0 pEnd val0 lim cInit dInit : UInt64)
    (mem : @& ByteArray) : Option (ScanDecExit × UInt64 × UInt64 × UInt64 × UInt64) :=
  if hchk : checkScanU8DecBounds isRotated p0 pEnd mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size
      · exact h
      · simp [checkScanU8DecBounds, h] at hchk
    have hend : pEnd.toNat ≤ mem.size := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      have hszNat : mem.size.toUInt64.toNat = mem.size := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      simp only [checkScanU8DecBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
        decide_eq_true_eq] at hchk
      have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
      omega
    some (scanU8ParseDecCore pEnd lim mem hsz hend p0 val0 cInit dInit)
  else
    none

/-- Pure-Lean zero-bounds-check `scanU8SkipWsRot` kernel over `ByteArray` (`p0 < pEnd`).
Returns `some (isEof, pFinal, lastC)`. -/
@[inline] def scanU8SkipWsRot (p0 pEnd : UInt64) (mem : @& ByteArray) :
    Option (Bool × UInt64 × UInt64) :=
  if hchk : checkScanU8WsRotBounds p0 pEnd mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size
      · exact h
      · simp [checkScanU8WsRotBounds, h] at hchk
    have hend : pEnd.toNat ≤ mem.size := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      have hszNat : mem.size.toUInt64.toNat = mem.size := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      simp only [checkScanU8WsRotBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
        decide_eq_true_eq] at hchk
      have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
      omega
    let (isEof, pFinal, lastC, _) := scanU8SkipWsCore pEnd mem hsz hend p0 0 0
    some (isEof, pFinal, lastC)
  else
    none

/-- Tail-recursive zero-bounds-check `ByteArray` loop for `scanU32OrEq` over `[i, lim)`. -/
def scanU32OrEqCore (base target lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i acc : UInt64) : UInt64 × UInt64 :=
  if hlt : i < lim then
    let v := ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz
    if v == target then
      (lim, acc ||| 1)
    else
      scanU32OrEqCore base target lim mem hsz hfit (i + 1) acc
  else
    (i, acc)
termination_by lim.toNat - i.toNat
decreasing_by
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

/-- Pure-Lean zero-bounds-check `scanU32OrEq` kernel over `ByteArray`.
Returns `some (iFinal, accFinal)`. -/
@[inline] def scanU32OrEq (idx32 : Bool) (i0 lim base target acc0 : UInt64) (mem : @& ByteArray) :
    Option (UInt64 × UInt64) :=
  if hchk : checkScanU32OrEqBounds idx32 i0 lim base mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size
      · exact h
      · simp [checkScanU32OrEqBounds, h] at hchk
    have hparts : scanIdxNoWrapB idx32 i0 lim = true ∧
        scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr base i0) = true ∧
        scanRange4OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
      simpa [checkScanU32OrEqBounds, hsz, Bool.and_eq_true, and_assoc] using hchk
    let v0 := ld4 mem (scanU32Addr base i0).toUSize (scanAddr4OkU64_lt hsz hparts.2.1) hsz
    let acc1 := if v0 == target then acc0 ||| 1 else acc0
    let i1 := i0 + 1
    if hlt : i1 < lim then
      if (acc1 &&& 1) != 0 then
        some (lim, acc1)
      else
        let hfit := scanRange4OkU64_fit hsz hlt hparts.2.2
        some (scanU32OrEqCore base target lim mem hsz hfit i1 acc1)
    else
      some (i1, acc1)
  else
    none

/-- Tail-recursive zero-bounds-check `ByteArray` loop for `scanU32ShlEq` over `[i, lim)`. -/
def scanU32ShlEqCore (base target maskSh lim : UInt64) (sh : UInt8) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i : UInt64) : Bool × UInt64 :=
  if hlt : i < lim then
    let v := ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz
    let w := (v <<< sh.toUInt64) &&& maskSh
    if w == target then
      (true, i)
    else
      scanU32ShlEqCore base target maskSh lim sh mem hsz hfit (i + 1)
  else
    (false, i)
termination_by lim.toNat - i.toNat
decreasing_by
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

/-- Pure-Lean zero-bounds-check `scanU32ShlEq` kernel over `ByteArray`.
Returns `some (found, iFinal)`. -/
@[inline] def scanU32ShlEq (idx32 isRotated : Bool) (sh : UInt8) (maskSh i0 lim base target :
  UInt64)
    (mem : @& ByteArray) : Option (Bool × UInt64) :=
  if hchk : checkScanU32ShlEqBounds idx32 isRotated i0 lim base mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size
      · exact h
      · simp [checkScanU32ShlEqBounds, h] at hchk
    if hrot : isRotated then
      have hparts : scanIdxNoWrapB idx32 i0 lim = true ∧
          scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr base i0) = true ∧
          scanRange4OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
        simpa [checkScanU32ShlEqBounds, hsz, hrot, Bool.and_eq_true, and_assoc] using hchk
      let v0 := ld4 mem (scanU32Addr base i0).toUSize (scanAddr4OkU64_lt hsz hparts.2.1) hsz
      let w0 := (v0 <<< sh.toUInt64) &&& maskSh
      if w0 == target then
        some (true, i0)
      else
        let i1 := i0 + 1
        if hlt : i1 < lim then
          let hfit := scanRange4OkU64_fit hsz hlt hparts.2.2
          some (scanU32ShlEqCore base target maskSh lim sh mem hsz hfit i1)
        else
          some (false, i1)
    else
      if hlt : i0 < lim then
        have hok : scanRange4OkU64 mem.size.toUInt64 i0 lim base = true := by
          have hltD : decide (i0 < lim) = true := decide_eq_true hlt
          exact (by simpa [checkScanU32ShlEqBounds, hsz, hrot, hltD, Bool.and_eq_true] using hchk :
            _ ∧ scanRange4OkU64 mem.size.toUInt64 i0 lim base = true).2
        let hfit := scanRange4OkU64_fit hsz hlt hok
        some (scanU32ShlEqCore base target maskSh lim sh mem hsz hfit i0)
      else
        some (false, i0)
  else
    none

/-! ## 4. Abstract-Frame (`List UInt64`) & Flat-Frame (`ByteArray`) Executors -/

/-- Execute `ScanU64AndNzDesc` on an abstract frame `f` and `ByteArray` `mem`, returning
`some (nextOff, f')`. -/
@[inline] def execScanU64Frame (desc : ScanU64AndNzDesc) (f : List UInt64) (mem : ByteArray) :
    Option (Nat × List UInt64) :=
  let i0 := AVM.frameGet f desc.sIdx
  let lim := AVM.frameGet f desc.sLim
  let base := AVM.frameGet f desc.sBase
  let mask := AVM.frameGet f desc.sMask
  match scanU64AndNz desc.idx32 i0 lim base mask mem with
  | none => none
  | some (found, iFinal, vFinal) =>
    let f1 := AVM.frameSet f desc.sIdx iFinal
    let f2 := AVM.frameSet f1 desc.sVal vFinal
    some (if found then desc.foundOff else desc.exitOff, f2)

/-- Execute `ScanU8WsDesc` on an abstract frame `f` and `ByteArray` `mem`, returning
`some (nextOff, f')`. -/
@[inline] def execScanU8WsFrame (desc : ScanU8WsDesc) (f : List UInt64) (mem : ByteArray) :
    Option (Nat × List UInt64) :=
  let p0 := AVM.frameGet f desc.sP
  let pEnd := AVM.frameGet f desc.sEnd
  let c0 := match desc.sC? with | some sc => AVM.frameGet f sc | none => 0
  let p10 := match desc.sP1? with | some sp1 => AVM.frameGet f sp1 | none => 0
  match scanU8SkipWs p0 pEnd c0 p10 mem with
  | none => none
  | some (isEof, pFinal, lastC, lastP1) =>
    let f1 := AVM.frameSet f desc.sP pFinal
    let f2 := frameSetOpt f1 desc.sC? lastC
    let f3 := frameSetOpt f2 desc.sP1? lastP1
    some (if isEof then desc.eofOff else desc.nonWsOff, f3)

/-- Execute `ScanU8DecDesc` on an abstract frame `f` and `ByteArray` `mem`, returning
`some (nextOff, f')`. -/
@[inline] def execScanU8DecFrame (desc : ScanU8DecDesc) (f : List UInt64) (mem : ByteArray) :
    Option (Nat × List UInt64) :=
  let p0 := AVM.frameGet f desc.sP
  let pEnd := AVM.frameGet f desc.sEnd
  let val0 := AVM.frameGet f desc.sVal
  let c0 := AVM.frameGet f desc.sC
  let d0 := AVM.frameGet f desc.sD
  match scanU8ParseDec desc.isRotated p0 pEnd val0 desc.lim c0 d0 mem with
  | none => none
  | some (ex, pFinal, valFinal, lastC, lastD) =>
    let f1 := AVM.frameSet f desc.sP pFinal
    let f2 := AVM.frameSet f1 desc.sVal valFinal
    let f3 := AVM.frameSet f2 desc.sC lastC
    let f4 := AVM.frameSet f3 desc.sD lastD
    let nextOff := match ex with
      | .nonDig => desc.nonDigOff
      | .ovf => desc.ovfOff
      | .eof => desc.eofOff
    some (nextOff, f4)

/-- Unified abstract-frame executor for any `ScanKernelDesc`. -/
@[inline] def execScanKernelFrame (desc : ScanKernelDesc) (f : List UInt64) (mem : ByteArray) :
    Option (Nat × List UInt64) :=
  match desc with
  | .u64AndNz d => execScanU64Frame d f mem
  | .u8Ws d => execScanU8WsFrame d f mem
  | .u8Dec d => execScanU8DecFrame d f mem
  | .u8WsRot d => execScanU8WsFrame d f mem
  | .u32OrEq _ => none
  | .u32ShlEq _ => none

/-- Execute `ScanU64AndNzDesc` on a flat `ByteArray` register frame `hi` and memory `mem`. -/
@[inline] def execScanU64Hi (desc : ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Nat × ByteArray) :=
  if hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size then
    if hsLim : desc.sLim.toNat * 8 + 7 < hi.size then
      if hsBase : desc.sBase.toNat * 8 + 7 < hi.size then
        if hsMask : desc.sMask.toNat * 8 + 7 < hi.size then
          if hsVal : desc.sVal.toNat * 8 + 7 < hi.size then
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            let lim := Frame.get hi desc.sLim hsLim hhi
            let base := Frame.get hi desc.sBase hsBase hhi
            let mask := Frame.get hi desc.sMask hsMask hhi
            match scanU64AndNz desc.idx32 i0 lim base mask mem with
            | none => none
            | some (found, iFinal, vFinal) =>
              let hi1 := Frame.set hi desc.sIdx iFinal hsIdx hhi
              have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iFinal hsIdx hhi
              have hsVal1 : Frame.SlotOk hi1 desc.sVal := by
                unfold Frame.SlotOk; rw [hsz1]; exact hsVal
              let hi2 := Frame.set hi1 desc.sVal vFinal hsVal1 (hsz1 ▸ hhi)
              some (if found then desc.foundOff else desc.exitOff, hi2)
          else none
        else none
      else none
    else none
  else none

/-- Helper: optionally write a slot in a flat `ByteArray` frame `hi`. -/
@[inline] def frameSetOptHi (hi : ByteArray) (s? : Option Slot) (v : UInt64)
    (hhi : hi.size < USize.size) : Option ByteArray :=
  match s? with
  | none => some hi
  | some s =>
    if hs : s.toNat * 8 + 7 < hi.size then some (Frame.set hi s v hs hhi) else none

/-- Execute `ScanU8WsDesc` on a flat `ByteArray` register frame `hi` and memory `mem`. -/
@[inline] def execScanU8WsHi (desc : ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Nat × ByteArray) :=
  let readOpt (s? : Option Slot) : Option UInt64 :=
    match s? with
    | none => some 0
    | some s => if hs : s.toNat * 8 + 7 < hi.size then some (Frame.get hi s hs hhi) else none
  if hsP : desc.sP.toNat * 8 + 7 < hi.size then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < hi.size then
      match readOpt desc.sC?, readOpt desc.sP1? with
      | some c0, some p10 =>
        let p0 := Frame.get hi desc.sP hsP hhi
        let pEnd := Frame.get hi desc.sEnd hsEnd hhi
        match scanU8SkipWs p0 pEnd c0 p10 mem with
        | none => none
        | some (isEof, pFinal, lastC, lastP1) =>
          let hi1 := Frame.set hi desc.sP pFinal hsP hhi
          have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sP pFinal hsP hhi
          match frameSetOptHi hi1 desc.sC? lastC (hsz1 ▸ hhi) with
          | none => none
          | some hi2 =>
            if hsz2 : hi2.size < USize.size then
              match frameSetOptHi hi2 desc.sP1? lastP1 hsz2 with
              | none => none
              | some hi3 => some (if isEof then desc.eofOff else desc.nonWsOff, hi3)
            else none
      | _, _ => none
    else none
  else none

/-- Helper: write slot `s` in `hi` preserving `out.size = sz`. -/
@[inline] def frameSetSzHi (sz : Nat) (hlim : sz < USize.size) (hi : ByteArray)
    (hsz : hi.size = sz) (s : Slot) (v : UInt64) (hs : s.toNat * 8 + 7 < sz) :
    { out : ByteArray // out.size = sz } :=
  let hs' : Frame.SlotOk hi s := by unfold Frame.SlotOk; omega
  let hhi : hi.size < USize.size := hsz ▸ hlim
  ⟨Frame.set hi s v hs' hhi, (Frame.set_size hi s v hs' hhi).trans hsz⟩

/-- Execute `ScanU8DecDesc` on a flat `ByteArray` register frame `hi` and memory `mem`. -/
@[inline] def execScanU8DecHi (desc : ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Nat × ByteArray) :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hsVal : desc.sVal.toNat * 8 + 7 < sz then
        if hsC : desc.sC.toNat * 8 + 7 < sz then
          if hsD : desc.sD.toNat * 8 + 7 < sz then
            let p0 := Frame.get hi desc.sP hsP hhi
            let pEnd := Frame.get hi desc.sEnd hsEnd hhi
            let val0 := Frame.get hi desc.sVal hsVal hhi
            let c0 := Frame.get hi desc.sC hsC hhi
            let d0 := Frame.get hi desc.sD hsD hhi
            match scanU8ParseDec desc.isRotated p0 pEnd val0 desc.lim c0 d0 mem with
            | none => none
            | some (ex, pFinal, valFinal, lastC, lastD) =>
              let r1 := frameSetSzHi sz hhi hi rfl desc.sP pFinal hsP
              let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sVal valFinal hsVal
              let r3 := frameSetSzHi sz hhi r2.1 r2.2 desc.sC lastC hsC
              let r4 := frameSetSzHi sz hhi r3.1 r3.2 desc.sD lastD hsD
              let nextOff := match ex with
                | .nonDig => desc.nonDigOff
                | .ovf => desc.ovfOff
                | .eof => desc.eofOff
              some (nextOff, r4.1)
          else none
        else none
      else none
    else none
  else none

/-- Execute rotated `ScanU8WsDesc` on a flat `ByteArray` register frame `hi` and memory `mem`. -/
@[inline] def execScanU8WsRotHi (desc : ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Nat × ByteArray) :=
  if hsP : desc.sP.toNat * 8 + 7 < hi.size then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < hi.size then
      let p0 := Frame.get hi desc.sP hsP hhi
      let pEnd := Frame.get hi desc.sEnd hsEnd hhi
      match scanU8SkipWsRot p0 pEnd mem with
      | none => none
      | some (isEof, pFinal, lastC) =>
        let hi1 := Frame.set hi desc.sP pFinal hsP hhi
        have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sP pFinal hsP hhi
        match frameSetOptHi hi1 desc.sC? lastC (hsz1 ▸ hhi) with
        | none => none
        | some hi2 => some (if isEof then desc.eofOff else desc.nonWsOff, hi2)
    else none
  else none

/-- Execute `ScanU32OrEqDesc` on a flat `ByteArray` register frame `hi` and memory `mem`. -/
@[inline] def execScanU32OrEqHi (desc : ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Nat × ByteArray) :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsTgt : desc.sTarget.toNat * 8 + 7 < sz then
          if hsAcc : desc.sAcc.toNat * 8 + 7 < sz then
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            let lim := Frame.get hi desc.sLim hsLim hhi
            let base := Frame.get hi desc.sBase hsBase hhi
            let target := Frame.get hi desc.sTarget hsTgt hhi
            let acc0 := Frame.get hi desc.sAcc hsAcc hhi
            match scanU32OrEq desc.idx32 i0 lim base target acc0 mem with
            | none => none
            | some (iFinal, accFinal) =>
              let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx iFinal hsIdx
              let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sAcc accFinal hsAcc
              some (desc.exitOff, r2.1)
          else none
        else none
      else none
    else none
  else none

/-- Execute `ScanU32ShlEqDesc` on a flat `ByteArray` register frame `hi` and memory `mem`. -/
@[inline] def execScanU32ShlEqHi (desc : ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Nat × ByteArray) :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsTgt : desc.sTarget.toNat * 8 + 7 < sz then
          let i0 := Frame.get hi desc.sIdx hsIdx hhi
          let lim := Frame.get hi desc.sLim hsLim hhi
          let base := Frame.get hi desc.sBase hsBase hhi
          let target := Frame.get hi desc.sTarget hsTgt hhi
          match scanU32ShlEq desc.idx32 desc.isRotated desc.sh desc.maskSh
              i0 lim base target mem with
          | none => none
          | some (found, iFinal) =>
            let hi1 := Frame.set hi desc.sIdx iFinal hsIdx hhi
            some (if found then desc.foundOff else desc.exitOff, hi1)
        else none
      else none
    else none
  else none

/-- Unified flat-frame executor for any `ScanKernelDesc` (ready for `Pack64VM`). -/
@[inline] def execScanKernelHi (desc : ScanKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Nat × ByteArray) :=
  match desc with
  | .u64AndNz d => execScanU64Hi d hi mem hhi
  | .u8Ws d => execScanU8WsHi d hi mem hhi
  | .u8Dec d => execScanU8DecHi d hi mem hhi
  | .u8WsRot d => execScanU8WsRotHi d hi mem hhi
  | .u32OrEq d => execScanU32OrEqHi d hi mem hhi
  | .u32ShlEq d => execScanU32ShlEqHi d hi mem hhi

@[inline] def scanOptSlotOk (s? : @& Option Slot) (sz : Nat) : Bool :=
  match s? with
  | none => true
  | some s => s.toNat * 8 + 7 < sz

@[inline] def scanFrameSetOptLin (sz : Nat) (hlim : sz < USize.size) (hi : ByteArray)
    (hsz : hi.size = sz) (s? : @& Option Slot) (v : UInt64) (hok : scanOptSlotOk s? sz = true) :
    { out : ByteArray // out.size = sz } :=
  match hs? : s? with
  | none => ⟨hi, hsz⟩
  | some s =>
    have hs : s.toNat * 8 + 7 < sz := by
      simpa [scanOptSlotOk, hs?, decide_eq_true_eq] using hok
    frameSetSzHi sz hlim hi hsz s v hs

private theorem scanFrameSetOptLin_eq {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s? : Option Slot} {v : UInt64}
    (hok : scanOptSlotOk s? sz = true) :
    frameSetOptHi hi s? v (hsz ▸ hlim) = some (scanFrameSetOptLin sz hlim hi hsz s? v hok).1 := by
  cases s? with
  | none => rfl
  | some s =>
    have h1 : s.toNat * 8 + 7 < sz := by simpa [scanOptSlotOk, decide_eq_true_eq] using hok
    have hs : s.toNat * 8 + 7 < hi.size := by omega
    dsimp only [frameSetOptHi, scanFrameSetOptLin, frameSetSzHi]
    simp only [hs, ↓reduceDIte]

private theorem scanU8WsOpt_none_eq {sz : Nat} {hi : ByteArray} {hsz : hi.size = sz}
    {hhi : hi.size < USize.size} {s? : Option Slot} {v : UInt64}
    (hbad : scanOptSlotOk s? sz = false) :
    frameSetOptHi hi s? v hhi = none := by
  cases s? with | none => cases hbad | some s =>
    have h1 : ¬(s.toNat * 8 + 7 < sz) := by simpa [scanOptSlotOk, decide_eq_true_eq] using hbad
    have hnb : ¬(s.toNat * 8 + 7 < hi.size) := by omega
    simp [frameSetOptHi, hnb]

private theorem scan_dec_lt {a b : UInt64} (h : a < b) : b.toNat - (a + 1).toNat < b.toNat - a.toNat := by
  have h1 : a.toNat < b.toNat := h
  have hno : a.toNat + 1 < 2 ^ 64 := by have := b.toNat_lt; omega
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hno]; omega

/-- Linear tail-recursive `scanU64AndNz` executor writing `hi` cleanly with 0 tuple allocs. -/
def scanU64AndNzCoreLin (desc : @& ScanU64AndNzDesc) (base mask lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < sz)
    (hsVal : desc.sVal.toNat * 8 + 7 < sz) (hi memRet : ByteArray) (hhiSz : hi.size = sz)
    (i : UInt64) : KernelLinOut Nat :=
  if hlt : i < lim then
    let addr := scanU64Addr base i
    let w := ld8 mem addr.toUSize (scanRange8_addr_ok hfit hsz hlt) hsz
    let v := w &&& mask
    if v != 0 then
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx i hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal v hsVal
      .ok desc.foundOff r2.1 memRet
    else
      scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi memRet hhiSz
        (i + 1)
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx i hsIdx
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal 0 hsVal
    .ok desc.exitOff r2.1 memRet
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

private theorem scanU64AndNzCoreLin_eq (desc : ScanU64AndNzDesc) (base mask lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < sz)
    (hsVal : desc.sVal.toNat * 8 + 7 < sz) (hi memRet : ByteArray) (hhiSz : hi.size = sz)
    (i : UInt64) :
    scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi memRet hhiSz i =
      let (found, iF, vF) := scanU64AndNzCore base mask lim mem hsz hfit i
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx iF hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal vF hsVal
      .ok (if found then desc.foundOff else desc.exitOff) r2.1 memRet := by
  unfold scanU64AndNzCoreLin scanU64AndNzCore
  by_cases hlt : i < lim <;> simp only [hlt, ↓reduceDIte]
  · by_cases hv : ((ld8 mem (scanU64Addr base i).toUSize (scanRange8_addr_ok hfit hsz hlt) hsz &&&
        mask) != 0) = true <;>
      simp only [hv, ↓reduceIte, Bool.false_eq_true]
    exact scanU64AndNzCoreLin_eq desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi memRet
      hhiSz (i + 1)
  · rfl
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU64HiLin (desc : @& ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsMask : desc.sMask.toNat * 8 + 7 < sz then
          if hsVal : desc.sVal.toNat * 8 + 7 < sz then
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            let lim := Frame.get hi desc.sLim hsLim hhi
            let base := Frame.get hi desc.sBase hsBase hhi
            let mask := Frame.get hi desc.sMask hsMask hhi
            if hchk : checkScanU64Bounds desc.idx32 i0 lim base mem then
              have hsz : mem.size < USize.size := by
                by_cases h : mem.size < USize.size; exact h
                simp [checkScanU64Bounds, h] at hchk
              have hparts : scanIdxNoWrapB desc.idx32 i0 lim = true ∧
                  scanAddr8OkU64 mem.size.toUInt64 (scanU64Addr base i0) = true ∧
                  scanRange8OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
                simpa [checkScanU64Bounds, hsz, Bool.and_eq_true, and_assoc] using hchk
              let addr0 := scanU64Addr base i0
              let w0 := ld8 mem addr0.toUSize (scanAddr8OkU64_lt hsz hparts.2.1) hsz
              let v0 := w0 &&& mask
              if v0 != 0 then
                let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx i0 hsIdx
                let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sVal v0 hsVal
                .ok desc.foundOff r2.1 mem
              else
                let i1 := i0 + 1
                if hlt : i1 < lim then
                  have hfit : base.toNat + lim.toNat * 8 ≤ mem.size := by
                    have hok := hparts.2.2
                    have hltD : decide (i0 + 1 < lim) = true := decide_eq_true hlt
                    unfold scanRange8OkU64 at hok
                    simp only [hltD, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                      decide_eq_true_eq] at hok
                    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
                    have hszNat : mem.size.toUInt64.toNat = mem.size := by
                      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                    have hbNat : base.toNat ≤ mem.size.toUInt64.toNat := hok.1
                    have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
                      rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
                    have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat =
                        (mem.size - base.toNat) / 8 := by
                      have hm : UInt64.toNat 3 % 64 = 3 := by decide
                      rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
                    have hhiNat : lim.toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hok.2
                    omega
                  scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hhi hsIdx hsVal hi mem
                    rfl i1
                else
                  let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx i1 hsIdx
                  let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sVal 0 hsVal
                  .ok desc.exitOff r2.1 mem
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU64HiLin_match (desc : ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU64HiLin desc hi mem hhi =
      match execScanU64Hi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU64HiLin execScanU64Hi scanU64AndNz
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsIdx]
    by_cases hsLim : desc.sLim.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsLim]
      by_cases hsBase : desc.sBase.toNat * 8 + 7 < hi.size
      · simp only [dite_eq_left hsBase]
        by_cases hsMask : desc.sMask.toNat * 8 + 7 < hi.size
        · simp only [dite_eq_left hsMask]
          by_cases hsVal : desc.sVal.toNat * 8 + 7 < hi.size
          · simp only [dite_eq_left hsVal]
            by_cases hchk : checkScanU64Bounds desc.idx32 (Frame.get hi desc.sIdx hsIdx hhi)
                (Frame.get hi desc.sLim hsLim hhi) (Frame.get hi desc.sBase hsBase hhi) mem = true
            · simp only [dite_eq_left hchk, frameSetSzHi]
              split
              · rfl
              · by_cases hlt : Frame.get hi desc.sIdx hsIdx hhi + 1 <
                    Frame.get hi desc.sLim hsLim hhi
                · simp only [dite_eq_left hlt]; rw [scanU64AndNzCoreLin_eq]; rfl
                · simp only [dite_eq_right hlt, ↓reduceIte, Bool.false_eq_true]
            · simp only [dite_eq_right hchk]
          · simp only [dite_eq_right hsVal]
        · simp only [dite_eq_right hsMask]
      · simp only [dite_eq_right hsBase]
    · simp only [dite_eq_right hsLim]
  · simp only [dite_eq_right hsIdx]

/-- Linear tail-recursive `scanU8SkipWs` writing `hi` cleanly without tuple/Option boxes. -/
def scanU8SkipWsCoreLin (desc : @& ScanU8WsDesc) (pEnd : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true) (hOkP1 : scanOptSlotOk desc.sP1? sz = true)
    (hi memRet : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) : KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let p1 := p + 1
    if isAsciiWs c then
      scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi memRet hhiSz p1 c p1
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? p1 hOkP1
      .ok desc.nonWsOff r3.1 memRet
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? lastC hOkC
    let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? lastP1 hOkP1
    .ok desc.eofOff r3.1 memRet
termination_by pEnd.toNat - p.toNat
decreasing_by
  have hltNat : p.toNat < pEnd.toNat := hlt
  have hno : p.toNat + 1 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
  have hstep : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

private theorem scanU8SkipWsCoreLin_eq (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true) (hOkP1 : scanOptSlotOk desc.sP1? sz = true)
    (hi memRet : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) :
    scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi memRet hhiSz
        p lastC lastP1 =
      let (isEof, pF, cF, p1F) := scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? p1F hOkP1
      .ok (if isEof then desc.eofOff else desc.nonWsOff) r3.1 memRet := by
  unfold scanU8SkipWsCoreLin scanU8SkipWsCore
  by_cases hlt : p < pEnd <;> simp only [hlt, ↓reduceDIte]
  · by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true <;>
      simp only [hws, ↓reduceIte, Bool.false_eq_true]
    exact scanU8SkipWsCoreLin_eq desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi memRet hhiSz
      (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) (p + 1)
  · rfl
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8WsHiLin (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hOkC : scanOptSlotOk desc.sC? sz then
        if hOkP1 : scanOptSlotOk desc.sP1? sz then
          let c0 : UInt64 := match hcs : desc.sC? with
            | none => 0
            | some s =>
              have hs : s.toNat * 8 + 7 < sz := by
                simpa [scanOptSlotOk, hcs, decide_eq_true_eq] using hOkC
              Frame.get hi s hs hhi
          let p10 : UInt64 := match hp1s : desc.sP1? with
            | none => 0
            | some s =>
              have hs : s.toNat * 8 + 7 < sz := by
                simpa [scanOptSlotOk, hp1s, decide_eq_true_eq] using hOkP1
              Frame.get hi s hs hhi
          let p0 := Frame.get hi desc.sP hsP hhi
          let pEnd := Frame.get hi desc.sEnd hsEnd hhi
          if hchk : checkScanU8WsBounds p0 pEnd mem then
            have hsz : mem.size < USize.size := by
              by_cases h : mem.size < USize.size; exact h
              simp [checkScanU8WsBounds, h] at hchk
            have hend : pEnd.toNat ≤ mem.size := by
              have husz : USize.size ≤ 2 ^ 64 := USize.size_le
              have hszNat : mem.size.toUInt64.toNat = mem.size := by
                rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
              simp only [checkScanU8WsBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
                decide_eq_true_eq] at hchk
              have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
              omega
            scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hhi hsP hOkC hOkP1 hi mem rfl
              p0 c0 p10
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU8WsHiLin_match (desc : ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8WsHiLin desc hi mem hhi =
      match execScanU8WsHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  rcases desc with ⟨sP, sEnd, sC?, sP1?, headerOff, eofOff, nonWsOff⟩
  unfold execScanU8WsHiLin execScanU8WsHi
  by_cases hsP : sP.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsP]
    by_cases hsEnd : sEnd.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsEnd]
      cases sC? with
      | none =>
        cases sP1? with
        | none =>
          simp only [scanOptSlotOk, ↓reduceDIte]
          unfold scanU8SkipWs
          by_cases hchk : checkScanU8WsBounds (Frame.get hi sP hsP hhi)
              (Frame.get hi sEnd hsEnd hhi) mem = true
          · simp only [dite_eq_left hchk]; rw [scanU8SkipWsCoreLin_eq]
            rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
            have hhi1 : (Frame.set hi sP pF hsP hhi).size < USize.size :=
              (Frame.set_size hi sP pF hsP hhi).symm ▸ hhi
            simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hhi1]
          · simp only [dite_eq_right hchk]
        | some sp1 =>
          simp only [scanOptSlotOk]
          by_cases hsP1 : sp1.toNat * 8 + 7 < hi.size
          · simp only [decide_eq_true hsP1, ↓reduceDIte, dite_eq_left hsP1]
            unfold scanU8SkipWs
            by_cases hchk : checkScanU8WsBounds (Frame.get hi sP hsP hhi)
                (Frame.get hi sEnd hsEnd hhi) mem = true
            · simp only [dite_eq_left hchk]; rw [scanU8SkipWsCoreLin_eq]
              rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
              have hsz1 := Frame.set_size hi sP pF hsP hhi
              have hhi1 : (Frame.set hi sP pF hsP hhi).size < USize.size := hsz1.symm ▸ hhi
              have hsP1_1 : sp1.toNat * 8 + 7 < (Frame.set hi sP pF hsP hhi).size :=
                hsz1.symm ▸ hsP1
              simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hhi1,
                dite_eq_left hsP1_1]
            · simp only [dite_eq_right hchk]
          · simp only [decide_eq_false hsP1, Bool.false_eq_true, ↓reduceDIte, dite_eq_right hsP1]
      | some sc =>
        simp only [scanOptSlotOk]
        by_cases hsC : sc.toNat * 8 + 7 < hi.size
        · simp only [decide_eq_true hsC, ↓reduceDIte, dite_eq_left hsC]
          cases sP1? with
          | none =>
            simp only [↓reduceDIte]
            unfold scanU8SkipWs
            by_cases hchk : checkScanU8WsBounds (Frame.get hi sP hsP hhi)
                (Frame.get hi sEnd hsEnd hhi) mem = true
            · simp only [dite_eq_left hchk]; rw [scanU8SkipWsCoreLin_eq]
              rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
              have hsz1 := Frame.set_size hi sP pF hsP hhi
              have hsC1 : sc.toNat * 8 + 7 < (Frame.set hi sP pF hsP hhi).size := hsz1.symm ▸ hsC
              have hhi1 : (Frame.set hi sP pF hsP hhi).size < USize.size := hsz1.symm ▸ hhi
              have hsz2 := Frame.set_size (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1
              have hhi2 : (Frame.set (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1).size <
                  USize.size := hsz2.symm ▸ hhi1
              simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hsC1,
                dite_eq_left hhi2]
            · simp only [dite_eq_right hchk]
          | some sp1 =>
            by_cases hsP1 : sp1.toNat * 8 + 7 < hi.size
            · simp only [decide_eq_true hsP1, ↓reduceDIte, dite_eq_left hsP1]
              unfold scanU8SkipWs
              by_cases hchk : checkScanU8WsBounds (Frame.get hi sP hsP hhi)
                  (Frame.get hi sEnd hsEnd hhi) mem = true
              · simp only [dite_eq_left hchk]; rw [scanU8SkipWsCoreLin_eq]
                rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
                have hsz1 := Frame.set_size hi sP pF hsP hhi
                have hsC1 : sc.toNat * 8 + 7 < (Frame.set hi sP pF hsP hhi).size := hsz1.symm ▸ hsC
                have hhi1 : (Frame.set hi sP pF hsP hhi).size < USize.size := hsz1.symm ▸ hhi
                have hsz2 := Frame.set_size (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1
                have hhi2 : (Frame.set (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1).size <
                    USize.size := hsz2.symm ▸ hhi1
                have hsP12 : sp1.toNat * 8 + 7 <
                    (Frame.set (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1).size :=
                  hsz2.symm ▸ hsz1.symm ▸ hsP1
                simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hsC1,
                  dite_eq_left hhi2, dite_eq_left hsP12]
              · simp only [dite_eq_right hchk]
            · simp only [decide_eq_false hsP1, Bool.false_eq_true, ↓reduceDIte, dite_eq_right hsP1]
        · simp only [decide_eq_false hsC, Bool.false_eq_true, ↓reduceDIte, dite_eq_right hsC]
    · simp only [dite_eq_right hsEnd]
  · simp only [dite_eq_right hsP]

/-- Linear tail-recursive `scanU8ParseDec` writing `hi` cleanly with 0 tuple/Option allocs. -/
def scanU8ParseDecCoreLin (desc : @& ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi memRet : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let d := c - 48
    if d < 10 then
      let val' := val * 10 + d
      if val' < lim then
        scanU8ParseDecCoreLin desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hi memRet hhiSz (p + 1) val' c d
      else
        let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
        let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val' hsVal
        let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
        let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD
        .ok desc.ovfOff r4.1 memRet
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
      let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD
      .ok desc.nonDigOff r4.1 memRet
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
    let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC lastC hsC
    let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD lastD hsD
    .ok desc.eofOff r4.1 memRet
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

private theorem scanU8ParseDecCoreLin_eq (desc : ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi memRet : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    scanU8ParseDecCoreLin desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
        hi memRet hhiSz p val lastC lastD =
      let (ex, pF, valF, cF, dF) := scanU8ParseDecCore pEnd lim mem hsz hend p val lastC lastD
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal valF hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC cF hsC
      let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD dF hsD
      let nextOff := match ex with
        | .nonDig => desc.nonDigOff
        | .ovf => desc.ovfOff
        | .eof => desc.eofOff
      .ok nextOff r4.1 memRet := by
  unfold scanU8ParseDecCoreLin scanU8ParseDecCore
  by_cases hlt : p < pEnd <;> simp only [hlt, ↓reduceDIte]
  · have hd : ((ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10) =
        ((ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10) := rfl
    by_cases hdig : (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10 <;>
      simp only [hdig, ↓reduceIte]
    by_cases hval : val * 10 + (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < lim <;>
      simp only [hval, ↓reduceIte]
    exact scanU8ParseDecCoreLin_eq desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
      hi memRet hhiSz (p + 1) _ _ _
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8DecHiLin (desc : @& ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hsVal : desc.sVal.toNat * 8 + 7 < sz then
        if hsC : desc.sC.toNat * 8 + 7 < sz then
          if hsD : desc.sD.toNat * 8 + 7 < sz then
            let p0 := Frame.get hi desc.sP hsP hhi
            let pEnd := Frame.get hi desc.sEnd hsEnd hhi
            let val0 := Frame.get hi desc.sVal hsVal hhi
            let c0 := Frame.get hi desc.sC hsC hhi
            let d0 := Frame.get hi desc.sD hsD hhi
            if hchk : checkScanU8DecBounds desc.isRotated p0 pEnd mem then
              have hsz : mem.size < USize.size := by
                by_cases h : mem.size < USize.size; exact h
                simp [checkScanU8DecBounds, h] at hchk
              have hend : pEnd.toNat ≤ mem.size := by
                have husz : USize.size ≤ 2 ^ 64 := USize.size_le
                have hszNat : mem.size.toUInt64.toNat = mem.size := by
                  rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                simp only [checkScanU8DecBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
                  decide_eq_true_eq] at hchk
                have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
                omega
              scanU8ParseDecCoreLin desc pEnd desc.lim mem hsz hend sz hhi hsP hsVal hsC hsD
                hi mem rfl p0 val0 c0 d0
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU8DecHiLin_match (desc : ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8DecHiLin desc hi mem hhi =
      match execScanU8DecHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU8DecHiLin execScanU8DecHi scanU8ParseDec
  by_cases hsP : desc.sP.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsP]
    by_cases hsEnd : desc.sEnd.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsEnd]
      by_cases hsVal : desc.sVal.toNat * 8 + 7 < hi.size
      · simp only [dite_eq_left hsVal]
        by_cases hsC : desc.sC.toNat * 8 + 7 < hi.size
        · simp only [dite_eq_left hsC]
          by_cases hsD : desc.sD.toNat * 8 + 7 < hi.size
          · simp only [dite_eq_left hsD]
            by_cases hchk : checkScanU8DecBounds desc.isRotated (Frame.get hi desc.sP hsP hhi)
                (Frame.get hi desc.sEnd hsEnd hhi) mem = true
            · simp only [dite_eq_left hchk]; rw [scanU8ParseDecCoreLin_eq]; rfl
            · simp only [dite_eq_right hchk]
          · simp only [dite_eq_right hsD]
        · simp only [dite_eq_right hsC]
      · simp only [dite_eq_right hsVal]
    · simp only [dite_eq_right hsEnd]
  · simp only [dite_eq_right hsP]

/-- Linear tail-recursive rotated `scanU8SkipWsRot` executor writing `hi` cleanly. -/
def scanU8SkipWsRotCoreLin (desc : @& ScanU8WsDesc) (pEnd : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true)
    (hi memRet : ByteArray) (hhiSz : hi.size = sz) (p lastC : UInt64) : KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let p1 := p + 1
    if isAsciiWs c then
      scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hi memRet hhiSz p1 c
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      .ok desc.nonWsOff r2.1 memRet
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? lastC hOkC
    .ok desc.eofOff r2.1 memRet
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

private theorem scanU8SkipWsRotCoreLin_eq (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true)
    (hi memRet : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) :
    scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hi memRet hhiSz p lastC =
      let (isEof, pF, cF, _) := scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      .ok (if isEof then desc.eofOff else desc.nonWsOff) r2.1 memRet := by
  unfold scanU8SkipWsRotCoreLin scanU8SkipWsCore
  by_cases hlt : p < pEnd <;> simp only [hlt, ↓reduceDIte]
  · by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true <;>
      simp only [hws, ↓reduceIte, Bool.false_eq_true]
    exact scanU8SkipWsRotCoreLin_eq desc pEnd mem hsz hend sz hlim hsP hOkC hi memRet hhiSz
      (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) (p + 1)
  · rfl
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8WsRotHiLin (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hOkC : scanOptSlotOk desc.sC? sz then
        let p0 := Frame.get hi desc.sP hsP hhi
        let pEnd := Frame.get hi desc.sEnd hsEnd hhi
        if hchk : checkScanU8WsRotBounds p0 pEnd mem then
          have hsz : mem.size < USize.size := by
            by_cases h : mem.size < USize.size; exact h
            simp [checkScanU8WsRotBounds, h] at hchk
          have hend : pEnd.toNat ≤ mem.size := by
            have husz : USize.size ≤ 2 ^ 64 := USize.size_le
            have hszNat : mem.size.toUInt64.toNat = mem.size := by
              rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            simp only [checkScanU8WsRotBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
              decide_eq_true_eq] at hchk
            have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
            omega
          scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hhi hsP hOkC hi mem rfl p0 0
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU8WsRotHiLin_match (desc : ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8WsRotHiLin desc hi mem hhi =
      match execScanU8WsRotHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  rcases desc with ⟨sP, sEnd, sC?, sP1?, headerOff, eofOff, nonWsOff⟩
  unfold execScanU8WsRotHiLin execScanU8WsRotHi
  by_cases hsP : sP.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsP]
    by_cases hsEnd : sEnd.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsEnd]
      cases sC? with
      | none =>
        simp only [scanOptSlotOk, ↓reduceDIte]
        unfold scanU8SkipWsRot
        by_cases hchk : checkScanU8WsRotBounds (Frame.get hi sP hsP hhi)
            (Frame.get hi sEnd hsEnd hhi) mem = true
        · simp only [dite_eq_left hchk]; rw [scanU8SkipWsRotCoreLin_eq (lastP1 := 0)]; rfl
        · simp only [dite_eq_right hchk]
      | some sc =>
        simp only [scanOptSlotOk]
        by_cases hsC : sc.toNat * 8 + 7 < hi.size
        · simp only [decide_eq_true hsC, ↓reduceDIte]
          unfold scanU8SkipWsRot
          by_cases hchk : checkScanU8WsRotBounds (Frame.get hi sP hsP hhi)
              (Frame.get hi sEnd hsEnd hhi) mem = true
          · simp only [dite_eq_left hchk]
            rw [scanU8SkipWsRotCoreLin_eq (lastP1 := 0)]
            rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
            have hsC1 : sc.toNat * 8 + 7 < (Frame.set hi sP pF hsP hhi).size :=
              (Frame.set_size hi sP pF hsP hhi).symm ▸ hsC
            simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hsC1]
          · simp only [dite_eq_right hchk]
        · simp only [decide_eq_false hsC, Bool.false_eq_true, ↓reduceDIte]
          cases scanU8SkipWsRot .. with
          | none => rfl
          | some res =>
            have hfsz : (Frame.set hi sP res.2.1 hsP hhi).size = hi.size :=
              Frame.set_size hi sP res.2.1 hsP hhi
            have hnb : ¬(sc.toNat * 8 + 7 < (Frame.set hi sP res.2.1 hsP hhi).size) :=
              hfsz.symm ▸ hsC
            simp [frameSetOptHi, dite_eq_right hnb]
    · simp only [dite_eq_right hsEnd]
  · simp only [dite_eq_right hsP]

@[inline] def execScanU32OrEqHiLin (desc : @& ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsTgt : desc.sTarget.toNat * 8 + 7 < sz then
          if hsAcc : desc.sAcc.toNat * 8 + 7 < sz then
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            let lim := Frame.get hi desc.sLim hsLim hhi
            let base := Frame.get hi desc.sBase hsBase hhi
            let target := Frame.get hi desc.sTarget hsTgt hhi
            let acc0 := Frame.get hi desc.sAcc hsAcc hhi
            match scanU32OrEq desc.idx32 i0 lim base target acc0 mem with
            | none => .fallback hi mem
            | some (iFinal, accFinal) =>
              let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx iFinal hsIdx
              let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sAcc accFinal hsAcc
              .ok desc.exitOff r2.1 mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU32OrEqHiLin_match (desc : ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU32OrEqHiLin desc hi mem hhi =
      match execScanU32OrEqHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU32OrEqHiLin execScanU32OrEqHi
  simp only [frameSetSzHi]
  repeat (first | rfl | (split <;> try rfl))

@[inline] def execScanU32ShlEqHiLin (desc : @& ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsTgt : desc.sTarget.toNat * 8 + 7 < sz then
          let i0 := Frame.get hi desc.sIdx hsIdx hhi
          let lim := Frame.get hi desc.sLim hsLim hhi
          let base := Frame.get hi desc.sBase hsBase hhi
          let target := Frame.get hi desc.sTarget hsTgt hhi
          match scanU32ShlEq desc.idx32 desc.isRotated desc.sh desc.maskSh
              i0 lim base target mem with
          | none => .fallback hi mem
          | some (found, iFinal) =>
            let hi1 := Frame.set hi desc.sIdx iFinal hsIdx hhi
            .ok (if found then desc.foundOff else desc.exitOff) hi1 mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU32ShlEqHiLin_match (desc : ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU32ShlEqHiLin desc hi mem hhi =
      match execScanU32ShlEqHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU32ShlEqHiLin execScanU32ShlEqHi
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsIdx]
    by_cases hsLim : desc.sLim.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsLim]
      by_cases hsBase : desc.sBase.toNat * 8 + 7 < hi.size
      · simp only [dite_eq_left hsBase]
        by_cases hsTgt : desc.sTarget.toNat * 8 + 7 < hi.size
        · simp only [dite_eq_left hsTgt]
          cases scanU32ShlEq .. <;> rfl
        · simp only [dite_eq_right hsTgt]
      · simp only [dite_eq_right hsBase]
    · simp only [dite_eq_right hsLim]
  · simp only [dite_eq_right hsIdx]

/-- Zero-allocation linear unified flat-`ByteArray` executor for `ScanKernelDesc` (`KernelLinOut`).
Borrows `desc` (`@&`), writes `hi` linearly without `hi` COW clones or boxed `Option`/`Prod`. -/
@[noinline] def execScanKernelHiLin (desc : @& ScanKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  match desc with
  | .u64AndNz d => execScanU64HiLin d hi mem hhi
  | .u8Ws d => execScanU8WsHiLin d hi mem hhi
  | .u8Dec d => execScanU8DecHiLin d hi mem hhi
  | .u8WsRot d => execScanU8WsRotHiLin d hi mem hhi
  | .u32OrEq d => execScanU32OrEqHiLin d hi mem hhi
  | .u32ShlEq d => execScanU32ShlEqHiLin d hi mem hhi

private theorem execScanKernelHiLin_match (desc : ScanKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanKernelHiLin desc hi mem hhi =
      match execScanKernelHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  cases desc <;>
    dsimp only [execScanKernelHiLin, execScanKernelHi]
  · exact execScanU64HiLin_match ..
  · exact execScanU8WsHiLin_match ..
  · exact execScanU8DecHiLin_match ..
  · exact execScanU8WsRotHiLin_match ..
  · exact execScanU32OrEqHiLin_match ..
  · exact execScanU32ShlEqHiLin_match ..

public theorem execScanKernelHiLin_fallback_eq {desc : ScanKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execScanKernelHiLin desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  rw [execScanKernelHiLin_match] at h
  cases hx : execScanKernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

public theorem execScanKernelHiLin_ok {desc : ScanKernelDesc}
    {hi mem hi' mem' : ByteArray} {off : Nat} {hhi : hi.size < USize.size}
    (h : execScanKernelHiLin desc hi mem hhi = .ok off hi' mem') :
    mem' = mem ∧ execScanKernelHi desc hi mem hhi = some (off, hi') := by
  rw [execScanKernelHiLin_match] at h
  cases hx : execScanKernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-! ## 5. Decidable Structural Pattern Recognizers & Validators -/

/-- Extract the other operand of a commutative binary op when exactly one equals `key`. -/
@[inline] def matchCommArg? (a b key : Slot) : Option Slot :=
  if a == key && b != key then some b
  else if b == key && a != key then some a
  else none

/-- Check that `s` is distinct from every slot in `xs`. -/
@[inline] def scanSlotNotIn (s : Slot) (xs : List Slot) : Bool :=
  xs.all (· != s)

/-- Recognize a 7-op `scanU64AndNz` loop at offset `st` inside `fn`:
```
0: shlI t0, idx, 3, ~0   (or mulI t0, idx, 8, ~0)
1: addM t1, base, t0, ~0 (commutative)
2: ld8  t2, t1, ~0
3: and  t3, t2, mask     (commutative)
4: jneI t3, 0, foundPc   (or jnz t3, foundPc)
5: addI idx, idx, 1, (0xffffffff | ~0)
6: jult idx, lim, hdrPc
``` -/
def checkScanU64AndNzAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU64AndNzDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 7 ≥ slice.size then none
  else
    let exitOff := st + 7
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?,
          slice[st + 4]?, slice[st + 5]?, slice[st + 6]? with
    | some i0,
      some (.addM t1 a1 b1 0xffffffffffffffff),
      some (.ld8 t2 t1' 0xffffffffffffffff),
      some (.and t3 a3 b3),
      some i4,
      some (.addI sIdx5d sIdx5s 1 maskIdx),
      some (.jult sIdx6 sLim backPc) =>
      let scale? : Option (Slot × Slot) := match i0 with
        | .shlI t0 sIdx0 3 0xffffffffffffffff => some (t0, sIdx0)
        | .mulI t0 sIdx0 8 0xffffffffffffffff => some (t0, sIdx0)
        | _ => none
      let br? : Option (Slot × UInt32) := match i4 with
        | .jnz c foundPc => some (c, foundPc)
        | .jneI c 0 foundPc => some (c, foundPc)
        | _ => none
      let idx32? : Option Bool :=
        if maskIdx == 0xffffffff then some true
        else if maskIdx == 0xffffffffffffffff then some false
        else none
      match scale?, br?, idx32? with
      | some (t0, sIdx0), some (c4, foundPc), some idx32 =>
        match matchCommArg? a1 b1 t0, matchCommArg? a3 b3 t2 with
        | some sBase, some sMask =>
          if e ≤ foundPc.toNat then
            let foundOff := foundPc.toNat - e
            let foundLive := liveIn.getD foundOff #[]
            let exitLive := liveIn.getD exitOff #[]
            let invs : List Slot := [sLim, sBase, sMask]
            let temps : List Slot := [t0, t1, t2]
            let pcsOk :=
              foundOff < slice.size && backPc.toNat == e + st &&
              foundLive.size == ns && exitLive.size == ns
            let regsOk :=
              sIdx5d == sIdx0 && sIdx5s == sIdx0 && sIdx6 == sIdx0 &&
              t1' == t1 && c4 == t3
            let boundsOk :=
              sIdx0.toNat < ns && t3.toNat < ns &&
              invs.all (·.toNat < ns) && temps.all (·.toNat < ns)
            let disjointOk :=
              scanSlotNotIn sIdx0 invs &&
              t3 != sIdx0 && scanSlotNotIn t3 invs &&
              temps.all (fun t => t != sIdx0 && scanSlotNotIn t invs)
            let deadOk :=
              temps.all (fun t =>
                t == t3 || (!(foundLive.getD t.toNat false) && !(exitLive.getD t.toNat false)))
            if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
              some {
                sIdx := sIdx0, sLim := sLim, sBase := sBase, sMask := sMask,
                sVal := t3, idx32 := idx32,
                headerOff := st, foundOff := foundOff, exitOff := exitOff
              }
            else none
          else none
        | _, _ => none
      | _, _, _ => none
    | _, _, _, _, _, _, _ => none

/-- Recognize Form A of `scanU8SkipWs` at `st` (8-op header + 2-op latch `[mov p, p1; jmp st]` at
`contOff`, preserving `sC` and `sP1`). -/
def checkScanU8WsFormAAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU8WsDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 8 ≥ slice.size then none
  else
    let nonWsOff := st + 8
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?,
          slice[st + 4]?, slice[st + 5]?, slice[st + 6]?, slice[st + 7]? with
    | some (.jeq a0 b0 eofPc),
      some (.ld1 sC sP 255),
      some (.addI sP1 sP2 1 0xffffffffffffffff),
      some (.cmpI 0 t5 sC3 32 _),
      some (.subI t6 sC4 9 0xffffffffffffffff),
      some (.cmpI 2 t7 t6' 5 _),
      some (.or t8 a6 b6),
      some (.jnz t8' contPc) =>
      match matchCommArg? a0 b0 sP with
      | some sEnd =>
        if e ≤ eofPc.toNat && e ≤ contPc.toNat then
          let eofOff := eofPc.toNat - e
          let contOff := contPc.toNat - e
          if contOff + 1 < slice.size && eofOff < slice.size then
            match slice[contOff]?, slice[contOff + 1]? with
            | some (.mov sPm sP1m), some (.jmp backPc) =>
              let eofLive := liveIn.getD eofOff #[]
              let nonWsLive := liveIn.getD nonWsOff #[]
              let core : List Slot := [sP, sEnd, sC, sP1]
              let temps : List Slot := [t5, t6, t7, t8]
              let pcsOk :=
                backPc.toNat == e + st && eofLive.size == ns && nonWsLive.size == ns
              let regsOk :=
                sP2 == sP && sC3 == sC && sC4 == sC && t6' == t6 && t8' == t8 &&
                sPm == sP && sP1m == sP1 &&
                ((a6 == t5 && b6 == t7) || (a6 == t7 && b6 == t5))
              let boundsOk := core.all (·.toNat < ns) && temps.all (·.toNat < ns)
              let disjointOk :=
                sP != sEnd && sP != sC && sP != sP1 &&
                sEnd != sC && sEnd != sP1 && sC != sP1 &&
                t6 != t5 && t7 != t5 &&
                temps.all (fun t => scanSlotNotIn t core)
              let deadOk :=
                temps.all (fun t =>
                  !(eofLive.getD t.toNat false) && !(nonWsLive.getD t.toNat false))
              if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
                some {
                  sP := sP, sEnd := sEnd, sC? := some sC, sP1? := some sP1,
                  headerOff := st, eofOff := eofOff, nonWsOff := nonWsOff
                }
              else none
            | _, _ => none
          else none
        else none
      | none => none
    | _, _, _, _, _, _, _, _ => none

/-- Recognize Form B1/B2 of `scanU8SkipWs` at `st` (tight loop without `p1`, where `c` is dead on
exit: `st - 1: addI p, p, 1` with `jnz -> st - 1`, or `jeqI 0 nonWs; addI p, p, 1; jmp st`). -/
def checkScanU8WsFormBAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU8WsDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 7 ≥ slice.size then none
  else
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?,
          slice[st + 4]?, slice[st + 5]?, slice[st + 6]? with
    | some (.jeq a0 b0 eofPc),
      some (.ld1 sC sP 255),
      some (.cmpI 0 t5 sC2 32 _),
      some (.subI t6 sC3 9 0xffffffffffffffff),
      some (.cmpI 2 t7 t6' 5 _),
      some (.or t8 a5 b5),
      some i6 =>
      match matchCommArg? a0 b0 sP with
      | some sEnd =>
        if e ≤ eofPc.toNat then
          let eofOff := eofPc.toNat - e
          let nonWsOff? : Option Nat := match i6 with
            | .jnz t8' backPc =>
              if t8' == t8 && 0 < st && backPc.toNat == e + (st - 1) then
                match slice[st - 1]? with
                | some (.addI sPa sPb 1 0xffffffffffffffff) =>
                  if sPa == sP && sPb == sP then some (st + 7) else none
                | _ => none
              else none
            | .jeqI t8' 0 nonWsPc =>
              if t8' == t8 && e ≤ nonWsPc.toNat && st + 8 < slice.size then
                match slice[st + 7]?, slice[st + 8]? with
                | some (.addI sPa sPb 1 0xffffffffffffffff), some (.jmp backPc) =>
                  if sPa == sP && sPb == sP && backPc.toNat == e + st then
                    some (nonWsPc.toNat - e)
                  else none
                | _, _ => none
              else none
            | _ => none
          match nonWsOff? with
          | none => none
          | some nonWsOff =>
            let eofLive := liveIn.getD eofOff #[]
            let nonWsLive := liveIn.getD nonWsOff #[]
            let temps : List Slot := [sC, t5, t6, t7, t8]
            let pcsOk :=
              eofOff < slice.size && nonWsOff < slice.size &&
              eofLive.size == ns && nonWsLive.size == ns
            let regsOk :=
              sC2 == sC && sC3 == sC && t6' == t6 &&
              ((a5 == t5 && b5 == t7) || (a5 == t7 && b5 == t5))
            let boundsOk :=
              sP.toNat < ns && sEnd.toNat < ns && temps.all (·.toNat < ns)
            let disjointOk :=
              sP != sEnd && t5 != sC && t6 != t5 && t7 != t5 &&
              temps.all (fun t => t != sP && t != sEnd)
            let deadOk :=
              temps.all (fun t =>
                !(eofLive.getD t.toNat false) && !(nonWsLive.getD t.toNat false))
            if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
              some {
                sP := sP, sEnd := sEnd, sC? := none, sP1? := none,
                headerOff := st, eofOff := eofOff, nonWsOff := nonWsOff
              }
            else none
        else none
      | none => none
    | _, _, _, _, _, _, _ => none

/-- Unified recognizer for `scanU8SkipWs` (Form A and Form B1/B2). -/
def checkScanU8WsAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU8WsDesc :=
  match checkScanU8WsFormAAt fn slice liveIn st with
  | some d => some d
  | none => checkScanU8WsFormBAt fn slice liveIn st

/-- Shared body validator for `scanU8ParseDec` given the 4-op digit check starting at `hdrOff`
and optional top-tested `jeq` (`some (sEnd, eofOff)` unrotated, `none` rotated). -/
def checkScanU8DecBody (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st hdrOff : Nat) (topEof? : Option (Slot × Nat)) : Option ScanU8DecDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || hdrOff + 4 ≥ slice.size then none
  else
    let nonDigOff := hdrOff + 4
    match slice[hdrOff]?, slice[hdrOff + 1]?, slice[hdrOff + 2]?, slice[hdrOff + 3]? with
    | some (.ld1 sC sP 255),
      some (.subI sD sC1 48 0xffffffffffffffff),
      some (.cmpI 2 t1 sD2 10 _),
      some (.jnz t1' bodyPc) =>
      if sC1 == sC && sD2 == sD && t1' == t1 && e ≤ bodyPc.toNat then
        let bt := bodyPc.toNat - e
        if bt + 5 < slice.size then
          match slice[bt]?, slice[bt + 1]?, slice[bt + 2]?,
                slice[bt + 3]?, slice[bt + 4]?, slice[bt + 5]? with
          | some (.mulI sVal sVal0 10 0xffffffffffffffff),
            some (.addM sVal1 a1 b1 0xffffffffffffffff),
            some (.cmpI 2 t2 sVal2 lim _),
            some (.jeqI t2' 0 ovfPc),
            some (.addI sP4d sP4s 1 0xffffffffffffffff),
            some i5 =>
            if sVal0 == sVal && sVal1 == sVal && sVal2 == sVal &&
                ((a1 == sVal && b1 == sD) || (a1 == sD && b1 == sVal)) &&
                t2' == t2 && sP4d == sP && sP4s == sP && e ≤ ovfPc.toNat then
              let ovfOff := ovfPc.toNat - e
              let latch? : Option (Slot × Nat × Bool) := match topEof? with
                | some (sEndTop, eofOffTop) =>
                  match i5 with
                  | .jmp backPc =>
                    if backPc.toNat == e + st then some (sEndTop, eofOffTop, false) else none
                  | _ => none
                | none =>
                  match i5 with
                  | .jne a5 b5 backPc =>
                    if backPc.toNat == e + st && bt + 6 < slice.size then
                      match matchCommArg? a5 b5 sP with
                      | some sEnd => some (sEnd, bt + 6, true)
                      | none => none
                    else none
                  | .jeq a5 b5 eofPc =>
                    if e ≤ eofPc.toNat && bt + 6 < slice.size then
                      match matchCommArg? a5 b5 sP, slice[bt + 6]? with
                      | some sEnd, some (.jmp backPc) =>
                        if backPc.toNat == e + st then some (sEnd, eofPc.toNat - e, true)
                        else none
                      | _, _ => none
                    else none
                  | _ => none
              match latch? with
              | none => none
              | some (sEnd, eofOff, isRotated) =>
                let nonDigLive := liveIn.getD nonDigOff #[]
                let ovfLive := liveIn.getD ovfOff #[]
                let eofLive := liveIn.getD eofOff #[]
                let core : List Slot := [sP, sEnd, sVal, sC, sD]
                let pcsOk :=
                  ovfOff < slice.size && eofOff < slice.size &&
                  nonDigLive.size == ns && ovfLive.size == ns && eofLive.size == ns
                let boundsOk :=
                  core.all (·.toNat < ns) && t1.toNat < ns && t2.toNat < ns
                let disjointOk :=
                  sP != sEnd && sP != sVal && sP != sC && sP != sD &&
                  sEnd != sVal && sEnd != sC && sEnd != sD &&
                  sVal != sC && sVal != sD && sC != sD &&
                  scanSlotNotIn t1 core &&
                  t2 != sP && t2 != sEnd && t2 != sVal
                let deadOk :=
                  !(nonDigLive.getD t1.toNat false) &&
                  !(ovfLive.getD t1.toNat false) &&
                  !(eofLive.getD t1.toNat false) &&
                  !(ovfLive.getD t2.toNat false) &&
                  !(eofLive.getD t2.toNat false) &&
                  (t2 == sC || t2 == sD || !(nonDigLive.getD t2.toNat false))
                if pcsOk && boundsOk && disjointOk && deadOk then
                  some {
                    sP := sP, sEnd := sEnd, sVal := sVal, sC := sC, sD := sD,
                    lim := lim, isRotated := isRotated,
                    headerOff := st, nonDigOff := nonDigOff,
                    ovfOff := ovfOff, eofOff := eofOff
                  }
                else none
            else none
          | _, _, _, _, _, _ => none
        else none
      else none
    | _, _, _, _ => none

/-- Recognize rotated 2-compare ASCII whitespace skip (`kissat_next_lit`,
`kissat_skip_ws_comments`, `kissat_skip_ws1`):
```
st+0: ld1  sC, sP, 255
st+1: cmpI 2, t1, sC, 14, _
st+2: cmpI 5, t2, sC, 9, _
st+3: and  t3, a3, b3          ; {a3, b3} = {t1, t2}
st+4: cmpI 0, t4, sC, 32, _
st+5: or   t5, a5, b5          ; {a5, b5} = {t3, t4}
st+6: jnz  t5, contPc          ; nonWsOff = st + 7
contOff: incjlt sP, sEnd, backPc ; backPc = e + st, eofOff = contOff + 1
``` -/
def checkScanU8WsRotAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU8WsDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 7 ≥ slice.size then none
  else
    let nonWsOff := st + 7
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?,
          slice[st + 4]?, slice[st + 5]?, slice[st + 6]? with
    | some (.ld1 sC sP 255),
      some (.cmpI 2 t1 sC1 14 _),
      some (.cmpI 5 t2 sC2 9 _),
      some (.and t3 a3 b3),
      some (.cmpI 0 t4 sC4 32 _),
      some (.or t5 a5 b5),
      some (.jnz t5' contPc) =>
      if sC1 == sC && sC2 == sC && sC4 == sC && t5' == t5 &&
          ((a3 == t1 && b3 == t2) || (a3 == t2 && b3 == t1)) &&
          ((a5 == t3 && b5 == t4) || (a5 == t4 && b5 == t3)) &&
          e ≤ contPc.toNat then
        let contOff := contPc.toNat - e
        if contOff + 1 < slice.size then
          match slice[contOff]? with
          | some (.incjlt sPc sEnd backPc) =>
            let eofOff := contOff + 1
            let eofLive := liveIn.getD eofOff #[]
            let nonWsLive := liveIn.getD nonWsOff #[]
            let sCPres := t4 != sC && t5 != sC
            let sCLive := eofLive.getD sC.toNat false || nonWsLive.getD sC.toNat false
            let sC? : Option Slot := if sCPres && sCLive then some sC else none
            let temps : List Slot := [t1, t2, t3, t4, t5]
            let pcsOk :=
              sPc == sP && backPc.toNat == e + st &&
              eofLive.size == ns && nonWsLive.size == ns
            let boundsOk :=
              sP.toNat < ns && sEnd.toNat < ns && sC.toNat < ns &&
              temps.all (·.toNat < ns)
            let disjointOk :=
              sP != sEnd && sC != sP && sC != sEnd &&
              t1 != sC && t2 != sC && t2 != t1 && t3 != sC && t4 != t3 &&
              temps.all (fun t => t != sP && t != sEnd)
            let deadOk :=
              (sC?.isSome || !sCLive) &&
              temps.all (fun t =>
                sC? == some t ||
                  (!(eofLive.getD t.toNat false) && !(nonWsLive.getD t.toNat false)))
            if pcsOk && boundsOk && disjointOk && deadOk then
              some {
                sP := sP, sEnd := sEnd, sC? := sC?, sP1? := none,
                headerOff := st, eofOff := eofOff, nonWsOff := nonWsOff
              }
            else none
          | _ => none
        else none
      else none
    | _, _, _, _, _, _, _ => none

/-- Recognize rotated 2-compare decimal parser (`kissat_next_lit`, `kissat_read_nat`):
```
st+0: ld1  sC, sP, 255
st+1: cmpI 2, t1, sC, 58, _
st+2: cmpI 5, t2, sC, 48, _
st+3: and  t3, a3, b3          ; {a3, b3} = {t1, t2}
st+4: jnz  t3, bodyPc          ; nonDigOff = st + 5
bt+0: mulI sVal, sVal, 10, ~0
bt+1: subI tD, sC, 48, ~0
bt+2: addM sVal, a1, b1, ~0    ; {a1, b1} = {sVal, tD}
bt+3: cmpI 5, tOvf, sVal, lim, _
bt+4: jnz  tOvf, ovfPc
bt+5: incjlt sP, sEnd, backPc  ; backPc = e + st, eofOff = bt + 6
``` -/
def checkScanU8Dec2CmpAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU8DecDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 5 ≥ slice.size then none
  else
    let nonDigOff := st + 5
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?, slice[st + 4]? with
    | some (.ld1 sC sP 255),
      some (.cmpI 2 t1 sC1 58 _),
      some (.cmpI 5 t2 sC2 48 _),
      some (.and t3 a3 b3),
      some (.jnz t3' bodyPc) =>
      if sC1 == sC && sC2 == sC && t3' == t3 &&
          ((a3 == t1 && b3 == t2) || (a3 == t2 && b3 == t1)) &&
          e ≤ bodyPc.toNat then
        let bt := bodyPc.toNat - e
        if bt + 6 < slice.size then
          match slice[bt]?, slice[bt + 1]?, slice[bt + 2]?,
                slice[bt + 3]?, slice[bt + 4]?, slice[bt + 5]? with
          | some (.mulI sVal sVal0 10 0xffffffffffffffff),
            some (.subI tD sC3 48 0xffffffffffffffff),
            some (.addM sVal1 a1 b1 0xffffffffffffffff),
            some (.cmpI 5 tOvf sVal2 lim _),
            some (.jnz tOvf' ovfPc),
            some (.incjlt sPc sEnd backPc) =>
            if sVal0 == sVal && sC3 == sC && sVal1 == sVal && sVal2 == sVal &&
                ((a1 == sVal && b1 == tD) || (a1 == tD && b1 == sVal)) &&
                tOvf' == tOvf && sPc == sP && backPc.toNat == e + st &&
                e ≤ ovfPc.toNat then
              let ovfOff := ovfPc.toNat - e
              let eofOff := bt + 6
              let nonDigLive := liveIn.getD nonDigOff #[]
              let ovfLive := liveIn.getD ovfOff #[]
              let eofLive := liveIn.getD eofOff #[]
              let core : List Slot := [sP, sEnd, sVal, sC]
              let temps : List Slot := [t1, t2, t3, tD, tOvf]
              let pcsOk :=
                ovfOff < slice.size &&
                nonDigLive.size == ns && ovfLive.size == ns && eofLive.size == ns
              let boundsOk := core.all (·.toNat < ns) && temps.all (·.toNat < ns)
              let disjointOk :=
                sP != sEnd && sP != sVal && sP != sC &&
                sEnd != sVal && sEnd != sC && sVal != sC &&
                t1 != sC && t2 != sC && t2 != t1 && t3 != sC &&
                t1 != sP && t1 != sEnd && t1 != sVal &&
                t2 != sP && t2 != sEnd && t2 != sVal &&
                t3 != sP && t3 != sEnd && t3 != sVal &&
                tD != sP && tD != sEnd && tD != sVal &&
                tOvf != sP && tOvf != sEnd && tOvf != sVal
              let deadAll (t : Slot) : Bool :=
                !(nonDigLive.getD t.toNat false) &&
                !(ovfLive.getD t.toNat false) &&
                !(eofLive.getD t.toNat false)
              let deadOk :=
                deadAll t1 && deadAll t2 && deadAll t3 &&
                !(ovfLive.getD tD.toNat false) && !(eofLive.getD tD.toNat false) &&
                !(ovfLive.getD tOvf.toNat false) && !(eofLive.getD tOvf.toNat false) &&
                (tD == sC || !(nonDigLive.getD tD.toNat false)) &&
                (tOvf == sC || !(nonDigLive.getD tOvf.toNat false))
              if pcsOk && boundsOk && disjointOk && deadOk then
                some {
                  sP := sP, sEnd := sEnd, sVal := sVal, sC := sC, sD := t1,
                  lim := lim, isRotated := true,
                  headerOff := st, nonDigOff := nonDigOff,
                  ovfOff := ovfOff, eofOff := eofOff
                }
              else none
            else none
          | _, _, _, _, _, _ => none
        else none
      else none
    | _, _, _, _, _ => none

/-- Unified recognizer for `scanU8ParseDec` at offset `st` (Variants 1, 2 rotated, Variant 3
unrotated top-tested, and Variant 4 rotated 2-compare). -/
def checkScanU8DecAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU8DecDesc :=
  match checkScanU8DecBody fn slice liveIn st st none with
  | some d => some d
  | none =>
    match checkScanU8Dec2CmpAt fn slice liveIn st with
    | some d => some d
    | none =>
      let e := fn.entry.toNat
      match slice[st]?, slice[st + 1]? with
      | some (.jeq a0 b0 eofPc), some (.ld1 _ sP 255) =>
        if e ≤ eofPc.toNat then
          match matchCommArg? a0 b0 sP with
          | some sEnd =>
            checkScanU8DecBody fn slice liveIn st (st + 1) (some (sEnd, eofPc.toNat - e))
          | none => none
        else none
      | _, _ => none

/-- Recognize `scanU32OrEq` (`ar_ttsim`):
```
st+0: ld4x t0, sBase, sIdx, 0, 0xffffffff
st+1: cmp  0, t1, a1, b1, _     ; {a1, b1} = {t0, sTarget}
st+2: or   sAcc, a2, b2         ; {a2, b2} = {t1, sAcc}
st+3: addI sIdx, sIdx, 1, maskIdx
st+4: jult sIdx, sLim, backPc   ; backPc = e + st, exitOff = st + 5
``` -/
def checkScanU32OrEqAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU32OrEqDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 5 ≥ slice.size then none
  else
    let exitOff := st + 5
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?, slice[st + 4]? with
    | some (.ld4x t0 sBase sIdx 0 0xffffffff),
      some (.cmp 0 t1 a1 b1 _),
      some (.or sAcc a2 b2),
      some (.addI sIdx3d sIdx3s 1 maskIdx),
      some (.jult sIdx4 sLim backPc) =>
      let idx32? : Option Bool :=
        if maskIdx == 0xffffffff then some true
        else if maskIdx == 0xffffffffffffffff then some false
        else none
      match idx32?, matchCommArg? a1 b1 t0, matchCommArg? a2 b2 t1 with
      | some idx32, some sTarget, some sAccIn =>
        let exitLive := liveIn.getD exitOff #[]
        let core : List Slot := [sIdx, sLim, sBase, sTarget, sAcc]
        let pcsOk := backPc.toNat == e + st && exitLive.size == ns
        let regsOk := sAccIn == sAcc && sIdx3d == sIdx && sIdx3s == sIdx && sIdx4 == sIdx
        let boundsOk := core.all (·.toNat < ns) && t0.toNat < ns && t1.toNat < ns
        let disjointOk :=
          sIdx != sLim && sIdx != sBase && sIdx != sTarget && sIdx != sAcc &&
          sLim != sBase && sLim != sTarget && sLim != sAcc &&
          sBase != sTarget && sBase != sAcc && sTarget != sAcc &&
          scanSlotNotIn t0 core && scanSlotNotIn t1 core
        let deadOk :=
          !(exitLive.getD t0.toNat false) && !(exitLive.getD t1.toNat false)
        if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
          some {
            sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTarget, sAcc := sAcc,
            idx32 := idx32, headerOff := st, exitOff := exitOff
          }
        else none
      | _, _, _ => none
    | _, _, _, _, _ => none

/-- Recognize `scanU32ShlEq` Form 1 (top-tested, `ar_do_gate`) and Form 2 (rotated, `ar_ttsim`). -/
def checkScanU32ShlEqAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU32ShlEqDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    let form1 : Option ScanU32ShlEqDesc :=
      if st + 1 < slice.size then
        match slice[st]? with
        | some (.jult sIdx sLim bodyPc) =>
          if e ≤ bodyPc.toNat then
            let bt := bodyPc.toNat - e
            if bt + 4 < slice.size then
              match slice[bt]?, slice[bt + 1]?, slice[bt + 2]?, slice[bt + 3]?, slice[bt + 4]? with
              | some (.ld4x t0 sBase sIdx0 0 0xffffffff),
                some (.shlI t1 t0' sh maskSh),
                some (.jeq a2 b2 foundPc),
                some (.addI sIdx3d sIdx3s 1 maskIdx),
                some (.jmp backPc) =>
                let idx32? : Option Bool :=
                  if maskIdx == 0xffffffff then some true
                  else if maskIdx == 0xffffffffffffffff then some false
                  else none
                match idx32?, matchCommArg? a2 b2 t1 with
                | some idx32, some sTarget =>
                  if e ≤ foundPc.toNat then
                    let foundOff := foundPc.toNat - e
                    let exitOff := st + 1
                    let foundLive := liveIn.getD foundOff #[]
                    let exitLive := liveIn.getD exitOff #[]
                    let core : List Slot := [sIdx, sLim, sBase, sTarget]
                    let pcsOk :=
                      foundOff < slice.size && backPc.toNat == e + st &&
                      foundLive.size == ns && exitLive.size == ns && sh.toNat < 64
                    let regsOk :=
                      sIdx0 == sIdx && t0' == t0 && sIdx3d == sIdx && sIdx3s == sIdx
                    let boundsOk :=
                      core.all (·.toNat < ns) && t0.toNat < ns && t1.toNat < ns
                    let disjointOk :=
                      sIdx != sLim && sIdx != sBase && sIdx != sTarget &&
                      sLim != sBase && sLim != sTarget && sBase != sTarget &&
                      scanSlotNotIn t0 core && scanSlotNotIn t1 core
                    let deadOk :=
                      !(foundLive.getD t0.toNat false) && !(exitLive.getD t0.toNat false) &&
                      !(foundLive.getD t1.toNat false) && !(exitLive.getD t1.toNat false)
                    if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
                      some {
                        sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTarget,
                        sh := sh, maskSh := maskSh, idx32 := idx32, isRotated := false,
                        headerOff := st, foundOff := foundOff, exitOff := exitOff
                      }
                    else none
                  else none
                | _, _ => none
              | _, _, _, _, _ => none
            else none
          else none
        | _ => none
      else none
    match form1 with
    | some d => some d
    | none =>
      if st + 4 < slice.size then
        match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]? with
        | some (.ld4x t0 sBase sIdx 0 0xffffffff),
          some (.jeq a1 b1 foundPc),
          some (.addI sIdx2d sIdx2s 1 maskIdx),
          some (.jult sIdx3 sLim backPc) =>
          let idx32? : Option Bool :=
            if maskIdx == 0xffffffff then some true
            else if maskIdx == 0xffffffffffffffff then some false
            else none
          match idx32?, matchCommArg? a1 b1 t0 with
          | some idx32, some sTarget =>
            if e ≤ foundPc.toNat then
              let foundOff := foundPc.toNat - e
              let exitOff := st + 4
              let foundLive := liveIn.getD foundOff #[]
              let exitLive := liveIn.getD exitOff #[]
              let core : List Slot := [sIdx, sLim, sBase, sTarget]
              let pcsOk :=
                foundOff < slice.size && backPc.toNat == e + st &&
                foundLive.size == ns && exitLive.size == ns
              let regsOk := sIdx2d == sIdx && sIdx2s == sIdx && sIdx3 == sIdx
              let boundsOk := core.all (·.toNat < ns) && t0.toNat < ns
              let disjointOk :=
                sIdx != sLim && sIdx != sBase && sIdx != sTarget &&
                sLim != sBase && sLim != sTarget && sBase != sTarget &&
                scanSlotNotIn t0 core
              let deadOk :=
                !(foundLive.getD t0.toNat false) && !(exitLive.getD t0.toNat false)
              if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
                some {
                  sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTarget,
                  sh := 0, maskSh := 0xffffffff, idx32 := idx32, isRotated := true,
                  headerOff := st, foundOff := foundOff, exitOff := exitOff
                }
              else none
            else none
          | _, _ => none
        | _, _, _, _ => none
      else none

/-- Unified decidable recognizer for all generic `ScanKernel` families at offset `st`. -/
def checkScanKernelAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanKernelDesc :=
  match checkScanU64AndNzAt fn slice liveIn st with
  | some d => some (.u64AndNz d)
  | none =>
    match checkScanU8WsAt fn slice liveIn st with
    | some d => some (.u8Ws d)
    | none =>
      match checkScanU8WsRotAt fn slice liveIn st with
      | some d => some (.u8WsRot d)
      | none =>
        match checkScanU8DecAt fn slice liveIn st with
        | some d => some (.u8Dec d)
        | none =>
          match checkScanU32OrEqAt fn slice liveIn st with
          | some d => some (.u32OrEq d)
          | none =>
            match checkScanU32ShlEqAt fn slice liveIn st with
            | some d => some (.u32ShlEq d)
            | none => none

/-- Fast linear filter: functions without `ld1`, `ld4x`, or `ld8` cannot contain a scan kernel. -/
@[inline] def isScanSeedInstr : Instr → Bool
  | .ld1 .. | .ld4x .. | .ld8 .. => true
  | _ => false

/-- Discover and validate all generic `ScanKernel` loops in function `fn`. -/
def recognizeFnScanKernels (P : Prog) (fn : FnInfo) : Array ScanKernelDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isScanSeedInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array ScanKernelDesc := #[]
        for st in [:slice.size] do
          match checkScanKernelAt fn slice liveIn st with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc

/-- Discover and validate all generic `ScanKernel` loops across program `P`. -/
def recognizeProgScanKernels (P : Prog) : Array (Nat × ScanKernelDesc) :=
  Id.run do
    let mut acc : Array (Nat × ScanKernelDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      let ks := recognizeFnScanKernels P fn
      for d in ks do
        acc := acc.push (fnIdx, d)
    return acc

end

end LeanQbe.T.FastInterp
