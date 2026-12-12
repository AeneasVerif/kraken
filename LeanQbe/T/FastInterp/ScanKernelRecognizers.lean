/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.FuseLive

/-!
# Descriptors & Pattern Recognizers for `ScanKernel` (`LeanQbe.T.FastInterp.ScanKernelRecognizers`)

Standalone M1-clean (`0` proof imports, `0` `@[extern]`, `0` `unsafe`, `0` `partial`) descriptor
definitions and decidable bytecode pattern recognizers for generic stdlib byte/word scan kernels
(`scanU64AndNz`, `scanU8SkipWs`, `scanU8ParseDec`, `scanU8SkipWsRot`, `scanU32OrEq`, `scanU32ShlEq`,
and strided `scanU32AndNz`), split out of `ScanKernel.lean` to keep every module well below the
2,500-LOC hygiene limit.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

public section

/-! ## 1. Descriptors -/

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
  deriving Repr, BEq, Inhabited

end

@[expose] public section
deriving instance DecidableEq for ScanU64AndNzDesc
end

public section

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

/-- Verified descriptor for `scanU32ShlEq` and strided `u32AndNz`:
- `sh < 0x80`: linear `u32` scan searching for `((mem32[base + i*4] <<< sh) &&& maskSh) == target`.
- `sh ≥ 0x80` (`isAndNz`): strided `u32` bit-test scan (`stride = sh &&& 0x7f`, `mask32 = maskSh &&&
  0xffffffff`, `sVal = (maskSh >>> 32).toUInt16`, `sTarget = sIdx`) searching for
  `(mem32[base + i*4] &&& mask32) != 0`. -/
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
  postInc : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

/-- True iff `d` encodes strided `u32AndNz` mode (`sh` bit 7 set). -/
@[expose, always_inline] def ScanU32ShlEqDesc.isAndNz (d : ScanU32ShlEqDesc) : Bool :=
  (d.sh &&& 0x80) != 0

/-- Stride (`1..63`) for `u32AndNz` mode (`sh &&& 0x7f`). -/
@[expose, always_inline] def ScanU32ShlEqDesc.andNzStride (d : ScanU32ShlEqDesc) : UInt64 :=
  (d.sh &&& 0x7f).toUInt64

/-- 32-bit immediate test mask for `u32AndNz` mode (`maskSh &&& 0xffffffff`). -/
@[expose, always_inline] def ScanU32ShlEqDesc.andNzMask (d : ScanU32ShlEqDesc) : UInt64 :=
  d.maskSh &&& 0xffffffff

/-- Destination value slot `sVal` of `ld4x` for `u32AndNz` mode (`(maskSh >>> 32).toUInt16`). -/
@[expose, always_inline] def ScanU32ShlEqDesc.andNzValSlot (d : ScanU32ShlEqDesc) : Slot :=
  (d.maskSh >>> 32).toUInt16

/-- True iff `d` encodes top-tested `u32NeSent` mode (`sh == 0x40`, `sent = maskSh`). -/
@[expose, always_inline] def ScanU32ShlEqDesc.isNeSent (d : ScanU32ShlEqDesc) : Bool :=
  d.sh == 0x40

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
@[expose, always_inline] def ScanKernelDesc.headerOff : ScanKernelDesc → Nat
  | .u64AndNz d => d.headerOff
  | .u8Ws d => d.headerOff
  | .u8Dec d => d.headerOff
  | .u8WsRot d => d.headerOff
  | .u32OrEq d => d.headerOff
  | .u32ShlEq d => d.headerOff

end

@[expose] public section

/-! ## 2. Decidable Structural Pattern Recognizers & Validators -/

/-- Extract the other operand of a commutative binary op when exactly one equals `key`. -/
@[inline] def matchCommArg? (a b key : Slot) : Option Slot :=
  if a == key && b != key then some b
  else if b == key && a != key then some a
  else none

/-- Check that `s` is distinct from every slot in `xs`. -/
@[inline] def scanSlotNotIn (s : Slot) (xs : List Slot) : Bool :=
  xs.all (· != s)

/-- Single-instruction matcher for `ld8x d, b, i, 0, 0xffffffffffffffff`. -/
@[inline] def skU64Ld8x0 : Option Instr → Option (Slot × Slot × Slot)
  | some (.ld8x d b i dp m) =>
    if dp == 0 && m == 0xffffffffffffffff then some (d, b, i) else none
  | _ => none

/-- Single-instruction matcher for `shlI d, a, 3, -1` or `mulI d, a, 8, -1`. -/
@[inline] def skU64Scale8 : Option Instr → Option (Slot × Slot)
  | some (.shlI d a s m) =>
    if s == 3 && m == 0xffffffffffffffff then some (d, a) else none
  | some (.mulI d a k m) =>
    if k == 8 && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none

/-- Single-instruction matcher for 64-bit `addM d, a, b, 0xffffffffffffffff`. -/
@[inline] def skU64AddM64 : Option Instr → Option (Slot × Slot × Slot)
  | some (.addM d a b m) =>
    if m == 0xffffffffffffffff then some (d, a, b) else none
  | _ => none

/-- Single-instruction matcher for 64-bit `ld8 d, a, 0xffffffffffffffff`. -/
@[inline] def skU64Ld8 : Option Instr → Option (Slot × Slot)
  | some (.ld8 d a m) =>
    if m == 0xffffffffffffffff then some (d, a) else none
  | _ => none

/-- Single-instruction matcher for `and d, a, b`. -/
@[inline] def skU64And : Option Instr → Option (Slot × Slot × Slot)
  | some (.and d a b) => some (d, a, b)
  | _ => none

/-- Single-instruction matcher for zero/nonzero branches (`jnz`, `jneI _ 0`, `jeqI _ 0`),
returning `(condSlot, branchOnNonzero, tgtPc)`. -/
@[inline] def skU64ZeroBr : Option Instr → Option (Slot × Bool × UInt32)
  | some (.jnz c tgt) => some (c, true, tgt)
  | some (.jneI c imm tgt) => if imm == 0 then some (c, true, tgt) else none
  | some (.jeqI c imm tgt) => if imm == 0 then some (c, false, tgt) else none
  | _ => none

/-- Single-instruction matcher for `addI d, a, 1, m`. -/
@[inline] def skU64AddI1 : Option Instr → Option (Slot × Slot × UInt64)
  | some (.addI d a imm m) => if imm == 1 then some (d, a, m) else none
  | _ => none

/-- Single-instruction matcher for `jult a, b, tgt`. -/
@[inline] def skU64Jult : Option Instr → Option (Slot × Slot × UInt32)
  | some (.jult a b tgt) => some (a, b, tgt)
  | _ => none

/-- Single-instruction matcher for `incjlt i, lim, tgt`. -/
@[inline] def skU64Incjlt : Option Instr → Option (Slot × Slot × UInt32)
  | some (.incjlt i lim tgt) => some (i, lim, tgt)
  | _ => none

/-- Decode `addI` mask into `idx32` (`0xffffffff -> true`, `0xffffffffffffffff -> false`). -/
@[inline] def skU64Idx32? (maskIdx : UInt64) : Option Bool :=
  if maskIdx == 0xffffffff then some true
  else if maskIdx == 0xffffffffffffffff then some false
  else none

/-- Match fused 1-op `ld8x t2, sBase, sIdx0, 0, -1` load prefix at `st`. -/
def matchScanU64LoadFused (slice : Array Instr) (st : Nat) :
    Option (Slot × Slot × Slot × List Slot × Nat) :=
  if st + 1 < slice.size then
    skU64Ld8x0 slice[st]? >>= fun (t2, sBase, sIdx0) =>
    some (sBase, sIdx0, t2, [t2], st + 1)
  else none

/-- Match unfused 3-op `(shlI 3 | mulI 8) ; addM ; ld8` load prefix at `st`. -/
def matchScanU64LoadUnfused (slice : Array Instr) (st : Nat) :
    Option (Slot × Slot × Slot × List Slot × Nat) :=
  if st + 3 < slice.size then
    skU64Scale8 slice[st]? >>= fun (t0, sIdx0) =>
    skU64AddM64 slice[st + 1]? >>= fun (t1, a1, b1) =>
    skU64Ld8 slice[st + 2]? >>= fun (t2, t1') =>
    matchCommArg? a1 b1 t0 >>= fun sBase =>
    if t1' == t1 then some (sBase, sIdx0, t2, [t0, t1, t2], st + 3)
    else none
  else none

/-- Match 1-op `ld8x` or 3-op `(shlI 3 | mulI 8) ; addM ; ld8` load prefix at `st`,
returning `(sBase, sIdx0, t2, temps, andOff)`. -/
def matchScanU64Load (slice : Array Instr) (st : Nat) :
    Option (Slot × Slot × Slot × List Slot × Nat) :=
  match matchScanU64LoadFused slice st with
  | some r => some r
  | none => matchScanU64LoadUnfused slice st

/-- Match 2-op `addI sIdx0, sIdx0, 1, maskIdx ; jult sIdx0, sLim, backPc` latch at `lt`. -/
def matchScanU64LatchAddJult (slice : Array Instr) (e st : Nat) (sIdx0 : Slot)
    (lt : Nat) : Option (Slot × Bool × Nat) :=
  if lt + 2 < slice.size then
    skU64AddI1 slice[lt]? >>= fun (sIdx5d, sIdx5s, maskIdx) =>
    skU64Idx32? maskIdx >>= fun idx32 =>
    skU64Jult slice[lt + 1]? >>= fun (sIdx6, sLim, backPc) =>
    if sIdx5d == sIdx0 && sIdx5s == sIdx0 && sIdx6 == sIdx0 && backPc.toNat == e + st then
      some (sLim, idx32, lt + 2)
    else none
  else none

/-- Match 1-op `incjlt sIdx0, sLim, backPc` 64-bit latch at `lt`. -/
def matchScanU64LatchInc (slice : Array Instr) (e st : Nat) (sIdx0 : Slot)
    (lt : Nat) : Option (Slot × Bool × Nat) :=
  if lt + 1 < slice.size then
    skU64Incjlt slice[lt]? >>= fun (sIdxL, sLim, backPc) =>
    if sIdxL == sIdx0 && backPc.toNat == e + st then
      some (sLim, false, lt + 1)
    else none
  else none

/-- Match `[addI 1; jult]` or `incjlt` latch at `lt`, returning `(sLim, idx32, exitOff)`. -/
def matchScanU64Latch (slice : Array Instr) (e st : Nat) (sIdx0 : Slot)
    (lt : Nat) : Option (Slot × Bool × Nat) :=
  match matchScanU64LatchAddJult slice e st sIdx0 lt with
  | some r => some r
  | none => matchScanU64LatchInc slice e st sIdx0 lt

/-- Recognize a `scanU64AndNz` loop at offset `st` inside `fn`:
- 1-op `ld8x` (`FuseAmode`/`RB64`) or 3-op `(shlI 3 | mulI 8) ; addM ; ld8` scaled 8-byte load;
- commutative `and t3, t2, sMask` (or `and t3, sMask, t2`);
- contiguous `jnz`/`jneI 0` to `foundPc` with fallthrough latch, or `jeqI 0 latchPc` skipping an
  inline match body (`foundOff = andOff + 2`) to non-adjacent `latchOff`;
- 32/64-bit `[addI 1; jult]` or 64-bit `incjlt` back-edge latch to `e + st`. -/
def checkScanU64AndNzAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU64AndNzDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    matchScanU64Load slice st >>= fun (sBase, sIdx0, t2, temps, andOff) =>
    if andOff + 1 < slice.size then
      skU64And slice[andOff]? >>= fun (t3, a3, b3) =>
      matchCommArg? a3 b3 t2 >>= fun sMask =>
      skU64ZeroBr slice[andOff + 1]? >>= fun (c4, brOnNz, tgtPc) =>
      if c4 == t3 && e ≤ tgtPc.toNat then
        let tgtOff := tgtPc.toNat - e
        let foundOff := if brOnNz then tgtOff else andOff + 2
        let latchOff := if brOnNz then andOff + 2 else tgtOff
        matchScanU64Latch slice e st sIdx0 latchOff >>= fun (sLim, idx32, exitOff) =>
        let foundLive := liveIn.getD foundOff #[]
        let exitLive := liveIn.getD exitOff #[]
        let invs : List Slot := [sLim, sBase, sMask]
        let pcsOk :=
          foundOff < slice.size && exitOff < slice.size &&
          foundLive.size == ns && exitLive.size == ns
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
        if pcsOk && boundsOk && disjointOk && deadOk then
          some {
            sIdx := sIdx0, sLim := sLim, sBase := sBase, sMask := sMask,
            sVal := t3, idx32 := idx32,
            headerOff := st, foundOff := foundOff, exitOff := exitOff
          }
        else none
      else none
    else none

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
    | some (.jeq a0 b0 eofPc), some (.ld1 sC sP 255), some (.addI sP1 sP2 1 0xffffffffffffffff),
      some (.cmpI 0 t5 sC3 32 _), some (.subI t6 sC4 9 0xffffffffffffffff),
      some (.cmpI 2 t7 t6' 5 _), some (.or t8 a6 b6), some (.jnz t8' contPc) =>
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
    | some (.jeq a0 b0 eofPc), some (.ld1 sC sP 255), some (.cmpI 0 t5 sC2 32 _),
      some (.subI t6 sC3 9 0xffffffffffffffff), some (.cmpI 2 t7 t6' 5 _),
      some (.or t8 a5 b5), some i6 =>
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
            | .jeqI t8' imm nonWsPc =>
              if imm == 0 && t8' == t8 && e ≤ nonWsPc.toNat && st + 8 < slice.size then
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

/-- Recognize rotated 2-compare ASCII whitespace skip (`kissat_next_lit`, `kissat_skip_ws1`). -/
def checkScanU8WsRotAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU8WsDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 7 ≥ slice.size then none
  else
    let nonWsOff := st + 7
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?,
          slice[st + 4]?, slice[st + 5]?, slice[st + 6]? with
    | some (.ld1 sC sP 255), some (.cmpI 2 t1 sC1 14 _), some (.cmpI 5 t2 sC2 9 _),
      some (.and t3 a3 b3), some (.cmpI 0 t4 sC4 32 _), some (.or t5 a5 b5),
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

/-- Recognize rotated 2-compare decimal parser (`kissat_next_lit`, `kissat_read_nat`). -/
def checkScanU8Dec2CmpAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU8DecDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 5 ≥ slice.size then none
  else
    let nonDigOff := st + 5
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?, slice[st + 4]? with
    | some (.ld1 sC sP 255), some (.cmpI 2 t1 sC1 58 _), some (.cmpI 5 t2 sC2 48 _),
      some (.and t3 a3 b3), some (.jnz t3' bodyPc) =>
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
            some (.cmpI 5 tOvf sVal2 lim _), some (.jnz tOvf' ovfPc),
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

/-- Recognize `scanU32OrEq` (`ar_ttsim`). -/
def checkScanU32OrEqAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU32OrEqDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 5 ≥ slice.size then none
  else
    let exitOff := st + 5
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?, slice[st + 4]? with
    | some (.ld4x t0 sBase sIdx 0 0xffffffff), some (.cmp 0 t1 a1 b1 _), some (.or sAcc a2 b2),
      some (.addI sIdx3d sIdx3s 1 maskIdx), some (.jult sIdx4 sLim backPc) =>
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

/-- Construct a validated strided `u32AndNz` `ScanU32ShlEqDesc` (`sh = 0x80 ||| stride`). -/
def mkScanU32AndNzDesc (ns : Nat) (sliceSz : Nat) (liveIn : Array (Array Bool))
    (st : Nat) (sIdx sLim sBase sVal : Slot) (stride imm : UInt64) (idx32 : Bool)
    (foundOff exitOff : Nat) : Option ScanU32ShlEqDesc :=
  let mask32 := imm &&& 0xffffffff
  let foundLive := liveIn.getD foundOff #[]
  let exitLive := liveIn.getD exitOff #[]
  if 1 ≤ stride && stride ≤ 63 && mask32 != 0 &&
      foundOff < sliceSz && exitOff < sliceSz &&
      foundLive.size == ns && exitLive.size == ns &&
      sIdx.toNat < ns && sLim.toNat < ns && sBase.toNat < ns && sVal.toNat < ns &&
      sIdx != sLim && sIdx != sBase && sIdx != sVal &&
      sLim != sBase && sLim != sVal && sBase != sVal &&
      !(exitLive.getD sVal.toNat false) then
    some {
      sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sIdx,
      sh := 0x80 ||| stride.toUInt8, maskSh := mask32 ||| (sVal.toUInt64 <<< 32),
      idx32 := idx32, isRotated := true,
      headerOff := st, foundOff := foundOff, exitOff := exitOff, postInc := false }
  else none

/-- Recognize strided rotated `scanU32AndNz` (`ld4x ; jtst ; addI ; jult` and
`ld4x ; jntst -> incjlt / (addI ; jult)`). -/
def checkScanU32AndNzAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU32ShlEqDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  let form3a : Option ScanU32ShlEqDesc :=
    if st + 4 < slice.size then
      match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]? with
      | some (.ld4x sVal sBase sIdx 0 0xffffffff), some (.jtst sVal1 imm foundPc),
        some (.addI sIdx2d sIdx2s stride maskIdx), some (.jult sIdx3 sLim backPc) =>
        let idx32? : Option Bool :=
          if maskIdx == 0xffffffff then some true
          else if maskIdx == 0xffffffffffffffff then some false else none
        match idx32? with
        | some idx32 =>
          if e ≤ foundPc.toNat && sVal1 == sVal && sIdx2d == sIdx && sIdx2s == sIdx &&
              sIdx3 == sIdx && backPc.toNat == e + st then
            mkScanU32AndNzDesc ns slice.size liveIn st sIdx sLim sBase sVal stride imm idx32
              (foundPc.toNat - e) (st + 4)
          else none
        | none => none
      | _, _, _, _ => none
    else none
  match form3a with
  | some d => some d
  | none =>
    if st + 2 < slice.size then
      match slice[st]?, slice[st + 1]? with
      | some (.ld4x sVal sBase sIdx 0 0xffffffff), some (.jntst sVal1 imm latchPc) =>
        if e ≤ latchPc.toNat && sVal1 == sVal then
          let lt := latchPc.toNat - e
          if lt + 1 < slice.size then
            match slice[lt]? with
            | some (.incjlt sIdxL sLim backPc) =>
              if sIdxL == sIdx && backPc.toNat == e + st then
                mkScanU32AndNzDesc ns slice.size liveIn st sIdx sLim sBase sVal 1 imm false
                  (st + 2) (lt + 1)
              else none
            | some (.addI sIdxLd sIdxLs stride maskIdx) =>
              if lt + 2 < slice.size then
                let idx32? : Option Bool :=
                  if maskIdx == 0xffffffff then some true
                  else if maskIdx == 0xffffffffffffffff then some false else none
                match idx32?, slice[lt + 1]? with
                | some idx32, some (.jult sIdxJ sLim backPc) =>
                  if sIdxLd == sIdx && sIdxLs == sIdx && sIdxJ == sIdx &&
                      backPc.toNat == e + st then
                    mkScanU32AndNzDesc ns slice.size liveIn st sIdx sLim sBase sVal stride imm
                      idx32 (st + 2) (lt + 2)
                  else none
                | _, _ => none
              else none
            | _ => none
          else none
        else none
      | _, _ => none
    else none

/-- Recognize top-tested `u32NeSent` (`kissat_arena_next` clause-walk) loops:
`incjlt sIdx, sLim, e + st + 2 ; jmp exitPc ; ld4x sVal, sBase, sIdx, 0, 0xffffffff ;
jneI sVal, sent, e + st`. -/
def checkScanU32NeSentAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option ScanU32ShlEqDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if st + 4 < slice.size then
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]? with
    | some (.incjlt sIdx sLim bodyPc), some (.jmp exitPc),
      some (.ld4x sVal sBase sIdx0 0 0xffffffff), some (.jneI sVal1 sent backPc) =>
      if e ≤ exitPc.toNat && bodyPc.toNat == e + st + 2 && backPc.toNat == e + st &&
          sIdx0 == sIdx && sVal1 == sVal then
        let foundOff := st + 4
        let exitOff := exitPc.toNat - e
        let foundLive := liveIn.getD foundOff #[]
        let exitLive := liveIn.getD exitOff #[]
        if exitOff < slice.size && foundLive.size == ns && exitLive.size == ns &&
            sIdx.toNat < ns && sLim.toNat < ns && sBase.toNat < ns && sVal.toNat < ns &&
            sIdx != sLim && sIdx != sBase && sIdx != sVal &&
            sLim != sBase && sLim != sVal && sBase != sVal &&
            !(foundLive.getD sVal.toNat false) && !(exitLive.getD sVal.toNat false) then
          some {
            sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sIdx,
            sh := 0x40, maskSh := sent, idx32 := false, isRotated := false,
            headerOff := st, foundOff := foundOff, exitOff := exitOff, postInc := false }
        else none
      else none
    | _, _, _, _ => none
  else none

/-- Recognize `scanU32ShlEq` Form 1 (top-tested), Form 2 (rotated), Form 3 (`u32AndNz`),
and Form 4 (`u32NeSent`). -/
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
      let form2 : Option ScanU32ShlEqDesc :=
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
                    headerOff := st, foundOff := foundOff, exitOff := exitOff, postInc := false
                  }
                else none
              else none
            | _, _ => none
          | some (.ld4x t0 sBase sIdx 0 0xffffffff),
            some (.addI sIdx1d sIdx1s 1 maskIdx),
            some (.jeq a2 b2 foundPc),
            some (.jult sIdx3 sLim backPc) =>
            let idx32? : Option Bool :=
              if maskIdx == 0xffffffff then some true
              else if maskIdx == 0xffffffffffffffff then some false
              else none
            match idx32?, matchCommArg? a2 b2 t0 with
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
                let regsOk := sIdx1d == sIdx && sIdx1s == sIdx && sIdx3 == sIdx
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
                    headerOff := st, foundOff := foundOff, exitOff := exitOff, postInc := true
                  }
                else none
              else none
            | _, _ => none
          | _, _, _, _ => none
        else none
      match form2 with
      | some d => some d
      | none =>
        match checkScanU32AndNzAt fn slice liveIn st with
        | some d => some d
        | none => checkScanU32NeSentAt fn slice liveIn st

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

end

/-- Fast linear filter: functions without `ld1`, `ld4x`, `ld8`, or `ld8x` cannot contain a scan
kernel. -/
@[inline] public def isScanSeedInstr : Instr → Bool
  | .ld1 .. | .ld4x .. | .ld8 .. | .ld8x .. => true
  | _ => false

/-- Discover and validate all generic `ScanKernel` loops in function `fn`. -/
private def recognizeFnScanKernels (P : Prog) (fn : FnInfo) : Array ScanKernelDesc :=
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
public def recognizeProgScanKernels (P : Prog) : Array (Nat × ScanKernelDesc) :=
  Id.run do
    let mut acc : Array (Nat × ScanKernelDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      let ks := recognizeFnScanKernels P fn
      for d in ks do
        acc := acc.push (fnIdx, d)
    return acc

/-! ## 3. Syntactic Unpacking Specification for `checkScanU64AndNzAt` -/

private theorem skU64_bind {α β : Type} {o : Option α} {f : α → Option β} {r : β}
    (h : (o >>= f) = some r) : ∃ x, o = some x ∧ f x = some r := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩

private theorem skU64_ite_none {c : Bool} {α : Type} {e : Option α} {r : α}
    (h : (if c then none else e) = some r) : c = false ∧ e = some r := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private theorem skU64_ite_bind {P : Prop} [Decidable P] {α : Type} {t : Option α} {r : α}
    (h : (if P then t else none) = some r) : P ∧ t = some r := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; cases h

private theorem skU64_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩

private theorem sk_none {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) : P :=
  nomatch h

private theorem skU64Ld8x0_eq {o : Option Instr} {d b i : Slot}
    (h : skU64Ld8x0 o = some (d, b, i)) :
    o = some (.ld8x d b i 0 0xffffffffffffffff) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  obtain ⟨hc, hq⟩ := skU64_ite_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩; rcases hq with ⟨rfl, rfl, rfl⟩; rfl

private theorem skU64Scale8_eq {o : Option Instr} {d a : Slot}
    (h : skU64Scale8 o = some (d, a)) :
    o = some (.shlI d a 3 0xffffffffffffffff) ∨
      o = some (.mulI d a 8 0xffffffffffffffff) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  · obtain ⟨hc, hq⟩ := skU64_ite_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, rfl⟩; rcases hq with ⟨rfl, rfl⟩; exact Or.inr rfl
  · obtain ⟨hc, hq⟩ := skU64_ite_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, rfl⟩; rcases hq with ⟨rfl, rfl⟩; exact Or.inl rfl

private theorem skU64AddM64_eq {o : Option Instr} {d a b : Slot}
    (h : skU64AddM64 o = some (d, a, b)) :
    o = some (.addM d a b 0xffffffffffffffff) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  obtain ⟨hc, hq⟩ := skU64_ite_some h
  rw [beq_iff_eq] at hc; subst hc; rcases hq with ⟨rfl, rfl, rfl⟩; rfl

private theorem skU64Ld8_eq {o : Option Instr} {d a : Slot}
    (h : skU64Ld8 o = some (d, a)) :
    o = some (.ld8 d a 0xffffffffffffffff) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  obtain ⟨hc, hq⟩ := skU64_ite_some h
  rw [beq_iff_eq] at hc; subst hc; rcases hq with ⟨rfl, rfl⟩; rfl

private theorem skU64And_eq {o : Option Instr} {d a b : Slot}
    (h : skU64And o = some (d, a, b)) :
    o = some (.and d a b) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  cases h; rfl

private theorem skU64ZeroBr_eq {o : Option Instr} {c : Slot} {brOnNz : Bool} {tgt : UInt32}
    (h : skU64ZeroBr o = some (c, brOnNz, tgt)) :
    (brOnNz = true ∧ (o = some (.jnz c tgt) ∨ o = some (.jneI c 0 tgt))) ∨
      (brOnNz = false ∧ o = some (.jeqI c 0 tgt)) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  · cases h; exact Or.inl ⟨rfl, Or.inl rfl⟩
  · obtain ⟨hc, hq⟩ := skU64_ite_some h
    rw [beq_iff_eq] at hc; subst hc; rcases hq with ⟨rfl, rfl, rfl⟩
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨hc, hq⟩ := skU64_ite_some h
    rw [beq_iff_eq] at hc; subst hc; rcases hq with ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, Or.inr rfl⟩

private theorem skU64AddI1_eq {o : Option Instr} {d a : Slot} {m : UInt64}
    (h : skU64AddI1 o = some (d, a, m)) :
    o = some (.addI d a 1 m) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  obtain ⟨hc, hq⟩ := skU64_ite_some h
  rw [beq_iff_eq] at hc; subst hc; rcases hq with ⟨rfl, rfl, rfl⟩; rfl

private theorem skU64Jult_eq {o : Option Instr} {a b : Slot} {tgt : UInt32}
    (h : skU64Jult o = some (a, b, tgt)) :
    o = some (.jult a b tgt) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  cases h; rfl

private theorem skU64Incjlt_eq {o : Option Instr} {i lim : Slot} {tgt : UInt32}
    (h : skU64Incjlt o = some (i, lim, tgt)) :
    o = some (.incjlt i lim tgt) := by
  rcases o with _ | ins; · exact sk_none h
  cases ins <;> try exact sk_none h
  cases h; rfl

private theorem skU64Idx32?_eq {maskIdx : UInt64} {idx32 : Bool}
    (h : skU64Idx32? maskIdx = some idx32) :
    (idx32 = true ∧ maskIdx = 0xffffffff) ∨
      (idx32 = false ∧ maskIdx = 0xffffffffffffffff) := by
  unfold skU64Idx32? at h
  by_cases h1 : maskIdx == 0xffffffff
  · rw [ite_eq_left h1] at h
    exact Or.inl ⟨(Option.some.inj h).symm, beq_iff_eq.mp h1⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : maskIdx == 0xffffffffffffffff
    · rw [ite_eq_left h2] at h
      exact Or.inr ⟨(Option.some.inj h).symm, beq_iff_eq.mp h2⟩
    · rw [ite_eq_right h2] at h; cases h

private theorem matchScanU64Load_spec {slice : Array Instr} {st : Nat}
    {sBase sIdx0 t2 : Slot} {temps : List Slot} {andOff : Nat}
    (h : matchScanU64Load slice st = some (sBase, sIdx0, t2, temps, andOff)) :
    (st + 1 < slice.size ∧ andOff = st + 1 ∧ temps = [t2] ∧
      slice[st]? = some (.ld8x t2 sBase sIdx0 0 0xffffffffffffffff)) ∨
    (∃ t0 t1 a1 b1, st + 3 < slice.size ∧ andOff = st + 3 ∧ temps = [t0, t1, t2] ∧
      (slice[st]? = some (.shlI t0 sIdx0 3 0xffffffffffffffff) ∨
        slice[st]? = some (.mulI t0 sIdx0 8 0xffffffffffffffff)) ∧
      slice[st + 1]? = some (.addM t1 a1 b1 0xffffffffffffffff) ∧
      matchCommArg? a1 b1 t0 = some sBase ∧
      slice[st + 2]? = some (.ld8 t2 t1 0xffffffffffffffff)) := by
  unfold matchScanU64Load at h
  cases hf : matchScanU64LoadFused slice st with
  | some rf =>
    rw [hf] at h; injection h with hrf; subst hrf
    unfold matchScanU64LoadFused at hf
    obtain ⟨hst1, hf⟩ := skU64_ite_bind hf
    obtain ⟨⟨t2', sBase', sIdx0'⟩, h0, hf⟩ := skU64_bind hf
    rcases Option.some.inj hf with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact Or.inl ⟨hst1, rfl, rfl, skU64Ld8x0_eq h0⟩
  | none =>
    rw [hf] at h; unfold matchScanU64LoadUnfused at h
    obtain ⟨hst3, h⟩ := skU64_ite_bind h
    obtain ⟨⟨t0, sIdx0'⟩, h0, h⟩ := skU64_bind h
    obtain ⟨⟨t1, a1, b1⟩, h1, h⟩ := skU64_bind h
    obtain ⟨⟨t2', t1'⟩, h2, h⟩ := skU64_bind h
    obtain ⟨sBase', hmB, h⟩ := skU64_bind h
    obtain ⟨heq1, hq⟩ := skU64_ite_some h
    rw [beq_iff_eq] at heq1; subst t1'
    rcases hq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact Or.inr ⟨t0, t1, a1, b1, hst3, rfl, rfl, skU64Scale8_eq h0,
      skU64AddM64_eq h1, hmB, skU64Ld8_eq h2⟩

private theorem matchScanU64Latch_spec {slice : Array Instr} {e st : Nat} {sIdx0 : Slot}
    {lt : Nat} {sLim : Slot} {idx32 : Bool} {exitOff : Nat}
    (h : matchScanU64Latch slice e st sIdx0 lt = some (sLim, idx32, exitOff)) :
    (∃ maskIdx backPc, lt + 2 < slice.size ∧ exitOff = lt + 2 ∧
      slice[lt]? = some (.addI sIdx0 sIdx0 1 maskIdx) ∧
      ((idx32 = true ∧ maskIdx = 0xffffffff) ∨
        (idx32 = false ∧ maskIdx = 0xffffffffffffffff)) ∧
      slice[lt + 1]? = some (.jult sIdx0 sLim backPc) ∧
      backPc.toNat = e + st) ∨
    (∃ backPc, lt + 1 < slice.size ∧ exitOff = lt + 1 ∧ idx32 = false ∧
      slice[lt]? = some (.incjlt sIdx0 sLim backPc) ∧
      backPc.toNat = e + st) := by
  unfold matchScanU64Latch at h
  cases ha : matchScanU64LatchAddJult slice e st sIdx0 lt with
  | some ra =>
    rw [ha] at h; injection h with hra; subst hra
    unfold matchScanU64LatchAddJult at ha
    obtain ⟨hlt2, ha⟩ := skU64_ite_bind ha
    obtain ⟨⟨s5d, s5s, maskIdx⟩, h0, ha⟩ := skU64_bind ha
    obtain ⟨idx32', hmI, ha⟩ := skU64_bind ha
    obtain ⟨⟨s6, sLim', backPc⟩, h1, ha⟩ := skU64_bind ha
    obtain ⟨hc, hq⟩ := skU64_ite_some ha
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hbk⟩
    rcases hq with ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨maskIdx, backPc, hlt2, rfl, skU64AddI1_eq h0,
      skU64Idx32?_eq hmI, skU64Jult_eq h1, hbk⟩
  | none =>
    rw [ha] at h; unfold matchScanU64LatchInc at h
    obtain ⟨hlt1, h⟩ := skU64_ite_bind h
    obtain ⟨⟨sL, sLim', backPc⟩, h0, h⟩ := skU64_bind h
    obtain ⟨hc, hq⟩ := skU64_ite_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, hbk⟩; rcases hq with ⟨rfl, rfl, rfl⟩
    exact Or.inr ⟨backPc, hlt1, rfl, rfl, skU64Incjlt_eq h0, hbk⟩

/-- Unpack `checkScanU64AndNzAt fn slice liveIn st = some desc` into its component instruction,
bounds, disjointness, and dead-temporary facts without synthesizing multi-tuple `Instr` splitters.
-/
public theorem checkScanU64AndNzAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU64AndNzDesc}
    (hchk : checkScanU64AndNzAt fn slice liveIn st = some desc) :
    ∃ (t2 a3 b3 : Slot) (temps : List Slot) (andOff latchOff : Nat),
      desc.headerOff = st ∧
      andOff + 1 < slice.size ∧
      ((st + 1 < slice.size ∧ andOff = st + 1 ∧ temps = [t2] ∧
          slice[st]? = some (.ld8x t2 desc.sBase desc.sIdx 0 0xffffffffffffffff)) ∨
        (∃ t0 t1 a1 b1, st + 3 < slice.size ∧ andOff = st + 3 ∧ temps = [t0, t1, t2] ∧
          (slice[st]? = some (.shlI t0 desc.sIdx 3 0xffffffffffffffff) ∨
            slice[st]? = some (.mulI t0 desc.sIdx 8 0xffffffffffffffff)) ∧
          slice[st + 1]? = some (.addM t1 a1 b1 0xffffffffffffffff) ∧
          matchCommArg? a1 b1 t0 = some desc.sBase ∧
          slice[st + 2]? = some (.ld8 t2 t1 0xffffffffffffffff))) ∧
      slice[andOff]? = some (.and desc.sVal a3 b3) ∧
      matchCommArg? a3 b3 t2 = some desc.sMask ∧
      ((∃ foundPc,
          (slice[andOff + 1]? = some (.jnz desc.sVal foundPc) ∨
            slice[andOff + 1]? = some (.jneI desc.sVal 0 foundPc)) ∧
          fn.entry.toNat ≤ foundPc.toNat ∧
          desc.foundOff = foundPc.toNat - fn.entry.toNat ∧
          latchOff = andOff + 2) ∨
        (∃ latchPc,
          slice[andOff + 1]? = some (.jeqI desc.sVal 0 latchPc) ∧
          fn.entry.toNat ≤ latchPc.toNat ∧
          desc.foundOff = andOff + 2 ∧
          latchOff = latchPc.toNat - fn.entry.toNat)) ∧
      ((∃ maskIdx backPc, latchOff + 2 < slice.size ∧ desc.exitOff = latchOff + 2 ∧
          slice[latchOff]? = some (.addI desc.sIdx desc.sIdx 1 maskIdx) ∧
          ((desc.idx32 = true ∧ maskIdx = 0xffffffff) ∨
            (desc.idx32 = false ∧ maskIdx = 0xffffffffffffffff)) ∧
          slice[latchOff + 1]? = some (.jult desc.sIdx desc.sLim backPc) ∧
          backPc.toNat = fn.entry.toNat + st) ∨
        (∃ backPc, latchOff + 1 < slice.size ∧ desc.exitOff = latchOff + 1 ∧
          desc.idx32 = false ∧
          slice[latchOff]? = some (.incjlt desc.sIdx desc.sLim backPc) ∧
          backPc.toNat = fn.entry.toNat + st)) ∧
      desc.foundOff < slice.size ∧ desc.exitOff < slice.size ∧
      (liveIn.getD desc.foundOff #[]).size = fn.numSlots.toNat ∧
      (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat ∧
      desc.sIdx.toNat < fn.numSlots.toNat ∧ desc.sVal.toNat < fn.numSlots.toNat ∧
      desc.sLim.toNat < fn.numSlots.toNat ∧ desc.sBase.toNat < fn.numSlots.toNat ∧
      desc.sMask.toNat < fn.numSlots.toNat ∧
      (∀ t ∈ temps, t.toNat < fn.numSlots.toNat) ∧
      desc.sIdx ≠ desc.sLim ∧ desc.sIdx ≠ desc.sBase ∧ desc.sIdx ≠ desc.sMask ∧
      desc.sVal ≠ desc.sIdx ∧ desc.sVal ≠ desc.sLim ∧
      desc.sVal ≠ desc.sBase ∧ desc.sVal ≠ desc.sMask ∧
      (∀ t ∈ temps, t ≠ desc.sIdx ∧ t ≠ desc.sLim ∧ t ≠ desc.sBase ∧ t ≠ desc.sMask) ∧
      (∀ t ∈ temps, t = desc.sVal ∨
        ((liveIn.getD desc.foundOff #[]).getD t.toNat false = false ∧
          (liveIn.getD desc.exitOff #[]).getD t.toNat false = false)) := by
  unfold checkScanU64AndNzAt at hchk
  obtain ⟨_, h⟩ := skU64_ite_none hchk
  obtain ⟨⟨sBase, sIdx0, t2, temps, andOff⟩, hLoad, h⟩ := skU64_bind h
  obtain ⟨hAnd1, h⟩ := skU64_ite_bind h
  obtain ⟨⟨t3, a3, b3⟩, hAnd, h⟩ := skU64_bind h
  obtain ⟨sMask, hmMask, h⟩ := skU64_bind h
  obtain ⟨⟨c4, brOnNz, tgtPc⟩, hBr, h⟩ := skU64_bind h
  obtain ⟨hBrCond, h⟩ := skU64_ite_bind h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBrCond
  rcases hBrCond with ⟨rfl, heLe⟩
  obtain ⟨⟨sLim, idx32, exitOff⟩, hLatch, h⟩ := skU64_bind h
  obtain ⟨hAll, hdEq⟩ := skU64_ite_some h
  subst hdEq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    Bool.not_eq_true', List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
    scanSlotNotIn] at hAll
  rcases hAll with ⟨⟨⟨hPcs, hBds⟩, hDisj⟩, hDead⟩
  rcases hPcs with ⟨⟨⟨hFndLt, hExLt⟩, hFndSz⟩, hExSz⟩
  rcases hBds with ⟨⟨⟨hIdxLt, ht3Lt⟩, hLimLt, hBaseLt, hMaskLt⟩, hTempsLt⟩
  rcases hDisj with ⟨⟨⟨⟨hLimI, hBaseI, hMaskI⟩, ht3I⟩, hLimV, hBaseV, hMaskV⟩, hTempsDisj⟩
  refine ⟨t2, a3, b3, temps, andOff,
    if brOnNz then andOff + 2 else tgtPc.toNat - fn.entry.toNat,
    rfl, hAnd1, matchScanU64Load_spec hLoad, skU64And_eq hAnd, hmMask, ?_,
    matchScanU64Latch_spec hLatch, hFndLt, hExLt, hFndSz, hExSz,
    hIdxLt, ht3Lt, hLimLt, hBaseLt, hMaskLt, hTempsLt,
    hLimI.symm, hBaseI.symm, hMaskI.symm,
    ht3I, hLimV.symm, hBaseV.symm, hMaskV.symm, ?_, hDead⟩
  · rcases skU64ZeroBr_eq hBr with ⟨rfl, hJ⟩ | ⟨rfl, hJ⟩
    · exact Or.inl ⟨tgtPc, hJ, heLe, rfl, rfl⟩
    · exact Or.inr ⟨tgtPc, hJ, heLe, rfl, rfl⟩
  · intro t ht
    obtain ⟨htI, htL, htB, htM⟩ := hTempsDisj t ht
    exact ⟨htI, htL.symm, htB.symm, htM.symm⟩

end LeanQbe.T.FastInterp
