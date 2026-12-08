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
# Generic Verified `Leb128Kernel` Varint Decoder & Recognizer (`LeanQbe.T.FastInterp.Leb128Kernel`)

Standalone M1-clean specification, pure-Lean `ByteArray` varint decoder (`scanLeb128U64`,
`scanLeb128I64`, `decodeZigZag64`) with a 1-byte fast path and bounded multi-byte continuation up
to 64-bit (`maxShift ≤ 70`), and structural IR pattern recognizer/validator for both:
- Unrotated (top-tested) LEB128 byte loops (`jeq`/`juge` bounds check at loop header)
- Rotated (do-while / `IrPrepass`) LEB128 byte loops (`ld1` at header, continuation block on
  `jtst b 0x80`)
- Optional standard SLEB128 sign-extension tail (`signExt = true`)

With `O(1)` runtime guards (bounds-safe per-byte memory checks and shift-wrap check), falling
through safely (`none`) to standard bytecode execution on any guard failure.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false

@[expose] public section

/-! ## 1. Kernel Descriptor & Outcome Types -/

/-- Outcome branch taken upon exiting a `Leb128Kernel` loop. -/
inductive Leb128Exit where
  /-- Varint decoded cleanly (terminating byte had continuation bit `0x80` clear). -/
  | done
  /-- Hit buffer end (`ptr == end` / `ptr ≥ end`) or shift-limit overflow (`sh + 7 ≥ maxShift`). -/
  | fail
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Pure result of scanning one LEB128 varint from `ByteArray`. -/
structure Leb128Result where
  exit : Leb128Exit
  ptr : UInt64
  acc : UInt64
  sh : UInt64
  lastByte : UInt8
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified LEB128 varint-loop descriptor for a function `fn`.
- Unrotated (`isRotated = false`): from `fnEntry + headerOff`, checks `ptrAtEnd` before each
  byte load; reads bytes accumulating `(b &&& 0x7f) <<< sh` into `sAcc` while `(b &&& 0x80) != 0`
  and `sh + 7 < maxShift`. Exits to `fnEntry + doneOff` (with optional SLEB128 sign-extension
  if `signExt = true`) or `fnEntry + failOff`.
- Rotated (`isRotated = true`): reads the first byte unconditionally at `fnEntry + headerOff`,
  and checks shift limit + `ptrAtEnd` in the continuation block at `fnEntry + contOff`. -/
structure Leb128KernelDesc where
  sPtr : Slot
  sEnd : Slot
  sAcc : Slot
  sSh : Slot
  sByte : Slot
  sLo : Slot
  sTmp : Slot
  maxShift : UInt64
  ptrCmpGe : Bool := false
  isRotated : Bool := false
  signExt : Bool := false
  headerOff : Nat
  contOff : Nat
  doneOff : Nat
  failOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Target exit offset for a `Leb128KernelDesc` given an exit outcome. -/
@[inline] def Leb128KernelDesc.exitOff (d : Leb128KernelDesc) : Leb128Exit → Nat
  | .done => d.doneOff
  | .fail => d.failOff

/-! ## 2. Pure-Lean LEB128 Decoder (1-Byte Fast Path + Multi-Byte Continuation) -/

/-- Buffer-end comparison matching `jeq sPtr sEnd fail` (`ptrCmpGe = false`) or
`juge sPtr sEnd fail` (`ptrCmpGe = true`). -/
@[inline] def leb128AtEnd (ptrCmpGe : Bool) (ptr endPtr : UInt64) : Bool :=
  if ptrCmpGe then decide (endPtr ≤ ptr) else ptr == endPtr

/-- Bounded multi-byte LEB128 continuation loop starting after the 1-byte fast path.
With `maxShift ≤ 70` and `sh < maxShift`, `rem = 10` is strictly sufficient for all 64-bit
varints (at most 10 continuation bytes). Returns `none` iff an in-loop byte read is out of
bounds (causing safe fallthrough to bytecode trap). -/
def scanLeb128Cont (mem : @& ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe : Bool) : Nat → Option Leb128Result
  | 0 => none
  | rem + 1 =>
    if leb128AtEnd ptrCmpGe ptr endPtr then
      some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := 0 }
    else if h : ptr.toNat < mem.size then
      let b := mem[ptr.toNat]'h
      let ptr' := ptr + 1
      let acc' := acc ||| ((b.toUInt64 &&& 0x7f) <<< sh)
      if (b &&& 0x80) == 0 then
        some { exit := .done, ptr := ptr', acc := acc', sh := sh, lastByte := b }
      else
        let sh' := sh + 7
        if sh' < maxShift then
          scanLeb128Cont mem ptr' endPtr acc' sh' maxShift ptrCmpGe rem
        else
          some { exit := .fail, ptr := ptr', acc := acc', sh := sh', lastByte := b }
    else none

/-- Generic pure-Lean unsigned LEB128 byte-loop decoder (`scanLeb128U64`).
Features a branch-light 1-byte fast path for single-byte varints (`b0 < 0x80`) and falls into
bounded multi-byte continuation (`scanLeb128Cont`, up to 64-bit / `maxShift ≤ 70`).
Returns `none` iff any runtime guard (`maxShift ≤ 70`, `sh ≤ 2^64 - 8`, or byte in-bounds)
fails, allowing safe fallthrough to standard bytecode execution. -/
@[inline] def scanLeb128U64 (mem : @& ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe isRotated : Bool) : Option Leb128Result :=
  if maxShift ≤ 70 && sh ≤ 0xfffffffffffffff8 then
    if !isRotated && leb128AtEnd ptrCmpGe ptr endPtr then
      some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := 0 }
    else if h0 : ptr.toNat < mem.size then
      let b0 := mem[ptr.toNat]'h0
      let ptr1 := ptr + 1
      let acc1 := acc ||| ((b0.toUInt64 &&& 0x7f) <<< sh)
      if (b0 &&& 0x80) == 0 then
        some { exit := .done, ptr := ptr1, acc := acc1, sh := sh, lastByte := b0 }
      else
        let sh1 := sh + 7
        if sh1 < maxShift then
          scanLeb128Cont mem ptr1 endPtr acc1 sh1 maxShift ptrCmpGe 10
        else
          some { exit := .fail, ptr := ptr1, acc := acc1, sh := sh1, lastByte := b0 }
    else none
  else none

/-- Apply standard SLEB128 sign extension after the terminating byte (`lastByte`) when
bit 6 (`0x40`) is set and `sh + 7 < 64`. -/
@[inline] def applySleb128SignExt (r : Leb128Result) : Leb128Result :=
  match r.exit with
  | .fail => r
  | .done =>
    if (r.lastByte &&& 0x40) == 0 then r
    else
      let sh1 := r.sh + 7
      if sh1 < 64 then
        { r with acc := r.acc ||| (0xffffffffffffffff <<< sh1), sh := sh1 }
      else
        { r with sh := sh1 }

/-- Generic pure-Lean signed LEB128 (SLEB128) decoder (`scanLeb128I64`). -/
@[inline] def scanLeb128I64 (mem : @& ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe isRotated : Bool) : Option Leb128Result :=
  match scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated with
  | none => none
  | some r => some (applySleb128SignExt r)

/-- Standard Protobuf / LRAT ZigZag 64-bit signed decoding: `(u >>> 1) ^^^ -(u &&& 1)`. -/
@[inline] def decodeZigZag64 (u : UInt64) : UInt64 :=
  (u >>> 1) ^^^ ((0 : UInt64) - (u &&& 1))

/-- Standard Protobuf / LRAT ZigZag 64-bit signed encoding: `(s <<< 1) ^^^ (s >>> 63 ? ~0 : 0)`. -/
@[inline] def encodeZigZag64 (s : UInt64) : UInt64 :=
  (s <<< 1) ^^^ ((0 : UInt64) - (s >>> 63))

/-! ## 3. Concrete Flat-`ByteArray` & Abstract-Frame Execution -/

/-- Execute a `Leb128KernelDesc` directly on a concrete flat `ByteArray` register frame `hi` and
read-only linear memory `mem` (zero `List` allocation, matching `execMemKernelHi`'s interface).
Returns `none` iff any required slot is out of bounds or any `O(1)` runtime guard fails;
otherwise returns `some (exit, hi')` (memory is never modified). -/
@[inline] def execLeb128KernelHi (desc : Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Leb128Exit × ByteArray) :=
  if mem.size < USize.size then
    if hPtr : desc.sPtr.toNat * 8 + 7 < hi.size then
      if hEnd : desc.sEnd.toNat * 8 + 7 < hi.size then
        if hAcc : desc.sAcc.toNat * 8 + 7 < hi.size then
          if hSh : desc.sSh.toNat * 8 + 7 < hi.size then
            let ptr0 := Frame.get hi desc.sPtr hPtr hhi
            let endPtr := Frame.get hi desc.sEnd hEnd hhi
            let acc0 := Frame.get hi desc.sAcc hAcc hhi
            let sh0 := Frame.get hi desc.sSh hSh hhi
            let res? :=
              if desc.signExt then
                scanLeb128I64 mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe desc.isRotated
              else
                scanLeb128U64 mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe desc.isRotated
            match res? with
            | none => none
            | some r =>
              let hi1 := Frame.set hi desc.sPtr r.ptr hPtr hhi
              have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sPtr r.ptr hPtr hhi
              have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
              have hAcc1 : desc.sAcc.toNat * 8 + 7 < hi1.size := by rw [hsz1]; exact hAcc
              let hi2 := Frame.set hi1 desc.sAcc r.acc hAcc1 hhi1
              have hsz2 : hi2.size = hi.size := by
                rw [Frame.set_size hi1 desc.sAcc r.acc hAcc1 hhi1, hsz1]
              have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
              have hSh2 : desc.sSh.toNat * 8 + 7 < hi2.size := by rw [hsz2]; exact hSh
              let hi3 := Frame.set hi2 desc.sSh r.sh hSh2 hhi2
              some (r.exit, hi3)
          else none
        else none
      else none
    else none
  else none

/-- Write final `(sPtr, sAcc, sSh)` linearly to `hi` (applying SLEB128 sign extension if enabled)
and return `KernelLinOut.ok exit hi3 mem`. -/
@[inline] def leb128FinishLin (desc : @& Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (hPtr : desc.sPtr.toNat * 8 + 7 < hi.size)
    (hAcc : desc.sAcc.toNat * 8 + 7 < hi.size)
    (hSh : desc.sSh.toNat * 8 + 7 < hi.size)
    (exit : Leb128Exit) (ptr acc sh : UInt64) (lastByte : UInt8) :
    KernelLinOut Leb128Exit :=
  let (accF, shF) :=
    match desc.signExt, exit with
    | true, .done =>
      if (lastByte &&& 0x40) == 0 then (acc, sh)
      else
        let sh1 := sh + 7
        if sh1 < 64 then (acc ||| (0xffffffffffffffff <<< sh1), sh1) else (acc, sh1)
    | _, _ => (acc, sh)
  let hi1 := Frame.set hi desc.sPtr ptr hPtr hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sPtr ptr hPtr hhi
  have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
  have hAcc1 : desc.sAcc.toNat * 8 + 7 < hi1.size := by rw [hsz1]; exact hAcc
  let hi2 := Frame.set hi1 desc.sAcc accF hAcc1 hhi1
  have hsz2 : hi2.size = hi.size := by
    rw [Frame.set_size hi1 desc.sAcc accF hAcc1 hhi1, hsz1]
  have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
  have hSh2 : desc.sSh.toNat * 8 + 7 < hi2.size := by rw [hsz2]; exact hSh
  let hi3 := Frame.set hi2 desc.sSh shF hSh2 hhi2
  .ok exit hi3 mem

private theorem leb128FinishLin_eq (desc : Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (hPtr : desc.sPtr.toNat * 8 + 7 < hi.size)
    (hAcc : desc.sAcc.toNat * 8 + 7 < hi.size)
    (hSh : desc.sSh.toNat * 8 + 7 < hi.size)
    (exit : Leb128Exit) (ptr acc sh : UInt64) (lastByte : UInt8) :
    leb128FinishLin desc hi mem hhi hPtr hAcc hSh exit ptr acc sh lastByte =
      let r : Leb128Result := { exit, ptr, acc, sh, lastByte }
      let rF := if desc.signExt then applySleb128SignExt r else r
      let hi1 := Frame.set hi desc.sPtr rF.ptr hPtr hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sPtr rF.ptr hPtr hhi
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      have hAcc1 : desc.sAcc.toNat * 8 + 7 < hi1.size := by rw [hsz1]; exact hAcc
      let hi2 := Frame.set hi1 desc.sAcc rF.acc hAcc1 hhi1
      have hsz2 : hi2.size = hi.size := by
        rw [Frame.set_size hi1 desc.sAcc rF.acc hAcc1 hhi1, hsz1]
      have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
      have hSh2 : desc.sSh.toNat * 8 + 7 < hi2.size := by rw [hsz2]; exact hSh
      let hi3 := Frame.set hi2 desc.sSh rF.sh hSh2 hhi2
      .ok rF.exit hi3 mem := by
  unfold leb128FinishLin applySleb128SignExt
  cases desc.signExt <;> cases hex : exit <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;> try rfl
  · by_cases hb : ((lastByte &&& 0x40) == 0) <;>
      by_cases hs : (sh + 7 < 64) <;>
      simp [hb, hs]

theorem scanLeb128_ptr_ok {mem : ByteArray} {szU64 ptr : UInt64}
    (hmem : mem.size < USize.size) (hszN : szU64.toNat = mem.size) (hlt : ptr < szU64) :
    ptr.toUSize.toNat < mem.size := by
  have hltNat : ptr.toNat < mem.size := hszN ▸ (hlt : ptr.toNat < szU64.toNat)
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
  exact hltNat

private theorem scanLeb128_uget_eq {mem : ByteArray} {ptr : UInt64}
    (hmem : mem.size < USize.size) (hp : ptr.toNat < mem.size) (hu : ptr.toUSize.toNat < mem.size) :
    mem.uget ptr.toUSize hu = mem[ptr.toNat]'hp := by
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
  have hpU : ptr.toUSize.toNat = ptr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
  change mem.data.uget ptr.toUSize _ = mem.data[ptr.toNat]
  simp [hpU]

/-- Zero-allocation linear LEB128 continuation loop directly tail-calling `leb128FinishLin`. -/
def scanLeb128ContLin (desc : @& Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hPtr : desc.sPtr.toNat * 8 + 7 < hi.size)
    (hAcc : desc.sAcc.toNat * 8 + 7 < hi.size)
    (hSh : desc.sSh.toNat * 8 + 7 < hi.size)
    (szU64 : UInt64) (hszN : szU64.toNat = mem.size)
    (ptr endPtr acc sh : UInt64) : Nat → KernelLinOut Leb128Exit
  | 0 => .fallback hi mem
  | rem + 1 =>
    if leb128AtEnd desc.ptrCmpGe ptr endPtr then
      leb128FinishLin desc hi mem hhi hPtr hAcc hSh .fail ptr acc sh 0
    else if hlt : ptr < szU64 then
      let b := mem.uget ptr.toUSize (scanLeb128_ptr_ok hmem hszN hlt)
      let ptr' := ptr + 1
      let acc' := acc ||| ((b.toUInt64 &&& 0x7f) <<< sh)
      if (b &&& 0x80) == 0 then
        leb128FinishLin desc hi mem hhi hPtr hAcc hSh .done ptr' acc' sh b
      else
        let sh' := sh + 7
        if sh' < desc.maxShift then
          scanLeb128ContLin desc hi mem hhi hmem hPtr hAcc hSh szU64 hszN ptr' endPtr acc' sh' rem
        else
          leb128FinishLin desc hi mem hhi hPtr hAcc hSh .fail ptr' acc' sh' b
    else .fallback hi mem

private theorem scanLeb128ContLin_eq (desc : Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hPtr : desc.sPtr.toNat * 8 + 7 < hi.size)
    (hAcc : desc.sAcc.toNat * 8 + 7 < hi.size)
    (hSh : desc.sSh.toNat * 8 + 7 < hi.size)
    (szU64 : UInt64) (hszN : szU64.toNat = mem.size)
    (ptr endPtr acc sh : UInt64) (rem : Nat) :
    scanLeb128ContLin desc hi mem hhi hmem hPtr hAcc hSh szU64 hszN ptr endPtr acc sh rem =
      match scanLeb128Cont mem ptr endPtr acc sh desc.maxShift desc.ptrCmpGe rem with
      | none => .fallback hi mem
      | some r => leb128FinishLin desc hi mem hhi hPtr hAcc hSh r.exit r.ptr r.acc r.sh r.lastByte := by
  induction rem generalizing ptr acc sh with
  | zero => rfl
  | succ k ih =>
    unfold scanLeb128ContLin scanLeb128Cont
    by_cases hend : leb128AtEnd desc.ptrCmpGe ptr endPtr = true <;>
      simp only [hend, ↓reduceIte, Bool.false_eq_true]
    · have heqv : (ptr < szU64) ↔ (ptr.toNat < mem.size) := by
        change (ptr.toNat < szU64.toNat) ↔ (ptr.toNat < mem.size); rw [hszN]
      by_cases hlt : ptr < szU64
      · have hp : ptr.toNat < mem.size := heqv.mp hlt
        simp only [dite_eq_left hlt, dite_eq_left hp, scanLeb128_uget_eq hmem hp]
        by_cases hb : ((mem[ptr.toNat]'hp &&& 0x80) == 0) = true <;>
          simp only [hb, ↓reduceIte, Bool.false_eq_true]
        · by_cases hs : sh + 7 < desc.maxShift <;> simp only [hs, ↓reduceIte]
          · exact ih _ _ _
      · have hp : ¬(ptr.toNat < mem.size) := fun hx => hlt (heqv.mpr hx)
        simp only [dite_eq_right hlt, dite_eq_right hp]

/-- Zero-allocation linear flat-`ByteArray` executor for `Leb128KernelDesc` (`KernelLinOut`).
Threads `hi` and `mem` linearly (`0 lean_inc_ref`, `0 hi/mem COW`, `0 Option/Prod boxing`). -/
@[noinline] def execLeb128KernelHiLin (desc : @& Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Leb128Exit :=
  if hmem : mem.size < USize.size then
    if hPtr : desc.sPtr.toNat * 8 + 7 < hi.size then
      if hEnd : desc.sEnd.toNat * 8 + 7 < hi.size then
        if hAcc : desc.sAcc.toNat * 8 + 7 < hi.size then
          if hSh : desc.sSh.toNat * 8 + 7 < hi.size then
            let ptr0 := Frame.get hi desc.sPtr hPtr hhi
            let endPtr := Frame.get hi desc.sEnd hEnd hhi
            let acc0 := Frame.get hi desc.sAcc hAcc hhi
            let sh0 := Frame.get hi desc.sSh hSh hhi
            if desc.maxShift ≤ 70 && sh0 ≤ 0xfffffffffffffff8 then
              if !desc.isRotated && leb128AtEnd desc.ptrCmpGe ptr0 endPtr then
                leb128FinishLin desc hi mem hhi hPtr hAcc hSh .fail ptr0 acc0 sh0 0
              else
                let szU64 := mem.size.toUInt64
                have hszN : szU64.toNat = mem.size := by
                  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
                  rw [show szU64 = mem.size.toUInt64 from rfl, Nat.toUInt64, UInt64.toNat_ofNat']
                  exact Nat.mod_eq_of_lt (by omega)
                if h0 : ptr0 < szU64 then
                  let b0 := mem.uget ptr0.toUSize (scanLeb128_ptr_ok hmem hszN h0)
                  let ptr1 := ptr0 + 1
                  let acc1 := acc0 ||| ((b0.toUInt64 &&& 0x7f) <<< sh0)
                  if (b0 &&& 0x80) == 0 then
                    leb128FinishLin desc hi mem hhi hPtr hAcc hSh .done ptr1 acc1 sh0 b0
                  else
                    let sh1 := sh0 + 7
                    if sh1 < desc.maxShift then
                      scanLeb128ContLin desc hi mem hhi hmem hPtr hAcc hSh szU64 hszN
                        ptr1 endPtr acc1 sh1 10
                    else
                      leb128FinishLin desc hi mem hhi hPtr hAcc hSh .fail ptr1 acc1 sh1 b0
                else .fallback hi mem
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execLeb128KernelHiLin_match (desc : Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execLeb128KernelHiLin desc hi mem hhi =
      match execLeb128KernelHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (ex, hi') => .ok ex hi' mem := by
  unfold execLeb128KernelHiLin execLeb128KernelHi
  by_cases hmem : mem.size < USize.size
  · rw [dite_eq_left hmem, ite_eq_left hmem]
    by_cases hPtr : desc.sPtr.toNat * 8 + 7 < hi.size
    · rw [dite_eq_left hPtr, dite_eq_left hPtr]
      by_cases hEnd : desc.sEnd.toNat * 8 + 7 < hi.size
      · rw [dite_eq_left hEnd, dite_eq_left hEnd]
        by_cases hAcc : desc.sAcc.toNat * 8 + 7 < hi.size
        · rw [dite_eq_left hAcc, dite_eq_left hAcc]
          by_cases hSh : desc.sSh.toNat * 8 + 7 < hi.size
          · rw [dite_eq_left hSh, dite_eq_left hSh]
            have hScanEq :
                (if desc.signExt then
                    scanLeb128I64 mem (Frame.get hi desc.sPtr hPtr hhi)
                      (Frame.get hi desc.sEnd hEnd hhi) (Frame.get hi desc.sAcc hAcc hhi)
                      (Frame.get hi desc.sSh hSh hhi) desc.maxShift desc.ptrCmpGe desc.isRotated
                 else
                    scanLeb128U64 mem (Frame.get hi desc.sPtr hPtr hhi)
                      (Frame.get hi desc.sEnd hEnd hhi) (Frame.get hi desc.sAcc hAcc hhi)
                      (Frame.get hi desc.sSh hSh hhi) desc.maxShift desc.ptrCmpGe desc.isRotated) =
                  Option.map (fun r => if desc.signExt then applySleb128SignExt r else r)
                    (scanLeb128U64 mem (Frame.get hi desc.sPtr hPtr hhi)
                      (Frame.get hi desc.sEnd hEnd hhi) (Frame.get hi desc.sAcc hAcc hhi)
                      (Frame.get hi desc.sSh hSh hhi) desc.maxShift desc.ptrCmpGe
                      desc.isRotated) := by
              cases desc.signExt
              · cases scanLeb128U64 mem (Frame.get hi desc.sPtr hPtr hhi)
                    (Frame.get hi desc.sEnd hEnd hhi) (Frame.get hi desc.sAcc hAcc hhi)
                    (Frame.get hi desc.sSh hSh hhi) desc.maxShift desc.ptrCmpGe
                    desc.isRotated <;> rfl
              · simp only [scanLeb128I64, ↓reduceIte]
                cases scanLeb128U64 mem (Frame.get hi desc.sPtr hPtr hhi)
                    (Frame.get hi desc.sEnd hEnd hhi) (Frame.get hi desc.sAcc hAcc hhi)
                    (Frame.get hi desc.sSh hSh hhi) desc.maxShift desc.ptrCmpGe
                    desc.isRotated <;> rfl
            dsimp only at hScanEq ⊢
            rw [hScanEq]
            unfold scanLeb128U64
            by_cases hlim : (desc.maxShift ≤ 70 &&
                Frame.get hi desc.sSh hSh hhi ≤ 0xfffffffffffffff8) = true <;>
              simp only [hlim, ↓reduceIte, Bool.false_eq_true]
            · by_cases hend : (!desc.isRotated && leb128AtEnd desc.ptrCmpGe
                  (Frame.get hi desc.sPtr hPtr hhi) (Frame.get hi desc.sEnd hEnd hhi)) = true <;>
                simp only [hend, ↓reduceIte, Bool.false_eq_true]
              · rw [leb128FinishLin_eq]; cases desc.signExt <;> rfl
              · have husz : USize.size ≤ 2 ^ 64 := USize.size_le
                have hszN : mem.size.toUInt64.toNat = mem.size := by
                  rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                have heqv : (Frame.get hi desc.sPtr hPtr hhi < mem.size.toUInt64) ↔
                    ((Frame.get hi desc.sPtr hPtr hhi).toNat < mem.size) := by
                  change ((Frame.get hi desc.sPtr hPtr hhi).toNat < mem.size.toUInt64.toNat) ↔ _
                  rw [hszN]
                by_cases h0 : Frame.get hi desc.sPtr hPtr hhi < mem.size.toUInt64
                · have hp : (Frame.get hi desc.sPtr hPtr hhi).toNat < mem.size := heqv.mp h0
                  rw [show (let szU64 := mem.size.toUInt64
                      if h0' : Frame.get hi desc.sPtr hPtr hhi < szU64 then _ else _) = _
                    from dite_eq_left h0]
                  rw [dite_eq_left hp]
                  simp only [scanLeb128_uget_eq hmem hp]
                  by_cases hb : ((mem[(Frame.get hi desc.sPtr hPtr hhi).toNat]'hp &&& 0x80) == 0) =
                      true <;> simp only [hb, ↓reduceIte]
                  · simp only [Option.map]
                    exact leb128FinishLin_eq desc hi mem hhi hPtr hAcc hSh .done
                      (Frame.get hi desc.sPtr hPtr hhi + 1)
                      (Frame.get hi desc.sAcc hAcc hhi |||
                        ((mem[(Frame.get hi desc.sPtr hPtr hhi).toNat]'hp).toUInt64 &&& 0x7f) <<<
                          Frame.get hi desc.sSh hSh hhi)
                      (Frame.get hi desc.sSh hSh hhi)
                      mem[(Frame.get hi desc.sPtr hPtr hhi).toNat]
                  · by_cases hs : Frame.get hi desc.sSh hSh hhi + 7 < desc.maxShift <;>
                      simp only [hs, ↓reduceIte]
                    · rw [scanLeb128ContLin_eq]
                      cases scanLeb128Cont mem (Frame.get hi desc.sPtr hPtr hhi + 1)
                          (Frame.get hi desc.sEnd hEnd hhi)
                          (Frame.get hi desc.sAcc hAcc hhi |||
                            ((mem[(Frame.get hi desc.sPtr hPtr hhi).toNat]'hp).toUInt64 &&& 0x7f) <<<
                              Frame.get hi desc.sSh hSh hhi)
                          (Frame.get hi desc.sSh hSh hhi + 7) desc.maxShift desc.ptrCmpGe 10 with
                      | none => rfl
                      | some r =>
                        simp only [Option.map]
                        exact leb128FinishLin_eq desc hi mem hhi hPtr hAcc hSh
                          r.exit r.ptr r.acc r.sh r.lastByte
                    · simp only [Option.map]
                      exact leb128FinishLin_eq desc hi mem hhi hPtr hAcc hSh .fail
                        (Frame.get hi desc.sPtr hPtr hhi + 1)
                        (Frame.get hi desc.sAcc hAcc hhi |||
                          ((mem[(Frame.get hi desc.sPtr hPtr hhi).toNat]'hp).toUInt64 &&& 0x7f) <<<
                            Frame.get hi desc.sSh hSh hhi)
                        (Frame.get hi desc.sSh hSh hhi + 7)
                        mem[(Frame.get hi desc.sPtr hPtr hhi).toNat]
                · have hp : ¬((Frame.get hi desc.sPtr hPtr hhi).toNat < mem.size) :=
                    fun hx => h0 (heqv.mpr hx)
                  rw [show (let szU64 := mem.size.toUInt64
                      if h0' : Frame.get hi desc.sPtr hPtr hhi < szU64 then _ else _) = _
                    from dite_eq_right h0]
                  rw [dite_eq_right hp]; rfl
            · rfl
          · rw [dite_eq_right hSh, dite_eq_right hSh]
        · rw [dite_eq_right hAcc, dite_eq_right hAcc]
      · rw [dite_eq_right hEnd, dite_eq_right hEnd]
    · rw [dite_eq_right hPtr, dite_eq_right hPtr]
  · rw [dite_eq_right hmem, ite_eq_right hmem]

public theorem execLeb128KernelHiLin_fallback_eq {desc : Leb128KernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execLeb128KernelHiLin desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  rw [execLeb128KernelHiLin_match] at h
  cases hx : execLeb128KernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

public theorem execLeb128KernelHiLin_ok {desc : Leb128KernelDesc}
    {hi mem hi' mem' : ByteArray} {ex : Leb128Exit} {hhi : hi.size < USize.size}
    (h : execLeb128KernelHiLin desc hi mem hhi = .ok ex hi' mem') :
    mem' = mem ∧ execLeb128KernelHi desc hi mem hhi = some (ex, hi') := by
  rw [execLeb128KernelHiLin_match] at h
  cases hx : execLeb128KernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-- Execute a `Leb128KernelDesc` directly on an abstract frame `List UInt64` and `ByteArray`. -/
@[inline] def execLeb128KernelFrame (desc : Leb128KernelDesc) (f : List UInt64)
    (mem : ByteArray) : Option (Leb128Exit × List UInt64) :=
  if mem.size < USize.size then
    let ptr0 := AVM.frameGet f desc.sPtr
    let endPtr := AVM.frameGet f desc.sEnd
    let acc0 := AVM.frameGet f desc.sAcc
    let sh0 := AVM.frameGet f desc.sSh
    let res? :=
      if desc.signExt then
        scanLeb128I64 mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe desc.isRotated
      else
        scanLeb128U64 mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe desc.isRotated
    match res? with
    | none => none
    | some r =>
      let f1 := AVM.frameSet f desc.sPtr r.ptr
      let f2 := AVM.frameSet f1 desc.sAcc r.acc
      let f3 := AVM.frameSet f2 desc.sSh r.sh
      some (r.exit, f3)
  else none

/-! ## 4. Structural IR Pattern Recognizer & Decidable Validator -/

/-- Match a buffer-end branch (`jeq sPtr sEnd failPc` or `juge sPtr sEnd failPc`) at `off`,
returning `(sPtr, sEnd, ptrCmpGe, failOff)`. -/
def matchPtrEndBranch? (fnEntry sliceSize : Nat) (ins : Instr) :
    Option (Slot × Slot × Bool × Nat) :=
  match ins with
  | .jeq sPtr sEnd failPc =>
    if fnEntry ≤ failPc.toNat then
      let failOff := failPc.toNat - fnEntry
      if failOff < sliceSize then some (sPtr, sEnd, false, failOff) else none
    else none
  | .juge sPtr sEnd failPc =>
    if fnEntry ≤ failPc.toNat then
      let failOff := failPc.toNat - fnEntry
      if failOff < sliceSize then some (sPtr, sEnd, true, failOff) else none
    else none
  | _ => none

/-- Match the 5-instruction LEB128 byte-load & shift-accumulate core starting at `off`:
```
[off+0] ld1 sByte sPtr 255
[off+1] addI sPtr sPtr 1 0xffffffffffffffff
[off+2] andI sLo sByte 127
[off+3] shlM sLo sLo sSh 64 0xffffffffffffffff
[off+4] or sAcc sAcc sLo   (or `or sAcc sLo sAcc`)
```
Returns `(sPtr, sAcc, sSh, sByte, sLo)`. -/
def matchLeb128Core? (slice : Array Instr) (off : Nat) :
    Option (Slot × Slot × Slot × Slot × Slot) :=
  match slice[off]?, slice[off + 1]?, slice[off + 2]?, slice[off + 3]?, slice[off + 4]? with
  | some (.ld1 sByte sPtr 0xff),
    some (.addI sPtr' sPtr'' 1 0xffffffffffffffff),
    some (.andI sLo sByte' 0x7f),
    some (.shlM sLo' sLo'' sSh 64 0xffffffffffffffff),
    some (.or sAcc sA sB) =>
    if sPtr' == sPtr && sPtr'' == sPtr && sByte' == sByte &&
        sLo' == sLo && sLo'' == sLo &&
        ((sA == sAcc && sB == sLo) || (sA == sLo && sB == sAcc)) then
      some (sPtr, sAcc, sSh, sByte, sLo)
    else none
  | _, _, _, _, _ => none

/-- Match an optional standard 7-instruction SLEB128 sign-extension tail at `loopDoneOff`:
```
[0] jntst sByte 64 doneOff
[1] addI sSh sSh 7 0xffffffffffffffff
[2] cmpI 2 sTmp sSh 64 0
[3] jeqI sTmp 0 doneOff
[4] movI sLo 0xffffffffffffffff
[5] shlM sLo sLo sSh 64 0xffffffffffffffff
[6] or sAcc sAcc sLo   (or `or sAcc sLo sAcc`)
-- fallthrough [7] == doneOff
``` -/
def matchSleb128Tail? (fnEntry : Nat) (slice : Array Instr) (loopDoneOff : Nat)
    (sAcc sSh sByte sLo sTmp : Slot) : Option Nat :=
  let doneOff := loopDoneOff + 7
  if doneOff < slice.size then
    match slice[loopDoneOff]? with
    | some (.jntst sB0 0x40 donePc0) =>
      if sB0 == sByte && fnEntry ≤ donePc0.toNat && donePc0.toNat - fnEntry == doneOff then
        match slice[loopDoneOff + 1]? with
        | some (.addI sSh1 sSh2 7 0xffffffffffffffff) =>
          if sSh1 == sSh && sSh2 == sSh then
            match slice[loopDoneOff + 2]? with
            | some (.cmpI 2 sT0 sSh3 64 0) =>
              if sT0 == sTmp && sSh3 == sSh then
                match slice[loopDoneOff + 3]? with
                | some (.jeqI sT1 0 donePc1) =>
                  if sT1 == sTmp && fnEntry ≤ donePc1.toNat &&
                      donePc1.toNat - fnEntry == doneOff then
                    match slice[loopDoneOff + 4]? with
                    | some (.movI sL0 0xffffffffffffffff) =>
                      if sL0 == sLo then
                        match slice[loopDoneOff + 5]? with
                        | some (.shlM sL1 sL2 sSh4 64 0xffffffffffffffff) =>
                          if sL1 == sLo && sL2 == sLo && sSh4 == sSh then
                            match slice[loopDoneOff + 6]? with
                            | some (.or sA0 sX sY) =>
                              if sA0 == sAcc &&
                                  ((sX == sAcc && sY == sLo) || (sX == sLo && sY == sAcc)) then
                                some doneOff
                              else none
                            | _ => none
                          else none
                        | _ => none
                      else none
                    | _ => none
                  else none
                | _ => none
              else none
            | _ => none
          else none
        | _ => none
      else none
    | _ => none
  else none

/-- Check slot distinctness, slot bounds, `maxShift ≤ 70`, and exit liveness of temporary slots
(`sByte`, `sLo`, `sTmp`) for a candidate `Leb128KernelDesc`. -/
def validateLeb128Desc (ns : Nat) (liveIn : Array (Array Bool))
    (d : Leb128KernelDesc) : Option Leb128KernelDesc :=
  let coreDistinct :=
    d.sPtr != d.sEnd && d.sPtr != d.sAcc && d.sPtr != d.sSh &&
    d.sEnd != d.sAcc && d.sEnd != d.sSh && d.sAcc != d.sSh
  let scratchDistinct :=
    d.sByte != d.sPtr && d.sByte != d.sEnd && d.sByte != d.sAcc && d.sByte != d.sSh &&
    d.sLo != d.sPtr && d.sLo != d.sEnd && d.sLo != d.sAcc && d.sLo != d.sSh && d.sLo != d.sByte &&
    d.sTmp != d.sPtr && d.sTmp != d.sEnd && d.sTmp != d.sAcc && d.sTmp != d.sSh
  let inBounds :=
    d.sPtr.toNat < ns && d.sEnd.toNat < ns && d.sAcc.toNat < ns && d.sSh.toNat < ns &&
    d.sByte.toNat < ns && d.sLo.toNat < ns && d.sTmp.toNat < ns
  let doneLive := liveIn.getD d.doneOff #[]
  let failLive := liveIn.getD d.failOff #[]
  let scratchDeadAt (row : Array Bool) : Bool :=
    row.size == ns &&
    !(row.getD d.sByte.toNat false) &&
    !(row.getD d.sLo.toNat false) &&
    !(row.getD d.sTmp.toNat false)
  if coreDistinct && scratchDistinct && inBounds &&
      0 < d.maxShift && d.maxShift ≤ 70 &&
      scratchDeadAt doneLive && scratchDeadAt failLive then
    some d
  else none

/-- Try matching an unrotated (top-tested) LEB128 loop at offset `hdr`:
```
[hdr+0] jeq/juge sPtr sEnd failPc
[hdr+1..hdr+5] LEB128 core
[hdr+6] jntst sByte 128 loopDonePc
[hdr+7] addI sSh sSh 7 0xffffffffffffffff
[hdr+8] cmpI 2 sTmp sSh maxShift 0
[hdr+9] jnz sTmp hdrPc
-- fallthrough [hdr+10] is either `failOff` directly or `jmp failPc`.
``` -/
def matchLeb128UnrotAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (hdr : Nat) : Option Leb128KernelDesc :=
  let fnEntry := fn.entry.toNat
  let ns := fn.numSlots.toNat
  match slice[hdr]? with
  | none => none
  | some ins0 =>
    match matchPtrEndBranch? fnEntry slice.size ins0 with
    | none => none
    | some (sPtr, sEnd, ptrCmpGe, failOff) =>
      match matchLeb128Core? slice (hdr + 1) with
      | none => none
      | some (sPtr', sAcc, sSh, sByte, sLo) =>
        if sPtr' != sPtr then none
        else
          match slice[hdr + 6]?, slice[hdr + 7]?, slice[hdr + 8]?, slice[hdr + 9]? with
          | some (.jntst sB' 0x80 donePc),
            some (.addI sSh1 sSh2 7 0xffffffffffffffff),
            some (.cmpI 2 sTmp sSh3 maxShift 0),
            some (.jnz sTmp' backPc) =>
            if sB' == sByte && sSh1 == sSh && sSh2 == sSh && sSh3 == sSh && sTmp' == sTmp &&
                fnEntry ≤ donePc.toNat && fnEntry ≤ backPc.toNat &&
                backPc.toNat - fnEntry == hdr then
              let loopDoneOff := donePc.toNat - fnEntry
              let overflowOk : Bool :=
                if hdr + 10 == failOff then true
                else match slice[hdr + 10]? with
                  | some (.jmp ovPc) => fnEntry ≤ ovPc.toNat && ovPc.toNat - fnEntry == failOff
                  | _ => false
              if loopDoneOff < slice.size && overflowOk then
                let (signExt, doneOff) :=
                  match matchSleb128Tail? fnEntry slice loopDoneOff sAcc sSh sByte sLo sTmp with
                  | some dOff =>
                    match validateLeb128Desc ns liveIn {
                      sPtr, sEnd, sAcc, sSh, sByte, sLo, sTmp, maxShift, ptrCmpGe,
                      isRotated := false, signExt := true,
                      headerOff := hdr, contOff := hdr + 7, doneOff := dOff, failOff := failOff
                    } with
                    | some _ => (true, dOff)
                    | none => (false, loopDoneOff)
                  | none => (false, loopDoneOff)
                validateLeb128Desc ns liveIn {
                  sPtr, sEnd, sAcc, sSh, sByte, sLo, sTmp, maxShift, ptrCmpGe,
                  isRotated := false, signExt := signExt,
                  headerOff := hdr, contOff := hdr + 7, doneOff := doneOff, failOff := failOff
                }
              else none
            else none
          | _, _, _, _ => none

/-- Try matching a rotated (do-while / `IrPrepass`) LEB128 loop at offset `hdr`:
```
[hdr+0..hdr+4] LEB128 core
[hdr+5] jtst sByte 128 contPc
-- fallthrough [hdr+6] is loopDoneOff
...
[cont+0] addI sSh sSh 7 0xffffffffffffffff
[cont+1] cmpI 2 sTmp sSh maxShift 0
[cont+2] jeqI sTmp 0 failPc
[cont+3] jeq/juge sPtr sEnd failPc
[cont+4] jmp hdrPc
``` -/
def matchLeb128RotAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (hdr : Nat) : Option Leb128KernelDesc :=
  let fnEntry := fn.entry.toNat
  let ns := fn.numSlots.toNat
  match matchLeb128Core? slice hdr with
  | none => none
  | some (sPtr, sAcc, sSh, sByte, sLo) =>
    match slice[hdr + 5]? with
    | some (.jtst sB' 0x80 contPc) =>
      if sB' == sByte && fnEntry ≤ contPc.toNat then
        let contOff := contPc.toNat - fnEntry
        let loopDoneOff := hdr + 6
        if contOff < slice.size && loopDoneOff < slice.size then
          match slice[contOff]?, slice[contOff + 1]?, slice[contOff + 2]?,
                slice[contOff + 3]?, slice[contOff + 4]? with
          | some (.addI sSh1 sSh2 7 0xffffffffffffffff),
            some (.cmpI 2 sTmp sSh3 maxShift 0),
            some (.jeqI sTmp' 0 failPc0),
            some insEnd,
            some (.jmp backPc) =>
            match matchPtrEndBranch? fnEntry slice.size insEnd with
            | none => none
            | some (sPtr', sEnd, ptrCmpGe, failOff) =>
              if sSh1 == sSh && sSh2 == sSh && sSh3 == sSh && sTmp' == sTmp &&
                  sPtr' == sPtr &&
                  fnEntry ≤ failPc0.toNat && failPc0.toNat - fnEntry == failOff &&
                  fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr then
                let (signExt, doneOff) :=
                  match matchSleb128Tail? fnEntry slice loopDoneOff sAcc sSh sByte sLo sTmp with
                  | some dOff =>
                    match validateLeb128Desc ns liveIn {
                      sPtr, sEnd, sAcc, sSh, sByte, sLo, sTmp, maxShift, ptrCmpGe,
                      isRotated := true, signExt := true,
                      headerOff := hdr, contOff := contOff, doneOff := dOff, failOff := failOff
                    } with
                    | some _ => (true, dOff)
                    | none => (false, loopDoneOff)
                  | none => (false, loopDoneOff)
                validateLeb128Desc ns liveIn {
                  sPtr, sEnd, sAcc, sSh, sByte, sLo, sTmp, maxShift, ptrCmpGe,
                  isRotated := true, signExt := signExt,
                  headerOff := hdr, contOff := contOff, doneOff := doneOff, failOff := failOff
                }
              else none
          | _, _, _, _, _ => none
        else none
      else none
    | _ => none

/-- Decidable recognizer & validator for a candidate LEB128 varint loop at offset `hdr` inside `fn`
(supports both unrotated top-tested loops and rotated do-while loops). -/
def checkLeb128KernelAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option Leb128KernelDesc :=
  let _ := fns
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    match matchLeb128UnrotAt fn slice liveIn hdr with
    | some d => some d
    | none => matchLeb128RotAt fn slice liveIn hdr

/-- Fast linear filter checking whether an instruction is a 64-bit dynamic shift (`shlM`). -/
@[inline] def isLeb128TriggerInstr : Instr → Bool
  | .shlM _ _ _ 64 0xffffffffffffffff => true
  | _ => false

/-- Discover and validate all generic LEB128 kernels in function `fn`. -/
def recognizeFnLeb128Kernels (P : Prog) (fn : FnInfo) : Array Leb128KernelDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isLeb128TriggerInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array Leb128KernelDesc := #[]
        for hdr in [:slice.size] do
          match checkLeb128KernelAt P.fns fn slice liveIn hdr with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc

/-- Discover and validate all generic LEB128 kernels across program `P`. -/
def recognizeProgLeb128Kernels (P : Prog) : Array (Nat × Leb128KernelDesc) :=
  Id.run do
    let mut acc : Array (Nat × Leb128KernelDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      for d in recognizeFnLeb128Kernels P fn do
        acc := acc.push (fnIdx, d)
    return acc

/-! ## 5. Side-Table Liveness & Validation Helpers (Wave-2 `Pack64` Interface) -/

/-- Check that every frame slot read by `execLeb128KernelHi` is live in `row`. -/
def leb128DescSlotsLive (row : Array Bool) (d : Leb128KernelDesc) : Bool :=
  row.getD d.sPtr.toNat false &&
  row.getD d.sEnd.toNat false &&
  row.getD d.sAcc.toNat false &&
  row.getD d.sSh.toNat false

/-- Validate an array of `(fnIdx, Leb128KernelDesc)` side-table entries against `P`. -/
def checkLeb128SideTable (P : Prog) (entries : Array (Nat × Leb128KernelDesc)) : Bool :=
  allBelow entries.size fun i =>
    let (fnIdx, d) := entries.getD i (0, default)
    match P.fns[fnIdx]? with
    | none => false
    | some fn =>
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn &&
        checkLeb128KernelAt P.fns fn slice liveIn d.headerOff == some d &&
        leb128DescSlotsLive (liveIn.getD d.headerOff #[]) d

end

/-! ## 6. Pure Algebraic & Bit-Level Decoder Lemmas -/

/-- `UInt64` shift-left with `sh % 64` equals `<<< sh` (matches `shlM _ _ _ 64 0xffff..`). -/
public theorem u64_shl_mod64 (x sh : UInt64) : x <<< (sh % 64) = x <<< sh := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_mod]
  change (x.toNat <<< (sh.toNat % 64 % 64)) % 2 ^ 64 = (x.toNat <<< (sh.toNat % 64)) % 2 ^ 64
  rw [Nat.mod_mod]

/-- Masking a `UInt8.toUInt64` by `0xff` is identity (matches `ld1 _ _ 0xff`). -/
public theorem u8_toUInt64_and_ff (b : UInt8) : b.toUInt64 &&& 0xff = b.toUInt64 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
  change b.toNat &&& (2 ^ 8 - 1) = b.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt b.toNat_lt]

/-- Bit-test `(b.toUInt64 &&& mask.toUInt64) == 0` agrees with `(b &&& mask) == 0`. -/
public theorem u8_and_eq_zero_iff_u64 (b mask : UInt8) :
    ((b.toUInt64 &&& mask.toUInt64) == 0) = ((b &&& mask) == 0) := by
  have h1 : (b.toUInt64 &&& mask.toUInt64).toNat = (b &&& mask).toNat := by
    rw [UInt64.toNat_and, UInt8.toNat_and, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  by_cases hz : (b &&& mask).toNat = 0
  · have hA : b.toUInt64 &&& mask.toUInt64 = 0 := UInt64.toNat.inj (by rw [h1, hz]; rfl)
    have hB : b &&& mask = 0 := UInt8.toNat.inj hz
    simp [hA, hB]
  · have hA : b.toUInt64 &&& mask.toUInt64 ≠ 0 := fun h => hz (by rw [← h1, h]; rfl)
    have hB : b &&& mask ≠ 0 := fun h => hz (by rw [h]; rfl)
    simp [beq_false_of_ne hA, beq_false_of_ne hB]

/-- ZigZag round-trip identity: `decodeZigZag64 (encodeZigZag64 s) = s` for every `s : UInt64`. -/
public theorem decodeZigZag64_encode (s : UInt64) : decodeZigZag64 (encodeZigZag64 s) = s := by
  unfold decodeZigZag64 encodeZigZag64
  apply UInt64.toNat.inj
  have h1 : (s >>> 63).toNat = 0 ∨ (s >>> 63).toNat = 1 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
    have := s.toNat_lt; omega
  have hshl1 : (s <<< 1).toNat = (s.toNat * 2) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftLeft_eq]
  rcases h1 with hz | ho
  · have hshr0 : s >>> 63 = 0 := UInt64.toNat.inj hz
    have hlt63 : s.toNat < 2 ^ 63 := by
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow] at hz; omega
    have hmul : (s <<< 1).toNat = s.toNat * 2 := by rw [hshl1, Nat.mod_eq_of_lt (by omega)]
    have hand0 : (s <<< 1 &&& 1 : UInt64) = 0 := by
      apply UInt64.toNat.inj; rw [UInt64.toNat_and, hmul]
      change (s.toNat * 2) &&& (2 ^ 1 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    simp only [hshr0, show (0 : UInt64) - 0 = 0 from rfl,
      show ∀ x : UInt64, x ^^^ 0 = x from fun x => UInt64.toNat.inj (by simp),
      hand0]
    rw [UInt64.toNat_shiftRight, hmul, show (1 : UInt64).toNat % 64 = 1 by decide,
      Nat.shiftRight_eq_div_pow]; omega
  · have hshr1 : s >>> 63 = 1 := UInt64.toNat.inj ho
    have hge63 : 2 ^ 63 ≤ s.toNat := by
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow] at ho; omega
    have hsLt := s.toNat_lt
    have hmul : (s <<< 1).toNat = s.toNat * 2 - 2 ^ 64 := by
      rw [hshl1]
      have hsplit : s.toNat * 2 = (s.toNat * 2 - 2 ^ 64) + 2 ^ 64 := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hxorAll : ∀ x : UInt64, (x ^^^ 0xffffffffffffffff).toNat = 2 ^ 64 - 1 - x.toNat := by
      intro x
      apply Nat.eq_of_testBit_eq; intro i
      rw [UInt64.toNat_xor]
      by_cases hi : i < 64
      · rw [Nat.testBit_xor]
        have hall : (0xffffffffffffffff : UInt64).toNat.testBit i = true := by
          change (2 ^ 64 - 1).testBit i = true; rw [Nat.testBit_two_pow_sub_one]; simp [hi]
        rw [hall, Bool.xor_true]
        have hsub : (2 ^ 64 - 1 - x.toNat).testBit i = !(x.toNat.testBit i) := by
          have := Nat.testBit_two_pow_sub_succ (n := 64) (x := x.toNat) x.toNat_lt i
          simpa [hi] using this
        exact hsub.symm
      · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (x ^^^ 0xffffffffffffffff).toNat_lt
          (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ i)))
        have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
          (by omega : 2 ^ 64 - 1 - x.toNat < 2 ^ 64)
          (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ i)))
        rw [← UInt64.toNat_xor, h1, h2]
    have hsub1 : (0 : UInt64) - 1 = 0xffffffffffffffff := by decide
    rw [hshr1, hsub1]
    have huNat : (s <<< 1 ^^^ 0xffffffffffffffff).toNat = 2 ^ 64 - 1 - (s.toNat * 2 - 2 ^ 64) := by
      rw [hxorAll, hmul]
    have hand1 : ((s <<< 1 ^^^ 0xffffffffffffffff) &&& 1 : UInt64) = 1 := by
      apply UInt64.toNat.inj; rw [UInt64.toNat_and, huNat]
      change (2 ^ 64 - 1 - (s.toNat * 2 - 2 ^ 64)) &&& (2 ^ 1 - 1) = 1
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hand1, hsub1, hxorAll, UInt64.toNat_shiftRight, huNat,
      show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftRight_eq_div_pow]
    omega

/-- 1-byte fast-path specification of `scanLeb128U64`: when `b0 < 0x80` (`(b0 &&& 0x80) == 0`),
`scanLeb128U64` terminates in `O(1)` without entering `scanLeb128Cont`. -/
public theorem scanLeb128U64_oneByte_fast {mem : ByteArray} {ptr endPtr acc sh maxShift : UInt64}
    {ptrCmpGe isRotated : Bool}
    (hmax : maxShift ≤ 70) (hsh : sh ≤ 0xfffffffffffffff8)
    (hnotEnd : isRotated = true ∨ leb128AtEnd ptrCmpGe ptr endPtr = false)
    (hptr : ptr.toNat < mem.size) (hb0 : ((mem[ptr.toNat]'hptr) &&& 0x80) = 0) :
    scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated =
      some {
        exit := .done
        ptr := ptr + 1
        acc := acc ||| (((mem[ptr.toNat]'hptr).toUInt64 &&& 0x7f) <<< sh)
        sh := sh
        lastByte := mem[ptr.toNat]'hptr
      } := by
  have hcond : (maxShift ≤ 70 && sh ≤ 0xfffffffffffffff8) = true := by simp [hmax, hsh]
  have hne : (!isRotated && leb128AtEnd ptrCmpGe ptr endPtr) = false := by
    cases hnotEnd with
    | inl hr => simp [hr]
    | inr he => simp [he]
  unfold scanLeb128U64
  simp only [hcond, hne, hptr, hb0, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, beq_self_eq_true]

/-- Fuel sufficiency: whenever `sh < maxShift ≤ 70`, `scanLeb128Cont` depends only on `rem`
being large enough (`maxShift.toNat ≤ sh.toNat + 7 * rem`), so `rem = 10` never exhausts fuel. -/
public theorem scanLeb128Cont_fuel_eq {mem : ByteArray} {ptr endPtr acc sh maxShift : UInt64}
    {ptrCmpGe : Bool} {rem1 rem2 : Nat}
    (hmax : maxShift ≤ 70) (hsh : sh < maxShift)
    (hf1 : maxShift.toNat ≤ sh.toNat + 7 * rem1)
    (hf2 : maxShift.toNat ≤ sh.toNat + 7 * rem2) :
    scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe rem1 =
      scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe rem2 := by
  have hmaxN : maxShift.toNat ≤ 70 := hmax
  induction rem1 generalizing rem2 ptr acc sh with
  | zero =>
    have hshN : sh.toNat < maxShift.toNat := hsh
    omega
  | succ r1 ih =>
    have hshN : sh.toNat < maxShift.toNat := hsh
    cases rem2 with
    | zero => omega
    | succ r2 =>
      unfold scanLeb128Cont
      split
      · rfl
      · split
        · dsimp only
          split
          · rfl
          · split
            · rename_i hlt
              have hadd : (sh + 7).toNat = sh.toNat + 7 := by
                rw [UInt64.toNat_add, show (7 : UInt64).toNat = 7 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              exact ih hlt (by rw [hadd]; omega) (by rw [hadd]; omega)
            · rfl
        · rfl

/-- Single-step unfolding of `scanLeb128Cont` for `rem + 1`. -/
public theorem scanLeb128Cont_succ (mem : ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe : Bool) (rem : Nat) :
    scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe (rem + 1) =
      if leb128AtEnd ptrCmpGe ptr endPtr then
        some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := 0 }
      else if h : ptr.toNat < mem.size then
        let b := mem[ptr.toNat]'h
        let ptr' := ptr + 1
        let acc' := acc ||| ((b.toUInt64 &&& 0x7f) <<< sh)
        if (b &&& 0x80) == 0 then
          some { exit := .done, ptr := ptr', acc := acc', sh := sh, lastByte := b }
        else
          let sh' := sh + 7
          if sh' < maxShift then
            scanLeb128Cont mem ptr' endPtr acc' sh' maxShift ptrCmpGe rem
          else
            some { exit := .fail, ptr := ptr', acc := acc', sh := sh', lastByte := b }
      else none := rfl

end LeanQbe.T.FastInterp
