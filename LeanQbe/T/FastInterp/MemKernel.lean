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
# Generic Verified `MemKernel` Standard Library Loop Recognizer (`LeanQbe.T.FastInterp.MemKernel`)
Standalone M1-clean specification, fast pure-Lean `ByteArray` execution (`ByteArray.copySlice`
for `memzero`/`memcpy` and zero-bounds-check `st1`/`st4`/`st8` loops for non-zero `memset`),
and pure symbolic loop recognizer/validator for generic counted memory loops:
- `memzero8` / `memset8` (`u64` store loops)
- `memzero4` / `memset4` (`u32` store loops)
- `memzero1` / `memset1` (`u8` store loops)
- `memcpy8` / `memcpy4` / `memcpy1` (non-overlapping indexed copy loops via `ByteArray.copySlice`)
With `O(1)` runtime guards (index wrap, bounds, and non-overlap for `memcpy`), falling through
safely (`none`) to standard bytecode execution if any guard fails.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false

@[expose] public section

/-! ## 1. Kernel Descriptor & Classification -/
/-- Element byte width supported by `MemKernel` (`1`, `4`, or `8` bytes). -/
inductive MemWidth where
  | w1
  | w4
  | w8
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Byte width (`1`, `4`, or `8`). -/
@[inline] def MemWidth.bytes : MemWidth → Nat
  | .w1 => 1
  | .w4 => 4
  | .w8 => 8
/-- Log2 shift amount (`0`, `2`, or `3`) for scaling an element index to bytes. -/
@[inline] def MemWidth.shift : MemWidth → UInt8
  | .w1 => 0
  | .w4 => 2
  | .w8 => 3
/-- Canonical load/value bitmask for a `MemWidth`. -/
@[inline] def MemWidth.loadMask : MemWidth → UInt64
  | .w1 => 0xff
  | .w4 => 0xffffffff
  | .w8 => 0xffffffffffffffff
/-- Fill value source for `memset` / `memzero`. -/
inductive MemValSrc where
  | const (val : UInt64)
  | slot (sVal : Slot)
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Indexed memory address descriptor:
`addr(idx) = base + (((off + idx) &&& offMask) <<< w.shift) + disp`,
where `off = 0` when `sOff? = none` and `offMask = 0xffffffff` if `off32` else `2^64 - 1`. -/
structure MemAddrSpec where
  sBase : Slot
  sOff? : Option Slot := none
  off32 : Bool := false
  disp : UInt64 := 0
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Loop upper-bound operand: either an invariant frame slot or an immediate constant. -/
inductive MemLim where
  | slot (sLim : Slot)
  | imm (val : UInt64)
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Operation performed by each iteration of a `MemKernel` loop. -/
inductive MemKernelOp where
  | memset (val : MemValSrc)
  | memcpy (src : MemAddrSpec)
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Canonical 9-way classification of recognized memory kernels. -/
inductive MemKernelKind where
  | memzero1 | memset1 | memcpy1
  | memzero4 | memset4 | memcpy4
  | memzero8 | memset8 | memcpy8
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Verified counted memory-loop descriptor for a function `fn`.
- Unrotated (`isRotated = false`): from `fnEntry + headerOff`, while `sIdx < lim` (or `≤` if
  `inclusive`), performs uniform fill (`memset`) or copy (`memcpy`), incrementing `sIdx` (and
  `sDstIdx` if `some`) by `1` each iteration (masked to 32-bit if `idx32`), then exits to
  `fnEntry + exitOff`.
- Rotated (`isRotated = true`): executes `1` iteration at `i0`, increments `sIdx` (and `sDstIdx`),
  and repeats while `sIdx < lim` (or `≤` if `inclusive`), exiting to `fnEntry + exitOff` (and
  optionally applying `constFixup?` for a constant written inside the body that is live on exit). -/
structure MemKernelDesc where
  width : MemWidth
  op : MemKernelOp
  dst : MemAddrSpec
  sIdx : Slot
  sDstIdx? : Option Slot := none
  lim : MemLim
  inclusive : Bool := false
  idx32 : Bool := false
  constFixup? : Option (Slot × UInt64) := none
  headerOff : Nat
  bodyOff : Nat
  exitOff : Nat
  isRotated : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Classify a `MemKernelDesc` into one of the 9 standard kernel kinds. -/
@[inline] def MemKernelDesc.kind (d : MemKernelDesc) : MemKernelKind :=
  match d.width, d.op with
  | .w1, .memset (.const 0) => .memzero1
  | .w1, .memset _ => .memset1
  | .w1, .memcpy _ => .memcpy1
  | .w4, .memset (.const 0) => .memzero4
  | .w4, .memset _ => .memset4
  | .w4, .memcpy _ => .memcpy4
  | .w8, .memset (.const 0) => .memzero8
  | .w8, .memset _ => .memset8
  | .w8, .memcpy _ => .memcpy8
/-- Resolve the 64-bit byte address of `spec` at element index `idx` and width `w`. -/
@[inline] def evalMemAddr (w : MemWidth) (spec : MemAddrSpec)
    (base off idx : UInt64) : UInt64 :=
  let elemIdx : UInt64 := match spec.sOff? with
    | none => idx
    | some _ => if spec.off32 then (off + idx) &&& 0xffffffff else off + idx
  base + (elemIdx <<< w.shift.toUInt64) + spec.disp
/-- Single index step matching `addI i i 1 mask`. -/
@[inline] def stepMemIdx (idx32 : Bool) (i : UInt64) : UInt64 :=
  if idx32 then (i + 1) &&& 0xffffffff else i + 1

/-! ## 2. Pre-Allocated Zero Buffer & Pure-Lean `ByteArray` Kernels -/
/-- Pre-allocated 16 KiB constant zero `ByteArray` for in-place `ByteArray.copySlice` zero-fills
(`RC = 1` C `memcpy`, zero per-call allocation). -/
def memZeros : ByteArray :=
  Frame.doubleZeros (Frame.doubleZeros (Frame.doubleZeros Frame.regsZeros))

end

private theorem copySlice_self_sz (acc : ByteArray) (len : Nat) (hlen : len ≤ acc.size) :
    (acc.copySlice 0 acc acc.size len false).size = acc.size + len := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
  change min acc.size acc.size - 0 + (min (0 + len) acc.size - 0) +
    (min acc.size acc.size - (acc.size + min len (acc.size - 0))) = acc.size + len; omega
private theorem copySlice_self_zero_aux (acc : ByteArray) (len : Nat) (hlen : len ≤ acc.size)
    (hz : ∀ j (hj : j < acc.size), acc[j] = 0) :
    ∀ i (hi : i < (acc.copySlice 0 acc acc.size len false).size),
      (acc.copySlice 0 acc acc.size len false)[i] = 0 := by
  intro i hi
  have heq : acc.copySlice 0 acc acc.size len false =
      acc ++ acc.extract 0 len ++
        acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size := by
    simpa [ByteArray.extract_zero_size, Nat.zero_add] using
      (ByteArray.copySlice_eq_append (src := acc) (srcOff := 0) (dest := acc)
        (destOff := acc.size) (len := len) (exact := false))
  have hsz3 : (acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size).size = 0 := by
    rw [ByteArray.size_extract]; change min acc.size acc.size - _ = 0; omega
  have hsz12 : (acc ++ acc.extract 0 len).size = acc.size + len := by
    rw [ByteArray.size_append, ByteArray.size_extract]; omega
  have hi' : i < (acc ++ acc.extract 0 len ++
      acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size).size := by rwa [← heq]
  have hi12 : i < (acc ++ acc.extract 0 len).size := by rw [ByteArray.size_append] at hi'; omega
  simp only [heq]; rw [ByteArray.getElem_append_left hi12]
  by_cases hi1 : i < acc.size
  · rw [ByteArray.getElem_append_left hi1]; exact hz i hi1
  · rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract]; exact hz _ (by omega)
private theorem doubleZeros_spec_aux {a : ByteArray} {k : Nat}
    (hs : a.size = k) (hz : ∀ i (hi : i < a.size), a[i] = 0) :
    (Frame.doubleZeros a).size = 2 * k ∧
    ∀ i (hi : i < (Frame.doubleZeros a).size), (Frame.doubleZeros a)[i] = 0 := by
  unfold Frame.doubleZeros
  refine ⟨by rw [copySlice_self_sz a a.size (Nat.le_refl _)]; omega,
    copySlice_self_zero_aux a a.size (Nat.le_refl _) hz⟩
/-- Specification of `memZeros`: exact size `16384` and every byte is `0`. -/
public theorem memZeros_spec :
    memZeros.size = 16384 ∧ ∀ i (hi : i < memZeros.size), memZeros[i] = 0 := by
  unfold memZeros Frame.regsZeros
  have h1 := doubleZeros_spec_aux (a := Frame.regsZeros64) rfl (by decide)
  have h2 := doubleZeros_spec_aux h1.1 h1.2; have h3 := doubleZeros_spec_aux h2.1 h2.2
  have h4 := doubleZeros_spec_aux h3.1 h3.2; have h5 := doubleZeros_spec_aux h4.1 h4.2
  have h6 := doubleZeros_spec_aux h5.1 h5.2; have h7 := doubleZeros_spec_aux h6.1 h6.2
  exact doubleZeros_spec_aux h7.1 h7.2
public theorem memZeros_size : memZeros.size = 16384 := memZeros_spec.1

@[expose] public section
/-- Zero-fill `[off, off + len)` inside `mem` in place using 16 KiB `ByteArray.copySlice`
chunks (`RC = 1` C `memcpy`). -/
def memZeroSlice (mem : ByteArray) (off len : Nat) : ByteArray :=
  if len == 0 then mem
  else if len ≤ memZeros.size then memZeros.copySlice 0 mem off len false
  else memZeroSlice (memZeros.copySlice 0 mem off memZeros.size false)
    (off + memZeros.size) (len - memZeros.size)
termination_by len
decreasing_by have hsz : memZeros.size = 16384 := memZeros_size; omega
/-- Uniform width-parameterized single-element store matching `st1`/`st4`/`st8`. -/
def storeWidthBA (w : MemWidth) (mem : ByteArray) (off : USize) (val : UInt64)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) : ByteArray :=
  match w with
  | .w1 => st1 mem off val (by simp only [MemWidth.bytes] at h; omega)
  | .w4 => st4 mem off val (by simp only [MemWidth.bytes] at h; omega) hsz
  | .w8 => st8 mem off val (by simp only [MemWidth.bytes] at h; omega) hsz
/-- Uniform width-parameterized single-element load matching `ld1`/`ld4`/`ld8`. -/
def loadWidthBA (w : MemWidth) (mem : ByteArray) (off : USize)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) : UInt64 :=
  match w with
  | .w1 => ld1 mem off (by simp only [MemWidth.bytes] at h; omega)
  | .w4 => ld4 mem off (by simp only [MemWidth.bytes] at h; omega) hsz
  | .w8 => ld8 mem off (by simp only [MemWidth.bytes] at h; omega) hsz
public theorem storeWidthBA_size (w : MemWidth) (mem : ByteArray) (off : USize) (val : UInt64)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) :
    (storeWidthBA w mem off val h hsz).size = mem.size := by
  cases w with
  | w1 => exact Array.size_uset _
  | w4 => unfold storeWidthBA st4; exact ByteArray.size_usetUInt32LE ..
  | w8 => unfold storeWidthBA st8; exact ByteArray.size_usetUInt64LE ..
public theorem mem_width_add_step (w : MemWidth) (off : USize) (bound : Nat)
    (hsz : bound < USize.size) (hfit : off.toNat + w.bytes ≤ bound) :
    (off + w.bytes.toUSize).toNat = off.toNat + w.bytes := by
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hw : w.bytes ≤ 8 := by cases w <;> decide
  have hsz2 : bound < 2 ^ System.Platform.numBits := hsz
  have hstep : w.bytes.toUSize.toNat = w.bytes := by
    change w.bytes % USize.size = w.bytes; exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, hstep, Nat.mod_eq_of_lt (by omega)]

public theorem u64_toUSize_toNat_of_lt {x : UInt64} {bound : Nat}
    (hsz : bound < USize.size) (hle : x.toNat ≤ bound) : x.toUSize.toNat = x.toNat := by
  have hsz2 : bound < 2 ^ System.Platform.numBits := hsz
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]

/-- Zero-bounds-check tail-recursive `memset` loop over `ByteArray` for widths `1`, `4`, `8`. -/
@[specialize 1]
def memsetLoopCore (w : MemWidth) (val : UInt64) (off : USize) (rem : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : off.toNat + rem * w.bytes ≤ mem.size) : ByteArray :=
  match rem with
  | 0 => mem
  | rem' + 1 =>
    have hmul : (rem' + 1) * w.bytes = rem' * w.bytes + w.bytes := Nat.succ_mul rem' w.bytes
    let mem' := storeWidthBA w mem off val (by omega) hsz
    have hmem' : mem'.size = mem.size := storeWidthBA_size w mem off val (by omega) hsz
    have hadd : (off + w.bytes.toUSize).toNat = off.toNat + w.bytes :=
      mem_width_add_step w off mem.size hsz (by omega)
    memsetLoopCore w val (off + w.bytes.toUSize) rem' mem' (hmem' ▸ hsz)
      (by rw [hadd, hmem']; omega)
/-- Execute a verified contiguous `memset` of `n` elements of width `w` at `startAddr`:
dispatches zero fills (`val &&& w.loadMask == 0`) to `memZeroSlice` (`ByteArray.copySlice`),
and non-zero fills to zero-check `memsetLoopCore`. -/
@[inline] def runMemSet (w : MemWidth) (val startAddr : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : startAddr.toNat + n * w.bytes ≤ mem.size) : ByteArray :=
  if n == 0 then mem
  else if (val &&& w.loadMask) == 0 then memZeroSlice mem startAddr.toNat (n * w.bytes)
  else
    have hUsz : startAddr.toUSize.toNat = startAddr.toNat :=
      u64_toUSize_toNat_of_lt hsz (by omega)
    memsetLoopCore w val startAddr.toUSize n mem hsz (by rw [hUsz]; exact hfit)

/-- Pure-Lean zero-bounds-check `memcpy` loop (`n` elements of width `w`), linearly threading
`mem` (`m_rc == 1`, zero self-`copySlice` `lean_inc_ref` COW). -/
@[specialize 1]
def memcpyLoopCore (w : MemWidth) (dstOff srcOff : USize) (rem : Nat) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + rem * w.bytes ≤ mem.size) : ByteArray :=
  match rem with
  | 0 => mem
  | rem' + 1 =>
    have hmul : (rem' + 1) * w.bytes = rem' * w.bytes + w.bytes := Nat.succ_mul rem' w.bytes
    let v := loadWidthBA w mem srcOff (by omega) hsz
    let mem' := storeWidthBA w mem dstOff v (by omega) hsz
    have hmem' : mem'.size = mem.size := storeWidthBA_size w mem dstOff v (by omega) hsz
    have haddD : (dstOff + w.bytes.toUSize).toNat = dstOff.toNat + w.bytes :=
      mem_width_add_step w dstOff mem.size hsz (by omega)
    have haddS : (srcOff + w.bytes.toUSize).toNat = srcOff.toNat + w.bytes :=
      mem_width_add_step w srcOff mem.size hsz (by omega)
    memcpyLoopCore w (dstOff + w.bytes.toUSize) (srcOff + w.bytes.toUSize) rem' mem' (hmem' ▸ hsz)
      (by rw [haddD, hmem']; omega) (by rw [haddS, hmem']; omega)

/-- Execute a verified non-overlapping contiguous `memcpy` of `n` elements of width `w` from
`srcStart` to `dstStart` via pure-Lean `memcpyLoopCore` (`m_rc == 1`). -/
@[inline] def runMemCpy (w : MemWidth) (dstStart srcStart : UInt64) (n : Nat)
    (mem : ByteArray) : ByteArray :=
  let byteLen := n * w.bytes
  if byteLen == 0 || dstStart == srcStart then mem
  else if h : mem.size < USize.size ∧ dstStart.toNat + byteLen ≤ mem.size ∧
      srcStart.toNat + byteLen ≤ mem.size then
    have hdU : dstStart.toUSize.toNat = dstStart.toNat := u64_toUSize_toNat_of_lt h.1 (by omega)
    have hsU : srcStart.toUSize.toNat = srcStart.toNat := u64_toUSize_toNat_of_lt h.1 (by omega)
    memcpyLoopCore w dstStart.toUSize srcStart.toUSize n mem h.1
      (by rw [hdU]; exact h.2.1) (by rw [hsU]; exact h.2.2)
  else mem

/-! ## 3. `O(1)` Runtime Bounds / Wrap / Non-Overlap Guards & Execution -/
/-- Compute `(nU64, iEnd)` for a counted loop from `i0` up to `limVal`, returning `none` if
an `inclusive` or `idx32` bound could wrap around (falling through safely to bytecode). -/
@[inline] def computeTripCount? (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool) : Option (UInt64 × UInt64) :=
  let effLim? : Option UInt64 :=
    if idx32 then
      if inclusive then
        if limVal < 0xffffffff then some (limVal + 1) else none
      else
        if limVal ≤ 0xffffffff then some limVal else none
    else
      if inclusive then
        if limVal < 0xffffffffffffffff then some (limVal + 1) else none
      else
        some limVal
  match effLim? with
  | none => none
  | some effLim =>
    if isRotated then
      let canInc := if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff
      if canInc then
        let i1 := i0 + 1
        if i1 < effLim then
          some (effLim - i0, effLim)
        else
          some (1, i1)
      else
        none
    else
      if i0 < effLim then
        some (effLim - i0, effLim)
      else
        some (0, i0)
/-- `O(1)` wrap-free address-range check for `n > 0` elements starting at `idx0` with `MemAddrSpec`.
Returns `some startByteAddr` guaranteeing `startByteAddr.toNat + n * w.bytes ≤ sz.toNat` and
every element address `k < n` equals `startByteAddr + k * w.bytes` with zero wraparound. -/
@[inline] def checkAddrRangeU64 (sz : UInt64) (w : MemWidth) (idx0 nU64 base off disp : UInt64)
    (hasOff off32 : Bool) : Option UInt64 :=
  let e0End? : Option (UInt64 × UInt64) :=
    if hasOff then
      if off ≤ 0xffffffffffffffff - idx0 then
        let e0 := off + idx0
        if nU64 ≤ 0xffffffffffffffff - e0 then
          let eEnd := e0 + nU64
          if !off32 || eEnd ≤ 0x100000000 then some (e0, eEnd) else none
        else none
      else none
    else
      if nU64 ≤ 0xffffffffffffffff - idx0 then
        some (idx0, idx0 + nU64)
      else none
  match e0End? with
  | none => none
  | some (e0, eEnd) =>
    if base ≤ sz && disp ≤ sz - base then
      let baseDisp := base + disp
      let rem := sz - baseDisp
      if eEnd ≤ (rem >>> w.shift.toUInt64) then
        some (baseDisp + (e0 <<< w.shift.toUInt64))
      else none
    else none
/-- `O(1)` wrap check for optional dual destination index `o0` incremented `nU64` times. -/
@[inline] def checkDstIdxWrap (o0 nU64 : UInt64) (idx32 : Bool) : Bool :=
  if idx32 then
    o0 ≤ 0xffffffff && nU64 ≤ 0xffffffff - o0
  else
    nU64 ≤ 0xffffffffffffffff - o0
/-- `O(1)` non-overlap check for `memcpy` over `[dstStart, dstStart + byteLen)` and
`[srcStart, srcStart + byteLen)`. Accepts either strictly disjoint ranges or exact identity
(`dstStart == srcStart`). -/
@[inline] def checkNoOverlapU64 (dstStart srcStart byteLen : UInt64) : Bool :=
  dstStart == srcStart || dstStart + byteLen ≤ srcStart || srcStart + byteLen ≤ dstStart

end

private theorem u64_shr_width_toNat (x : UInt64) (w : MemWidth) :
    (x >>> w.shift.toUInt64).toNat = x.toNat / w.bytes := by
  cases w with
  | w1 =>
    rw [UInt64.toNat_shiftRight, show (MemWidth.w1.shift.toUInt64).toNat % 64 = 0 by decide]
    simp [MemWidth.bytes]
  | w4 =>
    rw [UInt64.toNat_shiftRight, show (MemWidth.w4.shift.toUInt64).toNat % 64 = 2 by decide]
    simp [Nat.shiftRight_eq_div_pow, MemWidth.bytes]
  | w8 =>
    rw [UInt64.toNat_shiftRight, show (MemWidth.w8.shift.toUInt64).toNat % 64 = 3 by decide]
    simp [Nat.shiftRight_eq_div_pow, MemWidth.bytes]
private theorem u64_shl_width_toNat (x : UInt64) (w : MemWidth) (hx : x.toNat * w.bytes < 2 ^ 64) :
    (x <<< w.shift.toUInt64).toNat = x.toNat * w.bytes := by
  cases w with
  | w1 =>
    rw [UInt64.toNat_shiftLeft, show (MemWidth.w1.shift.toUInt64).toNat % 64 = 0 by decide]
    simp [MemWidth.bytes]
  | w4 =>
    rw [UInt64.toNat_shiftLeft, show (MemWidth.w4.shift.toUInt64).toNat % 64 = 2 by decide]
    simp only [Nat.shiftLeft_eq, MemWidth.bytes] at hx ⊢; exact Nat.mod_eq_of_lt hx
  | w8 =>
    rw [UInt64.toNat_shiftLeft, show (MemWidth.w8.shift.toUInt64).toNat % 64 = 3 by decide]
    simp only [Nat.shiftLeft_eq, MemWidth.bytes] at hx ⊢; exact Nat.mod_eq_of_lt hx
private theorem checkAddrRangeU64_core {memSize : Nat} {w : MemWidth}
    {idx0 nU64 base off disp startAddr : UInt64} {hasOff off32 : Bool}
    (hsz : memSize < USize.size)
    (hok : checkAddrRangeU64 memSize.toUInt64 w idx0 nU64 base off disp hasOff off32 =
      some startAddr) :
    let e0 := if hasOff then off + idx0 else idx0
    (hasOff = true → e0.toNat = off.toNat + idx0.toNat ∧
      (off32 = true → (e0 + nU64).toNat ≤ 2 ^ 32)) ∧
    (e0 + nU64).toNat = e0.toNat + nU64.toNat ∧
    base.toNat + disp.toNat ≤ memSize ∧
    (base + disp).toNat = base.toNat + disp.toNat ∧
    (e0 + nU64).toNat * w.bytes ≤ memSize - (base.toNat + disp.toNat) ∧
    startAddr = (base + disp) + (e0 <<< w.shift.toUInt64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hmaxNat : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have h232Nat : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
  have hsubMax : ∀ a : UInt64, (0xffffffffffffffff - a).toNat = 2 ^ 64 - 1 - a.toNat := fun a => by
    have := a.toNat_lt
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hmaxNat]; omega), hmaxNat]
  have htail : ∀ (e0 : UInt64),
      nU64 ≤ 0xffffffffffffffff - e0 →
      (base ≤ memSize.toUInt64 && disp ≤ memSize.toUInt64 - base) = true →
      e0 + nU64 ≤ (memSize.toUInt64 - (base + disp)) >>> w.shift.toUInt64 →
      (base + disp) + (e0 <<< w.shift.toUInt64) = startAddr →
      (e0 + nU64).toNat = e0.toNat + nU64.toNat ∧ base.toNat + disp.toNat ≤ memSize ∧
      (base + disp).toNat = base.toNat + disp.toNat ∧
      (e0 + nU64).toNat * w.bytes ≤ memSize - (base.toNat + disp.toNat) ∧
      startAddr = (base + disp) + (e0 <<< w.shift.toUInt64) := fun e0 h2 h4 h5 h6 => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    have hle2 : nU64.toNat ≤ 2 ^ 64 - 1 - e0.toNat := by rw [← hsubMax]; exact h2
    have heEnd : (e0 + nU64).toNat = e0.toNat + nU64.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := e0.toNat_lt; omega)]
    have hbNat : base.toNat ≤ memSize := by rw [← hszNat]; exact h4.1
    have hsubB : (memSize.toUInt64 - base).toNat = memSize - base.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ h4.1, hszNat]
    have hdNat : disp.toNat ≤ memSize - base.toNat := by rw [← hsubB]; exact h4.2
    have hbdNat : (base + disp).toNat = base.toNat + disp.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hbdLe : base + disp ≤ memSize.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, hbdNat, hszNat]; omega
    have hremNat : (memSize.toUInt64 - (base + disp)).toNat =
        memSize - (base.toNat + disp.toNat) := by
      rw [UInt64.toNat_sub_of_le _ _ hbdLe, hszNat, hbdNat]
    have heEndLe : (e0 + nU64).toNat ≤ (memSize - (base.toNat + disp.toNat)) / w.bytes := by
      have : (e0 + nU64).toNat ≤ ((memSize.toUInt64 - (base + disp)) >>> w.shift.toUInt64).toNat :=
        h5
      rwa [u64_shr_width_toNat, hremNat] at this
    exact ⟨heEnd, by omega, hbdNat,
      Nat.le_trans (Nat.mul_le_mul_right w.bytes heEndLe) (Nat.div_mul_le_self _ w.bytes), h6.symm⟩
  unfold checkAddrRangeU64 at hok; dsimp only at hok
  cases hho : hasOff with
  | false =>
    simp only [hho, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h2 : nU64 ≤ 0xffffffffffffffff - idx0; rotate_left; simp [h2] at hok
    simp only [h2, ↓reduceIte] at hok
    by_cases h4 : (base ≤ memSize.toUInt64 && disp ≤ memSize.toUInt64 - base) = true
    rotate_left; simp [h4] at hok
    simp only [h4, ↓reduceIte] at hok
    by_cases h5 : idx0 + nU64 ≤ (memSize.toUInt64 - (base + disp)) >>> w.shift.toUInt64
    rotate_left; simp [h5] at hok
    simp only [h5, ↓reduceIte, Option.some.injEq] at hok
    exact ⟨(fun h => by cases h), htail idx0 h2 h4 h5 hok⟩
  | true =>
    simp only [hho, ↓reduceIte] at hok ⊢
    by_cases h1 : off ≤ 0xffffffffffffffff - idx0; rotate_left; simp [h1] at hok
    simp only [h1, ↓reduceIte] at hok
    by_cases h2 : nU64 ≤ 0xffffffffffffffff - (off + idx0); rotate_left; simp [h2] at hok
    simp only [h2, ↓reduceIte] at hok
    by_cases h3 : (!off32 || off + idx0 + nU64 ≤ 0x100000000) = true; rotate_left; simp [h3] at hok
    simp only [h3, ↓reduceIte] at hok
    by_cases h4 : (base ≤ memSize.toUInt64 && disp ≤ memSize.toUInt64 - base) = true
    rotate_left; simp [h4] at hok
    simp only [h4, ↓reduceIte] at hok
    by_cases h5 : off + idx0 + nU64 ≤ (memSize.toUInt64 - (base + disp)) >>> w.shift.toUInt64
    rotate_left; simp [h5] at hok
    simp only [h5, ↓reduceIte, Option.some.injEq] at hok
    have hle1 : off.toNat ≤ 2 ^ 64 - 1 - idx0.toNat := by rw [← hsubMax]; exact h1
    have he0 : (off + idx0).toNat = off.toNat + idx0.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := idx0.toNat_lt; omega)]
    exact ⟨fun _ => ⟨he0, fun ho32 => by
      rw [ho32] at h3; simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
      rw [← h232Nat]; exact h3⟩, htail (off + idx0) h2 h4 h5 hok⟩
/-- Proof helper converting `checkAddrRangeU64` to the exact `ByteArray` range bound. -/
public theorem checkAddrRangeU64_fit {memSize : Nat} {w : MemWidth}
    {idx0 nU64 base off disp startAddr : UInt64} {hasOff off32 : Bool}
    (hsz : memSize < USize.size)
    (hok : checkAddrRangeU64 memSize.toUInt64 w idx0 nU64 base off disp hasOff off32 =
      some startAddr) :
    startAddr.toNat + nU64.toNat * w.bytes ≤ memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  obtain ⟨_, heEnd, hbdLe, hbdNat, hmulE, rfl⟩ := checkAddrRangeU64_core hsz hok
  generalize (if hasOff then off + idx0 else idx0) = e0 at heEnd hmulE ⊢
  have he0Mul : e0.toNat * w.bytes ≤ memSize - (base.toNat + disp.toNat) :=
    Nat.le_trans (Nat.mul_le_mul_right w.bytes (by omega)) hmulE
  have hstartNat : ((base + disp) + (e0 <<< w.shift.toUInt64)).toNat =
      base.toNat + disp.toNat + e0.toNat * w.bytes := by
    rw [UInt64.toNat_add, hbdNat, u64_shl_width_toNat e0 w (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hstartNat]; have : (e0 + nU64).toNat * w.bytes = e0.toNat * w.bytes + nU64.toNat * w.bytes :=
    by rw [heEnd, Nat.add_mul]
  omega

@[expose] public section
/-- Execute a `MemKernelDesc` directly on a concrete flat `ByteArray` register frame `hi` and
linear memory `mem` (zero `List` allocation, matching `execLimbKernelHi`'s exact interface).
Returns `none` iff any required slot is out of bounds or any `O(1)` runtime guard fails
(causing safe fallthrough to bytecode); otherwise returns `some (hi', mem')`. -/
@[inline] def memReadSlot (hi : @& ByteArray) (hhi : hi.size < USize.size) (s : Slot) :
    Option UInt64 :=
  if hs : s.toNat * 8 + 7 < hi.size then some (Frame.get hi s hs hhi) else none

@[inline] def memReadOptSlot (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s? : Option Slot) : Option UInt64 :=
  match s? with | none => some 0 | some s => memReadSlot hi hhi s

@[inline] def memSlotOptOk (fix? : Option (Slot × UInt64)) (sz : Nat) : Bool :=
  match fix? with | none => true | some (sC, _) => decide (sC.toNat * 8 + 7 < sz)

@[inline] def memDstOptOk (s? : Option Slot) (sz : Nat) : Bool :=
  match s? with | none => true | some sO => decide (sO.toNat * 8 + 7 < sz)

@[inline] def memWriteSlotsHi (desc : MemKernelDesc) (hi : ByteArray)
    (hhi : hi.size < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size) (iEnd : UInt64)
    (dstIdx0 nU64 : UInt64) (hsDst : memDstOptOk desc.sDstIdx? hi.size = true)
    (hfix : memSlotOptOk desc.constFixup? hi.size = true) : ByteArray :=
  let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
  let p2 : { b : ByteArray // b.size = hi.size } := match hd : desc.sDstIdx? with
    | none => ⟨hi1, hsz1⟩
    | some sO =>
      have hsO : sO.toNat * 8 + 7 < hi1.size := by
        simpa [memDstOptOk, hd, hsz1, decide_eq_true_eq] using hsDst
      ⟨Frame.set hi1 sO (dstIdx0 + nU64) hsO (hsz1 ▸ hhi),
        (Frame.set_size hi1 sO (dstIdx0 + nU64) hsO (hsz1 ▸ hhi)).trans hsz1⟩
  match hcf : desc.constFixup? with
  | none => p2.val
  | some (sC, cVal) =>
    have hsC : sC.toNat * 8 + 7 < p2.val.size := by
      simpa [memSlotOptOk, hcf, p2.property, decide_eq_true_eq] using hfix
    Frame.set p2.val sC cVal hsC (by rw [p2.property]; exact hhi)

/-- Execute a `MemKernelDesc` directly on flat `ByteArray` frame `hi` and memory `mem`,
threading `hi` and `mem` linearly (`KernelLinOut Unit`, zero COW fallback clone). -/
@[noinline] def execMemKernelHi (desc : @& MemKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Unit :=
  if hmem : mem.size < USize.size then
    let limOpt : Option UInt64 := match desc.lim with
      | .imm v => some v
      | .slot s => memReadSlot hi hhi s
    if hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size then
      if hsDst : memDstOptOk desc.sDstIdx? hi.size then
        if hfix : memSlotOptOk desc.constFixup? hi.size then
          match limOpt, memReadSlot hi hhi desc.dst.sBase,
              memReadOptSlot hi hhi desc.dst.sOff? with
          | some limVal, some dstBase, some dstOff =>
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            match computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated with
            | none => .fallback hi mem
            | some (nU64, iEnd) =>
              if nU64 == 0 then .ok () hi mem
              else
                let sz : UInt64 := mem.size.toUInt64
                let dstIdx0? : Option UInt64 := match desc.sDstIdx? with
                  | none => some i0
                  | some sO =>
                    match memReadSlot hi hhi sO with
                    | none => none
                    | some o0 => if checkDstIdxWrap o0 nU64 desc.idx32 then some o0 else none
                match dstIdx0? with
                | none => .fallback hi mem
                | some dstIdx0 =>
                  match hdst : checkAddrRangeU64 sz desc.width dstIdx0 nU64 dstBase dstOff
                      desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 with
                  | none => .fallback hi mem
                  | some dstStart =>
                    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hdst
                    match desc.op with
                    | .memset valSrc =>
                      let valOpt := match valSrc with
                        | .const c => some c | .slot sV => memReadSlot hi hhi sV
                      match valOpt with
                      | none => .fallback hi mem
                      | some v =>
                        let mem' := runMemSet desc.width v dstStart nU64.toNat mem hmem hfitD
                        .ok () (memWriteSlotsHi desc hi hhi hsIdx iEnd dstIdx0 nU64 hsDst hfix)
                          mem'
                    | .memcpy src =>
                      match memReadSlot hi hhi src.sBase, memReadOptSlot hi hhi src.sOff? with
                      | some srcBase, some srcOff =>
                        match checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                            src.disp src.sOff?.isSome src.off32 with
                        | none => .fallback hi mem
                        | some srcStart =>
                          let byteLen := nU64 <<< desc.width.shift.toUInt64
                          if checkNoOverlapU64 dstStart srcStart byteLen then
                            let mem' := runMemCpy desc.width dstStart srcStart nU64.toNat mem
                            .ok ()
                              (memWriteSlotsHi desc hi hhi hsIdx iEnd dstIdx0 nU64 hsDst hfix) mem'
                          else .fallback hi mem
                      | _, _ => .fallback hi mem
          | _, _, _ => .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem mem_fallback_ite {α : Type} {P : Prop} [Decidable P]
    {hi mem hi' mem' : ByteArray} {t : P → KernelLinOut α}
    (h : (if hp : P then t hp else KernelLinOut.fallback hi mem) = .fallback hi' mem')
    (ht : ∀ hp, t hp = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  by_cases hp : P <;> simp only [hp, ↓reduceDIte] at h
  · exact ht hp h
  · cases h; exact ⟨rfl, rfl⟩

public theorem execMemKernelHi_fallback_eq {desc : MemKernelDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size}
    (h : execMemKernelHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execMemKernelHi at h; dsimp only at h
  refine mem_fallback_ite h fun _ h => mem_fallback_ite h fun _ h =>
    mem_fallback_ite h fun _ h => mem_fallback_ite h fun _ h => ?_
  split at h <;> try (cases h; exact ⟨rfl, rfl⟩)
  split at h; · cases h; exact ⟨rfl, rfl⟩
  split at h; · cases h
  split at h; · cases h; exact ⟨rfl, rfl⟩
  split at h; · cases h; exact ⟨rfl, rfl⟩
  split at h
  · split at h; · cases h; exact ⟨rfl, rfl⟩
    cases h
  · split at h <;> try (cases h; exact ⟨rfl, rfl⟩)
    split at h; · cases h; exact ⟨rfl, rfl⟩
    split at h <;> cases h; exact ⟨rfl, rfl⟩
/-- Execute a `MemKernelDesc` directly on an abstract frame `List UInt64` and `ByteArray`
(matching `execLimbKernelFrame`'s interface for testing and `AVM` wrappers). -/
@[inline] def execMemKernelFrame (desc : MemKernelDesc) (f : List UInt64) (mem : ByteArray) :
    Option (List UInt64 × ByteArray) :=
  if hmem : mem.size < USize.size then
    let i0 := AVM.frameGet f desc.sIdx
    let limVal := match desc.lim with
      | .imm v => v
      | .slot s => AVM.frameGet f s
    let dstBase := AVM.frameGet f desc.dst.sBase
    let dstOff := match desc.dst.sOff? with
      | none => 0
      | some s => AVM.frameGet f s
    match computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated with
    | none => none
    | some (nU64, iEnd) =>
      if nU64 == 0 then
        some (f, mem)
      else
        let sz : UInt64 := mem.size.toUInt64
        let dstIdxOk : Option (UInt64 × Option (Slot × UInt64)) :=
          match desc.sDstIdx? with
          | none => some (i0, none)
          | some sO =>
            let o0 := AVM.frameGet f sO
            if checkDstIdxWrap o0 nU64 desc.idx32 then some (o0, some (sO, o0 + nU64))
            else none
        match dstIdxOk with
        | none => none
        | some (dstIdx0, dstUpd?) =>
          match hdst : checkAddrRangeU64 sz desc.width dstIdx0 nU64 dstBase dstOff
              desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 with
          | none => none
          | some dstStart =>
            have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
              checkAddrRangeU64_fit hmem hdst
            let memOpt? : Option ByteArray :=
              match desc.op with
              | .memset valSrc =>
                let v := match valSrc with
                  | .const c => c
                  | .slot sV => AVM.frameGet f sV
                some (runMemSet desc.width v dstStart nU64.toNat mem hmem hfitD)
              | .memcpy src =>
                let srcBase := AVM.frameGet f src.sBase
                let srcOff := match src.sOff? with
                  | none => 0
                  | some s => AVM.frameGet f s
                match checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.sOff?.isSome src.off32 with
                | none => none
                | some srcStart =>
                  let byteLen := nU64 <<< desc.width.shift.toUInt64
                  if checkNoOverlapU64 dstStart srcStart byteLen then
                    some (runMemCpy desc.width dstStart srcStart nU64.toNat mem)
                  else none
            match memOpt? with
            | none => none
            | some mem' =>
              let f1 := AVM.frameSet f desc.sIdx iEnd
              let f2 := match dstUpd? with
                | none => f1
                | some (sO, oEnd) => AVM.frameSet f1 sO oEnd
              let f3 := match desc.constFixup? with
                | none => f2
                | some (sC, cVal) => AVM.frameSet f2 sC cVal
              some (f3, mem')
  else none

/-! ## 4. Symbolic Straight-Line Loop Recognizer & Decidable Validator -/
/-- Symbolic value tracked within a single straight-line loop body iteration. -/
inductive MemSymVal where
  | unk
  | init (s : Slot)
  | const (v : UInt64)
  | offIdx (idxSlot : Slot) (sOff? : Option Slot) (off32 : Bool)
  | byteOff (w : MemWidth) (idxSlot : Slot) (sOff? : Option Slot) (off32 : Bool)
  | ptrAddr (w : MemWidth) (idxSlot : Slot) (addr : MemAddrSpec)
  | loaded (w : MemWidth) (src : MemAddrSpec)
  | nextIdx (idxSlot : Slot) (idx32 : Bool)
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Symbolic state accumulated while walking a single straight-line loop iteration. -/
structure MemSymState where
  slots : Array MemSymVal
  written : Array Bool
  hasLoad : Bool
  stored : Bool
  storeWidth? : Option MemWidth
  dstIdx? : Option Slot
  dstAddr? : Option MemAddrSpec
  op? : Option MemKernelOp
  deriving DecidableEq, Repr, BEq
/-- Initial symbolic state at loop body entry (`slots[s] = .init s`, optional `hCmp` dirty). -/
def initMemSymState (ns : Nat) (hCmp? : Option Slot) : MemSymState :=
  let slots0 := Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)
  let written0 := Array.replicate ns false
  let (slots, written) := match hCmp? with
    | none => (slots0, written0)
    | some hc =>
      if hc.toNat < ns then
        (slots0.set! hc.toNat .unk, written0.set! hc.toNat true)
      else (slots0, written0)
  { slots := slots
    written := written
    hasLoad := false
    stored := false
    storeWidth? := none
    dstIdx? := none
    dstAddr? := none
    op? := none }
/-- Write symbolic value `v` to slot `d` and mark `d` as written. -/
def MemSymState.setSlot (st : MemSymState) (d : Slot) (v : MemSymVal) : Option MemSymState :=
  if d.toNat < st.slots.size && st.slots.size == st.written.size then
    some { st with
      slots := st.slots.set! d.toNat v
      written := st.written.set! d.toNat true }
  else none
/-- Resolve a slot's symbolic value as an indexed address for width `w`. -/
def resolveMemPtr? (w : MemWidth) (v : MemSymVal) : Option (Slot × MemAddrSpec) :=
  match w, v with
  | _, .ptrAddr w' idx addr =>
    if w' == w then some (idx, addr) else none
  | .w1, .offIdx idx (some base) false =>
    some (idx, { sBase := base, sOff? := none, off32 := false, disp := 0 })
  | _, _ => none
/-- Resolve `(baseSlot, idxSlot)` of an indexed load/store (`ld1x`/`st1x`/`ld4x`/`st4x`). -/
def resolveIndexedAddr? (st : MemSymState) (b i : Slot) (disp : UInt64) :
    Option (Slot × MemAddrSpec) :=
  match st.slots.getD b.toNat .unk, st.slots.getD i.toNat .unk with
  | .init base, .init idx =>
    some (idx, { sBase := base, sOff? := none, off32 := false, disp := disp })
  | .init base, .offIdx idx sOff? off32 =>
    some (idx, { sBase := base, sOff? := sOff?, off32 := off32, disp := disp })
  | _, _ => none
/-- Record a store of width `w` at `(dstIdx, dstAddr)` with value slot `vSlot`. -/
def stepMemStore (st : MemSymState) (w : MemWidth) (dstIdx : Slot) (dstAddr : MemAddrSpec)
    (vSlot : Slot) : Option MemSymState :=
  if st.stored then none
  else
    let op? : Option MemKernelOp :=
      match st.slots.getD vSlot.toNat .unk with
      | .const c => if !st.hasLoad then some (.memset (.const c)) else none
      | .init sV => if !st.hasLoad then some (.memset (.slot sV)) else none
      | .loaded w' src => if st.hasLoad && w' == w then some (.memcpy src) else none
      | _ => none
    match op? with
    | none => none
    | some op =>
      some { st with
        stored := true
        storeWidth? := some w
        dstIdx? := some dstIdx
        dstAddr? := some dstAddr
        op? := some op }
/-- Step one straight-line instruction inside a candidate `MemKernel` loop body.
Returns `none` if the instruction is unsupported or violates kernel invariants. -/
def stepMemSym (sIdx : Slot) (st : MemSymState) (ins : Instr) : Option MemSymState :=
  match ins with
  | .mov d a | .zext d a =>
    if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk)
    else none
  | .movI d imm =>
    st.setSlot d (.const imm)
  | .trunc d a mask =>
    match st.slots.getD a.toNat .unk with
    | .const c => st.setSlot d (.const (c &&& mask))
    | .loaded w src =>
      if mask == w.loadMask then st.setSlot d (.loaded w src) else none
    | _ => none
  | .shlI d a amt mask =>
    if mask == 0xffffffffffffffff then
      let w? : Option MemWidth :=
        if amt == 2 then some .w4 else if amt == 3 then some .w8 else none
      match w? with
      | none => none
      | some w =>
        match st.slots.getD a.toNat .unk with
        | .init idx => st.setSlot d (.byteOff w idx none false)
        | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
        | _ => none
    else none
  | .mulI d a imm mask =>
    if mask == 0xffffffffffffffff then
      let w? : Option MemWidth :=
        if imm == 4 then some .w4 else if imm == 8 then some .w8 else none
      match w? with
      | none => none
      | some w =>
        match st.slots.getD a.toNat .unk with
        | .init idx => st.setSlot d (.byteOff w idx none false)
        | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
        | _ => none
    else none
  | .addM d a b mask =>
    let va := st.slots.getD a.toNat .unk
    let vb := st.slots.getD b.toNat .unk
    if mask == 0xffffffffffffffff then
      match va, vb with
      | .init base, .byteOff w idx sOff? off32
      | .byteOff w idx sOff? off32, .init base =>
        st.setSlot d (.ptrAddr w idx { sBase := base, sOff? := sOff?, off32 := off32, disp := 0 })
      | .init sA, .init sB =>
        if sB == sIdx && sA != sIdx then
          st.setSlot d (.offIdx sIdx (some sA) false)
        else if sA == sIdx && sB != sIdx then
          st.setSlot d (.offIdx sIdx (some sB) false)
        else none
      | _, _ => none
    else if mask == 0xffffffff then
      match va, vb with
      | .init sA, .init sB =>
        if sB == sIdx && sA != sIdx then
          st.setSlot d (.offIdx sIdx (some sA) true)
        else if sA == sIdx && sB != sIdx then
          st.setSlot d (.offIdx sIdx (some sB) true)
        else none
      | _, _ => none
    else none
  | .addI d a imm mask =>
    if imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff) then
      match st.slots.getD a.toNat .unk with
      | .init idx => st.setSlot d (.nextIdx idx (mask == 0xffffffff))
      | _ => none
    else if mask == 0xffffffffffffffff then
      match st.slots.getD a.toNat .unk with
      | .ptrAddr w idx addr =>
        st.setSlot d (.ptrAddr w idx { addr with disp := addr.disp + imm })
      | _ => none
    else none
  | .ld1 d a mask =>
    if !st.stored && !st.hasLoad && mask == 0xff then
      match resolveMemPtr? .w1 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          let st1 := { st with hasLoad := true }
          st1.setSlot d (.loaded .w1 addr)
        else none
      | none => none
    else none
  | .ld4 d a mask =>
    if !st.stored && !st.hasLoad && mask == 0xffffffff then
      match resolveMemPtr? .w4 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          let st1 := { st with hasLoad := true }
          st1.setSlot d (.loaded .w4 addr)
        else none
      | none => none
    else none
  | .ld8 d a mask =>
    if !st.stored && !st.hasLoad && mask == 0xffffffffffffffff then
      match resolveMemPtr? .w8 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          let st1 := { st with hasLoad := true }
          st1.setSlot d (.loaded .w8 addr)
        else none
      | none => none
    else none
  | .ld1x d b i disp mask =>
    if !st.stored && !st.hasLoad && mask == 0xff then
      match resolveIndexedAddr? st b i disp with
      | some (idx, addr) =>
        if idx == sIdx then
          let st1 := { st with hasLoad := true }
          st1.setSlot d (.loaded .w1 addr)
        else none
      | none => none
    else none
  | .ld4x d b i disp mask =>
    if !st.stored && !st.hasLoad && mask == 0xffffffff then
      match resolveIndexedAddr? st b i disp with
      | some (idx, addr) =>
        if idx == sIdx then
          let st1 := { st with hasLoad := true }
          st1.setSlot d (.loaded .w4 addr)
        else none
      | none => none
    else none
  | .ld8d d b disp mask =>
    if !st.stored && !st.hasLoad && mask == 0xffffffffffffffff then
      match resolveMemPtr? .w8 (st.slots.getD b.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          let st1 := { st with hasLoad := true }
          st1.setSlot d (.loaded .w8 { addr with disp := addr.disp + disp })
        else none
      | none => none
    else none
  | .st1 v a =>
    match resolveMemPtr? .w1 (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepMemStore st .w1 idx addr v
    | none => none
  | .st4 v a =>
    match resolveMemPtr? .w4 (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepMemStore st .w4 idx addr v
    | none => none
  | .st8 v a =>
    match resolveMemPtr? .w8 (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepMemStore st .w8 idx addr v
    | none => none
  | .st1x v b i disp =>
    match resolveIndexedAddr? st b i disp with
    | some (idx, addr) => stepMemStore st .w1 idx addr v
    | none => none
  | .st4x v b i disp =>
    match resolveIndexedAddr? st b i disp with
    | some (idx, addr) => stepMemStore st .w4 idx addr v
    | none => none
  | .st8d v b disp =>
    match resolveMemPtr? .w8 (st.slots.getD b.toNat .unk) with
    | some (idx, addr) => stepMemStore st .w8 idx { addr with disp := addr.disp + disp } v
    | none => none
  | _ => none
/-- Walk a straight-line loop body starting at `cur` until either `.jmp stopOff`
(`stopAtExact = false`, unrotated) or `cur == stopOff` (`stopAtExact = true`, rotated). -/
def evalMemBody (fnEntry : Nat) (slice : Array Instr) (sIdx : Slot) (stopOff : Nat)
    (stopAtExact : Bool := false) : Nat → Nat → MemSymState → Option MemSymState
  | 0, _, _ => none
  | fuel + 1, cur, st =>
    if stopAtExact && cur == stopOff then some st
    else if stopAtExact && stopOff < cur then none
    else match slice[cur]? with
    | none => none
    | some (.jmp tgtPc) =>
      if !stopAtExact && fnEntry ≤ tgtPc.toNat && tgtPc.toNat - fnEntry == stopOff then
        some st
      else none
    | some ins =>
      match stepMemSym sIdx st ins with
      | none => none
      | some st' => evalMemBody fnEntry slice sIdx stopOff stopAtExact fuel (cur + 1) st'
/-- Decoded top-tested (unrotated) loop header candidate at `hdr`. -/
structure MemHeaderInfo where
  sIdx : Slot
  lim : MemLim
  inclusive : Bool
  hCmp? : Option Slot
  bodyOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq
/-- Recognize candidate top-tested loop headers at offset `hdr`.
Returns up to 2 candidates for `jult`/`juge` (handling both `i < lim` and `i ≤ lim`). -/
def matchMemHeaders? (fnEntry : Nat) (slice : Array Instr) (hdr : Nat) : List MemHeaderInfo :=
  match slice[hdr]? with
  | some (.jult a b tgtPc) =>
    if fnEntry ≤ tgtPc.toNat && a != b then
      let tOff := tgtPc.toNat - fnEntry
      let fallOff := hdr + 1
      if tOff < slice.size && fallOff < slice.size then
        let c1 := if tOff != hdr then
          [{ sIdx := a, lim := .slot b, inclusive := false, hCmp? := none,
             bodyOff := tOff, exitOff := fallOff : MemHeaderInfo }]
          else []
        let c2 := if fallOff != hdr then
          [{ sIdx := b, lim := .slot a, inclusive := true, hCmp? := none,
             bodyOff := fallOff, exitOff := tOff : MemHeaderInfo }]
          else []
        c1 ++ c2
      else []
    else []
  | some (.juge a b tgtPc) =>
    if fnEntry ≤ tgtPc.toNat && a != b then
      let tOff := tgtPc.toNat - fnEntry
      let fallOff := hdr + 1
      if tOff < slice.size && fallOff < slice.size then
        let c1 := if fallOff != hdr then
          [{ sIdx := a, lim := .slot b, inclusive := false, hCmp? := none,
             bodyOff := fallOff, exitOff := tOff : MemHeaderInfo }]
          else []
        let c2 := if tOff != hdr then
          [{ sIdx := b, lim := .slot a, inclusive := true, hCmp? := none,
             bodyOff := tOff, exitOff := fallOff : MemHeaderInfo }]
          else []
        c1 ++ c2
      else []
    else []
  | some (.cmp o hCmp sIdx sLim _) =>
    if (o == 2 || o == 3) && sIdx != sLim && hCmp != sIdx && hCmp != sLim then
      let incl := o == 3
      match slice[hdr + 1]? with
      | some (.jnz cSlot bodyPc) =>
        if cSlot == hCmp && fnEntry ≤ bodyPc.toNat then
          let bodyOff := bodyPc.toNat - fnEntry
          let exitOff := hdr + 2
          if bodyOff < slice.size && exitOff < slice.size && bodyOff != hdr then
            [{ sIdx := sIdx, lim := .slot sLim, inclusive := incl, hCmp? := some hCmp,
               bodyOff := bodyOff, exitOff := exitOff }]
          else []
        else []
      | some (.jeqI cSlot 0 exitPc) =>
        if cSlot == hCmp && fnEntry ≤ exitPc.toNat then
          let exitOff := exitPc.toNat - fnEntry
          let bodyOff := hdr + 2
          if bodyOff < slice.size && exitOff < slice.size && bodyOff != hdr then
            [{ sIdx := sIdx, lim := .slot sLim, inclusive := incl, hCmp? := some hCmp,
               bodyOff := bodyOff, exitOff := exitOff }]
          else []
        else []
      | _ => []
    else []
  | some (.cmpI o hCmp sIdx limVal _) =>
    if (o == 2 || o == 3) && hCmp != sIdx then
      let incl := o == 3
      match slice[hdr + 1]? with
      | some (.jnz cSlot bodyPc) =>
        if cSlot == hCmp && fnEntry ≤ bodyPc.toNat then
          let bodyOff := bodyPc.toNat - fnEntry
          let exitOff := hdr + 2
          if bodyOff < slice.size && exitOff < slice.size && bodyOff != hdr then
            [{ sIdx := sIdx, lim := .imm limVal, inclusive := incl, hCmp? := some hCmp,
               bodyOff := bodyOff, exitOff := exitOff }]
          else []
        else []
      | some (.jeqI cSlot 0 exitPc) =>
        if cSlot == hCmp && fnEntry ≤ exitPc.toNat then
          let exitOff := exitPc.toNat - fnEntry
          let bodyOff := hdr + 2
          if bodyOff < slice.size && exitOff < slice.size && bodyOff != hdr then
            [{ sIdx := sIdx, lim := .imm limVal, inclusive := incl, hCmp? := some hCmp,
               bodyOff := bodyOff, exitOff := exitOff }]
          else []
        else []
      | _ => []
    else []
  | _ => []
/-- Decoded bottom-tested (rotated / `do ... while`) loop latch descriptor. -/
structure MemRotLatchInfo where
  sIdx : Slot
  lim : MemLim
  inclusive : Bool
  hCmp? : Option Slot
  latchOff : Nat
  exitOff : Nat
  isIncJlt : Bool
  deriving DecidableEq, Repr, BEq
/-- Match a bottom-tested rotated latch at offset `latch` whose backedge targets `hdr`. -/
def matchMemRotLatch? (fnEntry : Nat) (slice : Array Instr) (hdr latch : Nat) :
    Option MemRotLatchInfo :=
  if hdr ≤ latch then
    match slice[latch]? with
    | some (.incjlt sIdx sLim backPc) =>
      if fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr &&
          sIdx != sLim && latch + 1 < slice.size then
        some { sIdx := sIdx, lim := .slot sLim, inclusive := false, hCmp? := none,
               latchOff := latch, exitOff := latch + 1, isIncJlt := true }
      else none
    | some (.jult sIdx sLim backPc) =>
      if fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr &&
          sIdx != sLim && latch + 1 < slice.size then
        some { sIdx := sIdx, lim := .slot sLim, inclusive := false, hCmp? := none,
               latchOff := latch, exitOff := latch + 1, isIncJlt := false }
      else none
    | some (.juge sLim sIdx backPc) =>
      if fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr &&
          sIdx != sLim && latch + 1 < slice.size then
        some { sIdx := sIdx, lim := .slot sLim, inclusive := true, hCmp? := none,
               latchOff := latch, exitOff := latch + 1, isIncJlt := false }
      else none
    | some (.cmp o hCmp sIdx sLim _) =>
      if (o == 2 || o == 3) && sIdx != sLim && hCmp != sIdx && hCmp != sLim &&
          latch + 2 < slice.size then
        match slice[latch + 1]? with
        | some (.jnz cSlot backPc) =>
          if cSlot == hCmp && fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr then
            some { sIdx := sIdx, lim := .slot sLim, inclusive := o == 3, hCmp? := some hCmp,
                   latchOff := latch, exitOff := latch + 2, isIncJlt := false }
          else none
        | _ => none
      else none
    | some (.cmpI o hCmp sIdx limVal _) =>
      if (o == 2 || o == 3) && hCmp != sIdx && latch + 2 < slice.size then
        match slice[latch + 1]? with
        | some (.jnz cSlot backPc) =>
          if cSlot == hCmp && fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr then
            some { sIdx := sIdx, lim := .imm limVal, inclusive := o == 3, hCmp? := some hCmp,
                   latchOff := latch, exitOff := latch + 2, isIncJlt := false }
          else none
        | _ => none
      else none
    | _ => none
  else none
/-- Search offsets `[cur .. slice.size)` for the first rotated latch targeting `hdr`. -/
def findMemRotLatchAux (fnEntry : Nat) (slice : Array Instr) (hdr : Nat) :
    Nat → Nat → Option MemRotLatchInfo
  | 0, _ => none
  | fuel + 1, cur =>
    match matchMemRotLatch? fnEntry slice hdr cur with
    | some linfo => some linfo
    | none => findMemRotLatchAux fnEntry slice hdr fuel (cur + 1)
/-- Check that every slot in `addr` is `< ns` and unwritten in `written`. -/
def memAddrInvariant (addr : MemAddrSpec) (written : Array Bool) (ns : Nat) : Bool :=
  addr.sBase.toNat < ns && !(written.getD addr.sBase.toNat false) &&
    match addr.sOff? with
    | none => true
    | some sO => sO.toNat < ns && !(written.getD sO.toNat false)
/-- Check that `lim`'s slot (if any) is `< ns` and unwritten in `written`. -/
def memLimInvariant (lim : MemLim) (written : Array Bool) (ns : Nat) : Bool :=
  match lim with
  | .imm _ => true
  | .slot sL => sL.toNat < ns && !(written.getD sL.toNat false)
/-- Check that `op`'s invariant slots (`sVal` or `src` base/off) are `< ns` and unwritten. -/
def memOpInvariant (op : MemKernelOp) (written : Array Bool) (ns : Nat) : Bool :=
  match op with
  | .memset (.const _) => true
  | .memset (.slot sV) => sV.toNat < ns && !(written.getD sV.toNat false)
  | .memcpy src => memAddrInvariant src written ns
/-- Find an optional single constant slot written inside a rotated body that is dead at `hdr`
and live at `exitOff` (e.g., CSE-hoisted `movI 6 0` across a do-while loop in LRAT). -/
def findConstFixup (ns : Nat) (st : MemSymState) (hdrLive exitLive : Array Bool)
    (sIdx : Slot) (sDstIdx? : Option Slot) : Option (Slot × UInt64) :=
  let rec go (v : Nat) : Option (Slot × UInt64) :=
    match v with
    | 0 => none
    | v' + 1 =>
      let isUpd := v' == sIdx.toNat ||
        (match sDstIdx? with | none => false | some sO => v' == sO.toNat)
      if st.written.getD v' false && !isUpd && exitLive.getD v' false &&
          !(hdrLive.getD v' false) then
        match st.slots.getD v' .unk with
        | .const c => some (UInt16.ofNat v', c)
        | _ => go v'
      else go v'
  go ns
/-- Validate symbolic end-of-body state `st` for either an unrotated or rotated memory loop. -/
def validateMemState (fn : FnInfo) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : MemSymState) : Option MemKernelDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || !st.stored then none
  else
    match st.storeWidth?, st.dstIdx?, st.dstAddr?, st.op? with
    | some w, some dstIdx, some dstAddr, some op =>
      let idx32? : Option Bool :=
        match st.slots.getD sIdx.toNat .unk with
        | .nextIdx si b32 => if si == sIdx then some b32 else none
        | _ => none
      match idx32? with
      | none => none
      | some idx32 =>
        let sDstIdxOpt? : Option (Option Slot) :=
          if dstIdx == sIdx then some none
          else
            match op with
            | .memcpy _ =>
              if st.slots.getD dstIdx.toNat .unk == .nextIdx dstIdx idx32 &&
                  dstIdx.toNat < ns then
                some (some dstIdx)
              else none
            | .memset _ => none
        match sDstIdxOpt? with
        | none => none
        | some sDstIdx? =>
          let hdrLive := liveIn.getD hdr #[]
          let exitLive := liveIn.getD exitOff #[]
          let hCmpOk := match hCmp? with
            | none => true
            | some hc =>
              hc != sIdx && hc.toNat < ns &&
                (match sDstIdx? with | none => true | some sO => hc != sO) &&
                (match lim with | .imm _ => true | .slot sL => hc != sL)
          let cFix? := if isRotated then
              findConstFixup ns st hdrLive exitLive sIdx sDstIdx?
            else none
          let fixOk := match cFix? with
            | none => true
            | some (sC, cVal) =>
              sC.toNat < ns && sC != sIdx &&
                (match sDstIdx? with | none => true | some sO => sC != sO) &&
                st.written.getD sC.toNat false &&
                st.slots.getD sC.toNat .unk == .const cVal &&
                !(hdrLive.getD sC.toNat false)
          if sIdx.toNat < ns && hCmpOk && fixOk &&
              hdrLive.size == ns && exitLive.size == ns && st.written.size == ns &&
              st.slots.size == ns &&
              memLimInvariant lim st.written ns &&
              memAddrInvariant dstAddr st.written ns &&
              memOpInvariant op st.written ns &&
              allBelow ns (fun v =>
                let isIdx := v == sIdx.toNat
                let isDstI := match sDstIdx? with | none => false | some sO => v == sO.toNat
                let isFix := match cFix? with | none => false | some (sC, _) => v == sC.toNat
                !(st.written.getD v false) || isIdx || isDstI || isFix ||
                  (!(hdrLive.getD v false) && !(exitLive.getD v false))) then
            some {
              width := w
              op := op
              dst := dstAddr
              sIdx := sIdx
              sDstIdx? := sDstIdx?
              lim := lim
              inclusive := inclusive
              idx32 := idx32
              constFixup? := cFix?
              headerOff := hdr
              bodyOff := bodyOff
              exitOff := exitOff
              isRotated := isRotated }
          else none
    | _, _, _, _ => none
/-- Step a rotated latch symbolically on `stBody`. -/
def stepMemRotLatchSym (linfo : MemRotLatchInfo) (stBody : MemSymState) : Option MemSymState :=
  if linfo.isIncJlt then
    if stBody.slots.getD linfo.sIdx.toNat .unk == .init linfo.sIdx then
      stBody.setSlot linfo.sIdx (.nextIdx linfo.sIdx false)
    else none
  else
    match linfo.hCmp? with
    | none => some stBody
    | some hc => stBody.setSlot hc .unk
/-- Try a list of top-tested header candidates at `hdr`. -/
def tryMemHeaders (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (hdr : Nat) : List MemHeaderInfo → Option MemKernelDesc
  | [] => none
  | hinfo :: rest =>
    let initSt := initMemSymState fn.numSlots.toNat hinfo.hCmp?
    match evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size
        hinfo.bodyOff initSt with
    | some st =>
      match validateMemState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
          hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
      | some desc => some desc
      | none => tryMemHeaders fn slice liveIn hdr rest
    | none => tryMemHeaders fn slice liveIn hdr rest
/-- Decidable recognizer & validator for a candidate memory-loop header at offset `hdr` inside `fn`
(supports both top-tested unrotated loops and bottom-tested rotated loops). -/
def checkMemKernelAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option MemKernelDesc :=
  let _ := fns
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    let cands := matchMemHeaders? fn.entry.toNat slice hdr
    match tryMemHeaders fn slice liveIn hdr cands with
    | some desc => some desc
    | none =>
      match findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
      | none => none
      | some linfo =>
        let initSt := initMemSymState ns none
        match evalMemBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true
            slice.size hdr initSt with
        | none => none
        | some stBody =>
          match stepMemRotLatchSym linfo stBody with
          | none => none
          | some stEnd =>
            validateMemState fn liveIn hdr hdr linfo.exitOff linfo.sIdx
              linfo.lim linfo.inclusive true linfo.hCmp? stEnd
/-- Fast linear filter checking whether an instruction is a supported memory store. -/
@[inline] def isMemStoreInstr : Instr → Bool
  | .st1 .. | .st4 .. | .st8 .. | .st1x .. | .st4x .. | .st8d .. => true
  | _ => false
/-- Discover and validate all generic memory kernels in function `fn`.
Computes verified liveness hints via `Fuse.computeLiveHints` / `Fuse.checkFnLive`. -/
def recognizeFnMemKernels (P : Prog) (fn : FnInfo) : Array MemKernelDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isMemStoreInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array MemKernelDesc := #[]
        for hdr in [:slice.size] do
          match checkMemKernelAt P.fns fn slice liveIn hdr with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc
/-- Discover and validate all generic memory kernels across program `P`.
Each entry pairs `(fnIdx, desc)`. -/
def recognizeProgMemKernels (P : Prog) : Array (Nat × MemKernelDesc) :=
  Id.run do
    let mut acc : Array (Nat × MemKernelDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      let ks := recognizeFnMemKernels P fn
      for d in ks do
        acc := acc.push (fnIdx, d)
    return acc

/-! ## 5. Side-Table Liveness & Validation Helpers (Wave-2 `Pack64` Interface) -/
/-- Check that all slots referenced by `addr` are live in `row`. -/
def memAddrSlotsLive (row : Array Bool) (addr : MemAddrSpec) : Bool :=
  row.getD addr.sBase.toNat false &&
    match addr.sOff? with
    | none => true
    | some sO => row.getD sO.toNat false
/-- Check that every frame slot read by `execMemKernelHi` is live in `row` (matching
`Pack64.limbDescSlotsLive`). -/
def memDescSlotsLive (row : Array Bool) (d : MemKernelDesc) : Bool :=
  row.getD d.sIdx.toNat false &&
    (match d.sDstIdx? with | none => true | some sO => row.getD sO.toNat false) &&
    (match d.lim with | .imm _ => true | .slot sL => row.getD sL.toNat false) &&
    memAddrSlotsLive row d.dst &&
    match d.op with
    | .memset (.const _) => true
    | .memset (.slot sV) => row.getD sV.toNat false
    | .memcpy src => memAddrSlotsLive row src
/-- Validate an array of `(fnIdx, MemKernelDesc)` side-table entries against `P` (matching
`Pack64.checkLimbSideTable`). -/
def checkMemSideTable (P : Prog) (entries : Array (Nat × MemKernelDesc)) : Bool :=
  allBelow entries.size fun i =>
    let (fnIdx, d) := entries.getD i (0, default)
    match P.fns[fnIdx]? with
    | none => false
    | some fn =>
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn &&
        checkMemKernelAt P.fns fn slice liveIn d.headerOff == some d &&
        memDescSlotsLive (liveIn.getD d.headerOff #[]) d

end

/-! ## 6. Core `ByteArray` Slice & Zero-Fill Lemmas -/
/-- In-bounds `ByteArray.copySlice` preserves `dest.size`. -/
public theorem copySlice_inBounds_size (src dest : ByteArray) (srcOff destOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size) :
    (src.copySlice srcOff dest destOff len false).size = dest.size := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
  change min destOff dest.size - 0 + (min (srcOff + len) src.size - srcOff) +
    (min dest.size dest.size - (destOff + min len (src.size - srcOff))) = dest.size
  omega
/-- Specification of in-bounds `ByteArray.copySlice`: preserves `dest.size` and copies bytes
from `[srcOff, srcOff + len)` in `src` into `[destOff, destOff + len)` in `dest`. -/
public theorem copySlice_inBounds_spec (src dest : ByteArray) (srcOff destOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size) :
    (src.copySlice srcOff dest destOff len false).size = dest.size ∧
    ∀ j (hj : j < (src.copySlice srcOff dest destOff len false).size),
      (src.copySlice srcOff dest destOff len false)[j]'hj =
        if h : destOff ≤ j ∧ j < destOff + len then
          src[srcOff + (j - destOff)]'(by omega)
        else
          dest[j]'(by
            rw [← copySlice_inBounds_size src dest srcOff destOff len hsrc hdst]; exact hj) := by
  have hsz := copySlice_inBounds_size src dest srcOff destOff len hsrc hdst
  refine ⟨hsz, fun j hj => ?_⟩
  have hjD : j < dest.size := hsz ▸ hj
  have heq := ByteArray.copySlice_eq_append (src := src) (srcOff := srcOff)
    (dest := dest) (destOff := destOff) (len := len) (exact := false)
  have hmin : min len (src.data.size - srcOff) = len := by
    change min len (src.size - srcOff) = len; omega
  have hsz1 : (dest.extract 0 destOff).size = destOff := by rw [ByteArray.size_extract]; omega
  have hsz2 : (src.extract srcOff (srcOff + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  have hsz12 : (dest.extract 0 destOff ++ src.extract srcOff (srcOff + len)).size =
      destOff + len := by rw [ByteArray.size_append, hsz1, hsz2]
  simp only [heq, hmin]
  by_cases hlt12 : j < destOff + len
  · rw [ByteArray.getElem_append_left (by omega)]
    by_cases hlt1 : j < destOff
    · rw [ByteArray.getElem_append_left (by omega), ByteArray.getElem_extract]
      simp [show ¬ (destOff ≤ j ∧ j < destOff + len) by omega]
    · rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract]
      simp [show destOff ≤ j ∧ j < destOff + len by omega, hsz1]
  · rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract]
    simp [show ¬ (destOff ≤ j ∧ j < destOff + len) by omega, hsz12,
      show destOff + len + (j - (destOff + len)) = j by omega]
/-- `memZeroSlice` preserves `mem.size` for any in-bounds range. -/
public theorem memZeroSlice_size (mem : ByteArray) (off len : Nat) (hfit : off + len ≤ mem.size) :
    (memZeroSlice mem off len).size = mem.size := by
  induction len using Nat.strongRecOn generalizing mem off with
  | ind n ih =>
    rw [memZeroSlice]; by_cases hn0 : n = 0; · subst hn0; simp
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : n ≤ memZeros.size
    · simp only [hle, ↓reduceIte]
      exact copySlice_inBounds_size memZeros mem 0 off n (by omega) hfit
    · simp only [hle, ↓reduceIte]
      have hcs := copySlice_inBounds_size memZeros mem 0 off memZeros.size (by omega) (by omega)
      have hpos : 0 < memZeros.size := by rw [memZeros_size]; decide
      exact (ih (n - memZeros.size) (by omega) _
        (off + memZeros.size) (by rw [hcs]; omega)).trans hcs
public theorem ba_getElem_congr {a b : ByteArray} (h : a = b) (j : Nat)
    (ha : j < a.size) : a[j]'ha = b[j]'(h ▸ ha) := by cases h; rfl
/-- Exact byte-level specification of `memZeroSlice`: preserves `mem.size`, zeros `[off, off+len)`,
and preserves all bytes outside `[off, off+len)`. -/
public theorem memZeroSlice_spec (mem : ByteArray) (off len : Nat) (hfit : off + len ≤ mem.size) :
    (memZeroSlice mem off len).size = mem.size ∧
    ∀ j (hj : j < (memZeroSlice mem off len).size),
      (memZeroSlice mem off len)[j]'hj =
        if off ≤ j ∧ j < off + len then 0
        else mem[j]'(by rw [← memZeroSlice_size mem off len hfit]; exact hj) := by
  refine ⟨memZeroSlice_size mem off len hfit, ?_⟩
  induction len using Nat.strongRecOn generalizing mem off with
  | ind n ih =>
    intro j hj
    have hjM : j < mem.size := by rw [← memZeroSlice_size mem off n hfit]; exact hj
    by_cases hn0 : n = 0
    · subst hn0; have heq : memZeroSlice mem off 0 = mem := by rw [memZeroSlice]; simp
      rw [ba_getElem_congr heq j hj]
      simp only [show ¬ (off ≤ j ∧ j < off + 0) by omega, ↓reduceIte]
    have hbeqF : (n == 0) = false := beq_false_of_ne hn0
    by_cases hle : n ≤ memZeros.size
    · have heq : memZeroSlice mem off n = memZeros.copySlice 0 mem off n false := by
        conv => lhs; rw [memZeroSlice]
        simp only [hbeqF, Bool.false_eq_true, hle, ↓reduceIte]
      have hcs := copySlice_inBounds_spec memZeros mem 0 off n (by omega) hfit
      rw [ba_getElem_congr heq j hj, hcs.2 j (heq ▸ hj)]
      by_cases hin : off ≤ j ∧ j < off + n
      · simp only [hin, and_self, ↓reduceDIte, ↓reduceIte]
        exact memZeros_spec.2 (0 + (j - off)) (by omega)
      · simp only [hin, ↓reduceDIte, ↓reduceIte]
    · have heq : memZeroSlice mem off n =
          memZeroSlice (memZeros.copySlice 0 mem off memZeros.size false)
            (off + memZeros.size) (n - memZeros.size) := by
        conv => lhs; rw [memZeroSlice]
        simp only [hbeqF, Bool.false_eq_true, hle, ↓reduceIte]
      have hcs := copySlice_inBounds_spec memZeros mem 0 off memZeros.size (by omega) (by omega)
      have hpos : 0 < memZeros.size := by rw [memZeros_size]; decide
      rw [ba_getElem_congr heq j hj, ih (n - memZeros.size) (by omega) _
        (off + memZeros.size) (by rw [hcs.1]; omega) j (heq ▸ hj)]
      by_cases hhi : off + memZeros.size ≤ j ∧ j < off + memZeros.size + (n - memZeros.size)
      · simp only [hhi, show off ≤ j ∧ j < off + n by omega, and_self, ↓reduceIte]
      · simp only [hhi, ↓reduceIte]; rw [hcs.2 j (by rw [hcs.1]; exact hjM)]
        by_cases hlo : off ≤ j ∧ j < off + memZeros.size
        · simp only [hlo, show off ≤ j ∧ j < off + n by omega, and_self, ↓reduceDIte, ↓reduceIte]
          exact memZeros_spec.2 (0 + (j - off)) (by omega)
        · simp only [hlo, show ¬ (off ≤ j ∧ j < off + n) by omega, ↓reduceDIte, ↓reduceIte]

/-! ## 7. `O(1)` Runtime Guard Arithmetic Lemmas -/
/-- Boolean loop-continuation predicate (`i ≤ lim` if `inclusive`, else `i < lim`). -/
@[expose] public def loopCond (inclusive : Bool) (i lim : UInt64) : Bool :=
  if inclusive then decide (i ≤ lim) else decide (i < lim)
public theorem u64_and_ffff_of_lt {x : UInt64} (hlt : x.toNat < 2 ^ 32) :
    x &&& 0xffffffff = x := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and]
  change x.toNat &&& (2 ^ 32 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
public theorem u64_add_ofNat_toNat {a : UInt64} {k : Nat} (hfit : a.toNat + k < 2 ^ 64) :
    (a + UInt64.ofNat k).toNat = a.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hfit]
public theorem stepMemIdx_of_lt {idx32 : Bool} {a : UInt64} {k : Nat}
    (hfit : a.toNat + (k + 1) < if idx32 then 2 ^ 32 else 2 ^ 64) :
    stepMemIdx idx32 (a + UInt64.ofNat k) = a + UInt64.ofNat (k + 1) := by
  have h64 : a.toNat + (k + 1) < 2 ^ 64 := by cases idx32 <;> simp at hfit <;> omega
  have h1 : (a + UInt64.ofNat k) + 1 = a + UInt64.ofNat (k + 1) := by
    apply UInt64.toNat.inj
    rw [u64_add_ofNat_toNat h64, UInt64.toNat_add, u64_add_ofNat_toNat (by omega),
      show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold stepMemIdx
  cases idx32 with
  | false => exact h1
  | true =>
    simp only [↓reduceIte, h1]
    apply u64_and_ffff_of_lt
    rw [u64_add_ofNat_toNat h64]; simp at hfit; omega
public theorem computeTripCount?_props {i0 limVal nU64 iEnd : UInt64}
    {inclusive idx32 isRotated : Bool}
    (ht : computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd)) :
    i0.toNat + nU64.toNat < 2 ^ 64 ∧
    iEnd.toNat = i0.toNat + nU64.toNat ∧
    iEnd = i0 + nU64 ∧
    (∀ k, k < nU64.toNat → (i0 + UInt64.ofNat k).toNat = i0.toNat + k ∧
      stepMemIdx idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1)) ∧
    (isRotated = false →
      (nU64 = 0 → loopCond inclusive i0 limVal = false ∧ iEnd = i0) ∧
      (nU64 ≠ 0 →
        (∀ k, k < nU64.toNat → loopCond inclusive (i0 + UInt64.ofNat k) limVal = true) ∧
        loopCond inclusive iEnd limVal = false)) ∧
    (isRotated = true →
      0 < nU64.toNat ∧
      (∀ k, k + 1 < nU64.toNat →
        loopCond inclusive (i0 + UInt64.ofNat (k + 1)) limVal = true) ∧
      loopCond inclusive iEnd limVal = false) := by
  have hmax32 : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
  have hmax64 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
  unfold computeTripCount? at ht
  dsimp only at ht
  have heff : ∃ effLim : UInt64,
      (idx32 = true → effLim.toNat ≤ 2 ^ 32 - 1) ∧
      (∀ x : UInt64, loopCond inclusive x limVal = decide (x < effLim)) ∧
      ((if isRotated = true then
          if (if idx32 = true then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
            if i0 + 1 < effLim then some (effLim - i0, effLim) else some (1, i0 + 1)
          else none
        else
          if i0 < effLim then some (effLim - i0, effLim)
          else some (0, i0)) = some (nU64, iEnd)) := by
    cases h32 : idx32 <;> cases hinc : inclusive <;>
        simp only [h32, hinc, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    · exact ⟨limVal, False.elim, fun _ => rfl, ht⟩
    · by_cases hlt : limVal < 0xffffffffffffffff
      · simp only [hlt, ↓reduceIte] at ht
        have hltN : limVal.toNat < 2 ^ 64 - 1 := by rw [← hmax64]; exact hlt
        have hadd : (limVal + 1).toNat = limVal.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        refine ⟨limVal + 1, False.elim, fun x => ?_, ht⟩
        unfold loopCond
        simp only [↓reduceIte, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, hadd]
        exact decide_eq_decide.mpr (by omega)
      · simp [hlt] at ht
    · by_cases hle : limVal ≤ 0xffffffff
      · simp only [hle, ↓reduceIte] at ht
        have hleN : limVal.toNat ≤ 2 ^ 32 - 1 := by rw [← hmax32]; exact hle
        exact ⟨limVal, fun _ => hleN, fun _ => rfl, ht⟩
      · simp [hle] at ht
    · by_cases hlt : limVal < 0xffffffff
      · simp only [hlt, ↓reduceIte] at ht
        have hltN : limVal.toNat < 2 ^ 32 - 1 := by rw [← hmax32]; exact hlt
        have hadd : (limVal + 1).toNat = limVal.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        refine ⟨limVal + 1, fun _ => by omega, fun x => ?_, ht⟩
        unfold loopCond
        simp only [↓reduceIte, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, hadd]
        exact decide_eq_decide.mpr (by omega)
      · simp [hlt] at ht
  obtain ⟨effLim, h32Lim, hcond, hrest⟩ := heff
  have hi0Lt := i0.toNat_lt; have heffLt := effLim.toNat_lt
  have mkDiff : i0.toNat < effLim.toNat →
      i0.toNat + (effLim - i0).toNat = effLim.toNat ∧ effLim = i0 + (effLim - i0) ∧
      (∀ k, k < (effLim - i0).toNat → (i0 + UInt64.ofNat k).toNat = i0.toNat + k ∧
        stepMemIdx idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1)) := fun hltN => by
    have hsub := UInt64.toNat_sub_of_le effLim i0 (Nat.le_of_lt hltN)
    have hsum : i0.toNat + (effLim - i0).toNat = effLim.toNat := by omega
    refine ⟨hsum, UInt64.toNat.inj (by rw [UInt64.toNat_add, hsum, Nat.mod_eq_of_lt heffLt]),
      fun k hk => ⟨u64_add_ofNat_toNat (by omega), stepMemIdx_of_lt (by
        cases idx32 with | false => simp; omega | true => have := h32Lim rfl; simp; omega)⟩⟩
  cases hrot : isRotated with
  | false =>
    simp only [hrot, Bool.false_eq_true, ↓reduceIte] at hrest
    by_cases hlt : i0 < effLim
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest; have hltN : i0.toNat < effLim.toNat := hlt
      obtain ⟨hsum, hEq, hstep⟩ := mkDiff hltN
      refine ⟨by omega, hsum.symm, hEq, hstep, fun _ => ⟨fun hz => by
        have : (effLim - i0).toNat = 0 := by rw [hz]; rfl
        omega, fun _ => ⟨fun k hk => by
          rw [hcond, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, u64_add_ofNat_toNat (by omega)]
          omega, by rw [hcond]; simp⟩⟩, fun h => by cases h⟩
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      exact ⟨by simp; omega, by simp, by simp, fun k hk => by simp at hk,
        fun _ => ⟨fun _ => ⟨by rw [hcond]; simp [hlt], rfl⟩, fun hne => absurd rfl hne⟩,
        fun h => by cases h⟩
  | true =>
    simp only [hrot, ↓reduceIte] at hrest
    by_cases hcan : if idx32 = true then i0 < 0xffffffff else i0 < 0xffffffffffffffff
    rotate_left; simp [hcan] at hrest
    simp only [hcan, ↓reduceIte] at hrest
    have hi0Cap : i0.toNat + 1 < if idx32 then 2 ^ 32 else 2 ^ 64 := by
      cases h32 : idx32 <;> simp only [h32, Bool.false_eq_true, ↓reduceIte] at hcan ⊢
      · have : i0.toNat < (0xffffffffffffffff : UInt64).toNat := hcan; omega
      · have : i0.toNat < (0xffffffff : UInt64).toNat := hcan; omega
    have hi1Nat : (i0 + 1).toNat = i0.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by cases idx32 <;> simp at hi0Cap <;> omega)]
    by_cases hlt1 : i0 + 1 < effLim
    · simp only [hlt1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have hlt1N : i0.toNat + 1 < effLim.toNat := by rw [← hi1Nat]; exact hlt1
      obtain ⟨hsum, hEq, hstep⟩ := mkDiff (by omega)
      refine ⟨by omega, hsum.symm, hEq, hstep, fun h => Bool.noConfusion h, fun _ =>
        ⟨by omega, fun k hk => by
          rw [hcond, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, u64_add_ofNat_toNat (by omega)]
          omega, by rw [hcond]; simp⟩⟩
    · simp only [hlt1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have h1N : (1 : UInt64).toNat = 1 := rfl
      refine ⟨by cases idx32 <;> simp at hi0Cap <;> omega, hi1Nat, rfl,
        fun k hk => by have hk0 : k = 0 := by omega
                       subst hk0; exact ⟨by simp, stepMemIdx_of_lt hi0Cap⟩,
        fun h => Bool.noConfusion h, fun _ => ⟨by omega, fun k hk => by omega, by
          rw [hcond]; simp [hlt1]⟩⟩
public theorem checkAddrRangeU64_elem {memSize : Nat} {w : MemWidth} {spec : MemAddrSpec}
    {idx0 nU64 base off startAddr : UInt64} (hsz : memSize < USize.size)
    (hok : checkAddrRangeU64 memSize.toUInt64 w idx0 nU64 base off spec.disp
      spec.sOff?.isSome spec.off32 = some startAddr)
    {k : Nat} (hk : k < nU64.toNat) (hidxK : (idx0 + UInt64.ofNat k).toNat = idx0.toNat + k) :
    evalMemAddr w spec base off (idx0 + UInt64.ofNat k) =
      startAddr + UInt64.ofNat (k * w.bytes) ∧
    (startAddr + UInt64.ofNat (k * w.bytes)).toNat = startAddr.toNat + k * w.bytes ∧
    (startAddr + UInt64.ofNat (k * w.bytes)).toUSize.toNat = startAddr.toNat + k * w.bytes ∧
    startAddr.toNat + k * w.bytes + w.bytes ≤ memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hfitAll := checkAddrRangeU64_fit hsz hok
  have hmulK : (k + 1) * w.bytes ≤ nU64.toNat * w.bytes := Nat.mul_le_mul_right w.bytes (by omega)
  have hmulSucc : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
  have hfitK : startAddr.toNat + k * w.bytes + w.bytes ≤ memSize := by omega
  have haddK : (startAddr + UInt64.ofNat (k * w.bytes)).toNat = startAddr.toNat + k * w.bytes :=
    u64_add_ofNat_toNat (by omega)
  have huszK : (startAddr + UInt64.ofNat (k * w.bytes)).toUSize.toNat =
      startAddr.toNat + k * w.bytes := by
    have hsz2 : memSize < 2 ^ System.Platform.numBits := hsz
    rw [UInt64.toNat_toUSize, haddK, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, haddK, huszK, hfitK⟩
  obtain ⟨hhoP, heEnd, hbdLe, _, hmulE, rfl⟩ := checkAddrRangeU64_core hsz hok
  have helem : evalMemAddr w spec base off (idx0 + UInt64.ofNat k) =
      base + (((if spec.sOff?.isSome then off + idx0 else idx0) + UInt64.ofNat k) <<<
        w.shift.toUInt64) + spec.disp := by
    unfold evalMemAddr
    cases hso : spec.sOff? with
    | none => simp
    | some _ =>
      obtain ⟨he0, ho32P⟩ := hhoP (by simp [hso])
      simp only [hso, Option.isSome_some, ↓reduceIte] at he0 ho32P heEnd ⊢
      have hassoc : off + (idx0 + UInt64.ofNat k) = (off + idx0) + UInt64.ofNat k := by
        apply UInt64.toNat.inj
        rw [UInt64.toNat_add, hidxK,
          u64_add_ofNat_toNat (by have := (off + idx0 + nU64).toNat_lt; omega),
          he0, Nat.mod_eq_of_lt (by have := (off + idx0 + nU64).toNat_lt; omega)]
        omega
      cases ho32 : spec.off32 with
      | false => simp [hassoc]
      | true =>
        simp only [↓reduceIte, hassoc]
        have h32 := ho32P ho32
        rw [u64_and_ffff_of_lt (by
          rw [u64_add_ofNat_toNat (by have := (off + idx0 + nU64).toNat_lt; omega)]; omega)]
  rw [helem]
  generalize (if spec.sOff?.isSome then off + idx0 else idx0) = e0 at heEnd hmulE ⊢
  have hkLe : (e0.toNat + k) * w.bytes ≤ memSize - (base.toNat + spec.disp.toNat) :=
    Nat.le_trans (Nat.mul_le_mul_right w.bytes (by omega)) hmulE
  have he0Le : e0.toNat * w.bytes ≤ memSize - (base.toNat + spec.disp.toNat) :=
    Nat.le_trans (Nat.mul_le_mul_right w.bytes (by omega)) hmulE
  have haddE : (e0 + UInt64.ofNat k).toNat = e0.toNat + k :=
    u64_add_ofNat_toNat (by have := (e0 + nU64).toNat_lt; omega)
  have hshlDist : ((e0 + UInt64.ofNat k) <<< w.shift.toUInt64) =
      (e0 <<< w.shift.toUInt64) + UInt64.ofNat (k * w.bytes) := by
    apply UInt64.toNat.inj
    rw [u64_shl_width_toNat _ w (by rw [haddE]; omega), haddE,
      u64_add_ofNat_toNat (by
        rw [u64_shl_width_toNat e0 w (by omega)]; rw [Nat.add_mul] at hkLe; omega),
      u64_shl_width_toNat e0 w (by omega), Nat.add_mul]
  rw [hshlDist]; apply UInt64.toNat.inj; simp only [UInt64.toNat_add]; omega
public theorem checkDstIdxWrap_elem {o0 nU64 : UInt64} {idx32 : Bool}
    (hok : checkDstIdxWrap o0 nU64 idx32 = true) :
    o0.toNat + nU64.toNat < 2 ^ 64 ∧
    (o0 + nU64).toNat = o0.toNat + nU64.toNat ∧
    ∀ k, k < nU64.toNat →
      (o0 + UInt64.ofNat k).toNat = o0.toNat + k ∧
      stepMemIdx idx32 (o0 + UInt64.ofNat k) = o0 + UInt64.ofNat (k + 1) := by
  have hmax32 : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
  have hmax64 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hoLt := o0.toNat_lt
  unfold checkDstIdxWrap at hok
  cases h32 : idx32 with
  | false =>
    simp only [h32, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    have hsub : (0xffffffffffffffff - o0).toNat = 2 ^ 64 - 1 - o0.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hmax64]; omega), hmax64]
    have hle : nU64.toNat ≤ 2 ^ 64 - 1 - o0.toNat := by rw [← hsub]; exact hok
    exact ⟨by omega, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)],
      fun k hk => ⟨u64_add_ofNat_toNat (by omega), stepMemIdx_of_lt (by simp; omega)⟩⟩
  | true =>
    simp only [h32, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hle0 : o0.toNat ≤ 2 ^ 32 - 1 := by rw [← hmax32]; exact hok.1
    have hsub : (0xffffffff - o0).toNat = 2 ^ 32 - 1 - o0.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hok.1, hmax32]
    have hle : nU64.toNat ≤ 2 ^ 32 - 1 - o0.toNat := by rw [← hsub]; exact hok.2
    exact ⟨by omega, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)],
      fun k hk => ⟨u64_add_ofNat_toNat (by omega), stepMemIdx_of_lt (by simp; omega)⟩⟩
/-- Uniform width-parameterized single-element store/load live above `memsetLoopCore`. -/
private theorem u32_shr_toUInt8_eq_u64 (val : UInt64) (s : Nat) (hs : s ≤ 24) :
    (val.toUInt32 >>> UInt32.ofNat s).toUInt8 = (val >>> UInt64.ofNat s).toUInt8 := by
  apply UInt8.toNat.inj
  have h1 : (UInt32.ofNat s).toNat % 32 = s := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (UInt64.ofNat s).toNat % 64 = s := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, UInt32.toNat_shiftRight, UInt64.toNat_shiftRight,
    h1, h2, UInt64.toNat_toUInt32, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 32 = (2 ^ 8 * 2 ^ (24 - s)) * 2 ^ s := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mod_mul_left_div_self]
  change ((val.toNat / 2 ^ s) % (256 * 2 ^ (24 - s))) % 256 = (val.toNat / 2 ^ s) % 256
  rw [Nat.mod_mul_right_mod]
public theorem storeWidthBA_getElem (w : MemWidth) (mem : ByteArray) (off : USize) (val : UInt64)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size)
    (j : Nat) (hj : j < (storeWidthBA w mem off val h hsz).size) :
    (storeWidthBA w mem off val h hsz)[j]'hj =
      if off.toNat ≤ j ∧ j < off.toNat + w.bytes then
        (val >>> UInt64.ofNat ((j - off.toNat) * 8)).toUInt8
      else
        mem[j]'(by rw [← storeWidthBA_size w mem off val h hsz]; exact hj) := by
  cases w with
  | w1 =>
    dsimp only [storeWidthBA, st1] at hj ⊢
    have hoff : off.toNat < mem.data.size := by change off.toNat + 1 ≤ mem.data.size at h; omega
    have hj' : j < (mem.data.set off.toNat val.toUInt8 hoff).size := hj
    change (mem.data.set off.toNat val.toUInt8 hoff)[j]'hj' = _; rw [Array.getElem_set]
    by_cases heq2 : off.toNat = j
    · subst heq2; simp [show off.toNat ≤ off.toNat ∧ off.toNat < off.toNat + MemWidth.w1.bytes by
        simp [MemWidth.bytes]]
    · simp [heq2, show ¬ (off.toNat ≤ j ∧ j < off.toNat + MemWidth.w1.bytes) by
        simp [MemWidth.bytes]; omega]; rfl
  | w4 =>
    dsimp only [storeWidthBA, st4] at hj ⊢; rw [ByteArray.getElem_usetUInt32LE]
    by_cases hin : off.toNat ≤ j ∧ j < off.toNat + 4
    · simp only [hin, MemWidth.bytes, and_self, ↓reduceIte]
      exact u32_shr_toUInt8_eq_u64 val ((j - off.toNat) * 8) (by omega)
    · simp only [hin, MemWidth.bytes, ↓reduceIte]
  | w8 => dsimp only [storeWidthBA, st8] at hj ⊢; rw [ByteArray.getElem_usetUInt64LE]; rfl
private theorem byte_of_masked_zero (w : MemWidth) (val : UInt64)
    (hz : (val &&& w.loadMask) == 0) (k : Nat) (hk : k < w.bytes) :
    (val >>> UInt64.ofNat (k * 8)).toUInt8 = 0 := by
  have hmod : val.toNat % 2 ^ (w.bytes * 8) = 0 := by
    have hval := congrArg UInt64.toNat (beq_iff_eq.mp hz); rw [UInt64.toNat_and] at hval
    cases w with
    | w1 => change val.toNat &&& (2 ^ 8 - 1) = 0 at hval
            rwa [Nat.and_two_pow_sub_one_eq_mod] at hval
    | w4 => change val.toNat &&& (2 ^ 32 - 1) = 0 at hval
            rwa [Nat.and_two_pow_sub_one_eq_mod] at hval
    | w8 => change val.toNat &&& (2 ^ 64 - 1) = 0 at hval
            rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt val.toNat_lt] at hval
            exact (Nat.mod_eq_of_lt val.toNat_lt).trans hval
  apply UInt8.toNat.inj
  have hsh : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by
    have hw : w.bytes ≤ 8 := by cases w <;> decide
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow]
  have hdvd : 2 ^ (k * 8) * 256 ∣ 2 ^ (w.bytes * 8) := by
    rw [show 2 ^ (k * 8) * 256 = 2 ^ (k * 8 + 8) by simp [Nat.pow_add]]
    exact Nat.pow_dvd_pow 2 (by omega)
  rcases Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hmod) with ⟨q, hq⟩
  rw [hq, Nat.mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos _)]; simp
/-- Sequential `n`-element `memset` specification directly matching `n` `VM.stepSafe` stores. -/
@[expose] public def seqMemSetBA (w : MemWidth) (val : UInt64) (start : Nat) :
    (n : Nat) → (mem : ByteArray) → (hsz : mem.size < USize.size) →
    (hfit : start + n * w.bytes ≤ mem.size) → ByteArray
  | 0, mem, _, _ => mem
  | k + 1, mem, hsz, hfit =>
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hoff : (USize.ofNat start).toNat = start := by
      have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
      change start % 2 ^ System.Platform.numBits = start; exact Nat.mod_eq_of_lt (by omega)
    let mem1 := storeWidthBA w mem (USize.ofNat start) val (by rw [hoff]; omega) hsz
    have hmem1 : mem1.size = mem.size := storeWidthBA_size w mem _ val _ hsz
    seqMemSetBA w val (start + w.bytes) k mem1 (hmem1 ▸ hsz) (by rw [hmem1]; omega)
/-- Sequential `n`-element `memcpy` spec directly matching `n` `VM.stepSafe` load+stores. -/
@[expose] public def seqMemCpyBA (w : MemWidth) (dstStart srcStart : Nat) :
    (n : Nat) → (mem : ByteArray) → (hsz : mem.size < USize.size) →
    (hfitD : dstStart + n * w.bytes ≤ mem.size) →
    (hfitS : srcStart + n * w.bytes ≤ mem.size) → ByteArray
  | 0, mem, _, _, _ => mem
  | k + 1, mem, hsz, hfitD, hfitS =>
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hdOff : (USize.ofNat dstStart).toNat = dstStart := Nat.mod_eq_of_lt (by omega)
    have hsOff : (USize.ofNat srcStart).toNat = srcStart := Nat.mod_eq_of_lt (by omega)
    let v := loadWidthBA w mem (USize.ofNat srcStart) (by rw [hsOff]; omega) hsz
    let mem1 := storeWidthBA w mem (USize.ofNat dstStart) v (by rw [hdOff]; omega) hsz
    have hmem1 : mem1.size = mem.size := storeWidthBA_size w mem _ v _ hsz
    seqMemCpyBA w (dstStart + w.bytes) (srcStart + w.bytes) k mem1 (hmem1 ▸ hsz)
      (by rw [hmem1]; omega) (by rw [hmem1]; omega)
public theorem seqMemSetBA_size (w : MemWidth) (val : UInt64) (start n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : start + n * w.bytes ≤ mem.size) :
    (seqMemSetBA w val start n mem hsz hfit).size = mem.size := by
  induction n generalizing start mem with
  | zero => rfl
  | succ k ih => unfold seqMemSetBA; exact (ih _ _ _ _).trans (storeWidthBA_size ..)
private theorem seqMemSetBA_zero_getElem (w : MemWidth) (val : UInt64)
    (hz : (val &&& w.loadMask) == 0) (start n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : start + n * w.bytes ≤ mem.size) (j : Nat)
    (hj : j < (seqMemSetBA w val start n mem hsz hfit).size) :
    (seqMemSetBA w val start n mem hsz hfit)[j]'hj =
      if start ≤ j ∧ j < start + n * w.bytes then 0
      else mem[j]'(by rw [← seqMemSetBA_size w val start n mem hsz hfit]; exact hj) := by
  induction n generalizing start mem with
  | zero =>
    unfold seqMemSetBA
    simp only [show ¬ (start ≤ j ∧ j < start + 0 * w.bytes) by omega, ↓reduceIte]
  | succ k ih =>
    unfold seqMemSetBA at hj ⊢; dsimp only at hj ⊢
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hoff : (USize.ofNat start).toNat = start := Nat.mod_eq_of_lt (by omega)
    rw [ih (start + w.bytes) _ _ _ hj]
    by_cases htail : start + w.bytes ≤ j ∧ j < start + w.bytes + k * w.bytes
    · simp [htail, show start ≤ j ∧ j < start + (k + 1) * w.bytes by omega]
    · simp only [htail, ↓reduceIte]; rw [storeWidthBA_getElem]; simp only [hoff]
      by_cases hhead : start ≤ j ∧ j < start + w.bytes
      · simp only [hhead, show start ≤ j ∧ j < start + (k + 1) * w.bytes by omega,
          and_self, ↓reduceIte]
        exact byte_of_masked_zero w val hz (j - start) (by omega)
      · simp [hhead, show ¬ (start ≤ j ∧ j < start + (k + 1) * w.bytes) by omega]
public theorem seqMemSetBA_congr {w : MemWidth} {val : UInt64} {s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hf1 : s1 + n1 * w.bytes ≤ m1.size} {hf2 : s2 + n2 * w.bytes ≤ m2.size}
    (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemSetBA w val s1 n1 m1 hsz1 hf1 = seqMemSetBA w val s2 n2 m2 hsz2 hf2 := by
  subst hs; subst hn; subst hm; rfl

private theorem memsetLoopCore_eq_seq (w : MemWidth) (val : UInt64) (off : USize) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : off.toNat + n * w.bytes ≤ mem.size) :
    memsetLoopCore w val off n mem hsz hfit =
      seqMemSetBA w val off.toNat n mem hsz hfit := by
  induction n generalizing off mem with
  | zero => rfl
  | succ k ih =>
    have hof : USize.ofNat off.toNat = off := @USize.ofNat_toNat off
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hadd : (off + w.bytes.toUSize).toNat = off.toNat + w.bytes :=
      mem_width_add_step w off mem.size hsz (by omega)
    cases w
    all_goals
      unfold memsetLoopCore seqMemSetBA; dsimp only; rw [ih]
      exact seqMemSetBA_congr hadd rfl (by simp only [storeWidthBA, hof])
/-- Fast `runMemSet` (16 KiB `ByteArray.copySlice` for zeros, zero-check `memsetLoopCore` for
non-zeros) is byte-for-byte identical to `n` sequential `storeWidthBA` stores. -/
public theorem runMemSet_eq_seq (w : MemWidth) (val startAddr : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : startAddr.toNat + n * w.bytes ≤ mem.size) :
    runMemSet w val startAddr n mem hsz hfit =
      seqMemSetBA w val startAddr.toNat n mem hsz hfit := by
  unfold runMemSet; by_cases hn0 : n = 0; · subst hn0; simp [seqMemSetBA]
  simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (val &&& w.loadMask) == 0
  · simp only [hz, ↓reduceIte]
    have hmz := memZeroSlice_spec mem startAddr.toNat (n * w.bytes) hfit
    refine ByteArray.ext_getElem
      (hmz.1.trans (seqMemSetBA_size w val startAddr.toNat n mem hsz hfit).symm)
      (fun j hj1 hj2 => ?_)
    rw [hmz.2 j hj1, seqMemSetBA_zero_getElem w val hz startAddr.toNat n mem hsz hfit j hj2]
  · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte]
    have hUsz : startAddr.toUSize.toNat = startAddr.toNat :=
      u64_toUSize_toNat_of_lt hsz (by omega)
    rw [memsetLoopCore_eq_seq]; exact seqMemSetBA_congr hUsz rfl rfl
public theorem seqMemCpyBA_size (w : MemWidth) (dstStart srcStart n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart + n * w.bytes ≤ mem.size)
    (hfitS : srcStart + n * w.bytes ≤ mem.size) :
    (seqMemCpyBA w dstStart srcStart n mem hsz hfitD hfitS).size = mem.size := by
  induction n generalizing dstStart srcStart mem with
  | zero => rfl
  | succ k ih => unfold seqMemCpyBA; exact (ih _ _ _ _ _ _).trans (storeWidthBA_size ..)
private theorem nat_byte_lane_testBit (b : UInt8) (wBits shVal j k idx : Nat)
    (hsh : shVal = j * 8) (hj : (j + 1) * 8 ≤ wBits) (hk : (k + 1) * 8 ≤ wBits) (hidx : idx < 8) :
    ((b.toNat <<< shVal) % 2 ^ wBits).testBit (k * 8 + idx) =
      (decide (j = k) && b.toNat.testBit idx) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hsh]
  by_cases heq : j = k
  · subst heq; simp [show j * 8 + idx < wBits by omega, show j * 8 ≤ j * 8 + idx by omega]
  · simp only [heq, decide_false, Bool.false_and]
    by_cases h1 : j * 8 ≤ k * 8 + idx
    · have : b.toNat.testBit (k * 8 + idx - j * 8) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt
          (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ k * 8 + idx - j * 8)))
      simp [h1, this]
    · simp [h1]
private theorem u64_byte_lane_testBit (b : UInt8) (sh : UInt64) (j k idx : Nat)
    (hsh : sh.toNat = j * 8) (hj : j < 8) (hk : k < 8) (hidx : idx < 8) :
    (b.toUInt64 <<< sh).toNat.testBit (k * 8 + idx) = (decide (j = k) && b.toNat.testBit idx) := by
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hsh, Nat.mod_eq_of_lt (by omega : j * 8 < 64)]
  exact nat_byte_lane_testBit b 64 (j * 8) j k idx rfl (by omega) (by omega) hidx
private theorem u32_byte_lane_testBit (b : UInt8) (sh : UInt32) (j k idx : Nat)
    (hsh : sh.toNat = j * 8) (hj : j < 4) (hk : k < 4) (hidx : idx < 8) :
    (b.toUInt32 <<< sh).toNat.testBit (k * 8 + idx) = (decide (j = k) && b.toNat.testBit idx) := by
  rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, hsh, Nat.mod_eq_of_lt (by omega : j * 8 < 32)]
  exact nat_byte_lane_testBit b 32 (j * 8) j k idx rfl (by omega) (by omega) hidx
private theorem bitvec_byte_load_extract (w : MemWidth) (mem : ByteArray) (off : USize)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size)
    (k : Nat) (hk : k < w.bytes) :
    ((loadWidthBA w mem off h hsz) >>> UInt64.ofNat (k * 8)).toUInt8 =
      mem[off.toNat + k]'(by omega) := by
  have hk8 : k < 8 := by cases w <;> simp [MemWidth.bytes] at hk <;> omega
  have hsh : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply UInt8.toNat.inj; apply Nat.eq_of_testBit_eq; intro idx
  by_cases hidx : idx < 8
  · rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hsh, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]; simp only [hidx, decide_true, Bool.true_and]
    cases w with
    | w1 =>
      have hk0 : k = 0 := by simp [MemWidth.bytes] at hk; omega
      subst hk0; simp [loadWidthBA, ld1, ByteArray.uget, ByteArray.getElem_eq_getElem_data]
    | w4 =>
      simp only [MemWidth.bytes] at h hk
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      dsimp only [loadWidthBA, ld4]
      rw [UInt32.toNat_toUInt64, ByteArray.ugetUInt32LE_eq_bytes]
      simp only [UInt32.toNat_or, Nat.testBit_or]
      have h0 : mem[off.toNat].toUInt32.toNat.testBit (k * 8 + idx) =
          (decide (0 = k) && mem[off.toNat].toNat.testBit idx) := by
        simpa using u32_byte_lane_testBit mem[off.toNat] 0 0 k idx (by decide) (by omega) hk hidx
      rw [h0,
        u32_byte_lane_testBit mem[off.toNat + 1] 8 1 k idx (by decide) (by omega) hk hidx,
        u32_byte_lane_testBit mem[off.toNat + 2] 16 2 k idx (by decide) (by omega) hk hidx,
        u32_byte_lane_testBit mem[off.toNat + 3] 24 3 k idx (by decide) (by omega) hk hidx]
      rcases hcases with rfl | rfl | rfl | rfl <;> simp
    | w8 =>
      simp only [MemWidth.bytes] at h hk
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      dsimp only [loadWidthBA, ld8]; rw [ByteArray.ugetUInt64LE_eq_bytes]
      simp only [UInt64.toNat_or, Nat.testBit_or]
      have h0 : mem[off.toNat].toUInt64.toNat.testBit (k * 8 + idx) =
          (decide (0 = k) && mem[off.toNat].toNat.testBit idx) := by
        simpa using u64_byte_lane_testBit mem[off.toNat] 0 0 k idx (by decide) (by omega) hk hidx
      rw [h0,
        u64_byte_lane_testBit mem[off.toNat + 1] 8 1 k idx (by decide) (by omega) hk hidx,
        u64_byte_lane_testBit mem[off.toNat + 2] 16 2 k idx (by decide) (by omega) hk hidx,
        u64_byte_lane_testBit mem[off.toNat + 3] 24 3 k idx (by decide) (by omega) hk hidx,
        u64_byte_lane_testBit mem[off.toNat + 4] 32 4 k idx (by decide) (by omega) hk hidx,
        u64_byte_lane_testBit mem[off.toNat + 5] 40 5 k idx (by decide) (by omega) hk hidx,
        u64_byte_lane_testBit mem[off.toNat + 6] 48 6 k idx (by decide) (by omega) hk hidx,
        u64_byte_lane_testBit mem[off.toNat + 7] 56 7 k idx (by decide) (by omega) hk hidx]
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      ((loadWidthBA w mem off h hsz >>> UInt64.ofNat (k * 8)).toUInt8).toNat_lt
      (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ idx)))
    have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (mem[off.toNat + k]'(by omega)).toNat_lt
      (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ idx)))
    rw [h1, h2]
private theorem seqMemCpyBA_self_eq (w : MemWidth) (start n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hfit : start + n * w.bytes ≤ mem.size) :
    seqMemCpyBA w start start n mem hsz hfit hfit = mem := by
  induction n generalizing start mem with
  | zero => rfl
  | succ k ih =>
    unfold seqMemCpyBA; dsimp only
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hoff : (USize.ofNat start).toNat = start := Nat.mod_eq_of_lt (by omega)
    have hid : storeWidthBA w mem (USize.ofNat start)
        (loadWidthBA w mem (USize.ofNat start) (by rw [hoff]; omega) hsz)
        (by rw [hoff]; omega) hsz = mem := by
      apply ByteArray.ext_getElem (storeWidthBA_size ..)
      intro j hj1 _; rw [storeWidthBA_getElem]; simp only [hoff]
      by_cases hin : start ≤ j ∧ j < start + w.bytes
      · simp only [hin, and_self, ↓reduceIte]
        rw [bitvec_byte_load_extract w mem (USize.ofNat start) (by rw [hoff]; omega) hsz
          (j - start) (by omega)]; congr 1; rw [hoff]; omega
      · simp [hin]
    simpa [hid] using ih (start + w.bytes) mem hsz (by omega)
public theorem seqMemCpyBA_congr {w : MemWidth} {d1 d2 s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hfd1 : d1 + n1 * w.bytes ≤ m1.size} {hfd2 : d2 + n2 * w.bytes ≤ m2.size}
    {hfs1 : s1 + n1 * w.bytes ≤ m1.size} {hfs2 : s2 + n2 * w.bytes ≤ m2.size}
    (hd : d1 = d2) (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemCpyBA w d1 s1 n1 m1 hsz1 hfd1 hfs1 = seqMemCpyBA w d2 s2 n2 m2 hsz2 hfd2 hfs2 := by
  subst hd; subst hs; subst hn; subst hm; rfl

private theorem stepMemCpy_congr (w : MemWidth) (mem : ByteArray) (hsz : mem.size < USize.size)
    {d1 d2 s1 s2 : USize} (hd : d1 = d2) (hs : s1 = s2) (h1d h1s h2d h2s) :
    storeWidthBA w mem d1 (loadWidthBA w mem s1 h1s hsz) h1d hsz =
      storeWidthBA w mem d2 (loadWidthBA w mem s2 h2s hsz) h2d hsz := by
  subst hd; subst hs; rfl

private theorem memcpyLoopCore_eq_seq (w : MemWidth) (dstOff srcOff : USize) (rem : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hd : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hs : srcOff.toNat + rem * w.bytes ≤ mem.size) :
    memcpyLoopCore w dstOff srcOff rem mem hsz hd hs =
      seqMemCpyBA w dstOff.toNat srcOff.toNat rem mem hsz hd hs := by
  induction rem generalizing dstOff srcOff mem with
  | zero => unfold memcpyLoopCore seqMemCpyBA; rfl
  | succ k ih =>
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have haddD : (dstOff + w.bytes.toUSize).toNat = dstOff.toNat + w.bytes :=
      mem_width_add_step w dstOff mem.size hsz (by omega)
    have haddS : (srcOff + w.bytes.toUSize).toNat = srcOff.toNat + w.bytes :=
      mem_width_add_step w srcOff mem.size hsz (by omega)
    unfold memcpyLoopCore seqMemCpyBA; dsimp only
    rw [ih]; exact seqMemCpyBA_congr haddD haddS rfl (stepMemCpy_congr w mem hsz
      USize.ofNat_toNat.symm USize.ofNat_toNat.symm _ _ _ _)

/-- Fast `runMemCpy` (`memcpyLoopCore`) equals `n` sequential `loadWidthBA` + `storeWidthBA`
iterations whenever `checkNoOverlapU64` succeeds. -/
public theorem runMemCpy_eq_seq (w : MemWidth) (dstStart srcStart : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n * w.bytes ≤ mem.size)
    (_hno : checkNoOverlapU64 dstStart srcStart (UInt64.ofNat (n * w.bytes)) = true) :
    runMemCpy w dstStart srcStart n mem =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n mem hsz hfitD hfitS := by
  unfold runMemCpy; dsimp only
  by_cases hn0 : n = 0
  · subst hn0; simp [seqMemCpyBA]
  · have hwPos : 0 < w.bytes := by cases w <;> decide
    have hblF : (n * w.bytes == 0) = false := beq_false_of_ne (Nat.mul_ne_zero hn0 (by omega))
    by_cases hsame : dstStart == srcStart
    · simp only [hsame, Bool.or_true, ↓reduceIte]
      cases beq_iff_eq.mp hsame; exact (seqMemCpyBA_self_eq w dstStart.toNat n mem hsz hfitD).symm
    · simp only [hblF, hsame, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hcond : mem.size < USize.size ∧ dstStart.toNat + n * w.bytes ≤ mem.size ∧
          srcStart.toNat + n * w.bytes ≤ mem.size := ⟨hsz, hfitD, hfitS⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond), memcpyLoopCore_eq_seq]
      exact seqMemCpyBA_congr (u64_toUSize_toNat_of_lt hsz (by omega))
        (u64_toUSize_toNat_of_lt hsz (by omega)) rfl rfl

/-! ## 8. Symbolic Evaluator Trace Lemmas -/
@[expose] public def NoLoaded (st : MemSymState) : Prop :=
  ∀ v w src, st.slots.getD v .unk ≠ .loaded w src
@[expose] public def AllLoadedEq (st : MemSymState) (wL : MemWidth) (srcL : MemAddrSpec) : Prop :=
  ∀ v w src, st.slots.getD v .unk = .loaded w src → w = wL ∧ src = srcL
public theorem array_getD_setBang {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (x d : α)
    (hi : i < a.size) :
    (a.set! i x).getD j d = if j = i then x else a.getD j d := by
  have hset : a.set! i x = a.set i x hi := by simp [Array.set!, Array.setIfInBounds, hi]
  rw [hset]
  by_cases heq : j = i
  · subst heq; simp [Array.getD, hi]
  · simp only [heq, ↓reduceIte, Array.getD, Array.size_set]
    by_cases hj : j < a.size
    · simp [hj, Array.getElem_set_ne hi hj (Ne.symm heq)]
    · simp [hj]
public theorem setSlot_props {st st' : MemSymState} {d : Slot} {v : MemSymVal} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : st.setSlot d v = some st') :
    d.toNat < ns ∧
    st'.slots.size = ns ∧ st'.written.size = ns ∧
    st'.hasLoad = st.hasLoad ∧ st'.stored = st.stored ∧
    st'.storeWidth? = st.storeWidth? ∧ st'.dstIdx? = st.dstIdx? ∧
    st'.dstAddr? = st.dstAddr? ∧ st'.op? = st.op? ∧
    (∀ j, st'.slots.getD j .unk = if j = d.toNat then v else st.slots.getD j .unk) ∧
    (∀ j, st'.written.getD j false = if j = d.toNat then true else st.written.getD j false) := by
  unfold MemSymState.setSlot at hs
  by_cases hc : (d.toNat < st.slots.size && st.slots.size == st.written.size) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hd : d.toNat < ns := by omega
    have hsetS : st.slots.set! d.toNat v = st.slots.set d.toNat v (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.slots.size by omega]
    have hsetW : st.written.set! d.toNat true = st.written.set d.toNat true (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.written.size by omega]
    refine ⟨hd, by rw [hsetS, Array.size_set]; exact hsz.1,
      by rw [hsetW, Array.size_set]; exact hsz.2, rfl, rfl, rfl, rfl, rfl, rfl,
      fun j => array_getD_setBang st.slots d.toNat j v .unk (by omega),
      fun j => array_getD_setBang st.written d.toNat j true false (by omega)⟩
  · simp [hc] at hs
public theorem memWidth_eq_of_beq {a b : MemWidth} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
public theorem stepMemStore_props {st st' : MemSymState} {w : MemWidth} {dstIdx : Slot}
    {dstAddr : MemAddrSpec} {vSlot : Slot}
    (hs : stepMemStore st w dstIdx dstAddr vSlot = some st') :
    st.stored = false ∧ st'.stored = true ∧
    st'.slots = st.slots ∧ st'.written = st.written ∧ st'.hasLoad = st.hasLoad ∧
    st'.storeWidth? = some w ∧ st'.dstIdx? = some dstIdx ∧ st'.dstAddr? = some dstAddr ∧
    ∃ op, st'.op? = some op ∧
      match st.slots.getD vSlot.toNat .unk with
      | .const c => st.hasLoad = false ∧ op = .memset (.const c)
      | .init sV => st.hasLoad = false ∧ op = .memset (.slot sV)
      | .loaded w' src => st.hasLoad = true ∧ w' = w ∧ op = .memcpy src
      | _ => False := by
  unfold stepMemStore at hs
  cases hst : st.stored with
  | true => simp [hst] at hs
  | false =>
    simp only [hst, Bool.false_eq_true, ↓reduceIte] at hs
    cases hv : st.slots.getD vSlot.toNat .unk <;> simp only [hv] at hs
    case init sV =>
      cases hl : st.hasLoad with | true => simp [hl] at hs | false =>
        simp only [hl, Bool.not_false, ↓reduceIte, Option.some.injEq] at hs; subst hs
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .memset (.slot sV), rfl, ⟨rfl, rfl⟩⟩
    case const c =>
      cases hl : st.hasLoad with | true => simp [hl] at hs | false =>
        simp only [hl, Bool.not_false, ↓reduceIte, Option.some.injEq] at hs; subst hs
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .memset (.const c), rfl, ⟨rfl, rfl⟩⟩
    case loaded w' src =>
      by_cases hc : (st.hasLoad && w' == w) = true; rotate_left; simp [hc] at hs
      simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .memcpy src, rfl,
        ⟨hc.1, memWidth_eq_of_beq hc.2, rfl⟩⟩
    all_goals cases hs
@[expose] public def StepTracePost (ns : Nat) (st st' : MemSymState) : Prop :=
  st'.slots.size = ns ∧ st'.written.size = ns ∧
  (∀ v, st.written.getD v false = true → st'.written.getD v false = true) ∧
  (st.hasLoad = true → st'.hasLoad = true) ∧
  (st.hasLoad = false → st'.hasLoad = true → st'.stored = false) ∧
  (st.stored = true → st'.stored = true ∧ st'.storeWidth? = st.storeWidth? ∧
    st'.dstIdx? = st.dstIdx? ∧ st'.dstAddr? = st.dstAddr? ∧ st'.op? = st.op?) ∧
  (st.hasLoad = false → NoLoaded st → st'.hasLoad = false → NoLoaded st') ∧
  (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL →
    AllLoadedEq st' wL srcL ∧
    (st.stored = false → st'.stored = true →
      st'.storeWidth? = some wL ∧ st'.op? = some (.memcpy srcL)))
public theorem stepMemSym_trace {sIdx : Slot} {st st' : MemSymState} {ins : Instr} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hstep : stepMemSym sIdx st ins = some st') : StepTracePost ns st st' := by
  have hNonLdSet : ∀ {d : Slot} {v : MemSymVal},
      (∀ w src, v ≠ .loaded w src) → st.setSlot d v = some st' → StepTracePost ns st st' :=
    fun hnv hset => by
      obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hop, hgS, hgW⟩ := setSlot_props hsz hset
      refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
        fun h => hhl.trans h, fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
        fun h => ⟨hst.trans h, hsw, hdi, hda, hop⟩,
        fun _ hnl _ u w src => by rw [hgS]; split; exact hnv w src; exact hnl u w src,
        fun wL srcL _ hall => ⟨fun u w src hget => by
          rw [hgS] at hget; split at hget; exact absurd hget (hnv w src); exact hall u w src hget,
          fun hf ht => absurd (hst.symm.trans ht) (by simp [hf])⟩⟩
  have hCopySet : ∀ {d : Slot} {a : Nat},
      st.setSlot d (st.slots.getD a .unk) = some st' → StepTracePost ns st st' :=
    fun hset => by
      obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hop, hgS, hgW⟩ := setSlot_props hsz hset
      refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
        fun h => hhl.trans h, fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
        fun h => ⟨hst.trans h, hsw, hdi, hda, hop⟩,
        fun _ hnl _ u w src => by rw [hgS]; split; exact hnl _ w src; exact hnl u w src,
        fun wL srcL _ hall => ⟨fun u w src hget => by
          rw [hgS] at hget; split at hget; exact hall _ w src hget; exact hall u w src hget,
          fun hf ht => absurd (hst.symm.trans ht) (by simp [hf])⟩⟩
  have hLdSet : ∀ {d : Slot} {w : MemWidth} {addr : MemAddrSpec},
      st.stored = false → st.hasLoad = false →
      MemSymState.setSlot { st with hasLoad := true } d (.loaded w addr) = some st' →
      StepTracePost ns st st' := fun hst0 hhl0 hset => by
    obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hop, _, hgW⟩ :=
      setSlot_props (st := { st with hasLoad := true }) hsz hset
    refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
      fun _ => hhl, fun _ _ => hst.trans hst0, fun h => ⟨hst.trans h, hsw, hdi, hda, hop⟩,
      fun _ _ hhlF => absurd hhl (by simp [hhlF]),
      fun _ _ hhlT => absurd hhlT (by simp [hhl0])⟩
  have hStore : ∀ {w : MemWidth} {dstIdx : Slot} {dstAddr : MemAddrSpec} {vSlot : Slot},
      stepMemStore st w dstIdx dstAddr vSlot = some st' → StepTracePost ns st st' :=
    fun {w dstIdx dstAddr vSlot} hst => by
    obtain ⟨hst0, _, hsl, hwr, hhl, hsw, _, _, op, hop, hmatch⟩ := stepMemStore_props hst
    refine ⟨by rw [hsl]; exact hsz.1, by rw [hwr]; exact hsz.2,
      fun u hu => by rw [hwr]; exact hu, fun h => hhl.trans h,
      fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
      fun h => absurd h (by simp [hst0]),
      fun _ hnl _ u w' src' => by rw [hsl]; exact hnl u w' src',
      fun wL srcL hhlT hall => ⟨fun u w' src' hget => by
          rw [hsl] at hget; exact hall u w' src' hget,
        fun _ _ => by
          cases hv : st.slots.getD vSlot.toNat .unk with
          | init _ => simp only [hv] at hmatch; exact absurd hhlT (by simp [hmatch.1])
          | const _ => simp only [hv] at hmatch; exact absurd hhlT (by simp [hmatch.1])
          | loaded w' src' =>
            simp only [hv] at hmatch
            obtain ⟨rfl, rfl⟩ := hall vSlot.toNat w' src' hv
            rw [hsw, hop, hmatch.2.2, hmatch.2.1]; exact ⟨rfl, rfl⟩
          | _ => simp only [hv] at hmatch⟩⟩
  unfold stepMemSym at hstep
  split at hstep
  · rename_i d a; split at hstep; rotate_left; cases hstep
    rename_i hlt; exact hCopySet (d := d) (a := a.toNat) (by simpa [Array.getD, hlt] using hstep)
  · rename_i d a; split at hstep; rotate_left; cases hstep
    rename_i hlt; exact hCopySet (d := d) (a := a.toNat) (by simpa [Array.getD, hlt] using hstep)
  · exact hNonLdSet (fun _ _ h => by cases h) hstep
  · split at hstep
    · exact hNonLdSet (fun _ _ h => by cases h) hstep
    · rename_i w src hv; split at hstep; rotate_left; cases hstep
      exact hCopySet (by rw [hv]; exact hstep)
    · cases hstep
  · split at hstep; rotate_left; cases hstep
    dsimp only at hstep; split at hstep; cases hstep
    split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  · split at hstep; rotate_left; cases hstep
    dsimp only at hstep; split at hstep; cases hstep
    split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  · dsimp only at hstep; split at hstep
    · split at hstep
      · exact hNonLdSet (fun _ _ h => by cases h) hstep
      · exact hNonLdSet (fun _ _ h => by cases h) hstep
      · split at hstep
        · exact hNonLdSet (fun _ _ h => by cases h) hstep
        · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
      · cases hstep
    · split at hstep; rotate_left; cases hstep
      split at hstep
      · split at hstep
        · exact hNonLdSet (fun _ _ h => by cases h) hstep
        · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
      · cases hstep
  · split at hstep
    · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
    · split at hstep; rotate_left; cases hstep
      split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  all_goals
    first
    | (split at hstep; rotate_left; cases hstep
       rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
       split at hstep; rotate_left; cases hstep
       split at hstep <;> first | exact hLdSet hc.1.1 hc.1.2 hstep | cases hstep)
    | (split at hstep <;> first | exact hStore hstep | cases hstep)
    | cases hstep
public theorem evalMemBody_trace {fnEntry : Nat} {slice : Array Instr} {sIdx : Slot}
    {stopOff : Nat} {stopAtExact : Bool} {fuel cur ns : Nat} {st stEnd : MemSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (heval : evalMemBody fnEntry slice sIdx stopOff stopAtExact fuel cur st = some stEnd) :
    stEnd.slots.size = ns ∧ stEnd.written.size = ns ∧
    (∀ v, st.written.getD v false = true → stEnd.written.getD v false = true) ∧
    (st.hasLoad = true → stEnd.hasLoad = true) ∧
    (st.stored = true → stEnd.stored = true ∧ stEnd.storeWidth? = st.storeWidth? ∧
      stEnd.dstIdx? = st.dstIdx? ∧ stEnd.dstAddr? = st.dstAddr? ∧ stEnd.op? = st.op?) ∧
    (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL → st.stored = false →
      stEnd.stored = true → stEnd.storeWidth? = some wL ∧ stEnd.op? = some (.memcpy srcL)) := by
  induction fuel generalizing cur st with
  | zero => simp [evalMemBody] at heval
  | succ f ih =>
    unfold evalMemBody at heval; split at heval
    · simp only [Option.some.injEq] at heval; subst heval
      exact ⟨hsz.1, hsz.2, fun _ h => h, fun h => h,
        fun h => ⟨h, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ hf ht => absurd ht (by simp [hf])⟩
    split at heval; cases heval
    split at heval
    · cases heval
    · split at heval; rotate_left; cases heval
      simp only [Option.some.injEq] at heval; subst heval
      exact ⟨hsz.1, hsz.2, fun _ h => h, fun h => h,
        fun h => ⟨h, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ hf ht => absurd ht (by simp [hf])⟩
    · split at heval; cases heval
      rename_i st1 hst
      obtain ⟨hsz1, hsz2, hwr, hhl, _, hstM, _, hallM⟩ := stepMemSym_trace hsz hst
      obtain ⟨he1, he2, heWr, heHl, heSt, heAll⟩ := ih ⟨hsz1, hsz2⟩ heval
      refine ⟨he1, he2, fun v hv => heWr v (hwr v hv), fun h => heHl (hhl h),
        fun h => by
          obtain ⟨hs1, hsw1, hdi1, hda1, hop1⟩ := hstM h
          obtain ⟨hs2, hsw2, hdi2, hda2, hop2⟩ := heSt hs1
          exact ⟨hs2, hsw2.trans hsw1, hdi2.trans hdi1, hda2.trans hda1, hop2.trans hop1⟩,
        fun wL srcL hhl0 hall0 hst0 hstE => by
          obtain ⟨hall1, hst1⟩ := hallM wL srcL hhl0 hall0
          cases hst1b : st1.stored with
          | true =>
            obtain ⟨hsw1, hop1⟩ := hst1 hst0 hst1b; obtain ⟨_, hsw2, _, _, hop2⟩ := heSt hst1b
            exact ⟨hsw2.trans hsw1, hop2.trans hop1⟩
          | false => exact heAll wL srcL (hhl hhl0) hall1 hst1b hstE⟩

/-! ## 9. Pure Descriptor, `UInt64`, and Validator Unpacking Lemmas -/
public theorem u64_and_all1 (x : UInt64) : x &&& 0xffffffffffffffff = x :=
  UInt64.toNat.inj (by rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 64 - 1) = x.toNat
                       rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt])
public theorem u64_shl0 (x : UInt64) : x <<< 0 = x :=
  UInt64.toNat.inj (by rw [UInt64.toNat_shiftLeft]; change (x.toNat <<< 0) % 2 ^ 64 = x.toNat
                       rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt x.toNat_lt])
public theorem u64_mul4_eq_shl2 (x : UInt64) : x * (4 : UInt64) = x <<< 2 :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_mul, UInt64.toNat_shiftLeft]
    change (x.toNat * 4) % 2 ^ 64 = (x.toNat <<< 2) % 2 ^ 64; rw [Nat.shiftLeft_eq])
public theorem u64_mul8_eq_shl3 (x : UInt64) : x * (8 : UInt64) = x <<< 3 :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_mul, UInt64.toNat_shiftLeft]
    change (x.toNat * 8) % 2 ^ 64 = (x.toNat <<< 3) % 2 ^ 64; rw [Nat.shiftLeft_eq])
public theorem u64_not_lt_iff_le (a b : UInt64) : ¬ (a < b) ↔ b ≤ a := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega
public theorem u64_not_le_iff_lt (a b : UInt64) : ¬ (a ≤ b) ↔ b < a := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega
public theorem usize_ofNat_eq_u64_toUSize {x : UInt64} (h : x.toUSize.toNat = x.toNat) :
    x.toUSize = USize.ofNat x.toNat := by
  apply USize.toNat.inj
  have hlt : x.toUSize.toNat < 2 ^ System.Platform.numBits := x.toUSize.toFin.isLt
  rw [h]; change x.toNat = x.toNat % 2 ^ System.Platform.numBits
  exact (Nat.mod_eq_of_lt (by omega)).symm
public theorem u64_shl_width_eq (w : MemWidth) (n : UInt64) (h : n.toNat * w.bytes < 2 ^ 64) :
    n <<< w.shift.toUInt64 = UInt64.ofNat (n.toNat * w.bytes) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, u64_shl_width_toNat n w h]
public theorem loadWidthBA_mask {w : MemWidth} {mem : ByteArray} {off : USize}
    (hfit : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) :
    loadWidthBA w mem off hfit hsz &&& w.loadMask = loadWidthBA w mem off hfit hsz := by
  cases w with
  | w1 =>
    have hlt : (loadWidthBA .w1 mem off hfit hsz).toNat < 2 ^ 8 := by
      unfold loadWidthBA ld1; rw [UInt8.toNat_toUInt64]
      exact (mem.uget off (by simp [MemWidth.bytes] at hfit; omega)).toBitVec.isLt
    apply UInt64.toNat.inj; rw [UInt64.toNat_and]
    change _ &&& (2 ^ 8 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  | w4 =>
    have hlt : (loadWidthBA .w4 mem off hfit hsz).toNat < 2 ^ 32 := by
      unfold loadWidthBA ld4; rw [UInt32.toNat_toUInt64]
      exact (mem.ugetUInt32LE off (by simp [MemWidth.bytes] at hfit; omega)).toBitVec.isLt
    apply UInt64.toNat.inj; rw [UInt64.toNat_and]
    change _ &&& (2 ^ 32 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  | w8 => exact u64_and_all1 _
public theorem ofFn_init_getD (ns v : Nat) :
    (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).getD v .unk =
      if v < ns then .init (UInt16.ofNat v) else .unk := by
  by_cases hv : v < ns <;> simp [Array.getD, Array.size_ofFn, hv]
public theorem getD_ne_unk_lt {a : Array MemSymVal} {s : Slot}
    (hne : a.getD s.toNat .unk ≠ .unk) : s.toNat < a.size :=
  Nat.lt_of_not_ge fun h => hne (by simp [Array.getD, show ¬ s.toNat < a.size by omega])
public theorem ite_some_eq_some {α : Type} {c : Bool} {a b : α}
    (h : (if c = true then some a else none) = some b) : c = true ∧ a = b := by
  cases c <;> simp at h; exact ⟨rfl, h⟩
public theorem findMemRotLatchAux_sound {fnEntry hdr fuel cur : Nat} {slice : Array Instr}
    {linfo : MemRotLatchInfo} (hf : findMemRotLatchAux fnEntry slice hdr fuel cur = some linfo) :
    ∃ latch, matchMemRotLatch? fnEntry slice hdr latch = some linfo := by
  induction fuel generalizing cur with
  | zero => simp [findMemRotLatchAux] at hf
  | succ _ ih =>
    unfold findMemRotLatchAux at hf; cases hm : matchMemRotLatch? fnEntry slice hdr cur with
    | some _ => simp [hm] at hf; subst hf; exact ⟨cur, hm⟩
    | none => simp only [hm] at hf; exact ih hf
public theorem matchMemRotLatch?_latch_lt {fnEntry hdr latch : Nat} {slice : Array Instr}
    {linfo : MemRotLatchInfo} (hm : matchMemRotLatch? fnEntry slice hdr latch = some linfo) :
    linfo.latchOff < slice.size := by
  unfold matchMemRotLatch? at hm; split at hm; rotate_left; cases hm
  split at hm <;> try cases hm
  all_goals
    split at hm; rotate_left; cases hm; rename_i hc
    first
    | (cases Option.some.inj hm
       simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; dsimp only; omega)
    | (split at hm; rotate_left; cases hm; split at hm; rotate_left; cases hm
       cases Option.some.inj hm
       simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; dsimp only; omega)
public theorem memAddrSpec_eq_of_beq {a b : MemAddrSpec} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  change ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && (a4 == b4)))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
public theorem memKernelOp_eq_of_beq {a b : MemKernelOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · rename_i va vb; cases va <;> cases vb <;> try cases h
    · change (_ == _) = true at h
      exact congrArg (MemKernelOp.memset ∘ MemValSrc.const) (beq_iff_eq.mp h)
    · change (_ == _) = true at h
      exact congrArg (MemKernelOp.memset ∘ MemValSrc.slot) (beq_iff_eq.mp h)
  · exact congrArg MemKernelOp.memcpy (memAddrSpec_eq_of_beq h)
public theorem memLim_eq_of_beq {a b : MemLim} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · change (_ == _) = true at h; exact congrArg MemLim.slot (beq_iff_eq.mp h)
  · change (_ == _) = true at h; exact congrArg MemLim.imm (beq_iff_eq.mp h)
public theorem memKernelDesc_eq_of_beq {a b : MemKernelDesc} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
  change ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && ((a4 == b4) && ((a5 == b5) &&
    ((a6 == b6) && ((a7 == b7) && ((a8 == b8) && ((a9 == b9) && ((a10 == b10) &&
    ((a11 == b11) && ((a12 == b12) && (a13 == b13))))))))))))) = true at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rw [memWidth_eq_of_beq h1, memKernelOp_eq_of_beq h2, memAddrSpec_eq_of_beq h3, beq_iff_eq.mp h4,
    beq_iff_eq.mp h5, memLim_eq_of_beq h6, beq_iff_eq.mp h7, beq_iff_eq.mp h8, beq_iff_eq.mp h9,
    beq_iff_eq.mp h10, beq_iff_eq.mp h11, beq_iff_eq.mp h12, beq_iff_eq.mp h13]
public structure ValidMemDesc (ns : Nat) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : MemSymState) (desc : MemKernelDesc) : Prop where
  nsPos : 0 < ns
  nsLe : ns ≤ 65536
  stored : st.stored = true
  swEq : st.storeWidth? = some desc.width
  diEq : st.dstIdx? = some (desc.sDstIdx?.getD sIdx)
  daEq : st.dstAddr? = some desc.dst
  opEq : st.op? = some desc.op
  sIdxEq : desc.sIdx = sIdx
  limEq : desc.lim = lim
  inclEq : desc.inclusive = inclusive
  rotEq : desc.isRotated = isRotated
  hdrEq : desc.headerOff = hdr
  bodyEq : desc.bodyOff = bodyOff
  exitEq : desc.exitOff = exitOff
  sIdxLt : sIdx.toNat < ns
  sIdxNext : st.slots.getD sIdx.toNat .unk = .nextIdx sIdx desc.idx32
  dstIdxProp : desc.sDstIdx? = none ∨ ∃ sO, desc.sDstIdx? = some sO ∧ sO ≠ sIdx ∧
    sO.toNat < ns ∧ st.slots.getD sO.toNat .unk = .nextIdx sO desc.idx32
  hCmpOk : ∀ hc, hCmp? = some hc → hc.toNat < ns ∧ hc ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → hc ≠ sO) ∧ (∀ sL, lim = .slot sL → hc ≠ sL)
  fixUnrot : isRotated = false → desc.constFixup? = none
  fixOk : ∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC.toNat < ns ∧ sC ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO) ∧ st.written.getD sC.toNat false = true ∧
    st.slots.getD sC.toNat .unk = .const cVal ∧ (liveIn.getD hdr #[]).getD sC.toNat false = false
  hdrLiveSz : (liveIn.getD hdr #[]).size = ns
  exitLiveSz : (liveIn.getD exitOff #[]).size = ns
  wrSz : st.written.size = ns
  slSz : st.slots.size = ns
  limInv : memLimInvariant lim st.written ns = true
  dstInv : memAddrInvariant desc.dst st.written ns = true
  opInv : memOpInvariant desc.op st.written ns = true
  wrLiveOk : ∀ v, v < ns → st.written.getD v false = false ∨ v = sIdx.toNat ∨
    (∃ sO, desc.sDstIdx? = some sO ∧ v = sO.toNat) ∨
    (∃ sC cVal, desc.constFixup? = some (sC, cVal) ∧ v = sC.toNat) ∨
    ((liveIn.getD hdr #[]).getD v false = false ∧ (liveIn.getD exitOff #[]).getD v false = false)
public theorem ValidMemDesc.lim_lt {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sL, lim = .slot sL → sL.toNat < ns := fun sL hL => by
  have h := hv.limInv; rw [hL] at h
  unfold memLimInvariant at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
public theorem ValidMemDesc.dstIdx_ne {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx := fun sO hO => by
  rcases hv.dstIdxProp with hN | ⟨_, hS, hne, _, _⟩
  · rw [hN] at hO; cases hO
  · rw [hS] at hO; cases Option.some.inj hO; exact hv.sIdxEq.symm ▸ hne
private theorem beq_nextIdx_eq {v : MemSymVal} {s : Slot} {b : Bool}
    (h : (v == .nextIdx s b) = true) : v = .nextIdx s b := by
  cases v with
  | nextIdx s' b' => change (s' == s && b' == b) = true at h
                     simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | _ => cases h
private theorem beq_const_eq {v : MemSymVal} {c : UInt64} (h : (v == .const c) = true) :
    v = .const c := by
  cases v with | const c' => change (c' == c) = true at h; rw [beq_iff_eq.mp h] | _ => cases h
private theorem memAllBelow_mp {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ hi; cases hi
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi; by_cases he : i = k; · subst he; exact h.2
    exact ih h.1 i (by omega)
public theorem validateMemState_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {st : MemSymState} {desc : MemKernelDesc}
    (hv : validateMemState fn liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated hCmp? st =
      some desc) :
    ValidMemDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? st desc := by
  unfold validateMemState at hv; dsimp only at hv
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat || !st.stored) = true
  · simp [hpre] at hv
  simp only [Bool.eq_false_iff.mpr hpre, Bool.false_eq_true, ↓reduceIte] at hv
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', not_or] at hpre
  have hstT : st.stored = true := by cases h : st.stored <;> simp_all
  cases hsw : st.storeWidth? with | none => simp [hsw] at hv | some w =>
  cases hdi : st.dstIdx? with | none => simp [hsw, hdi] at hv | some dstIdx =>
  cases hda : st.dstAddr? with | none => simp [hsw, hdi, hda] at hv | some dstAddr =>
  cases hop : st.op? with | none => simp [hsw, hdi, hda, hop] at hv | some op =>
  simp only [hsw, hdi, hda, hop] at hv
  cases hnx : st.slots.getD sIdx.toNat .unk with
  | nextIdx si b32 =>
    simp only [hnx] at hv; by_cases hsi : (si == sIdx) = true; rotate_left; simp [hsi] at hv
    simp only [hsi, ↓reduceIte] at hv; have rflSi : si = sIdx := beq_iff_eq.mp hsi; subst si
    split at hv; cases hv
    rename_i sDstIdx? hsd
    have hdstProp : sDstIdx?.getD sIdx = dstIdx ∧ (sDstIdx? = none ∨ ∃ sO, sDstIdx? = some sO ∧
        sO ≠ sIdx ∧ sO.toNat < fn.numSlots.toNat ∧ st.slots.getD sO.toNat .unk = .nextIdx sO b32)
        := by
      by_cases heqI : (dstIdx == sIdx) = true
      · simp only [heqI, ↓reduceIte, Option.some.injEq] at hsd; subst hsd
        exact ⟨(beq_iff_eq.mp heqI).symm, Or.inl rfl⟩
      simp only [Bool.eq_false_iff.mpr heqI, Bool.false_eq_true, ↓reduceIte] at hsd
      cases op with | memset _ => cases hsd | memcpy _ =>
      by_cases hcO : (st.slots.getD dstIdx.toNat .unk == .nextIdx dstIdx b32 &&
          dstIdx.toNat < fn.numSlots.toNat) = true
      · simp only [hcO, ↓reduceIte, Option.some.injEq] at hsd; subst hsd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcO
        exact ⟨rfl, Or.inr ⟨dstIdx, rfl, fun h => heqI (beq_iff_eq.mpr h), hcO.2,
          beq_nextIdx_eq hcO.1⟩⟩
      · simp only [Bool.eq_false_iff.mpr hcO, Bool.false_eq_true, ↓reduceIte] at hsd; cases hsd
    obtain ⟨hcond, rfl⟩ := ite_some_eq_some hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hILt, hCmpB⟩, hFixB⟩, hHL⟩, hEL⟩, hWr⟩, hSl⟩,
      hLimI⟩, hDstI⟩, hOpI⟩, hAll⟩
    refine ⟨Nat.pos_of_ne_zero hpre.1.1, Nat.le_of_not_lt hpre.1.2, hstT, hsw,
      by dsimp only; rw [hdstProp.1]; exact hdi, hda, hop, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hILt, hnx, hdstProp.2, ?_, fun hf => by simp [hf], ?_, hHL, hEL, hWr, hSl,
      hLimI, hDstI, hOpI, ?_⟩
    · intro hc hEq; subst hEq
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hCmpB
      exact ⟨hCmpB.1.1.2, hCmpB.1.1.1,
        fun sO hO => by dsimp only at hO; rw [hO] at hCmpB; exact bne_iff_ne.mp hCmpB.1.2,
        fun sL hL => by rw [hL] at hCmpB; exact bne_iff_ne.mp hCmpB.2⟩
    · intro sC cVal hEq; dsimp only at hEq; rw [hEq] at hFixB
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hFixB
      exact ⟨hFixB.1.1.1.1.1, hFixB.1.1.1.1.2,
        fun sO hO => by dsimp only at hO; rw [hO] at hFixB; exact bne_iff_ne.mp hFixB.1.1.1.2,
        hFixB.1.1.2, beq_const_eq hFixB.1.2, hFixB.2⟩
    · intro v hvL; have hP := memAllBelow_mp hAll v hvL
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hP
      rcases hP with (((h1 | h2) | h3) | h4) | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left; cases hsd2 : sDstIdx? with
        | none => simp [hsd2] at h3
        | some sO => rw [hsd2] at h3; exact ⟨sO, rfl, beq_iff_eq.mp h3⟩
      · right; right; right; left
        cases hcf : (if isRotated = true then findConstFixup fn.numSlots.toNat st
            (liveIn.getD hdr #[]) (liveIn.getD exitOff #[]) sIdx sDstIdx? else none) with
        | none => rw [hcf] at h4; cases h4
        | some p => rw [hcf] at h4; exact ⟨p.1, p.2, rfl, beq_iff_eq.mp h4⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | _ => simp [hnx] at hv

end LeanQbe.T.FastInterp
