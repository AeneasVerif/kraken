/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Shared FFI Buffer & Binary Header Primitives (`BvDecideQbe.FFIUtil`)

Header-free `@[extern c inline]` scratch-buffer allocation and raw pointer inspection used by
`FFI.lean` (`bv_solve_bytes`), plus shared little-endian `UInt32` and `BVP1` header helpers
reused across `FFI.lean` and `AriscaRunExec.lean`.
-/

set_option autoImplicit false

namespace BvDecideQbe.FFIUtil

/-- Allocate an unzeroed scratch `ByteArray` of `n` bytes (lazy page commit). -/
@[extern c inline "lean_alloc_sarray(1, #1, #1)"]
public opaque allocWorkBuf (n : USize) : ByteArray

/-- Return the raw data pointer address of `buf` (for reuse/exclusivity testing). -/
@[extern c inline "lean_io_result_mk_ok(lean_box_usize((size_t)lean_sarray_cptr(#1)))"]
public opaque byteArrayPtr (buf : @& ByteArray) : IO USize

/-- Canonical `BVP1` magic header word (`"BVP1"` little-endian). -/
@[expose] public def bvp1Magic : UInt32 := 0x31505642

/-- Canonical `BVP1` format version (`1`). -/
@[expose] public def bvp1Version : UInt32 := 1

/-- Read a little-endian `UInt32` from `ba` at byte offset `off`, returning `0` if out of bounds. -/
@[inline, expose] public def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 ≤ ba.size then
    let b0 := (ba.get! off).toUInt32
    let b1 := (ba.get! (off + 1)).toUInt32
    let b2 := (ba.get! (off + 2)).toUInt32
    let b3 := (ba.get! (off + 3)).toUInt32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  else
    0

/-- Check whether `prog` starts with a valid word-aligned `BVP1` v1 header (`>= 32` bytes). -/
@[expose] public def hasValidBvp1Header (prog : ByteArray) : Bool :=
  prog.size >= 32 && (prog.size &&& 3) == 0 &&
    readU32LE prog 0 == bvp1Magic && readU32LE prog 4 == bvp1Version

end BvDecideQbe.FFIUtil
