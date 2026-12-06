/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Shared FFI Buffer Primitives (`BvDecideQbe.FFIUtil`)

Header-free `@[extern c inline]` scratch-buffer allocation and raw pointer
inspection shared across `FFI.lean`, `AriscaFFI.lean`, and `CecFFI.lean`.
-/

set_option autoImplicit false

namespace BvDecideQbe.FFIUtil

/-- Allocate an unzeroed scratch `ByteArray` of `n` bytes (lazy page commit). -/
@[extern c inline "lean_alloc_sarray(1, #1, #1)"]
public opaque allocWorkBuf (n : USize) : ByteArray

/-- Return the raw data pointer address of `buf` (for reuse/exclusivity testing). -/
@[extern c inline "lean_io_result_mk_ok(lean_box_usize((size_t)lean_sarray_cptr(#1)))"]
public opaque byteArrayPtr (buf : @& ByteArray) : IO USize

end BvDecideQbe.FFIUtil
