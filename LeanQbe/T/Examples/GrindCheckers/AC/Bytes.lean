/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Wire

/-!
# `GrindCheckers.AC.Bytes`: 32-bit word arrays, byte buffers, and `SizedBytes` streams

Re-exports the shared 32-bit word-array and `SizedBytes` stream bridges from
`LeanQbe.T.Examples.GrindCheckers.Common.Wire32` into `GrindCheckers.AC`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

export Common (exists_words32 array32_eq_bytes littleEndian_bytesOf32_eq_stream32
  sizedBytes_eq_stream32_add bytes_split_at array32_split4 array32_join4_to_bytes)

end LeanQbe.T.Examples.GrindCheckers.AC
