/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Prelude.Main

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-- Target architecture parameters (`spec/prelude/target.md`). -/
class Target (T : Type) where
  PTR_SIZE : Size
  PTR_ALIGN : Align
  INT_MAX_ALIGN : Align
  ENDIANNESS : Endianness
  MAX_ATOMIC_SIZE : Size
  valid_size : Size → Bool

namespace Target

@[inline] def ptrSize (T : Type) [t : Target T] : Size := t.PTR_SIZE
@[inline] def ptrAlign (T : Type) [t : Target T] : Align := t.PTR_ALIGN
@[inline] def intMaxAlign (T : Type) [t : Target T] : Align := t.INT_MAX_ALIGN
@[inline] def endianness (T : Type) [t : Target T] : Endianness := t.ENDIANNESS
@[inline] def maxAtomicSize (T : Type) [t : Target T] : Size := t.MAX_ATOMIC_SIZE
@[inline] def validSize (T : Type) [t : Target T] (s : Size) : Bool := t.valid_size s

end Target

/-- 64-bit little-endian x86_64 target used for standard testing. -/
inductive X86_64 where
  | mk
  deriving Repr, BEq, DecidableEq, Inhabited

instance : Target X86_64 where
  PTR_SIZE := Size.fromBytesConst 8
  PTR_ALIGN := ⟨3⟩ -- 8 bytes = 2^3
  INT_MAX_ALIGN := ⟨4⟩ -- 16 bytes = 2^4
  ENDIANNESS := .LittleEndian
  MAX_ATOMIC_SIZE := Size.fromBytesConst 8
  valid_size size := SpecInt.inBounds size.bytes .Signed (Size.fromBytesConst 8)

end

public section

private example : ((Target.ptrSize X86_64).bits == 64) = true := by decide
private example : ((Target.ptrAlign X86_64).bytes == 8) = true := by decide
private example : ((Target.intMaxAlign X86_64).bytes == 16) = true := by decide
private example : (Target.validSize X86_64 (Size.fromBytesConst 1024)) = true := by decide
private example : (!(Target.validSize X86_64 (Size.fromBytesConst (2^63)))) = true := by decide

end

end MiniRust
