/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.Mem

/-!
# Shared Constants & Pure Helpers for `Spec.Float64`

Pure constants and postcondition helpers shared by `Spec/Float64/*.lean`
(`0` `Src.*`, `0` `Proof.*`, `0` `: Spec` declarations).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- `M6HdrExt` word index of `watermark4` (`M6W_WM_BASE + 4 = 24 + 4 = 28`, byte offset `224`). -/
@[expose] def wm4Word : Nat := 25

/-- Byte offset (`200`) of `watermark4` from the start of `M6HdrExt`. -/
@[expose] def wm4ByteOff : BitVec 64 := 200#64

/-- Pure MSB index bound returned by `f64u_msb64(x)` when `x ≠ 0`. -/
@[expose] def MsbBound (x r : BitVec 64) : Prop :=
  x ≠ 0#64 → r.toNat < 64 ∧ 2 ^ r.toNat ≤ x.toNat ∧ x.toNat < 2 ^ (r.toNat + 1)

/-- Read `watermark4` from `M6HdrExt` when initialized (`ext[0]? = some m6Magic`), else `0`. -/
@[expose] def wm4Read (ext : List (BitVec 64)) : BitVec 64 :=
  if ext[0]? = some m6Magic then (ext[wm4Word]?.getD 0#64) >>> 32#64 else 0#64

/-- Write `watermark4` to `M6HdrExt` when initialized (`ext[0]? = some m6Magic`), else no-op. -/
@[expose] def wm4Write (ext : List (BitVec 64)) (v : BitVec 64) : List (BitVec 64) :=
  if ext[0]? = some m6Magic then
    ext.set wm4Word
      (((ext[wm4Word]?.getD 0#64) &&& 0xFFFFFFFF#64) |||
        ((v &&& 0xFFFFFFFF#64) <<< 32#64))
  else ext

end LeanQbe.T.Examples.Kissat.Spec.Float64
