/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec

/-!
# Vibesat Determinism Placement & Scalar Specification (`Vibesat.DetReloc.SolverSpec`)

Instantiates `LeanQbe.T.Det.ClaimTypes`'s generic `DetPlacementSpec` / `DetScalarMask` for
Vibesat work buffers (extending `kissatScalarMask` with the dynamic trailing
`WasmVmCtx.mem_base` slot `[vibesatVmBaseOff wlen, +8)` when `1048576 ≤ wlen`), exporting
backwards-compatible `vibesatVmBaseOff`, `isVibesatScalarOff`, and `vibesatScalarBytesEq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.DetReloc

@[expose] public section

/-- Byte offset of the 8-byte `WasmVmCtx.mem_base` pointer (`vm[0]`) inside a Vibesat work buffer
of length `wlen` when `1048576 ≤ wlen` (`(wlen - 32) & ~31`). -/
def vibesatVmBaseOff (wlen : Nat) : Nat := ((wlen - 32) / 32) * 32

/-- Scalar mask for Vibesat work buffers: excludes the `42` Kissat `FullHdr` slots in
`[2304, 3456)` plus the dynamic `WasmVmCtx.mem_base` slot `[vibesatVmBaseOff wlen, +8)` when
`1048576 ≤ wlen`. -/
def vibesatScalarMask : DetScalarMask :=
  { kissatScalarMask with
    dynMinLen := 1048576
    dynSlotOff := vibesatVmBaseOff
    hasDynSlot := true }

/-- Parametric 2-buffer placement specification for Vibesat (`(inPtr, workPtr)` with `workPtr`
64-byte aligned and `vibesatScalarMask`). -/
def vibesatPlacementSpec : DetPlacementSpec :=
  DetPlacementSpec.twoBuf 64 vibesatScalarMask

/-- True iff byte offset `off` inside a Vibesat work buffer of length `wlen` holds a scalar byte:
every byte outside the `42` `FullHdr` pointer slots in `[2304, 3456)` AND (when `1048576 ≤ wlen`)
outside the 8-byte `WasmVmCtx.mem_base` slot `[vibesatVmBaseOff wlen, +8)` (definitionally
`vibesatScalarMask.isScalar wlen off`). -/
def isVibesatScalarOff (wlen off : Nat) : Bool :=
  isKissatScalarOff off &&
  !(1048576 ≤ wlen && vibesatVmBaseOff wlen ≤ off && off < vibesatVmBaseOff wlen + 8)

/-- Bytewise equality on all scalar output bytes of a Vibesat work buffer (definitionally
`DetScalarBytesEq vibesatScalarMask w1 w2`). -/
def vibesatScalarBytesEq (w1 w2 : List UInt8) : Prop :=
  w1.length = w2.length ∧
  ∀ off < w1.length, isVibesatScalarOff w1.length off = true → w1[off]? = w2[off]?

end

public section

theorem isVibesatScalarOff_eq_mask (wlen off : Nat) :
    isVibesatScalarOff wlen off = vibesatScalarMask.isScalar wlen off := rfl

theorem vibesatScalarBytesEq_eq_detScalarBytesEq (w1 w2 : List UInt8) :
    vibesatScalarBytesEq w1 w2 = DetScalarBytesEq vibesatScalarMask w1 w2 := rfl

theorem vibesatScalarBytesEq_refl (w : List UInt8) : vibesatScalarBytesEq w w :=
  DetScalarBytesEq.refl vibesatScalarMask w

theorem vibesatScalarBytesEq_symm {w1 w2 : List UInt8} (h : vibesatScalarBytesEq w1 w2) :
    vibesatScalarBytesEq w2 w1 :=
  DetScalarBytesEq.symm (mask := vibesatScalarMask) h

theorem vibesatScalarBytesEq_trans {w1 w2 w3 : List UInt8}
    (h12 : vibesatScalarBytesEq w1 w2) (h23 : vibesatScalarBytesEq w2 w3) :
    vibesatScalarBytesEq w1 w3 :=
  DetScalarBytesEq.trans (mask := vibesatScalarMask) h12 h23

theorem vibesatScalarBytesEq_of_kissatScalarBytesEq {w1 w2 : List UInt8}
    (h : kissatScalarBytesEq w1 w2) : vibesatScalarBytesEq w1 w2 :=
  DetScalarBytesEq.of_mono (m1 := kissatScalarMask) (m2 := vibesatScalarMask)
    (fun _ hsc => ((Bool.and_eq_true _ _).mp hsc).1) h

end

end LeanQbe.T.Examples.Vibesat.DetReloc
