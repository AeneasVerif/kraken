/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.ClaimTypes

/-!
# Kissat Determinism Placement & Scalar Specification (`Kissat.DetReloc.SolverSpec`)

Instantiates `LeanQbe.T.Det.ClaimTypes`'s generic `DetPlacementSpec` / `DetScalarMask` /
`DetSliceSpec` abstractions for Kissat (`42` `FullHdr` pointer slots inside `[2304, 3456)`,
`mv@2304`, `valsPtr@2368`, and 64-byte-aligned 2-buffer `kissatPlacementSpec`), exporting
backwards-compatible `DetBuffersOk`, `extractSolverModel`, `kissatHdrPtrSlots`,
`isKissatScalarOff`, and `kissatScalarBytesEq` with `0` lemma/proof imports (M1-clean).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T

@[expose] public section

/-- Exact `42` 8-byte slot indices inside `FullHdr` (`[0, 144)`, starting at work-buffer byte
`2304`) holding absolute buffer pointers (`d.cur` at slot `2`, plus the `41` `R_DATA` array
pointers). -/
def kissatHdrPtrSlots : List Nat :=
  [2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
   25, 26, 27, 28, 29, 30,
   45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
   100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 117]

/-- Scalar mask for Kissat work buffers (masks out the `42` `FullHdr` pointer slots inside
`[2304, 3456)`). -/
def kissatScalarMask : DetScalarMask :=
  { ptrRangeLo := 2304, ptrRangeHi := 3456, ptrSlots := kissatHdrPtrSlots }

/-- SAT model slice specification for Kissat/Vibesat/Bitblast (`mv` at `+2304`, `valsPtr` at
`+2368`, `2` bytes per variable entry). -/
def kissatModelSpec : DetSliceSpec :=
  { lenOff := 2304, ptrOff := 2368, elemBytes := 2 }

/-- Parametric 2-buffer placement specification for Kissat (`(inPtr, workPtr)` with `workPtr`
64-byte aligned and `kissatScalarMask`). -/
def kissatPlacementSpec : DetPlacementSpec :=
  DetPlacementSpec.twoBuf 64 kissatScalarMask

/-- Placement admissibility for Kissat/Vibesat/Bitblast two-buffer entrypoints `(inPtr, workPtr)`
instantiated from `DetPlacementOk kissatPlacementSpec`. -/
def DetBuffersOk (inPtr workPtr : BitVec 64) (inLen workLen : Nat) : Prop :=
  DetPlacementOk kissatPlacementSpec [(inPtr, inLen), (workPtr, workLen)]

/-- Caller-visible SAT model bytes extracted from a Kissat/Vibesat/Bitblast output buffer
`workOut`: reads `mv` at `work + 2304`, `valsPtr` at `work + 2368`, and returns
`workOut.extract valsOff (valsOff + 2 * mv)` (definitionally `extractDetSlice kissatModelSpec`). -/
def extractSolverModel (workPtr : BitVec 64) (workOut : List UInt8) : List UInt8 :=
  let mv := (readU64LE workOut 2304).toNat
  let valsPtr := readU64LE workOut 2368
  let valsOff := (valsPtr - workPtr).toNat
  workOut.extract valsOff (valsOff + 2 * mv)

/-- True iff byte offset `off` inside a Kissat work buffer holds a scalar byte (every byte outside
the `42` 8-byte absolute pointer slots in `FullHdr` at bytes `[2304, 3456)`). -/
def isKissatScalarOff (off : Nat) : Bool :=
  if 2304 ≤ off && off < 3456 then
    !kissatHdrPtrSlots.contains ((off - 2304) / 8)
  else true

/-- Bytewise equality on all scalar output bytes of a Kissat work buffer (`[2304, 3456)` pointer
slots masked; definitionally `DetScalarBytesEq kissatScalarMask w1 w2`). -/
def kissatScalarBytesEq (w1 w2 : List UInt8) : Prop :=
  w1.length = w2.length ∧ ∀ off < w1.length, isKissatScalarOff off = true → w1[off]? = w2[off]?

end

public section

theorem extractSolverModel_eq_detSlice (workPtr : BitVec 64) (workOut : List UInt8) :
    extractSolverModel workPtr workOut = extractDetSlice kissatModelSpec workPtr workOut := rfl

theorem isKissatScalarOff_eq_mask (len off : Nat) :
    isKissatScalarOff off = kissatScalarMask.isScalar len off := rfl

theorem kissatScalarBytesEq_eq_detScalarBytesEq (w1 w2 : List UInt8) :
    kissatScalarBytesEq w1 w2 = DetScalarBytesEq kissatScalarMask w1 w2 := rfl

theorem kissatScalarBytesEq_refl (w : List UInt8) : kissatScalarBytesEq w w :=
  DetScalarBytesEq.refl kissatScalarMask w

theorem kissatScalarBytesEq_symm {w1 w2 : List UInt8} (h : kissatScalarBytesEq w1 w2) :
    kissatScalarBytesEq w2 w1 :=
  DetScalarBytesEq.symm (mask := kissatScalarMask) h

theorem kissatScalarBytesEq_trans {w1 w2 w3 : List UInt8}
    (h12 : kissatScalarBytesEq w1 w2) (h23 : kissatScalarBytesEq w2 w3) :
    kissatScalarBytesEq w1 w3 :=
  DetScalarBytesEq.trans (mask := kissatScalarMask) h12 h23

theorem DetBuffersOk.iff (inPtr workPtr : BitVec 64) (inLen workLen : Nat) :
    DetBuffersOk inPtr workPtr inLen workLen ↔
      inPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧ workPtr.toNat % 64 = 0 ∧
      inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      inLen + workLen < 2 ^ 56 :=
  DetPlacementOk.twoBuf64_iff

theorem DetBuffersOk.of_twoBuf64 {mask : DetScalarMask}
    {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetPlacementOk (DetPlacementSpec.twoBuf 64 mask) [(inPtr, inLen), (workPtr, workLen)]) :
    DetBuffersOk inPtr workPtr inLen workLen :=
  DetPlacementOk.twoBuf64_iff.mpr (DetPlacementOk.twoBuf64_iff.mp h)

theorem DetBuffersOk.ofFields {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (hi_ne : inPtr ≠ 0#64) (hw_ne : workPtr ≠ 0#64) (hw_al : workPtr.toNat % 64 = 0)
    (hi_f : inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64)
    (hw_f : workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64)
    (htot : inLen + workLen < 2 ^ 56) :
    DetBuffersOk inPtr workPtr inLen workLen :=
  (DetBuffersOk.iff inPtr workPtr inLen workLen).mpr ⟨hi_ne, hw_ne, hw_al, hi_f, hw_f, htot⟩

theorem DetBuffersOk.in_ne {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) : inPtr ≠ 0#64 :=
  ((DetBuffersOk.iff _ _ _ _).mp h).1

theorem DetBuffersOk.work_ne {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) : workPtr ≠ 0#64 :=
  ((DetBuffersOk.iff _ _ _ _).mp h).2.1

theorem DetBuffersOk.work_align {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) : workPtr.toNat % 64 = 0 :=
  ((DetBuffersOk.iff _ _ _ _).mp h).2.2.1

theorem DetBuffersOk.in_slack {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 :=
  ((DetBuffersOk.iff _ _ _ _).mp h).2.2.2.1

theorem DetBuffersOk.work_slack {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 :=
  ((DetBuffersOk.iff _ _ _ _).mp h).2.2.2.2.1

theorem DetBuffersOk.total_lt {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) : inLen + workLen < 2 ^ 56 :=
  ((DetBuffersOk.iff _ _ _ _).mp h).2.2.2.2.2

theorem DetBuffersOk.inNe0 {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) : inPtr ≠ 0#64 := h.in_ne

theorem DetBuffersOk.workNe0 {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) : workPtr ≠ 0#64 := h.work_ne

theorem DetBuffersOk.workAlign64 {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) : workPtr.toNat % 64 = 0 := h.work_align

theorem DetBuffersOk.inHeadroom {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 := h.in_slack

theorem DetBuffersOk.workHeadroom {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 := h.work_slack

theorem DetBuffersOk.tot56 {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) : inLen + workLen < 2 ^ 56 := h.total_lt

theorem DetBuffersOk.in_fit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    inPtr.toNat + inLen < 2 ^ 64 := by
  have := h.in_slack; omega

theorem DetBuffersOk.work_fit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    workPtr.toNat + workLen < 2 ^ 64 := by
  have := h.work_slack; omega

end

end LeanQbe.T.Examples.Kissat.DetReloc
