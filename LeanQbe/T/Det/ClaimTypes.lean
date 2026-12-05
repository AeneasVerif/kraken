/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# User-Facing Determinism Predicates (`LeanQbe.T.Det.ClaimTypes`)

Clean, zero-internal-detail predicates exported for end-to-end Theorem B determinism claims
(`DetBuffersOk`, `readU64LE`, `extractSolverModel`, `isKissatScalarOff`, `kissatScalarBytesEq`).

Contains strictly zero `RelocCfg`, `GoodPair`, `RKind`, `TFlat`, or `FullHdr` internals.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-- Minimal caller-visible placement admissibility for two disjoint buffers (`inPtr`, `workPtr`):
non-null, `workPtr` 64-byte aligned, wrap-guard headroom with `2^40` slack for total allocation
`inLen + workLen`, and total buffer length `< 2^56` (guaranteeing intermediate-placement
headroom). -/
def DetBuffersOk (inPtr workPtr : BitVec 64) (inLen workLen : Nat) : Prop :=
  inPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧ workPtr.toNat % 64 = 0 ∧
  inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
  workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
  inLen + workLen < 2 ^ 56

/-- Read a 64-bit little-endian integer at byte offset `off` from `bs` (zero-padded if short). -/
def readU64LE (bs : List UInt8) (off : Nat) : BitVec 64 :=
  let b := fun k => (bs[off + k]?.getD 0).toNat
  BitVec.ofNat 64
    (b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
     (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56))

/-- Caller-visible SAT model bytes extracted from a Kissat/Vibesat/Bitblast output buffer
`workOut`: reads `mv` at `work + 2304`, `valsPtr` at `work + 2368`, and returns
`workOut.extract (valsPtr - workPtr) (valsPtr - workPtr + 2 * mv)`. -/
def extractSolverModel (workPtr : BitVec 64) (workOut : List UInt8) : List UInt8 :=
  let mv := (readU64LE workOut 2304).toNat
  let valsPtr := readU64LE workOut 2368
  let valsOff := (valsPtr - workPtr).toNat
  workOut.extract valsOff (valsOff + 2 * mv)

/-- Exact `42` 8-byte slot indices inside `FullHdr` (`[0, 144)`, starting at work-buffer byte
`2304`) holding absolute buffer pointers (`d.cur` at slot `2`, plus the `41` `R_DATA` array
pointers). -/
def kissatHdrPtrSlots : List Nat :=
  [2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
   25, 26, 27, 28, 29, 30,
   45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
   100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 117]

/-- True iff byte offset `off` inside a Kissat/Vibesat work buffer holds a scalar byte (every
byte outside the `42` 8-byte absolute pointer slots in `FullHdr` at bytes `[2304, 3456)`). -/
def isKissatScalarOff (off : Nat) : Bool :=
  if 2304 ≤ off && off < 3456 then
    !kissatHdrPtrSlots.contains ((off - 2304) / 8)
  else true

/-- Bytewise equality on all scalar output bytes of a Kissat/Vibesat work buffer (all bytes
outside the `42` 8-byte absolute pointer slots in `FullHdr`, which shift rigidly by `Δ`). -/
def kissatScalarBytesEq (w1 w2 : List UInt8) : Prop :=
  w1.length = w2.length ∧ ∀ off < w1.length, isKissatScalarOff off = true → w1[off]? = w2[off]?

theorem kissatScalarBytesEq_refl (w : List UInt8) : kissatScalarBytesEq w w :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem kissatScalarBytesEq_symm {w1 w2 : List UInt8} (h : kissatScalarBytesEq w1 w2) :
    kissatScalarBytesEq w2 w1 :=
  ⟨h.1.symm, fun off hoff hsc => (h.2 off (h.1 ▸ hoff) hsc).symm⟩

theorem kissatScalarBytesEq_trans {w1 w2 w3 : List UInt8}
    (h12 : kissatScalarBytesEq w1 w2) (h23 : kissatScalarBytesEq w2 w3) :
    kissatScalarBytesEq w1 w3 :=
  ⟨h12.1.trans h23.1, fun off hoff hsc =>
    (h12.2 off hoff hsc).trans (h23.2 off (h12.1 ▸ hoff) hsc)⟩

/-- Byte offset of the 8-byte `WasmVmCtx.mem_base` pointer (`vm[0]`) inside a Vibesat work buffer
of length `wlen` when `1048576 ≤ wlen` (`(wlen - 32) & ~31`). -/
def vibesatVmBaseOff (wlen : Nat) : Nat := ((wlen - 32) / 32) * 32

/-- True iff byte offset `off` inside a Vibesat work buffer of length `wlen` holds a scalar byte:
every byte outside the `42` `FullHdr` pointer slots in `[2304, 3456)` AND (when `1048576 ≤ wlen`)
outside the 8-byte `WasmVmCtx.mem_base` slot `[vibesatVmBaseOff wlen, +8)`. -/
def isVibesatScalarOff (wlen off : Nat) : Bool :=
  isKissatScalarOff off &&
  !(1048576 ≤ wlen && vibesatVmBaseOff wlen ≤ off && off < vibesatVmBaseOff wlen + 8)

/-- Bytewise equality on all scalar output bytes of a Vibesat work buffer. -/
def vibesatScalarBytesEq (w1 w2 : List UInt8) : Prop :=
  w1.length = w2.length ∧
  ∀ off < w1.length, isVibesatScalarOff w1.length off = true → w1[off]? = w2[off]?

theorem vibesatScalarBytesEq_refl (w : List UInt8) : vibesatScalarBytesEq w w :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem vibesatScalarBytesEq_symm {w1 w2 : List UInt8} (h : vibesatScalarBytesEq w1 w2) :
    vibesatScalarBytesEq w2 w1 :=
  ⟨h.1.symm, fun off hoff hsc => (h.2 off (h.1 ▸ hoff) (h.1 ▸ hsc)).symm⟩

theorem vibesatScalarBytesEq_trans {w1 w2 w3 : List UInt8}
    (h12 : vibesatScalarBytesEq w1 w2) (h23 : vibesatScalarBytesEq w2 w3) :
    vibesatScalarBytesEq w1 w3 :=
  ⟨h12.1.trans h23.1, fun off hoff hsc =>
    (h12.2 off hoff hsc).trans (h23.2 off (h12.1 ▸ hoff) (h12.1 ▸ hsc))⟩

theorem vibesatScalarBytesEq_of_kissatScalarBytesEq {w1 w2 : List UInt8}
    (h : kissatScalarBytesEq w1 w2) : vibesatScalarBytesEq w1 w2 :=
  ⟨h.1, fun off hoff hsc =>
    h.2 off hoff ((Bool.and_eq_true _ _).mp hsc).1⟩

theorem readU64LE_congr {bs1 bs2 : List UInt8} {off : Nat}
    (h : ∀ k < 8, bs1[off + k]? = bs2[off + k]?) :
    readU64LE bs1 off = readU64LE bs2 off := by
  simp only [readU64LE, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem DetBuffersOk.in_fit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    inPtr.toNat + inLen < 2 ^ 64 := by
  have := h.2.2.2.1; omega

theorem DetBuffersOk.work_fit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    workPtr.toNat + workLen < 2 ^ 64 := by
  have := h.2.2.2.2.1; omega

end

end LeanQbe.T
