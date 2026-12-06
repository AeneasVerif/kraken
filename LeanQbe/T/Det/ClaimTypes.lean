/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Parametric Determinism Predicates (`LeanQbe.T.Det.ClaimTypes`)

Solver-agnostic, zero-internal-detail predicates exported for Theorem B determinism claims:
- `readU64LE`: little-endian 64-bit integer read from a byte list (zero-padded).
- `DetScalarMask` & `DetScalarBytesEq`: parametric scalar-offset mask and bytewise scalar
  equivalence (supports pure-scalar buffers, static 8-byte pointer-slot blacklists, and an
  optional dynamic trailing pointer slot).
- `DetSliceSpec` & `extractDetSlice`: parametric slice extractor parameterized by `(lenOff,
  ptrOff, elemBytes)`.
- `DetBufSpec`, `DetPlacementSpec`, `DetPlacementOk`, & `DetDisjointBufs`: parametric N-buffer
  placement admissibility and pairwise disjointness covering `0`-buffer (`stateless`), `1`-buffer,
  `2`-buffer (`twoBuf`), and arbitrary `N`-buffer call contracts.

Contains strictly `0` solver-specific hardcoded offsets (`2304`, `2368`, `42` pointer slots,
etc.), `0` `RelocCfg`/`GoodPair`/`FullHdr` internals, and `0` lemma/proof imports.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-- Read a 64-bit little-endian integer at byte offset `off` from `bs` (zero-padded if short). -/
def readU64LE (bs : List UInt8) (off : Nat) : BitVec 64 :=
  let b := fun k => (bs[off + k]?.getD 0).toNat
  BitVec.ofNat 64
    (b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
     (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56))

/-- Parametric scalar-offset mask for a single caller-supplied buffer of length `len`:
- `[ptrRangeLo, ptrRangeHi)` with `8`-byte pointer slot indices `ptrSlots`, and
- optional dynamic `8`-byte pointer slot `[dynSlotOff len, +8)` enabled when `dynMinLen ≤ len`.
Default (`DetScalarMask.allScalar`) marks every byte offset as observable scalar data. -/
structure DetScalarMask where
  ptrRangeLo : Nat := 0
  ptrRangeHi : Nat := 0
  ptrSlots : List Nat := []
  dynMinLen : Nat := 0
  dynSlotOff : Nat → Nat := fun _ => 0
  hasDynSlot : Bool := false
  deriving Inhabited

/-- Pure-scalar mask where every byte offset is observable. -/
def DetScalarMask.allScalar : DetScalarMask := {}

/-- True iff byte offset `off` inside a buffer of length `len` satisfies scalar mask `m`. -/
def DetScalarMask.isScalar (m : DetScalarMask) (len off : Nat) : Bool :=
  let staticOk :=
    if m.ptrRangeLo ≤ off && off < m.ptrRangeHi then
      !m.ptrSlots.contains ((off - m.ptrRangeLo) / 8)
    else true
  if m.hasDynSlot then
    staticOk && !(m.dynMinLen ≤ len && m.dynSlotOff len ≤ off && off < m.dynSlotOff len + 8)
  else staticOk

/-- Bytewise equality on all scalar output bytes selected by `mask` between two buffers. -/
def DetScalarBytesEq (mask : DetScalarMask) (w1 w2 : List UInt8) : Prop :=
  w1.length = w2.length ∧
  ∀ off < w1.length, mask.isScalar w1.length off = true → w1[off]? = w2[off]?

/-- Canonical mask projecting a buffer onto its scalar-byte equivalence class (`0` on masked
pointer offsets). -/
def DetScalarMask.maskBytes (mask : DetScalarMask) (w : List UInt8) : List UInt8 :=
  w.mapIdx fun off b => if mask.isScalar w.length off then b else 0

/-- Parameterized relative-slice extractor reading `(count : u64 @ lenOff)` and
`(ptr : u64 @ ptrOff)` relative to `basePtr`, extracting `elemBytes * count` bytes. -/
structure DetSliceSpec where
  lenOff : Nat
  ptrOff : Nat
  elemBytes : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- Extract the caller-visible slice described by `spec` from `buf` relative to `basePtr`. -/
def extractDetSlice (spec : DetSliceSpec) (basePtr : BitVec 64) (buf : List UInt8) : List UInt8 :=
  let count := (readU64LE buf spec.lenOff).toNat
  let ptr := readU64LE buf spec.ptrOff
  let off := (ptr - basePtr).toNat
  buf.extract off (off + spec.elemBytes * count)

/-- Caller-visible requirements for one relocatable buffer in a determinism claim. -/
structure DetBufSpec where
  /-- Required base-address alignment in bytes (`1` = unaligned, `64` = 64-byte aligned). -/
  align : Nat := 1
  /-- Mask selecting scalar vs pointer-carrying byte offsets in this buffer. -/
  scalarMask : DetScalarMask := .allScalar
  deriving Inhabited

/-- Parametric N-buffer (including `0`-buffer `stateless`) placement specification. -/
structure DetPlacementSpec where
  bufs : List DetBufSpec
  /-- Wrap-guard headroom added to every base address plus total allocation (`2^40`). -/
  slack : Nat := 2 ^ 40
  /-- Strict upper bound on the sum of all buffer lengths (`2^56`). -/
  maxTotalLen : Nat := 2 ^ 56
  deriving Inhabited

/-- Zero-buffer placement specification for stateless functions (`bufs = []`). -/
def DetPlacementSpec.stateless (maxTotalLen : Nat := 2 ^ 56) : DetPlacementSpec :=
  { bufs := [], maxTotalLen := maxTotalLen }

/-- Single-buffer placement specification parameterized by alignment `align` and optional
`scalarMask`. -/
def DetPlacementSpec.oneBuf (align : Nat := 1)
    (scalarMask : DetScalarMask := .allScalar) : DetPlacementSpec :=
  { bufs := [{ align := align, scalarMask := scalarMask }] }

/-- Two-buffer `(inBuf, workBuf)` placement specification parameterized by workspace alignment
`workAlign` (e.g. `64`) and optional workspace `workMask`. -/
def DetPlacementSpec.twoBuf (workAlign : Nat := 64)
    (workMask : DetScalarMask := .allScalar) : DetPlacementSpec :=
  { bufs := [{ align := 1 }, { align := workAlign, scalarMask := workMask }] }

/-- General N-buffer placement specification from an explicit list of `DetBufSpec`s. -/
def DetPlacementSpec.ofBufs (bufs : List DetBufSpec)
    (slack : Nat := 2 ^ 40) (maxTotalLen : Nat := 2 ^ 56) : DetPlacementSpec :=
  { bufs := bufs, slack := slack, maxTotalLen := maxTotalLen }

/-- Total allocated length across a list of `(ptr, len)` buffer descriptors. -/
def detTotalLen : List (BitVec 64 × Nat) → Nat
  | [] => 0
  | [b] => b.2
  | b :: b' :: bs => b.2 + detTotalLen (b' :: bs)

/-- Per-buffer placement validity check relative to total allocation length `totalLen` and
headroom `slack`: non-null base, alignment when `1 < spec.align`, and wrap-guard headroom. -/
def DetBufOk (totalLen slack : Nat) (spec : DetBufSpec) (buf : BitVec 64 × Nat) : Prop :=
  buf.1 ≠ 0#64 ∧ (1 < spec.align → buf.1.toNat % spec.align = 0) ∧
  buf.1.toNat + totalLen + slack < 2 ^ 64

/-- Recursive N-buffer placement validity over `spec.bufs` and `bufs` (`0`-buffer is `True`). -/
def detBufsOk (totalLen slack : Nat) : List DetBufSpec → List (BitVec 64 × Nat) → Prop
  | [], bs => match bs with | [] => True | _ :: _ => False
  | s :: ss, bs => match bs with
    | [] => False
    | b :: bs' => DetBufOk totalLen slack s b ∧ detBufsOk totalLen slack ss bs'

/-- Parametric N-buffer (including `0`-buffer `stateless`) placement admissibility. -/
def DetPlacementOk (spec : DetPlacementSpec) (bufs : List (BitVec 64 × Nat)) : Prop :=
  detBufsOk (detTotalLen bufs) spec.slack spec.bufs bufs ∧
  detTotalLen bufs < spec.maxTotalLen

/-- Pairwise byte-range disjointness between two caller-supplied buffers `(p1, len1)` and
`(p2, len2)`. -/
def DetDisjointPair (b1 b2 : BitVec 64 × Nat) : Prop :=
  b1.2 = 0 ∨ b2.2 = 0 ∨ b1.1.toNat + b1.2 ≤ b2.1.toNat ∨ b2.1.toNat + b2.2 ≤ b1.1.toNat

/-- Pairwise disjointness across an arbitrary list of `(ptr, len)` buffer descriptors. -/
def DetDisjointBufs : List (BitVec 64 × Nat) → Prop
  | [] => True
  | b :: bs => (∀ b' ∈ bs, DetDisjointPair b b') ∧ DetDisjointBufs bs

end

public section

theorem DetScalarBytesEq.refl (mask : DetScalarMask) (w : List UInt8) :
    DetScalarBytesEq mask w w :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem DetScalarBytesEq.symm {mask : DetScalarMask} {w1 w2 : List UInt8}
    (h : DetScalarBytesEq mask w1 w2) : DetScalarBytesEq mask w2 w1 :=
  ⟨h.1.symm, fun off hoff hsc => (h.2 off (h.1 ▸ hoff) (h.1 ▸ hsc)).symm⟩

theorem DetScalarBytesEq.trans {mask : DetScalarMask} {w1 w2 w3 : List UInt8}
    (h12 : DetScalarBytesEq mask w1 w2) (h23 : DetScalarBytesEq mask w2 w3) :
    DetScalarBytesEq mask w1 w3 :=
  ⟨h12.1.trans h23.1, fun off hoff hsc =>
    (h12.2 off hoff hsc).trans (h23.2 off (h12.1 ▸ hoff) (h12.1 ▸ hsc))⟩

theorem DetScalarBytesEq.of_mono {m1 m2 : DetScalarMask} {w1 w2 : List UInt8}
    (hmono : ∀ off, m2.isScalar w1.length off = true → m1.isScalar w1.length off = true)
    (h : DetScalarBytesEq m1 w1 w2) : DetScalarBytesEq m2 w1 w2 :=
  ⟨h.1, fun off hoff hsc => h.2 off hoff (hmono off hsc)⟩

theorem readU64LE_congr {bs1 bs2 : List UInt8} {off : Nat}
    (h : ∀ k < 8, bs1[off + k]? = bs2[off + k]?) :
    readU64LE bs1 off = readU64LE bs2 off := by
  simp only [readU64LE, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem DetScalarMask.maskBytes_length (mask : DetScalarMask) (w : List UInt8) :
    (mask.maskBytes w).length = w.length := by
  simp [DetScalarMask.maskBytes, List.length_mapIdx]

theorem DetPlacementOk.stateless_ok {maxTotalLen : Nat} (hpos : 0 < maxTotalLen) :
    DetPlacementOk (DetPlacementSpec.stateless maxTotalLen) [] :=
  ⟨trivial, hpos⟩

theorem DetPlacementOk.total_lt {spec : DetPlacementSpec} {bufs : List (BitVec 64 × Nat)}
    (h : DetPlacementOk spec bufs) : detTotalLen bufs < spec.maxTotalLen :=
  h.2

theorem DetPlacementOk.oneBuf_iff {align : Nat} {mask : DetScalarMask}
    {p : BitVec 64} {len : Nat} :
    DetPlacementOk (DetPlacementSpec.oneBuf align mask) [(p, len)] ↔
      p ≠ 0#64 ∧ (1 < align → p.toNat % align = 0) ∧
      p.toNat + len + 2 ^ 40 < 2 ^ 64 ∧ len < 2 ^ 56 := by
  dsimp only [DetPlacementOk, DetPlacementSpec.oneBuf, detTotalLen, detBufsOk, DetBufOk]
  exact ⟨fun ⟨⟨⟨hne, hal, hfit⟩, _⟩, htot⟩ => ⟨hne, hal, hfit, htot⟩,
    fun ⟨hne, hal, hfit, htot⟩ => ⟨⟨⟨hne, hal, hfit⟩, trivial⟩, htot⟩⟩

theorem DetPlacementOk.twoBuf_iff {workAlign : Nat} {mask : DetScalarMask}
    {inPtr workPtr : BitVec 64} {inLen workLen : Nat} :
    DetPlacementOk (DetPlacementSpec.twoBuf workAlign mask)
        [(inPtr, inLen), (workPtr, workLen)] ↔
      inPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧ (1 < workAlign → workPtr.toNat % workAlign = 0) ∧
      inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      inLen + workLen < 2 ^ 56 := by
  dsimp only [DetPlacementOk, DetPlacementSpec.twoBuf, detTotalLen, detBufsOk, DetBufOk]
  exact
    ⟨fun ⟨⟨⟨hi_ne, _, hi_f⟩, ⟨hw_ne, hw_al, hw_f⟩, _⟩, htot⟩ =>
      ⟨hi_ne, hw_ne, hw_al,
       Nat.add_assoc inPtr.toNat inLen workLen ▸ hi_f,
       Nat.add_assoc workPtr.toNat inLen workLen ▸ hw_f,
       htot⟩,
     fun ⟨hi_ne, hw_ne, hw_al, hi_f, hw_f, htot⟩ =>
      ⟨⟨⟨hi_ne, fun h => False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) h),
          Nat.add_assoc inPtr.toNat inLen workLen ▸ hi_f⟩,
        ⟨hw_ne, hw_al,
          Nat.add_assoc workPtr.toNat inLen workLen ▸ hw_f⟩, trivial⟩,
       htot⟩⟩

theorem DetPlacementOk.twoBuf64_iff {mask : DetScalarMask}
    {inPtr workPtr : BitVec 64} {inLen workLen : Nat} :
    DetPlacementOk (DetPlacementSpec.twoBuf 64 mask)
        [(inPtr, inLen), (workPtr, workLen)] ↔
      inPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧ workPtr.toNat % 64 = 0 ∧
      inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      inLen + workLen < 2 ^ 56 := by
  dsimp only [DetPlacementOk, DetPlacementSpec.twoBuf, detTotalLen, detBufsOk, DetBufOk]
  exact
    ⟨fun ⟨⟨⟨hi_ne, _, hi_f⟩, ⟨hw_ne, hw_al, hw_f⟩, _⟩, htot⟩ =>
      ⟨hi_ne, hw_ne, hw_al (by decide),
       Nat.add_assoc inPtr.toNat inLen workLen ▸ hi_f,
       Nat.add_assoc workPtr.toNat inLen workLen ▸ hw_f,
       htot⟩,
     fun ⟨hi_ne, hw_ne, hw_al, hi_f, hw_f, htot⟩ =>
      ⟨⟨⟨hi_ne, fun h => False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) h),
          Nat.add_assoc inPtr.toNat inLen workLen ▸ hi_f⟩,
        ⟨hw_ne, fun _ => hw_al,
          Nat.add_assoc workPtr.toNat inLen workLen ▸ hw_f⟩, trivial⟩,
       htot⟩⟩

private theorem detBufOk_ne_lt {totalLen slack : Nat} {s : DetBufSpec} {b : BitVec 64 × Nat}
    (h : DetBufOk totalLen slack s b) :
    b.1 ≠ 0#64 ∧ b.1.toNat + totalLen + slack < 2 ^ 64 :=
  ⟨h.1, h.2.2⟩

private theorem detBufsOk_mem {totalLen slack : Nat} :
    ∀ {ss : List DetBufSpec} {bs : List (BitVec 64 × Nat)},
      detBufsOk totalLen slack ss bs →
      ∀ b ∈ bs, b.1 ≠ 0#64 ∧ b.1.toNat + totalLen + slack < 2 ^ 64
  | [], [], _, _, hb => nomatch hb
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, [], h, _, _ => False.elim h
  | s :: ss, b :: bs, h, x, hx => by
    dsimp only [detBufsOk] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact detBufOk_ne_lt h.1
    · exact detBufsOk_mem h.2 x hx'

private theorem detTotalLen_mem_le :
    ∀ {bs : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat},
      b ∈ bs → b.2 ≤ detTotalLen bs
  | [], _, h => nomatch h
  | [x], b, h => by
    have heq : b = x := List.mem_singleton.mp h
    subst heq
    exact Nat.le_refl _
  | x :: y :: rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_add_right _ _
    · have ih := detTotalLen_mem_le h'
      change b.2 ≤ x.2 + detTotalLen (y :: rest)
      omega

theorem DetPlacementOk.buf_fit {spec : DetPlacementSpec} {bufs : List (BitVec 64 × Nat)}
    (h : DetPlacementOk spec bufs) {b : BitVec 64 × Nat} (hb : b ∈ bufs) :
    b.1 ≠ 0#64 ∧ b.1.toNat + b.2 < 2 ^ 64 := by
  have h1 := detBufsOk_mem h.1 b hb
  have h2 := detTotalLen_mem_le hb
  exact ⟨h1.1, by omega⟩

theorem DetPlacementOk.exists_canon_twoBuf64 {mask : DetScalarMask} {inLen workLen : Nat}
    (hfit : inLen + workLen < 2 ^ 56) :
    ∃ p : BitVec 64 × BitVec 64,
      DetPlacementOk (DetPlacementSpec.twoBuf 64 mask) [(p.1, inLen), (p.2, workLen)] ∧
      DetDisjointPair (p.1, inLen) (p.2, workLen) := by
  let inPtr₀ : BitVec 64 := 0x100000#64
  let workNat := 0x100000 + ((inLen + 63) / 64) * 64
  let workPtr₀ : BitVec 64 := BitVec.ofNat 64 workNat
  have hwork_lt : workNat < 2 ^ 64 := by dsimp only [workNat]; omega
  have hw_nat : workPtr₀.toNat = workNat := by
    dsimp only [workPtr₀]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwork_lt]
  have hwork_ub : workNat ≤ 0x100000 + inLen + 63 := by dsimp only [workNat]; omega
  have hin_nat : inPtr₀.toNat = 0x100000 := rfl
  refine ⟨(inPtr₀, workPtr₀), DetPlacementOk.twoBuf64_iff.mpr ?_, .inr (.inr (.inl ?_))⟩
  · refine ⟨by dsimp only [inPtr₀]; decide, ?_, ?_, ?_, ?_, hfit⟩
    · intro h0
      have h1 := congrArg BitVec.toNat h0
      have h2 : (0#64 : BitVec 64).toNat = 0 := rfl
      have hge : 0x100000 ≤ workNat := Nat.le_add_right _ _
      rw [hw_nat, h2] at h1; omega
    · rw [hw_nat]; dsimp only [workNat]; rw [Nat.add_mul_mod_self_right]
    · rw [hin_nat]; omega
    · rw [hw_nat]; omega
  · rw [hw_nat, hin_nat]; dsimp only [workNat]; omega

end

end LeanQbe.T
