/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemKernel
public import LeanQbe.T.FastInterp.MemKernelLin

/-!
# General Multi-Stream Struct-of-Arrays Copy Kernel (`LeanQbe.T.FastInterp.MemSoaKernel`)

Standalone M1-clean (`0` proof imports, `0` `@[extern]`, `0` `unsafe`, `0` `partial`) specification,
`O(1)` pairwise non-overlap guard, zero-allocation / zero-COW flat-`ByteArray` CPS executor
(`execMemSoaHi`, `execMemSoaHiCPS`), and symbolic straight-line loop recognizer (`checkMemSoaAt`)
for general `2..4`-stream Struct-of-Arrays counted `memcpy` loops (`subop = 10`):
- `2..4` streams of arbitrary widths `{.w1, .w4, .w8}` (`dst_k[dstIdx] = src_k[idx]`),
- shared index `sIdx` or dual `(sIdx, sDstIdx?)`, 32-bit (`idx32`) or 64-bit index arithmetic,
- top-tested unrotated and bottom-tested rotated (`do ... while`) loop shapes,
- pointer (`ld*`/`st*`), displaced (`ld*d`/`st*d`), and scaled-indexed (`ld1x`/`st1x`,
  `ld4x`/`st4x`, `ld8x`/`st8x`) addressing, interleaved or grouped loads/stores.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

/-! ## 1. Descriptors (`SoaStreamDesc`, `MemSoaDesc`) -/

/-- One contiguous copy stream `dst[dstIdx] = src[idx]` of width `w ∈ {1, 4, 8}`. -/
public structure SoaStreamDesc where
  width : MemWidth
  src   : MemAddrSpec
  dst   : MemAddrSpec
  deriving DecidableEq, Repr, Inhabited

/-- Verified `2..4`-stream Struct-of-Arrays counted copy loop descriptor (`subop = 10`).
Stores `2..4` streams in fixed fields `s0, s1` + optional `s2?, s3?` (`s3?.isSome → s2?.isSome`)
to avoid heap `Array` traversal and keep `execMemSoaHiCPS` 100% unboxed and zero-allocation. -/
public structure MemSoaDesc where
  s0        : SoaStreamDesc
  s1        : SoaStreamDesc
  s2?       : Option SoaStreamDesc := none
  s3?       : Option SoaStreamDesc := none
  sIdx      : Slot
  sDstIdx?  : Option Slot := none
  lim       : MemLim
  inclusive : Bool := false
  idx32     : Bool := false
  isRotated : Bool := false
  headerOff : Nat
  bodyOff   : Nat
  exitOff   : Nat
  deriving DecidableEq, Repr, Inhabited

@[expose] public section
deriving instance BEq for SoaStreamDesc, MemSoaDesc
end

/-- Ordered list of active streams (`2..4`) of `d` (assuming `d.s2? = none → d.s3? = none`). -/
@[expose, inline] public def MemSoaDesc.streamsList (d : MemSoaDesc) : List SoaStreamDesc :=
  match d.s2?, d.s3? with
  | none, _ => [d.s0, d.s1]
  | some s2, none => [d.s0, d.s1, s2]
  | some s2, some s3 => [d.s0, d.s1, s2, s3]

/-- Count of active streams (`2`, `3`, or `4`). -/
@[inline] public def MemSoaDesc.numStreams (d : MemSoaDesc) : Nat :=
  match d.s2?, d.s3? with
  | none, _ => 2
  | some _, none => 3
  | some _, some _ => 4

/-! ## 2. `O(1)` Pairwise Non-Overlap Guard -/

/-- Byte length `nU64 <<< w.shift` of `nU64` elements of width `w`. -/
@[inline] public def soaByteLenU64 (nU64 : UInt64) (w : MemWidth) : UInt64 :=
  nU64 <<< w.shift.toUInt64

/-- Disjointness of `[a, a + aLen)` and `[b, b + bLen)` (certified overflow-free when both ranges
have already passed `checkAddrRangeU64 sz ...` with `sz < 2^64`). -/
@[inline] public def soaRangesDisjointU64 (a aLen b bLen : UInt64) : Bool :=
  (a + aLen ≤ b) || (b + bLen ≤ a)

/-- Single-stream non-overlap: exact identity (`dst == src`) or disjoint byte ranges. -/
@[inline] public def soaSelfOkU64 (dst src len : UInt64) : Bool :=
  dst == src || soaRangesDisjointU64 dst len src len

/-- Cross-stream non-overlap between streams `A` and `B`: no write-write aliasing (`dA ⊥ dB`)
and neither stream's writes clobber the other stream's reads (`dA ⊥ sB` and `dB ⊥ sA`). -/
@[inline] public def soaPairOkU64 (dA sA lenA dB sB lenB : UInt64) : Bool :=
  soaRangesDisjointU64 dA lenA dB lenB &&
  soaRangesDisjointU64 dA lenA sB lenB &&
  soaRangesDisjointU64 dB lenB sA lenA

/-- Full 2-stream non-overlap check (`2` self + `1` cross-pair = `5` checks). -/
@[expose] public def soaNoOverlap2U64 (d0 s0 l0 d1 s1 l1 : UInt64) : Bool :=
  soaSelfOkU64 d0 s0 l0 &&
  soaSelfOkU64 d1 s1 l1 &&
  soaPairOkU64 d0 s0 l0 d1 s1 l1

/-- Full 3-stream non-overlap check (`3` self + `3` cross-pairs = `12` checks). -/
@[expose] public def soaNoOverlap3U64 (d0 s0 l0 d1 s1 l1 d2 s2 l2 : UInt64) : Bool :=
  soaNoOverlap2U64 d0 s0 l0 d1 s1 l1 &&
  soaSelfOkU64 d2 s2 l2 &&
  soaPairOkU64 d0 s0 l0 d2 s2 l2 &&
  soaPairOkU64 d1 s1 l1 d2 s2 l2

/-- Full 4-stream non-overlap check (`4` self + `6` cross-pairs = `22` checks). -/
@[expose] public def soaNoOverlap4U64 (d0 s0 l0 d1 s1 l1 d2 s2 l2 d3 s3 l3 : UInt64) :
    Bool :=
  soaNoOverlap3U64 d0 s0 l0 d1 s1 l1 d2 s2 l2 &&
  soaSelfOkU64 d3 s3 l3 &&
  soaPairOkU64 d0 s0 l0 d3 s3 l3 &&
  soaPairOkU64 d1 s1 l1 d3 s3 l3 &&
  soaPairOkU64 d2 s2 l2 d3 s3 l3

/-- Arithmetic specification of `soaByteLenU64` when `nU64.toNat * w.bytes < 2^64`. -/
public theorem soaByteLenU64_toNat (nU64 : UInt64) (w : MemWidth)
    (h : nU64.toNat * w.bytes < 2 ^ 64) :
    (soaByteLenU64 nU64 w).toNat = nU64.toNat * w.bytes :=
  u64_shl_width_toNat nU64 w h

/-- Arithmetic soundness of `soaRangesDisjointU64` on non-wrapping `UInt64` intervals. -/
public theorem soaRangesDisjointU64_spec {a aLen b bLen : UInt64}
    (ha : a.toNat + aLen.toNat < 2 ^ 64) (hb : b.toNat + bLen.toNat < 2 ^ 64)
    (h : soaRangesDisjointU64 a aLen b bLen = true) :
    a.toNat + aLen.toNat ≤ b.toNat ∨ b.toNat + bLen.toNat ≤ a.toNat := by
  unfold soaRangesDisjointU64 at h
  have haAdd : (a + aLen).toNat = a.toNat + aLen.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt ha]
  have hbAdd : (b + bLen).toNat = b.toNat + bLen.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hb]
  simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, haAdd, hbAdd] at h
  exact h

/-- Arithmetic soundness of `soaSelfOkU64`. -/
public theorem soaSelfOkU64_spec {dst src len : UInt64}
    (hd : dst.toNat + len.toNat < 2 ^ 64) (hs : src.toNat + len.toNat < 2 ^ 64)
    (h : soaSelfOkU64 dst src len = true) :
    dst = src ∨ dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat := by
  unfold soaSelfOkU64 at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hdisj
  · exact Or.inl rfl
  · exact Or.inr (soaRangesDisjointU64_spec hd hs hdisj)

/-- Arithmetic soundness of `soaPairOkU64`. -/
public theorem soaPairOkU64_spec {dA sA lenA dB sB lenB : UInt64}
    (hdA : dA.toNat + lenA.toNat < 2 ^ 64) (hsA : sA.toNat + lenA.toNat < 2 ^ 64)
    (hdB : dB.toNat + lenB.toNat < 2 ^ 64) (hsB : sB.toNat + lenB.toNat < 2 ^ 64)
    (h : soaPairOkU64 dA sA lenA dB sB lenB = true) :
    (dA.toNat + lenA.toNat ≤ dB.toNat ∨ dB.toNat + lenB.toNat ≤ dA.toNat) ∧
    (dA.toNat + lenA.toNat ≤ sB.toNat ∨ sB.toNat + lenB.toNat ≤ dA.toNat) ∧
    (dB.toNat + lenB.toNat ≤ sA.toNat ∨ sA.toNat + lenA.toNat ≤ dB.toNat) := by
  unfold soaPairOkU64 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨soaRangesDisjointU64_spec hdA hdB h.1.1,
    soaRangesDisjointU64_spec hdA hsB h.1.2,
    soaRangesDisjointU64_spec hdB hsA h.2⟩

/-! ## 3. Zero-Alloc / Zero-COW Flat-Frame Execution (`execMemSoaHi` & `execMemSoaHiCPS`) -/

/-- `USize` slot-bounds predicate for a `MemAddrSpec`. -/
@[inline] private def soaAddrSlotsOkU (hiSz : USize) (a : @& MemAddrSpec) : Bool :=
  memSlotByteOkU hiSz a.sBase.toUSize &&
    match a.sOff? with
    | none => true
    | some sO => memSlotByteOkU hiSz sO.toUSize

/-- `USize` slot-bounds predicate for one `SoaStreamDesc`. -/
@[inline] private def soaStreamSlotsOkU (hiSz : USize) (s : @& SoaStreamDesc) : Bool :=
  soaAddrSlotsOkU hiSz s.src && soaAddrSlotsOkU hiSz s.dst

/-- Combined `USize` frame-slot bounds check for all active slots of `MemSoaDesc`. -/
@[inline] public def soaDescSlotsOkU (hiSz : USize) (d : @& MemSoaDesc) : Bool :=
  memSlotByteOkU hiSz d.sIdx.toUSize &&
  (match d.sDstIdx? with | none => true | some sO => memSlotByteOkU hiSz sO.toUSize) &&
  (match d.lim with | .imm _ => true | .slot sL => memSlotByteOkU hiSz sL.toUSize) &&
  soaStreamSlotsOkU hiSz d.s0 &&
  soaStreamSlotsOkU hiSz d.s1 &&
  (match d.s2? with | none => true | some s2 => soaStreamSlotsOkU hiSz s2) &&
  (match d.s3? with | none => true | some s3 => soaStreamSlotsOkU hiSz s3)

/-- Erased `Frame.SlotOk` bundle for `MemAddrSpec`. -/
@[expose] public def SoaAddrSlotOk (hi : ByteArray) (a : MemAddrSpec) : Prop :=
  Frame.SlotOk hi a.sBase ∧
  match a.sOff? with | none => True | some sO => Frame.SlotOk hi sO

/-- Erased `Frame.SlotOk` bundle for `SoaStreamDesc`. -/
@[expose] public def SoaStreamSlotOk (hi : ByteArray) (s : SoaStreamDesc) : Prop :=
  SoaAddrSlotOk hi s.src ∧ SoaAddrSlotOk hi s.dst

/-- Erased `Frame.SlotOk` bundle for `MemSoaDesc`. -/
public structure SoaDescSlotOk (hi : ByteArray) (d : MemSoaDesc) : Prop where
  sIdxOk  : Frame.SlotOk hi d.sIdx
  sDstOk  : match d.sDstIdx? with | none => True | some sO => Frame.SlotOk hi sO
  limOk   : match d.lim with | .imm _ => True | .slot sL => Frame.SlotOk hi sL
  s0Ok    : SoaStreamSlotOk hi d.s0
  s1Ok    : SoaStreamSlotOk hi d.s1
  s2Ok    : match d.s2? with | none => True | some s2 => SoaStreamSlotOk hi s2
  s3Ok    : match d.s3? with | none => True | some s3 => SoaStreamSlotOk hi s3

private theorem soaAddrSlotsOkU_mp {hi : ByteArray} {a : MemAddrSpec}
    (hhi : hi.size < USize.size) (h : soaAddrSlotsOkU hi.usize a = true) :
    SoaAddrSlotOk hi a := by
  unfold soaAddrSlotsOkU at h
  simp only [Bool.and_eq_true, memSlotByteOkU_iff hhi] at h
  refine ⟨h.1, ?_⟩
  cases ho : a.sOff? with
  | none => trivial
  | some sO => rw [ho] at h; exact (memSlotByteOkU_iff hhi).mp h.2

private theorem soaStreamSlotsOkU_mp {hi : ByteArray} {s : SoaStreamDesc}
    (hhi : hi.size < USize.size) (h : soaStreamSlotsOkU hi.usize s = true) :
    SoaStreamSlotOk hi s := by
  unfold soaStreamSlotsOkU at h
  simp only [Bool.and_eq_true] at h
  exact ⟨soaAddrSlotsOkU_mp hhi h.1, soaAddrSlotsOkU_mp hhi h.2⟩

/-- Extract `SoaDescSlotOk hi d` from `soaDescSlotsOkU hi.usize d = true`. -/
public theorem soaDescSlotsOkU_props {hi : ByteArray} {d : MemSoaDesc}
    (hhi : hi.size < USize.size) (h : soaDescSlotsOkU hi.usize d = true) :
    SoaDescSlotOk hi d := by
  unfold soaDescSlotsOkU at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hI, hD⟩, hL⟩, h0⟩, h1⟩, h2⟩, h3⟩
  refine ⟨(memSlotByteOkU_iff hhi).mp hI, ?_, ?_,
    soaStreamSlotsOkU_mp hhi h0, soaStreamSlotsOkU_mp hhi h1, ?_, ?_⟩
  · cases hd : d.sDstIdx? with
    | none => trivial
    | some sO => rw [hd] at hD; exact (memSlotByteOkU_iff hhi).mp hD
  · cases hl : d.lim with
    | imm _ => trivial
    | slot sL => rw [hl] at hL; exact (memSlotByteOkU_iff hhi).mp hL
  · cases hs2 : d.s2? with
    | none => trivial
    | some s2 => rw [hs2] at h2; exact soaStreamSlotsOkU_mp hhi h2
  · cases hs3 : d.s3? with
    | none => trivial
    | some s3 => rw [hs3] at h3; exact soaStreamSlotsOkU_mp hhi h3

@[expose, inline] public def soaReadBaseHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (a : @& MemAddrSpec) (ha : SoaAddrSlotOk hi a) : UInt64 :=
  Frame.get hi a.sBase ha.1 hhi

@[expose, inline] public def soaReadOffHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (a : @& MemAddrSpec) (ha : SoaAddrSlotOk hi a) : UInt64 :=
  match ho : a.sOff? with
  | none => 0
  | some sO =>
    Frame.get hi sO (by have h := ha.2; simp only [ho] at h; exact h) hhi

@[expose, inline] public def soaReadLimHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (lim : @& MemLim)
    (hl : match lim with | .imm _ => True | .slot sL => Frame.SlotOk hi sL) : UInt64 :=
  match lim, hl with
  | .imm v, _ => v
  | .slot sL, h => Frame.get hi sL h hhi

@[expose, inline] public def soaReadDstIdxHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (i0 : UInt64) (sDstIdx? : @& Option Slot)
    (hd : match sDstIdx? with | none => True | some sO => Frame.SlotOk hi sO) : UInt64 :=
  match sDstIdx?, hd with
  | none, _ => i0
  | some sO, h => Frame.get hi sO h hhi

@[expose, inline] public def soaDstWrapOk (d : @& MemSoaDesc) (dstIdx0 nU64 : UInt64) : Bool :=
  match d.sDstIdx? with
  | none => true
  | some _ => checkDstIdxWrap dstIdx0 nU64 d.idx32

@[expose] public def evalSoaSrcRange (sz i0 nU64 : UInt64) (s : @& SoaStreamDesc)
    (hi : @& ByteArray) (hhi : hi.size < USize.size) (hs : SoaStreamSlotOk hi s) :
    Option UInt64 :=
  checkAddrRangeU64 sz s.width i0 nU64 (soaReadBaseHi hi hhi s.src hs.1)
    (soaReadOffHi hi hhi s.src hs.1) s.src.disp s.src.sOff?.isSome s.src.off32

@[expose] public def evalSoaDstRange (sz dstIdx0 nU64 : UInt64) (s : @& SoaStreamDesc)
    (hi : @& ByteArray) (hhi : hi.size < USize.size) (hs : SoaStreamSlotOk hi s) :
    Option UInt64 :=
  checkAddrRangeU64 sz s.width dstIdx0 nU64 (soaReadBaseHi hi hhi s.dst hs.2)
    (soaReadOffHi hi hhi s.dst hs.2) s.dst.disp s.dst.sOff?.isSome s.dst.off32

/-- Linearly update `sIdx` (and optional `sDstIdx?`) in `hi` at `m_rc == 1`. -/
@[expose, always_inline] public def soaFinishHi (d : @& MemSoaDesc) (hi : ByteArray)
    (hhi : hi.size < USize.size) (hs : SoaDescSlotOk hi d)
    (iEnd dstIdx0 nU64 : UInt64) : ByteArray :=
  let hi1 := Frame.set hi d.sIdx iEnd hs.sIdxOk hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d.sIdx iEnd hs.sIdxOk hhi
  match hd : d.sDstIdx? with
  | none => hi1
  | some sO =>
    have hsO : Frame.SlotOk hi1 sO := by
      unfold Frame.SlotOk; rw [hsz1]; have h := hs.sDstOk; simp only [hd] at h; exact h
    Frame.set hi1 sO (dstIdx0 + nU64) hsO (hsz1 ▸ hhi)

/-- Core flat-frame executor for `MemSoaDesc` once `mem.size < USize.size` and `SoaDescSlotOk`
have been established (`0` `have`/`let_fun` barriers). -/
@[expose] public def execMemSoaHiCore (d : @& MemSoaDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hs : SoaDescSlotOk hi d) : KernelLinOut Unit :=
  let i0 := Frame.get hi d.sIdx hs.sIdxOk hhi
  let limVal := soaReadLimHi hi hhi d.lim hs.limOk
  match computeTripCount? i0 limVal d.inclusive d.idx32 d.isRotated with
  | none => .fallback hi mem
  | some (nU64, iEnd) =>
    if nU64 == 0 then
      .ok () hi mem
    else
      let dstIdx0 := soaReadDstIdxHi hi hhi i0 d.sDstIdx? hs.sDstOk
      if soaDstWrapOk d dstIdx0 nU64 then
        let sz : UInt64 := mem.usize.toUInt64
        match evalSoaSrcRange sz i0 nU64 d.s0 hi hhi hs.s0Ok with
        | none => .fallback hi mem
        | some src0 =>
        match evalSoaDstRange sz dstIdx0 nU64 d.s0 hi hhi hs.s0Ok with
        | none => .fallback hi mem
        | some dst0 =>
        match evalSoaSrcRange sz i0 nU64 d.s1 hi hhi hs.s1Ok with
        | none => .fallback hi mem
        | some src1 =>
        match evalSoaDstRange sz dstIdx0 nU64 d.s1 hi hhi hs.s1Ok with
        | none => .fallback hi mem
        | some dst1 =>
          let l0 := soaByteLenU64 nU64 d.s0.width
          let l1 := soaByteLenU64 nU64 d.s1.width
          let n := nU64.toNat
          match d.s2?, d.s3?, hs.s2Ok, hs.s3Ok with
          | none, none, _, _ =>
            if soaNoOverlap2U64 dst0 src0 l0 dst1 src1 l1 then
              let m1 := runMemCpy d.s0.width dst0 src0 n mem
              let m2 := runMemCpy d.s1.width dst1 src1 n m1
              .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m2
            else .fallback hi mem
          | some s2, none, hs2, _ =>
            match evalSoaSrcRange sz i0 nU64 s2 hi hhi hs2 with
            | none => .fallback hi mem
            | some src2 =>
            match evalSoaDstRange sz dstIdx0 nU64 s2 hi hhi hs2 with
            | none => .fallback hi mem
            | some dst2 =>
              let l2 := soaByteLenU64 nU64 s2.width
              if soaNoOverlap3U64 dst0 src0 l0 dst1 src1 l1 dst2 src2 l2 then
                let m1 := runMemCpy d.s0.width dst0 src0 n mem
                let m2 := runMemCpy d.s1.width dst1 src1 n m1
                let m3 := runMemCpy s2.width dst2 src2 n m2
                .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m3
              else .fallback hi mem
          | some s2, some s3, hs2, hs3 =>
            match evalSoaSrcRange sz i0 nU64 s2 hi hhi hs2 with
            | none => .fallback hi mem
            | some src2 =>
            match evalSoaDstRange sz dstIdx0 nU64 s2 hi hhi hs2 with
            | none => .fallback hi mem
            | some dst2 =>
            match evalSoaSrcRange sz i0 nU64 s3 hi hhi hs3 with
            | none => .fallback hi mem
            | some src3 =>
            match evalSoaDstRange sz dstIdx0 nU64 s3 hi hhi hs3 with
            | none => .fallback hi mem
            | some dst3 =>
              let l2 := soaByteLenU64 nU64 s2.width
              let l3 := soaByteLenU64 nU64 s3.width
              if soaNoOverlap4U64 dst0 src0 l0 dst1 src1 l1 dst2 src2 l2 dst3 src3 l3 then
                let m1 := runMemCpy d.s0.width dst0 src0 n mem
                let m2 := runMemCpy d.s1.width dst1 src1 n m1
                let m3 := runMemCpy s2.width dst2 src2 n m2
                let m4 := runMemCpy s3.width dst3 src3 n m3
                .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m4
              else .fallback hi mem
          | none, some _, _, _ => .fallback hi mem
      else .fallback hi mem

/-- Execute a `MemSoaDesc` directly on flat `ByteArray` frame `hi` and linear memory `mem`
via sequential `runMemCpy` (`memcpyLoopCore` at `m_rc == 1`, zero self-`copySlice` COW). -/
@[expose, noinline] public def execMemSoaHi (d : @& MemSoaDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Unit :=
  if _hmem : mem.size < USize.size then
    if hsU : soaDescSlotsOkU hi.usize d then
      execMemSoaHiCore d hi mem hhi (soaDescSlotsOkU_props hhi hsU)
    else .fallback hi mem
  else .fallback hi mem

/-- Out-of-line unboxed scalar-argument address-range check (`0` heap alloc): returns
`0xffffffffffffffff` iff `checkAddrRangeU64` returns `none` (valid addresses satisfy
`start + n * w ≤ sz < USize.size ≤ 2^64` with `n ≥ 1`, so `0xffffffffffffffff` is unreachable). -/
@[noinline] private def soaCheckAddrSentinel (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool) : UInt64 :=
  match checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
  | none => 0xffffffffffffffff
  | some a => a

private theorem soaCheckAddrSentinel_none {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool}
    {memSize : Nat} (hsz : memSize < USize.size) (hszEq : sz = memSize.toUInt64)
    (hn : ¬ (nU64 == 0) = true)
    (h : (soaCheckAddrSentinel sz w idx0 nU64 base off disp hasOff off32 ==
      0xffffffffffffffff) = true) :
    checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none := by
  have h := beq_iff_eq.mp h; unfold soaCheckAddrSentinel at h
  cases hc : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
  | none => rfl
  | some a =>
    rw [hc] at h; dsimp only at h; subst h
    have hfit := checkAddrRangeU64_fit hsz (hszEq ▸ hc)
    have hnPos : 0 < nU64.toNat := Nat.pos_of_ne_zero fun hz => hn (beq_iff_eq.mpr
      (UInt64.toNat.inj hz))
    have hwPos : 1 ≤ w.bytes := by cases w <;> decide
    have hmul : 1 ≤ nU64.toNat * w.bytes := Nat.mul_le_mul hnPos hwPos
    have hlt64 : memSize < 2 ^ 64 := Nat.lt_of_lt_of_le hsz USize.size_le
    have hff : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
    omega

private theorem soaCheckAddrSentinel_some {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool}
    (h : ¬ (soaCheckAddrSentinel sz w idx0 nU64 base off disp hasOff off32 ==
      0xffffffffffffffff) = true) :
    checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
      some (soaCheckAddrSentinel sz w idx0 nU64 base off disp hasOff off32) := by
  unfold soaCheckAddrSentinel at h ⊢
  cases hc : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
  | none => rw [hc] at h; exact absurd rfl h
  | some a => rfl

/-- Out-of-line unboxed scalar-argument copy step (`0` heap alloc, `m_rc == 1`, prevents 9× loop
inlining bloat in `execMemSoaHiCPS`). -/
@[noinline] private def soaCopyStep (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) : ByteArray :=
  runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS

private theorem soaCopyStep_size {w dstStart srcStart n mem hsz hfitD hfitS} :
    (soaCopyStep w dstStart srcStart n mem hsz hfitD hfitS).size = mem.size := runMemCpyU_size ..
private theorem soaCopyStep_eq {w dstStart srcStart n mem hsz hfitD hfitS} :
    soaCopyStep w dstStart srcStart n mem hsz hfitD hfitS =
      runMemCpy w dstStart srcStart n.toNat mem := runMemCpyU_eq ..

@[inline] private def soaCopy2 (wa wb : MemWidth) (d0 s0 d1 s1 n : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfD0 : d0.toNat + n.toNat * wa.bytes ≤ mem.size)
    (hfS0 : s0.toNat + n.toNat * wa.bytes ≤ mem.size)
    (hfD1 : d1.toNat + n.toNat * wb.bytes ≤ mem.size)
    (hfS1 : s1.toNat + n.toNat * wb.bytes ≤ mem.size) : ByteArray :=
  let m1 := soaCopyStep wa d0 s0 n mem hsz hfD0 hfS0
  have h1 : m1.size = mem.size := soaCopyStep_size
  soaCopyStep wb d1 s1 n m1 (h1 ▸ hsz) (h1 ▸ hfD1) (h1 ▸ hfS1)

private theorem soaCopy2_size {wa wb d0 s0 d1 s1 n mem hsz hfD0 hfS0 hfD1 hfS1} :
    (soaCopy2 wa wb d0 s0 d1 s1 n mem hsz hfD0 hfS0 hfD1 hfS1).size = mem.size :=
  soaCopyStep_size.trans soaCopyStep_size
private theorem soaCopy2_eq {wa wb d0 s0 d1 s1 n mem hsz hfD0 hfS0 hfD1 hfS1} :
    soaCopy2 wa wb d0 s0 d1 s1 n mem hsz hfD0 hfS0 hfD1 hfS1 =
      runMemCpy wb d1 s1 n.toNat (runMemCpy wa d0 s0 n.toNat mem) := by
  dsimp only [soaCopy2]; rw [soaCopyStep_eq, soaCopyStep_eq]

@[inline] private def soaSrcSent (sz i0 nU64 : UInt64) (s : @& SoaStreamDesc)
    (hi : @& ByteArray) (hhi : hi.size < USize.size) (hs : SoaStreamSlotOk hi s) : UInt64 :=
  soaCheckAddrSentinel sz s.width i0 nU64 (soaReadBaseHi hi hhi s.src hs.1)
    (soaReadOffHi hi hhi s.src hs.1) s.src.disp s.src.sOff?.isSome s.src.off32

@[inline] private def soaDstSent (sz dstIdx0 nU64 : UInt64) (s : @& SoaStreamDesc)
    (hi : @& ByteArray) (hhi : hi.size < USize.size) (hs : SoaStreamSlotOk hi s) : UInt64 :=
  soaCheckAddrSentinel sz s.width dstIdx0 nU64 (soaReadBaseHi hi hhi s.dst hs.2)
    (soaReadOffHi hi hhi s.dst hs.2) s.dst.disp s.dst.sOff?.isSome s.dst.off32

section SoaCoreHelpers
variable {d : MemSoaDesc} {hi mem : ByteArray} {hhi : hi.size < USize.size}
  {hs : SoaDescSlotOk hi d}

private theorem soaHi_of_core (hmem : mem.size < USize.size)
    (hsU : soaDescSlotsOkU hi.usize d = true) {out : KernelLinOut Unit}
    (h : execMemSoaHiCore d hi mem hhi (soaDescSlotsOkU_props hhi hsU) = out) :
    execMemSoaHi d hi mem hhi = out := by
  unfold execMemSoaHi; rw [dite_eq_left hmem, dite_eq_left hsU]; exact h

private theorem soaCore_eq_fb_trip
    (hN : computeTripCount? (Frame.get hi d.sIdx hs.sIdxOk hhi)
      (soaReadLimHi hi hhi d.lim hs.limOk) d.inclusive d.idx32 d.isRotated = none) :
    execMemSoaHiCore d hi mem hhi hs = .fallback hi mem := by
  unfold execMemSoaHiCore; dsimp only; rw [hN]

private theorem soaCore_eq_ok0 {nU64 iEnd : UInt64}
    (hT : computeTripCount? (Frame.get hi d.sIdx hs.sIdxOk hhi)
      (soaReadLimHi hi hhi d.lim hs.limOk) d.inclusive d.idx32 d.isRotated = some (nU64, iEnd))
    (hz : (nU64 == 0) = true) : execMemSoaHiCore d hi mem hhi hs = .ok () hi mem := by
  unfold execMemSoaHiCore; dsimp only; rw [hT]; dsimp only; rw [ite_eq_left hz]

private theorem soaCore_eq_fb_wrap {nU64 iEnd : UInt64}
    (hT : computeTripCount? (Frame.get hi d.sIdx hs.sIdxOk hhi)
      (soaReadLimHi hi hhi d.lim hs.limOk) d.inclusive d.idx32 d.isRotated = some (nU64, iEnd))
    (hz : ¬ (nU64 == 0) = true)
    (hwr : ¬ soaDstWrapOk d (soaReadDstIdxHi hi hhi (Frame.get hi d.sIdx hs.sIdxOk hhi)
      d.sDstIdx? hs.sDstOk) nU64 = true) : execMemSoaHiCore d hi mem hhi hs = .fallback hi mem := by
  unfold execMemSoaHiCore; dsimp only; rw [hT]; dsimp only; rw [ite_eq_right hz, ite_eq_right hwr]

private theorem soaCore_eq_fb_s0 {nU64 iEnd : UInt64}
    (hT : computeTripCount? (Frame.get hi d.sIdx hs.sIdxOk hhi)
      (soaReadLimHi hi hhi d.lim hs.limOk) d.inclusive d.idx32 d.isRotated = some (nU64, iEnd))
    (hz : ¬ (nU64 == 0) = true)
    (hwr : soaDstWrapOk d (soaReadDstIdxHi hi hhi (Frame.get hi d.sIdx hs.sIdxOk hhi)
      d.sDstIdx? hs.sDstOk) nU64 = true)
    (hF : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s0 hi hhi
        hs.s0Ok = none ∨
      evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
        (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk) nU64 d.s0 hi hhi hs.s0Ok = none) :
    execMemSoaHiCore d hi mem hhi hs = .fallback hi mem := by
  unfold execMemSoaHiCore; dsimp only; rw [hT]; dsimp only; rw [ite_eq_right hz, ite_eq_left hwr]
  rcases hF with h | h
  · rw [h]
  · cases evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s0 hi hhi
      hs.s0Ok <;> simp only [h]

private theorem soaCore_eq_fb_s1 {nU64 iEnd src0 dst0 : UInt64}
    (hT : computeTripCount? (Frame.get hi d.sIdx hs.sIdxOk hhi)
      (soaReadLimHi hi hhi d.lim hs.limOk) d.inclusive d.idx32 d.isRotated = some (nU64, iEnd))
    (hz : ¬ (nU64 == 0) = true)
    (hwr : soaDstWrapOk d (soaReadDstIdxHi hi hhi (Frame.get hi d.sIdx hs.sIdxOk hhi)
      d.sDstIdx? hs.sDstOk) nU64 = true)
    (hS0 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s0 hi hhi
      hs.s0Ok = some src0)
    (hD0 : evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
      (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk) nU64 d.s0 hi hhi hs.s0Ok =
      some dst0)
    (hF : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s1 hi hhi
        hs.s1Ok = none ∨
      evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
        (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk) nU64 d.s1 hi hhi hs.s1Ok = none) :
    execMemSoaHiCore d hi mem hhi hs = .fallback hi mem := by
  unfold execMemSoaHiCore; dsimp only; rw [hT]; dsimp only
  rw [ite_eq_right hz, ite_eq_left hwr, hS0]; dsimp only; rw [hD0]; dsimp only
  rcases hF with h | h
  · rw [h]
  · cases evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s1 hi hhi
      hs.s1Ok <;> simp only [h]

private def soaCoreRest (d : MemSoaDesc) (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (hs : SoaDescSlotOk hi d) (i0 dstIdx0 nU64 iEnd src0 dst0 src1 dst1 : UInt64) :
    KernelLinOut Unit :=
  let sz := mem.usize.toUInt64
  let l0 := soaByteLenU64 nU64 d.s0.width; let l1 := soaByteLenU64 nU64 d.s1.width
  let n := nU64.toNat
  match d.s2?, d.s3?, hs.s2Ok, hs.s3Ok with
  | none, none, _, _ =>
    if soaNoOverlap2U64 dst0 src0 l0 dst1 src1 l1 then
      .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64)
        (runMemCpy d.s1.width dst1 src1 n (runMemCpy d.s0.width dst0 src0 n mem))
    else .fallback hi mem
  | some s2, none, hs2, _ =>
    match evalSoaSrcRange sz i0 nU64 s2 hi hhi hs2 with
    | none => .fallback hi mem
    | some src2 => match evalSoaDstRange sz dstIdx0 nU64 s2 hi hhi hs2 with
      | none => .fallback hi mem
      | some dst2 =>
        if soaNoOverlap3U64 dst0 src0 l0 dst1 src1 l1 dst2 src2 (soaByteLenU64 nU64 s2.width) then
          .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64)
            (runMemCpy s2.width dst2 src2 n
              (runMemCpy d.s1.width dst1 src1 n (runMemCpy d.s0.width dst0 src0 n mem)))
        else .fallback hi mem
  | some s2, some s3, hs2, hs3 =>
    match evalSoaSrcRange sz i0 nU64 s2 hi hhi hs2 with
    | none => .fallback hi mem
    | some src2 => match evalSoaDstRange sz dstIdx0 nU64 s2 hi hhi hs2 with
      | none => .fallback hi mem
      | some dst2 => match evalSoaSrcRange sz i0 nU64 s3 hi hhi hs3 with
        | none => .fallback hi mem
        | some src3 => match evalSoaDstRange sz dstIdx0 nU64 s3 hi hhi hs3 with
          | none => .fallback hi mem
          | some dst3 =>
            if soaNoOverlap4U64 dst0 src0 l0 dst1 src1 l1 dst2 src2 (soaByteLenU64 nU64 s2.width)
                dst3 src3 (soaByteLenU64 nU64 s3.width) then
              .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64)
                (runMemCpy s3.width dst3 src3 n (runMemCpy s2.width dst2 src2 n
                  (runMemCpy d.s1.width dst1 src1 n (runMemCpy d.s0.width dst0 src0 n mem))))
            else .fallback hi mem
  | none, some _, _, _ => .fallback hi mem

private theorem soaCore_after01 {nU64 iEnd src0 dst0 src1 dst1 : UInt64}
    (hT : computeTripCount? (Frame.get hi d.sIdx hs.sIdxOk hhi)
      (soaReadLimHi hi hhi d.lim hs.limOk) d.inclusive d.idx32 d.isRotated = some (nU64, iEnd))
    (hz : ¬ (nU64 == 0) = true)
    (hwr : soaDstWrapOk d (soaReadDstIdxHi hi hhi (Frame.get hi d.sIdx hs.sIdxOk hhi)
      d.sDstIdx? hs.sDstOk) nU64 = true)
    (hS0 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s0 hi hhi
      hs.s0Ok = some src0)
    (hD0 : evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
      (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk) nU64 d.s0 hi hhi hs.s0Ok =
      some dst0)
    (hS1 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s1 hi hhi
      hs.s1Ok = some src1)
    (hD1 : evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
      (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk) nU64 d.s1 hi hhi hs.s1Ok =
      some dst1) :
    execMemSoaHiCore d hi mem hhi hs =
      soaCoreRest d hi mem hhi hs (Frame.get hi d.sIdx hs.sIdxOk hhi)
        (soaReadDstIdxHi hi hhi (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk)
        nU64 iEnd src0 dst0 src1 dst1 := by
  unfold execMemSoaHiCore soaCoreRest; dsimp only; rw [hT]
  simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]

variable {i0 dstIdx0 nU64 iEnd src0 dst0 src1 dst1 : UInt64}

private theorem soaRest_2 (hm2 : d.s2? = none) (hm3 : d.s3? = none) :
    soaCoreRest d hi mem hhi hs i0 dstIdx0 nU64 iEnd src0 dst0 src1 dst1 =
      if soaNoOverlap2U64 dst0 src0 (soaByteLenU64 nU64 d.s0.width)
          dst1 src1 (soaByteLenU64 nU64 d.s1.width) then
        .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64)
          (runMemCpy d.s1.width dst1 src1 nU64.toNat
            (runMemCpy d.s0.width dst0 src0 nU64.toNat mem))
      else .fallback hi mem := by
  unfold soaCoreRest; generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
  revert p2 p3; rw [hm2, hm3]; intro _ _; rfl

private theorem soaRest_bad {s3 : SoaStreamDesc} (hm2 : d.s2? = none) (hm3 : d.s3? = some s3) :
    soaCoreRest d hi mem hhi hs i0 dstIdx0 nU64 iEnd src0 dst0 src1 dst1 = .fallback hi mem := by
  unfold soaCoreRest; generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
  revert p2 p3; rw [hm2, hm3]; intro _ _; rfl

private theorem soaRest_fb_s2 {s2 : SoaStreamDesc} (hm2 : d.s2? = some s2)
    (hs2 : SoaStreamSlotOk hi s2)
    (hF : evalSoaSrcRange mem.usize.toUInt64 i0 nU64 s2 hi hhi hs2 = none ∨
      evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s2 hi hhi hs2 = none) :
    soaCoreRest d hi mem hhi hs i0 dstIdx0 nU64 iEnd src0 dst0 src1 dst1 = .fallback hi mem := by
  unfold soaCoreRest; generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
  revert p2 p3; rw [hm2]; cases d.s3? <;> (
    intro p2 _; dsimp only at p2 ⊢
    rcases hF with h | h; · rw [h]
    · cases evalSoaSrcRange mem.usize.toUInt64 i0 nU64 s2 hi hhi p2 <;> simp only [h])

private theorem soaRest_3 {src2 dst2 : UInt64} {s2 : SoaStreamDesc} (hm2 : d.s2? = some s2)
    (hm3 : d.s3? = none) {hs2 : SoaStreamSlotOk hi s2}
    (hS2 : evalSoaSrcRange mem.usize.toUInt64 i0 nU64 s2 hi hhi hs2 = some src2)
    (hD2 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s2 hi hhi hs2 = some dst2) :
    soaCoreRest d hi mem hhi hs i0 dstIdx0 nU64 iEnd src0 dst0 src1 dst1 =
      if soaNoOverlap3U64 dst0 src0 (soaByteLenU64 nU64 d.s0.width)
          dst1 src1 (soaByteLenU64 nU64 d.s1.width) dst2 src2 (soaByteLenU64 nU64 s2.width) then
        .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64)
          (runMemCpy s2.width dst2 src2 nU64.toNat
            (runMemCpy d.s1.width dst1 src1 nU64.toNat
              (runMemCpy d.s0.width dst0 src0 nU64.toNat mem)))
      else .fallback hi mem := by
  unfold soaCoreRest; generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
  revert p2 p3; rw [hm2, hm3]; intro p2 _; dsimp only at p2 ⊢; rw [hS2]; dsimp only; rw [hD2]

private theorem soaRest_fb_s3 {src2 dst2 : UInt64} {s2 s3 : SoaStreamDesc} (hm2 : d.s2? = some s2)
    (hm3 : d.s3? = some s3) {hs2 : SoaStreamSlotOk hi s2} (hs3 : SoaStreamSlotOk hi s3)
    (hS2 : evalSoaSrcRange mem.usize.toUInt64 i0 nU64 s2 hi hhi hs2 = some src2)
    (hD2 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s2 hi hhi hs2 = some dst2)
    (hF : evalSoaSrcRange mem.usize.toUInt64 i0 nU64 s3 hi hhi hs3 = none ∨
      evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s3 hi hhi hs3 = none) :
    soaCoreRest d hi mem hhi hs i0 dstIdx0 nU64 iEnd src0 dst0 src1 dst1 = .fallback hi mem := by
  unfold soaCoreRest; generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
  revert p2 p3; rw [hm2, hm3]; intro p2 p3; dsimp only at p2 p3 ⊢
  rw [hS2]; dsimp only; rw [hD2]; dsimp only
  rcases hF with h | h; · rw [h]
  · cases evalSoaSrcRange mem.usize.toUInt64 i0 nU64 s3 hi hhi p3 <;> simp only [h]

private theorem soaRest_4 {src2 dst2 src3 dst3 : UInt64} {s2 s3 : SoaStreamDesc}
    (hm2 : d.s2? = some s2) (hm3 : d.s3? = some s3)
    {hs2 : SoaStreamSlotOk hi s2} {hs3 : SoaStreamSlotOk hi s3}
    (hS2 : evalSoaSrcRange mem.usize.toUInt64 i0 nU64 s2 hi hhi hs2 = some src2)
    (hD2 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s2 hi hhi hs2 = some dst2)
    (hS3 : evalSoaSrcRange mem.usize.toUInt64 i0 nU64 s3 hi hhi hs3 = some src3)
    (hD3 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s3 hi hhi hs3 = some dst3) :
    soaCoreRest d hi mem hhi hs i0 dstIdx0 nU64 iEnd src0 dst0 src1 dst1 =
      if soaNoOverlap4U64 dst0 src0 (soaByteLenU64 nU64 d.s0.width)
          dst1 src1 (soaByteLenU64 nU64 d.s1.width) dst2 src2 (soaByteLenU64 nU64 s2.width)
          dst3 src3 (soaByteLenU64 nU64 s3.width) then
        .ok () (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64)
          (runMemCpy s3.width dst3 src3 nU64.toNat (runMemCpy s2.width dst2 src2 nU64.toNat
            (runMemCpy d.s1.width dst1 src1 nU64.toNat
              (runMemCpy d.s0.width dst0 src0 nU64.toNat mem))))
      else .fallback hi mem := by
  unfold soaCoreRest; generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
  revert p2 p3; rw [hm2, hm3]; intro p2 p3; dsimp only at p2 p3 ⊢
  rw [hS2]; dsimp only; rw [hD2]; dsimp only; rw [hS3]; dsimp only; rw [hD3]

end SoaCoreHelpers

/-- Zero-allocation CPS flat-`ByteArray` executor for `MemSoaDesc`: identical semantics to
`execMemSoaHi` with `0` `Option`/`Prod`/`KernelLinOut` heap allocations (`0 inc / 0 dec`). -/
@[inline] public def execMemSoaHiCPS {α : Type} (d : @& MemSoaDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hmem : mem.size < USize.size then
    if hsU : soaDescSlotsOkU hi.usize d then
      let hs := soaDescSlotsOkU_props hhi hsU
      let i0 := Frame.get hi d.sIdx hs.sIdxOk hhi
      let limVal := soaReadLimHi hi hhi d.lim hs.limOk
      withTripCountD i0 limVal d.inclusive d.idx32 d.isRotated
        (fun hN => kFail hi mem (soaHi_of_core hmem hsU (soaCore_eq_fb_trip hN)))
        fun nU64 iEnd hT =>
          if hz : nU64 == 0 then
            kOk hi mem (soaHi_of_core hmem hsU (soaCore_eq_ok0 hT hz))
          else
            let dstIdx0 := soaReadDstIdxHi hi hhi i0 d.sDstIdx? hs.sDstOk
            if hwr : soaDstWrapOk d dstIdx0 nU64 then
              let sz : UInt64 := mem.usize.toUInt64
              have hszEq : sz = mem.size.toUInt64 := mem_usize_toUInt64 hmem
              let src0 := soaSrcSent sz i0 nU64 d.s0 hi hhi hs.s0Ok
              if hS0F : src0 == 0xffffffffffffffff then
                kFail hi mem (soaHi_of_core hmem hsU (soaCore_eq_fb_s0 hT hz hwr
                  (Or.inl (soaCheckAddrSentinel_none hmem hszEq hz hS0F))))
              else
                let dst0 := soaDstSent sz dstIdx0 nU64 d.s0 hi hhi hs.s0Ok
                if hD0F : dst0 == 0xffffffffffffffff then
                  kFail hi mem (soaHi_of_core hmem hsU (soaCore_eq_fb_s0 hT hz hwr
                    (Or.inr (soaCheckAddrSentinel_none hmem hszEq hz hD0F))))
                else
                  have hS0 : evalSoaSrcRange sz i0 nU64 d.s0 hi hhi hs.s0Ok = some src0 :=
                    soaCheckAddrSentinel_some hS0F
                  have hD0 : evalSoaDstRange sz dstIdx0 nU64 d.s0 hi hhi hs.s0Ok = some dst0 :=
                    soaCheckAddrSentinel_some hD0F
                  let src1 := soaSrcSent sz i0 nU64 d.s1 hi hhi hs.s1Ok
                  if hS1F : src1 == 0xffffffffffffffff then
                    kFail hi mem (soaHi_of_core hmem hsU (soaCore_eq_fb_s1 hT hz hwr hS0 hD0
                      (Or.inl (soaCheckAddrSentinel_none hmem hszEq hz hS1F))))
                  else
                    let dst1 := soaDstSent sz dstIdx0 nU64 d.s1 hi hhi hs.s1Ok
                    if hD1F : dst1 == 0xffffffffffffffff then
                      kFail hi mem (soaHi_of_core hmem hsU (soaCore_eq_fb_s1 hT hz hwr hS0 hD0
                        (Or.inr (soaCheckAddrSentinel_none hmem hszEq hz hD1F))))
                    else
                      have hS1 : evalSoaSrcRange sz i0 nU64 d.s1 hi hhi hs.s1Ok = some src1 :=
                        soaCheckAddrSentinel_some hS1F
                      have hD1 : evalSoaDstRange sz dstIdx0 nU64 d.s1 hi hhi hs.s1Ok = some dst1 :=
                        soaCheckAddrSentinel_some hD1F
                      let l0 := soaByteLenU64 nU64 d.s0.width
                      let l1 := soaByteLenU64 nU64 d.s1.width
                      have hfS0 := checkAddrRangeU64_fit hmem (hszEq ▸ hS0)
                      have hfD0 := checkAddrRangeU64_fit hmem (hszEq ▸ hD0)
                      have hfS1 := checkAddrRangeU64_fit hmem (hszEq ▸ hS1)
                      have hfD1 := checkAddrRangeU64_fit hmem (hszEq ▸ hD1)
                      have h01 := soaCore_after01 hT hz hwr hS0 hD0 hS1 hD1
                      match hm2 : d.s2? with
                      | none =>
                        match hm3 : d.s3? with
                        | none =>
                          have hC := h01.trans (soaRest_2 hm2 hm3)
                          if hno : soaNoOverlap2U64 dst0 src0 l0 dst1 src1 l1 then
                            let m2 := soaCopy2 d.s0.width d.s1.width dst0 src0 dst1 src1 nU64 mem
                              hmem hfD0 hfS0 hfD1 hfS1
                            kOk (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m2
                              (soaHi_of_core hmem hsU (by
                                rw [hC, ite_eq_left hno]; dsimp only [m2]; rw [soaCopy2_eq]))
                          else kFail hi mem (soaHi_of_core hmem hsU (hC.trans (ite_eq_right hno)))
                        | some _ =>
                          kFail hi mem (soaHi_of_core hmem hsU (h01.trans (soaRest_bad hm2 hm3)))
                      | some s2 =>
                        have hs2 : SoaStreamSlotOk hi s2 := by
                          have h := hs.s2Ok; rw [hm2] at h; exact h
                        let src2 := soaSrcSent sz i0 nU64 s2 hi hhi hs2
                        if hS2F : src2 == 0xffffffffffffffff then
                          kFail hi mem (soaHi_of_core hmem hsU (h01.trans (soaRest_fb_s2 hm2 hs2
                            (Or.inl (soaCheckAddrSentinel_none hmem hszEq hz hS2F)))))
                        else
                          let dst2 := soaDstSent sz dstIdx0 nU64 s2 hi hhi hs2
                          if hD2F : dst2 == 0xffffffffffffffff then
                            kFail hi mem (soaHi_of_core hmem hsU (h01.trans (soaRest_fb_s2 hm2 hs2
                              (Or.inr (soaCheckAddrSentinel_none hmem hszEq hz hD2F)))))
                          else
                            have hS2 : evalSoaSrcRange sz i0 nU64 s2 hi hhi hs2 = some src2 :=
                              soaCheckAddrSentinel_some hS2F
                            have hD2 : evalSoaDstRange sz dstIdx0 nU64 s2 hi hhi hs2 = some dst2 :=
                              soaCheckAddrSentinel_some hD2F
                            let l2 := soaByteLenU64 nU64 s2.width
                            have hfS2 := checkAddrRangeU64_fit hmem (hszEq ▸ hS2)
                            have hfD2 := checkAddrRangeU64_fit hmem (hszEq ▸ hD2)
                            match hm3 : d.s3? with
                            | none =>
                              have hC := h01.trans (soaRest_3 hm2 hm3 hS2 hD2)
                              if hno : soaNoOverlap3U64 dst0 src0 l0 dst1 src1 l1 dst2 src2 l2 then
                                let m2 := soaCopy2 d.s0.width d.s1.width dst0 src0 dst1 src1 nU64
                                  mem hmem hfD0 hfS0 hfD1 hfS1
                                have hm2Sz : m2.size = mem.size := soaCopy2_size
                                let m3 := soaCopyStep s2.width dst2 src2 nU64 m2
                                  (hm2Sz ▸ hmem) (hm2Sz ▸ hfD2) (hm2Sz ▸ hfS2)
                                kOk (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m3
                                  (soaHi_of_core hmem hsU (by
                                    rw [hC, ite_eq_left hno]; dsimp only [m3, m2]
                                    rw [soaCopyStep_eq, soaCopy2_eq]))
                              else kFail hi mem (soaHi_of_core hmem hsU
                                (hC.trans (ite_eq_right hno)))
                            | some s3 =>
                              have hs3 : SoaStreamSlotOk hi s3 := by
                                have h := hs.s3Ok; rw [hm3] at h; exact h
                              let src3 := soaSrcSent sz i0 nU64 s3 hi hhi hs3
                              if hS3F : src3 == 0xffffffffffffffff then
                                kFail hi mem (soaHi_of_core hmem hsU (h01.trans
                                  (soaRest_fb_s3 hm2 hm3 hs3 hS2 hD2
                                    (Or.inl (soaCheckAddrSentinel_none hmem hszEq hz hS3F)))))
                              else
                                let dst3 := soaDstSent sz dstIdx0 nU64 s3 hi hhi hs3
                                if hD3F : dst3 == 0xffffffffffffffff then
                                  kFail hi mem (soaHi_of_core hmem hsU (h01.trans
                                    (soaRest_fb_s3 hm2 hm3 hs3 hS2 hD2
                                      (Or.inr (soaCheckAddrSentinel_none hmem hszEq hz hD3F)))))
                                else
                                  have hS3 :
                                      evalSoaSrcRange sz i0 nU64 s3 hi hhi hs3 = some src3 :=
                                    soaCheckAddrSentinel_some hS3F
                                  have hD3 :
                                      evalSoaDstRange sz dstIdx0 nU64 s3 hi hhi hs3 = some dst3 :=
                                    soaCheckAddrSentinel_some hD3F
                                  let l3 := soaByteLenU64 nU64 s3.width
                                  have hfS3 := checkAddrRangeU64_fit hmem (hszEq ▸ hS3)
                                  have hfD3 := checkAddrRangeU64_fit hmem (hszEq ▸ hD3)
                                  have hC := h01.trans (soaRest_4 hm2 hm3 hS2 hD2 hS3 hD3)
                                  if hno : soaNoOverlap4U64 dst0 src0 l0 dst1 src1 l1
                                      dst2 src2 l2 dst3 src3 l3 then
                                    let m2 := soaCopy2 d.s0.width d.s1.width dst0 src0 dst1 src1
                                      nU64 mem hmem hfD0 hfS0 hfD1 hfS1
                                    have hm2Sz : m2.size = mem.size := soaCopy2_size
                                    let m4 := soaCopy2 s2.width s3.width dst2 src2 dst3 src3 nU64 m2
                                      (hm2Sz ▸ hmem) (hm2Sz ▸ hfD2) (hm2Sz ▸ hfS2)
                                      (hm2Sz ▸ hfD3) (hm2Sz ▸ hfS3)
                                    kOk (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m4
                                      (soaHi_of_core hmem hsU (by
                                        rw [hC, ite_eq_left hno]; dsimp only [m4, m2]
                                        rw [soaCopy2_eq, soaCopy2_eq]))
                                  else kFail hi mem (soaHi_of_core hmem hsU
                                    (hC.trans (ite_eq_right hno)))
            else kFail hi mem (soaHi_of_core hmem hsU (soaCore_eq_fb_wrap hT hz hwr))
    else kFail hi mem (by unfold execMemSoaHi; rw [dite_eq_left hmem, dite_eq_right hsU])
  else kFail hi mem (by unfold execMemSoaHi; rw [dite_eq_right hmem])

private theorem dite_eq_const {α : Type} {p : Prop} [Decidable p] {x : α}
    {t : p → α} {f : ¬ p → α} (ht : ∀ h, t h = x) (hf : ∀ h, f h = x) : dite p t f = x := by
  by_cases hp : p; · rw [dite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp]; exact hf hp

private theorem soaTripAfterD_eq {α : Type} {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {x : α}
    {onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α}
    {k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α}
    {effLim : UInt64} {heff} (hF : ∀ h, onFail h = x) (hT : ∀ n i h, k n i h = x) :
    withTripCountAfterD i0 limVal inclusive idx32 isRotated onFail k effLim heff = x := by
  cases isRotated <;> dsimp only [withTripCountAfterD]
  · exact dite_eq_const (fun _ => hT _ _ _) (fun _ => hT _ _ _)
  · exact dite_eq_const (fun _ => dite_eq_const (fun _ => hT _ _ _) (fun _ => hT _ _ _))
      (fun _ => hF _)

private theorem soaTripD_eq {α : Type} {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {x : α}
    {onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α}
    {k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ n i h, k n i h = x) :
    withTripCountD i0 limVal inclusive idx32 isRotated onFail k = x := by
  cases idx32 <;> cases inclusive <;> dsimp only [withTripCountD]
  · exact soaTripAfterD_eq hF hT
  · exact dite_eq_const (fun _ => soaTripAfterD_eq hF hT) (fun _ => hF _)
  · exact dite_eq_const (fun _ => soaTripAfterD_eq hF hT) (fun _ => hF _)
  · exact dite_eq_const (fun _ => soaTripAfterD_eq hF hT) (fun _ => hF _)

private theorem execMemSoaHiCPS_const {α : Type} (d : MemSoaDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (x : α)
    (kOk : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .fallback hi' mem' → α)
    (hOk : ∀ hi' mem' h, kOk hi' mem' h = x)
    (hFl : ∀ h, kFail hi mem h = x) :
    execMemSoaHiCPS d hi mem hhi kOk kFail = x := by
  unfold execMemSoaHiCPS
  refine dite_eq_const (fun _ => ?_) (fun _ => hFl _)
  refine dite_eq_const (fun _ => ?_) (fun _ => hFl _)
  refine soaTripD_eq (fun _ => hFl _) fun _ _ _ => ?_
  refine dite_eq_const (fun _ => hOk _ _ _) fun _ => ?_
  refine dite_eq_const (fun _ => ?_) (fun _ => hFl _)
  refine dite_eq_const (fun _ => hFl _) fun _ => dite_eq_const (fun _ => hFl _) fun _ => ?_
  refine dite_eq_const (fun _ => hFl _) fun _ => dite_eq_const (fun _ => hFl _) fun _ => ?_
  split
  · dsimp (config := { zeta := false }) only; split
    · exact dite_eq_const (fun _ => hOk _ _ _) (fun _ => hFl _)
    · exact hFl _
  · dsimp (config := { zeta := false }) only
    refine dite_eq_const (fun _ => hFl _) fun _ => dite_eq_const (fun _ => hFl _) fun _ => ?_
    split
    · exact dite_eq_const (fun _ => hOk _ _ _) (fun _ => hFl _)
    · refine dite_eq_const (fun _ => hFl _) fun _ => dite_eq_const (fun _ => hFl _) fun _ => ?_
      exact dite_eq_const (fun _ => hOk _ _ _) (fun _ => hFl _)

private theorem soaDispOk {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) {hi' mem' : ByteArray}
    (h : o = .ok () hi' mem') : kOk hi' mem' h = memLinOutDispatch o kOk kFail := by subst h; rfl
private theorem soaDispFb {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) {hi' mem' : ByteArray}
    (h : o = .fallback hi' mem') :
    kFail hi' mem' h = memLinOutDispatch o kOk kFail := by subst h; rfl

/-- `execMemSoaHiCPS` agrees extensionally with `execMemSoaHi` for all continuations. -/
public theorem execMemSoaHiCPS_eq {α : Type} (d : MemSoaDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .fallback hi' mem' → α) :
    execMemSoaHiCPS d hi mem hhi kOk kFail =
      memLinOutDispatch (execMemSoaHi d hi mem hhi) kOk kFail :=
  execMemSoaHiCPS_const d hi mem hhi _ kOk kFail
    (fun _ _ h => soaDispOk kOk kFail h) (fun h => soaDispFb kOk kFail h)

/-- On `.fallback`, `execMemSoaHi` returns `(hi, mem)` unchanged (`0` COW clones). -/
public theorem execMemSoaHi_fallback_eq {d : MemSoaDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size}
    (h : execMemSoaHi d hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  have h1 := execMemSoaHiCPS_const d hi mem hhi (hi, mem)
    (fun _ _ _ => (hi, mem)) (fun hi1 mem1 _ => (hi1, mem1)) (fun _ _ _ => rfl) (fun _ => rfl)
  rw [execMemSoaHiCPS_eq] at h1
  have h2 : memLinOutDispatch (execMemSoaHi d hi mem hhi)
      (fun _ _ _ => (hi, mem)) (fun hi1 mem1 _ => (hi1, mem1)) = (hi', mem') := by
    generalize execMemSoaHi d hi mem hhi = o at h ⊢; subst h; rfl
  exact Prod.mk.inj (h2.symm.trans h1)

/-- Reference `List UInt64` frame + `ByteArray` evaluator for `MemSoaDesc` (matching
`execMemKernelFrame` for differential parity tests). -/
public def execMemSoaFrame (d : MemSoaDesc) (f : List UInt64) (mem : ByteArray) :
    Option (List UInt64 × ByteArray) :=
  let hi := ByteArray.mk (Id.run do
    let mut b := Array.mkEmpty (f.length * 8)
    for v in f do
      for j in [:8] do
        b := b.push (v >>> UInt64.ofNat (j * 8)).toUInt8
    return b)
  if hhi : hi.size < USize.size then
    match execMemSoaHi d hi mem hhi with
    | .fallback _ _ => none
    | .ok () hi' mem' =>
      let f' := (List.range f.length).map fun idx =>
        let off := idx * 8
        if h : off + 7 < hi'.size then
          (hi'[off]'(by omega)).toUInt64 |||
          ((hi'[off + 1]'(by omega)).toUInt64 <<< 8) |||
          ((hi'[off + 2]'(by omega)).toUInt64 <<< 16) |||
          ((hi'[off + 3]'(by omega)).toUInt64 <<< 24) |||
          ((hi'[off + 4]'(by omega)).toUInt64 <<< 32) |||
          ((hi'[off + 5]'(by omega)).toUInt64 <<< 40) |||
          ((hi'[off + 6]'(by omega)).toUInt64 <<< 48) |||
          ((hi'[off + 7]'h).toUInt64 <<< 56)
        else 0
      some (f', mem')
  else none

/-! ## 4. Symbolic Straight-Line Loop Recognizer (`checkMemSoaAt`) -/

/-- Symbolic slot value tracked within a single straight-line `MemSoaKernel` body iteration. -/
public inductive MemSoaSymVal where
  | unk
  | init (s : Slot)
  | const (v : UInt64)
  | offIdx (idxSlot : Slot) (sOff? : Option Slot) (off32 : Bool)
  | byteOff (w : MemWidth) (idxSlot : Slot) (sOff? : Option Slot) (off32 : Bool)
  | ptrAddr (w : MemWidth) (idxSlot : Slot) (addr : MemAddrSpec)
  | loaded (lid : Nat) (w : MemWidth) (src : MemAddrSpec)
  | nextIdx (idxSlot : Slot) (idx32 : Bool)
  deriving Inhabited

@[expose] public section
deriving instance BEq for MemSoaSymVal
end

/-- Symbolic state accumulated while walking a single straight-line `MemSoaKernel` body. -/
public structure MemSoaSymState where
  slots   : Array MemSoaSymVal
  written : Array Bool
  loads   : Array (MemWidth × MemAddrSpec × Bool)
  dstIdx? : Option Slot
  streams : Array SoaStreamDesc

/-- Initial symbolic state at loop body entry (`slots[s] = .init s`, optional `hCmp` dirty). -/
@[expose] public def initMemSoaSymState (ns : Nat) (hCmp? : Option Slot) : MemSoaSymState :=
  let slots0 := Array.ofFn (n := ns) fun s => MemSoaSymVal.init (UInt16.ofNat s.val)
  let written0 := Array.replicate ns false
  let (slots, written) := match hCmp? with
    | none => (slots0, written0)
    | some hc =>
      if hc.toNat < ns then
        (slots0.set! hc.toNat .unk, written0.set! hc.toNat true)
      else (slots0, written0)
  { slots := slots
    written := written
    loads := #[]
    dstIdx? := none
    streams := #[] }

/-- Write symbolic value `v` to slot `d` and mark `d` as written. -/
@[expose] public def MemSoaSymState.setSlot (st : MemSoaSymState) (d : Slot) (v : MemSoaSymVal) :
    Option MemSoaSymState :=
  if d.toNat < st.slots.size && st.slots.size == st.written.size then
    some { st with
      slots := st.slots.set! d.toNat v
      written := st.written.set! d.toNat true }
  else none

/-- Resolve a slot's symbolic value as a pointer address for width `w`. -/
@[expose] public def resolveSoaPtr? (w : MemWidth) (v : MemSoaSymVal) :
    Option (Slot × MemAddrSpec) :=
  match w, v with
  | _, .ptrAddr w' idx addr =>
    if w' == w then some (idx, addr) else none
  | .w1, .offIdx idx (some base) false =>
    some (idx, { sBase := base, sOff? := none, off32 := false, disp := 0 })
  | _, _ => none

/-- Resolve `(baseSlot, idxSlot)` of a scaled-indexed load/store (`ld1x`/`ld4x`/`ld8x`,
`st1x`/`st4x`/`st8x`). -/
@[expose] public def resolveSoaIndexedAddr? (st : MemSoaSymState) (b i : Slot) (disp : UInt64) :
    Option (Slot × MemAddrSpec) :=
  match st.slots.getD b.toNat .unk, st.slots.getD i.toNat .unk with
  | .init base, .init idx =>
    some (idx, { sBase := base, sOff? := none, off32 := false, disp := disp })
  | .init base, .offIdx idx sOff? off32 =>
    some (idx, { sBase := base, sOff? := sOff?, off32 := off32, disp := disp })
  | _, _ => none

/-- Record a load of width `w` at `(idx, src)` into slot `d` (capped at `4` loads). -/
@[expose] public def stepMemSoaLoad (sIdx : Slot) (st : MemSoaSymState) (d : Slot) (w : MemWidth)
    (idx : Slot) (src : MemAddrSpec) : Option MemSoaSymState :=
  if idx == sIdx && st.loads.size < 4 then
    let lid := st.loads.size
    let st1 := { st with loads := st.loads.push (w, src, false) }
    st1.setSlot d (.loaded lid w src)
  else none

/-- Record a store of width `w` at `(dstIdx, dstAddr)` from value slot `vSlot`
(appending to `streams`, capped at `4` streams). -/
@[expose] public def stepMemSoaStore (st : MemSoaSymState) (w : MemWidth) (dstIdx : Slot)
    (dstAddr : MemAddrSpec) (vSlot : Slot) : Option MemSoaSymState :=
  if 4 ≤ st.streams.size then none
  else
    let dstOk := match st.dstIdx? with | none => true | some di => di == dstIdx
    if !dstOk then none
    else
      match st.slots.getD vSlot.toNat .unk with
      | .loaded lid w' src =>
        if w' == w && lid < st.loads.size then
          let entry := st.loads.getD lid (.w1, default, false)
          if entry.1 == w && entry.2.1 == src then
            some { st with
              loads := st.loads.set! lid (w, src, true)
              dstIdx? := some dstIdx
              streams := st.streams.push { width := w, src := src, dst := dstAddr } }
          else none
        else none
      | _ => none

/-- Step one straight-line instruction inside a candidate `MemSoaKernel` loop body. -/
@[expose] public def stepMemSoaSym (sIdx : Slot) (st : MemSoaSymState) (ins : Instr) :
    Option MemSoaSymState :=
  let scaleOff (d a : Slot) (w? : Option MemWidth) : Option MemSoaSymState :=
    match w?, st.slots.getD a.toNat .unk with
    | some w, .init idx => st.setSlot d (.byteOff w idx none false)
    | some w, .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
    | _, _ => none
  let ldP (d a : Slot) (w : MemWidth) (mask : UInt64) : Option MemSoaSymState :=
    if mask == w.loadMask then
      match resolveSoaPtr? w (st.slots.getD a.toNat .unk) with
      | some (idx, addr) => stepMemSoaLoad sIdx st d w idx addr
      | none => none
    else none
  let ldD (d b : Slot) (w : MemWidth) (disp mask : UInt64) : Option MemSoaSymState :=
    if mask == w.loadMask then
      match resolveSoaPtr? w (st.slots.getD b.toNat .unk) with
      | some (idx, addr) => stepMemSoaLoad sIdx st d w idx { addr with disp := addr.disp + disp }
      | none => none
    else none
  let ldX (d b i : Slot) (w : MemWidth) (disp mask : UInt64) : Option MemSoaSymState :=
    if mask == w.loadMask then
      match resolveSoaIndexedAddr? st b i disp with
      | some (idx, addr) => stepMemSoaLoad sIdx st d w idx addr
      | none => none
    else none
  let stP (v a : Slot) (w : MemWidth) : Option MemSoaSymState :=
    match resolveSoaPtr? w (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepMemSoaStore st w idx addr v
    | none => none
  let stD (v b : Slot) (w : MemWidth) (disp : UInt64) : Option MemSoaSymState :=
    match resolveSoaPtr? w (st.slots.getD b.toNat .unk) with
    | some (idx, addr) => stepMemSoaStore st w idx { addr with disp := addr.disp + disp } v
    | none => none
  let stX (v b i : Slot) (w : MemWidth) (disp : UInt64) : Option MemSoaSymState :=
    match resolveSoaIndexedAddr? st b i disp with
    | some (idx, addr) => stepMemSoaStore st w idx addr v
    | none => none
  match ins with
  | .mov d a | .zext d a =>
    if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk) else none
  | .movI d imm => st.setSlot d (.const imm)
  | .trunc d a mask =>
    match st.slots.getD a.toNat .unk with
    | .const c => st.setSlot d (.const (c &&& mask))
    | .loaded lid w src =>
      if mask == w.loadMask then st.setSlot d (.loaded lid w src) else none
    | _ => none
  | .shlI d a amt mask =>
    if mask == 0xffffffffffffffff then
      scaleOff d a (if amt == 2 then some .w4 else if amt == 3 then some .w8 else none)
    else none
  | .mulI d a imm mask =>
    if mask == 0xffffffffffffffff then
      scaleOff d a (if imm == 4 then some .w4 else if imm == 8 then some .w8 else none)
    else none
  | .addM d a b mask =>
    let va := st.slots.getD a.toNat .unk
    let vb := st.slots.getD b.toNat .unk
    let mkOff (b32 : Bool) : Option MemSoaSymState :=
      match va, vb with
      | .init sA, .init sB =>
        if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) b32)
        else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) b32)
        else none
      | _, _ => none
    if mask == 0xffffffffffffffff then
      match va, vb with
      | .init base, .byteOff w idx sOff? off32
      | .byteOff w idx sOff? off32, .init base =>
        st.setSlot d (.ptrAddr w idx { sBase := base, sOff? := sOff?, off32 := off32, disp := 0 })
      | _, _ => mkOff false
    else if mask == 0xffffffff then mkOff true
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
  | .ld1 d a m => ldP d a .w1 m
  | .ld4 d a m => ldP d a .w4 m
  | .ld8 d a m => ldP d a .w8 m
  | .ld1d d b disp m => ldD d b .w1 disp m
  | .ld4d d b disp m => ldD d b .w4 disp m
  | .ld8d d b disp m => ldD d b .w8 disp m
  | .ld1x d b i disp m => ldX d b i .w1 disp m
  | .ld4x d b i disp m => ldX d b i .w4 disp m
  | .ld8x d b i disp m => ldX d b i .w8 disp m
  | .st1 v a => stP v a .w1
  | .st4 v a => stP v a .w4
  | .st8 v a => stP v a .w8
  | .st1d v b disp => stD v b .w1 disp
  | .st4d v b disp => stD v b .w4 disp
  | .st8d v b disp => stD v b .w8 disp
  | .st1x v b i disp => stX v b i .w1 disp
  | .st4x v b i disp => stX v b i .w4 disp
  | .st8x v b i disp => stX v b i .w8 disp
  | _ => none

/-- Walk a straight-line `MemSoaKernel` body starting at `cur` until `.jmp stopOff`
(`stopAtExact = false`) or `cur == stopOff` (`stopAtExact = true`). -/
@[expose] public def evalMemSoaBody (fnEntry : Nat) (slice : Array Instr) (sIdx : Slot)
    (stopOff : Nat) (stopAtExact : Bool := false) :
    Nat → Nat → MemSoaSymState → Option MemSoaSymState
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
      match stepMemSoaSym sIdx st ins with
      | none => none
      | some st' => evalMemSoaBody fnEntry slice sIdx stopOff stopAtExact fuel (cur + 1) st'

/-- Step a rotated latch symbolically on `stBody`. -/
@[expose] public def stepMemSoaRotLatchSym (linfo : MemRotLatchInfo) (stBody : MemSoaSymState) :
    Option MemSoaSymState :=
  if linfo.isIncJlt then
    if stBody.slots.getD linfo.sIdx.toNat .unk == .init linfo.sIdx then
      stBody.setSlot linfo.sIdx (.nextIdx linfo.sIdx false)
    else none
  else
    match linfo.hCmp? with
    | none => some stBody
    | some hc => stBody.setSlot hc .unk

/-- Check that both `src` and `dst` address slots of `s` are `< ns` and unwritten in `written`. -/
@[expose] public def soaStreamInvariant (s : SoaStreamDesc) (written : Array Bool)
    (ns : Nat) : Bool :=
  memAddrInvariant s.src written ns && memAddrInvariant s.dst written ns

/-- Extract fixed `(s0, s1, s2?, s3?)` when `2 ≤ streams.size ≤ 4`. -/
private def unpackSoaStreams? (streams : Array SoaStreamDesc) :
    Option (SoaStreamDesc × SoaStreamDesc × Option SoaStreamDesc × Option SoaStreamDesc) :=
  match streams.toList with
  | [s0, s1] => some (s0, s1, none, none)
  | [s0, s1, s2] => some (s0, s1, some s2, none)
  | [s0, s1, s2, s3] => some (s0, s1, some s2, some s3)
  | _ => none

/-- Validate symbolic end-of-body state `st` for an unrotated or rotated `2..4`-stream SoA loop. -/
public def validateMemSoaState (fn : FnInfo) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : MemSoaSymState) : Option MemSoaDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns then none
  else
    match unpackSoaStreams? st.streams, st.dstIdx? with
    | some (s0, s1, s2?, s3?), some dstIdx =>
      let idx32? : Option Bool :=
        match st.slots.getD sIdx.toNat .unk with
        | .nextIdx si b32 => if si == sIdx then some b32 else none
        | _ => none
      match idx32? with
      | none => none
      | some idx32 =>
        let sDstIdxOpt? : Option (Option Slot) :=
          if dstIdx == sIdx then some none
          else if st.slots.getD dstIdx.toNat .unk == .nextIdx dstIdx idx32 &&
              dstIdx.toNat < ns then
            some (some dstIdx)
          else none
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
          let allLoadsUsed := allBelow st.loads.size fun i =>
            (st.loads.getD i (.w1, default, false)).2.2
          let streamsInv :=
            soaStreamInvariant s0 st.written ns &&
            soaStreamInvariant s1 st.written ns &&
            (match s2? with | none => true | some s2 => soaStreamInvariant s2 st.written ns) &&
            (match s3? with | none => true | some s3 => soaStreamInvariant s3 st.written ns)
          if sIdx.toNat < ns && hCmpOk && allLoadsUsed &&
              hdrLive.size == ns && exitLive.size == ns &&
              st.written.size == ns && st.slots.size == ns &&
              memLimInvariant lim st.written ns && streamsInv &&
              allBelow ns (fun v =>
                let isIdx := v == sIdx.toNat
                let isDstI := match sDstIdx? with | none => false | some sO => v == sO.toNat
                !(st.written.getD v false) || isIdx || isDstI ||
                  (!(hdrLive.getD v false) && !(exitLive.getD v false))) then
            some {
              s0 := s0, s1 := s1, s2? := s2?, s3? := s3?
              sIdx := sIdx, sDstIdx? := sDstIdx?, lim := lim
              inclusive := inclusive, idx32 := idx32, isRotated := isRotated
              headerOff := hdr, bodyOff := bodyOff, exitOff := exitOff }
          else none
    | _, _ => none

/-- Try top-tested header candidates at `hdr`. -/
@[expose] public def tryMemSoaHeaders (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : List MemHeaderInfo → Option MemSoaDesc
  | [] => none
  | hinfo :: rest =>
    let initSt := initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?
    match evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size
        hinfo.bodyOff initSt with
    | some st =>
      match validateMemSoaState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
          hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
      | some desc => some desc
      | none => tryMemSoaHeaders fn slice liveIn hdr rest
    | none => tryMemSoaHeaders fn slice liveIn hdr rest

/-- Decidable recognizer & validator for a `2..4`-stream SoA copy loop at offset `hdr` inside `fn`
(supports both top-tested unrotated loops and bottom-tested rotated loops). -/
@[expose] public def checkMemSoaAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option MemSoaDesc :=
  let _ := fns
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    let cands := matchMemHeaders? fn.entry.toNat slice hdr
    match tryMemSoaHeaders fn slice liveIn hdr cands with
    | some desc => some desc
    | none =>
      match findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
      | none => none
      | some linfo =>
        let initSt := initMemSoaSymState ns none
        match evalMemSoaBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true
            slice.size hdr initSt with
        | none => none
        | some stBody =>
          match stepMemSoaRotLatchSym linfo stBody with
          | none => none
          | some stEnd =>
            validateMemSoaState fn liveIn hdr hdr linfo.exitOff linfo.sIdx
              linfo.lim linfo.inclusive true linfo.hCmp? stEnd

/-- Fast linear filter checking whether an instruction is a supported `MemSoaKernel` store. -/
@[inline] public def isMemSoaStoreInstr : Instr → Bool
  | .st1 .. | .st4 .. | .st8 ..
  | .st1d .. | .st4d .. | .st8d ..
  | .st1x .. | .st4x .. | .st8x .. => true
  | _ => false

/-- Discover and validate all `2..4`-stream SoA copy loops in function `fn`. -/
private def recognizeFnMemSoa (P : Prog) (fn : FnInfo) : Array MemSoaDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isMemSoaStoreInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array MemSoaDesc := #[]
        for hdr in [:slice.size] do
          match checkMemSoaAt P.fns fn slice liveIn hdr with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc

/-- Discover and validate all `2..4`-stream SoA copy loops across program `P`. -/
public def recognizeProgMemSoa (P : Prog) : Array (Nat × MemSoaDesc) :=
  Id.run do
    let mut acc : Array (Nat × MemSoaDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      let ks := recognizeFnMemSoa P fn
      for d in ks do
        acc := acc.push (fnIdx, d)
    return acc

/-! ## 5. Side-Table Liveness & Validation Helpers (`Pack64StdKernel` `subop = 10` Interface) -/

/-- Check that both `src` and `dst` slots of `s` are live in `row`. -/
private def soaStreamSlotsLive (row : Array Bool) (s : SoaStreamDesc) : Bool :=
  memAddrSlotsLive row s.src && memAddrSlotsLive row s.dst

/-- Check that every frame slot read by `execMemSoaHi` is live in `row`. -/
public def memSoaDescSlotsLive (row : Array Bool) (d : MemSoaDesc) : Bool :=
  row.getD d.sIdx.toNat false &&
  (match d.sDstIdx? with | none => true | some sO => row.getD sO.toNat false) &&
  (match d.lim with | .imm _ => true | .slot sL => row.getD sL.toNat false) &&
  soaStreamSlotsLive row d.s0 &&
  soaStreamSlotsLive row d.s1 &&
  (match d.s2? with | none => true | some s2 => soaStreamSlotsLive row s2) &&
  (match d.s3? with | none => true | some s3 => soaStreamSlotsLive row s3)

/-- Validate an array of `(fnIdx, MemSoaDesc)` side-table entries against `P`. -/
@[expose] public def checkMemSoaSideTable (P : Prog) (entries : Array (Nat × MemSoaDesc)) : Bool :=
  allBelow entries.size fun i =>
    let (fnIdx, d) := entries.getD i (0, default)
    match P.fns[fnIdx]? with
    | none => false
    | some fn =>
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn &&
        checkMemSoaAt P.fns fn slice liveIn d.headerOff == some d &&
        memSoaDescSlotsLive (liveIn.getD d.headerOff #[]) d

/-! ## 6. Pure Multi-Stream Byte Algebra & Validator Helpers (split to preserve `< 2,500` LOC) -/

/-- Resolved concrete byte start addresses `(w, src, dst)` for one active SoA stream. -/
public structure SoaResolved where
  w   : MemWidth
  src : Nat
  dst : Nat

/-- Pairwise disjointness invariant between two resolved streams over `n` elements. -/
@[expose] public def SoaPairDisj (n : Nat) (a b : SoaResolved) : Prop :=
  (a.dst + n * a.w.bytes ≤ b.dst ∨ b.dst + n * b.w.bytes ≤ a.dst) ∧
  (a.dst + n * a.w.bytes ≤ b.src ∨ b.src + n * b.w.bytes ≤ a.dst) ∧
  (b.dst + n * b.w.bytes ≤ a.src ∨ a.src + n * a.w.bytes ≤ b.dst)

/-- Bounds, self-non-overlap, and pairwise cross-stream non-overlap for `rs`. -/
@[expose] public def SoaResolvedValid (rs : List SoaResolved) (n memSize : Nat) : Prop :=
  (∀ r ∈ rs, r.src + n * r.w.bytes ≤ memSize ∧ r.dst + n * r.w.bytes ≤ memSize ∧
    (r.dst = r.src ∨ r.dst + n * r.w.bytes ≤ r.src ∨ r.src + n * r.w.bytes ≤ r.dst)) ∧
  rs.Pairwise (SoaPairDisj n)

/-- Canonical byte value at index `j` after each `(r, cnt)` in `xs` has copied `cnt` elements
from initial memory `mem0`. -/
@[expose] public def soaTargetByte (mem0 : ByteArray) (j : Nat) (hj : j < mem0.size) :
    List (SoaResolved × Nat) → UInt8
  | [] => mem0[j]'hj
  | (r, cnt) :: tl =>
    if h : r.dst ≤ j ∧ j < r.dst + cnt * r.w.bytes ∧ r.src + (j - r.dst) < mem0.size then
      mem0[r.src + (j - r.dst)]'h.2.2
    else
      soaTargetByte mem0 j hj tl

private theorem soaPairDisj_symm {n : Nat} {a b : SoaResolved}
    (h : SoaPairDisj n a b) : SoaPairDisj n b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem pairwise_ne_or_eq_of_mem {α : Type} {R : α → α → Prop}
    (hsym : ∀ {x y}, R x y → R y x) {xs : List α} (hpw : xs.Pairwise R)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) : a = b ∨ R a b := by
  induction hpw with
  | nil => cases ha
  | @cons x tl hrel _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (hrel _ hb')
    · exact Or.inr (hsym (hrel _ ha'))
    · exact ih ha' hb'

/-- Pure `0 @[extern]` Source-Byte Invariance Theorem: under `SoaResolvedValid rs n mem0.size`,
no stream write at any progress count `cnt ≤ n` ever alters any source byte of any stream `r ∈ rs`.
-/
public theorem soaTargetByte_at_src {rs : List SoaResolved} {n : Nat} {mem0 : ByteArray}
    (hval : SoaResolvedValid rs n mem0.size)
    {xs : List (SoaResolved × Nat)}
    (hxs : ∀ p ∈ xs, p.1 ∈ rs ∧ p.2 ≤ n)
    {r : SoaResolved} (hr : r ∈ rs) {j : Nat} (hj : j < mem0.size)
    (hsrc : r.src ≤ j ∧ j < r.src + n * r.w.bytes) :
    soaTargetByte mem0 j hj xs = mem0[j]'hj := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, cnt⟩
    have hqRs : q ∈ rs := (hxs (q, cnt) List.mem_cons_self).1
    have hcntLe : cnt ≤ n := (hxs (q, cnt) List.mem_cons_self).2
    dsimp only [soaTargetByte]
    by_cases hhit : q.dst ≤ j ∧ j < q.dst + cnt * q.w.bytes ∧ q.src + (j - q.dst) < mem0.size
    · simp only [hhit, and_self, ↓reduceDIte]
      have hcntMul : cnt * q.w.bytes ≤ n * q.w.bytes := Nat.mul_le_mul_right q.w.bytes hcntLe
      have hjQd : q.dst ≤ j ∧ j < q.dst + n * q.w.bytes := ⟨hhit.1, by omega⟩
      rcases pairwise_ne_or_eq_of_mem soaPairDisj_symm hval.2 hqRs hr with hqr | hdisj
      · subst hqr
        rcases (hval.1 q hqRs).2.2 with heq | h1 | h2
        · have hidx : q.src + (j - q.dst) = j := by omega
          congr 1
        · omega
        · omega
      · unfold SoaPairDisj at hdisj
        rcases hdisj.2.1 with h1 | h2 <;> omega
    · simp only [hhit, ↓reduceDIte]
      exact ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))

/-- At zero element counts, `soaTargetByte` equals `mem0[j]`. -/
public theorem soaTargetByte_zeros (mem0 : ByteArray) (j : Nat) (hj : j < mem0.size)
    (rs : List SoaResolved) :
    soaTargetByte mem0 j hj (rs.map (·, 0)) = mem0[j]'hj := by
  induction rs with
  | nil => rfl
  | cons r tl ih =>
    dsimp only [List.map, soaTargetByte]
    have hno : ¬ (r.dst ≤ j ∧ j < r.dst + 0 * r.w.bytes ∧ r.src + (j - r.dst) < mem0.size) := by
      omega
    simp only [hno, ↓reduceDIte]
    exact ih

public theorem ba_getElem_eq_of_eq {mA mB : ByteArray} (heq : mA = mB)
    (idx : Nat) (hi : idx < mA.size) :
    mA[idx]'hi = mB[idx]'(heq ▸ hi) := by
  subst heq; rfl

private theorem loadWidthBA_byte_extract (w : MemWidth) (mem : ByteArray) (off : USize)
    (hf : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size)
    (b : Nat) (hb : b < w.bytes) :
    ((loadWidthBA w mem off hf hsz) >>> UInt64.ofNat (b * 8)).toUInt8 =
      mem[off.toNat + b]'(by omega) :=
  bitvec_byte_load_extract w mem off hf hsz b hb

public theorem loadWidthBA_congr_bytes (w : MemWidth) (m1 m2 : ByteArray) (off : USize)
    (hf1 : off.toNat + w.bytes ≤ m1.size) (hf2 : off.toNat + w.bytes ≤ m2.size)
    (hsz1 : m1.size < USize.size) (hsz2 : m2.size < USize.size)
    (hbytes : ∀ b (hb : b < w.bytes),
      m1[off.toNat + b]'(by omega) = m2[off.toNat + b]'(by omega)) :
    loadWidthBA w m1 off hf1 hsz1 = loadWidthBA w m2 off hf2 hsz2 := by
  cases w with
  | w1 =>
    have h0 := hbytes 0 (by decide)
    simp only [Nat.add_zero, ByteArray.getElem_eq_getElem_data] at h0
    dsimp only [loadWidthBA, ld1, ByteArray.uget]
    exact congrArg UInt8.toUInt64 h0
  | w4 =>
    dsimp only [MemWidth.bytes] at hf1 hf2 hbytes
    dsimp only [loadWidthBA, ld4]; congr 1
    rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
    have h0 := hbytes 0 (by decide); simp only [Nat.add_zero] at h0
    rw [h0, hbytes 1 (by decide), hbytes 2 (by decide), hbytes 3 (by decide)]
  | w8 =>
    dsimp only [MemWidth.bytes] at hf1 hf2 hbytes
    dsimp only [loadWidthBA, ld8]
    rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
    have h0 := hbytes 0 (by decide); simp only [Nat.add_zero] at h0
    rw [h0, hbytes 1 (by decide), hbytes 2 (by decide), hbytes 3 (by decide),
      hbytes 4 (by decide), hbytes 5 (by decide), hbytes 6 (by decide), hbytes 7 (by decide)]

/-- Single-element SoA store transition: storing `loadWidthBA r.w mem0 (r.src + k * r.w.bytes)`
at `r.dst + k * r.w.bytes` advances `pre ++ (r, k) :: post` to `pre ++ (r, k + 1) :: post`. -/
public theorem soa_elem_copy_step {rs : List SoaResolved} {n k : Nat}
    {mem0 mem : ByteArray} (hmem0 : mem0.size < USize.size)
    (hval : SoaResolvedValid rs n mem0.size) (hk : k < n)
    {pre post : List (SoaResolved × Nat)} {r : SoaResolved}
    (hsplit : rs = pre.map Prod.fst ++ r :: post.map Prod.fst)
    (hpreLe : ∀ p ∈ pre, p.2 ≤ n)
    (hmemSz : mem.size = mem0.size)
    (hmemInv : ∀ j (hj : j < mem0.size),
      mem[j]'(hmemSz ▸ hj) = soaTargetByte mem0 j hj (pre ++ (r, k) :: post))
    {dU sU : USize}
    (hdU : dU.toNat = r.dst + k * r.w.bytes) (hsU : sU.toNat = r.src + k * r.w.bytes)
    (hfitD : dU.toNat + r.w.bytes ≤ mem.size)
    (hfitS0 : sU.toNat + r.w.bytes ≤ mem0.size) :
    let v := loadWidthBA r.w mem0 sU hfitS0 hmem0
    let mem' := storeWidthBA r.w mem dU v hfitD (hmemSz ▸ hmem0)
    mem'.size = mem0.size ∧
    ∀ j (hj : j < mem0.size),
      mem'[j]'(by rw [storeWidthBA_size, hmemSz]; exact hj) =
        soaTargetByte mem0 j hj (pre ++ (r, k + 1) :: post) := by
  intro v mem'
  have hsz' : mem'.size = mem0.size := (storeWidthBA_size ..).trans hmemSz
  refine ⟨hsz', fun j hj => ?_⟩
  have hrMem : r ∈ rs := by rw [hsplit]; simp
  have hmulSucc : (k + 1) * r.w.bytes = k * r.w.bytes + r.w.bytes := Nat.succ_mul k r.w.bytes
  have hmulLe : (k + 1) * r.w.bytes ≤ n * r.w.bytes := Nat.mul_le_mul_right r.w.bytes (by omega)
  have hrValid := hval.1 r hrMem
  rw [storeWidthBA_getElem]
  have hpw : (pre.map Prod.fst ++ r :: post.map Prod.fst).Pairwise (SoaPairDisj n) :=
    hsplit ▸ hval.2
  have hpreDisj : ∀ p ∈ pre, SoaPairDisj n p.1 r := fun p hp => by
    have hpMap : p.1 ∈ pre.map Prod.fst := List.mem_map_of_mem hp
    exact (List.pairwise_append.mp hpw).2.2 p.1 hpMap r List.mem_cons_self
  have hstepPre : ∀ (ps : List (SoaResolved × Nat)),
      (∀ p ∈ ps, p.2 ≤ n ∧ SoaPairDisj n p.1 r) →
      (if dU.toNat ≤ j ∧ j < dU.toNat + r.w.bytes then
        (v >>> UInt64.ofNat ((j - dU.toNat) * 8)).toUInt8
       else soaTargetByte mem0 j hj (ps ++ (r, k) :: post)) =
      soaTargetByte mem0 j hj (ps ++ (r, k + 1) :: post) := by
    intro ps hps
    induction ps with
    | nil =>
      dsimp only [List.nil_append, soaTargetByte]
      by_cases hwin : dU.toNat ≤ j ∧ j < dU.toNat + r.w.bytes
      · simp only [hwin, and_self, ↓reduceIte]
        have hhit : r.dst ≤ j ∧ j < r.dst + (k + 1) * r.w.bytes ∧
            r.src + (j - r.dst) < mem0.size := ⟨by omega, by omega, by omega⟩
        simp only [hhit, and_self, ↓reduceDIte]
        dsimp only [v]
        rw [loadWidthBA_byte_extract r.w mem0 sU hfitS0 hmem0 (j - dU.toNat) (by omega)]
        congr 1; omega
      · simp only [hwin, ↓reduceIte]
        by_cases hk1 : r.dst ≤ j ∧ j < r.dst + k * r.w.bytes ∧ r.src + (j - r.dst) < mem0.size
        · have hk2 : r.dst ≤ j ∧ j < r.dst + (k + 1) * r.w.bytes ∧
              r.src + (j - r.dst) < mem0.size := ⟨hk1.1, by omega, hk1.2.2⟩
          simp only [hk1, hk2, and_self, ↓reduceDIte]
        · have hk2 : ¬ (r.dst ≤ j ∧ j < r.dst + (k + 1) * r.w.bytes ∧
              r.src + (j - r.dst) < mem0.size) := by omega
          simp only [hk1, hk2, ↓reduceDIte]
    | cons p tl ih =>
      rcases p with ⟨q, cnt⟩
      have hqLe : cnt ≤ n := (hps (q, cnt) List.mem_cons_self).1
      have hqDisj : SoaPairDisj n q r := (hps (q, cnt) List.mem_cons_self).2
      unfold SoaPairDisj at hqDisj
      have hcntMul : cnt * q.w.bytes ≤ n * q.w.bytes := Nat.mul_le_mul_right q.w.bytes hqLe
      dsimp only [List.cons_append, soaTargetByte]
      by_cases hqHit : q.dst ≤ j ∧ j < q.dst + cnt * q.w.bytes ∧ q.src + (j - q.dst) < mem0.size
      · have hnotWin : ¬ (dU.toNat ≤ j ∧ j < dU.toNat + r.w.bytes) := by
          rcases hqDisj.1 with h1 | h2 <;> omega
        simp only [hnotWin, ↓reduceIte, hqHit, and_self, ↓reduceDIte]
      · simp only [hqHit, ↓reduceDIte]
        exact ih fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')
  by_cases hwin : dU.toNat ≤ j ∧ j < dU.toNat + r.w.bytes
  · have h1 := hstepPre pre (fun p hp => ⟨hpreLe p hp, hpreDisj p hp⟩)
    simpa only [hwin, and_self, ↓reduceIte] using h1
  · have h1 := hstepPre pre (fun p hp => ⟨hpreLe p hp, hpreDisj p hp⟩)
    simp only [hwin, ↓reduceIte] at h1 ⊢
    rw [hmemInv j hj, h1]

public theorem loadWidthBA_proof_irrel {wa wb : MemWidth} {m : ByteArray} {off : USize}
    {hf1 : off.toNat + wa.bytes ≤ m.size} {hf2 : off.toNat + wb.bytes ≤ m.size}
    {hs1 hs2 : m.size < USize.size} (hw : wa = wb) :
    loadWidthBA wa m off hf1 hs1 = loadWidthBA wb m off hf2 hs2 := by
  subst hw; rfl

public theorem storeWidthBA_proof_irrel {wa wb : MemWidth} {m : ByteArray} {off : USize}
    {v1 v2 : UInt64} {hf1 : off.toNat + wa.bytes ≤ m.size} {hf2 : off.toNat + wb.bytes ≤ m.size}
    {hs1 hs2 : m.size < USize.size} (hw : wa = wb) (hv : v1 = v2) :
    storeWidthBA wa m off v1 hf1 hs1 = storeWidthBA wb m off v2 hf2 hs2 := by
  subst hw; subst hv; rfl

private theorem runMemCpy_soaTargetByte_step {rs : List SoaResolved} {n : Nat}
    {mem0 mem : ByteArray} (hmem0 : mem0.size < USize.size)
    (hval : SoaResolvedValid rs n mem0.size)
    {pre post : List (SoaResolved × Nat)} {r : SoaResolved}
    (hsplit : rs = pre.map Prod.fst ++ r :: post.map Prod.fst)
    (hpreLe : ∀ p ∈ pre, p.2 ≤ n) (hpostLe : ∀ p ∈ post, p.2 ≤ n)
    (hmemSz : mem.size = mem0.size)
    (hmemInv : ∀ j (hj : j < mem0.size),
      mem[j]'(by rw [hmemSz]; exact hj) = soaTargetByte mem0 j hj (pre ++ (r, 0) :: post))
    {dstU srcU : UInt64} (hdst : dstU.toNat = r.dst) (hsrc : srcU.toNat = r.src) :
    ∃ hsz' : (runMemCpy r.w dstU srcU n mem).size = mem0.size,
      ∀ j (hj : j < mem0.size),
        (runMemCpy r.w dstU srcU n mem)[j]'(by rw [hsz']; exact hj) =
          soaTargetByte mem0 j hj (pre ++ (r, n) :: post) := by
  have hr := hval.1 r (by rw [hsplit]; simp)
  have hfD : dstU.toNat + n * r.w.bytes ≤ mem.size := by omega
  have hfS : srcU.toNat + n * r.w.bytes ≤ mem.size := by omega
  have hseqEq : runMemCpy r.w dstU srcU n mem =
      seqMemCpyBA r.w (r.dst + 0 * r.w.bytes) (r.src + 0 * r.w.bytes) n mem
        (hmemSz ▸ hmem0) (by simp; omega) (by simp; omega) := by
    rw [runMemCpy_eq_seq_any r.w dstU srcU n mem (hmemSz ▸ hmem0) hfD hfS]
    exact seqMemCpyBA_congr (by simp [hdst]) (by simp [hsrc]) rfl rfl
  have haux : ∀ (rem k : Nat) (hk : k + rem = n) (mCur : ByteArray)
      (hmSz : mCur.size = mem0.size)
      (hmInv : ∀ j (hj : j < mem0.size),
        mCur[j]'(by rw [hmSz]; exact hj) = soaTargetByte mem0 j hj (pre ++ (r, k) :: post))
      (hfd : (r.dst + k * r.w.bytes) + rem * r.w.bytes ≤ mCur.size)
      (hfs : (r.src + k * r.w.bytes) + rem * r.w.bytes ≤ mCur.size),
      ∃ hEndSz : (seqMemCpyBA r.w (r.dst + k * r.w.bytes) (r.src + k * r.w.bytes) rem mCur
          (hmSz ▸ hmem0) hfd hfs).size = mem0.size,
        ∀ j (hj : j < mem0.size),
          (seqMemCpyBA r.w (r.dst + k * r.w.bytes) (r.src + k * r.w.bytes) rem mCur
            (hmSz ▸ hmem0) hfd hfs)[j]'(by rw [hEndSz]; exact hj) =
            soaTargetByte mem0 j hj (pre ++ (r, n) :: post) := by
    intro rem; induction rem with
    | zero =>
      intro k hk mCur hmSz hmInv _ _
      have hkEq : k = n := by omega
      subst hkEq; exact ⟨hmSz, hmInv⟩
    | succ rem' ih =>
      intro k hk mCur hmSz hmInv hfd hfs
      have hkLt : k < n := hk ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem')
      have hremMul : (rem' + 1) * r.w.bytes = r.w.bytes + rem' * r.w.bytes :=
        (Nat.succ_mul rem' r.w.bytes).trans (Nat.add_comm ..)
      have hsuccMul : (k + 1) * r.w.bytes = k * r.w.bytes + r.w.bytes := Nat.succ_mul k r.w.bytes
      have hfdStep : r.dst + k * r.w.bytes + r.w.bytes ≤ mCur.size :=
        Nat.le_trans (Nat.add_le_add_left (hremMul ▸ Nat.le_add_right ..) _) hfd
      have hfsStep : r.src + k * r.w.bytes + r.w.bytes ≤ mCur.size :=
        Nat.le_trans (Nat.add_le_add_left (hremMul ▸ Nat.le_add_right ..) _) hfs
      have hfsStep0 : r.src + k * r.w.bytes + r.w.bytes ≤ mem0.size := hmSz ▸ hfsStep
      have hdOff : (USize.ofNat (r.dst + k * r.w.bytes)).toNat = r.dst + k * r.w.bytes :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) hfdStep)
          (hmSz ▸ hmem0))
      have hsOff : (USize.ofNat (r.src + k * r.w.bytes)).toNat = r.src + k * r.w.bytes :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) hfsStep0) hmem0)
      have hfdU : (USize.ofNat (r.dst + k * r.w.bytes)).toNat + r.w.bytes ≤ mCur.size :=
        hdOff.symm ▸ hfdStep
      have hfsU : (USize.ofNat (r.src + k * r.w.bytes)).toNat + r.w.bytes ≤ mCur.size :=
        hsOff.symm ▸ hfsStep
      have hfsU0 : (USize.ofNat (r.src + k * r.w.bytes)).toNat + r.w.bytes ≤ mem0.size :=
        hsOff.symm ▸ hfsStep0
      have hfdNext : r.dst + (k + 1) * r.w.bytes + rem' * r.w.bytes ≤ mem0.size := by
        rw [hsuccMul, ← Nat.add_assoc, Nat.add_assoc (r.dst + k * r.w.bytes), ← hremMul]
        exact hmSz ▸ hfd
      have hfsNext : r.src + (k + 1) * r.w.bytes + rem' * r.w.bytes ≤ mem0.size := by
        rw [hsuccMul, ← Nat.add_assoc, Nat.add_assoc (r.src + k * r.w.bytes), ← hremMul]
        exact hmSz ▸ hfs
      have hldEq : loadWidthBA r.w mCur (USize.ofNat (r.src + k * r.w.bytes)) hfsU (hmSz ▸ hmem0) =
          loadWidthBA r.w mem0 (USize.ofNat (r.src + k * r.w.bytes)) hfsU0 hmem0 := by
        apply loadWidthBA_congr_bytes
        intro b hb
        have hsrcb : (USize.ofNat (r.src + k * r.w.bytes)).toNat + b < mem0.size :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) hfsU0
        rw [hmInv _ hsrcb]
        refine soaTargetByte_at_src (r := r) hval ?_ (by rw [hsplit]; simp) hsrcb
          ⟨hsOff.symm ▸ Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..), ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hpPre | hpCons
          · exact ⟨by rw [hsplit]; exact List.mem_append_left _ (List.mem_map_of_mem hpPre),
              hpreLe p hpPre⟩
          · rcases List.mem_cons.mp hpCons with rfl | hpPost
            · exact ⟨by rw [hsplit]; simp, Nat.le_of_lt hkLt⟩
            · exact ⟨by
                rw [hsplit]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hpPost)),
                hpostLe p hpPost⟩
        · have hkn : (k + 1) * r.w.bytes ≤ n * r.w.bytes := Nat.mul_le_mul_right _ hkLt
          rw [hsOff, Nat.add_assoc]
          exact Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (hsuccMul.symm ▸ Nat.add_lt_add_left hb _) _)
            (Nat.add_le_add_left hkn _)
      have hstep := soa_elem_copy_step hmem0 hval hkLt hsplit hpreLe hmSz hmInv hdOff hsOff
        hfdU hfsU0
      have hkNext : k + 1 + rem' = n :=
        (Nat.add_right_comm k 1 rem').trans ((Nat.add_assoc k rem' 1).trans hk)
      obtain ⟨hRecSz, hRecInv⟩ := ih (k + 1) hkNext _ hstep.1 hstep.2
        (hstep.1.symm ▸ hfdNext) (hstep.1.symm ▸ hfsNext)
      have hcongr : seqMemCpyBA r.w (r.dst + k * r.w.bytes) (r.src + k * r.w.bytes) (rem' + 1)
          mCur (hmSz ▸ hmem0) hfd hfs =
          seqMemCpyBA r.w (r.dst + (k + 1) * r.w.bytes) (r.src + (k + 1) * r.w.bytes) rem'
          _ (hstep.1 ▸ hmem0) (hstep.1.symm ▸ hfdNext) (hstep.1.symm ▸ hfsNext) := by
        conv => lhs; dsimp only [seqMemCpyBA]
        exact seqMemCpyBA_congr
          ((Nat.add_assoc ..).trans (congrArg (r.dst + ·) hsuccMul.symm))
          ((Nat.add_assoc ..).trans (congrArg (r.src + ·) hsuccMul.symm))
          rfl (storeWidthBA_proof_irrel rfl hldEq)
      exact ⟨hcongr.symm ▸ hRecSz, fun j hj =>
        (ba_getElem_eq_of_eq hcongr j _).trans (hRecInv j hj)⟩
  obtain ⟨hSzEnd, hInvEnd⟩ := haux n 0 (Nat.zero_add n) mem hmemSz hmemInv
    (by simp; omega) (by simp; omega)
  exact ⟨hseqEq.symm ▸ hSzEnd, fun j hj =>
    (ba_getElem_eq_of_eq hseqEq j _).trans (hInvEnd j hj)⟩

@[expose] public def foldRunMemCpy :
    List (SoaResolved × UInt64 × UInt64) → Nat → ByteArray → ByteArray
  | [], _, m => m
  | (r, dU, sU) :: tl, n, m => foldRunMemCpy tl n (runMemCpy r.w dU sU n m)

public theorem foldRunMemCpy_soaTargetByte {rs : List SoaResolved} {n : Nat} {mem0 : ByteArray}
    (hmem0 : mem0.size < USize.size) (hval : SoaResolvedValid rs n mem0.size)
    (todo : List (SoaResolved × UInt64 × UInt64)) (hrs : rs = todo.map Prod.fst)
    (htodo : ∀ t ∈ todo, t.2.1.toNat = t.1.dst ∧ t.2.2.toNat = t.1.src) :
    ∃ hOutSz : (foldRunMemCpy todo n mem0).size = mem0.size,
      ∀ j (hj : j < mem0.size),
        (foldRunMemCpy todo n mem0)[j]'(by rw [hOutSz]; exact hj) =
          soaTargetByte mem0 j hj (rs.map (·, n)) := by
  have haux : ∀ (rem : List (SoaResolved × UInt64 × UInt64)) (done : List SoaResolved)
      (mCur : ByteArray) (hmSz : mCur.size = mem0.size),
      rs = done ++ rem.map Prod.fst →
      (∀ t ∈ rem, t.2.1.toNat = t.1.dst ∧ t.2.2.toNat = t.1.src) →
      (∀ j (hj : j < mem0.size),
        mCur[j]'(by rw [hmSz]; exact hj) =
          soaTargetByte mem0 j hj (done.map (·, n) ++ (rem.map Prod.fst).map (·, 0))) →
      ∃ hOutSz : (foldRunMemCpy rem n mCur).size = mem0.size,
        ∀ j (hj : j < mem0.size),
          (foldRunMemCpy rem n mCur)[j]'(by rw [hOutSz]; exact hj) =
            soaTargetByte mem0 j hj (rs.map (·, n)) := by
    intro rem; induction rem with
    | nil =>
      intro done mCur hmSz hrsEq _ hmInv
      simp only [List.map_nil, List.append_nil] at hrsEq hmInv
      subst hrsEq; exact ⟨hmSz, hmInv⟩
    | cons hd tl ih =>
      rcases hd with ⟨r, dU, sU⟩
      intro done mCur hmSz hrsEq hrem hmInv
      have hdS := hrem (r, dU, sU) List.mem_cons_self
      obtain ⟨hSz1, hB1⟩ := runMemCpy_soaTargetByte_step hmem0 hval
        (pre := done.map (·, n)) (post := (tl.map Prod.fst).map (·, 0)) (r := r)
        (by simpa [List.map_map, Function.comp_def] using hrsEq)
        (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact Nat.le_refl _)
        (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact Nat.zero_le _)
        hmSz hmInv hdS.1 hdS.2
      exact ih (done ++ [r]) (runMemCpy r.w dU sU n mCur) hSz1
        (by simpa [List.append_assoc] using hrsEq)
        (fun t ht => hrem t (List.mem_cons_of_mem _ ht))
        (fun j hj => by simpa [List.map_append, List.append_assoc] using hB1 j hj)
  exact haux todo [] mem0 rfl hrs htodo fun j hj => by
    rw [List.map_nil, List.nil_append, ← hrs]; exact (soaTargetByte_zeros mem0 j hj rs).symm

/-- Structural invariants guaranteed by `validateMemSoaState = some desc`. -/
public structure ValidMemSoaDesc (ns : Nat) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : MemSoaSymState) (desc : MemSoaDesc) : Prop where
  nsPos       : 0 < ns
  nsLe        : ns ≤ 65536
  streamsEq   : desc.streamsList = st.streams.toList
  s3NeedsS2   : desc.s2? = none → desc.s3? = none
  diEq        : st.dstIdx? = some (desc.sDstIdx?.getD sIdx)
  sIdxEq      : desc.sIdx = sIdx
  limEq       : desc.lim = lim
  inclEq      : desc.inclusive = inclusive
  rotEq       : desc.isRotated = isRotated
  hdrEq       : desc.headerOff = hdr
  bodyEq      : desc.bodyOff = bodyOff
  exitEq      : desc.exitOff = exitOff
  sIdxLt      : sIdx.toNat < ns
  sIdxNext    : st.slots.getD sIdx.toNat .unk = .nextIdx sIdx desc.idx32
  dstIdxProp  : desc.sDstIdx? = none ∨ ∃ sO, desc.sDstIdx? = some sO ∧ sO ≠ sIdx ∧
    sO.toNat < ns ∧ st.slots.getD sO.toNat .unk = .nextIdx sO desc.idx32
  hCmpOk      : ∀ hc, hCmp? = some hc → hc.toNat < ns ∧ hc ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → hc ≠ sO) ∧ (∀ sL, lim = .slot sL → hc ≠ sL)
  loadsUsed   : ∀ i, i < st.loads.size →
    (st.loads.getD i (.w1, default, false)).2.2 = true
  hdrLiveSz   : (liveIn.getD hdr #[]).size = ns
  exitLiveSz  : (liveIn.getD exitOff #[]).size = ns
  wrSz        : st.written.size = ns
  slSz        : st.slots.size = ns
  limInv      : memLimInvariant lim st.written ns = true
  streamsInv  : ∀ s ∈ desc.streamsList, soaStreamInvariant s st.written ns = true
  wrLiveOk    : ∀ v, v < ns → st.written.getD v false = false ∨ v = sIdx.toNat ∨
    (∃ sO, desc.sDstIdx? = some sO ∧ v = sO.toNat) ∨
    ((liveIn.getD hdr #[]).getD v false = false ∧
     (liveIn.getD exitOff #[]).getD v false = false)

public theorem ValidMemSoaDesc.lim_lt {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemSoaDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sL, lim = .slot sL → sL.toNat < ns := fun sL hL => by
  have h := hv.limInv; rw [hL] at h
  unfold memLimInvariant at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

public theorem ValidMemSoaDesc.dstIdx_ne {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemSoaDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx := fun sO hO => by
  rcases hv.dstIdxProp with hN | ⟨_, hS, hne, _, _⟩
  · rw [hN] at hO; cases hO
  · rw [hS] at hO; cases Option.some.inj hO; exact hv.sIdxEq.symm ▸ hne

private theorem soaBeq_nextIdx_eq {v : MemSoaSymVal} {s : Slot} {b : Bool}
    (h : (v == .nextIdx s b) = true) : v = .nextIdx s b := by
  cases v with
  | nextIdx s' b' =>
    change (s' == s && b' == b) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | _ => cases h

private theorem soaAllBelow_mp {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ hi; cases hi
  | succ k ih =>
    dsimp only [allBelow] at h; simp only [Bool.and_eq_true] at h
    intro i hi; by_cases he : i = k; · subst he; exact h.2
    exact ih h.1 i (by omega)

private def soaStreamsOf (s0 s1 : SoaStreamDesc) (s2? s3? : Option SoaStreamDesc) :
    List SoaStreamDesc :=
  match s2?, s3? with
  | none, _ => [s0, s1]
  | some s2, none => [s0, s1, s2]
  | some s2, some s3 => [s0, s1, s2, s3]

private theorem unpackSoaStreams?_props {arr : Array SoaStreamDesc}
    {s0 s1 : SoaStreamDesc} {s2? s3? : Option SoaStreamDesc}
    (h : unpackSoaStreams? arr = some (s0, s1, s2?, s3?)) :
    soaStreamsOf s0 s1 s2? s3? = arr.toList ∧ (s2? = none → s3? = none) := by
  unfold unpackSoaStreams? at h
  match hl : arr.toList with
  | [_, _] | [_, _, _] | [_, _, _, _] =>
    rw [hl] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨rfl, fun hn => by cases hn <;> rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ => rw [hl] at h; cases h

private theorem soaStreamsInv_mem {P : SoaStreamDesc → Prop} {s0 s1 : SoaStreamDesc}
    {s2? s3? : Option SoaStreamDesc} (hs3 : s2? = none → s3? = none)
    (h0 : P s0) (h1 : P s1) (h2 : ∀ s2, s2? = some s2 → P s2) (h3 : ∀ s3, s3? = some s3 → P s3) :
    ∀ s ∈ soaStreamsOf s0 s1 s2? s3?, P s := by
  intro s hs; cases hm2 : s2? <;> cases hm3 : s3? <;> rw [hm2, hm3] at hs
  · simp only [soaStreamsOf, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> first | exact h0 | exact h1
  · exact absurd (hm3.symm.trans (hs3 hm2)) (by simp)
  · simp only [soaStreamsOf, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> first | exact h0 | exact h1 | exact h2 _ hm2
  · simp only [soaStreamsOf, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      first | exact h0 | exact h1 | exact h2 _ hm2 | exact h3 _ hm3

private theorem soa_lba2 {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R :=
  let h := (Bool.and_eq_true a b).mp h; k h.1 h.2
private theorem soa_lba5 {a b c d e : Bool} {R : Prop} (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  soa_lba2 h fun h1 he => soa_lba2 h1 fun h2 hd => soa_lba2 h2 fun h3 hc =>
    soa_lba2 h3 fun ha hb => k ha hb hc hd he
private theorem soa_lba10 {a b c d e f g j m n : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && j && m && n) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → m = true → n = true → R) : R :=
  soa_lba2 h fun h1 hn => soa_lba2 h1 fun h2 hm => soa_lba2 h2 fun h3 hj =>
    soa_lba2 h3 fun h4 hg => soa_lba2 h4 fun h5 hf =>
      soa_lba5 h5 fun ha hb hc hd he => k ha hb hc hd he hf hg hj hm hn

/-- Soundness of `validateMemSoaState` (`0` `@[extern]`). -/
public theorem validateMemSoaState_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {st : MemSoaSymState} {desc : MemSoaDesc}
    (hv : validateMemSoaState fn liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? st = some desc) :
    ValidMemSoaDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? st desc := by
  unfold validateMemSoaState at hv; extract_lets ns idx32? hdrLive exitLive allLoadsUsed at hv
  by_cases hpre : (ns == 0 || 65536 < ns) = true
  · rw [ite_eq_left hpre] at hv; cases hv
  rw [ite_eq_right hpre] at hv
  have hpreP : ns ≠ 0 ∧ ns ≤ 65536 := by
    have h1 := (Bool.or_eq_false_iff ..).mp (Bool.eq_false_iff.mpr hpre)
    exact ⟨(fun hz => by rw [hz] at h1; cases h1.1), Nat.le_of_not_lt (of_decide_eq_false h1.2)⟩
  cases hunp : unpackSoaStreams? st.streams with
  | none => rw [hunp] at hv; cases hv
  | some tup =>
    rcases tup with ⟨s0, s1, s2?, s3?⟩
    cases hdi : st.dstIdx? with
    | none => rw [hunp, hdi] at hv; cases hv
    | some dstIdx =>
      rw [hunp, hdi] at hv; dsimp (config := { zeta := false }) only at hv
      extract_lets streamsInv at hv
      cases hnx : st.slots.getD sIdx.toNat .unk with
      | unk | init _ | const _ | offIdx _ _ _ | byteOff _ _ _ _ | ptrAddr _ _ _ | loaded _ _ _ =>
        have hI : idx32? = none := by dsimp only [idx32?]; rw [hnx]
        rw [hI] at hv; cases hv
      | nextIdx si b32 =>
        by_cases hsi : (si == sIdx) = true
        · have hI : idx32? = some b32 := by
            dsimp only [idx32?]; rw [hnx]; dsimp only; rw [ite_eq_left hsi]
          rw [hI] at hv; dsimp (config := { zeta := false }) only at hv; cases beq_iff_eq.mp hsi
          extract_lets sDstIdxOpt? at hv
          cases hsd : sDstIdxOpt? with
          | none => rw [hsd] at hv; cases hv
          | some sDstIdx? =>
            rw [hsd] at hv; dsimp (config := { zeta := false }) only at hv
            have hdstProp : sDstIdx?.getD sIdx = dstIdx ∧ (sDstIdx? = none ∨ ∃ sO,
                sDstIdx? = some sO ∧ sO ≠ sIdx ∧ sO.toNat < ns ∧
                st.slots.getD sO.toNat .unk = .nextIdx sO b32) := by
              dsimp only [sDstIdxOpt?] at hsd
              by_cases heqI : (dstIdx == sIdx) = true
              · rw [ite_eq_left heqI] at hsd; cases Option.some.inj hsd
                exact ⟨(beq_iff_eq.mp heqI).symm, Or.inl rfl⟩
              rw [ite_eq_right heqI] at hsd
              by_cases hcO : (st.slots.getD dstIdx.toNat .unk == .nextIdx dstIdx b32 &&
                  dstIdx.toNat < ns) = true
              · rw [ite_eq_left hcO] at hsd; cases Option.some.inj hsd
                refine soa_lba2 hcO fun h1 h2 =>
                  ⟨rfl, Or.inr ⟨dstIdx, rfl, fun h => heqI (beq_iff_eq.mpr h),
                    of_decide_eq_true h2, soaBeq_nextIdx_eq h1⟩⟩
              · rw [ite_eq_right hcO] at hsd; cases hsd
            extract_lets hCmpOk at hv
            obtain ⟨hcond, rfl⟩ := ite_some_eq_some hv
            refine soa_lba10 hcond fun hILt hCmpB hLoads hHL hEL hWr hSl hLimI hStrI hAll => ?_
            obtain ⟨hlistEq, hs3S2⟩ := unpackSoaStreams?_props hunp
            refine ⟨Nat.pos_of_ne_zero hpreP.1, hpreP.2, hlistEq, hs3S2,
              by dsimp only; rw [hdstProp.1]; exact hdi, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              of_decide_eq_true hILt, hnx, hdstProp.2, ?_, soaAllBelow_mp hLoads,
              beq_iff_eq.mp hHL, beq_iff_eq.mp hEL, beq_iff_eq.mp hWr, beq_iff_eq.mp hSl,
              hLimI, ?_, ?_⟩
            · intro hc hEq; subst hEq; dsimp only [hCmpOk] at hCmpB
              refine soa_lba2 hCmpB fun h1 hL => soa_lba2 h1 fun h2 hO => soa_lba2 h2 fun hI hLt =>
                ⟨of_decide_eq_true hLt, bne_iff_ne.mp hI,
                 fun sO hsO => by dsimp only at hsO; rw [hsO] at hO; exact bne_iff_ne.mp hO,
                 fun sL hsL => by rw [hsL] at hL; exact bne_iff_ne.mp hL⟩
            · dsimp only [streamsInv] at hStrI
              refine soa_lba2 hStrI fun h1 hI3 => soa_lba2 h1 fun h2 hI2 =>
                soa_lba2 h2 fun hI0 hI1 =>
                  soaStreamsInv_mem (P := fun s => soaStreamInvariant s st.written ns = true)
                    hs3S2 hI0 hI1 (fun _ h => by dsimp only at h; rw [h] at hI2; exact hI2)
                    (fun _ h => by dsimp only at h; rw [h] at hI3; exact hI3)
            · intro v hvL
              have hP := soaAllBelow_mp hAll v hvL
              simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hP
              rcases hP with ((h1 | h2) | h3) | h4
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · right; right; left
                cases hsd2 : sDstIdx? with
                | none => rw [hsd2] at h3; cases h3
                | some sO => rw [hsd2] at h3; exact ⟨sO, rfl, beq_iff_eq.mp h3⟩
              · exact Or.inr (Or.inr (Or.inr h4))
        · have hI : idx32? = none := by
            dsimp only [idx32?]; rw [hnx]; dsimp only; rw [ite_eq_right hsi]
          rw [hI] at hv; cases hv

end LeanQbe.T.FastInterp
