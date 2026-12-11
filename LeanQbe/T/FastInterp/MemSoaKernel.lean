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
@[expose, inline] public def soaNoOverlap2U64 (d0 s0 l0 d1 s1 l1 : UInt64) : Bool :=
  soaSelfOkU64 d0 s0 l0 &&
  soaSelfOkU64 d1 s1 l1 &&
  soaPairOkU64 d0 s0 l0 d1 s1 l1

/-- Full 3-stream non-overlap check (`3` self + `3` cross-pairs = `12` checks). -/
@[expose, inline] public def soaNoOverlap3U64 (d0 s0 l0 d1 s1 l1 d2 s2 l2 : UInt64) : Bool :=
  soaNoOverlap2U64 d0 s0 l0 d1 s1 l1 &&
  soaSelfOkU64 d2 s2 l2 &&
  soaPairOkU64 d0 s0 l0 d2 s2 l2 &&
  soaPairOkU64 d1 s1 l1 d2 s2 l2

/-- Full 4-stream non-overlap check (`4` self + `6` cross-pairs = `22` checks). -/
@[expose, inline] public def soaNoOverlap4U64 (d0 s0 l0 d1 s1 l1 d2 s2 l2 d3 s3 l3 : UInt64) :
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

private theorem soa_seqMemCpyBA_self_eq (w : MemWidth) (start n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hfit : start + n * w.bytes ≤ mem.size) :
    seqMemCpyBA w start start n mem hsz hfit hfit = mem := by
  induction n generalizing start mem with
  | zero => rfl
  | succ k ih =>
    dsimp only [seqMemCpyBA]
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hoff : (USize.ofNat start).toNat = start := Nat.mod_eq_of_lt (by omega)
    have hid : storeWidthBA w mem (USize.ofNat start)
        (loadWidthBA w mem (USize.ofNat start) (by rw [hoff]; omega) hsz)
        (by rw [hoff]; omega) hsz = mem := by
      apply ByteArray.ext_getElem (storeWidthBA_size ..)
      intro j hj1 _; rw [storeWidthBA_getElem]; simp only [hoff]
      by_cases hin : start ≤ j ∧ j < start + w.bytes
      · simp only [hin, and_self, ↓reduceIte]
        rw [bitvec_byte_load_extract w mem (USize.ofNat start) (by rw [hoff]; omega) hsz
          (j - start) (by omega)]; congr 1; rw [hoff]; omega
      · simp [hin]
    simpa [hid] using ih (start + w.bytes) mem hsz (by omega)

private theorem soa_seqMemCpyBA_congr {w : MemWidth} {d1 d2 s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hfd1 : d1 + n1 * w.bytes ≤ m1.size} {hfd2 : d2 + n2 * w.bytes ≤ m2.size}
    {hfs1 : s1 + n1 * w.bytes ≤ m1.size} {hfs2 : s2 + n2 * w.bytes ≤ m2.size}
    (hd : d1 = d2) (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemCpyBA w d1 s1 n1 m1 hsz1 hfd1 hfs1 = seqMemCpyBA w d2 s2 n2 m2 hsz2 hfd2 hfs2 := by
  subst hd; subst hs; subst hn; subst hm; rfl

private theorem soa_stepMemCpy_congr (w : MemWidth) (mem : ByteArray) (hsz : mem.size < USize.size)
    {d1 d2 s1 s2 : USize} (hd : d1 = d2) (hs : s1 = s2) (h1d h1s h2d h2s) :
    storeWidthBA w mem d1 (loadWidthBA w mem s1 h1s hsz) h1d hsz =
      storeWidthBA w mem d2 (loadWidthBA w mem s2 h2s hsz) h2d hsz := by
  subst hd; subst hs; rfl

private theorem soa_memcpyLoopCore_eq_seq_aux (n : Nat) (w : MemWidth) (dstOff srcOff rem : USize)
    (hn : rem.toNat = n) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hd : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hs : srcOff.toNat + rem.toNat * w.bytes ≤ mem.size) :
    memcpyLoopCore w dstOff srcOff rem mem hsz hd hs =
      seqMemCpyBA w dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs := by
  induction n generalizing dstOff srcOff rem mem with
  | zero =>
    have hrem0 : rem = 0 := by rw [← @USize.ofNat_toNat rem, hn]; rfl
    have heq : (rem == 0) = true := beq_iff_eq.mpr hrem0
    rw [memcpyLoopCore]; simp only [heq, ↓reduceDIte]
    have hcongr : ∀ {k : Nat} (hkd : dstOff.toNat + k * w.bytes ≤ mem.size)
        (hks : srcOff.toNat + k * w.bytes ≤ mem.size),
        k = 0 → mem = seqMemCpyBA w dstOff.toNat srcOff.toNat k mem hsz hkd hks := by
      rintro k hkd hks rfl; rfl
    exact hcongr hd hs hn
  | succ k ih =>
    have hremNe : rem ≠ 0 := fun h => by subst h; simp at hn
    have hbeqF : (rem == 0) = false := beq_false_of_ne hremNe
    have hwb : 1 ≤ w.bytes := by cases w <;> decide
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hdK : dstOff.toNat + (k * w.bytes + w.bytes) ≤ mem.size := by rw [hn, hmul] at hd; exact hd
    have hsK : srcOff.toNat + (k * w.bytes + w.bytes) ≤ mem.size := by rw [hn, hmul] at hs; exact hs
    have haddD : (dstOff + w.bytesUSize).toNat = dstOff.toNat + w.bytes := by
      rw [USize.toNat_add, memWidth_bytesUSize_toNat]
      have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
      exact Nat.mod_eq_of_lt (by omega)
    have haddS : (srcOff + w.bytesUSize).toNat = srcOff.toNat + w.bytes := by
      rw [USize.toNat_add, memWidth_bytesUSize_toNat]
      have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
      exact Nat.mod_eq_of_lt (by omega)
    have hsub : (rem - 1).toNat = k := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, usize_one_toNat, hn]; omega),
        usize_one_toNat, hn]
      omega
    have hsNext : seqMemCpyBA w dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs =
        seqMemCpyBA w dstOff.toNat srcOff.toNat (k + 1) mem hsz
          (by rw [← hn]; exact hd) (by rw [← hn]; exact hs) :=
      soa_seqMemCpyBA_congr rfl rfl hn rfl
    unfold memcpyLoopCore; dsimp only
    simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
    rw [ih (dstOff + _) (srcOff + _) (rem - 1) hsub, hsNext]
    conv => rhs; dsimp only [seqMemCpyBA]
    exact soa_seqMemCpyBA_congr haddD haddS hsub
      (soa_stepMemCpy_congr w mem hsz USize.ofNat_toNat.symm USize.ofNat_toNat.symm _ _ _ _)

private theorem soa_runMemCpyU_eq_seq (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n.toNat mem hsz hfitD hfitS := by
  unfold runMemCpyU; dsimp only
  by_cases hn0 : n == 0
  · simp only [hn0, Bool.true_or, ↓reduceIte]
    have heq : n.toNat = 0 := by rw [beq_iff_eq.mp hn0]; rfl
    have hcongr : ∀ (k : Nat) (hkd : dstStart.toNat + k * w.bytes ≤ mem.size)
        (hks : srcStart.toNat + k * w.bytes ≤ mem.size),
        k = 0 → mem = seqMemCpyBA w dstStart.toNat srcStart.toNat k mem hsz hkd hks := by
      rintro k hkd hks rfl; rfl
    exact hcongr n.toNat hfitD hfitS heq
  by_cases hsame : dstStart == srcStart
  · simp only [hsame, Bool.or_true, ↓reduceIte]
    cases beq_iff_eq.mp hsame
    exact (soa_seqMemCpyBA_self_eq w dstStart.toNat n.toNat mem hsz hfitD).symm
  simp only [hn0, hsame, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hnLt : n.toNat < USize.size := by
    have := Nat.le_mul_of_pos_right n.toNat hwb; omega
  have hnU : n.toUSize.toNat = n.toNat := by
    rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hnLt]
  have hdU : dstStart.toUSize.toNat = dstStart.toNat := u64_toUSize_toNat_of_lt hsz (by omega)
  have hsU : srcStart.toUSize.toNat = srcStart.toNat := u64_toUSize_toNat_of_lt hsz (by omega)
  rw [soa_memcpyLoopCore_eq_seq_aux n.toNat w dstStart.toUSize srcStart.toUSize n.toUSize hnU]
  exact soa_seqMemCpyBA_congr hdU hsU hnU rfl

private theorem soa_runMemCpyU_eq (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS =
      runMemCpy w dstStart srcStart n.toNat mem := by
  unfold runMemCpy; dsimp only
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hbeq : (n.toNat * w.bytes == 0) = (n == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h; apply UInt64.toNat.inj; change n.toNat = 0
      rcases Nat.mul_eq_zero.mp h with h1 | h2; exact h1; omega
    · intro h; subst h; simp
  rw [hbeq]
  by_cases hskip : (n == 0 || dstStart == srcStart) = true
  · simp only [hskip, ↓reduceIte, runMemCpyU]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hcond : mem.size < USize.size ∧ dstStart.toNat + n.toNat * w.bytes ≤ mem.size ∧
        srcStart.toNat + n.toNat * w.bytes ≤ mem.size := ⟨hsz, hfitD, hfitS⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hnEq : UInt64.ofNat n.toNat = n := UInt64.ofNat_toNat
    simp only [hnEq]

private theorem soa_runMemCpy_eq_seq_any (w : MemWidth) (dstStart srcStart : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n * w.bytes ≤ mem.size) :
    runMemCpy w dstStart srcStart n mem =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n mem hsz hfitD hfitS := by
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hnLe : n ≤ n * w.bytes := Nat.le_mul_of_pos_right n hwb
  have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
  have hn64 : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have htmp := soa_runMemCpyU_eq w dstStart srcStart (UInt64.ofNat n) mem hsz
    (by rw [hn64]; exact hfitD) (by rw [hn64]; exact hfitS)
  conv at htmp => rhs; rw [hn64]
  rw [← htmp, soa_runMemCpyU_eq_seq]
  exact soa_seqMemCpyBA_congr rfl rfl hn64 rfl

/-- `runMemCpyU` preserves `ByteArray.size`. -/
public theorem runMemCpyU_size (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    (runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS).size = mem.size := by
  rw [soa_runMemCpyU_eq_seq]
  exact seqMemCpyBA_size w dstStart.toNat srcStart.toNat n.toNat mem hsz hfitD hfitS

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

@[expose, inline] public def evalSoaSrcRange (sz i0 nU64 : UInt64) (s : @& SoaStreamDesc)
    (hi : @& ByteArray) (hhi : hi.size < USize.size) (hs : SoaStreamSlotOk hi s) :
    Option UInt64 :=
  checkAddrRangeU64 sz s.width i0 nU64 (soaReadBaseHi hi hhi s.src hs.1)
    (soaReadOffHi hi hhi s.src hs.1) s.src.disp s.src.sOff?.isSome s.src.off32

@[expose, inline] public def evalSoaDstRange (sz dstIdx0 nU64 : UInt64) (s : @& SoaStreamDesc)
    (hi : @& ByteArray) (hhi : hi.size < USize.size) (hs : SoaStreamSlotOk hi s) :
    Option UInt64 :=
  checkAddrRangeU64 sz s.width dstIdx0 nU64 (soaReadBaseHi hi hhi s.dst hs.2)
    (soaReadOffHi hi hhi s.dst hs.2) s.dst.disp s.dst.sOff?.isSome s.dst.off32

/-- Unboxed CPS range resolver for one `SoaStreamDesc` (`0` `Option` / `Prod` allocations). -/
@[always_inline] private def withSoaStreamRangeD {α : Type} (sz i0 dstIdx0 nU64 : UInt64)
    (s : @& SoaStreamDesc) (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (hs : SoaStreamSlotOk hi s)
    (onFail : (evalSoaSrcRange sz i0 nU64 s hi hhi hs = none ∨
      evalSoaDstRange sz dstIdx0 nU64 s hi hhi hs = none) → α)
    (k : (srcStart dstStart : UInt64) →
      evalSoaSrcRange sz i0 nU64 s hi hhi hs = some srcStart →
      evalSoaDstRange sz dstIdx0 nU64 s hi hhi hs = some dstStart → α) : α :=
  withAddrRangeU64D sz s.width i0 nU64 (soaReadBaseHi hi hhi s.src hs.1)
    (soaReadOffHi hi hhi s.src hs.1) s.src.disp s.src.sOff?.isSome s.src.off32
    (fun hN => onFail (Or.inl hN))
    fun srcStart hSrc =>
      withAddrRangeU64D sz s.width dstIdx0 nU64 (soaReadBaseHi hi hhi s.dst hs.2)
        (soaReadOffHi hi hhi s.dst hs.2) s.dst.disp s.dst.sOff?.isSome s.dst.off32
        (fun hN => onFail (Or.inr hN))
        fun dstStart hDst => k srcStart dstStart hSrc hDst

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
@[expose, inline] public def execMemSoaHiCore (d : @& MemSoaDesc) (hi mem : ByteArray)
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

/-- On `.fallback`, `execMemSoaHi` returns `(hi, mem)` unchanged (`0` COW clones). -/
public theorem execMemSoaHi_fallback_eq {d : MemSoaDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size}
    (h : execMemSoaHi d hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  have fin : (KernelLinOut.fallback hi mem : KernelLinOut Unit) = .fallback hi' mem' →
      hi' = hi ∧ mem' = mem :=
    fun he => by cases he; exact ⟨rfl, rfl⟩
  dsimp only [execMemSoaHi] at h
  by_cases hmem : mem.size < USize.size
  · rw [dite_eq_left_of_eq_true (eq_true hmem)] at h
    by_cases hsU : soaDescSlotsOkU hi.usize d = true
    · rw [dite_eq_left_of_eq_true (eq_true hsU)] at h
      let hs := soaDescSlotsOkU_props hhi hsU
      change execMemSoaHiCore d hi mem hhi hs = .fallback hi' mem' at h
      dsimp only [execMemSoaHiCore] at h
      cases htc : computeTripCount? (Frame.get hi d.sIdx hs.sIdxOk hhi)
          (soaReadLimHi hi hhi d.lim hs.limOk) d.inclusive d.idx32 d.isRotated with
      | none => rw [htc] at h; exact fin h
      | some p =>
        rcases p with ⟨nU64, iEnd⟩; rw [htc] at h; dsimp only at h
        by_cases hz : (nU64 == 0) = true
        · rw [ite_eq_left hz] at h; cases h
        · rw [ite_eq_right hz] at h
          by_cases hwr : soaDstWrapOk d (soaReadDstIdxHi hi hhi
              (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk) nU64 = true
          · rw [ite_eq_left hwr] at h
            cases hS0 : evalSoaSrcRange mem.usize.toUInt64
                (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s0 hi hhi hs.s0Ok with
            | none => rw [hS0] at h; exact fin h
            | some src0 =>
              rw [hS0] at h; dsimp only at h
              cases hD0 : evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
                  (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk)
                  nU64 d.s0 hi hhi hs.s0Ok with
              | none => rw [hD0] at h; exact fin h
              | some dst0 =>
                rw [hD0] at h; dsimp only at h
                cases hS1 : evalSoaSrcRange mem.usize.toUInt64
                    (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s1 hi hhi hs.s1Ok with
                | none => rw [hS1] at h; exact fin h
                | some src1 =>
                  rw [hS1] at h; dsimp only at h
                  cases hD1 : evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
                      (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk)
                      nU64 d.s1 hi hhi hs.s1Ok with
                  | none => rw [hD1] at h; exact fin h
                  | some dst1 =>
                    rw [hD1] at h; dsimp only at h
                    generalize hs.s2Ok = p2 at h; generalize hs.s3Ok = p3 at h
                    revert p2 p3 h
                    generalize hm2 : d.s2? = s2?; generalize hm3 : d.s3? = s3?
                    cases s2? <;> cases s3? <;> intro p2 p3 h <;> dsimp only at p2 p3 h
                    · by_cases hno : soaNoOverlap2U64 dst0 src0 (soaByteLenU64 nU64 d.s0.width)
                          dst1 src1 (soaByteLenU64 nU64 d.s1.width) = true
                      · rw [ite_eq_left hno] at h; cases h
                      · rw [ite_eq_right hno] at h; exact fin h
                    · exact fin h
                    · rename_i s2
                      cases hS2 : evalSoaSrcRange mem.usize.toUInt64
                          (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s2 hi hhi p2 with
                      | none => rw [hS2] at h; exact fin h
                      | some src2 =>
                        rw [hS2] at h; dsimp only at h
                        cases hD2 : evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
                            (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk)
                            nU64 s2 hi hhi p2 with
                        | none => rw [hD2] at h; exact fin h
                        | some dst2 =>
                          rw [hD2] at h; dsimp only at h
                          by_cases hno : soaNoOverlap3U64 dst0 src0 (soaByteLenU64 nU64 d.s0.width)
                              dst1 src1 (soaByteLenU64 nU64 d.s1.width)
                              dst2 src2 (soaByteLenU64 nU64 s2.width) = true
                          · rw [ite_eq_left hno] at h; cases h
                          · rw [ite_eq_right hno] at h; exact fin h
                    · rename_i s2 s3
                      cases hS2 : evalSoaSrcRange mem.usize.toUInt64
                          (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s2 hi hhi p2 with
                      | none => rw [hS2] at h; exact fin h
                      | some src2 =>
                        rw [hS2] at h; dsimp only at h
                        cases hD2 : evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
                            (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk)
                            nU64 s2 hi hhi p2 with
                        | none => rw [hD2] at h; exact fin h
                        | some dst2 =>
                          rw [hD2] at h; dsimp only at h
                          cases hS3 : evalSoaSrcRange mem.usize.toUInt64
                              (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s3 hi hhi p3 with
                          | none => rw [hS3] at h; exact fin h
                          | some src3 =>
                            rw [hS3] at h; dsimp only at h
                            cases hD3 : evalSoaDstRange mem.usize.toUInt64 (soaReadDstIdxHi hi hhi
                                (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk)
                                nU64 s3 hi hhi p3 with
                            | none => rw [hD3] at h; exact fin h
                            | some dst3 =>
                              rw [hD3] at h; dsimp only at h
                              by_cases hno : soaNoOverlap4U64 dst0 src0
                                  (soaByteLenU64 nU64 d.s0.width) dst1 src1
                                  (soaByteLenU64 nU64 d.s1.width) dst2 src2
                                  (soaByteLenU64 nU64 s2.width) dst3 src3
                                  (soaByteLenU64 nU64 s3.width) = true
                              · rw [ite_eq_left hno] at h; cases h
                              · rw [ite_eq_right hno] at h; exact fin h
          · rw [ite_eq_right hwr] at h; exact fin h
    · rw [dite_eq_right_of_eq_false (eq_false hsU)] at h; exact fin h
  · rw [dite_eq_right_of_eq_false (eq_false hmem)] at h; exact fin h

/-- Zero-allocation CPS core for `execMemSoaHiCore`. -/
@[always_inline] private def execMemSoaCoreCPS {α : Type} (d : @& MemSoaDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hs : SoaDescSlotOk hi d)
    (kOk : (hi' mem' : ByteArray) → execMemSoaHiCore d hi mem hhi hs = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemSoaHiCore d hi mem hhi hs = .fallback hi' mem' → α) :
    α :=
  let i0 := Frame.get hi d.sIdx hs.sIdxOk hhi
  let limVal := soaReadLimHi hi hhi d.lim hs.limOk
  withTripCountD i0 limVal d.inclusive d.idx32 d.isRotated
    (fun hN => kFail hi mem (by
      unfold execMemSoaHiCore; dsimp only [i0, limVal] at *; rw [hN]))
    fun nU64 iEnd hT =>
      if hz : nU64 == 0 then
        kOk hi mem (by
          unfold execMemSoaHiCore; dsimp only [i0, limVal] at *
          rw [hT]; simp only [hz, ↓reduceIte])
      else
        let dstIdx0 := soaReadDstIdxHi hi hhi i0 d.sDstIdx? hs.sDstOk
        if hwr : soaDstWrapOk d dstIdx0 nU64 then
          let sz : UInt64 := mem.usize.toUInt64
          have hszEq : sz = mem.size.toUInt64 := mem_usize_toUInt64 hmem
          withSoaStreamRangeD sz i0 dstIdx0 nU64 d.s0 hi hhi hs.s0Ok
            (fun hF0 => kFail hi mem (by
              unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0, sz] at *
              rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr]
              rcases hF0 with hN | hN
              · simp only [hN]
              · cases evalSoaSrcRange mem.usize.toUInt64
                    (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s0 hi hhi hs.s0Ok <;>
                  simp only [hN]))
            fun src0 dst0 hS0 hD0 =>
          withSoaStreamRangeD sz i0 dstIdx0 nU64 d.s1 hi hhi hs.s1Ok
            (fun hF1 => kFail hi mem (by
              unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0, sz] at *
              rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0]
              rcases hF1 with hN | hN
              · simp only [hN]
              · cases evalSoaSrcRange mem.usize.toUInt64
                    (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s1 hi hhi hs.s1Ok <;>
                  simp only [hN]))
            fun src1 dst1 hS1 hD1 =>
              let l0 := soaByteLenU64 nU64 d.s0.width
              let l1 := soaByteLenU64 nU64 d.s1.width
              have hfS0 := checkAddrRangeU64_fit hmem (hszEq ▸ hS0)
              have hfD0 := checkAddrRangeU64_fit hmem (hszEq ▸ hD0)
              have hfS1 := checkAddrRangeU64_fit hmem (hszEq ▸ hS1)
              have hfD1 := checkAddrRangeU64_fit hmem (hszEq ▸ hD1)
              match hm2 : d.s2?, hm3 : d.s3? with
              | none, none =>
                if hno : soaNoOverlap2U64 dst0 src0 l0 dst1 src1 l1 then
                  let m1 := runMemCpyU d.s0.width dst0 src0 nU64 mem hmem hfD0 hfS0
                  have hm1 : m1.size = mem.size := runMemCpyU_size ..
                  let m2 := runMemCpyU d.s1.width dst1 src1 nU64 m1
                    (hm1 ▸ hmem) (hm1 ▸ hfD1) (hm1 ▸ hfS1)
                  kOk (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m2 (by
                    unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0, sz, l0, l1] at *
                    rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                    generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                    revert p2 p3; rw [hm2, hm3]; intro _ _
                    simp only [hno, ↓reduceIte]
                    dsimp only [m2, m1]; rw [soa_runMemCpyU_eq, soa_runMemCpyU_eq])
                else kFail hi mem (by
                  unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0, sz, l0, l1] at *
                  rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                  generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                  revert p2 p3; rw [hm2, hm3]; intro _ _
                  simp only [hno, Bool.false_eq_true, ↓reduceIte])
              | some s2, none =>
                have hs2 : SoaStreamSlotOk hi s2 := by
                  have h := hs.s2Ok; simp only [hm2] at h; exact h
                withSoaStreamRangeD sz i0 dstIdx0 nU64 s2 hi hhi hs2
                  (fun hF2 => kFail hi mem (by
                    unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0, sz] at *
                    rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                    generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                    revert p2 p3; rw [hm2, hm3]; intro p2 _; dsimp only at p2 ⊢
                    rcases hF2 with hN | hN
                    · simp only [hN]
                    · cases evalSoaSrcRange mem.usize.toUInt64
                          (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s2 hi hhi p2 <;>
                        simp only [hN]))
                  fun src2 dst2 hS2 hD2 =>
                    let l2 := soaByteLenU64 nU64 s2.width
                    have hfS2 := checkAddrRangeU64_fit hmem (hszEq ▸ hS2)
                    have hfD2 := checkAddrRangeU64_fit hmem (hszEq ▸ hD2)
                    if hno : soaNoOverlap3U64 dst0 src0 l0 dst1 src1 l1 dst2 src2 l2 then
                      let m1 := runMemCpyU d.s0.width dst0 src0 nU64 mem hmem hfD0 hfS0
                      have hm1 : m1.size = mem.size := runMemCpyU_size ..
                      let m2 := runMemCpyU d.s1.width dst1 src1 nU64 m1
                        (hm1 ▸ hmem) (hm1 ▸ hfD1) (hm1 ▸ hfS1)
                      have hm2Sz : m2.size = mem.size := (runMemCpyU_size ..).trans hm1
                      let m3 := runMemCpyU s2.width dst2 src2 nU64 m2
                        (hm2Sz ▸ hmem) (hm2Sz ▸ hfD2) (hm2Sz ▸ hfS2)
                      kOk (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m3 (by
                        unfold execMemSoaHiCore
                        dsimp only [i0, limVal, dstIdx0, sz, l0, l1, l2] at *
                        rw [hT]
                        simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                        generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                        revert p2 p3; rw [hm2, hm3]; intro p2 _; dsimp only at p2
                        simp only [hS2, hD2, hno, ↓reduceIte]
                        dsimp only [m3, m2, m1]
                        rw [soa_runMemCpyU_eq, soa_runMemCpyU_eq, soa_runMemCpyU_eq])
                    else kFail hi mem (by
                      unfold execMemSoaHiCore
                      dsimp only [i0, limVal, dstIdx0, sz, l0, l1, l2] at *
                      rw [hT]
                      simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                      generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                      revert p2 p3; rw [hm2, hm3]; intro p2 _; dsimp only at p2
                      simp only [hS2, hD2, hno, Bool.false_eq_true, ↓reduceIte])
              | some s2, some s3 =>
                have hs2 : SoaStreamSlotOk hi s2 := by
                  have h := hs.s2Ok; simp only [hm2] at h; exact h
                have hs3 : SoaStreamSlotOk hi s3 := by
                  have h := hs.s3Ok; simp only [hm3] at h; exact h
                withSoaStreamRangeD sz i0 dstIdx0 nU64 s2 hi hhi hs2
                  (fun hF2 => kFail hi mem (by
                    unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0, sz] at *
                    rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                    generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                    revert p2 p3; rw [hm2, hm3]; intro p2 _; dsimp only at p2 ⊢
                    rcases hF2 with hN | hN
                    · simp only [hN]
                    · cases evalSoaSrcRange mem.usize.toUInt64
                          (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s2 hi hhi p2 <;>
                        simp only [hN]))
                  fun src2 dst2 hS2 hD2 =>
                withSoaStreamRangeD sz i0 dstIdx0 nU64 s3 hi hhi hs3
                  (fun hF3 => kFail hi mem (by
                    unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0, sz] at *
                    rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                    generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                    revert p2 p3; rw [hm2, hm3]; intro p2 p3; dsimp only at p2 p3
                    simp only [hS2, hD2]
                    rcases hF3 with hN | hN
                    · simp only [hN]
                    · cases evalSoaSrcRange mem.usize.toUInt64
                          (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s3 hi hhi p3 <;>
                        simp only [hN]))
                  fun src3 dst3 hS3 hD3 =>
                    let l2 := soaByteLenU64 nU64 s2.width
                    let l3 := soaByteLenU64 nU64 s3.width
                    have hfS2 := checkAddrRangeU64_fit hmem (hszEq ▸ hS2)
                    have hfD2 := checkAddrRangeU64_fit hmem (hszEq ▸ hD2)
                    have hfS3 := checkAddrRangeU64_fit hmem (hszEq ▸ hS3)
                    have hfD3 := checkAddrRangeU64_fit hmem (hszEq ▸ hD3)
                    if hno : soaNoOverlap4U64 dst0 src0 l0 dst1 src1 l1
                        dst2 src2 l2 dst3 src3 l3 then
                      let m1 := runMemCpyU d.s0.width dst0 src0 nU64 mem hmem hfD0 hfS0
                      have hm1 : m1.size = mem.size := runMemCpyU_size ..
                      let m2 := runMemCpyU d.s1.width dst1 src1 nU64 m1
                        (hm1 ▸ hmem) (hm1 ▸ hfD1) (hm1 ▸ hfS1)
                      have hm2Sz : m2.size = mem.size := (runMemCpyU_size ..).trans hm1
                      let m3 := runMemCpyU s2.width dst2 src2 nU64 m2
                        (hm2Sz ▸ hmem) (hm2Sz ▸ hfD2) (hm2Sz ▸ hfS2)
                      have hm3Sz : m3.size = mem.size := (runMemCpyU_size ..).trans hm2Sz
                      let m4 := runMemCpyU s3.width dst3 src3 nU64 m3
                        (hm3Sz ▸ hmem) (hm3Sz ▸ hfD3) (hm3Sz ▸ hfS3)
                      kOk (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) m4 (by
                        unfold execMemSoaHiCore
                        dsimp only [i0, limVal, dstIdx0, sz, l0, l1, l2, l3] at *
                        rw [hT]
                        simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                        generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                        revert p2 p3; rw [hm2, hm3]; intro p2 p3; dsimp only at p2 p3
                        simp only [hS2, hD2, hS3, hD3, hno, ↓reduceIte]
                        dsimp only [m4, m3, m2, m1]
                        rw [soa_runMemCpyU_eq, soa_runMemCpyU_eq, soa_runMemCpyU_eq,
                          soa_runMemCpyU_eq])
                    else kFail hi mem (by
                      unfold execMemSoaHiCore
                      dsimp only [i0, limVal, dstIdx0, sz, l0, l1, l2, l3] at *
                      rw [hT]
                      simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                      generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                      revert p2 p3; rw [hm2, hm3]; intro p2 p3; dsimp only at p2 p3
                      simp only [hS2, hD2, hS3, hD3, hno, Bool.false_eq_true, ↓reduceIte])
              | none, some _ =>
                kFail hi mem (by
                  unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0, sz] at *
                  rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr, hS0, hD0, hS1, hD1]
                  generalize hs.s2Ok = p2; generalize hs.s3Ok = p3
                  revert p2 p3; rw [hm2, hm3]; intro _ _; rfl)
        else kFail hi mem (by
          unfold execMemSoaHiCore; dsimp only [i0, limVal, dstIdx0] at *
          rw [hT]; simp only [hz, Bool.false_eq_true, ↓reduceIte, hwr])

/-- Zero-allocation CPS flat-`ByteArray` executor for `MemSoaDesc`: identical semantics to
`execMemSoaHi` with `0` `Option`/`Prod`/`KernelLinOut` heap allocations (`0 inc / 0 dec`). -/
@[inline] public def execMemSoaHiCPS {α : Type} (d : @& MemSoaDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hmem : mem.size < USize.size then
    if hsU : soaDescSlotsOkU hi.usize d then
      execMemSoaCoreCPS d hi mem hhi hmem (soaDescSlotsOkU_props hhi hsU)
        (fun hi' mem' h => kOk hi' mem' (by
          unfold execMemSoaHi; simp only [hmem, hsU, ↓reduceDIte]; exact h))
        (fun hi' mem' h => kFail hi' mem' (by
          unfold execMemSoaHi; simp only [hmem, hsU, ↓reduceDIte]; exact h))
    else kFail hi mem (by
      unfold execMemSoaHi; simp only [hmem, hsU, Bool.false_eq_true, ↓reduceDIte])
  else kFail hi mem (by unfold execMemSoaHi; simp only [hmem, ↓reduceDIte])

private theorem soaAddrAfterD_eq {α : Type} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {x : α}
    {onFail : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none → α}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a → α}
    {e0 eEnd : UInt64} {he} {heN}
    (hF : ∀ h, onFail h = x) (hT : ∀ a h, k a h = x) :
    withAddrRangeAfterD sz w idx0 nU64 base off disp hasOff off32 onFail k e0 eEnd he heN = x := by
  dsimp only [withAddrRangeAfterD]
  by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
  · rw [dite_eq_left_of_eq_true (eq_true hbd)]
    by_cases hsh : eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
    · rw [dite_eq_left_of_eq_true (eq_true hsh)]; exact hT _ _
    · rw [dite_eq_right_of_eq_false (eq_false hsh)]; exact hF _
  · rw [dite_eq_right_of_eq_false (eq_false hbd)]; exact hF _

private theorem soaAddrRangeD_eq {α : Type} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {x : α}
    {onFail : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none → α}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ a h, k a h = x) :
    withAddrRangeU64D sz w idx0 nU64 base off disp hasOff off32 onFail k = x := by
  cases hasOff <;> dsimp only [withAddrRangeU64D]
  · by_cases h1 : nU64 ≤ 0xffffffffffffffff - idx0
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact soaAddrAfterD_eq hF hT
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; exact hF _
  · by_cases h1 : off ≤ 0xffffffffffffffff - idx0
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      by_cases h2 : nU64 ≤ 0xffffffffffffffff - (off + idx0)
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        by_cases h3 : (!off32 || off + idx0 + nU64 ≤ 0x100000000) = true
        · rw [dite_eq_left_of_eq_true (eq_true h3)]; exact soaAddrAfterD_eq hF hT
        · rw [dite_eq_right_of_eq_false (eq_false h3)]; exact hF _
      · rw [dite_eq_right_of_eq_false (eq_false h2)]; exact hF _
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; exact hF _

private theorem soaStreamRangeD_eq {α : Type} {sz i0 dstIdx0 nU64 : UInt64}
    {s : SoaStreamDesc} {hi : ByteArray} {hhi : hi.size < USize.size}
    {hs : SoaStreamSlotOk hi s} {x : α}
    {onFail : (evalSoaSrcRange sz i0 nU64 s hi hhi hs = none ∨
      evalSoaDstRange sz dstIdx0 nU64 s hi hhi hs = none) → α}
    {k : (srcStart dstStart : UInt64) →
      evalSoaSrcRange sz i0 nU64 s hi hhi hs = some srcStart →
      evalSoaDstRange sz dstIdx0 nU64 s hi hhi hs = some dstStart → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ a b ha hb, k a b ha hb = x) :
    withSoaStreamRangeD sz i0 dstIdx0 nU64 s hi hhi hs onFail k = x := by
  dsimp only [withSoaStreamRangeD]
  exact soaAddrRangeD_eq (fun _ => hF _) fun a ha =>
    soaAddrRangeD_eq (fun _ => hF _) fun b hb => hT a b ha hb

private theorem soaTripAfterD_eq {α : Type} {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {x : α}
    {onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α}
    {k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α}
    {effLim : UInt64} {heff}
    (hF : ∀ h, onFail h = x) (hT : ∀ n i h, k n i h = x) :
    withTripCountAfterD i0 limVal inclusive idx32 isRotated onFail k effLim heff = x := by
  cases isRotated <;> dsimp only [withTripCountAfterD]
  · by_cases hlt : i0 < effLim
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact hT _ _ _
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]; exact hT _ _ _
  · by_cases hc : (if idx32 = true then i0 < 0xffffffff else i0 < 0xffffffffffffffff)
    · rw [dite_eq_left_of_eq_true (eq_true hc)]
      by_cases hlt : i0 + 1 < effLim
      · rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact hT _ _ _
      · rw [dite_eq_right_of_eq_false (eq_false hlt)]; exact hT _ _ _
    · rw [dite_eq_right_of_eq_false (eq_false hc)]; exact hF _

private theorem soaTripD_eq {α : Type} {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {x : α}
    {onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α}
    {k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ n i h, k n i h = x) :
    withTripCountD i0 limVal inclusive idx32 isRotated onFail k = x := by
  cases idx32 <;> cases inclusive <;> dsimp only [withTripCountD]
  · exact soaTripAfterD_eq hF hT
  · by_cases hl : limVal < 0xffffffffffffffff
    · rw [dite_eq_left_of_eq_true (eq_true hl)]; exact soaTripAfterD_eq hF hT
    · rw [dite_eq_right_of_eq_false (eq_false hl)]; exact hF _
  · by_cases hl : limVal ≤ 0xffffffff
    · rw [dite_eq_left_of_eq_true (eq_true hl)]; exact soaTripAfterD_eq hF hT
    · rw [dite_eq_right_of_eq_false (eq_false hl)]; exact hF _
  · by_cases hl : limVal < 0xffffffff
    · rw [dite_eq_left_of_eq_true (eq_true hl)]; exact soaTripAfterD_eq hF hT
    · rw [dite_eq_right_of_eq_false (eq_false hl)]; exact hF _

private theorem soaLinOutDispatch_ok {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .ok () hi' mem') :
    kOk hi' mem' h = memLinOutDispatch o kOk kFail := by
  subst h; rfl

private theorem soaLinOutDispatch_fallback {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .fallback hi' mem') :
    kFail hi' mem' h = memLinOutDispatch o kOk kFail := by
  subst h; rfl

/-- `execMemSoaHiCPS` agrees extensionally with `execMemSoaHi` for all continuations. -/
public theorem execMemSoaHiCPS_eq {α : Type} (d : MemSoaDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemSoaHi d hi mem hhi = .fallback hi' mem' → α) :
    execMemSoaHiCPS d hi mem hhi kOk kFail =
      memLinOutDispatch (execMemSoaHi d hi mem hhi) kOk kFail := by
  rcases d with ⟨s0, s1, s2?, s3?, sIdx, sDstIdx?, lim, inclusive, idx32, isRotated,
    headerOff, bodyOff, exitOff⟩
  have hOk := fun {hi' mem'} h => soaLinOutDispatch_ok kOk kFail (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h => soaLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  dsimp only [execMemSoaHiCPS, execMemSoaCoreCPS]
  by_cases hmem : mem.size < USize.size
  · rw [dite_eq_left_of_eq_true (eq_true hmem)]
    by_cases hsU : soaDescSlotsOkU hi.usize
        ⟨s0, s1, s2?, s3?, sIdx, sDstIdx?, lim, inclusive, idx32, isRotated,
          headerOff, bodyOff, exitOff⟩ = true
    · rw [dite_eq_left_of_eq_true (eq_true hsU)]
      refine soaTripD_eq (fun _ => hFl _) fun nU64 iEnd hT => ?_
      by_cases hz : (nU64 == 0) = true
      · rw [dite_eq_left_of_eq_true (eq_true hz)]; exact hOk _
      · rw [dite_eq_right_of_eq_false (eq_false hz)]
        by_cases hwr : soaDstWrapOk
            ⟨s0, s1, s2?, s3?, sIdx, sDstIdx?, lim, inclusive, idx32, isRotated,
              headerOff, bodyOff, exitOff⟩
            (soaReadDstIdxHi hi hhi
              (Frame.get hi sIdx (soaDescSlotsOkU_props hhi hsU).sIdxOk hhi)
              sDstIdx? (soaDescSlotsOkU_props hhi hsU).sDstOk) nU64 = true
        · rw [dite_eq_left_of_eq_true (eq_true hwr)]
          refine soaStreamRangeD_eq (fun _ => hFl _) fun src0 dst0 _ _ => ?_
          refine soaStreamRangeD_eq (fun _ => hFl _) fun src1 dst1 _ _ => ?_
          cases s2? with
          | none =>
            cases s3? with
            | none =>
              dsimp only
              by_cases hno : soaNoOverlap2U64 dst0 src0 (soaByteLenU64 nU64 s0.width)
                  dst1 src1 (soaByteLenU64 nU64 s1.width) = true
              · rw [dite_eq_left_of_eq_true (eq_true hno)]; exact hOk _
              · rw [dite_eq_right_of_eq_false (eq_false hno)]; exact hFl _
            | some _ => exact hFl _
          | some s2 =>
            cases s3? with
            | none =>
              dsimp only
              refine soaStreamRangeD_eq (fun _ => hFl _) fun src2 dst2 _ _ => ?_
              by_cases hno : soaNoOverlap3U64 dst0 src0 (soaByteLenU64 nU64 s0.width)
                  dst1 src1 (soaByteLenU64 nU64 s1.width)
                  dst2 src2 (soaByteLenU64 nU64 s2.width) = true
              · rw [dite_eq_left_of_eq_true (eq_true hno)]; exact hOk _
              · rw [dite_eq_right_of_eq_false (eq_false hno)]; exact hFl _
            | some s3 =>
              dsimp only
              refine soaStreamRangeD_eq (fun _ => hFl _) fun src2 dst2 _ _ => ?_
              refine soaStreamRangeD_eq (fun _ => hFl _) fun src3 dst3 _ _ => ?_
              by_cases hno : soaNoOverlap4U64 dst0 src0 (soaByteLenU64 nU64 s0.width)
                  dst1 src1 (soaByteLenU64 nU64 s1.width)
                  dst2 src2 (soaByteLenU64 nU64 s2.width)
                  dst3 src3 (soaByteLenU64 nU64 s3.width) = true
              · rw [dite_eq_left_of_eq_true (eq_true hno)]; exact hOk _
              · rw [dite_eq_right_of_eq_false (eq_false hno)]; exact hFl _
        · rw [dite_eq_right_of_eq_false (eq_false hwr)]; exact hFl _
    · rw [dite_eq_right_of_eq_false (eq_false hsU)]; exact hFl _
  · rw [dite_eq_right_of_eq_false (eq_false hmem)]; exact hFl _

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
  match ins with
  | .mov d a | .zext d a =>
    if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk) else none
  | .movI d imm =>
    st.setSlot d (.const imm)
  | .trunc d a mask =>
    match st.slots.getD a.toNat .unk with
    | .const c => st.setSlot d (.const (c &&& mask))
    | .loaded lid w src =>
      if mask == w.loadMask then st.setSlot d (.loaded lid w src) else none
    | _ => none
  | .shlI d a amt mask =>
    if mask == 0xffffffffffffffff then
      let w? : Option MemWidth :=
        if amt == 2 then some .w4 else if amt == 3 then some .w8 else none
      match w?, st.slots.getD a.toNat .unk with
      | some w, .init idx => st.setSlot d (.byteOff w idx none false)
      | some w, .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
      | _, _ => none
    else none
  | .mulI d a imm mask =>
    if mask == 0xffffffffffffffff then
      let w? : Option MemWidth :=
        if imm == 4 then some .w4 else if imm == 8 then some .w8 else none
      match w?, st.slots.getD a.toNat .unk with
      | some w, .init idx => st.setSlot d (.byteOff w idx none false)
      | some w, .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
      | _, _ => none
    else none
  | .addM d a b mask =>
    let va := st.slots.getD a.toNat .unk
    let vb := st.slots.getD b.toNat .unk
    if mask == 0xffffffffffffffff then
      match va, vb with
      | .init base, .byteOff w idx sOff? off32
      | .byteOff w idx sOff? off32, .init base =>
        st.setSlot d (.ptrAddr w idx { sBase := base, sOff? := sOff?, off32 := off32, disp := 0 })
      | .init sA, .init sB =>
        if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) false)
        else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) false)
        else none
      | _, _ => none
    else if mask == 0xffffffff then
      match va, vb with
      | .init sA, .init sB =>
        if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) true)
        else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) true)
        else none
      | _, _ => none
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
  | .ld1 d a mask =>
    if mask == 0xff then
      match resolveSoaPtr? .w1 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w1 idx addr
      | none => none
    else none
  | .ld4 d a mask =>
    if mask == 0xffffffff then
      match resolveSoaPtr? .w4 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w4 idx addr
      | none => none
    else none
  | .ld8 d a mask =>
    if mask == 0xffffffffffffffff then
      match resolveSoaPtr? .w8 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w8 idx addr
      | none => none
    else none
  | .ld1d d b disp mask =>
    if mask == 0xff then
      match resolveSoaPtr? .w1 (st.slots.getD b.toNat .unk) with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w1 idx { addr with disp := addr.disp + disp }
      | none => none
    else none
  | .ld4d d b disp mask =>
    if mask == 0xffffffff then
      match resolveSoaPtr? .w4 (st.slots.getD b.toNat .unk) with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w4 idx { addr with disp := addr.disp + disp }
      | none => none
    else none
  | .ld8d d b disp mask =>
    if mask == 0xffffffffffffffff then
      match resolveSoaPtr? .w8 (st.slots.getD b.toNat .unk) with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w8 idx { addr with disp := addr.disp + disp }
      | none => none
    else none
  | .ld1x d b i disp mask =>
    if mask == 0xff then
      match resolveSoaIndexedAddr? st b i disp with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w1 idx addr
      | none => none
    else none
  | .ld4x d b i disp mask =>
    if mask == 0xffffffff then
      match resolveSoaIndexedAddr? st b i disp with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w4 idx addr
      | none => none
    else none
  | .ld8x d b i disp mask =>
    if mask == 0xffffffffffffffff then
      match resolveSoaIndexedAddr? st b i disp with
      | some (idx, addr) => stepMemSoaLoad sIdx st d .w8 idx addr
      | none => none
    else none
  | .st1 v a =>
    match resolveSoaPtr? .w1 (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepMemSoaStore st .w1 idx addr v
    | none => none
  | .st4 v a =>
    match resolveSoaPtr? .w4 (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepMemSoaStore st .w4 idx addr v
    | none => none
  | .st8 v a =>
    match resolveSoaPtr? .w8 (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepMemSoaStore st .w8 idx addr v
    | none => none
  | .st1d v b disp =>
    match resolveSoaPtr? .w1 (st.slots.getD b.toNat .unk) with
    | some (idx, addr) => stepMemSoaStore st .w1 idx { addr with disp := addr.disp + disp } v
    | none => none
  | .st4d v b disp =>
    match resolveSoaPtr? .w4 (st.slots.getD b.toNat .unk) with
    | some (idx, addr) => stepMemSoaStore st .w4 idx { addr with disp := addr.disp + disp } v
    | none => none
  | .st8d v b disp =>
    match resolveSoaPtr? .w8 (st.slots.getD b.toNat .unk) with
    | some (idx, addr) => stepMemSoaStore st .w8 idx { addr with disp := addr.disp + disp } v
    | none => none
  | .st1x v b i disp =>
    match resolveSoaIndexedAddr? st b i disp with
    | some (idx, addr) => stepMemSoaStore st .w1 idx addr v
    | none => none
  | .st4x v b i disp =>
    match resolveSoaIndexedAddr? st b i disp with
    | some (idx, addr) => stepMemSoaStore st .w4 idx addr v
    | none => none
  | .st8x v b i disp =>
    match resolveSoaIndexedAddr? st b i disp with
    | some (idx, addr) => stepMemSoaStore st .w8 idx addr v
    | none => none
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
    rw [soa_runMemCpy_eq_seq_any r.w dstU srcU n mem (hmemSz ▸ hmem0) hfD hfS]
    exact soa_seqMemCpyBA_congr (by simp [hdst]) (by simp [hsrc]) rfl rfl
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
      have hkLt : k < n := by omega
      have hszBit : mem0.size < 2 ^ System.Platform.numBits := hmem0
      have hmul : (rem' + 1) * r.w.bytes = rem' * r.w.bytes + r.w.bytes :=
        Nat.succ_mul rem' r.w.bytes
      have hdOff : (USize.ofNat (r.dst + k * r.w.bytes)).toNat = r.dst + k * r.w.bytes :=
        Nat.mod_eq_of_lt (by omega)
      have hsOff : (USize.ofNat (r.src + k * r.w.bytes)).toNat = r.src + k * r.w.bytes :=
        Nat.mod_eq_of_lt (by omega)
      have hldEq : loadWidthBA r.w mCur (USize.ofNat (r.src + k * r.w.bytes))
          (by rw [hsOff]; omega) (hmSz ▸ hmem0) =
          loadWidthBA r.w mem0 (USize.ofNat (r.src + k * r.w.bytes))
          (by rw [hsOff]; omega) hmem0 := by
        apply loadWidthBA_congr_bytes
        intro b hb; rw [hmInv _ (by omega)]
        refine soaTargetByte_at_src (r := r) hval ?_ (by rw [hsplit]; simp) (by omega)
          ⟨by rw [hsOff]; omega, by
            have : (k + 1) * r.w.bytes ≤ n * r.w.bytes :=
              Nat.mul_le_mul_right r.w.bytes (by omega)
            have : (k + 1) * r.w.bytes = k * r.w.bytes + r.w.bytes := Nat.succ_mul ..
            rw [hsOff]; omega⟩
        intro p hp
        rcases List.mem_append.mp hp with hpPre | hpCons
        · exact ⟨by rw [hsplit]; exact List.mem_append_left _ (List.mem_map_of_mem hpPre),
            hpreLe p hpPre⟩
        · rcases List.mem_cons.mp hpCons with rfl | hpPost
          · exact ⟨by rw [hsplit]; simp, by omega⟩
          · exact ⟨by
              rw [hsplit]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hpPost)),
              hpostLe p hpPost⟩
      have hstep := soa_elem_copy_step hmem0 hval hkLt hsplit hpreLe hmSz hmInv hdOff hsOff
        (by rw [hdOff]; omega) (by rw [hsOff]; omega)
      have hsuccMul : (k + 1) * r.w.bytes = k * r.w.bytes + r.w.bytes := Nat.succ_mul k r.w.bytes
      obtain ⟨hRecSz, hRecInv⟩ := ih (k + 1) (by omega) _ hstep.1 hstep.2
        (by rw [hstep.1, hsuccMul]; omega) (by rw [hstep.1, hsuccMul]; omega)
      have hm1Eq : storeWidthBA r.w mCur (USize.ofNat (r.dst + k * r.w.bytes))
          (loadWidthBA r.w mCur (USize.ofNat (r.src + k * r.w.bytes))
            (by rw [hsOff]; omega) (hmSz ▸ hmem0))
          (by rw [hdOff]; omega) (hmSz ▸ hmem0) =
          storeWidthBA r.w mCur (USize.ofNat (r.dst + k * r.w.bytes))
          (loadWidthBA r.w mem0 (USize.ofNat (r.src + k * r.w.bytes))
            (by rw [hsOff]; omega) hmem0)
          (by rw [hdOff]; omega) (hmSz ▸ hmem0) :=
        storeWidthBA_proof_irrel rfl hldEq
      have hcongr : seqMemCpyBA r.w (r.dst + k * r.w.bytes) (r.src + k * r.w.bytes) (rem' + 1)
          mCur (hmSz ▸ hmem0) hfd hfs =
          seqMemCpyBA r.w (r.dst + (k + 1) * r.w.bytes) (r.src + (k + 1) * r.w.bytes) rem'
          _ (hstep.1 ▸ hmem0) (by rw [hstep.1, hsuccMul]; omega)
          (by rw [hstep.1, hsuccMul]; omega) := by
        conv => lhs; dsimp only [seqMemCpyBA]
        exact soa_seqMemCpyBA_congr (by omega) (by omega) rfl hm1Eq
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
  cases hl : arr.toList with
  | nil => simp [hl] at h
  | cons a0 t0 =>
    cases t0 with
    | nil => simp [hl] at h
    | cons a1 t1 =>
      cases t1 with
      | nil =>
        simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, fun _ => rfl⟩
      | cons a2 t2 =>
        cases t2 with
        | nil =>
          simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, fun h => by cases h⟩
        | cons a3 t3 =>
          cases t3 with
          | nil =>
            simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, fun h => by cases h⟩
          | cons _ _ => simp [hl] at h

/-- Soundness of `validateMemSoaState` (`0` `@[extern]`). -/
public theorem validateMemSoaState_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {st : MemSoaSymState} {desc : MemSoaDesc}
    (hv : validateMemSoaState fn liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? st = some desc) :
    ValidMemSoaDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? st desc := by
  unfold validateMemSoaState at hv
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat) = true
  · simp [hpre] at hv
  simp only [Bool.eq_false_iff.mpr hpre, Bool.false_eq_true, ↓reduceIte] at hv
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre
  cases hunp : unpackSoaStreams? st.streams with
  | none => simp [hunp] at hv
  | some tup =>
    rcases tup with ⟨s0, s1, s2?, s3?⟩
    cases hdi : st.dstIdx? with
    | none => simp [hunp, hdi] at hv
    | some dstIdx =>
      simp only [hunp, hdi] at hv
      cases hnx : st.slots.getD sIdx.toNat .unk with
      | nextIdx si b32 =>
        simp only [hnx] at hv
        by_cases hsi : (si == sIdx) = true; rotate_left; · simp [hsi] at hv
        simp only [hsi, ↓reduceIte] at hv; cases beq_iff_eq.mp hsi
        cases hsd : (if dstIdx == sIdx then (some none : Option (Option Slot))
            else if st.slots.getD dstIdx.toNat .unk == .nextIdx dstIdx b32 &&
                dstIdx.toNat < fn.numSlots.toNat then
              some (some dstIdx)
            else none) with
        | none => rw [hsd] at hv; cases hv
        | some sDstIdx? =>
        rw [hsd] at hv; dsimp only at hv
        have hdstProp : sDstIdx?.getD sIdx = dstIdx ∧ (sDstIdx? = none ∨ ∃ sO,
            sDstIdx? = some sO ∧ sO ≠ sIdx ∧ sO.toNat < fn.numSlots.toNat ∧
            st.slots.getD sO.toNat .unk = .nextIdx sO b32) := by
          by_cases heqI : (dstIdx == sIdx) = true
          · simp only [heqI, ↓reduceIte, Option.some.injEq] at hsd; subst hsd
            exact ⟨(beq_iff_eq.mp heqI).symm, Or.inl rfl⟩
          simp only [Bool.eq_false_iff.mpr heqI, Bool.false_eq_true, ↓reduceIte] at hsd
          by_cases hcO : (st.slots.getD dstIdx.toNat .unk == .nextIdx dstIdx b32 &&
              dstIdx.toNat < fn.numSlots.toNat) = true
          · simp only [hcO, ↓reduceIte, Option.some.injEq] at hsd; subst hsd
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcO
            exact ⟨rfl, Or.inr ⟨dstIdx, rfl, fun h => heqI (beq_iff_eq.mpr h), hcO.2,
              soaBeq_nextIdx_eq hcO.1⟩⟩
          · simp only [Bool.eq_false_iff.mpr hcO, Bool.false_eq_true, ↓reduceIte] at hsd
            cases hsd
        obtain ⟨hcond, rfl⟩ := ite_some_eq_some hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hILt, hCmpB⟩, hLoads⟩, hHL⟩, hEL⟩, hWr⟩, hSl⟩,
          hLimI⟩, hStrI⟩, hAll⟩
        obtain ⟨hlistEq, hs3S2⟩ := unpackSoaStreams?_props hunp
        refine ⟨Nat.pos_of_ne_zero hpre.1, Nat.le_of_not_lt hpre.2, hlistEq, hs3S2,
          by dsimp only; rw [hdstProp.1]; exact hdi, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hILt, hnx, hdstProp.2, ?_, soaAllBelow_mp hLoads, hHL, hEL, hWr, hSl, hLimI, ?_, ?_⟩
        · intro hc hEq; subst hEq
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hCmpB
          exact ⟨hCmpB.1.1.2, hCmpB.1.1.1,
            fun sO hO => by dsimp only at hO; rw [hO] at hCmpB; exact bne_iff_ne.mp hCmpB.1.2,
            fun sL hL => by rw [hL] at hCmpB; exact bne_iff_ne.mp hCmpB.2⟩
        · intro s hsM
          dsimp only [MemSoaDesc.streamsList] at hsM
          rcases hStrI with ⟨⟨⟨hI0, hI1⟩, hI2⟩, hI3⟩
          cases s2? with
          | none =>
            rw [hs3S2 rfl] at hsM
            rcases List.mem_cons.mp hsM with rfl | hsM1
            · exact hI0
            · rcases List.mem_cons.mp hsM1 with rfl | hnil
              · exact hI1
              · cases hnil
          | some s2 =>
            cases s3? with
            | none =>
              rcases List.mem_cons.mp hsM with rfl | hsM1
              · exact hI0
              · rcases List.mem_cons.mp hsM1 with rfl | hsM2
                · exact hI1
                · rcases List.mem_cons.mp hsM2 with rfl | hnil
                  · exact hI2
                  · cases hnil
            | some s3 =>
              rcases List.mem_cons.mp hsM with rfl | hsM1
              · exact hI0
              · rcases List.mem_cons.mp hsM1 with rfl | hsM2
                · exact hI1
                · rcases List.mem_cons.mp hsM2 with rfl | hsM3
                  · exact hI2
                  · rcases List.mem_cons.mp hsM3 with rfl | hnil
                    · exact hI3
                    · cases hnil
        · intro v hvL
          have hP := soaAllBelow_mp hAll v hvL
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hP
          rcases hP with ((h1 | h2) | h3) | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · right; right; left
            cases hsd2 : sDstIdx? with
            | none => simp [hsd2] at h3
            | some sO => rw [hsd2] at h3; exact ⟨sO, rfl, beq_iff_eq.mp h3⟩
          · exact Or.inr (Or.inr (Or.inr h4))
      | _ => simp [hnx] at hv

end LeanQbe.T.FastInterp
