/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Mem

/-!
# FastInterp Flat `ByteArray` Frame (`LeanQbe.T.FastInterp.Frame`)

Concrete flat `ByteArray` register frame representation for FastInterp (`W0i` layout):
- All virtual slots `0 .. numSlots - 1` live contiguously in a single frame `ByteArray` (`8` bytes
  little-endian per slot via zero-branch `@[inline] ld8` / `st8`).
- `UInt16`-bounded byte offset `slotOff s = s.toUSize * 8` lets LLVM prove stores cannot alias the
  `lean_sarray_object` header, collapsing `8` RC checks to `1` per 64-bit write with `0` indirect
  register-bank branches.
- Single-allocation zero-frame fill `Frame.initRegs` (`regsZeros.extract 0 (numSlots * 8)` = one C
  `memcpy` for all `numSlots ≤ 256`, doubling `ByteArray.copySlice` fallback above `256`, proved
  `initRegs numSlots = zeroBytes (numSlots.toNat * 8)`).
- `Frame.slotGet` / `Frame.get`, `Frame.slotSet` / `Frame.set`, `Frame.initRegs` /
  `Frame.initSpill`, `Frame.readSlice`, `Frame.copySlice`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

namespace Frame

/-! ## 1. Slot Bounds Predicates & `USize` Offset Arithmetic -/

/-- Bounds invariant for accessing slot `s` in flat frame buffer `hi`. -/
@[expose] public def SlotOk (hi : ByteArray) (s : Slot) : Prop :=
  s.toNat * 8 + 7 < hi.size

/-- Bounds invariant for a contiguous slice `[base, base + count)` in flat frame buffer `hi`. -/
@[expose] public def SliceOk (hi : ByteArray) (base count : UInt16) : Prop :=
  base.toNat + count.toNat ≤ 65536 ∧
    ∀ i : Nat, i < count.toNat → (base.toNat + i) * 8 + 7 < hi.size

/-- Byte offset in `hi` for slot `s` (`8` bytes per 64-bit slot). -/
@[expose, inline] public def slotOff (s : UInt16) : USize :=
  s.toUSize * 8

private theorem lt_usize_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ System.Platform.numBits :=
  Nat.lt_of_lt_of_le h USize.le_size

public theorem slotOff_toNat (s : UInt16) :
    (slotOff s).toNat = s.toNat * 8 := by
  have hs_lt : s.toNat < 65536 := s.toBitVec.isLt
  have hsz_8 : 8 < 2 ^ System.Platform.numBits := lt_usize_of_lt32 (by decide)
  have hsz_mul : s.toNat * 8 < 2 ^ System.Platform.numBits :=
    lt_usize_of_lt32 (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hs_lt (by decide))
      (by decide))
  unfold slotOff
  rw [USize.toNat_mul, UInt16.toNat_toUSize, USize.toNat_ofNat,
    Nat.mod_eq_of_lt hsz_8, Nat.mod_eq_of_lt hsz_mul]

/-! ## 2. Inline Flat Frame Read / Write (`slotGet` / `slotSet`) -/

/-- Read slot `s` from flat frame `hi` (`8` bytes LE, zero runtime bounds checks). -/
@[expose, always_inline] public def slotGet (hi : ByteArray) (s : Slot)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) : UInt64 :=
  have hoff : (slotOff s).toNat + 7 < hi.size := by rw [slotOff_toNat]; exact h
  ld8 hi (slotOff s) hoff hsz

/-- Write slot `s` in flat frame `hi` (`8` bytes LE, zero runtime bounds checks, 1 RC check). -/
@[expose, always_inline] public def slotSet (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) : ByteArray :=
  have hoff : (slotOff s).toNat + 7 < hi.size := by rw [slotOff_toNat]; exact h
  st8 hi (slotOff s) v hoff hsz

/-- Read slot `s` from flat frame `hi` (alias for `slotGet`). -/
public abbrev get := slotGet

/-- Write slot `s` in flat frame `hi` (alias for `slotSet`). -/
public abbrev set := slotSet

public theorem slotSet_size (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) :
    (slotSet hi s v h hsz).size = hi.size := by
  unfold slotSet st8
  exact ByteArray.size_usetUInt64LE hi (slotOff s) v _

public theorem set_size (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) :
    (set hi s v h hsz).size = hi.size :=
  slotSet_size hi s v h hsz

/-! ## 3. Single-Allocation Zero-Frame Initialization (`regsZeros`, `initRegs`) -/

@[expose] public def regsZeros64 : ByteArray :=
  ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private theorem regsZeros64_size : regsZeros64.size = 64 := rfl

private theorem regsZeros64_zero : ∀ i (h : i < regsZeros64.size), regsZeros64[i] = 0 := by
  have heq : regsZeros64.data = Array.replicate 64 0 := rfl
  intro i hi
  show regsZeros64.data[i] = 0
  simp only [heq, Array.getElem_replicate]

private theorem copySlice_self_size (acc : ByteArray) (len : Nat) (hlen : len ≤ acc.size) :
    (acc.copySlice 0 acc acc.size len false).size = acc.size + len := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
  change min acc.size acc.size - 0 + (min (0 + len) acc.size - 0) +
    (min acc.size acc.size - (acc.size + min len (acc.size - 0))) = acc.size + len
  rw [Nat.min_self, Nat.sub_zero, Nat.zero_add, Nat.min_eq_left hlen, Nat.sub_zero,
    Nat.sub_eq_zero_of_le (Nat.le_add_right acc.size _), Nat.add_zero]

private theorem copySlice_self_zero (acc : ByteArray) (len : Nat) (hlen : len ≤ acc.size)
    (hz : ∀ j (hj : j < acc.size), acc[j] = 0) :
    ∀ i (hi : i < (acc.copySlice 0 acc acc.size len false).size),
      (acc.copySlice 0 acc acc.size len false)[i] = 0 := by
  intro i hi
  have heq : acc.copySlice 0 acc acc.size len false =
      acc ++ acc.extract 0 len ++
        acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size := by
    simpa [ByteArray.extract_zero_size, Nat.zero_add] using
      (ByteArray.copySlice_eq_append (src := acc) (srcOff := 0) (dest := acc)
        (destOff := acc.size) (len := len) (exact := false))
  have hsz3 : (acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size).size = 0 := by
    rw [ByteArray.size_extract]
    change min acc.size acc.size - (acc.size + min len (acc.size - 0)) = 0
    rw [Nat.min_self]
    exact Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)
  have hsz12 : (acc ++ acc.extract 0 len).size = acc.size + len := by
    rw [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left hlen, Nat.sub_zero]
  have hi' : i < (acc ++ acc.extract 0 len ++
      acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size).size := by
    rwa [← heq]
  have hi12 : i < (acc ++ acc.extract 0 len).size := by
    rw [ByteArray.size_append, hsz3, Nat.add_zero] at hi'; exact hi'
  simp only [heq]
  rw [ByteArray.getElem_append_left hi12]
  by_cases hi1 : i < acc.size
  · rw [ByteArray.getElem_append_left hi1]
    exact hz i hi1
  · have hge : acc.size ≤ i := Nat.le_of_not_lt hi1
    rw [ByteArray.getElem_append_right hge, ByteArray.getElem_extract]
    have hi12' : i < acc.size + len := hsz12 ▸ hi12
    have hltLen : i - acc.size < len :=
      Nat.sub_lt_left_of_lt_add hge (Nat.add_comm acc.size len ▸ hi12')
    have hidx : 0 + (i - acc.size) < acc.size := by
      rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hltLen hlen
    exact hz _ hidx

@[expose] public def doubleZeros (a : ByteArray) : ByteArray :=
  a.copySlice 0 a a.size a.size false

private theorem doubleZeros_spec {a : ByteArray} {k : Nat}
    (hs : a.size = k) (hz : ∀ i (hi : i < a.size), a[i] = 0) :
    (doubleZeros a).size = 2 * k ∧
    ∀ i (hi : i < (doubleZeros a).size), (doubleZeros a)[i] = 0 := by
  unfold doubleZeros
  refine ⟨?_, copySlice_self_zero a a.size (Nat.le_refl _) hz⟩
  rw [copySlice_self_size a a.size (Nat.le_refl _), hs, Nat.two_mul]

/-- Pre-allocated 2048-byte (`256`-slot) constant zero `ByteArray` covering 100% of Kissat
functions in a single C `memcpy` (`regsZeros.extract 0 n`). -/
@[expose] public def regsZeros : ByteArray :=
  doubleZeros (doubleZeros (doubleZeros (doubleZeros (doubleZeros regsZeros64))))

private theorem regsZeros_spec :
    regsZeros.size = 2048 ∧ ∀ i (hi : i < regsZeros.size), regsZeros[i] = 0 := by
  unfold regsZeros
  have h1 := doubleZeros_spec regsZeros64_size regsZeros64_zero
  have h2 := doubleZeros_spec h1.1 h1.2
  have h3 := doubleZeros_spec h2.1 h2.2
  have h4 := doubleZeros_spec h3.1 h3.2
  exact doubleZeros_spec h4.1 h4.2

public theorem regsZeros_size : regsZeros.size = 2048 := regsZeros_spec.1

public theorem regsZeros_zero : ∀ i (hi : i < regsZeros.size), regsZeros[i] = 0 :=
  regsZeros_spec.2

private theorem double_pos {a : Nat} (h : 0 < a) : 0 < a + a :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right a a)

private theorem sub_double_lt {n a : Nat} (hpos : 0 < a) (h2 : 2 * a ≤ n) :
    n - (a + a) < n - a := by
  rw [← Nat.two_mul]
  have hlt : a < 2 * a := by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hpos
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt h2) hlt

/-- Doubling `ByteArray.copySlice` zero-buffer fallback for frames exceeding `2048` bytes. -/
public def regsZerosLoop (n : Nat) (acc : ByteArray) (hpos : 0 < acc.size) :
    ByteArray :=
  if _h2 : 2 * acc.size ≤ n then
    let acc' := acc.copySlice 0 acc acc.size acc.size false
    have hpos' : 0 < acc'.size :=
      (copySlice_self_size acc acc.size (Nat.le_refl _)).symm ▸ double_pos hpos
    regsZerosLoop n acc' hpos'
  else if acc.size < n then
    acc.copySlice 0 acc acc.size (n - acc.size) false
  else
    acc
termination_by n - acc.size
decreasing_by
  rw [copySlice_self_size acc acc.size (Nat.le_refl _)]
  exact sub_double_lt hpos _h2

private theorem regsZerosLoop_spec (n : Nat) (acc : ByteArray) (hpos : 0 < acc.size)
    (hle : acc.size ≤ n) (hz : ∀ j (hj : j < acc.size), acc[j] = 0) :
    (regsZerosLoop n acc hpos).size = n ∧
    ∀ i (hi : i < (regsZerosLoop n acc hpos).size), (regsZerosLoop n acc hpos)[i] = 0 := by
  fun_induction regsZerosLoop n acc hpos with
  | case1 acc hpos h2 acc' hpos' ih =>
    have hle' : acc'.size ≤ n := by
      dsimp only [acc']
      rw [copySlice_self_size acc acc.size (Nat.le_refl _), ← Nat.two_mul]
      exact h2
    exact ih hle' (copySlice_self_zero acc acc.size (Nat.le_refl _) hz)
  | case2 acc hpos h2 _hlt =>
    have hlen : n - acc.size ≤ acc.size := by
      have hgt : n < acc.size + acc.size := Nat.two_mul acc.size ▸ Nat.lt_of_not_ge h2
      exact Nat.le_of_lt (Nat.sub_lt_left_of_lt_add hle hgt)
    refine ⟨?_, copySlice_self_zero acc (n - acc.size) hlen hz⟩
    rw [copySlice_self_size acc (n - acc.size) hlen, Nat.add_sub_of_le hle]
  | case3 acc hpos _h2 hlt =>
    exact ⟨Nat.le_antisymm hle (Nat.le_of_not_lt hlt), fun i hi => hz i hi⟩

private theorem u16_shl3_toNat (n : UInt16) : (n.toUInt32 <<< 3).toNat = n.toNat * 8 := by
  have hlt : n.toNat < 65536 := n.toBitVec.isLt
  have hmod : (3 : UInt32).toNat % 32 = 3 := rfl
  rw [UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32, hmod, Nat.shiftLeft_eq]
  change n.toNat * 8 % 2 ^ 32 = n.toNat * 8
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by decide))
    (by decide))

/-- Allocate a zero-initialized flat frame `ByteArray` for `numSlots` 64-bit slots
(`numSlots * 8` bytes; single C `memcpy` via `regsZeros.extract` for `numSlots ≤ 256`). -/
@[noinline] public def initRegs (numSlots : UInt16) : ByteArray :=
  if numSlots == 0 then ByteArray.empty
  else
    let nBytes := (numSlots.toUInt32 <<< 3).toNat
    if numSlots ≤ 256 then regsZeros.extract 0 nBytes
    else regsZerosLoop nBytes regsZeros (regsZeros_size.symm ▸ (by decide : 0 < 2048))

/-- Backward-compatible alias for `initRegs`. -/
public abbrev initSpill := initRegs

public theorem initRegs_eq_zeroBytes (numSlots : UInt16) :
    initRegs numSlots = zeroBytes (numSlots.toNat * 8) := by
  have hzb_sz : (zeroBytes (numSlots.toNat * 8)).size = numSlots.toNat * 8 := by
    simp [zeroBytes, ByteArray.size]
  have hnb : (numSlots.toUInt32 <<< 3).toNat = numSlots.toNat * 8 := u16_shl3_toNat numSlots
  have hrzPos : 0 < regsZeros.size := regsZeros_size.symm ▸ (by decide : 0 < 2048)
  apply ByteArray.ext_getElem
  · rw [hzb_sz]
    unfold initRegs
    split
    · next h0 =>
      have heq : numSlots = 0 := beq_iff_eq.mp h0
      subst heq; rfl
    · dsimp only
      rw [hnb]
      split
      · next hle =>
        have h2048 : numSlots.toNat * 8 ≤ 2048 := Nat.mul_le_mul_right 8 hle
        rw [ByteArray.size_extract, regsZeros_size, Nat.min_eq_left h2048, Nat.sub_zero]
      · next hgt =>
        have h2048 : regsZeros.size ≤ numSlots.toNat * 8 :=
          regsZeros_size ▸ Nat.mul_le_mul_right 8 (Nat.le_of_not_ge hgt)
        exact (regsZerosLoop_spec (numSlots.toNat * 8) regsZeros hrzPos h2048 regsZeros_zero).1
  · intro i hi hi'
    have hzero : (zeroBytes (numSlots.toNat * 8))[i] = 0 := Array.getElem_replicate ..
    rw [hzero]
    unfold initRegs at hi ⊢
    by_cases hn0 : numSlots = 0
    · subst hn0; exact absurd hi (Nat.not_lt_zero _)
    · have hbeq : (numSlots == 0) = false := beq_false_of_ne hn0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hnb] at hi ⊢
      by_cases hle : numSlots ≤ 256
      · simp only [hle, ↓reduceIte] at hi ⊢
        rw [ByteArray.getElem_extract]
        have h2048 : numSlots.toNat * 8 ≤ regsZeros.size :=
          regsZeros_size.symm ▸ Nat.mul_le_mul_right 8 hle
        have hilt : i < numSlots.toNat * 8 := by
          rw [ByteArray.size_extract, Nat.min_eq_left h2048, Nat.sub_zero] at hi; exact hi
        have hidx : 0 + i < regsZeros.size := by
          rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hilt h2048
        exact regsZeros_zero _ hidx
      · simp only [hle, ↓reduceIte] at hi ⊢
        have h2048 : regsZeros.size ≤ numSlots.toNat * 8 :=
          regsZeros_size ▸ Nat.mul_le_mul_right 8 (Nat.le_of_not_ge hle)
        exact (regsZerosLoop_spec (numSlots.toNat * 8) regsZeros hrzPos h2048 regsZeros_zero).2 i hi

public theorem initRegs_size (numSlots : UInt16) :
    (initRegs numSlots).size = numSlots.toNat * 8 := by
  rw [initRegs_eq_zeroBytes]
  simp [zeroBytes, ByteArray.size]

public theorem initRegs_lt_usize (numSlots : UInt16) :
    (initRegs numSlots).size < USize.size := by
  rw [initRegs_size]
  exact lt_usize_of_lt32
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right numSlots.toBitVec.isLt (by decide))
      (by decide))

public theorem initSpill_size (numSlots : UInt16) :
    (initSpill numSlots).size = numSlots.toNat * 8 :=
  initRegs_size numSlots

public theorem initSpill_lt_usize (numSlots : UInt16) :
    (initSpill numSlots).size < USize.size :=
  initRegs_lt_usize numSlots

/-! ## 4. Slice Operations for `call` / `ret` -/

public theorem u16_add_toNat {a b : UInt16} (h : a.toNat + b.toNat < 65536) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt16.toNat_add, Nat.mod_eq_of_lt h]

public theorem u16_sub_one_toNat {a : UInt16} (h : a ≠ 0) :
    (a - 1).toNat = a.toNat - 1 := by
  have hne0 : a.toNat ≠ 0 := fun hz =>
    h (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
  have hpos : 1 ≤ a.toNat := Nat.pos_of_ne_zero hne0
  have h1 : (1 : UInt16).toNat = 1 := rfl
  rw [UInt16.toNat_sub_of_le a 1 (by simpa [UInt16.le_iff_toNat_le, h1] using hpos), h1]

public theorem u16_pos_of_bne0 {rem : UInt16} (hrem : ¬ (rem == 0) = true) :
    0 < rem.toNat :=
  Nat.pos_of_ne_zero fun h0 => hrem (beq_iff_eq.mpr (UInt16.toNat.inj h0))

public theorem u16_ne_of_bne0 {rem : UInt16} (hrem : ¬ (rem == 0) = true) : rem ≠ 0 :=
  fun h => hrem (beq_iff_eq.mpr h)

public theorem u16_i_lt_of_hir {i rem count : UInt16}
    (hir : i.toNat + rem.toNat = count.toNat) (hpos : 0 < rem.toNat) :
    i.toNat < count.toNat :=
  hir ▸ Nat.lt_add_of_pos_right hpos

public theorem slice_slotOk_at {hi : ByteArray} {base count i : UInt16}
    (h : SliceOk hi base count) (hlt : i.toNat < count.toNat) :
    SlotOk hi (base + i) := by
  have hsum : base.toNat + i.toNat < 65536 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) h.1
  unfold SlotOk
  rw [u16_add_toNat hsum]
  exact h.2 i.toNat hlt

public theorem u16_step_hir {i rem count : UInt16}
    (hir : i.toNat + rem.toNat = count.toNat) (hrem : ¬ (rem == 0) = true) :
    (i + 1).toNat + (rem - 1).toNat = count.toNat := by
  have hne := u16_ne_of_bne0 hrem
  have hpos := u16_pos_of_bne0 hrem
  have hlt := u16_i_lt_of_hir hir hpos
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    u16_add_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) count.toBitVec.isLt)
  rw [hi1, u16_sub_one_toNat hne, Nat.add_assoc, Nat.add_comm 1 (rem.toNat - 1),
    Nat.sub_add_cancel hpos, hir]

private theorem u16_sub_one_lt {rem : UInt16} (hrem : ¬ (rem == 0) = true) :
    (rem - 1).toNat < rem.toNat := by
  rw [u16_sub_one_toNat (u16_ne_of_bne0 hrem)]
  exact Nat.sub_lt (u16_pos_of_bne0 hrem) (by decide)

public theorem sliceOk_of_size_eq {hi hi' : ByteArray} {base count : UInt16}
    (h : SliceOk hi base count) (hsz : hi'.size = hi.size) : SliceOk hi' base count :=
  ⟨h.1, fun j hj => hsz.symm ▸ h.2 j hj⟩

@[expose] public def readSliceAux (hi : ByteArray) (base count i rem : UInt16)
    (h : SliceOk hi base count) (hsz : hi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) : List UInt64 :=
  if hrem : rem == 0 then []
  else
    let v := slotGet hi (base + i) (slice_slotOk_at h (u16_i_lt_of_hir hir (u16_pos_of_bne0 hrem)))
      hsz
    v :: readSliceAux hi base count (i + 1) (rem - 1) h hsz (u16_step_hir hir hrem)
termination_by rem.toNat
decreasing_by exact u16_sub_one_lt hrem

/-- Read `count` consecutive slots starting at `base` into a `List UInt64`. -/
@[expose, noinline] public def readSlice (hi : ByteArray) (base count : UInt16)
    (h : SliceOk hi base count) (hsz : hi.size < USize.size) : List UInt64 :=
  readSliceAux hi base count 0 count h hsz (Nat.zero_add count.toNat)

@[expose] public def copySliceAux (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) : ByteArray :=
  if hrem : rem == 0 then dstHi
  else
    have hlt := u16_i_lt_of_hir hir (u16_pos_of_bne0 hrem)
    have hdSlot := slice_slotOk_at hdst hlt
    let v := slotGet srcHi (srcBase + i) (slice_slotOk_at hsrc hlt) hsrcSz
    let dstHi' := slotSet dstHi (dstBase + i) v hdSlot hdstSz
    have hszEq : dstHi'.size = dstHi.size := slotSet_size dstHi (dstBase + i) v hdSlot hdstSz
    copySliceAux srcHi srcBase dstHi' dstBase count (i + 1) (rem - 1)
      hsrc (sliceOk_of_size_eq hdst hszEq) hsrcSz (hszEq.symm ▸ hdstSz) (u16_step_hir hir hrem)
termination_by rem.toNat
decreasing_by exact u16_sub_one_lt hrem

/-- Copy `count` consecutive slots from `srcHi[srcBase..)` to `dstHi[dstBase..)`. -/
@[expose, noinline] public def copySlice (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  copySliceAux srcHi srcBase dstHi dstBase count 0 count hsrc hdst hsrcSz hdstSz
    (Nat.zero_add count.toNat)

private theorem copySliceAux_size_nat :
    ∀ (n : Nat) (srcHi : ByteArray) (srcBase : UInt16)
      (dstHi : ByteArray) (dstBase count i rem : UInt16)
      (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
      (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
      (hir : i.toNat + rem.toNat = count.toNat),
      rem.toNat = n →
      (copySliceAux srcHi srcBase dstHi dstBase count i rem
        hsrc hdst hsrcSz hdstSz hir).size = dstHi.size
  | 0, srcHi, srcBase, dstHi, dstBase, count, i, rem, hsrc, hdst, hsrcSz, hdstSz, hir, hn => by
    have hr0 : rem = 0 := UInt16.toNat.inj hn
    subst hr0
    rw [copySliceAux]
    simp only [beq_self_eq_true, ↓reduceDIte]
  | k + 1, srcHi, srcBase, dstHi, dstBase, count, i, rem, hsrc, hdst, hsrcSz, hdstSz, hir, hn => by
    have hne : rem ≠ 0 := fun h => by rw [h] at hn; cases hn
    have hbeq : (rem == 0) = false := beq_false_of_ne hne
    rw [copySliceAux]
    simp only [hbeq, Bool.false_eq_true, ↓reduceDIte]
    have hrem1 : (rem - 1).toNat = k := by rw [u16_sub_one_toNat hne, hn]; rfl
    exact (copySliceAux_size_nat k srcHi srcBase _ dstBase count (i + 1) (rem - 1)
      hsrc _ hsrcSz _ _ hrem1).trans (slotSet_size ..)

public theorem copySlice_size (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) :
    (copySlice srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz).size = dstHi.size := by
  unfold copySlice
  exact copySliceAux_size_nat count.toNat srcHi srcBase dstHi dstBase count 0 count
    hsrc hdst hsrcSz hdstSz (Nat.zero_add count.toNat) rfl

/-! ## 5. Fixed-Arity `call` / `ret` Copy Specialization (`0..4` / `0..1`) -/

public theorem slice_slotOk {hi : ByteArray} {base count : UInt16}
    (h : SliceOk hi base count) {k : UInt16} (hk : k.toNat < count.toNat) :
    SlotOk hi (base + k) :=
  slice_slotOk_at h hk

@[inline] public def copyAt (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count k : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hk : k.toNat < count.toNat) : ByteArray :=
  slotSet dstHi (dstBase + k)
    (slotGet srcHi (srcBase + k) (slice_slotOk hsrc hk) hsrcSz)
    (slice_slotOk hdst hk) hdstSz

public theorem copyAt_sliceOk {srcHi : ByteArray} {srcBase : UInt16}
    {dstHi : ByteArray} {dstBase count k : UInt16}
    {hsrc : SliceOk srcHi srcBase count} {hdst : SliceOk dstHi dstBase count}
    {hsrcSz : srcHi.size < USize.size} {hdstSz : dstHi.size < USize.size}
    {hk : k.toNat < count.toNat} :
    SliceOk (copyAt srcHi srcBase dstHi dstBase count k hsrc hdst hsrcSz hdstSz hk)
      dstBase count :=
  sliceOk_of_size_eq hdst (by unfold copyAt; exact slotSet_size ..)

public theorem copyAt_lt_usize {srcHi : ByteArray} {srcBase : UInt16}
    {dstHi : ByteArray} {dstBase count k : UInt16}
    {hsrc : SliceOk srcHi srcBase count} {hdst : SliceOk dstHi dstBase count}
    {hsrcSz : srcHi.size < USize.size} {hdstSz : dstHi.size < USize.size}
    {hk : k.toNat < count.toNat} :
    (copyAt srcHi srcBase dstHi dstBase count k hsrc hdst hsrcSz hdstSz hk).size <
      USize.size := by
  unfold copyAt
  rw [slotSet_size]
  exact hdstSz

private theorem mul8_add_lt_usize {a b : Nat} (h : a + b < 65536) :
    a * 8 + b * 8 < 2 ^ System.Platform.numBits := by
  rw [← Nat.add_mul]
  exact lt_usize_of_lt32 (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by decide))
    (by decide))

public theorem slotOff_add_eq {base k : UInt16} (hsum : base.toNat + k.toNat < 65536) :
    slotOff (base + k) = slotOff base + slotOff k := by
  apply USize.toNat.inj
  rw [slotOff_toNat, u16_add_toNat hsum, USize.toNat_add, slotOff_toNat, slotOff_toNat,
    Nat.mod_eq_of_lt (mul8_add_lt_usize hsum), Nat.add_mul]

public theorem slotOff_add_mul8 {base : UInt16} {k : Nat} (hsum : base.toNat + k < 65536) :
    (slotOff base + USize.ofNat (k * 8)).toNat = (base.toNat + k) * 8 := by
  have hk_lt : k < 65536 := Nat.lt_of_le_of_lt (Nat.le_add_left k base.toNat) hsum
  have hk8_lt : k * 8 < 2 ^ System.Platform.numBits :=
    lt_usize_of_lt32 (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk_lt (by decide))
      (by decide))
  have hk8 : (USize.ofNat (k * 8)).toNat = k * 8 := by
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hk8_lt]
  rw [USize.toNat_add, slotOff_toNat, hk8, Nat.mod_eq_of_lt (mul8_add_lt_usize hsum), Nat.add_mul]

public theorem copyAt_eq_st8_ld8 {srcHi : ByteArray} {srcBase : UInt16}
    {dstHi : ByteArray} {dstBase count k : UInt16}
    {hsrc : SliceOk srcHi srcBase count} {hdst : SliceOk dstHi dstBase count}
    {hsrcSz : srcHi.size < USize.size} {hdstSz : dstHi.size < USize.size}
    {hk : k.toNat < count.toNat} {sOff dOff : USize}
    (hsOff : sOff = slotOff (srcBase + k)) (hdOff : dOff = slotOff (dstBase + k))
    (hs : sOff.toNat + 7 < srcHi.size) (hd : dOff.toNat + 7 < dstHi.size) :
    st8 dstHi dOff (ld8 srcHi sOff hs hsrcSz) hd hdstSz =
      copyAt srcHi srcBase dstHi dstBase count k hsrc hdst hsrcSz hdstSz hk := by
  unfold copyAt slotSet slotGet; subst hsOff; subst hdOff; rfl

@[expose, always_inline] public def copyWordU (srcHi : ByteArray) (sOff : USize)
    (dstHi : ByteArray) (dOff : USize)
    (hs : sOff.toNat + 7 < srcHi.size) (hd : dOff.toNat + 7 < dstHi.size)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  st8 dstHi dOff (ld8 srcHi sOff hs hsrcSz) hd hdstSz

public theorem copyWordU_size {srcHi : ByteArray} {sOff : USize}
    {dstHi : ByteArray} {dOff : USize}
    {hs : sOff.toNat + 7 < srcHi.size} {hd : dOff.toNat + 7 < dstHi.size}
    {hsrcSz : srcHi.size < USize.size} {hdstSz : dstHi.size < USize.size} :
    (copyWordU srcHi sOff dstHi dOff hs hd hsrcSz hdstSz).size = dstHi.size := by
  unfold copyWordU st8
  exact ByteArray.size_usetUInt64LE ..

public theorem copyWordU_lt_usize {srcHi : ByteArray} {sOff : USize}
    {dstHi : ByteArray} {dOff : USize}
    {hs : sOff.toNat + 7 < srcHi.size} {hd : dOff.toNat + 7 < dstHi.size}
    {hsrcSz : srcHi.size < USize.size} {hdstSz : dstHi.size < USize.size} :
    (copyWordU srcHi sOff dstHi dOff hs hd hsrcSz hdstSz).size < USize.size := by
  rw [copyWordU_size]; exact hdstSz

public theorem copyWordU_sliceOk {srcHi : ByteArray} {sOff : USize}
    {dstHi : ByteArray} {dOff : USize} {dstBase count : UInt16}
    {hs : sOff.toNat + 7 < srcHi.size} {hd : dOff.toNat + 7 < dstHi.size}
    {hsrcSz : srcHi.size < USize.size} {hdstSz : dstHi.size < USize.size}
    (hdst : SliceOk dstHi dstBase count) :
    SliceOk (copyWordU srcHi sOff dstHi dOff hs hd hsrcSz hdstSz) dstBase count :=
  sliceOk_of_size_eq hdst copyWordU_size

public theorem usize_add8_toNat {off sz : Nat} {u : USize}
    (hu : u.toNat = off) (hsz : sz < USize.size) (hbound : off + 8 ≤ sz) :
    (u + 8).toNat = off + 8 := by
  have h8 : (8 : USize).toNat = 8 := by
    change (USize.ofNat 8).toNat = 8
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (lt_usize_of_lt32 (by decide))]
  rw [USize.toNat_add, hu, h8, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbound hsz)]

public theorem usize_sub1_toNat {u : USize} (hne : u ≠ 0) :
    (u - 1).toNat = u.toNat - 1 := by
  have h1 : (1 : USize).toNat = 1 := by
    change (USize.ofNat 1).toNat = 1
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (lt_usize_of_lt32 (by decide))]
  have hpos : 0 < u.toNat := Nat.pos_of_ne_zero fun h0 => hne (USize.toNat.inj h0)
  have hle : (1 : USize) ≤ u := by rw [USize.le_iff_toNat_le, h1]; exact hpos
  rw [USize.toNat_sub_of_le u 1 hle, h1]

private theorem usize_ne_of_bne0 {u : USize} (h : ¬ (u == 0) = true) : u ≠ 0 :=
  fun heq => h (beq_iff_eq.mpr heq)

private theorem usize_pos_of_bne0 {u : USize} (h : ¬ (u == 0) = true) : 0 < u.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (beq_iff_eq.mpr (USize.toNat.inj h0))

private theorem usize_sub1_lt {u : USize} (h : ¬ (u == 0) = true) : (u - 1).toNat < u.toNat := by
  rw [usize_sub1_toNat (usize_ne_of_bne0 h)]
  exact Nat.sub_lt (usize_pos_of_bne0 h) (by decide)

private theorem off_step_bound {off rem : USize} {sz sz' : Nat}
    (hrem : ¬ (rem == 0) = true)
    (hsz : sz < USize.size) (hsz' : sz' = sz)
    (h : ∀ j : Nat, j < rem.toNat → off.toNat + j * 8 + 7 < sz) :
    ∀ j : Nat, j < (rem - 1).toNat → (off + 8).toNat + j * 8 + 7 < sz' := by
  have hpos := usize_pos_of_bne0 hrem
  have h0 : off.toNat + 7 < sz := by simpa using h 0 hpos
  have h8 : (off + 8).toNat = off.toNat + 8 := usize_add8_toNat rfl hsz (Nat.succ_le_of_lt h0)
  intro j hj
  rw [usize_sub1_toNat (usize_ne_of_bne0 hrem)] at hj
  have hj1 : j + 1 < rem.toNat := Nat.add_lt_of_lt_sub hj
  rw [h8, hsz', Nat.add_assoc off.toNat 8 (j * 8), Nat.add_comm 8 (j * 8), ← Nat.succ_mul]
  exact h (j + 1) hj1

/-- `USize`-offset loop copying `rem` consecutive 8-byte slots from `srcHi[sOff..)` to
`dstHi[dOff..)` (`0` per-iteration `UInt16` widening or `<<< 3` shifts). -/
public def copySliceUAux (srcHi dstHi : ByteArray) (sOff dOff rem : USize)
    (hs : ∀ j : Nat, j < rem.toNat → sOff.toNat + j * 8 + 7 < srcHi.size)
    (hd : ∀ j : Nat, j < rem.toNat → dOff.toNat + j * 8 + 7 < dstHi.size)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  if hrem : rem == 0 then dstHi
  else
    have hpos := usize_pos_of_bne0 hrem
    have hs0 : sOff.toNat + 7 < srcHi.size := Nat.add_zero sOff.toNat ▸ hs 0 hpos
    have hd0 : dOff.toNat + 7 < dstHi.size := Nat.add_zero dOff.toNat ▸ hd 0 hpos
    let dstHi' := copyWordU srcHi sOff dstHi dOff hs0 hd0 hsrcSz hdstSz
    have hsz' : dstHi'.size = dstHi.size := copyWordU_size
    copySliceUAux srcHi dstHi' (sOff + 8) (dOff + 8) (rem - 1)
      (off_step_bound hrem hsrcSz rfl hs)
      (off_step_bound hrem hdstSz hsz' hd)
      hsrcSz (hsz' ▸ hdstSz)
termination_by rem.toNat
decreasing_by exact usize_sub1_lt hrem

private theorem slice_to_usize_bound {hi : ByteArray} {base count : UInt16}
    (h : SliceOk hi base count) :
    ∀ j : Nat, j < count.toUSize.toNat → (slotOff base).toNat + j * 8 + 7 < hi.size := by
  intro j hj
  rw [UInt16.toNat_toUSize] at hj
  rw [slotOff_toNat, ← Nat.add_mul]
  exact h.2 j hj

/-- Fast `USize`-offset slice copy (fallback for `count > 6` on `call` or `count > 2` on `ret`). -/
@[noinline] public def copySliceU (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  copySliceUAux srcHi dstHi (slotOff srcBase) (slotOff dstBase) count.toUSize
    (slice_to_usize_bound hsrc) (slice_to_usize_bound hdst) hsrcSz hdstSz

private theorem copySliceUAux_congr {srcHi d1 d2 : ByteArray} {sOff dOff r1 r2 : USize}
    (hdEq : d1 = d2) (hrEq : r1 = r2)
    (hs1 : ∀ j, j < r1.toNat → sOff.toNat + j * 8 + 7 < srcHi.size)
    (hs2 : ∀ j, j < r2.toNat → sOff.toNat + j * 8 + 7 < srcHi.size)
    (hd1 : ∀ j, j < r1.toNat → dOff.toNat + j * 8 + 7 < d1.size)
    (hd2 : ∀ j, j < r2.toNat → dOff.toNat + j * 8 + 7 < d2.size)
    (hsrcSz : srcHi.size < USize.size) (hz1 : d1.size < USize.size) (hz2 : d2.size < USize.size) :
    copySliceUAux srcHi d1 sOff dOff r1 hs1 hd1 hsrcSz hz1 =
    copySliceUAux srcHi d2 sOff dOff r2 hs2 hd2 hsrcSz hz2 := by
  subst hdEq; subst hrEq; rfl

private theorem copySliceUAux_eq_copySliceAux_nat :
    ∀ (n : Nat) (srcHi : ByteArray) (srcBase : UInt16)
      (dstHi : ByteArray) (dstBase count i rem : UInt16)
      (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
      (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
      (hir : i.toNat + rem.toNat = count.toNat)
      (sOff dOff : USize),
      sOff.toNat = (srcBase.toNat + i.toNat) * 8 →
      dOff.toNat = (dstBase.toNat + i.toNat) * 8 →
      ∀ (hs : ∀ j : Nat, j < rem.toUSize.toNat → sOff.toNat + j * 8 + 7 < srcHi.size)
        (hd : ∀ j : Nat, j < rem.toUSize.toNat → dOff.toNat + j * 8 + 7 < dstHi.size),
      rem.toNat = n →
      copySliceUAux srcHi dstHi sOff dOff rem.toUSize hs hd hsrcSz hdstSz =
        copySliceAux srcHi srcBase dstHi dstBase count i rem hsrc hdst hsrcSz hdstSz hir
  | 0, srcHi, srcBase, dstHi, dstBase, count, i, rem, hsrc, hdst, hsrcSz, hdstSz, hir,
      sOff, dOff, _, _, hs, hd, hn => by
    have hr0 : rem = 0 := UInt16.toNat.inj hn
    subst hr0
    rw [copySliceUAux, copySliceAux]
    have h0u : ((0 : UInt16).toUSize == 0) = true := by decide
    simp only [beq_self_eq_true, h0u, ↓reduceDIte]
  | k + 1, srcHi, srcBase, dstHi, dstBase, count, i, rem, hsrc, hdst, hsrcSz, hdstSz, hir,
      sOff, dOff, hsOff, hdOff, hs, hd, hn => by
    have h0 : rem ≠ 0 := fun h => by rw [h] at hn; cases hn
    have hb : (rem == 0) = false := beq_false_of_ne h0
    have hneU : rem.toUSize ≠ 0 := fun h => h0 (UInt16.toNat.inj (by
      have := congrArg USize.toNat h; simpa [UInt16.toNat_toUSize] using this))
    have hbU : (rem.toUSize == 0) = false := beq_false_of_ne hneU
    have hpos : 0 < rem.toNat := hn ▸ Nat.zero_lt_succ k
    have hposU : 0 < rem.toUSize.toNat := UInt16.toNat_toUSize rem ▸ hpos
    have hlt : i.toNat < count.toNat := u16_i_lt_of_hir hir hpos
    have hsumS : srcBase.toNat + i.toNat < 65536 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hsrc.1
    have hsumD : dstBase.toNat + i.toNat < 65536 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hdst.1
    have hsOffEq : sOff = slotOff (srcBase + i) :=
      USize.toNat.inj (by rw [hsOff, slotOff_toNat, u16_add_toNat hsumS])
    have hdOffEq : dOff = slotOff (dstBase + i) :=
      USize.toNat.inj (by rw [hdOff, slotOff_toNat, u16_add_toNat hsumD])
    have hs0 : sOff.toNat + 7 < srcHi.size := Nat.add_zero sOff.toNat ▸ hs 0 hposU
    have hd0 : dOff.toNat + 7 < dstHi.size := Nat.add_zero dOff.toNat ▸ hd 0 hposU
    have hstepEq :
        copyWordU srcHi sOff dstHi dOff hs0 hd0 hsrcSz hdstSz =
        slotSet dstHi (dstBase + i)
          (slotGet srcHi (srcBase + i) (slice_slotOk_at hsrc hlt) hsrcSz)
          (slice_slotOk_at hdst hlt) hdstSz := by
      unfold copyWordU slotSet slotGet
      subst hsOffEq; subst hdOffEq; rfl
    have hremEq : rem.toUSize - 1 = (rem - 1).toUSize := USize.toNat.inj (by
      rw [usize_sub1_toNat hneU, UInt16.toNat_toUSize, UInt16.toNat_toUSize, u16_sub_one_toNat h0])
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      u16_add_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) count.toBitVec.isLt)
    have hrem1 : (rem - 1).toNat = k := by rw [u16_sub_one_toNat h0, hn]; rfl
    have hs8 : (sOff + 8).toNat = (srcBase.toNat + (i + 1).toNat) * 8 := by
      rw [usize_add8_toNat hsOff hsrcSz (Nat.succ_le_of_lt (hsOff ▸ hs0)), hi1,
        ← Nat.add_assoc, Nat.succ_mul]
    have hd8 : (dOff + 8).toNat = (dstBase.toNat + (i + 1).toNat) * 8 := by
      rw [usize_add8_toNat hdOff hdstSz (Nat.succ_le_of_lt (hdOff ▸ hd0)), hi1,
        ← Nat.add_assoc, Nat.succ_mul]
    rw [copySliceUAux, copySliceAux]
    simp only [hb, hbU, Bool.false_eq_true, ↓reduceDIte]
    have hdst'Sz : (slotSet dstHi (dstBase + i)
        (slotGet srcHi (srcBase + i) (slice_slotOk_at hsrc hlt) hsrcSz)
        (slice_slotOk_at hdst hlt) hdstSz).size = dstHi.size := slotSet_size ..
    have hsNext : ∀ j : Nat, j < (rem - 1).toUSize.toNat →
        (sOff + 8).toNat + j * 8 + 7 < srcHi.size := by
      intro j hj
      rw [UInt16.toNat_toUSize, hrem1] at hj
      rw [hs8, hi1, ← Nat.add_mul, Nat.add_assoc]
      have hjc : i.toNat + 1 + j < count.toNat := by
        rw [← hir, hn, Nat.add_assoc, Nat.add_comm 1 j]
        exact Nat.add_lt_add_left (Nat.succ_lt_succ hj) i.toNat
      exact hsrc.2 (i.toNat + 1 + j) hjc
    have hdNext : ∀ j : Nat, j < (rem - 1).toUSize.toNat →
        (dOff + 8).toNat + j * 8 + 7 < (slotSet dstHi (dstBase + i)
          (slotGet srcHi (srcBase + i) (slice_slotOk_at hsrc hlt) hsrcSz)
          (slice_slotOk_at hdst hlt) hdstSz).size := by
      intro j hj
      rw [UInt16.toNat_toUSize, hrem1] at hj
      rw [hd8, hi1, hdst'Sz, ← Nat.add_mul, Nat.add_assoc]
      have hjc : i.toNat + 1 + j < count.toNat := by
        rw [← hir, hn, Nat.add_assoc, Nat.add_comm 1 j]
        exact Nat.add_lt_add_left (Nat.succ_lt_succ hj) i.toNat
      exact hdst.2 (i.toNat + 1 + j) hjc
    have hih := copySliceUAux_eq_copySliceAux_nat k srcHi srcBase _ dstBase count (i + 1) (rem - 1)
      hsrc (sliceOk_of_size_eq hdst hdst'Sz) hsrcSz (hdst'Sz.symm ▸ hdstSz)
      (u16_step_hir hir (by simp [hb])) (sOff + 8) (dOff + 8) hs8 hd8 hsNext hdNext hrem1
    exact (copySliceUAux_congr hstepEq hremEq _ hsNext _ hdNext hsrcSz _ _).trans hih

public theorem copySliceU_eq (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) :
    copySliceU srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz =
      copySlice srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz := by
  unfold copySliceU copySlice
  exact copySliceUAux_eq_copySliceAux_nat count.toNat srcHi srcBase dstHi dstBase count 0 count
    hsrc hdst hsrcSz hdstSz (Nat.zero_add count.toNat) (slotOff srcBase) (slotOff dstBase)
    (by simp [slotOff_toNat]) (by simp [slotOff_toNat]) _ _ rfl

public theorem copyWordU_step_ok {hi : ByteArray} {base count : UInt16} {k : Nat}
    (h : SliceOk hi base count) (hk : k < count.toNat) :
    (slotOff base + USize.ofNat (k * 8)).toNat + 7 < hi.size := by
  have hsum : base.toNat + k < 65536 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h.1
  rw [slotOff_add_mul8 hsum]
  exact h.2 k hk

public theorem copyWordU_off_ok {hi : ByteArray} {base count : UInt16} {k : Nat} {d : USize}
    (h : SliceOk hi base count) (hk : k < count.toNat) (hd : d.toNat = k * 8) :
    (slotOff base + d).toNat + 7 < hi.size := by
  have hsum : base.toNat + k < 65536 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h.1
  rw [USize.toNat_add, slotOff_toNat, hd, Nat.mod_eq_of_lt (mul8_add_lt_usize hsum), ← Nat.add_mul]
  exact h.2 k hk

public theorem copyWordU_off_ok_sz {hi hi0 : ByteArray} {base count : UInt16} {k : Nat} {d : USize}
    (hsz : hi.size = hi0.size) (h : SliceOk hi0 base count) (hk : k < count.toNat)
    (hd : d.toNat = k * 8) :
    (slotOff base + d).toNat + 7 < hi.size := by
  rw [hsz]; exact copyWordU_off_ok h hk hd

private theorem usize_const_toNat (n : Nat) (hn : n < 65536) :
    (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (lt_usize_of_lt32 (Nat.lt_trans hn (by decide)))]

public theorem usize_8_toNat : (8 : USize).toNat = 8 := usize_const_toNat 8 (by decide)
public theorem usize_16_toNat : (16 : USize).toNat = 16 := usize_const_toNat 16 (by decide)
public theorem usize_24_toNat : (24 : USize).toNat = 24 := usize_const_toNat 24 (by decide)
public theorem usize_32_toNat : (32 : USize).toNat = 32 := usize_const_toNat 32 (by decide)
public theorem usize_40_toNat : (40 : USize).toNat = 40 := usize_const_toNat 40 (by decide)

public theorem slotOff_zero_ok {hi : ByteArray} {base count : UInt16}
    (h : SliceOk hi base count) (h0 : 0 < count.toNat) :
    (slotOff base).toNat + 7 < hi.size := by
  rw [slotOff_toNat]
  exact Nat.add_zero base.toNat ▸ h.2 0 h0

/-- Fixed-arity `call` arg-copy specialized inline for `count ∈ {2, 3}` (`91.7%` of dynamic calls;
only 2 direct branches so even ThinLTO cannot form an indirect `jmp *` table with `copySliceU`'s
`count == 0` guard). Loads all source words before storing so `lean_dec(srcHi)` precedes stores and
LLVM coalesces all destination `cmpl $1` checks into one. -/
@[expose, inline] public def copyArgsFast (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  if h2 : count == 2 then
    have hc : count = 2 := beq_iff_eq.mp h2
    let sOff := slotOff srcBase
    let dOff := slotOff dstBase
    let v0 := ld8 srcHi sOff (slotOff_zero_ok hsrc (hc ▸ by decide)) hsrcSz
    let v1 := ld8 srcHi (sOff + 8)
      (copyWordU_off_ok hsrc (k := 1) (hc ▸ by decide) usize_8_toNat) hsrcSz
    let d0 := st8 dstHi dOff v0 (slotOff_zero_ok hdst (hc ▸ by decide)) hdstSz
    have hsz0 : d0.size = dstHi.size := by unfold d0 st8; exact ByteArray.size_usetUInt64LE ..
    st8 d0 (dOff + 8) v1
      (copyWordU_off_ok_sz hsz0 hdst (k := 1) (hc ▸ by decide) usize_8_toNat)
      (hsz0.symm ▸ hdstSz)
  else if h3 : count == 3 then
    have hc : count = 3 := beq_iff_eq.mp h3
    let sOff := slotOff srcBase
    let dOff := slotOff dstBase
    let v0 := ld8 srcHi sOff (slotOff_zero_ok hsrc (hc ▸ by decide)) hsrcSz
    let v1 := ld8 srcHi (sOff + 8)
      (copyWordU_off_ok hsrc (k := 1) (hc ▸ by decide) usize_8_toNat) hsrcSz
    let v2 := ld8 srcHi (sOff + 16)
      (copyWordU_off_ok hsrc (k := 2) (hc ▸ by decide) usize_16_toNat) hsrcSz
    let d0 := st8 dstHi dOff v0 (slotOff_zero_ok hdst (hc ▸ by decide)) hdstSz
    have hsz0 : d0.size = dstHi.size := by unfold d0 st8; exact ByteArray.size_usetUInt64LE ..
    let d1 := st8 d0 (dOff + 8) v1
      (copyWordU_off_ok_sz hsz0 hdst (k := 1) (hc ▸ by decide) usize_8_toNat)
      (hsz0.symm ▸ hdstSz)
    have hsz1 : d1.size = dstHi.size := by
      have : d1.size = d0.size := by unfold d1 st8; exact ByteArray.size_usetUInt64LE ..
      exact this.trans hsz0
    st8 d1 (dOff + 16) v2
      (copyWordU_off_ok_sz hsz1 hdst (k := 2) (hc ▸ by decide) usize_16_toNat)
      (hsz1.symm ▸ hdstSz)
  else
    copySliceU srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz

/-- Fixed-arity `ret` value-copy specialized inline for `count ∈ {1, 0}` (`99.90%` straight-line)
using `USize` offsets and `copySliceU` fallback. -/
@[expose, inline] public def copyRetFast (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  if h1 : count == 1 then
    have hc : count = 1 := beq_iff_eq.mp h1
    copyWordU srcHi (slotOff srcBase) dstHi (slotOff dstBase)
      (slotOff_zero_ok hsrc (hc ▸ by decide))
      (slotOff_zero_ok hdst (hc ▸ by decide)) hsrcSz hdstSz
  else if h0 : count == 0 then dstHi
  else
    copySliceU srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz

private theorem copySliceAux_step (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) (hne : rem ≠ 0) :
    have hrem : ¬ (rem == 0) = true := fun h => hne (beq_iff_eq.mp h)
    let hk : i.toNat < count.toNat := u16_i_lt_of_hir hir (u16_pos_of_bne0 hrem)
    let d' := copyAt srcHi srcBase dstHi dstBase count i hsrc hdst hsrcSz hdstSz hk
    copySliceAux srcHi srcBase dstHi dstBase count i rem hsrc hdst hsrcSz hdstSz hir =
      copySliceAux srcHi srcBase d' dstBase count (i + 1) (rem - 1)
        hsrc copyAt_sliceOk hsrcSz copyAt_lt_usize (u16_step_hir hir hrem) := by
  rw [copySliceAux]
  have hbeq : (rem == 0) = false := beq_false_of_ne hne
  simp only [hbeq, Bool.false_eq_true, ↓reduceDIte]
  rfl

private theorem copySliceAux_zero (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) (hz : rem = 0) :
    copySliceAux srcHi srcBase dstHi dstBase count i rem hsrc hdst hsrcSz hdstSz hir = dstHi := by
  subst hz
  rw [copySliceAux]
  simp only [beq_self_eq_true, ↓reduceDIte]

private theorem copyWordU_eq_copyAt_step {srcHi : ByteArray} {srcBase : UInt16}
    {dstHi1 dstHi2 : ByteArray} {dstBase count k : UInt16}
    (hdEq : dstHi1 = dstHi2)
    {hsrc : SliceOk srcHi srcBase count} {hdst2 : SliceOk dstHi2 dstBase count}
    {hsrcSz : srcHi.size < USize.size} {hdstSz1 : dstHi1.size < USize.size}
    {hdstSz2 : dstHi2.size < USize.size} {hk : k.toNat < count.toNat}
    {sOff dOff : USize}
    (hsOff : sOff = slotOff (srcBase + k)) (hdOff : dOff = slotOff (dstBase + k))
    (hs : sOff.toNat + 7 < srcHi.size) (hd : dOff.toNat + 7 < dstHi1.size) :
    copyWordU srcHi sOff dstHi1 dOff hs hd hsrcSz hdstSz1 =
      copyAt srcHi srcBase dstHi2 dstBase count k hsrc hdst2 hsrcSz hdstSz2 hk := by
  unfold copyWordU copyAt slotSet slotGet; subst hdEq; subst hsOff; subst hdOff; rfl

private theorem slotOff_add_disp_eq {base count k : UInt16} {d : USize}
    (h : base.toNat + count.toNat ≤ 65536) (hk : k.toNat < count.toNat)
    (hd : d.toNat = k.toNat * 8) :
    slotOff base + d = slotOff (base + k) := by
  have hsum : base.toNat + k.toNat < 65536 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  apply USize.toNat.inj
  rw [USize.toNat_add, slotOff_toNat, hd, Nat.mod_eq_of_lt (mul8_add_lt_usize hsum),
    slotOff_toNat, u16_add_toNat hsum, Nat.add_mul]

private theorem slotOff_zero_add_eq (base : UInt16) :
    slotOff base = slotOff (base + 0) := by
  simp

public theorem copyArgsFast_eq (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) :
    copyArgsFast srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz =
      copySlice srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz := by
  unfold copyArgsFast
  by_cases h2 : count = 2
  · subst h2
    simp only [beq_self_eq_true, ↓reduceDIte]
    unfold copySlice
    rw [copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
      copySliceAux_zero (hz := by decide)]
    refine copyWordU_eq_copyAt_step ?_
      (slotOff_add_disp_eq (k := 1) hsrc.1 (by decide) usize_8_toNat)
      (slotOff_add_disp_eq (k := 1) hdst.1 (by decide) usize_8_toNat) _ _
    exact copyWordU_eq_copyAt_step rfl
      (slotOff_zero_add_eq srcBase) (slotOff_zero_add_eq dstBase) _ _
  · have hb2 : (count == 2) = false := beq_false_of_ne h2
    simp only [hb2, Bool.false_eq_true, ↓reduceDIte]
    by_cases h3 : count = 3
    · subst h3
      simp only [beq_self_eq_true, ↓reduceDIte]
      unfold copySlice
      rw [copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
        copySliceAux_step (hne := by decide), copySliceAux_zero (hz := by decide)]
      refine copyWordU_eq_copyAt_step ?_
        (slotOff_add_disp_eq (k := 2) hsrc.1 (by decide) usize_16_toNat)
        (slotOff_add_disp_eq (k := 2) hdst.1 (by decide) usize_16_toNat) _ _
      refine copyWordU_eq_copyAt_step ?_
        (slotOff_add_disp_eq (k := 1) hsrc.1 (by decide) usize_8_toNat)
        (slotOff_add_disp_eq (k := 1) hdst.1 (by decide) usize_8_toNat) _ _
      exact copyWordU_eq_copyAt_step rfl
        (slotOff_zero_add_eq srcBase) (slotOff_zero_add_eq dstBase) _ _
    · have hb3 : (count == 3) = false := beq_false_of_ne h3
      simp only [hb3, Bool.false_eq_true, ↓reduceDIte]
      exact copySliceU_eq srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz

public theorem copyRetFast_eq (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) :
    copyRetFast srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz =
      copySlice srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz := by
  unfold copyRetFast
  by_cases h1 : count = 1
  · subst h1
    simp only [beq_self_eq_true, ↓reduceDIte]
    unfold copySlice
    rw [copySliceAux_step (hne := by decide), copySliceAux_zero (hz := by decide)]
    exact copyWordU_eq_copyAt_step rfl
      (slotOff_zero_add_eq srcBase) (slotOff_zero_add_eq dstBase) _ _
  · have hb1 : (count == 1) = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ↓reduceDIte]
    by_cases h0 : count = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceDIte]
      unfold copySlice
      exact (copySliceAux_zero srcHi srcBase dstHi dstBase 0 0 0 hsrc hdst hsrcSz hdstSz _ rfl).symm
    · have hb0 : (count == 0) = false := beq_false_of_ne h0
      simp only [hb0, Bool.false_eq_true, ↓reduceDIte]
      exact copySliceU_eq srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz

/-! ## 6. Byte-Prefix Refinement (`BytePrefix`) -/

@[expose] public def BytePrefix (a b : ByteArray) : Prop :=
  a.size ≤ b.size ∧ b.size < USize.size ∧
    ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i]'ha = b[i]'hb

public theorem BytePrefix.refl {a : ByteArray} (hsz : a.size < USize.size) :
    BytePrefix a a :=
  ⟨Nat.le_refl _, hsz, fun _ _ _ => rfl⟩

public theorem BytePrefix.lt_usize {a b : ByteArray} (hp : BytePrefix a b) :
    b.size < USize.size :=
  hp.2.1

public theorem BytePrefix.a_lt_usize {a b : ByteArray} (hp : BytePrefix a b) :
    a.size < USize.size :=
  Nat.lt_of_le_of_lt hp.1 hp.2.1

public theorem BytePrefix.get_eq {a b : ByteArray} (hp : BytePrefix a b) {s : Slot}
    (ha : SlotOk a s) (hb : SlotOk b s)
    (hsza : a.size < USize.size) (hszb : b.size < USize.size) :
    slotGet b s hb hszb = slotGet a s ha hsza := by
  unfold slotGet ld8
  rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
  have hoffa : (slotOff s).toNat + 7 < a.size := by rw [slotOff_toNat]; exact ha
  have heq0 : ∀ (h2 : (slotOff s).toNat < b.size),
      b[(slotOff s).toNat]'h2 =
        a[(slotOff s).toNat]'(Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) hoffa) :=
    fun h2 => (hp.2.2 _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) hoffa) h2).symm
  have heq : ∀ (k : Nat) (hk : k ≤ 7) (h2 : (slotOff s).toNat + k < b.size),
      b[(slotOff s).toNat + k]'h2 =
        a[(slotOff s).toNat + k]'(Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hoffa) :=
    fun k hk h2 => (hp.2.2 _ (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hoffa) h2).symm
  rw [heq0, heq 1 (by decide), heq 2 (by decide), heq 3 (by decide),
    heq 4 (by decide), heq 5 (by decide), heq 6 (by decide), heq 7 (by decide)]

public inductive AllocRes where
  | miss (buf : ByteArray) (pool : List ByteArray)

@[expose] public def AllocRes.buf : AllocRes → ByteArray
  | .miss b _ => b

@[expose] public def AllocRes.pool : AllocRes → List ByteArray
  | .miss _ p => p

@[expose, inline] public def allocFromPool (pool : List ByteArray) (numSlots : UInt16) :
    AllocRes :=
  .miss (initRegs numSlots) pool

public theorem allocFromPool_spec {pool : List ByteArray}
    (hok : ∀ x ∈ pool, x.size < USize.size) (numSlots : UInt16) :
    BytePrefix (initRegs numSlots) (allocFromPool pool numSlots).buf ∧
    ∀ x ∈ (allocFromPool pool numSlots).pool, x.size < USize.size :=
  ⟨BytePrefix.refl (initRegs_lt_usize numSlots), hok⟩

end Frame

/-- Linear execution outcome handing flat frame `hi` and memory `mem` back on BOTH
success (`.ok ex hi' mem'`) and fallback (`.fallback hi' mem'`) so `stepPackLimbStd`
owns `hi` and `mem` linearly without `lean_inc_ref` COW cloning. -/
public inductive KernelLinOut (exTy : Type) where
  | ok (ex : exTy) (hi mem : ByteArray)
  | fallback (hi mem : ByteArray)

end LeanQbe.T.FastInterp
