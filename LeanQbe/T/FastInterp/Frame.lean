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

public theorem slotOff_toNat (s : UInt16) :
    (slotOff s).toNat = s.toNat * 8 := by
  have hs_lt : s.toNat < 65536 := s.toBitVec.isLt
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hsz_8 : 8 < 2 ^ System.Platform.numBits := by omega
  have hsz_mul : s.toNat * 8 < 2 ^ System.Platform.numBits := by omega
  unfold slotOff
  rw [USize.toNat_mul, UInt16.toNat_toUSize, USize.toNat_ofNat,
    Nat.mod_eq_of_lt hsz_8, Nat.mod_eq_of_lt hsz_mul]

/-! ## 2. Inline Flat Frame Read / Write (`slotGet` / `slotSet`) -/

/-- Read slot `s` from flat frame `hi` (`8` bytes LE, zero runtime bounds checks). -/
@[expose, inline] public def slotGet (hi : ByteArray) (s : Slot)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) : UInt64 :=
  have hoff : (slotOff s).toNat + 7 < hi.size := by rw [slotOff_toNat]; exact h
  ld8 hi (slotOff s) hoff hsz

/-- Write slot `s` in flat frame `hi` (`8` bytes LE, zero runtime bounds checks, 1 RC check). -/
@[expose, inline] public def slotSet (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) : ByteArray :=
  have hoff : (slotOff s).toNat + 7 < hi.size := by rw [slotOff_toNat]; exact h
  st8 hi (slotOff s) v hoff hsz

/-- Read slot `s` from flat frame `hi` (alias for `slotGet`). -/
public abbrev get := slotGet

/-- Write slot `s` in flat frame `hi` (alias for `slotSet`). -/
public abbrev set := slotSet

private theorem uset_size_eq (ba : ByteArray) (i : USize) (b : UInt8)
    (h : i.toNat < ba.size) : (ba.uset i b h).size = ba.size :=
  Array.size_uset h

public theorem slotSet_size (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) :
    (slotSet hi s v h hsz).size = hi.size := by
  unfold slotSet st8
  dsimp only
  simp only [uset_size_eq]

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
  decide

private theorem copySlice_self_size (acc : ByteArray) (len : Nat) (hlen : len ≤ acc.size) :
    (acc.copySlice 0 acc acc.size len false).size = acc.size + len := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
  change min acc.size acc.size - 0 + (min (0 + len) acc.size - 0) +
    (min acc.size acc.size - (acc.size + min len (acc.size - 0))) = acc.size + len
  omega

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
    rw [ByteArray.size_extract]; change min acc.size acc.size - _ = 0; omega
  have hsz12 : (acc ++ acc.extract 0 len).size = acc.size + len := by
    rw [ByteArray.size_append, ByteArray.size_extract]; omega
  have hi' : i < (acc ++ acc.extract 0 len ++
      acc.extract (acc.size + min len (acc.data.size - 0)) acc.data.size).size := by
    rwa [← heq]
  have hi12 : i < (acc ++ acc.extract 0 len).size := by
    rw [ByteArray.size_append] at hi'; omega
  simp only [heq]
  rw [ByteArray.getElem_append_left hi12]
  by_cases hi1 : i < acc.size
  · rw [ByteArray.getElem_append_left hi1]
    exact hz i hi1
  · rw [ByteArray.getElem_append_right (by omega)]
    rw [ByteArray.getElem_extract]
    exact hz _ (by omega)

@[expose] public def doubleZeros (a : ByteArray) : ByteArray :=
  a.copySlice 0 a a.size a.size false

private theorem doubleZeros_spec {a : ByteArray} {k : Nat}
    (hs : a.size = k) (hz : ∀ i (hi : i < a.size), a[i] = 0) :
    (doubleZeros a).size = 2 * k ∧
    ∀ i (hi : i < (doubleZeros a).size), (doubleZeros a)[i] = 0 := by
  unfold doubleZeros
  refine ⟨?_, copySlice_self_zero a a.size (Nat.le_refl _) hz⟩
  rw [copySlice_self_size a a.size (Nat.le_refl _)]; omega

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

/-- Doubling `ByteArray.copySlice` zero-buffer fallback for frames exceeding `2048` bytes. -/
@[expose] public def regsZerosLoop (n : Nat) (acc : ByteArray) (hpos : 0 < acc.size) :
    ByteArray :=
  if h2 : 2 * acc.size ≤ n then
    let acc' := acc.copySlice 0 acc acc.size acc.size false
    have hpos' : 0 < acc'.size := by
      rw [copySlice_self_size acc acc.size (Nat.le_refl _)]; omega
    regsZerosLoop n acc' hpos'
  else if hlt : acc.size < n then
    acc.copySlice 0 acc acc.size (n - acc.size) false
  else
    acc
termination_by n - acc.size
decreasing_by
  rw [copySlice_self_size acc acc.size (Nat.le_refl _)]
  omega

private theorem regsZerosLoop_spec (n : Nat) (acc : ByteArray) (hpos : 0 < acc.size)
    (hle : acc.size ≤ n) (hz : ∀ j (hj : j < acc.size), acc[j] = 0) :
    (regsZerosLoop n acc hpos).size = n ∧
    ∀ i (hi : i < (regsZerosLoop n acc hpos).size), (regsZerosLoop n acc hpos)[i] = 0 := by
  fun_induction regsZerosLoop n acc hpos with
  | case1 acc hpos h2 acc' hpos' ih =>
    have hle' : acc'.size ≤ n := by
      dsimp only [acc']
      rw [copySlice_self_size acc acc.size (Nat.le_refl _)]
      omega
    exact ih hle' (copySlice_self_zero acc acc.size (Nat.le_refl _) hz)
  | case2 acc hpos h2 hlt =>
    have hlen : n - acc.size ≤ acc.size := by omega
    refine ⟨?_, copySlice_self_zero acc (n - acc.size) hlen hz⟩
    rw [copySlice_self_size acc (n - acc.size) hlen]; omega
  | case3 acc hpos h2 hlt =>
    exact ⟨by omega, fun i hi => hz i hi⟩

private theorem u16_shl3_toNat (n : UInt16) : (n.toUInt32 <<< 3).toNat = n.toNat * 8 := by
  have hlt : n.toNat < 65536 := n.toBitVec.isLt
  have h3 : (3 : UInt32).toNat = 3 := rfl
  have hmod : (3 : UInt32).toNat % 32 = 3 := rfl
  rw [UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32, hmod, Nat.shiftLeft_eq]
  change n.toNat * 8 % 2 ^ 32 = n.toNat * 8
  exact Nat.mod_eq_of_lt (by omega)

/-- Allocate a zero-initialized flat frame `ByteArray` for `numSlots` 64-bit slots
(`numSlots * 8` bytes; single C `memcpy` via `regsZeros.extract` for `numSlots ≤ 256`). -/
@[expose, noinline] public def initRegs (numSlots : UInt16) : ByteArray :=
  if numSlots == 0 then ByteArray.empty
  else
    let nBytes := (numSlots.toUInt32 <<< 3).toNat
    if numSlots ≤ 256 then regsZeros.extract 0 nBytes
    else regsZerosLoop nBytes regsZeros (by rw [regsZeros_size]; decide)

/-- Backward-compatible alias for `initRegs`. -/
public abbrev initSpill := initRegs

public theorem initRegs_eq_zeroBytes (numSlots : UInt16) :
    initRegs numSlots = zeroBytes (numSlots.toNat * 8) := by
  have hzb_sz : (zeroBytes (numSlots.toNat * 8)).size = numSlots.toNat * 8 := by
    simp [zeroBytes, ByteArray.size]
  have hnb : (numSlots.toUInt32 <<< 3).toNat = numSlots.toNat * 8 := u16_shl3_toNat numSlots
  apply ByteArray.ext_getElem
  · rw [hzb_sz]
    unfold initRegs
    split
    · next h0 =>
      have heq : numSlots = 0 := by simpa using h0
      subst heq; rfl
    · dsimp only
      rw [hnb]
      split
      · next hle =>
        have h256 : numSlots.toNat ≤ 256 := hle
        rw [ByteArray.size_extract, regsZeros_size]; omega
      · next hgt =>
        have h256 : ¬ numSlots.toNat ≤ 256 := hgt
        exact (regsZerosLoop_spec (numSlots.toNat * 8) regsZeros
          (by rw [regsZeros_size]; decide) (by rw [regsZeros_size]; omega) regsZeros_zero).1
  · intro i hi hi'
    have hzero : (zeroBytes (numSlots.toNat * 8))[i] = 0 := Array.getElem_replicate ..
    rw [hzero]
    unfold initRegs at hi ⊢
    by_cases hn0 : numSlots = 0
    · subst hn0; simp at hi
    · have hbeq : (numSlots == 0) = false := beq_false_of_ne hn0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hnb] at hi ⊢
      by_cases hle : numSlots ≤ 256
      · have h256 : numSlots.toNat ≤ 256 := hle
        simp only [hle, ↓reduceIte] at hi ⊢
        rw [ByteArray.getElem_extract]
        exact regsZeros_zero _ (by rw [regsZeros_size] at *; omega)
      · have h256 : ¬ numSlots.toNat ≤ 256 := hle
        simp only [hle, ↓reduceIte] at hi ⊢
        exact (regsZerosLoop_spec (numSlots.toNat * 8) regsZeros
          (by rw [regsZeros_size]; decide) (by rw [regsZeros_size]; omega) regsZeros_zero).2 i hi

public theorem initRegs_size (numSlots : UInt16) :
    (initRegs numSlots).size = numSlots.toNat * 8 := by
  rw [initRegs_eq_zeroBytes]
  simp [zeroBytes, ByteArray.size]

public theorem initRegs_lt_usize (numSlots : UInt16) :
    (initRegs numSlots).size < USize.size := by
  rw [initRegs_size]
  have hlt : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  omega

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

@[expose] public def readSliceAux (hi : ByteArray) (base count i rem : UInt16)
    (h : SliceOk hi base count) (hsz : hi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) : List UInt64 :=
  if hrem : rem == 0 then []
  else
    have hne : rem ≠ 0 := by simpa using hrem
    have hlt : i.toNat < count.toNat := by
      have : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
      omega
    have hsum : base.toNat + i.toNat < 65536 := by have := h.1; omega
    have hslot : SlotOk hi (base + i) := by
      unfold SlotOk
      rw [u16_add_toNat hsum]
      exact h.2 i.toNat hlt
    let v := slotGet hi (base + i) hslot hsz
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      have hcnt : count.toNat < 65536 := count.toBitVec.isLt
      exact u16_add_toNat (by omega)
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
    v :: readSliceAux hi base count (i + 1) (rem - 1) h hsz (by omega)
termination_by rem.toNat
decreasing_by
  have : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
  have _ : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
  omega

/-- Read `count` consecutive slots starting at `base` into a `List UInt64`. -/
@[expose, noinline] public def readSlice (hi : ByteArray) (base count : UInt16)
    (h : SliceOk hi base count) (hsz : hi.size < USize.size) : List UInt64 :=
  readSliceAux hi base count 0 count h hsz (by simp)

@[expose] public def copySliceAux (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) : ByteArray :=
  if hrem : rem == 0 then dstHi
  else
    have hne : rem ≠ 0 := by simpa using hrem
    have hlt : i.toNat < count.toNat := by
      have : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
      omega
    have hsumS : srcBase.toNat + i.toNat < 65536 := by have := hsrc.1; omega
    have hsumD : dstBase.toNat + i.toNat < 65536 := by have := hdst.1; omega
    have hsSlot : SlotOk srcHi (srcBase + i) := by
      unfold SlotOk
      rw [u16_add_toNat hsumS]
      exact hsrc.2 i.toNat hlt
    have hdSlot : SlotOk dstHi (dstBase + i) := by
      unfold SlotOk
      rw [u16_add_toNat hsumD]
      exact hdst.2 i.toNat hlt
    let v := slotGet srcHi (srcBase + i) hsSlot hsrcSz
    let dstHi' := slotSet dstHi (dstBase + i) v hdSlot hdstSz
    have hszEq : dstHi'.size = dstHi.size := slotSet_size dstHi (dstBase + i) v hdSlot hdstSz
    have hdst' : SliceOk dstHi' dstBase count := ⟨hdst.1, fun j hj => by
      rw [hszEq]; exact hdst.2 j hj⟩
    have hdstSz' : dstHi'.size < USize.size := by rw [hszEq]; exact hdstSz
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      have hcnt : count.toNat < 65536 := count.toBitVec.isLt
      exact u16_add_toNat (by omega)
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
    copySliceAux srcHi srcBase dstHi' dstBase count (i + 1) (rem - 1)
      hsrc hdst' hsrcSz hdstSz' (by omega)
termination_by rem.toNat
decreasing_by
  have : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
  have _ : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
  omega

/-- Copy `count` consecutive slots from `srcHi[srcBase..)` to `dstHi[dstBase..)`. -/
@[expose, noinline] public def copySlice (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  copySliceAux srcHi srcBase dstHi dstBase count 0 count hsrc hdst hsrcSz hdstSz (by simp)

private theorem copySliceAux_size (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) :
    (copySliceAux srcHi srcBase dstHi dstBase count i rem
      hsrc hdst hsrcSz hdstSz hir).size = dstHi.size := by
  unfold copySliceAux
  split
  · rfl
  · next hrem =>
    have hne : rem ≠ 0 := by simpa using hrem
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
    dsimp only
    exact (copySliceAux_size ..).trans (slotSet_size ..)
termination_by rem.toNat
decreasing_by omega

public theorem copySlice_size (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) :
    (copySlice srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz).size = dstHi.size := by
  unfold copySlice
  exact copySliceAux_size ..

end Frame

end LeanQbe.T.FastInterp
