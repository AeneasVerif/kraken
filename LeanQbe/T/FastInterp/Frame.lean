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
      have h1 : (1 : UInt16).toNat = 1 := rfl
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
      have h1 : (1 : UInt16).toNat = 1 := rfl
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

/-! ## 5. Fixed-Arity `call` / `ret` Copy Specialization (`0..4` / `0..1`) -/

public theorem slice_slotOk {hi : ByteArray} {base count : UInt16}
    (h : SliceOk hi base count) {k : UInt16} (hk : k.toNat < count.toNat) :
    SlotOk hi (base + k) := by
  have hsum : base.toNat + k.toNat < 65536 := by have := h.1; omega
  unfold SlotOk
  rw [u16_add_toNat hsum]
  exact h.2 k.toNat hk

@[expose, inline] public def copyAt (srcHi : ByteArray) (srcBase : UInt16)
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
      dstBase count := by
  refine ⟨hdst.1, fun j hj => ?_⟩
  unfold copyAt
  rw [slotSet_size]
  exact hdst.2 j hj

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

public theorem slotOff_add_eq {base k : UInt16} (hsum : base.toNat + k.toNat < 65536) :
    slotOff (base + k) = slotOff base + slotOff k := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  apply USize.toNat.inj
  rw [slotOff_toNat, u16_add_toNat hsum, USize.toNat_add, slotOff_toNat, slotOff_toNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

public theorem slotOff_add_mul8 {base : UInt16} {k : Nat} (hsum : base.toNat + k < 65536) :
    (slotOff base + USize.ofNat (k * 8)).toNat = (base.toNat + k) * 8 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hk8 : (USize.ofNat (k * 8)).toNat = k * 8 := by
    change (k * 8) % USize.size = k * 8
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : k * 8 < 2 ^ System.Platform.numBits))
  rw [USize.toNat_add, slotOff_toNat, hk8, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem copyAt_eq_st8_ld8 {srcHi : ByteArray} {srcBase : UInt16}
    {dstHi : ByteArray} {dstBase count k : UInt16}
    {hsrc : SliceOk srcHi srcBase count} {hdst : SliceOk dstHi dstBase count}
    {hsrcSz : srcHi.size < USize.size} {hdstSz : dstHi.size < USize.size}
    {hk : k.toNat < count.toNat} {sOff dOff : USize}
    (hsOff : sOff = slotOff (srcBase + k)) (hdOff : dOff = slotOff (dstBase + k))
    (hs : sOff.toNat + 7 < srcHi.size) (hd : dOff.toNat + 7 < dstHi.size) :
    st8 dstHi dOff (ld8 srcHi sOff hs hsrcSz) hd hdstSz =
      copyAt srcHi srcBase dstHi dstBase count k hsrc hdst hsrcSz hdstSz hk := by
  subst hsOff; subst hdOff; rfl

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
  ⟨hdst.1, fun j hj => by rw [copyWordU_size]; exact hdst.2 j hj⟩

public theorem usize_add8_toNat {off sz : Nat} {u : USize}
    (hu : u.toNat = off) (hsz : sz < USize.size) (hbound : off + 8 ≤ sz) :
    (u + 8).toNat = off + 8 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hsz' : sz < 2 ^ System.Platform.numBits := by simpa [USize.size] using hsz
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 8 < 2 ^ System.Platform.numBits))
  rw [USize.toNat_add, hu, h8, Nat.mod_eq_of_lt (by omega)]

public theorem usize_sub1_toNat {u : USize} (hne : u ≠ 0) :
    (u - 1).toNat = u.toNat - 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 1 < 2 ^ System.Platform.numBits))
  have hpos : 0 < u.toNat := Nat.pos_of_ne_zero fun h0 => hne (USize.toNat.inj (by simpa using h0))
  have hle : (1 : USize) ≤ u := by rw [USize.le_iff_toNat_le, h1]; omega
  rw [USize.toNat_sub_of_le u 1 hle, h1]

/-- `USize`-offset loop copying `rem` consecutive 8-byte slots from `srcHi[sOff..)` to
`dstHi[dOff..)` (`0` per-iteration `UInt16` widening or `<<< 3` shifts). -/
@[expose] public def copySliceUAux (srcHi dstHi : ByteArray) (sOff dOff rem : USize)
    (hs : ∀ j : Nat, j < rem.toNat → sOff.toNat + j * 8 + 7 < srcHi.size)
    (hd : ∀ j : Nat, j < rem.toNat → dOff.toNat + j * 8 + 7 < dstHi.size)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  if hrem : rem == 0 then dstHi
  else
    have hne : rem ≠ 0 := by simpa using hrem
    have hpos : 0 < rem.toNat :=
      Nat.pos_of_ne_zero fun h0 => hne (USize.toNat.inj (by simpa using h0))
    have hs0 : sOff.toNat + 7 < srcHi.size := by simpa using hs 0 hpos
    have hd0 : dOff.toNat + 7 < dstHi.size := by simpa using hd 0 hpos
    let dstHi' := copyWordU srcHi sOff dstHi dOff hs0 hd0 hsrcSz hdstSz
    have hsz' : dstHi'.size = dstHi.size := copyWordU_size
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := usize_sub1_toNat hne
    have hs8 : (sOff + 8).toNat = sOff.toNat + 8 := usize_add8_toNat rfl hsrcSz (by omega)
    have hd8 : (dOff + 8).toNat = dOff.toNat + 8 := usize_add8_toNat rfl hdstSz (by omega)
    copySliceUAux srcHi dstHi' (sOff + 8) (dOff + 8) (rem - 1)
      (fun j hj => by rw [hs8]; have := hs (j + 1) (by omega); omega)
      (fun j hj => by rw [hd8, hsz']; have := hd (j + 1) (by omega); omega)
      hsrcSz (hsz' ▸ hdstSz)
termination_by rem.toNat
decreasing_by omega

/-- Fast `USize`-offset slice copy (fallback for `count > 6` on `call` or `count > 2` on `ret`). -/
@[expose, noinline] public def copySliceU (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  copySliceUAux srcHi dstHi (slotOff srcBase) (slotOff dstBase) count.toUSize
    (fun j hj => by
      rw [slotOff_toNat]
      have := hsrc.2 j (by simpa [UInt16.toNat_toUSize] using hj)
      omega)
    (fun j hj => by
      rw [slotOff_toNat]
      have := hdst.2 j (by simpa [UInt16.toNat_toUSize] using hj)
      omega)
    hsrcSz hdstSz

private theorem copySliceUAux_eq_copySliceAux (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat)
    (sOff dOff : USize)
    (hsOff : sOff.toNat = (srcBase.toNat + i.toNat) * 8)
    (hdOff : dOff.toNat = (dstBase.toNat + i.toNat) * 8)
    (hs : ∀ j : Nat, j < rem.toUSize.toNat → sOff.toNat + j * 8 + 7 < srcHi.size)
    (hd : ∀ j : Nat, j < rem.toUSize.toNat → dOff.toNat + j * 8 + 7 < dstHi.size) :
    copySliceUAux srcHi dstHi sOff dOff rem.toUSize hs hd hsrcSz hdstSz =
      copySliceAux srcHi srcBase dstHi dstBase count i rem hsrc hdst hsrcSz hdstSz hir := by
  unfold copySliceUAux copySliceAux
  by_cases h0 : rem = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceDIte]
    have h0u : ((0 : UInt16).toUSize == 0) = true := by decide
    simp only [h0u, ↓reduceDIte]
  · have hb : (rem == 0) = false := beq_false_of_ne h0
    have hneU : rem.toUSize ≠ 0 := fun h => h0 (by
      apply UInt16.toNat.inj
      have := congrArg USize.toNat h
      simpa [UInt16.toNat_toUSize] using this)
    have hbU : (rem.toUSize == 0) = false := beq_false_of_ne hneU
    simp only [hb, hbU, Bool.false_eq_true, ↓reduceDIte]
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz => h0 (UInt16.toNat.inj hz)
    have hsumS : srcBase.toNat + i.toNat < 65536 := by have := hsrc.1; omega
    have hsumD : dstBase.toNat + i.toNat < 65536 := by have := hdst.1; omega
    have hsOffEq : sOff = slotOff (srcBase + i) := by
      apply USize.toNat.inj; rw [hsOff, slotOff_toNat, u16_add_toNat hsumS]
    have hdOffEq : dOff = slotOff (dstBase + i) := by
      apply USize.toNat.inj; rw [hdOff, slotOff_toNat, u16_add_toNat hsumD]
    have hstepEq :
        copyWordU srcHi sOff dstHi dOff
          (by simpa using hs 0 (by simpa [UInt16.toNat_toUSize] using hpos))
          (by simpa using hd 0 (by simpa [UInt16.toNat_toUSize] using hpos)) hsrcSz hdstSz =
        slotSet dstHi (dstBase + i)
          (slotGet srcHi (srcBase + i)
            (by unfold SlotOk; rw [u16_add_toNat hsumS]; exact hsrc.2 i.toNat (by omega)) hsrcSz)
          (by unfold SlotOk; rw [u16_add_toNat hsumD]; exact hdst.2 i.toNat (by omega)) hdstSz := by
      unfold copyWordU slotSet slotGet
      exact copyAt_eq_st8_ld8 (count := count) (hsrc := hsrc) (hdst := hdst)
        (hk := by omega) hsOffEq hdOffEq _ _
    have hremEq : rem.toUSize - 1 = (rem - 1).toUSize := by
      apply USize.toNat.inj
      rw [usize_sub1_toNat hneU, UInt16.toNat_toUSize, UInt16.toNat_toUSize, u16_sub_one_toNat h0]
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      have h1 : (1 : UInt16).toNat = 1 := rfl
      have hcnt : count.toNat < 65536 := count.toBitVec.isLt
      exact u16_add_toNat (by omega)
    have hrem_pos : 0 < rem.toNat := hpos
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat h0
    have hs8 : (sOff + 8).toNat = (srcBase.toNat + (i + 1).toNat) * 8 := by
      have hs0 := hs 0 (by simpa [UInt16.toNat_toUSize] using hpos)
      rw [usize_add8_toNat hsOff hsrcSz (by omega), hi1]; omega
    have hd8 : (dOff + 8).toNat = (dstBase.toNat + (i + 1).toNat) * 8 := by
      have hd0 := hd 0 (by simpa [UInt16.toNat_toUSize] using hpos)
      rw [usize_add8_toNat hdOff hdstSz (by omega), hi1]; omega
    have hcongr : ∀ (d1 d2 : ByteArray) (hdEq : d1 = d2) (r1 r2 : USize) (hrEq : r1 = r2)
        (hs1 : ∀ j, j < r1.toNat → (sOff + 8).toNat + j * 8 + 7 < srcHi.size)
        (hs2 : ∀ j, j < r2.toNat → (sOff + 8).toNat + j * 8 + 7 < srcHi.size)
        (hd1 : ∀ j, j < r1.toNat → (dOff + 8).toNat + j * 8 + 7 < d1.size)
        (hd2 : ∀ j, j < r2.toNat → (dOff + 8).toNat + j * 8 + 7 < d2.size)
        (hz1 : d1.size < USize.size) (hz2 : d2.size < USize.size),
        copySliceUAux srcHi d1 (sOff + 8) (dOff + 8) r1 hs1 hd1 hsrcSz hz1 =
        copySliceUAux srcHi d2 (sOff + 8) (dOff + 8) r2 hs2 hd2 hsrcSz hz2 := by
      intro d1 d2 hdEq r1 r2 hrEq _ _ _ _ _ _; subst hdEq; subst hrEq; rfl
    have hih := copySliceUAux_eq_copySliceAux srcHi srcBase
      (slotSet dstHi (dstBase + i)
        (slotGet srcHi (srcBase + i)
            (by unfold SlotOk; rw [u16_add_toNat hsumS]; exact hsrc.2 i.toNat (by omega)) hsrcSz)
        (by unfold SlotOk; rw [u16_add_toNat hsumD]; exact hdst.2 i.toNat (by omega)) hdstSz)
      dstBase count (i + 1) (rem - 1) hsrc
      ⟨hdst.1, fun j hj => by rw [slotSet_size]; exact hdst.2 j hj⟩
      hsrcSz (by rw [slotSet_size]; exact hdstSz)
      (by omega)
      (sOff + 8) (dOff + 8) hs8 hd8
      (fun j hj => by
        rw [hs8, hi1]
        have := hsrc.2 (i.toNat + 1 + j)
          (by rw [UInt16.toNat_toUSize, u16_sub_one_toNat h0] at hj; omega)
        omega)
      (fun j hj => by
        rw [hd8, hi1, slotSet_size]
        have := hdst.2 (i.toNat + 1 + j)
          (by rw [UInt16.toNat_toUSize, u16_sub_one_toNat h0] at hj; omega)
        omega)
    exact (hcongr _ _ hstepEq _ _ hremEq _ _ _ _ _ _).trans hih
termination_by rem.toNat
decreasing_by
  have : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz => h0 (UInt16.toNat.inj hz)
  rw [u16_sub_one_toNat h0]; omega

public theorem copySliceU_eq (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) :
    copySliceU srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz =
      copySlice srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz := by
  unfold copySliceU copySlice
  exact copySliceUAux_eq_copySliceAux srcHi srcBase dstHi dstBase count 0 count
    hsrc hdst hsrcSz hdstSz (by simp) (slotOff srcBase) (slotOff dstBase)
    (by simp [slotOff_toNat]) (by simp [slotOff_toNat]) _ _

public theorem copyWordU_step_ok {hi : ByteArray} {base count : UInt16} {k : Nat}
    (h : SliceOk hi base count) (hk : k < count.toNat) :
    (slotOff base + USize.ofNat (k * 8)).toNat + 7 < hi.size := by
  have hsum : base.toNat + k < 65536 := by have := h.1; omega
  rw [slotOff_add_mul8 hsum]
  exact h.2 k hk

public theorem copyWordU_off_ok {hi : ByteArray} {base count : UInt16} {k : Nat} {d : USize}
    (h : SliceOk hi base count) (hk : k < count.toNat) (hd : d.toNat = k * 8) :
    (slotOff base + d).toNat + 7 < hi.size := by
  have hsum : base.toNat + k < 65536 := by have := h.1; omega
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  rw [USize.toNat_add, slotOff_toNat, hd, Nat.mod_eq_of_lt (by omega)]
  have := h.2 k hk
  omega

public theorem copyWordU_off_ok_sz {hi hi0 : ByteArray} {base count : UInt16} {k : Nat} {d : USize}
    (hsz : hi.size = hi0.size) (h : SliceOk hi0 base count) (hk : k < count.toNat)
    (hd : d.toNat = k * 8) :
    (slotOff base + d).toNat + 7 < hi.size := by
  rw [hsz]; exact copyWordU_off_ok h hk hd

private theorem usize_const_toNat (n : Nat) (hn : n < 65536) :
    (USize.ofNat n).toNat = n := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  change n % USize.size = n
  exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : n < 2 ^ System.Platform.numBits))

public theorem usize_8_toNat : (8 : USize).toNat = 8 := usize_const_toNat 8 (by decide)
public theorem usize_16_toNat : (16 : USize).toNat = 16 := usize_const_toNat 16 (by decide)
public theorem usize_24_toNat : (24 : USize).toNat = 24 := usize_const_toNat 24 (by decide)
public theorem usize_32_toNat : (32 : USize).toNat = 32 := usize_const_toNat 32 (by decide)
public theorem usize_40_toNat : (40 : USize).toNat = 40 := usize_const_toNat 40 (by decide)

/-- Fixed-arity `call` arg-copy specialized inline for `count ∈ {0..6}` using single `USize` base
offsets (`sOff`, `dOff`) with `+ 8 * k` displacements and `USize`-offset `copySliceU` fallback. -/
@[expose, inline] public def copyArgsFast (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  if h0 : count == 0 then dstHi
  else
    let sOff := slotOff srcBase
    let dOff := slotOff dstBase
    if h1 : count == 1 then
      have hc : count = 1 := beq_iff_eq.mp h1
      copyWordU srcHi sOff dstHi dOff
        (by rw [slotOff_toNat]; exact by simpa using hsrc.2 0 (hc ▸ by decide))
        (by rw [slotOff_toNat]; exact by simpa using hdst.2 0 (hc ▸ by decide)) hsrcSz hdstSz
    else if h2 : count == 2 then
      have hc : count = 2 := beq_iff_eq.mp h2
      let d0 := copyWordU srcHi sOff dstHi dOff
        (by rw [slotOff_toNat]; exact by simpa using hsrc.2 0 (hc ▸ by decide))
        (by rw [slotOff_toNat]; exact by simpa using hdst.2 0 (hc ▸ by decide)) hsrcSz hdstSz
      copyWordU srcHi (sOff + 8) d0 (dOff + 8)
        (copyWordU_off_ok hsrc (k := 1) (hc ▸ by decide) usize_8_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk hdst) (k := 1) (hc ▸ by decide) usize_8_toNat)
        hsrcSz copyWordU_lt_usize
    else if h3 : count == 3 then
      have hc : count = 3 := beq_iff_eq.mp h3
      let d0 := copyWordU srcHi sOff dstHi dOff
        (by rw [slotOff_toNat]; exact by simpa using hsrc.2 0 (hc ▸ by decide))
        (by rw [slotOff_toNat]; exact by simpa using hdst.2 0 (hc ▸ by decide)) hsrcSz hdstSz
      let d1 := copyWordU srcHi (sOff + 8) d0 (dOff + 8)
        (copyWordU_off_ok hsrc (k := 1) (hc ▸ by decide) usize_8_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk hdst) (k := 1) (hc ▸ by decide) usize_8_toNat)
        hsrcSz copyWordU_lt_usize
      copyWordU srcHi (sOff + 16) d1 (dOff + 16)
        (copyWordU_off_ok hsrc (k := 2) (hc ▸ by decide) usize_16_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk (copyWordU_sliceOk hdst)) (k := 2)
          (hc ▸ by decide) usize_16_toNat)
        hsrcSz copyWordU_lt_usize
    else if h4 : count == 4 then
      have hc : count = 4 := beq_iff_eq.mp h4
      let d0 := copyWordU srcHi sOff dstHi dOff
        (by rw [slotOff_toNat]; exact by simpa using hsrc.2 0 (hc ▸ by decide))
        (by rw [slotOff_toNat]; exact by simpa using hdst.2 0 (hc ▸ by decide)) hsrcSz hdstSz
      let d1 := copyWordU srcHi (sOff + 8) d0 (dOff + 8)
        (copyWordU_off_ok hsrc (k := 1) (hc ▸ by decide) usize_8_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk hdst) (k := 1) (hc ▸ by decide) usize_8_toNat)
        hsrcSz copyWordU_lt_usize
      let d2 := copyWordU srcHi (sOff + 16) d1 (dOff + 16)
        (copyWordU_off_ok hsrc (k := 2) (hc ▸ by decide) usize_16_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk (copyWordU_sliceOk hdst)) (k := 2)
          (hc ▸ by decide) usize_16_toNat)
        hsrcSz copyWordU_lt_usize
      copyWordU srcHi (sOff + 24) d2 (dOff + 24)
        (copyWordU_off_ok hsrc (k := 3) (hc ▸ by decide) usize_24_toNat)
        (copyWordU_off_ok
          (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk hdst)))
          (k := 3) (hc ▸ by decide) usize_24_toNat)
        hsrcSz copyWordU_lt_usize
    else if h5 : count == 5 then
      have hc : count = 5 := beq_iff_eq.mp h5
      let d0 := copyWordU srcHi sOff dstHi dOff
        (by rw [slotOff_toNat]; exact by simpa using hsrc.2 0 (hc ▸ by decide))
        (by rw [slotOff_toNat]; exact by simpa using hdst.2 0 (hc ▸ by decide)) hsrcSz hdstSz
      let d1 := copyWordU srcHi (sOff + 8) d0 (dOff + 8)
        (copyWordU_off_ok hsrc (k := 1) (hc ▸ by decide) usize_8_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk hdst) (k := 1) (hc ▸ by decide) usize_8_toNat)
        hsrcSz copyWordU_lt_usize
      let d2 := copyWordU srcHi (sOff + 16) d1 (dOff + 16)
        (copyWordU_off_ok hsrc (k := 2) (hc ▸ by decide) usize_16_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk (copyWordU_sliceOk hdst)) (k := 2)
          (hc ▸ by decide) usize_16_toNat)
        hsrcSz copyWordU_lt_usize
      let d3 := copyWordU srcHi (sOff + 24) d2 (dOff + 24)
        (copyWordU_off_ok hsrc (k := 3) (hc ▸ by decide) usize_24_toNat)
        (copyWordU_off_ok
          (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk hdst)))
          (k := 3) (hc ▸ by decide) usize_24_toNat)
        hsrcSz copyWordU_lt_usize
      copyWordU srcHi (sOff + 32) d3 (dOff + 32)
        (copyWordU_off_ok hsrc (k := 4) (hc ▸ by decide) usize_32_toNat)
        (copyWordU_off_ok
          (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk hdst))))
          (k := 4) (hc ▸ by decide) usize_32_toNat)
        hsrcSz copyWordU_lt_usize
    else if h6 : count == 6 then
      have hc : count = 6 := beq_iff_eq.mp h6
      let d0 := copyWordU srcHi sOff dstHi dOff
        (by rw [slotOff_toNat]; exact by simpa using hsrc.2 0 (hc ▸ by decide))
        (by rw [slotOff_toNat]; exact by simpa using hdst.2 0 (hc ▸ by decide)) hsrcSz hdstSz
      let d1 := copyWordU srcHi (sOff + 8) d0 (dOff + 8)
        (copyWordU_off_ok hsrc (k := 1) (hc ▸ by decide) usize_8_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk hdst) (k := 1) (hc ▸ by decide) usize_8_toNat)
        hsrcSz copyWordU_lt_usize
      let d2 := copyWordU srcHi (sOff + 16) d1 (dOff + 16)
        (copyWordU_off_ok hsrc (k := 2) (hc ▸ by decide) usize_16_toNat)
        (copyWordU_off_ok (copyWordU_sliceOk (copyWordU_sliceOk hdst)) (k := 2)
          (hc ▸ by decide) usize_16_toNat)
        hsrcSz copyWordU_lt_usize
      let d3 := copyWordU srcHi (sOff + 24) d2 (dOff + 24)
        (copyWordU_off_ok hsrc (k := 3) (hc ▸ by decide) usize_24_toNat)
        (copyWordU_off_ok
          (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk hdst)))
          (k := 3) (hc ▸ by decide) usize_24_toNat)
        hsrcSz copyWordU_lt_usize
      let d4 := copyWordU srcHi (sOff + 32) d3 (dOff + 32)
        (copyWordU_off_ok hsrc (k := 4) (hc ▸ by decide) usize_32_toNat)
        (copyWordU_off_ok
          (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk hdst))))
          (k := 4) (hc ▸ by decide) usize_32_toNat)
        hsrcSz copyWordU_lt_usize
      copyWordU srcHi (sOff + 40) d4 (dOff + 40)
        (copyWordU_off_ok hsrc (k := 5) (hc ▸ by decide) usize_40_toNat)
        (copyWordU_off_ok
          (copyWordU_sliceOk
            (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk (copyWordU_sliceOk hdst)))))
          (k := 5) (hc ▸ by decide) usize_40_toNat)
        hsrcSz copyWordU_lt_usize
    else
      copySliceU srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz

/-- Fixed-arity `ret` value-copy specialized inline for `count ∈ {1, 0, 2}` using `USize` offsets
and `copySliceU` fallback. -/
@[expose, inline] public def copyRetFast (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : ByteArray :=
  if h1 : count == 1 then
    have hc : count = 1 := beq_iff_eq.mp h1
    copyWordU srcHi (slotOff srcBase) dstHi (slotOff dstBase)
      (by rw [slotOff_toNat]; exact by simpa using hsrc.2 0 (hc ▸ by decide))
      (by rw [slotOff_toNat]; exact by simpa using hdst.2 0 (hc ▸ by decide)) hsrcSz hdstSz
  else if h0 : count == 0 then dstHi
  else if h2 : count == 2 then
    have hc : count = 2 := beq_iff_eq.mp h2
    let sOff := slotOff srcBase
    let dOff := slotOff dstBase
    let d0 := copyWordU srcHi sOff dstHi dOff
      (by rw [slotOff_toNat]; exact by simpa using hsrc.2 0 (hc ▸ by decide))
      (by rw [slotOff_toNat]; exact by simpa using hdst.2 0 (hc ▸ by decide)) hsrcSz hdstSz
    copyWordU srcHi (sOff + 8) d0 (dOff + 8)
      (copyWordU_off_ok hsrc (k := 1) (hc ▸ by decide) usize_8_toNat)
      (copyWordU_off_ok (copyWordU_sliceOk hdst) (k := 1) (hc ▸ by decide) usize_8_toNat)
      hsrcSz copyWordU_lt_usize
  else
    copySliceU srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz

private theorem copySliceAux_step (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) (hne : rem ≠ 0) :
    copySliceAux srcHi srcBase dstHi dstBase count i rem hsrc hdst hsrcSz hdstSz hir =
      let hk : i.toNat < count.toNat := by
        have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun h0 => hne (by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0)
        omega
      let d' := copyAt srcHi srcBase dstHi dstBase count i hsrc hdst hsrcSz hdstSz hk
      have hir' : (i + 1).toNat + (rem - 1).toNat = count.toNat := by
        have h1 : (1 : UInt16).toNat = 1 := rfl
        have hcnt : count.toNat < 65536 := count.toBitVec.isLt
        have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun h0 => hne (by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0)
        have hi1 : (i + 1).toNat = i.toNat + 1 := u16_add_toNat (by omega)
        have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
        omega
      copySliceAux srcHi srcBase d' dstBase count (i + 1) (rem - 1)
        hsrc copyAt_sliceOk hsrcSz copyAt_lt_usize hir' := by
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
  subst hdEq; subst hsOff; subst hdOff; rfl

private theorem slotOff_add_disp_eq {base count k : UInt16} {d : USize}
    (h : base.toNat + count.toNat ≤ 65536) (hk : k.toNat < count.toNat)
    (hd : d.toNat = k.toNat * 8) :
    slotOff base + d = slotOff (base + k) := by
  have hsum : base.toNat + k.toNat < 65536 := by omega
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  apply USize.toNat.inj
  rw [USize.toNat_add, slotOff_toNat, hd, Nat.mod_eq_of_lt (by omega), slotOff_toNat,
    u16_add_toNat hsum]
  omega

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
  by_cases h0 : count = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceDIte]
    unfold copySlice
    exact (copySliceAux_zero srcHi srcBase dstHi dstBase 0 0 0 hsrc hdst hsrcSz hdstSz _ rfl).symm
  · have hb0 : (count == 0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceDIte]
    by_cases h1 : count = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceDIte]
      unfold copySlice
      rw [copySliceAux_step (hne := by decide), copySliceAux_zero (hz := by decide)]
      exact copyWordU_eq_copyAt_step rfl
        (slotOff_zero_add_eq srcBase) (slotOff_zero_add_eq dstBase) _ _
    · have hb1 : (count == 1) = false := beq_false_of_ne h1
      simp only [hb1, Bool.false_eq_true, ↓reduceDIte]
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
          by_cases h4 : count = 4
          · subst h4
            simp only [beq_self_eq_true, ↓reduceDIte]
            unfold copySlice
            rw [copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
              copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
              copySliceAux_zero (hz := by decide)]
            refine copyWordU_eq_copyAt_step ?_
              (slotOff_add_disp_eq (k := 3) hsrc.1 (by decide) usize_24_toNat)
              (slotOff_add_disp_eq (k := 3) hdst.1 (by decide) usize_24_toNat) _ _
            refine copyWordU_eq_copyAt_step ?_
              (slotOff_add_disp_eq (k := 2) hsrc.1 (by decide) usize_16_toNat)
              (slotOff_add_disp_eq (k := 2) hdst.1 (by decide) usize_16_toNat) _ _
            refine copyWordU_eq_copyAt_step ?_
              (slotOff_add_disp_eq (k := 1) hsrc.1 (by decide) usize_8_toNat)
              (slotOff_add_disp_eq (k := 1) hdst.1 (by decide) usize_8_toNat) _ _
            exact copyWordU_eq_copyAt_step rfl
              (slotOff_zero_add_eq srcBase) (slotOff_zero_add_eq dstBase) _ _
          · have hb4 : (count == 4) = false := beq_false_of_ne h4
            simp only [hb4, Bool.false_eq_true, ↓reduceDIte]
            by_cases h5 : count = 5
            · subst h5
              simp only [beq_self_eq_true, ↓reduceDIte]
              unfold copySlice
              rw [copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
                copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
                copySliceAux_step (hne := by decide), copySliceAux_zero (hz := by decide)]
              refine copyWordU_eq_copyAt_step ?_
                (slotOff_add_disp_eq (k := 4) hsrc.1 (by decide) usize_32_toNat)
                (slotOff_add_disp_eq (k := 4) hdst.1 (by decide) usize_32_toNat) _ _
              refine copyWordU_eq_copyAt_step ?_
                (slotOff_add_disp_eq (k := 3) hsrc.1 (by decide) usize_24_toNat)
                (slotOff_add_disp_eq (k := 3) hdst.1 (by decide) usize_24_toNat) _ _
              refine copyWordU_eq_copyAt_step ?_
                (slotOff_add_disp_eq (k := 2) hsrc.1 (by decide) usize_16_toNat)
                (slotOff_add_disp_eq (k := 2) hdst.1 (by decide) usize_16_toNat) _ _
              refine copyWordU_eq_copyAt_step ?_
                (slotOff_add_disp_eq (k := 1) hsrc.1 (by decide) usize_8_toNat)
                (slotOff_add_disp_eq (k := 1) hdst.1 (by decide) usize_8_toNat) _ _
              exact copyWordU_eq_copyAt_step rfl
                (slotOff_zero_add_eq srcBase) (slotOff_zero_add_eq dstBase) _ _
            · have hb5 : (count == 5) = false := beq_false_of_ne h5
              simp only [hb5, Bool.false_eq_true, ↓reduceDIte]
              by_cases h6 : count = 6
              · subst h6
                simp only [beq_self_eq_true, ↓reduceDIte]
                unfold copySlice
                rw [copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
                  copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
                  copySliceAux_step (hne := by decide), copySliceAux_step (hne := by decide),
                  copySliceAux_zero (hz := by decide)]
                refine copyWordU_eq_copyAt_step ?_
                  (slotOff_add_disp_eq (k := 5) hsrc.1 (by decide) usize_40_toNat)
                  (slotOff_add_disp_eq (k := 5) hdst.1 (by decide) usize_40_toNat) _ _
                refine copyWordU_eq_copyAt_step ?_
                  (slotOff_add_disp_eq (k := 4) hsrc.1 (by decide) usize_32_toNat)
                  (slotOff_add_disp_eq (k := 4) hdst.1 (by decide) usize_32_toNat) _ _
                refine copyWordU_eq_copyAt_step ?_
                  (slotOff_add_disp_eq (k := 3) hsrc.1 (by decide) usize_24_toNat)
                  (slotOff_add_disp_eq (k := 3) hdst.1 (by decide) usize_24_toNat) _ _
                refine copyWordU_eq_copyAt_step ?_
                  (slotOff_add_disp_eq (k := 2) hsrc.1 (by decide) usize_16_toNat)
                  (slotOff_add_disp_eq (k := 2) hdst.1 (by decide) usize_16_toNat) _ _
                refine copyWordU_eq_copyAt_step ?_
                  (slotOff_add_disp_eq (k := 1) hsrc.1 (by decide) usize_8_toNat)
                  (slotOff_add_disp_eq (k := 1) hdst.1 (by decide) usize_8_toNat) _ _
                exact copyWordU_eq_copyAt_step rfl
                  (slotOff_zero_add_eq srcBase) (slotOff_zero_add_eq dstBase) _ _
              · have hb6 : (count == 6) = false := beq_false_of_ne h6
                simp only [hb6, Bool.false_eq_true, ↓reduceDIte]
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
        exact copySliceU_eq srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz

/-! ## 6. Byte-Prefix Refinement & Frame-Pool Equivalence (`BytePrefix`) -/

/-- Byte-level prefix relation `a ≤ b` allowing pooled frames `b` to exceed `a.size`
(`b.size ≥ numSlots * 8`) while agreeing byte-for-byte on `[0 .. a.size)`. -/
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

public theorem BytePrefix.slotOk {a b : ByteArray} (hp : BytePrefix a b) {s : Slot}
    (hs : SlotOk a s) : SlotOk b s := by
  unfold SlotOk at hs ⊢
  have := hp.1
  omega

public theorem BytePrefix.sliceOk {a b : ByteArray} (hp : BytePrefix a b) {base count : UInt16}
    (hs : SliceOk a base count) : SliceOk b base count :=
  ⟨hs.1, fun i hi => by have := hp.1; have := hs.2 i hi; omega⟩

public theorem BytePrefix.get_eq {a b : ByteArray} (hp : BytePrefix a b) {s : Slot}
    (ha : SlotOk a s) (hb : SlotOk b s)
    (hsza : a.size < USize.size) (hszb : b.size < USize.size) :
    slotGet b s hb hszb = slotGet a s ha hsza := by
  unfold slotGet ld8
  rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
  have hoffa : (slotOff s).toNat + 7 < a.size := by rw [slotOff_toNat]; exact ha
  have heq0 : ∀ (h2 : (slotOff s).toNat < b.size),
      b[(slotOff s).toNat]'h2 = a[(slotOff s).toNat]'(by omega) :=
    fun h2 => (hp.2.2 _ (by omega) h2).symm
  have heq : ∀ (k : Nat) (hk : k < 8) (h2 : (slotOff s).toNat + k < b.size),
      b[(slotOff s).toNat + k]'h2 = a[(slotOff s).toNat + k]'(by omega) :=
    fun k hk h2 => (hp.2.2 _ (by omega) h2).symm
  rw [heq0, heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
    heq 4 (by omega), heq 5 (by omega), heq 6 (by omega), heq 7 (by omega)]

public theorem BytePrefix.set_pres {a b : ByteArray} (hp : BytePrefix a b) {s : Slot}
    (v : UInt64) (ha : SlotOk a s) (hb : SlotOk b s)
    (hsza : a.size < USize.size) (hszb : b.size < USize.size) :
    BytePrefix (slotSet a s v ha hsza) (slotSet b s v hb hszb) := by
  unfold slotSet st8
  refine ⟨?_, ?_, fun j hj1 hj2 => ?_⟩
  · rw [ByteArray.size_usetUInt64LE, ByteArray.size_usetUInt64LE]; exact hp.1
  · rw [ByteArray.size_usetUInt64LE]; exact hp.2.1
  · rw [ByteArray.getElem_usetUInt64LE, ByteArray.getElem_usetUInt64LE]
    split
    · rfl
    · exact hp.2.2 j _ _

private theorem readSliceAux_of_prefix {a b : ByteArray} (hp : BytePrefix a b)
    (base count i rem : UInt16)
    (ha : SliceOk a base count) (hb : SliceOk b base count)
    (hsza : a.size < USize.size) (hszb : b.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) :
    readSliceAux b base count i rem hb hszb hir =
      readSliceAux a base count i rem ha hsza hir := by
  unfold readSliceAux
  split
  · rfl
  · next hrem =>
    have hne : rem ≠ 0 := by simpa using hrem
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun h0 => hne (by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0)
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
    dsimp only
    congr 1
    · exact hp.get_eq _ _ hsza hszb
    · exact readSliceAux_of_prefix hp base count (i + 1) (rem - 1) ha hb hsza hszb _
termination_by rem.toNat
decreasing_by omega

public theorem BytePrefix.readSlice_eq {a b : ByteArray} (hp : BytePrefix a b)
    (base count : UInt16) (ha : SliceOk a base count) (hb : SliceOk b base count)
    (hsza : a.size < USize.size) (hszb : b.size < USize.size) :
    readSlice b base count hb hszb = readSlice a base count ha hsza :=
  readSliceAux_of_prefix hp base count 0 count ha hb hsza hszb (by simp)

private theorem copyAt_prefix {srcA srcB dstA dstB : ByteArray}
    (hsrcP : BytePrefix srcA srcB) (hdstP : BytePrefix dstA dstB)
    (srcBase dstBase count k : UInt16)
    (hsrcA : SliceOk srcA srcBase count) (hsrcB : SliceOk srcB srcBase count)
    (hdstA : SliceOk dstA dstBase count) (hdstB : SliceOk dstB dstBase count)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hdstSzA : dstA.size < USize.size) (hdstSzB : dstB.size < USize.size)
    (hk : k.toNat < count.toNat) :
    BytePrefix
      (copyAt srcA srcBase dstA dstBase count k hsrcA hdstA hsrcSzA hdstSzA hk)
      (copyAt srcB srcBase dstB dstBase count k hsrcB hdstB hsrcSzB hdstSzB hk) := by
  unfold copyAt
  rw [hsrcP.get_eq (slice_slotOk hsrcA hk) (slice_slotOk hsrcB hk) hsrcSzA hsrcSzB]
  exact hdstP.set_pres _ _ _ hdstSzA hdstSzB

private theorem copySliceAux_prefix {srcA srcB dstA dstB : ByteArray}
    (hsrcP : BytePrefix srcA srcB) (hdstP : BytePrefix dstA dstB)
    (srcBase dstBase count i rem : UInt16)
    (hsrcA : SliceOk srcA srcBase count) (hsrcB : SliceOk srcB srcBase count)
    (hdstA : SliceOk dstA dstBase count) (hdstB : SliceOk dstB dstBase count)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hdstSzA : dstA.size < USize.size) (hdstSzB : dstB.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) :
    BytePrefix
      (copySliceAux srcA srcBase dstA dstBase count i rem hsrcA hdstA hsrcSzA hdstSzA hir)
      (copySliceAux srcB srcBase dstB dstBase count i rem hsrcB hdstB hsrcSzB hdstSzB hir) := by
  unfold copySliceAux
  split
  · exact hdstP
  · next hrem =>
    have hne : rem ≠ 0 := by simpa using hrem
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun h0 => hne (by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0)
    have hlt : i.toNat < count.toNat := by omega
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
    dsimp only
    have hdstP' := copyAt_prefix hsrcP hdstP srcBase dstBase count i
      hsrcA hsrcB hdstA hdstB hsrcSzA hsrcSzB hdstSzA hdstSzB hlt
    exact copySliceAux_prefix hsrcP hdstP' srcBase dstBase count (i + 1) (rem - 1)
      hsrcA hsrcB _ _ hsrcSzA hsrcSzB _ _ _
termination_by rem.toNat
decreasing_by omega

public theorem BytePrefix.copySlice_pres {srcA srcB dstA dstB : ByteArray}
    (hsrcP : BytePrefix srcA srcB) (hdstP : BytePrefix dstA dstB)
    (srcBase dstBase count : UInt16)
    (hsrcA : SliceOk srcA srcBase count) (hsrcB : SliceOk srcB srcBase count)
    (hdstA : SliceOk dstA dstBase count) (hdstB : SliceOk dstB dstBase count)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hdstSzA : dstA.size < USize.size) (hdstSzB : dstB.size < USize.size) :
    BytePrefix
      (copySlice srcA srcBase dstA dstBase count hsrcA hdstA hsrcSzA hdstSzA)
      (copySlice srcB srcBase dstB dstBase count hsrcB hdstB hsrcSzB hdstSzB) := by
  unfold copySlice
  exact copySliceAux_prefix hsrcP hdstP srcBase dstBase count 0 count
    hsrcA hsrcB hdstA hdstB hsrcSzA hsrcSzB hdstSzA hdstSzB (by simp)

/-! ## 7. Free-List `ByteArray` Frame Pool (`allocFromPool`) -/

/-- Result of frame-pool lookup on `call` (`hit` decrements `poolLen`, `miss` keeps it). -/
public inductive AllocRes where
  | hit (buf : ByteArray) (pool : List ByteArray)
  | miss (buf : ByteArray) (pool : List ByteArray)

@[expose] public def AllocRes.buf : AllocRes → ByteArray
  | .hit b _ | .miss b _ => b

@[expose] public def AllocRes.pool : AllocRes → List ByteArray
  | .hit _ p | .miss _ p => p

/-- Borrowed scan checking whether `pool` contains any buffer with `need ≤ b.usize`. -/
@[expose] public def hasFitBuf (need : USize) : List ByteArray → Bool
  | [] => false
  | b :: bs => if need ≤ b.usize then true else hasFitBuf need bs

/-- Pop the first buffer with `need ≤ b.usize` from `pool`. -/
@[expose] public def takeFitBuf (need : USize) :
    (pool : List ByteArray) → hasFitBuf need pool = true → ByteArray × List ByteArray
  | [], h => by cases h
  | b :: bs, h =>
    if hfit : need ≤ b.usize then
      (b, bs)
    else
      have h' : hasFitBuf need bs = true := by
        unfold hasFitBuf at h
        simp only [hfit, ↓reduceIte] at h
        exact h
      let res := takeFitBuf need bs h'
      (res.1, b :: res.2)

/-- Allocate or recycle a zeroed flat `ByteArray` frame for `numSlots` 64-bit slots.
Recycled buffers (`numSlots ≤ 256`, `size ≥ numSlots * 8`) are zeroed in-place across
`[0 .. numSlots * 8)` via `regsZeros.copySlice 0 b 0 need false` (`1` C `memcpy`, `RC = 1`). -/
@[expose, inline] public def allocFromPool (pool : List ByteArray) (numSlots : UInt16) :
    AllocRes :=
  if numSlots == 0 then
    .miss ByteArray.empty pool
  else if numSlots ≤ 256 then
    let needU := slotOff numSlots
    let need := (numSlots.toUInt32 <<< 3).toNat
    match pool with
    | [] => .miss (initRegs numSlots) []
    | b :: rest =>
      if needU ≤ b.usize then
        .hit (regsZeros.copySlice 0 b 0 need false) rest
      else if hfit : hasFitBuf needU rest then
        let res := takeFitBuf needU rest hfit
        .hit (regsZeros.copySlice 0 res.1 0 need false) (b :: res.2)
      else
        .miss (initRegs numSlots) (b :: rest)
  else
    .miss (initRegs numSlots) pool

public theorem allocFromPool_nil (numSlots : UInt16) :
    (allocFromPool [] numSlots).buf = initRegs numSlots ∧
    (allocFromPool [] numSlots).pool = [] := by
  unfold allocFromPool
  by_cases h0 : numSlots = 0
  · subst h0; simp [AllocRes.buf, AllocRes.pool]; rfl
  · have hb0 : (numSlots == 0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    split <;> simp [AllocRes.buf, AllocRes.pool]

private theorem copySlice_regsZeros_size (b : ByteArray) (need : Nat)
    (hnz : need ≤ regsZeros.size) (hnb : need ≤ b.size) :
    (regsZeros.copySlice 0 b 0 need false).size = b.size := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
  change min 0 b.size - 0 + (min (0 + need) regsZeros.size - 0) +
    (min b.size b.size - (0 + min need (regsZeros.data.size - 0))) = b.size
  have hds : regsZeros.data.size = regsZeros.size := rfl
  omega

private theorem copySlice_regsZeros_zero (b : ByteArray) (need : Nat)
    (hnz : need ≤ regsZeros.size) (hnb : need ≤ b.size) :
    ∀ i (hi : i < need),
      (regsZeros.copySlice 0 b 0 need false)[i]'(by
        rw [copySlice_regsZeros_size b need hnz hnb]; omega) = 0 := by
  intro i hi
  have heq : regsZeros.copySlice 0 b 0 need false =
      b.extract 0 0 ++ regsZeros.extract 0 (0 + need) ++
        b.extract (0 + min need (regsZeros.data.size - 0)) b.data.size :=
    ByteArray.copySlice_eq_append (src := regsZeros) (srcOff := 0) (dest := b)
      (destOff := 0) (len := need) (exact := false)
  have hsz0 : (b.extract 0 0).size = 0 := by rw [ByteArray.size_extract]; omega
  have hsz1 : (regsZeros.extract 0 (0 + need)).size = need := by
    rw [ByteArray.size_extract]; omega
  have hsz01 : (b.extract 0 0 ++ regsZeros.extract 0 (0 + need)).size = need := by
    rw [ByteArray.size_append, hsz0, hsz1, Nat.zero_add]
  have hi_app : i < (b.extract 0 0 ++ regsZeros.extract 0 (0 + need) ++
      b.extract (0 + min need (regsZeros.data.size - 0)) b.data.size).size := by
    rw [← heq, copySlice_regsZeros_size b need hnz hnb]; omega
  have hi01 : i < (b.extract 0 0 ++ regsZeros.extract 0 (0 + need)).size := by omega
  simp only [heq]
  rw [ByteArray.getElem_append_left hi01]
  rw [ByteArray.getElem_append_right (by omega)]
  simp only [hsz0, Nat.sub_zero, ByteArray.getElem_extract, Nat.zero_add]
  exact regsZeros_zero _ (by omega)

private theorem takeFitBuf_spec (need : USize) :
    ∀ (pool : List ByteArray) (h : hasFitBuf need pool = true),
      (∀ x ∈ pool, x.size < USize.size) →
      need.toNat ≤ (takeFitBuf need pool h).1.size ∧
      (takeFitBuf need pool h).1.size < USize.size ∧
      ∀ x ∈ (takeFitBuf need pool h).2, x.size < USize.size
  | [], h, _ => by cases h
  | b :: bs, h, hok => by
    unfold takeFitBuf
    split
    · next hfit =>
      have hb_sz : b.size < USize.size := hok b (by simp)
      have hbu : b.usize.toNat = b.size := by
        simp [ByteArray.usize, Nat.mod_eq_of_lt hb_sz]
      have hle : need.toNat ≤ b.size := by
        rw [← hbu]; exact USize.le_iff_toNat_le.mp hfit
      exact ⟨hle, hb_sz, fun x hx => hok x (List.mem_cons_of_mem b hx)⟩
    · next hfit =>
      dsimp only
      have ih := takeFitBuf_spec need bs (by
        unfold hasFitBuf at h; simp only [hfit, ↓reduceIte] at h; exact h)
        fun x hx => hok x (List.mem_cons_of_mem b hx)
      refine ⟨ih.1, ih.2.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hok x (by simp)
      · exact ih.2.2 x hx'

private theorem copySlice_zeros_prefix (b : ByteArray) (numSlots : UInt16)
    (hle256 : numSlots ≤ 256) (hsz : b.size < USize.size)
    (hfit : (slotOff numSlots).toNat ≤ b.size) :
    BytePrefix (initRegs numSlots)
      (regsZeros.copySlice 0 b 0 (numSlots.toUInt32 <<< 3).toNat false) := by
  have hnb : (numSlots.toUInt32 <<< 3).toNat = numSlots.toNat * 8 := u16_shl3_toNat numSlots
  have h256 : numSlots.toNat ≤ 256 := hle256
  have hnz : (numSlots.toUInt32 <<< 3).toNat ≤ regsZeros.size := by
    rw [regsZeros_size, hnb]; omega
  have hle_b : (numSlots.toUInt32 <<< 3).toNat ≤ b.size := by
    rw [hnb]; rw [slotOff_toNat] at hfit; exact hfit
  have hres_sz : (regsZeros.copySlice 0 b 0 (numSlots.toUInt32 <<< 3).toNat false).size = b.size :=
    copySlice_regsZeros_size b _ hnz hle_b
  refine ⟨?_, ?_, fun i hi1 hi2 => ?_⟩
  · rw [initRegs_size, hres_sz]; rw [slotOff_toNat] at hfit; exact hfit
  · rw [hres_sz]; exact hsz
  · have hi_nb : i < (numSlots.toUInt32 <<< 3).toNat := by
      rw [hnb, ← initRegs_size numSlots]; exact hi1
    have hinit0 : (initRegs numSlots)[i]'hi1 = 0 := by
      have heq : (initRegs numSlots).data = (zeroBytes (numSlots.toNat * 8)).data :=
        congrArg ByteArray.data (initRegs_eq_zeroBytes numSlots)
      have hhi : i < (zeroBytes (numSlots.toNat * 8)).data.size := by
        rw [← heq]; exact hi1
      have h0 : (zeroBytes (numSlots.toNat * 8)).data[i]'hhi = 0 := Array.getElem_replicate ..
      have hsame : ∀ (xs ys : Array UInt8) (_ : xs = ys) (h1 : i < xs.size) (h2 : i < ys.size),
          xs[i]'h1 = ys[i]'h2 := by
        intro xs ys hxy h1 h2; subst hxy; rfl
      exact (hsame _ _ heq hi1 hhi).trans h0
    rw [hinit0]
    exact (copySlice_regsZeros_zero b _ hnz hle_b i hi_nb).symm

public theorem allocFromPool_spec {pool : List ByteArray}
    (hok : ∀ x ∈ pool, x.size < USize.size) (numSlots : UInt16) :
    BytePrefix (initRegs numSlots) (allocFromPool pool numSlots).buf ∧
    ∀ x ∈ (allocFromPool pool numSlots).pool, x.size < USize.size := by
  unfold allocFromPool
  by_cases h0 : numSlots = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, AllocRes.buf, AllocRes.pool]
    have hinit0 : initRegs 0 = ByteArray.empty := by unfold initRegs; rfl
    rw [hinit0]
    have hempty_sz : ByteArray.empty.size = 0 := rfl
    have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
    exact ⟨BytePrefix.refl (by rw [hempty_sz]; omega), hok⟩
  · have hb0 : (numSlots == 0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    by_cases h256 : numSlots ≤ 256
    · simp only [h256, ↓reduceIte]
      cases pool with
      | nil =>
        simp only [AllocRes.buf, AllocRes.pool]
        exact ⟨BytePrefix.refl (initRegs_lt_usize numSlots), fun _ hx => by cases hx⟩
      | cons b rest =>
        dsimp only
        by_cases hfit1 : slotOff numSlots ≤ b.usize
        · simp only [hfit1, ↓reduceIte, AllocRes.buf, AllocRes.pool]
          have hbsz : b.size < USize.size := hok b (by simp)
          have hbu : b.usize.toNat = b.size := by
            simp [ByteArray.usize, Nat.mod_eq_of_lt hbsz]
          have hle : (slotOff numSlots).toNat ≤ b.size := by
            rw [← hbu]; exact USize.le_iff_toNat_le.mp hfit1
          exact ⟨copySlice_zeros_prefix b numSlots h256 hbsz hle,
            fun x hx => hok x (List.mem_cons_of_mem b hx)⟩
        · simp only [hfit1, ↓reduceIte]
          by_cases hfit2 : hasFitBuf (slotOff numSlots) rest = true
          · simp only [hfit2, ↓reduceDIte, AllocRes.buf, AllocRes.pool]
            have hrest_ok : ∀ x ∈ rest, x.size < USize.size :=
              fun x hx => hok x (List.mem_cons_of_mem b hx)
            have ht := takeFitBuf_spec (slotOff numSlots) rest hfit2 hrest_ok
            refine ⟨copySlice_zeros_prefix _ numSlots h256 ht.2.1 ht.1, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hok x (by simp)
            · exact ht.2.2 x hx'
          · simp only [hfit2, Bool.false_eq_true, ↓reduceDIte, AllocRes.buf, AllocRes.pool]
            exact ⟨BytePrefix.refl (initRegs_lt_usize numSlots), hok⟩
    · simp only [h256, ↓reduceIte, AllocRes.buf, AllocRes.pool]
      exact ⟨BytePrefix.refl (initRegs_lt_usize numSlots), hok⟩

end Frame

/-- Linear execution outcome handing flat frame `hi` and memory `mem` back on BOTH
success (`.ok ex hi' mem'`) and fallback (`.fallback hi' mem'`) so `stepPackLimbStd`
owns `hi` and `mem` linearly without `lean_inc_ref` COW cloning. -/
public inductive KernelLinOut (exTy : Type) where
  | ok (ex : exTy) (hi mem : ByteArray)
  | fallback (hi mem : ByteArray)

end LeanQbe.T.FastInterp
