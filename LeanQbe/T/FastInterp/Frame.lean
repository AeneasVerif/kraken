/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Mem

/-!
# FastInterp Register File & Spill Frame (`LeanQbe.T.FastInterp.Frame`)

Concrete register/spill frame representation for FastInterp:
- `R16`: 16-field unboxed `UInt64` scalar structure for slots `0..15`, with `@[inline] R16.get` and
  `@[inline] R16.set` (in-place update when `RC = 1`).
- Spill `ByteArray` for slots `≥ 16` (8 bytes little-endian per spill slot via zero-branch
  `Mem.ld8` / `Mem.st8`).
- `Frame.get`, `Frame.set`, `Frame.withSet`, `Frame.initSpill`, `Frame.readSlice`,
  `Frame.copySlice`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Unboxed 16-Register Scalar Bank (`R16`) -/

/-- 16 unboxed `UInt64` scalar register slots (`0..15`), updated in place when exclusive. -/
public structure R16 where
  r0 : UInt64
  r1 : UInt64
  r2 : UInt64
  r3 : UInt64
  r4 : UInt64
  r5 : UInt64
  r6 : UInt64
  r7 : UInt64
  r8 : UInt64
  r9 : UInt64
  r10 : UInt64
  r11 : UInt64
  r12 : UInt64
  r13 : UInt64
  r14 : UInt64
  r15 : UInt64
  deriving Inhabited, Repr

/-- Zero-initialized 16-register bank. -/
@[expose] public def R16.zero : R16 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Read slot `i < 16` from `R16` (returns `0` if `i ≥ 16`). -/
@[expose, inline] public def R16.get (r : R16) (i : UInt16) : UInt64 :=
  match i with
  | 0 => r.r0
  | 1 => r.r1
  | 2 => r.r2
  | 3 => r.r3
  | 4 => r.r4
  | 5 => r.r5
  | 6 => r.r6
  | 7 => r.r7
  | 8 => r.r8
  | 9 => r.r9
  | 10 => r.r10
  | 11 => r.r11
  | 12 => r.r12
  | 13 => r.r13
  | 14 => r.r14
  | 15 => r.r15
  | _ => 0

/-- Write slot `i < 16` in `R16` (identity if `i ≥ 16`). -/
@[expose, inline] public def R16.set (r : R16) (i : UInt16) (v : UInt64) : R16 :=
  match i with
  | 0 => { r with r0 := v }
  | 1 => { r with r1 := v }
  | 2 => { r with r2 := v }
  | 3 => { r with r3 := v }
  | 4 => { r with r4 := v }
  | 5 => { r with r5 := v }
  | 6 => { r with r6 := v }
  | 7 => { r with r7 := v }
  | 8 => { r with r8 := v }
  | 9 => { r with r9 := v }
  | 10 => { r with r10 := v }
  | 11 => { r with r11 := v }
  | 12 => { r with r12 := v }
  | 13 => { r with r13 := v }
  | 14 => { r with r14 := v }
  | 15 => { r with r15 := v }
  | _ => r

/-- Non-inlined `R16.set` variant for cold instructions to keep generated C compact. -/
@[expose, noinline] public def R16.setCold (r : R16) (i : UInt16) (v : UInt64) : R16 :=
  r.set i v

/-! ## 2. Spill Bounds Predicates & `USize` Offset Arithmetic -/

namespace Frame

/-- Bounds invariant for accessing slot `s` in spill buffer `hi`. -/
@[expose] public def SlotOk (hi : ByteArray) (s : Slot) : Prop :=
  16 ≤ s.toNat → (s.toNat - 16) * 8 + 7 < hi.size

/-- Bounds invariant for a contiguous slice `[base, base + count)` in spill buffer `hi`. -/
@[expose] public def SliceOk (hi : ByteArray) (base count : UInt16) : Prop :=
  base.toNat + count.toNat ≤ 65536 ∧
    ∀ i : Nat, i < count.toNat → 16 ≤ base.toNat + i →
      (base.toNat + i - 16) * 8 + 7 < hi.size

/-- Byte offset in `hi` for spill slot `s ≥ 16`. -/
@[expose, inline] public def spillOff (s : UInt16) : USize :=
  (s - 16).toUSize * 8

public theorem u16_not_lt_16 {s : UInt16} (h : ¬ s < 16) : 16 ≤ s.toNat :=
  UInt16.not_lt.mp h

private theorem spillOff_toNat {s : UInt16} (hs : 16 ≤ s.toNat) :
    (spillOff s).toNat = (s.toNat - 16) * 8 := by
  have h16lt : (16 : UInt16).toNat = 16 := rfl
  have hsub : (s - 16).toNat = s.toNat - 16 := by
    rw [UInt16.toNat_sub_of_le s 16 (by simpa [UInt16.le_iff_toNat_le] using hs), h16lt]
  have hs_lt : s.toNat < 65536 := s.toBitVec.isLt
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hsz_8 : 8 < 2 ^ System.Platform.numBits := by omega
  have hsz_mul : (s.toNat - 16) * 8 < 2 ^ System.Platform.numBits := by omega
  unfold spillOff
  rw [USize.toNat_mul, UInt16.toNat_toUSize, USize.toNat_ofNat, hsub,
    Nat.mod_eq_of_lt hsz_8, Nat.mod_eq_of_lt hsz_mul]

/-! ## 3. Spill Read / Write & Unified `Frame` API -/

/-- Read spill slot `s ≥ 16` from `hi` (8 bytes LE, zero runtime bounds checks). -/
@[expose, noinline] public def spillGet (hi : ByteArray) (s : UInt16)
    (hs : 16 ≤ s.toNat) (h : (s.toNat - 16) * 8 + 7 < hi.size)
    (hsz : hi.size < USize.size) : UInt64 :=
  have hoff : (spillOff s).toNat + 7 < hi.size := by rw [spillOff_toNat hs]; exact h
  ld8 hi (spillOff s) hoff hsz

/-- Write spill slot `s ≥ 16` in `hi` (8 bytes LE, zero runtime bounds checks). -/
@[expose, noinline] public def spillSet (hi : ByteArray) (s : UInt16) (v : UInt64)
    (hs : 16 ≤ s.toNat) (h : (s.toNat - 16) * 8 + 7 < hi.size)
    (hsz : hi.size < USize.size) : ByteArray :=
  have hoff : (spillOff s).toNat + 7 < hi.size := by rw [spillOff_toNat hs]; exact h
  st8 hi (spillOff s) v hoff hsz

private theorem uset_size_eq (ba : ByteArray) (i : USize) (b : UInt8)
    (h : i.toNat < ba.size) : (ba.uset i b h).size = ba.size :=
  Array.size_uset h

public theorem spillSet_size (hi : ByteArray) (s : UInt16) (v : UInt64)
    (hs : 16 ≤ s.toNat) (h : (s.toNat - 16) * 8 + 7 < hi.size)
    (hsz : hi.size < USize.size) :
    (spillSet hi s v hs h hsz).size = hi.size := by
  unfold spillSet st8
  dsimp only
  simp only [uset_size_eq]

/-- Read slot `s` from `(lo, hi)` using an erased spill bounds proof. -/
@[expose, inline] public def get (lo : R16) (hi : ByteArray) (s : Slot)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) : UInt64 :=
  if hs : s < 16 then
    lo.get s
  else
    have hs16 : 16 ≤ s.toNat := u16_not_lt_16 hs
    spillGet hi s hs16 (h hs16) hsz

/-- CPS write to slot `s` in `(lo, hi)` avoiding intermediate `Prod` boxing in hot loops. -/
@[expose, inline] public def withSet (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size)
    {α : Type} (k : R16 → (hi' : ByteArray) → hi'.size = hi.size → α) : α :=
  if hs : s < 16 then
    k (lo.set s v) hi rfl
  else
    have hs16 : 16 ≤ s.toNat := u16_not_lt_16 hs
    k lo (spillSet hi s v hs16 (h hs16) hsz) (spillSet_size hi s v hs16 (h hs16) hsz)

/-- Cold CPS write to slot `s` using non-inlined `R16.setCold`. -/
@[expose, inline] public def withSetCold (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size)
    {α : Type} (k : R16 → (hi' : ByteArray) → hi'.size = hi.size → α) : α :=
  if hs : s < 16 then
    k (lo.setCold s v) hi rfl
  else
    have hs16 : 16 ≤ s.toNat := u16_not_lt_16 hs
    k lo (spillSet hi s v hs16 (h hs16) hsz) (spillSet_size hi s v hs16 (h hs16) hsz)

/-- Functional slot write returning `(lo', hi')`. -/
@[expose, inline] public def set (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) : R16 × ByteArray :=
  withSet lo hi s v h hsz fun lo' hi' _ => (lo', hi')

public theorem set_size (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : SlotOk hi s) (hsz : hi.size < USize.size) :
    (set lo hi s v h hsz).2.size = hi.size := by
  unfold set withSet
  split
  · rfl
  · next hns => exact spillSet_size hi s v (u16_not_lt_16 hns) (h (u16_not_lt_16 hns)) hsz

/-! ## 4. Frame Initialization & Slice Operations for `call` / `ret` -/

/-- Allocate zero-initialized spill `ByteArray` for `numSlots` total slots. -/
@[expose, noinline] public def initSpill (numSlots : UInt16) : ByteArray :=
  if numSlots ≤ 16 then ByteArray.empty
  else zeroBytes ((numSlots.toNat - 16) * 8)

public theorem initSpill_size (numSlots : UInt16) :
    (initSpill numSlots).size = (numSlots.toNat - 16) * 8 := by
  unfold initSpill
  split
  · next hle =>
    have h16 : numSlots.toNat ≤ 16 := hle
    have hz : (numSlots.toNat - 16) * 8 = 0 := by omega
    rw [hz]; rfl
  · simp [zeroBytes, ByteArray.size]

public theorem initSpill_lt_usize (numSlots : UInt16) :
    (initSpill numSlots).size < USize.size := by
  rw [initSpill_size]
  have hlt : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  omega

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

@[expose] public def readSliceAux (lo : R16) (hi : ByteArray) (base count i rem : UInt16)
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
    have hslot : SlotOk hi (base + i) := fun hs16 => by
      rw [u16_add_toNat hsum] at hs16 ⊢
      exact h.2 i.toNat hlt hs16
    let v := get lo hi (base + i) hslot hsz
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      have hcnt : count.toNat < 65536 := count.toBitVec.isLt
      exact u16_add_toNat (by omega)
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
    v :: readSliceAux lo hi base count (i + 1) (rem - 1) h hsz (by omega)
termination_by rem.toNat
decreasing_by
  have : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
  have _ : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
  omega

/-- Read `count` consecutive slots starting at `base` into a `List UInt64`. -/
@[expose, noinline] public def readSlice (lo : R16) (hi : ByteArray) (base count : UInt16)
    (h : SliceOk hi base count) (hsz : hi.size < USize.size) : List UInt64 :=
  readSliceAux lo hi base count 0 count h hsz (by simp)

@[expose] public def copySliceAux (srcLo : R16) (srcHi : ByteArray) (srcBase : UInt16)
    (dstLo : R16) (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) : R16 × ByteArray :=
  if hrem : rem == 0 then (dstLo, dstHi)
  else
    have hne : rem ≠ 0 := by simpa using hrem
    have hlt : i.toNat < count.toNat := by
      have : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
      omega
    have hsumS : srcBase.toNat + i.toNat < 65536 := by have := hsrc.1; omega
    have hsumD : dstBase.toNat + i.toNat < 65536 := by have := hdst.1; omega
    have hsSlot : SlotOk srcHi (srcBase + i) := fun hs16 => by
      rw [u16_add_toNat hsumS] at hs16 ⊢
      exact hsrc.2 i.toNat hlt hs16
    have hdSlot : SlotOk dstHi (dstBase + i) := fun hs16 => by
      rw [u16_add_toNat hsumD] at hs16 ⊢
      exact hdst.2 i.toNat hlt hs16
    let v := get srcLo srcHi (srcBase + i) hsSlot hsrcSz
    let p := set dstLo dstHi (dstBase + i) v hdSlot hdstSz
    have hszEq : p.2.size = dstHi.size := set_size dstLo dstHi (dstBase + i) v hdSlot hdstSz
    have hdst' : SliceOk p.2 dstBase count := ⟨hdst.1, fun j hj h16 => by
      rw [hszEq]; exact hdst.2 j hj h16⟩
    have hdstSz' : p.2.size < USize.size := by rw [hszEq]; exact hdstSz
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      have hcnt : count.toNat < 65536 := count.toBitVec.isLt
      exact u16_add_toNat (by omega)
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
    copySliceAux srcLo srcHi srcBase p.1 p.2 dstBase count (i + 1) (rem - 1)
      hsrc hdst' hsrcSz hdstSz' (by omega)
termination_by rem.toNat
decreasing_by
  have : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
  have _ : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
  omega

/-- Copy `count` consecutive slots from `(srcLo, srcHi)[srcBase..)` to `(dstLo, dstHi)[dstBase..)`.
-/
@[expose, noinline] public def copySlice (srcLo : R16) (srcHi : ByteArray) (srcBase : UInt16)
    (dstLo : R16) (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) : R16 × ByteArray :=
  copySliceAux srcLo srcHi srcBase dstLo dstHi dstBase count 0 count hsrc hdst hsrcSz hdstSz
    (by simp)

private theorem copySliceAux_size (srcLo : R16) (srcHi : ByteArray) (srcBase : UInt16)
    (dstLo : R16) (dstHi : ByteArray) (dstBase count i rem : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) :
    (copySliceAux srcLo srcHi srcBase dstLo dstHi dstBase count i rem
      hsrc hdst hsrcSz hdstSz hir).2.size = dstHi.size := by
  unfold copySliceAux
  split
  · rfl
  · next hrem =>
    have hne : rem ≠ 0 := by simpa using hrem
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero (fun h0 => hne (by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0))
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := u16_sub_one_toNat hne
    dsimp only
    exact (copySliceAux_size ..).trans (set_size ..)
termination_by rem.toNat
decreasing_by omega

public theorem copySlice_size (srcLo : R16) (srcHi : ByteArray) (srcBase : UInt16)
    (dstLo : R16) (dstHi : ByteArray) (dstBase count : UInt16)
    (hsrc : SliceOk srcHi srcBase count) (hdst : SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size) :
    (copySlice srcLo srcHi srcBase dstLo dstHi dstBase count hsrc hdst hsrcSz hdstSz).2.size =
      dstHi.size := by
  unfold copySlice
  exact copySliceAux_size ..

end Frame

end LeanQbe.T.FastInterp
