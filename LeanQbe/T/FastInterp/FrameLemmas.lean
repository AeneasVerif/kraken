/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.Native.InterpArenaBytes

/-!
# Flat `ByteArray` Frame Lemmas (`LeanQbe.T.FastInterp.FrameLemmas`)

Proofs (`<= std3`, zero FFI, strict module imports) for `LeanQbe.T.FastInterp.Frame`:
- `Frame.get_set_same`, `Frame.get_set_other`
- `FrameRel` (abstract `List UInt64` frame vs flat `ByteArray` concrete frame)
- `FrameRel.set`, `FrameRel.initZero`, `Frame.readSlice_eq`, `Frame.copySlice_rel`
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. `ByteArray` Slice & `Frame.get` / `Frame.set` Lemmas -/

private theorem nat_mod_mul_256 (x m : Nat) (hm : 0 < m) :
    x % 256 + 256 * ((x / 256) % m) = x % (m * 256) := by
  have hdiv := Nat.div_add_mod x 256
  have hdiv2 := Nat.div_add_mod (x / 256) m
  have h256 : 256 * (x / 256) = 256 * (m * (x / 256 / m) + x / 256 % m) :=
    congrArg (256 * ·) hdiv2.symm
  have hmul : x = m * 256 * (x / 256 / m) + (x % 256 + 256 * (x / 256 % m)) := by
    calc x = 256 * (x / 256) + x % 256 := hdiv.symm
      _ = 256 * (m * (x / 256 / m) + x / 256 % m) + x % 256 := by rw [h256]
      _ = m * 256 * (x / 256 / m) + (x % 256 + 256 * (x / 256 % m)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc 256 m, Nat.mul_comm 256 m]; omega
  have hlt : x % 256 + 256 * ((x / 256) % m) < m * 256 := by
    have h1 : (x / 256) % m < m := Nat.mod_lt _ hm
    have h2 : x % 256 < 256 := Nat.mod_lt _ (by decide)
    calc x % 256 + 256 * ((x / 256) % m)
        < 256 + 256 * ((x / 256) % m) := Nat.add_lt_add_right h2 _
      _ = 256 * (1 + (x / 256) % m) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 256 * m := Nat.mul_le_mul_left _ (by omega)
      _ = m * 256 := Nat.mul_comm _ _
  calc x % 256 + 256 * ((x / 256) % m)
      = (m * 256 * (x / 256 / m) + (x % 256 + 256 * (x / 256 % m))) % (m * 256) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    _ = x % (m * 256) := by rw [← hmul]

private theorem nat_ofBytes_toBytes_eq (k x : Nat) :
    Nat.ofBytes (Nat.toBytes k x) = x % 2 ^ (8 * k) := by
  induction k generalizing x with
  | zero => simp [Nat.toBytes, Nat.ofBytes, Nat.mod_one]
  | succ k ih =>
    simp only [Nat.toBytes, Nat.take, Nat.ofBytes_cons]
    rw [ih (x / 256)]
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.mul_add, Nat.mul_one, Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide]
    rw [Nat.add_comm, Nat.mul_comm ((x / 256) % 2 ^ (8 * k)) 256,
      nat_mod_mul_256 x (2 ^ (8 * k)) (Nat.two_pow_pos _), Nat.mul_comm]

private theorem list_drop_take_append_self {α : Type} (xs mid ys : List α)
    (off len : Nat) (hxs : xs.length = off) (hmid : mid.length = len) :
    ((xs ++ mid ++ ys).drop off).take len = mid := by
  rw [List.append_assoc, List.drop_append, hxs, Nat.sub_self, List.drop_zero,
    ← hxs, List.drop_length, List.nil_append, List.take_left' hmid]

private theorem list_drop_take_append_left {α : Type} (xs mid ys : List α)
    (off1 off2 _len1 len2 : Nat)
    (hxs : xs.length = off1) (hle : off2 + len2 ≤ off1) :
    ((xs ++ mid ++ ys).drop off2).take len2 = (xs.drop off2).take len2 := by
  rw [List.append_assoc, List.drop_append, hxs]
  have h2 : off2 < off1 ∨ off2 = off1 := by omega
  rcases h2 with hlt | heq
  · have hzero : off2 - off1 = 0 := by omega
    rw [hzero, List.drop_zero, List.take_append_of_le_length (by
      rw [List.length_drop, hxs]; omega)]
  · have hlen2 : len2 = 0 := by omega
    subst hlen2
    simp

private theorem list_drop_take_append_right {α : Type} (xs mid ys : List α)
    (off1 off2 len1 len2 : Nat)
    (hxs : xs.length = off1) (hmid : mid.length = len1) (hle : off1 + len1 ≤ off2) :
    ((xs ++ mid ++ ys).drop off2).take len2 = (ys.drop (off2 - (off1 + len1))).take len2 := by
  have hlen : (xs ++ mid).length = off1 + len1 := by rw [List.length_append, hxs, hmid]
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlen]; exact hle), List.nil_append, hlen]

public theorem Frame.get_set_same (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    Frame.get (Frame.set hi s v h hsz) s
      (by unfold Frame.SlotOk; rw [Frame.set_size]; exact h)
      (Frame.set_size hi s v h hsz ▸ hsz) = v := by
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet
  rw [ld8_eq_spec, st8_eq_spec]
  unfold ld8Spec ldKSpec st8Spec stKSpec
  rw [Frame.slotOff_toNat s, readBytesNatIn_eq,
    baSlice_eq_drop_take _ _ 8 (by rw [writeBytesNatIn_size]; exact h),
    writeBytesNatIn_data_toList _ _ _ _ (by unfold Frame.SlotOk at h; omega)]
  have hbalen : hi.data.toList.length = hi.size := Array.length_toList
  rw [list_drop_take_append_self _ _ _ (s.toNat * 8) 8
    (by rw [List.length_take, hbalen]; unfold Frame.SlotOk at h; omega) (Nat.toBytes_length 8 _),
    nat_ofBytes_toBytes_eq]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt64.ofNat (v.toNat % 2 ^ (8 * 8))).toNat = v.toNat
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hv, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv]

public theorem Frame.get_set_other (hi : ByteArray) (s1 s2 : Slot) (v : UInt64)
    (hne : s1 ≠ s2)
    (h1 : Frame.SlotOk hi s1) (h2 : Frame.SlotOk hi s2) (hsz : hi.size < USize.size) :
    Frame.get (Frame.set hi s1 v h1 hsz) s2
      (by unfold Frame.SlotOk; rw [Frame.set_size]; exact h2)
      (Frame.set_size hi s1 v h1 hsz ▸ hsz) = Frame.get hi s2 h2 hsz := by
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet
  rw [ld8_eq_spec, ld8_eq_spec, st8_eq_spec]
  unfold ld8Spec ldKSpec st8Spec stKSpec
  have h1' : s1.toNat * 8 + 7 < hi.size := h1
  have h2' : s2.toNat * 8 + 7 < hi.size := h2
  rw [Frame.slotOff_toNat s1, Frame.slotOff_toNat s2, readBytesNatIn_eq, readBytesNatIn_eq,
    baSlice_eq_drop_take _ _ 8 (by rw [writeBytesNatIn_size]; omega),
    baSlice_eq_drop_take hi _ 8 (by omega),
    writeBytesNatIn_data_toList _ _ _ _ (by omega)]
  have hbalen : hi.data.toList.length = hi.size := Array.length_toList
  have hne_nat : s1.toNat ≠ s2.toNat := fun heq =>
    hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
  have hslice : ((hi.data.toList.take (s1.toNat * 8) ++ Nat.toBytes 8 v.toNat ++
      hi.data.toList.drop (s1.toNat * 8 + 8)).drop (s2.toNat * 8)).take 8 =
      (hi.data.toList.drop (s2.toNat * 8)).take 8 := by
    by_cases hlt : s2.toNat < s1.toNat
    · have hle : s2.toNat * 8 + 8 ≤ s1.toNat * 8 := by omega
      rw [list_drop_take_append_left _ _ _ (s1.toNat * 8) (s2.toNat * 8) 8 8
        (by rw [List.length_take, hbalen]; omega) hle, List.take_drop]
      have hmin : min (s2.toNat * 8 + 8) (s1.toNat * 8) = s2.toNat * 8 + 8 := by omega
      rw [List.take_take, hmin, ← List.take_drop]
    · have hle : s1.toNat * 8 + 8 ≤ s2.toNat * 8 := by omega
      rw [list_drop_take_append_right _ _ _ (s1.toNat * 8) (s2.toNat * 8) 8 8
        (by rw [List.length_take, hbalen]; omega) (Nat.toBytes_length 8 _) hle, List.drop_drop]
      congr 2; omega
  rw [hslice]

/-! ## 2. `FrameRel` and `call`/`ret` Slice Lemmas -/

/-- Agreement between an abstract `List UInt64` frame of `numSlots` and flat concrete `hi`. -/
@[expose] public def FrameRel (numSlots : UInt16) (af : List UInt64) (hi : ByteArray) : Prop :=
  af.length = numSlots.toNat ∧
  numSlots.toNat * 8 ≤ hi.size ∧
  hi.size < USize.size ∧
  ∀ (s : Slot), s.toNat < numSlots.toNat →
    ∀ (hs : Frame.SlotOk hi s) (hsz : hi.size < USize.size),
      Frame.get hi s hs hsz = AVM.frameGet af s

public theorem FrameRel.slotOk {numSlots : UInt16} {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) {s : Slot} (hs : s.toNat < numSlots.toNat) :
    Frame.SlotOk hi s := by
  have := hrel.2.1
  unfold Frame.SlotOk
  omega

public theorem FrameRel.sliceOk {numSlots : UInt16} {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) {base count : UInt16}
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.SliceOk hi base count := by
  have := hrel.2.1
  have hns : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
  refine ⟨by omega, fun i hi_lt => ?_⟩
  omega

public theorem FrameRel.hi_lt_usize {numSlots : UInt16} {af : List UInt64}
    {hi : ByteArray} (hrel : FrameRel numSlots af hi) :
    hi.size < USize.size :=
  hrel.2.2.1

public theorem FrameRel.get {numSlots : UInt16} {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) {s : Slot} (hs : s.toNat < numSlots.toNat)
    (hslot : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    Frame.get hi s hslot hsz = AVM.frameGet af s :=
  hrel.2.2.2 s hs hslot hsz

public theorem FrameRel.set {numSlots : UInt16} {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) {s : Slot} (hs : s.toNat < numSlots.toNat) (v : UInt64)
    (hslot : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    FrameRel numSlots (AVM.frameSet af s v) (Frame.set hi s v hslot hsz) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold AVM.frameSet; rw [List.length_set, hrel.1]
  · rw [Frame.set_size]; exact hrel.2.1
  · rw [Frame.set_size]; exact hrel.2.2.1
  · intro s2 hs2 hslot2 hsz2
    have hszEq : (Frame.set hi s v hslot hsz).size = hi.size := Frame.set_size ..
    have hslot2' : Frame.SlotOk hi s2 := by unfold Frame.SlotOk at hslot2 ⊢; rwa [← hszEq]
    have haf_lt : s.toNat < af.length := by rw [hrel.1]; exact hs
    by_cases heq : s = s2
    · subst heq
      rw [Frame.get_set_same hi s v hslot hsz]
      unfold AVM.frameGet AVM.frameSet
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_self haf_lt]
    · rw [Frame.get_set_other hi s s2 v heq hslot hslot2' hsz]
      rw [hrel.2.2.2 s2 hs2 hslot2' hsz]
      unfold AVM.frameGet AVM.frameSet
      have hne_nat : s.toNat ≠ s2.toNat := fun hn =>
        heq (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_nat]

public theorem FrameRel.initZero (numSlots : UInt16) :
    FrameRel numSlots (AVM.initFrame numSlots.toNat []) (Frame.initRegs numSlots) := by
  refine ⟨?_, Nat.le_of_eq (Frame.initRegs_size numSlots).symm,
    Frame.initRegs_lt_usize numSlots, ?_⟩
  · unfold AVM.initFrame; simp
  · intro s hs hslot hsz
    unfold AVM.frameGet AVM.initFrame Frame.get Frame.slotGet
    simp only [List.take_nil, List.length_nil, Nat.sub_zero, List.nil_append,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, hs, ↓reduceIte, Option.getD_some]
    rw [ld8_eq_spec]
    unfold ld8Spec ldKSpec
    have hslot' : s.toNat * 8 + 7 < (Frame.initRegs numSlots).size := hslot
    rw [Frame.slotOff_toNat s, readBytesNatIn_eq,
      baSlice_eq_drop_take _ _ 8 (by omega)]
    have hinit_list : (Frame.initRegs numSlots).data.toList =
        List.replicate (numSlots.toNat * 8) 0 := by
      rw [Frame.initRegs_eq_zeroBytes]; simp [zeroBytes]
    rw [hinit_list, List.drop_replicate, List.take_replicate]
    have hmin : min 8 (numSlots.toNat * 8 - s.toNat * 8) = 8 := by omega
    rw [hmin]
    rfl

public theorem FrameRel.of_bytePrefix {numSlots : UInt16} {af : List UInt64} {a b : ByteArray}
    (hrel : FrameRel numSlots af a) (hp : Frame.BytePrefix a b) :
    FrameRel numSlots af b := by
  refine ⟨hrel.1, Nat.le_trans hrel.2.1 hp.1, hp.2.1, ?_⟩
  intro s hs hsb hszb
  have hsa : Frame.SlotOk a s := hrel.slotOk hs
  have hsza : a.size < USize.size := hrel.hi_lt_usize
  exact (hp.get_eq hsa hsb hsza hszb).trans (hrel.get hs hsa hsza)

public theorem FrameRel.initZero_of_pool {pool : List ByteArray}
    (hok : ∀ x ∈ pool, x.size < USize.size) (numSlots : UInt16) :
    FrameRel numSlots (AVM.initFrame numSlots.toNat []) (Frame.allocFromPool pool numSlots).buf :=
  (FrameRel.initZero numSlots).of_bytePrefix (Frame.allocFromPool_spec hok numSlots).1

private theorem readSliceAux_eq {numSlots : UInt16} {af : List UInt64}
    {hi : ByteArray} (hrel : FrameRel numSlots af hi)
    (base count i rem : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.readSliceAux hi base count i rem h hsz hir =
      AVM.readSlice af (base.toNat + i.toNat) rem.toNat := by
  unfold Frame.readSliceAux
  split
  · next hrem =>
    have hrem_eq : rem = 0 := by simpa using hrem
    subst hrem_eq
    have h0 : (0 : UInt16).toNat = 0 := rfl
    rw [h0]
    rfl
  · next hrem =>
    have hne : rem ≠ 0 := by simpa using hrem
    have hne0 : rem.toNat ≠ 0 := fun hz =>
      hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    have hrem_succ : rem.toNat = (rem.toNat - 1) + 1 := by omega
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := Frame.u16_sub_one_toNat hne
    have hcnt : count.toNat < 65536 := count.toBitVec.isLt
    have hsum : base.toNat + i.toNat < 65536 := by have := h.1; omega
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi1 : (i + 1).toNat = i.toNat + 1 := Frame.u16_add_toNat (by omega)
    dsimp only
    have hrhs : AVM.readSlice af (base.toNat + i.toNat) rem.toNat =
        AVM.frameGet af (base + i) ::
          AVM.readSlice af (base.toNat + (i + 1).toNat) (rem - 1).toNat := by
      have hread : AVM.readSlice af (base.toNat + i.toNat) rem.toNat =
          AVM.readSlice af (base.toNat + i.toNat) ((rem.toNat - 1) + 1) := by
        rw [← hrem_succ]
      rw [hread]
      simp [AVM.readSlice, AVM.frameGet, Frame.u16_add_toNat hsum, hi1, hrem1, Nat.add_assoc]
    rw [hrhs]
    congr 1
    · exact hrel.get (by rw [Frame.u16_add_toNat hsum]; omega) _ hsz
    · exact readSliceAux_eq hrel base count (i + 1) (rem - 1) h hsz _ hle
termination_by rem.toNat
decreasing_by
  have hne' : rem ≠ 0 := fun hz => by subst hz; simp_all
  have : (rem - 1).toNat = rem.toNat - 1 := Frame.u16_sub_one_toNat hne'
  have : 0 < rem.toNat := Nat.pos_of_ne_zero (fun hz =>
    hne' (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)))
  omega

public theorem Frame.readSlice_eq {numSlots : UInt16} {af : List UInt64}
    {hi : ByteArray} (hrel : FrameRel numSlots af hi)
    (base count : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.readSlice hi base count h hsz = AVM.readSlice af base.toNat count.toNat := by
  unfold Frame.readSlice
  simpa using readSliceAux_eq hrel base count 0 count h hsz (by simp) hle

private theorem copySliceAux_rel {nsSrc nsDst : UInt16} {afSrc afDst : List UInt64}
    {srcHi : ByteArray} (srcBase : UInt16)
    {dstHi : ByteArray} (dstBase count i rem : UInt16)
    (hsrcRel : FrameRel nsSrc afSrc srcHi)
    (hdstRel : FrameRel nsDst afDst dstHi)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat) :
    FrameRel nsDst
      (AVM.writeSlice afDst (dstBase.toNat + i.toNat)
        (AVM.readSlice afSrc (srcBase.toNat + i.toNat) rem.toNat))
      (Frame.copySliceAux srcHi srcBase dstHi dstBase count i rem
        hsrc hdst hsrcSz hdstSz hir) := by
  unfold Frame.copySliceAux
  split
  · next hrem =>
    have hrem_eq : rem = 0 := by simpa using hrem
    subst hrem_eq
    have h0 : (0 : UInt16).toNat = 0 := rfl
    rw [h0]
    simpa [AVM.readSlice, AVM.writeSlice] using hdstRel
  · next hrem =>
    have hne : rem ≠ 0 := by simpa using hrem
    have hne0 : rem.toNat ≠ 0 := fun hz =>
      hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    have hrem_succ : rem.toNat = (rem.toNat - 1) + 1 := by omega
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := Frame.u16_sub_one_toNat hne
    have hcnt : count.toNat < 65536 := count.toBitVec.isLt
    have hsumS : srcBase.toNat + i.toNat < 65536 := by have := hsrc.1; omega
    have hsumD : dstBase.toNat + i.toNat < 65536 := by have := hdst.1; omega
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi1 : (i + 1).toNat = i.toNat + 1 := Frame.u16_add_toNat (by omega)
    dsimp only
    have hsSlot : Frame.SlotOk srcHi (srcBase + i) :=
      hsrcRel.slotOk (by rw [Frame.u16_add_toNat hsumS]; omega)
    have hdSlot : Frame.SlotOk dstHi (dstBase + i) :=
      hdstRel.slotOk (by rw [Frame.u16_add_toNat hsumD]; omega)
    have hv : Frame.get srcHi (srcBase + i) hsSlot hsrcSz =
        AVM.frameGet afSrc (srcBase + i) :=
      hsrcRel.get (by rw [Frame.u16_add_toNat hsumS]; omega) hsSlot hsrcSz
    have hdstRel' := hdstRel.set (s := dstBase + i)
      (by rw [Frame.u16_add_toNat hsumD]; omega)
      (Frame.get srcHi (srcBase + i) hsSlot hsrcSz) hdSlot hdstSz
    have hih := copySliceAux_rel srcBase dstBase count (i + 1) (rem - 1)
      hsrcRel hdstRel' hsrc (hdstRel'.sliceOk hleD) hsrcSz hdstRel'.hi_lt_usize
      (by rw [hi1, hrem1]; omega) hleS hleD
    have hlist :
        AVM.writeSlice
          (AVM.frameSet afDst (dstBase + i) (Frame.get srcHi (srcBase + i) hsSlot hsrcSz))
          (dstBase.toNat + (i + 1).toNat)
          (AVM.readSlice afSrc (srcBase.toNat + (i + 1).toNat) (rem - 1).toNat) =
        AVM.writeSlice afDst (dstBase.toNat + i.toNat)
          (AVM.readSlice afSrc (srcBase.toNat + i.toNat) rem.toNat) := by
      have hread : AVM.readSlice afSrc (srcBase.toNat + i.toNat) rem.toNat =
          AVM.readSlice afSrc (srcBase.toNat + i.toNat) ((rem.toNat - 1) + 1) := by
        rw [← hrem_succ]
      simp only [AVM.frameSet]
      rw [hv]
      simp only [AVM.frameGet]
      rw [hread, Frame.u16_add_toNat hsumS, Frame.u16_add_toNat hsumD, hi1, hrem1]
      simp [AVM.readSlice, AVM.writeSlice, Nat.add_assoc]
    rw [hlist] at hih
    exact hih
termination_by rem.toNat
decreasing_by
  have hne' : rem ≠ 0 := fun hz => by subst hz; simp_all
  have : (rem - 1).toNat = rem.toNat - 1 := Frame.u16_sub_one_toNat hne'
  have : 0 < rem.toNat := Nat.pos_of_ne_zero (fun hz =>
    hne' (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)))
  omega

public theorem Frame.copySlice_rel {nsSrc nsDst : UInt16} {afSrc afDst : List UInt64}
    {srcHi : ByteArray} (srcBase : UInt16)
    {dstHi : ByteArray} (dstBase count : UInt16)
    (hsrcRel : FrameRel nsSrc afSrc srcHi)
    (hdstRel : FrameRel nsDst afDst dstHi)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat) :
    FrameRel nsDst
      (AVM.writeSlice afDst dstBase.toNat (AVM.readSlice afSrc srcBase.toNat count.toNat))
      (Frame.copySlice srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz) := by
  unfold Frame.copySlice
  simpa using copySliceAux_rel srcBase dstBase count 0 count hsrcRel hdstRel hsrc hdst
    hsrcSz hdstSz (by simp) hleS hleD

public theorem Frame.copyArgsFast_rel {nsSrc nsDst : UInt16} {afSrc afDst : List UInt64}
    {srcHi : ByteArray} (srcBase : UInt16)
    {dstHi : ByteArray} (dstBase count : UInt16)
    (hsrcRel : FrameRel nsSrc afSrc srcHi)
    (hdstRel : FrameRel nsDst afDst dstHi)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat) :
    FrameRel nsDst
      (AVM.writeSlice afDst dstBase.toNat (AVM.readSlice afSrc srcBase.toNat count.toNat))
      (Frame.copyArgsFast srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz) := by
  rw [Frame.copyArgsFast_eq]
  exact Frame.copySlice_rel srcBase dstBase count hsrcRel hdstRel hsrc hdst hsrcSz hdstSz hleS hleD

public theorem Frame.copyRetFast_rel {nsSrc nsDst : UInt16} {afSrc afDst : List UInt64}
    {srcHi : ByteArray} (srcBase : UInt16)
    {dstHi : ByteArray} (dstBase count : UInt16)
    (hsrcRel : FrameRel nsSrc afSrc srcHi)
    (hdstRel : FrameRel nsDst afDst dstHi)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat) :
    FrameRel nsDst
      (AVM.writeSlice afDst dstBase.toNat (AVM.readSlice afSrc srcBase.toNat count.toNat))
      (Frame.copyRetFast srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz) := by
  rw [Frame.copyRetFast_eq]
  exact Frame.copySlice_rel srcBase dstBase count hsrcRel hdstRel hsrc hdst hsrcSz hdstSz hleS hleD

end LeanQbe.T.FastInterp
