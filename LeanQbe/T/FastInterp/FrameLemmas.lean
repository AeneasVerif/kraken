/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.Logic.FrameCalc.FcFields
meta import LeanQbe.T.Logic.FrameCalc.FcFields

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

/-! ## 1. `Frame.get` / `Frame.set` Read-Over-Write Lemmas -/

public theorem Frame.get_set_same (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    Frame.get (Frame.set hi s v h hsz) s
      (by unfold Frame.SlotOk; rw [Frame.set_size]; exact h)
      (Frame.set_size hi s v h hsz ▸ hsz) = v := by
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  exact ba_ugetUInt64LE_usetUInt64LE_self hi (Frame.slotOff s) v _ _

public theorem Frame.get_set_other (hi : ByteArray) (s1 s2 : Slot) (v : UInt64)
    (hne : s1 ≠ s2)
    (h1 : Frame.SlotOk hi s1) (h2 : Frame.SlotOk hi s2) (hsz : hi.size < USize.size) :
    Frame.get (Frame.set hi s1 v h1 hsz) s2
      (by unfold Frame.SlotOk; rw [Frame.set_size]; exact h2)
      (Frame.set_size hi s1 v h1 hsz ▸ hsz) = Frame.get hi s2 h2 hsz := by
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  have hdisj : (Frame.slotOff s2).toNat + 8 ≤ (Frame.slotOff s1).toNat ∨
      (Frame.slotOff s1).toNat + 8 ≤ (Frame.slotOff s2).toNat := by
    rw [Frame.slotOff_toNat, Frame.slotOff_toNat]
    have hnat := slot_toNat_ne_of_ne hne
    omega
  exact ba_ugetUInt64LE_usetUInt64LE_disjoint hi (Frame.slotOff s1) (Frame.slotOff s2) v _ _ _ hdisj

/-! ## 2. `FrameRel` and `call`/`ret` Slice Lemmas -/

/-- Agreement between an abstract `List UInt64` frame of `numSlots` and flat concrete `hi`. -/
@[expose] public def FrameRel (numSlots : UInt16) (af : List UInt64) (hi : ByteArray) : Prop :=
  af.length = numSlots.toNat ∧
  numSlots.toNat * 8 ≤ hi.size ∧
  hi.size < USize.size ∧
  ∀ (s : Slot), s.toNat < numSlots.toNat →
    ∀ (hs : Frame.SlotOk hi s) (hsz : hi.size < USize.size),
      Frame.get hi s hs hsz = AVM.frameGet af s

fc_fields FrameRel => af_len, bytes_le, sz_lt, slot_eq

public theorem FrameRel.slotOk {numSlots : UInt16} {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) {s : Slot} (hs : s.toNat < numSlots.toNat) :
    Frame.SlotOk hi s := by
  have := hrel.bytes_le
  unfold Frame.SlotOk
  omega

public theorem FrameRel.sliceOk {numSlots : UInt16} {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) {base count : UInt16}
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.SliceOk hi base count := by
  have := hrel.bytes_le
  have hns : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
  refine ⟨by omega, fun i hi_lt => ?_⟩
  omega

public theorem FrameRel.hi_lt_usize {numSlots : UInt16} {af : List UInt64}
    {hi : ByteArray} (hrel : FrameRel numSlots af hi) :
    hi.size < USize.size :=
  hrel.sz_lt

public theorem FrameRel.get {numSlots : UInt16} {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) {s : Slot} (hs : s.toNat < numSlots.toNat)
    (hslot : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    Frame.get hi s hslot hsz = AVM.frameGet af s :=
  hrel.slot_eq s hs hslot hsz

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
      rw [Frame.get_set_same hi s v hslot hsz, frameGet_frameSet_self v haf_lt]
    · rw [Frame.get_set_other hi s s2 v heq hslot hslot2' hsz, hrel.2.2.2 s2 hs2 hslot2' hsz,
        frameGet_set_ne af (Ne.symm heq) v]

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
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      Frame.u16_add_toNat (by change i.toNat + 1 < 65536; omega)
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
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      Frame.u16_add_toNat (by change i.toNat + 1 < 65536; omega)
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

/-! ## 3. Liveness-Gated Dirty-Frame Refinement (`FrameLiveRel` & `FrameLiveAgree`) -/

/-- Liveness-gated agreement between an abstract `List UInt64` frame of `numSlots` and a
possibly-dirty concrete flat `ByteArray` frame `hi`: every slot marked `true` in `liveRow`
agrees between `hi` and `af`, while dead / uninitialized slots may hold arbitrary dirty bytes. -/
@[expose] public def FrameLiveRel (numSlots : UInt16) (liveRow : Array Bool)
    (af : List UInt64) (hi : ByteArray) : Prop :=
  af.length = numSlots.toNat ∧
  liveRow.size = numSlots.toNat ∧
  numSlots.toNat * 8 ≤ hi.size ∧
  hi.size < USize.size ∧
  ∀ (s : Slot), s.toNat < numSlots.toNat →
    liveRow.getD s.toNat false = true →
    ∀ (hs : Frame.SlotOk hi s) (hsz : hi.size < USize.size),
      Frame.get hi s hs hsz = AVM.frameGet af s

/-- Liveness-gated agreement between two concrete flat `ByteArray` frames `hiA` (clean
reference) and `hiB` (possibly-dirty pooled): both cover `numSlots` slots (`< USize.size`)
and agree on every slot marked `true` in `liveRow`. -/
@[expose] public def FrameLiveAgree (numSlots : UInt16) (liveRow : Array Bool)
    (hiA hiB : ByteArray) : Prop :=
  liveRow.size = numSlots.toNat ∧
  numSlots.toNat * 8 ≤ hiA.size ∧ hiA.size < USize.size ∧
  numSlots.toNat * 8 ≤ hiB.size ∧ hiB.size < USize.size ∧
  ∀ (s : Slot), s.toNat < numSlots.toNat →
    liveRow.getD s.toNat false = true →
    ∀ (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s)
      (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size),
      Frame.get hiB s hb hzb = Frame.get hiA s ha hza

public theorem FrameLiveRel.of_frameRel {numSlots : UInt16} {liveRow : Array Bool}
    {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) (hrow : liveRow.size = numSlots.toNat) :
    FrameLiveRel numSlots liveRow af hi :=
  ⟨hrel.1, hrow, hrel.2.1, hrel.2.2.1, fun s hs _ hslot hsz => hrel.2.2.2 s hs hslot hsz⟩

public theorem FrameLiveRel.slotOk {numSlots : UInt16} {liveRow : Array Bool}
    {af : List UInt64} {hi : ByteArray}
    (hrel : FrameLiveRel numSlots liveRow af hi) {s : Slot} (hs : s.toNat < numSlots.toNat) :
    Frame.SlotOk hi s := by
  have := hrel.2.2.1
  unfold Frame.SlotOk
  omega

public theorem FrameLiveRel.sliceOk {numSlots : UInt16} {liveRow : Array Bool}
    {af : List UInt64} {hi : ByteArray}
    (hrel : FrameLiveRel numSlots liveRow af hi) {base count : UInt16}
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.SliceOk hi base count := by
  have := hrel.2.2.1
  have hns : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
  refine ⟨by omega, fun i hi_lt => ?_⟩
  omega

public theorem FrameLiveRel.hi_lt_usize {numSlots : UInt16} {liveRow : Array Bool}
    {af : List UInt64} {hi : ByteArray} (hrel : FrameLiveRel numSlots liveRow af hi) :
    hi.size < USize.size :=
  hrel.2.2.2.1

public theorem FrameLiveRel.get {numSlots : UInt16} {liveRow : Array Bool}
    {af : List UInt64} {hi : ByteArray} (hrel : FrameLiveRel numSlots liveRow af hi)
    {s : Slot} (hs : s.toNat < numSlots.toNat) (hlive : liveRow.getD s.toNat false = true)
    (hslot : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    Frame.get hi s hslot hsz = AVM.frameGet af s :=
  hrel.2.2.2.2 s hs hlive hslot hsz

public theorem FrameLiveRel.mono {numSlots : UInt16} {row row' : Array Bool}
    {af : List UInt64} {hi : ByteArray}
    (hrel : FrameLiveRel numSlots row af hi) (hrow' : row'.size = numSlots.toNat)
    (hsub : ∀ v, v < numSlots.toNat → row'.getD v false = true → row.getD v false = true) :
    FrameLiveRel numSlots row' af hi :=
  ⟨hrel.1, hrow', hrel.2.2.1, hrel.2.2.2.1,
    fun s hs hr' hslot hsz => hrel.2.2.2.2 s hs (hsub s.toNat hs hr') hslot hsz⟩

public theorem FrameLiveRel.set {numSlots : UInt16} {row row' : Array Bool}
    {af : List UInt64} {hi : ByteArray}
    (hrel : FrameLiveRel numSlots row af hi) (hrow' : row'.size = numSlots.toNat)
    {s : Slot} (hs : s.toNat < numSlots.toNat) (v : UInt64)
    (hslot : Frame.SlotOk hi s) (hsz : hi.size < USize.size)
    (hstep : ∀ u, u < numSlots.toNat → row'.getD u false = true →
      u ≠ s.toNat → row.getD u false = true) :
    FrameLiveRel numSlots row' (AVM.frameSet af s v) (Frame.set hi s v hslot hsz) := by
  refine ⟨by unfold AVM.frameSet; rw [List.length_set, hrel.1], hrow',
    by rw [Frame.set_size]; exact hrel.2.2.1, by rw [Frame.set_size]; exact hrel.2.2.2.1, ?_⟩
  intro s2 hs2 hr2 hslot2 hsz2
  have hszEq : (Frame.set hi s v hslot hsz).size = hi.size := Frame.set_size ..
  have hslot2' : Frame.SlotOk hi s2 := by unfold Frame.SlotOk at hslot2 ⊢; rwa [← hszEq]
  have haf_lt : s.toNat < af.length := by rw [hrel.1]; exact hs
  by_cases heq : s = s2
  · subst heq
    rw [Frame.get_set_same hi s v hslot hsz]
    unfold AVM.frameGet AVM.frameSet
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self haf_lt]
  · rw [Frame.get_set_other hi s s2 v heq hslot hslot2' hsz]
    have hne_nat : s2.toNat ≠ s.toNat := fun hn =>
      heq (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn.symm))
    rw [hrel.2.2.2.2 s2 hs2 (hstep s2.toNat hs2 hr2 hne_nat) hslot2' hsz]
    unfold AVM.frameGet AVM.frameSet
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne_nat)]

public theorem FrameLiveRel.of_af_agree {numSlots : UInt16} {row : Array Bool}
    {af1 af2 : List UInt64} {hi : ByteArray}
    (hrel : FrameLiveRel numSlots row af1 hi) (hlen : af2.length = numSlots.toNat)
    (hag : ∀ v, v < numSlots.toNat → row.getD v false = true →
      af1.getD v 0 = af2.getD v 0) :
    FrameLiveRel numSlots row af2 hi :=
  ⟨hlen, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, fun s hs hr hslot hsz =>
    (hrel.2.2.2.2 s hs hr hslot hsz).trans (hag s.toNat hs hr)⟩

public theorem FrameLiveRel.trans_agree {numSlots : UInt16} {row : Array Bool}
    {af : List UInt64} {hiA hiB : ByteArray}
    (hrel : FrameLiveRel numSlots row af hiA)
    (hag : FrameLiveAgree numSlots row hiA hiB) :
    FrameLiveRel numSlots row af hiB :=
  ⟨hrel.1, hag.1, hag.2.2.2.1, hag.2.2.2.2.1, fun s hs hr hsb hszb =>
    (hag.2.2.2.2.2 s hs hr (hrel.slotOk hs) hsb hrel.hi_lt_usize hszb).trans
      (hrel.get hs hr (hrel.slotOk hs) hrel.hi_lt_usize)⟩

public theorem FrameLiveRel.of_frameRel_agree {numSlots : UInt16} {row : Array Bool}
    {af : List UInt64} {hiA hiB : ByteArray}
    (hrel : FrameRel numSlots af hiA)
    (hag : FrameLiveAgree numSlots row hiA hiB) :
    FrameLiveRel numSlots row af hiB :=
  (FrameLiveRel.of_frameRel hrel hag.1).trans_agree hag

public theorem FrameLiveRel.of_dirty_empty (numSlots : UInt16) {hi : ByteArray}
    (hmin : numSlots.toNat * 8 ≤ hi.size) (hsz : hi.size < USize.size) :
    FrameLiveRel numSlots (Array.replicate numSlots.toNat false)
      (AVM.initFrame numSlots.toNat []) hi := by
  refine ⟨by unfold AVM.initFrame; simp, by simp, hmin, hsz, ?_⟩
  intro s hs hlive
  simp [Array.getD, hs] at hlive

private theorem readSliceAux_liveRel {numSlots : UInt16} {row : Array Bool}
    {af : List UInt64} {hi : ByteArray}
    (hrel : FrameLiveRel numSlots row af hi)
    (base count i rem : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat)
    (hlive : ∀ j, j < count.toNat → row.getD (base.toNat + j) false = true) :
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
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      Frame.u16_add_toNat (by change i.toNat + 1 < 65536; omega)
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
    · exact hrel.get (by rw [Frame.u16_add_toNat hsum]; omega)
        (by rw [Frame.u16_add_toNat hsum]; exact hlive i.toNat (by omega)) _ hsz
    · exact readSliceAux_liveRel hrel base count (i + 1) (rem - 1) h hsz _ hle hlive
termination_by rem.toNat
decreasing_by
  have hne' : rem ≠ 0 := fun hz => by subst hz; simp_all
  have : (rem - 1).toNat = rem.toNat - 1 := Frame.u16_sub_one_toNat hne'
  have : 0 < rem.toNat := Nat.pos_of_ne_zero (fun hz =>
    hne' (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)))
  omega

public theorem Frame.readSlice_liveRel {numSlots : UInt16} {row : Array Bool}
    {af : List UInt64} {hi : ByteArray} (hrel : FrameLiveRel numSlots row af hi)
    (base count : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat)
    (hlive : ∀ j, j < count.toNat → row.getD (base.toNat + j) false = true) :
    Frame.readSlice hi base count h hsz = AVM.readSlice af base.toNat count.toNat := by
  unfold Frame.readSlice
  simpa using readSliceAux_liveRel hrel base count 0 count h hsz (by simp) hle hlive

private theorem array_ofFn_getD_bool {n : Nat} (f : Fin n → Bool) {v : Nat} (hv : v < n) :
    (Array.ofFn f).getD v false = f ⟨v, hv⟩ := by
  have hsz : (Array.ofFn f).size = n := Array.size_ofFn
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
    Array.getElem_ofFn]

private theorem copySliceAux_liveRel {nsSrc nsDst : UInt16}
    {srcRow dstRow dstRow' : Array Bool} {afSrc afDst : List UInt64}
    {srcHi : ByteArray} (srcBase : UInt16)
    {dstHi : ByteArray} (dstBase count i rem : UInt16)
    (hsrcRel : FrameLiveRel nsSrc srcRow afSrc srcHi)
    (hdstRel : FrameLiveRel nsDst dstRow afDst dstHi)
    (hdstRow' : dstRow'.size = nsDst.toNat)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcLive : ∀ j, i.toNat ≤ j → j < count.toNat →
      srcRow.getD (srcBase.toNat + j) false = true)
    (hstep : ∀ v, v < nsDst.toNat → dstRow'.getD v false = true →
      ¬(dstBase.toNat + i.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) →
      dstRow.getD v false = true) :
    FrameLiveRel nsDst dstRow'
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
    rw [h0] at hir ⊢
    simp only [AVM.readSlice, AVM.writeSlice]
    exact hdstRel.mono hdstRow' fun v hv hr' => hstep v hv hr' (by omega)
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
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      Frame.u16_add_toNat (by change i.toNat + 1 < 65536; omega)
    dsimp only
    have hsSlot : Frame.SlotOk srcHi (srcBase + i) :=
      hsrcRel.slotOk (by rw [Frame.u16_add_toNat hsumS]; omega)
    have hdSlot : Frame.SlotOk dstHi (dstBase + i) :=
      hdstRel.slotOk (by rw [Frame.u16_add_toNat hsumD]; omega)
    have hv : Frame.get srcHi (srcBase + i) hsSlot hsrcSz =
        AVM.frameGet afSrc (srcBase + i) :=
      hsrcRel.get (by rw [Frame.u16_add_toNat hsumS]; omega)
        (by rw [Frame.u16_add_toNat hsumS]; exact hsrcLive i.toNat (Nat.le_refl _) (by omega))
        hsSlot hsrcSz
    let midRow : Array Bool := Array.ofFn (n := nsDst.toNat) fun v =>
      dstRow.getD v.val false || decide (v.val = dstBase.toNat + i.toNat)
    have hmidSz : midRow.size = nsDst.toNat := by simp [midRow]
    have hdstRel' : FrameLiveRel nsDst midRow
        (AVM.frameSet afDst (dstBase + i) (Frame.get srcHi (srcBase + i) hsSlot hsrcSz))
        (Frame.set dstHi (dstBase + i) (Frame.get srcHi (srcBase + i) hsSlot hsrcSz)
          hdSlot hdstSz) := by
      refine hdstRel.set hmidSz (by rw [Frame.u16_add_toNat hsumD]; omega) _ hdSlot hdstSz ?_
      intro u hu hmu hneU
      rw [Frame.u16_add_toNat hsumD] at hneU
      rw [array_ofFn_getD_bool _ hu] at hmu
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hmu
      rcases hmu with h1 | h2
      · exact h1
      · exact absurd h2 hneU
    have hih := copySliceAux_liveRel (dstRow := midRow) (dstRow' := dstRow')
      srcBase dstBase count (i + 1) (rem - 1)
      hsrcRel hdstRel' hdstRow' hsrc (hdstRel'.sliceOk hleD) hsrcSz hdstRel'.hi_lt_usize
      (by rw [hi1, hrem1]; omega) hleS hleD
      (fun j hj1 hj2 => hsrcLive j (by omega) hj2)
      (fun v hv hr' hout => by
        rw [array_ofFn_getD_bool _ hv]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases heq : v = dstBase.toNat + i.toNat
        · exact Or.inr heq
        · exact Or.inl (hstep v hv hr' (by rw [hi1] at hout; omega)))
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

public theorem Frame.copySlice_liveRel {nsSrc nsDst : UInt16}
    {srcRow dstRow dstRow' : Array Bool} {afSrc afDst : List UInt64}
    {srcHi : ByteArray} (srcBase : UInt16)
    {dstHi : ByteArray} (dstBase count : UInt16)
    (hsrcRel : FrameLiveRel nsSrc srcRow afSrc srcHi)
    (hdstRel : FrameLiveRel nsDst dstRow afDst dstHi)
    (hdstRow' : dstRow'.size = nsDst.toNat)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcLive : ∀ j, j < count.toNat → srcRow.getD (srcBase.toNat + j) false = true)
    (hstep : ∀ v, v < nsDst.toNat → dstRow'.getD v false = true →
      ¬(dstBase.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) →
      dstRow.getD v false = true) :
    FrameLiveRel nsDst dstRow'
      (AVM.writeSlice afDst dstBase.toNat (AVM.readSlice afSrc srcBase.toNat count.toNat))
      (Frame.copySlice srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz) := by
  unfold Frame.copySlice
  simpa using copySliceAux_liveRel srcBase dstBase count 0 count hsrcRel hdstRel hdstRow'
    hsrc hdst hsrcSz hdstSz (by simp) hleS hleD (fun j _ hj => hsrcLive j hj) (by simpa using hstep)

public theorem Frame.copyArgsFast_liveRel {nsSrc nsDst : UInt16}
    {srcRow dstRow dstRow' : Array Bool} {afSrc afDst : List UInt64}
    {srcHi : ByteArray} (srcBase : UInt16)
    {dstHi : ByteArray} (dstBase count : UInt16)
    (hsrcRel : FrameLiveRel nsSrc srcRow afSrc srcHi)
    (hdstRel : FrameLiveRel nsDst dstRow afDst dstHi)
    (hdstRow' : dstRow'.size = nsDst.toNat)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcLive : ∀ j, j < count.toNat → srcRow.getD (srcBase.toNat + j) false = true)
    (hstep : ∀ v, v < nsDst.toNat → dstRow'.getD v false = true →
      ¬(dstBase.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) →
      dstRow.getD v false = true) :
    FrameLiveRel nsDst dstRow'
      (AVM.writeSlice afDst dstBase.toNat (AVM.readSlice afSrc srcBase.toNat count.toNat))
      (Frame.copyArgsFast srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz) := by
  rw [Frame.copyArgsFast_eq]
  exact Frame.copySlice_liveRel srcBase dstBase count hsrcRel hdstRel hdstRow'
    hsrc hdst hsrcSz hdstSz hleS hleD hsrcLive hstep

public theorem Frame.copyRetFast_liveRel {nsSrc nsDst : UInt16}
    {srcRow dstRow dstRow' : Array Bool} {afSrc afDst : List UInt64}
    {srcHi : ByteArray} (srcBase : UInt16)
    {dstHi : ByteArray} (dstBase count : UInt16)
    (hsrcRel : FrameLiveRel nsSrc srcRow afSrc srcHi)
    (hdstRel : FrameLiveRel nsDst dstRow afDst dstHi)
    (hdstRow' : dstRow'.size = nsDst.toNat)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcLive : ∀ j, j < count.toNat → srcRow.getD (srcBase.toNat + j) false = true)
    (hstep : ∀ v, v < nsDst.toNat → dstRow'.getD v false = true →
      ¬(dstBase.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) →
      dstRow.getD v false = true) :
    FrameLiveRel nsDst dstRow'
      (AVM.writeSlice afDst dstBase.toNat (AVM.readSlice afSrc srcBase.toNat count.toNat))
      (Frame.copyRetFast srcHi srcBase dstHi dstBase count hsrc hdst hsrcSz hdstSz) := by
  rw [Frame.copyRetFast_eq]
  exact Frame.copySlice_liveRel srcBase dstBase count hsrcRel hdstRel hdstRow'
    hsrc hdst hsrcSz hdstSz hleS hleD hsrcLive hstep

/-- Dirty-frame `call` initialization theorem (zero-fill-free): given any unzeroed dirty buffer
`dirtyBuf` covering `calleeNumSlots`, uninit-entry gating (`liveRow0[v] = true → v < arity`),
and live arguments in `srcHi`, copying `arity` args via `copyArgsFast` establishes `FrameLiveRel`
against `AVM.writeSlice (AVM.initFrame calleeNumSlots []) 0 args`. -/
public theorem FrameLiveRel.initDirty_call {nsSrc calleeNumSlots arity : UInt16}
    {srcRow liveRow0 : Array Bool} {afSrc : List UInt64}
    {srcHi dirtyBuf : ByteArray} (argBase : UInt16)
    (hsrcRel : FrameLiveRel nsSrc srcRow afSrc srcHi)
    (hmin : calleeNumSlots.toNat * 8 ≤ dirtyBuf.size) (hsz : dirtyBuf.size < USize.size)
    (hrow0 : liveRow0.size = calleeNumSlots.toNat)
    (huninit : ∀ v, v < calleeNumSlots.toNat → liveRow0.getD v false = true → v < arity.toNat)
    (hsrc : Frame.SliceOk srcHi argBase arity) (hdst : Frame.SliceOk dirtyBuf 0 arity)
    (hsrcSz : srcHi.size < USize.size)
    (hleS : argBase.toNat + arity.toNat ≤ nsSrc.toNat)
    (hleD : arity.toNat ≤ calleeNumSlots.toNat)
    (hsrcLive : ∀ j, j < arity.toNat → srcRow.getD (argBase.toNat + j) false = true) :
    FrameLiveRel calleeNumSlots liveRow0
      (AVM.writeSlice (AVM.initFrame calleeNumSlots.toNat []) 0
        (AVM.readSlice afSrc argBase.toNat arity.toNat))
      (Frame.copyArgsFast srcHi argBase dirtyBuf 0 arity hsrc hdst hsrcSz hsz) := by
  have h0 : (0 : UInt16).toNat = 0 := rfl
  exact Frame.copyArgsFast_liveRel argBase 0 arity hsrcRel
    (FrameLiveRel.of_dirty_empty calleeNumSlots hmin hsz) hrow0 hsrc hdst hsrcSz hsz
    hleS (by rw [h0, Nat.zero_add]; exact hleD) hsrcLive
    (fun v hv hr' hout =>
      absurd (show (0 : UInt16).toNat ≤ v ∧ v < (0 : UInt16).toNat + arity.toNat from
        ⟨Nat.zero_le _, by rw [h0, Nat.zero_add]; exact huninit v hv hr'⟩) hout)

/-! ### `FrameLiveAgree` Algebraic Lemmas (Clean Reference vs Dirty Pooled `ByteArray`) -/

public theorem FrameLiveAgree.of_bytePrefix {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hp : Frame.BytePrefix hiA hiB)
    (hmin : numSlots.toNat * 8 ≤ hiA.size) (hrow : row.size = numSlots.toNat) :
    FrameLiveAgree numSlots row hiA hiB :=
  ⟨hrow, hmin, hp.a_lt_usize, Nat.le_trans hmin hp.1, hp.lt_usize,
    fun _ _ _ ha hb hza hzb => hp.get_eq ha hb hza hzb⟩

public theorem FrameLiveAgree.of_refl {numSlots : UInt16} {row : Array Bool}
    {hi : ByteArray} (hmin : numSlots.toNat * 8 ≤ hi.size) (hsz : hi.size < USize.size)
    (hrow : row.size = numSlots.toNat) :
    FrameLiveAgree numSlots row hi hi :=
  FrameLiveAgree.of_bytePrefix (Frame.BytePrefix.refl hsz) hmin hrow

public theorem FrameLiveAgree.slotOk_left {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    {s : Slot} (hs : s.toNat < numSlots.toNat) : Frame.SlotOk hiA s := by
  have := hag.2.1; unfold Frame.SlotOk; omega

public theorem FrameLiveAgree.slotOk_right {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    {s : Slot} (hs : s.toNat < numSlots.toNat) : Frame.SlotOk hiB s := by
  have := hag.2.2.2.1; unfold Frame.SlotOk; omega

public theorem FrameLiveAgree.sliceOk_right {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    {base count : UInt16} (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.SliceOk hiB base count := by
  have := hag.2.2.2.1
  have hns : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
  exact ⟨by omega, fun i hi => by omega⟩

public theorem FrameLiveAgree.get_eq {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    {s : Slot} (hs : s.toNat < numSlots.toNat) (hr : row.getD s.toNat false = true)
    (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size) :
    Frame.get hiB s hb hzb = Frame.get hiA s ha hza :=
  hag.2.2.2.2.2 s hs hr ha hb hza hzb

public theorem FrameLiveAgree.mono {numSlots : UInt16} {row row' : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    (hrow' : row'.size = numSlots.toNat)
    (hsub : ∀ v, v < numSlots.toNat → row'.getD v false = true → row.getD v false = true) :
    FrameLiveAgree numSlots row' hiA hiB :=
  ⟨hrow', hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1,
    fun s hs hr' ha hb hza hzb => hag.2.2.2.2.2 s hs (hsub s.toNat hs hr') ha hb hza hzb⟩

public theorem FrameLiveAgree.set {numSlots : UInt16} {row row' : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    (hrow' : row'.size = numSlots.toNat) {s : Slot} (v : UInt64)
    (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size)
    (hstep : ∀ u, u < numSlots.toNat → row'.getD u false = true →
      u ≠ s.toNat → row.getD u false = true) :
    FrameLiveAgree numSlots row'
      (Frame.set hiA s v ha hza) (Frame.set hiB s v hb hzb) := by
  refine ⟨hrow', by rw [Frame.set_size]; exact hag.2.1, by rw [Frame.set_size]; exact hag.2.2.1,
    by rw [Frame.set_size]; exact hag.2.2.2.1, by rw [Frame.set_size]; exact hag.2.2.2.2.1, ?_⟩
  intro s2 hs2 hr2 ha2 hb2 hza2 hzb2
  have ha2' : Frame.SlotOk hiA s2 := by
    unfold Frame.SlotOk at ha2 ⊢; rwa [Frame.set_size] at ha2
  have hb2' : Frame.SlotOk hiB s2 := by
    unfold Frame.SlotOk at hb2 ⊢; rwa [Frame.set_size] at hb2
  by_cases heq : s = s2
  · subst heq
    rw [Frame.get_set_same hiA s v ha hza, Frame.get_set_same hiB s v hb hzb]
  · rw [Frame.get_set_other hiA s s2 v heq ha ha2' hza,
      Frame.get_set_other hiB s s2 v heq hb hb2' hzb]
    have hne_nat : s2.toNat ≠ s.toNat := fun hn =>
      heq (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn.symm))
    exact hag.2.2.2.2.2 s2 hs2 (hstep s2.toNat hs2 hr2 hne_nat) ha2' hb2' hza hzb

public theorem FrameLiveAgree.of_dirty_empty (numSlots : UInt16) {hiA hiB : ByteArray}
    (hminA : numSlots.toNat * 8 ≤ hiA.size) (hszA : hiA.size < USize.size)
    (hminB : numSlots.toNat * 8 ≤ hiB.size) (hszB : hiB.size < USize.size) :
    FrameLiveAgree numSlots (Array.replicate numSlots.toNat false) hiA hiB := by
  refine ⟨by simp, hminA, hszA, hminB, hszB, ?_⟩
  intro s hs hr
  simp [Array.getD, hs] at hr

private theorem readSliceAux_liveAgree {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    (base count i rem : UInt16)
    (ha : Frame.SliceOk hiA base count) (hb : Frame.SliceOk hiB base count)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat)
    (hlive : ∀ j, j < count.toNat → row.getD (base.toNat + j) false = true) :
    Frame.readSliceAux hiB base count i rem hb hzb hir =
      Frame.readSliceAux hiA base count i rem ha hza hir := by
  unfold Frame.readSliceAux
  split
  · rfl
  · next hrem =>
    have hne : rem ≠ 0 := by simpa using hrem
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz =>
      hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    have hsum : base.toNat + i.toNat < 65536 := by have := ha.1; omega
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := Frame.u16_sub_one_toNat hne
    dsimp only
    congr 1
    · exact hag.get_eq (by rw [Frame.u16_add_toNat hsum]; omega)
        (by rw [Frame.u16_add_toNat hsum]; exact hlive i.toNat (by omega)) _ _ hza hzb
    · exact readSliceAux_liveAgree hag base count (i + 1) (rem - 1) ha hb hza hzb _ hle hlive
termination_by rem.toNat
decreasing_by omega

public theorem Frame.readSlice_liveAgree {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    (base count : UInt16)
    (ha : Frame.SliceOk hiA base count) (hb : Frame.SliceOk hiB base count)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat)
    (hlive : ∀ j, j < count.toNat → row.getD (base.toNat + j) false = true) :
    Frame.readSlice hiB base count hb hzb = Frame.readSlice hiA base count ha hza := by
  unfold Frame.readSlice
  exact readSliceAux_liveAgree hag base count 0 count ha hb hza hzb (by simp) hle hlive

private theorem copySliceAux_liveAgree {nsSrc nsDst : UInt16}
    {srcRow dstRow dstRow' : Array Bool}
    {srcA srcB dstA dstB : ByteArray} (srcBase dstBase count i rem : UInt16)
    (hsrcAg : FrameLiveAgree nsSrc srcRow srcA srcB)
    (hdstAg : FrameLiveAgree nsDst dstRow dstA dstB)
    (hdstRow' : dstRow'.size = nsDst.toNat)
    (hsrcA : Frame.SliceOk srcA srcBase count) (hsrcB : Frame.SliceOk srcB srcBase count)
    (hdstA : Frame.SliceOk dstA dstBase count) (hdstB : Frame.SliceOk dstB dstBase count)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hdstSzA : dstA.size < USize.size) (hdstSzB : dstB.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcLive : ∀ j, i.toNat ≤ j → j < count.toNat →
      srcRow.getD (srcBase.toNat + j) false = true)
    (hstep : ∀ v, v < nsDst.toNat → dstRow'.getD v false = true →
      ¬(dstBase.toNat + i.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) →
      dstRow.getD v false = true) :
    FrameLiveAgree nsDst dstRow'
      (Frame.copySliceAux srcA srcBase dstA dstBase count i rem hsrcA hdstA hsrcSzA hdstSzA hir)
      (Frame.copySliceAux srcB srcBase dstB dstBase count i rem hsrcB hdstB hsrcSzB hdstSzB hir)
      := by
  unfold Frame.copySliceAux
  split
  · next hrem =>
    have hrem_eq : rem = 0 := by simpa using hrem
    subst hrem_eq
    have h0 : (0 : UInt16).toNat = 0 := rfl
    rw [h0] at hir
    exact hdstAg.mono hdstRow' fun v hv hr' => hstep v hv hr' (by omega)
  · next hrem =>
    have hne : rem ≠ 0 := by simpa using hrem
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz =>
      hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    have hcnt : count.toNat < 65536 := count.toBitVec.isLt
    have hsumS : srcBase.toNat + i.toNat < 65536 := by have := hsrcA.1; omega
    have hsumD : dstBase.toNat + i.toNat < 65536 := by have := hdstA.1; omega
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      Frame.u16_add_toNat (by change i.toNat + 1 < 65536; omega)
    have hrem1 : (rem - 1).toNat = rem.toNat - 1 := Frame.u16_sub_one_toNat hne
    dsimp only
    have hvEq : Frame.get srcB (srcBase + i)
          (Frame.slice_slotOk hsrcB (by omega)) hsrcSzB =
        Frame.get srcA (srcBase + i)
          (Frame.slice_slotOk hsrcA (by omega)) hsrcSzA :=
      hsrcAg.get_eq (by rw [Frame.u16_add_toNat hsumS]; omega)
        (by rw [Frame.u16_add_toNat hsumS]; exact hsrcLive i.toNat (Nat.le_refl _) (by omega))
        _ _ hsrcSzA hsrcSzB
    let midRow : Array Bool := Array.ofFn (n := nsDst.toNat) fun v =>
      dstRow.getD v.val false || decide (v.val = dstBase.toNat + i.toNat)
    have hmidSz : midRow.size = nsDst.toNat := by simp [midRow]
    have hdstAg' : FrameLiveAgree nsDst midRow
        (Frame.slotSet dstA (dstBase + i)
          (Frame.slotGet srcA (srcBase + i) (Frame.slice_slotOk hsrcA (by omega)) hsrcSzA)
          (Frame.slice_slotOk hdstA (by omega)) hdstSzA)
        (Frame.slotSet dstB (dstBase + i)
          (Frame.slotGet srcB (srcBase + i) (Frame.slice_slotOk hsrcB (by omega)) hsrcSzB)
          (Frame.slice_slotOk hdstB (by omega)) hdstSzB) := by
      have hvEq' : Frame.slotGet srcB (srcBase + i) (Frame.slice_slotOk hsrcB (by omega)) hsrcSzB =
          Frame.slotGet srcA (srcBase + i) (Frame.slice_slotOk hsrcA (by omega)) hsrcSzA := hvEq
      rw [hvEq']
      refine hdstAg.set hmidSz _ _ _ hdstSzA hdstSzB ?_
      intro u hu hmu hneU
      rw [Frame.u16_add_toNat hsumD] at hneU
      rw [array_ofFn_getD_bool _ hu] at hmu
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hmu
      rcases hmu with h1 | h2
      · exact h1
      · exact absurd h2 hneU
    exact copySliceAux_liveAgree (dstRow := midRow) (dstRow' := dstRow')
      srcBase dstBase count (i + 1) (rem - 1) hsrcAg hdstAg' hdstRow'
      hsrcA hsrcB _ _ hsrcSzA hsrcSzB _ _ _ hleS hleD
      (fun j hj1 hj2 => hsrcLive j (by omega) hj2)
      (fun v hv hr' hout => by
        rw [array_ofFn_getD_bool _ hv]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases heq : v = dstBase.toNat + i.toNat
        · exact Or.inr heq
        · exact Or.inl (hstep v hv hr' (by rw [hi1] at hout; omega)))
termination_by rem.toNat
decreasing_by omega

public theorem Frame.copySlice_liveAgree {nsSrc nsDst : UInt16}
    {srcRow dstRow dstRow' : Array Bool}
    {srcA srcB dstA dstB : ByteArray} (srcBase dstBase count : UInt16)
    (hsrcAg : FrameLiveAgree nsSrc srcRow srcA srcB)
    (hdstAg : FrameLiveAgree nsDst dstRow dstA dstB)
    (hdstRow' : dstRow'.size = nsDst.toNat)
    (hsrcA : Frame.SliceOk srcA srcBase count) (hsrcB : Frame.SliceOk srcB srcBase count)
    (hdstA : Frame.SliceOk dstA dstBase count) (hdstB : Frame.SliceOk dstB dstBase count)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hdstSzA : dstA.size < USize.size) (hdstSzB : dstB.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcLive : ∀ j, j < count.toNat → srcRow.getD (srcBase.toNat + j) false = true)
    (hstep : ∀ v, v < nsDst.toNat → dstRow'.getD v false = true →
      ¬(dstBase.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) →
      dstRow.getD v false = true) :
    FrameLiveAgree nsDst dstRow'
      (Frame.copySlice srcA srcBase dstA dstBase count hsrcA hdstA hsrcSzA hdstSzA)
      (Frame.copySlice srcB srcBase dstB dstBase count hsrcB hdstB hsrcSzB hdstSzB) := by
  unfold Frame.copySlice
  exact copySliceAux_liveAgree srcBase dstBase count 0 count hsrcAg hdstAg hdstRow'
    hsrcA hsrcB hdstA hdstB hsrcSzA hsrcSzB hdstSzA hdstSzB (by simp) hleS hleD
    (fun j _ hj => hsrcLive j hj) (by simpa using hstep)

public theorem Frame.copyArgsFast_liveAgree {nsSrc nsDst : UInt16}
    {srcRow dstRow dstRow' : Array Bool}
    {srcA srcB dstA dstB : ByteArray} (srcBase dstBase count : UInt16)
    (hsrcAg : FrameLiveAgree nsSrc srcRow srcA srcB)
    (hdstAg : FrameLiveAgree nsDst dstRow dstA dstB)
    (hdstRow' : dstRow'.size = nsDst.toNat)
    (hsrcA : Frame.SliceOk srcA srcBase count) (hsrcB : Frame.SliceOk srcB srcBase count)
    (hdstA : Frame.SliceOk dstA dstBase count) (hdstB : Frame.SliceOk dstB dstBase count)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hdstSzA : dstA.size < USize.size) (hdstSzB : dstB.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcLive : ∀ j, j < count.toNat → srcRow.getD (srcBase.toNat + j) false = true)
    (hstep : ∀ v, v < nsDst.toNat → dstRow'.getD v false = true →
      ¬(dstBase.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) →
      dstRow.getD v false = true) :
    FrameLiveAgree nsDst dstRow'
      (Frame.copyArgsFast srcA srcBase dstA dstBase count hsrcA hdstA hsrcSzA hdstSzA)
      (Frame.copyArgsFast srcB srcBase dstB dstBase count hsrcB hdstB hsrcSzB hdstSzB) := by
  rw [Frame.copyArgsFast_eq, Frame.copyArgsFast_eq]
  exact Frame.copySlice_liveAgree srcBase dstBase count hsrcAg hdstAg hdstRow'
    hsrcA hsrcB hdstA hdstB hsrcSzA hsrcSzB hdstSzA hdstSzB hleS hleD hsrcLive hstep

public theorem Frame.copyRetFast_liveAgree {nsSrc nsDst : UInt16}
    {srcRow dstRow dstRow' : Array Bool}
    {srcA srcB dstA dstB : ByteArray} (srcBase dstBase count : UInt16)
    (hsrcAg : FrameLiveAgree nsSrc srcRow srcA srcB)
    (hdstAg : FrameLiveAgree nsDst dstRow dstA dstB)
    (hdstRow' : dstRow'.size = nsDst.toNat)
    (hsrcA : Frame.SliceOk srcA srcBase count) (hsrcB : Frame.SliceOk srcB srcBase count)
    (hdstA : Frame.SliceOk dstA dstBase count) (hdstB : Frame.SliceOk dstB dstBase count)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hdstSzA : dstA.size < USize.size) (hdstSzB : dstB.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcLive : ∀ j, j < count.toNat → srcRow.getD (srcBase.toNat + j) false = true)
    (hstep : ∀ v, v < nsDst.toNat → dstRow'.getD v false = true →
      ¬(dstBase.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) →
      dstRow.getD v false = true) :
    FrameLiveAgree nsDst dstRow'
      (Frame.copyRetFast srcA srcBase dstA dstBase count hsrcA hdstA hsrcSzA hdstSzA)
      (Frame.copyRetFast srcB srcBase dstB dstBase count hsrcB hdstB hsrcSzB hdstSzB) := by
  rw [Frame.copyRetFast_eq, Frame.copyRetFast_eq]
  exact Frame.copySlice_liveAgree srcBase dstBase count hsrcAg hdstAg hdstRow'
    hsrcA hsrcB hdstA hdstB hsrcSzA hsrcSzB hdstSzA hdstSzB hleS hleD hsrcLive hstep

/-- Dirty-frame `call` agreement between zero-filled `Frame.initRegs calleeNumSlots` and any
unzeroed dirty buffer `dirtyBuf` covering `calleeNumSlots`, gated by uninit-entry liveness
`liveRow0[v] = true → v < arity`. -/
public theorem FrameLiveAgree.initDirty_call {nsSrc calleeNumSlots arity : UInt16}
    {srcRow liveRow0 : Array Bool} {srcA srcB dirtyBuf : ByteArray} (argBase : UInt16)
    (hsrcAg : FrameLiveAgree nsSrc srcRow srcA srcB)
    (hminB : calleeNumSlots.toNat * 8 ≤ dirtyBuf.size) (hszB : dirtyBuf.size < USize.size)
    (hrow0 : liveRow0.size = calleeNumSlots.toNat)
    (huninit : ∀ v, v < calleeNumSlots.toNat → liveRow0.getD v false = true → v < arity.toNat)
    (hsrcA : Frame.SliceOk srcA argBase arity) (hsrcB : Frame.SliceOk srcB argBase arity)
    (hdstA : Frame.SliceOk (Frame.initRegs calleeNumSlots) 0 arity)
    (hdstB : Frame.SliceOk dirtyBuf 0 arity)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hleS : argBase.toNat + arity.toNat ≤ nsSrc.toNat)
    (hleD : arity.toNat ≤ calleeNumSlots.toNat)
    (hsrcLive : ∀ j, j < arity.toNat → srcRow.getD (argBase.toNat + j) false = true) :
    FrameLiveAgree calleeNumSlots liveRow0
      (Frame.copyArgsFast srcA argBase (Frame.initRegs calleeNumSlots) 0 arity
        hsrcA hdstA hsrcSzA (Frame.initRegs_lt_usize calleeNumSlots))
      (Frame.copyArgsFast srcB argBase dirtyBuf 0 arity hsrcB hdstB hsrcSzB hszB) := by
  have h0 : (0 : UInt16).toNat = 0 := rfl
  exact Frame.copyArgsFast_liveAgree argBase 0 arity hsrcAg
    (FrameLiveAgree.of_dirty_empty calleeNumSlots
      (Nat.le_of_eq (Frame.initRegs_size calleeNumSlots).symm)
      (Frame.initRegs_lt_usize calleeNumSlots) hminB hszB)
    hrow0 hsrcA hsrcB hdstA hdstB hsrcSzA hsrcSzB
    (Frame.initRegs_lt_usize calleeNumSlots) hszB
    hleS (by rw [h0, Nat.zero_add]; exact hleD) hsrcLive
    (fun v hv hr' hout =>
      absurd (show (0 : UInt16).toNat ≤ v ∧ v < (0 : UInt16).toNat + arity.toNat from
        ⟨Nat.zero_le _, by rw [h0, Nat.zero_add]; exact huninit v hv hr'⟩) hout)

end LeanQbe.T.FastInterp
