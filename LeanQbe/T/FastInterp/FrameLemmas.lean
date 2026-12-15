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

/-! ## 0. Compact Pure-`Nat` Slot/Slice Helpers -/

private theorem slotOk_of_bytes_le {hi : ByteArray} {n : Nat} {s : Slot}
    (hb : n * 8 ≤ hi.size) (hs : s.toNat < n) : Frame.SlotOk hi s := by
  unfold Frame.SlotOk
  have hle : (s.toNat + 1) * 8 ≤ hi.size := Nat.le_trans (Nat.mul_le_mul_right 8 hs) hb
  rw [Nat.succ_mul] at hle
  exact Nat.lt_of_succ_le hle

private theorem sliceOk_of_bytes_le {hi : ByteArray} {ns base count : UInt16}
    (hb : ns.toNat * 8 ≤ hi.size) (hle : base.toNat + count.toNat ≤ ns.toNat) :
    Frame.SliceOk hi base count := by
  refine ⟨Nat.le_trans hle (Nat.le_of_lt ns.toBitVec.isLt), fun i hi_lt => ?_⟩
  have hlt : base.toNat + i < ns.toNat := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hle
  have h8 : (base.toNat + i + 1) * 8 ≤ hi.size := Nat.le_trans (Nat.mul_le_mul_right 8 hlt) hb
  rw [Nat.succ_mul] at h8
  exact Nat.lt_of_succ_le h8

private theorem mul8_disj_of_ne {a b : Nat} (hne : a ≠ b) :
    b * 8 + 8 ≤ a * 8 ∨ a * 8 + 8 ≤ b * 8 := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (Nat.succ_mul a 8 ▸ Nat.mul_le_mul_right 8 hlt)
  · exact Or.inl (Nat.succ_mul b 8 ▸ Nat.mul_le_mul_right 8 hgt)

private theorem u16_sum_lt_of_le {base count : UInt16} {j n : Nat}
    (hle : base.toNat + count.toNat ≤ n) (hlt : j < count.toNat) :
    base.toNat + j < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hle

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
    exact mul8_disj_of_ne (slot_toNat_ne_of_ne hne)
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
    Frame.SlotOk hi s :=
  slotOk_of_bytes_le hrel.bytes_le hs

public theorem FrameRel.sliceOk {numSlots : UInt16} {af : List UInt64} {hi : ByteArray}
    (hrel : FrameRel numSlots af hi) {base count : UInt16}
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.SliceOk hi base count :=
  sliceOk_of_bytes_le hrel.bytes_le hle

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
    have hslot8 : s.toNat * 8 + 8 ≤ (Frame.initRegs numSlots).size := Nat.succ_le_of_lt hslot
    rw [Frame.slotOff_toNat s, readBytesNatIn_eq, baSlice_eq_drop_take _ _ 8 hslot8]
    have hinit_list : (Frame.initRegs numSlots).data.toList =
        List.replicate (numSlots.toNat * 8) 0 := by
      rw [Frame.initRegs_eq_zeroBytes]; simp [zeroBytes]
    rw [hinit_list, List.drop_replicate, List.take_replicate]
    have h8le : 8 ≤ numSlots.toNat * 8 - s.toNat * 8 := by
      rw [Frame.initRegs_size] at hslot8
      exact Nat.le_sub_of_add_le' (Nat.add_comm 8 _ ▸ hslot8)
    rw [Nat.min_eq_left h8le]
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
    Frame.SlotOk hi s :=
  slotOk_of_bytes_le hrel.2.2.1 hs

public theorem FrameLiveRel.sliceOk {numSlots : UInt16} {liveRow : Array Bool}
    {af : List UInt64} {hi : ByteArray}
    (hrel : FrameLiveRel numSlots liveRow af hi) {base count : UInt16}
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.SliceOk hi base count :=
  sliceOk_of_bytes_le hrel.2.2.1 hle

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
    rw [Frame.get_set_same hi s v hslot hsz, frameGet_frameSet_self v haf_lt]
  · rw [Frame.get_set_other hi s s2 v heq hslot hslot2' hsz]
    have hne_nat : s2.toNat ≠ s.toNat := fun hn =>
      heq (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn.symm))
    rw [hrel.2.2.2.2 s2 hs2 (hstep s2.toNat hs2 hr2 hne_nat) hslot2' hsz,
      frameGet_set_ne af (Ne.symm heq) v]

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

/-! ### Predicate-Indexed `readSliceAux` / `copySliceAux` Inductions (Zero WF Recursion) -/

private theorem readSliceAux_pred_nat {af : List UInt64} {hi : ByteArray}
    (base count : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hread : ∀ (j : Nat), j < count.toNat →
      ∀ (hs : Frame.SlotOk hi (base + UInt16.ofNat j)),
      Frame.get hi (base + UInt16.ofNat j) hs hsz = AVM.frameGet af (base + UInt16.ofNat j)) :
    ∀ (n : Nat) (i rem : UInt16) (hir : i.toNat + rem.toNat = count.toNat),
      rem.toNat = n →
      Frame.readSliceAux hi base count i rem h hsz hir =
        AVM.readSlice af (base.toNat + i.toNat) rem.toNat
  | 0, i, rem, hir, hn => by
    have hr0 : rem = 0 := UInt16.toNat.inj hn
    subst hr0
    rw [Frame.readSliceAux]
    simp only [beq_self_eq_true, ↓reduceDIte]
    rfl
  | k + 1, i, rem, hir, hn => by
    have hne : rem ≠ 0 := fun hz => by rw [hz] at hn; cases hn
    have hbeq : (rem == 0) = false := beq_false_of_ne hne
    have hpos : 0 < rem.toNat := hn ▸ Nat.zero_lt_succ k
    have hlt : i.toNat < count.toNat := Frame.u16_i_lt_of_hir hir hpos
    have hsum : base.toNat + i.toNat < 65536 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) h.1
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      Frame.u16_add_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) count.toBitVec.isLt)
    have hrem1 : (rem - 1).toNat = k := by rw [Frame.u16_sub_one_toNat hne, hn]; rfl
    have hiof : UInt16.ofNat i.toNat = i := UInt16.ofNat_toNat
    rw [Frame.readSliceAux]
    simp only [hbeq, Bool.false_eq_true, ↓reduceDIte]
    have hhead : Frame.slotGet hi (base + i) (Frame.slice_slotOk_at h hlt) hsz =
        AVM.frameGet af (base + i) := by
      have hr := hread i.toNat hlt (hiof.symm ▸ Frame.slice_slotOk_at h hlt)
      simpa [hiof] using hr
    have htail := readSliceAux_pred_nat base count h hsz hread k (i + 1) (rem - 1)
      (Frame.u16_step_hir hir (by simp [hbeq])) hrem1
    rw [hhead, htail, hn, AVM.readSlice, AVM.frameGet, Frame.u16_add_toNat hsum, hi1, hrem1,
      Nat.add_assoc]

public theorem Frame.readSlice_liveRel {numSlots : UInt16} {row : Array Bool}
    {af : List UInt64} {hi : ByteArray} (hrel : FrameLiveRel numSlots row af hi)
    (base count : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat)
    (hlive : ∀ j, j < count.toNat → row.getD (base.toNat + j) false = true) :
    Frame.readSlice hi base count h hsz = AVM.readSlice af base.toNat count.toNat := by
  unfold Frame.readSlice
  have hread : ∀ (j : Nat) (hj : j < count.toNat) (hs : Frame.SlotOk hi (base + UInt16.ofNat j)),
      Frame.get hi (base + UInt16.ofNat j) hs hsz = AVM.frameGet af (base + UInt16.ofNat j) := by
    intro j hj hs
    have hjlt : j < 65536 := Nat.lt_trans hj count.toBitVec.isLt
    have hjNat : (UInt16.ofNat j).toNat = j := by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hjlt]
    have hsum : base.toNat + (UInt16.ofNat j).toNat < 65536 := by
      rw [hjNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) h.1
    have hltNs : (base + UInt16.ofNat j).toNat < numSlots.toNat := by
      rw [Frame.u16_add_toNat hsum, hjNat]; exact u16_sum_lt_of_le hle hj
    have hlv : row.getD (base + UInt16.ofNat j).toNat false = true := by
      rw [Frame.u16_add_toNat hsum, hjNat]; exact hlive j hj
    exact hrel.get hltNs hlv hs hsz
  have h0 : (0 : UInt16).toNat = 0 := rfl
  simpa [h0] using readSliceAux_pred_nat base count h hsz hread
    count.toNat 0 count (Nat.zero_add count.toNat) rfl

public theorem Frame.readSlice_eq {numSlots : UInt16} {af : List UInt64}
    {hi : ByteArray} (hrel : FrameRel numSlots af hi)
    (base count : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.readSlice hi base count h hsz = AVM.readSlice af base.toNat count.toNat :=
  Frame.readSlice_liveRel
    (FrameLiveRel.of_frameRel (liveRow := Array.replicate numSlots.toNat true) hrel
      Array.size_replicate)
    base count h hsz hle fun j hj => by simp [Array.getD, u16_sum_lt_of_le hle hj]

private def FramePredRel (numSlots : UInt16) (P : Nat → Prop)
    (af : List UInt64) (hi : ByteArray) : Prop :=
  af.length = numSlots.toNat ∧
  numSlots.toNat * 8 ≤ hi.size ∧
  hi.size < USize.size ∧
  ∀ (s : Slot), s.toNat < numSlots.toNat → P s.toNat →
    ∀ (hs : Frame.SlotOk hi s) (hsz : hi.size < USize.size),
      Frame.get hi s hs hsz = AVM.frameGet af s

private theorem copySliceAux_predRel_nat {nsSrc nsDst : UInt16}
    {afSrc : List UInt64} {srcHi : ByteArray} (srcBase dstBase count : UInt16)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hsrcSz : srcHi.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcRead : ∀ (j : Nat), j < count.toNat →
      ∀ (hs : Frame.SlotOk srcHi (srcBase + UInt16.ofNat j)),
      Frame.get srcHi (srcBase + UInt16.ofNat j) hs hsrcSz =
        AVM.frameGet afSrc (srcBase + UInt16.ofNat j)) :
    ∀ (n : Nat) (P P' : Nat → Prop) (afDst : List UInt64) (dstHi : ByteArray)
      (i rem : UInt16) (hdst : Frame.SliceOk dstHi dstBase count) (hdstSz : dstHi.size < USize.size)
      (hir : i.toNat + rem.toNat = count.toNat),
      rem.toNat = n →
      FramePredRel nsDst P afDst dstHi →
      (∀ v, v < nsDst.toNat → P' v →
        ¬(dstBase.toNat + i.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) → P v) →
      FramePredRel nsDst P'
        (AVM.writeSlice afDst (dstBase.toNat + i.toNat)
          (AVM.readSlice afSrc (srcBase.toNat + i.toNat) rem.toNat))
        (Frame.copySliceAux srcHi srcBase dstHi dstBase count i rem
          hsrc hdst hsrcSz hdstSz hir)
  | 0, P, P', afDst, dstHi, i, rem, hdst, hdstSz, hir, hn, hdstRel, hstep => by
    have hr0 : rem = 0 := UInt16.toNat.inj hn
    subst hr0
    have h0 : (0 : UInt16).toNat = 0 := rfl
    rw [h0, Nat.add_zero] at hir
    rw [Frame.copySliceAux]
    simp only [beq_self_eq_true, ↓reduceDIte, h0, AVM.readSlice, AVM.writeSlice]
    refine ⟨hdstRel.1, hdstRel.2.1, hdstRel.2.2.1, fun s hs hp' hslot hsz =>
      hdstRel.2.2.2 s hs (hstep s.toNat hs hp' (fun ⟨h1, h2⟩ =>
        Nat.not_lt.mpr (hir ▸ h1) h2)) hslot hsz⟩
  | k + 1, P, P', afDst, dstHi, i, rem, hdst, hdstSz, hir, hn, hdstRel, hstep => by
    have hne : rem ≠ 0 := fun hz => by rw [hz] at hn; cases hn
    have hbeq : (rem == 0) = false := beq_false_of_ne hne
    have hpos : 0 < rem.toNat := hn ▸ Nat.zero_lt_succ k
    have hlt : i.toNat < count.toNat := Frame.u16_i_lt_of_hir hir hpos
    have hsumS : srcBase.toNat + i.toNat < 65536 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hsrc.1
    have hsumD : dstBase.toNat + i.toNat < 65536 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hdst.1
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      Frame.u16_add_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) count.toBitVec.isLt)
    have hrem1 : (rem - 1).toNat = k := by rw [Frame.u16_sub_one_toNat hne, hn]; rfl
    have hiof : UInt16.ofNat i.toNat = i := UInt16.ofNat_toNat
    have hsSlot : Frame.SlotOk srcHi (srcBase + i) := Frame.slice_slotOk_at hsrc hlt
    have hdSlot : Frame.SlotOk dstHi (dstBase + i) := Frame.slice_slotOk_at hdst hlt
    have hv : Frame.get srcHi (srcBase + i) hsSlot hsrcSz = AVM.frameGet afSrc (srcBase + i) := by
      have hr := hsrcRead i.toNat hlt (hiof.symm ▸ hsSlot)
      simpa [hiof] using hr
    let val := Frame.get srcHi (srcBase + i) hsSlot hsrcSz
    let midP : Nat → Prop := fun v => P v ∨ v = dstBase.toNat + i.toNat
    have hdstRel' : FramePredRel nsDst midP
        (AVM.frameSet afDst (dstBase + i) val)
        (Frame.set dstHi (dstBase + i) val hdSlot hdstSz) := by
      refine ⟨by unfold AVM.frameSet; rw [List.length_set, hdstRel.1],
        by rw [Frame.set_size]; exact hdstRel.2.1,
        by rw [Frame.set_size]; exact hdstRel.2.2.1, ?_⟩
      intro s2 hs2 hmp hslot2 hsz2
      have hszEq : (Frame.set dstHi (dstBase + i) val hdSlot hdstSz).size = dstHi.size :=
        Frame.set_size ..
      have hslot2' : Frame.SlotOk dstHi s2 := by unfold Frame.SlotOk at hslot2 ⊢; rwa [← hszEq]
      have haf_lt : (dstBase + i).toNat < afDst.length := by
        rw [hdstRel.1, Frame.u16_add_toNat hsumD]; exact u16_sum_lt_of_le hleD hlt
      by_cases heq : dstBase + i = s2
      · subst heq
        rw [Frame.get_set_same dstHi _ val hdSlot hdstSz, frameGet_frameSet_self val haf_lt]
      · rw [Frame.get_set_other dstHi _ s2 val heq hdSlot hslot2' hdstSz]
        have hne_nat : s2.toNat ≠ dstBase.toNat + i.toNat := fun h =>
          heq (UInt16.toNat.inj (by rw [Frame.u16_add_toNat hsumD]; exact h.symm))
        have hp2 : P s2.toNat := hmp.resolve_right hne_nat
        rw [hdstRel.2.2.2 s2 hs2 hp2 hslot2' hdstSz, frameGet_set_ne afDst (Ne.symm heq) val]
    have hdst'Sz : (Frame.set dstHi (dstBase + i)
        (Frame.get srcHi (srcBase + i) hsSlot hsrcSz) hdSlot hdstSz).size = dstHi.size :=
      Frame.set_size ..
    have hstep' : ∀ v, v < nsDst.toNat → P' v →
        ¬(dstBase.toNat + (i + 1).toNat ≤ v ∧ v < dstBase.toNat + count.toNat) → midP v := by
      intro v hv hp' hout
      by_cases heq : v = dstBase.toNat + i.toNat
      · exact Or.inr heq
      · refine Or.inl (hstep v hv hp' fun ⟨h1, h2⟩ => hout ⟨?_, h2⟩)
        rw [hi1, ← Nat.add_assoc]
        exact Nat.lt_of_le_of_ne h1 (Ne.symm heq)
    have hih := copySliceAux_predRel_nat srcBase dstBase count hsrc hsrcSz hleS hleD hsrcRead
      k midP P'
      (AVM.frameSet afDst (dstBase + i) (Frame.get srcHi (srcBase + i) hsSlot hsrcSz))
      (Frame.set dstHi (dstBase + i) (Frame.get srcHi (srcBase + i) hsSlot hsrcSz) hdSlot hdstSz)
      (i + 1) (rem - 1) (Frame.sliceOk_of_size_eq hdst hdst'Sz) (hdst'Sz.symm ▸ hdstSz)
      (Frame.u16_step_hir hir (by simp [hbeq])) hrem1 hdstRel' hstep'
    have hlist :
        AVM.writeSlice
          (AVM.frameSet afDst (dstBase + i) (Frame.get srcHi (srcBase + i) hsSlot hsrcSz))
          (dstBase.toNat + (i + 1).toNat)
          (AVM.readSlice afSrc (srcBase.toNat + (i + 1).toNat) (rem - 1).toNat) =
        AVM.writeSlice afDst (dstBase.toNat + i.toNat)
          (AVM.readSlice afSrc (srcBase.toNat + i.toNat) rem.toNat) := by
      simp only [AVM.frameSet]
      rw [hv]
      simp only [AVM.frameGet]
      rw [hn, Frame.u16_add_toNat hsumS, Frame.u16_add_toNat hsumD, hi1, hrem1]
      simp [AVM.readSlice, AVM.writeSlice, Nat.add_assoc]
    rw [Frame.copySliceAux]
    simp only [hbeq, Bool.false_eq_true, ↓reduceDIte]
    rw [hlist] at hih
    exact hih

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
  have hsrcRead : ∀ (j : Nat) (hj : j < count.toNat)
      (hs : Frame.SlotOk srcHi (srcBase + UInt16.ofNat j)),
      Frame.get srcHi (srcBase + UInt16.ofNat j) hs hsrcSz =
        AVM.frameGet afSrc (srcBase + UInt16.ofNat j) := by
    intro j hj hs
    have hjlt : j < 65536 := Nat.lt_trans hj count.toBitVec.isLt
    have hjNat : (UInt16.ofNat j).toNat = j := by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hjlt]
    have hsum : srcBase.toNat + (UInt16.ofNat j).toNat < 65536 := by
      rw [hjNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hsrc.1
    have hltNs : (srcBase + UInt16.ofNat j).toNat < nsSrc.toNat := by
      rw [Frame.u16_add_toNat hsum, hjNat]; exact u16_sum_lt_of_le hleS hj
    have hlv : srcRow.getD (srcBase + UInt16.ofNat j).toNat false = true := by
      rw [Frame.u16_add_toNat hsum, hjNat]; exact hsrcLive j hj
    exact hsrcRel.get hltNs hlv hs hsrcSz
  have h0 : (0 : UInt16).toNat = 0 := rfl
  have hres := copySliceAux_predRel_nat srcBase dstBase count hsrc hsrcSz hleS hleD hsrcRead
    count.toNat (fun v => dstRow.getD v false = true) (fun v => dstRow'.getD v false = true)
    afDst dstHi 0 count hdst hdstSz (Nat.zero_add count.toNat) rfl
    ⟨hdstRel.1, hdstRel.2.2.1, hdstRel.2.2.2.1, hdstRel.2.2.2.2⟩
    (by simpa [h0] using hstep)
  rw [h0, Nat.add_zero, Nat.add_zero] at hres
  unfold Frame.copySlice
  exact ⟨hres.1, hdstRow', hres.2.1, hres.2.2.1, hres.2.2.2⟩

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
  have hlive := Frame.copySlice_liveRel
    (srcRow := Array.replicate nsSrc.toNat true)
    (dstRow := Array.replicate nsDst.toNat true)
    (dstRow' := Array.replicate nsDst.toNat true)
    srcBase dstBase count
    (FrameLiveRel.of_frameRel hsrcRel Array.size_replicate)
    (FrameLiveRel.of_frameRel hdstRel Array.size_replicate)
    Array.size_replicate hsrc hdst hsrcSz hdstSz hleS hleD
    (fun j hj => by simp [Array.getD, u16_sum_lt_of_le hleS hj])
    (fun v hv _ _ => by simp [Array.getD, hv])
  exact ⟨hlive.1, hlive.2.2.1, hlive.2.2.2.1, fun s hs hslot hsz =>
    hlive.2.2.2.2 s hs (by simp [Array.getD, hs]) hslot hsz⟩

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
    {s : Slot} (hs : s.toNat < numSlots.toNat) : Frame.SlotOk hiA s :=
  slotOk_of_bytes_le hag.2.1 hs

public theorem FrameLiveAgree.slotOk_right {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    {s : Slot} (hs : s.toNat < numSlots.toNat) : Frame.SlotOk hiB s :=
  slotOk_of_bytes_le hag.2.2.2.1 hs

public theorem FrameLiveAgree.sliceOk_right {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    {base count : UInt16} (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.SliceOk hiB base count :=
  sliceOk_of_bytes_le hag.2.2.2.1 hle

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

private theorem readSliceAux_liveAgree_nat {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    (base count : UInt16)
    (ha : Frame.SliceOk hiA base count) (hb : Frame.SliceOk hiB base count)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat)
    (hlive : ∀ j, j < count.toNat → row.getD (base.toNat + j) false = true) :
    ∀ (n : Nat) (i rem : UInt16) (hir : i.toNat + rem.toNat = count.toNat),
      rem.toNat = n →
      Frame.readSliceAux hiB base count i rem hb hzb hir =
        Frame.readSliceAux hiA base count i rem ha hza hir
  | 0, i, rem, hir, hn => by
    have hr0 : rem = 0 := UInt16.toNat.inj hn
    subst hr0
    rw [Frame.readSliceAux, Frame.readSliceAux]
    simp only [beq_self_eq_true, ↓reduceDIte]
  | k + 1, i, rem, hir, hn => by
    have hne : rem ≠ 0 := fun hz => by rw [hz] at hn; cases hn
    have hbeq : (rem == 0) = false := beq_false_of_ne hne
    have hpos : 0 < rem.toNat := hn ▸ Nat.zero_lt_succ k
    have hlt : i.toNat < count.toNat := Frame.u16_i_lt_of_hir hir hpos
    have hsum : base.toNat + i.toNat < 65536 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) ha.1
    have hrem1 : (rem - 1).toNat = k := by rw [Frame.u16_sub_one_toNat hne, hn]; rfl
    rw [Frame.readSliceAux, Frame.readSliceAux]
    simp only [hbeq, Bool.false_eq_true, ↓reduceDIte]
    congr 1
    · exact hag.get_eq (by rw [Frame.u16_add_toNat hsum]; exact u16_sum_lt_of_le hle hlt)
        (by rw [Frame.u16_add_toNat hsum]; exact hlive i.toNat hlt) _ _ hza hzb
    · exact readSliceAux_liveAgree_nat hag base count ha hb hza hzb hle hlive
        k (i + 1) (rem - 1) (Frame.u16_step_hir hir (by simp [hbeq])) hrem1

public theorem Frame.readSlice_liveAgree {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    (base count : UInt16)
    (ha : Frame.SliceOk hiA base count) (hb : Frame.SliceOk hiB base count)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat)
    (hlive : ∀ j, j < count.toNat → row.getD (base.toNat + j) false = true) :
    Frame.readSlice hiB base count hb hzb = Frame.readSlice hiA base count ha hza := by
  unfold Frame.readSlice
  exact readSliceAux_liveAgree_nat hag base count ha hb hza hzb hle hlive
    count.toNat 0 count (Nat.zero_add count.toNat) rfl

private def FramePredAgree (numSlots : UInt16) (P : Nat → Prop) (hiA hiB : ByteArray) : Prop :=
  numSlots.toNat * 8 ≤ hiA.size ∧ hiA.size < USize.size ∧
  numSlots.toNat * 8 ≤ hiB.size ∧ hiB.size < USize.size ∧
  ∀ (s : Slot), s.toNat < numSlots.toNat → P s.toNat →
    ∀ (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s)
      (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size),
      Frame.get hiB s hb hzb = Frame.get hiA s ha hza

private theorem copySliceAux_predAgree_nat {nsSrc nsDst : UInt16}
    {srcA srcB : ByteArray} (srcBase dstBase count : UInt16)
    (hsrcA : Frame.SliceOk srcA srcBase count) (hsrcB : Frame.SliceOk srcB srcBase count)
    (hsrcSzA : srcA.size < USize.size) (hsrcSzB : srcB.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat)
    (hsrcEq : ∀ (j : Nat), j < count.toNat →
      ∀ (ha : Frame.SlotOk srcA (srcBase + UInt16.ofNat j))
        (hb : Frame.SlotOk srcB (srcBase + UInt16.ofNat j)),
      Frame.get srcB (srcBase + UInt16.ofNat j) hb hsrcSzB =
        Frame.get srcA (srcBase + UInt16.ofNat j) ha hsrcSzA) :
    ∀ (n : Nat) (P P' : Nat → Prop) (dstA dstB : ByteArray) (i rem : UInt16)
      (hdstA : Frame.SliceOk dstA dstBase count) (hdstB : Frame.SliceOk dstB dstBase count)
      (hdstSzA : dstA.size < USize.size) (hdstSzB : dstB.size < USize.size)
      (hir : i.toNat + rem.toNat = count.toNat),
      rem.toNat = n →
      FramePredAgree nsDst P dstA dstB →
      (∀ v, v < nsDst.toNat → P' v →
        ¬(dstBase.toNat + i.toNat ≤ v ∧ v < dstBase.toNat + count.toNat) → P v) →
      FramePredAgree nsDst P'
        (Frame.copySliceAux srcA srcBase dstA dstBase count i rem hsrcA hdstA hsrcSzA hdstSzA hir)
        (Frame.copySliceAux srcB srcBase dstB dstBase count i rem hsrcB hdstB hsrcSzB hdstSzB hir)
  | 0, P, P', dstA, dstB, i, rem, hdstA, hdstB, hdstSzA, hdstSzB, hir, hn, hdstAg, hstep => by
    have hr0 : rem = 0 := UInt16.toNat.inj hn
    subst hr0
    have h0 : (0 : UInt16).toNat = 0 := rfl
    rw [h0, Nat.add_zero] at hir
    rw [Frame.copySliceAux, Frame.copySliceAux]
    simp only [beq_self_eq_true, ↓reduceDIte]
    exact ⟨hdstAg.1, hdstAg.2.1, hdstAg.2.2.1, hdstAg.2.2.2.1, fun s hs hp' ha hb hza hzb =>
      hdstAg.2.2.2.2 s hs (hstep s.toNat hs hp' (fun ⟨h1, h2⟩ =>
        Nat.not_lt.mpr (hir ▸ h1) h2)) ha hb hza hzb⟩
  | k + 1, P, P', dstA, dstB, i, rem, hdstA, hdstB, hdstSzA, hdstSzB, hir, hn, hdstAg, hstep => by
    have hne : rem ≠ 0 := fun hz => by rw [hz] at hn; cases hn
    have hbeq : (rem == 0) = false := beq_false_of_ne hne
    have hpos : 0 < rem.toNat := hn ▸ Nat.zero_lt_succ k
    have hlt : i.toNat < count.toNat := Frame.u16_i_lt_of_hir hir hpos
    have hsumD : dstBase.toNat + i.toNat < 65536 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hdstA.1
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      Frame.u16_add_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) count.toBitVec.isLt)
    have hrem1 : (rem - 1).toNat = k := by rw [Frame.u16_sub_one_toNat hne, hn]; rfl
    have hiof : UInt16.ofNat i.toNat = i := UInt16.ofNat_toNat
    have hsA := Frame.slice_slotOk_at hsrcA hlt
    have hsB := Frame.slice_slotOk_at hsrcB hlt
    have hdA := Frame.slice_slotOk_at hdstA hlt
    have hdB := Frame.slice_slotOk_at hdstB hlt
    have hvEq : Frame.slotGet srcB (srcBase + i) hsB hsrcSzB =
        Frame.slotGet srcA (srcBase + i) hsA hsrcSzA := by
      have hr := hsrcEq i.toNat hlt (hiof.symm ▸ hsA) (hiof.symm ▸ hsB)
      simpa [hiof] using hr
    let midP : Nat → Prop := fun v => P v ∨ v = dstBase.toNat + i.toNat
    have hdstAg' : FramePredAgree nsDst midP
        (Frame.slotSet dstA (dstBase + i) (Frame.slotGet srcA (srcBase + i) hsA hsrcSzA)
          hdA hdstSzA)
        (Frame.slotSet dstB (dstBase + i) (Frame.slotGet srcB (srcBase + i) hsB hsrcSzB)
          hdB hdstSzB) := by
      rw [hvEq]
      refine ⟨by rw [Frame.slotSet_size]; exact hdstAg.1,
        by rw [Frame.slotSet_size]; exact hdstAg.2.1,
        by rw [Frame.slotSet_size]; exact hdstAg.2.2.1,
        by rw [Frame.slotSet_size]; exact hdstAg.2.2.2.1, ?_⟩
      intro s2 hs2 hmp ha2 hb2 hza2 hzb2
      have ha2' : Frame.SlotOk dstA s2 := by
        unfold Frame.SlotOk at ha2 ⊢; rwa [Frame.slotSet_size] at ha2
      have hb2' : Frame.SlotOk dstB s2 := by
        unfold Frame.SlotOk at hb2 ⊢; rwa [Frame.slotSet_size] at hb2
      by_cases heq : dstBase + i = s2
      · subst heq
        exact (Frame.get_set_same dstB _ _ hdB hdstSzB).trans
          (Frame.get_set_same dstA _ _ hdA hdstSzA).symm
      · rw [Frame.get_set_other dstA _ s2 _ heq hdA ha2' hdstSzA,
          Frame.get_set_other dstB _ s2 _ heq hdB hb2' hdstSzB]
        have hne_nat : s2.toNat ≠ dstBase.toNat + i.toNat := fun h =>
          heq (UInt16.toNat.inj (by rw [Frame.u16_add_toNat hsumD]; exact h.symm))
        exact hdstAg.2.2.2.2 s2 hs2 (hmp.resolve_right hne_nat) ha2' hb2' hdstSzA hdstSzB
    have hstep' : ∀ v, v < nsDst.toNat → P' v →
        ¬(dstBase.toNat + (i + 1).toNat ≤ v ∧ v < dstBase.toNat + count.toNat) → midP v := by
      intro v hv hp' hout
      by_cases heq : v = dstBase.toNat + i.toNat
      · exact Or.inr heq
      · refine Or.inl (hstep v hv hp' fun ⟨h1, h2⟩ => hout ⟨?_, h2⟩)
        rw [hi1, ← Nat.add_assoc]
        exact Nat.lt_of_le_of_ne h1 (Ne.symm heq)
    rw [Frame.copySliceAux, Frame.copySliceAux]
    simp only [hbeq, Bool.false_eq_true, ↓reduceDIte]
    exact copySliceAux_predAgree_nat srcBase dstBase count hsrcA hsrcB hsrcSzA hsrcSzB hleS hleD
      hsrcEq k midP P' _ _ (i + 1) (rem - 1) _ _ _ _
      (Frame.u16_step_hir hir (by simp [hbeq])) hrem1 hdstAg' hstep'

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
  have hsrcEq : ∀ (j : Nat) (hj : j < count.toNat)
      (ha : Frame.SlotOk srcA (srcBase + UInt16.ofNat j))
      (hb : Frame.SlotOk srcB (srcBase + UInt16.ofNat j)),
      Frame.get srcB (srcBase + UInt16.ofNat j) hb hsrcSzB =
        Frame.get srcA (srcBase + UInt16.ofNat j) ha hsrcSzA := by
    intro j hj ha hb
    have hjlt : j < 65536 := Nat.lt_trans hj count.toBitVec.isLt
    have hjNat : (UInt16.ofNat j).toNat = j := by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hjlt]
    have hsum : srcBase.toNat + (UInt16.ofNat j).toNat < 65536 := by
      rw [hjNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hsrcA.1
    have hltNs : (srcBase + UInt16.ofNat j).toNat < nsSrc.toNat := by
      rw [Frame.u16_add_toNat hsum, hjNat]; exact u16_sum_lt_of_le hleS hj
    have hlv : srcRow.getD (srcBase + UInt16.ofNat j).toNat false = true := by
      rw [Frame.u16_add_toNat hsum, hjNat]; exact hsrcLive j hj
    exact hsrcAg.get_eq hltNs hlv ha hb hsrcSzA hsrcSzB
  have h0 : (0 : UInt16).toNat = 0 := rfl
  have hres := copySliceAux_predAgree_nat srcBase dstBase count hsrcA hsrcB hsrcSzA hsrcSzB
    hleS hleD hsrcEq count.toNat
    (fun v => dstRow.getD v false = true) (fun v => dstRow'.getD v false = true)
    dstA dstB 0 count hdstA hdstB hdstSzA hdstSzB (Nat.zero_add count.toNat) rfl
    hdstAg.2 (by simpa [h0] using hstep)
  unfold Frame.copySlice
  exact ⟨hdstRow', hres⟩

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
