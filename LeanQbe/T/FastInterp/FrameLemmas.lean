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
# Register & Spill Frame Lemmas (`LeanQbe.T.FastInterp.FrameLemmas`)

Proofs (`<= std3`, zero FFI, strict module imports) for `LeanQbe.T.FastInterp.Frame`:
- `R16.get_zero`, `R16.get_set_same`, `R16.get_set_other`
- `Frame.get_set_same`, `Frame.get_set_other`, `Frame.withSet_eq`, `Frame.withSetCold_eq`
- `FrameRel` (abstract `List UInt64` frame vs `(R16, ByteArray)` concrete frame)
- `FrameRel.set`, `FrameRel.initZero`, `Frame.readSlice_eq`, `Frame.copySlice_rel`
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. `R16` Register-Bank Lemmas -/

public theorem R16.get_zero (i : UInt16) : R16.zero.get i = 0 := by
  unfold R16.get R16.zero
  split <;> rfl

private theorem u16_ge_16_of_ne (i : UInt16)
    (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3)
    (h4 : i ≠ 4) (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7)
    (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11)
    (h12 : i ≠ 12) (h13 : i ≠ 13) (h14 : i ≠ 14) (h15 : i ≠ 15) :
    ¬ i.toNat < 16 := by
  intro hlt
  have hne : ∀ k : Nat, k < 16 → i.toNat ≠ k := by
    intro k hk heq
    have hi_eq : i = UInt16.ofNat k := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change i.toNat = (UInt16.ofNat k).toNat
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact heq
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 hi_eq
    · exact h1 hi_eq
    · exact h2 hi_eq
    · exact h3 hi_eq
    · exact h4 hi_eq
    · exact h5 hi_eq
    · exact h6 hi_eq
    · exact h7 hi_eq
    · exact h8 hi_eq
    · exact h9 hi_eq
    · exact h10 hi_eq
    · exact h11 hi_eq
    · exact h12 hi_eq
    · exact h13 hi_eq
    · exact h14 hi_eq
    · exact h15 hi_eq
  exact hne i.toNat hlt rfl

public theorem R16.get_set_eq_ite (r : R16) (i j : UInt16) (v : UInt64) :
    (r.set i v).get j = if i.toNat < 16 ∧ i = j then v else r.get j := by
  by_cases hij : i = j
  · subst hij
    unfold R16.set
    split
    all_goals
      first
      | (next h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
        have hge := u16_ge_16_of_ne i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        simp [hge])
      | (simp [R16.get]; try rfl)
  · simp only [hij, and_false, ↓reduceIte]
    unfold R16.set
    split
    all_goals
      first
      | rfl
      | (subst_vars; unfold R16.get; split <;> first
        | rfl
        | (subst_vars; exact absurd rfl hij))

public theorem R16.get_set_same (r : R16) (i : UInt16) (hi16 : i.toNat < 16) (v : UInt64) :
    (r.set i v).get i = v := by
  rw [R16.get_set_eq_ite]
  simp [hi16]

public theorem R16.get_set_other (r : R16) (i j : UInt16) (hne : i ≠ j) (v : UInt64) :
    (r.set i v).get j = r.get j := by
  rw [R16.get_set_eq_ite]
  simp [hne]

/-! ## 2. `ByteArray` Slice & `spillGet` / `spillSet` Lemmas -/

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

private theorem spillOff_toNat_pub {s : UInt16} (hs : 16 ≤ s.toNat) :
    (Frame.spillOff s).toNat = (s.toNat - 16) * 8 := by
  have h16lt : (16 : UInt16).toNat = 16 := rfl
  have hsub : (s - 16).toNat = s.toNat - 16 := by
    rw [UInt16.toNat_sub_of_le s 16 (by simpa [UInt16.le_iff_toNat_le] using hs), h16lt]
  have hs_lt : s.toNat < 65536 := s.toBitVec.isLt
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hsz_8 : 8 < 2 ^ System.Platform.numBits := by omega
  have hsz_mul : (s.toNat - 16) * 8 < 2 ^ System.Platform.numBits := by omega
  unfold Frame.spillOff
  rw [USize.toNat_mul, UInt16.toNat_toUSize, USize.toNat_ofNat, hsub,
    Nat.mod_eq_of_lt hsz_8, Nat.mod_eq_of_lt hsz_mul]

public theorem spillGet_spillSet_same (hi : ByteArray) (s : UInt16) (v : UInt64)
    (hs : 16 ≤ s.toNat) (h : (s.toNat - 16) * 8 + 7 < hi.size)
    (hsz : hi.size < USize.size) :
    Frame.spillGet (Frame.spillSet hi s v hs h hsz) s hs
      (Frame.spillSet_size hi s v hs h hsz ▸ h)
      (Frame.spillSet_size hi s v hs h hsz ▸ hsz) = v := by
  unfold Frame.spillGet Frame.spillSet
  rw [ld8_eq_spec, st8_eq_spec]
  unfold ld8Spec ldKSpec st8Spec stKSpec
  rw [spillOff_toNat_pub hs, readBytesNatIn_eq,
    baSlice_eq_drop_take _ _ 8 (by rw [writeBytesNatIn_size]; omega),
    writeBytesNatIn_data_toList _ _ _ _ (by omega)]
  have hbalen : hi.data.toList.length = hi.size := Array.length_toList
  rw [list_drop_take_append_self _ _ _ ((s.toNat - 16) * 8) 8
    (by rw [List.length_take, hbalen]; omega) (Nat.toBytes_length 8 _),
    nat_ofBytes_toBytes_eq]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt64.ofNat (v.toNat % 2 ^ (8 * 8))).toNat = v.toNat
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hv, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv]

public theorem spillGet_spillSet_other (hi : ByteArray) (s1 s2 : UInt16) (v : UInt64)
    (hs1 : 16 ≤ s1.toNat) (hs2 : 16 ≤ s2.toNat) (hne : s1 ≠ s2)
    (h1 : (s1.toNat - 16) * 8 + 7 < hi.size)
    (h2 : (s2.toNat - 16) * 8 + 7 < hi.size)
    (hsz : hi.size < USize.size) :
    Frame.spillGet (Frame.spillSet hi s1 v hs1 h1 hsz) s2 hs2
      (Frame.spillSet_size hi s1 v hs1 h1 hsz ▸ h2)
      (Frame.spillSet_size hi s1 v hs1 h1 hsz ▸ hsz) =
      Frame.spillGet hi s2 hs2 h2 hsz := by
  unfold Frame.spillGet Frame.spillSet
  rw [ld8_eq_spec, ld8_eq_spec, st8_eq_spec]
  unfold ld8Spec ldKSpec st8Spec stKSpec
  rw [spillOff_toNat_pub hs1, spillOff_toNat_pub hs2, readBytesNatIn_eq, readBytesNatIn_eq,
    baSlice_eq_drop_take _ _ 8 (by rw [writeBytesNatIn_size]; omega),
    baSlice_eq_drop_take hi _ 8 (by omega),
    writeBytesNatIn_data_toList _ _ _ _ (by omega)]
  have hbalen : hi.data.toList.length = hi.size := Array.length_toList
  have hne_nat : s1.toNat ≠ s2.toNat := fun heq =>
    hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
  have hslice : ((hi.data.toList.take ((s1.toNat - 16) * 8) ++ Nat.toBytes 8 v.toNat ++
      hi.data.toList.drop ((s1.toNat - 16) * 8 + 8)).drop ((s2.toNat - 16) * 8)).take 8 =
      (hi.data.toList.drop ((s2.toNat - 16) * 8)).take 8 := by
    by_cases hlt : s2.toNat < s1.toNat
    · have hle : (s2.toNat - 16) * 8 + 8 ≤ (s1.toNat - 16) * 8 := by omega
      rw [list_drop_take_append_left _ _ _ ((s1.toNat - 16) * 8) ((s2.toNat - 16) * 8) 8 8
        (by rw [List.length_take, hbalen]; omega) hle, List.take_drop]
      have hmin : min ((s2.toNat - 16) * 8 + 8) ((s1.toNat - 16) * 8) =
          (s2.toNat - 16) * 8 + 8 := by omega
      rw [List.take_take, hmin, ← List.take_drop]
    · have hle : (s1.toNat - 16) * 8 + 8 ≤ (s2.toNat - 16) * 8 := by omega
      rw [list_drop_take_append_right _ _ _ ((s1.toNat - 16) * 8) ((s2.toNat - 16) * 8) 8 8
        (by rw [List.length_take, hbalen]; omega) (Nat.toBytes_length 8 _) hle, List.drop_drop]
      congr 2; omega
  rw [hslice]

/-! ## 3. Unified `Frame.get` / `Frame.set` / `Frame.withSet` Lemmas -/

public theorem Frame.get_set_same (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    let p := Frame.set lo hi s v h hsz
    Frame.get p.1 p.2 s (fun hs16 => Frame.set_size lo hi s v h hsz ▸ h hs16)
      (Frame.set_size lo hi s v h hsz ▸ hsz) = v := by
  dsimp only
  unfold Frame.set Frame.withSet Frame.get
  by_cases hs : s < 16
  · simp only [hs, ↓reduceDIte]
    exact R16.get_set_same lo s hs v
  · simp only [hs, ↓reduceDIte]
    exact spillGet_spillSet_same hi s v (Frame.u16_not_lt_16 hs) (h (Frame.u16_not_lt_16 hs)) hsz

public theorem Frame.get_set_other (lo : R16) (hi : ByteArray) (s1 s2 : Slot) (v : UInt64)
    (hne : s1 ≠ s2)
    (h1 : Frame.SlotOk hi s1) (h2 : Frame.SlotOk hi s2) (hsz : hi.size < USize.size) :
    let p := Frame.set lo hi s1 v h1 hsz
    Frame.get p.1 p.2 s2 (fun hs16 => Frame.set_size lo hi s1 v h1 hsz ▸ h2 hs16)
      (Frame.set_size lo hi s1 v h1 hsz ▸ hsz) = Frame.get lo hi s2 h2 hsz := by
  dsimp only
  unfold Frame.set Frame.withSet Frame.get
  by_cases hs1 : s1 < 16 <;> by_cases hs2 : s2 < 16 <;> simp only [hs1, hs2, ↓reduceDIte]
  · exact R16.get_set_other lo s1 s2 hne v
  · exact spillGet_spillSet_other hi s1 s2 v (Frame.u16_not_lt_16 hs1) (Frame.u16_not_lt_16 hs2)
      hne (h1 (Frame.u16_not_lt_16 hs1)) (h2 (Frame.u16_not_lt_16 hs2)) hsz

public theorem Frame.withSet_eq (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : Frame.SlotOk hi s) (hsz : hi.size < USize.size)
    {α : Type} (k : R16 → (hi' : ByteArray) → hi'.size = hi.size → α) :
    Frame.withSet lo hi s v h hsz k =
      let p := Frame.set lo hi s v h hsz
      k p.1 p.2 (Frame.set_size lo hi s v h hsz) := by
  unfold Frame.set Frame.withSet
  by_cases hs : s < 16 <;> simp only [hs, ↓reduceDIte] <;> try rfl

public theorem Frame.withSetCold_eq (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : Frame.SlotOk hi s) (hsz : hi.size < USize.size)
    {α : Type} (k : R16 → (hi' : ByteArray) → hi'.size = hi.size → α) :
    Frame.withSetCold lo hi s v h hsz k = Frame.withSet lo hi s v h hsz k := by
  unfold Frame.withSetCold Frame.withSet R16.setCold
  split <;> rfl

/-! ## 4. `FrameRel` and `call`/`ret` Slice Lemmas -/

/-- Agreement between an abstract `List UInt64` frame of `numSlots` and concrete `(lo, hi)`. -/
@[expose] public def FrameRel (numSlots : UInt16) (af : List UInt64)
    (lo : R16) (hi : ByteArray) : Prop :=
  af.length = numSlots.toNat ∧
  hi.size = (numSlots.toNat - 16) * 8 ∧
  ∀ (s : Slot), s.toNat < numSlots.toNat →
    ∀ (hs : Frame.SlotOk hi s) (hsz : hi.size < USize.size),
      Frame.get lo hi s hs hsz = AVM.frameGet af s

public theorem FrameRel.slotOk {numSlots : UInt16} {af : List UInt64} {lo : R16} {hi : ByteArray}
    (hrel : FrameRel numSlots af lo hi) {s : Slot} (hs : s.toNat < numSlots.toNat) :
    Frame.SlotOk hi s := by
  intro hs16
  rw [hrel.2.1]
  omega

public theorem FrameRel.sliceOk {numSlots : UInt16} {af : List UInt64} {lo : R16} {hi : ByteArray}
    (hrel : FrameRel numSlots af lo hi) {base count : UInt16}
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.SliceOk hi base count := by
  have hns : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
  refine ⟨by omega, fun i hi_lt h16 => ?_⟩
  rw [hrel.2.1]
  omega

public theorem FrameRel.hi_lt_usize {numSlots : UInt16} {af : List UInt64}
    {lo : R16} {hi : ByteArray} (hrel : FrameRel numSlots af lo hi) :
    hi.size < USize.size := by
  rw [hrel.2.1]
  have hns : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  omega

public theorem FrameRel.get {numSlots : UInt16} {af : List UInt64} {lo : R16} {hi : ByteArray}
    (hrel : FrameRel numSlots af lo hi) {s : Slot} (hs : s.toNat < numSlots.toNat)
    (hslot : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    Frame.get lo hi s hslot hsz = AVM.frameGet af s :=
  hrel.2.2 s hs hslot hsz

public theorem FrameRel.set {numSlots : UInt16} {af : List UInt64} {lo : R16} {hi : ByteArray}
    (hrel : FrameRel numSlots af lo hi) {s : Slot} (hs : s.toNat < numSlots.toNat) (v : UInt64)
    (hslot : Frame.SlotOk hi s) (hsz : hi.size < USize.size) :
    let p := Frame.set lo hi s v hslot hsz
    FrameRel numSlots (AVM.frameSet af s v) p.1 p.2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold AVM.frameSet; rw [List.length_set, hrel.1]
  · rw [Frame.set_size]; exact hrel.2.1
  · intro s2 hs2 hslot2 hsz2
    have hszEq : (Frame.set lo hi s v hslot hsz).2.size = hi.size := Frame.set_size ..
    have hslot2' : Frame.SlotOk hi s2 := fun h16 => hszEq ▸ hslot2 h16
    have haf_lt : s.toNat < af.length := by rw [hrel.1]; exact hs
    by_cases heq : s = s2
    · subst heq
      rw [Frame.get_set_same lo hi s v hslot hsz]
      unfold AVM.frameGet AVM.frameSet
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_self haf_lt]
    · rw [Frame.get_set_other lo hi s s2 v heq hslot hslot2' hsz]
      rw [hrel.2.2 s2 hs2 hslot2' hsz]
      unfold AVM.frameGet AVM.frameSet
      have hne_nat : s.toNat ≠ s2.toNat := fun hn =>
        heq (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_nat]

public theorem FrameRel.initZero (numSlots : UInt16) :
    FrameRel numSlots (AVM.initFrame numSlots.toNat []) R16.zero (Frame.initSpill numSlots) := by
  refine ⟨?_, Frame.initSpill_size numSlots, ?_⟩
  · unfold AVM.initFrame; simp
  · intro s hs hslot hsz
    unfold AVM.frameGet AVM.initFrame Frame.get
    simp only [List.take_nil, List.length_nil, Nat.sub_zero, List.nil_append,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, hs, ↓reduceIte, Option.getD_some]
    split
    · exact R16.get_zero s
    · next hns =>
      have hs16 : 16 ≤ s.toNat := Frame.u16_not_lt_16 hns
      unfold Frame.spillGet
      rw [ld8_eq_spec]
      unfold ld8Spec ldKSpec
      rw [spillOff_toNat_pub hs16, readBytesNatIn_eq,
        baSlice_eq_drop_take _ _ 8 (by have := hslot hs16; omega)]
      have hinit_list : (Frame.initSpill numSlots).data.toList =
          List.replicate ((numSlots.toNat - 16) * 8) 0 := by
        unfold Frame.initSpill
        split
        · next hle =>
          have : numSlots.toNat ≤ 16 := hle
          have hz : (numSlots.toNat - 16) * 8 = 0 := by omega
          rw [hz]; rfl
        · simp [zeroBytes]
      rw [hinit_list, List.drop_replicate, List.take_replicate]
      have hmin : min 8 ((numSlots.toNat - 16) * 8 - (s.toNat - 16) * 8) = 8 := by omega
      rw [hmin]
      rfl

private theorem readSliceAux_eq {numSlots : UInt16} {af : List UInt64}
    {lo : R16} {hi : ByteArray} (hrel : FrameRel numSlots af lo hi)
    (base count i rem : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.readSliceAux lo hi base count i rem h hsz hir =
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
    {lo : R16} {hi : ByteArray} (hrel : FrameRel numSlots af lo hi)
    (base count : UInt16) (h : Frame.SliceOk hi base count) (hsz : hi.size < USize.size)
    (hle : base.toNat + count.toNat ≤ numSlots.toNat) :
    Frame.readSlice lo hi base count h hsz = AVM.readSlice af base.toNat count.toNat := by
  unfold Frame.readSlice
  simpa using readSliceAux_eq hrel base count 0 count h hsz (by simp) hle

private theorem copySliceAux_rel {nsSrc nsDst : UInt16} {afSrc afDst : List UInt64}
    {srcLo : R16} {srcHi : ByteArray} (srcBase : UInt16)
    {dstLo : R16} {dstHi : ByteArray} (dstBase count i rem : UInt16)
    (hsrcRel : FrameRel nsSrc afSrc srcLo srcHi)
    (hdstRel : FrameRel nsDst afDst dstLo dstHi)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat) :
    let p := Frame.copySliceAux srcLo srcHi srcBase dstLo dstHi dstBase count i rem
      hsrc hdst hsrcSz hdstSz hir
    FrameRel nsDst
      (AVM.writeSlice afDst (dstBase.toNat + i.toNat)
        (AVM.readSlice afSrc (srcBase.toNat + i.toNat) rem.toNat))
      p.1 p.2 := by
  unfold Frame.copySliceAux
  split
  · next hrem =>
    have hrem_eq : rem = 0 := by simpa using hrem
    subst hrem_eq
    dsimp only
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
    have hv : Frame.get srcLo srcHi (srcBase + i) hsSlot hsrcSz =
        AVM.frameGet afSrc (srcBase + i) :=
      hsrcRel.get (by rw [Frame.u16_add_toNat hsumS]; omega) hsSlot hsrcSz
    have hdstRel' := hdstRel.set (s := dstBase + i)
      (by rw [Frame.u16_add_toNat hsumD]; omega)
      (Frame.get srcLo srcHi (srcBase + i) hsSlot hsrcSz) hdSlot hdstSz
    have hih := copySliceAux_rel srcBase dstBase count (i + 1) (rem - 1)
      hsrcRel hdstRel' hsrc (hdstRel'.sliceOk hleD) hsrcSz hdstRel'.hi_lt_usize
      (by rw [hi1, hrem1]; omega) hleS hleD
    have hlist :
        AVM.writeSlice
          (AVM.frameSet afDst (dstBase + i) (Frame.get srcLo srcHi (srcBase + i) hsSlot hsrcSz))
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
    {srcLo : R16} {srcHi : ByteArray} (srcBase : UInt16)
    {dstLo : R16} {dstHi : ByteArray} (dstBase count : UInt16)
    (hsrcRel : FrameRel nsSrc afSrc srcLo srcHi)
    (hdstRel : FrameRel nsDst afDst dstLo dstHi)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hleS : srcBase.toNat + count.toNat ≤ nsSrc.toNat)
    (hleD : dstBase.toNat + count.toNat ≤ nsDst.toNat) :
    let p := Frame.copySlice srcLo srcHi srcBase dstLo dstHi dstBase count hsrc hdst hsrcSz hdstSz
    FrameRel nsDst
      (AVM.writeSlice afDst dstBase.toNat (AVM.readSlice afSrc srcBase.toNat count.toNat))
      p.1 p.2 := by
  unfold Frame.copySlice
  simpa using copySliceAux_rel srcBase dstBase count 0 count hsrcRel hdstRel hsrc hdst
    hsrcSz hdstSz (by simp) hleS hleD

end LeanQbe.T.FastInterp
