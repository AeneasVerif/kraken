/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CallBank
public import LeanQbe.T.FastInterp.ProgClosed

/-!
# Structural Soundness Lemmas for `CallBank`
(`LeanQbe.T.FastInterp.CallBankLemmas`)

Proves:
* Control-word packing round-trips (`unpackRetBase_packRetMeta`, `unpackRetCount_packRetMeta`,
  `usize_toUInt64_toUSize`) and `writeCtl` / `growCtl` / `flatStack` invariants.
* Abstract call/return specifications (`CallBank.execCall_spec`, `CallBank.execRet_nil`,
  `CallBank.execRet_cons`).
* Non-call/ret step irrelevance (`stepSafeAux_nonCallRet_next`) and load/store address congruence.

Liveness-gated simulation (`ProgLiveGate`, `LiveStateRel`, `PackStateRel`) lives in
`LeanQbe.T.FastInterp.CallBankLiveLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 0. Compact Pure-`Nat` / `BitVec` Helpers -/

private theorem zero_lt_usize_size : 0 < USize.size :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos 32) USize.le_size

private theorem zero_lt_maxDepth : 0 < callBankMaxDepth.toNat :=
  callBankMaxDepth_toNat ▸ Nat.zero_lt_succ 16383

private theorem initCtl_le_max : 256 ≤ callBankMaxDepth.toNat * 16 := by
  rw [callBankMaxDepth_toNat]; decide

private theorem ne_maxDepth_add1_of_le {n : Nat} (h : n ≤ callBankMaxDepth.toNat) :
    n ≠ (callBankMaxDepth + 1).toNat :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt h
    (by rw [callBankMaxDepth_toNat, callBankMaxDepth_add1_toNat]; exact Nat.lt_succ_self _))

private theorem not_maxDepth_add1_lt :
    ¬ (callBankMaxDepth + 1).toNat < callBankMaxDepth.toNat := by
  rw [callBankMaxDepth_toNat, callBankMaxDepth_add1_toNat]
  exact Nat.not_lt.mpr (Nat.le_succ 16384)

private theorem two_mul_add_one_lt_two_mul {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have hle : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, Nat.mul_one] at hle
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * a + 1)) hle

private theorem slot1_lt_65536 {d : Nat} (hd : d < callBankMaxDepth.toNat) :
    2 * d + 1 < 65536 := by
  rw [callBankMaxDepth_toNat] at hd
  exact Nat.lt_trans (two_mul_add_one_lt_two_mul hd) (by decide : 2 * 16384 < 65536)

private theorem slot0_lt_65536 {d : Nat} (hd : d < callBankMaxDepth.toNat) :
    2 * d < 65536 :=
  Nat.lt_trans (Nat.lt_succ_self (2 * d)) (slot1_lt_65536 hd)

private theorem slot_lt_65536_of_lt {s d : Nat} (hs : s < 2 * d)
    (hd : d < callBankMaxDepth.toNat) : s < 65536 :=
  Nat.lt_trans hs (slot0_lt_65536 hd)

private theorem slot_bytes_le_of_lt {s d sz : Nat} (hs : s < 2 * d) (hctl : d * 16 ≤ sz) :
    (s + 1) * 8 ≤ sz := by
  have h1 : (s + 1) * 8 ≤ (2 * d) * 8 := Nat.mul_le_mul_right 8 hs
  rw [Nat.mul_comm 2 d, Nat.mul_assoc] at h1
  exact Nat.le_trans h1 hctl

private theorem slot1_bytes_le {d sz : Nat} (hctl : (d + 1) * 16 ≤ sz) :
    (2 * d + 1 + 1) * 8 ≤ sz :=
  slot_bytes_le_of_lt (two_mul_add_one_lt_two_mul (Nat.lt_succ_self d)) hctl

private theorem slot0_bytes_le {d sz : Nat} (hctl : (d + 1) * 16 ≤ sz) :
    (2 * d + 1) * 8 ≤ sz :=
  Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.le_succ _)) (slot1_bytes_le hctl)

private theorem sub1_lt_of_le {a b : Nat} (ha : 0 < a) (hle : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt ha Nat.zero_lt_one) hle

private theorem usize_shl3_toNat {x : USize} (hx : x.toNat < 2 ^ 61) :
    (x.toUInt64 <<< 3).toNat = x.toNat * 8 := by
  have h64 : x.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (by decide : 0 < 8))
      (by decide : 2 ^ 61 * 8 ≤ 2 ^ 64)
  rw [UInt64.toNat_shiftLeft, USize.toNat_toUInt64]
  change (x.toNat <<< (3 % 64)) % 2 ^ 64 = x.toNat * 8
  rw [show 3 % 64 = 3 from rfl, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl]
  exact Nat.mod_eq_of_lt h64

/-! ## 1. Control-Word Round-Trips & `flatStack` Structural Lemmas -/

public theorem unpackRetBase_packRetMeta (rb rc : UInt16) (spDelta : UInt32 := 0) :
    unpackRetBase (packRetMeta rb rc spDelta) = rb := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold unpackRetBase packRetMeta
  have hi32 : i < 32 := Nat.lt_trans hi (by decide : 16 < 32)
  have hi64 : i < 64 := Nat.lt_trans hi (by decide : 16 < 64)
  simp only [UInt64.toBitVec_toUInt16, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt16.toBitVec_toUInt64, UInt32.toBitVec_toUInt64, BitVec.shiftLeft_eq',
    show (UInt64.toBitVec 16 % 64).toNat = 16 from rfl,
    show (UInt64.toBitVec 32 % 64).toNat = 32 from rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, hi32, hi64, decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false]

public theorem unpackRetCount_packRetMeta (rb rc : UInt16) (spDelta : UInt32 := 0) :
    unpackRetCount (packRetMeta rb rc spDelta) = rc := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold unpackRetCount packRetMeta
  have hi64 : i < 64 := Nat.lt_trans hi (by decide : 16 < 64)
  have h16 : ¬(16 + i < 16) := Nat.not_lt.mpr (Nat.le_add_right 16 i)
  have h32 : 16 + i < 32 := Nat.add_lt_add_left hi 16
  have h64 : 16 + i < 64 := Nat.lt_trans h32 (by decide : 32 < 64)
  have hsub : 16 + i - 16 = i := Nat.add_sub_cancel_left 16 i
  have hrb0 : rb.toBitVec.getLsbD (16 + i) = false :=
    BitVec.getLsbD_of_ge rb.toBitVec (16 + i) (Nat.le_add_right 16 i)
  simp only [UInt64.toBitVec_toUInt16, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt16.toBitVec_toUInt64, UInt32.toBitVec_toUInt64,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    show (UInt64.toBitVec 16 % 64).toNat = 16 from rfl,
    show (UInt64.toBitVec 32 % 64).toNat = 32 from rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hi, hi64, h16, h32, h64, hsub, hrb0,
    decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]

public theorem unpackSpDelta_packRetMeta (rb rc : UInt16) (spDelta : UInt32 := 0) :
    unpackSpDelta (packRetMeta rb rc spDelta) = spDelta := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold unpackSpDelta packRetMeta
  have hi64 : i < 64 := Nat.lt_trans hi (by decide : 32 < 64)
  have h32 : ¬(32 + i < 32) := Nat.not_lt.mpr (Nat.le_add_right 32 i)
  have h64 : 32 + i < 64 := Nat.add_lt_add_left hi 32
  have hsub32 : 32 + i - 32 = i := Nat.add_sub_cancel_left 32 i
  have hrb0 : rb.toBitVec.getLsbD (32 + i) = false :=
    BitVec.getLsbD_of_ge rb.toBitVec (32 + i)
      (Nat.le_trans (by decide : 16 ≤ 32) (Nat.le_add_right 32 i))
  have hrc0 : rc.toBitVec.getLsbD (32 + i - 16) = false := by
    refine BitVec.getLsbD_of_ge rc.toBitVec (32 + i - 16) ?_
    rw [show 32 + i - 16 = 16 + i from by
      rw [show (32 : Nat) = 16 + 16 from rfl, Nat.add_assoc, Nat.add_sub_cancel_left]]
    exact Nat.le_add_right 16 i
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt16.toBitVec_toUInt64, UInt32.toBitVec_toUInt64,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    show (UInt64.toBitVec 16 % 64).toNat = 16 from rfl,
    show (UInt64.toBitVec 32 % 64).toNat = 32 from rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hi, hi64, h32, h64, hsub32, hrb0, hrc0,
    decide_true, decide_false, Bool.not_false,
    Bool.true_and, Bool.and_false, Bool.false_or]

public theorem usize_toUInt64_toUSize (x : USize) : x.toUInt64.toUSize = x := by
  apply USize.toNat.inj
  have hx : x.toNat < 2 ^ System.Platform.numBits := x.toFin.isLt
  rw [UInt64.toNat_toUSize, USize.toNat_toUInt64, Nat.mod_eq_of_lt hx]

public theorem usize_shl3_shr3 {x : USize} (hx : x.toNat < 2 ^ 61) :
    ((x.toUInt64 <<< 3) >>> 3).toUSize = x := by
  apply USize.toNat.inj
  have hlt : x.toNat < 2 ^ System.Platform.numBits := x.toFin.isLt
  have hval : ((x.toUInt64 <<< 3) >>> 3).toNat = x.toNat := by
    rw [UInt64.toNat_shiftRight, usize_shl3_toNat hx]
    change (x.toNat * 8) >>> (3 % 64) = x.toNat
    rw [show 3 % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl]
    exact Nat.mul_div_cancel x.toNat (by decide : 0 < 8)
  rw [UInt64.toNat_toUSize, hval, Nat.mod_eq_of_lt hlt]

private theorem callBank_slot0_u16 {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d * 2).toUInt16 = UInt16.ofNat (2 * d.toNat) := by
  apply UInt16.toNat.inj
  rw [callBank_slot0_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (slot0_lt_65536 hd)]

private theorem callBank_slot1_u16 {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d * 2 + 1).toUInt16 = UInt16.ofNat (2 * d.toNat + 1) := by
  apply UInt16.toNat.inj
  rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (slot1_lt_65536 hd)]

public theorem readCtlPcD_eq {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlPcD ctl d.toNat = readCtlPc ctl d hd hctl hmax := by
  unfold readCtlPcD readCtlPc
  rw [readCtlSlotD_eq_slotGet (slot0_lt_65536 hd) (slot0_bytes_le hctl) (ctl_size_lt_usize hmax)]
  congr 2; simp only [callBank_slot0_u16 hd]

public theorem readCtlRetCountD_eq {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlRetCountD ctl d.toNat = readCtlRetCount ctl d hd hctl hmax := by
  unfold readCtlRetCountD readCtlRetCount readCtlRetMeta
  rw [readCtlSlotD_eq_slotGet (slot1_lt_65536 hd) (slot1_bytes_le hctl) (ctl_size_lt_usize hmax)]
  congr 1; simp only [callBank_slot1_u16 hd]

public theorem readCtlSpDeltaD_eq {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlSpDeltaD ctl d.toNat = readCtlSpDelta ctl d hd hctl hmax := by
  unfold readCtlSpDeltaD readCtlSpDelta readCtlRetMeta
  rw [readCtlSlotD_eq_slotGet (slot1_lt_65536 hd) (slot1_bytes_le hctl) (ctl_size_lt_usize hmax)]
  congr 1; simp only [callBank_slot1_u16 hd]

public theorem growCtl_bytePrefix {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    Frame.BytePrefix ctl (growCtl ctl d) := by
  have hsz' : (growCtl ctl d).size < USize.size := ctl_size_lt_usize (growCtl_size_le hd hmax)
  by_cases hle : (d + 1) * 16 ≤ ctl.usize
  · have heq : growCtl ctl d = ctl := by unfold growCtl; simp only [hle, ↓reduceIte]
    rw [heq]; exact Frame.BytePrefix.refl (ctl_size_lt_usize hmax)
  · have hgrow : growCtl ctl d =
        ctl ++ zeroBytes ((if (d + 1) * 16 + 256 ≤ callBankMaxDepth * 16
          then (d + 1) * 16 + 256 else callBankMaxDepth * 16).toNat - ctl.size) := by
      unfold growCtl growCtlSlow; simp only [hle, ↓reduceIte]
    rw [hgrow] at hsz' ⊢
    refine ⟨by rw [ByteArray.size_append]; exact Nat.le_add_right _ _, hsz', fun i hi1 hi2 => ?_⟩
    rw [ByteArray.getElem_append_left hi1]

public theorem growCtl_readSlot_old {ctl : ByteArray} {d : USize} {s : Nat}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (hs16 : s < 65536) (hbo : (s + 1) * 8 ≤ ctl.size) :
    readCtlSlotD (growCtl ctl d) s = readCtlSlotD ctl s := by
  have hbp := growCtl_bytePrefix hd hmax
  have hsz := ctl_size_lt_usize hmax
  have hsz' := ctl_size_lt_usize (growCtl_size_le hd hmax)
  have hbo' : (s + 1) * 8 ≤ (growCtl ctl d).size := Nat.le_trans hbo hbp.1
  rw [readCtlSlotD_eq_slotGet hs16 hbo' hsz', readCtlSlotD_eq_slotGet hs16 hbo hsz]
  exact Frame.BytePrefix.get_eq hbp _ _ hsz hsz'

private theorem set_get_same_gen (hi : ByteArray) (s1 s2 : Slot) (v : UInt64)
    (heq : s1 = s2) (h1 : Frame.SlotOk hi s1) (hsz : hi.size < USize.size)
    (h2 : Frame.SlotOk (Frame.set hi s1 v h1 hsz) s2)
    (hsz' : (Frame.set hi s1 v h1 hsz).size < USize.size) :
    Frame.get (Frame.set hi s1 v h1 hsz) s2 h2 hsz' = v := by
  subst heq
  exact Frame.get_set_same hi s1 v h1 hsz

private theorem set_get_other_gen (hi : ByteArray) (s1 s2 : Slot) (v : UInt64)
    (hne : s1 ≠ s2) (h1 : Frame.SlotOk hi s1) (h2 : Frame.SlotOk hi s2) (hsz : hi.size < USize.size)
    (h2' : Frame.SlotOk (Frame.set hi s1 v h1 hsz) s2)
    (hsz' : (Frame.set hi s1 v h1 hsz).size < USize.size) :
    Frame.get (Frame.set hi s1 v h1 hsz) s2 h2' hsz' = Frame.get hi s2 h2 hsz :=
  Frame.get_set_other hi s1 s2 v hne h1 h2 hsz

public theorem writeCtl_readSlot0_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) :
    readCtlSlotD (writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta) (2 * d.toNat) =
      pcByte := by
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pcByte retBase retCount hd hctl hmax spDelta
  rw [readCtlSlotD_eq_slotGet (slot0_lt_65536 hd)
    (by rw [hwsz]; exact slot0_bytes_le hctl) (hwsz ▸ hsz)]
  have hs0 := callBank_slot0_u16 hd
  have hne : (d * 2 + 1).toUInt16 ≠ UInt16.ofNat (2 * d.toNat) := fun heq => by
    have := congrArg UInt16.toNat heq
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (slot0_lt_65536 hd)] at this
    exact Nat.succ_ne_self _ this
  unfold writeCtl; dsimp only
  have hok0 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (UInt16.ofNat (2 * d.toNat)) := by
    rw [← hs0]; unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot0_ok hd hctl
  have hok1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  exact (set_get_other_gen _ (d * 2 + 1).toUInt16 (UInt16.ofNat (2 * d.toNat)) _ hne
    hok1 hok0 hsz1 (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hok0)
    (by rw [Frame.set_size]; exact hsz1)).trans
    (set_get_same_gen ctl (d * 2).toUInt16 (UInt16.ofNat (2 * d.toNat))
      pcByte hs0 (ctl_slot0_ok hd hctl) hsz hok0 hsz1)

private theorem writeCtl_readSlot1_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) :
    readCtlSlotD (writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta) (2 * d.toNat + 1) =
      packRetMeta retBase retCount spDelta := by
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pcByte retBase retCount hd hctl hmax spDelta
  rw [readCtlSlotD_eq_slotGet (slot1_lt_65536 hd)
    (by rw [hwsz]; exact slot1_bytes_le hctl) (hwsz ▸ hsz)]
  have hs1 := callBank_slot1_u16 hd
  unfold writeCtl; dsimp only
  have hok1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  exact set_get_same_gen _ (d * 2 + 1).toUInt16 (UInt16.ofNat (2 * d.toNat + 1))
    (packRetMeta retBase retCount spDelta) hs1 hok1 hsz1
    (by rw [← hs1]; unfold Frame.SlotOk; rw [Frame.set_size]; exact hok1)
    (by rw [Frame.set_size]; exact hsz1)

public theorem writeCtl_readPcD_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) :
    readCtlPcD (writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta) d.toNat =
      (pcByte >>> 3).toUSize := by
  unfold readCtlPcD; rw [writeCtl_readSlot0_eq (spDelta := spDelta)]

public theorem writeCtl_readRetBaseD_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) :
    readCtlRetBaseD (writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta) d.toNat =
      retBase := by
  unfold readCtlRetBaseD
  rw [writeCtl_readSlot1_eq (spDelta := spDelta)]
  exact unpackRetBase_packRetMeta retBase retCount spDelta

public theorem writeCtl_readRetCountD_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) :
    readCtlRetCountD (writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta) d.toNat =
      retCount := by
  unfold readCtlRetCountD
  rw [writeCtl_readSlot1_eq (spDelta := spDelta)]
  exact unpackRetCount_packRetMeta retBase retCount spDelta

public theorem writeCtl_readSpDeltaD_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) :
    readCtlSpDeltaD (writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta) d.toNat =
      spDelta := by
  unfold readCtlSpDeltaD
  rw [writeCtl_readSlot1_eq (spDelta := spDelta)]
  exact unpackSpDelta_packRetMeta retBase retCount spDelta

public theorem writeCtl_readSlot_old (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0)
    {s : Nat} (hs : s < 2 * d.toNat) :
    readCtlSlotD (writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta) s =
      readCtlSlotD ctl s := by
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pcByte retBase retCount hd hctl hmax spDelta
  have hs16 : s < 65536 := slot_lt_65536_of_lt hs hd
  have hbo : (s + 1) * 8 ≤ ctl.size :=
    slot_bytes_le_of_lt hs (Nat.le_trans (Nat.mul_le_mul_right 16 (Nat.le_succ _)) hctl)
  rw [readCtlSlotD_eq_slotGet hs16 (by rw [hwsz]; exact hbo) (hwsz ▸ hsz),
    readCtlSlotD_eq_slotGet hs16 hbo hsz]
  have hne1 : (d * 2 + 1).toUInt16 ≠ UInt16.ofNat s := by
    intro heq
    have := congrArg UInt16.toNat heq
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hs16] at this
    exact Nat.ne_of_gt (Nat.lt_trans hs (Nat.lt_succ_self _)) this
  have hne0 : (d * 2).toUInt16 ≠ UInt16.ofNat s := by
    intro heq
    have := congrArg UInt16.toNat heq
    rw [callBank_slot0_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hs16] at this
    exact Nat.ne_of_gt hs this
  have hoks : Frame.SlotOk ctl (UInt16.ofNat s) := by
    unfold Frame.SlotOk
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hs16]
    rw [Nat.succ_mul] at hbo
    exact Nat.lt_of_succ_le hbo
  have hoks1 : Frame.SlotOk
      (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (UInt16.ofNat s) := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact hoks
  have hok1_1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  unfold writeCtl
  dsimp only
  have hstep1 := set_get_other_gen
    (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
    (d * 2 + 1).toUInt16 (UInt16.ofNat s) (packRetMeta retBase retCount spDelta) hne1
    hok1_1 hoks1 hsz1
    (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hoks1)
    (by rw [Frame.set_size]; exact hsz1)
  have hstep2 := set_get_other_gen ctl (d * 2).toUInt16 (UInt16.ofNat s) pcByte hne0
    (ctl_slot0_ok hd hctl) hoks hsz hoks1 hsz1
  exact hstep1.trans hstep2

public theorem flatStack_congr {f1 f2 : Array ByteArray} {c1 c2 : ByteArray} :
    ∀ (d : Nat),
      (∀ k, k < d → f1.getD k ByteArray.empty = f2.getD k ByteArray.empty) →
      (∀ s, s < 2 * d → readCtlSlotD c1 s = readCtlSlotD c2 s) →
      flatStack f1 c1 d = flatStack f2 c2 d := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro hf hc
    have h2lt : 2 * d < 2 * (d + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) Nat.zero_lt_two
    have h21lt : 2 * d + 1 < 2 * (d + 1) := two_mul_add_one_lt_two_mul (Nat.lt_succ_self d)
    simp only [flatStack]
    congr 1
    · congr 1
      · unfold readCtlPcD; rw [hc (2 * d) h2lt]
      · exact hf d (Nat.lt_succ_self d)
      · unfold readCtlRetBaseD; rw [hc (2 * d + 1) h21lt]
      · unfold readCtlRetCountD; rw [hc (2 * d + 1) h21lt]
    · exact ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
        (fun s hs => hc s (Nat.lt_trans hs h2lt))

public theorem CallBank.ofSavedFrames_ok (stk : List VM.SavedFrame) (retCount : UInt16)
    (hstk : ∀ sf ∈ stk, sf.hi.size < USize.size) (sp : UInt64 := 0) :
    CallBankOk (CallBank.ofSavedFrames stk retCount sp) := by
  have hmd := callBankMaxDepth_toNat
  have hmdP1 := callBankMaxDepth_add1_toNat
  have hctl_sz : (Frame.initRegs 32).size = 256 := Frame.initRegs_size 32
  have hrep : ∀ i (hi : i < (Array.replicate 16 ByteArray.empty).size),
      (Array.replicate 16 ByteArray.empty)[i].size < USize.size := by
    intro i hi
    have heq : (Array.replicate 16 ByteArray.empty)[i]'hi = ByteArray.empty :=
      Array.getElem_replicate ..
    rw [heq]; exact zero_lt_usize_size
  cases stk with
  | nil =>
    refine ⟨Or.inl (Nat.zero_le _),
      by simp [CallBank.ofSavedFrames, flatDepth],
      by simp [CallBank.ofSavedFrames, flatDepth],
      by change (Frame.initRegs 32).size ≤ _; rw [hctl_sz]; exact initCtl_le_max,
      hrep, hstk, fun _ => rfl, (fun h =>
        False.elim (ne_maxDepth_add1_of_le (Nat.zero_le _) (congrArg USize.toNat h))),
      fun d hd => by simp [CallBank.ofSavedFrames, flatDepth] at hd⟩
  | cons s rest =>
    have hfd : flatDepth (callBankMaxDepth + 1) = 0 := by
      unfold flatDepth; simp [hmd, hmdP1]
    refine ⟨Or.inr rfl,
      by simp [CallBank.ofSavedFrames, hfd],
      by simp [CallBank.ofSavedFrames, hfd],
      by change (Frame.initRegs 32).size ≤ _; rw [hctl_sz]; exact initCtl_le_max,
      hrep, hstk, fun hlt => False.elim (not_maxDepth_add1_lt hlt),
      (fun _ h => by cases h),
      fun d hd => by simp [CallBank.ofSavedFrames, hfd] at hd⟩

public theorem CallBank.ofSavedFrames_toStack (stk : List VM.SavedFrame) (retCount : UInt16)
    (sp : UInt64 := 0) :
    (CallBank.ofSavedFrames stk retCount sp).toStack = stk := by
  have hmd := callBankMaxDepth_toNat
  have hmdP1 := callBankMaxDepth_add1_toNat
  cases stk with
  | nil => simp [CallBank.toStack, CallBank.ofSavedFrames, flatDepth, flatStack]
  | cons s rest =>
    have hfd : flatDepth (callBankMaxDepth + 1) = 0 := by unfold flatDepth; simp [hmd, hmdP1]
    simp [CallBank.toStack, CallBank.ofSavedFrames, hfd, flatStack]

public theorem CallBank.initEmpty_ok (retCount : UInt16) (sp : UInt64 := 0) :
    CallBankOk (CallBank.initEmpty retCount sp) :=
  CallBank.ofSavedFrames_ok [] retCount (fun _ hx => by cases hx) sp

public theorem CallBank.initEmpty_toStack (retCount : UInt16) (sp : UInt64 := 0) :
    (CallBank.initEmpty retCount sp).toStack = [] :=
  CallBank.ofSavedFrames_toStack [] retCount sp

/-! ## 2. Abstract Specifications of `CallBank.execCall` and `CallBank.execRet` -/

private theorem array_uset_getD_ne {α : Type} (xs : Array α) (i : USize) (v d : α)
    (hi : i.toNat < xs.size) {k : Nat} (hne : k ≠ i.toNat) :
    (xs.uset i v hi).getD k d = xs.getD k d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  change ((xs.set i.toNat v hi)[k]?).getD d = (xs[k]?).getD d
  rw [Array.getElem?_set]; simp [Ne.symm hne]

private theorem array_uset_getD_eq {α : Type} (xs : Array α) (i : USize) (v d : α)
    (hi : i.toNat < xs.size) :
    (xs.uset i v hi).getD i.toNat d = v := by
  rw [Array.getD_eq_getD_getElem?]
  change ((xs.set i.toNat v hi)[i.toNat]?).getD d = v
  simp [hi]

private theorem array_swap_getD_left {α : Type} (xs : Array α) (i j : Nat) (d : α)
    (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).getD i d = xs.getD j d := by
  have hi' : i < (xs.swap i j hi hj).size := by rw [Array.size_swap]; exact hi
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hj]
  exact congrArg (fun x => x.getD d) (congrArg some (Array.getElem_swap_left))

private theorem array_swap_getD_ne {α : Type} (xs : Array α) (i j : Nat) (d : α)
    (hi : i < xs.size) (hj : j < xs.size) {k : Nat} (hki : k ≠ i) (hkj : k ≠ j) :
    (xs.swap i j hi hj).getD k d = xs.getD k d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hk : k < xs.size
  · have hk' : k < (xs.swap i j hi hj).size := by rw [Array.size_swap]; exact hk
    rw [Array.getElem?_eq_getElem hk', Array.getElem?_eq_getElem hk]
    exact congrArg (fun x => x.getD d) (congrArg some (Array.getElem_swap_of_ne hki hkj))
  · have hk' : ¬ k < (xs.swap i j hi hj).size := by rw [Array.size_swap]; exact hk
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hk'), Array.getElem?_eq_none (Nat.le_of_not_lt hk)]

private theorem array_swap_elem_lt (xs : Array ByteArray) (i j : Nat)
    (hi : i < xs.size) (hj : j < xs.size)
    (hok : ∀ k (hk : k < xs.size), xs[k].size < USize.size) :
    ∀ k (hk : k < (xs.swap i j hi hj).size), (xs.swap i j hi hj)[k].size < USize.size := by
  intro k hk
  rw [Array.getElem_swap]
  split
  · exact hok j hj
  · split
    · exact hok i hi
    · exact hok k (by rwa [Array.size_swap] at hk)

private theorem growFrames_getD_old (frames : Array ByteArray) (need : USize) {k : Nat}
    (hk : k < frames.size) :
    (growFrames frames need).getD k ByteArray.empty = frames.getD k ByteArray.empty := by
  unfold growFrames growFramesSlow
  split
  · rfl
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hk]

private theorem array_uset_elem_lt (xs : Array ByteArray) (j : USize) (v : ByteArray)
    (hj : j.toNat < xs.size) (hv : v.size < USize.size)
    (hok : ∀ i (hi : i < xs.size), xs[i].size < USize.size) :
    ∀ i (hi : i < (xs.uset j v hj).size), (xs.uset j v hj)[i].size < USize.size := by
  intro i hi
  have hi' : i < (xs.set j.toNat v hj).size := hi
  change (xs.set j.toNat v hj)[i].size < USize.size
  by_cases heq : j.toNat = i
  · subst heq; rw [Array.getElem_set_self]; exact hv
  · rw [Array.getElem_set_ne (h := heq)]; exact hok i (by simpa [Array.size_set] using hi')

private theorem growFrames_elem_lt (frames : Array ByteArray) (need : USize)
    (hok : ∀ i (hi : i < frames.size), frames[i].size < USize.size) :
    ∀ i (hi : i < (growFrames frames need).size),
      (growFrames frames need)[i].size < USize.size := by
  intro i hi
  unfold growFrames growFramesSlow at hi ⊢
  by_cases hlt : need < frames.usize
  · simp only [hlt, ↓reduceIte] at hi ⊢
    exact hok i hi
  · simp only [hlt, ↓reduceIte] at hi ⊢
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [Array.size_push] using hi)) with
      h1 | h2
    · rw [Array.getElem_push_lt h1]; exact hok i h1
    · subst h2; rw [Array.getElem_push_eq]; exact zero_lt_usize_size

private theorem execCallOverflowFields_spec (fns : Array FnInfo) (pc : USize)
    (hi : ByteArray) (frames : Array ByteArray) (ctl : ByteArray)
    (overflow : List VM.SavedFrame) (depth : USize) (retCount : UInt16)
    (sp : UInt64) (calleeSb : UInt32)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size)
    (hbank : CallBankOk ⟨frames, ctl, overflow, depth, retCount, sp⟩)
    (hnot : ¬ depth < callBankMaxDepth)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    let res := CallBank.execCallOverflowFields fns pc hi frames ctl overflow depth retCount
      sp calleeSb fnIdx argBase retBase hhi hfn harg har
    let callee := fns[fnIdx.toNat]'hfn
    res.1 = callee.entry.toUSize ∧
    CallBankOk res.2.2 ∧
    res.2.2.retCount = callee.retCount ∧
    res.2.2.toStack = ⟨pc + 1, hi, retBase, retCount⟩ ::
      CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, sp⟩ ∧
    res.2.2.sp = sp - calleeSb.toUInt64 ∧
    (res.2.2.overflow = ⟨pc + 1, hi, retBase, retCount⟩ :: overflow ∧
      flatDepth res.2.2.depth = flatDepth depth ∧ res.2.2.ctl = ctl) ∧
    ∃ (callee0 : ByteArray) (hcal_ge : callee.numSlots.toNat * 8 ≤ callee0.size)
      (hcal_lt : callee0.size < USize.size),
      res.2.1 = Frame.copySlice hi argBase callee0 0 callee.arity harg
        (VM.callee_slice_ok_of_size callee0 callee hcal_ge har) hhi hcal_lt := by
  have hbank_d := hbank.1
  have hbank_f := hbank.2.1
  have hbank_c := hbank.2.2.1
  have hbank_cmax := hbank.2.2.2.1
  have hbank_fsz := hbank.2.2.2.2.1
  have hbank_ov := hbank.2.2.2.2.2.1
  have hcal_eq : fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn) =
      fns[fnIdx.toNat]'hfn := by
    simp only [Array.uget, UInt32.toNat_toUSize]
  have hfn_u : fnIdx.toUSize.toNat < fns.size := by rw [UInt32.toNat_toUSize]; exact hfn
  unfold CallBank.execCallOverflowFields
  dsimp only
  have hok' : CallBankOk ⟨frames, ctl, ⟨pc + 1, hi, retBase, retCount⟩ :: overflow,
      depth, (fns.uget fnIdx.toUSize hfn_u).retCount, sp - calleeSb.toUInt64⟩ := by
    refine ⟨hbank_d, hbank_f, hbank_c, hbank_cmax, hbank_fsz, fun sf hsf => ?_,
      fun hlt => False.elim (hnot (USize.lt_iff_toNat_lt.mpr hlt)),
      (fun _ h => by cases h), hbank.2.2.2.2.2.2.2.2⟩
    rcases List.mem_cons.mp hsf with rfl | hmem
    · exact hhi
    · exact hbank_ov sf hmem
  have hts : CallBank.toStack ⟨frames, ctl, ⟨pc + 1, hi, retBase, retCount⟩ :: overflow,
      depth, (fns.uget fnIdx.toUSize hfn_u).retCount, sp - calleeSb.toUInt64⟩ =
      ⟨pc + 1, hi, retBase, retCount⟩ ::
        CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, sp⟩ := rfl
  refine ⟨by rw [hcal_eq], hok', by rw [hcal_eq], hts, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  refine ⟨Frame.initRegs (fns[fnIdx.toNat]'hfn).numSlots,
    Nat.le_of_eq (Frame.initRegs_size _).symm,
    Frame.initRegs_lt_usize _, ?_⟩
  rw [Frame.copyArgsFast_eq]
  have hcongr : ∀ (c1 c2 : FnInfo) (hc : c1 = c2)
      (ha1 : Frame.SliceOk hi argBase c1.arity) (ha2 : Frame.SliceOk hi argBase c2.arity)
      (hs1 : c1.arity.toNat ≤ c1.numSlots.toNat) (hs2 : c2.arity.toNat ≤ c2.numSlots.toNat),
      Frame.copySlice hi argBase (Frame.initRegs c1.numSlots) 0 c1.arity ha1
        (VM.callee_slice_ok c1 hs1) hhi (Frame.initRegs_lt_usize c1.numSlots) =
      Frame.copySlice hi argBase (Frame.initRegs c2.numSlots) 0 c2.arity ha2
        (VM.callee_slice_ok_of_size _ c2
          (Nat.le_of_eq (Frame.initRegs_size c2.numSlots).symm) hs2)
        hhi (Frame.initRegs_lt_usize c2.numSlots) := by
    intro c1 c2 hc ha1 ha2 hs1 hs2; subst hc; rfl
  exact hcongr _ _ hcal_eq (hcal_eq ▸ harg) harg (hcal_eq ▸ har) har

/-- Complete specification of `CallBank.execCallSp`: preserves `CallBankOk`, pushes
`⟨pc + 1, hi, retBase, bank.retCount⟩` onto `bank.toStack`, subtracts `calleeSb` from `bank.sp`,
records `calleeSb` in `ctl` on the flat path, and returns a callee frame buffer of size
`≥ numSlots * 8`. -/
public theorem CallBank.execCallSp_spec (fns : Array FnInfo) (fnStackBytes : Array UInt32)
    (pc : USize) (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hpc : (pc + 1).toNat < 2 ^ 61)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    let res := CallBank.execCallSp fns fnStackBytes pc hi bank fnIdx argBase retBase
      hhi hbank hfn harg har
    let callee := fns[fnIdx.toNat]'hfn
    let calleeSb := fnStackBytes.getD fnIdx.toNat 0
    res.1 = callee.entry.toUSize ∧
    CallBankOk res.2.2 ∧
    res.2.2.retCount = callee.retCount ∧
    res.2.2.toStack = ⟨pc + 1, hi, retBase, bank.retCount⟩ :: bank.toStack ∧
    res.2.2.sp = bank.sp - calleeSb.toUInt64 ∧
    ((bank.overflow = [] ∧ res.2.2.overflow = [] ∧
        flatDepth res.2.2.depth = flatDepth bank.depth + 1 ∧
        readCtlPcD res.2.2.ctl (flatDepth bank.depth) = pc + 1 ∧
        readCtlSpDeltaD res.2.2.ctl (flatDepth bank.depth) = calleeSb ∧
        ∀ s, s < 2 * flatDepth bank.depth →
          readCtlSlotD res.2.2.ctl s = readCtlSlotD bank.ctl s) ∨
      (res.2.2.overflow = ⟨pc + 1, hi, retBase, bank.retCount⟩ :: bank.overflow ∧
        flatDepth res.2.2.depth = flatDepth bank.depth ∧ res.2.2.ctl = bank.ctl)) ∧
    ∃ (callee0 : ByteArray) (hcal_ge : callee.numSlots.toNat * 8 ≤ callee0.size)
      (hcal_lt : callee0.size < USize.size),
      res.2.1 = Frame.copySlice hi argBase callee0 0 callee.arity harg
        (VM.callee_slice_ok_of_size callee0 callee hcal_ge har) hhi hcal_lt := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  let calleeSb : UInt32 := fnStackBytes.getD fnIdx.toNat 0
  have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
  have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
  have hcal_eq : fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn) =
      fns[fnIdx.toNat]'hfn := by
    simp only [Array.uget, UInt32.toNat_toUSize]
  unfold CallBank.execCallSp
  dsimp only
  by_cases hd_ltU : depth < callBankMaxDepth
  · rw [dite_eq_left_of_eq_true (eq_true hd_ltU)]; dsimp only
    have hd_lt : depth.toNat < callBankMaxDepth.toNat := USize.lt_iff_toNat_lt.mp hd_ltU
    have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 hd_lt
    subst hov_nil
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [Nat.le_of_lt hd_lt, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
    have hd1_nat : (depth + 1).toNat = depth.toNat + 1 := callBank_usize_add1 hd_lt
    have hd1_le : (depth + 1).toNat ≤ callBankMaxDepth.toNat := by rw [hd1_nat]; exact hd_lt
    have hfd1 : flatDepth (depth + 1) = (depth + 1).toNat := by
      unfold flatDepth; simp only [hd1_le, ↓reduceIte]
    let frames0 := growFrames frames (depth + 1)
    have hd1_lt : (depth + 1).toNat < frames0.size := by
      unfold frames0 growFrames growFramesSlow
      split
      · next h =>
        have hmod : frames.usize.toNat = frames.size % USize.size := by simp [Array.usize]
        have h' : (depth + 1).toNat < frames.usize.toNat := USize.lt_iff_toNat_lt.mp h
        exact Nat.lt_of_lt_of_le (hmod ▸ h') (Nat.mod_le _ _)
      · rw [Array.size_push, hd1_nat]; exact Nat.succ_lt_succ hbank_f
    have hd0_lt : depth.toNat < frames0.size := by
      rw [hd1_nat] at hd1_lt; exact Nat.lt_trans (Nat.lt_succ_self _) hd1_lt
    have hf0_sz : ∀ i (hi' : i < frames0.size), frames0[i].size < USize.size :=
      growFrames_elem_lt frames (depth + 1) hbank_fsz
    let cand := frames0.uget (depth + 1) hd1_lt
    have hcand_sz : cand.size < USize.size := hf0_sz (depth + 1).toNat hd1_lt
    let frames1 := frames0.uset (depth + 1) hi hd1_lt
    have hf1_sz : frames1.size = frames0.size := Array.size_uset ..
    have hd0_lt1 : depth.toNat < frames1.size := hf1_sz.symm ▸ hd0_lt
    have hd1_lt1 : (depth + 1).toNat < frames1.size := hf1_sz.symm ▸ hd1_lt
    let frames2 := frames1.swap depth.toNat (depth + 1).toNat hd0_lt1 hd1_lt1
    let ctl0 := growCtl ctl depth
    have hctl_ge := growCtl_size_ge hd_lt hbank_cmax
    have hctl_le := growCtl_size_le hd_lt hbank_cmax
    let ctl1 := writeCtl ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
      hd_lt hctl_ge hctl_le calleeSb
    have hfn_u : fnIdx.toUSize.toNat < fns.size := by rw [UInt32.toNat_toUSize]; exact hfn
    have hf1_elem : ∀ i (hi' : i < frames1.size), frames1[i].size < USize.size :=
      array_uset_elem_lt frames0 (depth + 1) hi hd1_lt hhi hf0_sz
    have hok' : CallBankOk ⟨frames2, ctl1, [], depth + 1,
        (fns.uget fnIdx.toUSize hfn_u).retCount, sp - calleeSb.toUInt64⟩ := by
      refine ⟨Or.inl hd1_le, ?_, ?_, ?_, ?_,
        (fun _ hx => by cases hx), (fun _ => rfl), (fun heq =>
          False.elim (ne_maxDepth_add1_of_le hd1_le (congrArg USize.toNat heq))), ?_⟩
      · change flatDepth (depth + 1) < frames2.size
        dsimp only [frames2]; rw [hfd1, Array.size_swap, hf1_sz]; exact hd1_lt
      · change flatDepth (depth + 1) * 16 ≤ ctl1.size
        dsimp only [ctl1]; rw [hfd1, writeCtl_size (spDelta := calleeSb), hd1_nat]; exact hctl_ge
      · change ctl1.size ≤ callBankMaxDepth.toNat * 16
        dsimp only [ctl1]; rw [writeCtl_size (spDelta := calleeSb)]; exact hctl_le
      · exact array_swap_elem_lt frames1 depth.toNat (depth + 1).toNat hd0_lt1 hd1_lt1 hf1_elem
      · intro d hd_d
        change d < flatDepth (depth + 1) at hd_d
        rw [hfd1, hd1_nat] at hd_d
        change (readCtlSlotD ctl1 (2 * d)).toNat % 8 = 0
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd_d) with hlt_d | heq_d
        · have h2d : 2 * d < 2 * depth.toNat := Nat.mul_lt_mul_of_pos_left hlt_d Nat.zero_lt_two
          rw [writeCtl_readSlot_old ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
            hd_lt hctl_ge hctl_le calleeSb h2d]
          rw [growCtl_readSlot_old hd_lt hbank_cmax (slot_lt_65536_of_lt h2d hd_lt)
            (slot_bytes_le_of_lt h2d hbank_c)]
          exact hbank.2.2.2.2.2.2.2.2 d (by rw [hfd]; exact hlt_d)
        · subst heq_d
          rw [writeCtl_readSlot0_eq (spDelta := calleeSb), usize_shl3_toNat hpc]
          exact Nat.mul_mod_left _ 8
    have hpc_eq : readCtlPcD ctl1 depth.toNat = pc + 1 := by
      rw [writeCtl_readPcD_eq ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
        hd_lt hctl_ge hctl_le calleeSb]
      exact usize_shl3_shr3 hpc
    have hsd_eq : readCtlSpDeltaD ctl1 depth.toNat = calleeSb :=
      writeCtl_readSpDeltaD_eq ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
        hd_lt hctl_ge hctl_le calleeSb
    have hold_ctl : ∀ s, s < 2 * depth.toNat → readCtlSlotD ctl1 s = readCtlSlotD ctl s := by
      intro s hs
      rw [writeCtl_readSlot_old ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
        hd_lt hctl_ge hctl_le calleeSb hs]
      exact growCtl_readSlot_old hd_lt hbank_cmax (slot_lt_65536_of_lt hs hd_lt)
        (slot_bytes_le_of_lt hs hbank_c)
    have hts : (CallBank.toStack ⟨frames2, ctl1, [], depth + 1,
        (fns.uget fnIdx.toUSize hfn_u).retCount, sp - calleeSb.toUInt64⟩) =
        ⟨pc + 1, hi, retBase, retCount⟩ ::
          CallBank.toStack ⟨frames, ctl, [], depth, retCount, sp⟩ := by
      have hfr : frames2.getD depth.toNat ByteArray.empty = hi := by
        dsimp only [frames2]
        rw [array_swap_getD_left frames1 depth.toNat (depth + 1).toNat ByteArray.empty
          hd0_lt1 hd1_lt1]
        exact array_uset_getD_eq frames0 (depth + 1) hi ByteArray.empty hd1_lt
      have hrb : readCtlRetBaseD ctl1 depth.toNat = retBase :=
        writeCtl_readRetBaseD_eq ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
          hd_lt hctl_ge hctl_le calleeSb
      have hrc : readCtlRetCountD ctl1 depth.toNat = retCount :=
        writeCtl_readRetCountD_eq ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
          hd_lt hctl_ge hctl_le calleeSb
      simp only [CallBank.toStack, List.nil_append, hfd, hfd1, hd1_nat, flatStack,
        hpc_eq, hfr, hrb, hrc]
      congr 1
      apply flatStack_congr depth.toNat
      · intro k hk
        have hkne1 : k ≠ (depth + 1).toNat :=
          Nat.ne_of_lt (hd1_nat.symm ▸ Nat.lt_succ_of_lt hk)
        dsimp only [frames2]
        rw [array_swap_getD_ne frames1 depth.toNat (depth + 1).toNat ByteArray.empty
          hd0_lt1 hd1_lt1 (Nat.ne_of_lt hk) hkne1]
        rw [array_uset_getD_ne frames0 (depth + 1) hi ByteArray.empty hd1_lt hkne1]
        exact growFrames_getD_old frames (depth + 1) (Nat.lt_trans hk hbank_f)
      · exact hold_ctl
    refine ⟨by rw [hcal_eq], hok', by rw [hcal_eq], hts, rfl,
      Or.inl ⟨rfl, rfl, by rw [hfd, hfd1, hd1_nat], by rw [hfd]; exact hpc_eq,
        by rw [hfd]; exact hsd_eq, fun s hs => hold_ctl s (hfd ▸ hs)⟩, ?_⟩
    refine ⟨acquireFrame cand (fns[fnIdx.toNat]'hfn).numSlots,
      acquireFrame_size_ge cand _ hcand_sz,
      acquireFrame_size_lt cand _ hcand_sz, ?_⟩
    rw [Frame.copyArgsFast_eq]
    have hcongr : ∀ (c1 c2 : FnInfo) (hc : c1 = c2)
        (ha1 : Frame.SliceOk hi argBase c1.arity) (ha2 : Frame.SliceOk hi argBase c2.arity)
        (hs1 : c1.arity.toNat ≤ c1.numSlots.toNat) (hs2 : c2.arity.toNat ≤ c2.numSlots.toNat),
        Frame.copySlice hi argBase (acquireFrame cand c1.numSlots) 0 c1.arity ha1
          (VM.callee_slice_ok_of_size _ c1
            (acquireFrame_size_ge cand c1.numSlots hcand_sz) hs1)
          hhi (acquireFrame_size_lt cand c1.numSlots hcand_sz) =
        Frame.copySlice hi argBase (acquireFrame cand c2.numSlots) 0 c2.arity ha2
          (VM.callee_slice_ok_of_size _ c2
            (acquireFrame_size_ge cand c2.numSlots hcand_sz) hs2)
          hhi (acquireFrame_size_lt cand c2.numSlots hcand_sz) := by
      intro c1 c2 hc ha1 ha2 hs1 hs2; subst hc; rfl
    exact hcongr _ _ hcal_eq (hcal_eq ▸ harg) harg (hcal_eq ▸ har) har
  · simp only [hd_ltU, ↓reduceDIte]
    have hov := execCallOverflowFields_spec fns pc hi frames ctl overflow depth retCount
      sp calleeSb fnIdx argBase retBase hhi hbank hd_ltU hfn harg har
    exact ⟨hov.1, hov.2.1, hov.2.2.1, hov.2.2.2.1, hov.2.2.2.2.1,
      Or.inr hov.2.2.2.2.2.1, hov.2.2.2.2.2.2⟩

/-- Complete specification of `CallBank.execCall` (`fnStackBytes = #[]` specialization). -/
public theorem CallBank.execCall_spec (fns : Array FnInfo) (pc : USize)
    (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hpc : (pc + 1).toNat < 2 ^ 61)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    let res := CallBank.execCall fns pc hi bank fnIdx argBase retBase hhi hbank hfn harg har
    let callee := fns[fnIdx.toNat]'hfn
    res.1 = callee.entry.toUSize ∧
    CallBankOk res.2.2 ∧
    res.2.2.retCount = callee.retCount ∧
    res.2.2.toStack = ⟨pc + 1, hi, retBase, bank.retCount⟩ :: bank.toStack ∧
    ∃ (callee0 : ByteArray) (hcal_ge : callee.numSlots.toNat * 8 ≤ callee0.size)
      (hcal_lt : callee0.size < USize.size),
      res.2.1 = Frame.copySlice hi argBase callee0 0 callee.arity harg
        (VM.callee_slice_ok_of_size callee0 callee hcal_ge har) hhi hcal_lt := by
  have h := CallBank.execCallSp_spec fns #[] pc hi bank fnIdx argBase retBase
    hhi hbank hpc hfn harg har
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Specification of `CallBank.execRetSp` when `bank.toStack = []` (top-level halt). -/
public theorem CallBank.execRetSp_nil (fns : Array FnInfo) (fnStackBytes : Array UInt32)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (hnil : bank.toStack = []) :
    CallBank.execRetSp fns fnStackBytes pc hi mem bank resBase hhi hbank hres hstk =
      .done (Frame.readSlice hi resBase bank.retCount hres hhi) mem := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  have hov : overflow = [] := by
    cases overflow with
    | nil => rfl
    | cons _ _ => simp [CallBank.toStack] at hnil
  subst hov
  have hd_le : depth.toNat ≤ callBankMaxDepth.toNat := by
    rcases hbank.1 with hle | heq
    · exact hle
    · exact False.elim (hbank.2.2.2.2.2.2.2.1 heq rfl)
  have hfd : flatDepth depth = depth.toNat := by
    unfold flatDepth; simp only [hd_le, ↓reduceIte]
  have hd0 : depth = 0 := by
    apply USize.toNat.inj
    change depth.toNat = 0
    match hdn : depth.toNat with
    | 0 => rfl
    | k + 1 =>
      simp only [CallBank.toStack, List.nil_append, hfd, hdn, flatStack] at hnil
      cases hnil
  subst hd0
  have hnot : ¬ ((0 : USize) - 1 < callBankMaxDepth - 1) := by
    intro hlt
    have hfp := callBank_ret_fast_props hbank.1 hlt
    exact Nat.lt_irrefl 0 hfp.1
  unfold CallBank.execRetSp
  simp only [hnot, ↓reduceDIte, beq_self_eq_true]

/-- Specification of `CallBank.execRet` when `bank.toStack = []` (top-level halt). -/
public theorem CallBank.execRet_nil (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (hnil : bank.toStack = []) :
    CallBank.execRet hi mem bank resBase hhi hbank hres hstk =
      .done (Frame.readSlice hi resBase bank.retCount hres hhi) mem :=
  CallBank.execRetSp_nil #[] #[] 0 hi mem bank resBase hhi hbank hres hstk hnil

private theorem execRetSp_flat_bank_spec (hi : ByteArray) (frames : Array ByteArray)
    (ctl : ByteArray) (depth : USize) (retCount : UInt16) (sp : UInt64)
    (hhi : hi.size < USize.size)
    (hbank : CallBankOk ⟨frames, ctl, [], depth, retCount, sp⟩)
    (hd_pos : 0 < depth.toNat) (hd_le : depth.toNat ≤ callBankMaxDepth.toNat)
    (hd1_nat : (depth - 1).toNat = depth.toNat - 1)
    {s : VM.SavedFrame} {rest : List VM.SavedFrame}
    (hcons : CallBank.toStack ⟨frames, ctl, [], depth, retCount, sp⟩ = s :: rest) :
    have hfd : flatDepth depth = depth.toNat := by unfold flatDepth; simp only [hd_le, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
    have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
    have hd1_lt_max : (depth - 1).toNat < callBankMaxDepth.toNat :=
      hd1_nat.symm ▸ sub1_lt_of_le hd_pos hd_le
    have hd1_lt : (depth - 1).toNat < frames.size :=
      Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hbank_f
    have hctl_ge : ((depth - 1).toNat + 1) * 16 ≤ ctl.size := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]; exact hbank_c
    let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
    let frames1 := frames.uset (depth - 1) parked hd1_lt
    have hf1_sz : frames1.size = frames.size := Array.size_uset ..
    let frames2 := frames1.swap depth.toNat (depth - 1).toNat
      (hf1_sz.symm ▸ hbank_f) (hf1_sz.symm ▸ hd1_lt)
    let retMeta := readCtlRetMeta ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax
    let bank' : CallBank :=
      ⟨frames2, ctl, [], depth - 1, unpackRetCount retMeta, sp + (unpackSpDelta retMeta).toUInt64⟩
    readCtlPc ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax = s.pc ∧
    frames.uget (depth - 1) hd1_lt = s.hi ∧
    unpackRetBase retMeta = s.retBase ∧
    CallBankOk bank' ∧
    bank'.retCount = s.retCount ∧
    bank'.toStack = rest ∧
    flatDepth bank'.depth + 1 = flatDepth depth ∧
    readCtlPcD ctl (flatDepth bank'.depth) = s.pc ∧
    bank'.sp = sp + (readCtlSpDeltaD ctl (flatDepth bank'.depth)).toUInt64 := by
  have hfd : flatDepth depth = depth.toNat := by unfold flatDepth; simp only [hd_le, ↓reduceIte]
  have hd_eq : depth.toNat = (depth - 1).toNat + 1 := by
    rw [hd1_nat, Nat.sub_add_cancel hd_pos]
  have hd1_lt_max : (depth - 1).toNat < callBankMaxDepth.toNat :=
    hd1_nat.symm ▸ sub1_lt_of_le hd_pos hd_le
  have hfd1 : flatDepth (depth - 1) = (depth - 1).toNat := by
    unfold flatDepth
    simp only [Nat.le_of_lt hd1_lt_max, ↓reduceIte]
  have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
  have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
  have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
  have hd1_lt : (depth - 1).toNat < frames.size :=
    Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hbank_f
  have hctl_ge : ((depth - 1).toNat + 1) * 16 ≤ ctl.size := by
    rw [hd1_nat, Nat.sub_add_cancel hd_pos]; exact hbank_c
  simp only [CallBank.toStack, List.nil_append, hfd, hd_eq, flatStack, List.cons.injEq] at hcons
  rcases hcons with ⟨hs_eq, hr_eq⟩
  let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
  let frames1 := frames.uset (depth - 1) parked hd1_lt
  have hf1_sz : frames1.size = frames.size := Array.size_uset ..
  have hd0_lt1 : depth.toNat < frames1.size := hf1_sz.symm ▸ hbank_f
  have hd1_lt1 : (depth - 1).toNat < frames1.size := hf1_sz.symm ▸ hd1_lt
  let frames2 := frames1.swap depth.toNat (depth - 1).toNat hd0_lt1 hd1_lt1
  have hhi_eq : frames.getD (depth - 1).toNat ByteArray.empty = frames.uget (depth - 1) hd1_lt := by
    simp [Array.getD, Array.uget, hd1_lt]
  have hpark_lt : parked.size < USize.size := by
    dsimp only [parked]
    split
    · exact hhi
    · exact zero_lt_usize_size
  have hf1_elem := array_uset_elem_lt frames (depth - 1) parked hd1_lt hpark_lt hbank.2.2.2.2.1
  refine ⟨by rw [← hs_eq]; exact (readCtlPcD_eq hd1_lt_max hctl_ge hbank_cmax).symm,
    by rw [← hs_eq]; exact hhi_eq.symm,
    by rw [← hs_eq]; exact (readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax).symm,
    ?_, by rw [← hs_eq]; exact (readCtlRetCountD_eq hd1_lt_max hctl_ge hbank_cmax).symm,
    ?_, by change flatDepth (depth - 1) + 1 = flatDepth depth; rw [hfd, hfd1, hd_eq],
    by change readCtlPcD ctl (flatDepth (depth - 1)) = s.pc; rw [hfd1, ← hs_eq],
    by change sp + (readCtlSpDelta ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax).toUInt64 = _;
       rw [hfd1, readCtlSpDeltaD_eq hd1_lt_max hctl_ge hbank_cmax]⟩
  · refine ⟨Or.inl (Nat.le_of_lt hd1_lt_max), ?_,
      by change flatDepth (depth - 1) * 16 ≤ ctl.size
         rw [hfd1]; exact Nat.le_trans (Nat.mul_le_mul_right 16 (Nat.le_succ _)) hctl_ge,
      hbank_cmax,
      array_swap_elem_lt frames1 depth.toNat (depth - 1).toNat hd0_lt1 hd1_lt1 hf1_elem,
      (fun _ hx => by cases hx), (fun _ => rfl), (fun heq =>
        False.elim (ne_maxDepth_add1_of_le (Nat.le_of_lt hd1_lt_max) (congrArg USize.toNat heq))),
      fun d hd_d => hbank.2.2.2.2.2.2.2.2 d (by
        change d < flatDepth (depth - 1) at hd_d; rw [hfd1] at hd_d
        rw [hfd, hd_eq]; exact Nat.lt_succ_of_lt hd_d)⟩
    · change flatDepth (depth - 1) < frames2.size
      dsimp only [frames2]; rw [hfd1, Array.size_swap, hf1_sz]; exact hd1_lt
  · rw [← hr_eq]
    simp only [CallBank.toStack, List.nil_append, hfd1]
    apply flatStack_congr (depth - 1).toNat
    · intro k hk
      have hkd : k ≠ depth.toNat := Nat.ne_of_lt (hd_eq.symm ▸ Nat.lt_succ_of_lt hk)
      rw [array_swap_getD_ne frames1 depth.toNat (depth - 1).toNat ByteArray.empty
        hd0_lt1 hd1_lt1 hkd (Nat.ne_of_lt hk)]
      exact array_uset_getD_ne frames (depth - 1) parked ByteArray.empty hd1_lt (Nat.ne_of_lt hk)
    · intro _ _; rfl

/-- Specification of `CallBank.execRetSp` when `bank.toStack = s :: rest`. -/
public theorem CallBank.execRetSp_cons (fns : Array FnInfo) (fnStackBytes : Array UInt32)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    {s : VM.SavedFrame} {rest : List VM.SavedFrame}
    (hcons : bank.toStack = s :: rest) :
    have hs : s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount := by
      rw [hcons] at hstk; exact hstk
    ∃ bank',
      CallBank.execRetSp fns fnStackBytes pc hi mem bank resBase hhi hbank hres hstk =
        .next s.pc (Frame.copySlice hi resBase s.hi s.retBase bank.retCount hres hs.2 hhi hs.1)
          mem bank' ∧
      CallBankOk bank' ∧
      bank'.retCount = s.retCount ∧
      bank'.toStack = rest ∧
      ((bank.overflow = [] ∧ bank'.overflow = [] ∧
          flatDepth bank'.depth + 1 = flatDepth bank.depth ∧
          bank'.ctl = bank.ctl ∧
          readCtlPcD bank.ctl (flatDepth bank'.depth) = s.pc ∧
          bank'.sp = bank.sp + (readCtlSpDeltaD bank.ctl (flatDepth bank'.depth)).toUInt64) ∨
        (∃ restOv, bank.overflow = s :: restOv ∧ bank'.overflow = restOv ∧
          flatDepth bank'.depth = flatDepth bank.depth ∧ bank'.ctl = bank.ctl ∧
          bank'.sp = bank.sp + (pcStackBytes fns fnStackBytes pc.toNat).toUInt64)) := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
  have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
  have hbank_ov : ∀ sf ∈ overflow, sf.hi.size < USize.size := hbank.2.2.2.2.2.1
  have hmd := callBankMaxDepth_toNat
  have hmdP1 := callBankMaxDepth_add1_toNat
  have hcopy : ∀ (f1 f2 : ByteArray) (rb1 rb2 : Slot) (hf : f1 = f2) (hr : rb1 = rb2)
      (h1 : Frame.SliceOk f1 rb1 retCount) (h2 : Frame.SliceOk f2 rb2 retCount)
      (hz1 : f1.size < USize.size) (hz2 : f2.size < USize.size),
      Frame.copySlice hi resBase f1 rb1 retCount hres h1 hhi hz1 =
      Frame.copySlice hi resBase f2 rb2 retCount hres h2 hhi hz2 := by
    intro f1 f2 rb1 rb2 hf hr h1 h2 hz1 hz2; subst hf; subst hr; rfl
  by_cases hd1 : depth - 1 < callBankMaxDepth - 1
  · have hfp := callBank_ret_fast_props hbank.1 hd1
    have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 hfp.2.1
    subst hov_nil
    have ⟨hs_pc, hs_hi, hs_rb, hok', hrc', hts', hfd', hpc', hsp'⟩ :=
      execRetSp_flat_bank_spec hi frames ctl depth retCount sp hhi hbank
        hfp.1 (Nat.le_of_lt hfp.2.1) hfp.2.2 hcons
    refine ⟨_, ?_, hok', hrc', hts', Or.inl ⟨rfl, rfl, hfd', rfl, hpc', hsp'⟩⟩
    unfold CallBank.execRetSp; dsimp only; simp only [hd1, ↓reduceDIte]
    rw [Frame.copyRetFast_eq, hs_pc, hcopy _ _ _ _ hs_hi hs_rb _ _ _ _]
  · have hneq0 : (depth == 0) = false := by
      cases hz : (depth == 0) with
      | false => rfl
      | true =>
        have hd0 : depth = 0 := beq_iff_eq.mp hz
        subst hd0
        have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 zero_lt_maxDepth
        simp [CallBank.toStack, hov_nil, flatDepth, flatStack] at hcons
    have hmaxD : depth = callBankMaxDepth ∨ depth = callBankMaxDepth + 1 :=
      callBank_depth_eq_max_or_ov hbank.1 hd1 hneq0
    cases overflow with
    | cons saved restOv =>
      simp only [CallBank.toStack, List.cons_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      let depth' := match restOv with
        | [] => if depth != callBankMaxDepth then 0 else depth
        | _ :: _ => depth
      have hfd_eq : flatDepth depth' = flatDepth depth := by
        cases restOv with
        | cons _ _ => rfl
        | nil =>
          dsimp only [depth']
          split
          · next hc =>
            rcases hmaxD with heq | heq
            · exact False.elim (bne_iff_ne.mp hc heq)
            · subst heq; unfold flatDepth; simp [hmd, hmdP1]
          · rfl
      let spDelta := pcStackBytes fns fnStackBytes pc.toNat
      refine ⟨⟨frames, ctl, restOv, depth', saved.retCount, sp + spDelta.toUInt64⟩,
        ?_, ?_, rfl, ?_, Or.inr ⟨restOv, rfl, rfl, hfd_eq, rfl, rfl⟩⟩
      · unfold CallBank.execRetSp
        simp only [hd1, hneq0, Bool.false_eq_true, ↓reduceDIte]
        unfold CallBank.execRetAtMaxDepthSp; dsimp only
        rw [Frame.copyRetFast_eq]; cases restOv <;> rfl
      · refine ⟨?_, hfd_eq.symm ▸ hbank.2.1, hfd_eq.symm ▸ hbank.2.2.1, hbank_cmax, hbank_fsz,
          fun sf hsf => hbank_ov sf (List.mem_cons_of_mem saved hsf), ?_, ?_,
          hfd_eq.symm ▸ hbank.2.2.2.2.2.2.2.2⟩
        · cases restOv with
          | cons _ _ => exact hbank.1
          | nil =>
            dsimp only [depth']; split
            · exact Or.inl (Nat.zero_le _)
            · exact hbank.1
        · intro hlt
          cases restOv with
          | nil => rfl
          | cons _ _ =>
            change depth.toNat < callBankMaxDepth.toNat at hlt
            rcases hmaxD with heq | heq
            · subst heq; exact absurd hlt (Nat.lt_irrefl _)
            · subst heq; exact absurd hlt not_maxDepth_add1_lt
        · intro heq'
          cases restOv with
          | cons _ _ => intro h; cases h
          | nil =>
            dsimp only [depth'] at heq'; split at heq'
            · exact False.elim (ne_maxDepth_add1_of_le (Nat.zero_le _) (congrArg USize.toNat heq'))
            · next hnc =>
              have heq_max : depth = callBankMaxDepth := by
                cases h : (depth == callBankMaxDepth) with
                | true => exact beq_iff_eq.mp h
                | false => exact False.elim (hnc (by simp [bne, h]))
              rw [heq_max] at heq'
              exact False.elim (ne_maxDepth_add1_of_le (Nat.le_refl _) (congrArg USize.toNat heq'))
      · simp only [CallBank.toStack, hfd_eq]
    | nil =>
      have hd_eq_max : depth = callBankMaxDepth := by
        rcases hmaxD with heq | heq
        · exact heq
        · exact False.elim (hbank.2.2.2.2.2.2.2.1 heq rfl)
      have hd_nat : depth.toNat = callBankMaxDepth.toNat := by rw [hd_eq_max]
      have hpos : (0 : USize) < depth :=
        USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, hd_nat]; exact zero_lt_maxDepth)
      have ⟨hs_pc, hs_hi, hs_rb, hok', hrc', hts', hfd', hpc', hsp'⟩ :=
        execRetSp_flat_bank_spec hi frames ctl depth retCount sp hhi hbank
          (hd_nat.symm ▸ zero_lt_maxDepth) (Nat.le_of_eq hd_nat) (callBank_usize_sub1 hpos) hcons
      refine ⟨_, ?_, hok', hrc', hts', Or.inl ⟨rfl, rfl, hfd', rfl, hpc', hsp'⟩⟩
      unfold CallBank.execRetSp
      simp only [hd1, hneq0, Bool.false_eq_true, ↓reduceDIte]
      unfold CallBank.execRetAtMaxDepthSp; dsimp only
      rw [Frame.copyRetFast_eq, hs_pc, hcopy _ _ _ _ hs_hi hs_rb _ _ _ _]

/-- Specification of `CallBank.execRet` when `bank.toStack = s :: rest`. -/
public theorem CallBank.execRet_cons (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    {s : VM.SavedFrame} {rest : List VM.SavedFrame}
    (hcons : bank.toStack = s :: rest) :
    have hs : s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount := by
      rw [hcons] at hstk; exact hstk
    ∃ bank',
      CallBank.execRet hi mem bank resBase hhi hbank hres hstk =
        .next s.pc (Frame.copySlice hi resBase s.hi s.retBase bank.retCount hres hs.2 hhi hs.1)
          mem bank' ∧
      CallBankOk bank' ∧
      bank'.retCount = s.retCount ∧
      bank'.toStack = rest := by
  obtain ⟨bank', hret, hok, hrc, hts, _⟩ :=
    CallBank.execRetSp_cons #[] #[] 0 hi mem bank resBase hhi hbank hres hstk hcons
  exact ⟨bank', hret, hok, hrc, hts⟩

/-- `CallBank.execRet` coincides with `CallBank.execRetSp` whenever the returning PC's function has
`pcStackBytes = 0`. -/
public theorem CallBank.execRet_eq_execRetSp_of_zero (fns : Array FnInfo)
    (fnStackBytes : Array UInt32) (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (hzero : pcStackBytes fns fnStackBytes pc.toNat = 0) :
    CallBank.execRet hi mem bank resBase hhi hbank hres hstk =
      CallBank.execRetSp fns fnStackBytes pc hi mem bank resBase hhi hbank hres hstk := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  unfold CallBank.execRet CallBank.execRetSp
  dsimp only
  split
  · rfl
  · split
    · rfl
    · unfold CallBank.execRetAtMaxDepthSp
      cases overflow with
      | nil => rfl
      | cons saved rest =>
        dsimp only
        rw [hzero]
        rfl

/-! ## 3. Non-Call/Ret Step Irrelevance & Memory Helper Congruences -/

/-- For any non-`call`/non-`ret` instruction, `VM.stepSafeAux` ignores `ctl` and always returns
`.next pc' hi' mem' ctl`. -/
public theorem stepSafeAux_nonCallRet_next {P : Prog} (pc : USize) (hi mem : ByteArray)
    (ctl1 ctl2 : VM.CallStk) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hp1 : VM.PoolOk ctl1.pool) (hp2 : VM.PoolOk ctl2.pool)
    (ins : Instr) (hcr : isCallOrRet ins = false)
    (h1 : VM.InstrSafe P ⟨pc, hi, mem, ctl1.stk, ctl1.retCount⟩ ins)
    (h2 : VM.InstrSafe P ⟨pc, hi, mem, ctl2.stk, ctl2.retCount⟩ ins) :
    ∃ pc' hi' mem',
      VM.stepSafeAux P P.fns rfl pc hi mem ctl1 hmem hhi hp1 false
        (fun h => Bool.noConfusion h) ins h1 = .next pc' hi' mem' ctl1 ∧
      VM.stepSafeAux P P.fns rfl pc hi mem ctl2 hmem hhi hp2 false
        (fun h => Bool.noConfusion h) ins h2 = .next pc' hi' mem' ctl2 := by
  cases ins
  case call | callTable | callInd | ret | stackAddr | roAddr => exact Bool.noConfusion hcr
  case trap => exact False.elim h1
  case umulw _ _ _ _ n _ =>
    dsimp only [VM.stepSafeAux]
    split
    · exact ⟨_, _, _, rfl, rfl⟩
    · split <;> exact ⟨_, _, _, rfl, rfl⟩
  all_goals exact ⟨_, _, _, rfl, rfl⟩

public theorem ld1_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat < mem.size) (h2 : off2.toNat < mem.size) :
    ld1 mem off1 h1 = ld1 mem off2 h2 := by subst heq; rfl

public theorem ld2_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 1 < mem.size) (h2 : off2.toNat + 1 < mem.size)
    (hsz : mem.size < USize.size) :
    ld2 mem off1 h1 hsz = ld2 mem off2 h2 hsz := by subst heq; rfl

public theorem ld4_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 3 < mem.size) (h2 : off2.toNat + 3 < mem.size)
    (hsz : mem.size < USize.size) :
    ld4 mem off1 h1 hsz = ld4 mem off2 h2 hsz := by subst heq; rfl

public theorem ld8_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 7 < mem.size) (h2 : off2.toNat + 7 < mem.size)
    (hsz : mem.size < USize.size) :
    ld8 mem off1 h1 hsz = ld8 mem off2 h2 hsz := by subst heq; rfl

public theorem st1_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat < mem.size) (h2 : off2.toNat < mem.size) :
    st1 mem off1 v h1 = st1 mem off2 v h2 := by subst heq; rfl

public theorem st2_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 1 < mem.size) (h2 : off2.toNat + 1 < mem.size)
    (hsz : mem.size < USize.size) :
    st2 mem off1 v h1 hsz = st2 mem off2 v h2 hsz := by subst heq; rfl

public theorem st4_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 3 < mem.size) (h2 : off2.toNat + 3 < mem.size)
    (hsz : mem.size < USize.size) :
    st4 mem off1 v h1 hsz = st4 mem off2 v h2 hsz := by subst heq; rfl

public theorem st8_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 7 < mem.size) (h2 : off2.toNat + 7 < mem.size)
    (hsz : mem.size < USize.size) :
    st8 mem off1 v h1 hsz = st8 mem off2 v h2 hsz := by subst heq; rfl

/-! ## 4. Guest Stack-Pointer Invariant (`BankSpRel`) & `stepBank_preserves_bankSpRel` -/

/-- Expected `spDelta` stored at flat `ctl` depth `k < flatDepth c.bank.depth`. -/
@[expose] public def ctlExpectedSpDelta (P : Prog) (c : BankCfg) (k : Nat) : UInt32 :=
  if k + 1 < flatDepth c.bank.depth then
    pcStackBytes P.fns P.fnStackBytes (readCtlPcD c.bank.ctl (k + 1)).toNat
  else
    match c.bank.overflow.getLast? with
    | none => pcStackBytes P.fns P.fnStackBytes c.pc.toNat
    | some sf => pcStackBytes P.fns P.fnStackBytes sf.pc.toNat

/-- Invariant linking `CallBank.sp` and `ctl` `spDelta` words to `P.evalSp`. -/
@[expose] public def BankSpRel (P : Prog) (c : BankCfg) : Prop :=
  (P.stackActive = false ∧ P.fnStackBytes = #[] ∧ c.bank.sp = 0 ∧
    ∀ k, k < flatDepth c.bank.depth → readCtlSpDeltaD c.bank.ctl k = 0) ∨
  (P.wf = true ∧ P.closed = true ∧ P.stackActive = true ∧
    checkFnCover P.fns P.code.size = true ∧
    c.bank.sp = P.evalSp c.pc.toNat (c.bank.toStack.map (·.pc.toNat)) ∧
    ∀ k, k < flatDepth c.bank.depth → readCtlSpDeltaD c.bank.ctl k = ctlExpectedSpDelta P c k)

public theorem BankSpRel.sp_eq {P : Prog} {c : BankCfg} (h : BankSpRel P c) :
    c.bank.sp = P.evalSp c.pc.toNat (c.bank.toStack.map (·.pc.toNat)) := by
  rcases h with ⟨hsa, _, hsp, _⟩ | ⟨_, _, _, _, hsp, _⟩
  · have hok : stackLayoutOk P.fns P.fnStackBytes = false := hsa
    simp [Prog.evalSp, evalSpAt, hok, hsp]
  · exact hsp

private theorem u64_sub_call_sp (spInit callerSb sumRest calleeSb : UInt64) :
    (spInit - callerSb - sumRest) - calleeSb = spInit - calleeSb - (callerSb + sumRest) := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.add_assoc]
  congr 1
  rw [BitVec.add_comm (-calleeSb.toBitVec), BitVec.add_assoc]

private theorem u64_add_ret_sp (spInit curSb retSb sumRest : UInt64) :
    (spInit - curSb - (retSb + sumRest)) + curSb = spInit - retSb - sumRest := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.add_assoc]
  congr 1
  rw [BitVec.add_comm (-curSb.toBitVec), BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

private theorem loopOut_next_pc_eq {p1 p2 : USize} {h1 h2 m1 m2 : ByteArray}
    {c1 c2 : VM.CallStk} (h : VM.LoopOut.next p1 h1 m1 c1 = .next p2 h2 m2 c2) : p1 = p2 := by
  cases h; rfl

private theorem stepBankNonCall_next_in_fn {P : Prog} {idx : Nat}
    (hwf : P.wf = true) (hcl : P.closed = true) (hidx : idx < P.fns.size)
    {pc : USize} {hi mem : ByteArray}
    (hpc_lt : pc.toNat < P.code.size)
    (hge : P.fns[idx].entry.toNat ≤ pc.toNat)
    (hlt : pc.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    {ins : Instr} (hget : P.code[pc.toNat]? = some ins)
    (hins_wf : ins.wf P.fns P.fns[idx] = true)
    (hcr : isCallOrRet ins = false)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    {pc' : USize} {hi' mem' : ByteArray} {ctl' : VM.CallStk}
    (hstep : stepBankNonCall P pc hi mem hmem hhi ins hins = .next pc' hi' mem' ctl') :
    P.fns[idx].entry.toNat ≤ pc'.toNat ∧
    pc'.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat := by
  have hfn_mem : P.fns[idx] ∈ P.fns.toList := Array.getElem_mem_toList hidx
  have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn_mem
  have hfn_cl := prog_closed_fn hcl hfn_mem
  have hpc1 : (pc + 1).toNat = pc.toNat + 1 := pc_add_one_toNat hpc_lt hcsz
  have hfall : ins.isTerminator = false →
      P.fns[idx].entry.toNat ≤ (pc + 1).toNat ∧
      (pc + 1).toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat := fun hnt =>
    ⟨by rw [hpc1]; exact Nat.le_succ_of_le hge,
      by rw [hpc1]; exact closed_next_in_range hfn_cl hlen hge hlt hget hnt⟩
  have htgtOk : ∀ tgt : UInt32, tgtInRange P.fns[idx] tgt = true →
      P.fns[idx].entry.toNat ≤ tgt.toUSize.toNat ∧
      tgt.toUSize.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat := by
    intro tgt ht
    unfold tgtInRange at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rwa [VM.u32_toUSize_toNat]
  cases ins
  case call | callTable | callInd | ret | stackAddr | roAddr => exact Bool.noConfusion hcr
  case trap => exact False.elim hins
  case jmp tgt =>
    rw [← loopOut_next_pc_eq hstep]; exact htgtOk tgt hins_wf
  case jnz _ tgt | jeqI _ _ tgt | jneI _ _ tgt | jtst _ _ tgt | jntst _ _ tgt
     | jsgt8 _ tgt | jslt8 _ tgt | jeq _ _ tgt | jne _ _ tgt | jult _ _ tgt
     | juge _ _ tgt | jvgt _ _ tgt | jvge _ _ tgt | incjlt _ _ tgt =>
    rw [← loopOut_next_pc_eq hstep]
    split
    · exact htgtOk tgt (Bool.and_eq_true _ _ |>.mp hins_wf).2
    · exact hfall rfl
  case umulw _ _ _ _ n _ =>
    dsimp only [stepBankNonCall] at hstep
    split at hstep
    · rw [← loopOut_next_pc_eq hstep]; exact hfall rfl
    · split at hstep <;> (rw [← loopOut_next_pc_eq hstep]; exact hfall rfl)
  all_goals rw [← loopOut_next_pc_eq hstep]; exact hfall rfl

/-- Preserve `BankSpRel` across an intra-function macro-op jump from `c.pc` to `pcExit` inside
the same function `P.fns[fnIdx]` (leaving `c.bank` unchanged). -/
public theorem BankSpRel.of_same_fn {P : Prog} {c : BankCfg} {fnIdx : Nat}
    (hspRel : BankSpRel P c) (hfn : fnIdx < P.fns.size)
    (hge : P.fns[fnIdx].entry.toNat ≤ c.pc.toNat)
    (hlt : c.pc.toNat < P.fns[fnIdx].entry.toNat + P.fns[fnIdx].codeLen.toNat)
    {pcExit : USize} {hi' mem' : ByteArray}
    (hge' : P.fns[fnIdx].entry.toNat ≤ pcExit.toNat)
    (hlt' : pcExit.toNat < P.fns[fnIdx].entry.toNat + P.fns[fnIdx].codeLen.toNat) :
    BankSpRel P ⟨pcExit, hi', mem', c.bank⟩ := by
  rcases hspRel with ⟨hsa, hfsb0, hsp0, hctl0⟩ | ⟨hwf, hcl, hsa, hcov, hsp, hctl⟩
  · exact Or.inl ⟨hsa, hfsb0, hsp0, hctl0⟩
  · have hok : stackLayoutOk P.fns P.fnStackBytes = true := hsa
    have hsb_eq : pcStackBytes P.fns P.fnStackBytes pcExit.toNat =
        pcStackBytes P.fns P.fnStackBytes c.pc.toNat :=
      (pcStackBytes_eq_of_stackLayoutOk hok hfn hge' hlt').trans
        (pcStackBytes_eq_of_stackLayoutOk hok hfn hge hlt).symm
    refine Or.inr ⟨hwf, hcl, hsa, hcov, ?_, ?_⟩
    · dsimp only; rw [hsp]; unfold Prog.evalSp evalSpAt; rw [hsb_eq]
    · intro k hk
      rw [hctl k hk]; unfold ctlExpectedSpDelta; dsimp only
      split
      · rfl
      · cases c.bank.overflow.getLast? with
        | none => exact hsb_eq.symm
        | some _ => rfl

private theorem bankSpRel_of_execRetSp_cons {P : Prog} {c : BankCfg}
    (hspRel : BankSpRel P c) {sv : VM.SavedFrame} {rest : List VM.SavedFrame}
    (hts : c.bank.toStack = sv :: rest) {hi' mem' : ByteArray} {bank' : CallBank}
    (hts' : bank'.toStack = rest)
    (hpath :
      (c.bank.overflow = [] ∧ bank'.overflow = [] ∧
          flatDepth bank'.depth + 1 = flatDepth c.bank.depth ∧
          bank'.ctl = c.bank.ctl ∧
          readCtlPcD c.bank.ctl (flatDepth bank'.depth) = sv.pc ∧
          bank'.sp = c.bank.sp + (readCtlSpDeltaD c.bank.ctl (flatDepth bank'.depth)).toUInt64) ∨
        (∃ restOv, c.bank.overflow = sv :: restOv ∧ bank'.overflow = restOv ∧
          flatDepth bank'.depth = flatDepth c.bank.depth ∧ bank'.ctl = c.bank.ctl ∧
          bank'.sp = c.bank.sp + (pcStackBytes P.fns P.fnStackBytes c.pc.toNat).toUInt64)) :
    BankSpRel P ⟨sv.pc, hi', mem', bank'⟩ := by
  rcases hspRel with ⟨hsa, hfsb0, hsp0, hctl0⟩ | ⟨hwf, hcl, hsa, hcov, hsp, hctl⟩
  · rcases hpath with ⟨_, _, hd', hctl', _, hsp'⟩ | ⟨_, _, _, hd', hctl', hsp'⟩
    · have hsd0 : readCtlSpDeltaD c.bank.ctl (flatDepth bank'.depth) = 0 :=
        hctl0 (flatDepth bank'.depth) (hd' ▸ Nat.lt_succ_self _)
      refine Or.inl ⟨hsa, hfsb0, by rw [hsp', hsp0, hsd0]; rfl, ?_⟩
      intro k hk; dsimp only at hk ⊢; rw [hctl']
      exact hctl0 k (Nat.lt_trans hk (hd' ▸ Nat.lt_succ_self _))
    · have hpc0 : pcStackBytes P.fns P.fnStackBytes c.pc.toNat = 0 := by
        simp [pcStackBytes, hfsb0]
      refine Or.inl ⟨hsa, hfsb0, by rw [hsp', hsp0, hpc0]; rfl, ?_⟩
      intro k hk; dsimp only at hk ⊢; rw [hctl']; rw [hd'] at hk; exact hctl0 k hk
  · have hok : stackLayoutOk P.fns P.fnStackBytes = true := hsa
    rcases hpath with ⟨hov0, hov', hd', hctl', hpcd', hsp'⟩ |
      ⟨restOv, hov0, hov', hd', hctl', hsp'⟩
    · have htop : readCtlSpDeltaD c.bank.ctl (flatDepth bank'.depth) =
          pcStackBytes P.fns P.fnStackBytes c.pc.toNat := by
        rw [hctl (flatDepth bank'.depth) (hd' ▸ Nat.lt_succ_self _)]
        unfold ctlExpectedSpDelta
        have hnot_lt : ¬(flatDepth bank'.depth + 1 < flatDepth c.bank.depth) :=
          hd' ▸ Nat.lt_irrefl _
        simp [hnot_lt, hov0]
      refine Or.inr ⟨hwf, hcl, hsa, hcov, ?_, ?_⟩
      · dsimp only
        rw [hsp', hsp, htop, hts, hts']
        unfold Prog.evalSp evalSpAt
        simp only [hok, ↓reduceIte, List.map_cons, sumStackBytes]
        exact u64_add_ret_sp P.spInit _ _ _
      · intro k hk
        dsimp only at hk ⊢
        rw [hctl', hctl k (Nat.lt_trans hk (hd' ▸ Nat.lt_succ_self _))]
        unfold ctlExpectedSpDelta; dsimp only
        have hlt_old : k + 1 < flatDepth c.bank.depth := hd' ▸ Nat.succ_lt_succ hk
        simp only [hlt_old, ↓reduceIte, hctl', hov', List.getLast?_nil]
        by_cases hk1 : k + 1 < flatDepth bank'.depth
        · simp [hk1]
        · have hkeq : k + 1 = flatDepth bank'.depth := Nat.le_antisymm hk (Nat.le_of_not_lt hk1)
          simp [hkeq, hpcd']
    · refine Or.inr ⟨hwf, hcl, hsa, hcov, ?_, ?_⟩
      · dsimp only
        rw [hsp', hsp, hts, hts']
        unfold Prog.evalSp evalSpAt
        simp only [hok, ↓reduceIte, List.map_cons, sumStackBytes]
        exact u64_add_ret_sp P.spInit _ _ _
      · intro k hk
        dsimp only at hk ⊢
        rw [hctl']; rw [hd'] at hk; rw [hctl k hk]
        unfold ctlExpectedSpDelta; dsimp only
        rw [hd', hctl', hov0, hov']
        split
        · rfl
        · cases restOv <;> rfl

/-- `stepBank` preserves `BankSpRel` across every instruction (including `call`, `callTable`,
`ret`, `stackAddr`, and cold `overflow` calls/returns). -/
public theorem stepBank_preserves_bankSpRel {P : Prog} {c : BankCfg}
    (hc : BankSafe P c) (hspRel : BankSpRel P c) :
    match stepBank P c hc with
    | .done _ _ => True
    | .next pc' hi' mem' bank' => BankSpRel P ⟨pc', hi', mem', bank'⟩ := by
  unfold stepBank
  have hget_ins0 : P.code[c.pc.toNat]? = some (P.code.uget c.pc hc.hpc) := by
    simp only [Array.uget]; exact Array.getElem?_eq_getElem hc.hpc
  suffices hgen : ∀ (ins : Instr),
      P.code[c.pc.toNat]? = some ins →
      ∀ (hins : VM.InstrSafe P c.toState ins),
        match stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl
            c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank ins hins with
        | .done _ _ => True
        | .next pc' hi' mem' bank' => BankSpRel P ⟨pc', hi', mem', bank'⟩ from
    hgen (P.code.uget c.pc hc.hpc) hget_ins0 hc.hins
  intro ins hget_ins hins
  dsimp only [BankCfg.toState] at hins
  by_cases hcr : isCallOrRet ins = false
  · unfold stepBankAux; simp only [hcr, ↓reduceDIte]
    cases hnc : stepBankNonCall P c.pc c.hi c.mem hc.hmem hc.hhi ins
        (instrSafe_nonCallRet_irrel hcr hins) with
    | done _ _ => trivial
    | next pc' hi' mem' _ =>
      rcases hspRel with ⟨hsa, hfsb0, hsp0, hctl0⟩ | ⟨hwf, hcl, hsa, hcov, hsp, hctl⟩
      · exact Or.inl ⟨hsa, hfsb0, hsp0, hctl0⟩
      · obtain ⟨idx, hidx, hge, hlt⟩ := fn_of_checkFnCover hcov hc.hpc
        have ⟨_, _, _, _, hwfr⟩ := prog_wf_fn_props hwf (Array.getElem_mem_toList hidx)
        obtain ⟨ins0, hget0, hins0_wf⟩ := wfRange_getElem P.fns[idx].entry.toNat
          P.fns[idx].codeLen.toNat c.pc.toNat hwfr hge hlt
        have hins_wf : ins.wf P.fns P.fns[idx] = true := by
          rwa [← Option.some.inj (hget0.symm.trans hget_ins)]
        have ⟨hge', hlt'⟩ := stepBankNonCall_next_in_fn hwf hcl hidx hc.hpc hge hlt
          hc.hmem hc.hhi hget_ins hins_wf hcr (instrSafe_nonCallRet_irrel hcr hins) hnc
        exact BankSpRel.of_same_fn (Or.inr ⟨hwf, hcl, hsa, hcov, hsp, hctl⟩)
          hidx hge hlt hge' hlt'
  · have hcall : ∀ (fnIdx : UInt32) (ab rb : Slot)
        (hnt : ins.isTerminator = false)
        (hfn : fnIdx.toNat < P.fns.size)
        (harg : Frame.SliceOk c.hi ab (P.fns[fnIdx.toNat]'hfn).arity)
        (har : (P.fns[fnIdx.toNat]'hfn).arity.toNat ≤ (P.fns[fnIdx.toNat]'hfn).numSlots.toNat),
        let r := CallBank.execCallSp P.fns P.fnStackBytes c.pc c.hi c.bank fnIdx ab rb
          hc.hhi hc.hbank hfn harg har
        BankSpRel P ⟨r.1, r.2.1, c.mem, r.2.2⟩ := by
      intro fnIdx ab rb hnt hfn harg har
      rcases hspRel with ⟨hsa, hfsb0, hsp0, hctl0⟩ | ⟨hwf, hcl, hsa, hcov, hsp, hctl⟩
      · have hsb0 : P.fnStackBytes.getD fnIdx.toNat 0 = 0 := by simp [hfsb0]
        rcases c with ⟨pcC, hiC, memC, ⟨frames, ctl, overflow, depth, retCount, sp⟩⟩
        dsimp only at hsp0 hctl0 ⊢
        unfold CallBank.execCallSp; dsimp only
        by_cases hd_ltU : depth < callBankMaxDepth
        · simp only [hd_ltU, ↓reduceDIte]
          have hd_lt : depth.toNat < callBankMaxDepth.toNat := USize.lt_iff_toNat_lt.mp hd_ltU
          have hfd : flatDepth depth = depth.toNat := by
            unfold flatDepth; simp only [Nat.le_of_lt hd_lt, ↓reduceIte]
          have hd1_nat : (depth + 1).toNat = depth.toNat + 1 := callBank_usize_add1 hd_lt
          have hfd1 : flatDepth (depth + 1) = depth.toNat + 1 := by
            unfold flatDepth
            simp only [hd1_nat, show depth.toNat + 1 ≤ callBankMaxDepth.toNat from hd_lt,
              ↓reduceIte]
          have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hc.hbank.2.2.1
          have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hc.hbank.2.2.2.1
          refine Or.inl ⟨hsa, hfsb0, by dsimp only; rw [hsp0, hsb0]; rfl, ?_⟩
          intro k hk; dsimp only at hk ⊢; rw [hfd1] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · have h2k : 2 * k + 1 < 2 * depth.toNat := two_mul_add_one_lt_two_mul hlt
            unfold readCtlSpDeltaD
            rw [writeCtl_readSlot_old (growCtl ctl depth) depth ((pcC + 1).toUInt64 <<< 3)
              rb retCount hd_lt (growCtl_size_ge hd_lt hbank_cmax)
              (growCtl_size_le hd_lt hbank_cmax) (P.fnStackBytes.getD fnIdx.toNat 0) h2k,
              growCtl_readSlot_old hd_lt hbank_cmax (slot_lt_65536_of_lt h2k hd_lt)
                (slot_bytes_le_of_lt h2k hbank_c)]
            exact hctl0 k (hfd ▸ hlt)
          · rw [writeCtl_readSpDeltaD_eq (growCtl ctl depth) depth ((pcC + 1).toUInt64 <<< 3)
              rb retCount hd_lt (growCtl_size_ge hd_lt hbank_cmax)
              (growCtl_size_le hd_lt hbank_cmax) (P.fnStackBytes.getD fnIdx.toNat 0), hsb0]
        · simp only [hd_ltU, ↓reduceDIte]
          unfold CallBank.execCallOverflowFields
          exact Or.inl ⟨hsa, hfsb0, by dsimp only; rw [hsp0, hsb0]; rfl, fun k hk => hctl0 k hk⟩
      · have hok : stackLayoutOk P.fns P.fnStackBytes = true := hsa
        obtain ⟨idx, hidx, hge, hlt⟩ := fn_of_checkFnCover hcov hc.hpc
        have hfn_mem : P.fns[idx] ∈ P.fns.toList := Array.getElem_mem_toList hidx
        have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn_mem
        have hfn_cl := prog_closed_fn hcl hfn_mem
        have hcur_sb : pcStackBytes P.fns P.fnStackBytes c.pc.toNat = P.fnStackBytes.getD idx 0 :=
          pcStackBytes_eq_of_stackLayoutOk hok hidx hge hlt
        have hpc1_nat : (c.pc + 1).toNat = c.pc.toNat + 1 := pc_add_one_toNat hc.hpc hcsz
        have hpc1_61 : (c.pc + 1).toNat < 2 ^ 61 := by
          rw [hpc1_nat]
          exact Nat.lt_trans (Nat.lt_of_le_of_lt hc.hpc hcsz)
            (Nat.pow_lt_pow_right (Nat.lt_succ_self 1) (by decide : 32 < 61))
        have hspec := CallBank.execCallSp_spec P.fns P.fnStackBytes c.pc c.hi c.bank
          fnIdx ab rb hc.hhi hc.hbank hpc1_61 hfn harg har
        dsimp only at hspec ⊢
        rcases hspec with ⟨hpc', _, _, hts', hsp', hpath, _⟩
        have hpc1_lt : (c.pc + 1).toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat := by
          rw [hpc1_nat]; exact closed_next_in_range hfn_cl hlen hge hlt hget_ins hnt
        have hret_sb : pcStackBytes P.fns P.fnStackBytes (c.pc + 1).toNat =
            pcStackBytes P.fns P.fnStackBytes c.pc.toNat :=
          (pcStackBytes_eq_of_stackLayoutOk hok hidx
            (by rw [hpc1_nat]; exact Nat.le_succ_of_le hge) hpc1_lt).trans hcur_sb.symm
        have hcal_len := (prog_wf_fn_props hwf (Array.getElem_mem_toList hfn)).2.1
        have hcal_sb : pcStackBytes P.fns P.fnStackBytes
            (P.fns[fnIdx.toNat]'hfn).entry.toUSize.toNat =
            P.fnStackBytes.getD fnIdx.toNat 0 := by
          rw [VM.u32_toUSize_toNat]
          exact pcStackBytes_eq_of_stackLayoutOk hok hfn (Nat.le_refl _)
            (Nat.lt_add_of_pos_right hcal_len)
        refine Or.inr ⟨hwf, hcl, hsa, hcov, ?_, ?_⟩
        · dsimp only; rw [hsp', hsp, hpc', hts']
          unfold Prog.evalSp evalSpAt
          simp only [hok, ↓reduceIte, List.map_cons, sumStackBytes, hret_sb, hcal_sb]
          exact u64_sub_call_sp P.spInit _ _ _
        · rcases hpath with ⟨hov0, hov', hd', hpcd', hsd', hold⟩ | ⟨hov', hd', hctl'⟩
          · intro k hk; dsimp only at hk ⊢; rw [hd'] at hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt_k | rfl
            · change unpackSpDelta (readCtlSlotD _ (2 * k + 1)) = _
              rw [hold (2 * k + 1) (two_mul_add_one_lt_two_mul hlt_k)]
              change readCtlSpDeltaD c.bank.ctl k = _
              rw [hctl k hlt_k]; unfold ctlExpectedSpDelta; dsimp only
              have hlt1 : k + 1 < flatDepth (CallBank.execCallSp P.fns P.fnStackBytes c.pc c.hi
                  c.bank fnIdx ab rb hc.hhi hc.hbank hfn harg har).2.2.depth := by
                rw [hd']; exact Nat.succ_lt_succ hlt_k
              simp only [hlt1, ↓reduceIte]
              by_cases hk1 : k + 1 < flatDepth c.bank.depth
              · simp only [hk1, ↓reduceIte]; unfold readCtlPcD
                rw [hold (2 * (k + 1)) (Nat.mul_lt_mul_of_pos_left hk1 Nat.zero_lt_two)]
              · have hkeq : k + 1 = flatDepth c.bank.depth :=
                  Nat.le_antisymm hlt_k (Nat.le_of_not_lt hk1)
                split
                · next hlt' => exact absurd hlt' hk1
                · simp only [hov0, List.getLast?_nil, hkeq, hpcd', hret_sb]
            · rw [hsd']; unfold ctlExpectedSpDelta; dsimp only
              have hnot_lt : ¬(flatDepth c.bank.depth + 1 <
                  flatDepth (CallBank.execCallSp P.fns P.fnStackBytes c.pc c.hi c.bank
                    fnIdx ab rb hc.hhi hc.hbank hfn harg har).2.2.depth) := by
                rw [hd']; exact Nat.lt_irrefl _
              simp only [hnot_lt, ↓reduceIte, hov', List.getLast?_nil, hpc', hcal_sb]
          · intro k hk; dsimp only at hk ⊢
            rw [hctl']; rw [hd'] at hk; rw [hctl k hk]
            unfold ctlExpectedSpDelta; dsimp only; rw [hd', hctl', hov']
            split
            · rfl
            · cases c.bank.overflow with
              | nil => exact hret_sb.symm
              | cons _ _ => rfl
    have haddr : ∀ (hnt : ins.isTerminator = false) (hi' : ByteArray),
        BankSpRel P ⟨c.pc + 1, hi', c.mem, c.bank⟩ := by
      intro hnt hi'
      rcases hspRel with ⟨hsa, hfsb0, hsp0, hctl0⟩ | ⟨hwf, hcl, hsa, hcov, hsp, hctl⟩
      · exact Or.inl ⟨hsa, hfsb0, hsp0, hctl0⟩
      · obtain ⟨idx, hidx, hge, hlt⟩ := fn_of_checkFnCover hcov hc.hpc
        have hfn_mem : P.fns[idx] ∈ P.fns.toList := Array.getElem_mem_toList hidx
        have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn_mem
        have hpc1_nat : (c.pc + 1).toNat = c.pc.toNat + 1 := pc_add_one_toNat hc.hpc hcsz
        have hpc1_lt : (c.pc + 1).toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat := by
          rw [hpc1_nat]
          exact closed_next_in_range (prog_closed_fn hcl hfn_mem) hlen hge hlt hget_ins hnt
        exact BankSpRel.of_same_fn (Or.inr ⟨hwf, hcl, hsa, hcov, hsp, hctl⟩)
          hidx hge hlt (by rw [hpc1_nat]; exact Nat.le_succ_of_le hge) hpc1_lt
    cases ins with
    | call fnIdx argBase retBase =>
      unfold stepBankAux; simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      exact hcall fnIdx argBase retBase rfl hins.1 (hins.2 hins.1).1 (hins.2 hins.1).2
    | callTable tblIdx idxSlot argBase retBase arity retCount =>
      rw [stepBankAux_callTable_eq]
      let vidx := Frame.get c.hi idxSlot hins.1 hc.hhi
      have hv := hins.2.2 hc.hhi hins.1 hins.2.1
      let fnIdx := (P.callTables[tblIdx.toNat]'hins.2.1)[vidx.toNat]'hv.2.1
      have hfs := hv.2.2 hv.2.1; have hcal := hfs.2 hfs.1
      exact hcall fnIdx argBase retBase rfl hfs.1 hcal.2.2.1 hcal.2.2.2
    | callInd ptrSlot argBase retBase arity retCount =>
      unfold stepBankAux; simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      let fnIdx := (Frame.get c.hi ptrSlot hins.1 hc.hhi >>> 3).toUInt32
      have hv := hins.2 hc.hhi hins.1; have hcal := hv.2.2 hv.2.1
      exact hcall fnIdx argBase retBase rfl hv.2.1 hcal.2.2.1 hcal.2.2.2
    | ret resBase =>
      unfold stepBankAux; simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      cases hts : c.bank.toStack with
      | nil =>
        rw [CallBank.execRetSp_nil P.fns P.fnStackBytes c.pc c.hi c.mem c.bank resBase
          hc.hhi hc.hbank hins.1 hins.2 hts]; trivial
      | cons sv rest =>
        obtain ⟨bank', hret, _, _, hts', hpath⟩ :=
          CallBank.execRetSp_cons P.fns P.fnStackBytes c.pc c.hi c.mem c.bank resBase
            hc.hhi hc.hbank hins.1 hins.2 hts
        rw [hret]
        exact bankSpRel_of_execRetSp_cons hspRel hts hts' hpath
    | stackAddr d off | roAddr d off =>
      unfold stepBankAux; simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      exact haddr rfl _
    | _ => exact absurd rfl hcr

/-- Preserve `BankSpRel` across `CallBank.execRet` from a `0`-slab function
(`fnStackBytes.getD fnIdx 0 = 0`). -/
public theorem BankSpRel.of_execRet_zeroSb {P : Prog} {c : BankCfg} {fnIdx : Nat}
    (hspRel : BankSpRel P c)
    (hfn : fnIdx < P.fns.size)
    (hge : P.fns[fnIdx].entry.toNat ≤ c.pc.toNat)
    (hlt : c.pc.toNat < P.fns[fnIdx].entry.toNat + P.fns[fnIdx].codeLen.toNat)
    (hnoSp : P.fnStackBytes.getD fnIdx 0 = 0)
    {hi1 mem1 : ByteArray} {resBase : Slot}
    (hhi1 : hi1.size < USize.size) (hbank : CallBankOk c.bank)
    (hres : Frame.SliceOk hi1 resBase c.bank.retCount)
    (hstk : match c.bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase c.bank.retCount)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hret : CallBank.execRet hi1 mem1 c.bank resBase hhi1 hbank hres hstk =
      .next pc' hi' mem' bank') :
    BankSpRel P ⟨pc', hi', mem', bank'⟩ := by
  have hzero : pcStackBytes P.fns P.fnStackBytes c.pc.toNat = 0 := by
    rcases hspRel with ⟨_, hfsb0, _, _⟩ | ⟨_, _, hsa, _, _, _⟩
    · simp [pcStackBytes, hfsb0]
    · exact (pcStackBytes_eq_of_stackLayoutOk hsa hfn hge hlt).trans hnoSp
  rw [CallBank.execRet_eq_execRetSp_of_zero P.fns P.fnStackBytes c.pc hi1 mem1 c.bank resBase
    hhi1 hbank hres hstk hzero] at hret
  cases hts : c.bank.toStack with
  | nil =>
    rw [CallBank.execRetSp_nil P.fns P.fnStackBytes c.pc hi1 mem1 c.bank resBase
      hhi1 hbank hres hstk hts] at hret
    cases hret
  | cons sv rest =>
    obtain ⟨bk1, hret1, _, _, hts1, hpath⟩ :=
      CallBank.execRetSp_cons P.fns P.fnStackBytes c.pc hi1 mem1 c.bank resBase
        hhi1 hbank hres hstk hts
    rw [hret1] at hret
    cases hret
    exact bankSpRel_of_execRetSp_cons hspRel hts hts1 hpath

end LeanQbe.T.FastInterp
