/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CallBank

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

/-! ## 1. Control-Word Round-Trips & `flatStack` Structural Lemmas -/

public theorem unpackRetBase_packRetMeta (rb rc : UInt16) :
    unpackRetBase (packRetMeta rb rc) = rb := by
  unfold unpackRetBase packRetMeta
  apply UInt16.toNat.inj
  have hrb : rb.toNat < 65536 := rb.toBitVec.isLt
  have hrc : rc.toNat < 65536 := rc.toBitVec.isLt
  rw [UInt64.toNat_toUInt16, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt16.toNat_toUInt64, UInt16.toNat_toUInt64]
  have hm16 : (16 : UInt64).toNat % 64 = 16 := by decide
  rw [hm16, Nat.shiftLeft_eq]
  have hlt64 : rc.toNat * 2 ^ 16 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt64]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or]
  by_cases hk : k < 16
  · simp only [hk, decide_true, Bool.true_and]
    have hmul : (rc.toNat * 2 ^ 16).testBit k = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show ¬ (16 ≤ k) by omega]
    rw [hmul, Bool.or_false]
  · simp only [hk, decide_false, Bool.false_and]
    have h2 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (by omega : rb.toNat < 2 ^ k)).symm

public theorem unpackRetCount_packRetMeta (rb rc : UInt16) :
    unpackRetCount (packRetMeta rb rc) = rc := by
  unfold unpackRetCount packRetMeta
  apply UInt16.toNat.inj
  have hrb : rb.toNat < 65536 := rb.toBitVec.isLt
  have hrc : rc.toNat < 65536 := rc.toBitVec.isLt
  rw [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64, UInt16.toNat_toUInt64]
  have hm16 : (16 : UInt64).toNat % 64 = 16 := by decide
  rw [hm16, Nat.shiftLeft_eq]
  have hlt64 : rc.toNat * 2 ^ 16 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt64]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or]
  by_cases hk : k < 16
  · simp only [hk, decide_true, Bool.true_and]
    have hrb0 : rb.toNat.testBit (16 + k) = false := by
      have h2 : 2 ^ 16 ≤ 2 ^ (16 + k) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.testBit_lt_two_pow (by omega : rb.toNat < 2 ^ (16 + k))
    have hmul : (rc.toNat * 2 ^ 16).testBit (16 + k) = rc.toNat.testBit k := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show 16 ≤ 16 + k by omega]
    rw [hrb0, hmul, Bool.false_or]
  · simp only [hk, decide_false, Bool.false_and]
    have h2 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (by omega : rc.toNat < 2 ^ k)).symm

public theorem usize_toUInt64_toUSize (x : USize) : x.toUInt64.toUSize = x := by
  apply USize.toNat.inj
  have hx : x.toNat < 2 ^ System.Platform.numBits := x.toFin.isLt
  rw [UInt64.toNat_toUSize, USize.toNat_toUInt64, Nat.mod_eq_of_lt hx]

public theorem usize_shl3_shr3 {x : USize} (hx : x.toNat < 2 ^ 61) :
    ((x.toUInt64 <<< 3) >>> 3).toUSize = x := by
  apply USize.toNat.inj
  have hlt : x.toNat < 2 ^ System.Platform.numBits := x.toFin.isLt
  have hm3 : (3 : UInt64).toNat % 64 = 3 := by decide
  rw [UInt64.toNat_toUSize, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
    USize.toNat_toUInt64, hm3, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hpow : (2 : Nat) ^ 3 = 8 := by decide
  rw [hpow, Nat.mod_eq_of_lt (by omega : x.toNat * 8 < 2 ^ 64),
    Nat.mul_div_cancel _ (by omega : 0 < 8), Nat.mod_eq_of_lt hlt]

public theorem readCtlPcD_eq {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlPcD ctl d.toNat = readCtlPc ctl d hd hctl hmax := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hs0 : (d * 2).toUInt16 = UInt16.ofNat (2 * d.toNat) := by
    apply UInt16.toNat.inj
    rw [callBank_slot0_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold readCtlPcD readCtlPc
  rw [readCtlSlotD_eq_slotGet (by omega) (by omega) hsz]
  congr 2
  simp only [hs0]

public theorem readCtlRetCountD_eq {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlRetCountD ctl d.toNat = readCtlRetCount ctl d hd hctl hmax := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hs1 : (d * 2 + 1).toUInt16 = UInt16.ofNat (2 * d.toNat + 1) := by
    apply UInt16.toNat.inj
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold readCtlRetCountD readCtlRetCount readCtlRetMeta
  rw [readCtlSlotD_eq_slotGet (by omega) (by omega) hsz]
  congr 1
  simp only [hs1]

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
    refine ⟨by rw [ByteArray.size_append]; omega, hsz', fun i hi1 hi2 => ?_⟩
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
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlSlotD (writeCtl ctl d pcByte retBase retCount hd hctl hmax) (2 * d.toNat) = pcByte := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pcByte retBase retCount hd hctl hmax
  rw [readCtlSlotD_eq_slotGet (by omega) (by rw [hwsz]; omega) (hwsz ▸ hsz)]
  have hs0 : (d * 2).toUInt16 = UInt16.ofNat (2 * d.toNat) := by
    apply UInt16.toNat.inj
    rw [callBank_slot0_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hne : (d * 2 + 1).toUInt16 ≠ UInt16.ofNat (2 * d.toNat) := by
    intro heq
    have := congrArg UInt16.toNat heq
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    omega
  unfold writeCtl
  dsimp only
  have hok0 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (UInt16.ofNat (2 * d.toNat)) := by
    rw [← hs0]; unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot0_ok hd hctl
  have hok1_1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  have hstep1 := set_get_other_gen
    (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
    (d * 2 + 1).toUInt16 (UInt16.ofNat (2 * d.toNat)) (packRetMeta retBase retCount) hne
    hok1_1 hok0 hsz1
    (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hok0)
    (by rw [Frame.set_size]; exact hsz1)
  have hstep2 := set_get_same_gen ctl (d * 2).toUInt16 (UInt16.ofNat (2 * d.toNat))
    pcByte hs0 (ctl_slot0_ok hd hctl) hsz hok0 hsz1
  exact hstep1.trans hstep2

public theorem writeCtl_readPcD_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlPcD (writeCtl ctl d pcByte retBase retCount hd hctl hmax) d.toNat =
      (pcByte >>> 3).toUSize := by
  unfold readCtlPcD
  rw [writeCtl_readSlot0_eq]

public theorem writeCtl_readRetBaseD_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlRetBaseD (writeCtl ctl d pcByte retBase retCount hd hctl hmax) d.toNat = retBase := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pcByte retBase retCount hd hctl hmax
  unfold readCtlRetBaseD
  rw [readCtlSlotD_eq_slotGet (by omega) (by rw [hwsz]; omega) (hwsz ▸ hsz)]
  have hs1 : (d * 2 + 1).toUInt16 = UInt16.ofNat (2 * d.toNat + 1) := by
    apply UInt16.toNat.inj
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold writeCtl
  dsimp only
  have hok1_1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  have hstep := set_get_same_gen
    (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
    (d * 2 + 1).toUInt16 (UInt16.ofNat (2 * d.toNat + 1)) (packRetMeta retBase retCount) hs1
    hok1_1 hsz1
    (by rw [← hs1]; unfold Frame.SlotOk; rw [Frame.set_size]; exact hok1_1)
    (by rw [Frame.set_size]; exact hsz1)
  change unpackRetBase (Frame.get _ _ _ _) = retBase
  rw [hstep]
  exact unpackRetBase_packRetMeta retBase retCount

public theorem writeCtl_readRetCountD_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlRetCountD (writeCtl ctl d pcByte retBase retCount hd hctl hmax) d.toNat = retCount := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pcByte retBase retCount hd hctl hmax
  unfold readCtlRetCountD
  rw [readCtlSlotD_eq_slotGet (by omega) (by rw [hwsz]; omega) (hwsz ▸ hsz)]
  have hs1 : (d * 2 + 1).toUInt16 = UInt16.ofNat (2 * d.toNat + 1) := by
    apply UInt16.toNat.inj
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold writeCtl
  dsimp only
  have hok1_1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  have hstep := set_get_same_gen
    (Frame.set ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz)
    (d * 2 + 1).toUInt16 (UInt16.ofNat (2 * d.toNat + 1)) (packRetMeta retBase retCount) hs1
    hok1_1 hsz1
    (by rw [← hs1]; unfold Frame.SlotOk; rw [Frame.set_size]; exact hok1_1)
    (by rw [Frame.set_size]; exact hsz1)
  change unpackRetCount (Frame.get _ _ _ _) = retCount
  rw [hstep]
  exact unpackRetCount_packRetMeta retBase retCount

public theorem writeCtl_readSlot_old (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    {s : Nat} (hs : s < 2 * d.toNat) :
    readCtlSlotD (writeCtl ctl d pcByte retBase retCount hd hctl hmax) s = readCtlSlotD ctl s := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pcByte retBase retCount hd hctl hmax
  have hbo : (s + 1) * 8 ≤ ctl.size := by omega
  rw [readCtlSlotD_eq_slotGet (by omega) (by rw [hwsz]; exact hbo) (hwsz ▸ hsz),
    readCtlSlotD_eq_slotGet (by omega) hbo hsz]
  have hne1 : (d * 2 + 1).toUInt16 ≠ UInt16.ofNat s := by
    intro heq
    have := congrArg UInt16.toNat heq
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hne0 : (d * 2).toUInt16 ≠ UInt16.ofNat s := by
    intro heq
    have := congrArg UInt16.toNat heq
    rw [callBank_slot0_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoks : Frame.SlotOk ctl (UInt16.ofNat s) := by
    unfold Frame.SlotOk; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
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
    (d * 2 + 1).toUInt16 (UInt16.ofNat s) (packRetMeta retBase retCount) hne1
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
      flatStack f1 c1 d = flatStack f2 c2 d
  | 0, _, _ => rfl
  | d + 1, hf, hc => by
    simp only [flatStack]
    congr 1
    · congr 1
      · unfold readCtlPcD; rw [hc (2 * d) (by omega)]
      · exact hf d (by omega)
      · unfold readCtlRetBaseD; rw [hc (2 * d + 1) (by omega)]
      · unfold readCtlRetCountD; rw [hc (2 * d + 1) (by omega)]
    · exact flatStack_congr d (fun k hk => hf k (by omega)) (fun s hs => hc s (by omega))

public theorem CallBank.ofSavedFrames_ok (stk : List VM.SavedFrame) (retCount : UInt16)
    (hstk : ∀ sf ∈ stk, sf.hi.size < USize.size) :
    CallBankOk (CallBank.ofSavedFrames stk retCount) := by
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have hmdP1 := callBankMaxDepth_add1_toNat
  have hctl_sz : (Frame.initRegs 32).size = 256 := Frame.initRegs_size 32
  have hrep : ∀ i (hi : i < (Array.replicate 16 ByteArray.empty).size),
      (Array.replicate 16 ByteArray.empty)[i].size < USize.size := by
    intro i hi
    have heq : (Array.replicate 16 ByteArray.empty)[i]'hi = ByteArray.empty :=
      Array.getElem_replicate ..
    rw [heq]; change 0 < USize.size; omega
  cases stk with
  | nil =>
    refine ⟨Or.inl (by change 0 ≤ callBankMaxDepth.toNat; omega),
      by simp [CallBank.ofSavedFrames, flatDepth],
      by simp [CallBank.ofSavedFrames, flatDepth],
      by change (Frame.initRegs 32).size ≤ _; rw [hctl_sz]; omega,
      hrep, hstk, fun _ => rfl, (fun h => by
        have := congrArg USize.toNat h
        change 0 = (callBankMaxDepth + 1).toNat at this; omega),
      fun d hd => by simp [CallBank.ofSavedFrames, flatDepth] at hd⟩
  | cons s rest =>
    have hfd : flatDepth (callBankMaxDepth + 1) = 0 := by
      unfold flatDepth; simp [hmd, hmdP1]
    refine ⟨Or.inr rfl,
      by simp [CallBank.ofSavedFrames, hfd],
      by simp [CallBank.ofSavedFrames, hfd],
      by change (Frame.initRegs 32).size ≤ _; rw [hctl_sz]; omega,
      hrep, hstk,
      fun hlt => by change (callBankMaxDepth + 1).toNat < callBankMaxDepth.toNat at hlt; omega,
      (fun _ h => by cases h),
      fun d hd => by simp [CallBank.ofSavedFrames, hfd] at hd⟩

public theorem CallBank.ofSavedFrames_toStack (stk : List VM.SavedFrame) (retCount : UInt16) :
    (CallBank.ofSavedFrames stk retCount).toStack = stk := by
  have hmd := callBankMaxDepth_toNat
  have hmdP1 := callBankMaxDepth_add1_toNat
  cases stk with
  | nil => simp [CallBank.toStack, CallBank.ofSavedFrames, flatDepth, flatStack]
  | cons s rest =>
    have hfd : flatDepth (callBankMaxDepth + 1) = 0 := by unfold flatDepth; simp [hmd, hmdP1]
    simp [CallBank.toStack, CallBank.ofSavedFrames, hfd, flatStack]

public theorem CallBank.initEmpty_ok (retCount : UInt16) :
    CallBankOk (CallBank.initEmpty retCount) :=
  CallBank.ofSavedFrames_ok [] retCount (fun _ hx => by cases hx)

public theorem CallBank.initEmpty_toStack (retCount : UInt16) :
    (CallBank.initEmpty retCount).toStack = [] :=
  CallBank.ofSavedFrames_toStack [] retCount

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
    · subst h2; rw [Array.getElem_push_eq]; have := USize.le_size; change 0 < USize.size; omega

private theorem execCallOverflowFields_spec (fns : Array FnInfo) (pc : USize)
    (hi : ByteArray) (frames : Array ByteArray) (ctl : ByteArray)
    (overflow : List VM.SavedFrame) (depth : USize) (retCount : UInt16)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size)
    (hbank : CallBankOk ⟨frames, ctl, overflow, depth, retCount⟩)
    (hnot : ¬ depth < callBankMaxDepth)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    let res := CallBank.execCallOverflowFields fns pc hi frames ctl overflow depth retCount
      fnIdx argBase retBase hhi hfn harg har
    let callee := fns[fnIdx.toNat]'hfn
    res.1 = callee.entry.toUSize ∧
    CallBankOk res.2.2 ∧
    res.2.2.retCount = callee.retCount ∧
    res.2.2.toStack = ⟨pc + 1, hi, retBase, retCount⟩ ::
      CallBank.toStack ⟨frames, ctl, overflow, depth, retCount⟩ ∧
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
      depth, (fns.uget fnIdx.toUSize hfn_u).retCount⟩ := by
    refine ⟨hbank_d, hbank_f, hbank_c, hbank_cmax, hbank_fsz, fun sf hsf => ?_,
      fun hlt => False.elim (hnot (USize.lt_iff_toNat_lt.mpr hlt)),
      (fun _ h => by cases h), hbank.2.2.2.2.2.2.2.2⟩
    rcases List.mem_cons.mp hsf with rfl | hmem
    · exact hhi
    · exact hbank_ov sf hmem
  have hts : CallBank.toStack ⟨frames, ctl, ⟨pc + 1, hi, retBase, retCount⟩ :: overflow,
      depth, (fns.uget fnIdx.toUSize hfn_u).retCount⟩ =
      ⟨pc + 1, hi, retBase, retCount⟩ ::
        CallBank.toStack ⟨frames, ctl, overflow, depth, retCount⟩ := rfl
  refine ⟨by rw [hcal_eq], hok', by rw [hcal_eq], hts, ?_⟩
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

/-- Complete specification of `CallBank.execCall`: preserves `CallBankOk`, pushes
`⟨pc + 1, hi, retBase, bank.retCount⟩` onto `bank.toStack`, and returns a callee frame buffer
copied from `hi[argBase .. argBase + arity)` into a recycled buffer of size `≥ numSlots * 8`. -/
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
  rcases bank with ⟨frames, ctl, overflow, depth, retCount⟩
  have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
  have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have hmdP1 := callBankMaxDepth_add1_toNat
  have hcal_eq : fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn) =
      fns[fnIdx.toNat]'hfn := by
    simp only [Array.uget, UInt32.toNat_toUSize]
  unfold CallBank.execCall
  dsimp only
  by_cases hd_ltU : depth < callBankMaxDepth
  · simp only [hd_ltU, ↓reduceDIte]
    have hd_lt : depth.toNat < callBankMaxDepth.toNat := USize.lt_iff_toNat_lt.mp hd_ltU
    have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 hd_lt
    subst hov_nil
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [Nat.le_of_lt hd_lt, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
    have hd1_nat : (depth + 1).toNat = depth.toNat + 1 := callBank_usize_add1 hd_lt
    have hfd1 : flatDepth (depth + 1) = (depth + 1).toNat := by
      unfold flatDepth; simp only [show (depth + 1).toNat ≤ callBankMaxDepth.toNat by omega,
        ↓reduceIte]
    let frames0 := growFrames frames (depth + 1)
    have hd1_lt : (depth + 1).toNat < frames0.size := by
      unfold frames0 growFrames growFramesSlow
      split
      · next h =>
        have hmod : frames.usize.toNat = frames.size % USize.size := by simp [Array.usize]
        have h' : (depth + 1).toNat < frames.usize.toNat := USize.lt_iff_toNat_lt.mp h
        exact Nat.lt_of_lt_of_le (hmod ▸ h') (Nat.mod_le _ _)
      · rw [Array.size_push]; omega
    have hd0_lt : depth.toNat < frames0.size := by omega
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
      hd_lt hctl_ge hctl_le
    have hfn_u : fnIdx.toUSize.toNat < fns.size := by rw [UInt32.toNat_toUSize]; exact hfn
    have hf1_elem : ∀ i (hi' : i < frames1.size), frames1[i].size < USize.size :=
      array_uset_elem_lt frames0 (depth + 1) hi hd1_lt hhi hf0_sz
    have hok' : CallBankOk ⟨frames2, ctl1, [], depth + 1,
        (fns.uget fnIdx.toUSize hfn_u).retCount⟩ := by
      refine ⟨Or.inl (by change (depth + 1).toNat ≤ callBankMaxDepth.toNat; omega), ?_, ?_, ?_, ?_,
        (fun _ hx => by cases hx), (fun _ => rfl), (fun heq => by
          have := congrArg USize.toNat heq
          change (depth + 1).toNat = (callBankMaxDepth + 1).toNat at this; omega), ?_⟩
      · change flatDepth (depth + 1) < frames2.size
        dsimp only [frames2]; rw [hfd1, Array.size_swap, hf1_sz]; exact hd1_lt
      · change flatDepth (depth + 1) * 16 ≤ ctl1.size
        rw [hfd1, writeCtl_size, hd1_nat]; exact hctl_ge
      · change ctl1.size ≤ callBankMaxDepth.toNat * 16
        rw [writeCtl_size]; exact hctl_le
      · exact array_swap_elem_lt frames1 depth.toNat (depth + 1).toNat hd0_lt1 hd1_lt1 hf1_elem
      · intro d hd_d
        change d < flatDepth (depth + 1) at hd_d
        rw [hfd1, hd1_nat] at hd_d
        change (readCtlSlotD ctl1 (2 * d)).toNat % 8 = 0
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd_d) with hlt_d | heq_d
        · rw [writeCtl_readSlot_old ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
            hd_lt hctl_ge hctl_le (by omega)]
          rw [growCtl_readSlot_old hd_lt hbank_cmax (by omega) (by omega)]
          exact hbank.2.2.2.2.2.2.2.2 d (by rw [hfd]; exact hlt_d)
        · subst heq_d
          rw [writeCtl_readSlot0_eq, UInt64.toNat_shiftLeft]
          have hm3 : (3 : UInt64).toNat % 64 = 3 := by decide
          rw [hm3, Nat.shiftLeft_eq]
          have hpow : (2 : Nat) ^ 3 = 8 := by decide
          rw [hpow, USize.toNat_toUInt64, Nat.mod_eq_of_lt (by omega : (pc + 1).toNat * 8 < 2 ^ 64)]
          omega
    have hts : (CallBank.toStack ⟨frames2, ctl1, [], depth + 1,
        (fns.uget fnIdx.toUSize hfn_u).retCount⟩) =
        ⟨pc + 1, hi, retBase, retCount⟩ ::
          CallBank.toStack ⟨frames, ctl, [], depth, retCount⟩ := by
      simp only [CallBank.toStack, List.nil_append, hfd, hfd1, hd1_nat, flatStack]
      congr 1
      · congr 1
        · rw [writeCtl_readPcD_eq ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
            hd_lt hctl_ge hctl_le]
          exact usize_shl3_shr3 hpc
        · dsimp only [frames2]
          rw [array_swap_getD_left frames1 depth.toNat (depth + 1).toNat ByteArray.empty
            hd0_lt1 hd1_lt1]
          exact array_uset_getD_eq frames0 (depth + 1) hi ByteArray.empty hd1_lt
        · exact writeCtl_readRetBaseD_eq ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
            hd_lt hctl_ge hctl_le
        · exact writeCtl_readRetCountD_eq ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
            hd_lt hctl_ge hctl_le
      · apply flatStack_congr depth.toNat
        · intro k hk
          dsimp only [frames2]
          rw [array_swap_getD_ne frames1 depth.toNat (depth + 1).toNat ByteArray.empty
            hd0_lt1 hd1_lt1 (by omega) (by omega)]
          rw [array_uset_getD_ne frames0 (depth + 1) hi ByteArray.empty hd1_lt (by omega)]
          exact growFrames_getD_old frames (depth + 1) (by omega)
        · intro s hs
          rw [writeCtl_readSlot_old ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
            hd_lt hctl_ge hctl_le hs]
          exact growCtl_readSlot_old hd_lt hbank_cmax (by omega) (by omega)
    refine ⟨by rw [hcal_eq], hok', by rw [hcal_eq], hts, ?_⟩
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
    exact execCallOverflowFields_spec fns pc hi frames ctl overflow depth retCount
      fnIdx argBase retBase hhi hbank hd_ltU hfn harg har

/-- Specification of `CallBank.execRet` when `bank.toStack = []` (top-level halt). -/
public theorem CallBank.execRet_nil (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (hnil : bank.toStack = []) :
    CallBank.execRet hi mem bank resBase hhi hbank hres hstk =
      .done (Frame.readSlice hi resBase bank.retCount hres hhi) mem := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount⟩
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
  unfold CallBank.execRet
  simp only [hnot, ↓reduceDIte, beq_self_eq_true]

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
  rcases bank with ⟨frames, ctl, overflow, depth, retCount⟩
  have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
  have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
  have hbank_ov : ∀ sf ∈ overflow, sf.hi.size < USize.size := hbank.2.2.2.2.2.1
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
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
    have hd_pos : 0 < depth.toNat := hfp.1
    have hd_lt_max : depth.toNat < callBankMaxDepth.toNat := hfp.2.1
    have hd1_nat : (depth - 1).toNat = depth.toNat - 1 := hfp.2.2
    have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 hd_lt_max
    subst hov_nil
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [Nat.le_of_lt hd_lt_max, ↓reduceIte]
    have hfd1 : flatDepth (depth - 1) = (depth - 1).toNat := by
      unfold flatDepth; simp only [show (depth - 1).toNat ≤ callBankMaxDepth.toNat by omega,
        ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
    have hd_eq : depth.toNat = (depth - 1).toNat + 1 := by omega
    have hd1_lt_max : (depth - 1).toNat < callBankMaxDepth.toNat := by omega
    have hd1_lt : (depth - 1).toNat < frames.size := by omega
    have hctl_ge : ((depth - 1).toNat + 1) * 16 ≤ ctl.size := by omega
    simp only [CallBank.toStack, List.nil_append, hfd, hd_eq, flatStack, List.cons.injEq] at hcons
    rcases hcons with ⟨hs_eq, hr_eq⟩
    let callerHi0 := frames.uget (depth - 1) hd1_lt
    let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
    let frames1 := frames.uset (depth - 1) parked hd1_lt
    have hf1_sz : frames1.size = frames.size := Array.size_uset ..
    have hd0_lt1 : depth.toNat < frames1.size := hf1_sz.symm ▸ hbank_f
    have hd1_lt1 : (depth - 1).toNat < frames1.size := hf1_sz.symm ▸ hd1_lt
    let frames2 := frames1.swap depth.toNat (depth - 1).toNat hd0_lt1 hd1_lt1
    let bank' : CallBank :=
      ⟨frames2, ctl, [], depth - 1,
        readCtlRetCount ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax⟩
    have hpc_eq := readCtlPcD_eq hd1_lt_max hctl_ge hbank_cmax
    have hrb_eq := readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax
    have hrc_eq := readCtlRetCountD_eq hd1_lt_max hctl_ge hbank_cmax
    have hhi_eq : frames.getD (depth - 1).toNat ByteArray.empty = callerHi0 := by
      simp [callerHi0, Array.getD, Array.uget, hd1_lt]
    refine ⟨bank', ?_, ?_, ?_, ?_⟩
    · unfold CallBank.execRet
      dsimp only
      simp only [hd1, ↓reduceDIte]
      rw [Frame.copyRetFast_eq]
      have hs_pc : readCtlPc ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax = s.pc := by
        rw [← hs_eq]; exact hpc_eq.symm
      have hs_hi : callerHi0 = s.hi := by rw [← hs_eq]; exact hhi_eq.symm
      have hs_rb : unpackRetBase (readCtlRetMeta ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax) =
          s.retBase := by
        rw [← hs_eq]; exact hrb_eq.symm
      rw [hs_pc, hcopy _ _ _ _ hs_hi hs_rb _ _ _ _]
      rfl
    · have hpark_lt : parked.size < USize.size := by
        dsimp only [parked]; split
        · exact hhi
        · change 0 < USize.size; omega
      have hf1_elem : ∀ i (hi' : i < frames1.size), frames1[i].size < USize.size :=
        array_uset_elem_lt frames (depth - 1) parked hd1_lt hpark_lt hbank_fsz
      refine ⟨Or.inl (by change (depth - 1).toNat ≤ callBankMaxDepth.toNat; omega), ?_,
        by change flatDepth (depth - 1) * 16 ≤ ctl.size; rw [hfd1]; omega, hbank_cmax,
        array_swap_elem_lt frames1 depth.toNat (depth - 1).toNat hd0_lt1 hd1_lt1 hf1_elem,
        (fun _ hx => by cases hx), (fun _ => rfl), (fun heq => by
          have := congrArg USize.toNat heq
          change (depth - 1).toNat = (callBankMaxDepth + 1).toNat at this; omega),
        fun d hd_d => hbank.2.2.2.2.2.2.2.2 d (by
          change d < flatDepth (depth - 1) at hd_d; rw [hfd1] at hd_d; rw [hfd]; omega)⟩
      · change flatDepth (depth - 1) < frames2.size
        dsimp only [frames2]; rw [hfd1, Array.size_swap, hf1_sz]; exact hd1_lt
    · rw [← hs_eq]; exact hrc_eq.symm
    · rw [← hr_eq]
      simp only [CallBank.toStack, bank', List.nil_append, hfd1]
      apply flatStack_congr (depth - 1).toNat
      · intro k hk
        dsimp only [frames2]
        rw [array_swap_getD_ne frames1 depth.toNat (depth - 1).toNat ByteArray.empty
          hd0_lt1 hd1_lt1 (by omega) (by omega)]
        exact array_uset_getD_ne frames (depth - 1) parked ByteArray.empty hd1_lt (by omega)
      · intro _ _; rfl
  · have hneq0 : (depth == 0) = false := by
      cases hz : (depth == 0) with
      | false => rfl
      | true =>
        have hd0 : depth = 0 := beq_iff_eq.mp hz
        subst hd0
        have hov_nil : overflow = [] :=
          hbank.2.2.2.2.2.2.1 (by change 0 < callBankMaxDepth.toNat; omega)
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
            have hne : depth ≠ callBankMaxDepth := bne_iff_ne.mp hc
            rcases hmaxD with heq | heq
            · exact False.elim (hne heq)
            · subst heq; unfold flatDepth; simp [hmd, hmdP1]
          · rfl
      refine ⟨⟨frames, ctl, restOv, depth', saved.retCount⟩, ?_, ?_, rfl, ?_⟩
      · unfold CallBank.execRet
        simp only [hd1, hneq0, Bool.false_eq_true, ↓reduceDIte]
        unfold CallBank.execRetAtMaxDepth
        dsimp only
        rw [Frame.copyRetFast_eq]
        cases restOv <;> rfl
      · refine ⟨?_, hfd_eq.symm ▸ hbank.2.1, hfd_eq.symm ▸ hbank.2.2.1, hbank_cmax, hbank_fsz,
          fun sf hsf => hbank_ov sf (List.mem_cons_of_mem saved hsf), ?_, ?_,
          hfd_eq.symm ▸ hbank.2.2.2.2.2.2.2.2⟩
        · cases restOv with
          | cons _ _ => exact hbank.1
          | nil =>
            dsimp only [depth']
            split
            · exact Or.inl (by change 0 ≤ callBankMaxDepth.toNat; omega)
            · exact hbank.1
        · intro hlt
          cases restOv with
          | nil => rfl
          | cons _ _ =>
            change depth.toNat < callBankMaxDepth.toNat at hlt
            rcases hmaxD with heq | heq <;> (subst heq; omega)
        · intro heq'
          cases restOv with
          | cons _ _ => intro h; cases h
          | nil =>
            dsimp only [depth'] at heq'
            split at heq'
            · have := congrArg USize.toNat heq'
              change 0 = (callBankMaxDepth + 1).toNat at this; omega
            · next hnc =>
              have heq_max : depth = callBankMaxDepth := by
                cases h : (depth == callBankMaxDepth) with
                | true => exact beq_iff_eq.mp h
                | false => exact False.elim (hnc (by simp [bne, h]))
              rw [heq_max] at heq'
              have := congrArg USize.toNat heq'; omega
      · simp only [CallBank.toStack, hfd_eq]
    | nil =>
      have hd_eq_max : depth = callBankMaxDepth := by
        rcases hmaxD with heq | heq
        · exact heq
        · exact False.elim (hbank.2.2.2.2.2.2.2.1 heq rfl)
      have hd_nat : depth.toNat = callBankMaxDepth.toNat := by rw [hd_eq_max]
      have hfd : flatDepth depth = depth.toNat := by
        unfold flatDepth; simp only [hd_nat, Nat.le_refl, ↓reduceIte]
      have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
      have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
      have hpos : (0 : USize) < depth := USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero]; omega)
      have hd1_nat : (depth - 1).toNat = depth.toNat - 1 := callBank_usize_sub1 hpos
      have hfd1 : flatDepth (depth - 1) = (depth - 1).toNat := by
        unfold flatDepth; simp only [show (depth - 1).toNat ≤ callBankMaxDepth.toNat by omega,
          ↓reduceIte]
      have hd_eq : depth.toNat = (depth - 1).toNat + 1 := by omega
      have hd1_lt_max : (depth - 1).toNat < callBankMaxDepth.toNat := by omega
      have hd1_lt : (depth - 1).toNat < frames.size := by omega
      have hctl_ge : ((depth - 1).toNat + 1) * 16 ≤ ctl.size := by omega
      simp only [CallBank.toStack, List.nil_append, hfd, hd_eq, flatStack, List.cons.injEq] at hcons
      rcases hcons with ⟨hs_eq, hr_eq⟩
      let callerHi0 := frames.uget (depth - 1) hd1_lt
      let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
      let frames1 := frames.uset (depth - 1) parked hd1_lt
      have hf1_sz : frames1.size = frames.size := Array.size_uset ..
      have hd0_lt1 : depth.toNat < frames1.size := hf1_sz.symm ▸ hbank_f
      have hd1_lt1 : (depth - 1).toNat < frames1.size := hf1_sz.symm ▸ hd1_lt
      let frames2 := frames1.swap depth.toNat (depth - 1).toNat hd0_lt1 hd1_lt1
      let bank' : CallBank :=
        ⟨frames2, ctl, [], depth - 1,
          readCtlRetCount ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax⟩
      have hpc_eq := readCtlPcD_eq hd1_lt_max hctl_ge hbank_cmax
      have hrb_eq := readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax
      have hrc_eq := readCtlRetCountD_eq hd1_lt_max hctl_ge hbank_cmax
      have hhi_eq : frames.getD (depth - 1).toNat ByteArray.empty = callerHi0 := by
        simp [callerHi0, Array.getD, Array.uget, hd1_lt]
      refine ⟨bank', ?_, ?_, ?_, ?_⟩
      · unfold CallBank.execRet
        simp only [hd1, hneq0, Bool.false_eq_true, ↓reduceDIte]
        unfold CallBank.execRetAtMaxDepth
        dsimp only
        rw [Frame.copyRetFast_eq]
        have hs_pc : readCtlPc ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax = s.pc := by
          rw [← hs_eq]; exact hpc_eq.symm
        have hs_hi : callerHi0 = s.hi := by rw [← hs_eq]; exact hhi_eq.symm
        have hs_rb : unpackRetBase (readCtlRetMeta ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax) =
            s.retBase := by
          rw [← hs_eq]; exact hrb_eq.symm
        rw [hs_pc, hcopy _ _ _ _ hs_hi hs_rb _ _ _ _]
        rfl
      · have hpark_lt : parked.size < USize.size := by
          dsimp only [parked]; split
          · exact hhi
          · change 0 < USize.size; omega
        have hf1_elem : ∀ i (hi' : i < frames1.size), frames1[i].size < USize.size :=
          array_uset_elem_lt frames (depth - 1) parked hd1_lt hpark_lt hbank_fsz
        refine ⟨Or.inl (by change (depth - 1).toNat ≤ callBankMaxDepth.toNat; omega), ?_,
          by change flatDepth (depth - 1) * 16 ≤ ctl.size; rw [hfd1]; omega, hbank_cmax,
          array_swap_elem_lt frames1 depth.toNat (depth - 1).toNat hd0_lt1 hd1_lt1 hf1_elem,
          (fun _ hx => by cases hx), (fun _ => rfl), (fun heq => by
            have := congrArg USize.toNat heq
            change (depth - 1).toNat = (callBankMaxDepth + 1).toNat at this; omega),
          fun d hd_d => hbank.2.2.2.2.2.2.2.2 d (by
            change d < flatDepth (depth - 1) at hd_d; rw [hfd1] at hd_d; rw [hfd]; omega)⟩
        · change flatDepth (depth - 1) < frames2.size
          dsimp only [frames2]; rw [hfd1, Array.size_swap, hf1_sz]; exact hd1_lt
      · rw [← hs_eq]; exact hrc_eq.symm
      · rw [← hr_eq]
        simp only [CallBank.toStack, bank', List.nil_append, hfd1]
        apply flatStack_congr (depth - 1).toNat
        · intro k hk
          dsimp only [frames2]
          rw [array_swap_getD_ne frames1 depth.toNat (depth - 1).toNat ByteArray.empty
            hd0_lt1 hd1_lt1 (by omega) (by omega)]
          exact array_uset_getD_ne frames (depth - 1) parked ByteArray.empty hd1_lt (by omega)
        · intro _ _; rfl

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
  cases ins <;> dsimp only [VM.stepSafeAux]
  case call | callTable | ret => simp [isCallOrRet] at hcr
  case trap => exact False.elim h1
  case umulw dlo dhi a b n m =>
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]; exact ⟨_, _, _, rfl, rfl⟩
    · by_cases h32 : n ≤ 32
      · simp only [h64, h32, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, _, rfl, rfl⟩
      · simp only [h64, h32, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, _, rfl, rfl⟩
  case ashr | rotl | rotr | rotlI | rotrI | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    unfold VM.stepCold; exact ⟨_, _, _, rfl, rfl⟩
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

end LeanQbe.T.FastInterp
