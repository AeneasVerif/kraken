/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CallBank

/-!
# Structural & Clean-Mode Soundness Lemmas for `CallBank`
(`LeanQbe.T.FastInterp.CallBankLemmas`)

Proves:
* Control-word packing round-trips (`unpackRetBase_packRetMeta`, `unpackRetCount_packRetMeta`,
  `usize_toUInt64_toUSize`) and `writeCtl` / `growCtl` / `flatStack` invariants.
* Abstract call/return specifications (`CallBank.execCall_spec`, `CallBank.execRet_nil`,
  `CallBank.execRet_cons`).
* Non-call/ret step irrelevance (`stepSafeAux_nonCallRet_next`) and load/store address congruence.
* Clean-mode (`dirtyOk = false`) `BytePrefix` lockstep simulation (`BankPrefixRel`,
  `stepBank_preserves_prefix`, `safeHaltsIn_stk_lt_usize`, `BankHalts.of_safeHalts_prefix`).

Dirty-frame liveness-gated simulation (`ProgLiveGate`, `LiveStateRel`, `PackStateRel`) lives in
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
  congr 1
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

public theorem writeCtl_readPcD_eq (ctl : ByteArray) (d : USize)
    (pc : USize) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlPcD (writeCtl ctl d pc retBase retCount hd hctl hmax) d.toNat = pc := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pc retBase retCount hd hctl hmax
  unfold readCtlPcD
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
  have hok0 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
      (UInt16.ofNat (2 * d.toNat)) := by
    rw [← hs0]; unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot0_ok hd hctl
  have hok1_1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  have hstep1 := set_get_other_gen
    (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
    (d * 2 + 1).toUInt16 (UInt16.ofNat (2 * d.toNat)) (packRetMeta retBase retCount) hne
    hok1_1 hok0 hsz1
    (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hok0)
    (by rw [Frame.set_size]; exact hsz1)
  have hstep2 := set_get_same_gen ctl (d * 2).toUInt16 (UInt16.ofNat (2 * d.toNat))
    pc.toUInt64 hs0 (ctl_slot0_ok hd hctl) hsz hok0 hsz1
  change (Frame.get _ _ _ _).toUSize = pc
  rw [hstep1, hstep2]
  exact usize_toUInt64_toUSize pc

public theorem writeCtl_readRetBaseD_eq (ctl : ByteArray) (d : USize)
    (pc : USize) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlRetBaseD (writeCtl ctl d pc retBase retCount hd hctl hmax) d.toNat = retBase := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pc retBase retCount hd hctl hmax
  unfold readCtlRetBaseD
  rw [readCtlSlotD_eq_slotGet (by omega) (by rw [hwsz]; omega) (hwsz ▸ hsz)]
  have hs1 : (d * 2 + 1).toUInt16 = UInt16.ofNat (2 * d.toNat + 1) := by
    apply UInt16.toNat.inj
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold writeCtl
  dsimp only
  have hok1_1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  have hstep := set_get_same_gen
    (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
    (d * 2 + 1).toUInt16 (UInt16.ofNat (2 * d.toNat + 1)) (packRetMeta retBase retCount) hs1
    hok1_1 hsz1
    (by rw [← hs1]; unfold Frame.SlotOk; rw [Frame.set_size]; exact hok1_1)
    (by rw [Frame.set_size]; exact hsz1)
  change unpackRetBase (Frame.get _ _ _ _) = retBase
  rw [hstep]
  exact unpackRetBase_packRetMeta retBase retCount

public theorem writeCtl_readRetCountD_eq (ctl : ByteArray) (d : USize)
    (pc : USize) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlRetCountD (writeCtl ctl d pc retBase retCount hd hctl hmax) d.toNat = retCount := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pc retBase retCount hd hctl hmax
  unfold readCtlRetCountD
  rw [readCtlSlotD_eq_slotGet (by omega) (by rw [hwsz]; omega) (hwsz ▸ hsz)]
  have hs1 : (d * 2 + 1).toUInt16 = UInt16.ofNat (2 * d.toNat + 1) := by
    apply UInt16.toNat.inj
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold writeCtl
  dsimp only
  have hok1_1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  have hstep := set_get_same_gen
    (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
    (d * 2 + 1).toUInt16 (UInt16.ofNat (2 * d.toNat + 1)) (packRetMeta retBase retCount) hs1
    hok1_1 hsz1
    (by rw [← hs1]; unfold Frame.SlotOk; rw [Frame.set_size]; exact hok1_1)
    (by rw [Frame.set_size]; exact hsz1)
  change unpackRetCount (Frame.get _ _ _ _) = retCount
  rw [hstep]
  exact unpackRetCount_packRetMeta retBase retCount

public theorem writeCtl_readSlot_old (ctl : ByteArray) (d : USize)
    (pc : USize) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    {s : Nat} (hs : s < 2 * d.toNat) :
    readCtlSlotD (writeCtl ctl d pc retBase retCount hd hctl hmax) s = readCtlSlotD ctl s := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hwsz := writeCtl_size ctl d pc retBase retCount hd hctl hmax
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
      (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
      (UInt16.ofNat s) := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact hoks
  have hok1_1 : Frame.SlotOk (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
      (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [Frame.set_size]; exact ctl_slot1_ok hd hctl
  have hsz1 : (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz).size <
      USize.size := by rw [Frame.set_size]; exact hsz
  unfold writeCtl
  dsimp only
  have hstep1 := set_get_other_gen
    (Frame.set ctl (d * 2).toUInt16 pc.toUInt64 (ctl_slot0_ok hd hctl) hsz)
    (d * 2 + 1).toUInt16 (UInt16.ofNat s) (packRetMeta retBase retCount) hne1
    hok1_1 hoks1 hsz1
    (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hoks1)
    (by rw [Frame.set_size]; exact hsz1)
  have hstep2 := set_get_other_gen ctl (d * 2).toUInt16 (UInt16.ofNat s) pc.toUInt64 hne0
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
    (dirtyOk : Bool) (hstk : ∀ sf ∈ stk, sf.hi.size < USize.size) :
    CallBankOk (CallBank.ofSavedFrames stk retCount dirtyOk) := by
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have hctl_sz : (Frame.initRegs 32).size = 256 := Frame.initRegs_size 32
  refine ⟨by change 0 ≤ callBankMaxDepth.toNat; omega,
    by change 0 < (Array.replicate 16 ByteArray.empty).size; simp,
    by change 0 * 16 ≤ _; omega,
    by change (Frame.initRegs 32).size ≤ _; rw [hctl_sz]; omega,
    fun i hi => ?_, hstk⟩
  have hi' : i < (Array.replicate 16 ByteArray.empty).size := hi
  have heq : (Array.replicate 16 ByteArray.empty)[i]'hi' = ByteArray.empty :=
    Array.getElem_replicate ..
  change ((Array.replicate 16 ByteArray.empty)[i]'hi').size < USize.size
  rw [heq]; change 0 < USize.size; omega

public theorem CallBank.ofSavedFrames_toStack (stk : List VM.SavedFrame) (retCount : UInt16)
    (dirtyOk : Bool) :
    (CallBank.ofSavedFrames stk retCount dirtyOk).toStack = stk := by
  simp [CallBank.toStack, CallBank.ofSavedFrames, flatStack]

public theorem CallBank.initEmpty_ok (retCount : UInt16) (dirtyOk : Bool) :
    CallBankOk (CallBank.initEmpty retCount dirtyOk) :=
  CallBank.ofSavedFrames_ok [] retCount dirtyOk (fun _ hx => by cases hx)

public theorem CallBank.initEmpty_toStack (retCount : UInt16) (dirtyOk : Bool) :
    (CallBank.initEmpty retCount dirtyOk).toStack = [] :=
  CallBank.ofSavedFrames_toStack [] retCount dirtyOk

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
    (overflow : List VM.SavedFrame) (depth : USize) (retCount : UInt16) (dirtyOk : Bool)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size)
    (hbank : CallBankOk ⟨frames, ctl, overflow, depth, retCount, dirtyOk⟩)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    let res := CallBank.execCallOverflowFields fns pc hi frames ctl overflow depth retCount dirtyOk
      fnIdx argBase retBase hhi hfn harg har
    let callee := fns[fnIdx.toNat]'hfn
    res.1 = callee.entry.toUSize ∧
    CallBankOk res.2.2 ∧
    res.2.2.dirtyOk = dirtyOk ∧
    res.2.2.retCount = callee.retCount ∧
    res.2.2.toStack = ⟨pc + 1, hi, retBase, retCount⟩ ::
      CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, dirtyOk⟩ ∧
    ∃ (callee0 : ByteArray) (hcal_ge : callee.numSlots.toNat * 8 ≤ callee0.size)
      (hcal_lt : callee0.size < USize.size),
      (dirtyOk = false → Frame.BytePrefix (Frame.initRegs callee.numSlots) callee0) ∧
      res.2.1 = Frame.copySlice hi argBase callee0 0 callee.arity harg
        (VM.callee_slice_ok_of_size callee0 callee hcal_ge har) hhi hcal_lt := by
  have hbank_d : depth.toNat ≤ callBankMaxDepth.toNat := hbank.1
  have hbank_f : depth.toNat < frames.size := hbank.2.1
  have hbank_c : depth.toNat * 16 ≤ ctl.size := hbank.2.2.1
  have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
  have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
  have hbank_ov : ∀ sf ∈ overflow, sf.hi.size < USize.size := hbank.2.2.2.2.2
  have hcal_eq : fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn) =
      fns[fnIdx.toNat]'hfn := by
    simp only [Array.uget, UInt32.toNat_toUSize]
  have hfn_u : fnIdx.toUSize.toNat < fns.size := by rw [UInt32.toNat_toUSize]; exact hfn
  unfold CallBank.execCallOverflowFields
  dsimp only
  have hok' : CallBankOk ⟨frames, ctl, ⟨pc + 1, hi, retBase, retCount⟩ :: overflow,
      depth, (fns.uget fnIdx.toUSize hfn_u).retCount, dirtyOk⟩ := by
    refine ⟨hbank_d, hbank_f, hbank_c, hbank_cmax, hbank_fsz, fun sf hsf => ?_⟩
    rcases List.mem_cons.mp hsf with rfl | hmem
    · exact hhi
    · exact hbank_ov sf hmem
  have hts : CallBank.toStack ⟨frames, ctl, ⟨pc + 1, hi, retBase, retCount⟩ :: overflow,
      depth, (fns.uget fnIdx.toUSize hfn_u).retCount, dirtyOk⟩ =
      ⟨pc + 1, hi, retBase, retCount⟩ ::
        CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, dirtyOk⟩ := rfl
  refine ⟨by rw [hcal_eq], hok', rfl, by rw [hcal_eq], hts, ?_⟩
  refine ⟨Frame.initRegs (fns[fnIdx.toNat]'hfn).numSlots,
    Nat.le_of_eq (Frame.initRegs_size _).symm,
    Frame.initRegs_lt_usize _,
    fun _ => Frame.BytePrefix.refl (Frame.initRegs_lt_usize _), ?_⟩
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

/-- Complete specification of `CallBank.execCall`: preserves `CallBankOk`, `dirtyOk`, pushes
`⟨pc + 1, hi, retBase, bank.retCount⟩` onto `bank.toStack`, and returns a callee frame buffer
copied from `hi[argBase .. argBase + arity)` (with `Frame.BytePrefix` to `Frame.initRegs` when
`dirtyOk = false`, and arbitrary `≥ numSlots * 8` recycled buffer when `dirtyOk = true`). -/
public theorem CallBank.execCall_spec (fns : Array FnInfo) (pc : USize)
    (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    let res := CallBank.execCall fns pc hi bank fnIdx argBase retBase hhi hbank hfn harg har
    let callee := fns[fnIdx.toNat]'hfn
    res.1 = callee.entry.toUSize ∧
    CallBankOk res.2.2 ∧
    res.2.2.dirtyOk = bank.dirtyOk ∧
    res.2.2.retCount = callee.retCount ∧
    res.2.2.toStack = ⟨pc + 1, hi, retBase, bank.retCount⟩ :: bank.toStack ∧
    ∃ (callee0 : ByteArray) (hcal_ge : callee.numSlots.toNat * 8 ≤ callee0.size)
      (hcal_lt : callee0.size < USize.size),
      (bank.dirtyOk = false → Frame.BytePrefix (Frame.initRegs callee.numSlots) callee0) ∧
      res.2.1 = Frame.copySlice hi argBase callee0 0 callee.arity harg
        (VM.callee_slice_ok_of_size callee0 callee hcal_ge har) hhi hcal_lt := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, dirtyOk⟩
  have hbank_d : depth.toNat ≤ callBankMaxDepth.toNat := hbank.1
  have hbank_f : depth.toNat < frames.size := hbank.2.1
  have hbank_c : depth.toNat * 16 ≤ ctl.size := hbank.2.2.1
  have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
  have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hcal_eq : fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn) =
      fns[fnIdx.toNat]'hfn := by
    simp only [Array.uget, UInt32.toNat_toUSize]
  unfold CallBank.execCall
  cases overflow with
  | cons saved restOv =>
    unfold CallBank.execCallOverflow
    exact execCallOverflowFields_spec fns pc hi frames ctl (saved :: restOv) depth retCount dirtyOk
      fnIdx argBase retBase hhi hbank hfn harg har
  | nil =>
    dsimp only
    by_cases hd_ltU : depth < callBankMaxDepth
    · simp only [hd_ltU, ↓reduceDIte]
      have hd_lt : depth.toNat < callBankMaxDepth.toNat := USize.lt_iff_toNat_lt.mp hd_ltU
      have hd1_nat : (depth + 1).toNat = depth.toNat + 1 := callBank_usize_add1 hd_lt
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
      let sw := uswapAt frames0 (depth + 1) ByteArray.empty hd1_lt
      have hcand_sz : sw.1.size < USize.size := hf0_sz (depth + 1).toNat hd1_lt
      have hsw2_sz : sw.2.size = frames0.size := by
        change (frames0.uset (depth + 1) ByteArray.empty hd1_lt).size = frames0.size
        exact Array.size_uset ..
      let frames2 := sw.2.uset depth hi (hsw2_sz.symm ▸ hd0_lt)
      let ctl0 := growCtl ctl depth
      have hctl_ge := growCtl_size_ge hd_lt hbank_cmax
      have hctl_le := growCtl_size_le hd_lt hbank_cmax
      let ctl1 := writeCtl ctl0 depth (pc + 1) retBase retCount hd_lt hctl_ge hctl_le
      have hfn_u : fnIdx.toUSize.toNat < fns.size := by rw [UInt32.toNat_toUSize]; exact hfn
      have hsw2_elem : ∀ i (hi' : i < sw.2.size), sw.2[i].size < USize.size :=
        array_uset_elem_lt frames0 (depth + 1) ByteArray.empty hd1_lt
          (by change 0 < USize.size; omega) hf0_sz
      have hok' : CallBankOk ⟨frames2, ctl1, [], depth + 1,
          (fns.uget fnIdx.toUSize hfn_u).retCount, dirtyOk⟩ := by
        refine ⟨by change (depth + 1).toNat ≤ callBankMaxDepth.toNat; omega, ?_, ?_, ?_, ?_,
          fun _ hx => by cases hx⟩
        · change (depth + 1).toNat < frames2.size
          dsimp only [frames2]; rw [Array.size_uset, hsw2_sz]; exact hd1_lt
        · change (depth + 1).toNat * 16 ≤ ctl1.size
          rw [writeCtl_size, hd1_nat]; exact hctl_ge
        · change ctl1.size ≤ callBankMaxDepth.toNat * 16
          rw [writeCtl_size]; exact hctl_le
        · exact array_uset_elem_lt sw.2 depth hi (hsw2_sz.symm ▸ hd0_lt) hhi hsw2_elem
      have hts : (CallBank.toStack ⟨frames2, ctl1, [], depth + 1,
          (fns.uget fnIdx.toUSize hfn_u).retCount, dirtyOk⟩) =
          ⟨pc + 1, hi, retBase, retCount⟩ ::
            CallBank.toStack ⟨frames, ctl, [], depth, retCount, dirtyOk⟩ := by
        simp only [CallBank.toStack, List.nil_append, hd1_nat, flatStack]
        congr 1
        · congr 1
          · exact writeCtl_readPcD_eq ctl0 depth (pc + 1) retBase retCount hd_lt hctl_ge hctl_le
          · dsimp only [frames2]; exact array_uset_getD_eq ..
          · exact writeCtl_readRetBaseD_eq ctl0 depth (pc + 1) retBase retCount
              hd_lt hctl_ge hctl_le
          · exact writeCtl_readRetCountD_eq ctl0 depth (pc + 1) retBase retCount
              hd_lt hctl_ge hctl_le
        · apply flatStack_congr depth.toNat
          · intro k hk
            dsimp only [frames2]
            rw [array_uset_getD_ne sw.2 depth hi ByteArray.empty (hsw2_sz.symm ▸ hd0_lt) (by omega)]
            dsimp only [sw, uswapAt]
            rw [array_uset_getD_ne frames0 (depth + 1) ByteArray.empty ByteArray.empty
              hd1_lt (by omega)]
            exact growFrames_getD_old frames (depth + 1) (by omega)
          · intro s hs
            rw [writeCtl_readSlot_old ctl0 depth (pc + 1) retBase retCount hd_lt hctl_ge hctl_le hs]
            have hmd := callBankMaxDepth_toNat
            exact growCtl_readSlot_old hd_lt hbank_cmax (by omega) (by omega)
      refine ⟨by rw [hcal_eq], hok', trivial, by rw [hcal_eq], hts, ?_⟩
      refine ⟨acquireFrame sw.1 (fns[fnIdx.toNat]'hfn).numSlots dirtyOk,
        acquireFrame_size_ge sw.1 _ dirtyOk hcand_sz,
        acquireFrame_size_lt sw.1 _ dirtyOk hcand_sz,
        fun hdir => ?_, ?_⟩
      · subst hdir; exact acquireFrame_clean_prefix sw.1 _ hcand_sz
      · rw [Frame.copyArgsFast_eq]
        have hcongr : ∀ (c1 c2 : FnInfo) (hc : c1 = c2)
            (ha1 : Frame.SliceOk hi argBase c1.arity) (ha2 : Frame.SliceOk hi argBase c2.arity)
            (hs1 : c1.arity.toNat ≤ c1.numSlots.toNat) (hs2 : c2.arity.toNat ≤ c2.numSlots.toNat),
            Frame.copySlice hi argBase (acquireFrame sw.1 c1.numSlots dirtyOk) 0 c1.arity ha1
              (VM.callee_slice_ok_of_size _ c1
                (acquireFrame_size_ge sw.1 c1.numSlots dirtyOk hcand_sz) hs1)
              hhi (acquireFrame_size_lt sw.1 c1.numSlots dirtyOk hcand_sz) =
            Frame.copySlice hi argBase (acquireFrame sw.1 c2.numSlots dirtyOk) 0 c2.arity ha2
              (VM.callee_slice_ok_of_size _ c2
                (acquireFrame_size_ge sw.1 c2.numSlots dirtyOk hcand_sz) hs2)
              hhi (acquireFrame_size_lt sw.1 c2.numSlots dirtyOk hcand_sz) := by
          intro c1 c2 hc ha1 ha2 hs1 hs2; subst hc; rfl
        exact hcongr _ _ hcal_eq (hcal_eq ▸ harg) harg (hcal_eq ▸ har) har
    · simp only [hd_ltU, ↓reduceDIte]
      exact execCallOverflowFields_spec fns pc hi frames ctl [] depth retCount dirtyOk
        fnIdx argBase retBase hhi hbank hfn harg har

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
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, dirtyOk⟩
  cases overflow with
  | cons saved rest =>
    simp [CallBank.toStack] at hnil
  | nil =>
    have hd0 : ¬ (0 : USize) < depth := by
      intro hpos
      have hd_pos : 0 < depth.toNat := USize.lt_iff_toNat_lt.mp hpos
      have hne : depth.toNat = (depth.toNat - 1) + 1 := by omega
      simp only [CallBank.toStack, List.nil_append] at hnil
      rw [hne] at hnil
      cases hnil
    unfold CallBank.execRet
    simp only [hd0, ↓reduceDIte]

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
      bank'.dirtyOk = bank.dirtyOk ∧
      bank'.retCount = s.retCount ∧
      bank'.toStack = rest := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, dirtyOk⟩
  have hbank_d : depth.toNat ≤ callBankMaxDepth.toNat := hbank.1
  have hbank_f : depth.toNat < frames.size := hbank.2.1
  have hbank_c : depth.toNat * 16 ≤ ctl.size := hbank.2.2.1
  have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
  have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
  have hbank_ov : ∀ sf ∈ overflow, sf.hi.size < USize.size := hbank.2.2.2.2.2
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  cases overflow with
  | cons saved restOv =>
    simp only [CallBank.toStack, List.cons_append, List.cons.injEq] at hcons
    rcases hcons with ⟨rfl, rfl⟩
    refine ⟨⟨frames, ctl, restOv, depth, saved.retCount, dirtyOk⟩, ?_, ?_, rfl, rfl, rfl⟩
    · unfold CallBank.execRet CallBank.execRetOverflow; dsimp only; rw [Frame.copyRetFast_eq]
    · exact ⟨hbank_d, hbank_f, hbank_c, hbank_cmax, hbank_fsz,
        fun sf hsf => hbank_ov sf (List.mem_cons_of_mem saved hsf)⟩
  | nil =>
    have hpos : (0 : USize) < depth := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le depth.toNat) with hd0 | hd_pos
      · simp [CallBank.toStack, ← hd0, flatStack] at hcons
      · exact USize.lt_iff_toNat_lt.mpr hd_pos
    have hd1_nat : (depth - 1).toNat = depth.toNat - 1 := callBank_usize_sub1 hpos
    have hd_pos : 0 < depth.toNat := USize.lt_iff_toNat_lt.mp hpos
    have hd_eq : depth.toNat = (depth - 1).toNat + 1 := by omega
    have hd1_lt_max : (depth - 1).toNat < callBankMaxDepth.toNat := by omega
    have hd1_lt : (depth - 1).toNat < frames.size := by omega
    have hctl_ge : ((depth - 1).toNat + 1) * 16 ≤ ctl.size := by omega
    simp only [CallBank.toStack, List.nil_append, hd_eq, flatStack, List.cons.injEq] at hcons
    rcases hcons with ⟨hs_eq, hr_eq⟩
    let sw := uswapAt frames (depth - 1) ByteArray.empty hd1_lt
    have hsw2_sz : sw.2.size = frames.size := by
      change (frames.uset (depth - 1) ByteArray.empty hd1_lt).size = frames.size
      exact Array.size_uset ..
    let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
    let frames2 := sw.2.uset depth parked (hsw2_sz.symm ▸ hbank_f)
    let bank' : CallBank :=
      ⟨frames2, ctl, [], depth - 1,
        readCtlRetCount ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax, dirtyOk⟩
    have hpc_eq := readCtlPcD_eq hd1_lt_max hctl_ge hbank_cmax
    have hrb_eq := readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax
    have hrc_eq := readCtlRetCountD_eq hd1_lt_max hctl_ge hbank_cmax
    have hhi_eq : frames.getD (depth - 1).toNat ByteArray.empty = sw.1 := by
      simp [sw, uswapAt, Array.getD, Array.uget, hd1_lt]
    refine ⟨bank', ?_, ?_, rfl, ?_, ?_⟩
    · unfold CallBank.execRet
      dsimp only
      simp only [hpos, ↓reduceDIte]
      rw [Frame.copyRetFast_eq]
      have hs_pc : readCtlPc ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax = s.pc := by
        rw [← hs_eq]; exact hpc_eq.symm
      have hs_hi : sw.1 = s.hi := by rw [← hs_eq]; exact hhi_eq.symm
      have hs_rb : unpackRetBase (readCtlRetMeta ctl (depth - 1) hd1_lt_max hctl_ge hbank_cmax) =
          s.retBase := by
        rw [← hs_eq]; exact hrb_eq.symm
      have hcopy : ∀ (f1 f2 : ByteArray) (rb1 rb2 : Slot) (hf : f1 = f2) (hr : rb1 = rb2)
          (h1 : Frame.SliceOk f1 rb1 retCount) (h2 : Frame.SliceOk f2 rb2 retCount)
          (hz1 : f1.size < USize.size) (hz2 : f2.size < USize.size),
          Frame.copySlice hi resBase f1 rb1 retCount hres h1 hhi hz1 =
          Frame.copySlice hi resBase f2 rb2 retCount hres h2 hhi hz2 := by
        intro f1 f2 rb1 rb2 hf hr h1 h2 hz1 hz2; subst hf; subst hr; rfl
      rw [hs_pc, hcopy _ _ _ _ hs_hi hs_rb _ _ _ _]
      rfl
    · have hsw2_elem : ∀ i (hi' : i < sw.2.size), sw.2[i].size < USize.size :=
        array_uset_elem_lt frames (depth - 1) ByteArray.empty hd1_lt
          (by change 0 < USize.size; omega) hbank_fsz
      have hpark_lt : parked.size < USize.size := by
        dsimp only [parked]; split
        · exact hhi
        · change 0 < USize.size; omega
      refine ⟨by change (depth - 1).toNat ≤ callBankMaxDepth.toNat; omega, ?_,
        by change (depth - 1).toNat * 16 ≤ ctl.size; omega, hbank_cmax,
        array_uset_elem_lt sw.2 depth parked (hsw2_sz.symm ▸ hbank_f) hpark_lt hsw2_elem,
        fun _ hx => by cases hx⟩
      · change (depth - 1).toNat < frames2.size
        dsimp only [frames2]; rw [Array.size_uset, hsw2_sz]; exact hd1_lt
    · rw [← hs_eq]; exact hrc_eq.symm
    · rw [← hr_eq]
      simp only [CallBank.toStack, bank', List.nil_append]
      apply flatStack_congr (depth - 1).toNat
      · intro k hk
        dsimp only [frames2]
        rw [array_uset_getD_ne sw.2 depth parked ByteArray.empty
          (hsw2_sz.symm ▸ hbank_f) (by omega)]
        dsimp only [sw, uswapAt]
        rw [array_uset_getD_ne frames (depth - 1) ByteArray.empty ByteArray.empty hd1_lt (by omega)]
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
  case call | ret => simp [isCallOrRet] at hcr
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

/-! ## 4. Clean-Mode (`dirtyOk = false`) `BytePrefix` Simulation -/

/-- Elementwise `Frame.BytePrefix` relation on saved call stacks. -/
public inductive BankStackPrefix : List VM.SavedFrame → List VM.SavedFrame → Prop where
  | nil : BankStackPrefix [] []
  | cons {sa sb : VM.SavedFrame} {ra rb : List VM.SavedFrame} :
      sa.pc = sb.pc → Frame.BytePrefix sa.hi sb.hi →
      sa.retBase = sb.retBase → sa.retCount = sb.retCount →
      BankStackPrefix ra rb → BankStackPrefix (sa :: ra) (sb :: rb)

public theorem bankStackPrefix_refl :
    ∀ {stk : List VM.SavedFrame},
      (∀ f ∈ stk, f.hi.size < USize.size) → BankStackPrefix stk stk
  | [], _ => .nil
  | f :: fs, h =>
    .cons rfl (Frame.BytePrefix.refl (h f (by simp))) rfl rfl
      (bankStackPrefix_refl fun x hx => h x (List.mem_cons_of_mem f hx))

/-- Clean-mode (`dirtyOk = false`) simulation relation between `VM.State` (`runSafeSlow`) and
`BankCfg` (`CallBank`). -/
@[expose] public def BankPrefixRel (s : VM.State) (c : BankCfg) : Prop :=
  c.pc = s.pc ∧ Frame.BytePrefix s.hi c.hi ∧ c.mem = s.mem ∧
  BankStackPrefix s.stk c.bank.toStack ∧ c.bank.retCount = s.retCount ∧
  CallBankOk c.bank ∧ c.bank.dirtyOk = false

private theorem bp_get {hiA hiB : ByteArray} (hbp : Frame.BytePrefix hiA hiB)
    (hszA : hiA.size < USize.size) (hszB : hiB.size < USize.size)
    {s : Slot} (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :
    Frame.get hiB s hb hszB = Frame.get hiA s ha hszA :=
  Frame.BytePrefix.get_eq hbp ha hb hszA hszB

private theorem instrSafe_of_bankPrefix {P : Prog} {s : VM.State} {c : BankCfg}
    (hsp : BankPrefixRel s c) (hhiA : s.hi.size < USize.size) (ins : Instr)
    (hins : VM.InstrSafe P s ins) :
    VM.InstrSafe P c.toState ins := by
  rcases s with ⟨pcA, hiA, memA, stkA, rcA⟩
  rcases c with ⟨pcB, hiB, memB, bankB⟩
  rcases hsp with ⟨rfl, hbp, rfl, hstk, hrc, _, _⟩
  dsimp only [BankCfg.toState] at *
  have hhiB : hiB.size < USize.size := hbp.2.1
  have hslot : ∀ sl, Frame.SlotOk hiA sl → Frame.SlotOk hiB sl := fun sl h => hbp.slotOk h
  have hg : ∀ sl (ha : Frame.SlotOk hiA sl) (hb : Frame.SlotOk hiB sl),
      Frame.get hiB sl hb hhiB = Frame.get hiA sl ha hhiA :=
    fun sl ha hb => bp_get hbp hhiA hhiB ha hb
  cases ins <;> dsimp only [VM.InstrSafe] at hins ⊢
  case movI | jnz | jeqI | jneI | jtst | jntst | jsgt8 | jslt8 => exact hslot _ hins
  case negM | notM | addI | subI | mulI | andI | orI | xorI
     | shlI | lshrI | ashrI | rotlI | rotrI | mov | cmpI | zext | sext | trunc
     | clz | ctz | popcnt | bswap | jeq | jne | jult | juge | incjlt =>
    exact ⟨hslot _ hins.1, hslot _ hins.2⟩
  case addM | subM | mulM | and | or | xor | shlM | lshr | ashr | rotl | rotr
     | cmp | udiv0 | sdiv0 =>
    exact ⟨hslot _ hins.1, hslot _ hins.2.1, hslot _ hins.2.2⟩
  case select =>
    exact ⟨hslot _ hins.1, hslot _ hins.2.1, hslot _ hins.2.2.1, hslot _ hins.2.2.2⟩
  case addc | subb =>
    exact ⟨hslot _ hins.1, hslot _ hins.2.1, hslot _ hins.2.2.1, hslot _ hins.2.2.2.1,
      hslot _ hins.2.2.2.2⟩
  case umulw | smulw =>
    exact ⟨hslot _ hins.1, hslot _ hins.2.1, hslot _ hins.2.2.1, hslot _ hins.2.2.2⟩
  case udiv | urem =>
    refine ⟨hslot _ hins.1, hslot _ hins.2.1, hslot _ hins.2.2.1, fun _ hb => ?_⟩
    rw [hg _ hins.2.2.1 hb]; exact hins.2.2.2 hhiA hins.2.2.1
  case sdiv | srem =>
    refine ⟨hslot _ hins.1, hslot _ hins.2.1, hslot _ hins.2.2.1, fun _ ha hb => ?_⟩
    rw [hg _ hins.2.1 ha, hg _ hins.2.2.1 hb]; exact hins.2.2.2 hhiA hins.2.1 hins.2.2.1
  case ld1 | ld2 | ld4 | ld8 | ldBool | ld8d | ld4d | ld1d
     | st1 | st2 | st4 | st8 | st8d | st4d | st1d =>
    refine ⟨hslot _ hins.1, hslot _ hins.2.1, fun _ ha => ?_⟩
    rw [hg _ hins.2.1 ha]; exact hins.2.2 hhiA hins.2.1
  case ld4x | ld1x | ld8x | st4x | st1x | st8x =>
    refine ⟨hslot _ hins.1, hslot _ hins.2.1, hslot _ hins.2.2.1, fun _ hb hi => ?_⟩
    rw [hg _ hins.2.1 hb, hg _ hins.2.2.1 hi]; exact hins.2.2.2 hhiA hins.2.1 hins.2.2.1
  case jvgt | jvge =>
    refine ⟨hslot _ hins.1, hslot _ hins.2.1, fun _ hb hi => ?_⟩
    rw [hg _ hins.1 hb, hg _ hins.2.1 hi]; exact hins.2.2 hhiA hins.1 hins.2.1
  case call =>
    refine ⟨hins.1, fun hfn => ⟨hbp.sliceOk (hins.2 hfn).1, (hins.2 hfn).2⟩⟩
  case ret =>
    rw [hrc]
    refine ⟨hbp.sliceOk hins.1, ?_⟩
    generalize hts : bankB.toStack = tsB at hstk ⊢
    cases hstk with
    | nil => trivial
    | cons _ hsbp hsrb _ _ =>
      refine ⟨hsbp.2.1, hsrb ▸ hsbp.sliceOk hins.2.2⟩

private theorem bp_set2 {hiA hiB : ByteArray} (hbp : Frame.BytePrefix hiA hiB)
    (d0 d1 : Slot) (v0 v1 : UInt64)
    (ha0 : Frame.SlotOk hiA d0) (ha1 : Frame.SlotOk hiA d1)
    (hb0 : Frame.SlotOk hiB d0) (hb1 : Frame.SlotOk hiB d1)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size) :
    let hiA1 := Frame.set hiA d0 v0 ha0 hza
    let hiB1 := Frame.set hiB d0 v0 hb0 hzb
    have ha1' : Frame.SlotOk hiA1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact ha1
    have hb1' : Frame.SlotOk hiB1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact hb1
    Frame.BytePrefix
      (Frame.set hiA1 d1 v1 ha1' (Frame.set_size hiA d0 v0 ha0 hza ▸ hza))
      (Frame.set hiB1 d1 v1 hb1' (Frame.set_size hiB d0 v0 hb0 hzb ▸ hzb)) :=
  (hbp.set_pres v0 ha0 hb0 hza hzb).set_pres v1 _ _ _ _

private theorem stepCold_prefix {P : Prog} (pc : USize) (hiA hiB mem : ByteArray)
    (ctlA ctlB : VM.CallStk) (hmem : mem.size < USize.size)
    (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (ins : Instr)
    (hinsA : VM.InstrSafe P ⟨pc, hiA, mem, ctlA.stk, ctlA.retCount⟩ ins)
    (hinsB : VM.InstrSafe P ⟨pc, hiB, mem, ctlB.stk, ctlB.retCount⟩ ins) :
    match VM.stepCold P pc hiA mem ctlA hmem hhiA ins hinsA,
          VM.stepCold P pc hiB mem ctlB hmem hhiB ins hinsB with
    | .next pcA hiA' memA _, .next pcB hiB' memB _ =>
      pcB = pcA ∧ Frame.BytePrefix hiA' hiB' ∧ memB = memA
    | _, _ => False := by
  have hg (s : Slot) (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :=
    bp_get hbp hhiA hhiB ha hb
  cases ins <;> dsimp only [VM.stepCold]
  case ashr | rotl | rotr | udiv0 | sdiv0 =>
    rw [hg _ hinsA.2.1 hinsB.2.1, hg _ hinsA.2.2 hinsB.2.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case udiv | sdiv | urem | srem =>
    rw [hg _ hinsA.2.1 hinsB.2.1, hg _ hinsA.2.2.1 hinsB.2.2.1]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case rotlI | rotrI | clz | ctz | popcnt | bswap =>
    rw [hg _ hinsA.2 hinsB.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  all_goals exact ⟨rfl, hbp, rfl⟩

public theorem stepSafeAux_nonCallRet_prefix {P : Prog} (pc : USize) (hiA hiB mem : ByteArray)
    (hmem : mem.size < USize.size) (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (ins : Instr) (hcr : isCallOrRet ins = false)
    (hinsA : VM.InstrSafe P ⟨pc, hiA, mem, [], 0⟩ ins)
    (hinsB : VM.InstrSafe P ⟨pc, hiB, mem, [], 0⟩ ins) :
    match VM.stepSafeAux P P.fns rfl pc hiA mem ⟨[], [], 0, 0⟩
            hmem hhiA (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hinsA,
          VM.stepSafeAux P P.fns rfl pc hiB mem ⟨[], [], 0, 0⟩
            hmem hhiB (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hinsB with
    | .next pcA hiA' memA _, .next pcB hiB' memB _ =>
      pcB = pcA ∧ Frame.BytePrefix hiA' hiB' ∧ memB = memA
    | _, _ => False := by
  have hg (s : Slot) (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :=
    bp_get hbp hhiA hhiB ha hb
  cases ins <;> dsimp only [VM.stepSafeAux]
  case call | ret => simp [isCallOrRet] at hcr
  case trap => exact False.elim hinsA
  case ashr | rotl | rotr | rotlI | rotrI | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    exact stepCold_prefix pc hiA hiB mem ⟨[], [], 0, 0⟩ ⟨[], [], 0, 0⟩
      hmem hhiA hhiB hbp _ hinsA hinsB
  case movI => exact ⟨rfl, hbp.set_pres _ hinsA hinsB hhiA hhiB, rfl⟩
  case jmp => exact ⟨rfl, hbp, rfl⟩
  case jnz | jeqI | jneI | jtst | jntst | jsgt8 | jslt8 =>
    rw [hg _ hinsA hinsB]; exact ⟨rfl, hbp, rfl⟩
  case negM | notM | addI | subI | mulI | andI | orI | xorI
     | shlI | lshrI | ashrI | mov | cmpI | zext | sext | trunc =>
    rw [hg _ hinsA.2 hinsB.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case jeq | jne | jult | juge =>
    rw [hg _ hinsA.1 hinsB.1, hg _ hinsA.2 hinsB.2]; exact ⟨rfl, hbp, rfl⟩
  case addM | subM | mulM | and | or | xor | shlM | lshr | cmp =>
    rw [hg _ hinsA.2.1 hinsB.2.1, hg _ hinsA.2.2 hinsB.2.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case select =>
    rw [hg _ hinsA.2.1 hinsB.2.1, hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case addc | subb =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2.1 hinsB.2.2.2.1,
      hg _ hinsA.2.2.2.2 hinsB.2.2.2.2]
    exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB, rfl⟩
  case smulw =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB, rfl⟩
  case umulw d0 d1 a b n m =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
      exact ⟨trivial, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB, trivial⟩
    · by_cases h32 : n ≤ 32
      · simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
        exact ⟨trivial, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB, trivial⟩
      · simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
        exact ⟨trivial, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB, trivial⟩
  case ld1 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ldBool =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1).1 (hinsA.2.2 hhiA hinsA.2.1).1]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld2 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld2_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld4 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld4_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld8 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld8_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld8d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [ld8_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld4x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 2) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 2) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [ld4_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld1x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        Frame.get hiB i hinsB.2.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        Frame.get hiA i hinsA.2.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [ld1_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1)]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld8x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 3) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 3) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [ld8_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld4d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [ld4_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case ld1d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl⟩
  case st1 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st1_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp, rfl⟩
  case st2 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st2_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨trivial, hbp, rfl⟩
  case st4 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st4_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨trivial, hbp, rfl⟩
  case st8 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st8_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨trivial, hbp, rfl⟩
  case st8d v b disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [hg v hinsA.1, st8_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨trivial, hbp, rfl⟩
  case st4x v b i disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 2) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 2) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [hg v hinsA.1, st4_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨trivial, hbp, rfl⟩
  case st1x v b i disp =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        Frame.get hiB i hinsB.2.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        Frame.get hiA i hinsA.2.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [hg v hinsA.1, st1_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1)]
    exact ⟨rfl, hbp, rfl⟩
  case st8x v b i disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 3) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 3) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [hg v hinsA.1, st8_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨trivial, hbp, rfl⟩
  case st4d v b disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [hg v hinsA.1, st4_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨trivial, hbp, rfl⟩
  case st1d v b disp =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [hg v hinsA.1, st1_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp, rfl⟩
  case jvgt b i tgt =>
    have heq : (Frame.get hiB b hinsB.1 hhiB + Frame.get hiB i hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA b hinsA.1 hhiA + Frame.get hiA i hinsA.2.1 hhiA).toUSize := by
      rw [hg b hinsA.1 hinsB.1, hg i hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.1 hinsB.2.1) (hinsA.2.2 hhiA hinsA.1 hinsA.2.1)]
    exact ⟨rfl, hbp, rfl⟩
  case jvge b i tgt =>
    have heq : (Frame.get hiB b hinsB.1 hhiB + Frame.get hiB i hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA b hinsA.1 hhiA + Frame.get hiA i hinsA.2.1 hhiA).toUSize := by
      rw [hg b hinsA.1 hinsB.1, hg i hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.1 hinsB.2.1) (hinsA.2.2 hhiA hinsA.1 hinsA.2.1)]
    exact ⟨rfl, hbp, rfl⟩
  case incjlt i lim tgt =>
    have ha1 : Frame.SlotOk hiA i := hinsA.1
    have ha2 : Frame.SlotOk hiA lim := hinsA.2
    have hb1 : Frame.SlotOk hiB i := hinsB.1
    have hb2 : Frame.SlotOk hiB lim := hinsB.2
    have hvi : Frame.get hiB i hb1 hhiB + 1 = Frame.get hiA i ha1 hhiA + 1 :=
      congrArg (· + 1) (hg i ha1 hb1)
    have hbp' : Frame.BytePrefix
        (Frame.set hiA i (Frame.get hiA i ha1 hhiA + 1) ha1 hhiA)
        (Frame.set hiB i (Frame.get hiB i hb1 hhiB + 1) hb1 hhiB) := by
      rw [hvi]; exact hbp.set_pres _ ha1 hb1 hhiA hhiB
    have hlimA : Frame.SlotOk (Frame.set hiA i (Frame.get hiA i ha1 hhiA + 1) ha1 hhiA) lim := by
      unfold Frame.SlotOk; rw [Frame.set_size]; exact ha2
    have hlimB : Frame.SlotOk (Frame.set hiB i (Frame.get hiB i hb1 hhiB + 1) hb1 hhiB) lim := by
      unfold Frame.SlotOk; rw [Frame.set_size]; exact hb2
    have hvlim := bp_get hbp' (by rw [Frame.set_size]; exact hhiA)
      (by rw [Frame.set_size]; exact hhiB) hlimA hlimB
    have hcond :
        (Frame.get hiB i hb1 hhiB + 1 <
          Frame.get (Frame.set hiB i (Frame.get hiB i hb1 hhiB + 1) hb1 hhiB) lim hlimB
            (by rw [Frame.set_size]; exact hhiB)) ↔
        (Frame.get hiA i ha1 hhiA + 1 <
          Frame.get (Frame.set hiA i (Frame.get hiA i ha1 hhiA + 1) ha1 hhiA) lim hlimA
            (by rw [Frame.set_size]; exact hhiA)) := by
      rw [hvlim, hvi]
    refine ⟨?_, hbp', rfl⟩
    by_cases hc : Frame.get hiA i ha1 hhiA + 1 <
        Frame.get (Frame.set hiA i (Frame.get hiA i ha1 hhiA + 1) ha1 hhiA) lim hlimA
          (by rw [Frame.set_size]; exact hhiA)
    · have hcB := hcond.mpr hc; simp only [hc, hcB, ↓reduceIte]
    · have hcB := mt hcond.mp hc; simp only [hc, hcB, ↓reduceIte]

private theorem stepBankAux_preserves_prefix {P : Prog} (pc : USize)
    (hiA hiB mem : ByteArray) (stkA : List VM.SavedFrame) (rc : UInt16) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (hstk : BankStackPrefix stkA bank.toStack)
    (hrc : bank.retCount = rc) (hbankOk : CallBankOk bank) (hdir : bank.dirtyOk = false)
    (ins : Instr)
    (hinsA : VM.InstrSafe P ⟨pc, hiA, mem, stkA, rc⟩ ins)
    (hinsB : VM.InstrSafe P ⟨pc, hiB, mem, bank.toStack, bank.retCount⟩ ins) :
    match (VM.stepSafeAux P P.fns rfl pc hiA mem ⟨stkA, [], rc, 0⟩ hmem hhiA
            (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hinsA).toStepOut,
          stepBankAux P P.fns rfl pc hiB mem bank hmem hhiB hbankOk ins hinsB with
    | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
    | .next s', .next pc' hi' mem' bank' => BankPrefixRel s' ⟨pc', hi', mem', bank'⟩
    | _, _ => False := by
  unfold stepBankAux
  by_cases hcr : isCallOrRet ins = false
  · simp only [hcr, ↓reduceDIte]
    have h1 : VM.InstrSafe P ⟨pc, hiA, mem, [], 0⟩ ins := instrSafe_nonCallRet_irrel hcr hinsA
    have h2 : VM.InstrSafe P ⟨pc, hiB, mem, [], 0⟩ ins := instrSafe_nonCallRet_irrel hcr hinsB
    obtain ⟨pcA, hiA', memA, hA1, hA2⟩ := stepSafeAux_nonCallRet_next pc hiA mem
      ⟨stkA, [], rc, 0⟩ ⟨[], [], 0, 0⟩ hmem hhiA (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      ins hcr hinsA h1
    obtain ⟨pcB', hiB', memB', hB1, _⟩ := stepSafeAux_nonCallRet_next pc hiB mem
      ⟨[], [], 0, 0⟩ ⟨[], [], 0, 0⟩ hmem hhiB (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      ins hcr h2 h2
    have hpre := stepSafeAux_nonCallRet_prefix pc hiA hiB mem hmem hhiA hhiB hbp ins hcr h1 h2
    rw [hA2, hB1] at hpre
    rw [hA1, hB1]
    exact ⟨hpre.1, hpre.2.1, hpre.2.2, hstk, hrc, hbankOk, hdir⟩
  · simp only [hcr]
    cases ins with
    | call fnIdx argBase retBase =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
      dsimp only [VM.stepSafeAux]
      rw [VM.execCall_nil_toStepOut]
      have hspec := CallBank.execCall_spec P.fns pc hiB bank fnIdx argBase retBase
        hhiB hbankOk hinsB.1 (hinsB.2 hinsB.1).1 (hinsB.2 hinsB.1).2
      dsimp only at hspec
      rcases hspec with ⟨hpc', hok', hdir', hrc', hts', callee0, hcal_ge, hcal_lt, hbp0, hhi'⟩
      have hbp_cal := hbp0 hdir
      rw [hpc', hhi']
      refine ⟨rfl, ?_, rfl, ?_, hrc', hok', hdir'.trans hdir⟩
      · exact hbp.copySlice_pres hbp_cal argBase 0 _ _ _ _ _ _ _ _ _
      · rw [hts']; exact .cons rfl hbp rfl hrc.symm hstk
    | ret resBase =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
      dsimp only [VM.stepSafeAux]
      generalize htsB : bank.toStack = tsB at hstk
      cases hstk with
      | nil =>
        have hret := CallBank.execRet_nil hiB mem bank resBase hhiB hbankOk hinsB.1 hinsB.2 htsB
        rw [hret]
        unfold VM.execRet
        dsimp only [VM.LoopOut.toStepOut]
        refine ⟨?_, rfl⟩
        have hrc_congr : ∀ (rc1 rc2 : UInt16) (hr : rc1 = rc2)
            (h1 : Frame.SliceOk hiB resBase rc1) (h2 : Frame.SliceOk hiB resBase rc2),
            Frame.readSlice hiB resBase rc1 h1 hhiB = Frame.readSlice hiB resBase rc2 h2 hhiB := by
          intro rc1 rc2 hr h1 h2; subst hr; rfl
        rw [hrc_congr _ _ hrc _ (hrc ▸ hinsB.1)]
        exact hbp.readSlice_eq resBase rc hinsA.1 _ hhiA hhiB
      | cons hspc hsbp hsrb hsrc hrest =>
        rename_i sa sb ra rb
        obtain ⟨bank', hret, hok', hdir', hrc', hts'⟩ :=
          CallBank.execRet_cons hiB mem bank resBase hhiB hbankOk hinsB.1 hinsB.2 htsB
        rw [hret]
        unfold VM.execRet
        dsimp only [VM.LoopOut.toStepOut]
        rw [Frame.copyRetFast_eq]
        refine ⟨hspc.symm, ?_, rfl, hts'.symm ▸ hrest, hrc'.trans hsrc.symm, hok', hdir'.trans hdir⟩
        have hcongr : ∀ (rb1 rb2 rc1 rc2 : UInt16) (hrb : rb1 = rb2) (hrc' : rc1 = rc2)
            (h1 : Frame.SliceOk hiB resBase rc1) (h2 : Frame.SliceOk hiB resBase rc2)
            (h3 : Frame.SliceOk sb.hi rb1 rc1) (h4 : Frame.SliceOk sb.hi rb2 rc2),
            Frame.copySlice hiB resBase sb.hi rb1 rc1 h1 h3 hhiB hsbp.2.1 =
            Frame.copySlice hiB resBase sb.hi rb2 rc2 h2 h4 hhiB hsbp.2.1 := by
          intro rb1 rb2 rc1 rc2 hrb hrc' h1 h2 h3 h4; subst hrb; subst hrc'; rfl
        rw [hcongr _ _ _ _ hsrb.symm hrc _ (hrc ▸ hinsB.1) _ (hsrb.symm ▸ hrc ▸ (htsB ▸ hinsB.2).2)]
        exact hbp.copySlice_pres hsbp resBase sa.retBase rc _ _ _ _ _ _ _ _
    | _ => simp [isCallOrRet] at hcr

/-- Single-step lockstep simulation for `CallBank` in clean mode (`dirtyOk = false`). -/
public theorem stepBank_preserves_prefix {P : Prog} {s : VM.State} {c : BankCfg}
    (hs : VM.SafeStep P s) (hsp : BankPrefixRel s c) :
    ∃ (hc : BankSafe P c),
      match VM.stepSafe P s hs, stepBank P c hc with
      | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
      | .next s', .next pc' hi' mem' bank' => BankPrefixRel s' ⟨pc', hi', mem', bank'⟩
      | _, _ => False := by
  have hc : BankSafe P c :=
    ⟨hsp.1.symm ▸ hs.hpc, hsp.2.2.1.symm ▸ hs.hmem, hsp.2.1.2.1, hsp.2.2.2.2.2.1,
      by
        have heq : P.code[c.pc.toNat]'(hsp.1.symm ▸ hs.hpc) = P.code[s.pc.toNat]'hs.hpc := by
          congr 1; exact congrArg USize.toNat hsp.1
        rw [heq]
        exact instrSafe_of_bankPrefix hsp hs.hhi _ hs.hins⟩
  refine ⟨hc, ?_⟩
  rcases s with ⟨pc, hiA, mem, stkA, rc⟩
  rcases c with ⟨pcB, hiB, memB, bank⟩
  rcases hsp with ⟨hpc_eq, hbp, hmem_eq, hstk, hrc, hbankOk, hdir⟩
  dsimp only [BankCfg.toState] at hpc_eq hmem_eq hbp hstk hrc hbankOk hdir hc ⊢
  subst pcB; subst memB
  exact stepBankAux_preserves_prefix pc hiA hiB mem stkA rc bank hs.hmem hs.hhi hc.hhi
    hbp hstk hrc hbankOk hdir (P.code[pc.toNat]'hs.hpc) hs.hins hc.hins

private theorem stepSafe_done_stk_nil {P : Prog} {s : VM.State} {hs : VM.SafeStep P s}
    {rs : List UInt64} {mem : ByteArray} (hd : VM.stepSafe P s hs = .done rs mem) :
    s.stk = [] := by
  rcases s with ⟨pc, hi, mem0, stk, rc⟩
  have hgen : ∀ (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem0, stk, rc⟩ ins),
      (VM.stepSafeAux P P.fns rfl pc hi mem0 ⟨stk, [], rc, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut =
        .done rs mem → stk = [] := by
    intro ins hins heq
    by_cases hcr : isCallOrRet ins = false
    · obtain ⟨_, _, _, h1, _⟩ := stepSafeAux_nonCallRet_next pc hi mem0
        ⟨stk, [], rc, 0⟩ ⟨[], [], 0, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) (fun _ hx => by cases hx) ins hcr hins
        (instrSafe_nonCallRet_irrel hcr hins)
      rw [h1] at heq; cases heq
    · cases ins with
      | call =>
        dsimp only [VM.stepSafeAux] at heq
        rw [VM.execCall_nil_toStepOut] at heq; cases heq
      | ret =>
        dsimp only [VM.stepSafeAux, VM.execRet] at heq
        cases stk with
        | nil => rfl
        | cons _ _ => cases heq
      | _ => simp [isCallOrRet] at hcr
  exact hgen (P.code.uget pc hs.hpc) hs.hins hd

private theorem stepSafe_next_stk {P : Prog} {s s' : VM.State} {hs : VM.SafeStep P s}
    (hnext : VM.stepSafe P s hs = .next s')
    (hok' : ∀ f ∈ s'.stk, f.hi.size < USize.size) :
    ∀ f ∈ s.stk, f.hi.size < USize.size := by
  rcases s with ⟨pc, hi, mem0, stk, rc⟩
  have hgen : ∀ (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem0, stk, rc⟩ ins),
      (VM.stepSafeAux P P.fns rfl pc hi mem0 ⟨stk, [], rc, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut =
        .next s' → ∀ f ∈ stk, f.hi.size < USize.size := by
    intro ins hins heq f hf
    by_cases hcr : isCallOrRet ins = false
    · obtain ⟨_, _, _, h1, _⟩ := stepSafeAux_nonCallRet_next pc hi mem0
        ⟨stk, [], rc, 0⟩ ⟨[], [], 0, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) (fun _ hx => by cases hx) ins hcr hins
        (instrSafe_nonCallRet_irrel hcr hins)
      rw [h1] at heq; cases heq
      exact hok' f hf
    · cases ins with
      | call =>
        dsimp only [VM.stepSafeAux] at heq
        rw [VM.execCall_nil_toStepOut] at heq; cases heq
        exact hok' f (List.mem_cons_of_mem _ hf)
      | ret =>
        dsimp only [VM.stepSafeAux, VM.execRet] at heq
        cases stk with
        | nil => cases heq
        | cons saved rest =>
          cases heq
          rcases List.mem_cons.mp hf with rfl | hmem
          · exact hins.2.1
          · exact hok' f hmem
      | _ => simp [isCallOrRet] at hcr
  exact hgen (P.code.uget pc hs.hpc) hs.hins hnext

/-- Stack frame sizes stay `< USize.size` along any halting `VM.SafeHaltsIn` execution. -/
public theorem safeHaltsIn_stk_lt_usize (P : Prog) :
    ∀ {n : Nat} {s : VM.State}, VM.SafeHaltsIn P n s → ∀ f ∈ s.stk, f.hi.size < USize.size
  | 0, s, .zero hs hdone => by
    obtain ⟨rs, mem, hd⟩ := hdone
    intro f hf
    rw [stepSafe_done_stk_nil hd] at hf
    cases hf
  | n + 1, s, .succ hs hnext => by
    cases hres : VM.stepSafe P s hs with
    | done _ _ =>
      intro f hf
      rw [stepSafe_done_stk_nil hres] at hf
      cases hf
    | next s' =>
      exact stepSafe_next_stk hres (safeHaltsIn_stk_lt_usize P (hnext s' hres))

public theorem bankHaltsIn_of_safeHaltsIn_prefix (P : Prog) :
    ∀ {n : Nat} {s : VM.State} {c : BankCfg},
      VM.SafeHaltsIn P n s → BankPrefixRel s c → BankHaltsIn P n c
  | 0, s, c, .zero hs hdone, hsp => by
    obtain ⟨rs, mem, hd⟩ := hdone
    obtain ⟨hc, hmatch⟩ := stepBank_preserves_prefix hs hsp
    rw [hd] at hmatch
    cases hB : stepBank P c hc with
    | next _ _ _ _ => rw [hB] at hmatch; exact False.elim hmatch
    | done rsB memB => exact .zero hc ⟨rsB, memB, hB⟩
  | n + 1, s, c, .succ hs hnext, hsp => by
    obtain ⟨hc, hmatch⟩ := stepBank_preserves_prefix hs hsp
    refine .succ hc fun pc' hi' mem' bank' hB => ?_
    rw [hB] at hmatch
    cases hA : VM.stepSafe P s hs with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s' =>
      rw [hA] at hmatch
      exact bankHaltsIn_of_safeHaltsIn_prefix P (hnext s' hA) hmatch

public theorem BankHalts.of_safeHalts_prefix {P : Prog} {s : VM.State} (h : VM.SafeHalts P s) :
    BankHalts P ⟨s.pc, s.hi, s.mem, CallBank.ofSavedFrames s.stk s.retCount false⟩ := by
  obtain ⟨n, hn⟩ := h
  have hstk := safeHaltsIn_stk_lt_usize P hn
  refine ⟨n, bankHaltsIn_of_safeHaltsIn_prefix P hn ?_⟩
  exact ⟨rfl, Frame.BytePrefix.refl (VM.SafeHalts.safeStep ⟨n, hn⟩).hhi, rfl,
    by rw [CallBank.ofSavedFrames_toStack]; exact bankStackPrefix_refl hstk, rfl,
    CallBank.ofSavedFrames_ok s.stk s.retCount false hstk, rfl⟩

end LeanQbe.T.FastInterp
