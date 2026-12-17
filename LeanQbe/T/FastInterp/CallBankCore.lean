/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.FrameLemmas

/-!
# Flat Call-Frame Bank & Dirty-Frame ABI (`LeanQbe.T.FastInterp.CallBank`)

Provides `CallBank`, a single-bundle flat call stack and per-depth frame cache designed to fit
within the 6-argument C ABI of `Pack64VM.runPackedLoop` while maintaining unique ownership
(`RC = 1`) of both the active frame `hi` and the parked frames in `bank.frames`:

* `frames : Array ByteArray` stores caller frames at indices `0 .. depth - 1`, `ByteArray.empty`
  at index `depth` (so the active frame `hi` lives exclusively in the loop register at `RC = 1`),
  and recycled frames at indices `depth + 1 .. frames.size - 1`.
* `ctl : ByteArray` stores flat 16-byte control records `(pcByte, retBase | (retCount << 16))`
  per depth level using `Frame.slotGet`/`Frame.slotSet` (pre-scaled `pcByte = pc <<< 3`).
* Pure-Lean `Array.swap` (`lean_array_fswap`) swaps `frames[depth]` (`ByteArray.empty`) with
  `frames[d1]` with zero `lean_inc`/`lean_dec` and zero `ByteArray.empty` cold bounces.
* `CallBankOk` enforces `depth < callBankMaxDepth → overflow = []`, enabling single-branch
  `call` (`depth < 16384`) and `ret` (`(depth - 1) < 16383`) without loading `bank.overflow`.
* Recycled frames are reused without zero-fill on `call` (soundness is certified unconditionally
  by `Pack64.checkMeta` via `Fuse.checkProgLiveEntry`).
* `overflow : List VM.SavedFrame` provides a total fallback stack beyond `callBankMaxDepth`
  (`16384`) or for pre-populated non-empty entry stacks (outlined in `@[noinline]` helpers).

Also defines the specification step `stepBank`, `BankSafe`, `BankHalts`, and `BankRel` (with
`WellFounded` termination relation) used by `Pack64VM` and `Pack64Lemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Constants & Core `CallBank` Structure -/

/-- Maximum flat call depth stored in `CallBank.frames` / `CallBank.ctl`.
Satisfies `callBankMaxDepth * 16 = 262144 < 2^32 ≤ USize.size` and
`callBankMaxDepth * 2 + 1 = 32769 < 2^16 = UInt16.size`. -/
public abbrev callBankMaxDepth : USize := 16384

/-- Maximum cached frame byte size retained in `CallBank.frames` on return (`8192` slots). -/
public abbrev callBankMaxCachedBytes : USize := 65536

/-- Flat call-frame bank bundled as a single loop-carried argument for `Pack64VM`. -/
public structure CallBank where
  frames : Array ByteArray
  ctl : ByteArray
  overflow : List VM.SavedFrame
  depth : USize
  retCount : UInt16
  sp : UInt64 := 0

/-! ## 2. Control-Stack Slot Packing & Depth Arithmetic -/

/-- Pack `(retBase, retCount, spDelta)` into a single 64-bit control word. -/
@[expose, inline] public def packRetMeta (retBase retCount : UInt16)
    (spDelta : UInt32 := 0) : UInt64 :=
  retBase.toUInt64 ||| (retCount.toUInt64 <<< 16) ||| (spDelta.toUInt64 <<< 32)

/-- Unpack `retBase` from a 64-bit control word. -/
@[expose, inline] public def unpackRetBase (w : UInt64) : UInt16 :=
  w.toUInt16

/-- Unpack `retCount` from a 64-bit control word. -/
@[expose, inline] public def unpackRetCount (w : UInt64) : UInt16 :=
  (w >>> 16).toUInt16

/-- Unpack `spDelta` (`callee` stack slab byte size) from a 64-bit control word. -/
@[expose, inline] public def unpackSpDelta (w : UInt64) : UInt32 :=
  (w >>> 32).toUInt32

private theorem nat_lt_usize_size {n : Nat} (h : n < 2 ^ 32) : n < USize.size :=
  Nat.lt_of_lt_of_le h USize.le_size

private theorem usize_lit_toNat (n : Nat) (h : n < 2 ^ 32) :
    (OfNat.ofNat n : USize).toNat = n := by
  change n % USize.size = n
  exact Nat.mod_eq_of_lt (nat_lt_usize_size h)

private theorem mul2_mul8 (d : Nat) : 2 * d * 8 = d * 16 := by
  rw [Nat.mul_comm 2 d, Nat.mul_assoc]

private theorem mul2p1_mul8 (d : Nat) : (2 * d + 1) * 8 + 8 = (d + 1) * 16 := by
  rw [Nat.add_mul, Nat.one_mul, mul2_mul8, Nat.add_assoc, Nat.succ_mul]

private theorem mul8_add7_lt {k sz : Nat} (h : (k + 1) * 8 ≤ sz) : k * 8 + 7 < sz :=
  Nat.lt_of_succ_le (by rw [Nat.succ_mul] at h; exact h)

private theorem ctl_slot0_bytes_le {d sz : Nat} (hctl : (d + 1) * 16 ≤ sz) :
    (2 * d + 1) * 8 ≤ sz := by
  rw [Nat.add_mul, Nat.one_mul, mul2_mul8]
  exact Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) (Nat.succ_mul d 16 ▸ hctl)

private theorem ctl_slot1_bytes_le {d sz : Nat} (hctl : (d + 1) * 16 ≤ sz) :
    (2 * d + 1 + 1) * 8 ≤ sz := by
  rw [Nat.succ_mul, mul2p1_mul8]
  exact hctl

private theorem slot0_lt_of_ctl {d sz : Nat} (hctl : (d + 1) * 16 ≤ sz) :
    2 * d * 8 + 7 < sz :=
  mul8_add7_lt (ctl_slot0_bytes_le hctl)

private theorem slot1_lt_of_ctl {d sz : Nat} (hctl : (d + 1) * 16 ≤ sz) :
    (2 * d + 1) * 8 + 7 < sz :=
  mul8_add7_lt (ctl_slot1_bytes_le hctl)

private theorem ctl_slot0_lt_u16 {d : Nat} (hd : d < 16384) : 2 * d < 65536 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hd (by decide : 0 < 2)) (by decide)

private theorem ctl_slot1_lt_u16 {d : Nat} (hd : d < 16384) : 2 * d + 1 < 65536 :=
  Nat.lt_of_le_of_lt (Nat.mul_lt_mul_of_pos_left hd (by decide : 0 < 2)) (by decide)

private theorem add_sub_le_of_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : a + (b - a) ≤ c := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.add_sub_cancel' h]; exact hb
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]; exact ha

public theorem callBankMaxDepth_toNat : callBankMaxDepth.toNat = 16384 :=
  usize_lit_toNat 16384 (by decide)

public theorem callBankMaxDepth_sub1_toNat : (callBankMaxDepth - 1).toNat = 16383 := by
  have hmd := callBankMaxDepth_toNat
  have h1 := usize_lit_toNat 1 (by decide)
  have hle : (1 : USize) ≤ callBankMaxDepth := by
    rw [USize.le_iff_toNat_le, h1, hmd]; decide
  rw [USize.toNat_sub_of_le _ _ hle, hmd, h1]

public theorem callBankMaxDepth_add1_toNat : (callBankMaxDepth + 1).toNat = 16385 := by
  have hmd := callBankMaxDepth_toNat
  have h1 := usize_lit_toNat 1 (by decide)
  rw [USize.toNat_add, hmd, h1, Nat.mod_eq_of_lt (nat_lt_usize_size (by decide))]

public theorem callBank_usize_add1 {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d + 1).toNat = d.toNat + 1 := by
  have hmd := callBankMaxDepth_toNat
  have h1 := usize_lit_toNat 1 (by decide)
  rw [USize.toNat_add, h1,
    Nat.mod_eq_of_lt (nat_lt_usize_size (Nat.lt_of_le_of_lt (hmd ▸ hd) (by decide)))]

public theorem callBank_usize_sub1 {d : USize} (hpos : (0 : USize) < d) :
    (d - 1).toNat = d.toNat - 1 := by
  have h1 := usize_lit_toNat 1 (by decide)
  have hd_pos : 0 < d.toNat := USize.lt_iff_toNat_lt.mp hpos
  have hle : (1 : USize) ≤ d := by
    rw [USize.le_iff_toNat_le, h1]; exact hd_pos
  rw [USize.toNat_sub_of_le d 1 hle, h1]

public theorem callBank_ret_fast_props {d : USize}
    (hd : d.toNat ≤ callBankMaxDepth.toNat ∨ d = callBankMaxDepth + 1)
    (hd1 : d - 1 < callBankMaxDepth - 1) :
    0 < d.toNat ∧ d.toNat < callBankMaxDepth.toNat ∧ (d - 1).toNat = d.toNat - 1 := by
  have hmd := callBankMaxDepth_toNat
  have hmd1 := callBankMaxDepth_sub1_toNat
  have hmdP1 := callBankMaxDepth_add1_toNat
  have hlt : (d - 1).toNat < 16383 := hmd1 ▸ USize.lt_iff_toNat_lt.mp hd1
  have hpos : 0 < d.toNat := Nat.pos_of_ne_zero fun hz => by
    have hd0 : d = 0 := USize.toNat.inj (by rw [hz]; rfl)
    subst hd0
    have h1 := usize_lit_toNat 1 (by decide)
    have hsub : ((0 : USize) - 1).toNat = USize.size - 1 := by
      rw [USize.toNat_sub, USize.toNat_zero, h1]
      change (USize.size - 1 + 0) % USize.size = USize.size - 1
      rw [Nat.add_zero]
      exact Nat.mod_eq_of_lt (Nat.sub_lt (nat_lt_usize_size (by decide)) (by decide))
    rw [hsub] at hlt
    exact Nat.not_lt_of_le
      (Nat.le_trans (by decide : 16383 ≤ 2 ^ 32 - 1) (Nat.sub_le_sub_right USize.le_size 1)) hlt
  have hsub1 : (d - 1).toNat = d.toNat - 1 :=
    callBank_usize_sub1 (USize.lt_iff_toNat_lt.mpr hpos)
  rcases hd with hle | heq
  · refine ⟨hpos, ?_, hsub1⟩
    rw [hmd, ← Nat.sub_add_cancel hpos]
    exact Nat.add_lt_add_right (hsub1 ▸ hlt) 1
  · subst heq
    rw [hsub1, hmdP1] at hlt
    exact absurd hlt (by decide)

public theorem callBank_depth_eq_max_or_ov {d : USize}
    (hd : d.toNat ≤ callBankMaxDepth.toNat ∨ d = callBankMaxDepth + 1)
    (hnot : ¬ d - 1 < callBankMaxDepth - 1) (hneq0 : (d == 0) = false) :
    d = callBankMaxDepth ∨ d = callBankMaxDepth + 1 := by
  have hmd := callBankMaxDepth_toNat
  have hmd1 := callBankMaxDepth_sub1_toNat
  have hd_ne : d ≠ 0 := fun h => by rw [h] at hneq0; cases hneq0
  have hpos : 0 < d.toNat := Nat.pos_of_ne_zero fun hz => hd_ne (USize.toNat.inj (by rw [hz]; rfl))
  have hsub1 : (d - 1).toNat = d.toNat - 1 :=
    callBank_usize_sub1 (USize.lt_iff_toNat_lt.mpr hpos)
  rcases hd with hle | heq
  · left
    apply USize.toNat.inj
    have hge : 16383 ≤ (d - 1).toNat := Nat.le_of_not_lt fun hlt =>
      hnot (USize.lt_iff_toNat_lt.mpr (hmd1.symm ▸ hlt))
    refine Nat.le_antisymm hle ?_
    rw [hmd, ← Nat.sub_add_cancel hpos]
    exact Nat.add_le_add_right (hsub1 ▸ hge) 1
  · right; exact heq

public theorem callBank_ctl_need_toNat {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    ((d + 1) * 16).toNat = (d.toNat + 1) * 16 := by
  have hmd := callBankMaxDepth_toNat
  have hd1 := callBank_usize_add1 hd
  have h16 := usize_lit_toNat 16 (by decide)
  rw [USize.toNat_mul, hd1, h16, Nat.mod_eq_of_lt
    (nat_lt_usize_size (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 (hmd ▸ hd)) (by decide)))]

public theorem callBank_ctl_max_toNat :
    (callBankMaxDepth * 16).toNat = callBankMaxDepth.toNat * 16 := by
  have hmd := callBankMaxDepth_toNat
  have h16 := usize_lit_toNat 16 (by decide)
  rw [USize.toNat_mul, h16, Nat.mod_eq_of_lt (nat_lt_usize_size (by rw [hmd]; decide))]

public theorem callBank_slot0_toNat {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d * 2).toUInt16.toNat = 2 * d.toNat := by
  have hmd := callBankMaxDepth_toNat
  have h2 := usize_lit_toNat 2 (by decide)
  have hd2 : d.toNat * 2 < 32768 := Nat.mul_lt_mul_of_pos_right (hmd ▸ hd) (by decide)
  have hmul : (d * 2).toNat = d.toNat * 2 := by
    rw [USize.toNat_mul, h2, Nat.mod_eq_of_lt (nat_lt_usize_size (Nat.lt_trans hd2 (by decide)))]
  rw [USize.toNat_toUInt16, hmul, Nat.mod_eq_of_lt (Nat.lt_trans hd2 (by decide))]
  exact Nat.mul_comm _ _

public theorem callBank_slot1_toNat {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d * 2 + 1).toUInt16.toNat = 2 * d.toNat + 1 := by
  have hmd := callBankMaxDepth_toNat
  have h2 := usize_lit_toNat 2 (by decide)
  have h1 := usize_lit_toNat 1 (by decide)
  have hd2 : d.toNat * 2 < 32768 := Nat.mul_lt_mul_of_pos_right (hmd ▸ hd) (by decide)
  have hmul : (d * 2).toNat = d.toNat * 2 := by
    rw [USize.toNat_mul, h2, Nat.mod_eq_of_lt (nat_lt_usize_size (Nat.lt_trans hd2 (by decide)))]
  have hadd : (d * 2 + 1).toNat = d.toNat * 2 + 1 := by
    rw [USize.toNat_add, hmul, h1,
      Nat.mod_eq_of_lt (nat_lt_usize_size (Nat.lt_of_le_of_lt hd2 (by decide)))]
  rw [USize.toNat_toUInt16, hadd, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hd2 (by decide))]
  rw [Nat.mul_comm]

public theorem ctl_slot0_ok {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat) (hctl : (d.toNat + 1) * 16 ≤ ctl.size) :
    Frame.SlotOk ctl (d * 2).toUInt16 := by
  unfold Frame.SlotOk
  rw [callBank_slot0_toNat hd]
  exact slot0_lt_of_ctl hctl

public theorem ctl_slot1_ok {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat) (hctl : (d.toNat + 1) * 16 ≤ ctl.size) :
    Frame.SlotOk ctl (d * 2 + 1).toUInt16 := by
  unfold Frame.SlotOk
  rw [callBank_slot1_toNat hd]
  exact slot1_lt_of_ctl hctl

public theorem ctl_size_lt_usize {ctl : ByteArray}
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : ctl.size < USize.size := by
  have hmd := callBankMaxDepth_toNat
  exact nat_lt_usize_size (Nat.lt_of_le_of_lt (hmd ▸ hmax) (by decide))

/-- Out-of-line slow path for `growFrames` (runs only at new peak call depth). -/
@[expose, noinline] public def growFramesSlow (frames : Array ByteArray) : Array ByteArray :=
  frames.push ByteArray.empty

/-- Ensure `frames.size > need.toNat`, pushing a single `ByteArray.empty` when hitting a new
peak call depth (`depth` grows by at most `1` per `call`). -/
@[expose, inline] public def growFrames (frames : Array ByteArray) (need : USize) :
    Array ByteArray :=
  if need < frames.usize then frames
  else growFramesSlow frames

/-- Out-of-line slow path for `growCtl` (runs only at new 16-level peak call depth). -/
@[expose, noinline] public def growCtlSlow (ctl : ByteArray) (need : USize) : ByteArray :=
  let next : USize :=
    if need + 256 ≤ callBankMaxDepth * 16 then need + 256
    else callBankMaxDepth * 16
  ctl ++ zeroBytes (next.toNat - ctl.size)

/-- Ensure `ctl` has at least `(d + 1) * 16` bytes, appending 16-level chunks of zeros capped at
`callBankMaxDepth * 16`. -/
@[expose, inline] public def growCtl (ctl : ByteArray) (d : USize) : ByteArray :=
  let need : USize := (d + 1) * 16
  if need ≤ ctl.usize then ctl
  else growCtlSlow ctl need

private theorem zeroBytes_size_eq (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

public theorem growCtl_size_ge {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    (d.toNat + 1) * 16 ≤ (growCtl ctl d).size := by
  have hmd := callBankMaxDepth_toNat
  have hsz : ctl.size < USize.size := ctl_size_lt_usize hmax
  have hneed : ((d + 1) * 16).toNat = (d.toNat + 1) * 16 := callBank_ctl_need_toNat hd
  have hmaxN := callBank_ctl_max_toNat
  have hctlU : ctl.usize.toNat = ctl.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', Nat.mod_eq_of_lt hsz]
  unfold growCtl growCtlSlow
  dsimp only
  split
  · next hle =>
    have h := USize.le_iff_toNat_le.mp hle
    rw [hneed, hctlU] at h; exact h
  · next hgt =>
    have hlt : ctl.size < (d.toNat + 1) * 16 :=
      Nat.lt_of_not_ge fun h => hgt (USize.le_iff_toNat_le.mpr (by rw [hneed, hctlU]; exact h))
    rw [ByteArray.size_append, zeroBytes_size_eq]
    split
    · next hle2 =>
      have h256 := usize_lit_toNat 256 (by decide)
      have hadd : ((d + 1) * 16 + 256).toNat = (d.toNat + 1) * 16 + 256 := by
        rw [USize.toNat_add, hneed, h256, Nat.mod_eq_of_lt (nat_lt_usize_size
          (Nat.lt_of_le_of_lt
            (Nat.add_le_add_right (Nat.mul_le_mul_right 16 (hmd ▸ hd)) 256) (by decide)))]
      rw [hadd, Nat.add_sub_cancel' (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right _ _))]
      exact Nat.le_add_right _ _
    · rw [hmaxN, Nat.add_sub_cancel' hmax]
      exact Nat.mul_le_mul_right 16 hd

public theorem growCtl_size_le {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    (growCtl ctl d).size ≤ callBankMaxDepth.toNat * 16 := by
  have _ := hd
  have hmaxN := callBank_ctl_max_toNat
  unfold growCtl growCtlSlow
  dsimp only
  split
  · exact hmax
  · rw [ByteArray.size_append, zeroBytes_size_eq]
    split
    · next hle2 =>
      exact add_sub_le_of_le hmax (hmaxN ▸ USize.le_iff_toNat_le.mp hle2)
    · rw [hmaxN, Nat.add_sub_cancel' hmax]
      exact Nat.le_refl _

/-- Write `(pcByte, retBase, retCount)` into `ctl` at depth `d` in place (`pcByte = pc <<< 3`). -/
@[expose, inline] public def writeCtl (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) : ByteArray :=
  have hsz : ctl.size < USize.size := ctl_size_lt_usize hmax
  let ctl1 := Frame.slotSet ctl (d * 2).toUInt16 pcByte (ctl_slot0_ok hd hctl) hsz
  have hsz1 : ctl1.size = ctl.size := Frame.set_size ..
  have hs1 : Frame.SlotOk ctl1 (d * 2 + 1).toUInt16 := by
    unfold Frame.SlotOk; rw [hsz1]; exact ctl_slot1_ok hd hctl
  Frame.slotSet ctl1 (d * 2 + 1).toUInt16 (packRetMeta retBase retCount spDelta) hs1 (hsz1 ▸ hsz)

public theorem writeCtl_size (ctl : ByteArray) (d : USize) (pcByte : UInt64)
    (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) :
    (writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta).size = ctl.size := by
  unfold writeCtl
  rw [Frame.set_size, Frame.set_size]

/-- Read saved pre-scaled return `pcByte` from `ctl` at depth `d` and decode word `pc`. -/
@[expose, inline] public def readCtlPc (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : USize :=
  (Frame.slotGet ctl (d * 2).toUInt16 (ctl_slot0_ok hd hctl) (ctl_size_lt_usize hmax) >>> 3).toUSize

/-- Read packed `(retBase, retCount)` control word (slot `2d + 1`) from `ctl` at depth `d`. -/
@[expose, inline] public def readCtlRetMeta (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : UInt64 :=
  Frame.slotGet ctl (d * 2 + 1).toUInt16 (ctl_slot1_ok hd hctl) (ctl_size_lt_usize hmax)

/-- Read saved `retBase` from `ctl` at depth `d`. -/
@[expose, inline] public def readCtlRetBase (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : UInt16 :=
  unpackRetBase (readCtlRetMeta ctl d hd hctl hmax)

/-- Read saved `retCount` from `ctl` at depth `d`. -/
@[expose, inline] public def readCtlRetCount (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : UInt16 :=
  unpackRetCount (readCtlRetMeta ctl d hd hctl hmax)

/-- Read saved `spDelta` from `ctl` at depth `d`. -/
@[expose, inline] public def readCtlSpDelta (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : UInt32 :=
  unpackSpDelta (readCtlRetMeta ctl d hd hctl hmax)

public theorem ctl_off0_eq {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d <<< 4) = Frame.slotOff (d * 2).toUInt16 := by
  have hmd := callBankMaxDepth_toNat
  have h4 := usize_lit_toNat 4 (by decide)
  have h4mod : 4 % System.Platform.numBits = 4 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hd16 : d.toNat * 16 < USize.size := nat_lt_usize_size
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (hmd ▸ hd) (by decide)) (by decide))
  apply USize.toNat.inj
  rw [USize.toNat_shiftLeft, h4, h4mod, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl,
    Nat.mod_eq_of_lt hd16, Frame.slotOff_toNat, callBank_slot0_toNat hd]
  exact (mul2_mul8 d.toNat).symm

public theorem ctl_off1_eq {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d <<< 4) + 8 = Frame.slotOff (d * 2 + 1).toUInt16 := by
  have hmd := callBankMaxDepth_toNat
  have h0 := congrArg USize.toNat (ctl_off0_eq hd)
  rw [Frame.slotOff_toNat, callBank_slot0_toNat hd, mul2_mul8] at h0
  have h8 := usize_lit_toNat 8 (by decide)
  have hd16p8 : d.toNat * 16 + 8 < USize.size := nat_lt_usize_size (Nat.lt_trans
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (hmd ▸ hd) (by decide)) 8) (by decide))
  apply USize.toNat.inj
  rw [USize.toNat_add, h0, h8, Nat.mod_eq_of_lt hd16p8, Frame.slotOff_toNat,
    callBank_slot1_toNat hd, Nat.add_mul, Nat.one_mul, mul2_mul8]

/-- Direct `USize`-offset control-record write (`off = d <<< 4`, `off + 8`, pre-scaled `pcByte`,
zero `UInt16` widening/shift churn). -/
@[expose, inline] public def writeCtlFast (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) : ByteArray :=
  have hsz : ctl.size < USize.size := ctl_size_lt_usize hmax
  let off : USize := d <<< 4
  have h0 : off.toNat + 7 < ctl.size := by
    rw [show off = Frame.slotOff (d * 2).toUInt16 from ctl_off0_eq hd, Frame.slotOff_toNat,
      callBank_slot0_toNat hd]; exact slot0_lt_of_ctl hctl
  let ctl1 := st8 ctl off pcByte h0 hsz
  have hsz1 : ctl1.size = ctl.size := by unfold ctl1 st8; exact ByteArray.size_usetUInt64LE ..
  have h1 : (off + 8).toNat + 7 < ctl1.size := by
    rw [hsz1, show off + 8 = Frame.slotOff (d * 2 + 1).toUInt16 from ctl_off1_eq hd,
      Frame.slotOff_toNat, callBank_slot1_toNat hd]; exact slot1_lt_of_ctl hctl
  st8 ctl1 (off + 8) (packRetMeta retBase retCount spDelta) h1 (hsz1 ▸ hsz)

public theorem writeCtlFast_eq (ctl : ByteArray) (d : USize)
    (pcByte : UInt64) (retBase retCount : UInt16)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (spDelta : UInt32 := 0) :
    writeCtlFast ctl d pcByte retBase retCount hd hctl hmax spDelta =
      writeCtl ctl d pcByte retBase retCount hd hctl hmax spDelta := by
  unfold writeCtlFast writeCtl Frame.slotSet
  have h0 := ctl_off0_eq hd
  have h1 := ctl_off1_eq hd
  have hc : ∀ (o0 o0' o1 o1' : USize) (e0 : o0 = o0') (e1 : o1 = o1')
      (p0 : o0.toNat + 7 < ctl.size) (p0' : o0'.toNat + 7 < ctl.size)
      (hsz : ctl.size < USize.size)
      (p1 : o1.toNat + 7 < (st8 ctl o0 pcByte p0 hsz).size)
      (p1' : o1'.toNat + 7 < (st8 ctl o0' pcByte p0' hsz).size)
      (hz1 : (st8 ctl o0 pcByte p0 hsz).size < USize.size)
      (hz1' : (st8 ctl o0' pcByte p0' hsz).size < USize.size),
      st8 (st8 ctl o0 pcByte p0 hsz) o1 (packRetMeta retBase retCount spDelta) p1 hz1 =
      st8 (st8 ctl o0' pcByte p0' hsz) o1' (packRetMeta retBase retCount spDelta) p1' hz1' := by
    intro o0 o0' o1 o1' e0 e1 _ _ _ _ _ _ _; subst e0; subst e1; rfl
  exact hc _ _ _ _ h0 h1 _ _ _ _ _ _ _

/-- Direct `USize`-offset pre-scaled `pcByte` load at `off = d <<< 4` (zero shift on return). -/
@[expose, inline] public def readCtlPcByteFast (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : USize :=
  have h0 : (d <<< 4).toNat + 7 < ctl.size := by
    rw [ctl_off0_eq hd, Frame.slotOff_toNat, callBank_slot0_toNat hd]; exact slot0_lt_of_ctl hctl
  (ld8 ctl (d <<< 4) h0 (ctl_size_lt_usize hmax)).toUSize

/-- Direct `USize`-offset return `pc` load from pre-scaled `pcByte` at `off = d <<< 4`. -/
@[expose, inline] public def readCtlPcFast (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : USize :=
  have h0 : (d <<< 4).toNat + 7 < ctl.size := by
    rw [ctl_off0_eq hd, Frame.slotOff_toNat, callBank_slot0_toNat hd]; exact slot0_lt_of_ctl hctl
  (ld8 ctl (d <<< 4) h0 (ctl_size_lt_usize hmax) >>> 3).toUSize

public theorem readCtlPcFast_eq (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlPcFast ctl d hd hctl hmax = readCtlPc ctl d hd hctl hmax := by
  unfold readCtlPcFast readCtlPc Frame.slotGet
  have h0 := ctl_off0_eq hd
  have hc : ∀ (o o' : USize) (e : o = o') (p : o.toNat + 7 < ctl.size)
      (p' : o'.toNat + 7 < ctl.size) (hsz : ctl.size < USize.size),
      (ld8 ctl o p hsz >>> 3).toUSize = (ld8 ctl o' p' hsz >>> 3).toUSize := by
    intro o o' e _ _ _; subst e; rfl
  exact hc _ _ h0 _ _ _

/-- Direct `USize`-offset `(retBase, retCount)` control-word load at `(d <<< 4) + 8`. -/
@[expose, inline] public def readCtlRetMetaFast (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : UInt64 :=
  have h1 : ((d <<< 4) + 8).toNat + 7 < ctl.size := by
    rw [ctl_off1_eq hd, Frame.slotOff_toNat, callBank_slot1_toNat hd]; exact slot1_lt_of_ctl hctl
  ld8 ctl ((d <<< 4) + 8) h1 (ctl_size_lt_usize hmax)

public theorem readCtlRetMetaFast_eq (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlRetMetaFast ctl d hd hctl hmax = readCtlRetMeta ctl d hd hctl hmax := by
  unfold readCtlRetMetaFast readCtlRetMeta Frame.slotGet
  have h1 := ctl_off1_eq hd
  have hc : ∀ (o o' : USize) (e : o = o') (p : o.toNat + 7 < ctl.size)
      (p' : o'.toNat + 7 < ctl.size) (hsz : ctl.size < USize.size),
      ld8 ctl o p hsz = ld8 ctl o' p' hsz := by
    intro o o' e _ _ _; subst e; rfl
  exact hc _ _ h1 _ _ _

/-! ## 3. Non-Dependent Specification View (`CallBank.toStack`) & `CallBankOk` -/

/-- Specification-only total reader for slot `slotIdx` of `ctl` (never called at runtime). -/
@[expose] public def readCtlSlotD (ctl : ByteArray) (slotIdx : Nat) : UInt64 :=
  if h : slotIdx < 65536 ∧ (slotIdx + 1) * 8 ≤ ctl.size ∧ ctl.size < USize.size then
    have hs : Frame.SlotOk ctl (UInt16.ofNat slotIdx) := by
      unfold Frame.SlotOk
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h.1]
      exact mul8_add7_lt h.2.1
    Frame.slotGet ctl (UInt16.ofNat slotIdx) hs h.2.2
  else 0

/-- Specification-only saved `pc` at depth `d` (decoded from pre-scaled `pcByte`, never called
at runtime). -/
@[expose] public def readCtlPcD (ctl : ByteArray) (d : Nat) : USize :=
  (readCtlSlotD ctl (2 * d) >>> 3).toUSize

/-- Specification-only saved `retBase` at depth `d` (never called at runtime). -/
@[expose] public def readCtlRetBaseD (ctl : ByteArray) (d : Nat) : UInt16 :=
  unpackRetBase (readCtlSlotD ctl (2 * d + 1))

/-- Specification-only saved `retCount` at depth `d` (never called at runtime). -/
@[expose] public def readCtlRetCountD (ctl : ByteArray) (d : Nat) : UInt16 :=
  unpackRetCount (readCtlSlotD ctl (2 * d + 1))

/-- Specification-only saved `spDelta` at depth `d` (never called at runtime). -/
@[expose] public def readCtlSpDeltaD (ctl : ByteArray) (d : Nat) : UInt32 :=
  unpackSpDelta (readCtlSlotD ctl (2 * d + 1))

/-- Specification-only logical view of the bottom `d` flat call frames in `(frames, ctl)`. -/
@[expose] public def flatStack (frames : Array ByteArray) (ctl : ByteArray) :
    Nat → List VM.SavedFrame
  | 0 => []
  | d + 1 =>
    ⟨readCtlPcD ctl d, frames.getD d ByteArray.empty,
      readCtlRetBaseD ctl d, readCtlRetCountD ctl d⟩ :: flatStack frames ctl d

/-- Specification-only number of flat frames stored in `(frames, ctl)` (`0` when `depth` is the
`callBankMaxDepth + 1` overflow sentinel used by `ofSavedFrames` for non-empty entry stacks). -/
@[expose] public def flatDepth (d : USize) : Nat :=
  if d.toNat ≤ callBankMaxDepth.toNat then d.toNat else 0

/-- Specification-only logical `List VM.SavedFrame` represented by `bank` (never called at
runtime; exists purely in `Prop` invariants and proofs). -/
@[expose] public def CallBank.toStack (bank : CallBank) : List VM.SavedFrame :=
  bank.overflow ++ flatStack bank.frames bank.ctl (flatDepth bank.depth)

/-- Well-formedness invariant on `CallBank`, including the overflow emptiness invariant
`depth < callBankMaxDepth → overflow = []` (enabling single-branch `call` and `ret`) and
8-byte alignment of pre-scaled `pcByte` entries in `ctl` (enabling zero-shift `ret`). -/
@[expose] public def CallBankOk (bank : CallBank) : Prop :=
  (bank.depth.toNat ≤ callBankMaxDepth.toNat ∨ bank.depth = callBankMaxDepth + 1) ∧
  flatDepth bank.depth < bank.frames.size ∧
  flatDepth bank.depth * 16 ≤ bank.ctl.size ∧
  bank.ctl.size ≤ callBankMaxDepth.toNat * 16 ∧
  (∀ i (hi : i < bank.frames.size), bank.frames[i].size < USize.size) ∧
  (∀ sf ∈ bank.overflow, sf.hi.size < USize.size) ∧
  (bank.depth.toNat < callBankMaxDepth.toNat → bank.overflow = []) ∧
  (bank.depth = callBankMaxDepth + 1 → bank.overflow ≠ []) ∧
  (∀ d, d < flatDepth bank.depth → (readCtlSlotD bank.ctl (2 * d)).toNat % 8 = 0)

/-! ## 4. Initialization, Frame Acquisition, `execCall`, and `execRet` -/

/-- Initialize an empty `CallBank` with 16 preallocated frame/control slots. -/
@[expose, inline] public def CallBank.initEmpty (retCount : UInt16)
    (sp : UInt64 := 0) : CallBank :=
  { frames := Array.replicate 16 ByteArray.empty
    ctl := Frame.initRegs 32
    overflow := []
    depth := 0
    retCount := retCount
    sp := sp }

/-- Initialize a `CallBank` from an existing saved call stack `stk`. When `stk = []`, all calls
execute on the zero-allocation flat `frames`/`ctl` fast path up to depth `16384`; non-empty entry
stacks use the `callBankMaxDepth + 1` overflow-only sentinel preserving `CallBankOk`. -/
@[expose, inline] public def CallBank.ofSavedFrames (stk : List VM.SavedFrame)
    (retCount : UInt16) (sp : UInt64 := 0) : CallBank :=
  { frames := Array.replicate 16 ByteArray.empty
    ctl := Frame.initRegs 32
    overflow := stk
    depth := match stk with | [] => 0 | _ :: _ => callBankMaxDepth + 1
    retCount := retCount
    sp := sp }

/-- Acquire a callee frame buffer of at least `numSlots * 8` bytes from parked candidate `cand`,
reusing `cand` directly without zeroing when large enough (liveness-gated by `Pack64.checkMeta`). -/
@[expose, inline] public def acquireFrame (cand : ByteArray) (numSlots : UInt16) : ByteArray :=
  if Frame.slotOff numSlots ≤ cand.usize then cand
  else Frame.initRegs numSlots

public theorem acquireFrame_size_ge (cand : ByteArray) (numSlots : UInt16)
    (hcand : cand.size < USize.size) :
    numSlots.toNat * 8 ≤ (acquireFrame cand numSlots).size := by
  have hcandU : cand.usize.toNat = cand.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', Nat.mod_eq_of_lt hcand]
  unfold acquireFrame
  split
  · next hle =>
    have := USize.le_iff_toNat_le.mp hle
    rw [Frame.slotOff_toNat, hcandU] at this
    exact this
  · rw [Frame.initRegs_size]; exact Nat.le_refl _

public theorem acquireFrame_size_lt (cand : ByteArray) (numSlots : UInt16)
    (hcand : cand.size < USize.size) :
    (acquireFrame cand numSlots).size < USize.size := by
  unfold acquireFrame
  split
  · exact hcand
  · exact Frame.initRegs_lt_usize numSlots

/-- Result of a single `CallBank` VM step (`done` or unboxed `.next`). -/
public inductive BankOut where
  | done (res : List UInt64) (mem : ByteArray)
  | next (pc : USize) (hi mem : ByteArray) (bank : CallBank)

/-- Lift a non-call/non-ret `VM.LoopOut` into `BankOut`, preserving `bank`. -/
@[expose, inline] public def BankOut.ofLoopOut (bank : CallBank) : VM.LoopOut → BankOut
  | .done rs mem' => .done rs mem'
  | .next pc' hi' mem' _ => .next pc' hi' mem' bank

/-- Cold overflow / max-depth core helper for `CallBank.execCallSp` (takes unpacked fields so
`execCallSp`'s flat fast path keeps `bank` exclusive for in-place `CallBank` reuse). -/
@[expose, noinline] public def CallBank.execCallOverflowFields (fns : Array FnInfo) (pc : USize)
    (hi : ByteArray) (frames : Array ByteArray) (ctl : ByteArray)
    (overflow : List VM.SavedFrame) (depth : USize) (retCount : UInt16)
    (sp : UInt64) (calleeSb : UInt32)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    USize × ByteArray × CallBank :=
  let callee := fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn)
  have hcal : callee = fns[fnIdx.toNat]'hfn := by
    simp only [callee, Array.uget, UInt32.toNat_toUSize]
  have harg' : Frame.SliceOk hi argBase callee.arity := hcal ▸ harg
  have har' : callee.arity.toNat ≤ callee.numSlots.toNat := hcal ▸ har
  let callee0 := Frame.initRegs callee.numSlots
  have hcal_lt : callee0.size < USize.size := Frame.initRegs_lt_usize callee.numSlots
  have hdst : Frame.SliceOk callee0 0 callee.arity := VM.callee_slice_ok callee har'
  let calleeHi := Frame.copyArgsFast hi argBase callee0 0 callee.arity harg' hdst hhi hcal_lt
  let saved : VM.SavedFrame := ⟨pc + 1, hi, retBase, retCount⟩
  (callee.entry.toUSize, calleeHi,
    { frames := frames, ctl := ctl, overflow := saved :: overflow,
      depth := depth, retCount := callee.retCount, sp := sp - calleeSb.toUInt64 })

/-- Execute a `call` / `callTable` instruction against `CallBank` via a single depth branch
(`depth < 16384` proves `overflow = []` via `CallBankOk`), updating `bank.sp` by subtracting
`fnStackBytes.getD fnIdx.toNat 0` and packing `calleeSb` into `ctl` slot `2d + 1`. -/
@[expose, noinline] public def CallBank.execCallSp (fns : Array FnInfo)
    (fnStackBytes : Array UInt32) (pc : USize)
    (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    USize × ByteArray × CallBank :=
  let calleeSb : UInt32 := fnStackBytes.getD fnIdx.toNat 0
  let ⟨frames, ctl, overflow, depth, retCount, sp⟩ := bank
  if hd : depth < callBankMaxDepth then
    let callee := fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn)
    have hcal : callee = fns[fnIdx.toNat]'hfn := by
      simp only [callee, Array.uget, UInt32.toNat_toUSize]
    have harg' : Frame.SliceOk hi argBase callee.arity := hcal ▸ harg
    have har' : callee.arity.toNat ≤ callee.numSlots.toNat := hcal ▸ har
    have hd_lt : depth.toNat < callBankMaxDepth.toNat := USize.lt_iff_toNat_lt.mp hd
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [Nat.le_of_lt hd_lt, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
    have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
    let d1 : USize := depth + 1
    have hd1_nat : d1.toNat = depth.toNat + 1 := callBank_usize_add1 hd_lt
    let frames0 := growFrames frames d1
    have hd1_lt : d1.toNat < frames0.size := by
      unfold frames0 growFrames growFramesSlow
      split
      · next hlt =>
        have hmod : frames.usize.toNat = frames.size % USize.size := by
          simp [Array.usize]
        have hlt' : d1.toNat < frames.usize.toNat := USize.lt_iff_toNat_lt.mp hlt
        exact Nat.lt_of_lt_of_le (hmod ▸ hlt') (Nat.mod_le _ _)
      · rw [Array.size_push, hd1_nat]; exact Nat.add_lt_add_right hbank_f 1
    have hd0_lt : depth.toNat < frames0.size :=
      Nat.lt_trans (Nat.lt_add_one depth.toNat) (hd1_nat ▸ hd1_lt)
    let cand := frames0.uget d1 hd1_lt
    have hcand_sz : cand.size < USize.size := by
      change (frames0.uget d1 hd1_lt).size < USize.size
      unfold frames0 growFrames growFramesSlow
      split
      · next hlt =>
        have hmod : frames.usize.toNat = frames.size % USize.size := by simp [Array.usize]
        have hlt' : d1.toNat < frames.usize.toNat := USize.lt_iff_toNat_lt.mp hlt
        exact hbank_fsz d1.toNat (Nat.lt_of_lt_of_le (hmod ▸ hlt') (Nat.mod_le _ _))
      · rw [Array.uget]
        have hidx : d1.toNat = frames.size ∨ d1.toNat < frames.size := by
          rw [hd1_nat]; exact Nat.eq_or_lt_of_le hbank_f
        rcases hidx with heq | hlt
        · simp [Array.getElem_push, heq]
          exact nat_lt_usize_size (by decide)
        · simp [Array.getElem_push, hlt]
          exact hbank_fsz d1.toNat hlt
    let frames1 := frames0.uset d1 hi hd1_lt
    have hd0_lt1 : depth.toNat < frames1.size := by
      change depth.toNat < (frames0.uset d1 hi hd1_lt).size; simp [hd0_lt]
    have hd1_lt1 : d1.toNat < frames1.size := by
      change d1.toNat < (frames0.uset d1 hi hd1_lt).size; simp [hd1_lt]
    let frames2 := frames1.swap depth.toNat d1.toNat hd0_lt1 hd1_lt1
    let callee0 := acquireFrame cand callee.numSlots
    have hcal_ge : callee.numSlots.toNat * 8 ≤ callee0.size :=
      acquireFrame_size_ge cand callee.numSlots hcand_sz
    have hcal_lt : callee0.size < USize.size :=
      acquireFrame_size_lt cand callee.numSlots hcand_sz
    have hdst : Frame.SliceOk callee0 0 callee.arity :=
      VM.callee_slice_ok_of_size callee0 callee hcal_ge har'
    let calleeHi := Frame.copyArgsFast hi argBase callee0 0 callee.arity harg' hdst hhi hcal_lt
    let ctl0 := growCtl ctl depth
    have hctl_ge : (depth.toNat + 1) * 16 ≤ ctl0.size :=
      growCtl_size_ge hd_lt hbank_cmax
    have hctl_le : ctl0.size ≤ callBankMaxDepth.toNat * 16 :=
      growCtl_size_le hd_lt hbank_cmax
    let ctl1 := writeCtl ctl0 depth ((pc + 1).toUInt64 <<< 3) retBase retCount
      hd_lt hctl_ge hctl_le calleeSb
    (callee.entry.toUSize, calleeHi,
      { frames := frames2, ctl := ctl1, overflow := overflow,
        depth := d1, retCount := callee.retCount, sp := sp - calleeSb.toUInt64 })
  else
    CallBank.execCallOverflowFields fns pc hi frames ctl overflow depth retCount
      sp calleeSb fnIdx argBase retBase hhi hfn harg har

/-- Execute a `call` instruction against `CallBank` without per-function stack slabs (`#[]`). -/
@[expose, inline] public def CallBank.execCall (fns : Array FnInfo) (pc : USize)
    (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat) :
    USize × ByteArray × CallBank :=
  CallBank.execCallSp fns #[] pc hi bank fnIdx argBase retBase hhi hbank hfn harg har

public theorem readCtlSlotD_eq_slotGet {ctl : ByteArray} {slotIdx : Nat}
    (hs16 : slotIdx < 65536) (hbo : (slotIdx + 1) * 8 ≤ ctl.size)
    (hsz : ctl.size < USize.size) :
    readCtlSlotD ctl slotIdx =
      Frame.slotGet ctl (UInt16.ofNat slotIdx)
        (by unfold Frame.SlotOk; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hs16]
            exact Nat.lt_of_succ_le (by rw [Nat.succ_mul] at hbo; exact hbo))
        hsz := by
  unfold readCtlSlotD
  simp only [hs16, hbo, hsz, and_self, ↓reduceDIte]

public theorem readCtlRetBaseD_eq {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    readCtlRetBaseD ctl d.toNat = readCtlRetBase ctl d hd hctl hmax := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have hs1 : (d * 2 + 1).toUInt16 = UInt16.ofNat (2 * d.toNat + 1) := by
    apply UInt16.toNat.inj
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat',
      Nat.mod_eq_of_lt (ctl_slot1_lt_u16 (hmd ▸ hd))]
  unfold readCtlRetBaseD readCtlRetBase readCtlRetMeta
  rw [readCtlSlotD_eq_slotGet (ctl_slot1_lt_u16 (hmd ▸ hd)) (ctl_slot1_bytes_le hctl) hsz]
  congr 1
  simp only [hs1]

/-- Cold max-depth / overflow return helper for `CallBank.execRetSp` (handles both non-empty
`overflow` and flat pop at `depth == callBankMaxDepth`, keeping `execRetK` small). -/
@[expose, noinline] public def CallBank.execRetAtMaxDepthSp (fns : Array FnInfo)
    (fnStackBytes : Array UInt32) (pc : USize) (hi : ByteArray)
    (frames : Array ByteArray) (ctl : ByteArray) (overflow : List VM.SavedFrame)
    (depth : USize) (retCount : UInt16) (sp : UInt64) (resBase : Slot)
    (hhi : hi.size < USize.size)
    (hbank : CallBankOk ⟨frames, ctl, overflow, depth, retCount, sp⟩)
    (hmaxD : depth = callBankMaxDepth ∨ depth = callBankMaxDepth + 1)
    (hres : Frame.SliceOk hi resBase retCount)
    (hstk : match CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, sp⟩ with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase retCount) :
    USize × ByteArray × CallBank :=
  match h_ov : overflow with
  | saved :: rest =>
    have hs : saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount := by
      simpa [CallBank.toStack, h_ov] using hstk
    let callerHi := Frame.copyRetFast hi resBase saved.hi saved.retBase retCount
      hres hs.2 hhi hs.1
    let depth' := match rest with
      | [] => if depth != callBankMaxDepth then 0 else depth
      | _ :: _ => depth
    let spDelta := pcStackBytes fns fnStackBytes pc.toNat
    (saved.pc, callerHi,
      { frames := frames, ctl := ctl, overflow := rest,
        depth := depth', retCount := saved.retCount, sp := sp + spDelta.toUInt64 })
  | [] =>
    have hd_eq_max : depth = callBankMaxDepth := by
      rcases hmaxD with heq | hov
      · exact heq
      · exact False.elim (hbank.2.2.2.2.2.2.2.1 hov rfl)
    have hmd := callBankMaxDepth_toNat
    have hd_nat : depth.toNat = callBankMaxDepth.toNat := by rw [hd_eq_max]
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [hd_nat, Nat.le_refl, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
    have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
    have hpos : (0 : USize) < depth :=
      USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, hd_nat, hmd]; decide)
    let d1 : USize := depth - 1
    have hd1_nat : d1.toNat = depth.toNat - 1 := callBank_usize_sub1 hpos
    have hd_pos : 0 < depth.toNat := USize.lt_iff_toNat_lt.mp hpos
    have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat :=
      hd_nat ▸ (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one)
    have hd1_lt : d1.toNat < frames.size :=
      Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hbank_f
    have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]; exact hbank_c
    have hd_eq : depth.toNat = d1.toNat + 1 := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]
    let callerHi0 := frames.uget d1 hd1_lt
    let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
    let frames1 := frames.uset d1 parked hd1_lt
    have hd0_lt1 : depth.toNat < frames1.size := by
      change depth.toNat < (frames.uset d1 parked hd1_lt).size; simp [hbank_f]
    have hd1_lt1 : d1.toNat < frames1.size := by
      change d1.toNat < (frames.uset d1 parked hd1_lt).size; simp [hd1_lt]
    let frames2 := frames1.swap depth.toNat d1.toNat hd0_lt1 hd1_lt1
    let retPc := readCtlPc ctl d1 hd1_lt_max hctl_ge hbank_cmax
    let retMeta := readCtlRetMeta ctl d1 hd1_lt_max hctl_ge hbank_cmax
    let retBase := unpackRetBase retMeta
    let callerRc := unpackRetCount retMeta
    let spDelta := unpackSpDelta retMeta
    have hhead : callerHi0.size < USize.size ∧ Frame.SliceOk callerHi0 retBase retCount := by
      have hts : CallBank.toStack ⟨frames, ctl, [], depth, retCount, sp⟩ =
          ⟨readCtlPcD ctl d1.toNat, frames.getD d1.toNat ByteArray.empty,
            readCtlRetBaseD ctl d1.toNat, readCtlRetCountD ctl d1.toNat⟩ ::
            flatStack frames ctl d1.toNat := by
        simp only [CallBank.toStack, List.nil_append, hfd, hd_eq, flatStack]
      have hstk' := hstk
      rw [hts] at hstk'
      have hch : frames.getD d1.toNat ByteArray.empty = callerHi0 := by
        simp [callerHi0, Array.getD, Array.uget, hd1_lt]
      have hrb : readCtlRetBaseD ctl d1.toNat = retBase :=
        readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax
      simpa [hch, hrb] using hstk'
    let callerHi := Frame.copyRetFast hi resBase callerHi0 retBase retCount
      hres hhead.2 hhi hhead.1
    (retPc, callerHi,
      { frames := frames2, ctl := ctl, overflow := [],
        depth := d1, retCount := callerRc, sp := sp + spDelta.toUInt64 })

/-- Execute a `ret` instruction against `CallBank` via a single branch (`(depth - 1) < 16383`
simultaneously proves `0 < depth` and `overflow = []`), restoring `(retBase, retCount, spDelta)`
from `ctl` slot `2d + 1` and outlining `@[noinline] execRetAtMaxDepthSp`. -/
@[expose, noinline] public def CallBank.execRetSp (fns : Array FnInfo)
    (fnStackBytes : Array UInt32) (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount) :
    BankOut :=
  let ⟨frames, ctl, overflow, depth, retCount, sp⟩ := bank
  let d1 : USize := depth - 1
  if hd1 : d1 < callBankMaxDepth - 1 then
    have hfp := callBank_ret_fast_props hbank.1 hd1
    have hd_pos : 0 < depth.toNat := hfp.1
    have hd_lt_max : depth.toNat < callBankMaxDepth.toNat := hfp.2.1
    have hd1_nat : d1.toNat = depth.toNat - 1 := hfp.2.2
    have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 hd_lt_max
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [Nat.le_of_lt hd_lt_max, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
    have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
    have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat :=
      Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hd_lt_max
    have hd1_lt : d1.toNat < frames.size :=
      Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hbank_f
    have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]; exact hbank_c
    have hd_eq : depth.toNat = d1.toNat + 1 := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]
    let callerHi0 := frames.uget d1 hd1_lt
    let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
    let frames1 := frames.uset d1 parked hd1_lt
    have hd0_lt1 : depth.toNat < frames1.size := by
      change depth.toNat < (frames.uset d1 parked hd1_lt).size; simp [hbank_f]
    have hd1_lt1 : d1.toNat < frames1.size := by
      change d1.toNat < (frames.uset d1 parked hd1_lt).size; simp [hd1_lt]
    let frames2 := frames1.swap depth.toNat d1.toNat hd0_lt1 hd1_lt1
    let retPc := readCtlPc ctl d1 hd1_lt_max hctl_ge hbank_cmax
    let retMeta := readCtlRetMeta ctl d1 hd1_lt_max hctl_ge hbank_cmax
    let retBase := unpackRetBase retMeta
    let callerRc := unpackRetCount retMeta
    let spDelta := unpackSpDelta retMeta
    have hhead : callerHi0.size < USize.size ∧ Frame.SliceOk callerHi0 retBase retCount := by
      have hts : CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, sp⟩ =
          ⟨readCtlPcD ctl d1.toNat, frames.getD d1.toNat ByteArray.empty,
            readCtlRetBaseD ctl d1.toNat, readCtlRetCountD ctl d1.toNat⟩ ::
            flatStack frames ctl d1.toNat := by
        simp only [CallBank.toStack, hov_nil, List.nil_append, hfd, hd_eq, flatStack]
      have hstk' := hstk
      rw [hts] at hstk'
      have hch : frames.getD d1.toNat ByteArray.empty = callerHi0 := by
        simp [callerHi0, Array.getD, Array.uget, hd1_lt]
      have hrb : readCtlRetBaseD ctl d1.toNat = retBase :=
        readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax
      simpa [hch, hrb] using hstk'
    let callerHi := Frame.copyRetFast hi resBase callerHi0 retBase retCount
      hres hhead.2 hhi hhead.1
    .next retPc callerHi mem
      { frames := frames2, ctl := ctl, overflow := overflow,
        depth := d1, retCount := callerRc, sp := sp + spDelta.toUInt64 }
  else if hzero : depth == 0 then
    .done (Frame.readSlice hi resBase retCount hres hhi) mem
  else
    have hmaxD : depth = callBankMaxDepth ∨ depth = callBankMaxDepth + 1 :=
      callBank_depth_eq_max_or_ov hbank.1 hd1 (Bool.eq_false_iff.mpr hzero)
    let r := CallBank.execRetAtMaxDepthSp fns fnStackBytes pc hi frames ctl overflow
      depth retCount sp resBase hhi hbank hmaxD hres hstk
    .next r.1 r.2.1 mem r.2.2

/-- Execute a `ret` instruction against `CallBank` for `0`-slab functions (macro-kernels). -/
@[expose, noinline] public def CallBank.execRet (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount) :
    BankOut :=
  CallBank.execRetSp #[] #[] 0 hi mem bank resBase hhi hbank hres hstk

/-! ## 4b. Zero-Allocation Continuation-Passing Fast `call`/`ret` (`CALLBANK-FAST-1`) -/

/-- CPS wrapper around `CallBank.execCall` (hot packed dispatch uses `CallBank.execCallByteCPS`). -/
@[expose, inline] public def CallBank.execCallCPS {α : Type} (fns : @& Array FnInfo)
    (pc : USize) (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat)
    (k : (pc' : USize) → (hi' : ByteArray) → (bank' : CallBank) →
      CallBank.execCall fns pc hi bank fnIdx argBase retBase hhi hbank hfn harg har =
        (pc', hi', bank') → α) : α :=
  let r := CallBank.execCall fns pc hi bank fnIdx argBase retBase hhi hbank hfn harg har
  k r.1 r.2.1 r.2.2 rfl

private theorem k_call_unique {α : Type} {r : USize × ByteArray × CallBank}
    (k : (pc' : USize) → (hi' : ByteArray) → (bank' : CallBank) → r = (pc', hi', bank') → α)
    {p : USize} {h : ByteArray} {b : CallBank} (heq : r = (p, h, b)) :
    k p h b heq = k r.1 r.2.1 r.2.2 rfl := by
  cases r; cases heq; rfl

/-- Spec equation for `CallBank.execCallCPS`: invokes `k` on the exact triple returned by
`CallBank.execCall`. -/
public theorem CallBank.execCallCPS_eq {α : Type} (fns : Array FnInfo)
    (pc : USize) (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat)
    (k : (pc' : USize) → (hi' : ByteArray) → (bank' : CallBank) →
      CallBank.execCall fns pc hi bank fnIdx argBase retBase hhi hbank hfn harg har =
        (pc', hi', bank') → α) :
    let r := CallBank.execCall fns pc hi bank fnIdx argBase retBase hhi hbank hfn harg har
    CallBank.execCallCPS fns pc hi bank fnIdx argBase retBase hhi hbank hfn harg har k =
      k r.1 r.2.1 r.2.2 rfl :=
  rfl

/-- Zero-allocation CPS `ret` executor: single-branch `(depth - 1) < callBankMaxDepth - 1` (zero
`bank.overflow` load), zero-RC `Array.swap` (`lean_array_fswap`), direct `USize` byte-offset
`readCtlPcFast` / `readCtlRetMetaFast`, and `@[noinline] execRetAtMaxDepth` cold outlining. -/
@[expose, inline] public def CallBank.execRetCPS {α : Type} (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      CallBank.execRet hi mem bank resBase hhi hbank hres hstk = .done rs mem' → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      CallBank.execRet hi mem bank resBase hhi hbank hres hstk = .next pc' hi' mem' bank' → α) :
    α :=
  let ⟨frames, ctl, overflow, depth, retCount, sp⟩ := bank
  let d1 : USize := depth - 1
  if hd1 : d1 < callBankMaxDepth - 1 then
    have hfp := callBank_ret_fast_props hbank.1 hd1
    have hd_pos : 0 < depth.toNat := hfp.1
    have hd_lt_max : depth.toNat < callBankMaxDepth.toNat := hfp.2.1
    have hd1_nat : d1.toNat = depth.toNat - 1 := hfp.2.2
    have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 hd_lt_max
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [Nat.le_of_lt hd_lt_max, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
    have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
    have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat :=
      Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hd_lt_max
    have hd1_lt : d1.toNat < frames.size :=
      Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hbank_f
    have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]; exact hbank_c
    have hd_eq : depth.toNat = d1.toNat + 1 := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]
    let callerHi0 := frames.uget d1 hd1_lt
    let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
    let frames1 := frames.uset d1 parked hd1_lt
    have hd0_lt1 : depth.toNat < frames1.size := by
      change depth.toNat < (frames.uset d1 parked hd1_lt).size; simp [hbank_f]
    have hd1_lt1 : d1.toNat < frames1.size := by
      change d1.toNat < (frames.uset d1 parked hd1_lt).size; simp [hd1_lt]
    let frames2 := frames1.swap depth.toNat d1.toNat hd0_lt1 hd1_lt1
    let retPc := readCtlPcFast ctl d1 hd1_lt_max hctl_ge hbank_cmax
    let retMeta := readCtlRetMetaFast ctl d1 hd1_lt_max hctl_ge hbank_cmax
    let retBase := unpackRetBase retMeta
    let callerRc := unpackRetCount retMeta
    let spDelta := unpackSpDelta retMeta
    have hhead : callerHi0.size < USize.size ∧ Frame.SliceOk callerHi0 retBase retCount := by
      have hts : CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, sp⟩ =
          ⟨readCtlPcD ctl d1.toNat, frames.getD d1.toNat ByteArray.empty,
            readCtlRetBaseD ctl d1.toNat, readCtlRetCountD ctl d1.toNat⟩ ::
            flatStack frames ctl d1.toNat := by
        simp only [CallBank.toStack, hov_nil, List.nil_append, hfd, hd_eq, flatStack]
      have hstk' := hstk
      rw [hts] at hstk'
      have hch : frames.getD d1.toNat ByteArray.empty = callerHi0 := by
        simp [callerHi0, Array.getD, Array.uget, hd1_lt]
      have hrb : readCtlRetBaseD ctl d1.toNat = retBase := by
        dsimp only [retBase, retMeta]
        rw [readCtlRetMetaFast_eq]
        exact readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax
      simpa [hch, hrb] using hstk'
    let callerHi := Frame.copyRetFast hi resBase callerHi0 retBase retCount
      hres hhead.2 hhi hhead.1
    kNext retPc callerHi mem
      { frames := frames2, ctl := ctl, overflow := overflow,
        depth := d1, retCount := callerRc, sp := sp + spDelta.toUInt64 }
      (by
        unfold CallBank.execRet CallBank.execRetSp
        dsimp only [d1] at hd1 ⊢
        simp only [hd1, ↓reduceDIte]
        have hpcEq := readCtlPcFast_eq ctl d1 hd1_lt_max hctl_ge hbank_cmax
        have hmetaEq := readCtlRetMetaFast_eq ctl d1 hd1_lt_max hctl_ge hbank_cmax
        have hc : ∀ (p1 p2 : USize) (m1 m2 : UInt64) (ep : p1 = p2) (em : m1 = m2)
            (h1 : callerHi0.size < USize.size ∧
              Frame.SliceOk callerHi0 (unpackRetBase m1) retCount)
            (h2 : callerHi0.size < USize.size ∧
              Frame.SliceOk callerHi0 (unpackRetBase m2) retCount),
            BankOut.next p1 (Frame.copyRetFast hi resBase callerHi0 (unpackRetBase m1) retCount
              hres h1.2 hhi h1.1) mem
              { frames := frames2, ctl := ctl, overflow := overflow,
                depth := d1, retCount := unpackRetCount m1,
                sp := sp + (unpackSpDelta m1).toUInt64 } =
            BankOut.next p2 (Frame.copyRetFast hi resBase callerHi0 (unpackRetBase m2) retCount
              hres h2.2 hhi h2.1) mem
              { frames := frames2, ctl := ctl, overflow := overflow,
                depth := d1, retCount := unpackRetCount m2,
                sp := sp + (unpackSpDelta m2).toUInt64 } := by
          intro p1 p2 m1 m2 ep em _ _; subst ep; subst em; rfl
        exact hc _ _ _ _ hpcEq.symm hmetaEq.symm (hmetaEq ▸ hhead) hhead)
  else if hzero : depth == 0 then
    kDone (Frame.readSlice hi resBase retCount hres hhi) mem (by
      unfold CallBank.execRet CallBank.execRetSp
      dsimp only [d1] at hd1 ⊢; simp only [hd1, hzero, ↓reduceDIte])
  else
    have hmaxD : depth = callBankMaxDepth ∨ depth = callBankMaxDepth + 1 :=
      callBank_depth_eq_max_or_ov hbank.1 hd1 (Bool.eq_false_iff.mpr hzero)
    let r := CallBank.execRetAtMaxDepthSp #[] #[] 0 hi frames ctl overflow
      depth retCount sp resBase hhi hbank hmaxD hres hstk
    kNext r.1 r.2.1 mem r.2.2 (by
      unfold CallBank.execRet CallBank.execRetSp; dsimp only [d1] at hd1 ⊢
      simp only [hd1, hzero, Bool.false_eq_true, ↓reduceDIte]; rfl)

private theorem k_ret_done_unique {α : Type} {o : BankOut}
    (kDone : (rs : List UInt64) → (m : ByteArray) → o = .done rs m → α)
    (kNext : (p : USize) → (h m : ByteArray) → (b : CallBank) → o = .next p h m b → α)
    {rs : List UInt64} {m : ByteArray} (heq : o = .done rs m) :
    kDone rs m heq =
      @BankOut.casesOn (fun x => o = x → α) o
        (fun rs m h => kDone rs m h) (fun p h' m b h => kNext p h' m b h) rfl := by
  subst heq; rfl

private theorem k_ret_next_unique {α : Type} {o : BankOut}
    (kDone : (rs : List UInt64) → (m : ByteArray) → o = .done rs m → α)
    (kNext : (p : USize) → (h m : ByteArray) → (b : CallBank) → o = .next p h m b → α)
    {p : USize} {h m : ByteArray} {b : CallBank} (heq : o = .next p h m b) :
    kNext p h m b heq =
      @BankOut.casesOn (fun x => o = x → α) o
        (fun rs m h => kDone rs m h) (fun p h' m b h => kNext p h' m b h) rfl := by
  subst heq; rfl

/-- Spec equation for `CallBank.execRetCPS`: matches `CallBank.execRet` identically on both
`.done` and `.next`. -/
public theorem CallBank.execRetCPS_eq {α : Type} (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      CallBank.execRet hi mem bank resBase hhi hbank hres hstk = .done rs mem' → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      CallBank.execRet hi mem bank resBase hhi hbank hres hstk = .next pc' hi' mem' bank' → α) :
    CallBank.execRetCPS hi mem bank resBase hhi hbank hres hstk kDone kNext =
      @BankOut.casesOn (fun x => CallBank.execRet hi mem bank resBase hhi hbank hres hstk = x → α)
        (CallBank.execRet hi mem bank resBase hhi hbank hres hstk)
        (fun rs mem' hret => kDone rs mem' hret)
        (fun pc' hi' mem' bank' hret => kNext pc' hi' mem' bank' hret) rfl := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  unfold CallBank.execRetCPS
  dsimp only
  split
  · exact k_ret_next_unique kDone kNext _
  · split
    · exact k_ret_done_unique kDone kNext _
    · exact k_ret_next_unique kDone kNext _

public theorem callBank_pcByte_add8_eq_shl3 {pcByte : USize}
    (hpcB : pcByte = (pcByte >>> 3) * 8) (hlt : pcByte.toNat + 8 < 2 ^ 32) :
    (pcByte + 8).toUInt64 = (((pcByte >>> 3) + 1).toUInt64 <<< 3) := by
  have h1 := usize_lit_toNat 1 (by decide)
  have h3 := usize_lit_toNat 3 (by decide)
  have h8 := usize_lit_toNat 8 (by decide)
  have h3mod : 3 % System.Platform.numBits = 3 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hshr : (pcByte >>> 3).toNat = pcByte.toNat / 8 := by
    rw [USize.toNat_shiftRight, h3, h3mod, Nat.shiftRight_eq_div_pow]
  have hpc_lt : pcByte.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) hlt
  have hmul : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    have h := congrArg USize.toNat hpcB
    have hdm : (pcByte >>> 3).toNat * 8 < USize.size := nat_lt_usize_size
      (Nat.lt_of_le_of_lt (hshr.symm ▸ Nat.div_mul_le_self pcByte.toNat 8) hpc_lt)
    rw [USize.toNat_mul, h8, Nat.mod_eq_of_lt hdm] at h
    exact h.symm
  have hadd8 : (pcByte + 8).toNat = pcByte.toNat + 8 := by
    rw [USize.toNat_add, h8, Nat.mod_eq_of_lt (nat_lt_usize_size hlt)]
  have hadd1 : ((pcByte >>> 3) + 1).toNat = (pcByte >>> 3).toNat + 1 := by
    have hshr1 : (pcByte >>> 3).toNat + 1 < USize.size := nat_lt_usize_size
      (Nat.lt_of_le_of_lt
        (Nat.add_le_add (hshr.symm ▸ Nat.div_le_self pcByte.toNat 8) (by decide : 1 ≤ 8)) hlt)
    rw [USize.toNat_add, h1, Nat.mod_eq_of_lt hshr1]
  apply UInt64.toNat.inj
  have hm3 : (3 : UInt64).toNat % 64 = 3 := by decide
  rw [USize.toNat_toUInt64, hadd8, UInt64.toNat_shiftLeft, USize.toNat_toUInt64, hadd1,
    hm3, Nat.shiftLeft_eq]
  have hpow : (2 : Nat) ^ 3 = 8 := by decide
  have hsum : ((pcByte >>> 3).toNat + 1) * 8 = pcByte.toNat + 8 := by
    rw [Nat.add_mul, Nat.one_mul, hmul]
  rw [hpow, hsum, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]

public theorem readCtlPcByteFast_eq_shl3 {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (halign : (readCtlSlotD ctl (2 * d.toNat)).toNat % 8 = 0) :
    readCtlPcByteFast ctl d hd hctl hmax = readCtlPc ctl d hd hctl hmax <<< 3 := by
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have h0 := ctl_off0_eq hd
  have hs0 : (d * 2).toUInt16 = UInt16.ofNat (2 * d.toNat) := by
    apply UInt16.toNat.inj
    rw [callBank_slot0_toNat hd, UInt16.toNat_ofNat',
      Nat.mod_eq_of_lt (ctl_slot0_lt_u16 (hmd ▸ hd))]
  have hslotEq : Frame.slotGet ctl (d * 2).toUInt16 (ctl_slot0_ok hd hctl) hsz =
      readCtlSlotD ctl (2 * d.toNat) := by
    rw [readCtlSlotD_eq_slotGet (ctl_slot0_lt_u16 (hmd ▸ hd)) (ctl_slot0_bytes_le hctl) hsz]
    simp only [hs0]
  have hldEq : readCtlPcByteFast ctl d hd hctl hmax =
      (Frame.slotGet ctl (d * 2).toUInt16 (ctl_slot0_ok hd hctl) hsz).toUSize := by
    unfold readCtlPcByteFast Frame.slotGet
    have hc : ∀ (o o' : USize) (e : o = o') (p : o.toNat + 7 < ctl.size)
        (p' : o'.toNat + 7 < ctl.size),
        (ld8 ctl o p hsz).toUSize = (ld8 ctl o' p' hsz).toUSize := by
      intro o o' e _ _; subst e; rfl
    exact hc _ _ h0 _ _
  rw [hldEq]; unfold readCtlPc
  let w := Frame.slotGet ctl (d * 2).toUInt16 (ctl_slot0_ok hd hctl) hsz
  have hw8 : w.toNat % 8 = 0 := by dsimp only [w]; rw [hslotEq]; exact halign
  change w.toUSize = (w >>> 3).toUSize <<< 3
  have h3 := usize_lit_toNat 3 (by decide)
  have h3mod : 3 % System.Platform.numBits = 3 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hm3 : (3 : UInt64).toNat % 64 = 3 := by decide
  apply USize.toNat.inj
  rw [UInt64.toNat_toUSize, USize.toNat_shiftLeft, UInt64.toNat_toUSize, UInt64.toNat_shiftRight,
    hm3, h3, h3mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hpow : (2 : Nat) ^ 3 = 8 := by decide
  rw [hpow]
  have hmul_mod : (w.toNat / 8 % USize.size) * 8 % USize.size = (w.toNat / 8 * 8) % USize.size := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hdiv : w.toNat / 8 * 8 = w.toNat := by
    have h := Nat.div_add_mod w.toNat 8
    rw [hw8, Nat.add_zero, Nat.mul_comm] at h
    exact h
  change w.toNat % USize.size = (w.toNat / 8 % USize.size * 8) % USize.size
  rw [hmul_mod, hdiv]

/-- Zero-shift byte-scaled CPS `call` executor for `Pack64VMStep.CallBank.execCallK`: writes
pre-scaled `(pcByte + 8).toUInt64` and `calleeSb` directly to `ctl`, subtracts `calleeSb` from
`bank.sp`, reuses `overflow` untouched, and uses zero-RC `Array.swap`. -/
@[expose, inline] public def CallBank.execCallSpByteCPS {α : Type} (fns : @& Array FnInfo)
    (fnStackBytes : @& Array UInt32)
    (pcByte : USize) (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hpcB : pcByte = (pcByte >>> 3) * 8) (hlt : pcByte.toNat + 8 < 2 ^ 32)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat)
    (k : (pc' : USize) → (hi' : ByteArray) → (bank' : CallBank) →
      CallBank.execCallSp fns fnStackBytes (pcByte >>> 3) hi bank fnIdx argBase retBase
        hhi hbank hfn harg har = (pc', hi', bank') → α) : α :=
  let calleeSb : UInt32 := fnStackBytes.getD fnIdx.toNat 0
  let ⟨frames, ctl, overflow, depth, retCount, sp⟩ := bank
  if hd : depth < callBankMaxDepth then
    let callee := fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn)
    have hcal : callee = fns[fnIdx.toNat]'hfn := by
      simp only [callee, Array.uget, UInt32.toNat_toUSize]
    have harg' : Frame.SliceOk hi argBase callee.arity := hcal ▸ harg
    have har' : callee.arity.toNat ≤ callee.numSlots.toNat := hcal ▸ har
    have hd_lt : depth.toNat < callBankMaxDepth.toNat := USize.lt_iff_toNat_lt.mp hd
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [Nat.le_of_lt hd_lt, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
    have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
    let d1 : USize := depth + 1
    have hd1_nat : d1.toNat = depth.toNat + 1 := callBank_usize_add1 hd_lt
    let frames0 := growFrames frames d1
    have hd1_lt : d1.toNat < frames0.size := by
      unfold frames0 growFrames growFramesSlow
      split
      · next hlt' =>
        have hmod : frames.usize.toNat = frames.size % USize.size := by simp [Array.usize]
        have hlt'' : d1.toNat < frames.usize.toNat := USize.lt_iff_toNat_lt.mp hlt'
        exact Nat.lt_of_lt_of_le (hmod ▸ hlt'') (Nat.mod_le _ _)
      · rw [Array.size_push, hd1_nat]; exact Nat.add_lt_add_right hbank_f 1
    have hd0_lt : depth.toNat < frames0.size :=
      Nat.lt_trans (Nat.lt_add_one depth.toNat) (hd1_nat ▸ hd1_lt)
    let cand := frames0.uget d1 hd1_lt
    have hcand_sz : cand.size < USize.size := by
      change (frames0.uget d1 hd1_lt).size < USize.size
      unfold frames0 growFrames growFramesSlow
      split
      · next hlt' =>
        have hmod : frames.usize.toNat = frames.size % USize.size := by simp [Array.usize]
        have hlt'' : d1.toNat < frames.usize.toNat := USize.lt_iff_toNat_lt.mp hlt'
        exact hbank_fsz d1.toNat (Nat.lt_of_lt_of_le (hmod ▸ hlt'') (Nat.mod_le _ _))
      · rw [Array.uget]
        have hidx : d1.toNat = frames.size ∨ d1.toNat < frames.size := by
          rw [hd1_nat]; exact Nat.eq_or_lt_of_le hbank_f
        rcases hidx with heq | hlt'
        · simp [Array.getElem_push, heq]
          exact nat_lt_usize_size (by decide)
        · rw [Array.getElem_push_lt hlt']
          exact hbank_fsz d1.toNat hlt'
    let frames1 := frames0.uset d1 hi hd1_lt
    have hd0_lt1 : depth.toNat < frames1.size := by
      change depth.toNat < (frames0.uset d1 hi hd1_lt).size; simp [hd0_lt]
    have hd1_lt1 : d1.toNat < frames1.size := by
      change d1.toNat < (frames0.uset d1 hi hd1_lt).size; simp [hd1_lt]
    let frames2 := frames1.swap depth.toNat d1.toNat hd0_lt1 hd1_lt1
    let callee0 := acquireFrame cand callee.numSlots
    have hcal_ge : callee.numSlots.toNat * 8 ≤ callee0.size :=
      acquireFrame_size_ge cand callee.numSlots hcand_sz
    have hcal_lt : callee0.size < USize.size :=
      acquireFrame_size_lt cand callee.numSlots hcand_sz
    have hdst : Frame.SliceOk callee0 0 callee.arity :=
      VM.callee_slice_ok_of_size callee0 callee hcal_ge har'
    let calleeHi := Frame.copyArgsFast hi argBase callee0 0 callee.arity harg' hdst hhi hcal_lt
    let ctl0 := growCtl ctl depth
    have hctl_ge : (depth.toNat + 1) * 16 ≤ ctl0.size :=
      growCtl_size_ge hd_lt hbank_cmax
    have hctl_le : ctl0.size ≤ callBankMaxDepth.toNat * 16 :=
      growCtl_size_le hd_lt hbank_cmax
    let ctl1 := writeCtlFast ctl0 depth (pcByte + 8).toUInt64 retBase retCount
      hd_lt hctl_ge hctl_le calleeSb
    k callee.entry.toUSize calleeHi
      { frames := frames2, ctl := ctl1, overflow := overflow,
        depth := d1, retCount := callee.retCount, sp := sp - calleeSb.toUInt64 }
      (by
        unfold CallBank.execCallSp
        simp only [hd, ↓reduceDIte]
        dsimp only [ctl1]
        rw [writeCtlFast_eq (spDelta := calleeSb), callBank_pcByte_add8_eq_shl3 hpcB hlt])
  else
    let r := CallBank.execCallOverflowFields fns (pcByte >>> 3) hi frames ctl overflow depth
      retCount sp calleeSb fnIdx argBase retBase hhi hfn harg har
    k r.1 r.2.1 r.2.2 (by
      unfold CallBank.execCallSp; simp only [hd, ↓reduceDIte]; rfl)

/-- Spec equation for `CallBank.execCallSpByteCPS`. -/
public theorem CallBank.execCallSpByteCPS_eq {α : Type} (fns : Array FnInfo)
    (fnStackBytes : Array UInt32)
    (pcByte : USize) (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hpcB : pcByte = (pcByte >>> 3) * 8) (hlt : pcByte.toNat + 8 < 2 ^ 32)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat)
    (k : (pc' : USize) → (hi' : ByteArray) → (bank' : CallBank) →
      CallBank.execCallSp fns fnStackBytes (pcByte >>> 3) hi bank fnIdx argBase retBase
        hhi hbank hfn harg har = (pc', hi', bank') → α) :
    let r := CallBank.execCallSp fns fnStackBytes (pcByte >>> 3) hi bank fnIdx argBase retBase
      hhi hbank hfn harg har
    CallBank.execCallSpByteCPS fns fnStackBytes pcByte hi bank fnIdx argBase retBase
      hhi hbank hpcB hlt hfn harg har k = k r.1 r.2.1 r.2.2 rfl := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  unfold CallBank.execCallSpByteCPS
  dsimp only
  split <;> exact k_call_unique k _

/-- Zero-shift byte-scaled CPS `ret` executor for `Pack64VMStep.CallBank.execRetK`: reads
pre-scaled `retPcByte` and `spDelta` directly from `ctl`, restores `bank.sp`, reuses `overflow`
untouched, and outlines `execRetAtMaxDepthSp`. -/
@[expose, inline] public def CallBank.execRetSpByteCPS {α : Type} (fns : @& Array FnInfo)
    (fnStackBytes : @& Array UInt32) (pcByte : USize) (hi mem : ByteArray)
    (bank : CallBank) (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
        hhi hbank hres hstk = .done rs mem' → α)
    (kNext : (pcByte' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      (∃ pc' : USize, pcByte' = pc' <<< 3 ∧
        CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
          hhi hbank hres hstk = .next pc' hi' mem' bank') → α) :
    α :=
  let ⟨frames, ctl, overflow, depth, retCount, sp⟩ := bank
  let d1 : USize := depth - 1
  if hd1 : d1 < callBankMaxDepth - 1 then
    have hfp := callBank_ret_fast_props hbank.1 hd1
    have hd_pos : 0 < depth.toNat := hfp.1
    have hd_lt_max : depth.toNat < callBankMaxDepth.toNat := hfp.2.1
    have hd1_nat : d1.toNat = depth.toNat - 1 := hfp.2.2
    have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 hd_lt_max
    have hfd : flatDepth depth = depth.toNat := by
      unfold flatDepth; simp only [Nat.le_of_lt hd_lt_max, ↓reduceIte]
    have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
    have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
    have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
    have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat :=
      Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hd_lt_max
    have hd1_lt : d1.toNat < frames.size :=
      Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hbank_f
    have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]; exact hbank_c
    have hd_eq : depth.toNat = d1.toNat + 1 := by
      rw [hd1_nat, Nat.sub_add_cancel hd_pos]
    have halign : (readCtlSlotD ctl (2 * d1.toNat)).toNat % 8 = 0 :=
      hbank.2.2.2.2.2.2.2.2 d1.toNat (by rw [hfd, hd1_nat]; exact Nat.sub_lt hd_pos Nat.zero_lt_one)
    let callerHi0 := frames.uget d1 hd1_lt
    let parked := if hi.usize ≤ callBankMaxCachedBytes then hi else ByteArray.empty
    let frames1 := frames.uset d1 parked hd1_lt
    have hd0_lt1 : depth.toNat < frames1.size := by
      change depth.toNat < (frames.uset d1 parked hd1_lt).size; simp [hbank_f]
    have hd1_lt1 : d1.toNat < frames1.size := by
      change d1.toNat < (frames.uset d1 parked hd1_lt).size; simp [hd1_lt]
    let frames2 := frames1.swap depth.toNat d1.toNat hd0_lt1 hd1_lt1
    let retPcByte := readCtlPcByteFast ctl d1 hd1_lt_max hctl_ge hbank_cmax
    let retMeta := readCtlRetMetaFast ctl d1 hd1_lt_max hctl_ge hbank_cmax
    let retBase := unpackRetBase retMeta
    let callerRc := unpackRetCount retMeta
    let spDelta := unpackSpDelta retMeta
    have hhead : callerHi0.size < USize.size ∧ Frame.SliceOk callerHi0 retBase retCount := by
      have hts : CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, sp⟩ =
          ⟨readCtlPcD ctl d1.toNat, frames.getD d1.toNat ByteArray.empty,
            readCtlRetBaseD ctl d1.toNat, readCtlRetCountD ctl d1.toNat⟩ ::
            flatStack frames ctl d1.toNat := by
        simp only [CallBank.toStack, hov_nil, List.nil_append, hfd, hd_eq, flatStack]
      have hstk' := hstk
      rw [hts] at hstk'
      have hch : frames.getD d1.toNat ByteArray.empty = callerHi0 := by
        simp [callerHi0, Array.getD, Array.uget, hd1_lt]
      have hrb : readCtlRetBaseD ctl d1.toNat = retBase := by
        dsimp only [retBase, retMeta]
        rw [readCtlRetMetaFast_eq]
        exact readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax
      simpa [hch, hrb] using hstk'
    let callerHi := Frame.copyRetFast hi resBase callerHi0 retBase retCount
      hres hhead.2 hhi hhead.1
    kNext retPcByte callerHi mem
      { frames := frames2, ctl := ctl, overflow := overflow,
        depth := d1, retCount := callerRc, sp := sp + spDelta.toUInt64 }
      ⟨readCtlPc ctl d1 hd1_lt_max hctl_ge hbank_cmax,
        readCtlPcByteFast_eq_shl3 hd1_lt_max hctl_ge hbank_cmax halign, by
        unfold CallBank.execRetSp
        dsimp only [d1] at hd1 ⊢
        simp only [hd1, ↓reduceDIte]
        have hmetaEq := readCtlRetMetaFast_eq ctl d1 hd1_lt_max hctl_ge hbank_cmax
        have hc : ∀ (m1 m2 : UInt64) (em : m1 = m2)
            (h1 : callerHi0.size < USize.size ∧
              Frame.SliceOk callerHi0 (unpackRetBase m1) retCount)
            (h2 : callerHi0.size < USize.size ∧
              Frame.SliceOk callerHi0 (unpackRetBase m2) retCount),
            BankOut.next (readCtlPc ctl d1 hd1_lt_max hctl_ge hbank_cmax)
              (Frame.copyRetFast hi resBase callerHi0 (unpackRetBase m1) retCount
                hres h1.2 hhi h1.1) mem
              { frames := frames2, ctl := ctl, overflow := overflow,
                depth := d1, retCount := unpackRetCount m1,
                sp := sp + (unpackSpDelta m1).toUInt64 } =
            BankOut.next (readCtlPc ctl d1 hd1_lt_max hctl_ge hbank_cmax)
              (Frame.copyRetFast hi resBase callerHi0 (unpackRetBase m2) retCount
                hres h2.2 hhi h2.1) mem
              { frames := frames2, ctl := ctl, overflow := overflow,
                depth := d1, retCount := unpackRetCount m2,
                sp := sp + (unpackSpDelta m2).toUInt64 } := by
          intro m1 m2 em _ _; subst em; rfl
        exact hc _ _ hmetaEq.symm (hmetaEq ▸ hhead) hhead⟩
  else if hzero : depth == 0 then
    kDone (Frame.readSlice hi resBase retCount hres hhi) mem (by
      unfold CallBank.execRetSp; dsimp only [d1] at hd1 ⊢; simp only [hd1, hzero, ↓reduceDIte])
  else
    have hmaxD : depth = callBankMaxDepth ∨ depth = callBankMaxDepth + 1 :=
      callBank_depth_eq_max_or_ov hbank.1 hd1 (Bool.eq_false_iff.mpr hzero)
    let r := CallBank.execRetAtMaxDepthSp fns fnStackBytes (pcByte >>> 3) hi frames ctl overflow
      depth retCount sp resBase hhi hbank hmaxD hres hstk
    kNext (r.1 <<< 3) r.2.1 mem r.2.2 ⟨r.1, rfl, by
      unfold CallBank.execRetSp; dsimp only [d1] at hd1 ⊢
      simp only [hd1, hzero, Bool.false_eq_true, ↓reduceDIte]; rfl⟩

private theorem k_ret_byte_done_unique {α : Type} {o : BankOut}
    (kDone : (rs : List UInt64) → (m : ByteArray) → o = .done rs m → α)
    (kNext : (pb : USize) → (h m : ByteArray) → (b : CallBank) →
      (∃ p : USize, pb = p <<< 3 ∧ o = .next p h m b) → α)
    {rs : List UInt64} {m : ByteArray} (heq : o = .done rs m) :
    kDone rs m heq =
      @BankOut.casesOn (fun x => o = x → α) o
        (fun rs m h => kDone rs m h)
        (fun p h' m b h => kNext (p <<< 3) h' m b ⟨p, rfl, h⟩) rfl := by
  subst heq; rfl

private theorem k_ret_byte_next_unique {α : Type} {o : BankOut}
    (kDone : (rs : List UInt64) → (m : ByteArray) → o = .done rs m → α)
    (kNext : (pb : USize) → (h m : ByteArray) → (b : CallBank) →
      (∃ p : USize, pb = p <<< 3 ∧ o = .next p h m b) → α)
    {pb : USize} {h m : ByteArray} {b : CallBank}
    (hex : ∃ p : USize, pb = p <<< 3 ∧ o = .next p h m b) :
    kNext pb h m b hex =
      @BankOut.casesOn (fun x => o = x → α) o
        (fun rs m h => kDone rs m h)
        (fun p h' m b h => kNext (p <<< 3) h' m b ⟨p, rfl, h⟩) rfl := by
  rcases hex with ⟨p, rfl, heq⟩; subst heq; rfl

/-- Spec equation for `CallBank.execRetSpByteCPS`. -/
public theorem CallBank.execRetSpByteCPS_eq {α : Type} (fns : Array FnInfo)
    (fnStackBytes : Array UInt32) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (resBase : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
        hhi hbank hres hstk = .done rs mem' → α)
    (kNext : (pcByte' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      (∃ pc' : USize, pcByte' = pc' <<< 3 ∧
        CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
          hhi hbank hres hstk = .next pc' hi' mem' bank') → α) :
    CallBank.execRetSpByteCPS fns fnStackBytes pcByte hi mem bank resBase
        hhi hbank hres hstk kDone kNext =
      @BankOut.casesOn
        (fun x => CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
          hhi hbank hres hstk = x → α)
        (CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
          hhi hbank hres hstk)
        (fun rs mem' hret => kDone rs mem' hret)
        (fun pc' hi' mem' bank' hret => kNext (pc' <<< 3) hi' mem' bank' ⟨pc', rfl, hret⟩) rfl := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  unfold CallBank.execRetSpByteCPS
  dsimp only
  split
  · exact k_ret_byte_next_unique kDone kNext _
  · split
    · exact k_ret_byte_done_unique kDone kNext _
    · exact k_ret_byte_next_unique kDone kNext _

private theorem nat_le2_cases {n : Nat} (h : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ m =>
    cases m with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k =>
      cases k with
      | zero => exact Or.inr (Or.inr rfl)
      | succ j =>
        exact False.elim
          (Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

private theorem nat_le1_cases {n : Nat} (h : n ≤ 1) : n = 1 ∨ n = 0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ m =>
    cases m with
    | zero => exact Or.inl rfl
    | succ j => exact False.elim (Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ h))

private theorem u16_sub1_le2_imp {a : UInt16} (h : (a - 1) ≤ 2) :
    a = 1 ∨ a = 2 ∨ a = 3 := by
  have hle : (a - 1).toNat ≤ (2 : UInt16).toNat := UInt16.le_iff_toNat_le.mp h
  cases ha : a.toNat with
  | zero =>
    have h0 : a = 0 := UInt16.toNat.inj ha
    subst h0; exact absurd hle (by decide)
  | succ n =>
    have h1le : (1 : UInt16) ≤ a :=
      UInt16.le_iff_toNat_le.mpr (ha.symm ▸ Nat.succ_le_succ (Nat.zero_le n))
    rw [UInt16.toNat_sub_of_le a 1 h1le, ha, show (1 : UInt16).toNat = 1 from rfl,
      show (2 : UInt16).toNat = 2 from rfl, Nat.succ_sub_one] at hle
    rcases nat_le2_cases hle with rfl | rfl | rfl
    · exact Or.inl (UInt16.toNat.inj ha)
    · exact Or.inr (Or.inl (UInt16.toNat.inj ha))
    · exact Or.inr (Or.inr (UInt16.toNat.inj ha))

private theorem u16_le1_imp {a : UInt16} (h : a ≤ 1) : a = 1 ∨ a = 0 := by
  have hle : a.toNat ≤ (1 : UInt16).toNat := UInt16.le_iff_toNat_le.mp h
  rw [show (1 : UInt16).toNat = 1 from rfl] at hle
  rcases nat_le1_cases hle with h1' | h0'
  · exact Or.inl (UInt16.toNat.inj h1')
  · exact Or.inr (UInt16.toNat.inj h0')

public theorem fnStackBytes_getD_eq_zero {fsb : Array UInt32}
    (h : fsb.isEmpty = true) (i : Nat) : fsb.getD i 0 = 0 := by
  have hsz : fsb.size = 0 := by unfold Array.isEmpty at h; exact beq_iff_eq.mp h
  simp [Array.getD, hsz]

private theorem copyArgsFast_1_eq (hi callee0 : ByteArray) (argBase : Slot)
    (harg : Frame.SliceOk hi argBase 1) (hdst : Frame.SliceOk callee0 0 1)
    (hhi : hi.size < USize.size) (hcal : callee0.size < USize.size) :
    let sOff := Frame.slotOff argBase
    let v0 := ld8 hi sOff
      (by rw [Frame.slotOff_toNat]; exact by simpa using harg.2 0 (by decide)) hhi
    let dOff := Frame.slotOff 0
    Frame.copyArgsFast hi argBase callee0 0 1 harg hdst hhi hcal =
      st8 callee0 dOff v0
        (by rw [Frame.slotOff_toNat]; exact by simpa using hdst.2 0 (by decide)) hcal := by
  rw [Frame.copyArgsFast_eq, ← Frame.copyRetFast_eq]; rfl

private theorem copyArgsFast_2_eq (hi callee0 : ByteArray) (argBase : Slot)
    (harg : Frame.SliceOk hi argBase 2) (hdst : Frame.SliceOk callee0 0 2)
    (hhi : hi.size < USize.size) (hcal : callee0.size < USize.size) :
    let sOff := Frame.slotOff argBase
    let v0 := ld8 hi sOff
      (by rw [Frame.slotOff_toNat]; exact by simpa using harg.2 0 (by decide)) hhi
    let v1 := ld8 hi (sOff + 8)
      (Frame.copyWordU_off_ok harg (k := 1) (by decide) Frame.usize_8_toNat) hhi
    let dOff := Frame.slotOff 0
    let d0 := st8 callee0 dOff v0
      (by rw [Frame.slotOff_toNat]; exact by simpa using hdst.2 0 (by decide)) hcal
    have hsz0 : d0.size = callee0.size := by unfold d0 st8; exact ByteArray.size_usetUInt64LE ..
    Frame.copyArgsFast hi argBase callee0 0 2 harg hdst hhi hcal =
      st8 d0 (dOff + 8) v1
        (Frame.copyWordU_off_ok_sz hsz0 hdst (k := 1) (by decide) Frame.usize_8_toNat)
        (by rw [hsz0]; exact hcal) := by
  rfl

private theorem copyArgsFast_3_eq (hi callee0 : ByteArray) (argBase : Slot)
    (harg : Frame.SliceOk hi argBase 3) (hdst : Frame.SliceOk callee0 0 3)
    (hhi : hi.size < USize.size) (hcal : callee0.size < USize.size) :
    let sOff := Frame.slotOff argBase
    let v0 := ld8 hi sOff
      (by rw [Frame.slotOff_toNat]; exact by simpa using harg.2 0 (by decide)) hhi
    let v1 := ld8 hi (sOff + 8)
      (Frame.copyWordU_off_ok harg (k := 1) (by decide) Frame.usize_8_toNat) hhi
    let v2 := ld8 hi (sOff + 16)
      (Frame.copyWordU_off_ok harg (k := 2) (by decide) Frame.usize_16_toNat) hhi
    let dOff := Frame.slotOff 0
    let d0 := st8 callee0 dOff v0
      (by rw [Frame.slotOff_toNat]; exact by simpa using hdst.2 0 (by decide)) hcal
    have hsz0 : d0.size = callee0.size := by unfold d0 st8; exact ByteArray.size_usetUInt64LE ..
    let d1b := st8 d0 (dOff + 8) v1
      (Frame.copyWordU_off_ok_sz hsz0 hdst (k := 1) (by decide) Frame.usize_8_toNat)
      (by rw [hsz0]; exact hcal)
    have hsz1 : d1b.size = callee0.size :=
      (by unfold d1b st8; exact ByteArray.size_usetUInt64LE .. :
        d1b.size = d0.size).trans hsz0
    Frame.copyArgsFast hi argBase callee0 0 3 harg hdst hhi hcal =
      st8 d1b (dOff + 16) v2
        (Frame.copyWordU_off_ok_sz hsz1 hdst (k := 2) (by decide) Frame.usize_16_toNat)
        (by rw [hsz1]; exact hcal) := by
  rfl

/-- Ultra-lean inline `call` fast path (`!stackActive`, flat depth, pre-allocated `frames`/`ctl`,
`arity ∈ {1, 2, 3}`, unpacks `bank` before branching for zero `lean_inc`/`lean_dec` on exclusive
`CallBank` reuse, and loads args before `frames.uset` for zero `lean_inc`/`lean_dec` on `hi`);
routes all cold cases (`stackActive`, growth, overflow, rare arity) to `kSlow`. -/
@[expose, inline] public def CallBank.execCallFastByteCPS {α : Type} (fns : @& Array FnInfo)
    {fnStackBytes : Array UInt32} (stackActive : Bool) (hsa : stackActive = !fnStackBytes.isEmpty)
    (pcByte pcNext : USize) (hpcNext : pcNext = pcByte + 8)
    (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hpcB : pcByte = (pcByte >>> 3) * 8) (hlt : pcByte.toNat + 8 < 2 ^ 32)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat)
    (kSlow : (frames : Array ByteArray) → (ctl : ByteArray) → (overflow : List VM.SavedFrame) →
      (depth : USize) → (retCount : UInt16) → (sp : UInt64) →
      ({ frames := frames, ctl := ctl, overflow := overflow,
         depth := depth, retCount := retCount, sp := sp } : CallBank) = bank → α)
    (kNext : (pc' : USize) → (hi' : ByteArray) → (bank' : CallBank) →
      CallBank.execCallSp fns fnStackBytes (pcByte >>> 3) hi bank fnIdx argBase retBase
        hhi hbank hfn harg har = (pc', hi', bank') → α) : α :=
  match bank, hbank, kSlow, kNext with
  | ⟨frames, ctl, overflow, depth, retCount, sp⟩, hbank, kSlow, kNext =>
    let callee := fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn)
    if hfast : !stackActive && depth < callBankMaxDepth &&
        (depth + 1) < frames.usize && ((depth + 1) * 16) ≤ ctl.usize &&
        (callee.arity - 1) ≤ 2 then
      have hfp : stackActive = false ∧ depth < callBankMaxDepth ∧
          (depth + 1) < frames.usize ∧ ((depth + 1) * 16) ≤ ctl.usize ∧
          (callee.arity = 1 ∨ callee.arity = 2 ∨ callee.arity = 3) := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hfast
        exact ⟨hfast.1.1.1.1, hfast.1.1.1.2, hfast.1.1.2, hfast.1.2, u16_sub1_le2_imp hfast.2⟩
      have hcal : callee = fns[fnIdx.toNat]'hfn := by
        simp only [callee, Array.uget, UInt32.toNat_toUSize]
      have harg' : Frame.SliceOk hi argBase callee.arity := hcal ▸ harg
      have har' : callee.arity.toNat ≤ callee.numSlots.toNat := hcal ▸ har
      have hsb0 : fnStackBytes.getD fnIdx.toNat 0 = 0 := by
        apply fnStackBytes_getD_eq_zero
        have h1 : (!fnStackBytes.isEmpty) = false := hsa.symm.trans hfp.1
        cases he : fnStackBytes.isEmpty <;> simp [he] at h1 ⊢
      have hd : depth < callBankMaxDepth := hfp.2.1
      have hd_lt : depth.toNat < callBankMaxDepth.toNat := USize.lt_iff_toNat_lt.mp hd
      have hfd : flatDepth depth = depth.toNat := by
        unfold flatDepth; simp only [Nat.le_of_lt hd_lt, ↓reduceIte]
      have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
      have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
      have hbank_fsz : ∀ i (hi : i < frames.size), frames[i].size < USize.size := hbank.2.2.2.2.1
      let d1 : USize := depth + 1
      have hd1_nat : d1.toNat = depth.toNat + 1 := callBank_usize_add1 hd_lt
      have hd1_f : d1 < frames.usize := hfp.2.2.1
      have hctl_u : (depth + 1) * 16 ≤ ctl.usize := hfp.2.2.2.1
      have hd1_lt : d1.toNat < frames.size := by
        have hmod : frames.usize.toNat = frames.size % USize.size := by simp [Array.usize]
        exact Nat.lt_of_lt_of_le (hmod ▸ USize.lt_iff_toNat_lt.mp hd1_f) (Nat.mod_le _ _)
      have hd0_lt : depth.toNat < frames.size := hbank_f
      have hctl_ge : (depth.toNat + 1) * 16 ≤ ctl.size := by
        have hsz : ctl.size < USize.size := ctl_size_lt_usize hbank_cmax
        have hneed := callBank_ctl_need_toNat hd_lt
        have hctlU : ctl.usize.toNat = ctl.size := by
          rw [ByteArray.usize, USize.toNat_ofNat', Nat.mod_eq_of_lt hsz]
        have h := USize.le_iff_toNat_le.mp hctl_u
        rw [hneed, hctlU] at h; exact h
      have hcand_sz : (frames.uget d1 hd1_lt).size < USize.size := hbank_fsz d1.toNat hd1_lt
      have ha_ge1 : 1 ≤ callee.arity.toNat := by
        rcases hfp.2.2.2.2 with h | h | h <;> rw [h] <;> decide
      let sOff := Frame.slotOff argBase
      let v0 := ld8 hi sOff
        (by rw [Frame.slotOff_toNat]; exact by simpa using harg'.2 0 ha_ge1) hhi
      let has2 := (2 : UInt16) ≤ callee.arity
      let v1 : UInt64 :=
        if h2 : has2 then
          have hc2 : 2 ≤ callee.arity.toNat := UInt16.le_iff_toNat_le.mp h2
          ld8 hi (sOff + 8)
            (Frame.copyWordU_off_ok harg' (k := 1) hc2 Frame.usize_8_toNat) hhi
        else 0
      let is3 := callee.arity == 3
      let v2 : UInt64 :=
        if h3 : is3 then
          have hc3 : callee.arity = 3 := beq_iff_eq.mp h3
          ld8 hi (sOff + 16)
            (Frame.copyWordU_off_ok harg' (k := 2) (hc3 ▸ by decide) Frame.usize_16_toNat) hhi
        else 0
      let cand := frames.uget d1 hd1_lt
      if hcap : Frame.slotOff callee.numSlots ≤ cand.usize then
        let frames1 := frames.uset d1 hi hd1_lt
        have hd0_lt1 : depth.toNat < frames1.size := by
          change depth.toNat < (frames.uset d1 hi hd1_lt).size; simp [hd0_lt]
        have hd1_lt1 : d1.toNat < frames1.size := by
          change d1.toNat < (frames.uset d1 hi hd1_lt).size; simp [hd1_lt]
        let frames2 := frames1.swap depth.toNat d1.toNat hd0_lt1 hd1_lt1
        have hcal_ge : callee.numSlots.toNat * 8 ≤ cand.size := by
          have := acquireFrame_size_ge cand callee.numSlots hcand_sz
          unfold acquireFrame at this; simp only [hcap, ↓reduceIte] at this; exact this
        have hdst : Frame.SliceOk cand 0 callee.arity :=
          VM.callee_slice_ok_of_size cand callee hcal_ge har'
        let dOff := Frame.slotOff 0
        let d0 := st8 cand dOff v0
          (by rw [Frame.slotOff_toNat]; exact by simpa using hdst.2 0 ha_ge1) hcand_sz
        have hsz0 : d0.size = cand.size := by unfold d0 st8; exact ByteArray.size_usetUInt64LE ..
        let d1b :=
          if h2 : has2 then
            have hc2 : 2 ≤ callee.arity.toNat := UInt16.le_iff_toNat_le.mp h2
            st8 d0 (dOff + 8) v1
              (Frame.copyWordU_off_ok_sz hsz0 hdst (k := 1) hc2 Frame.usize_8_toNat)
              (by rw [hsz0]; exact hcand_sz)
          else d0
        have hsz1 : d1b.size = cand.size := by
          dsimp only [d1b]; split
          · exact (by unfold st8; exact ByteArray.size_usetUInt64LE .. : _ = d0.size).trans hsz0
          · exact hsz0
        let calleeHi :=
          if h3 : is3 then
            have hc3 : callee.arity = 3 := beq_iff_eq.mp h3
            st8 d1b (dOff + 16) v2
              (Frame.copyWordU_off_ok_sz hsz1 hdst (k := 2) (hc3 ▸ by decide) Frame.usize_16_toNat)
              (by rw [hsz1]; exact hcand_sz)
          else d1b
        let ctl1 := writeCtlFast ctl depth pcNext.toUInt64 retBase retCount
          hd_lt hctl_ge hbank_cmax 0
        kNext callee.entry.toUSize calleeHi
          { frames := frames2, ctl := ctl1, overflow := overflow,
            depth := d1, retCount := callee.retCount, sp := sp }
          (by
            unfold CallBank.execCallSp
            simp only [hsb0, hd, ↓reduceDIte]
            have hgf : growFrames frames d1 = frames := by
              unfold growFrames; simp only [hd1_f, ↓reduceIte]
            have hgc : growCtl ctl depth = ctl := by
              unfold growCtl; simp only [hctl_u, ↓reduceIte]
            have hsp0 : sp - (0 : UInt32).toUInt64 = sp := by simp
            have hcopy : Frame.copyArgsFast hi argBase cand 0 callee.arity harg' hdst hhi hcand_sz =
                calleeHi := by
              have hgen : ∀ (cnt : UInt16) (heq : callee.arity = cnt)
                  (ha1 : Frame.SliceOk hi argBase cnt) (hd1 : Frame.SliceOk cand 0 cnt),
                  (cnt = 1 ∨ cnt = 2 ∨ cnt = 3) →
                  Frame.copyArgsFast hi argBase cand 0 cnt ha1 hd1 hhi hcand_sz =
                    let d1c :=
                      if h2 : (2 : UInt16) ≤ cnt then
                        have hc2 : 2 ≤ cnt.toNat := UInt16.le_iff_toNat_le.mp h2
                        st8 d0 (dOff + 8)
                          (ld8 hi (sOff + 8) (Frame.copyWordU_off_ok ha1 (k := 1)
                            hc2 Frame.usize_8_toNat) hhi)
                          (Frame.copyWordU_off_ok_sz hsz0 hd1 (k := 1)
                            hc2 Frame.usize_8_toNat)
                          (by rw [hsz0]; exact hcand_sz)
                      else d0
                    have hsz1c : d1c.size = cand.size := by
                      dsimp only [d1c]; split
                      · exact (by unfold st8; exact ByteArray.size_usetUInt64LE .. :
                          _ = d0.size).trans hsz0
                      · exact hsz0
                    if h3 : cnt == 3 then
                      st8 d1c (dOff + 16)
                        (ld8 hi (sOff + 16)
                          (Frame.copyWordU_off_ok ha1 (k := 2)
                            ((beq_iff_eq.mp h3) ▸ by decide) Frame.usize_16_toNat) hhi)
                        (Frame.copyWordU_off_ok_sz hsz1c hd1 (k := 2)
                          ((beq_iff_eq.mp h3) ▸ by decide) Frame.usize_16_toNat)
                        (by rw [hsz1c]; exact hcand_sz)
                    else d1c := by
                intro cnt heq ha1 hd1 h123
                rcases h123 with rfl | rfl | rfl
                · exact copyArgsFast_1_eq hi cand argBase ha1 hd1 hhi hcand_sz
                · exact copyArgsFast_2_eq hi cand argBase ha1 hd1 hhi hcand_sz
                · exact copyArgsFast_3_eq hi cand argBase ha1 hd1 hhi hcand_sz
              refine (hgen callee.arity rfl harg' hdst hfp.2.2.2.2).trans ?_
              dsimp only [calleeHi, d1b, v1, v2, has2, is3]
              split <;> split <;> rfl
            have hctlEq : writeCtl (growCtl ctl depth) depth (((pcByte >>> 3) + 1).toUInt64 <<< 3)
                retBase retCount hd_lt (growCtl_size_ge hd_lt hbank_cmax)
                (growCtl_size_le hd_lt hbank_cmax) 0 = ctl1 := by
              dsimp only [ctl1]
              rw [writeCtlFast_eq (spDelta := 0), hpcNext, callBank_pcByte_add8_eq_shl3 hpcB hlt]
              have hcongr : ∀ (c1 c2 : ByteArray) (ec : c1 = c2)
                  (g1 : (depth.toNat + 1) * 16 ≤ c1.size) (g2 : (depth.toNat + 1) * 16 ≤ c2.size)
                  (l1 : c1.size ≤ callBankMaxDepth.toNat * 16)
                  (l2 : c2.size ≤ callBankMaxDepth.toNat * 16),
                  writeCtl c1 depth (((pcByte >>> 3) + 1).toUInt64 <<< 3) retBase retCount
                    hd_lt g1 l1 0 =
                  writeCtl c2 depth (((pcByte >>> 3) + 1).toUInt64 <<< 3) retBase retCount
                    hd_lt g2 l2 0 := by
                intro c1 c2 ec _ _ _ _; subst ec; rfl
              exact hcongr _ _ hgc _ _ _ _
            have hfrEq : ∀ (f1 f2 : Array ByteArray) (ef : f1 = f2)
                (h1 : d1.toNat < f1.size) (h2 : d1.toNat < f2.size)
                (h01 : depth.toNat < f1.size) (h02 : depth.toNat < f2.size)
                (hsz1 : (f1.uget d1 h1).size < USize.size)
                (hsz2 : (f2.uget d1 h2).size < USize.size)
                (hge2 : callee.numSlots.toNat * 8 ≤ (f2.uget d1 h2).size)
                (hcap2 : Frame.slotOff callee.numSlots ≤ (f2.uget d1 h2).usize),
                let c1 := acquireFrame (f1.uget d1 h1) callee.numSlots
                let c2 := f2.uget d1 h2
                let hi1 := Frame.copyArgsFast hi argBase c1 0 callee.arity harg'
                  (VM.callee_slice_ok_of_size c1 callee
                    (acquireFrame_size_ge _ _ hsz1) har') hhi (acquireFrame_size_lt _ _ hsz1)
                let hi2 := Frame.copyArgsFast hi argBase c2 0 callee.arity harg'
                  (VM.callee_slice_ok_of_size c2 callee hge2 har') hhi hsz2
                let sw1 :=
                  (f1.uset d1 hi h1).swap depth.toNat d1.toNat (by simp [h01]) (by simp [h1])
                let sw2 :=
                  (f2.uset d1 hi h2).swap depth.toNat d1.toNat (by simp [h02]) (by simp [h2])
                (callee.entry.toUSize, hi1,
                  ({ frames := sw1, ctl := ctl1, overflow := overflow,
                     depth := d1, retCount := callee.retCount, sp := sp } : CallBank)) =
                (callee.entry.toUSize, hi2,
                  ({ frames := sw2, ctl := ctl1, overflow := overflow,
                     depth := d1, retCount := callee.retCount, sp := sp } : CallBank)) := by
              intro f1 f2 ef h1 h2 h01 h02 hsz1 hsz2 hge2 hcap2; subst ef
              have hacq : acquireFrame (f1.uget d1 h1) callee.numSlots = f1.uget d1 h2 := by
                unfold acquireFrame; simp only [hcap2, ↓reduceIte]
              have hcopyC : ∀ (a b : ByteArray) (e : a = b)
                  (g1 : callee.numSlots.toNat * 8 ≤ a.size)
                  (g2 : callee.numSlots.toNat * 8 ≤ b.size)
                  (l1 : a.size < USize.size) (l2 : b.size < USize.size),
                  Frame.copyArgsFast hi argBase a 0 callee.arity harg'
                    (VM.callee_slice_ok_of_size a callee g1 har') hhi l1 =
                  Frame.copyArgsFast hi argBase b 0 callee.arity harg'
                    (VM.callee_slice_ok_of_size b callee g2 har') hhi l2 := by
                intro a b e _ _ _ _; subst e; rfl
              exact congrArg (fun x => (callee.entry.toUSize, x,
                ({ frames := (f1.uset d1 hi h1).swap depth.toNat d1.toNat (by simp [h01])
                     (by simp [h1]),
                   ctl := ctl1, overflow := overflow,
                   depth := d1, retCount := callee.retCount, sp := sp } : CallBank)))
                (hcopyC _ _ hacq (acquireFrame_size_ge _ _ hsz1) hge2
                  (acquireFrame_size_lt _ _ hsz1) hsz2)
            rw [hsp0, hctlEq]
            have hgf_d1 : d1.toNat < (growFrames frames d1).size := by rw [hgf]; exact hd1_lt
            have hgf_d0 : depth.toNat < (growFrames frames d1).size := by rw [hgf]; exact hd0_lt
            have hgf_sz : ((growFrames frames d1).uget d1 hgf_d1).size < USize.size := by
              have hcongrU : ∀ (f1 f2 : Array ByteArray) (ef : f1 = f2) (h1 : d1.toNat < f1.size)
                  (h2 : d1.toNat < f2.size), (f1.uget d1 h1).size = (f2.uget d1 h2).size := by
                intro f1 f2 ef _ _; subst ef; rfl
              rw [hcongrU (growFrames frames d1) frames hgf hgf_d1 hd1_lt]; exact hcand_sz
            exact (hfrEq (growFrames frames d1) frames hgf hgf_d1 hd1_lt hgf_d0 hd0_lt
              hgf_sz hcand_sz hcal_ge hcap).trans (congrArg (fun x => (callee.entry.toUSize, x,
                ({ frames := frames2, ctl := ctl1, overflow := overflow,
                   depth := d1, retCount := callee.retCount, sp := sp } : CallBank))) hcopy))
      else
        kSlow frames ctl overflow depth retCount sp rfl
    else
      kSlow frames ctl overflow depth retCount sp rfl

public theorem CallBank.execCallFastByteCPS_eq {α : Type} (fns : Array FnInfo)
    {fnStackBytes : Array UInt32} (stackActive : Bool) (hsa : stackActive = !fnStackBytes.isEmpty)
    (pcByte pcNext : USize) (hpcNext : pcNext = pcByte + 8)
    (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hpcB : pcByte = (pcByte >>> 3) * 8) (hlt : pcByte.toNat + 8 < 2 ^ 32)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity)
    (har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat)
    (kSlow : (frames : Array ByteArray) → (ctl : ByteArray) → (overflow : List VM.SavedFrame) →
      (depth : USize) → (retCount : UInt16) → (sp : UInt64) →
      ({ frames := frames, ctl := ctl, overflow := overflow,
         depth := depth, retCount := retCount, sp := sp } : CallBank) = bank → α)
    (kNext : (pc' : USize) → (hi' : ByteArray) → (bank' : CallBank) →
      CallBank.execCallSp fns fnStackBytes (pcByte >>> 3) hi bank fnIdx argBase retBase
        hhi hbank hfn harg har = (pc', hi', bank') → α) :
    let r := CallBank.execCallSp fns fnStackBytes (pcByte >>> 3) hi bank fnIdx argBase retBase
      hhi hbank hfn harg har
    CallBank.execCallFastByteCPS fns stackActive hsa pcByte pcNext hpcNext hi bank fnIdx
        argBase retBase hhi hbank hpcB hlt hfn harg har kSlow kNext =
      kSlow bank.frames bank.ctl bank.overflow bank.depth bank.retCount bank.sp
        (by cases bank; rfl) ∨
    CallBank.execCallFastByteCPS fns stackActive hsa pcByte pcNext hpcNext hi bank fnIdx
        argBase retBase hhi hbank hpcB hlt hfn harg har kSlow kNext =
      kNext r.1 r.2.1 r.2.2 rfl := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  unfold CallBank.execCallFastByteCPS
  dsimp only
  split
  · split
    · right; exact k_call_unique kNext _
    · left; rfl
  · left; rfl

private theorem or_inr_retNext {α : Type} {Q : USize → ByteArray → ByteArray → CallBank → Prop}
    {x : α} (f : (a : USize) → (b c : ByteArray) → (d : CallBank) → Q a b c d → α)
    (a : USize) (b c : ByteArray) (d : CallBank) (h : Q a b c d) :
    f a b c d h = x ∨ ∃ a' b' c' d' h', f a b c d h = f a' b' c' d' h' :=
  Or.inr ⟨a, b, c, d, h, rfl⟩

/-- Ultra-lean inline `ret` fast path (`d1 < 16383`, cached frame size, `retCount ∈ {0, 1}`, unpacks
`bank` before branching for zero `lean_inc`/`lean_dec` on exclusive `CallBank` reuse, and loads
return value before `frames.uset` for zero `lean_inc`/`lean_dec` on `hi`); routes `.done`,
max-depth/overflow, huge frames, and multi-return to `kSlow`. -/
@[expose, inline] public def CallBank.execRetFastByteCPS {α : Type}
    {fns : Array FnInfo} {fnStackBytes : Array UInt32} {pcByte : USize}
    (hi mem : ByteArray) (bank : CallBank) (resBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kSlow : (frames : Array ByteArray) → (ctl : ByteArray) → (overflow : List VM.SavedFrame) →
      (depth : USize) → (retCount : UInt16) → (sp : UInt64) →
      ({ frames := frames, ctl := ctl, overflow := overflow,
         depth := depth, retCount := retCount, sp := sp } : CallBank) = bank → α)
    (kNext : (pcByte' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      (∃ pc' : USize, pcByte' = pc' <<< 3 ∧
        CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
          hhi hbank hres hstk = .next pc' hi' mem' bank') → α) : α :=
  match bank, hbank, hres, hstk, kSlow, kNext with
  | ⟨frames, ctl, overflow, depth, retCount, sp⟩, hbank, hres, hstk, kSlow, kNext =>
    let d1 : USize := depth - 1
    if hfast : d1 < callBankMaxDepth - 1 && hi.usize ≤ callBankMaxCachedBytes &&
        retCount ≤ 1 then
      have hfp0 : d1 < callBankMaxDepth - 1 ∧ hi.usize ≤ callBankMaxCachedBytes ∧
          (retCount = 1 ∨ retCount = 0) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        exact ⟨hfast.1.1, hfast.1.2, u16_le1_imp hfast.2⟩
      have hd1 : d1 < callBankMaxDepth - 1 := hfp0.1
      have hcache : hi.usize ≤ callBankMaxCachedBytes := hfp0.2.1
      have hfp := callBank_ret_fast_props hbank.1 hd1
      have hd_pos : 0 < depth.toNat := hfp.1
      have hd_lt_max : depth.toNat < callBankMaxDepth.toNat := hfp.2.1
      have hd1_nat : d1.toNat = depth.toNat - 1 := hfp.2.2
      have hov_nil : overflow = [] := hbank.2.2.2.2.2.2.1 hd_lt_max
      have hfd : flatDepth depth = depth.toNat := by
        unfold flatDepth; simp only [Nat.le_of_lt hd_lt_max, ↓reduceIte]
      have hbank_f : depth.toNat < frames.size := hfd ▸ hbank.2.1
      have hbank_c : depth.toNat * 16 ≤ ctl.size := hfd ▸ hbank.2.2.1
      have hbank_cmax : ctl.size ≤ callBankMaxDepth.toNat * 16 := hbank.2.2.2.1
      have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat :=
        Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hd_lt_max
      have hd1_lt : d1.toNat < frames.size :=
        Nat.lt_trans (hd1_nat.symm ▸ Nat.sub_lt hd_pos Nat.zero_lt_one) hbank_f
      have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by
        rw [hd1_nat, Nat.sub_add_cancel hd_pos]; exact hbank_c
      have hd_eq : depth.toNat = d1.toNat + 1 := by
        rw [hd1_nat, Nat.sub_add_cancel hd_pos]
      have halign : (readCtlSlotD ctl (2 * d1.toNat)).toNat % 8 = 0 :=
        hbank.2.2.2.2.2.2.2.2 d1.toNat
          (by rw [hfd, hd1_nat]; exact Nat.sub_lt hd_pos Nat.zero_lt_one)
      let rv : UInt64 :=
        if h1 : retCount == 1 then
          have hc1 : retCount = 1 := beq_iff_eq.mp h1
          ld8 hi (Frame.slotOff resBase)
            (by rw [Frame.slotOff_toNat]
                have h0 : 0 < retCount.toNat := by rw [hc1]; decide
                simpa using hres.2 0 h0) hhi
        else 0
      let callerHi0 := frames.uget d1 hd1_lt
      let frames1 := frames.uset d1 hi hd1_lt
      have hd0_lt1 : depth.toNat < frames1.size := by
        change depth.toNat < (frames.uset d1 hi hd1_lt).size; simp [hbank_f]
      have hd1_lt1 : d1.toNat < frames1.size := by
        change d1.toNat < (frames.uset d1 hi hd1_lt).size; simp [hd1_lt]
      let frames2 := frames1.swap depth.toNat d1.toNat hd0_lt1 hd1_lt1
      let retPcByte := readCtlPcByteFast ctl d1 hd1_lt_max hctl_ge hbank_cmax
      let retMeta := readCtlRetMetaFast ctl d1 hd1_lt_max hctl_ge hbank_cmax
      let retBase := unpackRetBase retMeta
      let callerRc := unpackRetCount retMeta
      let spDelta := unpackSpDelta retMeta
      have hhead : callerHi0.size < USize.size ∧ Frame.SliceOk callerHi0 retBase retCount := by
        have hts : CallBank.toStack ⟨frames, ctl, overflow, depth, retCount, sp⟩ =
            ⟨readCtlPcD ctl d1.toNat, frames.getD d1.toNat ByteArray.empty,
              readCtlRetBaseD ctl d1.toNat, readCtlRetCountD ctl d1.toNat⟩ ::
              flatStack frames ctl d1.toNat := by
          simp only [CallBank.toStack, hov_nil, List.nil_append, hfd, hd_eq, flatStack]
        have hstk' := hstk
        rw [hts] at hstk'
        have hch : frames.getD d1.toNat ByteArray.empty = callerHi0 := by
          simp [callerHi0, Array.getD, Array.uget, hd1_lt]
        have hrb : readCtlRetBaseD ctl d1.toNat = retBase := by
          dsimp only [retBase, retMeta]
          rw [readCtlRetMetaFast_eq]
          exact readCtlRetBaseD_eq hd1_lt_max hctl_ge hbank_cmax
        simpa [hch, hrb] using hstk'
      let callerHi :=
        if h1 : retCount == 1 then
          have hc1 : retCount = 1 := beq_iff_eq.mp h1
          st8 callerHi0 (Frame.slotOff retBase) rv
            (by rw [Frame.slotOff_toNat]
                have h0 : 0 < retCount.toNat := by rw [hc1]; decide
                simpa using hhead.2.2 0 h0)
            hhead.1
        else callerHi0
      kNext retPcByte callerHi mem
        { frames := frames2, ctl := ctl, overflow := overflow,
          depth := d1, retCount := callerRc, sp := sp + spDelta.toUInt64 }
        ⟨readCtlPc ctl d1 hd1_lt_max hctl_ge hbank_cmax,
          readCtlPcByteFast_eq_shl3 hd1_lt_max hctl_ge hbank_cmax halign, by
          unfold CallBank.execRetSp
          dsimp only [d1] at hd1 ⊢
          simp only [hd1, hcache, ↓reduceDIte, ↓reduceIte]
          have hmetaEq := readCtlRetMetaFast_eq ctl d1 hd1_lt_max hctl_ge hbank_cmax
          have hcopy : Frame.copyRetFast hi resBase callerHi0 retBase retCount
              hres hhead.2 hhi hhead.1 = callerHi := by
            rcases hfp0.2.2 with h1 | h0
            · have h1t : (retCount == 1) = true := beq_iff_eq.mpr h1
              dsimp only [callerHi, rv, Frame.copyRetFast, Frame.copyWordU]
              simp only [h1t, ↓reduceDIte]
            · have h1f : (retCount == 1) = false := by rw [h0]; decide
              have h0t : (retCount == 0) = true := beq_iff_eq.mpr h0
              dsimp only [callerHi, Frame.copyRetFast]
              simp only [h1f, h0t, Bool.false_eq_true, ↓reduceDIte]
          have hc : ∀ (m1 m2 : UInt64) (em : m1 = m2)
              (h1 : callerHi0.size < USize.size ∧
                Frame.SliceOk callerHi0 (unpackRetBase m1) retCount)
              (h2 : callerHi0.size < USize.size ∧
                Frame.SliceOk callerHi0 (unpackRetBase m2) retCount),
              BankOut.next (readCtlPc ctl d1 hd1_lt_max hctl_ge hbank_cmax)
                (Frame.copyRetFast hi resBase callerHi0 (unpackRetBase m1) retCount
                  hres h1.2 hhi h1.1) mem
                { frames := frames2, ctl := ctl, overflow := overflow,
                  depth := d1, retCount := unpackRetCount m1,
                  sp := sp + (unpackSpDelta m1).toUInt64 } =
              BankOut.next (readCtlPc ctl d1 hd1_lt_max hctl_ge hbank_cmax)
                (Frame.copyRetFast hi resBase callerHi0 (unpackRetBase m2) retCount
                  hres h2.2 hhi h2.1) mem
                { frames := frames2, ctl := ctl, overflow := overflow,
                  depth := d1, retCount := unpackRetCount m2,
                  sp := sp + (unpackSpDelta m2).toUInt64 } := by
            intro m1 m2 em _ _; subst em; rfl
          exact (hc _ _ hmetaEq.symm (hmetaEq ▸ hhead) hhead).trans (by rw [hcopy])⟩
    else
      kSlow frames ctl overflow depth retCount sp rfl

public theorem CallBank.execRetFastByteCPS_eq {α : Type}
    {fns : Array FnInfo} {fnStackBytes : Array UInt32} {pcByte : USize}
    (hi mem : ByteArray) (bank : CallBank) (resBase : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hres : Frame.SliceOk hi resBase bank.retCount)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kSlow : (frames : Array ByteArray) → (ctl : ByteArray) → (overflow : List VM.SavedFrame) →
      (depth : USize) → (retCount : UInt16) → (sp : UInt64) →
      ({ frames := frames, ctl := ctl, overflow := overflow,
         depth := depth, retCount := retCount, sp := sp } : CallBank) = bank → α)
    (kNext : (pcByte' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      (∃ pc' : USize, pcByte' = pc' <<< 3 ∧
        CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
          hhi hbank hres hstk = .next pc' hi' mem' bank') → α) :
    CallBank.execRetFastByteCPS (fns := fns) (fnStackBytes := fnStackBytes) (pcByte := pcByte)
        hi mem bank resBase hhi hbank hres hstk kSlow kNext =
      kSlow bank.frames bank.ctl bank.overflow bank.depth bank.retCount bank.sp
        (by cases bank; rfl) ∨
    (∃ (pcByte' : USize) (hi' mem' : ByteArray) (bank' : CallBank)
      (hEx : ∃ pc' : USize, pcByte' = pc' <<< 3 ∧
        CallBank.execRetSp fns fnStackBytes (pcByte >>> 3) hi mem bank resBase
          hhi hbank hres hstk = .next pc' hi' mem' bank'),
      CallBank.execRetFastByteCPS (fns := fns) (fnStackBytes := fnStackBytes) (pcByte := pcByte)
        hi mem bank resBase hhi hbank hres hstk kSlow kNext =
        kNext pcByte' hi' mem' bank' hEx) := by
  rcases bank with ⟨frames, ctl, overflow, depth, retCount, sp⟩
  unfold CallBank.execRetFastByteCPS
  dsimp only
  split
  · exact or_inr_retNext kNext _ _ _ _ _
  · left; rfl


end LeanQbe.T.FastInterp
