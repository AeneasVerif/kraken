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

public theorem callBankMaxDepth_toNat : callBankMaxDepth.toNat = 16384 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  change 16384 % 2 ^ System.Platform.numBits = 16384
  exact Nat.mod_eq_of_lt (by omega)

public theorem callBankMaxDepth_sub1_toNat : (callBankMaxDepth - 1).toNat = 16383 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hle : (1 : USize) ≤ callBankMaxDepth := by rw [USize.le_iff_toNat_le, h1, hmd]; omega
  rw [USize.toNat_sub_of_le _ _ hle, hmd, h1]

public theorem callBankMaxDepth_add1_toNat : (callBankMaxDepth + 1).toNat = 16385 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, hmd, h1, Nat.mod_eq_of_lt (by omega)]

public theorem callBank_usize_add1 {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d + 1).toNat = d.toNat + 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]

public theorem callBank_usize_sub1 {d : USize} (hpos : (0 : USize) < d) :
    (d - 1).toNat = d.toNat - 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hd_pos : 0 < d.toNat := by
    have := USize.lt_iff_toNat_lt.mp hpos
    exact this
  have hle : (1 : USize) ≤ d := by
    rw [USize.le_iff_toNat_le, h1]; omega
  rw [USize.toNat_sub_of_le d 1 hle, h1]

public theorem callBank_ret_fast_props {d : USize}
    (hd : d.toNat ≤ callBankMaxDepth.toNat ∨ d = callBankMaxDepth + 1)
    (hd1 : d - 1 < callBankMaxDepth - 1) :
    0 < d.toNat ∧ d.toNat < callBankMaxDepth.toNat ∧ (d - 1).toNat = d.toNat - 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h32' : 2 ^ 32 ≤ USize.size := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have hmd1 := callBankMaxDepth_sub1_toNat
  have hmdP1 := callBankMaxDepth_add1_toNat
  have hlt : (d - 1).toNat < 16383 := hmd1 ▸ USize.lt_iff_toNat_lt.mp hd1
  have hpos : 0 < d.toNat := Nat.pos_of_ne_zero fun hz => by
    have hd0 : d = 0 := USize.toNat.inj (by rw [hz]; rfl)
    subst hd0
    have h1 : (1 : USize).toNat = 1 := by
      change 1 % 2 ^ System.Platform.numBits = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hsub : ((0 : USize) - 1).toNat = USize.size - 1 := by
      rw [USize.toNat_sub, USize.toNat_zero, h1]
      change (USize.size - 1 + 0) % USize.size = USize.size - 1
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hsub1 : (d - 1).toNat = d.toNat - 1 :=
    callBank_usize_sub1 (USize.lt_iff_toNat_lt.mpr hpos)
  rcases hd with hle | heq
  · exact ⟨hpos, by omega, hsub1⟩
  · subst heq; omega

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
      hnot (USize.lt_iff_toNat_lt.mpr (by omega))
    omega
  · right; exact heq

public theorem callBank_ctl_need_toNat {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    ((d + 1) * 16).toNat = (d.toNat + 1) * 16 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have hd1 := callBank_usize_add1 hd
  have h16 : (16 : USize).toNat = 16 := by
    change 16 % 2 ^ System.Platform.numBits = 16
    exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_mul, hd1, h16, Nat.mod_eq_of_lt (by omega)]

public theorem callBank_ctl_max_toNat :
    (callBankMaxDepth * 16).toNat = callBankMaxDepth.toNat * 16 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have h16 : (16 : USize).toNat = 16 := by
    change 16 % 2 ^ System.Platform.numBits = 16
    exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_mul, h16, Nat.mod_eq_of_lt (by omega)]

public theorem callBank_slot0_toNat {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d * 2).toUInt16.toNat = 2 * d.toNat := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have h2 : (2 : USize).toNat = 2 := by
    change 2 % 2 ^ System.Platform.numBits = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hmul : (d * 2).toNat = d.toNat * 2 := by
    rw [USize.toNat_mul, h2, Nat.mod_eq_of_lt (by omega)]
  rw [USize.toNat_toUInt16, hmul, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem callBank_slot1_toNat {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d * 2 + 1).toUInt16.toNat = 2 * d.toNat + 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have h2 : (2 : USize).toNat = 2 := by
    change 2 % 2 ^ System.Platform.numBits = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hmul : (d * 2).toNat = d.toNat * 2 := by
    rw [USize.toNat_mul, h2, Nat.mod_eq_of_lt (by omega)]
  have hadd : (d * 2 + 1).toNat = d.toNat * 2 + 1 := by
    rw [USize.toNat_add, hmul, h1, Nat.mod_eq_of_lt (by omega)]
  rw [USize.toNat_toUInt16, hadd, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem ctl_slot0_ok {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat) (hctl : (d.toNat + 1) * 16 ≤ ctl.size) :
    Frame.SlotOk ctl (d * 2).toUInt16 := by
  unfold Frame.SlotOk
  rw [callBank_slot0_toNat hd]
  omega

public theorem ctl_slot1_ok {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat) (hctl : (d.toNat + 1) * 16 ≤ ctl.size) :
    Frame.SlotOk ctl (d * 2 + 1).toUInt16 := by
  unfold Frame.SlotOk
  rw [callBank_slot1_toNat hd]
  omega

public theorem ctl_size_lt_usize {ctl : ByteArray}
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : ctl.size < USize.size := by
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hmd := callBankMaxDepth_toNat
  omega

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
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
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
    have := USize.le_iff_toNat_le.mp hle
    omega
  · next hgt =>
    have hlt : ctl.size < (d.toNat + 1) * 16 := by
      have : ¬((d + 1) * 16).toNat ≤ ctl.usize.toNat := fun h => hgt (USize.le_iff_toNat_le.mpr h)
      omega
    rw [ByteArray.size_append, zeroBytes_size_eq]
    split
    · next hle2 =>
      have h256 : (256 : USize).toNat = 256 := by
        change 256 % 2 ^ System.Platform.numBits = 256
        exact Nat.mod_eq_of_lt (by omega)
      have hadd : ((d + 1) * 16 + 256).toNat = (d.toNat + 1) * 16 + 256 := by
        rw [USize.toNat_add, hneed, h256, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega

public theorem growCtl_size_le {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) :
    (growCtl ctl d).size ≤ callBankMaxDepth.toNat * 16 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have hsz : ctl.size < USize.size := ctl_size_lt_usize hmax
  have hneed : ((d + 1) * 16).toNat = (d.toNat + 1) * 16 := callBank_ctl_need_toNat hd
  have hmaxN := callBank_ctl_max_toNat
  unfold growCtl growCtlSlow
  dsimp only
  split
  · exact hmax
  · rw [ByteArray.size_append, zeroBytes_size_eq]
    split
    · next hle2 =>
      have := USize.le_iff_toNat_le.mp hle2
      omega
    · omega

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
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have h4 : (4 : USize).toNat = 4 := by
    change 4 % USize.size = 4
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 4 < 2 ^ System.Platform.numBits))
  have h4mod : 4 % System.Platform.numBits = 4 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  apply USize.toNat.inj
  rw [USize.toNat_shiftLeft, h4, h4mod, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl,
    Nat.mod_eq_of_lt (by omega), Frame.slotOff_toNat, callBank_slot0_toNat hd]
  omega

public theorem ctl_off1_eq {d : USize} (hd : d.toNat < callBankMaxDepth.toNat) :
    (d <<< 4) + 8 = Frame.slotOff (d * 2 + 1).toUInt16 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have h0 := congrArg USize.toNat (ctl_off0_eq hd)
  rw [Frame.slotOff_toNat, callBank_slot0_toNat hd] at h0
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 8 < 2 ^ System.Platform.numBits))
  apply USize.toNat.inj
  rw [USize.toNat_add, h0, h8, Nat.mod_eq_of_lt (by omega), Frame.slotOff_toNat,
    callBank_slot1_toNat hd]
  omega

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
      callBank_slot0_toNat hd]; omega
  let ctl1 := st8 ctl off pcByte h0 hsz
  have hsz1 : ctl1.size = ctl.size := by unfold ctl1 st8; exact ByteArray.size_usetUInt64LE ..
  have h1 : (off + 8).toNat + 7 < ctl1.size := by
    rw [hsz1, show off + 8 = Frame.slotOff (d * 2 + 1).toUInt16 from ctl_off1_eq hd,
      Frame.slotOff_toNat, callBank_slot1_toNat hd]; omega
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
    rw [ctl_off0_eq hd, Frame.slotOff_toNat, callBank_slot0_toNat hd]; omega
  (ld8 ctl (d <<< 4) h0 (ctl_size_lt_usize hmax)).toUSize

/-- Direct `USize`-offset return `pc` load from pre-scaled `pcByte` at `off = d <<< 4`. -/
@[expose, inline] public def readCtlPcFast (ctl : ByteArray) (d : USize)
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16) : USize :=
  have h0 : (d <<< 4).toNat + 7 < ctl.size := by
    rw [ctl_off0_eq hd, Frame.slotOff_toNat, callBank_slot0_toNat hd]; omega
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
    rw [ctl_off1_eq hd, Frame.slotOff_toNat, callBank_slot1_toNat hd]; omega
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
      have := h.2.1; omega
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
      · rw [Array.size_push]; omega
    have hd0_lt : depth.toNat < frames0.size := by omega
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
        have hidx : d1.toNat = frames.size ∨ d1.toNat < frames.size := by omega
        rcases hidx with heq | hlt
        · simp [Array.getElem_push, heq]
          have := USize.le_size; omega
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
        (by unfold Frame.SlotOk; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hs16]; omega)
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
    rw [callBank_slot1_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold readCtlRetBaseD readCtlRetBase readCtlRetMeta
  rw [readCtlSlotD_eq_slotGet (by omega) (by omega) hsz]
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
    have hpos : (0 : USize) < depth := USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero]; omega)
    let d1 : USize := depth - 1
    have hd1_nat : d1.toNat = depth.toNat - 1 := callBank_usize_sub1 hpos
    have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat := by omega
    have hd1_lt : d1.toNat < frames.size := by omega
    have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by omega
    have hd_eq : depth.toNat = d1.toNat + 1 := by omega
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
    have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat := by omega
    have hd1_lt : d1.toNat < frames.size := by omega
    have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by omega
    have hd_eq : depth.toNat = d1.toNat + 1 := by omega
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
    have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat := by omega
    have hd1_lt : d1.toNat < frames.size := by omega
    have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by omega
    have hd_eq : depth.toNat = d1.toNat + 1 := by omega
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
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h32' : 2 ^ 32 ≤ USize.size := USize.le_size
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (3 : USize).toNat = 3 := by
    change 3 % USize.size = 3; exact Nat.mod_eq_of_lt (by omega)
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8; exact Nat.mod_eq_of_lt (by omega)
  have h3mod : 3 % System.Platform.numBits = 3 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hshr : (pcByte >>> 3).toNat = pcByte.toNat / 8 := by
    rw [USize.toNat_shiftRight, h3, h3mod, Nat.shiftRight_eq_div_pow]
  have hmul : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    have h := congrArg USize.toNat hpcB
    rw [USize.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)] at h
    exact h.symm
  have hadd8 : (pcByte + 8).toNat = pcByte.toNat + 8 := by
    rw [USize.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
  have hadd1 : ((pcByte >>> 3) + 1).toNat = (pcByte >>> 3).toNat + 1 := by
    rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  apply UInt64.toNat.inj
  have hm3 : (3 : UInt64).toNat % 64 = 3 := by decide
  rw [USize.toNat_toUInt64, hadd8, UInt64.toNat_shiftLeft, USize.toNat_toUInt64, hadd1,
    hm3, Nat.shiftLeft_eq]
  have hpow : (2 : Nat) ^ 3 = 8 := by decide
  rw [hpow, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem readCtlPcByteFast_eq_shl3 {ctl : ByteArray} {d : USize}
    (hd : d.toNat < callBankMaxDepth.toNat)
    (hctl : (d.toNat + 1) * 16 ≤ ctl.size)
    (hmax : ctl.size ≤ callBankMaxDepth.toNat * 16)
    (halign : (readCtlSlotD ctl (2 * d.toNat)).toNat % 8 = 0) :
    readCtlPcByteFast ctl d hd hctl hmax = readCtlPc ctl d hd hctl hmax <<< 3 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h32' : 2 ^ 32 ≤ USize.size := USize.le_size
  have hmd := callBankMaxDepth_toNat
  have hsz := ctl_size_lt_usize hmax
  have h0 := ctl_off0_eq hd
  have hs0 : (d * 2).toUInt16 = UInt16.ofNat (2 * d.toNat) := by
    apply UInt16.toNat.inj
    rw [callBank_slot0_toNat hd, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hslotEq : Frame.slotGet ctl (d * 2).toUInt16 (ctl_slot0_ok hd hctl) hsz =
      readCtlSlotD ctl (2 * d.toNat) := by
    rw [readCtlSlotD_eq_slotGet (by omega) (by omega) hsz]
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
  have h3 : (3 : USize).toNat = 3 := by
    change 3 % USize.size = 3; exact Nat.mod_eq_of_lt (by omega)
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
  change w.toNat % USize.size = (w.toNat / 8 % USize.size * 8) % USize.size
  rw [hmul_mod, show w.toNat / 8 * 8 = w.toNat by omega]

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
      · rw [Array.size_push]; omega
    have hd0_lt : depth.toNat < frames0.size := by omega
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
        have hidx : d1.toNat = frames.size ∨ d1.toNat < frames.size := by omega
        rcases hidx with heq | hlt'
        · simp [Array.getElem_push, heq]
          have := USize.le_size; omega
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
    have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat := by omega
    have hd1_lt : d1.toNat < frames.size := by omega
    have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by omega
    have hd_eq : depth.toNat = d1.toNat + 1 := by omega
    have halign : (readCtlSlotD ctl (2 * d1.toNat)).toNat % 8 = 0 :=
      hbank.2.2.2.2.2.2.2.2 d1.toNat (by rw [hfd]; omega)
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

private theorem u16_sub1_le2_imp {a : UInt16} (h : (a - 1) ≤ 2) :
    a = 1 ∨ a = 2 ∨ a = 3 := by
  have hle : (a - 1).toNat ≤ (2 : UInt16).toNat := UInt16.le_iff_toNat_le.mp h
  have hsub := UInt16.toNat_sub a 1
  have h1 : (1 : UInt16).toNat = 1 := by decide
  have h2 : (2 : UInt16).toNat = 2 := by decide
  have hlt : a.toNat < 65536 := a.toNat_lt
  rw [h1] at hsub; rw [hsub, h2] at hle
  rcases (by omega : a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 3) with h1' | h2' | h3'
  · exact Or.inl (UInt16.toNat.inj h1')
  · exact Or.inr (Or.inl (UInt16.toNat.inj h2'))
  · exact Or.inr (Or.inr (UInt16.toNat.inj h3'))

private theorem u16_le1_imp {a : UInt16} (h : a ≤ 1) : a = 1 ∨ a = 0 := by
  have hle : a.toNat ≤ (1 : UInt16).toNat := UInt16.le_iff_toNat_le.mp h
  have h1 : (1 : UInt16).toNat = 1 := by decide
  rw [h1] at hle
  rcases (by omega : a.toNat = 1 ∨ a.toNat = 0) with h1' | h0'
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
      have hd0_lt : depth.toNat < frames.size := by omega
      have hctl_ge : (depth.toNat + 1) * 16 ≤ ctl.size := by
        have hsz : ctl.size < USize.size := ctl_size_lt_usize hbank_cmax
        have hneed := callBank_ctl_need_toNat hd_lt
        have hctlU : ctl.usize.toNat = ctl.size := by
          rw [ByteArray.usize, USize.toNat_ofNat', Nat.mod_eq_of_lt hsz]
        have := USize.le_iff_toNat_le.mp hctl_u; omega
      have hcand_sz : (frames.uget d1 hd1_lt).size < USize.size := hbank_fsz d1.toNat hd1_lt
      have ha_ge1 : 1 ≤ callee.arity.toNat := by
        rcases hfp.2.2.2.2 with h | h | h <;> rw [h] <;> decide
      let sOff := Frame.slotOff argBase
      let v0 := ld8 hi sOff
        (by rw [Frame.slotOff_toNat]; exact by simpa using harg'.2 0 (by omega)) hhi
      let has2 := (2 : UInt16) ≤ callee.arity
      let v1 : UInt64 :=
        if h2 : has2 then
          have hc2 : 2 ≤ callee.arity.toNat := UInt16.le_iff_toNat_le.mp h2
          ld8 hi (sOff + 8)
            (Frame.copyWordU_off_ok harg' (k := 1) (by omega) Frame.usize_8_toNat) hhi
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
          (by rw [Frame.slotOff_toNat]; exact by simpa using hdst.2 0 (by omega)) hcand_sz
        have hsz0 : d0.size = cand.size := by unfold d0 st8; exact ByteArray.size_usetUInt64LE ..
        let d1b :=
          if h2 : has2 then
            have hc2 : 2 ≤ callee.arity.toNat := UInt16.le_iff_toNat_le.mp h2
            st8 d0 (dOff + 8) v1
              (Frame.copyWordU_off_ok_sz hsz0 hdst (k := 1) (by omega) Frame.usize_8_toNat)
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
                            (by omega) Frame.usize_8_toNat) hhi)
                          (Frame.copyWordU_off_ok_sz hsz0 hd1 (k := 1)
                            (by omega) Frame.usize_8_toNat)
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
      have hd1_lt_max : d1.toNat < callBankMaxDepth.toNat := by omega
      have hd1_lt : d1.toNat < frames.size := by omega
      have hctl_ge : (d1.toNat + 1) * 16 ≤ ctl.size := by omega
      have hd_eq : depth.toNat = d1.toNat + 1 := by omega
      have halign : (readCtlSlotD ctl (2 * d1.toNat)).toNat % 8 = 0 :=
        hbank.2.2.2.2.2.2.2.2 d1.toNat (by rw [hfd]; omega)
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

/-! ## 5. Specification Step (`stepBank`), `BankSafe`, `BankHalts`, and `BankRel` -/

/-- Configuration carried by the `CallBank` VM loop. -/
public structure BankCfg where
  pc : USize
  hi : ByteArray
  mem : ByteArray
  bank : CallBank

/-- Logical `VM.State` projection of a `BankCfg` (specification-only). -/
@[expose] public def BankCfg.toState (c : BankCfg) : VM.State :=
  ⟨c.pc, c.hi, c.mem, c.bank.toStack, c.bank.retCount⟩

/-- Proof that `c : BankCfg` can safely take one `stepBank` step in `P`. -/
public structure BankSafe (P : Prog) (c : BankCfg) : Prop where
  hpc : c.pc.toNat < P.code.size
  hmem : c.mem.size < USize.size
  hhi : c.hi.size < USize.size
  hbank : CallBankOk c.bank
  hins : VM.InstrSafe P c.toState (P.code[c.pc.toNat]'hpc)

/-- Predicate identifying `call`, `callTable`, `ret`, and `stackAddr` instructions (the only
instructions touching `CallBank`). -/
@[expose, inline] public def isCallOrRet : Instr → Bool
  | .call .. | .callTable .. | .ret .. | .stackAddr .. => true
  | _ => false

/-- For every non-`call`/non-`callTable`/non-`ret` instruction, `VM.InstrSafe` is independent of
`stk` and `retCount`. -/
public theorem instrSafe_nonCallRet_irrel {P : Prog} {pc : USize} {hi mem : ByteArray}
    {stk1 stk2 : List VM.SavedFrame} {rc1 rc2 : UInt16} {ins : Instr}
    (hcr : isCallOrRet ins = false)
    (h : VM.InstrSafe P ⟨pc, hi, mem, stk1, rc1⟩ ins) :
    VM.InstrSafe P ⟨pc, hi, mem, stk2, rc2⟩ ins := by
  cases ins <;> first | exact h | simp [isCallOrRet] at hcr

/-- Erased-`Prog` non-`call`/non-`callTable`/non-`ret` instruction step for `CallBank` /
`stepPackCold` (keeps `P : Prog` 100% erased at runtime, preserving 6 C register args). -/
@[expose, always_inline] public def stepBankNonCall (P : Prog)
    (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) : VM.LoopOut :=
  let ctl : VM.CallStk := ⟨[], [], 0, 0⟩
  let set1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : VM.LoopOut :=
    .next (pc + 1) (Frame.set hi d v hd hhi) mem ctl
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64)
      (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : VM.LoopOut :=
    let hi1 := Frame.set hi d0 v0 hd0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
    .next (pc + 1) (Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)) mem ctl
  match ins, hins with
  | .addM d a b m, h => set1 d ((Frame.get hi a h.2.1 hhi + Frame.get hi b h.2.2 hhi) &&& m) h.1
  | .subM d a b m, h => set1 d ((Frame.get hi a h.2.1 hhi - Frame.get hi b h.2.2 hhi) &&& m) h.1
  | .mulM d a b m, h => set1 d ((Frame.get hi a h.2.1 hhi * Frame.get hi b h.2.2 hhi) &&& m) h.1
  | .negM d a m, h => set1 d ((0 - Frame.get hi a h.2 hhi) &&& m) h.1
  | .and d a b, h => set1 d (Frame.get hi a h.2.1 hhi &&& Frame.get hi b h.2.2 hhi) h.1
  | .or d a b, h => set1 d (Frame.get hi a h.2.1 hhi ||| Frame.get hi b h.2.2 hhi) h.1
  | .xor d a b, h => set1 d (Frame.get hi a h.2.1 hhi ^^^ Frame.get hi b h.2.2 hhi) h.1
  | .notM d a m, h => set1 d ((~~~Frame.get hi a h.2 hhi) &&& m) h.1
  | .shlM d a b n m, h =>
    set1 d ((Frame.get hi a h.2.1 hhi <<< (Frame.get hi b h.2.2 hhi % n.toUInt64)) &&& m) h.1
  | .lshr d a b n, h =>
    set1 d (Frame.get hi a h.2.1 hhi >>> (Frame.get hi b h.2.2 hhi % n.toUInt64)) h.1
  | .addI d a imm m, h => set1 d ((Frame.get hi a h.2 hhi + imm) &&& m) h.1
  | .subI d a imm m, h => set1 d ((Frame.get hi a h.2 hhi - imm) &&& m) h.1
  | .mulI d a imm m, h => set1 d ((Frame.get hi a h.2 hhi * imm) &&& m) h.1
  | .andI d a imm, h => set1 d (Frame.get hi a h.2 hhi &&& imm) h.1
  | .orI d a imm, h => set1 d (Frame.get hi a h.2 hhi ||| imm) h.1
  | .xorI d a imm, h => set1 d (Frame.get hi a h.2 hhi ^^^ imm) h.1
  | .shlI d a amt m, h => set1 d ((Frame.get hi a h.2 hhi <<< amt.toUInt64) &&& m) h.1
  | .lshrI d a amt, h => set1 d (Frame.get hi a h.2 hhi >>> amt.toUInt64) h.1
  | .ashrI d a amt sh m, h => set1 d (VM.vmEvalAshrI amt sh m (Frame.get hi a h.2 hhi)) h.1
  | .mov d a, h => set1 d (Frame.get hi a h.2 hhi) h.1
  | .movI d imm, h => set1 d imm h
  | .cmp o d a b sh, h =>
    set1 d (VM.vmEvalCmp o sh (Frame.get hi a h.2.1 hhi) (Frame.get hi b h.2.2 hhi)) h.1
  | .cmpI o d a imm sh, h => set1 d (VM.vmEvalCmp o sh (Frame.get hi a h.2 hhi) imm) h.1
  | .select d c a b, h =>
    let vc := Frame.get hi c h.2.1 hhi
    set1 d (if vc != 0 then Frame.get hi a h.2.2.1 hhi else Frame.get hi b h.2.2.2 hhi) h.1
  | .zext d a, h => set1 d (Frame.get hi a h.2 hhi) h.1
  | .sext d a sh m, h => set1 d (VM.vmEvalSext sh m (Frame.get hi a h.2 hhi)) h.1
  | .trunc d a m, h => set1 d (Frame.get hi a h.2 hhi &&& m) h.1
  | .addc d0 d1 a b c n m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2.1 hhi
    let vc := Frame.get hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let s1 := va + vb
    let s2 := s1 + cin
    let r0 := if n == 64 then s2 else s2 &&& m
    let r1 : UInt64 :=
      if n == 64 then (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
      else (decide (m < s2)).toUInt64
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .subb d0 d1 a b c m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2.1 hhi
    let vc := Frame.get hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let r0 := (va - vb - cin) &&& m
    let r1 : UInt64 :=
      (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .umulw d0 d1 a b n m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    if n == 64 then
      set2 d0 d1 (va * vb) (VM.vmMulHi64 va vb) h.1 h.2.1
    else if n ≤ 32 then
      let lo64 := va * vb
      set2 d0 d1 (lo64 &&& m) (lo64 >>> n.toUInt64) h.1 h.2.1
    else
      let lo64 := va * vb
      let hi64 := VM.vmMulHi64 va vb
      let nw := n.toUInt64
      set2 d0 d1 (lo64 &&& m) (((hi64 <<< (64 - nw)) ||| (lo64 >>> nw)) &&& m) h.1 h.2.1
  | .smulw d0 d1 a b n sh m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    let sa := (VM.vmSext64 sh va).toUInt64
    let sb := (VM.vmSext64 sh vb).toUInt64
    let lo64 := sa * sb
    let uhi64 := VM.vmMulHi64 sa sb
    let shi64 :=
      uhi64 - (sb &&& ((0 : UInt64) - (sa >>> 63))) - (sa &&& ((0 : UInt64) - (sb >>> 63)))
    let r0 := if n == 64 then lo64 else lo64 &&& m
    let r1 :=
      if n == 64 then shi64
      else ((shi64 <<< sh.toUInt64) ||| (lo64 >>> n.toUInt64)) &&& m
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .ld1 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d ((ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m) h.1
  | .ld2 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d ((ld2 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .ld4 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d ((ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .ld8 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d ((ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .ldBool d a, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d (ld1 mem addr.toUSize (h.2.2 hhi h.2.1).1) h.1
  | .st1 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) ctl
  | .st2 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    .next (pc + 1) hi (st2 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .st4 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .st8 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .jmp tgt, _ => .next tgt.toUSize hi mem ctl
  | .jnz c tgt, h =>
    .next (if Frame.get hi c h hhi != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .call .., _ | .callTable .., _ | .ret .., _ | .stackAddr .., _ => .next pc hi mem ctl
  | .trap, h => False.elim h
  | .ld4x d b i disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + (Frame.get hi i h.2.2.1 hhi <<< 2) + disp
    set1 d ((ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m) h.1
  | .st4x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + (Frame.get hi i h.2.2.1 hhi <<< 2) + disp
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) ctl
  | .ld1x d b i disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + Frame.get hi i h.2.2.1 hhi + disp
    set1 d ((ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) &&& m) h.1
  | .st1x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + Frame.get hi i h.2.2.1 hhi + disp
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)) ctl
  | .ld8d d b disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + disp
    set1 d ((ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .st8d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + disp
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .ld8x d b i disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + (Frame.get hi i h.2.2.1 hhi <<< 3) + disp
    set1 d ((ld8 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m) h.1
  | .st8x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + (Frame.get hi i h.2.2.1 hhi <<< 3) + disp
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) ctl
  | .ld4d d b disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + disp
    set1 d ((ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .st4d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + disp
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .ld1d d b disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + disp
    set1 d ((ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m) h.1
  | .st1d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + disp
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) ctl
  | .jeq a b tgt, h =>
    .next (if Frame.get hi a h.1 hhi == Frame.get hi b h.2 hhi then tgt.toUSize else pc + 1)
      hi mem ctl
  | .jne a b tgt, h =>
    .next (if Frame.get hi a h.1 hhi != Frame.get hi b h.2 hhi then tgt.toUSize else pc + 1)
      hi mem ctl
  | .jult a b tgt, h =>
    .next (if Frame.get hi a h.1 hhi < Frame.get hi b h.2 hhi then tgt.toUSize else pc + 1)
      hi mem ctl
  | .juge a b tgt, h =>
    .next (if Frame.get hi b h.2 hhi ≤ Frame.get hi a h.1 hhi then tgt.toUSize else pc + 1)
      hi mem ctl
  | .jeqI a imm tgt, h =>
    .next (if Frame.get hi a h hhi == imm then tgt.toUSize else pc + 1) hi mem ctl
  | .jneI a imm tgt, h =>
    .next (if Frame.get hi a h hhi != imm then tgt.toUSize else pc + 1) hi mem ctl
  | .jtst a imm tgt, h =>
    .next (if (Frame.get hi a h hhi &&& imm) != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jntst a imm tgt, h =>
    .next (if (Frame.get hi a h hhi &&& imm) == 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jvgt b i tgt, h =>
    let v := ld1 mem (Frame.get hi b h.1 hhi + Frame.get hi i h.2.1 hhi).toUSize
      (h.2.2 hhi h.1 h.2.1)
    .next (if v - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ctl
  | .jvge b i tgt, h =>
    let v := ld1 mem (Frame.get hi b h.1 hhi + Frame.get hi i h.2.1 hhi).toUSize
      (h.2.2 hhi h.1 h.2.1)
    .next (if (v &&& 0x80) == 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jsgt8 a tgt, h =>
    .next (if (Frame.get hi a h hhi &&& 0xff) - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ctl
  | .jslt8 a tgt, h =>
    .next (if (Frame.get hi a h hhi &&& 0x80) != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .incjlt i lim tgt, h =>
    let vi := Frame.get hi i h.1 hhi + 1
    let hi' := Frame.set hi i vi h.1 hhi
    have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    .next (if vi < vlim then tgt.toUSize else pc + 1) hi' mem ctl
  | ins, h => VM.stepCold P pc hi mem ctl hmem hhi ins h

public theorem stepBankNonCall_eq_stepSafeAux (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hcr : isCallOrRet ins = false)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) :
    stepBankNonCall P pc hi mem hmem hhi ins hins =
    VM.stepSafeAux P fns hfns pc hi mem ⟨[], [], 0, 0⟩ hmem hhi (fun _ hx => by cases hx) false
      (fun h => Bool.noConfusion h) ins hins := by
  cases ins <;>
    first
    | rfl
    | (simp [isCallOrRet] at hcr)
    | (dsimp only [stepBankNonCall, VM.stepSafeAux]; simp only [Bool.false_eq_true, ↓reduceDIte])

/-- Instruction dispatch over `CallBank`. For non-`call`/non-`callTable`/non-`ret`/non-`stackAddr`
instructions, delegates to erased-`Prog` `stepBankNonCall` so neither `P` nor `bank.toStack` is
computed at runtime. -/
@[expose, inline] public def stepBankAux (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (callTables : Array (Array UInt32)) (hct : callTables = P.callTables)
    (fnStackBytes : Array UInt32) (_hfsb : fnStackBytes = P.fnStackBytes)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins) :
    BankOut :=
  if hcr : isCallOrRet ins = false then
    have h' : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins :=
      instrSafe_nonCallRet_irrel hcr hins
    BankOut.ofLoopOut bank (stepBankNonCall P pc hi mem hmem hhi ins h')
  else
    match ins, hins with
    | .call fnIdx argBase retBase, h =>
      let (pc', hi', bank') := CallBank.execCallSp fns fnStackBytes pc hi bank fnIdx argBase retBase
        hhi hbank (hfns ▸ h.1) (hfns ▸ (h.2 h.1).1) (hfns ▸ (h.2 h.1).2)
      .next pc' hi' mem bank'
    | .callTable tblIdx idxSlot argBase retBase _ _, h =>
      have htbl : tblIdx.toNat < callTables.size := hct ▸ h.2.1
      have htbl' : tblIdx.toUSize.toNat < callTables.size := by
        rw [VM.u32_toUSize_toNat]; exact htbl
      let tbl := callTables.uget tblIdx.toUSize htbl'
      have htblEq : tbl = P.callTables[tblIdx.toNat]'h.2.1 := by
        subst hct
        change P.callTables[tblIdx.toUSize.toNat]'htbl' = P.callTables[tblIdx.toNat]'h.2.1
        congr 1
      let vidx := Frame.get hi idxSlot h.1 hhi
      have hv := h.2.2 hhi h.1 h.2.1
      have hv' : vidx.toUSize.toNat < tbl.size := by
        rw [VM.u64_toUSize_toNat_of_lt hv.1, htblEq]; exact hv.2.1
      let fnIdx := tbl.uget vidx.toUSize hv'
      have hfnEq : fnIdx = (P.callTables[tblIdx.toNat]'h.2.1)[vidx.toNat]'hv.2.1 := by
        have hvn : vidx.toUSize.toNat = vidx.toNat := VM.u64_toUSize_toNat_of_lt hv.1
        have hcongr : ∀ {a b : Array UInt32} {i j : Nat} (hab : a = b) (hij : i = j)
            (ha : i < a.size) (hb : j < b.size), a[i]'ha = b[j]'hb := by
          intro a b i j hab hij ha hb; subst hab; subst hij; rfl
        exact hcongr htblEq hvn hv' hv.2.1
      have hfs := hv.2.2 hv.2.1
      have hcal := hfs.2 hfs.1
      have hfn : fnIdx.toNat < fns.size := by rw [hfnEq, hfns]; exact hfs.1
      have harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity := by
        have heq : fns[fnIdx.toNat]'hfn =
            P.fns[((P.callTables[tblIdx.toNat]'h.2.1)[vidx.toNat]'hv.2.1).toNat]'hfs.1 := by
          subst hfns; congr 1; exact congrArg UInt32.toNat hfnEq
        rw [heq]; exact hcal.2.2.1
      have har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat := by
        have heq : fns[fnIdx.toNat]'hfn =
            P.fns[((P.callTables[tblIdx.toNat]'h.2.1)[vidx.toNat]'hv.2.1).toNat]'hfs.1 := by
          subst hfns; congr 1; exact congrArg UInt32.toNat hfnEq
        rw [heq]; exact hcal.2.2.2
      let (pc', hi', bank') := CallBank.execCallSp fns fnStackBytes pc hi bank fnIdx argBase retBase
        hhi hbank hfn harg har
      .next pc' hi' mem bank'
    | .ret resBase, h =>
      CallBank.execRetSp fns fnStackBytes pc hi mem bank resBase hhi hbank h.1 h.2
    | .stackAddr d off, h =>
      .next (pc + 1) (Frame.set hi d (bank.sp + off.toUInt64) h hhi) mem bank
    | _, _ => .next pc hi mem bank

/-- Canonical one-step transition for `CallBank` configurations. -/
@[expose] public def stepBank (P : Prog) (c : BankCfg) (hc : BankSafe P c) : BankOut :=
  stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl c.pc c.hi c.mem c.bank
    hc.hmem hc.hhi hc.hbank (P.code[c.pc.toNat]'hc.hpc) hc.hins

public theorem stepBankAux_callTable_eq (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (callTables : Array (Array UInt32)) (hct : callTables = P.callTables)
    (fnStackBytes : Array UInt32) (hfsb : fnStackBytes = P.fnStackBytes)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (tblIdx : UInt32) (idxSlot argBase retBase : Slot) (arity retCount : UInt16)
    (h : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (.callTable tblIdx idxSlot argBase retBase arity retCount)) :
    let vidx := Frame.get hi idxSlot h.1 hhi
    let hv := h.2.2 hhi h.1 h.2.1
    let fnIdx := (P.callTables[tblIdx.toNat]'h.2.1)[vidx.toNat]'hv.2.1
    let hfs := hv.2.2 hv.2.1
    let hcal := hfs.2 hfs.1
    let (pc', hi', bank') := CallBank.execCallSp P.fns P.fnStackBytes pc hi bank fnIdx
      argBase retBase hhi hbank hfs.1 hcal.2.2.1 hcal.2.2.2
    stepBankAux P fns hfns callTables hct fnStackBytes hfsb pc hi mem bank hmem hhi hbank
      (.callTable tblIdx idxSlot argBase retBase arity retCount) h =
    .next pc' hi' mem bank' := by
  subst hfns; subst hct; subst hfsb
  unfold stepBankAux
  simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
  have hcongr : ∀ (f1 f2 : UInt32) (heq : f1 = f2)
      (h1 : f1.toNat < P.fns.size) (h2 : f2.toNat < P.fns.size)
      (ha1 : Frame.SliceOk hi argBase (P.fns[f1.toNat]'h1).arity)
      (ha2 : Frame.SliceOk hi argBase (P.fns[f2.toNat]'h2).arity)
      (hr1 : (P.fns[f1.toNat]'h1).arity.toNat ≤ (P.fns[f1.toNat]'h1).numSlots.toNat)
      (hr2 : (P.fns[f2.toNat]'h2).arity.toNat ≤ (P.fns[f2.toNat]'h2).numSlots.toNat),
      let r1 := CallBank.execCallSp P.fns P.fnStackBytes pc hi bank f1 argBase retBase
        hhi hbank h1 ha1 hr1
      let r2 := CallBank.execCallSp P.fns P.fnStackBytes pc hi bank f2 argBase retBase
        hhi hbank h2 ha2 hr2
      BankOut.next r1.1 r1.2.1 mem r1.2.2 = BankOut.next r2.1 r2.2.1 mem r2.2.2 := by
    intro f1 f2 heq h1 h2 ha1 ha2 hr1 hr2; subst heq; rfl
  refine hcongr _ _ ?_ _ _ _ _ _ _
  have htbl' : tblIdx.toUSize.toNat < P.callTables.size := by
    rw [VM.u32_toUSize_toNat]; exact h.2.1
  have htblEq : P.callTables.uget tblIdx.toUSize htbl' = P.callTables[tblIdx.toNat]'h.2.1 := by
    change P.callTables[tblIdx.toUSize.toNat]'htbl' = P.callTables[tblIdx.toNat]'h.2.1; congr 1
  have hv := h.2.2 hhi h.1 h.2.1
  have hvn : (Frame.get hi idxSlot h.1 hhi).toUSize.toNat =
      (Frame.get hi idxSlot h.1 hhi).toNat := VM.u64_toUSize_toNat_of_lt hv.1
  have hcongr2 : ∀ {a b : Array UInt32} {i j : Nat} (hab : a = b) (hij : i = j)
      (ha : i < a.size) (hb : j < b.size), a[i]'ha = b[j]'hb := by
    intro a b i j hab hij ha hb; subst hab; subst hij; rfl
  exact hcongr2 htblEq hvn _ hv.2.1

private theorem stepSafeAux_mem_size_nonCallRet (P : Prog) (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hcr : isCallOrRet ins = false)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) :
    match VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  cases ins <;> dsimp only [VM.stepSafeAux]
  case call | callTable | ret => simp [isCallOrRet] at hcr
  case trap => exact False.elim hins
  case st1 | st1x | st1d => exact Array.size_uset _
  case st2 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    unfold st2; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]
  case st4 | st4x | st4d =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    unfold st4; exact ByteArray.size_usetUInt32LE ..
  case st8 | st8d | st8x =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    unfold st8; exact ByteArray.size_usetUInt64LE ..
  case umulw dlo dhi a b n m =>
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
    · by_cases h32 : n ≤ 32
      · simp only [h64, h32, Bool.false_eq_true, ↓reduceIte]
      · simp only [h64, h32, Bool.false_eq_true, ↓reduceIte]
  case ashr | rotl | rotr | rotlI | rotrI | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    unfold VM.stepCold; rfl
  all_goals rfl

private theorem stepBankAux_mem_size (P : Prog) (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins) :
    match stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl
        pc hi mem bank hmem hhi hbank ins hins with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  unfold stepBankAux
  by_cases hcr : isCallOrRet ins = false
  · simp only [hcr, ↓reduceDIte]
    rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl pc hi mem hmem hhi ins hcr]
    have hsz := stepSafeAux_mem_size_nonCallRet P pc hi mem hmem hhi ins hcr
      (instrSafe_nonCallRet_irrel hcr hins)
    cases hres : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins _ with
    | done rs mem' => rw [hres] at hsz; exact hsz
    | next pc' hi' mem' ctl' => rw [hres] at hsz; exact hsz
  · simp only [hcr]
    cases ins with
    | call fnIdx argBase retBase =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
    | callTable tblIdx idxSlot argBase retBase arity retCount =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
    | ret resBase =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
      rcases bank with ⟨frames, ctl, overflow, depth, rc, sp⟩
      dsimp only [CallBank.execRetSp]
      by_cases hd1 : depth - 1 < callBankMaxDepth - 1
      · simp only [hd1, ↓reduceDIte]
      · by_cases hz : (depth == 0) = true <;>
          simp only [hd1, hz, Bool.false_eq_true, ↓reduceDIte]
    | stackAddr d off =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
    | _ => simp [isCallOrRet] at hcr

/-- `stepBank` preserves `mem.size` on every transition. -/
public theorem stepBank_mem_size (P : Prog) (c : BankCfg) (hc : BankSafe P c) :
    match stepBank P c hc with
    | .done _ mem' => mem'.size = c.mem.size
    | .next _ _ mem' _ => mem'.size = c.mem.size :=
  stepBankAux_mem_size P c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank
    (P.code[c.pc.toNat]'hc.hpc) hc.hins

/-- Exact-step termination predicate for `stepBank`. -/
public inductive BankHaltsIn (P : Prog) : Nat → BankCfg → Prop where
  | zero {c : BankCfg} (hc : BankSafe P c) :
      (∃ rs mem', stepBank P c hc = .done rs mem') → BankHaltsIn P 0 c
  | succ {n : Nat} {c : BankCfg} (hc : BankSafe P c) :
      (∀ pc' hi' mem' bank', stepBank P c hc = .next pc' hi' mem' bank' →
        BankHaltsIn P n ⟨pc', hi', mem', bank'⟩) → BankHaltsIn P (n + 1) c

/-- Halting predicate for `stepBank` (existentially quantified step count). -/
@[expose] public def BankHalts (P : Prog) (c : BankCfg) : Prop :=
  ∃ n, BankHaltsIn P n c

public theorem BankHalts.bankSafe {P : Prog} {c : BankCfg} (h : BankHalts P c) : BankSafe P c := by
  rcases h with ⟨n, hn⟩
  cases hn with
  | zero hc _ => exact hc
  | succ hc _ => exact hc

public theorem BankHalts.next {P : Prog} {c : BankCfg} (h : BankHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hstep : stepBank P c h.bankSafe = .next pc' hi' mem' bank') :
    BankHalts P ⟨pc', hi', mem', bank'⟩ := by
  rcases h with ⟨n, hn⟩
  cases hn with
  | zero hc hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    have hEq : BankOut.done rs mem = .next pc' hi' mem' bank' := hd.symm.trans hstep
    cases hEq
  | succ hc hnext =>
    exact ⟨_, hnext pc' hi' mem' bank' hstep⟩

/-- Step-decreasing relation on halting `BankCfg`s (well-founded termination measure for
`Pack64VM.runPackedLoop`). -/
@[expose] public def BankRel (P : Prog) (y x : { c : BankCfg // BankHalts P c }) : Prop :=
  stepBank P x.1 x.2.bankSafe = .next y.1.pc y.1.hi y.1.mem y.1.bank

private theorem bankRel_acc_in (P : Prog) :
    ∀ (n : Nat) (c : BankCfg) (_hn : BankHaltsIn P n c) (h : BankHalts P c),
      Acc (BankRel P) ⟨c, h⟩
  | 0, c, .zero hc hdone, h =>
    Acc.intro (⟨c, h⟩ : { c : BankCfg // BankHalts P c }) fun y hy => by
      obtain ⟨rs, mem, hd⟩ := hdone
      have hEq : BankOut.done rs mem = .next y.1.pc y.1.hi y.1.mem y.1.bank :=
        hd.symm.trans hy
      cases hEq
  | n + 1, c, .succ hc hnext, h =>
    Acc.intro (⟨c, h⟩ : { c : BankCfg // BankHalts P c }) fun y hy =>
      bankRel_acc_in P n y.1 (hnext y.1.pc y.1.hi y.1.mem y.1.bank hy) y.2

public theorem bankRel_wf (P : Prog) : WellFounded (BankRel P) :=
  ⟨fun ⟨c, h⟩ => by
    obtain ⟨n, hn⟩ := h
    exact bankRel_acc_in P n c hn ⟨n, hn⟩⟩

public instance instBankRelWF (P : Prog) :
    WellFoundedRelation { c : BankCfg // BankHalts P c } where
  rel := BankRel P
  wf := bankRel_wf P

end LeanQbe.T.FastInterp
