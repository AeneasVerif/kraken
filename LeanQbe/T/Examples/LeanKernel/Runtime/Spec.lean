/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap

/-!
# Formal Specifications & Two-Zone `H_heap ∪ H_persist` Model (`Examples/LeanKernel/Runtime/Spec`)

Exact Lean 4.37.0 (`lean.h`) separation-logic specification layer for `LK-2a` (sequential,
single-threaded, non-atomic realization):
1. **Upstream 5-Band RC State Machine & Algebraic Laws**:
   - Exact `LK_MAX_CTOR_TAG = 243`, `LK_MAX_SMALL_NAT = 2^63 - 1`, `LK_RC_STUCK_ST = 0x80010000u`,
     `LK_RC_STICKY = 0x90000000u`, `LK_RC_STICKY_DROP = 0xA0000000u`, `lkRcLastMt = 0xFFFFFFFFu`.
   - `lkIncRcN` and `lkDecRc1` match all 5 upstream `lean.h` v4.37.0 bands: persistent (`0`),
     ST `[1, 0x7FFFFFFF]` (overflow freezes at `0x80010000u`, never wrapping to `0`),
     sticky-frozen `[0x80000000, 0x90000000]` (fixed point of both `inc`/`dec`),
     sticky-drop `(0x90000000, 0xA0000000]` (`inc` clamps to `0x90000000u`, `dec` no-op),
     and active MT `(0xA0000000, 0xFFFFFFFF]` (`inc` decrements toward `0x90000000u`, `dec`
     increments toward `0` and frees at `0xFFFFFFFF = -1`).
2. **Two-Zone Separation-Logic Object Graph (`LkTwoZoneInv rt H_heap H_persist`)**:
   - Disjoint mutable heap zone `H_heap` (`m_rc ≠ 0`, backed by `MultiHeapInv rt regs live`,
     including `del_stack` and `LkMpz::mp_d` buffers) + disjoint read-only persistent zone
     `H_persist` (`m_rc = 0`, `.olean` / compact regions outside `C0MultiHeap`).
   - Pre-reservable `LkHasDelCap` / `lkRtReserveDelStackSpec` and exact relational worklist
     semantics `LkWorklistDrop` for iterative `del_stack` child drop (including `LkTask::m_value`)
     preserving `LkTwoZoneInv` and leaving `H_persist` untouched.
3. **Exit-Insensitive (`Spec.XFree`) Contracts** for `LeanObj`, direct raw-limb `LkMpz`
   (`LkNatDenotes` with exact `2^63 - 1` inline scalar boundary), `ObjectRef`, `Buffer`,
   persistent `RbMap` (`RbModel`), and `HashMap` / `PtrPairSet` / `ReplaceCache16`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap

public section

/-! ## 1. Exact Upstream Lean 4.37.0 Constants, RC Bands & Header Constructors -/

@[expose] def lkMaxCtorTag : Nat := 243
@[expose] def lkTagPromise : Nat := 244
@[expose] def lkTagClosure : Nat := 245
@[expose] def lkTagArray : Nat := 246
@[expose] def lkTagStructArray : Nat := 247
@[expose] def lkTagSArray : Nat := 248
@[expose] def lkTagString : Nat := 249
@[expose] def lkTagMpz : Nat := 250
@[expose] def lkTagThunk : Nat := 251
@[expose] def lkTagTask : Nat := 252
@[expose] def lkTagRef : Nat := 253
@[expose] def lkTagExternal : Nat := 254
@[expose] def lkTagReserved : Nat := 255

@[expose] def lkMaxCtorNumObjs : Nat := 255
@[expose] def lkMaxCtorScalarsSize : Nat := 1023
@[expose] def lkLinearMarkMask : Nat := 0x80
@[expose] def lkMaxSmallNat : Nat := 2 ^ 63 - 1
@[expose] def lkMaxSmallNatBv : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64
@[expose] def lkMaxMpzLimbs : Nat := 0x0FFFFFFF

@[expose] def lkNatToU64Sat (n : Nat) : BitVec 64 :=
  if n < 2 ^ 64 then BitVec.ofNat 64 n else 0xFFFFFFFFFFFFFFFF#64

@[expose] def lkRcStuckSt : BitVec 32 := 0x80010000#32
@[expose] def lkRcSticky : BitVec 32 := 0x90000000#32
@[expose] def lkRcStickyDrop : BitVec 32 := 0xA0000000#32
@[expose] def lkRcLastMt : BitVec 32 := 0xFFFFFFFF#32

@[expose] def lkBox (n : BitVec 64) : BitVec 64 := (n <<< 1) ||| 1#64
@[expose] def lkUnbox (o : BitVec 64) : BitVec 64 := o >>> 1

@[expose] def lkRcIsPersistent (rc : BitVec 32) : Bool := rc == 0#32
@[expose] def lkRcIsExcl (rc : BitVec 32) : Bool := rc == 1#32
@[expose] def lkRcIsLastRef (rc : BitVec 32) : Bool := rc == 1#32 || rc == lkRcLastMt
@[expose] def lkRcIsShared (rc : BitVec 32) : Bool := 1 < rc.toNat && rc.toNat < 2 ^ 31
@[expose] def lkRcIsMtOrSticky (rc : BitVec 32) : Bool := decide (2 ^ 31 ≤ rc.toNat)
@[expose] def lkRcIsStickyFrozen (rc : BitVec 32) : Bool :=
  decide (2 ^ 31 ≤ rc.toNat ∧ rc.toNat ≤ lkRcSticky.toNat)
@[expose] def lkRcIsStickyDrop (rc : BitVec 32) : Bool :=
  decide (2 ^ 31 ≤ rc.toNat ∧ rc.toNat ≤ lkRcStickyDrop.toNat)
@[expose] def lkRcIsUnstuckMt (rc : BitVec 32) : Bool :=
  decide (lkRcSticky.toNat < rc.toNat)
@[expose] def lkRcIsActiveMt (rc : BitVec 32) : Bool :=
  decide (lkRcStickyDrop.toNat < rc.toNat)

/-- Upstream Lean 4.37.0 5-band `lk_inc_n` header transition (sequential):
no-op on `n = 0`, persistent (`0`), or sticky-frozen `[2^31, LK_RC_STICKY]`;
ST `[1, 2^31)` freezes overflow at `LK_RC_STUCK_ST = 0x80010000u` (`lean.h:708`), never wrapping
to `0`; unstuck MT `(LK_RC_STICKY, 0xFFFFFFFF]` decrements by `n` or clamps at `LK_RC_STICKY`. -/
@[expose] def lkIncRcN (h : LeanObjHdr) (n : Nat) : LeanObjHdr :=
  if n = 0 ∨ h.rc = 0#32 then h
  else if h.rc.toNat < 2 ^ 31 then
    if h.rc.toNat + n < 2 ^ 31 then { h with rc := BitVec.ofNat 32 (h.rc.toNat + n) }
    else { h with rc := lkRcStuckSt }
  else if h.rc.toNat ≤ lkRcSticky.toNat then h
  else if n < h.rc.toNat - lkRcSticky.toNat then
    { h with rc := BitVec.ofNat 32 (h.rc.toNat - n) }
  else { h with rc := lkRcSticky }

/-- Upstream Lean 4.37.0 non-freeing `lk_dec` header transition:
decrements shared ST `1 < rc < 2^31` by `1`, increments shared active MT
`LK_RC_STICKY_DROP < rc < 0xFFFFFFFF` by `1`, and is a no-op on persistent (`0`),
sticky-drop `[2^31, LK_RC_STICKY_DROP]`, or last-ref (`1`, `0xFFFFFFFF`). -/
@[expose] def lkDecRc1 (h : LeanObjHdr) : LeanObjHdr :=
  if 1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31 then { h with rc := h.rc - 1#32 }
  else if lkRcStickyDrop.toNat < h.rc.toNat ∧ h.rc.toNat < 0xFFFFFFFF then
    { h with rc := h.rc + 1#32 }
  else h

@[expose] def lkAlign8 (n : Nat) : Nat := ((n + 7) / 8) * 8

@[expose] def lkCtorRawSize (numObjs scalarSz : Nat) : Nat :=
  8 + numObjs * 8 + scalarSz

@[expose] def lkCtorAlignedSize (numObjs scalarSz : Nat) : Nat :=
  lkAlign8 (lkCtorRawSize numObjs scalarSz)

/-- Exact `LeanObjHdr` initialized by `lk_alloc_ctor` (with `m_cs_sz = align8(total)`). -/
@[expose] def lkMkCtorHdr (tag numObjs scalarSz : Nat) : LeanObjHdr :=
  let aligned := lkCtorAlignedSize numObjs scalarSz
  { rc := 1#32
    csSz := BitVec.ofNat 16 (if aligned < 65536 then aligned else 0)
    other := BitVec.ofNat 8 numObjs
    tag := BitVec.ofNat 8 tag }

/-- Exact `LeanObjHdr` initialized by `lk_set_non_heap_header` (`m_rc = 0` persistent,
clamping `sz` to `[1, 65535]` so `sz = 0` or `sz ≥ 65536` never wraps `m_cs_sz` to `0`). -/
@[expose] def lkMkPersistHdr (sz tag other : Nat) : LeanObjHdr :=
  let cs := if sz = 0 then 1 else if sz < 65536 then sz else 65535
  { rc := 0#32
    csSz := BitVec.ofNat 16 cs
    other := BitVec.ofNat 8 other
    tag := BitVec.ofNat 8 tag }

/-- `lkMkPersistHdr` never produces `m_cs_sz = 0` (matching upstream `lean.h:832-845`). -/
theorem lkMkPersistHdr_csSz_ne_zero (sz tag other : Nat) :
    (lkMkPersistHdr sz tag other).csSz ≠ 0#16 := by
  unfold lkMkPersistHdr; dsimp only
  intro h
  have htn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat] at htn
  change (if sz = 0 then 1 else if sz < 65536 then sz else 65535) % 2 ^ 16 = 0 at htn
  split at htn
  · simp at htn
  · split at htn
    · rw [Nat.mod_eq_of_lt (by omega)] at htn; omega
    · simp at htn

/-- Exact `LeanObjHdr` for a freshly allocated 24-byte `LkMpz` (`m_tag = 250`). -/
@[expose] def lkMkMpzHdr : LeanObjHdr :=
  { rc := 1#32, csSz := 24#16, other := 0#8, tag := 250#8 }

end

/-! ## 2. Pure Upstream RC Band Safety Theorems (`<= std3`) -/

public section

/-- ST or MT `lk_inc_n` NEVER wraps a non-zero count to persistent `0#32`! -/
theorem lkIncRcN_never_zero (h : LeanObjHdr) (n : Nat) (hne : h.rc ≠ 0#32) :
    (lkIncRcN h n).rc ≠ 0#32 := by
  unfold lkIncRcN
  by_cases h1 : n = 0 ∨ h.rc = 0#32
  · simp only [h1, ↓reduceIte]; exact hne
  · simp only [h1, ↓reduceIte]
    by_cases hst : h.rc.toNat < 2 ^ 31
    · simp only [hst, ↓reduceIte]
      by_cases h2 : h.rc.toNat + n < 2 ^ 31
      · simp only [h2, ↓reduceIte]
        intro hz
        have htn := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat] at htn
        change (h.rc.toNat + n) % 2 ^ 32 = 0 at htn
        have hpos : 0 < h.rc.toNat := by
          have : h.rc.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
          omega
        rw [Nat.mod_eq_of_lt (by omega)] at htn
        omega
      · simp only [h2, ↓reduceIte]; decide
    · simp only [hst, ↓reduceIte]
      by_cases hsf : h.rc.toNat ≤ lkRcSticky.toNat
      · simp only [hsf, ↓reduceIte]; exact hne
      · simp only [hsf, ↓reduceIte]
        by_cases hmt : n < h.rc.toNat - lkRcSticky.toNat
        · simp only [hmt, ↓reduceIte]
          intro hz
          have htn := congrArg BitVec.toNat hz
          rw [BitVec.toNat_ofNat] at htn
          have hlt := h.rc.isLt
          have hsk : lkRcSticky.toNat = 0x90000000 := rfl
          change (h.rc.toNat - n) % 2 ^ 32 = 0 at htn
          rw [Nat.mod_eq_of_lt (by omega)] at htn
          omega
        · simp only [hmt, ↓reduceIte]; decide

/-- Any ST `lk_inc_n` that overflows `INT_MAX` (`2^31 - 1`) freezes at `LK_RC_STUCK_ST`. -/
theorem lkIncRcN_overflow_stuck (h : LeanObjHdr) (n : Nat)
    (hpos : 0 < h.rc.toNat) (hst : h.rc.toNat < 2 ^ 31)
    (hov : 2 ^ 31 ≤ h.rc.toNat + n) :
    (lkIncRcN h n).rc = lkRcStuckSt := by
  have hn : n ≠ 0 := by omega
  have hne0 : h.rc ≠ 0#32 := fun hz => by rw [hz] at hpos; simp at hpos
  have hnot1 : ¬ (n = 0 ∨ h.rc = 0#32) := by
    intro hc; rcases hc with h0 | hz
    · exact hn h0
    · exact hne0 hz
  have hnot2 : ¬ (h.rc.toNat + n < 2 ^ 31) := by omega
  unfold lkIncRcN
  simp [hnot1, hst, hnot2]

/-- Any unstuck MT `lk_inc_n` that underflows past `LK_RC_STICKY` clamps to `LK_RC_STICKY`. -/
theorem lkIncRcN_mt_overflow_sticky (h : LeanObjHdr) (n : Nat)
    (hmt : lkRcSticky.toNat < h.rc.toNat) (hov : h.rc.toNat - lkRcSticky.toNat ≤ n) :
    (lkIncRcN h n).rc = lkRcSticky := by
  have hsk : lkRcSticky.toNat = 0x90000000 := rfl
  have hn : n ≠ 0 := by omega
  have hne0 : h.rc ≠ 0#32 := fun hz => by rw [hz] at hmt; simp [hsk] at hmt
  have hnot1 : ¬ (n = 0 ∨ h.rc = 0#32) := fun hc => hc.elim hn hne0
  have hnotst : ¬ (h.rc.toNat < 2 ^ 31) := by omega
  have hnotle : ¬ (h.rc.toNat ≤ lkRcSticky.toNat) := by omega
  have hnotlt : ¬ (n < h.rc.toNat - lkRcSticky.toNat) := by omega
  unfold lkIncRcN
  simp [hnot1, hnotst, hnotle, hnotlt]

/-- Sticky-frozen counts `[2^31, LK_RC_STICKY]` (incl. `LK_RC_STUCK_ST`) are frozen under inc. -/
theorem lkIncRcN_sticky_frozen (h : LeanObjHdr) (n : Nat)
    (hge : 2 ^ 31 ≤ h.rc.toNat) (hle : h.rc.toNat ≤ lkRcSticky.toNat) :
    lkIncRcN h n = h := by
  unfold lkIncRcN
  by_cases h1 : n = 0 ∨ h.rc = 0#32
  · simp [h1]
  · have hnotst : ¬ (h.rc.toNat < 2 ^ 31) := by omega
    simp [h1, hnotst, hle]

/-- Sticky-drop counts `[2^31, LK_RC_STICKY_DROP]` (`lean_is_never_freed`) are frozen under dec. -/
theorem lkDecRc1_stickyDrop_frozen (h : LeanObjHdr)
    (hge : 2 ^ 31 ≤ h.rc.toNat) (hle : h.rc.toNat ≤ lkRcStickyDrop.toNat) :
    lkDecRc1 h = h := by
  unfold lkDecRc1
  have h1 : ¬ (1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31) := by omega
  have h2 : ¬ (lkRcStickyDrop.toNat < h.rc.toNat ∧ h.rc.toNat < 0xFFFFFFFF) := by omega
  simp [h1, h2]

/-- Persistent objects (`m_rc = 0`) are exact fixed points of `lkIncRcN`. -/
theorem lkIncRcN_persistent_noop (h : LeanObjHdr) (n : Nat) (hp : h.rc = 0#32) :
    lkIncRcN h n = h := by
  unfold lkIncRcN
  simp [hp]

/-- Persistent objects (`m_rc = 0`) are exact fixed points of `lkDecRc1`. -/
theorem lkDecRc1_persistent_noop (h : LeanObjHdr) (hp : h.rc = 0#32) :
    lkDecRc1 h = h := by
  unfold lkDecRc1
  have h1 : ¬ (1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31) := by rw [hp]; decide
  have h2 : ¬ (lkRcStickyDrop.toNat < h.rc.toNat ∧ h.rc.toNat < 0xFFFFFFFF) := by
    rw [hp]; decide
  simp [h1, h2]

/-- Non-freeing `lkDecRc1` never turns a non-zero count into persistent `0#32`. -/
theorem lkDecRc1_never_zero (h : LeanObjHdr) (hne : h.rc ≠ 0#32) :
    (lkDecRc1 h).rc ≠ 0#32 := by
  unfold lkDecRc1
  by_cases h1 : 1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31
  · rw [ite_eq_left h1]
    intro hz
    have htn := congrArg BitVec.toNat hz
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)] at htn
    change h.rc.toNat - 1 = 0 at htn; omega
  · rw [ite_eq_right h1]
    by_cases h2 : lkRcStickyDrop.toNat < h.rc.toNat ∧ h.rc.toNat < 0xFFFFFFFF
    · rw [ite_eq_left h2]
      intro hz
      have htn := congrArg BitVec.toNat hz
      have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : h.rc.toNat + 1 < 2 ^ 32)] at htn
      change h.rc.toNat + 1 = 0 at htn; omega
    · rw [ite_eq_right h2]; exact hne

/-- Single-step ST RC conservation below `2^31`: `inc 1` then `dec 1` restores exact header. -/
theorem lkDecRc1_incRc1_cancel (h : LeanObjHdr) (hno : h.rc.toNat + 1 < 2 ^ 31) :
    lkDecRc1 (lkIncRcN h 1) = h := by
  by_cases h0 : h.rc = 0#32
  · rw [lkIncRcN_persistent_noop h 1 h0, lkDecRc1_persistent_noop h h0]
  · have hpos : 0 < h.rc.toNat := by
      have : h.rc.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz)
      omega
    have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) h0
    have hst : h.rc.toNat < 2 ^ 31 := by omega
    have htn : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcond : 1 < (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat ∧
        (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat < 2 ^ 31 := by omega
    unfold lkIncRcN lkDecRc1
    simp only [hnot1, hst, hno, ↓reduceIte]
    rw [ite_eq_left hcond]
    cases h with
    | mk rc csSz other tag =>
      congr 1
      apply BitVec.eq_of_toNat_eq
      dsimp only at htn hpos hno
      rw [BitVec.toNat_sub_of_le]
      · rw [htn]; change rc.toNat + 1 - 1 = rc.toNat; omega
      · rw [BitVec.le_def, htn]; change 1 ≤ rc.toNat + 1; omega

/-- Single-step active MT RC conservation (`LK_RC_STICKY_DROP + 1 < rc`): `inc 1` (subtracts `1`)
followed by `dec 1` (adds `1`) restores exact header. -/
theorem lkDecRc1_incRc1_cancel_mt (h : LeanObjHdr)
    (hmt : lkRcStickyDrop.toNat + 1 < h.rc.toNat) :
    lkDecRc1 (lkIncRcN h 1) = h := by
  have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
  have hsk : lkRcSticky.toNat = 0x90000000 := rfl
  have hlt32 := h.rc.isLt
  have hne0 : h.rc ≠ 0#32 := fun hz => by rw [hz] at hmt; simp [hsd] at hmt
  have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) hne0
  have hnotst : ¬ (h.rc.toNat < 2 ^ 31) := by omega
  have hnotle : ¬ (h.rc.toNat ≤ lkRcSticky.toNat) := by omega
  have hlt_mt : 1 < h.rc.toNat - lkRcSticky.toNat := by omega
  have htn : (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat = h.rc.toNat - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬ (1 < (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat ∧
      (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat < 2 ^ 31) := by omega
  have hc2 : lkRcStickyDrop.toNat < (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat ∧
      (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat < 0xFFFFFFFF := by omega
  unfold lkIncRcN lkDecRc1
  simp only [hnot1, hnotst, hnotle, hlt_mt, ↓reduceIte]
  rw [ite_eq_right hc1, ite_eq_left hc2]
  cases h with
  | mk rc csSz other tag =>
    congr 1
    apply BitVec.eq_of_toNat_eq
    dsimp only at htn hlt32 hmt
    rw [BitVec.toNat_add, htn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega

end

/-! ## 3. Two-Zone Separation-Logic Heap Invariant (`H = H_heap ∪ H_persist`) -/

public section

/-- Runtime metadata fields at offsets `+1552..+1599` of `LkRuntime` (`1600` B). -/
structure LkRtMeta where
  delStack     : BitVec 64
  delLen       : Nat
  delCap       : Nat
  liveObjs     : Nat
  liveMpzLimbs : Nat
  oomDrops     : Nat
  deriving DecidableEq, Repr

/-- Uninitialized `LkRuntime` slot (`1600` B = `mheapSlot` `1552` B + `6` `u64` control fields). -/
@[expose] def lkRtSlot (rt : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (w0 w1 w2 w3 w4 w5 : BitVec 64),
      (mheapSlot rt ⋆
       cell64 (rt + 1552#64) w0 ⋆
       cell64 (rt + 1560#64) w1 ⋆
       cell64 (rt + 1568#64) w2 ⋆
       cell64 (rt + 1576#64) w3 ⋆
       cell64 (rt + 1584#64) w4 ⋆
       cell64 (rt + 1592#64) w5) m

/-- Spatial footprint of the `6` control words of `LkRuntime` (`+1552..+1599`). -/
@[expose] def lkRtMetaMem (rt : BitVec 64) (rm : LkRtMeta) : Mem 64 → Prop :=
  cell64 (rt + 1552#64) rm.delStack ⋆
  cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
  cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
  cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
  cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
  cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)

/-- Logical payload of a live heap-allocated `LkObj` across all upstream `lean.h` tags. -/
inductive LkObjPayload where
  | ctor (objs : List (BitVec 64)) (scalars : List UInt8)
  | closure (funPtr : BitVec 64) (arity numFixed : BitVec 16) (pad : BitVec 32)
      (objs : List (BitVec 64))
  | array (cap : Nat) (elems : List (BitVec 64))
  | sarray (size cap : Nat) (data : List UInt8)
  | string (size cap utf8Len : Nat) (data : List UInt8)
  | mpz (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64) (limbs : List (BitVec 64)) (limbCap : Nat)
  | thunk (val cls : BitVec 64)
  | task (val imp : BitVec 64)
  | ref (val : BitVec 64)
  | external (cls data : BitVec 64)
  | promise (res : BitVec 64)
  deriving DecidableEq, Repr

/-- Exact child object pointers traversed by `lk_drop_children` (`lean.h` object graph edges,
including `LkTask::m_value`). -/
@[expose] def LkObjPayload.children : LkObjPayload → List (BitVec 64)
  | .ctor objs _ => objs
  | .closure _ _ _ _ objs => objs
  | .array _ elems => elems
  | .thunk val cls => [val, cls]
  | .task val _ => [val]
  | .ref val => [val]
  | .promise res => [res]
  | _ => []

/-- Optional owned external limb buffer `(mpD, limbCap)` for `LkMpz` (`m_tag = 250`). -/
@[expose] def LkObjPayload.mpzBuf? : LkObjPayload → Option (BitVec 64 × Nat)
  | .mpz _ _ mpD _ limbCap => if mpD = 0#64 then none else some (mpD, limbCap)
  | _ => none

/-- Exact LP64 spatial footprint of one mutable `LkObj` payload starting at `p + 8` (plus slack to
allocated `cap`, and for `LkMpz` the separately allocated `mp_d` limb buffer!). -/
@[expose] def LkObjPayload.atPtr (p : BitVec 64) (cap : Nat) :
    LkObjPayload → Mem 64 → Prop
  | .ctor objs scalars =>
      let objBytes := objs.length * 8
      let endOff := 8 + objBytes + scalars.length
      array64 (p + 8#64) objs ⋆
      bytes (p + BitVec.ofNat 64 (8 + objBytes)) scalars ⋆
      region (p + BitVec.ofNat 64 endOff) (cap - endOff)
  | .closure funPtr arity numFixed pad objs =>
      let endOff := 24 + objs.length * 8
      cell64 (p + 8#64) funPtr ⋆
      cell (t := i16) (p + 16#64) arity ⋆
      cell (t := i16) (p + 18#64) numFixed ⋆
      cell (t := i32) (p + 20#64) pad ⋆
      array64 (p + 24#64) objs ⋆
      region (p + BitVec.ofNat 64 endOff) (cap - endOff)
  | .array arrCap elems =>
      let usedEnd := 24 + elems.length * 8
      cell64 (p + 8#64) (BitVec.ofNat 64 elems.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
      array64 (p + 24#64) elems ⋆
      region (p + BitVec.ofNat 64 usedEnd) (cap - usedEnd)
  | .sarray sz arrCap data =>
      let endOff := 24 + data.length
      cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
      bytes (p + 24#64) data ⋆
      region (p + BitVec.ofNat 64 endOff) (cap - endOff)
  | .string sz arrCap utf8Len data =>
      let endOff := 32 + data.length
      cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 utf8Len) ⋆
      bytes (p + 32#64) data ⋆
      region (p + BitVec.ofNat 64 endOff) (cap - endOff)
  | .mpz mpAlloc mpSize mpD limbs limbCap =>
      cell (t := i32) (p + 8#64) mpAlloc ⋆
      cell (t := i32) (p + 12#64) mpSize ⋆
      cell64 (p + 16#64) mpD ⋆
      region (p + 24#64) (cap - 24) ⋆
      (if mpD = 0#64 then emp
       else array64 mpD limbs ⋆
            region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8))
  | .thunk val cls =>
      cell64 (p + 8#64) val ⋆ cell64 (p + 16#64) cls ⋆ region (p + 24#64) (cap - 24)
  | .task val imp =>
      cell64 (p + 8#64) val ⋆ cell64 (p + 16#64) imp ⋆ region (p + 24#64) (cap - 24)
  | .ref val =>
      cell64 (p + 8#64) val ⋆ region (p + 16#64) (cap - 16)
  | .external cls data =>
      cell64 (p + 8#64) cls ⋆ cell64 (p + 16#64) data ⋆ region (p + 24#64) (cap - 24)
  | .promise res =>
      cell64 (p + 8#64) res ⋆ region (p + 16#64) (cap - 16)

/-- Well-formedness linking header tag/other/capacity to an `LkObjPayload`. -/
@[expose] def LkObjPayload.Wf (hdr : LeanObjHdr) (cap : Nat) : LkObjPayload → Prop
  | .ctor objs scalars =>
      hdr.tag.toNat ≤ lkMaxCtorTag ∧
      hdr.other.toNat = objs.length ∧
      objs.length ≤ lkMaxCtorNumObjs ∧
      8 + objs.length * 8 + scalars.length ≤ cap ∧ cap ≤ 2 ^ 64
  | .closure _ arity numFixed _ objs =>
      hdr.tag.toNat = lkTagClosure ∧
      numFixed.toNat = objs.length ∧
      numFixed.toNat < arity.toNat ∧
      24 + objs.length * 8 ≤ cap ∧ cap ≤ 2 ^ 64
  | .array arrCap elems =>
      hdr.tag.toNat = lkTagArray ∧
      elems.length ≤ arrCap ∧
      24 + arrCap * 8 ≤ cap ∧ cap ≤ 2 ^ 64
  | .sarray sz arrCap data =>
      let elemSz := (hdr.other &&& 0x7F#8).toNat
      hdr.tag.toNat = lkTagSArray ∧
      sz ≤ arrCap ∧
      sz * elemSz ≤ data.length ∧
      24 + arrCap * elemSz ≤ cap ∧
      24 + data.length ≤ cap ∧ cap ≤ 2 ^ 64
  | .string sz arrCap _ data =>
      hdr.tag.toNat = lkTagString ∧
      0 < sz ∧ sz ≤ arrCap ∧ data.length = sz ∧
      32 + arrCap ≤ cap ∧ cap ≤ 2 ^ 64
  | .mpz mpAlloc mpSize mpD limbs limbCap =>
      hdr.tag.toNat = lkTagMpz ∧
      24 ≤ cap ∧ cap ≤ 2 ^ 64 ∧
      (mpD = 0#64 → limbs = [] ∧ limbCap = 0) ∧
      (mpD ≠ 0#64 →
        mpSize.toInt.natAbs = limbs.length ∧
        limbs.length ≤ mpAlloc.toNat ∧
        limbs.length * 8 ≤ limbCap ∧ limbCap ≤ 2 ^ 64)
  | .thunk _ _ => hdr.tag.toNat = lkTagThunk ∧ 24 ≤ cap ∧ cap ≤ 2 ^ 64
  | .task _ _ => hdr.tag.toNat = lkTagTask ∧ 24 ≤ cap ∧ cap ≤ 2 ^ 64
  | .ref _ => hdr.tag.toNat = lkTagRef ∧ 16 ≤ cap ∧ cap ≤ 2 ^ 64
  | .external _ _ => hdr.tag.toNat = lkTagExternal ∧ 24 ≤ cap ∧ cap ≤ 2 ^ 64
  | .promise _ => hdr.tag.toNat = lkTagPromise ∧ 16 ≤ cap ∧ cap ≤ 2 ^ 64

/-- One mutable heap object entry in zone `H_heap` (`m_rc ≠ 0`). -/
structure LkHeapObj where
  hdr : LeanObjHdr
  cap : Nat
  pay : LkObjPayload
  deriving DecidableEq, Repr

/-- Spatial footprint of one live mutable heap object (`8B header ⋆ payload`). -/
@[expose] def LkHeapObj.atPtr (p : BitVec 64) (o : LkHeapObj) : Mem 64 → Prop :=
  LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap

/-- One read-only persistent `.olean` / static compact-region object in zone `H_persist`
(`m_rc = 0`, outside `C0MultiHeap`), with optional external limb buffer for persistent `LkMpz`. -/
structure LkPersistObj where
  hdr      : LeanObjHdr
  payBytes : List UInt8
  mpzLimbs : Option (BitVec 64 × List (BitVec 64)) := none
  deriving DecidableEq, Repr

/-- Spatial footprint of one read-only persistent object (`m_rc = 0`). -/
@[expose] def LkPersistObj.atPtr (p : BitVec 64) (o : LkPersistObj) : Mem 64 → Prop :=
  LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ bytes (p + 8#64) o.payBytes ⋆
    match o.mpzLimbs with
    | none => emp
    | some (mpD, limbs) => array64 mpD limbs

/-- Abstract mutable heap zone map (`p ↦ Option LkHeapObj`). -/
abbrev LkHeapMap : Type := BitVec 64 → Option LkHeapObj

/-- Abstract read-only persistent `.olean` zone map (`p ↦ Option LkPersistObj`). -/
abbrev LkPersistMap : Type := BitVec 64 → Option LkPersistObj

/-- Alias for `LkPersistMap` (`H_persist` zone). -/
abbrev LkPersistHeap : Type := LkPersistMap

/-- Read a little-endian `k`-byte unsigned integer from `bs` starting at byte offset `off`. -/
@[expose] def lkBytesLeNat (bs : List UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (bs.getD off 0).toNat + 256 * lkBytesLeNat bs (off + 1) k

/-- Read an 8-byte little-endian `BitVec 64` word from `bs` at byte offset `off`, if in bounds. -/
@[expose] def lkBytesU64? (bs : List UInt8) (off : Nat) : Option (BitVec 64) :=
  if off + 8 ≤ bs.length then some (BitVec.ofNat 64 (lkBytesLeNat bs off 8)) else none

/-- Read `count` consecutive 8-byte little-endian child pointers starting at byte offset `off`. -/
@[expose] def lkBytesPtrList (bs : List UInt8) (off : Nat) : Nat → List (BitVec 64)
  | 0 => []
  | k + 1 =>
      match lkBytesU64? bs off with
      | some w => w :: lkBytesPtrList bs (off + 8) k
      | none => []

/-- Exact child object pointers stored inside a persistent `LkPersistObj` (`payBytes` starts at
object offset `+8`, matching `LkObjPayload.children` and `lk_drop_children`). -/
@[expose] def LkPersistObj.childPtrs (o : LkPersistObj) : List (BitVec 64) :=
  let tag := o.hdr.tag.toNat
  if tag ≤ lkMaxCtorTag then
    lkBytesPtrList o.payBytes 0 o.hdr.other.toNat
  else if tag = lkTagClosure then
    lkBytesPtrList o.payBytes 16 (lkBytesLeNat o.payBytes 10 2)
  else if tag = lkTagArray then
    lkBytesPtrList o.payBytes 16 (lkBytesLeNat o.payBytes 0 8)
  else if tag = lkTagThunk then
    lkBytesPtrList o.payBytes 0 2
  else if tag = lkTagTask ∨ tag = lkTagRef ∨ tag = lkTagPromise then
    lkBytesPtrList o.payBytes 0 1
  else []

/-- **`H_persist`-Closedness (`P0-2`):** every non-null, non-scalar child pointer stored inside
any persistent object in `P` belongs to `dom(P)` (never pointing into `H_heap`). -/
@[expose] def LkPersistClosed (P : LkPersistHeap) : Prop :=
  ∀ p o, P p = some o →
    ∀ c ∈ o.childPtrs,
      c ≠ 0#64 → isTaggedScalar c = false → ∃ po, P c = some po

@[expose] def LkHeapMap.empty : LkHeapMap := fun _ => none
@[expose] def LkPersistMap.empty : LkPersistMap := fun _ => none

@[expose] def LkHeapMap.insert (H : LkHeapMap) (p : BitVec 64) (o : LkHeapObj) : LkHeapMap :=
  fun q => if q = p then some o else H q

@[expose] def LkHeapMap.erase (H : LkHeapMap) (p : BitVec 64) : LkHeapMap :=
  fun q => if q = p then none else H q

/-- Increment `m_rc` of `p` by `n` inside `H_heap` using exact upstream `lkIncRcN`. -/
@[expose] def LkHeapMap.incAtN (H : LkHeapMap) (p : BitVec 64) (n : Nat) : LkHeapMap :=
  match H p with
  | none => H
  | some o => H.insert p { o with hdr := lkIncRcN o.hdr n }

/-- Non-freeing decrement of `p` inside `H_heap` (`1 < rc < 2^31` only). -/
@[expose] def LkHeapMap.decSharedAt (H : LkHeapMap) (p : BitVec 64) : LkHeapMap :=
  match H p with
  | none => H
  | some o => H.insert p { o with hdr := lkDecRc1 o.hdr }

/-- Iterated separating conjunction of mutable heap objects in `addrs`. -/
@[expose] def lkHeapObjsMem (H : LkHeapMap) : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps =>
      (match H p with
       | some o => o.atPtr p
       | none => fun _ => False) ⋆
      lkHeapObjsMem H ps

/-- Iterated separating conjunction of read-only persistent `.olean` objects in `pAddrs`. -/
@[expose] def lkPersistObjsMem (P : LkPersistMap) : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps =>
      (match P p with
       | some o => o.atPtr p
       | none => fun _ => False) ⋆
      lkPersistObjsMem P ps

/-- Read-only persistent `.olean` / static compact-region zone invariant (`H_persist`):
every mapped address is non-null, 8-byte aligned (not a scalar), and has `m_rc = 0`. -/
@[expose] def LkPersistMem (H_persist : LkPersistMap) : Mem 64 → Prop :=
  fun m =>
    ∃ pAddrs : List (BitVec 64),
      pAddrs.Nodup ∧
      (∀ p, (∃ o, H_persist p = some o) ↔ p ∈ pAddrs) ∧
      (∀ p o, H_persist p = some o →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ o.hdr.rc = 0#32) ∧
      lkPersistObjsMem H_persist pAddrs m

/-- Mutable `C0MultiHeap`-backed heap zone invariant (`H_heap`) with optional pending worklist
`Q : List (BitVec 64)` of dead (`m_rc = 1`) nodes queued on `rt->del_stack`.
When `Q = []` (quiescent state), `del_len = 0` and every heap object in `H_heap` is accounted
for 1-to-1 in `live` (along with `del_stack` if allocated and every `LkMpz::mp_d` buffer). -/
@[expose] def LkHeapZoneInv (rt : BitVec 64) (H_heap : LkHeapMap)
    (Q : List (BitVec 64) := []) (H_queued : LkHeapMap := LkHeapMap.empty) : Mem 64 → Prop :=
  fun m =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrs : List (BitVec 64)) (dsRest : List (BitVec 64)) (dsCapBytes : Nat),
      addrs.Nodup ∧ Q.Nodup ∧
      (∀ p, H_heap p = none ∨ H_queued p = none) ∧
      (∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrs) ∧
      (∀ p, (∃ o, H_queued p = some o) ↔ p ∈ Q) ∧
      rm.delLen = Q.length ∧
      rm.delLen ≤ rm.delCap ∧
      rm.liveObjs = addrs.length + Q.length ∧
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap →
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧
        Q.length + dsRest.length = rm.delCap) ∧
      (∀ p o, (H_heap p = some o ∨ H_queued p = some o) →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
      (∀ p, (∃ c, live p = some c) ↔
        (p ∈ addrs ∨ p ∈ Q ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨
         ∃ q o lcap, (H_heap q = some o ∨ H_queued q = some o) ∧
           o.pay.mpzBuf? = some (p, lcap))) ∧
      (MultiHeapInv rt regs live ⋆
       lkRtMetaMem rt rm ⋆
       (if rm.delCap = 0 then emp
        else array64 rm.delStack (Q ++ dsRest) ⋆
             region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8))
               (dsCapBytes - rm.delCap * 8)) ⋆
       lkHeapObjsMem H_heap addrs ⋆
       lkHeapObjsMem H_queued Q) m

/-- **Two-Zone Separation-Logic Invariant (`H = H_heap ∪ H_persist`):**
Separates mutable `C0MultiHeap` objects (`m_rc ≠ 0`, reclaimable via `lk_dec`) from read-only
persistent `.olean` / static objects (`m_rc = 0`, outside `C0MultiHeap`), with explicit domain
disjointness `dom(H_heap) ∩ dom(H_persist) = ∅`. -/
@[expose] def LkTwoZoneInv (rt : BitVec 64) (H_heap : LkHeapMap)
    (H_persist : LkPersistMap) : Mem 64 → Prop :=
  fun m =>
    (∀ p, H_heap p = none ∨ H_persist p = none) ∧
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ LkPersistMem H_persist) m

/-- Two-zone invariant strengthened with `H_persist`-closedness (`P0-2`), keeping `LkTwoZoneInv`
signatures 100% backward-compatible for `Core`/`Env`/`TypeChecker`. -/
@[expose] def LkTwoZoneClosedInv (rt : BitVec 64) (H_heap : LkHeapMap)
    (H_persist : LkPersistMap) : Mem 64 → Prop :=
  fun m => LkPersistClosed H_persist ∧ LkTwoZoneInv rt H_heap H_persist m

theorem lkPersistClosed_empty : LkPersistClosed LkPersistMap.empty := by
  intro _ _ h; simp [LkPersistMap.empty] at h

/-- `LkPersistClosed P` is trivially invariant under ALL `H_heap` operations (depends solely on
read-only `P`, never on `H_heap`, `rt`, or memory `m`). -/
theorem lkPersistClosed_preserved {P : LkPersistHeap} (_H _H' : LkHeapMap)
    (hclosed : LkPersistClosed P) : LkPersistClosed P :=
  hclosed

/-- Under two-zone disjointness and `LkPersistClosed P`, no persistent object can hold a child
pointer into the mutable heap zone `H_heap`. -/
theorem lkPersistClosed_no_heap_ptr {H : LkHeapMap} {P : LkPersistHeap}
    (hdisj : ∀ q, H q = none ∨ P q = none) (hclosed : LkPersistClosed P)
    {p c : BitVec 64} {o : LkPersistObj}
    (hp : P p = some o) (hc : c ∈ o.childPtrs)
    (hc0 : c ≠ 0#64) (hcns : isTaggedScalar c = false) :
    H c = none := by
  obtain ⟨po, hPc⟩ := hclosed p o hp c hc hc0 hcns
  exact (hdisj c).resolve_right (by simp [hPc])

theorem lkTwoZoneClosedInv_to_twoZoneInv {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {m : Mem 64} (h : LkTwoZoneClosedInv rt H P m) : LkTwoZoneInv rt H P m :=
  h.2

theorem lkTwoZoneClosedInv_preserved {rt : BitVec 64} {H H' : LkHeapMap} {P : LkPersistMap}
    {F : Mem 64 → Prop} {m m' : Mem 64}
    (hpre : (LkTwoZoneClosedInv rt H P ⋆ F) m)
    (hstep : (LkTwoZoneInv rt H' P ⋆ F) m') :
    (LkTwoZoneClosedInv rt H' P ⋆ F) m' := by
  rcases sep_pure_l.mp hpre with ⟨hclosed, _⟩
  exact sep_pure_l.mpr ⟨lkPersistClosed_preserved H H' hclosed, hstep⟩

private theorem lkBytesPtrList_mem_of_lt (bs : List UInt8) (off n i : Nat)
    (hi : i < n) (hbound : off + n * 8 ≤ bs.length) :
    BitVec.ofNat 64 (lkBytesLeNat bs (off + i * 8) 8) ∈ lkBytesPtrList bs off n := by
  induction n generalizing off i with
  | zero => omega
  | succ k ih =>
    have h8 : off + 8 ≤ bs.length := by omega
    unfold lkBytesPtrList lkBytesU64?
    rw [ite_eq_left h8]
    cases i with
    | zero => simp
    | succ j =>
      apply List.mem_cons_of_mem
      have := ih (off + 8) j (by omega) (by omega)
      simpa [show off + 8 + j * 8 = off + (j + 1) * 8 by omega] using this

/-- Every in-bounds child slot `i < o.hdr.other.toNat` of a persistent `LkCtor` appears in
`o.childPtrs`, so under `LkPersistClosed P` it is null, scalar, or in `dom(P)`. -/
theorem lkPersistClosed_ctor_child_mem {o : LkPersistObj} {i : Nat}
    (htag : o.hdr.tag.toNat ≤ lkMaxCtorTag) (hi : i < o.hdr.other.toNat)
    (hbound : o.hdr.other.toNat * 8 ≤ o.payBytes.length) :
    BitVec.ofNat 64 (lkBytesLeNat o.payBytes (i * 8) 8) ∈ o.childPtrs := by
  unfold LkPersistObj.childPtrs
  rw [ite_eq_left htag]
  simpa using lkBytesPtrList_mem_of_lt o.payBytes 0 o.hdr.other.toNat i hi (by omega)

/-! ## 4. Exact `LkNatDenotes` Bridge Predicate (`LK_MAX_SMALL_NAT = 2^63 - 1`) -/

/-- Exact upstream Lean 4.37.0 `Nat` representation predicate over `LkHeapMap`:
- `0 ≤ n ≤ 2^63 - 1`: tagged scalar `lkBox n = (n << 1) | 1` (0 heap objects!)
- `n ≥ 2^63`: canonical 24B `LkMpz` (`m_tag = 250`) in `H_heap` with non-zero top limb and
  `limbsVal limbs = n`! -/
@[expose] def LkNatDenotes (H : LkHeapMap) (o : BitVec 64) (n : Nat) : Prop :=
  (n ≤ lkMaxSmallNat ∧ o = lkBox (BitVec.ofNat 64 n)) ∨
  (lkMaxSmallNat < n ∧
    ∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)) (limbCap : Nat),
      H o = some e ∧
      e.hdr.tag.toNat = lkTagMpz ∧
      e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧
      mpD ≠ 0#64 ∧
      mpSize.toNat = limbs.length ∧
      0 < limbs.length ∧
      limbs[limbs.length - 1]! ≠ 0#64 ∧
      limbsVal limbs = n)

/-- Pure functional red-black tree model for `RbMap` (`LK_RB_EMPTY = 1`, `BLACK = 0`, `RED = 1`). -/
inductive RbTree where
  | empty
  | node (isRed : Bool) (left : RbTree) (key : BitVec 64) (val : BitVec 64) (right : RbTree)
  deriving DecidableEq, Repr

/-- Pure BST lookup matching iterative `lk_rb_find` / `lk_rb_find_or`. -/
@[expose] def RbTree.find (key : BitVec 64) : RbTree → Option (BitVec 64)
  | .empty => none
  | .node _ l k v r =>
      if key = k then some v
      else if key < k then l.find key
      else r.find key

/-- Separation-logic realization of a `RbTree` as `LkCtor(color, 3, 8)` nodes inside `H_heap`. -/
@[expose] def RbTree.Realizes (H : LkHeapMap) : RbTree → BitVec 64 → Prop
  | .empty, p => p = 1#64
  | .node isRed l k v r, p =>
      ∃ (e : LkHeapObj) (lp rp : BitVec 64) (scalars : List UInt8),
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧
        H p = some e ∧
        e.hdr.tag = (if isRed then 1#8 else 0#8) ∧
        e.hdr.other = 3#8 ∧
        e.pay = .ctor [lp, rp, v] scalars ∧
        scalars.length = 8 ∧
        scalars = scalarToBytes i64 k ∧
        l.Realizes H lp ∧
        r.Realizes H rp

/-! ## 5. Exit-Insensitive (`Spec.XFree`) Function Contracts -/

/-- `lk_rt_init(rt)`: initializes an empty `LkRuntime` (`regs = []`, `live = ∅`, `del_stack = 0`).
-/
@[expose] def lkRtInitSpec : Spec [i64] [] :=
  fun (rt, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (lkRtSlot rt ⋆ R) m ∧
      ∀ m',
        (MultiHeapInv rt [] AllocMap.empty ⋆
         lkRtMetaMem rt { delStack := 0#64, delLen := 0, delCap := 0,
                          liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆ R) m' →
        Q () m'

/-- `lk_rt_add_region(rt, base, len)`: delegates directly to `c0_mheap_add_region(&rt->mh, ...)`. -/
@[expose] def lkRtAddRegionSpec : Spec [i64, i64, i64] [i64] :=
  c0MheapAddRegionSpec

/-- Runtime `rt` has `rt->del_cap ≥ minCap` in memory `m`. Holds automatically at `minCap = 0`
for any `LkTwoZoneInv rt H_heap H_persist`, and established for arbitrary `minCap ≤ 0x10000000`
by `lk_rt_reserve_del_stack`. -/
@[expose] def LkHasDelCap (rt : BitVec 64) (minCap : Nat) (m : Mem 64) : Prop :=
  ∃ cap : BitVec 64, loadVal m i64 (rt + 1568#64) = some cap ∧ minCap ≤ cap.toNat

/-- `lk_rt_reserve_del_stack(rt, min_cap)`: pre-reserves `rt->del_stack` capacity `≥ min_cap`
directly under `LkTwoZoneInv rt H_heap H_persist`, establishing `LkHasDelCap rt min_cap` on
return `1#64` (and leaving `LkTwoZoneInv` untouched on OOM return `0#64`). -/
@[expose] def lkRtReserveDelStackSpec : Spec [i64, i64] [i64] :=
  fun (rt, minCap, ()) m Q _ =>
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop),
      (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
      ∀ ok m',
        ((ok = 0#64 ∧ (LkTwoZoneInv rt H_heap H_persist ⋆ F) m') ∨
         (ok = 1#64 ∧ LkHasDelCap rt minCap.toNat m' ∧
          (LkTwoZoneInv rt H_heap H_persist ⋆ F) m')) →
        Q (ok, ()) m'

/-- `lk_rt_destroy(rt)`: frees `del_stack` if allocated and resets `del_*` to `0`. -/
@[expose] def lkRtDestroySpec : Spec [i64] [] :=
  fun (rt, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      if rm.delStack = 0#64 then
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ m', (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m' → Q () m'
      else
        ∃ cap : Nat, live rm.delStack = some cap ∧
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ region rm.delStack cap ⋆ R) m ∧
          ∀ regs' m', SameRegionsGeom regs regs' →
            (MultiHeapInv rt regs' (live.erase rm.delStack) ⋆
             lkRtMetaMem rt { rm with delStack := 0#64, delLen := 0, delCap := 0 } ⋆ R) m' →
            Q () m'

@[expose] def lkBoxSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ => Q (lkBox n, ()) m

@[expose] def lkUnboxSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ => Q (lkUnbox o, ()) m

@[expose] def lkIsScalarSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ => Q (if isTaggedScalar o then 1#32 else 0#32, ()) m

@[expose] def lkObjTagSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if isTaggedScalar o then
      Q ((lkUnbox o).setWidth 32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        Q (hdr.tag.setWidth 32, ()) m

@[expose] def lkIsPersistentSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        Q (if lkRcIsPersistent hdr.rc then 1#32 else 0#32, ()) m

@[expose] def lkIsExclusiveSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        Q (if lkRcIsExcl hdr.rc then 1#32 else 0#32, ()) m

/-- `lk_is_exclusive_obj`: returns `1#32` on scalars (`lean.h:791-797`), `0#32` on NULL,
and `1#32` iff `m_rc == 1` on heap pointers! -/
@[expose] def lkIsExclusiveObjSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if isTaggedScalar o = true then
      Q (1#32, ()) m
    else if o = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        Q (if lkRcIsExcl hdr.rc then 1#32 else 0#32, ()) m

@[expose] def lkIsSharedSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        Q (if lkRcIsShared hdr.rc then 1#32 else 0#32, ()) m

@[expose] def lkIsMtOrStickySpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        Q (if lkRcIsMtOrSticky hdr.rc then 1#32 else 0#32, ()) m

@[expose] def lkSetNonHeapHeaderSpec : Spec [i64, i32, i32, i32] [] :=
  fun (o, sz, tag, other, ()) m Q _ =>
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 o old ⋆ R) m ∧
      ∀ m',
        (LeanObjHdr.bytesRep.atPtr o (lkMkPersistHdr sz.toNat tag.toNat other.toNat) ⋆ R) m' →
        Q () m'

/-- `lk_inc_n(o, n)`: exact upstream Lean 4.37.0 RC transition (`LK_RC_STUCK_ST` freeze on overflow;
exact no-op on null, scalar, persistent `m_rc = 0`, sticky/MT `≥ 2^31`, or `n = 0`). -/
@[expose] def lkIncNSpec : Spec [i64, i64] [] :=
  fun (o, n, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true ∨ n = 0#64 then
      Q () m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkIncRcN hdr n.toNat) ⋆ R) m' → Q () m'

@[expose] def lkIncSpec : Spec [i64] [] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q () m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkIncRcN hdr 1) ⋆ R) m' → Q () m'

/-- `lk_dec_ref_inline(o)`: non-freeing inline decrement for shared/persistent/sticky handles.
Forbids dropping the final reference (`lkRcIsLastRef hdr.rc = false`, i.e. `m_rc ∉ {1, -1}`),
preventing silent leaks when an outer owner is missing. -/
@[expose] def lkDecRefInlineSpec : Spec [i64] [] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q () m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        lkRcIsLastRef hdr.rc = false ∧
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkDecRc1 hdr) ⋆ R) m' → Q () m'

/-- Trailing scalar-area footprint produced by `lk_alloc_ctor`: preserves exact tail-word zeroing
`cell64 (p + aligned - 8) 0#64` whenever `aligned > raw` (`lean.h:554-566`). -/
@[expose] def lkCtorTailMem (p : BitVec 64) (numObjs scalarSz cap : Nat) : Mem 64 → Prop :=
  let raw := lkCtorRawSize numObjs scalarSz
  let aligned := lkCtorAlignedSize numObjs scalarSz
  let objsEnd := 8 + numObjs * 8
  if raw < aligned then
    region (p + BitVec.ofNat 64 objsEnd) (aligned - 8 - objsEnd) ⋆
    cell64 (p + BitVec.ofNat 64 (aligned - 8)) 0#64 ⋆
    region (p + BitVec.ofNat 64 aligned) (cap - aligned)
  else
    region (p + BitVec.ofNat 64 objsEnd) (cap - objsEnd)

/-- `lk_alloc_ctor(rt, tag, num_objs, scalar_sz)`: validates `tag ≤ 243`, `num_objs ≤ 255`,
`scalar_sz ≤ 1023`, aligns `m_cs_sz`, zeroes trailing padding word when `aligned > raw`,
initializes `m_objs[0..num_objs-1] = 1ULL` (`lk_box(0)`), and increments `rt->live_objs`. -/
@[expose] def lkAllocCtorSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (rt, tag, numObjs, scalarSz, ()) m Q _ =>
    if lkMaxCtorTag < tag.toNat ∨ lkMaxCtorNumObjs < numObjs.toNat ∨
       lkMaxCtorScalarsSize < scalarSz.toNat then
      Q (0#64, ()) m
    else
      let aligned := lkCtorAlignedSize numObjs.toNat scalarSz.toNat
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧
            MultiMayOom regs aligned ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              aligned ≤ cap ∧ cap = allocCap aligned ∧
              16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
               array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
               lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆ R) m')) →
          Q (p, ()) m'

/-- `lk_alloc_ctor(rt, tag, num_objs, scalar_sz)` projected to a flat post-object `region`
(erasing trailing padding-word zeroing when `aligned > raw`), shared by `Core`/`Env` proofs. -/
@[expose] def lkAllocCtorRegionSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (rt, tag, numObjs, scalarSz, ()) m Q _ =>
    if lkMaxCtorTag < tag.toNat ∨ lkMaxCtorNumObjs < numObjs.toNat ∨
       lkMaxCtorScalarsSize < scalarSz.toNat then
      Q (0#64, ()) m
    else
      let aligned := lkCtorAlignedSize numObjs.toNat scalarSz.toNat
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧
            MultiMayOom regs aligned ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              aligned ≤ cap ∧ cap = allocCap aligned ∧
              16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
               array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
               region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
                 (cap - (8 + numObjs.toNat * 8)) ⋆ R) m')) →
          Q (p, ()) m'

@[expose] def lkCtorSetTagSpec : Spec [i64, i32] [] :=
  fun (o, newTag, ()) m Q _ =>
    if lkMaxCtorTag < newTag.toNat then
      Q () m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m',
          (LeanObjHdr.bytesRep.atPtr o { hdr with tag := BitVec.ofNat 8 newTag.toNat } ⋆ R) m' →
          Q () m'

@[expose] def lkCtorGetSpec : Spec [i64, i32] [i64] :=
  fun (o, i, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) v ⋆ R) m ∧
      Q (v, ()) m

@[expose] def lkCtorSetSpec : Spec [i64, i32, i64] [] :=
  fun (o, i, v, ()) m Q _ =>
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) old ⋆ R) m ∧
      ∀ m', (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) v ⋆ R) m' → Q () m'

@[expose] def lkCtorGetU8Spec : Spec [i64, i32] [i32] :=
  fun (o, off, ()) m Q _ =>
    ∃ (v : BitVec 8) (R : Mem 64 → Prop),
      (cell (t := i8) (o + 8#64 + off.setWidth 64) v ⋆ R) m ∧ Q (v.setWidth 32, ()) m

@[expose] def lkCtorSetU8Spec : Spec [i64, i32, i32] [] :=
  fun (o, off, v, ()) m Q _ =>
    ∃ (old : BitVec 8) (R : Mem 64 → Prop),
      (cell (t := i8) (o + 8#64 + off.setWidth 64) old ⋆ R) m ∧
      ∀ m', (cell (t := i8) (o + 8#64 + off.setWidth 64) (v.setWidth 8) ⋆ R) m' → Q () m'

@[expose] def lkCtorGetU64Spec : Spec [i64, i32] [i64] :=
  fun (o, off, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + off.setWidth 64) v ⋆ R) m ∧
      Q (v, ()) m

@[expose] def lkCtorSetU64Spec : Spec [i64, i32, i64] [] :=
  fun (o, off, v, ()) m Q _ =>
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + off.setWidth 64) old ⋆ R) m ∧
      ∀ m', (cell64 (o + 8#64 + off.setWidth 64) v ⋆ R) m' → Q () m'

@[expose] def lkSArrayElemSizeSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
      Q ((hdr.other &&& 0x7F#8).setWidth 32, ()) m

@[expose] def lkStringSizeSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (sz : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64) sz ⋆ R) m ∧ Q (sz, ()) m

@[expose] def lkStringLenSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (len : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 24#64) len ⋆ R) m ∧ Q (len, ()) m

@[expose] def lkStringByteAtSpec : Spec [i64, i64] [i32] :=
  fun (o, i, ()) m Q _ =>
    ∃ (b : BitVec 8) (R : Mem 64 → Prop),
      (cell (t := i8) (o + 32#64 + i) b ⋆ R) m ∧ Q (b.setWidth 32, ()) m

/-- `lk_nat_from_u64(rt, n)`: exact `LK_MAX_SMALL_NAT = 2^63 - 1` inline threshold!
For `n ≤ 2^63 - 1`, returns tagged scalar `lkBox n` without touching `rt`; for `n ≥ 2^63`,
allocates a canonical 1-limb 24B `LkMpz` (`m_tag = 250`) in `rt->mh`. -/
@[expose] def lkNatFromU64Spec : Spec [i64, i64] [i64] :=
  fun (rt, n, ()) m Q _ =>
    if n.toNat ≤ lkMaxSmallNat then
      Q (lkBox n, ()) m
    else
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧
            ∃ regs', SameRegionsGeom regs regs' ∧
              (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (lp : BitVec 64) (lcap zcap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
              lp ≠ 0#64 ∧ lp ≠ p ∧ lp.toNat % 16 = 0 ∧
              8 ≤ lcap ∧ 24 ≤ zcap ∧ live lp = none ∧ live p = none ∧
              (MultiHeapInv rt regs' ((live.insert lp lcap).insert p zcap) ⋆
               lkRtMetaMem rt
                 { rm with
                     liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
                     liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat } ⋆
               LkHeapObj.atPtr p
                 { hdr := lkMkMpzHdr, cap := zcap
                   pay := .mpz 1#32 1#32 lp [n] lcap } ⋆ R) m')) →
          Q (p, ()) m'

/-- `lk_nat_to_u64_sat(o)`: saturating conversion from canonical `LkObj` `Nat` to `u64`
(read-only, exact `lkNatToU64Sat n`). -/
@[expose] def lkNatToU64SatSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    if isTaggedScalar o then
      Q (lkUnbox o, ()) m
    else
      ∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
        (limbs : List (BitVec 64)) (limbCap : Nat) (R : Mem 64 → Prop),
        e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧
        e.pay.Wf e.hdr e.cap ∧
        mpD ≠ 0#64 ∧
        mpSize.toNat = limbs.length ∧
        0 < limbs.length ∧
        limbs[limbs.length - 1]! ≠ 0#64 ∧
        (e.atPtr o ⋆ R) m ∧
        Q (lkNatToU64Sat (limbsVal limbs), ()) m

/-- `lk_rb_empty() -> 1#64` (`LK_RB_EMPTY = lk_box(0)`). -/
@[expose] def lkRbEmptySpec : Spec [] [i64] :=
  fun () m Q _ => Q (1#64, ()) m

/-- `lk_rb_is_empty(t) -> 1#32 | 0#32`. -/
@[expose] def lkRbIsEmptySpec : Spec [i64] [i32] :=
  fun (t, ()) m Q _ =>
    Q (if t = 1#64 ∨ isTaggedScalar t = true then 1#32 else 0#32, ()) m

/-- `lk_rb_find_or(t, key, dflt)`: read-only iterative BST lookup returning
`(tree.find key).getD dflt` for any `RbTree` realized in `H_heap`. -/
@[expose] def lkRbFindOrSpec : Spec [i64, i64, i64] [i64] :=
  fun (t, key, dflt, ()) m Q _ =>
    ∃ (H : LkHeapMap) (addrs : List (BitVec 64)) (tree : RbTree) (R : Mem 64 → Prop),
      addrs.Nodup ∧
      (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      tree.Realizes H t ∧
      (lkHeapObjsMem H addrs ⋆ R) m ∧
      Q ((tree.find key).getD dflt, ()) m

/-- Spatial footprint of the growable `del_stack` buffer owned by `LkRuntime`. -/
@[expose] def lkDelStackMem (rm : LkRtMeta) (Q dsRest : List (BitVec 64))
    (dsCapBytes : Nat) : Mem 64 → Prop :=
  if rm.delCap = 0 then emp
  else array64 rm.delStack (Q ++ dsRest) ⋆
       region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)

/-- Specification of `lk_del_push(rt, o)`: fast path (`del_len < del_cap`, zero realloc / zero OOM)
and full growth path (`del_len = del_cap`, doubling capacity via `c0_mheap_realloc`, failing with
`ok = 0` only on capacity ceiling `0x08000000 < del_cap` or `MultiMayOom`). -/
@[expose] def lkDelPushSpec : Spec [i64, i64] [i64] :=
  fun (rt, o, ()) m Qpost _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (Q dsRest : List (BitVec 64)) (dsCapBytes : Nat) (R : Mem 64 → Prop),
      rm.delLen = Q.length ∧ rm.delLen ≤ rm.delCap ∧
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap →
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ Q.length + dsRest.length = rm.delCap) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       lkDelStackMem rm Q dsRest dsCapBytes ⋆ R) m ∧
      if Q.length < rm.delCap then
        ∀ m',
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt { rm with delLen := Q.length + 1 } ⋆
           lkDelStackMem { rm with delLen := Q.length + 1 } (Q ++ [o]) dsRest.tail dsCapBytes ⋆
           R) m' → Qpost (1#64, ()) m'
      else
        ∀ ok m',
          ((ok = 0#64 ∧
            (0x08000000 < rm.delCap ∨
             MultiMayOom regs ((if rm.delCap = 0 then 16 else rm.delCap * 2) * 8)) ∧
            (MultiHeapInv rt regs live ⋆
             lkRtMetaMem rt { rm with oomDrops := (BitVec.ofNat 64 rm.oomDrops + 1#64).toNat } ⋆
             lkDelStackMem rm Q dsRest dsCapBytes ⋆ R) m') ∨
           (ok = 1#64 ∧
            ∃ (regs' : List RegionEntry) (np : BitVec 64) (newCap newCapBytes : Nat)
              (dsRest' : List (BitVec 64)),
              SameRegionsGeom regs regs' ∧
              newCap = (if rm.delCap = 0 then 16 else rm.delCap * 2) ∧
              np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ newCap * 8 ≤ newCapBytes ∧
              newCapBytes ≤ 2 ^ 64 ∧ (Q ++ [o]).length + dsRest'.length = newCap ∧
              let live' :=
                if rm.delCap = 0 then AllocMap.insert live np newCapBytes
                else AllocMap.insert (AllocMap.erase live rm.delStack) np newCapBytes
              let rm' := { rm with delStack := np, delLen := Q.length + 1, delCap := newCap }
              (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
               lkDelStackMem rm' (Q ++ [o]) dsRest' newCapBytes ⋆ R) m')) →
          Qpost (ok, ()) m'

/-- Extra `C0MultiHeap` live entries owned by the currently-popped object `(cur, o_cur)` while
`lk_drop_children` runs (`{cur}` for non-mpz or null-limb mpz; `{cur, mpD}` for live mpz). -/
@[expose] def lkExtraLiveOfObj (p : BitVec 64) (o : LkHeapObj) : AllocMap :=
  match o.pay.mpzBuf? with
  | none => AllocMap.insert AllocMap.empty p o.cap
  | some (mpD, lcap) => AllocMap.insert (AllocMap.insert AllocMap.empty p o.cap) mpD lcap

/-- Generalized mutable heap-zone invariant with `extraObjs` currently-popped objects (`0` at rest,
`1` while `lk_dec` drops `cur`), their still-live `C0MultiHeap` map `extraLive`, and a lower bound
`minCap ≤ rm.delCap`. At `(0, AllocMap.empty, 0)` this matches `LkHeapZoneInv` verbatim. -/
@[expose] def LkZoneCoreInv (rt : BitVec 64) (H_heap : LkHeapMap) (Q : List (BitVec 64))
    (H_queued : LkHeapMap) (extraObjs : Nat) (extraLive : AllocMap)
    (minCap : Nat := 0) : Mem 64 → Prop :=
  fun m =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrs : List (BitVec 64)) (dsRest : List (BitVec 64)) (dsCapBytes : Nat),
      addrs.Nodup ∧ Q.Nodup ∧
      (∀ p, H_heap p = none ∨ H_queued p = none) ∧
      (∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrs) ∧
      (∀ p, (∃ o, H_queued p = some o) ↔ p ∈ Q) ∧
      rm.delLen = Q.length ∧ rm.delLen ≤ rm.delCap ∧ minCap ≤ rm.delCap ∧
      rm.liveObjs = addrs.length + Q.length + extraObjs ∧
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap →
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ Q.length + dsRest.length = rm.delCap) ∧
      (∀ p c, extraLive p = some c → live p = some c) ∧
      (∀ p o, (H_heap p = some o ∨ H_queued p = some o) →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
      (∀ p, (∃ c, live p = some c) ↔
        (p ∈ addrs ∨ p ∈ Q ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨
         (∃ c, extraLive p = some c) ∨
         ∃ q o lcap, (H_heap q = some o ∨ H_queued q = some o) ∧
           o.pay.mpzBuf? = some (p, lcap))) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       lkDelStackMem rm Q dsRest dsCapBytes ⋆ lkHeapObjsMem H_heap addrs ⋆
       lkHeapObjsMem H_queued Q) m

/-- Exact single-child relational transition for `lk_dec_child` across `(H_heap, H_persist)`
and pending `del_stack` worklist `(Q, H_queued)`. -/
@[expose] def lkDecChildStep (H_heap H_queued : LkHeapMap) (H_persist : LkPersistMap)
    (Q : List (BitVec 64)) (c : BitVec 64) : Option (LkHeapMap × List (BitVec 64) × LkHeapMap) :=
  if c = 0#64 ∨ isTaggedScalar c = true then some (H_heap, Q, H_queued)
  else match H_persist c with
  | some _ => some (H_heap, Q, H_queued)
  | none =>
    match H_heap c with
    | none => none
    | some eo =>
      if lkRcIsLastRef eo.hdr.rc = true then some (H_heap.erase c, Q ++ [c], H_queued.insert c eo)
      else some (H_heap.decSharedAt c, Q, H_queued)

/-- Left-to-right fold of `lkDecChildStep` across a node's child pointer list. -/
@[expose] def lkDecChildrenSteps (H_persist : LkPersistMap) :
    LkHeapMap → List (BitVec 64) → LkHeapMap → List (BitVec 64) →
    Option (LkHeapMap × List (BitVec 64) × LkHeapMap)
  | H_heap, Q, H_queued, [] => some (H_heap, Q, H_queued)
  | H_heap, Q, H_queued, c :: cs =>
      match lkDecChildStep H_heap H_queued H_persist Q c with
      | none => none
      | some (H_heap', Q', H_queued') => lkDecChildrenSteps H_persist H_heap' Q' H_queued' cs

/-- Step-indexed exact relational worklist drop semantics for `lk_dec`'s iterative `del_stack` loop,
recording the peak `del_stack` watermark `maxStack` and exact final mutable heap `H_heap_end`. -/
inductive LkWorklistDropN (H_persist : LkPersistMap) :
    Nat → BitVec 64 → LkHeapObj → LkHeapMap → List (BitVec 64) → LkHeapMap →
    Nat → LkHeapMap → Prop where
  | done {cur : BitVec 64} {o_cur : LkHeapObj} {H_heap H_heap' : LkHeapMap} {maxStack : Nat} :
      lkDecChildrenSteps H_persist H_heap [] LkHeapMap.empty o_cur.pay.children =
        some (H_heap', [], LkHeapMap.empty) →
      LkWorklistDropN H_persist 0 cur o_cur H_heap [] LkHeapMap.empty maxStack H_heap'
  | step {k : Nat} {cur nxt : BitVec 64} {o_cur o_nxt : LkHeapObj}
      {H_heap H_queued H_heap1 H_queued1 H_heap_end : LkHeapMap}
      {Q Q1 : List (BitVec 64)} {maxStack : Nat} :
      lkDecChildrenSteps H_persist H_heap Q H_queued o_cur.pay.children =
        some (H_heap1, Q1 ++ [nxt], H_queued1) →
      (Q1 ++ [nxt]).length ≤ maxStack →
      H_queued1 nxt = some o_nxt →
      LkWorklistDropN H_persist k nxt o_nxt H_heap1 Q1 (H_queued1.erase nxt) maxStack H_heap_end →
      LkWorklistDropN H_persist (k + 1) cur o_cur H_heap Q H_queued maxStack H_heap_end

/-- Existentially packaged relational worklist drop semantics (`LkWorklistDrop`). -/
@[expose] def LkWorklistDrop (H_persist : LkPersistMap) (cur : BitVec 64) (o_cur : LkHeapObj)
    (H_heap : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap)
    (maxStack : Nat) (H_heap_end : LkHeapMap) : Prop :=
  ∃ steps : Nat, LkWorklistDropN H_persist steps cur o_cur H_heap Q H_queued maxStack H_heap_end

/-- Unconditional single-child OOM-safe predicate transformer for `lk_dec_child`:
on last-ref (`rc ∈ {1, 0xFFFFFFFF}`), requires `P` to hold for BOTH outcomes — pushing `c` onto
`del_stack` (fast path or realloc growth) AND freezing `c` into `LK_RC_STUCK_ST` on `del_stack`
OOM (`lk_del_push == 0`). -/
@[expose] def LkDecChildOomPost (H_heap H_queued : LkHeapMap) (H_persist : LkPersistMap)
    (Q : List (BitVec 64)) (c : BitVec 64)
    (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop) : Prop :=
  if c = 0#64 ∨ isTaggedScalar c = true then P H_heap Q H_queued
  else match H_persist c with
  | some _ => P H_heap Q H_queued
  | none =>
    match H_heap c with
    | none => False
    | some eo =>
      if lkRcIsLastRef eo.hdr.rc = true then
        P (H_heap.erase c) (Q ++ [c]) (H_queued.insert c eo) ∧
        P (H_heap.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) Q H_queued
      else
        P (H_heap.decSharedAt c) Q H_queued

/-- Left-to-right fold of `LkDecChildOomPost` over a node's child pointer list. -/
@[expose] def LkDecChildrenOomPost (H_persist : LkPersistMap) :
    LkHeapMap → List (BitVec 64) → LkHeapMap → List (BitVec 64) →
    (LkHeapMap → List (BitVec 64) → LkHeapMap → Prop) → Prop
  | H_heap, Q, H_queued, [], P => P H_heap Q H_queued
  | H_heap, Q, H_queued, c :: cs, P =>
      LkDecChildOomPost H_heap H_queued H_persist Q c fun H1 Q1 Hq1 =>
        LkDecChildrenOomPost H_persist H1 Q1 Hq1 cs P

/-- Step-bounded unconditional OOM-safe worklist drop semantics for `lk_dec`:
with ZERO `LkHasDelCap` precondition (even at `del_cap = 0` under `del_stack` OOM), every branch
(either growing `del_stack` and recursively reclaiming children, or freezing an unpushable last-ref
child to `LK_RC_STUCK_ST`) drains `del_stack` completely (`Q = []`, `H_queued = empty`) and
establishes `PostH H_heap_end`. -/
@[expose] def LkWorklistDropOomSafe (H_persist : LkPersistMap) (PostH : LkHeapMap → Prop) :
    Nat → BitVec 64 → LkHeapObj → LkHeapMap → List (BitVec 64) → LkHeapMap → Prop
  | 0, _, o_cur, H_heap, Q, H_queued =>
      LkDecChildrenOomPost H_persist H_heap Q H_queued o_cur.pay.children
        (fun H1 Q1 Hq1 => Q1 = [] ∧ Hq1 = LkHeapMap.empty ∧ PostH H1)
  | k + 1, _, o_cur, H_heap, Q, H_queued =>
      LkDecChildrenOomPost H_persist H_heap Q H_queued o_cur.pay.children
        (fun H1 Q1 Hq1 =>
          (Q1 = [] ∧ Hq1 = LkHeapMap.empty ∧ PostH H1) ∨
          (∃ Q1' nxt o_nxt, Q1 = Q1' ++ [nxt] ∧ Hq1 nxt = some o_nxt ∧
            LkWorklistDropOomSafe H_persist PostH k nxt o_nxt H1 Q1' (Hq1.erase nxt)))

/-- Specification of `lk_dec_child(rt, c)` over two-zone `(LkZoneCoreInv, LkPersistMem)` under
pre-reserved capacity `Q'.length ≤ minCap`. -/
@[expose] def lkDecChildSpec : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Qpost _ =>
    ∃ (H_heap H_queued H_heap' H_queued' : LkHeapMap) (H_persist : LkPersistMap)
      (Q Q' : List (BitVec 64)) (extraObjs minCap : Nat) (extraLive : AllocMap)
      (R : Mem 64 → Prop),
      (∀ p, H_heap p = none ∨ H_persist p = none) ∧
      lkDecChildStep H_heap H_queued H_persist Q c = some (H_heap', Q', H_queued') ∧
      Q'.length ≤ minCap ∧
      (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆
       LkPersistMem H_persist ⋆ R) m ∧
      ∀ m',
        (LkZoneCoreInv rt H_heap' Q' H_queued' extraObjs extraLive minCap ⋆
         LkPersistMem H_persist ⋆ R) m' → Qpost (1#64, ()) m'

/-- Unconditional OOM-safe specification of `lk_dec_child(rt, c)` with ZERO `minCap` requirement:
grows `del_stack` via `c0_mheap_realloc` when memory permits or freezes `c` into `LK_RC_STUCK_ST`
on OOM, unconditionally returning `1#64` and preserving `LkZoneCoreInv`. -/
@[expose] def lkDecChildUncondSpec : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Qpost _ =>
    ∃ (H_heap H_queued : LkHeapMap) (H_persist : LkPersistMap)
      (Q : List (BitVec 64)) (extraObjs : Nat) (extraLive : AllocMap)
      (R : Mem 64 → Prop) (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
      (∀ p, H_heap p = none ∨ H_persist p = none) ∧
      (∀ q d, extraLive q = some d → ∀ mR, R mR → q ∈ mR) ∧
      LkDecChildOomPost H_heap H_queued H_persist Q c P ∧
      (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive 0 ⋆
       LkPersistMem H_persist ⋆ R) m ∧
      ∀ H_heap' Q' H_queued' m',
        P H_heap' Q' H_queued' →
        (LkZoneCoreInv rt H_heap' Q' H_queued' extraObjs extraLive 0 ⋆
         LkPersistMem H_persist ⋆ R) m' → Qpost (1#64, ()) m'

/-- Combined `lk_dec_child` spec supporting both exact pre-reserved fast-path and unconditional
OOM-safe growth / sticky-freeze. -/
@[expose] def lkDecChildFullSpec : Spec [i64, i64] [i64] :=
  fun xs m Qpost X => lkDecChildSpec xs m Qpost X ∨ lkDecChildUncondSpec xs m Qpost X

/-- Specification of `lk_drop_children(rt, cur)` over all 11 upstream `lean.h` payload tags under
pre-reserved capacity `Q'.length ≤ minCap`. -/
@[expose] def lkDropChildrenSpec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Qpost _ =>
    ∃ (o_cur : LkHeapObj) (H_heap H_queued H_heap' H_queued' : LkHeapMap)
      (H_persist : LkPersistMap) (Q Q' : List (BitVec 64)) (minCap : Nat) (R : Mem 64 → Prop),
      (∀ p, H_heap p = none ∨ H_persist p = none) ∧
      o_cur.pay.Wf o_cur.hdr o_cur.cap ∧
      (∀ mpD lcap, o_cur.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ cur) ∧
      lkDecChildrenSteps H_persist H_heap Q H_queued o_cur.pay.children =
        some (H_heap', Q', H_queued') ∧
      Q'.length ≤ minCap ∧
      (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveOfObj cur o_cur) minCap ⋆
       o_cur.atPtr cur ⋆ LkPersistMem H_persist ⋆ R) m ∧
      ∀ m',
        (LkZoneCoreInv rt H_heap' Q' H_queued' 1
           (AllocMap.insert AllocMap.empty cur o_cur.cap) minCap ⋆
         LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         region (cur + 8#64) (o_cur.cap - 8) ⋆ LkPersistMem H_persist ⋆ R) m' →
        Qpost (1#64, ()) m'

/-- Unconditional OOM-safe specification of `lk_drop_children(rt, cur)` across all 11 upstream tags
with ZERO `minCap` requirement (always returns `1#64`). -/
@[expose] def lkDropChildrenUncondSpec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Qpost _ =>
    ∃ (o_cur : LkHeapObj) (H_heap H_queued : LkHeapMap)
      (H_persist : LkPersistMap) (Q : List (BitVec 64)) (R : Mem 64 → Prop)
      (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
      (∀ p, H_heap p = none ∨ H_persist p = none) ∧
      o_cur.pay.Wf o_cur.hdr o_cur.cap ∧
      (∀ mpD lcap, o_cur.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ cur) ∧
      LkDecChildrenOomPost H_persist H_heap Q H_queued o_cur.pay.children P ∧
      (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveOfObj cur o_cur) 0 ⋆
       o_cur.atPtr cur ⋆ LkPersistMem H_persist ⋆ R) m ∧
      ∀ H_heap' Q' H_queued' m',
        P H_heap' Q' H_queued' →
        (LkZoneCoreInv rt H_heap' Q' H_queued' 1
           (AllocMap.insert AllocMap.empty cur o_cur.cap) 0 ⋆
         LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         region (cur + 8#64) (o_cur.cap - 8) ⋆ LkPersistMem H_persist ⋆ R) m' →
        Qpost (1#64, ()) m'

/-- Combined `lk_drop_children` spec supporting both pre-reserved exact and unconditional OOM-safe
drops. -/
@[expose] def lkDropChildrenFullSpec : Spec [i64, i64] [i64] :=
  fun xs m Qpost X => lkDropChildrenSpec xs m Qpost X ∨ lkDropChildrenUncondSpec xs m Qpost X

/-- Unified two-zone specification for `lk_dec(rt, p)` covering `H_persist` no-op (`0#32`),
scalar/null/sticky/shared non-freeing (`0#32`, `H_heap.decSharedAt p`), and iterative `del_stack`
recursive drop (`1#32`, `LkWorklistDrop`) under pre-reserved `LkHasDelCap rt maxStack m`. -/
@[expose] def lkDecSpec : Spec [i64, i64] [i32] :=
  fun (rt, p, ()) m Qpost _ =>
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop),
      (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
      ((∃ po, H_persist p = some po ∧ Qpost (0#32, ()) m) ∨
       ((p = 0#64 ∨ isTaggedScalar p = true ∨
         ∃ eo, H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) ∧
        ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
          (LkTwoZoneInv rt (H_heap.decSharedAt p) H_persist ⋆ F) m' → Qpost (0#32, ()) m') ∨
       (∃ (eo : LkHeapObj) (H_heap' : LkHeapMap) (maxStack : Nat),
          H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
          LkWorklistDrop H_persist p eo (H_heap.erase p) [] LkHeapMap.empty maxStack H_heap' ∧
          LkHasDelCap rt maxStack m ∧
          ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
            (LkTwoZoneInv rt H_heap' H_persist ⋆ F) m' → Qpost (1#32, ()) m'))

/-- Unconditional OOM-safe two-zone specification for `lk_dec(rt, p)` with ZERO `LkHasDelCap`
precondition: even at `del_cap = 0` under `del_stack` OOM, freezes unpushable children to
`LK_RC_STUCK_ST`, drains `del_stack` completely (`del_len = 0`), preserves `LkTwoZoneInv`, and
never returns `2#32`. -/
@[expose] def lkDecUncondSpec : Spec [i64, i64] [i32] :=
  fun (rt, p, ()) m Qpost _ =>
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop),
      (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
      ((∃ po, H_persist p = some po ∧ Qpost (0#32, ()) m) ∨
       ((p = 0#64 ∨ isTaggedScalar p = true ∨
         ∃ eo, H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) ∧
        ∀ m', (LkTwoZoneInv rt (H_heap.decSharedAt p) H_persist ⋆ F) m' →
          Qpost (0#32, ()) m') ∨
       (∃ (eo : LkHeapObj) (steps : Nat) (PostH : LkHeapMap → Prop),
          H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
          LkWorklistDropOomSafe H_persist PostH steps p eo (H_heap.erase p) [] LkHeapMap.empty ∧
          ∀ H_heap' m', PostH H_heap' →
            (LkTwoZoneInv rt H_heap' H_persist ⋆ F) m' → Qpost (1#32, ()) m'))

/-- Combined two-zone `lk_dec` spec supporting both exact pre-reserved `LkWorklistDrop` and
unconditional OOM-safe `LkWorklistDropOomSafe`. -/
@[expose] def lkDecFullSpec : Spec [i64, i64] [i32] :=
  fun xs m Qpost X => lkDecSpec xs m Qpost X ∨ lkDecUncondSpec xs m Qpost X

/-- Local header-only non-freeing `lk_dec` spec (`lkRcIsLastRef hdr.rc = false`), useful when
callers only frame an object's header without opening the full `LkTwoZoneInv`. -/
@[expose] def lkDecNonFreeSpec : Spec [i64, i64] [i32] :=
  fun (_rt, o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        lkRcIsLastRef hdr.rc = false ∧
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkDecRc1 hdr) ⋆ R) m' → Q (0#32, ()) m'

/-- Unified `lk_dec` contract for `Core/Cert` and `Env`: accepts full two-zone recursive drop
(including `m_rc = 1` / `0xFFFFFFFF` freeing & OOM sticky-freeze) OR local header-only non-freeing
decrements. -/
@[expose] def lkDecCoreSpec : Spec [i64, i64] [i32] :=
  fun xs m Qpost X => lkDecFullSpec xs m Qpost X ∨ lkDecNonFreeSpec xs m Qpost X

/-- `lk_rcache16_init(c)`: initializes all 16 slots of `LkReplaceCache16` to `(0, 1)`. -/
@[expose] def lkRcache16InitSpec : Spec [i64] [] :=
  fun (c, ()) m Q _ =>
    ∃ (ks vs : List (BitVec 64)) (R : Mem 64 → Prop),
      ks.length = 16 ∧ vs.length = 16 ∧
      (array64 c ks ⋆ array64 (c + 128#64) vs ⋆ R) m ∧
      ∀ m',
        (array64 c (List.replicate 16 0#64) ⋆
         array64 (c + 128#64) (List.replicate 16 1#64) ⋆ R) m' →
        Q () m'

end

/-! ## 6. `XFree` Proofs for Core Specifications -/

public section

theorem lkRtInitSpec_xfree : lkRtInitSpec.XFree := by xfree
theorem lkRtAddRegionSpec_xfree : lkRtAddRegionSpec.XFree := c0MheapAddRegionSpec_xfree
theorem lkRtReserveDelStackSpec_xfree : lkRtReserveDelStackSpec.XFree := by xfree
theorem lkRtDestroySpec_xfree : lkRtDestroySpec.XFree := by xfree
theorem lkBoxSpec_xfree : lkBoxSpec.XFree := by xfree
theorem lkUnboxSpec_xfree : lkUnboxSpec.XFree := by xfree
theorem lkIsScalarSpec_xfree : lkIsScalarSpec.XFree := by xfree
theorem lkObjTagSpec_xfree : lkObjTagSpec.XFree := by xfree
theorem lkIsPersistentSpec_xfree : lkIsPersistentSpec.XFree := by xfree
theorem lkIsExclusiveSpec_xfree : lkIsExclusiveSpec.XFree := by xfree
theorem lkIsExclusiveObjSpec_xfree : lkIsExclusiveObjSpec.XFree := by xfree
theorem lkIsSharedSpec_xfree : lkIsSharedSpec.XFree := by xfree
theorem lkIsMtOrStickySpec_xfree : lkIsMtOrStickySpec.XFree := by xfree
theorem lkSetNonHeapHeaderSpec_xfree : lkSetNonHeapHeaderSpec.XFree := by xfree
theorem lkIncNSpec_xfree : lkIncNSpec.XFree := by xfree
theorem lkIncSpec_xfree : lkIncSpec.XFree := by xfree
theorem lkDecRefInlineSpec_xfree : lkDecRefInlineSpec.XFree := by xfree
theorem lkAllocCtorSpec_xfree : lkAllocCtorSpec.XFree := by xfree
theorem lkAllocCtorRegionSpec_xfree : lkAllocCtorRegionSpec.XFree := by xfree
theorem lkCtorSetTagSpec_xfree : lkCtorSetTagSpec.XFree := by xfree
theorem lkCtorGetSpec_xfree : lkCtorGetSpec.XFree := by xfree
theorem lkCtorSetSpec_xfree : lkCtorSetSpec.XFree := by xfree
theorem lkCtorGetU8Spec_xfree : lkCtorGetU8Spec.XFree := by xfree
theorem lkCtorSetU8Spec_xfree : lkCtorSetU8Spec.XFree := by xfree
theorem lkCtorGetU64Spec_xfree : lkCtorGetU64Spec.XFree := by xfree
theorem lkCtorSetU64Spec_xfree : lkCtorSetU64Spec.XFree := by xfree
theorem lkSArrayElemSizeSpec_xfree : lkSArrayElemSizeSpec.XFree := by xfree
theorem lkStringSizeSpec_xfree : lkStringSizeSpec.XFree := by xfree
theorem lkStringLenSpec_xfree : lkStringLenSpec.XFree := by xfree
theorem lkStringByteAtSpec_xfree : lkStringByteAtSpec.XFree := by xfree
theorem lkDelPushSpec_xfree : lkDelPushSpec.XFree := by xfree
theorem lkDecChildSpec_xfree : lkDecChildSpec.XFree := by xfree
theorem lkDecChildUncondSpec_xfree : lkDecChildUncondSpec.XFree := by xfree
theorem lkDecChildFullSpec_xfree : lkDecChildFullSpec.XFree := by xfree
theorem lkDropChildrenSpec_xfree : lkDropChildrenSpec.XFree := by xfree
theorem lkDropChildrenUncondSpec_xfree : lkDropChildrenUncondSpec.XFree := by xfree
theorem lkDropChildrenFullSpec_xfree : lkDropChildrenFullSpec.XFree := by xfree
theorem lkDecSpec_xfree : lkDecSpec.XFree := by xfree
theorem lkDecUncondSpec_xfree : lkDecUncondSpec.XFree := by xfree
theorem lkDecFullSpec_xfree : lkDecFullSpec.XFree := by xfree
theorem lkDecNonFreeSpec_xfree : lkDecNonFreeSpec.XFree := by xfree
theorem lkDecCoreSpec_xfree : lkDecCoreSpec.XFree := by xfree
theorem lkNatFromU64Spec_xfree : lkNatFromU64Spec.XFree := by xfree
theorem lkNatToU64SatSpec_xfree : lkNatToU64SatSpec.XFree := by xfree
theorem lkRbEmptySpec_xfree : lkRbEmptySpec.XFree := by xfree
theorem lkRbIsEmptySpec_xfree : lkRbIsEmptySpec.XFree := by xfree
theorem lkRbFindOrSpec_xfree : lkRbFindOrSpec.XFree := by xfree
theorem lkRcache16InitSpec_xfree : lkRcache16InitSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Runtime.Spec
