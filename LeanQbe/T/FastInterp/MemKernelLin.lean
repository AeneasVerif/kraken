/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.MemKernel
public import LeanQbe.T.FastInterp.IndirectScanKernel
import LeanQbe.T.FastInterp.KernelMatchKit

/-!
# Linear Flat-Frame Executor for `MemKernel` (`LeanQbe.T.FastInterp.MemKernelLin`)
Zero-COW linear `KernelLinOut` flat-`ByteArray` executor (`execMemKernelHi`) and its
`USize`-clean CPS helpers split out of `MemKernel.lean` to keep both modules well below
the 2,500 LOC hygiene limit.
-/

namespace LeanQbe.T.FastInterp
set_option genSizeOf false
set_option genSizeOfSpec false
private theorem mem_usize_small {n : Nat} (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.le_size)]
private theorem u32_sub1_lt {f : UInt32} (h0 : ¬ (f == 0) = true) : (f - 1).toNat < f.toNat :=
  (ind_u32_sub1_eq h0) ▸ Nat.lt_succ_self _
private theorem u32_ne0_of_succ {f : UInt32} {k : Nat} (hn : f.toNat = k + 1) :
    ¬ (f == 0) = true := fun h => Nat.succ_ne_zero k (hn.symm.trans (beq_iff_eq.mp h ▸ rfl))
private theorem mem_u64_add1_toNat {i : UInt64} (hnw : i < 0xffffffffffffffff) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add]; change (i.toNat + 1) % 2 ^ 64 = i.toNat + 1
  exact Nat.mod_eq_of_lt (Nat.succ_lt_of_lt_pred hnw)
private theorem slot_ok_le {a b : Slot} {n : Nat} (hle : a.toNat ≤ b.toNat)
    (h : b.toNat * 8 + 7 < n) : a.toNat * 8 + 7 < n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 8 hle) 7) h
private theorem dite_true_of {p : Prop} [d : Decidable p] {α : Type} {t : p → α} {e : ¬ p → α}
    {r : α} (hp : p) (h : t hp = r) : dite p t e = r := by
  cases d with | isTrue _ => exact h | isFalse hn => exact absurd hp hn
private theorem dite_false_of {p : Prop} [d : Decidable p] {α : Type} {t : p → α} {e : ¬ p → α}
    {r : α} (hn : ¬ p) (h : e hn = r) : dite p t e = r := by
  cases d with | isTrue hp => exact absurd hp hn | isFalse _ => exact h
private theorem hdite_ok {p : Prop} [d : Decidable p] {α : Type} {res : α} {t : p → α}
    {e : ¬ p → α} (h : res = dite p t e) (hp : p) : res = t hp := by
  cases d with | isTrue _ => exact h | isFalse hn => exact absurd hp hn
private theorem hdite_no {p : Prop} [d : Decidable p] {α : Type} {res : α} {t : p → α}
    {e : ¬ p → α} (h : res = dite p t e) (hn : ¬ p) : res = e hn := by
  cases d with | isTrue hp => exact absurd hp hn | isFalse _ => exact h
private theorem hite_ok {p : Prop} [d : Decidable p] {α : Type} {res t e : α}
    (h : res = ite p t e) (hp : p) : res = t := by
  cases d with | isTrue _ => exact h | isFalse hn => exact absurd hp hn
private theorem hite_no {p : Prop} [d : Decidable p] {α : Type} {res t e : α}
    (h : res = ite p t e) (hn : ¬ p) : res = e := by
  cases d with | isTrue hp => exact absurd hp hn | isFalse _ => exact h
private theorem dite_eq_const {p : Prop} [d : Decidable p] {α : Type} {x : α}
    {t : p → α} {e : ¬ p → α} (ht : ∀ h, t h = x) (he : ∀ h, e h = x) : dite p t e = x := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem ite_eq_const {p : Prop} [d : Decidable p] {α : Type} {x t e : α}
    (ht : p → t = x) (he : ¬ p → e = x) : ite p t e = x := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem dite_pair {p : Prop} [d : Decidable p] {α β : Type}
    {t1 : p → α} {e1 : ¬ p → α} {t2 : p → β} {e2 : ¬ p → β} {Q : α → β → Prop}
    (ht : ∀ h, Q (t1 h) (t2 h)) (he : ∀ h, Q (e1 h) (e2 h)) : Q (dite p t1 e1) (dite p t2 e2) := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem ite_pair {p : Prop} [d : Decidable p] {α β : Type} {t1 e1 : α} {t2 e2 : β}
    {Q : α → β → Prop} (ht : p → Q t1 t2) (he : ¬ p → Q e1 e2) : Q (ite p t1 e1) (ite p t2 e2) := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem dite_sz_pair {p : Prop} [d : Decidable p] {hiSz : Nat} {β : Type}
    {t1 : p → ByteArray} {e1 : ¬ p → ByteArray} {t2 : p → β} {e2 : ¬ p → β}
    {hsz' : (dite p t1 e1).size = hiSz} {Q : (a : ByteArray) → a.size = hiSz → β → Prop}
    (ht : ∀ h, Q (t1 h) (by rw [dite_eq_left h] at hsz'; exact hsz') (t2 h))
    (he : ∀ h, Q (e1 h) (by rw [dite_eq_right h] at hsz'; exact hsz') (e2 h)) :
    Q (dite p t1 e1) hsz' (dite p t2 e2) := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem ite_sz_pair {p : Prop} [d : Decidable p] {hiSz : Nat} {β : Type}
    {t1 e1 : ByteArray} {t2 e2 : β} {hsz' : (ite p t1 e1).size = hiSz}
    {Q : (a : ByteArray) → a.size = hiSz → β → Prop}
    (ht : ∀ h : p, Q t1 (by rw [ite_eq_left h] at hsz'; exact hsz') t2)
    (he : ∀ h : ¬ p, Q e1 (by rw [ite_eq_right h] at hsz'; exact hsz') e2) :
    Q (ite p t1 e1) hsz' (ite p t2 e2) := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem ite_dite_sz_pair {p : Prop} [d : Decidable p] {hiSz : Nat} {β : Type}
    {t1 e1 : ByteArray} {t2 : p → β} {e2 : ¬ p → β} {hsz' : (ite p t1 e1).size = hiSz}
    {Q : (a : ByteArray) → a.size = hiSz → β → Prop}
    (ht : ∀ h, Q t1 (by rw [ite_eq_left h] at hsz'; exact hsz') (t2 h))
    (he : ∀ h, Q e1 (by rw [ite_eq_right h] at hsz'; exact hsz') (e2 h)) :
    Q (ite p t1 e1) hsz' (dite p t2 e2) := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem ba_sz_cast {hiSz : Nat} {Q : (a : ByteArray) → a.size = hiSz → Prop}
    {a b : ByteArray} {ha : a.size = hiSz} (hab : a = b) (hb : Q b (hab ▸ ha)) : Q a ha := by
  subst hab; exact hb
private theorem ba_size_dite {p : Prop} [d : Decidable p] {hiSz : Nat} {t : p → ByteArray}
    {e : ¬ p → ByteArray} (ht : ∀ h, (t h).size = hiSz) (he : ∀ h, (e h).size = hiSz) :
    (dite p t e).size = hiSz := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem ba_size_ite {p : Prop} [d : Decidable p] {hiSz : Nat} {t e : ByteArray}
    (ht : p → t.size = hiSz) (he : ¬ p → e.size = hiSz) : (ite p t e).size = hiSz := by
  cases d with | isTrue h => exact ht h | isFalse h => exact he h
private theorem slotOk_of_eq {hi1 hi2 : ByteArray} {s : Slot} (heq : hi1.size = hi2.size)
    (h : Frame.SlotOk hi2 s) : Frame.SlotOk hi1 s := by
  unfold Frame.SlotOk at h ⊢; rw [heq]; exact h

@[expose] public section
/-- Execute a `MemKernelDesc` directly on a concrete flat `ByteArray` register frame `hi` and
linear memory `mem` (zero `List` allocation, matching `execLimbKernelHi`'s exact interface).
Returns `none` iff any required slot is out of bounds or any `O(1)` runtime guard fails
(causing safe fallthrough to bytecode); otherwise returns `some (hi', mem')`. -/
@[inline] def memSlotByteOkU (hiSz sU : USize) : Bool :=
  sU * 8 + 7 < hiSz
public theorem memSlotByteOkU_iff {hi : ByteArray} {s : Slot}
    (hhi : hi.size < USize.size) :
    memSlotByteOkU hi.usize s.toUSize = true ↔ s.toNat * 8 + 7 < hi.size := by
  have hsLt : s.toNat < 65536 := s.toNat_lt
  have hsU : s.toUSize.toNat = s.toNat := by simp
  have h8 : (8 : USize).toNat = 8 := mem_usize_small (by decide)
  have h7 : (7 : USize).toNat = 7 := mem_usize_small (by decide)
  have hmulLt : s.toNat * 8 < 2 ^ 32 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hsLt (by decide)) (by decide)
  have haddLt : s.toNat * 8 + 7 < 2 ^ 32 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hsLt (by decide)) 7) (by decide)
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, h8, hsU, ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmulLt USize.le_size)]
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, h7, hmul, ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le haddLt USize.le_size)]
  have hhiU : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hhi]
  unfold memSlotByteOkU
  rw [decide_eq_true_iff, USize.lt_iff_toNat_lt, hadd, hhiU]
@[always_inline] def withMemSlotHi {α : Type} (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) (onFail : Unit → α) (k : UInt64 → Frame.SlotOk hi s → α) : α :=
  match h : memSlotByteOkU hi.usize s.toUSize with
  | true =>
    let hs : Frame.SlotOk hi s := (memSlotByteOkU_iff hhi).mp h
    k (Frame.get hi s hs hhi) hs
  | false => onFail ()
@[always_inline] def withMemOptSlotHi {α : Type} (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s? : Option Slot) (onFail : Unit → α) (k : UInt64 → α) : α :=
  match s? with
  | none => k 0
  | some s => withMemSlotHi hi hhi s onFail fun v _ => k v
@[always_inline] def withTripCount {α : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool) (onFail : Unit → α) (k : UInt64 → UInt64 → α) : α :=
  let afterEff (effLim : UInt64) : α :=
    if isRotated then
      let canInc := if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff
      if canInc then
        let i1 := i0 + 1
        if i1 < effLim then k (effLim - i0) effLim else k 1 i1
      else onFail ()
    else
      if i0 < effLim then k (effLim - i0) effLim else k 0 i0
  if idx32 then
    if inclusive then
      if limVal < 0xffffffff then afterEff (limVal + 1) else onFail ()
    else
      if limVal ≤ 0xffffffff then afterEff limVal else onFail ()
  else
    if inclusive then
      if limVal < 0xffffffffffffffff then afterEff (limVal + 1) else onFail ()
    else afterEff limVal
theorem checkAddrRangeU64_of_hasOff {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool}
    (hhas : hasOff = true) (h1 : off ≤ 0xffffffffffffffff - idx0)
    (h2 : nU64 ≤ 0xffffffffffffffff - (off + idx0))
    (h3 : (!off32 || (off + idx0 + nU64) ≤ 0x100000000) = true)
    (hbd : (base ≤ sz && disp ≤ sz - base) = true)
    (hsh : off + idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)) :
    checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
      some ((base + disp) + ((off + idx0) <<< w.shift.toUInt64)) := by
  subst hhas; unfold checkAddrRangeU64; dsimp only
  simp only [↓reduceIte, h1, h2, h3, hbd, hsh]
theorem checkAddrRangeU64_of_noOff {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool}
    (hhas : hasOff = false) (h1 : nU64 ≤ 0xffffffffffffffff - idx0)
    (hbd : (base ≤ sz && disp ≤ sz - base) = true)
    (hsh : idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)) :
    checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
      some ((base + disp) + (idx0 <<< w.shift.toUInt64)) := by
  subst hhas; unfold checkAddrRangeU64; dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, h1, hbd, hsh]
@[always_inline] def withAddrRangeU64 {α : Type} (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool)
    (onFail : Unit → α)
    (k : (startAddr : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some startAddr → α) : α :=
  let afterE0 (e0 eEnd : UInt64)
      (he : ∀ (_hbd : (base ≤ sz && disp ≤ sz - base) = true)
          (_hsh : eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)),
        checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
          some ((base + disp) + (e0 <<< w.shift.toUInt64))) : α :=
    if hbd : base ≤ sz && disp ≤ sz - base then
      let baseDisp := base + disp
      let rem := sz - baseDisp
      if hsh : eEnd ≤ (rem >>> w.shift.toUInt64) then
        k (baseDisp + (e0 <<< w.shift.toUInt64)) (he hbd hsh)
      else onFail ()
    else onFail ()
  match hhas : hasOff with
  | true =>
    if h1 : off ≤ 0xffffffffffffffff - idx0 then
      let e0 := off + idx0
      if h2 : nU64 ≤ 0xffffffffffffffff - e0 then
        let eEnd := e0 + nU64
        if h3 : !off32 || eEnd ≤ 0x100000000 then
          afterE0 e0 eEnd (fun hbd hsh =>
            checkAddrRangeU64_of_hasOff hhas h1 h2 h3 hbd hsh)
        else onFail ()
      else onFail ()
    else onFail ()
  | false =>
    if h1 : nU64 ≤ 0xffffffffffffffff - idx0 then
      afterE0 idx0 (idx0 + nU64) (fun hbd hsh =>
        checkAddrRangeU64_of_noOff hhas h1 hbd hsh)
    else onFail ()
public theorem mem_usize_toUInt64 {mem : ByteArray} (hmem : mem.size < USize.size) :
    mem.usize.toUInt64 = mem.size.toUInt64 := by
  have h1 : mem.usize.toNat = mem.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hmem]
  apply UInt64.toNat.inj
  show mem.usize.toUInt64.toNat = mem.size.toUInt64.toNat
  rw [USize.toNat_toUInt64, h1, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmem USize.size_le)]
public theorem withTripCount_eq {α : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool) (onFail : Unit → α) (k : UInt64 → UInt64 → α) :
    withTripCount i0 limVal inclusive idx32 isRotated onFail k =
      match computeTripCount? i0 limVal inclusive idx32 isRotated with
      | none => onFail () | some (nU64, iEnd) => k nU64 iEnd := by
  have hfin : ∀ (effLim : UInt64),
      (if isRotated then if (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
        if i0 + 1 < effLim then k (effLim - i0) effLim else k 1 (i0 + 1) else onFail ()
       else if i0 < effLim then k (effLim - i0) effLim else k 0 i0) =
      match (if isRotated then if (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
        if i0 + 1 < effLim then some (effLim - i0, effLim) else some (1, i0 + 1) else none
       else if i0 < effLim then some (effLim - i0, effLim) else some (0, i0)) with
      | none => onFail () | some (nU64, iEnd) => k nU64 iEnd := fun effLim => by
    cases isRotated
    · by_cases h : i0 < effLim <;> simp [h]
    · cases idx32 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hc : i0 < 0xffffffffffffffff <;> simp only [hc, ↓reduceIte]
        by_cases h : i0 + 1 < effLim <;> simp [h]
      · by_cases hc : i0 < 0xffffffff <;> simp only [hc, ↓reduceIte]
        by_cases h : i0 + 1 < effLim <;> simp [h]
  unfold withTripCount computeTripCount?; cases idx32 <;> cases inclusive <;> dsimp only
  · exact hfin limVal
  · by_cases h : limVal < 0xffffffffffffffff <;> simp [h]; exact hfin _
  · by_cases h : limVal ≤ 0xffffffff <;> simp [h]; exact hfin _
  · by_cases h : limVal < 0xffffffff <;> simp [h]; exact hfin _
private theorem withAddrRangeU64_eq_check {α : Type} (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool) (onFail : Unit → α)
    (k : (startAddr : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some startAddr → α) :
    (∀ (_h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none),
      withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail k = onFail ()) ∧
    (∀ a (h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a),
      withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail k = k a h) := by
  have hTail : ∀ (e0 eEnd : UInt64)
      (he : ∀ (hbd : (base ≤ sz && disp ≤ sz - base) = true)
          (hsh : eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)),
        checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
          some ((base + disp) + (e0 <<< w.shift.toUInt64)))
      (hc : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
        if (base ≤ sz && disp ≤ sz - base) = true then
          if eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64) then
            some ((base + disp) + (e0 <<< w.shift.toUInt64)) else none else none),
      (if hbd : (base ≤ sz && disp ≤ sz - base) = true then
        if hsh : eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64) then
          k ((base + disp) + (e0 <<< w.shift.toUInt64)) (he hbd hsh)
        else onFail () else onFail ()) =
      match h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
      | none => onFail () | some a => k a h := fun e0 eEnd he hc => by
    by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
    · rw [dite_eq_left hbd]; rw [ite_eq_left hbd] at hc
      by_cases hsh : eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
      · rw [dite_eq_left hsh]; rw [ite_eq_left hsh] at hc
        revert k; generalize checkAddrRangeU64 .. = r at hc he ⊢; subst hc; intro _; rfl
      · rw [dite_eq_right hsh]; rw [ite_eq_right hsh] at hc
        revert k; generalize checkAddrRangeU64 .. = r at hc ⊢; subst hc; intro _; rfl
    · rw [dite_eq_right hbd]; rw [ite_eq_right hbd] at hc
      revert k; generalize checkAddrRangeU64 .. = r at hc ⊢; subst hc; intro _; rfl
  have hNone : ∀ {b : Bool}, checkAddrRangeU64 sz w idx0 nU64 base off disp b off32 = none →
      ∀ (k' : (startAddr : UInt64) →
        checkAddrRangeU64 sz w idx0 nU64 base off disp b off32 = some startAddr → α),
      onFail () = match h : checkAddrRangeU64 sz w idx0 nU64 base off disp b off32 with
        | none => onFail () | some a => k' a h := fun hc => by
    generalize checkAddrRangeU64 .. = r at hc ⊢; subst hc; intro _; rfl
  have hAll : withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail k =
      match h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
      | none => onFail () | some a => k a h := by
    cases hasOff <;> unfold withAddrRangeU64 <;> dsimp only
    · by_cases h1 : nU64 ≤ 0xffffffffffffffff - idx0
      · rw [dite_eq_left h1]; exact hTail _ _ _ (by
          unfold checkAddrRangeU64; dsimp only
          rw [ite_eq_right Bool.false_ne_true, ite_eq_left h1])
      · rw [dite_eq_right h1]; exact hNone (by
          unfold checkAddrRangeU64; dsimp only
          rw [ite_eq_right Bool.false_ne_true, ite_eq_right h1]) k
    · by_cases h1 : off ≤ 0xffffffffffffffff - idx0
      · rw [dite_eq_left h1]; by_cases h2 : nU64 ≤ 0xffffffffffffffff - (off + idx0)
        · rw [dite_eq_left h2]; by_cases h3 : (!off32 || off + idx0 + nU64 ≤ 0x100000000) = true
          · rw [dite_eq_left h3]; exact hTail _ _ _ (by
              unfold checkAddrRangeU64; dsimp only
              rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3])
          · rw [dite_eq_right h3]; exact hNone (by
              unfold checkAddrRangeU64; dsimp only
              rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]) k
        · rw [dite_eq_right h2]; exact hNone (by
            unfold checkAddrRangeU64; dsimp only
            rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_right h2]) k
      · rw [dite_eq_right h1]; exact hNone (by
          unfold checkAddrRangeU64; dsimp only; rw [ite_eq_left rfl, ite_eq_right h1]) k
  refine ⟨fun h => ?_, fun a h => ?_⟩ <;>
    (rw [hAll]; clear hTail hAll hNone; revert k; generalize checkAddrRangeU64 .. = r at h ⊢
     subst h; intro _; rfl)
public theorem withAddrRangeU64_ok {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {hi mem hi' mem' : ByteArray}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a →
      KernelLinOut Unit}
    (h : withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32
        (fun _ => KernelLinOut.fallback hi mem) k = .ok () hi' mem') :
    ∃ (a : UInt64) (ha : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a),
      k a ha = .ok () hi' mem' := by
  by_cases hN : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none
  · rw [(withAddrRangeU64_eq_check ..).1 hN] at h; cases h
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hN
    rw [(withAddrRangeU64_eq_check ..).2 a ha] at h; exact ⟨a, ha, h⟩
private theorem withMemSlotHi_fallback {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {k : UInt64 → Frame.SlotOk hi s → KernelLinOut Unit}
    (h : withMemSlotHi hi hhi s (fun _ => KernelLinOut.fallback hi mem) k = .fallback hi' mem')
    (hk : ∀ v hs, k v hs = .fallback hi' mem' → hi' = hi ∧ mem' = mem) : hi' = hi ∧ mem' = mem := by
  unfold withMemSlotHi at h; split at h; exact hk _ _ h; cases h; exact ⟨rfl, rfl⟩
private theorem withMemOptSlotHi_fallback {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {s? : Option Slot} {k : UInt64 → KernelLinOut Unit}
    (h : withMemOptSlotHi hi hhi s? (fun _ => KernelLinOut.fallback hi mem) k = .fallback hi' mem')
    (hk : ∀ v, k v = .fallback hi' mem' → hi' = hi ∧ mem' = mem) : hi' = hi ∧ mem' = mem := by
  unfold withMemOptSlotHi at h; cases s? with
  | none => exact hk 0 h | some _ => exact withMemSlotHi_fallback h fun v _ hv => hk v hv
private theorem withTripCount_fallback {i0 limVal : UInt64} {inclusive idx32 isRotated : Bool}
    {hi mem hi' mem' : ByteArray} {k : UInt64 → UInt64 → KernelLinOut Unit}
    (h : withTripCount i0 limVal inclusive idx32 isRotated (fun _ => KernelLinOut.fallback hi mem) k
      = .fallback hi' mem') (hk : ∀ n i, k n i = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  rw [withTripCount_eq] at h; cases hc : computeTripCount? i0 limVal inclusive idx32 isRotated with
  | none => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩ | some p => rw [hc] at h; exact hk p.1 p.2 h
private theorem withAddrRangeU64_fallback {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {hi mem hi' mem' : ByteArray}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a →
      KernelLinOut Unit} (h : withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32
      (fun _ => KernelLinOut.fallback hi mem) k = .fallback hi' mem')
    (hk : ∀ a ha, k a ha = .fallback hi' mem' → hi' = hi ∧ mem' = mem) : hi' = hi ∧ mem' = mem := by
  cases hc : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
  | none => rw [(withAddrRangeU64_eq_check ..).1 hc] at h; cases h; exact ⟨rfl, rfl⟩
  | some a => rw [(withAddrRangeU64_eq_check ..).2 a hc] at h; exact hk a hc h
@[inline] def memConstFixupOkU (fix? : @& Option (Slot × UInt64)) (hiSz : USize) : Bool :=
  match fix? with | none => true | some (sC, _) => memSlotByteOkU hiSz sC.toUSize
@[always_inline] def memFinishHi (desc : @& MemKernelDesc) (hi mOut : ByteArray)
    (hhi : hi.size < USize.size) (hasDstUpd : Bool) (sO : Slot)
    (hsIdx : Frame.SlotOk hi desc.sIdx) (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
    (iEnd oEnd : UInt64) : KernelLinOut Unit :=
  let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
  let hi2 := if hd : hasDstUpd = true then
    have hsO1 : Frame.SlotOk hi1 sO := by unfold Frame.SlotOk; rw [hsz1]; exact hsO hd
    Frame.set hi1 sO oEnd hsO1 (by rw [hsz1]; exact hhi)
  else hi1
  have hsz2 : hi2.size = hi.size := by dsimp only [hi2]; split <;> simp [Frame.set_size, hsz1]
  match hcf : desc.constFixup? with
  | none => .ok () hi2 mOut
  | some (sC, cVal) =>
    have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
    have hsC0 : sC.toNat * 8 + 7 < hi.size :=
      (memSlotByteOkU_iff hhi).mp (by unfold memConstFixupOkU at hfix; rwa [hcf] at hfix)
    have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hsz2]; exact hsC0
    .ok () (Frame.set hi2 sC cVal hsC hhi2) mOut
@[inline] def execMemKernelCore (desc : @& MemKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (i0 dstBase dstOff dstIdx0 : UInt64) (hasDstUpd : Bool) (sO : Slot)
    (hsIdx : Frame.SlotOk hi desc.sIdx) (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
    (nU64 iEnd oEnd : UInt64) : KernelLinOut Unit :=
  let sz : UInt64 := mem.usize.toUInt64
  have hszEq : sz = mem.size.toUInt64 := mem_usize_toUInt64 hmem
  if desc.isIndScatter4 then
    match desc.op with
    | .memcpy src =>
      withMemSlotHi hi hhi src.sBase (fun _ => .fallback hi mem) fun srcBase _ =>
      withAddrRangeU64 sz .w4 i0 nU64 srcBase 0 0 false false (fun _ => .fallback hi mem)
          fun srcStart hsrc =>
        have hfitS : srcStart.toNat + nU64.toNat * 4 ≤ mem.size :=
          checkAddrRangeU64_fit (w := .w4) hmem (hszEq ▸ hsrc)
        if checkMemIndScatter4U sz dstBase srcStart nU64 mem hmem hfitS then
          let val := if desc.dst.sOff?.isSome then dstOff else src.disp
          memFinishHi desc hi
            (runMemIndScatter4U sz dstBase val srcStart nU64 mem hmem hszEq hfitS)
            hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
        else .fallback hi mem
    | _ => .fallback hi mem
  else if desc.isCondCopy1Stride2 then
    match desc.op with
    | .memcpy src =>
      if hnw : checkCondCopy1S2NoWrap i0 nU64 then
        withMemSlotHi hi hhi src.sBase (fun _ => .fallback hi mem) fun srcBase _ =>
        withAddrRangeU64 sz .w1 i0 nU64 dstBase 0 0 false false (fun _ => .fallback hi mem)
            fun dstStart hdst =>
        withAddrRangeU64 sz .w1 (i0 <<< 1) (nU64 <<< 1) srcBase 0 0 false false
            (fun _ => .fallback hi mem) fun srcStart hsrc =>
          have hfitD : dstStart.toNat + nU64.toNat ≤ mem.size :=
            Nat.mul_one nU64.toNat ▸ checkAddrRangeU64_fit (w := .w1) hmem (hszEq ▸ hdst)
          have hfitS : srcStart.toNat + nU64.toNat * 2 ≤ mem.size :=
            (condCopy1S2_shl1_toNat hnw).2.1 ▸ Nat.mul_one (nU64 <<< 1).toNat ▸
              checkAddrRangeU64_fit (w := .w1) hmem (hszEq ▸ hsrc)
          memFinishHi desc hi (runMemCondCopy1S2U dstStart srcStart nU64 mem hmem hfitD hfitS)
            hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
      else .fallback hi mem
    | _ => .fallback hi mem
  else if desc.dstIdxSub1 && dstIdx0 == 0 then .fallback hi mem
  else
  let dstEff := if desc.dstIdxSub1 then dstIdx0 - 1 else dstIdx0
  withAddrRangeU64 sz desc.width dstEff nU64 dstBase dstOff
      desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 (fun _ => .fallback hi mem)
      fun dstStart hdst =>
    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
      checkAddrRangeU64_fit hmem (hszEq ▸ hdst)
    match desc.op with
    | .memset valSrc => match valSrc with
      | .const c => memFinishHi desc hi (runMemSetU desc.width c dstStart nU64 mem hmem hfitD)
          hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
      | .slot sV => withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
          memFinishHi desc hi (runMemSetU desc.width v dstStart nU64 mem hmem hfitD)
            hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
    | .memcpy src =>
      withMemSlotHi hi hhi src.sBase (fun _ => .fallback hi mem) fun srcBase _ =>
      withMemOptSlotHi hi hhi src.sOff? (fun _ => .fallback hi mem) fun srcOff =>
      withAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
          src.disp src.sOff?.isSome src.off32 (fun _ => .fallback hi mem) fun srcStart hsrc =>
        have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
          checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
        memFinishHi desc hi (runMemCpyU desc.width dstStart srcStart nU64 mem hmem hfitD hfitS)
          hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
    | .copyFill src valSrc =>
      withMemSlotHi hi hhi src.sBase (fun _ => .fallback hi mem) fun srcBase _ =>
      withMemOptSlotHi hi hhi src.sOff? (fun _ => .fallback hi mem) fun srcOff =>
      withAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
          src.disp src.sOff?.isSome src.off32 (fun _ => .fallback hi mem) fun srcStart hsrc =>
        have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
          checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
        if checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) then
          match valSrc with
          | .const c => memFinishHi desc hi
              (runMemCopyFillU desc.width c dstStart srcStart nU64 mem hmem hfitD hfitS)
              hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
          | .slot sV => withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
              memFinishHi desc hi
                (runMemCopyFillU desc.width v dstStart srcStart nU64 mem hmem hfitD hfitS)
                hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
        else .fallback hi mem
private theorem memFinishHi_ne_fb {P : Prop} {desc : MemKernelDesc} {hi mOut hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {hasDstUpd : Bool} {sO : Slot} {hsIdx : Frame.SlotOk hi desc.sIdx}
    {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {iEnd oEnd : UInt64}
    (h : memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd = .fallback hi' mem') :
    P := by
  unfold memFinishHi at h; cases desc; rename_i cf _ _ _ _ _; rcases cf with _ | ⟨_, _⟩ <;> cases h
private theorem mem_ite_fb {p : Prop} [d : Decidable p] {hi0 mem0 hi' mem' : ByteArray}
    {t e : KernelLinOut Unit} (h : (if p then t else e) = .fallback hi' mem')
    (ht : p → t = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0)
    (he : ¬ p → e = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) : hi' = hi0 ∧ mem' = mem0 := by
  cases d with | isTrue hp => exact ht hp h | isFalse hn => exact he hn h
private theorem mem_dite_fb {p : Prop} [d : Decidable p] {hi0 mem0 hi' mem' : ByteArray}
    {t : p → KernelLinOut Unit} {e : ¬ p → KernelLinOut Unit}
    (h : dite p t e = .fallback hi' mem')
    (ht : ∀ hp, t hp = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0)
    (he : ∀ hn, e hn = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) : hi' = hi0 ∧ mem' = mem0 := by
  cases d with | isTrue hp => exact ht hp h | isFalse hn => exact he hn h
private theorem fb_refl {hi mem hi' mem' : ByteArray}
    (h : (KernelLinOut.fallback hi mem : KernelLinOut Unit) = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by cases h; exact ⟨rfl, rfl⟩
private theorem memOp_memcpy_fb {op : MemKernelOp} {hi0 mem0 hi' mem' : ByteArray}
    {f : MemAddrSpec → KernelLinOut Unit}
    (h : (match op with | .memcpy s => f s | _ => .fallback hi0 mem0) = .fallback hi' mem')
    (hk : ∀ s, f s = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) : hi' = hi0 ∧ mem' = mem0 := by
  cases op with | memcpy s => exact hk s h | memset _ | copyFill _ _ => exact fb_refl h
private theorem memOp_fb {op : MemKernelOp} {hi0 mem0 hi' mem' : ByteArray}
    {f1 : MemValSrc → KernelLinOut Unit} {f2 : MemAddrSpec → KernelLinOut Unit}
    {f3 : MemAddrSpec → MemValSrc → KernelLinOut Unit}
    (h : (match op with | .memset v => f1 v | .memcpy s => f2 s | .copyFill s v => f3 s v) =
      .fallback hi' mem') (h1 : ∀ v, f1 v = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0)
    (h2 : ∀ s, f2 s = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0)
    (h3 : ∀ s v, f3 s v = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) :
    hi' = hi0 ∧ mem' = mem0 := by
  cases op with
  | memset v => exact h1 v h | memcpy s => exact h2 s h | copyFill s v => exact h3 s v h
private theorem memVal_fb {v : MemValSrc} {hi0 mem0 hi' mem' : ByteArray}
    {f1 : UInt64 → KernelLinOut Unit} {f2 : Slot → KernelLinOut Unit}
    (h : (match v with | .const c => f1 c | .slot s => f2 s) = .fallback hi' mem')
    (h1 : ∀ c, f1 c = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0)
    (h2 : ∀ s, f2 s = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) : hi' = hi0 ∧ mem' = mem0 := by
  cases v with | const c => exact h1 c h | slot s => exact h2 s h
private theorem execMemKernelCore_fallback_eq {desc : MemKernelDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size} {i0 dstBase dstOff dstIdx0 : UInt64}
    {hasDstUpd : Bool} {sO : Slot} {hsIdx : Frame.SlotOk hi desc.sIdx}
    {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {nU64 iEnd oEnd : UInt64}
    (h : execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO hsIdx hsO
      hfix nU64 iEnd oEnd = .fallback hi' mem') : hi' = hi ∧ mem' = mem := by
  unfold execMemKernelCore at h
  refine mem_ite_fb h (fun _ h => memOp_memcpy_fb h fun _ h =>
    withMemSlotHi_fallback h fun _ _ h => withAddrRangeU64_fallback h fun _ _ h =>
      mem_ite_fb h (fun _ => memFinishHi_ne_fb) (fun _ => fb_refl))
    fun _ h => mem_ite_fb h (fun _ h => memOp_memcpy_fb h fun _ h =>
      mem_dite_fb h (fun _ h => withMemSlotHi_fallback h fun _ _ h =>
        withAddrRangeU64_fallback h fun _ _ h => withAddrRangeU64_fallback h fun _ _ =>
          memFinishHi_ne_fb) (fun _ => fb_refl))
    fun _ h => mem_ite_fb h (fun _ => fb_refl) fun _ h =>
      withAddrRangeU64_fallback h fun _ _ h => memOp_fb h
        (fun _ h => memVal_fb h (fun _ => memFinishHi_ne_fb) fun _ h =>
          withMemSlotHi_fallback h fun _ _ => memFinishHi_ne_fb)
        (fun _ h => withMemSlotHi_fallback h fun _ _ h => withMemOptSlotHi_fallback h fun _ h =>
          withAddrRangeU64_fallback h fun _ _ => memFinishHi_ne_fb)
        (fun _ _ h => withMemSlotHi_fallback h fun _ _ h => withMemOptSlotHi_fallback h fun _ h =>
          withAddrRangeU64_fallback h fun _ _ h => mem_ite_fb h (fun _ h =>
            memVal_fb h (fun _ => memFinishHi_ne_fb) fun _ h =>
              withMemSlotHi_fallback h fun _ _ => memFinishHi_ne_fb) (fun _ => fb_refl))
/-- Execute a `MemKernelDesc` directly on flat `ByteArray` frame `hi` and memory `mem`,
threading `hi` and `mem` linearly (`KernelLinOut Unit`, pure-`USize` loops, zero COW fallback
clone and zero self-`copySlice` clone). -/
@[noinline] def execMemKernelHi (desc : @& MemKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Unit :=
  if hmem : mem.size < USize.size then
    withMemSlotHi hi hhi desc.sIdx (fun _ => .fallback hi mem) fun i0 hsIdx =>
    if hfix : memConstFixupOkU desc.constFixup? hi.usize then
      let afterLim (limVal : UInt64) : KernelLinOut Unit :=
        withMemSlotHi hi hhi desc.dst.sBase (fun _ => .fallback hi mem) fun dstBase _ =>
        withMemOptSlotHi hi hhi desc.dst.sOff? (fun _ => .fallback hi mem) fun dstOff =>
        withTripCount i0 limVal desc.inclusive desc.idx32 desc.isRotated
            (fun _ => .fallback hi mem) fun nU64 iEnd =>
        if nU64 == 0 then
          .ok () hi mem
        else
          match desc.sDstIdx? with
          | none =>
            execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff i0 false 0
              hsIdx (fun h => Bool.noConfusion h) hfix nU64 iEnd 0
          | some sO =>
            withMemSlotHi hi hhi sO (fun _ => .fallback hi mem) fun o0 hso =>
              if checkDstIdxWrap o0 nU64 desc.idx32 then
                execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff o0 true sO
                  hsIdx (fun _ => hso) hfix nU64 iEnd (o0 + nU64)
              else .fallback hi mem
      match desc.lim with
      | .imm v => afterLim v
      | .slot sL => withMemSlotHi hi hhi sL (fun _ => .fallback hi mem) fun v _ => afterLim v
    else .fallback hi mem
  else .fallback hi mem
public theorem execMemKernelHi_fallback_eq {desc : MemKernelDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} (h : execMemKernelHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execMemKernelHi at h
  refine mem_dite_fb h (fun hmem h => withMemSlotHi_fallback h fun i0 hsIdx h1 =>
    mem_dite_fb h1 (fun hfix h1 => ?_) (fun _ => fb_refl)) (fun _ => fb_refl)
  have hAfter : ∀ limVal, (withMemSlotHi hi hhi desc.dst.sBase (fun _ => KernelLinOut.fallback hi
      mem) fun dstBase _ => withMemOptSlotHi hi hhi desc.dst.sOff? (fun _ => .fallback hi mem)
      fun dstOff => withTripCount i0 limVal desc.inclusive desc.idx32 desc.isRotated
      (fun _ => .fallback hi mem) fun nU64 iEnd => if nU64 == 0 then .ok () hi mem else
      match desc.sDstIdx? with
      | none => execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff i0 false 0 hsIdx
          (fun h => Bool.noConfusion h) hfix nU64 iEnd 0
      | some sO => withMemSlotHi hi hhi sO (fun _ => .fallback hi mem) fun o0 hso =>
          if checkDstIdxWrap o0 nU64 desc.idx32 then execMemKernelCore desc hi mem hhi hmem i0
            dstBase dstOff o0 true sO hsIdx (fun _ => hso) hfix nU64 iEnd (o0 + nU64)
          else .fallback hi mem) = .fallback hi' mem' → hi' = hi ∧ mem' = mem := fun limVal ha => by
    refine withMemSlotHi_fallback ha fun _ _ h2 => withMemOptSlotHi_fallback h2 fun _ h3 =>
      withTripCount_fallback h3 fun _ _ h4 => mem_ite_fb h4 (fun _ h => by cases h) fun _ h4 => ?_
    cases hsd : desc.sDstIdx? with
    | none => rw [hsd] at h4; exact execMemKernelCore_fallback_eq h4
    | some _ => rw [hsd] at h4; exact withMemSlotHi_fallback h4 fun _ _ h5 =>
        mem_ite_fb h5 (fun _ => execMemKernelCore_fallback_eq) (fun _ => fb_refl)
  cases hl : desc.lim with
  | imm v => rw [hl] at h1; exact hAfter v h1
  | slot _ => rw [hl] at h1; exact withMemSlotHi_fallback h1 fun v _ hv => hAfter v hv
/-- Dependent CPS eliminator over `KernelLinOut Unit` (proof-only helper). -/
def memLinOutDispatch {α : Type} (o : KernelLinOut Unit)
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) : α :=
  @KernelLinOut.casesOn Unit (fun x => o = x → α) o
    (fun u hi' mem' h => by cases u; exact kOk hi' mem' h)
    (fun hi' mem' h => kFail hi' mem' h) rfl
private theorem memLinOutDispatch_ok {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) {hi' mem' : ByteArray}
    (h : o = .ok () hi' mem') : kOk hi' mem' h = memLinOutDispatch o kOk kFail := by subst h; rfl
private theorem memLinOutDispatch_fallback {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) {hi' mem' : ByteArray}
    (h : o = .fallback hi' mem') : kFail hi' mem' h = memLinOutDispatch o kOk kFail := by
  subst h; rfl
private theorem withMemSlotHi_true {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {f : Unit → α} {g : UInt64 → Frame.SlotOk hi s → α}
    (h : memSlotByteOkU hi.usize s.toUSize = true) :
    withMemSlotHi hi hhi s f g =
      g (Frame.get hi s ((memSlotByteOkU_iff hhi).mp h) hhi) ((memSlotByteOkU_iff hhi).mp h) := by
  unfold withMemSlotHi; split; rfl; next h' => rw [h] at h'; cases h'
private theorem withMemSlotHi_false {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {f : Unit → α} {g : UInt64 → Frame.SlotOk hi s → α}
    (h : memSlotByteOkU hi.usize s.toUSize = false) : withMemSlotHi hi hhi s f g = f () := by
  unfold withMemSlotHi; split; (next h' => rw [h] at h'; cases h'); rfl
@[always_inline] private def withMemSlotHiD {α : Type} (hi : @& ByteArray)
    (hhi : hi.size < USize.size) (s : Slot)
    (onFail : (memSlotByteOkU hi.usize s.toUSize = false) → α)
    (k : (v : UInt64) → (hs : Frame.SlotOk hi s) →
      memSlotByteOkU hi.usize s.toUSize = true → v = Frame.get hi s hs hhi → α) : α :=
  match h : memSlotByteOkU hi.usize s.toUSize with
  | true => let hs := (memSlotByteOkU_iff hhi).mp h; k (Frame.get hi s hs hhi) hs h rfl
  | false => onFail h
@[always_inline] private def withMemOptSlotHiD {α : Type} (hi : @& ByteArray)
    (hhi : hi.size < USize.size) (s? : Option Slot)
    (onFail : (∀ {β : Type} (f : Unit → β) (g : UInt64 → β),
      withMemOptSlotHi hi hhi s? f g = f ()) → α)
    (k : (v : UInt64) → (∀ {β : Type} (f : Unit → β) (g : UInt64 → β),
      withMemOptSlotHi hi hhi s? f g = g v) → α) : α :=
  match hs? : s? with
  | none => k 0 (fun _ _ => rfl)
  | some s => withMemSlotHiD hi hhi s
      (fun h => onFail (fun _ _ => by unfold withMemOptSlotHi; exact withMemSlotHi_false h))
      (fun v _ h hv =>
        k v (fun _ _ => by unfold withMemOptSlotHi; dsimp only; rw [withMemSlotHi_true h, ← hv]))
@[always_inline] def withTripCountAfterD {α : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool)
    (onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α)
    (k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α)
    (effLim : UInt64)
    (heff : computeTripCount? i0 limVal inclusive idx32 isRotated =
      if isRotated then if (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
        if i0 + 1 < effLim then some (effLim - i0, effLim) else some (1, i0 + 1) else none
      else if i0 < effLim then some (effLim - i0, effLim) else some (0, i0)) : α :=
  match hrot : isRotated with
  | true =>
    if hc : (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
      let i1 := i0 + 1
      if hlt : i1 < effLim then k (effLim - i0) effLim (heff.trans (by simp [hc, i1, hlt]))
      else k 1 i1 (heff.trans (by simp [hc, i1, hlt]))
    else onFail (heff.trans (by simp [hc]))
  | false =>
    if hlt : i0 < effLim then k (effLim - i0) effLim (heff.trans (by simp [hlt]))
    else k 0 i0 (heff.trans (by simp [hlt]))
@[always_inline] def withTripCountD {α : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool)
    (onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α)
    (k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α) : α :=
  match h32 : idx32, hinc : inclusive with
  | true, true =>
    if hl : limVal < 0xffffffff then
      withTripCountAfterD i0 limVal true true isRotated onFail k (limVal + 1) (by
        unfold computeTripCount?; dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hl])
    else onFail (by
      unfold computeTripCount?; dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hl])
  | true, false =>
    if hl : limVal ≤ 0xffffffff then
      withTripCountAfterD i0 limVal false true isRotated onFail k limVal (by
        unfold computeTripCount?; dsimp only
        rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ite_eq_left hl])
    else onFail (by
      unfold computeTripCount?; dsimp only
      rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ite_eq_right hl])
  | false, true =>
    if hl : limVal < 0xffffffffffffffff then
      withTripCountAfterD i0 limVal true false isRotated onFail k (limVal + 1) (by
        unfold computeTripCount?; dsimp only
        rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ite_eq_left hl])
    else onFail (by
      unfold computeTripCount?; dsimp only
      rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ite_eq_right hl])
  | false, false =>
    withTripCountAfterD i0 limVal false false isRotated onFail k limVal (by
      unfold computeTripCount?; dsimp only
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true])
@[always_inline] def withAddrRangeAfterD {α : Type} (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool)
    (onFail : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none → α)
    (k : (startAddr : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some startAddr → α)
    (e0 eEnd : UInt64)
    (he : ∀ (_hbd : (base ≤ sz && disp ≤ sz - base) = true)
        (_hsh : eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)),
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
        some ((base + disp) + (e0 <<< w.shift.toUInt64)))
    (heN : ∀ (_hbad : ¬ ((base ≤ sz && disp ≤ sz - base) = true ∧
        eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64))),
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none) : α :=
  if hbd : base ≤ sz && disp ≤ sz - base then
    let baseDisp := base + disp; let rem := sz - baseDisp
    if hsh : eEnd ≤ (rem >>> w.shift.toUInt64) then
      k (baseDisp + (e0 <<< w.shift.toUInt64)) (he hbd hsh)
    else onFail (heN fun h => hsh h.2)
  else onFail (heN fun h => hbd h.1)
@[always_inline] def withAddrRangeU64D {α : Type} (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool)
    (onFail : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none → α)
    (k : (startAddr : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some startAddr → α) : α :=
  match hhas : hasOff with
  | true =>
    if h1 : off ≤ 0xffffffffffffffff - idx0 then
      let e0 := off + idx0
      if h2 : nU64 ≤ 0xffffffffffffffff - e0 then
        let eEnd := e0 + nU64
        if h3 : !off32 || eEnd ≤ 0x100000000 then
          withAddrRangeAfterD sz w idx0 nU64 base off disp true off32 onFail k e0 eEnd
            (fun hbd hsh => checkAddrRangeU64_of_hasOff rfl h1 h2 h3 hbd hsh) (fun hbad => by
              unfold checkAddrRangeU64; dsimp only
              rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; dsimp only
              by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
              · exact (ite_eq_left hbd).trans (ite_eq_right fun hs => hbad ⟨hbd, hs⟩)
              · exact ite_eq_right hbd)
        else onFail (by unfold checkAddrRangeU64; dsimp only
                        rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3])
      else onFail (by unfold checkAddrRangeU64; dsimp only
                      rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_right h2])
    else onFail (by unfold checkAddrRangeU64; dsimp only; rw [ite_eq_left rfl, ite_eq_right h1])
  | false =>
    if h1 : nU64 ≤ 0xffffffffffffffff - idx0 then
      withAddrRangeAfterD sz w idx0 nU64 base off disp false off32 onFail k idx0 (idx0 + nU64)
        (fun hbd hsh => checkAddrRangeU64_of_noOff rfl h1 hbd hsh) (fun hbad => by
          unfold checkAddrRangeU64; dsimp only
          rw [ite_eq_right Bool.false_ne_true, ite_eq_left h1]; dsimp only
          by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
          · exact (ite_eq_left hbd).trans (ite_eq_right fun hs => hbad ⟨hbd, hs⟩)
          · exact ite_eq_right hbd)
    else onFail (by unfold checkAddrRangeU64; dsimp only
                    rw [ite_eq_right Bool.false_ne_true, ite_eq_right h1])
end
private theorem hslot_fail {res : KernelLinOut Unit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {s : Slot} {k : UInt64 → Frame.SlotOk hi s → KernelLinOut Unit}
    (h : res = withMemSlotHi hi hhi s (fun _ => .fallback hi mem) k)
    (hF : memSlotByteOkU hi.usize s.toUSize = false) : res = .fallback hi mem :=
  h.trans (withMemSlotHi_false hF)
private theorem hslot_ok {res : KernelLinOut Unit} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {onFail : Unit → KernelLinOut Unit}
    {k : UInt64 → Frame.SlotOk hi s → KernelLinOut Unit} {v : UInt64} {hs : Frame.SlotOk hi s}
    (h : res = withMemSlotHi hi hhi s onFail k) (hT : memSlotByteOkU hi.usize s.toUSize = true)
    (hv : v = Frame.get hi s hs hhi) : res = k v hs :=
  h.trans (by rw [withMemSlotHi_true hT, ← hv])
private theorem haddr_fail {res : KernelLinOut Unit} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {hi mem : ByteArray}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a →
      KernelLinOut Unit} (h : res = withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32
      (fun _ => .fallback hi mem) k)
    (hN : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none) :
    res = .fallback hi mem := h.trans ((withAddrRangeU64_eq_check ..).1 hN)
private theorem haddr_ok {res : KernelLinOut Unit} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {onFail : Unit → KernelLinOut Unit}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a →
      KernelLinOut Unit} {a : UInt64}
    (h : res = withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail k)
    (ha : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a) : res = k a ha :=
  h.trans ((withAddrRangeU64_eq_check ..).2 a ha)
private theorem htrip_fail {res : KernelLinOut Unit} {i0 limVal : UInt64} {incl idx32 rot : Bool}
    {hi mem : ByteArray} {k : UInt64 → UInt64 → KernelLinOut Unit}
    (h : res = withTripCount i0 limVal incl idx32 rot (fun _ => .fallback hi mem) k)
    (hN : computeTripCount? i0 limVal incl idx32 rot = none) : res = .fallback hi mem := by
  rw [h, withTripCount_eq, hN]
private theorem htrip_ok {res : KernelLinOut Unit} {i0 limVal : UInt64} {incl idx32 rot : Bool}
    {onFail : Unit → KernelLinOut Unit} {k : UInt64 → UInt64 → KernelLinOut Unit}
    {nU64 iEnd : UInt64} (h : res = withTripCount i0 limVal incl idx32 rot onFail k)
    (hT : computeTripCount? i0 limVal incl idx32 rot = some (nU64, iEnd)) : res = k nU64 iEnd := by
  rw [h, withTripCount_eq, hT]
private theorem hmatch_op_memset {op : MemKernelOp} {α : Type} {res : α} {f1 : MemValSrc → α}
    {f2 : MemAddrSpec → α} {f3 : MemAddrSpec → MemValSrc → α} {v : MemValSrc}
    (h : res = match op with | .memset v => f1 v | .memcpy s => f2 s | .copyFill s v => f3 s v)
    (hop : op = .memset v) : res = f1 v := by subst hop; exact h
private theorem hmatch_op_memcpy {op : MemKernelOp} {α : Type} {res : α} {f1 : MemValSrc → α}
    {f2 : MemAddrSpec → α} {f3 : MemAddrSpec → MemValSrc → α} {s : MemAddrSpec}
    (h : res = match op with | .memset v => f1 v | .memcpy s => f2 s | .copyFill s v => f3 s v)
    (hop : op = .memcpy s) : res = f2 s := by subst hop; exact h
private theorem hmatch_op_copyFill {op : MemKernelOp} {α : Type} {res : α} {f1 : MemValSrc → α}
    {f2 : MemAddrSpec → α} {f3 : MemAddrSpec → MemValSrc → α} {s : MemAddrSpec} {v : MemValSrc}
    (h : res = match op with | .memset v => f1 v | .memcpy s => f2 s | .copyFill s v => f3 s v)
    (hop : op = .copyFill s v) : res = f3 s v := by subst hop; exact h
private theorem hmatch_mc_ok {op : MemKernelOp} {α : Type} {res f0 : α} {f : MemAddrSpec → α}
    {s : MemAddrSpec} (h : res = match op with | .memcpy s => f s | _ => f0)
    (hop : op = .memcpy s) : res = f s := by subst hop; exact h
private theorem hmatch_mc_ms {op : MemKernelOp} {α : Type} {res f0 : α} {f : MemAddrSpec → α}
    {v : MemValSrc} (h : res = match op with | .memcpy s => f s | _ => f0)
    (hop : op = .memset v) : res = f0 := by subst hop; exact h
private theorem hmatch_mc_cf {op : MemKernelOp} {α : Type} {res f0 : α} {f : MemAddrSpec → α}
    {s : MemAddrSpec} {v : MemValSrc} (h : res = match op with | .memcpy s => f s | _ => f0)
    (hop : op = .copyFill s v) : res = f0 := by subst hop; exact h
private theorem hmatch_lim_imm {l : MemLim} {α : Type} {res : α} {f1 : UInt64 → α} {f2 : Slot → α}
    {v : UInt64} (h : res = match l with | .imm v => f1 v | .slot s => f2 s) (hl : l = .imm v) :
    res = f1 v := by subst hl; exact h
private theorem hmatch_lim_slot {l : MemLim} {α : Type} {res : α} {f1 : UInt64 → α} {f2 : Slot → α}
    {s : Slot} (h : res = match l with | .imm v => f1 v | .slot s => f2 s) (hl : l = .slot s) :
    res = f2 s := by subst hl; exact h
private theorem memFinishHi_hi2_size {hi : ByteArray} {hhi : hi.size < USize.size} {sIdx sO : Slot}
    {hasDstUpd : Bool} {iEnd oEnd : UInt64} {hsIdx : Frame.SlotOk hi sIdx}
    {hsO : hasDstUpd = true → Frame.SlotOk hi sO} :
    let hi1 := Frame.set hi sIdx iEnd hsIdx hhi
    let hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx iEnd hsIdx hhi
    (if hd : hasDstUpd = true then
      Frame.set hi1 sO oEnd (slotOk_of_eq hsz1 (hsO hd)) (hsz1.symm ▸ hhi) else hi1).size =
      hi.size := by
  dsimp only
  exact ba_size_dite (fun _ => (Frame.set_size ..).trans (Frame.set_size ..))
    (fun _ => Frame.set_size ..)
private theorem memFinishHi_fixup_ok {hi : ByteArray} (hhi : hi.size < USize.size)
    {fix? : Option (Slot × UInt64)} {sC : Slot} {cVal : UInt64}
    (hfix : memConstFixupOkU fix? hi.usize = true) (hcf : fix? = some (sC, cVal)) :
    Frame.SlotOk hi sC := by
  unfold Frame.SlotOk
  exact (memSlotByteOkU_iff hhi).mp (by unfold memConstFixupOkU at hfix; rwa [hcf] at hfix)
private theorem memFinishHi_none {desc : MemKernelDesc} {hi mOut : ByteArray}
    {hhi : hi.size < USize.size} {hasDstUpd : Bool} {sO : Slot} {hsIdx : Frame.SlotOk hi desc.sIdx}
    {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {iEnd oEnd : UInt64}
    (hcf : desc.constFixup? = none) :
    let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
    let hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
    let hi2 := if hd : hasDstUpd = true then
      Frame.set hi1 sO oEnd (slotOk_of_eq hsz1 (hsO hd)) (hsz1.symm ▸ hhi) else hi1
    memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd = .ok () hi2 mOut := by
  cases desc; dsimp only at hcf ⊢; subst hcf; rfl
private theorem memFinishHi_some {desc : MemKernelDesc} {hi mOut : ByteArray}
    {hhi : hi.size < USize.size} {hasDstUpd : Bool} {sO : Slot} {hsIdx : Frame.SlotOk hi desc.sIdx}
    {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {iEnd oEnd : UInt64}
    {sC : Slot} {cVal : UInt64} (hcf : desc.constFixup? = some (sC, cVal)) :
    let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
    let hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
    let hi2 := if hd : hasDstUpd = true then
      Frame.set hi1 sO oEnd (slotOk_of_eq hsz1 (hsO hd)) (hsz1.symm ▸ hhi) else hi1
    let hsz2 : hi2.size = hi.size := memFinishHi_hi2_size (hsO := hsO)
    memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd =
      .ok () (Frame.set hi2 sC cVal (slotOk_of_eq hsz2 (memFinishHi_fixup_ok hhi hfix hcf))
        (hsz2.symm ▸ hhi)) mOut := by
  cases desc; dsimp only at hcf ⊢; subst hcf; rfl
private def finishMemCPS {α : Type} (desc : @& MemKernelDesc) (hi mem mOut : ByteArray)
    (hhi : hi.size < USize.size) (hasDstUpd : Bool) (sO : Slot) (hsIdx : Frame.SlotOk hi desc.sIdx)
    (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true) (iEnd oEnd : UInt64)
    (hfm : execMemKernelHi desc hi mem hhi =
      memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α) : α :=
  let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
  let hi2 := if hd : hasDstUpd = true then
    Frame.set hi1 sO oEnd (slotOk_of_eq hsz1 (hsO hd)) (hsz1.symm ▸ hhi) else hi1
  have hsz2 : hi2.size = hi.size := memFinishHi_hi2_size (hsO := hsO)
  match hcf : desc.constFixup? with
  | none => kOk hi2 mOut (hfm.trans (memFinishHi_none hcf))
  | some (sC, cVal) =>
    kOk (Frame.set hi2 sC cVal (slotOk_of_eq hsz2 (memFinishHi_fixup_ok hhi hfix hcf))
      (hsz2.symm ▸ hhi)) mOut (hfm.trans (memFinishHi_some hcf))
private theorem finishMemCPS_eq {α : Type} {desc : MemKernelDesc} {hi mem mOut : ByteArray}
    {hhi : hi.size < USize.size} {hasDstUpd : Bool} {sO : Slot} {hsIdx : Frame.SlotOk hi desc.sIdx}
    {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {iEnd oEnd : UInt64}
    {hfm : execMemKernelHi desc hi mem hhi =
      memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd}
    {kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α}
    {x : α} (hOk : ∀ hi' mem' h, kOk hi' mem' h = x) :
    finishMemCPS desc hi mem mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd hfm kOk = x := by
  rcases desc with ⟨_, _, _, _, _, _, _, _, cf, _, _, _, _, _⟩; dsimp only at hsIdx hfix hfm ⊢
  unfold finishMemCPS; cases cf with | none => exact hOk _ _ _ | some _ => exact hOk _ _ _
private def execMemMainCPS {α : Type} (desc : @& MemKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (i0 dstStart : UInt64) (hasDstUpd : Bool) (sO : Slot)
    (hsIdx : Frame.SlotOk hi desc.sIdx) (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true) (nU64 iEnd oEnd sz : UInt64)
    (hszEq : sz = mem.size.toUInt64)
    (hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size)
    (hInvDst : execMemKernelHi desc hi mem hhi =
      match desc.op with
      | .memset valSrc => match valSrc with
        | .const c => memFinishHi desc hi (runMemSetU desc.width c dstStart nU64 mem hmem hfitD)
            hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
        | .slot sV => withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
            memFinishHi desc hi (runMemSetU desc.width v dstStart nU64 mem hmem hfitD)
              hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
      | .memcpy src =>
        withMemSlotHi hi hhi src.sBase (fun _ => .fallback hi mem) fun srcBase _ =>
        withMemOptSlotHi hi hhi src.sOff? (fun _ => .fallback hi mem) fun srcOff =>
        withAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff src.disp src.sOff?.isSome src.off32
          (fun _ => .fallback hi mem) fun srcStart hsrc =>
          memFinishHi desc hi (runMemCpyU desc.width dstStart srcStart nU64 mem hmem hfitD
            (checkAddrRangeU64_fit hmem (hszEq ▸ hsrc))) hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
      | .copyFill src valSrc =>
        withMemSlotHi hi hhi src.sBase (fun _ => .fallback hi mem) fun srcBase _ =>
        withMemOptSlotHi hi hhi src.sOff? (fun _ => .fallback hi mem) fun srcOff =>
        withAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff src.disp src.sOff?.isSome src.off32
          (fun _ => .fallback hi mem) fun srcStart hsrc =>
          if checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) then
            match valSrc with
            | .const c => memFinishHi desc hi
                (runMemCopyFillU desc.width c dstStart srcStart nU64 mem hmem hfitD
                  (checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)))
                hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
            | .slot sV => withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
                memFinishHi desc hi
                  (runMemCopyFillU desc.width v dstStart srcStart nU64 mem hmem hfitD
                    (checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)))
                  hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
          else .fallback hi mem)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α) :
    α :=
  match hop : desc.op with
  | .memset valSrc =>
    have h2 := hmatch_op_memset hInvDst hop
    match valSrc with
    | .const c => finishMemCPS desc hi mem (runMemSetU desc.width c dstStart nU64 mem hmem hfitD)
        hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd h2 kOk
    | .slot sV =>
      withMemSlotHiD hi hhi sV (fun hF => kFail hi mem (hslot_fail h2 hF)) fun v _ hT hvV =>
        finishMemCPS desc hi mem (runMemSetU desc.width v dstStart nU64 mem hmem hfitD)
          hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd (hslot_ok h2 hT hvV) kOk
  | .memcpy src =>
    have h2 := hmatch_op_memcpy hInvDst hop
    withMemSlotHiD hi hhi src.sBase (fun hF => kFail hi mem (hslot_fail h2 hF))
      fun srcBase _ hT1 hv1 =>
    have h3 := hslot_ok h2 hT1 hv1
    withMemOptSlotHiD hi hhi src.sOff? (fun hF => kFail hi mem (h3.trans (hF _ _)))
      fun srcOff hT2 =>
    have h4 := h3.trans (hT2 _ _)
    withAddrRangeU64D sz desc.width i0 nU64 srcBase srcOff src.disp src.sOff?.isSome src.off32
      (fun hN => kFail hi mem (haddr_fail h4 hN)) fun srcStart hsrc =>
      have hfitS := checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
      finishMemCPS desc hi mem (runMemCpyU desc.width dstStart srcStart nU64 mem hmem hfitD hfitS)
        hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd (haddr_ok h4 hsrc) kOk
  | .copyFill src valSrc =>
    have h2 := hmatch_op_copyFill hInvDst hop
    withMemSlotHiD hi hhi src.sBase (fun hF => kFail hi mem (hslot_fail h2 hF))
      fun srcBase _ hT1 hv1 =>
    have h3 := hslot_ok h2 hT1 hv1
    withMemOptSlotHiD hi hhi src.sOff? (fun hF => kFail hi mem (h3.trans (hF _ _)))
      fun srcOff hT2 =>
    have h4 := h3.trans (hT2 _ _)
    withAddrRangeU64D sz desc.width i0 nU64 srcBase srcOff src.disp src.sOff?.isSome src.off32
      (fun hN => kFail hi mem (haddr_fail h4 hN)) fun srcStart hsrc =>
      have hfitS := checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
      have h5 := haddr_ok h4 hsrc
      if hdisj : checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) then
        have h6 := hite_ok h5 hdisj
        match valSrc, h6 with
        | .const c, h6 => finishMemCPS desc hi mem
            (runMemCopyFillU desc.width c dstStart srcStart nU64 mem hmem hfitD hfitS)
            hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd h6 kOk
        | .slot sV, h6 =>
          withMemSlotHiD hi hhi sV (fun hF => kFail hi mem (hslot_fail h6 hF)) fun v _ hTV hvV =>
            finishMemCPS desc hi mem
              (runMemCopyFillU desc.width v dstStart srcStart nU64 mem hmem hfitD hfitS)
              hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd (hslot_ok h6 hTV hvV) kOk
      else kFail hi mem (hite_no h5 hdisj)
@[inline] private def execMemKernelCoreCPS {α : Type} (desc : @& MemKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (i0 dstBase dstOff dstIdx0 : UInt64) (hasDstUpd : Bool) (sO : Slot)
    (hsIdx : Frame.SlotOk hi desc.sIdx) (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true) (nU64 iEnd oEnd : UInt64)
    (hInv : execMemKernelHi desc hi mem hhi =
      execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO
        hsIdx hsO hfix nU64 iEnd oEnd)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α) :
    α :=
  let sz : UInt64 := mem.usize.toUInt64
  have hszEq : sz = mem.size.toUInt64 := mem_usize_toUInt64 hmem
  if hsc : desc.isIndScatter4 then
    have h1 := hite_ok hInv hsc
    match hop : desc.op with
    | .memset _ => kFail hi mem (hmatch_mc_ms h1 hop)
    | .copyFill _ _ => kFail hi mem (hmatch_mc_cf h1 hop)
    | .memcpy src =>
      have h2 := hmatch_mc_ok h1 hop
      withMemSlotHiD hi hhi src.sBase (fun hF => kFail hi mem (hslot_fail h2 hF))
        fun srcBase _ hT1 hv1 =>
      have h3 := hslot_ok h2 hT1 hv1
      withAddrRangeU64D sz .w4 i0 nU64 srcBase 0 0 false false
        (fun hN => kFail hi mem (haddr_fail h3 hN)) fun srcStart hsrc =>
          have hfitS := checkAddrRangeU64_fit (w := .w4) hmem (hszEq ▸ hsrc)
          have h4 := haddr_ok h3 hsrc
          if hck : checkMemIndScatter4U sz dstBase srcStart nU64 mem hmem hfitS then
            let val := if desc.dst.sOff?.isSome then dstOff else src.disp
            finishMemCPS desc hi mem
              (runMemIndScatter4U sz dstBase val srcStart nU64 mem hmem hszEq hfitS)
              hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd (hite_ok h4 hck) kOk
          else kFail hi mem (hite_no h4 hck)
  else if hcc : desc.isCondCopy1Stride2 then
    have h1 := hite_ok (hite_no hInv hsc) hcc
    match hop : desc.op with
    | .memset _ => kFail hi mem (hmatch_mc_ms h1 hop)
    | .copyFill _ _ => kFail hi mem (hmatch_mc_cf h1 hop)
    | .memcpy src =>
      have h2 := hmatch_mc_ok h1 hop
      if hnw : checkCondCopy1S2NoWrap i0 nU64 then
        have h3 := hdite_ok h2 hnw
        withMemSlotHiD hi hhi src.sBase (fun hF => kFail hi mem (hslot_fail h3 hF))
          fun srcBase _ hT1 hv1 =>
        have h4 := hslot_ok h3 hT1 hv1
        withAddrRangeU64D sz .w1 i0 nU64 dstBase 0 0 false false
          (fun hN => kFail hi mem (haddr_fail h4 hN)) fun dstStart hdst =>
        have h5 := haddr_ok h4 hdst
        withAddrRangeU64D sz .w1 (i0 <<< 1) (nU64 <<< 1) srcBase 0 0 false false
          (fun hN => kFail hi mem (haddr_fail h5 hN)) fun srcStart hsrc =>
            have hfitD : dstStart.toNat + nU64.toNat ≤ mem.size :=
              Nat.mul_one nU64.toNat ▸ checkAddrRangeU64_fit (w := .w1) hmem (hszEq ▸ hdst)
            have hfitS : srcStart.toNat + nU64.toNat * 2 ≤ mem.size :=
              (condCopy1S2_shl1_toNat hnw).2.1 ▸ Nat.mul_one (nU64 <<< 1).toNat ▸
                checkAddrRangeU64_fit (w := .w1) hmem (hszEq ▸ hsrc)
            finishMemCPS desc hi mem
              (runMemCondCopy1S2U dstStart srcStart nU64 mem hmem hfitD hfitS)
              hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd (haddr_ok h5 hsrc) kOk
      else kFail hi mem (hdite_no h2 hnw)
  else if hsub : desc.dstIdxSub1 && dstIdx0 == 0 then
    kFail hi mem (hite_ok (hite_no (hite_no hInv hsc) hcc) hsub)
  else
  let dstEff := if desc.dstIdxSub1 then dstIdx0 - 1 else dstIdx0
  have h1 := hite_no (hite_no (hite_no hInv hsc) hcc) hsub
  withAddrRangeU64D sz desc.width dstEff nU64 dstBase dstOff desc.dst.disp desc.dst.sOff?.isSome
      desc.dst.off32 (fun hN => kFail hi mem (haddr_fail h1 hN)) fun dstStart hdst =>
    execMemMainCPS desc hi mem hhi hmem i0 dstStart hasDstUpd sO hsIdx hsO hfix nU64 iEnd oEnd
      sz hszEq (checkAddrRangeU64_fit hmem (hszEq ▸ hdst)) (haddr_ok h1 hdst) kOk kFail
private def execMemKernelAfterLimCPS {α : Type} (desc : @& MemKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (i0 limVal : UInt64) (hsIdx : Frame.SlotOk hi desc.sIdx)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
    (hLim : execMemKernelHi desc hi mem hhi =
      withMemSlotHi hi hhi desc.dst.sBase (fun _ => .fallback hi mem) fun dstBase _ =>
      withMemOptSlotHi hi hhi desc.dst.sOff? (fun _ => .fallback hi mem) fun dstOff =>
      withTripCount i0 limVal desc.inclusive desc.idx32 desc.isRotated
          (fun _ => .fallback hi mem) fun nU64 iEnd =>
      if nU64 == 0 then .ok () hi mem
      else match desc.sDstIdx? with
        | none =>
          execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff i0 false 0
            hsIdx (fun h => Bool.noConfusion h) hfix nU64 iEnd 0
        | some sO =>
          withMemSlotHi hi hhi sO (fun _ => .fallback hi mem) fun o0 hso =>
            if checkDstIdxWrap o0 nU64 desc.idx32 then
              execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff o0 true sO
                hsIdx (fun _ => hso) hfix nU64 iEnd (o0 + nU64)
            else .fallback hi mem)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α) :
    α :=
  withMemSlotHiD hi hhi desc.dst.sBase (fun hF => kFail hi mem (hslot_fail hLim hF))
    fun dstBase _ hTB hvB =>
  have h3 := hslot_ok hLim hTB hvB
  withMemOptSlotHiD hi hhi desc.dst.sOff? (fun hF => kFail hi mem (h3.trans (hF _ _)))
    fun dstOff hTO =>
  have h4 := h3.trans (hTO _ _)
  withTripCountD i0 limVal desc.inclusive desc.idx32 desc.isRotated
    (fun hN => kFail hi mem (htrip_fail h4 hN))
    fun nU64 iEnd hT =>
  have hTrip := htrip_ok h4 hT
  if hz : nU64 == 0 then kOk hi mem (hite_ok hTrip hz)
  else
    have h5 := hite_no hTrip hz
    match hsd : desc.sDstIdx? with
    | none =>
      execMemKernelCoreCPS desc hi mem hhi hmem i0 dstBase dstOff i0 false 0
        hsIdx (fun h => Bool.noConfusion h) hfix nU64 iEnd 0
        (by rw [hsd] at h5; exact h5) kOk kFail
    | some sO =>
      have h6 := by rw [hsd] at h5; exact h5
      withMemSlotHiD hi hhi sO (fun hF => kFail hi mem (hslot_fail h6 hF))
        fun o0 hso hTS hvS =>
      have h7 := hslot_ok h6 hTS hvS
      if hwr : checkDstIdxWrap o0 nU64 desc.idx32 then
        execMemKernelCoreCPS desc hi mem hhi hmem i0 dstBase dstOff o0 true sO
          hsIdx (fun _ => hso) hfix nU64 iEnd (o0 + nU64) (hite_ok h7 hwr) kOk kFail
      else kFail hi mem (hite_no h7 hwr)

public section
/-- Zero-allocation CPS flat-`ByteArray` executor for `MemKernelDesc`: identical semantics to
`execMemKernelHi` with `0` `KernelLinOut` heap allocations and direct register continuations. -/
@[inline] def execMemKernelHiCPS {α : Type} (desc : @& MemKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hmem : mem.size < USize.size then
    have h0 := hdite_ok (rfl : execMemKernelHi desc hi mem hhi = _) hmem
    withMemSlotHiD hi hhi desc.sIdx (fun hF => kFail hi mem (hslot_fail h0 hF))
      fun i0 hsIdx hTIdx hvIdx =>
    have h1 := hslot_ok h0 hTIdx hvIdx
    if hfix : memConstFixupOkU desc.constFixup? hi.usize then
      have h2 := hdite_ok h1 hfix
      match hl : desc.lim with
      | .imm v => execMemKernelAfterLimCPS desc hi mem hhi hmem i0 v hsIdx hfix
          (hmatch_lim_imm h2 hl) kOk kFail
      | .slot sL =>
        have h3 := hmatch_lim_slot h2 hl
        withMemSlotHiD hi hhi sL (fun hF => kFail hi mem (hslot_fail h3 hF)) fun v _ hTL hvL =>
          execMemKernelAfterLimCPS desc hi mem hhi hmem i0 v hsIdx hfix
            (hslot_ok h3 hTL hvL) kOk kFail
    else kFail hi mem (hdite_no h1 hfix)
  else kFail hi mem
    (hdite_no (rfl : execMemKernelHi desc hi mem hhi = execMemKernelHi desc hi mem hhi) hmem)
private theorem withMemSlotHiD_eq {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {x : α}
    {onFail : memSlotByteOkU hi.usize s.toUSize = false → α}
    {k : (v : UInt64) → (hs : Frame.SlotOk hi s) →
      memSlotByteOkU hi.usize s.toUSize = true → v = Frame.get hi s hs hhi → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ v hs h hv, k v hs h hv = x) :
    withMemSlotHiD hi hhi s onFail k = x := by
  unfold withMemSlotHiD; split; exact hT _ _ _ _; exact hF _
private theorem withMemOptSlotHiD_eq {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s? : Option Slot} {x : α}
    {onFail : (∀ {β : Type} (f : Unit → β) (g : UInt64 → β),
      withMemOptSlotHi hi hhi s? f g = f ()) → α}
    {k : (v : UInt64) → (∀ {β : Type} (f : Unit → β) (g : UInt64 → β),
      withMemOptSlotHi hi hhi s? f g = g v) → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ v h, k v h = x) :
    withMemOptSlotHiD hi hhi s? onFail k = x := by
  unfold withMemOptSlotHiD; cases s?
  · exact hT _ _
  · exact withMemSlotHiD_eq (fun _ => hF _) (fun _ _ _ _ => hT _ _)
private theorem withTripCountAfterD_eq {α : Type} {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {x : α}
    {onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α}
    {k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α}
    {effLim : UInt64} {heff} (hF : ∀ h, onFail h = x) (hT : ∀ n i h, k n i h = x) :
    withTripCountAfterD i0 limVal inclusive idx32 isRotated onFail k effLim heff = x := by
  cases isRotated <;> unfold withTripCountAfterD
  · exact dite_eq_const (fun _ => hT _ _ _) (fun _ => hT _ _ _)
  · exact dite_eq_const (fun _ => dite_eq_const (fun _ => hT _ _ _) (fun _ => hT _ _ _))
      (fun _ => hF _)
private theorem withTripCountD_eq {α : Type} {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {x : α}
    {onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α}
    {k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ n i h, k n i h = x) :
    withTripCountD i0 limVal inclusive idx32 isRotated onFail k = x := by
  cases idx32 <;> cases inclusive <;> unfold withTripCountD
  · exact withTripCountAfterD_eq hF hT
  · exact dite_eq_const (fun _ => withTripCountAfterD_eq hF hT) (fun _ => hF _)
  · exact dite_eq_const (fun _ => withTripCountAfterD_eq hF hT) (fun _ => hF _)
  · exact dite_eq_const (fun _ => withTripCountAfterD_eq hF hT) (fun _ => hF _)
private theorem withAddrRangeAfterD_eq {α : Type} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {x : α}
    {onFail : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none → α}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a → α}
    {e0 eEnd : UInt64} {he} {heN} (hF : ∀ h, onFail h = x) (hT : ∀ a h, k a h = x) :
    withAddrRangeAfterD sz w idx0 nU64 base off disp hasOff off32 onFail k e0 eEnd he heN = x := by
  unfold withAddrRangeAfterD
  exact dite_eq_const (fun _ => dite_eq_const (fun _ => hT _ _) (fun _ => hF _)) (fun _ => hF _)
private theorem withAddrRangeU64D_eq {α : Type} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {x : α}
    {onFail : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none → α}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ a h, k a h = x) :
    withAddrRangeU64D sz w idx0 nU64 base off disp hasOff off32 onFail k = x := by
  cases hasOff <;> unfold withAddrRangeU64D
  · exact dite_eq_const (fun _ => withAddrRangeAfterD_eq hF hT) (fun _ => hF _)
  · exact dite_eq_const (fun _ => dite_eq_const (fun _ =>
      dite_eq_const (fun _ => withAddrRangeAfterD_eq hF hT) (fun _ => hF _))
      (fun _ => hF _)) (fun _ => hF _)
@[inline] private def indU32U32CountWrite (sIdx sAcc : Slot) (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i1 acc1 : UInt64) : ByteArray :=
  let r1 := indSetSz hiSz hlim hi hhiSz sIdx i1 hsIdx
  (indSetSz hiSz hlim r1.1 r1.2 sAcc acc1 hsAcc).1
private theorem indU32U32CountWrite_size {sIdx sAcc : Slot} {hiSz : Nat} {hlim : hiSz < USize.size}
    {hsIdx : sIdx.toNat * 8 + 7 < hiSz} {hsAcc : sAcc.toNat * 8 + 7 < hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {i1 acc1 : UInt64} :
    (indU32U32CountWrite sIdx sAcc hiSz hlim hsIdx hsAcc hi hhiSz i1 acc1).size = hiSz :=
  (indSetSz hiSz hlim _ _ sAcc acc1 hsAcc).2
/-- Non-CPS zero-allocation Mode C (`u32_u32_count`) loop returning the updated frame `ByteArray`
directly (`hi` unchanged iff fallback). -/
def indU32U32CountHiFast (sIdx sAcc : Slot)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i acc : UInt64) : ByteArray :=
  let a1 := indU32Addr base1 (off1 + i)
  if h1 : indAddr4Ok sz a1 then
    let c := ld4 mem a1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz
    if c < bound then
      let a2 := indU32Addr base2 (off2 + c)
      if h2 : indAddr4Ok sz a2 then
        let w := ld4 mem a2.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h2)) hsz
        let acc1 := if w == imm then (acc + 1) &&& maskAcc else acc
        if hnw : i < 0xffffffffffffffff then
          let i1 := i + 1
          if i1 < lim then
            indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
              mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i1 acc1
          else indU32U32CountWrite sIdx sAcc hiSz hlim hsIdx hsAcc hi hhiSz i1 acc1
        else hi
      else hi
    else
      if hnw : i < 0xffffffffffffffff then
        let i1 := i + 1
        if i1 < lim then
          indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
            mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i1 acc
        else indU32U32CountWrite sIdx sAcc hiSz hlim hsIdx hsAcc hi hhiSz i1 acc
      else hi
  else hi
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec hnw (by assumption)
/-- Constructive specification of `indU32U32CountHiFast`. -/
@[expose] def IndU32U32CountHiSpec (sIdx sAcc : Slot)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i0 i acc : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) : Prop :=
  let iF := Frame.get hi' sIdx (by unfold Frame.SlotOk; rw [hsz']; exact hsIdx)
    (by rw [hsz']; exact hlim)
  (iF = i0 → hi' = hi ∧
    indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i acc = none) ∧
  (iF ≠ i0 → indAddr4Ok sz (indU32Addr base1 (off1 + (iF - 1))) = true) ∧
  (iF ≠ i0 → ∀ (h1 : indAddr4Ok sz (indU32Addr base1 (off1 + (iF - 1))) = true),
    let c := ld4 mem (indU32Addr base1 (off1 + (iF - 1))).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz
    let hit := decide (c < bound)
    match indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i acc with
    | none => False
    | some (hitC, iC, accC) =>
      hitC = hit ∧
      hi' = (indSetSz hiSz hlim (indSetSz hiSz hlim hi hhiSz sIdx iC hsIdx).1
        (indSetSz hiSz hlim hi hhiSz sIdx iC hsIdx).2 sAcc accC hsAcc).1)
@[inline] private def indLink32U8D1Write (d : @& IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (w prev vis1 nxt wb p0 p1 bv pv bvv : UInt64) : ByteArray :=
  let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hsW
  let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hsPrev
  let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis vis1 hsVis
  let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt nxt hsNxt
  let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb wb hsWb
  let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 p0 hsP0
  let r7 := indSetSz hiSz hlim r6.1 r6.2 d.sP1 p1 hsP1
  let r8 := indSetSz hiSz hlim r7.1 r7.2 sBv bv hsBv
  let r9 := indSetSz hiSz hlim r8.1 r8.2 sPv pv hsPv
  (indSetSz hiSz hlim r9.1 r9.2 sBvv bvv hsBvv).1
private theorem indLink32U8D1Write_size {d : IndLink32U8Desc} {sBv sPv sBvv : Slot} {hiSz : Nat}
    {hlim : hiSz < USize.size} {hsW : d.sW.toNat * 8 + 7 < hiSz}
    {hsPrev : d.sPrev.toNat * 8 + 7 < hiSz} {hsVis : d.sVis.toNat * 8 + 7 < hiSz}
    {hsNxt : d.sNxt.toNat * 8 + 7 < hiSz} {hsWb : d.sWb.toNat * 8 + 7 < hiSz}
    {hsP0 : d.sP0.toNat * 8 + 7 < hiSz} {hsP1 : d.sP1.toNat * 8 + 7 < hiSz}
    {hsBv : sBv.toNat * 8 + 7 < hiSz} {hsPv : sPv.toNat * 8 + 7 < hiSz}
    {hsBvv : sBvv.toNat * 8 + 7 < hiSz} {hi : ByteArray} {hhiSz : hi.size = hiSz}
    {w prev vis1 nxt wb p0 p1 bv pv bvv : UInt64} :
    (indLink32U8D1Write d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv
      hsBvv hi hhiSz w prev vis1 nxt wb p0 p1 bv pv bvv).size = hiSz :=
  (indSetSz hiSz hlim _ _ sBvv bvv hsBvv).2
private theorem indLink32U8D1Write_gets {d : IndLink32U8Desc} {sBv sPv sBvv : Slot}
    (hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1 ∧
      d.sVis ≠ sBv ∧ d.sVis ≠ sPv ∧ d.sVis ≠ sBvv) {hiSz : Nat} {hlim : hiSz < USize.size}
    {hsW : d.sW.toNat * 8 + 7 < hiSz} {hsPrev : d.sPrev.toNat * 8 + 7 < hiSz}
    {hsVis : d.sVis.toNat * 8 + 7 < hiSz} {hsNxt : d.sNxt.toNat * 8 + 7 < hiSz}
    {hsWb : d.sWb.toNat * 8 + 7 < hiSz} {hsP0 : d.sP0.toNat * 8 + 7 < hiSz}
    {hsP1 : d.sP1.toNat * 8 + 7 < hiSz} {hsBv : sBv.toNat * 8 + 7 < hiSz}
    {hsPv : sPv.toNat * 8 + 7 < hiSz} {hsBvv : sBvv.toNat * 8 + 7 < hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {w prev vis1 nxt wb p0 p1 bv pv bvv : UInt64}
    {hsz' : (indLink32U8D1Write d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
      hsBv hsPv hsBvv hi hhiSz w prev vis1 nxt wb p0 p1 bv pv bvv).size = hiSz} :
    Frame.get (indLink32U8D1Write d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
      hsBv hsPv hsBvv hi hhiSz w prev vis1 nxt wb p0 p1 bv pv bvv) d.sVis
      (by unfold Frame.SlotOk; rw [hsz']; exact hsVis) (by rw [hsz']; exact hlim) = vis1 ∧
    Frame.get (indLink32U8D1Write d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
      hsBv hsPv hsBvv hi hhiSz w prev vis1 nxt wb p0 p1 bv pv bvv) sBvv
      (by unfold Frame.SlotOk; rw [hsz']; exact hsBvv) (by rw [hsz']; exact hlim) = bvv := by
  unfold indLink32U8D1Write
  exact ⟨by rw [indSetSz_get_other hVisNe.2.2.2.2.2.2.symm (hs2 := hsVis),
      indSetSz_get_other hVisNe.2.2.2.2.2.1.symm (hs2 := hsVis),
      indSetSz_get_other hVisNe.2.2.2.2.1.symm (hs2 := hsVis),
      indSetSz_get_other hVisNe.2.2.2.1.symm (hs2 := hsVis),
      indSetSz_get_other hVisNe.2.2.1.symm (hs2 := hsVis),
      indSetSz_get_other hVisNe.2.1.symm (hs2 := hsVis),
      indSetSz_get_other hVisNe.1.symm (hs2 := hsVis), indSetSz_get_self], indSetSz_get_self ..⟩
/-- Non-CPS zero-allocation specialized Mode D1 (`kitten_propagate`) loop returning the updated
frame `ByteArray` directly (`Frame.get hi' d.sVis == vis0` iff fallback). -/
def indLink32U8D1HiFast (d : @& IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (link tbl sz : UInt64) (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hszEq : sz = mem.size.toUInt64) (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (fuel : UInt32) (w prev vis : UInt64) : ByteArray :=
  if h0 : fuel == 0 then hi
  else
    let wp0 := (w <<< 1) &&& 0xffffffff; let p0 := link + (wp0 <<< 2)
    if h0a : indAddr4Ok sz p0 then
      let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h0a)) hsz
      let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := link + (wp1 <<< 2)
      if h1a : indAddr4Ok sz p1 then
        let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1a)) hsz
        let vis1 := vis + 1; let bv := wb &&& d.mask; let pv := tbl + bv
        if h2a : indAddr1Ok sz pv then
          let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
          if bvv == d.imm && nxt != d.sent then
            indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim hsW hsPrev hsVis
              hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz (fuel - 1) nxt w vis1
          else indLink32U8D1Write d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
              hsBv hsPv hsBvv hi hhiSz w prev vis1 nxt wb p0 p1 bv pv bvv
        else hi
      else hi
    else hi
termination_by fuel.toNat
decreasing_by exact u32_sub1_lt h0
@[expose] def IndLink32U8D1HiSpec (d : IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (link tbl : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64) (fuel : UInt32) (w prev vis : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) : Prop :=
  let visF := Frame.get hi' d.sVis (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
    (by rw [hsz']; exact hlim)
  let bvvF := Frame.get hi' sBvv (by unfold Frame.SlotOk; rw [hsz']; exact hsBvv)
    (by rw [hsz']; exact hlim)
  (visF = vis0 → hi' = hi ∧
    indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz fuel.toNat w prev vis =
      none) ∧
  (visF ≠ vis0 →
    match indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz fuel.toNat w prev vis with
    | none => False
    | some r =>
      r.isEnd = (bvvF == d.imm) ∧
      let r1 := indSetSz hiSz hlim hi hhiSz d.sW r.w hsW
      let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev r.prev hsPrev
      let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis r.vis hsVis
      let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt r.nxt hsNxt
      let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb r.wb hsWb
      let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 r.p0 hsP0
      let r7 := indSetSz hiSz hlim r6.1 r6.2 d.sP1 r.p1 hsP1
      let r8 := indSetSz hiSz hlim r7.1 r7.2 sBv r.bv hsBv
      let r9 := indSetSz hiSz hlim r8.1 r8.2 sPv r.pv hsPv
      hi' = (indSetSz hiSz hlim r9.1 r9.2 sBvv r.bvv hsBvv).1)
private theorem wcnt_fit {mem : ByteArray} (hsz : mem.size < USize.size) {i0 lim base : UInt64}
    (hrg : (i0 < lim && base ≤ mem.usize.toUInt64 &&
      lim ≤ ((mem.usize.toUInt64 - base) >>> 2)) = true) : base.toNat + lim.toNat * 4 ≤ mem.size :=
  have hrg' := ind_usize_toUInt64 hsz ▸ hrg
  indWatchRange4_fit hsz ((Bool.and_eq_true _ _).mpr
    ⟨km_and_eq_true_right (km_and_eq_true_left hrg'), km_and_eq_true_right hrg'⟩)
private theorem wcnt_ok {d : IndWatchCountDesc} {hi mem : ByteArray} {hhi : hi.size < USize.size}
    (hsz : mem.size < USize.size) {i0 lim base cnt0 : UInt64}
    {hsIdx : d.sIdx.toNat * 8 + 7 < hi.size} {hsLim : d.sLim.toNat * 8 + 7 < hi.size}
    {hsBase : d.sBase.toNat * 8 + 7 < hi.size} {hsCnt : d.sCnt.toNat * 8 + 7 < hi.size}
    (hi0 : i0 = Frame.get hi d.sIdx hsIdx hhi) (hlim : lim = Frame.get hi d.sLim hsLim hhi)
    (hbase : base = Frame.get hi d.sBase hsBase hhi) (hcnt0 : cnt0 = Frame.get hi d.sCnt hsCnt hhi)
    (hrg : (i0 < lim && base ≤ mem.usize.toUInt64 &&
      lim ≤ ((mem.usize.toUInt64 - base) >>> 2)) = true) :
    ∃ ex, USize.ofNat d.exitOff = USize.ofNat ex ∧ execIndWatchCountHi d hi mem hhi = .ok ex
      (indWatchCountHiFast d.sIdx d.sCnt base d.maskBit d.maskCnt lim mem hsz (wcnt_fit hsz hrg)
        hi hhi hsIdx hsCnt i0 cnt0) mem := by
  subst hi0 hlim hbase hcnt0
  exact ⟨d.exitOff, rfl, dite_true_of hsz <| dite_true_of hsIdx <| dite_true_of hsLim <|
    dite_true_of hsBase <| dite_true_of hsCnt <| dite_true_of (ind_usize_toUInt64 hsz ▸ hrg) rfl⟩
private theorem wcnt_fb {d : IndWatchCountDesc} {hi mem : ByteArray} {hhi : hi.size < USize.size}
    (hsz : mem.size < USize.size) {i0 lim base cnt0 : UInt64}
    {hsIdx : d.sIdx.toNat * 8 + 7 < hi.size} {hsLim : d.sLim.toNat * 8 + 7 < hi.size}
    {hsBase : d.sBase.toNat * 8 + 7 < hi.size} {hsCnt : d.sCnt.toNat * 8 + 7 < hi.size}
    (hi0 : i0 = Frame.get hi d.sIdx hsIdx hhi) (hlim : lim = Frame.get hi d.sLim hsLim hhi)
    (hbase : base = Frame.get hi d.sBase hsBase hhi) (_hcnt0 : cnt0 = Frame.get hi d.sCnt hsCnt hhi)
    (hrg : ¬ (i0 < lim && base ≤ mem.usize.toUInt64 &&
      lim ≤ ((mem.usize.toUInt64 - base) >>> 2)) = true) :
    execIndWatchCountHi d hi mem hhi = .fallback hi mem := by
  subst hi0 hlim hbase
  exact dite_true_of hsz <| dite_true_of hsIdx <| dite_true_of hsLim <|
    dite_true_of hsBase <| dite_true_of hsCnt <| dite_false_of (ind_usize_toUInt64 hsz ▸ hrg) rfl
/-- Zero-allocation pure-`USize` CPS executor for Mode C2 (`IndWatchCountDesc`). -/
@[always_inline] def execIndWatchCountHiCPS {α : Type} (d : @& IndWatchCountDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndWatchCountHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndWatchCountHi d hi mem hhi = .fallback hi' mem' → α) : α :=
  if hsz : mem.size < USize.size then
    have h0 := hdite_ok (rfl : execIndWatchCountHi d hi mem hhi = _) hsz
    withIndSlotU hi hhi d.sIdx (fun h => kFail hi mem (hdite_no h0 h)) fun i0 hsIdx hi0 =>
    have h1 := hdite_ok h0 hsIdx
    withIndSlotU hi hhi d.sLim (fun h => kFail hi mem (hdite_no h1 h)) fun lim hsLim hlim =>
    have h2 := hdite_ok h1 hsLim
    withIndSlotU hi hhi d.sBase (fun h => kFail hi mem (hdite_no h2 h)) fun base hsBase hbase =>
    have h3 := hdite_ok h2 hsBase
    withIndSlotU hi hhi d.sCnt (fun h => kFail hi mem (hdite_no h3 h)) fun cnt0 hsCnt hcnt0 =>
    let szU := mem.usize.toUInt64
    if hrg : i0 < lim && base ≤ szU && lim ≤ ((szU - base) >>> 2) then
      let hi' := indWatchCountHiFast d.sIdx d.sCnt base d.maskBit d.maskCnt lim mem hsz
        (wcnt_fit hsz hrg) hi hhi hsIdx hsCnt i0 cnt0
      kOk (USize.ofNat d.exitOff) hi' mem (wcnt_ok hsz hi0 hlim hbase hcnt0 hrg)
    else kFail hi mem (wcnt_fb hsz hi0 hlim hbase hcnt0 hrg)
  else kFail hi mem (hdite_no (rfl : execIndWatchCountHi d hi mem hhi = _) hsz)
@[inline] private def indMaxSlot (a b : Slot) : Slot := if a ≤ b then b else a
@[inline] private def indMax10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Slot) : Slot :=
  indMaxSlot (indMaxSlot (indMaxSlot s0 s1) (indMaxSlot s2 s3))
    (indMaxSlot (indMaxSlot s4 s5) (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9)))
private theorem indMaxSlot_le (a b : Slot) :
    a.toNat ≤ (indMaxSlot a b).toNat ∧ b.toNat ≤ (indMaxSlot a b).toNat := by
  unfold indMaxSlot; split
  · rename_i h; exact ⟨h, Nat.le_refl _⟩
  · rename_i h; exact ⟨Nat.le_refl _, Nat.le_of_lt (Nat.lt_of_not_ge h)⟩
private theorem indMaxSlot_or (a b : Slot) :
    (indMaxSlot a b).toNat = a.toNat ∨ (indMaxSlot a b).toNat = b.toNat := by
  unfold indMaxSlot; split; exact Or.inr rfl; exact Or.inl rfl
private theorem indMax10_ok {hi : ByteArray} {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Slot}
    (h : (indMax10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9).toNat * 8 + 7 < hi.size) :
    s0.toNat * 8 + 7 < hi.size ∧ s1.toNat * 8 + 7 < hi.size ∧ s2.toNat * 8 + 7 < hi.size ∧
    s3.toNat * 8 + 7 < hi.size ∧ s4.toNat * 8 + 7 < hi.size ∧ s5.toNat * 8 + 7 < hi.size ∧
    s6.toNat * 8 + 7 < hi.size ∧ s7.toNat * 8 + 7 < hi.size ∧ s8.toNat * 8 + 7 < hi.size ∧
    s9.toNat * 8 + 7 < hi.size := by
  unfold indMax10 at h
  have hA := indMaxSlot_le (indMaxSlot (indMaxSlot s0 s1) (indMaxSlot s2 s3))
    (indMaxSlot (indMaxSlot s4 s5) (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9)))
  have h12 := indMaxSlot_le (indMaxSlot s0 s1) (indMaxSlot s2 s3)
  have h345 := indMaxSlot_le (indMaxSlot s4 s5) (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9))
  have h45 := indMaxSlot_le (indMaxSlot s6 s7) (indMaxSlot s8 s9)
  have hL0 := slot_ok_le h12.1 (slot_ok_le hA.1 h)
  have hL1 := slot_ok_le h12.2 (slot_ok_le hA.1 h)
  have hR0 := slot_ok_le h345.1 (slot_ok_le hA.2 h)
  have hR1 := slot_ok_le h345.2 (slot_ok_le hA.2 h)
  have hR10 := slot_ok_le h45.1 hR1; have hR11 := slot_ok_le h45.2 hR1
  have h01 := indMaxSlot_le s0 s1; have h23 := indMaxSlot_le s2 s3
  have h45a := indMaxSlot_le s4 s5; have h67 := indMaxSlot_le s6 s7; have h89 := indMaxSlot_le s8 s9
  exact ⟨slot_ok_le h01.1 hL0, slot_ok_le h01.2 hL0, slot_ok_le h23.1 hL1, slot_ok_le h23.2 hL1,
    slot_ok_le h45a.1 hR0, slot_ok_le h45a.2 hR0, slot_ok_le h67.1 hR10, slot_ok_le h67.2 hR10,
    slot_ok_le h89.1 hR11, slot_ok_le h89.2 hR11⟩
private theorem indMax10_of_all {hi : ByteArray} {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Slot}
    (h0 : s0.toNat * 8 + 7 < hi.size) (h1 : s1.toNat * 8 + 7 < hi.size)
    (h2 : s2.toNat * 8 + 7 < hi.size) (h3 : s3.toNat * 8 + 7 < hi.size)
    (h4 : s4.toNat * 8 + 7 < hi.size) (h5 : s5.toNat * 8 + 7 < hi.size)
    (h6 : s6.toNat * 8 + 7 < hi.size) (h7 : s7.toNat * 8 + 7 < hi.size)
    (h8 : s8.toNat * 8 + 7 < hi.size) (h9 : s9.toNat * 8 + 7 < hi.size) :
    (indMax10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9).toNat * 8 + 7 < hi.size := by
  unfold indMax10
  rcases indMaxSlot_or (indMaxSlot (indMaxSlot s0 s1) (indMaxSlot s2 s3)) (indMaxSlot
      (indMaxSlot s4 s5) (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9))) with hA | hA
  · rw [hA]; rcases indMaxSlot_or (indMaxSlot s0 s1) (indMaxSlot s2 s3) with hB | hB
    · rw [hB]; rcases indMaxSlot_or s0 s1 with hC | hC <;> rw [hC] <;> assumption
    · rw [hB]; rcases indMaxSlot_or s2 s3 with hC | hC <;> rw [hC] <;> assumption
  · rw [hA]; rcases indMaxSlot_or (indMaxSlot s4 s5)
        (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9)) with hB | hB
    · rw [hB]; rcases indMaxSlot_or s4 s5 with hC | hC <;> rw [hC] <;> assumption
    · rw [hB]; rcases indMaxSlot_or (indMaxSlot s6 s7) (indMaxSlot s8 s9) with hC | hC
      · rw [hC]; rcases indMaxSlot_or s6 s7 with hD | hD <;> rw [hD] <;> assumption
      · rw [hC]; rcases indMaxSlot_or s8 s9 with hD | hD <;> rw [hD] <;> assumption
private theorem indWatch_dite11_of {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop}
    [d1 : Decidable p1] [d2 : Decidable p2] [d3 : Decidable p3] [d4 : Decidable p4]
    [d5 : Decidable p5] [d6 : Decidable p6] [d7 : Decidable p7] [d8 : Decidable p8]
    [d9 : Decidable p9] [d10 : Decidable p10] [d11 : Decidable p11] {α : Type} {f r : α}
    {t : p1 → p2 → p3 → p4 → p5 → p6 → p7 → p8 → p9 → p10 → p11 → α}
    (h1 : p1) (h2 : p2) (h3 : p3) (h4 : p4) (h5 : p5) (h6 : p6) (h7 : p7) (h8 : p8) (h9 : p9)
    (h10 : p10) (h11 : p11) (ht : t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 = r) :
    (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
     if h6 : p6 then if h7 : p7 then if h8 : p8 then if h9 : p9 then if h10 : p10 then
     if h11 : p11 then t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
     else f else f else f else f else f else f else f else f else f else f else f) = r := by
  cases d1; exact absurd h1 ‹_›; cases d2; exact absurd h2 ‹_›; cases d3; exact absurd h3 ‹_›
  cases d4; exact absurd h4 ‹_›; cases d5; exact absurd h5 ‹_›; cases d6; exact absurd h6 ‹_›
  cases d7; exact absurd h7 ‹_›; cases d8; exact absurd h8 ‹_›; cases d9; exact absurd h9 ‹_›
  cases d10; exact absurd h10 ‹_›; cases d11; exact absurd h11 ‹_›; exact ht
private theorem indWatch_dite11_fail {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop}
    [d1 : Decidable p1] [d2 : Decidable p2] [d3 : Decidable p3] [d4 : Decidable p4]
    [d5 : Decidable p5] [d6 : Decidable p6] [d7 : Decidable p7] [d8 : Decidable p8]
    [d9 : Decidable p9] [d10 : Decidable p10] [d11 : Decidable p11] {α : Type} {f : α}
    {t : p1 → p2 → p3 → p4 → p5 → p6 → p7 → p8 → p9 → p10 → p11 → α}
    (h1 : p1) (hnot : ¬ (p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11)) :
    (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
     if h6 : p6 then if h7 : p7 then if h8 : p8 then if h9 : p9 then if h10 : p10 then
     if h11 : p11 then t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
     else f else f else f else f else f else f else f else f else f else f else f) = f := by
  cases d1; exact absurd h1 ‹_›; cases d2; rfl; cases d3; rfl; cases d4; rfl; cases d5; rfl
  cases d6; rfl; cases d7; rfl; cases d8; rfl; cases d9; rfl; cases d10; rfl; cases d11; rfl
  exact absurd ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ hnot
private theorem wsk_fit {mem : ByteArray} (hsz : mem.size < USize.size) {q0 p0 endV wstk : UInt64}
    (hrg : (q0 < p0 && q0 + 1 < p0 && p0 ≤ endV && wstk ≤ mem.usize.toUInt64 &&
      endV ≤ ((mem.usize.toUInt64 - wstk) >>> 2)) = true) :
    wstk.toNat + endV.toNat * 4 ≤ mem.size := by
  have hrg' := ind_usize_toUInt64 hsz ▸ hrg
  exact indWatchRange4_fit hsz
    ((Bool.and_eq_true _ _).mpr ⟨km_and_eq_true_right (km_and_eq_true_left hrg'),
      km_and_eq_true_right hrg'⟩)
private theorem wsk_klB {mem : ByteArray} (hsz : mem.size < USize.size) {q0 p0 endV wstk : UInt64}
    (hrg : (q0 < p0 && q0 + 1 < p0 && p0 ≤ endV && wstk ≤ mem.usize.toUInt64 &&
      endV ≤ ((mem.usize.toUInt64 - wstk) >>> 2)) = true) :
    q0 < endV ∧ q0 + 1 < endV ∧ q0 + 2 ≤ p0 :=
  indWatchKl_bounds hsz (wsk_fit hsz hrg)
    (of_decide_eq_true (km_and_eq_true_left (km_and_eq_true_left (km_and_eq_true_left
      (km_and_eq_true_left hrg)))))
    (of_decide_eq_true (km_and_eq_true_right (km_and_eq_true_left (km_and_eq_true_left
      (km_and_eq_true_left hrg)))))
    (of_decide_eq_true (km_and_eq_true_right (km_and_eq_true_left (km_and_eq_true_left hrg))))
private theorem wsk_copy_bin {mem : ByteArray} (hsz : mem.size < USize.size)
    {wstk q0 w0In crefIn p0 p1 endV : UInt64} (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hklB : q0 < endV ∧ q0 + 1 < endV ∧ q0 + 2 ≤ p0)
    (hcp : (q0 + 2 < p0 && p0 ≤ p1 && p1 ≤ endV) = true) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
      (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
    (indU32Addr wstk (q0 + 2)).toUSize.toNat + (p1 - p0).toUSize.toNat * 4 ≤ m2.1.size ∧
    (indU32Addr wstk p0).toUSize.toNat + (p1 - p0).toUSize.toNat * 4 ≤ m2.1.size :=
  indWatchCopy_fits ((indWatchStoreKl ..).2.symm ▸ hsz) ((indWatchStoreKl ..).2.symm ▸ hfit)
    hklB.2.2 (of_decide_eq_true (km_and_eq_true_right (km_and_eq_true_left hcp)))
    (of_decide_eq_true (km_and_eq_true_right hcp))
private theorem wsk_copy_large {mem : ByteArray} (hsz : mem.size < USize.size)
    {wstk q0 w0In crefIn p0 pF endV : UInt64} (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hklB : q0 < endV ∧ q0 + 1 < endV ∧ q0 + 2 ≤ p0) (hltF : pF < endV)
    (hcp : (q0 + 2 < p0 && p0 < pF) = true) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
      (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
    (indU32Addr wstk (q0 + 2)).toUSize.toNat + (pF - p0).toUSize.toNat * 4 ≤ m2.1.size ∧
    (indU32Addr wstk p0).toUSize.toNat + (pF - p0).toUSize.toNat * 4 ≤ m2.1.size :=
  indWatchCopy_fits ((indWatchStoreKl ..).2.symm ▸ hsz) ((indWatchStoreKl ..).2.symm ▸ hfit)
    hklB.2.2 (UInt64.le_of_lt (of_decide_eq_true (km_and_eq_true_right hcp))) (UInt64.le_of_lt hltF)
private theorem wsk_copy_end {mem : ByteArray} (hsz : mem.size < USize.size)
    {wstk q0 w0In crefIn p0 endV : UInt64} (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hklB : q0 < endV ∧ q0 + 1 < endV ∧ q0 + 2 ≤ p0) (hltP : p0 < endV) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
      (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
    (indU32Addr wstk (q0 + 2)).toUSize.toNat + (endV - p0).toUSize.toNat * 4 ≤ m2.1.size ∧
    (indU32Addr wstk p0).toUSize.toNat + (endV - p0).toUSize.toNat * 4 ≤ m2.1.size :=
  indWatchCopy_fits ((indWatchStoreKl ..).2.symm ▸ hsz) ((indWatchStoreKl ..).2.symm ▸ hfit)
    hklB.2.2 (UInt64.le_of_lt hltP) (UInt64.le_refl endV)
private theorem wsk_tf {p1 p2 : Prop} [d1 : Decidable p1] [d2 : Decidable p2] {α : Type}
    {t : p1 → p2 → α} {e2 : p1 → ¬ p2 → α} {e1 : ¬ p1 → α} (h1 : p1) (h2 : ¬ p2) :
    (if h1 : p1 then if h2 : p2 then t h1 h2 else e2 h1 h2 else e1 h1) = e2 h1 h2 := by
  cases d1; exact absurd h1 ‹_›; cases d2; rfl; exact absurd ‹_› h2
private theorem wsk_ttft {p1 p2 p3 p4 : Prop} [d1 : Decidable p1] [d2 : Decidable p2]
    [d3 : Decidable p3] [d4 : Decidable p4] {α : Type} {t3 : p1 → p2 → p3 → α}
    {t4 e4 : p1 → p2 → ¬ p3 → α} {e2 : p1 → ¬ p2 → α} {e1 : ¬ p1 → α}
    (h1 : p1) (h2 : p2) (h3 : ¬ p3) (h4 : p4) :
    (if h1 : p1 then if h2 : p2 then if h3 : p3 then t3 h1 h2 h3
     else if p4 then t4 h1 h2 h3 else e4 h1 h2 h3 else e2 h1 h2 else e1 h1) = t4 h1 h2 h3 := by
  cases d1; exact absurd h1 ‹_›; cases d2; exact absurd h2 ‹_›
  cases d3; (cases d4; exact absurd h4 ‹_›; rfl); exact absurd ‹_› h3
private theorem wsk_ttff {p1 p2 p3 p4 : Prop} [d1 : Decidable p1] [d2 : Decidable p2]
    [d3 : Decidable p3] [d4 : Decidable p4] {α : Type} {t3 : p1 → p2 → p3 → α}
    {t4 e4 : p1 → p2 → ¬ p3 → α} {e2 : p1 → ¬ p2 → α} {e1 : ¬ p1 → α}
    (h1 : p1) (h2 : p2) (h3 : ¬ p3) (h4 : ¬ p4) :
    (if h1 : p1 then if h2 : p2 then if h3 : p3 then t3 h1 h2 h3
     else if p4 then t4 h1 h2 h3 else e4 h1 h2 h3 else e2 h1 h2 else e1 h1) = e4 h1 h2 h3 := by
  cases d1; exact absurd h1 ‹_›; cases d2; exact absurd h2 ‹_›
  cases d3; (cases d4; rfl; exact absurd ‹_› h4); exact absurd ‹_› h3
private theorem wsk_tttft {p1 p2 p3 p4 p5 : Prop} [d1 : Decidable p1] [d2 : Decidable p2]
    [d3 : Decidable p3] [d4 : Decidable p4] [d5 : Decidable p5] {α : Type}
    {t4 : p1 → p2 → p3 → α} {t5 : p1 → p2 → p3 → p5 → α} {e5 : p1 → p2 → p3 → ¬ p5 → α}
    {e3 : p1 → p2 → ¬ p3 → α} {e2 : p1 → ¬ p2 → α} {e1 : ¬ p1 → α}
    (h1 : p1) (h2 : p2) (h3 : p3) (h4 : ¬ p4) (h5 : p5) :
    (if h1 : p1 then if h2 : p2 then if h3 : p3 then
      if p4 then t4 h1 h2 h3 else if h5 : p5 then t5 h1 h2 h3 h5 else e5 h1 h2 h3 h5
     else e3 h1 h2 h3 else e2 h1 h2 else e1 h1) = t5 h1 h2 h3 h5 := by
  cases d1; exact absurd h1 ‹_›; cases d2; exact absurd h2 ‹_›; cases d3; exact absurd h3 ‹_›
  cases d4; (cases d5; exact absurd h5 ‹_›; rfl); exact absurd ‹_› h4
private theorem wsk_tttff {p1 p2 p3 p4 p5 : Prop} [d1 : Decidable p1] [d2 : Decidable p2]
    [d3 : Decidable p3] [d4 : Decidable p4] [d5 : Decidable p5] {α : Type}
    {t4 : p1 → p2 → p3 → α} {t5 : p1 → p2 → p3 → p5 → α} {e5 : p1 → p2 → p3 → ¬ p5 → α}
    {e3 : p1 → p2 → ¬ p3 → α} {e2 : p1 → ¬ p2 → α} {e1 : ¬ p1 → α}
    (h1 : p1) (h2 : p2) (h3 : p3) (h4 : ¬ p4) (h5 : ¬ p5) :
    (if h1 : p1 then if h2 : p2 then if h3 : p3 then
      if p4 then t4 h1 h2 h3 else if h5 : p5 then t5 h1 h2 h3 h5 else e5 h1 h2 h3 h5
     else e3 h1 h2 h3 else e2 h1 h2 else e1 h1) = e5 h1 h2 h3 h5 := by
  cases d1; exact absurd h1 ‹_›; cases d2; exact absurd h2 ‹_›; cases d3; exact absurd h3 ‹_›
  cases d4; (cases d5; rfl; exact absurd ‹_› h5); exact absurd ‹_› h4
private theorem wsk_ttttf {p1 p2 p3 p4 p5 : Prop} [d1 : Decidable p1] [d2 : Decidable p2]
    [d3 : Decidable p3] [d4 : Decidable p4] [d5 : Decidable p5] {α : Type}
    {t5 : p1 → p2 → p3 → p5 → α} {e5 : p1 → p2 → p3 → ¬ p5 → α} {e4 : p1 → p2 → p3 → α}
    {e3 : p1 → p2 → ¬ p3 → α} {e2 : p1 → ¬ p2 → α} {e1 : ¬ p1 → α}
    (h1 : p1) (h2 : p2) (h3 : p3) (h4 : p4) (h5 : ¬ p5) :
    (if h1 : p1 then if h2 : p2 then if h3 : p3 then
      if p4 then if h5 : p5 then t5 h1 h2 h3 h5 else e5 h1 h2 h3 h5 else e4 h1 h2 h3
     else e3 h1 h2 h3 else e2 h1 h2 else e1 h1) = e5 h1 h2 h3 h5 := by
  cases d1; exact absurd h1 ‹_›; cases d2; exact absurd h2 ‹_›; cases d3; exact absurd h3 ‹_›
  cases d4; exact absurd h4 ‹_›; cases d5; rfl; exact absurd ‹_› h5
private theorem wsk_ttttt {p1 p2 p3 p4 p5 : Prop} [d1 : Decidable p1] [d2 : Decidable p2]
    [d3 : Decidable p3] [d4 : Decidable p4] [d5 : Decidable p5] {α : Type}
    {t5 : p1 → p2 → p3 → p5 → α} {e5 : p1 → p2 → p3 → ¬ p5 → α} {e4 : p1 → p2 → p3 → α}
    {e3 : p1 → p2 → ¬ p3 → α} {e2 : p1 → ¬ p2 → α} {e1 : ¬ p1 → α}
    (h1 : p1) (h2 : p2) (h3 : p3) (h4 : p4) (h5 : p5) :
    (if h1 : p1 then if h2 : p2 then if h3 : p3 then
      if p4 then if h5 : p5 then t5 h1 h2 h3 h5 else e5 h1 h2 h3 h5 else e4 h1 h2 h3
     else e3 h1 h2 h3 else e2 h1 h2 else e1 h1) = t5 h1 h2 h3 h5 := by
  cases d1; exact absurd h1 ‹_›; cases d2; exact absurd h2 ‹_›; cases d3; exact absurd h3 ‹_›
  cases d4; exact absurd h4 ‹_›; cases d5; exact absurd h5 ‹_›; rfl
/-- Zero-allocation pure-`USize` CPS executor for Mode B3 (`IndWatchSkipDesc`, `kl`-anchored).
Uses a single `indMax10` slot-bounds check and 100% linear `mem` ownership (all `st4` writes occur
strictly after all fallback guards succeed). -/
@[always_inline] def execIndWatchSkipHiCPS {α : Type} (d : @& IndWatchSkipDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndWatchSkipHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndWatchSkipHi d hi mem hhi = .fallback hi' mem' → α) : α :=
  if hsz : mem.size < USize.size then
    let mA := indMax10 d.sP d.sQ d.sEnd d.sWstk d.sVals d.sW0 d.sCref d.sBlk d.sVptr d.sBv
    if hMaxU : indSlotByteOkU hi.usize mA.toUSize then
      have ⟨hsP, hsQ, hsEnd, hsWstk, hsVals, hsW0, hsCref, hsBlk, hsVptr, hsBv⟩ :=
        indMax10_ok ((indSlotByteOkU_iff hhi).mp hMaxU)
      let p0 := Frame.get hi d.sP hsP hhi; let q0 := Frame.get hi d.sQ hsQ hhi
      let endV := Frame.get hi d.sEnd hsEnd hhi; let wstk := Frame.get hi d.sWstk hsWstk hhi
      let vals := Frame.get hi d.sVals hsVals hhi; let w0In := Frame.get hi d.sW0 hsW0 hhi
      let crefIn := Frame.get hi d.sCref hsCref hhi; let szU := mem.usize.toUInt64
      have hszEq : szU = mem.size.toUInt64 := ind_usize_toUInt64 hsz
      if hrg : q0 < p0 && q0 + 1 < p0 && p0 ≤ endV && wstk ≤ szU &&
          endV ≤ ((szU - wstk) >>> 2) then
        have hfit := wsk_fit hsz hrg; have hklB := wsk_klB hsz hrg; let q1 := q0 + 2
        if hltP : p0 < endV then
          let wLo := indU32Addr wstk q0; let wLen := (endV - q0) <<< 2
          let pF := indWatchSkipScanFast wstk vals wLo wLen endV d.binMask d.litMask szU
            true mem hsz hszEq hfit p0
          if hltF : pF < endV then
            let w0 := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
            if hbin : (w0 &&& d.binMask) != 0 then
              let blk := w0 &&& d.litMask; let vptr := vals + blk
              if h1 : indAddr1Ok szU vptr then
                let bv := ld1 mem vptr.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
                let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
                  (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
                let p1 := pF + 1; let nCopy := p1 - p0; let qF := q1 + nCopy
                let mem' := if hcp : q1 < p0 && p0 ≤ p1 && p1 ≤ endV then
                  have hf := wsk_copy_bin hsz hfit hklB hcp
                  indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                    nCopy.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2 else m2.1
                let r1 := indSetSz hi.size hhi hi rfl d.sP p1 hsP
                let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sQ qF hsQ
                let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sBlk blk hsBlk
                let r4 := indSetSz hi.size hhi r3.1 r3.2 d.sVptr vptr hsVptr
                let r5 := indSetSz hi.size hhi r4.1 r4.2 d.sBv bv hsBv
                kOk (USize.ofNat d.binUnsatOff) r5.1 mem' ⟨d.binUnsatOff, rfl,
                  indWatch_dite11_of hsz hsP hsQ hsEnd hsWstk hsVals hsW0 hsCref hsBlk hsVptr hsBv
                    (wsk_ttttt hrg hltP hltF hbin h1)⟩
              else kFail hi mem (indWatch_dite11_of hsz hsP hsQ hsEnd hsWstk hsVals hsW0 hsCref
                hsBlk hsVptr hsBv (wsk_ttttf hrg hltP hltF hbin h1))
            else if hlt1 : pF + 1 < endV then
              let cref := ld4 mem (indU32Addr wstk (pF + 1)).toUSize
                (indWatchAddr4_ok hfit hsz hlt1) hsz
              let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
                (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
              let nPre := pF - p0; let qMid := q1 + nPre
              let mem' := if hcp : q1 < p0 && p0 < pF then
                have hf := wsk_copy_large hsz hfit hklB hltF hcp
                indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                  nPre.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2 else m2.1
              let r1 := indSetSz hi.size hhi hi rfl d.sP (pF + 2) hsP
              let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sQ qMid hsQ
              let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sW0 w0 hsW0
              let r4 := indSetSz hi.size hhi r3.1 r3.2 d.sCref cref hsCref
              kOk (USize.ofNat d.largeUnsatOff) r4.1 mem' ⟨d.largeUnsatOff, rfl,
                indWatch_dite11_of hsz hsP hsQ hsEnd hsWstk hsVals hsW0 hsCref hsBlk hsVptr hsBv
                  (wsk_tttft hrg hltP hltF hbin hlt1)⟩
            else kFail hi mem (indWatch_dite11_of hsz hsP hsQ hsEnd hsWstk hsVals hsW0 hsCref
              hsBlk hsVptr hsBv (wsk_tttff hrg hltP hltF hbin hlt1))
          else if heqE : pF == endV then
            let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
              (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
            let nCopy := endV - p0; let qF := q1 + nCopy
            let mem' := if q1 < p0 then
              have hf := wsk_copy_end hsz hfit hklB hltP
              indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                nCopy.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2 else m2.1
            let r1 := indSetSz hi.size hhi hi rfl d.sP endV hsP
            let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sQ qF hsQ
            kOk (USize.ofNat d.endOff) r2.1 mem' ⟨d.endOff, rfl,
              indWatch_dite11_of hsz hsP hsQ hsEnd hsWstk hsVals hsW0 hsCref hsBlk hsVptr hsBv
                (wsk_ttft hrg hltP hltF heqE)⟩
          else kFail hi mem (indWatch_dite11_of hsz hsP hsQ hsEnd hsWstk hsVals hsW0 hsCref
            hsBlk hsVptr hsBv (wsk_ttff hrg hltP hltF heqE))
        else
          let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
            (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
          let r1 := indSetSz hi.size hhi hi rfl d.sQ q1 hsQ
          kOk (USize.ofNat d.endOff) r1.1 m2.1 ⟨d.endOff, rfl,
            indWatch_dite11_of hsz hsP hsQ hsEnd hsWstk hsVals hsW0 hsCref hsBlk hsVptr hsBv
              (wsk_tf hrg hltP)⟩
      else kFail hi mem (indWatch_dite11_of hsz hsP hsQ hsEnd hsWstk hsVals hsW0 hsCref hsBlk
        hsVptr hsBv (dite_false_of hrg rfl))
    else kFail hi mem (indWatch_dite11_fail hsz fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
      hMaxU ((indSlotByteOkU_iff hhi).mpr (indMax10_of_all h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)))
  else kFail hi mem (dite_false_of hsz rfl)
/-- Non-CPS zero-allocation Mode B1 (`i32_abs_i8_scan`) loop returning a single unboxed `UInt64`
pointer `pF` (`0xffffffffffffffff` -> fallback; otherwise final-step pointer `pF`). -/
def indI32AbsScanPtrFast (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (fuel : UInt32) (p lit32 : UInt64) : UInt64 :=
  if h0 : fuel == 0 then 0xffffffffffffffff
  else
    let lit := indSext32 lit32; let sign := indAshr63 lit; let idx := vb + ((lit ^^^ sign) - sign)
    if h1 : indAddr1Ok sz idx then
      let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
      let valOut := (indSext8 raw ^^^ sign) - sign
      if indIsNeg64 valOut then
        if hasUnit && unitVal == 0 - lit then p
        else
          let p1 := p + 4
          if h4 : indAddr4Ok sz p1 then
            let nxt := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
            if nxt != 0 then indI32AbsScanPtrFast vb sz hasUnit unitVal mem hsz hszEq
              (fuel - 1) p1 nxt else p
          else 0xffffffffffffffff
      else p
    else 0xffffffffffffffff
termination_by fuel.toNat
decreasing_by exact u32_sub1_lt h0
/-- Constructive specification of `indI32AbsScanPtrFast` when `p + 4 * fuel ≤ 0xfffffffffff80000`.
-/
@[expose] def IndI32AbsScanPtrSpec (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (fuel : UInt32) (p0 lit320 p lit32 pF : UInt64) : Prop :=
  (pF = 0xffffffffffffffff →
    indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz fuel.toNat p lit32 =
      none) ∧
  (pF ≠ 0xffffffffffffffff → pF ≠ p0 → indAddr4Ok sz pF = true) ∧
  (pF ≠ 0xffffffffffffffff → ∀ (h4 : pF ≠ p0 → indAddr4Ok sz pF = true),
    let lit32F := if hpeq : pF == p0 then lit320
      else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz
    let lit := indSext32 lit32F
    let sign := indAshr63 lit
    let idx := vb + ((lit ^^^ sign) - sign)
    indAddr1Ok sz idx = true) ∧
  (pF ≠ 0xffffffffffffffff → ∀ (h4 : pF ≠ p0 → indAddr4Ok sz pF = true)
    (h1 : indAddr1Ok sz (vb + ((indSext32 (if hpeq : pF == p0 then lit320
        else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz) ^^^
        indAshr63 (indSext32 (if hpeq : pF == p0 then lit320
        else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz))) -
        indAshr63 (indSext32 (if hpeq : pF == p0 then lit320
        else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz)))) =
      true),
    let lit32F := if hpeq : pF == p0 then lit320
      else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz
    let lit := indSext32 lit32F
    let sign := indAshr63 lit
    let idx := vb + ((lit ^^^ sign) - sign)
    let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
    let valOut := (indSext8 raw ^^^ sign) - sign
    let p1 := pF + 4
    indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz fuel.toNat p lit32 =
      if indIsNeg64 valOut then
        if hasUnit && unitVal == 0 - lit then
          some (.fail, p1, 0 - lit, lit, sign, idx, valOut)
        else
          some (.zero, p1, 0, lit, sign, idx, valOut)
      else
        some (.nonNeg, p1, lit32F, lit, sign, idx, valOut))
private theorem execMemMainCPS_eq {α : Type} {desc : MemKernelDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size} {i0 dstStart : UInt64}
    {hasDstUpd : Bool} {sO : Slot} {hsIdx : Frame.SlotOk hi desc.sIdx}
    {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {nU64 iEnd oEnd sz : UInt64}
    {hszEq : sz = mem.size.toUInt64}
    {hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size} {hInvDst}
    {kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α}
    {kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α} :
    execMemMainCPS desc hi mem hhi hmem i0 dstStart hasDstUpd sO hsIdx hsO hfix nU64 iEnd oEnd
      sz hszEq hfitD hInvDst kOk kFail =
      memLinOutDispatch (execMemKernelHi desc hi mem hhi) kOk kFail := by
  have hOk := fun {hi' mem'} h => memLinOutDispatch_ok kOk kFail (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h => memLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  have hFin : ∀ mOut hfm, finishMemCPS desc hi mem mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
      hfm kOk = memLinOutDispatch (execMemKernelHi desc hi mem hhi) kOk kFail :=
    fun _ _ => finishMemCPS_eq fun _ _ h => hOk h
  rcases desc with ⟨w, op, dst, sIdx, sdi, lim, incl, i32, cf, ho, bo, eo, rot, sub⟩
  dsimp only at hsIdx hfix hfitD hInvDst hOk hFl hFin ⊢; unfold execMemMainCPS; dsimp only
  cases op with
  | memset valSrc => cases valSrc with
    | const _ => exact hFin _ _
    | slot _ => exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => hFin _ _
  | memcpy _ => exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
      withMemOptSlotHiD_eq (fun _ => hFl _) fun _ _ =>
      withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ => hFin _ _
  | copyFill _ valSrc =>
    exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
      withMemOptSlotHiD_eq (fun _ => hFl _) fun _ _ =>
      withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ =>
      dite_eq_const (fun _ => by
        cases valSrc with
        | const _ => exact hFin _ _
        | slot _ => exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => hFin _ _)
        (fun _ => hFl _)
private theorem execMemKernelCoreCPS_eq {α : Type} {desc : MemKernelDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size} {i0 dstBase dstOff dstIdx0 : UInt64}
    {hasDstUpd : Bool} {sO : Slot} {hsIdx : Frame.SlotOk hi desc.sIdx}
    {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {nU64 iEnd oEnd : UInt64}
    {hInv : execMemKernelHi desc hi mem hhi = execMemKernelCore desc hi mem hhi hmem i0 dstBase
      dstOff dstIdx0 hasDstUpd sO hsIdx hsO hfix nU64 iEnd oEnd}
    {kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α}
    {kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α} :
    execMemKernelCoreCPS desc hi mem hhi hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO
      hsIdx hsO hfix nU64 iEnd oEnd hInv kOk kFail =
      memLinOutDispatch (execMemKernelHi desc hi mem hhi) kOk kFail := by
  have hOk := fun {hi' mem'} h => memLinOutDispatch_ok kOk kFail (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h => memLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  have hFin : ∀ mOut hfm, finishMemCPS desc hi mem mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
      hfm kOk = memLinOutDispatch (execMemKernelHi desc hi mem hhi) kOk kFail :=
    fun _ _ => finishMemCPS_eq fun _ _ h => hOk h
  rcases desc with ⟨w, op, dst, sIdx, sdi, lim, incl, i32, cf, ho, bo, eo, rot, sub⟩
  dsimp only at hsIdx hfix hInv hOk hFl hFin ⊢; unfold execMemKernelCoreCPS; dsimp only
  refine dite_eq_const (fun _ => ?_) fun _ => dite_eq_const (fun _ => ?_) fun _ =>
    dite_eq_const (fun _ => hFl _) fun _ =>
      withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ => execMemMainCPS_eq
  · cases op with
    | memset _ | copyFill _ _ => exact hFl _
    | memcpy _ => exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
        withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ =>
        dite_eq_const (fun _ => hFin _ _) (fun _ => hFl _)
  · cases op with
    | memset _ | copyFill _ _ => exact hFl _
    | memcpy _ => exact dite_eq_const (fun _ =>
        withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
        withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ =>
        withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ => hFin _ _) (fun _ => hFl _)
private theorem execMemKernelAfterLimCPS_eq {α : Type} {desc : MemKernelDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size} {i0 limVal : UInt64}
    {hsIdx : Frame.SlotOk hi desc.sIdx} {hfix : memConstFixupOkU desc.constFixup? hi.usize = true}
    {hLim} {kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α}
    {kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α} :
    execMemKernelAfterLimCPS desc hi mem hhi hmem i0 limVal hsIdx hfix hLim kOk kFail =
      memLinOutDispatch (execMemKernelHi desc hi mem hhi) kOk kFail := by
  have hOk := fun {hi' mem'} h => memLinOutDispatch_ok kOk kFail (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h => memLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  rcases desc with ⟨w, op, dst, sIdx, sdi, lim, incl, i32, cf, ho, bo, eo, rot, sub⟩
  dsimp only at hsIdx hfix hLim hOk hFl ⊢; unfold execMemKernelAfterLimCPS; dsimp only
  refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
    withMemOptSlotHiD_eq (fun _ => hFl _) fun _ _ =>
    withTripCountD_eq (fun _ => hFl _) fun _ _ _ => dite_eq_const (fun _ => hOk _) fun _ => ?_
  cases sdi with
  | none => exact execMemKernelCoreCPS_eq
  | some _ => exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
      dite_eq_const (fun _ => execMemKernelCoreCPS_eq) (fun _ => hFl _)
public theorem execMemKernelHiCPS_eq {α : Type} (desc : MemKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α) :
    execMemKernelHiCPS desc hi mem hhi kOk kFail =
      memLinOutDispatch (execMemKernelHi desc hi mem hhi) kOk kFail := by
  have hFl := fun {hi' mem'} h => memLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  rcases desc with ⟨w, op, dst, sIdx, sdi, lim, incl, i32, cf, ho, bo, eo, rot, sub⟩
  unfold execMemKernelHiCPS; dsimp only
  refine dite_eq_const (fun _ => withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
    dite_eq_const (fun _ => ?_) (fun _ => hFl _)) (fun _ => hFl _)
  cases lim with
  | imm _ => exact execMemKernelAfterLimCPS_eq
  | slot _ => exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => execMemKernelAfterLimCPS_eq
public theorem indU32U32CountHiFast_size (sIdx sAcc : Slot)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i acc : UInt64) :
    (indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
      mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc).size = hiSz := by
  suffices ∀ n i acc, lim.toNat - i.toNat = n →
      (indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
        mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc).size = hiSz from this _ i acc rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i acc hn
    rw [indU32U32CountHiFast]
    exact ba_size_dite (fun _ => ba_size_ite (fun _ => ba_size_dite (fun _ =>
      ba_size_dite (fun hnw => ba_size_ite (fun hlt =>
        ih _ (hn ▸ ind_u64_add1_dec hnw hlt) _ _ rfl) (fun _ => indU32U32CountWrite_size))
        (fun _ => hhiSz)) (fun _ => hhiSz))
      (fun _ => ba_size_dite (fun hnw => ba_size_ite (fun hlt =>
        ih _ (hn ▸ ind_u64_add1_dec hnw hlt) _ _ rfl) (fun _ => indU32U32CountWrite_size))
        (fun _ => hhiSz))) (fun _ => hhiSz)
private def IndU32CoreSpec (sIdx sAcc : Slot) (base1 off1 bound : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (sz : UInt64) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i0 : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) (core : Option (Bool × UInt64 × UInt64)) : Prop :=
  let iF := Frame.get hi' sIdx (by unfold Frame.SlotOk; rw [hsz']; exact hsIdx)
    (by rw [hsz']; exact hlim)
  (iF = i0 → hi' = hi ∧ core = none) ∧
  (iF ≠ i0 → indAddr4Ok sz (indU32Addr base1 (off1 + (iF - 1))) = true) ∧
  (iF ≠ i0 → ∀ (h1 : indAddr4Ok sz (indU32Addr base1 (off1 + (iF - 1))) = true),
    let c := ld4 mem (indU32Addr base1 (off1 + (iF - 1))).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz
    let hit := decide (c < bound)
    match core with
    | none => False
    | some (hitC, iC, accC) =>
      hitC = hit ∧ hi' = indU32U32CountWrite sIdx sAcc hiSz hlim hsIdx hsAcc hi hhiSz iC accC)
public theorem indU32U32CountHiFast_spec (sIdx sAcc : Slot) (hneS : sIdx ≠ sAcc)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i0 i acc : UInt64)
    (hi0Get : Frame.get hi sIdx (by unfold Frame.SlotOk; rw [hhiSz]; exact hsIdx)
      (by rw [hhiSz]; exact hlim) = i0) (hge : i0 ≤ i) :
    IndU32U32CountHiSpec sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
      mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0 i acc
      (indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
        mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc)
      (indU32U32CountHiFast_size sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
        mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc) := by
  have hgetIdx : ∀ (v1 v2 : UInt64)
      (hsz' : (indU32U32CountWrite sIdx sAcc hiSz hlim hsIdx hsAcc hi hhiSz v1 v2).size = hiSz),
      Frame.get (indU32U32CountWrite sIdx sAcc hiSz hlim hsIdx hsAcc hi hhiSz v1 v2) sIdx
        (by unfold Frame.SlotOk; rw [hsz']; exact hsIdx) (by rw [hsz']; exact hlim) = v1 :=
    fun _ _ _ => by
      unfold indU32U32CountWrite
      rw [indSetSz_get_other hneS.symm (hs2 := hsIdx), indSetSz_get_self]
  have mkFail : IndU32CoreSpec sIdx sAcc base1 off1 bound mem hsz sz hszEq hiSz hlim hsIdx hsAcc
      hi hhiSz i0 hi hhiSz none := by
    unfold IndU32CoreSpec; simp only [hi0Get]
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩
  have mkEnd : ∀ {j : UInt64} (_hge : i0 ≤ j)
      (h1 : indAddr4Ok sz (indU32Addr base1 (off1 + j)) = true) (hnw : j < 0xffffffffffffffff)
      (acc' : UInt64) (hitB : Bool),
      hitB = decide (ld4 mem (indU32Addr base1 (off1 + j)).toUSize
        (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz < bound) →
      IndU32CoreSpec sIdx sAcc base1 off1 bound mem hsz sz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0
        (indU32U32CountWrite sIdx sAcc hiSz hlim hsIdx hsAcc hi hhiSz (j + 1) acc')
        indU32U32CountWrite_size (some (hitB, j + 1, acc')) :=
    fun {j} hge h1 hnw acc' hitB hhit => by
    have hstep : (j + 1).toNat = j.toNat + 1 := mem_u64_add1_toNat hnw
    have hne : j + 1 ≠ i0 := fun heq => Nat.ne_of_gt (Nat.lt_of_le_of_lt hge
      (hstep ▸ Nat.lt_succ_self j.toNat)) (congrArg UInt64.toNat heq)
    have hsub : j + 1 - 1 = j := UInt64.toNat.inj (by
      rw [UInt64.toNat_sub_of_le (j + 1) 1
        (UInt64.le_iff_toNat_le.mpr (hstep ▸ Nat.succ_le_succ (Nat.zero_le _))), hstep]
      exact Nat.add_sub_cancel j.toNat 1)
    unfold IndU32CoreSpec; dsimp only
    have hg := hgetIdx (j + 1) acc' indU32U32CountWrite_size; simp only [hg]
    exact ⟨fun h => absurd h hne, fun _ => hsub.symm ▸ h1,
      fun _ _ => by simp only [hsub, hhit, and_self]⟩
  suffices ∀ n i acc, lim.toNat - i.toNat = n → i0 ≤ i →
      IndU32CoreSpec sIdx sAcc base1 off1 bound mem hsz sz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0
        (indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
          mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc)
        (indU32U32CountHiFast_size sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
          mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc)
        (indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i acc) from
    this _ i acc rfl hge
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i acc hn hge
    have hfast := indU32U32CountHiFast.eq_1 sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
      mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc
    refine ba_sz_cast (Q := fun a ha => IndU32CoreSpec sIdx sAcc base1 off1 bound mem hsz sz hszEq
      hiSz hlim hsIdx hsAcc hi hhiSz i0 a ha _) hfast ?_
    rw [indU32U32CountCore]; have hszC : sz = mem.size.toUInt64 := hszEq; subst hszC
    refine dite_sz_pair (fun h1 => ite_sz_pair (fun hc => dite_sz_pair (fun h2 =>
      dite_sz_pair (fun hnw => ite_dite_sz_pair (fun hlt =>
        ih _ (hn ▸ ind_u64_add1_dec hnw hlt) (i + 1) _ rfl
          (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hge (mem_u64_add1_toNat hnw ▸ Nat.le_succ _))))
        (fun _ => mkEnd hge h1 hnw _ true (decide_eq_true hc).symm))
        (fun _ => mkFail)) (fun _ => mkFail))
      (fun hc => dite_sz_pair (fun hnw => ite_dite_sz_pair (fun hlt =>
        ih _ (hn ▸ ind_u64_add1_dec hnw hlt) (i + 1) acc rfl
          (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hge (mem_u64_add1_toNat hnw ▸ Nat.le_succ _))))
        (fun _ => mkEnd hge h1 hnw acc false (decide_eq_false hc).symm))
        (fun _ => mkFail))) (fun _ => mkFail)
public theorem indLink32U8D1HiFast_size (d : IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (link tbl sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (fuel : UInt32) (w prev vis : UInt64) :
    (indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis).size =
      hiSz := by
  suffices ∀ n fuel w prev vis, fuel.toNat = n →
      (indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis).size =
        hiSz from this _ fuel w prev vis rfl
  intro n; induction n with
  | zero =>
    intro fuel _ _ _ hn
    rw [indLink32U8D1HiFast, dite_eq_left (beq_iff_eq.mpr (UInt32.toNat.inj hn))]; exact hhiSz
  | succ k ih =>
    intro fuel _ _ _ hn; have h0 := u32_ne0_of_succ hn
    have hfk : (fuel - 1).toNat = k := Nat.succ.inj ((ind_u32_sub1_eq h0).symm.trans hn)
    rw [indLink32U8D1HiFast, dite_eq_right h0]
    exact ba_size_dite (fun _ => ba_size_dite (fun _ => ba_size_dite (fun _ =>
      ba_size_ite (fun _ => ih (fuel - 1) _ _ _ hfk) (fun _ => indLink32U8D1Write_size))
      (fun _ => hhiSz)) (fun _ => hhiSz)) (fun _ => hhiSz)
private def IndLinkCoreSpec (d : IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (vis0 : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) (core : Option IndLinkRes) : Prop :=
  let visF := Frame.get hi' d.sVis (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
    (by rw [hsz']; exact hlim)
  let bvvF := Frame.get hi' sBvv (by unfold Frame.SlotOk; rw [hsz']; exact hsBvv)
    (by rw [hsz']; exact hlim)
  (visF = vis0 → hi' = hi ∧ core = none) ∧
  (visF ≠ vis0 → match core with | none => False | some r => r.isEnd = (bvvF == d.imm) ∧
    (hi' = indLink32U8D1Write d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
      hsBv hsPv hsBvv hi hhiSz r.w r.prev r.vis r.nxt r.wb r.p0 r.p1 r.bv r.pv r.bvv))
public theorem indLink32U8D1HiFast_spec (d : IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1 ∧
      d.sVis ≠ sBv ∧ d.sVis ≠ sPv ∧ d.sVis ≠ sBvv)
    (link tbl sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64)
    (hvis0Get : Frame.get hi d.sVis (by unfold Frame.SlotOk; rw [hhiSz]; exact hsVis)
      (by rw [hhiSz]; exact hlim) = vis0)
    (fuel : UInt32) (steps : Nat) (hstepBound : steps + fuel.toNat ≤ 65536)
    (w prev vis : UInt64) (hvisEq : vis = vis0 + UInt64.ofNat steps) :
    IndLink32U8D1HiSpec d sBv sPv sBvv link tbl mem hsz hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz vis0 fuel w prev vis
      (indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis)
      (indLink32U8D1HiFast_size d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis) := by
  have mkFail : IndLinkCoreSpec d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
      hsBv hsPv hsBvv hi hhiSz vis0 hi hhiSz none := by
    unfold IndLinkCoreSpec; simp only [hvis0Get]
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
  suffices ∀ n fuel steps, fuel.toNat = n → steps + fuel.toNat ≤ 65536 →
      ∀ w prev vis, vis = vis0 + UInt64.ofNat steps →
      IndLinkCoreSpec d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
        hsBv hsPv hsBvv hi hhiSz vis0
        (indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
          hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis)
        (indLink32U8D1HiFast_size d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
          hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis)
        (indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz fuel.toNat w prev vis) from
    this _ fuel steps rfl hstepBound w prev vis hvisEq
  intro n; induction n with
  | zero =>
    intro fuel _ hn _ w prev vis _
    have hfast := (indLink32U8D1HiFast.eq_1 d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis).trans
      (dite_eq_left (beq_iff_eq.mpr (UInt32.toNat.inj hn)))
    refine ba_sz_cast (Q := fun a ha => IndLinkCoreSpec d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis
      hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz vis0 a ha _) hfast ?_
    rw [hn]; exact mkFail
  | succ k ih =>
    intro fuel steps hn hstepBound w prev vis hvisEq; have h0 := u32_ne0_of_succ hn
    have hfk : (fuel - 1).toNat = k := Nat.succ.inj ((ind_u32_sub1_eq h0).symm.trans hn)
    have hsbK : steps + (k + 1) ≤ 65536 := hn ▸ hstepBound
    have hstepsLt : steps + 1 ≤ 65536 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) steps) hsbK
    have hsteps64 : steps < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hstepsLt) (by decide)
    have hsteps164 : steps + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hstepsLt (by decide)
    have hvis1Eq : vis + 1 = vis0 + UInt64.ofNat (steps + 1) := by
      rw [hvisEq]; apply UInt64.toNat.inj; have h1u : (1 : UInt64).toNat = 1 := rfl
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', h1u]
      rw [Nat.mod_eq_of_lt hsteps64, Nat.mod_eq_of_lt hsteps164, Nat.add_mod, Nat.mod_mod,
        ← Nat.add_mod, Nat.add_assoc]
    have hvis1Ne : vis + 1 ≠ vis0 := hvis1Eq ▸ ind_vis_add_ne (Nat.succ_pos steps) hstepsLt
    have hnextB : (steps + 1) + (fuel - 1).toNat ≤ 65536 := by
      rw [hfk, Nat.add_assoc, Nat.add_comm 1 k]; exact hsbK
    have hfast := (indLink32U8D1HiFast.eq_1 d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis).trans
      (dite_eq_right h0)
    refine ba_sz_cast (Q := fun a ha => IndLinkCoreSpec d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis
      hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz vis0 a ha _) hfast ?_
    rw [hn]; unfold indLink32U8Core; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hszC : sz = mem.size.toUInt64 := hszEq; subst hszC
    refine dite_sz_pair (fun h0a => dite_sz_pair (fun h1a => dite_sz_pair (fun h2a => ?_)
      (fun _ => mkFail)) (fun _ => mkFail)) (fun _ => mkFail)
    have hWrite : ∀ {nxt wb p0 p1 bv pv bvv : UInt64} {isEnd : Bool} (heq : isEnd = (bvv == d.imm)),
        IndLinkCoreSpec d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
          hsBv hsPv hsBvv hi hhiSz vis0
          (indLink32U8D1Write d sBv sPv sBvv hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1
            hsBv hsPv hsBvv hi hhiSz w prev (vis + 1) nxt wb p0 p1 bv pv bvv)
          indLink32U8D1Write_size
          (some ⟨isEnd, w, prev, vis + 1, nxt, wb, p0, p1, bv, pv, bvv⟩) :=
        fun {nxt wb p0 p1 bv pv bvv _} heq => by
      have ⟨hv, hb⟩ := @indLink32U8D1Write_gets d sBv sPv sBvv hVisNe hiSz hlim hsW hsPrev hsVis
        hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz w prev (vis + 1) nxt wb p0 p1 bv pv bvv
        indLink32U8D1Write_size
      unfold IndLinkCoreSpec; rw [hv, hb]; exact ⟨fun h => absurd h hvis1Ne, fun _ => ⟨heq, rfl⟩⟩
    let wp0 := (w <<< 1) &&& 0xffffffff; let p0 := link + (wp0 <<< 2)
    let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0a) hsz
    let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := link + (wp1 <<< 2)
    let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1a) hsz
    let pv := tbl + (wb &&& d.mask); let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2a)
    by_cases hbi : (bvv == d.imm) = true
    · dsimp only [bvv, pv, wb, p1, wp1, wp0] at hbi; simp only [hbi, Bool.true_and, ↓reduceIte]
      by_cases hns : (nxt == d.sent) = true
      · dsimp only [nxt, p0, wp0] at hns
        simp only [hns, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hWrite hbi.symm
      · have hbne : (nxt != d.sent) = true := by unfold bne; rw [Bool.eq_false_iff.mpr hns]; rfl
        dsimp only [nxt, p0, wp0] at hns hbne; simp only [hbne, hns, ↓reduceIte]
        exact hfk ▸ ih (fuel - 1) (steps + 1) hfk hnextB nxt w (vis + 1) hvis1Eq
    · have hbiF : (bvv == d.imm) = false := Bool.eq_false_iff.mpr hbi
      dsimp only [bvv, pv, wb, p1, wp1, wp0] at hbiF
      simp only [hbiF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hWrite hbiF.symm
public theorem execIndWatchCountHiCPS_eq {α : Type} (d : IndWatchCountDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndWatchCountHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndWatchCountHi d hi mem hhi = .fallback hi' mem' → α) :
    execIndWatchCountHiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndWatchCountHi d hi mem hhi) kOk kFail := by
  have hOk := fun {exitOffU hi' mem'} h =>
    indLinOutDispatch_okEx kOk kFail (exitOffU := exitOffU) (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execIndWatchCountHiCPS
  exact dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    dite_eq_const (fun _ => hOk _) (fun _ => hFl _)) (fun _ => hFl _)
public theorem execIndWatchSkipHiCPS_eq {α : Type} (d : IndWatchSkipDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndWatchSkipHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndWatchSkipHi d hi mem hhi = .fallback hi' mem' → α) :
    execIndWatchSkipHiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndWatchSkipHi d hi mem hhi) kOk kFail := by
  have hOk := fun {exitOffU hi' mem'} h =>
    indLinOutDispatch_okEx kOk kFail (exitOffU := exitOffU) (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execIndWatchSkipHiCPS; dsimp only
  repeat first
    | exact hOk _
    | exact hFl _
    | refine dite_eq_const (fun _ => ?_) (fun _ => ?_)
    | refine ite_eq_const (fun _ => ?_) (fun _ => ?_)
private def IndAbsCoreSpec (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (p0 lit320 pF : UInt64)
    (core : Option (IndAbsExit × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)) : Prop :=
  let lit32F (h4 : pF ≠ p0 → indAddr4Ok sz pF = true) := if hpeq : pF == p0 then lit320
    else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz
  let idxOf (h4 : pF ≠ p0 → indAddr4Ok sz pF = true) :=
    let lit := indSext32 (lit32F h4); let sign := indAshr63 lit; vb + ((lit ^^^ sign) - sign)
  (pF = 0xffffffffffffffff → core = none) ∧
  (pF ≠ 0xffffffffffffffff → pF ≠ p0 → indAddr4Ok sz pF = true) ∧
  (pF ≠ 0xffffffffffffffff → ∀ h4, indAddr1Ok sz (idxOf h4) = true) ∧
  (pF ≠ 0xffffffffffffffff → ∀ h4 (h1 : indAddr1Ok sz (idxOf h4) = true),
    let lit := indSext32 (lit32F h4); let sign := indAshr63 lit; let idx := idxOf h4
    let valOut := (indSext8 (ld1 mem idx.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))) ^^^ sign) - sign
    core = if indIsNeg64 valOut then
        if hasUnit && unitVal == 0 - lit then some (.fail, pF + 4, 0 - lit, lit, sign, idx, valOut)
        else some (.zero, pF + 4, 0, lit, sign, idx, valOut)
      else some (.nonNeg, pF + 4, lit32F h4, lit, sign, idx, valOut))
public theorem indI32AbsScanPtrFast_spec (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (fuel : UInt32) (p0 lit320 p lit32 : UInt64)
    (hp0 : p0 ≤ p) (hbound : p.toNat + 4 * fuel.toNat ≤ 0xfffffffffff80000)
    (h0eq : p = p0 → lit32 = lit320) (h4p : p ≠ p0 → indAddr4Ok sz p = true)
    (hlitp : ∀ (hne : p ≠ p0),
      lit32 = ld4 mem p.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4p hne)) hsz) :
    IndI32AbsScanPtrSpec vb sz hasUnit unitVal mem hsz hszEq fuel p0 lit320 p lit32
      (indI32AbsScanPtrFast vb sz hasUnit unitVal mem hsz hszEq fuel p lit32) := by
  have mkFail : IndAbsCoreSpec vb sz hasUnit unitVal mem hsz hszEq p0 lit320 0xffffffffffffffff
      none := ⟨fun _ => rfl, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩
  suffices ∀ n fuel p lit32, fuel.toNat = n → p0 ≤ p →
      p.toNat + 4 * fuel.toNat ≤ 0xfffffffffff80000 → (p = p0 → lit32 = lit320) →
      (h4p : p ≠ p0 → indAddr4Ok sz p = true) →
      (∀ hne, lit32 = ld4 mem p.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4p hne)) hsz) →
      IndAbsCoreSpec vb sz hasUnit unitVal mem hsz hszEq p0 lit320
        (indI32AbsScanPtrFast vb sz hasUnit unitVal mem hsz hszEq fuel p lit32)
        (indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz fuel.toNat p lit32)
      from this _ fuel p lit32 rfl hp0 hbound h0eq h4p hlitp
  intro n; induction n with
  | zero =>
    intro fuel p lit32 hn _ _ _ _ _
    rw [indI32AbsScanPtrFast, dite_eq_left (beq_iff_eq.mpr (UInt32.toNat.inj hn)), hn]; exact mkFail
  | succ k ih =>
    intro fuel p lit32 hn hp0 hbound h0eq h4p hlitp; have h0 := u32_ne0_of_succ hn
    have hfk : (fuel - 1).toNat = k := Nat.succ.inj ((ind_u32_sub1_eq h0).symm.trans hn)
    have hrecLit : ∀ (h4' : p ≠ p0 → indAddr4Ok sz p = true),
        (if hpeq : p == p0 then lit320
         else ld4 mem p.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4' (by simpa using hpeq))) hsz) =
        lit32 := fun h4' => by
      by_cases hpeq : (p == p0) = true
      · simp only [hpeq, ↓reduceDIte]; exact (h0eq (beq_iff_eq.mp hpeq)).symm
      · rw [dite_eq_right hpeq]; exact (hlitp (fun h => hpeq (beq_iff_eq.mpr h))).symm
    have hpLtMax : p.toNat < (0xffffffffffffffff : UInt64).toNat :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hbound) (by decide)
    have hpNeMax : p ≠ 0xffffffffffffffff := fun h => Nat.ne_of_lt hpLtMax (congrArg UInt64.toNat h)
    have hp4Lt : p.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.add_le_add_left (Nat.le_mul_of_pos_right 4 (Nat.succ_pos k)) p.toNat) (hn ▸ hbound))
      (by decide)
    have hp1Nat : (p + 4).toNat = p.toNat + 4 := by
      rw [UInt64.toNat_add]; change (p.toNat + 4) % 2 ^ 64 = p.toNat + 4
      exact Nat.mod_eq_of_lt hp4Lt
    have hnextB : (p + 4).toNat + 4 * (fuel - 1).toNat ≤ 0xfffffffffff80000 := by
      rw [hn] at hbound
      rw [hp1Nat, hfk, Nat.add_assoc, Nat.add_comm 4 (4 * k), ← Nat.mul_succ]; exact hbound
    have hp0Next : p0 ≤ p + 4 :=
      UInt64.le_iff_toNat_le.mpr (Nat.le_trans hp0 (hp1Nat ▸ Nat.le_add_right _ _))
    have hp1Ne : p + 4 ≠ p0 := fun heq => Nat.ne_of_gt (Nat.lt_of_le_of_lt hp0
      (hp1Nat ▸ Nat.lt_add_of_pos_right (by decide))) (congrArg UInt64.toNat heq)
    rw [indI32AbsScanPtrFast, dite_eq_right h0, hn]; unfold indI32AbsScanCore
    have hszC : sz = mem.size.toUInt64 := hszEq; subst hszC
    refine dite_pair (fun h1 => ite_pair (fun hneg => ?_) (fun hneg =>
      ⟨fun h => absurd h hpNeMax, fun _ => h4p, fun _ h4' => by simp only [hrecLit h4']; exact h1,
        fun _ h4' _ => by simp only [hrecLit h4', hneg, Bool.false_eq_true, ↓reduceIte]⟩))
      (fun _ => mkFail)
    let lit := indSext32 lit32; let sign := indAshr63 lit; let idx := vb + ((lit ^^^ sign) - sign)
    let valOut := (indSext8 (ld1 mem idx.toUSize (indAddr1Ok_lt hsz h1)) ^^^ sign) - sign
    have hStepRest : ∀ (hu : ¬ (hasUnit && unitVal == 0 - lit) = true),
        IndAbsCoreSpec vb mem.size.toUInt64 hasUnit unitVal mem hsz rfl p0 lit320
          (if h4 : indAddr4Ok mem.size.toUInt64 (p + 4) = true then
            if (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz != 0) = true then
              indI32AbsScanPtrFast vb mem.size.toUInt64 hasUnit unitVal mem hsz rfl (fuel - 1)
                (p + 4) (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz) else p
          else 0xffffffffffffffff)
          (if h4 : indAddr4Ok mem.size.toUInt64 (p + 4) = true then
            if (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz != 0) = true then
              indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz k (p + 4)
                (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz)
            else some (.zero, p + 4, ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz,
              lit, sign, idx, valOut)
          else none) := fun hu => by
      refine dite_pair (fun h4 => ite_pair (fun _ =>
        hfk ▸ ih (fuel - 1) (p + 4) _ hfk hp0Next hnextB (fun h => absurd h hp1Ne) (fun _ => h4)
          (fun _ => rfl)) (fun hnz => ?_)) (fun _ => mkFail)
      have hzero : ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz = 0 := by simpa using hnz
      exact ⟨fun h => absurd h hpNeMax, fun _ => h4p,
        fun _ h4' => by simp only [hrecLit h4']; exact h1,
        fun _ h4' _ => by
          dsimp only [lit, sign, idx, valOut] at hu ⊢
          simp only [hrecLit h4', hneg, hu, hzero, Bool.false_eq_true, ↓reduceIte]⟩
    cases hasUnit
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hStepRest (fun h => Bool.noConfusion h)
    · by_cases heq : (unitVal == 0 - indSext32 lit32) = true
      · simp only [Bool.true_and, heq, ↓reduceIte]
        exact ⟨fun h => absurd h hpNeMax, fun _ => h4p,
          fun _ h4' => by simp only [hrecLit h4']; exact h1,
          fun _ h4' _ => by simp only [hrecLit h4', hneg, heq, Bool.true_and, ↓reduceIte]⟩
      · simp only [Bool.true_and, heq, ↓reduceIte]
        exact hStepRest (by simpa [Bool.true_and] using heq)
end
public theorem u64_and_all1 (x : UInt64) : x &&& 0xffffffffffffffff = x :=
  UInt64.toNat.inj (by rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 64 - 1) = x.toNat
                       rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt])
public theorem u64_shl0 (x : UInt64) : x <<< 0 = x :=
  UInt64.toNat.inj (by rw [UInt64.toNat_shiftLeft]; change (x.toNat <<< 0) % 2 ^ 64 = x.toNat
                       rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt x.toNat_lt])
public theorem u64_mul4_eq_shl2 (x : UInt64) : x * (4 : UInt64) = x <<< 2 :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_mul, UInt64.toNat_shiftLeft]
    change (x.toNat * 4) % 2 ^ 64 = (x.toNat <<< 2) % 2 ^ 64; rw [Nat.shiftLeft_eq])
public theorem u64_mul8_eq_shl3 (x : UInt64) : x * (8 : UInt64) = x <<< 3 :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_mul, UInt64.toNat_shiftLeft]
    change (x.toNat * 8) % 2 ^ 64 = (x.toNat <<< 3) % 2 ^ 64; rw [Nat.shiftLeft_eq])
public theorem u64_not_lt_iff_le (a b : UInt64) : ¬ (a < b) ↔ b ≤ a := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; exact Nat.not_lt
public theorem u64_not_le_iff_lt (a b : UInt64) : ¬ (a ≤ b) ↔ b < a := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; exact Nat.not_le
public theorem loadWidthBA_mask {w : MemWidth} {mem : ByteArray} {off : USize}
    (hfit : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) :
    loadWidthBA w mem off hfit hsz &&& w.loadMask = loadWidthBA w mem off hfit hsz := by
  cases w with
  | w1 =>
    have hlt : (loadWidthBA .w1 mem off hfit hsz).toNat < 2 ^ 8 := by
      unfold loadWidthBA ld1; rw [UInt8.toNat_toUInt64]; exact (mem.uget off hfit).toBitVec.isLt
    apply UInt64.toNat.inj; rw [UInt64.toNat_and]
    change _ &&& (2 ^ 8 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  | w4 =>
    have hlt : (loadWidthBA .w4 mem off hfit hsz).toNat < 2 ^ 32 := by
      unfold loadWidthBA ld4; rw [UInt32.toNat_toUInt64]
      exact (mem.ugetUInt32LE off (Nat.lt_of_succ_le hfit)).toBitVec.isLt
    apply UInt64.toNat.inj; rw [UInt64.toNat_and]
    change _ &&& (2 ^ 32 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  | w8 => exact u64_and_all1 _
public theorem getD_ne_unk_lt {a : Array MemSymVal} {s : Slot} (hne : a.getD s.toNat .unk ≠ .unk) :
    s.toNat < a.size := Nat.lt_of_not_ge fun h => hne (by simp [Array.getD, Nat.not_lt.mpr h])
public theorem ite_some_eq_some {α : Type} {c : Bool} {a b : α}
    (h : (if c = true then some a else none) = some b) : c = true ∧ a = b := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
public theorem findMemRotLatchAux_sound {fnEntry hdr fuel cur : Nat} {slice : Array Instr}
    {linfo : MemRotLatchInfo} (hf : findMemRotLatchAux fnEntry slice hdr fuel cur = some linfo) :
    ∃ latch, matchMemRotLatch? fnEntry slice hdr latch = some linfo := by
  induction fuel generalizing cur with
  | zero => cases hf
  | succ _ ih =>
    unfold findMemRotLatchAux at hf; cases hm : matchMemRotLatch? fnEntry slice hdr cur with
    | some _ => rw [hm] at hf; cases hf; exact ⟨cur, hm⟩ | none => rw [hm] at hf; exact ih hf
private theorem rot_ite_elim {p : Prop} [d : Decidable p] {α : Type} {t : Option α} {y : α}
    {R : Prop} (h : (if p then t else none) = some y) (k : t = some y → R) : R := by
  cases d with | isTrue _ => exact k h | isFalse _ => cases h
public theorem matchMemRotLatch?_latch_lt {fnEntry hdr latch : Nat} {slice : Array Instr}
    {linfo : MemRotLatchInfo} (hm : matchMemRotLatch? fnEntry slice hdr latch = some linfo) :
    linfo.latchOff < slice.size := by
  unfold matchMemRotLatch? at hm; refine rot_ite_elim hm fun hm => ?_
  rcases h0 : slice[latch]? with _ | ins; · rw [h0] at hm; cases hm
  have hlt := (Array.getElem?_eq_some_iff.mp h0).1; rw [h0] at hm
  suffices linfo.latchOff = latch by rwa [this]
  let em : (none : Option MemRotLatchInfo) = some linfo → linfo.latchOff = latch := km_none_elim
  have hjnz : ∀ {cSlot : Slot} {lim : MemLim} {incl : Bool} {sIdx : Slot},
      (match slice[latch + 1]? with
        | some (.jnz cs backPc) =>
          if (cs == cSlot && decide (fnEntry ≤ backPc.toNat) &&
              backPc.toNat - fnEntry == hdr) = true then
            some ⟨sIdx, lim, incl, some cSlot, latch, latch + 2, false⟩ else none
        | _ => none) = some linfo → linfo.latchOff = latch := fun {cSlot lim incl sIdx} h2 => by
    rcases h1 : slice[latch + 1]? with _ | i1
    · rw [h1] at h2; exact em h2
    · rw [h1] at h2; revert h2; induction i1 <;> first
        | (intro h2; exact (congrArg MemRotLatchInfo.latchOff (ite_some_eq_some h2).2).symm)
        | exact em
  revert hm; induction ins <;> first
    | (intro hm; dsimp only at hm; first
        | exact (congrArg MemRotLatchInfo.latchOff (ite_some_eq_some hm).2).symm
        | exact rot_ite_elim hm fun hm => hjnz hm)
    | exact em
public theorem memLim_eq_of_beq {a b : MemLim} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · change (_ == _) = true at h; exact congrArg MemLim.slot (beq_iff_eq.mp h)
  · change (_ == _) = true at h; exact congrArg MemLim.imm (beq_iff_eq.mp h)
private theorem seqMemCpyBA_self_eq (w : MemWidth) (start n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hfit : start + n * w.bytes ≤ mem.size) :
    seqMemCpyBA w start start n mem hsz hfit hfit = mem := by
  induction n generalizing start mem with
  | zero => rfl
  | succ k ih =>
    dsimp only [seqMemCpyBA]
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hfitK : start + (k * w.bytes + w.bytes) ≤ mem.size := hmul ▸ hfit
    have h1 : start + w.bytes ≤ mem.size :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) hfitK
    have hnext : start + w.bytes + k * w.bytes ≤ mem.size := by
      rw [Nat.add_assoc, Nat.add_comm w.bytes]; exact hfitK
    have hoff : (USize.ofNat start).toNat = start :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) h1) hsz)
    have hid : storeWidthBA w mem (USize.ofNat start) (loadWidthBA w mem (USize.ofNat start)
        (hoff.symm ▸ h1) hsz) (hoff.symm ▸ h1) hsz = mem := by
      apply ByteArray.ext_getElem (storeWidthBA_size ..)
      intro j hj1 _; rw [storeWidthBA_getElem]; simp only [hoff]
      by_cases hin : start ≤ j ∧ j < start + w.bytes
      · simp only [hin, and_self, ↓reduceIte]
        rw [bitvec_byte_load_extract w mem (USize.ofNat start) (hoff.symm ▸ h1) hsz (j - start)
          (Nat.sub_lt_left_of_lt_add hin.1 (Nat.add_comm start w.bytes ▸ hin.2))]
        congr 1; rw [hoff, Nat.add_sub_cancel' hin.1]
      · simp [hin]
    simpa [hid] using ih (start + w.bytes) mem hsz hnext
public theorem seqMemCpyBA_congr {w : MemWidth} {d1 d2 s1 s2 n1 n2 : Nat} {m1 m2 : ByteArray}
    {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hfd1 : d1 + n1 * w.bytes ≤ m1.size} {hfd2 : d2 + n2 * w.bytes ≤ m2.size}
    {hfs1 : s1 + n1 * w.bytes ≤ m1.size} {hfs2 : s2 + n2 * w.bytes ≤ m2.size}
    (hd : d1 = d2) (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemCpyBA w d1 s1 n1 m1 hsz1 hfd1 hfs1 = seqMemCpyBA w d2 s2 n2 m2 hsz2 hfd2 hfs2 := by
  subst hd; subst hs; subst hn; subst hm; rfl
private theorem stepMemCpy_congr (w : MemWidth) (mem : ByteArray) (hsz : mem.size < USize.size)
    {d1 d2 s1 s2 : USize} (hd : d1 = d2) (hs : s1 = s2) (h1d h1s h2d h2s) :
    storeWidthBA w mem d1 (loadWidthBA w mem s1 h1s hsz) h1d hsz =
      storeWidthBA w mem d2 (loadWidthBA w mem s2 h2s hsz) h2d hsz := by subst hd; subst hs; rfl
private theorem memcpyLoopCore_eq_seq_aux (n : Nat) (w : MemWidth) (dstOff srcOff rem : USize)
    (hn : rem.toNat = n) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hd : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hs : srcOff.toNat + rem.toNat * w.bytes ≤ mem.size) :
    memcpyLoopCore w dstOff srcOff rem mem hsz hd hs =
      seqMemCpyBA w dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs := by
  induction n generalizing dstOff srcOff rem mem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [memcpyLoopCore]; simp only [heq, ↓reduceDIte]
    have hc : ∀ {k : Nat} (hkd : dstOff.toNat + k * w.bytes ≤ mem.size)
        (hks : srcOff.toNat + k * w.bytes ≤ mem.size),
        k = 0 → mem = seqMemCpyBA w dstOff.toNat srcOff.toNat k mem hsz hkd hks := by
      rintro k hkd hks rfl; rfl
    exact hc hd hs hn
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne (fun h => by subst h; simp at hn)
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hdK : dstOff.toNat + (k * w.bytes + w.bytes) ≤ mem.size := by rw [hn, hmul] at hd; exact hd
    have hsK : srcOff.toNat + (k * w.bytes + w.bytes) ≤ mem.size := by rw [hn, hmul] at hs; exact hs
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have haddD : (dstOff + w.bytesUSize).toNat = dstOff.toNat + w.bytes := by
      rw [USize.toNat_add, memWidth_bytesUSize_toNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) hdK) hsz2)
    have haddS : (srcOff + w.bytesUSize).toNat = srcOff.toNat + w.bytes := by
      rw [USize.toNat_add, memWidth_bytesUSize_toNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) hsK) hsz2)
    have hsub : (rem - 1).toNat = k := by
      have h1le : (1 : USize) ≤ rem := USize.le_iff_toNat_le.mpr
        (by rw [usize_one_toNat, hn]; exact Nat.succ_le_succ (Nat.zero_le k))
      rw [USize.toNat_sub_of_le _ _ h1le, usize_one_toNat, hn]; exact Nat.add_sub_cancel k 1
    have hsNext : seqMemCpyBA w dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs =
        seqMemCpyBA w dstOff.toNat srcOff.toNat (k + 1) mem hsz
          (by rw [← hn]; exact hd) (by rw [← hn]; exact hs) := seqMemCpyBA_congr rfl rfl hn rfl
    unfold memcpyLoopCore; dsimp only; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
    rw [ih (dstOff + _) (srcOff + _) (rem - 1) hsub, hsNext]
    conv => rhs; dsimp only [seqMemCpyBA]
    exact seqMemCpyBA_congr haddD haddS hsub
      (stepMemCpy_congr w mem hsz USize.ofNat_toNat.symm USize.ofNat_toNat.symm _ _ _ _)
private theorem runMemCpyU_eq_seq (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n.toNat mem hsz hfitD hfitS := by
  unfold runMemCpyU; dsimp only
  by_cases hn0 : n == 0
  · simp only [hn0, Bool.true_or, ↓reduceIte]
    have hc : ∀ (k : Nat) (hkd : dstStart.toNat + k * w.bytes ≤ mem.size)
        (hks : srcStart.toNat + k * w.bytes ≤ mem.size),
        k = 0 → mem = seqMemCpyBA w dstStart.toNat srcStart.toNat k mem hsz hkd hks := by
      rintro k hkd hks rfl; rfl
    exact hc n.toNat hfitD hfitS (by rw [beq_iff_eq.mp hn0]; rfl)
  by_cases hsame : dstStart == srcStart
  · simp only [hsame, Bool.or_true, ↓reduceIte]; cases beq_iff_eq.mp hsame
    exact (seqMemCpyBA_self_eq w dstStart.toNat n.toNat mem hsz hfitD).symm
  simp only [hn0, hsame, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hnLt : n.toNat < USize.size := Nat.lt_of_le_of_lt (Nat.le_trans
    (Nat.le_mul_of_pos_right n.toNat hwb) (Nat.le_trans (Nat.le_add_left _ _) hfitD)) hsz
  have hnU : n.toUSize.toNat = n.toNat := by
    rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hnLt]
  have hdU : dstStart.toUSize.toNat = dstStart.toNat :=
    u64_toUSize_toNat_of_lt hsz (Nat.le_trans (Nat.le_add_right _ _) hfitD)
  have hsU : srcStart.toUSize.toNat = srcStart.toNat :=
    u64_toUSize_toNat_of_lt hsz (Nat.le_trans (Nat.le_add_right _ _) hfitS)
  rw [memcpyLoopCore_eq_seq_aux n.toNat w dstStart.toUSize srcStart.toUSize n.toUSize hnU]
  exact seqMemCpyBA_congr hdU hsU hnU rfl
public theorem runMemCpyU_eq (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS =
      runMemCpy w dstStart srcStart n.toNat mem := by
  unfold runMemCpy; dsimp only; have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hbeq : (n.toNat * w.bytes == 0) = (n == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; constructor
    · intro h; apply UInt64.toNat.inj; change n.toNat = 0
      rcases Nat.mul_eq_zero.mp h with h1 | h2; exact h1; exact absurd h2 (Nat.ne_of_gt hwb)
    · intro h; subst h; simp
  rw [hbeq]
  by_cases hskip : (n == 0 || dstStart == srcStart) = true
  · simp only [hskip, ↓reduceIte, runMemCpyU]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hcond : mem.size < USize.size ∧ dstStart.toNat + n.toNat * w.bytes ≤ mem.size ∧
        srcStart.toNat + n.toNat * w.bytes ≤ mem.size := ⟨hsz, hfitD, hfitS⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hnEq : UInt64.ofNat n.toNat = n := UInt64.ofNat_toNat; simp only [hnEq]
public theorem runMemCpy_eq_seq_any (w : MemWidth) (dstStart srcStart : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n * w.bytes ≤ mem.size) :
    runMemCpy w dstStart srcStart n mem =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n mem hsz hfitD hfitS := by
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hnLe : n ≤ n * w.bytes := Nat.le_mul_of_pos_right n hwb
  have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
  have hn64 : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
      (Nat.le_trans hnLe (Nat.le_trans (Nat.le_add_left _ _) hfitD)) hsz) husz64)]
  have htmp := runMemCpyU_eq w dstStart srcStart (UInt64.ofNat n) mem hsz
    (by rw [hn64]; exact hfitD) (by rw [hn64]; exact hfitS)
  conv at htmp => rhs; rw [hn64]
  rw [← htmp, runMemCpyU_eq_seq]; exact seqMemCpyBA_congr rfl rfl hn64 rfl
/-- `runMemCpyU` preserves `ByteArray.size`. -/
public theorem runMemCpyU_size (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    (runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS).size = mem.size := by
  rw [runMemCpyU_eq_seq]
  exact seqMemCpyBA_size w dstStart.toNat srcStart.toNat n.toNat mem hsz hfitD hfitS

end LeanQbe.T.FastInterp
