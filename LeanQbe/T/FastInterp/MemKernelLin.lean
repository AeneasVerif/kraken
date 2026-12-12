/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemKernel
public import LeanQbe.T.FastInterp.IndirectScanKernel

/-!
# Linear Flat-Frame Executor for `MemKernel` (`LeanQbe.T.FastInterp.MemKernelLin`)

Zero-COW linear `KernelLinOut` flat-`ByteArray` executor (`execMemKernelHi`) and its
`USize`-clean CPS helpers split out of `MemKernel.lean` to keep both modules well below
the 2,500 LOC hygiene limit.
-/

namespace LeanQbe.T.FastInterp

set_option genSizeOf false
set_option genSizeOfSpec false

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
  have husz : 2 ^ 32 ≤ USize.size := USize.le_size
  have hsU : s.toUSize.toNat = s.toNat := by simp
  have h8 : (8 : USize).toNat = 8 := by
    change (USize.ofNat 8).toNat = 8
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have h7 : (7 : USize).toNat = 7 := by
    change (USize.ofNat 7).toNat = 7
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, h8, hsU, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, h7, hmul, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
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
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  apply UInt64.toNat.inj
  show mem.usize.toUInt64.toNat = mem.size.toUInt64.toNat
  rw [USize.toNat_toUInt64, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
public theorem withTripCount_eq {α : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool) (onFail : Unit → α) (k : UInt64 → UInt64 → α) :
    withTripCount i0 limVal inclusive idx32 isRotated onFail k =
      match computeTripCount? i0 limVal inclusive idx32 isRotated with
      | none => onFail ()
      | some (nU64, iEnd) => k nU64 iEnd := by
  have hfin : ∀ (effLim : UInt64),
      (if isRotated then
        if (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
          if i0 + 1 < effLim then k (effLim - i0) effLim else k 1 (i0 + 1)
        else onFail ()
      else if i0 < effLim then k (effLim - i0) effLim else k 0 i0) =
      match (if isRotated then
          if (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
            if i0 + 1 < effLim then some (effLim - i0, effLim) else some (1, i0 + 1)
          else none
        else if i0 < effLim then some (effLim - i0, effLim) else some (0, i0)) with
      | none => onFail ()
      | some (nU64, iEnd) => k nU64 iEnd := by
    intro effLim
    cases isRotated
    · by_cases h : i0 < effLim <;> simp [h]
    · cases idx32
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hc : i0 < 0xffffffffffffffff
        · simp only [hc, ↓reduceIte]; by_cases h : i0 + 1 < effLim <;> simp [h]
        · simp only [hc, ↓reduceIte]
      · simp only [↓reduceIte]
        by_cases hc : i0 < 0xffffffff
        · simp only [hc, ↓reduceIte]; by_cases h : i0 + 1 < effLim <;> simp [h]
        · simp only [hc, ↓reduceIte]
  unfold withTripCount computeTripCount?
  cases idx32 <;> cases inclusive <;> dsimp only
  · exact hfin limVal
  · by_cases h : limVal < 0xffffffffffffffff
    · simp only [h, ↓reduceIte]; exact hfin _
    · simp [h]
  · by_cases h : limVal ≤ 0xffffffff
    · simp only [h, ↓reduceIte]; exact hfin _
    · simp [h]
  · by_cases h : limVal < 0xffffffff
    · simp only [h, ↓reduceIte]; exact hfin _
    · simp [h]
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
      | none => onFail () | some a => k a h := by
    intro e0 eEnd he hc
    by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
    · rw [dite_eq_left hbd]; rw [ite_eq_left hbd] at hc
      by_cases hsh : eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
      · rw [dite_eq_left hsh]; rw [ite_eq_left hsh] at hc
        revert k; generalize checkAddrRangeU64 .. = r at hc he ⊢; subst hc; intro k; rfl
      · rw [dite_eq_right hsh]; rw [ite_eq_right hsh] at hc
        revert k; generalize checkAddrRangeU64 .. = r at hc ⊢; subst hc; intro k; rfl
    · rw [dite_eq_right hbd]; rw [ite_eq_right hbd] at hc
      revert k; generalize checkAddrRangeU64 .. = r at hc ⊢; subst hc; intro k; rfl
  have hNone : ∀ {b : Bool}, checkAddrRangeU64 sz w idx0 nU64 base off disp b off32 = none →
      ∀ (k' : (startAddr : UInt64) →
        checkAddrRangeU64 sz w idx0 nU64 base off disp b off32 = some startAddr → α),
      onFail () = match h : checkAddrRangeU64 sz w idx0 nU64 base off disp b off32 with
        | none => onFail () | some a => k' a h := by
    intro b hc; generalize checkAddrRangeU64 .. = r at hc ⊢; subst hc; intro _; rfl
  have hAll : withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail k =
      match h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
      | none => onFail () | some a => k a h := by
    cases hasOff
    · unfold withAddrRangeU64; dsimp only
      by_cases h1 : nU64 ≤ 0xffffffffffffffff - idx0
      · rw [dite_eq_left h1]; exact hTail _ _ _ (by
          unfold checkAddrRangeU64; dsimp only
          rw [ite_eq_right Bool.false_ne_true, ite_eq_left h1])
      · rw [dite_eq_right h1]; apply hNone _ k
        unfold checkAddrRangeU64; dsimp only; rw [ite_eq_right Bool.false_ne_true, ite_eq_right h1]
    · unfold withAddrRangeU64; dsimp only
      by_cases h1 : off ≤ 0xffffffffffffffff - idx0
      · rw [dite_eq_left h1]; by_cases h2 : nU64 ≤ 0xffffffffffffffff - (off + idx0)
        · rw [dite_eq_left h2]; by_cases h3 : (!off32 || off + idx0 + nU64 ≤ 0x100000000) = true
          · rw [dite_eq_left h3]; exact hTail _ _ _ (by
              unfold checkAddrRangeU64; dsimp only
              rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3])
          · rw [dite_eq_right h3]; apply hNone _ k
            unfold checkAddrRangeU64; dsimp only
            rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
        · rw [dite_eq_right h2]; apply hNone _ k
          unfold checkAddrRangeU64; dsimp only
          rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_right h2]
      · rw [dite_eq_right h1]; apply hNone _ k
        unfold checkAddrRangeU64; dsimp only; rw [ite_eq_left rfl, ite_eq_right h1]
  refine ⟨fun h => ?_, fun a h => ?_⟩
  · rw [hAll]; clear hTail hAll hNone; revert k; generalize checkAddrRangeU64 .. = r at h ⊢
    subst h; intro _; rfl
  · rw [hAll]; clear hTail hAll hNone; revert k; generalize checkAddrRangeU64 .. = r at h ⊢
    subst h; intro _; rfl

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
private theorem withMemSlotHi_fallback {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {s : Slot}
    {k : UInt64 → Frame.SlotOk hi s → KernelLinOut Unit}
    (h : withMemSlotHi hi hhi s (fun _ => KernelLinOut.fallback hi mem) k = .fallback hi' mem')
    (hk : ∀ v hs, k v hs = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  unfold withMemSlotHi at h
  split at h
  · exact hk _ _ h
  · cases h; exact ⟨rfl, rfl⟩
private theorem withMemOptSlotHi_fallback {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {s? : Option Slot}
    {k : UInt64 → KernelLinOut Unit}
    (h : withMemOptSlotHi hi hhi s? (fun _ => KernelLinOut.fallback hi mem) k = .fallback hi' mem')
    (hk : ∀ v, k v = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  unfold withMemOptSlotHi at h
  cases s? with
  | none => exact hk 0 h
  | some s => exact withMemSlotHi_fallback h fun v _ hv => hk v hv
private theorem withTripCount_fallback {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {hi mem hi' mem' : ByteArray}
    {k : UInt64 → UInt64 → KernelLinOut Unit}
    (h : withTripCount i0 limVal inclusive idx32 isRotated
        (fun _ => KernelLinOut.fallback hi mem) k = .fallback hi' mem')
    (hk : ∀ n i, k n i = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  rw [withTripCount_eq] at h
  cases hc : computeTripCount? i0 limVal inclusive idx32 isRotated with
  | none => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩
  | some p => rw [hc] at h; exact hk p.1 p.2 h
private theorem withAddrRangeU64_fallback {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {hi mem hi' mem' : ByteArray}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a →
      KernelLinOut Unit}
    (h : withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32
        (fun _ => KernelLinOut.fallback hi mem) k = .fallback hi' mem')
    (hk : ∀ a ha, k a ha = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  cases hc : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
  | none => rw [(withAddrRangeU64_eq_check ..).1 hc] at h; cases h; exact ⟨rfl, rfl⟩
  | some a => rw [(withAddrRangeU64_eq_check ..).2 a hc] at h; exact hk a hc h
@[inline] def memConstFixupOkU (fix? : @& Option (Slot × UInt64)) (hiSz : USize) : Bool :=
  match fix? with
  | none => true
  | some (sC, _) => memSlotByteOkU hiSz sC.toUSize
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
          have hfitD : dstStart.toNat + nU64.toNat ≤ mem.size := by
            have h0 := checkAddrRangeU64_fit (w := .w1) hmem (hszEq ▸ hdst)
            dsimp only [MemWidth.bytes] at h0; omega
          have hfitS : srcStart.toNat + nU64.toNat * 2 ≤ mem.size := by
            have h0 := checkAddrRangeU64_fit (w := .w1) hmem (hszEq ▸ hsrc)
            dsimp only [MemWidth.bytes] at h0
            rw [(condCopy1S2_shl1_toNat hnw).2.1] at h0; omega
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
    | .memset valSrc =>
      match valSrc with
      | .const c =>
        memFinishHi desc hi (runMemSetU desc.width c dstStart nU64 mem hmem hfitD)
          hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
      | .slot sV =>
        withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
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
          | .const c =>
            memFinishHi desc hi
              (runMemCopyFillU desc.width c dstStart srcStart nU64 mem hmem hfitD hfitS)
              hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
          | .slot sV =>
            withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
              memFinishHi desc hi
                (runMemCopyFillU desc.width v dstStart srcStart nU64 mem hmem hfitD hfitS)
                hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
        else .fallback hi mem
private theorem memFinishHi_ne_fb {P : Prop} {desc : MemKernelDesc} {hi mOut hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {hasDstUpd : Bool} {sO : Slot}
    {hsIdx : Frame.SlotOk hi desc.sIdx} {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {iEnd oEnd : UInt64}
    (h : memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd = .fallback hi' mem') :
    P := by
  unfold memFinishHi at h; cases desc
  rename_i cf _ _ _ _ _; rcases cf with _ | ⟨_, _⟩ <;> cases h

private theorem mem_ite_fb {p : Prop} [Decidable p] {hi0 mem0 hi' mem' : ByteArray}
    {t e : KernelLinOut Unit} (h : (if p then t else e) = .fallback hi' mem')
    (ht : t = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0)
    (he : e = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) : hi' = hi0 ∧ mem' = mem0 := by
  by_cases hp : p; · rw [ite_eq_left hp] at h; exact ht h
  · rw [ite_eq_right hp] at h; exact he h

private theorem execMemKernelCore_fallback_eq {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    {i0 dstBase dstOff dstIdx0 : UInt64} {hasDstUpd : Bool} {sO : Slot}
    {hsIdx : Frame.SlotOk hi desc.sIdx} {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {nU64 iEnd oEnd : UInt64}
    (h : execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO hsIdx hsO
        hfix nU64 iEnd oEnd = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execMemKernelCore at h
  by_cases hsc : desc.isIndScatter4 = true
  · rw [ite_eq_left hsc] at h
    cases hop : desc.op with
    | memset _ | copyFill _ _ => rw [hop] at h; cases h; exact ⟨rfl, rfl⟩
    | memcpy src =>
      rw [hop] at h; dsimp (config := { zeta := false }) only at h
      refine withMemSlotHi_fallback h fun _ _ h2 =>
        withAddrRangeU64_fallback h2 fun _ _ h3 => ?_
      exact mem_ite_fb h3 (fun h => memFinishHi_ne_fb h) (fun h => by cases h; exact ⟨rfl, rfl⟩)
  · rw [ite_eq_right hsc] at h
    by_cases hcc : desc.isCondCopy1Stride2 = true
    · rw [ite_eq_left hcc] at h
      cases hop : desc.op with
      | memset _ | copyFill _ _ => rw [hop] at h; cases h; exact ⟨rfl, rfl⟩
      | memcpy src =>
        rw [hop] at h; dsimp (config := { zeta := false }) only at h
        by_cases hnw : checkCondCopy1S2NoWrap i0 nU64 = true
        · rw [dite_eq_left hnw] at h
          refine withMemSlotHi_fallback h fun _ _ h2 =>
            withAddrRangeU64_fallback h2 fun _ _ h3 =>
              withAddrRangeU64_fallback h3 fun _ _ h4 => memFinishHi_ne_fb h4
        · rw [dite_eq_right hnw] at h; cases h; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hcc] at h
      by_cases hsub : (desc.dstIdxSub1 && dstIdx0 == 0) = true
      · rw [ite_eq_left hsub] at h; cases h; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hsub] at h
        refine withAddrRangeU64_fallback h fun _ _ h1 => ?_
        cases hop : desc.op with
        | memset valSrc =>
          rw [hop] at h1; cases valSrc with
          | const _ => exact memFinishHi_ne_fb h1
          | slot _ => exact withMemSlotHi_fallback h1 fun _ _ hv => memFinishHi_ne_fb hv
        | memcpy _ =>
          rw [hop] at h1
          exact withMemSlotHi_fallback h1 fun _ _ h2 =>
            withMemOptSlotHi_fallback h2 fun _ h3 =>
              withAddrRangeU64_fallback h3 fun _ _ h4 => memFinishHi_ne_fb h4
        | copyFill _ valSrc =>
          rw [hop] at h1
          refine withMemSlotHi_fallback h1 fun _ _ h2 =>
            withMemOptSlotHi_fallback h2 fun _ h3 =>
              withAddrRangeU64_fallback h3 fun _ _ h4 => ?_
          refine mem_ite_fb h4 (fun h4 => ?_) (fun h4 => by cases h4; exact ⟨rfl, rfl⟩)
          cases valSrc with
          | const _ => exact memFinishHi_ne_fb h4
          | slot _ => exact withMemSlotHi_fallback h4 fun _ _ hv => memFinishHi_ne_fb hv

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
    {hhi : hi.size < USize.size}
    (h : execMemKernelHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execMemKernelHi at h
  by_cases hmem : mem.size < USize.size
  · simp only [hmem, ↓reduceDIte] at h
    refine withMemSlotHi_fallback h fun i0 hsIdx h1 => ?_
    by_cases hfix : memConstFixupOkU desc.constFixup? hi.usize = true
    · simp only [hfix, ↓reduceDIte] at h1
      have hAfter : ∀ limVal,
          (withMemSlotHi hi hhi desc.dst.sBase (fun _ => KernelLinOut.fallback hi mem)
            fun dstBase _ =>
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
                  else .fallback hi mem) = .fallback hi' mem' → hi' = hi ∧ mem' = mem := by
        intro limVal ha
        refine withMemSlotHi_fallback ha fun _ _ h2 =>
          withMemOptSlotHi_fallback h2 fun _ h3 =>
            withTripCount_fallback h3 fun nU64 iEnd h4 => ?_
        split at h4; · cases h4
        cases hsd : desc.sDstIdx? with
        | none => rw [hsd] at h4; exact execMemKernelCore_fallback_eq h4
        | some sO =>
          rw [hsd] at h4
          refine withMemSlotHi_fallback h4 fun _ _ h5 => ?_
          split at h5
          · exact execMemKernelCore_fallback_eq h5
          · cases h5; exact ⟨rfl, rfl⟩
      cases hl : desc.lim with
      | imm v => rw [hl] at h1; exact hAfter v h1
      | slot sL => rw [hl] at h1; exact withMemSlotHi_fallback h1 fun v _ hv => hAfter v hv
    · simp only [hfix, Bool.false_eq_true, ↓reduceDIte] at h1; cases h1; exact ⟨rfl, rfl⟩
  · simp only [hmem, ↓reduceDIte] at h; cases h; exact ⟨rfl, rfl⟩

/-- Dependent CPS eliminator over `KernelLinOut Unit` (proof-only helper). -/
def memLinOutDispatch {α : Type} (o : KernelLinOut Unit)
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) : α :=
  @KernelLinOut.casesOn Unit (fun x => o = x → α) o
    (fun u hi' mem' h => by cases u; exact kOk hi' mem' h)
    (fun hi' mem' h => kFail hi' mem' h) rfl
private theorem memLinOutDispatch_ok {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .ok () hi' mem') :
    kOk hi' mem' h = memLinOutDispatch o kOk kFail := by
  subst h; rfl
private theorem memLinOutDispatch_fallback {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .fallback hi' mem') :
    kFail hi' mem' h = memLinOutDispatch o kOk kFail := by
  subst h; rfl
private theorem withMemSlotHi_true {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {f : Unit → α} {g : UInt64 → Frame.SlotOk hi s → α}
    (h : memSlotByteOkU hi.usize s.toUSize = true) :
    withMemSlotHi hi hhi s f g =
      g (Frame.get hi s ((memSlotByteOkU_iff hhi).mp h) hhi) ((memSlotByteOkU_iff hhi).mp h) := by
  unfold withMemSlotHi
  split
  · rfl
  · next h' => rw [h] at h'; cases h'
private theorem withMemSlotHi_false {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {f : Unit → α} {g : UInt64 → Frame.SlotOk hi s → α}
    (h : memSlotByteOkU hi.usize s.toUSize = false) :
    withMemSlotHi hi hhi s f g = f () := by
  unfold withMemSlotHi
  split
  · next h' => rw [h] at h'; cases h'
  · rfl
@[always_inline] private def withMemSlotHiD {α : Type} (hi : @& ByteArray)
    (hhi : hi.size < USize.size)
    (s : Slot) (onFail : (memSlotByteOkU hi.usize s.toUSize = false) → α)
    (k : (v : UInt64) → (hs : Frame.SlotOk hi s) →
      memSlotByteOkU hi.usize s.toUSize = true → v = Frame.get hi s hs hhi → α) : α :=
  match h : memSlotByteOkU hi.usize s.toUSize with
  | true =>
    let hs : Frame.SlotOk hi s := (memSlotByteOkU_iff hhi).mp h
    k (Frame.get hi s hs hhi) hs h rfl
  | false => onFail h
@[always_inline] private def withMemOptSlotHiD {α : Type} (hi : @& ByteArray)
    (hhi : hi.size < USize.size)
    (s? : Option Slot)
    (onFail : (∀ {β : Type} (f : Unit → β) (g : UInt64 → β),
      withMemOptSlotHi hi hhi s? f g = f ()) → α)
    (k : (v : UInt64) →
      (∀ {β : Type} (f : Unit → β) (g : UInt64 → β),
        withMemOptSlotHi hi hhi s? f g = g v) → α) : α :=
  match hs? : s? with
  | none => k 0 (fun _ _ => rfl)
  | some s =>
    withMemSlotHiD hi hhi s
      (fun h => onFail (fun _ _ => by unfold withMemOptSlotHi; exact withMemSlotHi_false h))
      (fun v hs h hv =>
        k v (fun _ _ => by unfold withMemOptSlotHi; dsimp only; rw [withMemSlotHi_true h, ← hv]))
@[always_inline] def withTripCountAfterD {α : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool)
    (onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α)
    (k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α)
    (effLim : UInt64)
    (heff : computeTripCount? i0 limVal inclusive idx32 isRotated =
      if isRotated then
        if (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
          if i0 + 1 < effLim then some (effLim - i0, effLim) else some (1, i0 + 1)
        else none
      else if i0 < effLim then some (effLim - i0, effLim) else some (0, i0)) : α :=
  match hrot : isRotated with
  | true =>
    if hc : (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
      let i1 := i0 + 1
      if hlt : i1 < effLim then
        k (effLim - i0) effLim (heff.trans (by simp [hc, i1, hlt]))
      else
        k 1 i1 (heff.trans (by simp [hc, i1, hlt]))
    else onFail (heff.trans (by simp [hc]))
  | false =>
    if hlt : i0 < effLim then
      k (effLim - i0) effLim (heff.trans (by simp [hlt]))
    else
      k 0 i0 (heff.trans (by simp [hlt]))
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
    let baseDisp := base + disp
    let rem := sz - baseDisp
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
            (fun hbd hsh => checkAddrRangeU64_of_hasOff rfl h1 h2 h3 hbd hsh)
            (fun hbad => by
              unfold checkAddrRangeU64; dsimp only
              rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; dsimp only
              by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
              · have hnsh : ¬ eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64) :=
                  fun hs => hbad ⟨hbd, hs⟩
                rw [ite_eq_left hbd, ite_eq_right hnsh]
              · rw [ite_eq_right hbd])
        else onFail (by
          unfold checkAddrRangeU64; dsimp only
          rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3])
      else onFail (by
        unfold checkAddrRangeU64; dsimp only
        rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_right h2])
    else onFail (by
      unfold checkAddrRangeU64; dsimp only; rw [ite_eq_left rfl, ite_eq_right h1])
  | false =>
    if h1 : nU64 ≤ 0xffffffffffffffff - idx0 then
      withAddrRangeAfterD sz w idx0 nU64 base off disp false off32 onFail k idx0 (idx0 + nU64)
        (fun hbd hsh => checkAddrRangeU64_of_noOff rfl h1 hbd hsh)
        (fun hbad => by
          unfold checkAddrRangeU64; dsimp only
          rw [ite_eq_right Bool.false_ne_true, ite_eq_left h1]; dsimp only
          by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
          · have hnsh : ¬ idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64) :=
              fun hs => hbad ⟨hbd, hs⟩
            rw [ite_eq_left hbd, ite_eq_right hnsh]
          · rw [ite_eq_right hbd])
    else onFail (by
      unfold checkAddrRangeU64; dsimp only
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right h1])
end

@[inline] private def execMemKernelCoreCPS {α : Type} (desc : @& MemKernelDesc)
    (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (i0 dstBase dstOff dstIdx0 : UInt64) (hasDstUpd : Bool) (sO : Slot)
    (hsIdx : Frame.SlotOk hi desc.sIdx) (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
    (nU64 iEnd oEnd : UInt64)
    (hInv : execMemKernelHi desc hi mem hhi =
      execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO
        hsIdx hsO hfix nU64 iEnd oEnd)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α) :
    α :=
  let sz : UInt64 := mem.usize.toUInt64
  have hszEq : sz = mem.size.toUInt64 := mem_usize_toUInt64 hmem
  let finishMemCPS (mOut : ByteArray)
      (hfm : execMemKernelHi desc hi mem hhi =
        memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd) : α :=
    let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
    let hi2 := if hd : hasDstUpd = true then
      have hsO1 : Frame.SlotOk hi1 sO := by unfold Frame.SlotOk; rw [hsz1]; exact hsO hd
      Frame.set hi1 sO oEnd hsO1 (by rw [hsz1]; exact hhi)
    else hi1
    have hsz2 : hi2.size = hi.size := by dsimp only [hi2]; split <;> simp [Frame.set_size, hsz1]
    match hcf : desc.constFixup? with
    | none =>
      kOk hi2 mOut (hfm.trans (by unfold memFinishHi; dsimp only [hi1, hi2]; split <;> simp_all))
    | some (sC, cVal) =>
      have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
      have hsC0 : sC.toNat * 8 + 7 < hi.size :=
        (memSlotByteOkU_iff hhi).mp (by unfold memConstFixupOkU at hfix; rwa [hcf] at hfix)
      have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hsz2]; exact hsC0
      kOk (Frame.set hi2 sC cVal hsC hhi2) mOut
        (hfm.trans (by unfold memFinishHi; dsimp only [hi1, hi2]; split <;> simp_all))
  if hsc : desc.isIndScatter4 then
    match hop : desc.op with
    | .memset _ | .copyFill _ _ =>
      kFail hi mem (hInv.trans (by unfold execMemKernelCore; simp [hsc, hop]))
    | .memcpy src =>
      withMemSlotHiD hi hhi src.sBase
        (fun hF => kFail hi mem (hInv.trans (by
          unfold execMemKernelCore; dsimp only; rw [ite_eq_left hsc]
          simp only [hop]; exact withMemSlotHi_false hF)))
        fun srcBase _ hT1 hv1 =>
      withAddrRangeU64D sz .w4 i0 nU64 srcBase 0 0 false false
        (fun hN => kFail hi mem (hInv.trans (by
          unfold execMemKernelCore; dsimp only; rw [ite_eq_left hsc]
          simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1]
          exact (withAddrRangeU64_eq_check sz .w4 i0 nU64 srcBase 0 0 false false _ _).1 hN)))
        fun srcStart hsrc =>
          have hfitS : srcStart.toNat + nU64.toNat * 4 ≤ mem.size :=
            checkAddrRangeU64_fit (w := .w4) hmem (hszEq ▸ hsrc)
          have hInvSc : execMemKernelHi desc hi mem hhi =
              (if checkMemIndScatter4U sz dstBase srcStart nU64 mem hmem hfitS then
                 let val := if desc.dst.sOff?.isSome then dstOff else src.disp
                 memFinishHi desc hi
                   (runMemIndScatter4U sz dstBase val srcStart nU64 mem hmem hszEq hfitS)
                   hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
               else .fallback hi mem) :=
            hInv.trans (by
              unfold execMemKernelCore; dsimp only; rw [ite_eq_left hsc]
              simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1]
              exact (withAddrRangeU64_eq_check sz .w4 i0 nU64 srcBase 0 0 false false _ _).2
                srcStart hsrc)
          if hck : checkMemIndScatter4U sz dstBase srcStart nU64 mem hmem hfitS then
            let val := if desc.dst.sOff?.isSome then dstOff else src.disp
            finishMemCPS (runMemIndScatter4U sz dstBase val srcStart nU64 mem hmem hszEq hfitS)
              (hInvSc.trans (ite_eq_left hck))
          else
            kFail hi mem (hInvSc.trans (ite_eq_right hck))
  else if hcc : desc.isCondCopy1Stride2 then
    match hop : desc.op with
    | .memset _ | .copyFill _ _ =>
      kFail hi mem (hInv.trans (by unfold execMemKernelCore; simp [hsc, hcc, hop]))
    | .memcpy src =>
      if hnw : checkCondCopy1S2NoWrap i0 nU64 then
        withMemSlotHiD hi hhi src.sBase
          (fun hF => kFail hi mem (hInv.trans (by
            unfold execMemKernelCore; dsimp only; rw [ite_eq_right hsc, ite_eq_left hcc]
            simp only [hop]; rw [dite_eq_left hnw]; exact withMemSlotHi_false hF)))
          fun srcBase _ hT1 hv1 =>
        withAddrRangeU64D sz .w1 i0 nU64 dstBase 0 0 false false
          (fun hN => kFail hi mem (hInv.trans (by
            unfold execMemKernelCore; dsimp only; rw [ite_eq_right hsc, ite_eq_left hcc]
            simp only [hop]; rw [dite_eq_left hnw, withMemSlotHi_true hT1, ← hv1]
            exact (withAddrRangeU64_eq_check sz .w1 i0 nU64 dstBase 0 0 false false _ _).1 hN)))
          fun dstStart hdst =>
        withAddrRangeU64D sz .w1 (i0 <<< 1) (nU64 <<< 1) srcBase 0 0 false false
          (fun hN => kFail hi mem (hInv.trans (by
            unfold execMemKernelCore; dsimp only; rw [ite_eq_right hsc, ite_eq_left hcc]
            simp only [hop]; rw [dite_eq_left hnw, withMemSlotHi_true hT1, ← hv1]
            rw [(withAddrRangeU64_eq_check sz .w1 i0 nU64 dstBase 0 0 false false _ _).2
              dstStart hdst]
            exact (withAddrRangeU64_eq_check sz .w1 (i0 <<< 1) (nU64 <<< 1) srcBase 0 0
              false false _ _).1 hN)))
          fun srcStart hsrc =>
            have hfitD : dstStart.toNat + nU64.toNat ≤ mem.size := by
              have h0 := checkAddrRangeU64_fit (w := .w1) hmem (hszEq ▸ hdst)
              dsimp only [MemWidth.bytes] at h0; omega
            have hfitS : srcStart.toNat + nU64.toNat * 2 ≤ mem.size := by
              have h0 := checkAddrRangeU64_fit (w := .w1) hmem (hszEq ▸ hsrc)
              dsimp only [MemWidth.bytes] at h0
              rw [(condCopy1S2_shl1_toNat hnw).2.1] at h0; omega
            finishMemCPS (runMemCondCopy1S2U dstStart srcStart nU64 mem hmem hfitD hfitS)
              (hInv.trans (by
                unfold execMemKernelCore; dsimp only; rw [ite_eq_right hsc, ite_eq_left hcc]
                simp only [hop]; rw [dite_eq_left hnw, withMemSlotHi_true hT1, ← hv1]
                rw [(withAddrRangeU64_eq_check sz .w1 i0 nU64 dstBase 0 0 false false _ _).2
                  dstStart hdst]
                exact (withAddrRangeU64_eq_check sz .w1 (i0 <<< 1) (nU64 <<< 1) srcBase 0 0
                  false false _ _).2 srcStart hsrc))
      else
        kFail hi mem (hInv.trans (by
          unfold execMemKernelCore; dsimp only; rw [ite_eq_right hsc, ite_eq_left hcc]
          simp only [hop]; exact dite_eq_right hnw))
  else if hsub : desc.dstIdxSub1 && dstIdx0 == 0 then
    kFail hi mem (hInv.trans (by unfold execMemKernelCore; simp [hsc, hcc, hsub]))
  else
  let dstEff := if desc.dstIdxSub1 then dstIdx0 - 1 else dstIdx0
  withAddrRangeU64D sz desc.width dstEff nU64 dstBase dstOff
      desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32
      (fun hN => kFail hi mem (hInv.trans (by
        unfold execMemKernelCore; dsimp only
        rw [ite_eq_right hsc, ite_eq_right hcc, ite_eq_right hsub]
        exact (withAddrRangeU64_eq_check sz desc.width dstEff nU64 dstBase dstOff
          desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 _ _).1 hN)))
      fun dstStart hdst =>
    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
      checkAddrRangeU64_fit hmem (hszEq ▸ hdst)
    have hInvDst : execMemKernelHi desc hi mem hhi =
        (match desc.op with
         | .memset valSrc =>
           match valSrc with
           | .const c =>
             memFinishHi desc hi (runMemSetU desc.width c dstStart nU64 mem hmem hfitD)
               hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
           | .slot sV =>
             withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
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
               | .const c =>
                 memFinishHi desc hi
                   (runMemCopyFillU desc.width c dstStart srcStart nU64 mem hmem hfitD hfitS)
                   hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
               | .slot sV =>
                 withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
                   memFinishHi desc hi
                     (runMemCopyFillU desc.width v dstStart srcStart nU64 mem hmem hfitD hfitS)
                     hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd
             else .fallback hi mem) :=
      hInv.trans (by
        unfold execMemKernelCore; dsimp only
        rw [ite_eq_right hsc, ite_eq_right hcc, ite_eq_right hsub]
        exact (withAddrRangeU64_eq_check sz desc.width dstEff nU64 dstBase dstOff
          desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 _ _).2 dstStart hdst)
    match hop : desc.op with
    | .memset valSrc =>
      match valSrc with
      | .const c =>
        finishMemCPS (runMemSetU desc.width c dstStart nU64 mem hmem hfitD)
          (hInvDst.trans (by simp [hop]))
      | .slot sV =>
        withMemSlotHiD hi hhi sV
          (fun hF => kFail hi mem (hInvDst.trans (by
            simp only [hop]; exact withMemSlotHi_false hF)))
          fun v _ hT hv =>
            finishMemCPS (runMemSetU desc.width v dstStart nU64 mem hmem hfitD)
              (hInvDst.trans (by simp only [hop]; rw [withMemSlotHi_true hT, ← hv]))
    | .memcpy src =>
      withMemSlotHiD hi hhi src.sBase
        (fun hF => kFail hi mem (hInvDst.trans (by simp only [hop]; exact withMemSlotHi_false hF)))
        fun srcBase _ hT1 hv1 =>
      withMemOptSlotHiD hi hhi src.sOff?
        (fun hF => kFail hi mem (hInvDst.trans (by
          simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1]; exact hF _ _)))
        fun srcOff hT2 =>
      withAddrRangeU64D sz desc.width i0 nU64 srcBase srcOff
          src.disp src.sOff?.isSome src.off32
          (fun hN => kFail hi mem (hInvDst.trans (by
            simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2]
            exact (withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
              src.disp src.sOff?.isSome src.off32 _ _).1 hN)))
          fun srcStart hsrc =>
        have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
          checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
        finishMemCPS (runMemCpyU desc.width dstStart srcStart nU64 mem hmem hfitD hfitS)
          (hInvDst.trans (by
            simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2]
            exact (withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
              src.disp src.sOff?.isSome src.off32 _ _).2 srcStart hsrc))
    | .copyFill src valSrc =>
      withMemSlotHiD hi hhi src.sBase
        (fun hF => kFail hi mem (hInvDst.trans (by simp only [hop]; exact withMemSlotHi_false hF)))
        fun srcBase _ hT1 hv1 =>
      withMemOptSlotHiD hi hhi src.sOff?
        (fun hF => kFail hi mem (hInvDst.trans (by
          simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1]; exact hF _ _)))
        fun srcOff hT2 =>
      withAddrRangeU64D sz desc.width i0 nU64 srcBase srcOff
          src.disp src.sOff?.isSome src.off32
          (fun hN => kFail hi mem (hInvDst.trans (by
            simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2]
            exact (withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
              src.disp src.sOff?.isSome src.off32 _ _).1 hN)))
          fun srcStart hsrc =>
        have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
          checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
        if hdisj : checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) then
          match valSrc with
          | .const c =>
            finishMemCPS (runMemCopyFillU desc.width c dstStart srcStart nU64 mem hmem hfitD hfitS)
              (hInvDst.trans (by
                simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2,
                  (withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.sOff?.isSome src.off32 _ _).2 srcStart hsrc,
                  ite_eq_left hdisj]))
          | .slot sV =>
            withMemSlotHiD hi hhi sV
              (fun hF => kFail hi mem (hInvDst.trans (by
                simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2,
                  (withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.sOff?.isSome src.off32 _ _).2 srcStart hsrc,
                  ite_eq_left hdisj]; exact withMemSlotHi_false hF)))
              fun v _ hTV hvV =>
                finishMemCPS
                  (runMemCopyFillU desc.width v dstStart srcStart nU64 mem hmem hfitD hfitS)
                  (hInvDst.trans (by
                    simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2,
                      (withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
                        src.disp src.sOff?.isSome src.off32 _ _).2 srcStart hsrc,
                      ite_eq_left hdisj, withMemSlotHi_true hTV, ← hvV]))
        else
          kFail hi mem (hInvDst.trans (by
            simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2,
              (withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
                src.disp src.sOff?.isSome src.off32 _ _).2 srcStart hsrc,
              ite_eq_right hdisj]))

public section

/-- Zero-allocation CPS flat-`ByteArray` executor for `MemKernelDesc`: identical semantics to
`execMemKernelHi` with `0` `KernelLinOut` heap allocations and direct register continuations. -/
@[inline] def execMemKernelHiCPS {α : Type} (desc : @& MemKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hmem : mem.size < USize.size then
    withMemSlotHiD hi hhi desc.sIdx
      (fun hF => kFail hi mem (by
        unfold execMemKernelHi; simp only [hmem, ↓reduceDIte]; exact withMemSlotHi_false hF))
      fun i0 hsIdx hTIdx hvIdx =>
    if hfix : memConstFixupOkU desc.constFixup? hi.usize then
      let afterLim (limVal : UInt64)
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
                  else .fallback hi mem) : α :=
        withMemSlotHiD hi hhi desc.dst.sBase
          (fun hF => kFail hi mem (hLim.trans (withMemSlotHi_false hF)))
          fun dstBase _ hTB hvB =>
        withMemOptSlotHiD hi hhi desc.dst.sOff?
          (fun hF => kFail hi mem (hLim.trans (by
            rw [withMemSlotHi_true hTB, ← hvB]; exact hF _ _)))
          fun dstOff hTO =>
        withTripCountD i0 limVal desc.inclusive desc.idx32 desc.isRotated
          (fun hN => kFail hi mem (hLim.trans (by
            rw [withMemSlotHi_true hTB, ← hvB, hTO, withTripCount_eq, hN])))
          fun nU64 iEnd hT =>
        have hTrip : execMemKernelHi desc hi mem hhi =
            (if nU64 == 0 then .ok () hi mem
             else match desc.sDstIdx? with
               | none =>
                 execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff i0 false 0
                   hsIdx (fun h => Bool.noConfusion h) hfix nU64 iEnd 0
               | some sO =>
                 withMemSlotHi hi hhi sO (fun _ => .fallback hi mem) fun o0 hso =>
                   if checkDstIdxWrap o0 nU64 desc.idx32 then
                     execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff o0 true sO
                       hsIdx (fun _ => hso) hfix nU64 iEnd (o0 + nU64)
                   else .fallback hi mem) :=
          hLim.trans (by
            rw [withMemSlotHi_true hTB, ← hvB, hTO, withTripCount_eq, hT])
        if hz : nU64 == 0 then
          kOk hi mem (hTrip.trans (ite_eq_left hz))
        else
          match hsd : desc.sDstIdx? with
          | none =>
            execMemKernelCoreCPS desc hi mem hhi hmem i0 dstBase dstOff i0 false 0
              hsIdx (fun h => Bool.noConfusion h) hfix nU64 iEnd 0
              (hTrip.trans (by rw [ite_eq_right hz, hsd])) kOk kFail
          | some sO =>
            withMemSlotHiD hi hhi sO
              (fun hF => kFail hi mem (hTrip.trans (by
                rw [ite_eq_right hz, hsd]; exact withMemSlotHi_false hF)))
              fun o0 hso hTS hvS =>
                if hwr : checkDstIdxWrap o0 nU64 desc.idx32 then
                  execMemKernelCoreCPS desc hi mem hhi hmem i0 dstBase dstOff o0 true sO
                    hsIdx (fun _ => hso) hfix nU64 iEnd (o0 + nU64)
                    (hTrip.trans (by
                      rw [ite_eq_right hz, hsd]; dsimp only
                      rw [withMemSlotHi_true hTS, ← hvS]; exact ite_eq_left hwr))
                    kOk kFail
                else kFail hi mem (hTrip.trans (by
                  rw [ite_eq_right hz, hsd]; dsimp only
                  rw [withMemSlotHi_true hTS, ← hvS]; exact ite_eq_right hwr))
      match hl : desc.lim with
      | .imm v =>
        afterLim v (by
          unfold execMemKernelHi; simp only [hmem, ↓reduceDIte]
          rw [withMemSlotHi_true hTIdx, ← hvIdx]; simp only [hfix, ↓reduceDIte, hl])
      | .slot sL =>
        withMemSlotHiD hi hhi sL
          (fun hF => kFail hi mem (by
            unfold execMemKernelHi; simp only [hmem, ↓reduceDIte]
            rw [withMemSlotHi_true hTIdx, ← hvIdx]; simp only [hfix, ↓reduceDIte, hl]
            exact withMemSlotHi_false hF))
          fun v _ hTL hvL =>
            afterLim v (by
              unfold execMemKernelHi; simp only [hmem, ↓reduceDIte]
              rw [withMemSlotHi_true hTIdx, ← hvIdx]; simp only [hfix, ↓reduceDIte, hl]
              rw [withMemSlotHi_true hTL, ← hvL])
    else kFail hi mem (by
      unfold execMemKernelHi; simp only [hmem, ↓reduceDIte]
      rw [withMemSlotHi_true hTIdx]; exact dite_eq_right_of_eq_false (eq_false hfix))
  else kFail hi mem (by unfold execMemKernelHi; exact dite_eq_right_of_eq_false (eq_false hmem))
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
    {effLim : UInt64} {heff}
    (hF : ∀ h, onFail h = x) (hT : ∀ n i h, k n i h = x) :
    withTripCountAfterD i0 limVal inclusive idx32 isRotated onFail k effLim heff = x := by
  unfold withTripCountAfterD; split
  · cases idx32 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; split)
    · split <;> exact hT _ _ _
    · exact hF _
    · split <;> exact hT _ _ _
    · exact hF _
  · split <;> exact hT _ _ _
private theorem withTripCountD_eq {α : Type} {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {x : α}
    {onFail : computeTripCount? i0 limVal inclusive idx32 isRotated = none → α}
    {k : (nU64 iEnd : UInt64) →
      computeTripCount? i0 limVal inclusive idx32 isRotated = some (nU64, iEnd) → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ n i h, k n i h = x) :
    withTripCountD i0 limVal inclusive idx32 isRotated onFail k = x := by
  unfold withTripCountD
  split
  · split; exact withTripCountAfterD_eq hF hT; exact hF _
  · split; exact withTripCountAfterD_eq hF hT; exact hF _
  · split; exact withTripCountAfterD_eq hF hT; exact hF _
  · exact withTripCountAfterD_eq hF hT
private theorem withAddrRangeAfterD_eq {α : Type} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {x : α}
    {onFail : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none → α}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a → α}
    {e0 eEnd : UInt64} {he} {heN}
    (hF : ∀ h, onFail h = x) (hT : ∀ a h, k a h = x) :
    withAddrRangeAfterD sz w idx0 nU64 base off disp hasOff off32 onFail k e0 eEnd he heN = x := by
  unfold withAddrRangeAfterD
  split
  · dsimp only; split; exact hT _ _; exact hF _
  · exact hF _
private theorem withAddrRangeU64D_eq {α : Type} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {x : α}
    {onFail : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none → α}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ a h, k a h = x) :
    withAddrRangeU64D sz w idx0 nU64 base off disp hasOff off32 onFail k = x := by
  unfold withAddrRangeU64D
  split
  · split
    · extract_lets; split
      · split; exact withAddrRangeAfterD_eq hF hT; exact hF _
      · exact hF _
    · exact hF _
  · split; exact withAddrRangeAfterD_eq hF hT; exact hF _
public theorem execMemKernelHiCPS_eq {α : Type} (desc : MemKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execMemKernelHi desc hi mem hhi = .fallback hi' mem' → α) :
    execMemKernelHiCPS desc hi mem hhi kOk kFail =
      memLinOutDispatch (execMemKernelHi desc hi mem hhi) kOk kFail := by
  have hOk := fun {hi' mem'} h => memLinOutDispatch_ok kOk kFail (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h => memLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  have hCore : ∀ (hmem : mem.size < USize.size) (i0 dstBase dstOff dstIdx0 : UInt64)
      (hasDstUpd : Bool) (sO : Slot) (hsIdx : Frame.SlotOk hi desc.sIdx)
      (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
      (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
      (nU64 iEnd oEnd : UInt64)
      (hInv : execMemKernelHi desc hi mem hhi =
        execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO
          hsIdx hsO hfix nU64 iEnd oEnd),
      execMemKernelCoreCPS desc hi mem hhi hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO
        hsIdx hsO hfix nU64 iEnd oEnd hInv kOk kFail =
        memLinOutDispatch (execMemKernelHi desc hi mem hhi) kOk kFail := by
    intro hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO hsIdx hsO hfix nU64 iEnd oEnd hInv
    unfold execMemKernelCoreCPS; dsimp only; split
    · split; (· exact hFl _); (· exact hFl _)
      refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
        withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ => ?_
      split; (· split <;> exact hOk _); (· exact hFl _)
    · split
      · split; (· exact hFl _); (· exact hFl _)
        split; rotate_left; · exact hFl _
        refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
          withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ =>
          withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ => ?_
        split <;> exact hOk _
      · split
        · exact hFl _
        · refine withAddrRangeU64D_eq (fun _ => hFl _) fun dstStart hdst => ?_
          split
          · split
            · split <;> exact hOk _
            · refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => ?_; split <;> exact hOk _
          · refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
              withMemOptSlotHiD_eq (fun _ => hFl _) fun _ _ =>
              withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ => ?_
            split <;> exact hOk _
          · refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
              withMemOptSlotHiD_eq (fun _ => hFl _) fun _ _ =>
              withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ => ?_
            split
            · split
              · split <;> exact hOk _
              · refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => ?_; split <;> exact hOk _
            · exact hFl _
  unfold execMemKernelHiCPS; split
  · refine withMemSlotHiD_eq (fun _ => hFl _) fun i0 hsIdx hTIdx hvIdx => ?_
    split
    · dsimp only; split
      · exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
          withMemOptSlotHiD_eq (fun _ => hFl _) fun _ _ =>
          withTripCountD_eq (fun _ => hFl _) fun _ _ _ => by
            split
            · exact hOk _
            · split
              · exact hCore ..
              · refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => ?_
                split
                · exact hCore ..
                · exact hFl _
      · exact withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
          withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ =>
          withMemOptSlotHiD_eq (fun _ => hFl _) fun _ _ =>
          withTripCountD_eq (fun _ => hFl _) fun _ _ _ => by
            split
            · exact hOk _
            · split
              · exact hCore ..
              · refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => ?_
                split
                · exact hCore ..
                · exact hFl _
    · exact hFl _
  · exact hFl _

end

public section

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
          else
            let r1 := indSetSz hiSz hlim hi hhiSz sIdx i1 hsIdx
            (indSetSz hiSz hlim r1.1 r1.2 sAcc acc1 hsAcc).1
        else hi
      else hi
    else
      if hnw : i < 0xffffffffffffffff then
        let i1 := i + 1
        if i1 < lim then
          indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
            mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i1 acc
        else
          let r1 := indSetSz hiSz hlim hi hhiSz sIdx i1 hsIdx
          (indSetSz hiSz hlim r1.1 r1.2 sAcc acc hsAcc).1
      else hi
  else hi
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec hnw (by assumption)
public theorem indU32U32CountHiFast_size (sIdx sAcc : Slot)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i acc : UInt64) :
    (indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
      mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc).size = hiSz := by
  rw [indU32U32CountHiFast]; dsimp only
  split
  · split
    · split
      · split
        · split
          · exact indU32U32CountHiFast_size sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim
              sz mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz (i + 1) _
          · exact (indSetSz hiSz hlim _ _ sAcc _ hsAcc).2
        · exact hhiSz
      · exact hhiSz
    · split
      · split
        · exact indU32U32CountHiFast_size sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim
            sz mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz (i + 1) acc
        · exact (indSetSz hiSz hlim _ _ sAcc _ hsAcc).2
      · exact hhiSz
  · exact hhiSz
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec (by assumption) (by assumption)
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
  have hgetIdx : ∀ (v1 v2 : UInt64),
      let r1 := indSetSz hiSz hlim hi hhiSz sIdx v1 hsIdx
      let r2 := indSetSz hiSz hlim r1.1 r1.2 sAcc v2 hsAcc
      Frame.get r2.1 sIdx (by unfold Frame.SlotOk; rw [r2.2]; exact hsIdx)
        (by rw [r2.2]; exact hlim) = v1 := fun _ _ => by
    dsimp only; rw [indSetSz_get_other hneS.symm (hs2 := hsIdx), indSetSz_get_self]
  have mkFail : ∀ {hi' : ByteArray} {hsz' : hi'.size = hiSz}, hi' = hi →
      indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i acc = none →
      IndU32U32CountHiSpec sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
        mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0 i acc hi' hsz' := fun heq hN => by
    subst heq; unfold IndU32U32CountHiSpec; simp only [hi0Get, hN]
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩
  have hUnf := indU32U32CountHiFast.eq_1 sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
    mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc
  have mkEnd : ∀ (h1 : indAddr4Ok sz (indU32Addr base1 (off1 + i)) = true)
      (hnw : i < 0xffffffffffffffff) (hlt : ¬ i + 1 < lim) (acc' : UInt64) (hitB : Bool),
      hitB = decide (ld4 mem (indU32Addr base1 (off1 + i)).toUSize
        (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz < bound) →
      indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i acc =
        some (hitB, i + 1, acc') →
      let r1 := indSetSz hiSz hlim hi hhiSz sIdx (i + 1) hsIdx
      let r2 := indSetSz hiSz hlim r1.1 r1.2 sAcc acc' hsAcc
      IndU32U32CountHiSpec sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
        mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0 i acc r2.1 r2.2 :=
    fun h1 hnw _ acc' hitB hhit hcore => by
      have h1' : i.toNat < (0xffffffffffffffff : UInt64).toNat := hnw
      have h2' : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
      have hstep : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have hge0 : i0.toNat ≤ i.toNat := hge
      have hne : i + 1 ≠ i0 := fun heq => by have := congrArg UInt64.toNat heq; omega
      have hsub : i + 1 - 1 = i := UInt64.toNat.inj (by
        rw [UInt64.toNat_sub_of_le (i + 1) 1 (UInt64.le_iff_toNat_le.mpr (by
          change 1 ≤ (i + 1).toNat; omega)), hstep]; change i.toNat + 1 - 1 = i.toNat; omega)
      unfold IndU32U32CountHiSpec; simp only [hgetIdx, hcore]
      refine ⟨fun h => absurd h hne, fun _ => by rw [hsub]; exact h1, fun _ _ => ?_⟩
      simp only [hsub, hhit, and_self]
  by_cases h1 : indAddr4Ok sz (indU32Addr base1 (off1 + i)) = true
  · simp only [dite_eq_left h1] at hUnf
    by_cases hc : ld4 mem (indU32Addr base1 (off1 + i)).toUSize
        (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz < bound
    · simp only [ite_eq_left hc] at hUnf
      by_cases h2 : indAddr4Ok sz (indU32Addr base2 (off2 + ld4 mem
          (indU32Addr base1 (off1 + i)).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz)) = true
      · simp only [dite_eq_left h2] at hUnf
        by_cases hnw : i < 0xffffffffffffffff
        · simp only [dite_eq_left hnw] at hUnf
          have h1' : i.toNat < (0xffffffffffffffff : UInt64).toNat := hnw
          have h2' : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
          have hstep : (i + 1).toNat = i.toNat + 1 := by
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          have hge0 : i0.toNat ≤ i.toNat := hge
          by_cases hlt : i + 1 < lim
          · simp only [ite_eq_left hlt] at hUnf
            let acc1 := if ld4 mem (indU32Addr base2
                (off2 + ld4 mem (indU32Addr base1 (off1 + i)).toUSize
                  (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz)).toUSize
                  (indAddr4Ok_lt hsz (hszEq ▸ h2)) hsz == imm then (acc + 1) &&& maskAcc else acc
            have hrec := indU32U32CountHiFast_spec sIdx sAcc hneS base1 off1 bound base2 off2
              imm maskAcc lim sz mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0 (i + 1) acc1
              hi0Get (UInt64.le_iff_toNat_le.mpr (by omega))
            have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
                i acc = indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
                (i + 1) acc1 := by
              conv => lhs; rw [indU32U32CountCore]
              rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hc, dite_eq_left (hszEq ▸ h2),
                dite_eq_left hnw, dite_eq_left hlt]
            unfold IndU32U32CountHiSpec at hrec ⊢; simp only [hUnf, hcore]; exact hrec
          · simp only [ite_eq_right hlt] at hUnf
            have hm := mkEnd h1 hnw hlt _ true (decide_eq_true hc).symm (by
              rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_left hc,
                dite_eq_left (hszEq ▸ h2), dite_eq_left hnw, dite_eq_right hlt])
            unfold IndU32U32CountHiSpec at hm ⊢; simpa only [hUnf] using hm
        · simp only [dite_eq_right hnw] at hUnf
          exact mkFail hUnf (by rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_left hc,
            dite_eq_left (hszEq ▸ h2), dite_eq_right hnw])
      · simp only [dite_eq_right h2] at hUnf
        exact mkFail hUnf (by rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_left hc,
          dite_eq_right (hszEq ▸ h2)])
    · simp only [ite_eq_right hc] at hUnf
      by_cases hnw : i < 0xffffffffffffffff
      · simp only [dite_eq_left hnw] at hUnf
        have h1' : i.toNat < (0xffffffffffffffff : UInt64).toNat := hnw
        have h2' : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
        have hstep : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        have hge0 : i0.toNat ≤ i.toNat := hge
        by_cases hlt : i + 1 < lim
        · simp only [ite_eq_left hlt] at hUnf
          have hrec := indU32U32CountHiFast_spec sIdx sAcc hneS base1 off1 bound base2 off2
            imm maskAcc lim sz mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0 (i + 1) acc
            hi0Get (UInt64.le_iff_toNat_le.mpr (by omega))
          have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
              i acc = indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
              (i + 1) acc := by
            conv => lhs; rw [indU32U32CountCore]
            rw [dite_eq_left (hszEq ▸ h1), ite_eq_right hc, dite_eq_left hnw, dite_eq_left hlt]
          unfold IndU32U32CountHiSpec at hrec ⊢; simp only [hUnf, hcore]; exact hrec
        · simp only [ite_eq_right hlt] at hUnf
          have hm := mkEnd h1 hnw hlt acc false (decide_eq_false hc).symm (by
            rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_right hc,
              dite_eq_left hnw, dite_eq_right hlt])
          unfold IndU32U32CountHiSpec at hm ⊢; simpa only [hUnf] using hm
      · simp only [dite_eq_right hnw] at hUnf
        exact mkFail hUnf (by rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_right hc,
          dite_eq_right hnw])
  · simp only [dite_eq_right h1] at hUnf
    exact mkFail hUnf (by rw [indU32U32CountCore, dite_eq_right (hszEq ▸ h1)])
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec hnw hlt


/-- Non-CPS zero-allocation specialized Mode D1 (`kitten_propagate`) loop returning the updated
frame `ByteArray` directly (`Frame.get hi' d.sVis == vis0` iff fallback). -/
def indLink32U8D1HiFast (d : @& IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (link tbl sz : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (fuel : UInt32) (w prev vis : UInt64) : ByteArray :=
  if h0 : fuel == 0 then hi
  else
    let wp0 := (w <<< 1) &&& 0xffffffff
    let p0 := link + (wp0 <<< 2)
    if h0a : indAddr4Ok sz p0 then
      let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h0a)) hsz
      let wp1 := (wp0 + 1) &&& 0xffffffff
      let p1 := link + (wp1 <<< 2)
      if h1a : indAddr4Ok sz p1 then
        let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1a)) hsz
        let vis1 := vis + 1
        let bv := wb &&& d.mask
        let pv := tbl + bv
        if h2a : indAddr1Ok sz pv then
          let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
          if bvv == d.imm && nxt != d.sent then
            indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
              hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz
              (fuel - 1) nxt w vis1
          else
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
        else hi
      else hi
    else hi
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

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
  rw [indLink32U8D1HiFast]
  by_cases h0 : (fuel == 0) = true
  · rw [dite_eq_left h0]; exact hhiSz
  · rw [dite_eq_right h0]; dsimp only
    split
    · split
      · split
        · split
          · exact indLink32U8D1HiFast_size d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
              hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz (fuel - 1) _ _ _
          · exact (indSetSz hiSz hlim _ _ sBvv _ hsBvv).2
        · exact hhiSz
      · exact hhiSz
    · exact hhiSz
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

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
  have hUnf := indLink32U8D1HiFast.eq_1 d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
    hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis
  unfold IndLink32U8D1HiSpec; dsimp only
  by_cases h0 : (fuel == 0) = true
  · simp only [dite_eq_left h0] at hUnf
    have hf : fuel.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    simp only [hUnf, hvis0Get, hf]; exact ⟨fun _ => ⟨trivial, rfl⟩, fun h => absurd rfl h⟩
  · simp only [dite_eq_right h0] at hUnf
    have hfEq : fuel.toNat = (fuel - 1).toNat + 1 := ind_u32_sub1_eq h0
    have hvis1Eq : vis + 1 = vis0 + UInt64.ofNat (steps + 1) := by
      rw [hvisEq]; apply UInt64.toNat.inj
      have h1u : (1 : UInt64).toNat = 1 := rfl
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', h1u]
      rw [Nat.mod_eq_of_lt (a := steps) (by omega),
        Nat.mod_eq_of_lt (a := steps + 1) (by omega),
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hvis1Ne : vis + 1 ≠ vis0 := hvis1Eq ▸ ind_vis_add_ne (by omega) (by omega)
    let wp0 := (w <<< 1) &&& 0xffffffff
    let p0 := link + (wp0 <<< 2)
    by_cases h0a : indAddr4Ok sz p0 = true
    · rw [dite_eq_left h0a] at hUnf
      let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h0a)) hsz
      let wp1 := (wp0 + 1) &&& 0xffffffff
      let p1 := link + (wp1 <<< 2)
      by_cases h1a : indAddr4Ok sz p1 = true
      · rw [dite_eq_left h1a] at hUnf
        let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1a)) hsz
        let bv := wb &&& d.mask
        let pv := tbl + bv
        by_cases h2a : indAddr1Ok sz pv = true
        · rw [dite_eq_left h2a] at hUnf
          let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
          have h2a' : indAddr1Ok mem.size.toUInt64 pv = true := by rw [← hszEq]; exact h2a
          by_cases hloop : (bvv == d.imm && nxt != d.sent) = true
          · rw [ite_eq_left hloop] at hUnf
            have hbi : (bvv == d.imm) = true := (Bool.and_eq_true_iff.mp hloop).1
            have hns : ¬ (nxt == d.sent) = true := by
              have hne := (Bool.and_eq_true_iff.mp hloop).2
              simpa [bne_iff_ne, beq_iff_eq] using hne
            have hrec := indLink32U8D1HiFast_spec d sBv sPv sBvv hVisNe link tbl sz mem hsz hszEq
              hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz
              vis0 hvis0Get (fuel - 1) (steps + 1) (by omega) nxt w (vis + 1) hvis1Eq
            have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
                fuel.toNat w prev vis =
                indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
                  (fuel - 1).toNat nxt w (vis + 1) := by
              rw [hfEq]; conv => lhs; unfold indLink32U8Core
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), dite_eq_left h2a',
                ite_eq_left hbi, ite_eq_right hns]
            unfold IndLink32U8D1HiSpec at hrec; simp only [hUnf, hcore]; exact hrec
          · rw [ite_eq_right hloop] at hUnf
            simp only [hUnf, indSetSz_get_self,
              indSetSz_get_other hVisNe.2.2.2.2.2.2.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.2.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.1.symm (hs2 := hsVis)]
            refine ⟨fun h => absurd h hvis1Ne, fun _ => ?_⟩
            by_cases hbi : (bvv == d.imm) = true
            · have hns : (nxt == d.sent) = true := by
                by_cases h : (nxt == d.sent) = true; exact h
                exfalso; apply hloop
                have hbne : (nxt != d.sent) = true := by simpa [bne_iff_ne, beq_iff_eq] using h
                simp [hbi, hbne]
              have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
                  fuel.toNat w prev vis =
                  some ⟨true, w, prev, vis + 1, nxt, wb, p0, p1, bv, pv, bvv⟩ := by
                rw [hfEq]; conv => lhs; unfold indLink32U8Core
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), dite_eq_left h2a',
                  ite_eq_left hbi, ite_eq_left hns]
              rw [hcore]; exact ⟨hbi.symm, rfl⟩
            · have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
                  fuel.toNat w prev vis =
                  some ⟨false, w, prev, vis + 1, nxt, wb, p0, p1, bv, pv, bvv⟩ := by
                rw [hfEq]; conv => lhs; unfold indLink32U8Core
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), dite_eq_left h2a',
                  ite_eq_right hbi]
              rw [hcore]; exact ⟨(Bool.eq_false_iff.mpr hbi).symm, rfl⟩
        · rw [dite_eq_right h2a] at hUnf
          have h2a' : ¬ indAddr1Ok mem.size.toUInt64 pv = true := by rw [← hszEq]; exact h2a
          simp only [hUnf, hvis0Get, show indLink32U8Core false link tbl d.mask d.imm d.sent none
              mem hsz fuel.toNat w prev vis = none from by
            rw [hfEq]; conv => lhs; unfold indLink32U8Core
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), dite_eq_right h2a']]
          exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
      · rw [dite_eq_right h1a] at hUnf
        simp only [hUnf, hvis0Get, show indLink32U8Core false link tbl d.mask d.imm d.sent none
            mem hsz fuel.toNat w prev vis = none from by
          rw [hfEq]; conv => lhs; unfold indLink32U8Core
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_left (hszEq ▸ h0a), dite_eq_right (hszEq ▸ h1a)]]
        exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
    · rw [dite_eq_right h0a] at hUnf
      simp only [hUnf, hvis0Get, show indLink32U8Core false link tbl d.mask d.imm d.sent none
          mem hsz fuel.toNat w prev vis = none from by
        rw [hfEq]; conv => lhs; unfold indLink32U8Core
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [dite_eq_right (hszEq ▸ h0a)]]
      exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

private theorem ind_dite_eq_const {p : Prop} [Decidable p] {α : Type} {x : α}
    {t : p → α} {e : ¬ p → α} (ht : ∀ h, t h = x) (he : ∀ h, e h = x) :
    dite p t e = x := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h

/-- Zero-allocation pure-`USize` CPS executor for Mode C2 (`IndWatchCountDesc`). -/
@[always_inline] def execIndWatchCountHiCPS {α : Type} (d : @& IndWatchCountDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndWatchCountHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndWatchCountHi d hi mem hhi = .fallback hi' mem' → α) : α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sIdx
      (fun h => kFail hi mem (by unfold execIndWatchCountHi; simp only [hsz, h, ↓reduceDIte]))
      fun i0 hsIdx hi0 =>
    withIndSlotU hi hhi d.sLim
      (fun h => kFail hi mem (by
        unfold execIndWatchCountHi; simp only [hsz, hsIdx, h, ↓reduceDIte])) fun lim hsLim hlim =>
    withIndSlotU hi hhi d.sBase
      (fun h => kFail hi mem (by
        unfold execIndWatchCountHi; simp only [hsz, hsIdx, hsLim, h, ↓reduceDIte]))
      fun base hsBase hbase =>
    withIndSlotU hi hhi d.sCnt
      (fun h => kFail hi mem (by
        unfold execIndWatchCountHi; simp only [hsz, hsIdx, hsLim, hsBase, h, ↓reduceDIte]))
      fun cnt0 hsCnt hcnt0 =>
    let szU := mem.usize.toUInt64
    have hszEq : szU = mem.size.toUInt64 := ind_usize_toUInt64 hsz
    if hrg : i0 < lim && base ≤ szU && lim ≤ ((szU - base) >>> 2) then
      have hrg' : (i0 < lim && base ≤ mem.size.toUInt64 &&
          lim ≤ ((mem.size.toUInt64 - base) >>> 2)) = true := hszEq ▸ hrg
      have hfit : base.toNat + lim.toNat * 4 ≤ mem.size :=
        indWatchRange4_fit hsz (by simp only [Bool.and_eq_true] at hrg' ⊢; exact ⟨hrg'.1.2, hrg'.2⟩)
      let hi' := indWatchCountHiFast d.sIdx d.sCnt base d.maskBit d.maskCnt lim mem hsz hfit
        hi hhi hsIdx hsCnt i0 cnt0
      kOk (USize.ofNat d.exitOff) hi' mem ⟨d.exitOff, rfl, by
        unfold execIndWatchCountHi
        simp only [hsz, hsIdx, hsLim, hsBase, hsCnt, ↓reduceDIte, ← hi0, ← hlim, ← hbase, ← hcnt0]
        rw [dite_eq_left hrg']⟩
    else kFail hi mem (by
      have hrgF : ¬ (i0 < lim && base ≤ mem.size.toUInt64 &&
          lim ≤ ((mem.size.toUInt64 - base) >>> 2)) = true := hszEq ▸ hrg
      unfold execIndWatchCountHi
      simp only [hsz, hsIdx, hsLim, hsBase, hsCnt, ↓reduceDIte, ← hi0, ← hlim, ← hbase, ← hcnt0]
      exact dite_eq_right hrgF)
  else kFail hi mem (by unfold execIndWatchCountHi; simp only [hsz, ↓reduceDIte])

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
  exact ind_dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    ind_dite_eq_const (fun _ => hOk _) (fun _ => hFl _)) (fun _ => hFl _)

@[inline] private def indMaxSlot (a b : Slot) : Slot := if a ≤ b then b else a

@[inline] private def indMax10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Slot) : Slot :=
  indMaxSlot (indMaxSlot (indMaxSlot s0 s1) (indMaxSlot s2 s3))
    (indMaxSlot (indMaxSlot s4 s5) (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9)))

private theorem indMaxSlot_le (a b : Slot) :
    a.toNat ≤ (indMaxSlot a b).toNat ∧ b.toNat ≤ (indMaxSlot a b).toNat := by
  unfold indMaxSlot; split
  · rename_i h; exact ⟨h, Nat.le_refl _⟩
  · rename_i h; have : ¬ a.toNat ≤ b.toNat := h; exact ⟨Nat.le_refl _, by omega⟩

private theorem indMaxSlot_or (a b : Slot) :
    (indMaxSlot a b).toNat = a.toNat ∨ (indMaxSlot a b).toNat = b.toNat := by
  unfold indMaxSlot
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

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
  have h345 := indMaxSlot_le (indMaxSlot s4 s5)
    (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9))
  have h45 := indMaxSlot_le (indMaxSlot s6 s7) (indMaxSlot s8 s9)
  have h01 := indMaxSlot_le s0 s1; have h23 := indMaxSlot_le s2 s3
  have h45a := indMaxSlot_le s4 s5; have h67 := indMaxSlot_le s6 s7
  have h89 := indMaxSlot_le s8 s9
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

private theorem indMax10_of_all {hi : ByteArray} {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Slot}
    (h0 : s0.toNat * 8 + 7 < hi.size) (h1 : s1.toNat * 8 + 7 < hi.size)
    (h2 : s2.toNat * 8 + 7 < hi.size) (h3 : s3.toNat * 8 + 7 < hi.size)
    (h4 : s4.toNat * 8 + 7 < hi.size) (h5 : s5.toNat * 8 + 7 < hi.size)
    (h6 : s6.toNat * 8 + 7 < hi.size) (h7 : s7.toNat * 8 + 7 < hi.size)
    (h8 : s8.toNat * 8 + 7 < hi.size) (h9 : s9.toNat * 8 + 7 < hi.size) :
    (indMax10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9).toNat * 8 + 7 < hi.size := by
  unfold indMax10
  rcases indMaxSlot_or (indMaxSlot (indMaxSlot s0 s1) (indMaxSlot s2 s3))
      (indMaxSlot (indMaxSlot s4 s5)
        (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9))) with hA | hA
  · rw [hA]; rcases indMaxSlot_or (indMaxSlot s0 s1) (indMaxSlot s2 s3) with hB | hB
    · rw [hB]; rcases indMaxSlot_or s0 s1 with hC | hC <;> rw [hC] <;> assumption
    · rw [hB]; rcases indMaxSlot_or s2 s3 with hC | hC <;> rw [hC] <;> assumption
  · rw [hA]
    rcases indMaxSlot_or (indMaxSlot s4 s5)
        (indMaxSlot (indMaxSlot s6 s7) (indMaxSlot s8 s9)) with hB | hB
    · rw [hB]; rcases indMaxSlot_or s4 s5 with hC | hC <;> rw [hC] <;> assumption
    · rw [hB]; rcases indMaxSlot_or (indMaxSlot s6 s7) (indMaxSlot s8 s9) with hC | hC
      · rw [hC]; rcases indMaxSlot_or s6 s7 with hD | hD <;> rw [hD] <;> assumption
      · rw [hC]; rcases indMaxSlot_or s8 s9 with hD | hD <;> rw [hD] <;> assumption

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
      let p0 := Frame.get hi d.sP hsP hhi
      let q0 := Frame.get hi d.sQ hsQ hhi
      let endV := Frame.get hi d.sEnd hsEnd hhi
      let wstk := Frame.get hi d.sWstk hsWstk hhi
      let vals := Frame.get hi d.sVals hsVals hhi
      let w0In := Frame.get hi d.sW0 hsW0 hhi
      let crefIn := Frame.get hi d.sCref hsCref hhi
      let szU := mem.usize.toUInt64
      have hszEq : szU = mem.size.toUInt64 := ind_usize_toUInt64 hsz
      if hrg : q0 < p0 && q0 + 1 < p0 && p0 ≤ endV && wstk ≤ szU &&
          endV ≤ ((szU - wstk) >>> 2) then
        have hrgP : q0 < p0 ∧ q0 + 1 < p0 ∧ p0 ≤ endV ∧ wstk ≤ mem.size.toUInt64 ∧
            endV ≤ ((mem.size.toUInt64 - wstk) >>> 2) := by
          have hrg' : (q0 < p0 && q0 + 1 < p0 && p0 ≤ endV && wstk ≤ mem.size.toUInt64 &&
              endV ≤ ((mem.size.toUInt64 - wstk) >>> 2)) = true := hszEq ▸ hrg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg'
          exact ⟨hrg'.1.1.1.1, hrg'.1.1.1.2, hrg'.1.1.2, hrg'.1.2, hrg'.2⟩
        have hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size :=
          indWatchRange4_fit hsz
            (Bool.and_eq_true _ _ |>.mpr
              ⟨decide_eq_true hrgP.2.2.2.1, decide_eq_true hrgP.2.2.2.2⟩)
        have hklB := indWatchKl_bounds hsz hfit hrgP.1 hrgP.2.1 hrgP.2.2.1
        let q1 := q0 + 2
        if hltP : p0 < endV then
          let wLo := indU32Addr wstk q0
          let wLen := (endV - q0) <<< 2
          let pF := indWatchSkipScanFast wstk vals wLo wLen endV d.binMask d.litMask szU
            true mem hsz hszEq hfit p0
          if hltF : pF < endV then
            let w0 := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
            if hbin : (w0 &&& d.binMask) != 0 then
              let blk := w0 &&& d.litMask
              let vptr := vals + blk
              if h1 : indAddr1Ok szU vptr then
                let bv := ld1 mem vptr.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
                let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
                  (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
                let p1 := pF + 1
                let nCopy := p1 - p0
                let qF := q1 + nCopy
                let mem' := if hcp : q1 < p0 && p0 ≤ p1 && p1 ≤ endV then
                  have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                    (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp; exact hcp.1.2)
                    (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp; exact hcp.2)
                  indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                    nCopy.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2
                  else m2.1
                let r1 := indSetSz hi.size hhi hi rfl d.sP p1 hsP
                let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sQ qF hsQ
                let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sBlk blk hsBlk
                let r4 := indSetSz hi.size hhi r3.1 r3.2 d.sVptr vptr hsVptr
                let r5 := indSetSz hi.size hhi r4.1 r4.2 d.sBv bv hsBv
                kOk (USize.ofNat d.binUnsatOff) r5.1 mem' ⟨d.binUnsatOff, rfl, by
                  unfold execIndWatchSkipHi; dsimp only
                  rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsQ, dite_eq_left hsEnd,
                    dite_eq_left hsWstk, dite_eq_left hsVals, dite_eq_left hsW0,
                    dite_eq_left hsCref, dite_eq_left hsBlk, dite_eq_left hsVptr,
                    dite_eq_left hsBv, dite_eq_left hrg, dite_eq_left hltP, dite_eq_left hltF,
                    ite_eq_left hbin, dite_eq_left h1]⟩
              else kFail hi mem (by
                unfold execIndWatchSkipHi; dsimp only
                rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsQ, dite_eq_left hsEnd,
                  dite_eq_left hsWstk, dite_eq_left hsVals, dite_eq_left hsW0,
                  dite_eq_left hsCref, dite_eq_left hsBlk, dite_eq_left hsVptr,
                  dite_eq_left hsBv, dite_eq_left hrg, dite_eq_left hltP, dite_eq_left hltF,
                  ite_eq_left hbin, dite_eq_right h1])
            else if hlt1 : pF + 1 < endV then
              let cref := ld4 mem (indU32Addr wstk (pF + 1)).toUSize
                (indWatchAddr4_ok hfit hsz hlt1) hsz
              let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
                (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
              let nPre := pF - p0
              let qMid := q1 + nPre
              let mem' := if hcp : q1 < p0 && p0 < pF then
                have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                  (UInt64.le_of_lt (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
                                       exact hcp.2))
                  (UInt64.le_of_lt hltF)
                indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                  nPre.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2
                else m2.1
              let r1 := indSetSz hi.size hhi hi rfl d.sP (pF + 2) hsP
              let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sQ qMid hsQ
              let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sW0 w0 hsW0
              let r4 := indSetSz hi.size hhi r3.1 r3.2 d.sCref cref hsCref
              kOk (USize.ofNat d.largeUnsatOff) r4.1 mem' ⟨d.largeUnsatOff, rfl, by
                unfold execIndWatchSkipHi; dsimp only
                rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsQ, dite_eq_left hsEnd,
                  dite_eq_left hsWstk, dite_eq_left hsVals, dite_eq_left hsW0,
                  dite_eq_left hsCref, dite_eq_left hsBlk, dite_eq_left hsVptr,
                  dite_eq_left hsBv, dite_eq_left hrg, dite_eq_left hltP, dite_eq_left hltF,
                  ite_eq_right hbin, dite_eq_left hlt1]⟩
            else kFail hi mem (by
              unfold execIndWatchSkipHi; dsimp only
              rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsQ, dite_eq_left hsEnd,
                dite_eq_left hsWstk, dite_eq_left hsVals, dite_eq_left hsW0,
                dite_eq_left hsCref, dite_eq_left hsBlk, dite_eq_left hsVptr,
                dite_eq_left hsBv, dite_eq_left hrg, dite_eq_left hltP, dite_eq_left hltF,
                ite_eq_right hbin, dite_eq_right hlt1])
          else if heqE : pF == endV then
            let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
              (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
            let nCopy := endV - p0
            let qF := q1 + nCopy
            let mem' := if q1 < p0 then
              have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                (UInt64.le_of_lt hltP) (UInt64.le_refl endV)
              indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                nCopy.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2
              else m2.1
            let r1 := indSetSz hi.size hhi hi rfl d.sP endV hsP
            let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sQ qF hsQ
            kOk (USize.ofNat d.endOff) r2.1 mem' ⟨d.endOff, rfl, by
              unfold execIndWatchSkipHi; dsimp only
              rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsQ, dite_eq_left hsEnd,
                dite_eq_left hsWstk, dite_eq_left hsVals, dite_eq_left hsW0,
                dite_eq_left hsCref, dite_eq_left hsBlk, dite_eq_left hsVptr,
                dite_eq_left hsBv, dite_eq_left hrg, dite_eq_left hltP, dite_eq_right hltF,
                ite_eq_left heqE]⟩
          else kFail hi mem (by
            unfold execIndWatchSkipHi; dsimp only
            rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsQ, dite_eq_left hsEnd,
              dite_eq_left hsWstk, dite_eq_left hsVals, dite_eq_left hsW0,
              dite_eq_left hsCref, dite_eq_left hsBlk, dite_eq_left hsVptr,
              dite_eq_left hsBv, dite_eq_left hrg, dite_eq_left hltP, dite_eq_right hltF,
              ite_eq_right heqE])
        else
          let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
            (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
          let r1 := indSetSz hi.size hhi hi rfl d.sQ q1 hsQ
          kOk (USize.ofNat d.endOff) r1.1 m2.1 ⟨d.endOff, rfl, by
            unfold execIndWatchSkipHi; dsimp only
            rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsQ, dite_eq_left hsEnd,
              dite_eq_left hsWstk, dite_eq_left hsVals, dite_eq_left hsW0,
              dite_eq_left hsCref, dite_eq_left hsBlk, dite_eq_left hsVptr,
              dite_eq_left hsBv, dite_eq_left hrg, dite_eq_right hltP]⟩
      else kFail hi mem (by
        unfold execIndWatchSkipHi; dsimp only
        rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsQ, dite_eq_left hsEnd,
          dite_eq_left hsWstk, dite_eq_left hsVals, dite_eq_left hsW0,
          dite_eq_left hsCref, dite_eq_left hsBlk, dite_eq_left hsVptr,
          dite_eq_left hsBv, dite_eq_right hrg])
    else kFail hi mem (by
      unfold execIndWatchSkipHi; dsimp only; rw [dite_eq_left hsz]
      by_cases h1 : d.sP.toNat * 8 + 7 < hi.size; rotate_left; exact dite_eq_right h1
      by_cases h2 : d.sQ.toNat * 8 + 7 < hi.size; rotate_left
      · rw [dite_eq_left h1]; exact dite_eq_right h2
      by_cases h3 : d.sEnd.toNat * 8 + 7 < hi.size; rotate_left
      · rw [dite_eq_left h1, dite_eq_left h2]; exact dite_eq_right h3
      by_cases h4 : d.sWstk.toNat * 8 + 7 < hi.size; rotate_left
      · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]; exact dite_eq_right h4
      by_cases h5 : d.sVals.toNat * 8 + 7 < hi.size; rotate_left
      · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4]
        exact dite_eq_right h5
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4, dite_eq_left h5]
      by_cases h6 : d.sW0.toNat * 8 + 7 < hi.size; rotate_left; exact dite_eq_right h6
      rw [dite_eq_left h6]
      by_cases h7 : d.sCref.toNat * 8 + 7 < hi.size; rotate_left; exact dite_eq_right h7
      rw [dite_eq_left h7]
      by_cases h8 : d.sBlk.toNat * 8 + 7 < hi.size; rotate_left; exact dite_eq_right h8
      rw [dite_eq_left h8]
      by_cases h9 : d.sVptr.toNat * 8 + 7 < hi.size; rotate_left; exact dite_eq_right h9
      rw [dite_eq_left h9]
      by_cases h10 : d.sBv.toNat * 8 + 7 < hi.size; rotate_left; exact dite_eq_right h10
      exact absurd ((indSlotByteOkU_iff hhi).mpr
        (indMax10_of_all h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)) hMaxU)
  else kFail hi mem (by unfold execIndWatchSkipHi; rw [dite_eq_right hsz])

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
    | refine ind_dite_eq_const (fun _ => ?_) (fun _ => ?_)

/-- Non-CPS zero-allocation Mode B1 (`i32_abs_i8_scan`) loop returning a single unboxed `UInt64`
pointer `pF` (`0xffffffffffffffff` -> fallback; otherwise final-step pointer `pF`). -/
def indI32AbsScanPtrFast (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (fuel : UInt32) (p lit32 : UInt64) : UInt64 :=
  if h0 : fuel == 0 then 0xffffffffffffffff
  else
    let lit := indSext32 lit32
    let sign := indAshr63 lit
    let idx := vb + ((lit ^^^ sign) - sign)
    if h1 : indAddr1Ok sz idx then
      let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
      let valOut := (indSext8 raw ^^^ sign) - sign
      if indIsNeg64 valOut then
        if hasUnit && unitVal == 0 - lit then p
        else
          let p1 := p + 4
          if h4 : indAddr4Ok sz p1 then
            let nxt := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
            if nxt != 0 then
              indI32AbsScanPtrFast vb sz hasUnit unitVal mem hsz hszEq (fuel - 1) p1 nxt
            else p
          else 0xffffffffffffffff
      else p
    else 0xffffffffffffffff
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega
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
public theorem indI32AbsScanPtrFast_spec (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (fuel : UInt32) (p0 lit320 p lit32 : UInt64)
    (hp0 : p0 ≤ p) (hbound : p.toNat + 4 * fuel.toNat ≤ 0xfffffffffff80000)
    (h0eq : p = p0 → lit32 = lit320)
    (h4p : p ≠ p0 → indAddr4Ok sz p = true)
    (hlitp : ∀ (hne : p ≠ p0),
      lit32 = ld4 mem p.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4p hne)) hsz) :
    IndI32AbsScanPtrSpec vb sz hasUnit unitVal mem hsz hszEq fuel p0 lit320 p lit32
      (indI32AbsScanPtrFast vb sz hasUnit unitVal mem hsz hszEq fuel p lit32) := by
  have hrecLit : ∀ (h4' : p ≠ p0 → indAddr4Ok sz p = true),
      (if hpeq : p == p0 then lit320
       else ld4 mem p.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4' (by simpa using hpeq))) hsz) =
      lit32 := by
    intro h4'; by_cases hpeq : (p == p0) = true
    · simp only [hpeq, ↓reduceDIte]; exact (h0eq (beq_iff_eq.mp hpeq)).symm
    · rw [dite_eq_right hpeq]; exact (hlitp (fun h => hpeq (beq_iff_eq.mpr h))).symm
  rw [indI32AbsScanPtrFast]; by_cases h0 : (fuel == 0) = true
  · rw [dite_eq_left h0]; have hf : fuel.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    exact ⟨fun _ => by rw [hf]; rfl,
      fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩
  · rw [dite_eq_right h0]
    have hfEq : fuel.toNat = (fuel - 1).toNat + 1 := ind_u32_sub1_eq h0
    have hpNeMax : p ≠ 0xffffffffffffffff := fun h => by
      have := congrArg UInt64.toNat h; change p.toNat = 0xffffffffffffffff at this; omega
    dsimp only
    by_cases h1 : indAddr1Ok sz (vb + ((indSext32 lit32 ^^^ indAshr63 (indSext32 lit32)) -
        indAshr63 (indSext32 lit32))) = true
    · rw [dite_eq_left h1]
      by_cases hneg : indIsNeg64 ((indSext8 (ld1 mem
          (vb + ((indSext32 lit32 ^^^ indAshr63 (indSext32 lit32)) -
            indAshr63 (indSext32 lit32))).toUSize
          (indAddr1Ok_lt hsz (hszEq ▸ h1))) ^^^ indAshr63 (indSext32 lit32)) -
          indAshr63 (indSext32 lit32)) = true
      · rw [ite_eq_left hneg]
        by_cases hu : (hasUnit && unitVal == 0 - indSext32 lit32) = true
        · rw [ite_eq_left hu]
          have ⟨hhas, heq⟩ := Bool.and_eq_true_iff.mp hu
          refine ⟨fun h => absurd h hpNeMax, fun _ => h4p,
            fun _ h4' => by simp only [hrecLit h4']; exact h1, fun _ h4' _ => ?_⟩
          simp only [hrecLit h4', hneg, hu, ↓reduceIte]; rw [hfEq]
          conv => lhs; unfold indI32AbsScanCore
          rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hneg, ite_eq_left hhas]
          dsimp only; rw [ite_eq_left heq]
        · rw [ite_eq_right hu]
          by_cases h4 : indAddr4Ok sz (p + 4) = true
          · rw [dite_eq_left h4]
            by_cases hnz : (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz != 0) =
                true
            · rw [ite_eq_left hnz]
              have hp1Nat : (p + 4).toNat = p.toNat + 4 := by
                rw [UInt64.toNat_add]; change (p.toNat + 4) % 2 ^ 64 = p.toNat + 4
                exact Nat.mod_eq_of_lt (by omega)
              have hp0N : p0.toNat ≤ p.toNat := hp0
              have hrec := indI32AbsScanPtrFast_spec vb sz hasUnit unitVal mem hsz hszEq
                (fuel - 1) p0 lit320 (p + 4)
                (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz)
                (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega)
                (fun heq => by have := congrArg UInt64.toNat heq; omega)
                (fun _ => h4) (fun _ => rfl)
              have hcore : indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz
                  fuel.toNat p lit32 =
                  indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz
                    (fuel - 1).toNat (p + 4)
                    (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) := by
                rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
                rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hneg]
                cases hasUnit
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [dite_eq_left (hszEq ▸ h4), ite_eq_left hnz]
                · simp only [↓reduceIte]
                  rw [ite_eq_right (by simpa using hu), dite_eq_left (hszEq ▸ h4), ite_eq_left hnz]
              unfold IndI32AbsScanPtrSpec at hrec ⊢; rw [hcore]; exact hrec
            · rw [ite_eq_right hnz]
              have hzero : ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz = 0 := by
                simpa using hnz
              refine ⟨fun h => absurd h hpNeMax, fun _ => h4p,
                fun _ h4' => by simp only [hrecLit h4']; exact h1, fun _ h4' _ => ?_⟩
              simp only [hrecLit h4', hneg, hu, Bool.false_eq_true, ↓reduceIte]
              rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
              rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hneg]
              cases hasUnit
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [dite_eq_left (hszEq ▸ h4), ite_eq_right hnz, hzero]
              · simp only [↓reduceIte]
                rw [ite_eq_right (by simpa using hu), dite_eq_left (hszEq ▸ h4), ite_eq_right hnz,
                  hzero]
          · rw [dite_eq_right h4]
            refine ⟨fun _ => ?_, fun h => absurd rfl h, fun h => absurd rfl h,
              fun h => absurd rfl h⟩
            rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
            rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hneg]
            cases hasUnit
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [dite_eq_right (hszEq ▸ h4)]
            · simp only [↓reduceIte]; rw [ite_eq_right (by simpa using hu),
                dite_eq_right (hszEq ▸ h4)]
      · rw [ite_eq_right hneg]
        refine ⟨fun h => absurd h hpNeMax, fun _ => h4p,
          fun _ h4' => by simp only [hrecLit h4']; exact h1, fun _ h4' _ => ?_⟩
        simp only [hrecLit h4', hneg, Bool.false_eq_true, ↓reduceIte]
        rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
        rw [dite_eq_left (hszEq ▸ h1), ite_eq_right hneg]
    · rw [dite_eq_right h1]
      refine ⟨fun _ => ?_, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩
      rw [hfEq]; conv => lhs; unfold indI32AbsScanCore; rw [dite_eq_right (hszEq ▸ h1)]
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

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
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega
public theorem u64_not_le_iff_lt (a b : UInt64) : ¬ (a ≤ b) ↔ b < a := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega
public theorem loadWidthBA_mask {w : MemWidth} {mem : ByteArray} {off : USize}
    (hfit : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) :
    loadWidthBA w mem off hfit hsz &&& w.loadMask = loadWidthBA w mem off hfit hsz := by
  cases w with
  | w1 =>
    have hlt : (loadWidthBA .w1 mem off hfit hsz).toNat < 2 ^ 8 := by
      unfold loadWidthBA ld1; rw [UInt8.toNat_toUInt64]
      exact (mem.uget off (by dsimp only [MemWidth.bytes] at hfit; omega)).toBitVec.isLt
    apply UInt64.toNat.inj; rw [UInt64.toNat_and]
    change _ &&& (2 ^ 8 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  | w4 =>
    have hlt : (loadWidthBA .w4 mem off hfit hsz).toNat < 2 ^ 32 := by
      unfold loadWidthBA ld4; rw [UInt32.toNat_toUInt64]
      exact (mem.ugetUInt32LE off (by dsimp only [MemWidth.bytes] at hfit; omega)).toBitVec.isLt
    apply UInt64.toNat.inj; rw [UInt64.toNat_and]
    change _ &&& (2 ^ 32 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  | w8 => exact u64_and_all1 _
public theorem getD_ne_unk_lt {a : Array MemSymVal} {s : Slot}
    (hne : a.getD s.toNat .unk ≠ .unk) : s.toNat < a.size :=
  Nat.lt_of_not_ge fun h => hne (by simp [Array.getD, show ¬ s.toNat < a.size by omega])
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
    | some _ => rw [hm] at hf; cases hf; exact ⟨cur, hm⟩
    | none => rw [hm] at hf; exact ih hf
private theorem rot_none {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) : P :=
  nomatch h
private theorem rot_ite_elim {p : Prop} [Decidable p] {α : Type} {t : Option α} {y : α} {R : Prop}
    (h : (if p then t else none) = some y) (k : t = some y → R) : R := by
  by_cases hp : p; · rw [ite_eq_left hp] at h; exact k h
  · rw [ite_eq_right hp] at h; cases h
public theorem matchMemRotLatch?_latch_lt {fnEntry hdr latch : Nat} {slice : Array Instr}
    {linfo : MemRotLatchInfo} (hm : matchMemRotLatch? fnEntry slice hdr latch = some linfo) :
    linfo.latchOff < slice.size := by
  unfold matchMemRotLatch? at hm
  by_cases hle : hdr ≤ latch; rotate_left; · rw [ite_eq_right hle] at hm; cases hm
  rw [ite_eq_left hle] at hm
  rcases h0 : slice[latch]? with _ | ins; · rw [h0] at hm; cases hm
  have hlt := (Array.getElem?_eq_some_iff.mp h0).1; rw [h0] at hm
  suffices linfo.latchOff = latch by rwa [this]
  cases ins <;> try exact rot_none hm
  all_goals dsimp only at hm; first
    | exact (congrArg MemRotLatchInfo.latchOff (ite_some_eq_some hm).2).symm
    | (refine rot_ite_elim hm fun hm => ?_
       rcases h1 : slice[latch + 1]? with _ | i1
       · rw [h1] at hm; cases hm
       · rw [h1] at hm; cases i1 <;> try exact rot_none hm
         exact (congrArg MemRotLatchInfo.latchOff (ite_some_eq_some hm).2).symm)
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
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hoff : (USize.ofNat start).toNat = start := Nat.mod_eq_of_lt (by omega)
    have hid : storeWidthBA w mem (USize.ofNat start)
        (loadWidthBA w mem (USize.ofNat start) (by rw [hoff]; omega) hsz)
        (by rw [hoff]; omega) hsz = mem := by
      apply ByteArray.ext_getElem (storeWidthBA_size ..)
      intro j hj1 _; rw [storeWidthBA_getElem]; simp only [hoff]
      by_cases hin : start ≤ j ∧ j < start + w.bytes
      · simp only [hin, and_self, ↓reduceIte]
        rw [bitvec_byte_load_extract w mem (USize.ofNat start) (by rw [hoff]; omega) hsz
          (j - start) (by omega)]; congr 1; rw [hoff]; omega
      · simp [hin]
    simpa [hid] using ih (start + w.bytes) mem hsz (by omega)

public theorem seqMemCpyBA_congr {w : MemWidth} {d1 d2 s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hfd1 : d1 + n1 * w.bytes ≤ m1.size} {hfd2 : d2 + n2 * w.bytes ≤ m2.size}
    {hfs1 : s1 + n1 * w.bytes ≤ m1.size} {hfs2 : s2 + n2 * w.bytes ≤ m2.size}
    (hd : d1 = d2) (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemCpyBA w d1 s1 n1 m1 hsz1 hfd1 hfs1 = seqMemCpyBA w d2 s2 n2 m2 hsz2 hfd2 hfs2 := by
  subst hd; subst hs; subst hn; subst hm; rfl

private theorem stepMemCpy_congr (w : MemWidth) (mem : ByteArray) (hsz : mem.size < USize.size)
    {d1 d2 s1 s2 : USize} (hd : d1 = d2) (hs : s1 = s2) (h1d h1s h2d h2s) :
    storeWidthBA w mem d1 (loadWidthBA w mem s1 h1s hsz) h1d hsz =
      storeWidthBA w mem d2 (loadWidthBA w mem s2 h2s hsz) h2d hsz := by
  subst hd; subst hs; rfl

private theorem memcpyLoopCore_eq_seq_aux (n : Nat) (w : MemWidth) (dstOff srcOff rem : USize)
    (hn : rem.toNat = n) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hd : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hs : srcOff.toNat + rem.toNat * w.bytes ≤ mem.size) :
    memcpyLoopCore w dstOff srcOff rem mem hsz hd hs =
      seqMemCpyBA w dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs := by
  induction n generalizing dstOff srcOff rem mem with
  | zero =>
    have hrem0 : rem = 0 := by rw [← @USize.ofNat_toNat rem, hn]; rfl
    have heq : (rem == 0) = true := beq_iff_eq.mpr hrem0
    rw [memcpyLoopCore]; simp only [heq, ↓reduceDIte]
    have hcongr : ∀ {k : Nat} (hkd : dstOff.toNat + k * w.bytes ≤ mem.size)
        (hks : srcOff.toNat + k * w.bytes ≤ mem.size),
        k = 0 → mem = seqMemCpyBA w dstOff.toNat srcOff.toNat k mem hsz hkd hks := by
      rintro k hkd hks rfl; rfl
    exact hcongr hd hs hn
  | succ k ih =>
    have hremNe : rem ≠ 0 := fun h => by subst h; simp at hn
    have hbeqF : (rem == 0) = false := beq_false_of_ne hremNe
    have hwb : 1 ≤ w.bytes := by cases w <;> decide
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hdK : dstOff.toNat + (k * w.bytes + w.bytes) ≤ mem.size := by rw [hn, hmul] at hd; exact hd
    have hsK : srcOff.toNat + (k * w.bytes + w.bytes) ≤ mem.size := by rw [hn, hmul] at hs; exact hs
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have haddD : (dstOff + w.bytesUSize).toNat = dstOff.toNat + w.bytes := by
      rw [USize.toNat_add, memWidth_bytesUSize_toNat]; exact Nat.mod_eq_of_lt (by omega)
    have haddS : (srcOff + w.bytesUSize).toNat = srcOff.toNat + w.bytes := by
      rw [USize.toNat_add, memWidth_bytesUSize_toNat]; exact Nat.mod_eq_of_lt (by omega)
    have hsub : (rem - 1).toNat = k := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, usize_one_toNat, hn]; omega),
        usize_one_toNat, hn]; omega
    have hsNext : seqMemCpyBA w dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs =
        seqMemCpyBA w dstOff.toNat srcOff.toNat (k + 1) mem hsz
          (by rw [← hn]; exact hd) (by rw [← hn]; exact hs) :=
      seqMemCpyBA_congr rfl rfl hn rfl
    unfold memcpyLoopCore; dsimp only
    simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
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
    have heq : n.toNat = 0 := by rw [beq_iff_eq.mp hn0]; rfl
    have hcongr : ∀ (k : Nat) (hkd : dstStart.toNat + k * w.bytes ≤ mem.size)
        (hks : srcStart.toNat + k * w.bytes ≤ mem.size),
        k = 0 → mem = seqMemCpyBA w dstStart.toNat srcStart.toNat k mem hsz hkd hks := by
      rintro k hkd hks rfl; rfl
    exact hcongr n.toNat hfitD hfitS heq
  by_cases hsame : dstStart == srcStart
  · simp only [hsame, Bool.or_true, ↓reduceIte]
    cases beq_iff_eq.mp hsame
    exact (seqMemCpyBA_self_eq w dstStart.toNat n.toNat mem hsz hfitD).symm
  simp only [hn0, hsame, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hnLt : n.toNat < USize.size := by
    have := Nat.le_mul_of_pos_right n.toNat hwb; omega
  have hnU : n.toUSize.toNat = n.toNat := by
    rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hnLt]
  have hdU : dstStart.toUSize.toNat = dstStart.toNat := u64_toUSize_toNat_of_lt hsz (by omega)
  have hsU : srcStart.toUSize.toNat = srcStart.toNat := u64_toUSize_toNat_of_lt hsz (by omega)
  rw [memcpyLoopCore_eq_seq_aux n.toNat w dstStart.toUSize srcStart.toUSize n.toUSize hnU]
  exact seqMemCpyBA_congr hdU hsU hnU rfl

public theorem runMemCpyU_eq (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS =
      runMemCpy w dstStart srcStart n.toNat mem := by
  unfold runMemCpy; dsimp only
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hbeq : (n.toNat * w.bytes == 0) = (n == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h; apply UInt64.toNat.inj; change n.toNat = 0
      rcases Nat.mul_eq_zero.mp h with h1 | h2; exact h1; omega
    · intro h; subst h; simp
  rw [hbeq]
  by_cases hskip : (n == 0 || dstStart == srcStart) = true
  · simp only [hskip, ↓reduceIte, runMemCpyU]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hcond : mem.size < USize.size ∧ dstStart.toNat + n.toNat * w.bytes ≤ mem.size ∧
        srcStart.toNat + n.toNat * w.bytes ≤ mem.size := ⟨hsz, hfitD, hfitS⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hnEq : UInt64.ofNat n.toNat = n := UInt64.ofNat_toNat
    simp only [hnEq]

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
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have htmp := runMemCpyU_eq w dstStart srcStart (UInt64.ofNat n) mem hsz
    (by rw [hn64]; exact hfitD) (by rw [hn64]; exact hfitS)
  conv at htmp => rhs; rw [hn64]
  rw [← htmp, runMemCpyU_eq_seq]
  exact seqMemCpyBA_congr rfl rfl hn64 rfl

/-- `runMemCpyU` preserves `ByteArray.size`. -/
public theorem runMemCpyU_size (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    (runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS).size = mem.size := by
  rw [runMemCpyU_eq_seq]
  exact seqMemCpyBA_size w dstStart.toNat srcStart.toNat n.toNat mem hsz hfitD hfitS

end LeanQbe.T.FastInterp
