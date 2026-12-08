/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemKernel

/-!
# Linear Flat-Frame Executor for `MemKernel` (`LeanQbe.T.FastInterp.MemKernelLin`)

Zero-COW linear `KernelLinOut` flat-`ByteArray` executor (`execMemKernelHi`) and its
`USize`-clean CPS helpers split out of `MemKernel.lean` to keep both modules well below
the 2,500 LOC hygiene limit.
-/

namespace LeanQbe.T.FastInterp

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

public theorem checkAddrRangeU64_of_hasOff {sz : UInt64} {w : MemWidth}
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

public theorem checkAddrRangeU64_of_noOff {sz : UInt64} {w : MemWidth}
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

public theorem withAddrRangeU64_ok {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool}
    {hi mem hi' mem' : ByteArray}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a →
      KernelLinOut Unit}
    (h : withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32
        (fun _ => KernelLinOut.fallback hi mem) k = .ok () hi' mem') :
    ∃ (a : UInt64) (ha : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a),
      k a ha = .ok () hi' mem' := by
  unfold withAddrRangeU64 at h; dsimp only at h
  cases hasOff <;> dsimp only at h
  · by_cases h1 : nU64 ≤ 0xffffffffffffffff - idx0
    · simp only [h1, ↓reduceDIte] at h
      by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
      · simp only [hbd, ↓reduceDIte] at h
        by_cases hsh : idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
        · simp only [hsh, ↓reduceDIte] at h; exact ⟨_, _, h⟩
        · simp only [hsh, ↓reduceDIte] at h; cases h
      · simp only [hbd, Bool.false_eq_true, ↓reduceDIte] at h; cases h
    · simp only [h1, ↓reduceDIte] at h; cases h
  · by_cases h1 : off ≤ 0xffffffffffffffff - idx0
    · simp only [h1, ↓reduceDIte] at h
      by_cases h2 : nU64 ≤ 0xffffffffffffffff - (off + idx0)
      · simp only [h2, ↓reduceDIte] at h
        by_cases h3 : (!off32 || off + idx0 + nU64 ≤ 0x100000000) = true
        · simp only [h3, ↓reduceDIte] at h
          by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
          · simp only [hbd, ↓reduceDIte] at h
            by_cases hsh : off + idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
            · simp only [hsh, ↓reduceDIte] at h; exact ⟨_, _, h⟩
            · simp only [hsh, ↓reduceDIte] at h; cases h
          · simp only [hbd, Bool.false_eq_true, ↓reduceDIte] at h; cases h
        · simp only [h3, Bool.false_eq_true, ↓reduceDIte] at h; cases h
      · simp only [h2, ↓reduceDIte] at h; cases h
    · simp only [h1, ↓reduceDIte] at h; cases h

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
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool}
    {hi mem hi' mem' : ByteArray}
    {k : (a : UInt64) → checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a →
      KernelLinOut Unit}
    (h : withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32
        (fun _ => KernelLinOut.fallback hi mem) k = .fallback hi' mem')
    (hk : ∀ a ha, k a ha = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  unfold withAddrRangeU64 at h; dsimp only at h
  cases hasOff <;> dsimp only at h
  · split at h
    · split at h
      · split at h
        · exact hk _ _ h
        · cases h; exact ⟨rfl, rfl⟩
      · cases h; exact ⟨rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · exact hk _ _ h
            · cases h; exact ⟨rfl, rfl⟩
          · cases h; exact ⟨rfl, rfl⟩
        · cases h; exact ⟨rfl, rfl⟩
      · cases h; exact ⟨rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl⟩

@[inline] def memConstFixupOkU (fix? : @& Option (Slot × UInt64)) (hiSz : USize) : Bool :=
  match fix? with
  | none => true
  | some (sC, _) => memSlotByteOkU hiSz sC.toUSize

@[inline] def execMemKernelCore (desc : @& MemKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (i0 dstBase dstOff dstIdx0 : UInt64) (hasDstUpd : Bool) (sO : Slot)
    (hsIdx : Frame.SlotOk hi desc.sIdx) (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
    (nU64 iEnd oEnd : UInt64) : KernelLinOut Unit :=
  let sz : UInt64 := mem.usize.toUInt64
  have hszEq : sz = mem.size.toUInt64 := mem_usize_toUInt64 hmem
  withAddrRangeU64 sz desc.width dstIdx0 nU64 dstBase dstOff
      desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 (fun _ => .fallback hi mem)
      fun dstStart hdst =>
    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
      checkAddrRangeU64_fit hmem (hszEq ▸ hdst)
    let finishMem (mOut : ByteArray) : KernelLinOut Unit :=
      let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
      let hi2 := if hd : hasDstUpd = true then
        have hsO1 : Frame.SlotOk hi1 sO := by
          unfold Frame.SlotOk; rw [hsz1]; exact hsO hd
        Frame.set hi1 sO oEnd hsO1 (hsz1 ▸ hhi)
      else hi1
      have hsz2 : hi2.size = hi.size := by
        dsimp only [hi2]
        split <;> simp [Frame.set_size, hsz1]
      match hcf : desc.constFixup? with
      | none => .ok () hi2 mOut
      | some (sC, cVal) =>
        have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
        have hsC0 : sC.toNat * 8 + 7 < hi.size :=
          (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
        have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hsz2]; exact hsC0
        .ok () (Frame.set hi2 sC cVal hsC hhi2) mOut
    match desc.op with
    | .memset valSrc =>
      match valSrc with
      | .const c => finishMem (runMemSetU desc.width c dstStart nU64 mem hmem hfitD)
      | .slot sV =>
        withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
          finishMem (runMemSetU desc.width v dstStart nU64 mem hmem hfitD)
    | .memcpy src =>
      withMemSlotHi hi hhi src.sBase (fun _ => .fallback hi mem) fun srcBase _ =>
      withMemOptSlotHi hi hhi src.sOff? (fun _ => .fallback hi mem) fun srcOff =>
      withAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
          src.disp src.sOff?.isSome src.off32 (fun _ => .fallback hi mem) fun srcStart hsrc =>
        let byteLen := nU64 <<< desc.width.shift.toUInt64
        if checkNoOverlapU64 dstStart srcStart byteLen then
          have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
            checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
          finishMem (runMemCpyU desc.width dstStart srcStart nU64 mem hmem hfitD hfitS)
        else .fallback hi mem

private theorem execMemKernelCore_fallback_eq {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    {i0 dstBase dstOff dstIdx0 : UInt64} {hasDstUpd : Bool} {sO : Slot}
    {hsIdx : Frame.SlotOk hi desc.sIdx} {hsO : hasDstUpd = true → Frame.SlotOk hi sO}
    {hfix : memConstFixupOkU desc.constFixup? hi.usize = true} {nU64 iEnd oEnd : UInt64}
    (h : execMemKernelCore desc hi mem hhi hmem i0 dstBase dstOff dstIdx0 hasDstUpd sO hsIdx hsO
        hfix nU64 iEnd oEnd = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  rcases desc with ⟨w, op, dst, sIdx, sDstIdx?, lim, inc, i32, cf, hOff, bOff, eOff, rot⟩
  unfold execMemKernelCore at h; dsimp only at h
  refine withAddrRangeU64_fallback h fun dstStart hdst h1 => ?_
  cases op with
  | memset valSrc =>
    dsimp only at h1
    cases valSrc with
    | const c => cases cf <;> cases h1
    | slot sV =>
      refine withMemSlotHi_fallback h1 fun _ _ hv => ?_
      cases cf <;> cases hv
  | memcpy src =>
    dsimp only at h1
    refine withMemSlotHi_fallback h1 fun _ _ h2 =>
      withMemOptSlotHi_fallback h2 fun _ h3 =>
        withAddrRangeU64_fallback h3 fun _ _ h4 => ?_
    split at h4
    · cases cf <;> cases h4
    · cases h4; exact ⟨rfl, rfl⟩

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

public theorem withMemSlotHi_true {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {f : Unit → α} {g : UInt64 → Frame.SlotOk hi s → α}
    (h : memSlotByteOkU hi.usize s.toUSize = true) :
    withMemSlotHi hi hhi s f g =
      g (Frame.get hi s ((memSlotByteOkU_iff hhi).mp h) hhi) ((memSlotByteOkU_iff hhi).mp h) := by
  unfold withMemSlotHi
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

public theorem withMemSlotHi_false {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {f : Unit → α} {g : UInt64 → Frame.SlotOk hi s → α}
    (h : memSlotByteOkU hi.usize s.toUSize = false) :
    withMemSlotHi hi hhi s f g = f () := by
  unfold withMemSlotHi
  split
  · next h' => rw [h] at h'; cases h'
  · rfl

@[always_inline] def withMemSlotHiD {α : Type} (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) (onFail : (memSlotByteOkU hi.usize s.toUSize = false) → α)
    (k : (v : UInt64) → (hs : Frame.SlotOk hi s) →
      memSlotByteOkU hi.usize s.toUSize = true → v = Frame.get hi s hs hhi → α) : α :=
  match h : memSlotByteOkU hi.usize s.toUSize with
  | true =>
    let hs : Frame.SlotOk hi s := (memSlotByteOkU_iff hhi).mp h
    k (Frame.get hi s hs hhi) hs h rfl
  | false => onFail h

@[always_inline] def withMemOptSlotHiD {α : Type} (hi : @& ByteArray) (hhi : hi.size < USize.size)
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

private theorem withAddrRangeU64_eq_check {α : Type} (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool)
    (onFail : Unit → α)
    (k : (startAddr : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some startAddr → α) :
    (∀ (_h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none),
      withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail k = onFail ()) ∧
    (∀ a (h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some a),
      withAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail k = k a h) := by
  constructor
  · intro h
    unfold withAddrRangeU64; dsimp only
    unfold checkAddrRangeU64 at h; dsimp only at h
    cases hasOff <;> dsimp only at h ⊢
    · by_cases h1 : nU64 ≤ 0xffffffffffffffff - idx0
      · simp only [h1, ↓reduceDIte]
        rw [ite_eq_right Bool.false_ne_true, ite_eq_left h1] at h; dsimp only at h
        by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
        · simp only [hbd, ↓reduceDIte]; rw [ite_eq_left hbd] at h
          by_cases hsh : idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
          · rw [ite_eq_left hsh] at h; cases h
          · simp only [hsh, ↓reduceDIte]
        · rw [dite_eq_right_of_eq_false (eq_false hbd)]
      · simp only [h1, ↓reduceDIte]
    · by_cases h1 : off ≤ 0xffffffffffffffff - idx0
      · simp only [h1, ↓reduceDIte]
        rw [ite_eq_left rfl, ite_eq_left h1] at h
        by_cases h2 : nU64 ≤ 0xffffffffffffffff - (off + idx0)
        · simp only [h2, ↓reduceDIte]; rw [ite_eq_left h2] at h
          by_cases h3 : (!off32 || off + idx0 + nU64 ≤ 0x100000000) = true
          · simp only [h3, ↓reduceDIte]; rw [ite_eq_left h3] at h; dsimp only at h
            by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
            · simp only [hbd, ↓reduceDIte]; rw [ite_eq_left hbd] at h
              by_cases hsh : off + idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
              · rw [ite_eq_left hsh] at h; cases h
              · simp only [hsh, ↓reduceDIte]
            · rw [dite_eq_right_of_eq_false (eq_false hbd)]
          · rw [dite_eq_right_of_eq_false (eq_false h3)]
        · simp only [h2, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]
  · intro a h
    unfold withAddrRangeU64; dsimp only
    unfold checkAddrRangeU64 at h; dsimp only at h
    cases hasOff <;> dsimp only at h ⊢
    · by_cases h1 : nU64 ≤ 0xffffffffffffffff - idx0
      · simp only [h1, ↓reduceDIte]
        rw [ite_eq_right Bool.false_ne_true, ite_eq_left h1] at h; dsimp only at h
        by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
        · simp only [hbd, ↓reduceDIte]; rw [ite_eq_left hbd] at h
          by_cases hsh : idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
          · simp only [hsh, ↓reduceDIte]; rw [ite_eq_left hsh] at h; cases h; rfl
          · rw [ite_eq_right hsh] at h; cases h
        · rw [ite_eq_right hbd] at h; cases h
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right h1] at h; cases h
    · by_cases h1 : off ≤ 0xffffffffffffffff - idx0
      · simp only [h1, ↓reduceDIte]
        rw [ite_eq_left rfl, ite_eq_left h1] at h
        by_cases h2 : nU64 ≤ 0xffffffffffffffff - (off + idx0)
        · simp only [h2, ↓reduceDIte]; rw [ite_eq_left h2] at h
          by_cases h3 : (!off32 || off + idx0 + nU64 ≤ 0x100000000) = true
          · simp only [h3, ↓reduceDIte]; rw [ite_eq_left h3] at h; dsimp only at h
            by_cases hbd : (base ≤ sz && disp ≤ sz - base) = true
            · simp only [hbd, ↓reduceDIte]; rw [ite_eq_left hbd] at h
              by_cases hsh : off + idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
              · simp only [hsh, ↓reduceDIte]; rw [ite_eq_left hsh] at h; cases h; rfl
              · rw [ite_eq_right hsh] at h; cases h
            · rw [ite_eq_right hbd] at h; cases h
          · rw [ite_eq_right h3] at h; cases h
        · rw [ite_eq_right h2] at h; cases h
      · rw [ite_eq_left rfl, ite_eq_right h1] at h; cases h

@[inline] def execMemKernelCoreCPS {α : Type} (desc : @& MemKernelDesc) (hi mem : ByteArray)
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
  withAddrRangeU64D sz desc.width dstIdx0 nU64 dstBase dstOff
      desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32
      (fun hN => kFail hi mem (hInv.trans (by
        unfold execMemKernelCore; dsimp only
        exact (withAddrRangeU64_eq_check sz desc.width dstIdx0 nU64 dstBase dstOff
          desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 _ _).1 hN)))
      fun dstStart hdst =>
    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
      checkAddrRangeU64_fit hmem (hszEq ▸ hdst)
    have hInvDst : execMemKernelHi desc hi mem hhi =
        (let finishMem (mOut : ByteArray) : KernelLinOut Unit :=
           let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
           have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
           let hi2 := if hd : hasDstUpd = true then
             have hsO1 : Frame.SlotOk hi1 sO := by unfold Frame.SlotOk; rw [hsz1]; exact hsO hd
             Frame.set hi1 sO oEnd hsO1 (hsz1 ▸ hhi)
           else hi1
           have hsz2 : hi2.size = hi.size := by
             dsimp only [hi2]; split <;> simp [Frame.set_size, hsz1]
           match hcf : desc.constFixup? with
           | none => .ok () hi2 mOut
           | some (sC, cVal) =>
             have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
             have hsC0 : sC.toNat * 8 + 7 < hi.size :=
               (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
             have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hsz2]; exact hsC0
             .ok () (Frame.set hi2 sC cVal hsC hhi2) mOut
         match desc.op with
         | .memset valSrc =>
           match valSrc with
           | .const c => finishMem (runMemSetU desc.width c dstStart nU64 mem hmem hfitD)
           | .slot sV =>
             withMemSlotHi hi hhi sV (fun _ => .fallback hi mem) fun v _ =>
               finishMem (runMemSetU desc.width v dstStart nU64 mem hmem hfitD)
         | .memcpy src =>
           withMemSlotHi hi hhi src.sBase (fun _ => .fallback hi mem) fun srcBase _ =>
           withMemOptSlotHi hi hhi src.sOff? (fun _ => .fallback hi mem) fun srcOff =>
           withAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
               src.disp src.sOff?.isSome src.off32 (fun _ => .fallback hi mem) fun srcStart hsrc =>
             let byteLen := nU64 <<< desc.width.shift.toUInt64
             if checkNoOverlapU64 dstStart srcStart byteLen then
               have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                 checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
               finishMem (runMemCpyU desc.width dstStart srcStart nU64 mem hmem hfitD hfitS)
             else .fallback hi mem) :=
      hInv.trans (by
        unfold execMemKernelCore; dsimp only
        exact (withAddrRangeU64_eq_check sz desc.width dstIdx0 nU64 dstBase dstOff
          desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 _ _).2 dstStart hdst)
    let finishMemCPS (mOut : ByteArray)
        (hfm : execMemKernelHi desc hi mem hhi =
          (let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
           have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
           let hi2 := if hd : hasDstUpd = true then
             have hsO1 : Frame.SlotOk hi1 sO := by unfold Frame.SlotOk; rw [hsz1]; exact hsO hd
             Frame.set hi1 sO oEnd hsO1 (hsz1 ▸ hhi)
           else hi1
           have hsz2 : hi2.size = hi.size := by
             dsimp only [hi2]; split <;> simp [Frame.set_size, hsz1]
           match hcf : desc.constFixup? with
           | none => .ok () hi2 mOut
           | some (sC, cVal) =>
             have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
             have hsC0 : sC.toNat * 8 + 7 < hi.size :=
               (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
             have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hsz2]; exact hsC0
             .ok () (Frame.set hi2 sC cVal hsC hhi2) mOut)) : α :=
      let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx iEnd hsIdx hhi
      let hi2 := if hd : hasDstUpd = true then
        have hsO1 : Frame.SlotOk hi1 sO := by unfold Frame.SlotOk; rw [hsz1]; exact hsO hd
        Frame.set hi1 sO oEnd hsO1 (hsz1 ▸ hhi)
      else hi1
      have hsz2 : hi2.size = hi.size := by
        dsimp only [hi2]; split <;> simp [Frame.set_size, hsz1]
      match hcf : desc.constFixup? with
      | none =>
        kOk hi2 mOut (hfm.trans (by dsimp only [hi1, hi2]; split <;> simp_all))
      | some (sC, cVal) =>
        have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
        have hsC0 : sC.toNat * 8 + 7 < hi.size :=
          (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
        have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hsz2]; exact hsC0
        kOk (Frame.set hi2 sC cVal hsC hhi2) mOut
          (hfm.trans (by dsimp only [hi1, hi2]; split <;> simp_all))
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
        let byteLen := nU64 <<< desc.width.shift.toUInt64
        if hov : checkNoOverlapU64 dstStart srcStart byteLen then
          have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
            checkAddrRangeU64_fit hmem (hszEq ▸ hsrc)
          finishMemCPS (runMemCpyU desc.width dstStart srcStart nU64 mem hmem hfitD hfitS)
            (hInvDst.trans (by
              simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2]
              rw [(withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
                src.disp src.sOff?.isSome src.off32 _ _).2 srcStart hsrc]
              exact ite_eq_left hov))
        else kFail hi mem (hInvDst.trans (by
          simp only [hop]; rw [withMemSlotHi_true hT1, ← hv1, hT2]
          rw [(withAddrRangeU64_eq_check sz desc.width i0 nU64 srcBase srcOff
            src.disp src.sOff?.isSome src.off32 _ _).2 srcStart hsrc]
          exact ite_eq_right hov))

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
  unfold withTripCountAfterD
  split
  · cases idx32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · split; exact hT _ _ _; exact hT _ _ _
      · exact hF _
    · simp only [↓reduceIte]
      split
      · split; exact hT _ _ _; exact hT _ _ _
      · exact hF _
  · split; exact hT _ _ _; exact hT _ _ _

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
    unfold execMemKernelCoreCPS
    refine withAddrRangeU64D_eq (fun _ => hFl _) fun dstStart hdst => ?_
    dsimp only
    split
    · split
      · split <;> exact hOk _
      · refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => ?_
        split <;> exact hOk _
    · refine withMemSlotHiD_eq (fun _ => hFl _) fun _ _ _ _ => ?_
      refine withMemOptSlotHiD_eq (fun _ => hFl _) fun _ _ => ?_
      refine withAddrRangeU64D_eq (fun _ => hFl _) fun _ _ => ?_
      split
      · split <;> exact hOk _
      · exact hFl _
  unfold execMemKernelHiCPS
  split
  · refine withMemSlotHiD_eq (fun _ => hFl _) fun i0 hsIdx hTIdx hvIdx => ?_
    split
    · dsimp only
      split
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

end LeanQbe.T.FastInterp
