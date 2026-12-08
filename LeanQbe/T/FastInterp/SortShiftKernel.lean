/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.FuseLive

/-!
# Generic Pure-Lean Keyed `u64` Insertion-Sort Shift Kernel (`LeanQbe.T.FastInterp.SortShiftKernel`)

Standalone M1-clean (zero proof imports, zero `@[extern]`, zero `unsafe`, zero `partial`)
generic stdlib kernel (`subop = 7`) for rotated keyed 64-bit insertion-sort shift loops:
```
do {
  mem64[base + j * 8] = val;
  j = j - 1;
  if (j == 0) break;
  val = mem64[base + (j - 1) * 8];
} while (key < (val >>> sh));
```
Recognizes `kissat_sort_bump_queue` and any generic shifted-key `u64` insertion-sort shift loop.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false

@[expose] public section

/-! ## 1. Descriptor & Up-Front Bounds Guard -/

/-- Verified descriptor for a rotated keyed `u64` insertion-sort shift loop. -/
structure SortShiftDesc where
  sJ : Slot
  sBase : Slot
  sVal : Slot
  sKey : Slot
  sh : UInt8
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- `O(1)` up-front bounds guard: `0 < j0 < 2^61` and `[base, base + (j0 + 1) * 8) ⊆ [0, mem.size)`.
-/
@[inline] def checkSortShiftBounds (j0 base : UInt64) (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz := mem.size.toUInt64
    0 < j0 && j0 < 0x1fffffffffffffff &&
      base ≤ sz && (j0 + (1 : UInt64)) ≤ ((sz - base) >>> 3)
  else
    false

end

public theorem sortShift_addr_ok {base j lim : UInt64} {memSize : Nat}
    (hsz : memSize < USize.size) (hfit : base.toNat + lim.toNat * 8 ≤ memSize)
    (hj : j.toNat < lim.toNat) :
    (base + (j <<< 3)).toUSize.toNat + 7 < memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsh : (j <<< 3).toNat = j.toNat * 8 := by
    have hm : UInt64.toNat 3 % 64 = 3 := by decide
    rw [UInt64.toNat_shiftLeft, hm, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have haddr : (base + (j <<< 3)).toNat = base.toNat + j.toNat * 8 := by
    rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
  have hltU : base.toNat + j.toNat * 8 < USize.size := by omega
  have hU : (base + (j <<< 3)).toUSize.toNat = base.toNat + j.toNat * 8 := by
    rw [UInt64.toNat_toUSize, haddr, Nat.mod_eq_of_lt hltU]
  omega

public theorem sortShiftBounds_props {j0 base : UInt64} {mem : ByteArray}
    (hok : checkSortShiftBounds j0 base mem = true) :
    mem.size < USize.size ∧ 0 < j0.toNat ∧ j0.toNat + 1 < 2 ^ 64 ∧
      base.toNat + (j0.toNat + 1) * 8 ≤ mem.size := by
  by_cases hsz : mem.size < USize.size
  · simp only [checkSortShiftBounds, hsz, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hpos, hcap⟩, hb⟩, hlim⟩
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hszNat : mem.size.toUInt64.toNat = mem.size := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hposN : 0 < j0.toNat := hpos
    have hcapN : j0.toNat < (0x1fffffffffffffff : UInt64).toNat := hcap
    have hcapV : (0x1fffffffffffffff : UInt64).toNat = 0x1fffffffffffffff := by decide
    have hj1 : (j0 + 1).toNat = j0.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by change j0.toNat + 1 < 2 ^ 64; omega)
    have hbN : base.toNat ≤ mem.size := by rw [← hszNat]; exact hb
    have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
    have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat = (mem.size - base.toNat) / 8 := by
      have hm : UInt64.toNat 3 % 64 = 3 := by decide
      rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
    have hlimN : (j0 + 1).toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hlim
    exact ⟨hsz, hposN, by omega, by omega⟩
  · simp [checkSortShiftBounds, hsz] at hok

@[expose] public section

/-! ## 2. Zero-Bounds-Check Pure-Lean `ByteArray` Kernel -/

/-- Tail-recursive zero-bounds-check insertion-sort shift loop over `ByteArray`. -/
def sortShiftCore (base key : UInt64) (sh : UInt8) (lim : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (j val : UInt64) (hjPos : 0 < j.toNat) (hjLt : j.toNat < lim.toNat) :
    UInt64 × ByteArray :=
  let addrJ := base + (j <<< 3)
  let mem1 := st8 mem addrJ.toUSize val (sortShift_addr_ok hsz hfit hjLt) hsz
  have hmem1Sz : mem1.size = mem.size := by
    dsimp only [mem1, st8]; exact ByteArray.size_usetUInt64LE _ _ _ _
  let j1 := j - 1
  if hz : j1 == 0 then
    (0, mem1)
  else
    have hj1Nat : j1.toNat = j.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le j 1 (UInt64.le_iff_toNat_le.mpr
        (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega))]
      rfl
    have hj1Pos : 0 < j1.toNat := by
      have hne : j1 ≠ 0 := fun h => hz (by simp [h])
      have : j1.toNat ≠ 0 := fun h => hne (UInt64.toNat.inj h)
      omega
    let jm1 := j1 - 1
    have hjm1Nat : jm1.toNat = j1.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le j1 1 (UInt64.le_iff_toNat_le.mpr
        (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega))]
      rfl
    have hjm1Lt : jm1.toNat < lim.toNat := by omega
    let addrP := base + (jm1 <<< 3)
    let v := ld8 mem1 addrP.toUSize
      (sortShift_addr_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hfit) hjm1Lt) (hmem1Sz ▸ hsz)
    let k := v >>> sh.toUInt64
    if key < k then
      sortShiftCore base key sh lim mem1 (hmem1Sz ▸ hsz) (hmem1Sz ▸ hfit)
        j1 v hj1Pos (by omega)
    else
      (j1, mem1)
termination_by j.toNat
decreasing_by
  exact hj1Nat.symm ▸ Nat.sub_lt hjPos Nat.one_pos

/-- Pure-Lean zero-bounds-check `sortShiftU64` kernel over `ByteArray`.
Returns `none` iff the `O(1)` up-front bounds check fails; otherwise returns
`some (jFinal, mem')`. -/
@[inline] def sortShiftU64 (j0 base val0 key : UInt64) (sh : UInt8) (mem : ByteArray) :
    Option (UInt64 × ByteArray) :=
  if hok : checkSortShiftBounds j0 base mem then
    have hp := sortShiftBounds_props hok
    have hlimN : (j0 + 1).toNat = j0.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hp.2.2.1]
    some (sortShiftCore base key sh (j0 + 1) mem hp.1 (hlimN ▸ hp.2.2.2)
      j0 val0 hp.2.1 (by omega))
  else
    none

/-- Flat-frame executor for `SortShiftDesc` (ready for `Pack64VM`). -/
@[noinline] def execSortShiftHi (desc : @& SortShiftDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Unit :=
  if hsJ : desc.sJ.toNat * 8 + 7 < hi.size then
    if hsB : desc.sBase.toNat * 8 + 7 < hi.size then
      if hsV : desc.sVal.toNat * 8 + 7 < hi.size then
        if hsK : desc.sKey.toNat * 8 + 7 < hi.size then
          let j0 := Frame.get hi desc.sJ hsJ hhi
          let base := Frame.get hi desc.sBase hsB hhi
          let val0 := Frame.get hi desc.sVal hsV hhi
          let key := Frame.get hi desc.sKey hsK hhi
          if hok : checkSortShiftBounds j0 base mem then
            have hp := sortShiftBounds_props hok
            have hlimN : (j0 + 1).toNat = j0.toNat + 1 := by
              rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt hp.2.2.1]
            let r :=
              sortShiftCore base key desc.sh (j0 + 1) mem hp.1 (hlimN ▸ hp.2.2.2)
                j0 val0 hp.2.1 (by omega)
            let hi' := Frame.set hi desc.sJ r.1 hsJ hhi
            .ok () hi' r.2
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

public theorem execSortShiftHi_fallback_eq {desc : SortShiftDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size}
    (h : execSortShiftHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execSortShiftHi at h
  by_cases hJ : desc.sJ.toNat * 8 + 7 < hi.size <;> simp only [hJ, ↓reduceDIte] at h
  · by_cases hB : desc.sBase.toNat * 8 + 7 < hi.size <;> simp only [hB, ↓reduceDIte] at h
    · by_cases hV : desc.sVal.toNat * 8 + 7 < hi.size <;> simp only [hV, ↓reduceDIte] at h
      · by_cases hK : desc.sKey.toNat * 8 + 7 < hi.size <;> simp only [hK, ↓reduceDIte] at h
        · by_cases hok : checkSortShiftBounds (Frame.get hi desc.sJ hJ hhi)
              (Frame.get hi desc.sBase hB hhi) mem = true <;>
            simp only [hok, ↓reduceDIte] at h <;> cases h <;> exact ⟨rfl, rfl⟩
        · cases h; exact ⟨rfl, rfl⟩
      · cases h; exact ⟨rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

@[inline] def sortSlotByteOkU (hiSz sU : USize) : Bool :=
  sU * 8 + 7 < hiSz

public theorem sortSlotByteOkU_iff {hi : ByteArray} {s : Slot} (hhi : hi.size < USize.size) :
    sortSlotByteOkU hi.usize s.toUSize = true ↔ s.toNat * 8 + 7 < hi.size := by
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
  unfold sortSlotByteOkU
  rw [decide_eq_true_iff, USize.lt_iff_toNat_lt, hadd, hhiU]

/-- Dependent CPS eliminator over `KernelLinOut Unit` (proof-only helper). -/
def sortLinOutDispatch {α : Type} (o : KernelLinOut Unit)
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) : α :=
  @KernelLinOut.casesOn Unit (fun x => o = x → α) o
    (fun u hi' mem' h => by cases u; exact kOk hi' mem' h)
    (fun hi' mem' h => kFail hi' mem' h) rfl

private theorem sortLinOutDispatch_ok {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .ok () hi' mem') :
    kOk hi' mem' h = sortLinOutDispatch o kOk kFail := by
  subst h; rfl

private theorem sortLinOutDispatch_fallback {α : Type} {o : KernelLinOut Unit}
    (kOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .fallback hi' mem') :
    kFail hi' mem' h = sortLinOutDispatch o kOk kFail := by
  subst h; rfl

/-- Zero-allocation, pure-`USize` CPS flat-frame executor for `SortShiftDesc` (`@[inline]` so
the 6-arg `stepPackLimbStdK` calls non-CPS `sortShiftCore` and sibling-tail-calls `runPackedLoop`
with `0` stack growth). -/
@[inline] def execSortShiftHiCPS {α : Type} (desc : @& SortShiftDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execSortShiftHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execSortShiftHi desc hi mem hhi = .fallback hi' mem' → α) :
    α :=
  let hiSz := hi.usize
  if hsJU : sortSlotByteOkU hiSz desc.sJ.toUSize then
    if hsBU : sortSlotByteOkU hiSz desc.sBase.toUSize then
      if hsVU : sortSlotByteOkU hiSz desc.sVal.toUSize then
        if hsKU : sortSlotByteOkU hiSz desc.sKey.toUSize then
          have hsJ : desc.sJ.toNat * 8 + 7 < hi.size := (sortSlotByteOkU_iff hhi).mp hsJU
          have hsB : desc.sBase.toNat * 8 + 7 < hi.size := (sortSlotByteOkU_iff hhi).mp hsBU
          have hsV : desc.sVal.toNat * 8 + 7 < hi.size := (sortSlotByteOkU_iff hhi).mp hsVU
          have hsK : desc.sKey.toNat * 8 + 7 < hi.size := (sortSlotByteOkU_iff hhi).mp hsKU
          let j0 := Frame.get hi desc.sJ hsJ hhi
          let base := Frame.get hi desc.sBase hsB hhi
          let val0 := Frame.get hi desc.sVal hsV hhi
          let key := Frame.get hi desc.sKey hsK hhi
          if hok : checkSortShiftBounds j0 base mem then
            have hp := sortShiftBounds_props hok
            have hlimN : (j0 + 1).toNat = j0.toNat + 1 := by
              rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt hp.2.2.1]
            match hEq : sortShiftCore base key desc.sh (j0 + 1) mem hp.1 (hlimN ▸ hp.2.2.2)
                j0 val0 hp.2.1 (by omega) with
            | (jFinal, mem') =>
              let hi' := Frame.set hi desc.sJ jFinal hsJ hhi
              kOk hi' mem' (by
                unfold execSortShiftHi
                dsimp only [j0, base, val0, key] at hok hEq
                simp only [hsJ, hsB, hsV, hsK, ↓reduceDIte, hok]
                dsimp only [hi']
                rw [hEq])
          else kFail hi mem (by
            unfold execSortShiftHi
            simp only [hsJ, hsB, hsV, hsK, ↓reduceDIte]
            exact dite_eq_right_of_eq_false (eq_false hok))
        else kFail hi mem (by
          have hnK : ¬ desc.sKey.toNat * 8 + 7 < hi.size :=
            fun h => hsKU ((sortSlotByteOkU_iff hhi).mpr h)
          have hsJ := (sortSlotByteOkU_iff hhi).mp hsJU
          have hsB := (sortSlotByteOkU_iff hhi).mp hsBU
          have hsV := (sortSlotByteOkU_iff hhi).mp hsVU
          unfold execSortShiftHi; simp only [hsJ, hsB, hsV, hnK, ↓reduceDIte])
      else kFail hi mem (by
        have hnV : ¬ desc.sVal.toNat * 8 + 7 < hi.size :=
          fun h => hsVU ((sortSlotByteOkU_iff hhi).mpr h)
        have hsJ := (sortSlotByteOkU_iff hhi).mp hsJU
        have hsB := (sortSlotByteOkU_iff hhi).mp hsBU
        unfold execSortShiftHi; simp only [hsJ, hsB, hnV, ↓reduceDIte])
    else kFail hi mem (by
      have hnB : ¬ desc.sBase.toNat * 8 + 7 < hi.size :=
        fun h => hsBU ((sortSlotByteOkU_iff hhi).mpr h)
      have hsJ := (sortSlotByteOkU_iff hhi).mp hsJU
      unfold execSortShiftHi; simp only [hsJ, hnB, ↓reduceDIte])
  else kFail hi mem (by
    have hnJ : ¬ desc.sJ.toNat * 8 + 7 < hi.size :=
      fun h => hsJU ((sortSlotByteOkU_iff hhi).mpr h)
    unfold execSortShiftHi; simp only [hnJ, ↓reduceDIte])

public theorem execSortShiftHiCPS_eq {α : Type} (desc : SortShiftDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execSortShiftHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execSortShiftHi desc hi mem hhi = .fallback hi' mem' → α) :
    execSortShiftHiCPS desc hi mem hhi kOk kFail =
      sortLinOutDispatch (execSortShiftHi desc hi mem hhi) kOk kFail := by
  have hOk := fun {hi' mem'} h => sortLinOutDispatch_ok kOk kFail (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    sortLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execSortShiftHiCPS
  dsimp only
  split
  · split
    · split
      · split
        · split
          · exact hOk _
          · exact hFl _
        · exact hFl _
      · exact hFl _
    · exact hFl _
  · exact hFl _

/-! ## 3. Decidable Structural Pattern Recognizer (`checkSortShiftAt`) -/

/-- Match commutative `addM d, a, b, ~0` where one arg is `key`. -/
@[inline] def sortCommArg? (a b key : Slot) : Option Slot :=
  if a == key && b != key then some b
  else if b == key && a != key then some a
  else none

/-- Check fallthrough or trailing `jmp exitPc` after the `jult` latch of `SortShiftKernel`. -/
@[inline] def sortShiftFallOk (slice : Array Instr) (st : Nat) (exitPc : UInt32) (exitOff : Nat) :
    Bool :=
  exitOff == st + 11 ||
  match slice[st + 11]? with
  | some (.jmp ex2) => ex2 == exitPc
  | _ => false

/-- Recognize a rotated 11/12-op keyed `u64` insertion-sort shift loop at `st`:
```
0:  shlI  tA, sJ, 3, ~0
1:  addM  tA, sBase, tA, ~0     (commutative)
2:  subI  sJ, sJ, 1, ~0
3:  st8   sVal, tA
4:  jeqI  sJ, 0, exitPc
5:  subI  tV, sJ, 1, ~0
6:  shlI  tV, tV, 3, ~0
7:  addM  tV, sBase, tV, ~0     (commutative)
8:  ld8   sVal, tV, ~0
9:  lshrI tK, sVal, sh
10: jult  sKey, tK, hdrPc
11: (either exitOff = st + 11, or `jmp exitPc` at st + 11)
``` -/
def checkSortShiftAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option SortShiftDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 11 ≥ slice.size then none
  else
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?,
          slice[st + 4]?, slice[st + 5]?, slice[st + 6]?, slice[st + 7]?,
          slice[st + 8]?, slice[st + 9]?, slice[st + 10]? with
    | some (.shlI tA0 sJ0 3 0xffffffffffffffff),
      some (.addM tA1 a1 b1 0xffffffffffffffff),
      some (.subI sJ2d sJ2s 1 0xffffffffffffffff),
      some (.st8 sVal3 tA3),
      some (.jeqI sJ4 0 exitPc),
      some (.subI tV5 sJ5 1 0xffffffffffffffff),
      some (.shlI tV6d tV6s 3 0xffffffffffffffff),
      some (.addM tV7d a7 b7 0xffffffffffffffff),
      some (.ld8 sVal8 tV8 0xffffffffffffffff),
      some (.lshrI tK9 sVal9 sh),
      some (.jult sKey10 tK10 backPc) =>
      match sortCommArg? a1 b1 tA0, sortCommArg? a7 b7 tV6d with
      | some sBase1, some sBase7 =>
        if e ≤ exitPc.toNat then
          let exitOff := exitPc.toNat - e
          let fallOk : Bool := sortShiftFallOk slice st exitPc exitOff
          let exitLive := liveIn.getD exitOff #[]
          let pcsOk :=
            fallOk && exitOff < slice.size && backPc.toNat == e + st && exitLive.size == ns
          let regsOk :=
            sJ2d == sJ0 && sJ2s == sJ0 && sJ4 == sJ0 && sJ5 == sJ0 &&
            tA3 == tA1 && sBase7 == sBase1 &&
            tV6s == tV5 && tV8 == tV7d &&
            sVal8 == sVal3 && sVal9 == sVal3 && tK10 == tK9
          let slots : List Slot := [sJ0, sBase1, sVal3, sKey10, tA0, tA1, tV5, tV6d, tV7d, tK9]
          let boundsOk := slots.all (·.toNat < ns)
          let coreDisj :=
            sJ0 != sBase1 && sJ0 != sVal3 && sJ0 != sKey10 &&
            sBase1 != sVal3 && sBase1 != sKey10 && sVal3 != sKey10
          let tmpDisj :=
            tA0 != sJ0 && tA0 != sBase1 && tA0 != sVal3 && tA0 != sKey10 &&
            tA1 != sJ0 && tA1 != sBase1 && tA1 != sVal3 && tA1 != sKey10 &&
            tV5 != sJ0 && tV5 != sBase1 && tV5 != sKey10 &&
            tV6d != sJ0 && tV6d != sBase1 && tV6d != sKey10 &&
            tV7d != sJ0 && tV7d != sBase1 && tV7d != sKey10 &&
            tK9 != sJ0 && tK9 != sBase1 && tK9 != sVal3 && tK9 != sKey10
          let tmps : List Slot := [sVal3, tA0, tA1, tV5, tV6d, tV7d, tK9]
          let deadOk := tmps.all (fun t => !(exitLive.getD t.toNat false))
          if pcsOk && regsOk && boundsOk && coreDisj && tmpDisj && deadOk then
            some {
              sJ := sJ0, sBase := sBase1, sVal := sVal3, sKey := sKey10,
              sh := sh, headerOff := st, exitOff := exitOff
            }
          else none
        else none
      | _, _ => none
    | _, _, _, _, _, _, _, _, _, _, _ => none

/-- Fast linear filter: functions without `st8` cannot contain a `SortShiftKernel`. -/
@[inline] def isSortShiftSeedInstr : Instr → Bool
  | .st8 .. => true
  | _ => false

end

end LeanQbe.T.FastInterp
