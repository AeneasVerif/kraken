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
# Generic Pure-Lean Insertion-Sort Shift & Heap Sift-Up Kernels (`SortShiftKernel`)

Standalone M1-clean (zero proof imports, zero `@[extern]`, zero `unsafe`, zero `partial`)
generic stdlib kernel (`subop = 7`) covering:
1. Rotated keyed 64-bit insertion-sort shift loops (`kissat_sort_bump_queue`):
   ```
   do {
     mem64[base + j * 8] = val;
     j = j - 1;
     if (j == 0) break;
     val = mem64[base + (j - 1) * 8];
   } while (key < (val >>> sh));
   ```
2. Rotated binary max-heap sift-up loops (`heapSiftUp`, `kissat_bubble_up`):
   ```
   while (p > 0) {
     pp = (p - 1) >> 1; pv = hp[pp];
     if (pv >= nvars || sc[pv] >= vsc) break;
     hp[p] = pv; ps[pv] = p; p = pp;
   }
   ```
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

public section

/-! ## 1. Descriptor & Up-Front Bounds Guard -/

/-- Verified descriptor for a rotated binary max-heap sift-up loop (`kissat_bubble_up`). -/
structure HeapSiftUpDesc where
  sP : Slot
  sPp : Slot
  sPv : Slot
  sHp : Slot
  sPs : Slot
  sSc : Slot
  sNvars : Slot
  sVsc : Slot
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified descriptor for `subop = 7` (`SortShiftKernel` / `heapSiftUp`). -/
structure SortShiftDesc where
  sJ : Slot
  sBase : Slot
  sVal : Slot
  sKey : Slot
  sh : UInt8
  headerOff : Nat
  exitOff : Nat
  heapSiftUp? : Option HeapSiftUpDesc := none
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Wrap a `HeapSiftUpDesc` into `SortShiftDesc` (`sh = 0xff` tag). -/
@[expose, inline] def SortShiftDesc.ofHeapSiftUp (h : HeapSiftUpDesc) : SortShiftDesc :=
  { sJ := h.sPp, sBase := h.sHp, sVal := h.sP, sKey := h.sPv, sh := 0xff,
    headerOff := h.headerOff, exitOff := h.exitOff, heapSiftUp? := some h }

/-- `O(1)` up-front bounds guard: `0 < j0 < 2^61` and `[base, base + (j0 + 1) * 8) ⊆ [0, mem.size)`.
-/
@[inline] def checkSortShiftBounds (j0 base : UInt64) (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz := mem.size.toUInt64
    0 < j0 && j0 < 0x1fffffffffffffff &&
      base ≤ sz && (j0 + (1 : UInt64)) ≤ ((sz - base) >>> 3)
  else
    false

/-- Exclusive upper bound `max(p0, pp0) + 1` on `u32` `hp` indices touched during `heapSiftUp`. -/
@[inline] def heapLimU64 (p0 pp0 : UInt64) : UInt64 :=
  (if p0 < pp0 then pp0 else p0) + 1

/-- `O(1)` up-front bounds guard for `HeapSiftUpDesc`:
`p0, pp0 ≤ 2^32 - 1`, `pv0 < nvars < 2^61`, `[hp, hp + max(p0, pp0) * 4 + 4) ⊆ [0, mem.size)`,
`[ps, ps + nvars * 4) ⊆ [0, mem.size)`, and `[sc, sc + nvars * 8) ⊆ [0, mem.size)`. -/
@[inline] def checkHeapSiftUpBounds (p0 pp0 pv0 hp ps sc nvars : UInt64)
    (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz := mem.size.toUInt64
    let hpLim := heapLimU64 p0 pp0
    p0 ≤ 0xffffffff && pp0 ≤ 0xffffffff &&
      pv0 < nvars && nvars < 0x1fffffffffffffff &&
      hp ≤ sz && hpLim ≤ ((sz - hp) >>> 2) &&
      ps ≤ sz && nvars ≤ ((sz - ps) >>> 2) &&
      sc ≤ sz && nvars ≤ ((sz - sc) >>> 3)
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

public theorem heapSiftUp_addr4_ok {base idx lim : UInt64} {memSize : Nat}
    (hsz : memSize < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ memSize)
    (hidx : idx.toNat < lim.toNat) :
    (base + (idx <<< 2)).toUSize.toNat + 3 < memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsh : (idx <<< 2).toNat = idx.toNat * 4 := by
    have hm : UInt64.toNat 2 % 64 = 2 := by decide
    rw [UInt64.toNat_shiftLeft, hm, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have haddr : (base + (idx <<< 2)).toNat = base.toNat + idx.toNat * 4 := by
    rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
  have hltU : base.toNat + idx.toNat * 4 < USize.size := by omega
  have hU : (base + (idx <<< 2)).toUSize.toNat = base.toNat + idx.toNat * 4 := by
    rw [UInt64.toNat_toUSize, haddr, Nat.mod_eq_of_lt hltU]
  omega

public theorem heapSiftUpBounds_props {p0 pp0 pv0 hp ps sc nvars : UInt64} {mem : ByteArray}
    (hok : checkHeapSiftUpBounds p0 pp0 pv0 hp ps sc nvars mem = true) :
    let hpLim := heapLimU64 p0 pp0
    mem.size < USize.size ∧
      hp.toNat + hpLim.toNat * 4 ≤ mem.size ∧
      ps.toNat + nvars.toNat * 4 ≤ mem.size ∧
      sc.toNat + nvars.toNat * 8 ≤ mem.size ∧
      p0.toNat < hpLim.toNat ∧
      pp0.toNat < hpLim.toNat ∧
      pp0.toNat ≤ 0xffffffff ∧
      pv0.toNat < nvars.toNat := by
  by_cases hsz : mem.size < USize.size
  · simp only [checkHeapSiftUpBounds, hsz, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp32, hpp32⟩, hpvLt⟩, hnvCap⟩, hHpB⟩, hHpL⟩, hPsB⟩, hPsL⟩, hScB⟩, hScL⟩
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hszNat : mem.size.toUInt64.toNat = mem.size := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hp32N : p0.toNat ≤ 0xffffffff := by
      have : p0.toNat ≤ (0xffffffff : UInt64).toNat := hp32
      have hv : (0xffffffff : UInt64).toNat = 0xffffffff := by decide
      omega
    have hpp32N : pp0.toNat ≤ 0xffffffff := by
      have : pp0.toNat ≤ (0xffffffff : UInt64).toNat := hpp32
      have hv : (0xffffffff : UInt64).toNat = 0xffffffff := by decide
      omega
    have hmax32 : (if p0 < pp0 then pp0 else p0).toNat ≤ 0xffffffff := by
      split <;> assumption
    have hlimNat : (heapLimU64 p0 pp0).toNat = (if p0 < pp0 then pp0 else p0).toNat + 1 := by
      unfold heapLimU64
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by change _ + 1 < 2 ^ 64; omega)
    have hpLtLim : p0.toNat < (heapLimU64 p0 pp0).toNat := by
      rw [hlimNat]
      by_cases hlt : p0 < pp0
      · have hltN : p0.toNat < pp0.toNat := hlt
        simp only [hlt, ↓reduceIte]; omega
      · simp only [hlt, ↓reduceIte]; omega
    have hppLtLim : pp0.toNat < (heapLimU64 p0 pp0).toNat := by
      rw [hlimNat]
      by_cases hlt : p0 < pp0
      · simp only [hlt, ↓reduceIte]; omega
      · have hgeN : ¬ p0.toNat < pp0.toNat := hlt
        simp only [hlt, ↓reduceIte]; omega
    have hHpSub : (mem.size.toUInt64 - hp).toNat = mem.size - hp.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hHpB, hszNat]
    have hHpShr : ((mem.size.toUInt64 - hp) >>> 2).toNat = (mem.size - hp.toNat) / 4 := by
      have hm : UInt64.toNat 2 % 64 = 2 := by decide
      rw [UInt64.toNat_shiftRight, hm, hHpSub]; simp [Nat.shiftRight_eq_div_pow]
    have hPsSub : (mem.size.toUInt64 - ps).toNat = mem.size - ps.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hPsB, hszNat]
    have hPsShr : ((mem.size.toUInt64 - ps) >>> 2).toNat = (mem.size - ps.toNat) / 4 := by
      have hm : UInt64.toNat 2 % 64 = 2 := by decide
      rw [UInt64.toNat_shiftRight, hm, hPsSub]; simp [Nat.shiftRight_eq_div_pow]
    have hScSub : (mem.size.toUInt64 - sc).toNat = mem.size - sc.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hScB, hszNat]
    have hScShr : ((mem.size.toUInt64 - sc) >>> 3).toNat = (mem.size - sc.toNat) / 8 := by
      have hm : UInt64.toNat 3 % 64 = 3 := by decide
      rw [UInt64.toNat_shiftRight, hm, hScSub]; simp [Nat.shiftRight_eq_div_pow]
    have hHpBN : hp.toNat ≤ mem.size := by rw [← hszNat]; exact hHpB
    have hPsBN : ps.toNat ≤ mem.size := by rw [← hszNat]; exact hPsB
    have hScBN : sc.toNat ≤ mem.size := by rw [← hszNat]; exact hScB
    have hHpLN : (heapLimU64 p0 pp0).toNat ≤ ((mem.size.toUInt64 - hp) >>> 2).toNat := hHpL
    have hPsLN : nvars.toNat ≤ ((mem.size.toUInt64 - ps) >>> 2).toNat := hPsL
    have hScLN : nvars.toNat ≤ ((mem.size.toUInt64 - sc) >>> 3).toNat := hScL
    have hpvLtN : pv0.toNat < nvars.toNat := hpvLt
    exact ⟨hsz, by omega, by omega, by omega, hpLtLim, hppLtLim, hpp32N, hpvLtN⟩
  · simp [checkHeapSiftUpBounds, hsz] at hok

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
@[inline] private def sortShiftU64 (j0 base val0 key : UInt64) (sh : UInt8) (mem : ByteArray) :
    Option (UInt64 × ByteArray) :=
  if hok : checkSortShiftBounds j0 base mem then
    have hp := sortShiftBounds_props hok
    have hlimN : (j0 + 1).toNat = j0.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hp.2.2.1]
    some (sortShiftCore base key sh (j0 + 1) mem hp.1 (hlimN ▸ hp.2.2.2)
      j0 val0 hp.2.1 (by omega))
  else
    none

/-- Tail-recursive zero-bounds-check binary max-heap sift-up loop over `ByteArray`.
Terminates structurally on `pp.toNat` (`((pp - 1) >>> 1).toNat < pp.toNat` for `pp ≠ 0`) with
zero fuel and zero runtime memory bounds branches. -/
def heapSiftUpCore (hp ps sc nvars vsc hpLim : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hHpFit : hp.toNat + hpLim.toNat * 4 ≤ mem.size)
    (hPsFit : ps.toNat + nvars.toNat * 4 ≤ mem.size)
    (hScFit : sc.toNat + nvars.toNat * 8 ≤ mem.size)
    (p pp pv : UInt64)
    (hpLt : p.toNat < hpLim.toNat)
    (hppLt : pp.toNat < hpLim.toNat)
    (hpp32 : pp.toNat ≤ 0xffffffff)
    (hpvLt : pv.toNat < nvars.toNat) :
    UInt64 × ByteArray :=
  let addrSc := sc + (pv <<< 3)
  let psc := ld8 mem addrSc.toUSize (sortShift_addr_ok hsz hScFit hpvLt) hsz
  if vsc ≤ psc then
    (p, mem)
  else
    let addrHp := hp + (p <<< 2)
    let mem1 := st4 mem addrHp.toUSize pv (heapSiftUp_addr4_ok hsz hHpFit hpLt) hsz
    have hmem1Sz : mem1.size = mem.size := by
      dsimp only [mem1, st4]; exact ByteArray.size_usetUInt32LE _ _ _ _
    let addrPs := ps + (pv <<< 2)
    let mem2 := st4 mem1 addrPs.toUSize p
      (heapSiftUp_addr4_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hPsFit) hpvLt) (hmem1Sz ▸ hsz)
    have hmem2Sz : mem2.size = mem.size := by
      refine Eq.trans ?_ hmem1Sz
      dsimp only [mem2, st4]; exact ByteArray.size_usetUInt32LE _ _ _ _
    if hz : pp == 0 then
      (0, mem2)
    else
      have hppPos : 0 < pp.toNat := by
        have hne : pp ≠ 0 := fun h => hz (by simp [h])
        have : pp.toNat ≠ 0 := fun h => hne (UInt64.toNat.inj h)
        omega
      let ppm1 := pp - 1
      have hppm1Nat : ppm1.toNat = pp.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le pp 1 (UInt64.le_iff_toNat_le.mpr
          (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega))]
        rfl
      let pp' := ppm1 >>> 1
      have hpp'Nat : pp'.toNat = (pp.toNat - 1) / 2 := by
        have hm : UInt64.toNat 1 % 64 = 1 := by decide
        rw [UInt64.toNat_shiftRight, hm, hppm1Nat, Nat.shiftRight_eq_div_pow]
      have hpp'LtPp : pp'.toNat < pp.toNat := by omega
      have hpp'LtLim : pp'.toNat < hpLim.toNat := by omega
      let addrHp' := hp + (pp' <<< 2)
      let pv' := ld4 mem2 addrHp'.toUSize
        (heapSiftUp_addr4_ok (hmem2Sz ▸ hsz) (hmem2Sz ▸ hHpFit) hpp'LtLim) (hmem2Sz ▸ hsz)
      if hge : nvars ≤ pv' then
        (pp, mem2)
      else
        have hpv'Lt : pv'.toNat < nvars.toNat := by
          have : ¬ nvars.toNat ≤ pv'.toNat := fun h => hge (UInt64.le_iff_toNat_le.mpr h)
          omega
        heapSiftUpCore hp ps sc nvars vsc hpLim mem2
          (hmem2Sz ▸ hsz) (hmem2Sz ▸ hHpFit) (hmem2Sz ▸ hPsFit) (hmem2Sz ▸ hScFit)
          pp pp' pv' hppLt hpp'LtLim (by omega) hpv'Lt
termination_by pp.toNat
decreasing_by
  exact hpp'LtPp

end

@[inline] private def sortSlotByteOkU (hiSz sU : USize) : Bool :=
  sU * 8 + 7 < hiSz

private theorem sortSlotByteOkU_iff {hi : ByteArray} {s : Slot} (hhi : hi.size < USize.size) :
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

/-- Combined `USize` frame-slot bounds check for all 8 slots of `HeapSiftUpDesc`. -/
@[inline] public def heapSlotsByteOkU (hiSz : USize) (d : @& HeapSiftUpDesc) : Bool :=
  sortSlotByteOkU hiSz d.sP.toUSize &&
  sortSlotByteOkU hiSz d.sPp.toUSize &&
  sortSlotByteOkU hiSz d.sPv.toUSize &&
  sortSlotByteOkU hiSz d.sHp.toUSize &&
  sortSlotByteOkU hiSz d.sPs.toUSize &&
  sortSlotByteOkU hiSz d.sSc.toUSize &&
  sortSlotByteOkU hiSz d.sNvars.toUSize &&
  sortSlotByteOkU hiSz d.sVsc.toUSize

public theorem heapSlotsByteOkU_props {hi : ByteArray} {d : HeapSiftUpDesc}
    (hhi : hi.size < USize.size) (hok : heapSlotsByteOkU hi.usize d = true) :
    d.sP.toNat * 8 + 7 < hi.size ∧
    d.sPp.toNat * 8 + 7 < hi.size ∧
    d.sPv.toNat * 8 + 7 < hi.size ∧
    d.sHp.toNat * 8 + 7 < hi.size ∧
    d.sPs.toNat * 8 + 7 < hi.size ∧
    d.sSc.toNat * 8 + 7 < hi.size ∧
    d.sNvars.toNat * 8 + 7 < hi.size ∧
    d.sVsc.toNat * 8 + 7 < hi.size := by
  unfold heapSlotsByteOkU at hok
  simp only [Bool.and_eq_true, sortSlotByteOkU_iff hhi] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

@[expose] public section

/-- Flat-frame executor for `HeapSiftUpDesc`. -/
@[noinline] def execHeapSiftUpHi (d : @& HeapSiftUpDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Unit :=
  if hsU : heapSlotsByteOkU hi.usize d then
    have hs := heapSlotsByteOkU_props hhi hsU
    let p0 := Frame.get hi d.sP hs.1 hhi
    let pp0 := Frame.get hi d.sPp hs.2.1 hhi
    let pv0 := Frame.get hi d.sPv hs.2.2.1 hhi
    let vHp := Frame.get hi d.sHp hs.2.2.2.1 hhi
    let vPs := Frame.get hi d.sPs hs.2.2.2.2.1 hhi
    let vSc := Frame.get hi d.sSc hs.2.2.2.2.2.1 hhi
    let vNvars := Frame.get hi d.sNvars hs.2.2.2.2.2.2.1 hhi
    let vVsc := Frame.get hi d.sVsc hs.2.2.2.2.2.2.2 hhi
    if hok : checkHeapSiftUpBounds p0 pp0 pv0 vHp vPs vSc vNvars mem then
      have hp := heapSiftUpBounds_props hok
      let r := heapSiftUpCore vHp vPs vSc vNvars vVsc (heapLimU64 p0 pp0) mem
        hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
        p0 pp0 pv0 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2
      let hi' := Frame.set hi d.sPp r.1 hs.2.1 hhi
      .ok () hi' r.2
    else .fallback hi mem
  else .fallback hi mem

private theorem execHeapSiftUpHi_fallback_eq {d : HeapSiftUpDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size}
    (h : execHeapSiftUpHi d hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execHeapSiftUpHi at h
  by_cases hsU : heapSlotsByteOkU hi.usize d = true <;> simp only [hsU, ↓reduceDIte] at h
  · split at h <;> cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

/-- Flat-frame executor for `SortShiftDesc` (ready for `Pack64VM`). -/
@[noinline] def execSortShiftHi (desc : @& SortShiftDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Unit :=
  match desc.heapSiftUp? with
  | some h => execHeapSiftUpHi h hi mem hhi
  | none =>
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
  cases hMode : desc.heapSiftUp? with
  | some hd =>
    simp only [hMode] at h
    exact execHeapSiftUpHi_fallback_eq h
  | none =>
    simp only [hMode] at h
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

end

/-- Dependent CPS eliminator over `KernelLinOut Unit` (proof-only helper). -/
@[expose] public def sortLinOutDispatch {α : Type} (o : KernelLinOut Unit)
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

/-- Zero-allocation CPS flat-frame executor for `HeapSiftUpDesc`. -/
@[inline] private def execHeapSiftUpHiCPS {α : Type} (d : @& HeapSiftUpDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execHeapSiftUpHi d hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execHeapSiftUpHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsU : heapSlotsByteOkU hi.usize d then
    have hs := heapSlotsByteOkU_props hhi hsU
    let p0 := Frame.get hi d.sP hs.1 hhi
    let pp0 := Frame.get hi d.sPp hs.2.1 hhi
    let pv0 := Frame.get hi d.sPv hs.2.2.1 hhi
    let vHp := Frame.get hi d.sHp hs.2.2.2.1 hhi
    let vPs := Frame.get hi d.sPs hs.2.2.2.2.1 hhi
    let vSc := Frame.get hi d.sSc hs.2.2.2.2.2.1 hhi
    let vNvars := Frame.get hi d.sNvars hs.2.2.2.2.2.2.1 hhi
    let vVsc := Frame.get hi d.sVsc hs.2.2.2.2.2.2.2 hhi
    if hok : checkHeapSiftUpBounds p0 pp0 pv0 vHp vPs vSc vNvars mem then
      have hp := heapSiftUpBounds_props hok
      match hEq : heapSiftUpCore vHp vPs vSc vNvars vVsc (heapLimU64 p0 pp0) mem
          hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
          p0 pp0 pv0 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 with
      | (ppFinal, mem') =>
        let hi' := Frame.set hi d.sPp ppFinal hs.2.1 hhi
        kOk hi' mem' (by
          unfold execHeapSiftUpHi
          dsimp only [p0, pp0, pv0, vHp, vPs, vSc, vNvars, vVsc] at hok hEq
          simp only [hsU, ↓reduceDIte, hok]
          dsimp only [hi']
          rw [hEq])
    else kFail hi mem (by
      unfold execHeapSiftUpHi
      dsimp only [p0, pp0, pv0, vHp, vPs, vSc, vNvars] at hok
      simp only [hsU, ↓reduceDIte]
      exact dite_eq_right_of_eq_false (eq_false hok))
  else kFail hi mem (by
    unfold execHeapSiftUpHi
    exact dite_eq_right_of_eq_false (eq_false hsU))

/-- Zero-allocation, pure-`USize` CPS flat-frame executor for `SortShiftDesc` (`@[inline]` so
the 6-arg `stepPackLimbStdK` calls non-CPS `sortShiftCore` / `heapSiftUpCore` and sibling-tail-calls
`runPackedLoop` with `0` stack growth). -/
@[inline] public def execSortShiftHiCPS {α : Type} (desc : @& SortShiftDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execSortShiftHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execSortShiftHi desc hi mem hhi = .fallback hi' mem' → α) :
    α :=
  match hMode : desc.heapSiftUp? with
  | some hd =>
    execHeapSiftUpHiCPS hd hi mem hhi
      (fun hi' mem' h => kOk hi' mem' (by unfold execSortShiftHi; simp only [hMode, h]))
      (fun hi' mem' h => kFail hi' mem' (by unfold execSortShiftHi; simp only [hMode, h]))
  | none =>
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
                  simp only [hMode, hsJ, hsB, hsV, hsK, ↓reduceDIte, hok]
                  dsimp only [hi']
                  rw [hEq])
            else kFail hi mem (by
              unfold execSortShiftHi
              simp only [hMode, hsJ, hsB, hsV, hsK, ↓reduceDIte]
              exact dite_eq_right_of_eq_false (eq_false hok))
          else kFail hi mem (by
            have hnK : ¬ desc.sKey.toNat * 8 + 7 < hi.size :=
              fun h => hsKU ((sortSlotByteOkU_iff hhi).mpr h)
            have hsJ := (sortSlotByteOkU_iff hhi).mp hsJU
            have hsB := (sortSlotByteOkU_iff hhi).mp hsBU
            have hsV := (sortSlotByteOkU_iff hhi).mp hsVU
            unfold execSortShiftHi; simp only [hMode, hsJ, hsB, hsV, hnK, ↓reduceDIte])
        else kFail hi mem (by
          have hnV : ¬ desc.sVal.toNat * 8 + 7 < hi.size :=
            fun h => hsVU ((sortSlotByteOkU_iff hhi).mpr h)
          have hsJ := (sortSlotByteOkU_iff hhi).mp hsJU
          have hsB := (sortSlotByteOkU_iff hhi).mp hsBU
          unfold execSortShiftHi; simp only [hMode, hsJ, hsB, hnV, ↓reduceDIte])
      else kFail hi mem (by
        have hnB : ¬ desc.sBase.toNat * 8 + 7 < hi.size :=
          fun h => hsBU ((sortSlotByteOkU_iff hhi).mpr h)
        have hsJ := (sortSlotByteOkU_iff hhi).mp hsJU
        unfold execSortShiftHi; simp only [hMode, hsJ, hnB, ↓reduceDIte])
    else kFail hi mem (by
      have hnJ : ¬ desc.sJ.toNat * 8 + 7 < hi.size :=
        fun h => hsJU ((sortSlotByteOkU_iff hhi).mpr h)
      unfold execSortShiftHi; simp only [hMode, hnJ, ↓reduceDIte])

public theorem execSortShiftHiCPS_eq {α : Type} (desc : SortShiftDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execSortShiftHi desc hi mem hhi = .ok () hi' mem' → α)
    (kFail : (hi' mem' : ByteArray) → execSortShiftHi desc hi mem hhi = .fallback hi' mem' → α) :
    execSortShiftHiCPS desc hi mem hhi kOk kFail =
      sortLinOutDispatch (execSortShiftHi desc hi mem hhi) kOk kFail := by
  have hOk := fun {hi' mem'} h => sortLinOutDispatch_ok kOk kFail (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    sortLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execSortShiftHiCPS execHeapSiftUpHiCPS
  dsimp only
  split
  · split
    · split
      · exact hOk _
      · exact hFl _
    · exact hFl _
  · split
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

@[expose] public section

/-! ## 3. Decidable Structural Pattern Recognizer (`checkSortShiftAt`) -/

/-- Match commutative `addM d, a, b, ~0` where one arg is `key`. -/
@[inline] def sortCommArg? (a b key : Slot) : Option Slot :=
  if a == key && b != key then some b
  else if b == key && a != key then some a
  else none

end

@[inline] private def ssShlI3 : Option Instr → Option (Slot × Slot)
  | some (.shlI d a s m) => if s == 3 && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none
@[inline] private def ssAddM64 : Option Instr → Option (Slot × Slot × Slot)
  | some (.addM d a b m) => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
@[inline] private def ssDec1? : Option Instr → Option (Slot × Slot × UInt64)
  | some (.subI d a k m) => if k == 1 then some (d, a, m) else none
  | some (.addI d a imm m) =>
    if imm == m && (m == 0xffffffff || m == 0xffffffffffffffff) then some (d, a, m) else none
  | _ => none
@[inline] private def ssSt8 : Option Instr → Option (Slot × Slot)
  | some (.st8 v a) => some (v, a) | _ => none
@[inline] private def ssJeqI0 : Option Instr → Option (Slot × UInt32)
  | some (.jeqI a imm t) => if imm == 0 then some (a, t) else none | _ => none
@[inline] private def ssLd8_64 : Option Instr → Option (Slot × Slot)
  | some (.ld8 d a m) => if m == 0xffffffffffffffff then some (d, a) else none | _ => none
@[inline] private def ssLshrI : Option Instr → Option (Slot × Slot × UInt8)
  | some (.lshrI d a s) => some (d, a, s) | _ => none
@[inline] private def ssLshrI1 : Option Instr → Option (Slot × Slot)
  | some (.lshrI d a s) => if s == 1 then some (d, a) else none | _ => none
@[inline] private def ssJult : Option Instr → Option (Slot × Slot × UInt32)
  | some (.jult a b t) => some (a, b, t) | _ => none
@[inline] private def ssLd8x0 : Option Instr → Option (Slot × Slot × Slot)
  | some (.ld8x d b i dp m) =>
    if dp == 0 && m == 0xffffffffffffffff then some (d, b, i) else none
  | _ => none
@[inline] private def ssLd4x0 : Option Instr → Option (Slot × Slot × Slot)
  | some (.ld4x d b i dp m) => if dp == 0 && m == 0xffffffff then some (d, b, i) else none
  | _ => none
@[inline] private def ssSt4x0 : Option Instr → Option (Slot × Slot × Slot)
  | some (.st4x v b i dp) => if dp == 0 then some (v, b, i) else none | _ => none
@[inline] private def ssJuge : Option Instr → Option (Slot × Slot × UInt32)
  | some (.juge a b t) => some (a, b, t) | _ => none
@[inline] private def ssMov : Option Instr → Option (Slot × Slot)
  | some (.mov d a) => some (d, a) | _ => none
@[inline] private def ssJmp : Option Instr → Option UInt32
  | some (.jmp t) => some t | _ => none

/-- Check fallthrough or trailing `jmp exitPc` after a rotated loop / restore block. -/
@[inline] public def sortShiftFallOk (slice : Array Instr) (st : Nat) (exitPc : UInt32)
    (exitOff : Nat) : Bool :=
  exitOff == st + 11 || ssJmp slice[st + 11]? == some exitPc

/-- Check fallthrough or trailing `jmp exitPc` after the `mov sPp, sP` restore block. -/
@[inline] public def heapRestoreFallOk (slice : Array Instr) (restoreOff : Nat)
    (exitPc : UInt32) (exitOff : Nat) : Bool :=
  exitOff == restoreOff + 1 || ssJmp slice[restoreOff + 1]? == some exitPc

/-- Recognize a rotated 11/12-op keyed `u64` insertion-sort shift loop at `st`. -/
public def checkSortShiftInsAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option SortShiftDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 11 ≥ slice.size then none
  else
    ssShlI3 slice[st]? >>= fun (tA0, sJ0) =>
    ssAddM64 slice[st + 1]? >>= fun (tA1, a1, b1) =>
    ssDec1? slice[st + 2]? >>= fun (sJ2d, sJ2s, m2) =>
    ssSt8 slice[st + 3]? >>= fun (sVal3, tA3) =>
    ssJeqI0 slice[st + 4]? >>= fun (sJ4, exitPc) =>
    ssDec1? slice[st + 5]? >>= fun (tV5, sJ5, m5) =>
    ssShlI3 slice[st + 6]? >>= fun (tV6d, tV6s) =>
    ssAddM64 slice[st + 7]? >>= fun (tV7d, a7, b7) =>
    ssLd8_64 slice[st + 8]? >>= fun (sVal8, tV8) =>
    ssLshrI slice[st + 9]? >>= fun (tK9, sVal9, sh) =>
    ssJult slice[st + 10]? >>= fun (sKey10, tK10, backPc) =>
    sortCommArg? a1 b1 tA0 >>= fun sBase1 =>
    sortCommArg? a7 b7 tV6d >>= fun sBase7 =>
    if m2 == 0xffffffffffffffff && m5 == 0xffffffffffffffff && e ≤ exitPc.toNat then
      let exitOff := exitPc.toNat - e
      let fallOk : Bool := sortShiftFallOk slice st exitPc exitOff
      let exitLive := liveIn.getD exitOff #[]
      let pcsOk :=
        fallOk && exitOff < slice.size && backPc.toNat == e + st && exitLive.size == ns
      let regsOk :=
        sJ2d == sJ0 && sJ2s == sJ0 && sJ4 == sJ0 && sJ5 == sJ0 &&
        tA3 == tA1 && sBase7 == sBase1 &&
        tV6s == tV5 && tV8 == tV7d &&
        sVal8 == sVal3 && sVal9 == sVal3 && tK10 == tK9 && sh < 64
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
        some { sJ := sJ0, sBase := sBase1, sVal := sVal3, sKey := sKey10,
               sh := sh, headerOff := st, exitOff := exitOff }
      else none
    else none

/-- Recognize a rotated 12-op binary max-heap sift-up loop (`kissat_bubble_up`) at `st`. -/
public def checkHeapSiftUpAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option HeapSiftUpDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 11 ≥ slice.size then none
  else
    ssLd8x0 slice[st]? >>= fun (tSc0, sSc0, sPv0) =>
    ssJuge slice[st + 1]? >>= fun (tSc1, sVsc1, restorePc) =>
    ssSt4x0 slice[st + 2]? >>= fun (sPv2, sHp2, sP2) =>
    ssSt4x0 slice[st + 3]? >>= fun (sP3, sPs3, sPv3) =>
    ssJeqI0 slice[st + 4]? >>= fun (sPp4, exitPc) =>
    ssDec1? slice[st + 5]? >>= fun (tSub5, sPp5, subMask) =>
    ssLshrI1 slice[st + 6]? >>= fun (tNext6, tSub6) =>
    ssLd4x0 slice[st + 7]? >>= fun (sPv7, sHp7, tNext7) =>
    ssJuge slice[st + 8]? >>= fun (sPv8, sNvars8, exitPc2) =>
    ssMov slice[st + 9]? >>= fun (sP9, sPp9) =>
    ssMov slice[st + 10]? >>= fun (sPp10, tNext10) =>
    ssJmp slice[st + 11]? >>= fun backPc =>
    if e ≤ restorePc.toNat && e ≤ exitPc.toNat then
      let restoreOff := restorePc.toNat - e
      let exitOff := exitPc.toNat - e
      ssMov slice[restoreOff]? >>= fun (sPpR, sPR) =>
      let exitLive := liveIn.getD exitOff #[]
      let pcsOk :=
        exitPc2 == exitPc && backPc.toNat == e + st &&
        restoreOff < slice.size && exitOff < slice.size &&
        heapRestoreFallOk slice restoreOff exitPc exitOff && exitLive.size == ns
      let maskOk := subMask == 0xffffffff || subMask == 0xffffffffffffffff
      let regsOk :=
        tSc1 == tSc0 &&
        sPv2 == sPv0 && sPv3 == sPv0 && sPv7 == sPv0 && sPv8 == sPv0 &&
        sP3 == sP2 && sP9 == sP2 && sPR == sP2 && sHp7 == sHp2 &&
        sPp5 == sPp4 && sPp9 == sPp4 && sPp10 == sPp4 && sPpR == sPp4 &&
        tSub6 == tSub5 && tNext7 == tNext6 && tNext10 == tNext6
      let slots : List Slot :=
        [sP2, sPp4, sPv0, sHp2, sPs3, sSc0, sNvars8, sVsc1, tSc0, tSub5, tNext6]
      let boundsOk := slots.all (·.toNat < ns)
      let written : List Slot := [sP2, sPp4, sPv0, tSc0, tSub5, tNext6]
      let ro : List Slot := [sHp2, sPs3, sSc0, sNvars8, sVsc1]
      let roDisj := written.all (fun w => ro.all (fun r => w != r))
      let coreDisj :=
        sP2 != sPp4 && sP2 != sPv0 && sPp4 != sPv0 &&
        tSc0 != sP2 && tSc0 != sPp4 && tSc0 != sPv0 &&
        tSub5 != sPp4 && tNext6 != sP2 && tNext6 != sPp4 && tNext6 != sPv0
      let deadSlots : List Slot := [sP2, sPv0, tSc0, tSub5, tNext6]
      let deadOk := deadSlots.all (fun t => !(exitLive.getD t.toNat false))
      if pcsOk && maskOk && regsOk && boundsOk && roDisj && coreDisj && deadOk then
        some { sP := sP2, sPp := sPp4, sPv := sPv0, sHp := sHp2, sPs := sPs3, sSc := sSc0,
               sNvars := sNvars8, sVsc := sVsc1, headerOff := st, exitOff := exitOff }
      else none
    else none

/-- Recognize either a keyed `u64` insertion-sort shift loop or a binary-heap sift-up loop at
`st`. -/
@[expose] public def checkSortShiftAt (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (st : Nat) : Option SortShiftDesc :=
  match checkSortShiftInsAt fn slice liveIn st with
  | some d => some d
  | none => (checkHeapSiftUpAt fn slice liveIn st).map SortShiftDesc.ofHeapSiftUp

/-- Fast linear filter: functions without `st8` or `ld8x` cannot contain a `SortShiftKernel`. -/
@[inline] public def isSortShiftSeedInstr : Instr → Bool
  | .st8 .. | .ld8x .. => true
  | _ => false

private theorem ss_none {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) : P :=
  nomatch h
private theorem ss_ite_none {c : Bool} {α : Type} {e : Option α} {r : α}
    (h : (if c then none else e) = some r) : c = false ∧ e = some r := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩
private theorem ss_ite_bind {c : Bool} {α : Type} {t : Option α} {r : α}
    (h : (if c then t else none) = some r) : c = true ∧ t = some r := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩
private theorem ss_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
private theorem ss_b1 {α β : Type} {o : Option α} {f : α → Option β} {y : β} {R : Prop}
    (h : (o >>= f) = some y) (k : ∀ a, o = some a → f a = some y → R) : R := by
  cases o with | none => cases h | some a => exact k a rfl h
private theorem ss_b2 {α₁ α₂ β : Type} {o : Option (α₁ × α₂)} {f : α₁ × α₂ → Option β}
    {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂, o = some (a₁, a₂) → f (a₁, a₂) = some y → R) : R := by
  cases o with | none => cases h | some p => rcases p with ⟨a₁, a₂⟩; exact k a₁ a₂ rfl h
private theorem ss_b3 {α₁ α₂ α₃ β : Type} {o : Option (α₁ × α₂ × α₃)}
    {f : α₁ × α₂ × α₃ → Option β} {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂ a₃, o = some (a₁, a₂, a₃) → f (a₁, a₂, a₃) = some y → R) : R := by
  cases o with | none => cases h | some p => rcases p with ⟨a₁, a₂, a₃⟩; exact k a₁ a₂ a₃ rfl h

private theorem ssShlI3_eq {o : Option Instr} {d a : Slot} (h : ssShlI3 o = some (d, a)) :
    o = some (.shlI d a 3 0xffffffffffffffff) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> try exact ss_none h
  obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩; rfl
private theorem ssAddM64_eq {o : Option Instr} {d a b : Slot} (h : ssAddM64 o = some (d, a, b)) :
    o = some (.addM d a b 0xffffffffffffffff) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> try exact ss_none h
  obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; rw [beq_iff_eq.mp hc]
private theorem ssDec1?_eq {o : Option Instr} {d a : Slot} {m : UInt64}
    (h : ssDec1? o = some (d, a, m)) :
    o = some (.subI d a 1 m) ∨
      (o = some (.addI d a m m) ∧ (m = 0xffffffff ∨ m = 0xffffffffffffffff)) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> try exact ss_none h
  · obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    exact Or.inr ⟨by rw [hc.1], hc.2⟩
  · obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; rw [beq_iff_eq.mp hc]; exact Or.inl rfl
private theorem ssSt8_eq {o : Option Instr} {v a : Slot} (h : ssSt8 o = some (v, a)) :
    o = some (.st8 v a) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> first | (cases h; rfl) | exact ss_none h
private theorem ssJeqI0_eq {o : Option Instr} {a : Slot} {t : UInt32}
    (h : ssJeqI0 o = some (a, t)) : o = some (.jeqI a 0 t) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> try exact ss_none h
  obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; rw [beq_iff_eq.mp hc]
private theorem ssLd8_64_eq {o : Option Instr} {d a : Slot} (h : ssLd8_64 o = some (d, a)) :
    o = some (.ld8 d a 0xffffffffffffffff) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> try exact ss_none h
  obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; rw [beq_iff_eq.mp hc]
private theorem ssLshrI_eq {o : Option Instr} {d a : Slot} {s : UInt8}
    (h : ssLshrI o = some (d, a, s)) : o = some (.lshrI d a s) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> first | (cases h; rfl) | exact ss_none h
private theorem ssLshrI1_eq {o : Option Instr} {d a : Slot} (h : ssLshrI1 o = some (d, a)) :
    o = some (.lshrI d a 1) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> try exact ss_none h
  obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; rw [beq_iff_eq.mp hc]
private theorem ssJult_eq {o : Option Instr} {a b : Slot} {t : UInt32}
    (h : ssJult o = some (a, b, t)) : o = some (.jult a b t) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> first | (cases h; rfl) | exact ss_none h
private theorem ssLd8x0_eq {o : Option Instr} {d b i : Slot} (h : ssLd8x0 o = some (d, b, i)) :
    o = some (.ld8x d b i 0 0xffffffffffffffff) := by
  rcases o with _ | ins; · exact ss_none h
  cases ins <;> try exact ss_none h
  obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩; rfl
private theorem ssLd4x0_eq {o : Option Instr} {d b i : Slot} (h : ssLd4x0 o = some (d, b, i)) :
    o = some (.ld4x d b i 0 0xffffffff) := by
  rcases o with _ | ins; · exact ss_none h
  cases ins <;> try exact ss_none h
  obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩; rfl
private theorem ssSt4x0_eq {o : Option Instr} {v b i : Slot} (h : ssSt4x0 o = some (v, b, i)) :
    o = some (.st4x v b i 0) := by
  rcases o with _ | ins; · exact ss_none h
  cases ins <;> try exact ss_none h
  obtain ⟨hc, ⟨⟩⟩ := ss_ite_some h; rw [beq_iff_eq.mp hc]
private theorem ssJuge_eq {o : Option Instr} {a b : Slot} {t : UInt32}
    (h : ssJuge o = some (a, b, t)) : o = some (.juge a b t) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> first | (cases h; rfl) | exact ss_none h
private theorem ssMov_eq {o : Option Instr} {d a : Slot} (h : ssMov o = some (d, a)) :
    o = some (.mov d a) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> first | (cases h; rfl) | exact ss_none h
private theorem ssJmp_eq {o : Option Instr} {t : UInt32} (h : ssJmp o = some t) :
    o = some (.jmp t) := by
  rcases o with _ | i; · exact ss_none h
  cases i <;> first | (cases h; rfl) | exact ss_none h

public theorem sortShiftFallOk_spec {slice : Array Instr} {st : Nat} {exitPc : UInt32}
    {exitOff : Nat} (h : sortShiftFallOk slice st exitPc exitOff = true) :
    exitOff = st + 11 ∨ slice[st + 11]? = some (.jmp exitPc) := by
  unfold sortShiftFallOk at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp id ssJmp_eq

public theorem heapRestoreFallOk_spec {slice : Array Instr} {restoreOff : Nat}
    {exitPc : UInt32} {exitOff : Nat}
    (h : heapRestoreFallOk slice restoreOff exitPc exitOff = true) :
    exitOff = restoreOff + 1 ∨ slice[restoreOff + 1]? = some (.jmp exitPc) := by
  unfold heapRestoreFallOk at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp id ssJmp_eq

private theorem sband_l {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b).mp h |>.1
private theorem sband_r {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b).mp h |>.2
private theorem sbeq_r {α : Type} [BEq α] [LawfulBEq α] {x : Bool} {a b : α}
    (h : (x && (a == b)) = true) : a = b := beq_iff_eq.mp (sband_r h)
private theorem sbeq_0 {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

public theorem checkSortShiftInsAt_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : SortShiftDesc} {R : Prop}
    (hchk : checkSortShiftInsAt fn slice liveIn st = some desc)
    (k : ∀ (sJ0 sBase1 sVal3 sKey10 tA0 tA1 a1 b1 tV5 tV6d tV7d a7 b7 tK9 : Slot)
      (sh : UInt8) (exitPc backPc : UInt32),
      st + 11 < slice.size → fn.entry.toNat ≤ exitPc.toNat →
      slice[st]? = some (.shlI tA0 sJ0 3 0xffffffffffffffff) →
      slice[st + 1]? = some (.addM tA1 a1 b1 0xffffffffffffffff) →
      (slice[st + 2]? = some (.subI sJ0 sJ0 1 0xffffffffffffffff) ∨
        slice[st + 2]? = some (.addI sJ0 sJ0 0xffffffffffffffff 0xffffffffffffffff)) →
      slice[st + 3]? = some (.st8 sVal3 tA1) →
      slice[st + 4]? = some (.jeqI sJ0 0 exitPc) →
      (slice[st + 5]? = some (.subI tV5 sJ0 1 0xffffffffffffffff) ∨
        slice[st + 5]? = some (.addI tV5 sJ0 0xffffffffffffffff 0xffffffffffffffff)) →
      slice[st + 6]? = some (.shlI tV6d tV5 3 0xffffffffffffffff) →
      slice[st + 7]? = some (.addM tV7d a7 b7 0xffffffffffffffff) →
      slice[st + 8]? = some (.ld8 sVal3 tV7d 0xffffffffffffffff) →
      slice[st + 9]? = some (.lshrI tK9 sVal3 sh) →
      slice[st + 10]? = some (.jult sKey10 tK9 backPc) →
      sortCommArg? a1 b1 tA0 = some sBase1 →
      sortCommArg? a7 b7 tV6d = some sBase1 →
      (let ns := fn.numSlots.toNat; let e := fn.entry.toNat
       let exitOff := exitPc.toNat - e; let exitLive := liveIn.getD exitOff #[]
       let slots : List Slot := [sJ0, sBase1, sVal3, sKey10, tA0, tA1, tV5, tV6d, tV7d, tK9]
       let tmps : List Slot := [sVal3, tA0, tA1, tV5, tV6d, tV7d, tK9]
       (sortShiftFallOk slice st exitPc exitOff && exitOff < slice.size &&
        backPc.toNat == e + st && exitLive.size == ns) &&
       slots.all (·.toNat < ns) &&
       (sJ0 != sBase1 && sJ0 != sVal3 && sJ0 != sKey10 &&
        sBase1 != sVal3 && sBase1 != sKey10 && sVal3 != sKey10) &&
       (tA0 != sJ0 && tA0 != sBase1 && tA0 != sVal3 && tA0 != sKey10 &&
        tA1 != sJ0 && tA1 != sBase1 && tA1 != sVal3 && tA1 != sKey10 &&
        tV5 != sJ0 && tV5 != sBase1 && tV5 != sKey10 &&
        tV6d != sJ0 && tV6d != sBase1 && tV6d != sKey10 &&
        tV7d != sJ0 && tV7d != sBase1 && tV7d != sKey10 &&
        tK9 != sJ0 && tK9 != sBase1 && tK9 != sVal3 && tK9 != sKey10) &&
       tmps.all (fun t => !(exitLive.getD t.toNat false))) = true →
      desc = { sJ := sJ0, sBase := sBase1, sVal := sVal3, sKey := sKey10,
               sh := sh, headerOff := st, exitOff := exitPc.toNat - fn.entry.toNat } → R) : R := by
  unfold checkSortShiftInsAt at hchk; obtain ⟨hpreF, h⟩ := ss_ite_none hchk
  have hst11 : st + 11 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  refine ss_b2 h fun tA0 sJ0 h0 h => ss_b3 h fun tA1 a1 b1 h1 h =>
    ss_b3 h fun sJ2d sJ2s m2 h2 h => ss_b2 h fun sVal3 tA3 h3 h =>
    ss_b2 h fun sJ4 exitPc h4 h => ss_b3 h fun tV5 sJ5 m5 h5 h =>
    ss_b2 h fun tV6d tV6s h6 h => ss_b3 h fun tV7d a7 b7 h7 h =>
    ss_b2 h fun sVal8 tV8 h8 h => ss_b3 h fun tK9 sVal9 sh h9 h =>
    ss_b3 h fun sKey10 tK10 backPc h10 h => ss_b1 h fun sBase1 hm1 h =>
    ss_b1 h fun sBase7 hm7 h => ?_
  obtain ⟨hmLe, hBody⟩ := ss_ite_bind h; clear h
  have hm2 : m2 = 0xffffffffffffffff := sbeq_0 (sband_l (sband_l hmLe))
  have hm5 : m5 = 0xffffffffffffffff := sbeq_r (sband_l hmLe)
  have heLe : fn.entry.toNat ≤ exitPc.toNat := of_decide_eq_true (sband_r hmLe)
  dsimp only at hBody
  obtain ⟨hcond0, hdEq⟩ := ss_ite_some hBody
  have hC := Bool.and_eq_true .. |>.mp hcond0; have hC1 := Bool.and_eq_true .. |>.mp hC.1
  have hC2 := Bool.and_eq_true .. |>.mp hC1.1; have hC3 := Bool.and_eq_true .. |>.mp hC2.1
  have hC4 := Bool.and_eq_true .. |>.mp hC3.1; have hR := hC4.2
  let r11 := sband_l hR; let r10 := sband_l r11; let r9 := sband_l r10; let r8 := sband_l r9
  let r7 := sband_l r8; let r6 := sband_l r7; let r5 := sband_l r6; let r4 := sband_l r5
  let r3 := sband_l r4; let r2 := sband_l r3
  have hs2 : slice[st + 2]? = some (.subI sJ0 sJ0 1 0xffffffffffffffff) ∨
      slice[st + 2]? = some (.addI sJ0 sJ0 0xffffffffffffffff 0xffffffffffffffff) := by
    have hd2 := (ssDec1?_eq h2).imp id (·.1)
    rwa [sbeq_0 (sband_l r2), sbeq_r r2, hm2] at hd2
  have hs3 := ssSt8_eq h3; rw [sbeq_r r5] at hs3
  have hs4 := ssJeqI0_eq h4; rw [sbeq_r r3] at hs4
  have hs5 : slice[st + 5]? = some (.subI tV5 sJ0 1 0xffffffffffffffff) ∨
      slice[st + 5]? = some (.addI tV5 sJ0 0xffffffffffffffff 0xffffffffffffffff) := by
    have hd5 := (ssDec1?_eq h5).imp id (·.1)
    rwa [sbeq_r r4, hm5] at hd5
  have hs6 := ssShlI3_eq h6; rw [sbeq_r r7] at hs6
  have hs8 := ssLd8_64_eq h8; rw [sbeq_r r9, sbeq_r r8] at hs8
  have hs9 := ssLshrI_eq h9; rw [sbeq_r r10] at hs9
  have hs10 := ssJult_eq h10; rw [sbeq_r r11] at hs10
  rw [sbeq_r r6] at hm7
  have hcond := Bool.and_eq_true .. |>.mpr
    ⟨Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
      ⟨Bool.and_eq_true .. |>.mpr ⟨hC4.1, hC3.2⟩, hC2.2⟩, hC1.2⟩, hC.2⟩
  exact k sJ0 sBase1 sVal3 sKey10 tA0 tA1 a1 b1 tV5 tV6d tV7d a7 b7 tK9 sh exitPc backPc
    hst11 heLe (ssShlI3_eq h0) (ssAddM64_eq h1) hs2 hs3 hs4 hs5
    hs6 (ssAddM64_eq h7) hs8 hs9 hs10 hm1 hm7 hcond hdEq.symm

public theorem checkHeapSiftUpAt_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : HeapSiftUpDesc} {R : Prop}
    (hchk : checkHeapSiftUpAt fn slice liveIn st = some d)
    (k : ∀ (sP2 sPp4 sPv0 sHp2 sPs3 sSc0 sNvars8 sVsc1 tSc0 tSub5 tNext6 : Slot)
      (subMask : UInt64) (restorePc exitPc backPc : UInt32),
      st + 11 < slice.size → fn.entry.toNat ≤ restorePc.toNat → fn.entry.toNat ≤ exitPc.toNat →
      slice[st]? = some (.ld8x tSc0 sSc0 sPv0 0 0xffffffffffffffff) →
      slice[st + 1]? = some (.juge tSc0 sVsc1 restorePc) →
      slice[st + 2]? = some (.st4x sPv0 sHp2 sP2 0) →
      slice[st + 3]? = some (.st4x sP2 sPs3 sPv0 0) →
      slice[st + 4]? = some (.jeqI sPp4 0 exitPc) →
      (slice[st + 5]? = some (.subI tSub5 sPp4 1 subMask) ∨
        (slice[st + 5]? = some (.addI tSub5 sPp4 subMask subMask) ∧
          (subMask = 0xffffffff ∨ subMask = 0xffffffffffffffff))) →
      slice[st + 6]? = some (.lshrI tNext6 tSub5 1) →
      slice[st + 7]? = some (.ld4x sPv0 sHp2 tNext6 0 0xffffffff) →
      slice[st + 8]? = some (.juge sPv0 sNvars8 exitPc) →
      slice[st + 9]? = some (.mov sP2 sPp4) →
      slice[st + 10]? = some (.mov sPp4 tNext6) →
      slice[st + 11]? = some (.jmp backPc) →
      slice[restorePc.toNat - fn.entry.toNat]? = some (.mov sPp4 sP2) →
      (let ns := fn.numSlots.toNat; let e := fn.entry.toNat
       let restoreOff := restorePc.toNat - e; let exitOff := exitPc.toNat - e
       let exitLive := liveIn.getD exitOff #[]
       let slots : List Slot :=
         [sP2, sPp4, sPv0, sHp2, sPs3, sSc0, sNvars8, sVsc1, tSc0, tSub5, tNext6]
       let written : List Slot := [sP2, sPp4, sPv0, tSc0, tSub5, tNext6]
       let ro : List Slot := [sHp2, sPs3, sSc0, sNvars8, sVsc1]
       let deadSlots : List Slot := [sP2, sPv0, tSc0, tSub5, tNext6]
       (backPc.toNat == e + st && restoreOff < slice.size && exitOff < slice.size &&
        heapRestoreFallOk slice restoreOff exitPc exitOff && exitLive.size == ns) &&
       (subMask == 0xffffffff || subMask == 0xffffffffffffffff) &&
       slots.all (·.toNat < ns) &&
       written.all (fun w => ro.all (fun r => w != r)) &&
       (sP2 != sPp4 && sP2 != sPv0 && sPp4 != sPv0 &&
        tSc0 != sP2 && tSc0 != sPp4 && tSc0 != sPv0 &&
        tSub5 != sPp4 && tNext6 != sP2 && tNext6 != sPp4 && tNext6 != sPv0) &&
       deadSlots.all (fun t => !(exitLive.getD t.toNat false))) = true →
      d = { sP := sP2, sPp := sPp4, sPv := sPv0, sHp := sHp2, sPs := sPs3, sSc := sSc0,
            sNvars := sNvars8, sVsc := sVsc1, headerOff := st,
            exitOff := exitPc.toNat - fn.entry.toNat } → R) : R := by
  unfold checkHeapSiftUpAt at hchk; obtain ⟨hpreF, h⟩ := ss_ite_none hchk
  have hst11 : st + 11 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  refine ss_b3 h fun tSc0 sSc0 sPv0 h0 h => ss_b3 h fun tSc1 sVsc1 restorePc h1 h =>
    ss_b3 h fun sPv2 sHp2 sP2 h2 h => ss_b3 h fun sP3 sPs3 sPv3 h3 h =>
    ss_b2 h fun sPp4 exitPc h4 h => ss_b3 h fun tSub5 sPp5 subMask h5 h =>
    ss_b2 h fun tNext6 tSub6 h6 h => ss_b3 h fun sPv7 sHp7 tNext7 h7 h =>
    ss_b3 h fun sPv8 sNvars8 exitPc2 h8 h => ss_b2 h fun sP9 sPp9 h9 h =>
    ss_b2 h fun sPp10 tNext10 h10 h => ss_b1 h fun backPc h11 h => ?_
  obtain ⟨heLe, h⟩ := ss_ite_bind h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heLe
  rcases heLe with ⟨heRest, heExit⟩
  refine ss_b2 h fun sPpR sPR hRest h => ?_
  dsimp only at h
  obtain ⟨hcond0, hdEq⟩ := ss_ite_some h
  have hC := Bool.and_eq_true .. |>.mp hcond0; have hC1 := Bool.and_eq_true .. |>.mp hC.1
  have hC2 := Bool.and_eq_true .. |>.mp hC1.1; have hC3 := Bool.and_eq_true .. |>.mp hC2.1
  have hC4 := Bool.and_eq_true .. |>.mp hC3.1; have hC5 := Bool.and_eq_true .. |>.mp hC4.1
  have hP0 := Bool.and_eq_true .. |>.mp hC5.1; have hP1 := Bool.and_eq_true .. |>.mp hP0.1
  have hP2 := Bool.and_eq_true .. |>.mp hP1.1; have hP3 := Bool.and_eq_true .. |>.mp hP2.1
  have hP4 := Bool.and_eq_true .. |>.mp hP3.1
  have hExEq := beq_iff_eq.mp hP4.1
  have hR := hC4.2
  let r15 := hR; let r14 := sband_l r15; let r13 := sband_l r14; let r12 := sband_l r13
  let r11 := sband_l r12; let r10 := sband_l r11; let r9 := sband_l r10; let r8 := sband_l r9
  let r7 := sband_l r8; let r6 := sband_l r7; let r5 := sband_l r6; let r4 := sband_l r5
  let r3 := sband_l r4; let r2 := sband_l r3; let r1 := sband_l r2
  have hs1 := ssJuge_eq h1; rw [sbeq_0 (sband_l r1)] at hs1
  have hs2 := ssSt4x0_eq h2; rw [sbeq_r r1] at hs2
  have hs3 := ssSt4x0_eq h3; rw [sbeq_r r5, sbeq_r r2] at hs3
  have hs5 := ssDec1?_eq h5; rw [sbeq_r r9] at hs5
  have hs6 := ssLshrI1_eq h6; rw [sbeq_r r13] at hs6
  have hs7 := ssLd4x0_eq h7; rw [sbeq_r r3, sbeq_r r8, sbeq_r r14] at hs7
  have hs8 := ssJuge_eq h8; rw [sbeq_r r4, hExEq] at hs8
  have hs9 := ssMov_eq h9; rw [sbeq_r r6, sbeq_r r10] at hs9
  have hs10 := ssMov_eq h10; rw [sbeq_r r11, sbeq_r r15] at hs10
  have hsRest := ssMov_eq hRest; rw [sbeq_r r12, sbeq_r r7] at hsRest
  have hPcs' := Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
    ⟨Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr ⟨hP4.2, hP3.2⟩, hP2.2⟩, hP1.2⟩, hP0.2⟩
  have hcond := Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
    ⟨Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
      ⟨Bool.and_eq_true .. |>.mpr ⟨hPcs', hC5.2⟩, hC3.2⟩, hC2.2⟩, hC1.2⟩, hC.2⟩
  exact k sP2 sPp4 sPv0 sHp2 sPs3 sSc0 sNvars8 sVsc1 tSc0 tSub5 tNext6 subMask
    restorePc exitPc backPc hst11 heRest heExit
    (ssLd8x0_eq h0) hs1 hs2 hs3 (ssJeqI0_eq h4)
    hs5 hs6 hs7 hs8 hs9 hs10 (ssJmp_eq h11) hsRest hcond hdEq.symm

end LeanQbe.T.FastInterp
