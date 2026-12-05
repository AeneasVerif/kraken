/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.Descr

/-!
# Tier-3 Verified Native-Speed Runtime Helpers (`LeanQbe.T.FastInterp.Tier3.Core`)

Pure-Lean (zero `sorry`, zero `unsafe`, zero `@[extern]`, zero `partial`, M1-clean, defs-only)
runtime primitives for Tier-3 compiled `TFlat` hot functions:
- `T3Mem sz`: unboxed `ByteArray` wrapper with erased `mem.size = sz.toNat` and
  `mem.size < USize.size` invariants.
- `lim1` / `lim2` / `lim4` / `lim8`, `t3Ld1` / `t3Ld2` / `t3Ld4` / `t3Ld8`, and
  `t3St1` / `t3St2` / `t3St4` / `t3St8`: `USize`-limit-checked wrappers over `FastInterp.Mem`
  matching the `T3u` design.
- `T3YieldState`, `T3LoopOut`, `T3Out`, `T3ChunkStep`, `T3Safe`, `runSafeLoop`: fuel-free
  `Acc`-based outer loop wrapper around the unboxed `UInt64`-fuel inner block-dispatch loop.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.Tier3

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Unboxed `ByteArray` Memory Wrapper and `USize`-Limit Checked Accessors -/

/-- Unboxed `ByteArray` wrapper carrying erased size equality and `USize` fit invariants. -/
structure T3Mem (sz : UInt64) where
  mem : ByteArray
  hsz : mem.size = sz.toNat
  hfit : mem.size < USize.size

/-- Upper bound for 1-byte access (`addr < lim1 sz`). -/
@[inline] def lim1 (sz : UInt64) : UInt64 := sz

/-- Upper bound for 2-byte access (`addr < lim2 sz`). -/
@[inline] def lim2 (sz : UInt64) : UInt64 := if sz < 1 then 0 else sz - 1

/-- Upper bound for 4-byte access (`addr < lim4 sz`). -/
@[inline] def lim4 (sz : UInt64) : UInt64 := if sz < 3 then 0 else sz - 3

/-- Upper bound for 8-byte access (`addr < lim8 sz`). -/
@[inline] def lim8 (sz : UInt64) : UInt64 := if sz < 7 then 0 else sz - 7

private theorem toUSize_toNat_of_lt {sz : UInt64} (m : T3Mem sz) {addr : UInt64}
    (h : addr.toNat < sz.toNat) : addr.toUSize.toNat = addr.toNat := by
  have h1 : addr.toNat < m.mem.size := m.hsz ▸ h
  have h2 : addr.toNat < USize.size := Nat.lt_trans h1 m.hfit
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt h2]

private theorem sub_toNat_of_ge {sz : UInt64} {k : Nat} (hk : k < 2 ^ 64)
    (hge : ¬ (sz < OfNat.ofNat k)) :
    (sz - OfNat.ofNat k).toNat = sz.toNat - k := by
  have hk_nat : (OfNat.ofNat k : UInt64).toNat = k := by
    change (UInt64.ofNat k).toNat = k
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  have hle : OfNat.ofNat k ≤ sz := by
    rw [UInt64.le_iff_toNat_le]
    have hnot : ¬ (sz.toNat < (OfNat.ofNat k : UInt64).toNat) := fun hlt =>
      hge (UInt64.lt_iff_toNat_lt.mpr hlt)
    omega
  rw [UInt64.toNat_sub_of_le _ _ hle, hk_nat]

/-- Checked 1-byte load over `T3Mem sz`. -/
@[inline] def t3Ld1 {sz : UInt64} (m : T3Mem sz) (addr : UInt64) (h : addr < lim1 sz) : UInt64 :=
  have hlt : addr.toNat < m.mem.size := m.hsz ▸ UInt64.lt_iff_toNat_lt.mp h
  have ho : addr.toUSize.toNat < m.mem.size := by
    rw [toUSize_toNat_of_lt m (UInt64.lt_iff_toNat_lt.mp h)]; exact hlt
  ld1 m.mem addr.toUSize ho

/-- Checked 2-byte little-endian load over `T3Mem sz`. -/
@[inline] def t3Ld2 {sz : UInt64} (m : T3Mem sz) (addr : UInt64) (h : addr < lim2 sz) : UInt64 :=
  have hlt : addr.toNat + 1 < m.mem.size := by
    dsimp only [lim2] at h
    by_cases h0 : sz < 1
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 1) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 1 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  ld2 m.mem addr.toUSize ho m.hfit

/-- Checked 4-byte little-endian load over `T3Mem sz`. -/
@[inline] def t3Ld4 {sz : UInt64} (m : T3Mem sz) (addr : UInt64) (h : addr < lim4 sz) : UInt64 :=
  have hlt : addr.toNat + 3 < m.mem.size := by
    dsimp only [lim4] at h
    by_cases h0 : sz < 3
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 3) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 3 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  ld4 m.mem addr.toUSize ho m.hfit

/-- Checked 8-byte little-endian load over `T3Mem sz`. -/
@[inline] def t3Ld8 {sz : UInt64} (m : T3Mem sz) (addr : UInt64) (h : addr < lim8 sz) : UInt64 :=
  have hlt : addr.toNat + 7 < m.mem.size := by
    dsimp only [lim8] at h
    by_cases h0 : sz < 7
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 7) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 7 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  ld8 m.mem addr.toUSize ho m.hfit

/-- Checked 1-byte store over `T3Mem sz`. -/
@[inline] def t3St1 {sz : UInt64} (m : T3Mem sz) (addr v : UInt64)
    (h : addr < lim1 sz) : T3Mem sz :=
  have hlt : addr.toNat < m.mem.size := m.hsz ▸ UInt64.lt_iff_toNat_lt.mp h
  have ho : addr.toUSize.toNat < m.mem.size := by
    rw [toUSize_toNat_of_lt m (UInt64.lt_iff_toNat_lt.mp h)]; exact hlt
  let mem' := st1 m.mem addr.toUSize v ho
  have hsz' : mem'.size = m.mem.size := by
    dsimp only [mem', st1, ByteArray.size]
    exact Array.size_uset ho
  ⟨mem', hsz'.trans m.hsz, hsz' ▸ m.hfit⟩

/-- Checked 2-byte little-endian store over `T3Mem sz`. -/
@[inline] def t3St2 {sz : UInt64} (m : T3Mem sz) (addr v : UInt64)
    (h : addr < lim2 sz) : T3Mem sz :=
  have hlt : addr.toNat + 1 < m.mem.size := by
    dsimp only [lim2] at h
    by_cases h0 : sz < 1
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 1) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 1 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  let mem' := st2 m.mem addr.toUSize v ho m.hfit
  have hsz' : mem'.size = m.mem.size := by
    dsimp only [mem', st2]
    simp only [ByteArray.size, ByteArray.uset, Array.size_uset]
  ⟨mem', hsz'.trans m.hsz, hsz' ▸ m.hfit⟩

/-- Checked 4-byte little-endian store over `T3Mem sz`. -/
@[inline] def t3St4 {sz : UInt64} (m : T3Mem sz) (addr v : UInt64)
    (h : addr < lim4 sz) : T3Mem sz :=
  have hlt : addr.toNat + 3 < m.mem.size := by
    dsimp only [lim4] at h
    by_cases h0 : sz < 3
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 3) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 3 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  let mem' := st4 m.mem addr.toUSize v ho m.hfit
  have hsz' : mem'.size = m.mem.size := by
    dsimp only [mem', st4]
    simp only [ByteArray.size, ByteArray.uset, Array.size_uset]
  ⟨mem', hsz'.trans m.hsz, hsz' ▸ m.hfit⟩

/-- Checked 8-byte little-endian store over `T3Mem sz`. -/
@[inline] def t3St8 {sz : UInt64} (m : T3Mem sz) (addr v : UInt64)
    (h : addr < lim8 sz) : T3Mem sz :=
  have hlt : addr.toNat + 7 < m.mem.size := by
    dsimp only [lim8] at h
    by_cases h0 : sz < 7
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 7) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 7 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  let mem' := st8 m.mem addr.toUSize v ho m.hfit
  have hsz' : mem'.size = m.mem.size := by
    dsimp only [mem', st8]
    simp only [ByteArray.size, ByteArray.uset, Array.size_uset]
  ⟨mem', hsz'.trans m.hsz, hsz' ▸ m.hfit⟩

/-! ## 2. Fuel-Free Block-Dispatch Loop Wrapper (`T3Safe`, `runSafeLoop`) -/

/-- Cold continuation state yielded only if `2^64 - 1` inner `UInt64` loop steps exhaust. -/
structure T3YieldState (sz : UInt64) where
  blk : UInt32
  regs : List UInt64
  mem : T3Mem sz

/-- Result of one bounded `UInt64`-fuel inner Tier-3 loop execution. -/
inductive T3LoopOut (sz : UInt64) (S : Type) where
  | done (res : List UInt64) (mem : T3Mem sz)
  | trap
  | yield (next : S)

/-- Final result of a fuel-free Tier-3 function execution. -/
inductive T3Out (sz : UInt64) where
  | ok (res : List UInt64) (mem : T3Mem sz)
  | trap

/-- One `2^64 - 1`-step chunk transition in the outer fuel-free loop. -/
def T3ChunkStep {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S) (s' s : S) : Prop :=
  go 0xFFFFFFFFFFFFFFFF s = .yield s'

/-- Accessibility-based halting witness (`SafeHalts`) for a Tier-3 function. -/
def T3Safe {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S) (s : S) : Prop :=
  Acc (T3ChunkStep go) s

/-- Fuel-free outer loop wrapper driven by `T3Safe` (`Acc`), executing `go` in unboxed
`2^64 - 1`-step chunks with zero runtime fuel overhead inside the hot loop. -/
def runSafeLoop {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S) (s : S) (h : T3Safe go s) : T3Out sz :=
  h.rec (motive := fun _ _ => T3Out sz) fun s _ ih =>
    match hgo : go 0xFFFFFFFFFFFFFFFF s with
    | .done res mem => .ok res mem
    | .trap => .trap
    | .yield s' => ih s' hgo

end LeanQbe.T.FastInterp.Tier3
