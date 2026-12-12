/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# Shared FrameCalc Separation-Logic & Array Kit for `qqbar_roots` (`Proofs/QqbarRootsHeap.lean`)

Reusable zero-duplication separation-logic combinators (`set_option framecalc.check true`,
`<= std3`, `0` `sorry`) shared by `QqbarRootsSturmCore`, `QqbarRootsSturm`, and `QqbarRootsAberth`:
1. `MonoHeap` instances for `FmpzPolyArrayAt`, `QqbarIsoArrayAt`, `QqbarIsoIntervalAt`,
   `QqbarIsoIntervalArrayAt`, `AcbArrayAt`, `RootsBigRatBinRest`, and optional-NULL bundles.
2. Exact-domain array split/join, carve/collapse, and weakening lemmas for `FmpzPoly`, `Acb`,
   `Arb`, `Mag`, `BigRat`, `QqbarIsoInterval`, and `QqbarIso`/`QqbarHdr`/`QqbarAny` arrays.
3. Context field loaders, `ArbCtxPtrs`/`QqbarCtxPtrs`/`FlintPolyCtxPtrs` splits, and
   `BigRat` aliasing-mode helpers.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pool-Extension Monotonicity & `MonoHeap` Instances -/

theorem FmpzPolyArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {Ps : List FmpzPoly} {m : Mem 64},
      FmpzPolyArrayAt st p Ps m → FmpzPolyArrayAt st' p Ps m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzPolyAt.mono hExt h1, FmpzPolyArrayAt.mono hExt h2⟩

theorem AcbArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {vs : List AcbVal} {m : Mem 64},
      AcbArrayAt st p vs m → AcbArrayAt st' p vs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, q_acbAt_mono hExt h1, AcbArrayAt.mono hExt h2⟩

theorem RootsBigRatBinRest.mono {st st' : PoolState} {outPtr aPtr bPtr : BitVec 64}
    {qa qb : Rat} {m : Mem 64} (hExt : st.Extends st')
    (hm : RootsBigRatBinRest st outPtr aPtr bPtr qa qb m) :
    RootsBigRatBinRest st' outPtr aPtr bPtr qa qb m := by
  unfold RootsBigRatBinRest at hm ⊢
  by_cases h1 : outPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact hm
    · simp only [h2, ↓reduceIte] at hm ⊢; exact BigRat.At.mono hExt hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : outPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact BigRat.At.mono hExt hm
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢; exact BigRat.At.mono hExt hm
      · simp only [h3, ↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ha, hb⟩ := sep_iff.mp hm
        exact sep_iff.mpr ⟨m1, m2, hu, hd, BigRat.At.mono hExt ha, BigRat.At.mono hExt hb⟩

theorem OptQqbarIsoTailAt.mono {st st' : PoolState} {p : BitVec 64}
    {roots : List (FmpzPoly × CComplex)} {cap : Nat} {d : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : OptQqbarIsoTailAt st p roots cap d m) :
    OptQqbarIsoTailAt st' p roots cap d m := by
  unfold OptQqbarIsoTailAt at hm ⊢
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm ⊢; exact hm
  · simp only [hp, ↓reduceIte] at hm ⊢
    refine ⟨?_, hm.2⟩
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm.1
    exact sep_iff.mpr ⟨m1, m2, hu, hd, QqbarIsoArrayAt.mono hExt h1, h2⟩

theorem OptQqbarIsoIntervalTailAt.mono {st st' : PoolState} {p : BitVec 64}
    {ivals : List (Rat × Rat)} {cap : Nat} {m : Mem 64}
    (hExt : st.Extends st') (hm : OptQqbarIsoIntervalTailAt st p ivals cap m) :
    OptQqbarIsoIntervalTailAt st' p ivals cap m := by
  unfold OptQqbarIsoIntervalTailAt at hm ⊢
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm ⊢; exact hm
  · simp only [hp, ↓reduceIte] at hm ⊢
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, QqbarIsoIntervalArrayAt.mono hExt h1, h2⟩

instance (p : BitVec 64) (Ps : List FmpzPoly) :
    MonoHeap (fun st : PoolState => FmpzPolyArrayAt st p Ps) where
  mono hExt h := FmpzPolyArrayAt.mono hExt h

instance (p : BitVec 64) (rs : List (FmpzPoly × CComplex)) :
    MonoHeap (fun st : PoolState => QqbarIsoArrayAt st p rs) where
  mono hExt h := QqbarIsoArrayAt.mono hExt h

instance (p : BitVec 64) (lo hi : Rat) :
    MonoHeap (fun st : PoolState => QqbarIsoIntervalAt st p lo hi) where
  mono hExt h := QqbarIsoIntervalAt.mono hExt h

instance (p : BitVec 64) (ivs : List (Rat × Rat)) :
    MonoHeap (fun st : PoolState => QqbarIsoIntervalArrayAt st p ivs) where
  mono hExt h := QqbarIsoIntervalArrayAt.mono hExt h

instance (p : BitVec 64) (vs : List AcbVal) :
    MonoHeap (fun st : PoolState => AcbArrayAt st p vs) where
  mono hExt h := AcbArrayAt.mono hExt h

instance (outPtr aPtr bPtr : BitVec 64) (qa qb : Rat) :
    MonoHeap (fun st : PoolState => RootsBigRatBinRest st outPtr aPtr bPtr qa qb) where
  mono hExt h := RootsBigRatBinRest.mono hExt h

/-! ## 2. Context Field Loaders & Component Bridges -/

theorem qqbarCtxPtrs_load_poly {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 ctx = some poly := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem qqbarCtxPtrs_load_arb {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some arb := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem qqbarCtxPtrs_load_pool {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 poly = some pool ∧ loadVal m i64 arb = some pool := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm
  exact ⟨loadVal_cell64 (by framecalc using hu), loadVal_cell64 (by framecalc using hu)⟩

theorem qqbarCtxPtrs_load_arena {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 (poly + 8#64) = some arena := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem qqbarCtxPtrs_load_arena_top {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm
  unfold FlintArenaAt at hu; exact loadVal_cell64 (by framecalc using hu)

theorem flintPolyCtxPtrs_load_pool {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    loadVal m i64 ctx = some pool := by
  unfold FlintPolyCtxPtrs at hm; exact loadVal_cell64 (by framecalc using hm)

theorem flintPolyCtxPtrs_load_arena {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some arena := by
  unfold FlintPolyCtxPtrs at hm; exact loadVal_cell64 (by framecalc using hm)

theorem flintPolyCtxPtrs_load_arena_top {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) := by
  unfold FlintPolyCtxPtrs FlintArenaAt at hm; exact loadVal_cell64 (by framecalc using hm)

theorem flintPolyCtxPtrs_enter_frame {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar.clearRetired ⋆ MemDom ar.retired ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm ⊢
  have he := arena_enter_frame (by framecalc using hm : (FlintArenaAt arena ar ⋆ _) m)
  framecalc using he

theorem flintPolyCtxPtrs_release_frame {ctx pool arena : BitVec 64} {st : PoolState}
    {ar0 arF : ArenaState} {dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hbuf : arF.bufPtr = ar0.bufPtr) (hcap : arF.cap = ar0.cap)
    (htop : ar0.top ≤ arF.top)
    (hcover : ∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) k)
    (hm : (FlintPolyCtxPtrs ctx pool arena st arF ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar0 ⋆ R)
      (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  unfold FlintPolyCtxPtrs at hm ⊢
  obtain ⟨hok, hm1⟩ := arena_release_frame hwfF hbuf hcap htop hcover
    (by framecalc using hm : (FlintArenaAt arena arF ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆ _) m)
  exact ⟨hok, by framecalc using hm1⟩

theorem arbCtxPtrs_restore_same {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
    (ArbCtxPtrs ctx pool st scr cap ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap)) := by
  obtain ⟨h1, h2, h3, ha⟩ := arbCtxPtrs_to_acbCtx hm
  obtain ⟨hok1, hok2, ha'⟩ := q_acbCtxPtrs_restore_same ha
  exact ⟨hok1, hok2, acbCtxPtrs_to_arbCtx h1 h2 h3 ha'⟩

/-! ## 3. Region Carve/Collapse & `Arb`/`Acb`/`BigRat`/`Mag`/`FmpzPoly` Array Helpers -/

theorem region_to_bigRatSlotsAtR :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      16 * n ≤ 2 ^ 64 → (region p (16 * n) ⋆ R) m → (BigRatSlotsAt p n ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [BigRatSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    have hsum : 16 + 16 * n = 16 * (n + 1) := by omega
    rw [← hsum, region_split (by omega)] at hm
    have h1 := sep_mono (P' := BigRat.Slot p) (fun _ h => q_region16_to_bigRatSlot h)
      (by framecalc using hm : (region p 16 ⋆ _) m)
    have h2 := region_to_bigRatSlotsAtR n (p + 16#64) (by omega)
      (by framecalc using h1 : (region (p + 16#64) (16 * n) ⋆ _) m)
    unfold BigRatSlotsAt; framecalc using h2

theorem bigRatSlotsAt_to_regionR :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      16 * n ≤ 2 ^ 64 → (BigRatSlotsAt p n ⋆ R) m → (region p (16 * n) ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [BigRatSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    unfold BigRatSlotsAt at hm
    have h1 := sep_mono (P' := region p 16) (fun _ h => q_bigRatSlot_to_region16 h)
      (by framecalc using hm : (BigRat.Slot p ⋆ _) m)
    have h2 := bigRatSlotsAt_to_regionR n (p + 16#64) (by omega)
      (by framecalc using h1 : (BigRatSlotsAt (p + 16#64) n ⋆ _) m)
    have hsum : 16 + 16 * n = 16 * (n + 1) := by omega
    rw [← hsum]; exact region_merge_step (a := 16) (b := 16 * n) (by omega) (by framecalc using h2)

theorem region_to_acbSlotsAt :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      80 * n ≤ 2 ^ 64 → (region p (80 * n) ⋆ R) m → (AcbSlotsAt p n ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [AcbSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    have hsum : 80 + 80 * n = 80 * (n + 1) := by omega
    rw [← hsum, region_split (by omega)] at hm
    have h1 := sep_mono (P' := AcbSlot p) (fun _ h => q_region80_to_acbSlot h)
      (by framecalc using hm : (region p 80 ⋆ _) m)
    have h2 := region_to_acbSlotsAt n (p + 80#64) (by omega)
      (by framecalc using h1 : (region (p + 80#64) (80 * n) ⋆ _) m)
    unfold AcbSlotsAt; framecalc using h2

theorem acbSlotsAt_to_region :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      80 * n ≤ 2 ^ 64 → (AcbSlotsAt p n ⋆ R) m → (region p (80 * n) ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [AcbSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    unfold AcbSlotsAt at hm
    have h1 := sep_mono (P' := region p 80) (fun _ h => q_acbSlot_to_region80 h)
      (by framecalc using hm : (AcbSlot p ⋆ _) m)
    have h2 := acbSlotsAt_to_region n (p + 80#64) (by omega)
      (by framecalc using h1 : (AcbSlotsAt (p + 80#64) n ⋆ _) m)
    have hsum : 80 + 80 * n = 80 * (n + 1) := by omega
    rw [← hsum]; exact region_merge_step (a := 80) (b := 80 * n) (by omega) (by framecalc using h2)

theorem region_to_qqbarIsoIntervalSlotsAt :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      32 * n ≤ 2 ^ 64 → (region p (32 * n) ⋆ R) m → (QqbarIsoIntervalSlotsAt p n ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [QqbarIsoIntervalSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    have hsum : 32 + 32 * n = 32 * (n + 1) := by omega
    rw [← hsum, region_split (by omega)] at hm
    have h32 : (region p (16 + 16) ⋆ (region (p + 32#64) (32 * n) ⋆ R)) m := by framecalc using hm
    rw [region_split (by decide)] at h32
    have h1 := sep_mono (P' := BigRat.Slot p) (fun _ h => q_region16_to_bigRatSlot h)
      (by framecalc using h32 : (region p 16 ⋆ _) m)
    have h2 := sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ h => q_region16_to_bigRatSlot h)
      (by framecalc using h1 : (region (p + 16#64) 16 ⋆ _) m)
    have h3 := region_to_qqbarIsoIntervalSlotsAt n (p + 32#64) (by omega)
      (by framecalc using h2 : (region (p + 32#64) (32 * n) ⋆ _) m)
    unfold QqbarIsoIntervalSlotsAt; framecalc using h3

theorem qqbarIsoIntervalSlotsAt_to_region :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      32 * n ≤ 2 ^ 64 → (QqbarIsoIntervalSlotsAt p n ⋆ R) m → (region p (32 * n) ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [QqbarIsoIntervalSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    unfold QqbarIsoIntervalSlotsAt at hm
    have h1 := sep_mono (P' := region p 16) (fun _ h => q_bigRatSlot_to_region16 h)
      (by framecalc using hm : (BigRat.Slot p ⋆ _) m)
    have h2 := sep_mono (P' := region (p + 16#64) 16) (fun _ h => q_bigRatSlot_to_region16 h)
      (by framecalc using h1 : (BigRat.Slot (p + 16#64) ⋆ _) m)
    have h3 := region_merge_step (a := 16) (b := 16) (by decide)
      (by framecalc using h2 : (region p 16 ⋆ region (p + 16#64) 16 ⋆ _) m)
    have h4 := qqbarIsoIntervalSlotsAt_to_region n (p + 32#64) (by omega)
      (by framecalc using h3 : (QqbarIsoIntervalSlotsAt (p + 32#64) n ⋆ _) m)
    have hsum : 32 + 32 * n = 32 * (n + 1) := by omega
    rw [← hsum]; exact region_merge_step (a := 32) (b := 32 * n) (by omega) (by framecalc using h4)

theorem region_to_fmpzPolyHdrSlotsAt :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      24 * n ≤ 2 ^ 64 → (region p (24 * n) ⋆ R) m → (FmpzPolyHdrSlotsAt p n ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [FmpzPolyHdrSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    have hsum : 24 + 24 * n = 24 * (n + 1) := by omega
    rw [← hsum, region_split (by omega)] at hm
    have h1 := sep_mono (P' := FmpzPolyHdrSlot p) (fun _ h => q_region24_to_fmpzPolyHdrSlot h)
      (by framecalc using hm : (region p 24 ⋆ _) m)
    have h2 := region_to_fmpzPolyHdrSlotsAt n (p + 24#64) (by omega)
      (by framecalc using h1 : (region (p + 24#64) (24 * n) ⋆ _) m)
    unfold FmpzPolyHdrSlotsAt; framecalc using h2

theorem fmpzPolyHdrSlotsAt_to_region :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      24 * n ≤ 2 ^ 64 → (FmpzPolyHdrSlotsAt p n ⋆ R) m → (region p (24 * n) ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [FmpzPolyHdrSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    unfold FmpzPolyHdrSlotsAt at hm
    have h1 := sep_mono (P' := region p 24) (fun _ h => arfSlot_to_region24 h)
      (by framecalc using hm : (FmpzPolyHdrSlot p ⋆ _) m)
    have h2 := fmpzPolyHdrSlotsAt_to_region n (p + 24#64) (by omega)
      (by framecalc using h1 : (FmpzPolyHdrSlotsAt (p + 24#64) n ⋆ _) m)
    have hsum : 24 + 24 * n = 24 * (n + 1) := by omega
    rw [← hsum]; exact region_merge_step (a := 24) (b := 24 * n) (by omega) (by framecalc using h2)

theorem acbArrayAt_to_slots :
    ∀ {st : PoolState} {p : BitVec 64} {vs : List AcbVal} {m : Mem 64},
      AcbArrayAt st p vs m → AcbSlotsAt p vs.length m
  | _, _, [], _, hm => hm
  | _, _, _ :: _, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, q_acbAt_to_slot h1, acbArrayAt_to_slots h2⟩

theorem qqbarIsoIntervalAt_to_slot {st : PoolState} {p : BitVec 64} {lo hi : Rat} {m : Mem 64}
    (hm : QqbarIsoIntervalAt st p lo hi m) : QqbarIsoIntervalSlot p m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, q_bigRatAtRat_to_slot h1, q_bigRatAtRat_to_slot h2⟩

theorem qqbarIsoIntervalArrayAt_to_slots :
    ∀ {st : PoolState} {p : BitVec 64} {ivs : List (Rat × Rat)} {m : Mem 64},
      QqbarIsoIntervalArrayAt st p ivs m → QqbarIsoIntervalSlotsAt p ivs.length m
  | _, _, [], _, hm => hm
  | _, _, (_, _) :: _, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, qqbarIsoIntervalAt_to_slot h1,
      qqbarIsoIntervalArrayAt_to_slots h2⟩

theorem qqbarIsoArrayAt_to_anySlots :
    ∀ {st : PoolState} {p : BitVec 64} {rs : List (FmpzPoly × CComplex)} {m : Mem 64},
      QqbarIsoArrayAt st p rs m → QqbarAnySlotsAt p rs.length m
  | _, _, [], _, hm => hm
  | _, _, (_, _) :: _, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, Or.inl (qqbarIsoAt_to_slot h1),
      qqbarIsoArrayAt_to_anySlots h2⟩

theorem qqbarHdrSlotsAt_to_anySlots :
    ∀ {p : BitVec 64} {n : Nat} {m : Mem 64},
      QqbarHdrSlotsAt p n m → QqbarAnySlotsAt p n m
  | _, 0, _, hm => hm
  | _, _ + 1, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, Or.inr h1, qqbarHdrSlotsAt_to_anySlots h2⟩

/-! ## 4. Array Element Splitting, Appending, & Adjacent-Swap Combinators -/

private theorem bv64_stride_step (p : BitVec 64) (stride k : Nat) :
    p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * k) =
      p + BitVec.ofNat 64 (stride * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; rw [Nat.mul_succ, Nat.add_comm]

theorem fmpzPolyArrayAt_append_one {st : PoolState} :
    ∀ (Ps : List FmpzPoly) (p : BitVec 64) (Q : FmpzPoly) {R : Mem 64 → Prop} {m : Mem 64},
      (FmpzPolyArrayAt st p Ps ⋆ FmpzPolyAt st (p + BitVec.ofNat 64 (24 * Ps.length)) Q ⋆ R) m ↔
      (FmpzPolyArrayAt st p (Ps ++ [Q]) ⋆ R) m
  | [], p, Q, R, m => by
    simp only [FmpzPolyArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | P :: rest, p, Q, R, m => by
    simp only [FmpzPolyArrayAt, List.length_cons, List.cons_append]
    have ih := fmpzPolyArrayAt_append_one (st := st) rest (p + 24#64) Q
      (R := FmpzPolyAt st p P ⋆ R) (m := m)
    have hptr : p + 24#64 + BitVec.ofNat 64 (24 * rest.length) =
        p + BitVec.ofNat 64 (24 * (rest.length + 1)) := bv64_stride_step p 24 rest.length
    rw [hptr] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem fmpzPolyArrayAt_split_at {st : PoolState} :
    ∀ (Ps : List FmpzPoly) (p : BitVec 64) (i : Nat) (hi : i < Ps.length)
      {R : Mem 64 → Prop} {m : Mem 64},
      (FmpzPolyArrayAt st p Ps ⋆ R) m ↔
      (FmpzPolyArrayAt st p (Ps.take i) ⋆
       FmpzPolyAt st (p + BitVec.ofNat 64 (24 * i)) (Ps[i]'hi) ⋆
       FmpzPolyArrayAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (Ps.drop (i + 1)) ⋆ R) m
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | P :: rest, p, 0, _, R, m => by
    simp only [List.take_zero, FmpzPolyArrayAt, Nat.mul_zero, BitVec.add_zero,
      List.getElem_cons_zero, Nat.zero_add, Nat.mul_one, List.drop_succ_cons, List.drop_zero]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | P :: rest, p, i + 1, hi, R, m => by
    simp only [FmpzPolyArrayAt, List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons]
    have ih := fmpzPolyArrayAt_split_at (st := st) rest (p + 24#64) i (by simp at hi; omega)
      (R := FmpzPolyAt st p P ⋆ R) (m := m)
    rw [bv64_stride_step p 24 i, bv64_stride_step p 24 (i + 1)] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem fmpzPolyHdrSlotsAt_split_one (p : BitVec 64) (n : Nat) {R : Mem 64 → Prop} {m : Mem 64} :
    (FmpzPolyHdrSlotsAt p (n + 1) ⋆ R) m ↔
    (FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) n ⋆ R) m := by
  change ((FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) n) ⋆ R) m ↔ _
  exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

theorem acbSlotsAt_split_at :
    ∀ (n : Nat) (p : BitVec 64) (i : Nat), i < n → ∀ {R : Mem 64 → Prop} {m : Mem 64},
      (AcbSlotsAt p n ⋆ R) m ↔
      (AcbSlotsAt p i ⋆ AcbSlot (p + BitVec.ofNat 64 (80 * i)) ⋆
       AcbSlotsAt (p + BitVec.ofNat 64 (80 * (i + 1))) (n - i - 1) ⋆ R) m
  | 0, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, p, 0, _, R, m => by
    simp only [AcbSlotsAt, Nat.mul_zero, BitVec.add_zero, Nat.zero_add,
      Nat.mul_one, Nat.sub_zero, Nat.add_sub_cancel]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | n + 1, p, i + 1, hi, R, m => by
    simp only [AcbSlotsAt]
    have ih := acbSlotsAt_split_at n (p + 80#64) i (by omega) (R := AcbSlot p ⋆ R) (m := m)
    rw [bv64_stride_step p 80 i, bv64_stride_step p 80 (i + 1)] at ih
    have hsub : n - i - 1 = n + 1 - (i + 1) - 1 := by omega
    rw [hsub] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem acbArrayAt_append_one {st : PoolState} :
    ∀ (vs : List AcbVal) (p : BitVec 64) (v : AcbVal) {R : Mem 64 → Prop} {m : Mem 64},
      (AcbArrayAt st p vs ⋆ AcbAt st (p + BitVec.ofNat 64 (80 * vs.length)) v ⋆ R) m ↔
      (AcbArrayAt st p (vs ++ [v]) ⋆ R) m
  | [], p, v, R, m => by
    simp only [AcbArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.nil_append]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | u :: rest, p, v, R, m => by
    simp only [AcbArrayAt, List.length_cons, List.cons_append]
    have ih := acbArrayAt_append_one (st := st) rest (p + 80#64) v (R := AcbAt st p u ⋆ R) (m := m)
    rw [bv64_stride_step p 80 rest.length] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem acbArrayAt_split_at {st : PoolState} :
    ∀ (vs : List AcbVal) (p : BitVec 64) (i : Nat) (hi : i < vs.length)
      {R : Mem 64 → Prop} {m : Mem 64},
      (AcbArrayAt st p vs ⋆ R) m ↔
      (AcbArrayAt st p (vs.take i) ⋆
       AcbAt st (p + BitVec.ofNat 64 (80 * i)) (vs[i]'hi) ⋆
       AcbArrayAt st (p + BitVec.ofNat 64 (80 * (i + 1))) (vs.drop (i + 1)) ⋆ R) m
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | u :: rest, p, 0, _, R, m => by
    simp only [List.take_zero, AcbArrayAt, Nat.mul_zero, BitVec.add_zero,
      List.getElem_cons_zero, Nat.zero_add, Nat.mul_one, List.drop_succ_cons, List.drop_zero]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | u :: rest, p, i + 1, hi, R, m => by
    simp only [AcbArrayAt, List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons]
    have ih := acbArrayAt_split_at (st := st) rest (p + 80#64) i (by simp at hi; omega)
      (R := AcbAt st p u ⋆ R) (m := m)
    rw [bv64_stride_step p 80 i, bv64_stride_step p 80 (i + 1)] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem acbArrayAt_set_at {st : PoolState} {vs : List AcbVal} {p : BitVec 64} {i : Nat}
    {hi : i < vs.length} {v' : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbArrayAt st p (vs.take i) ⋆ AcbAt st (p + BitVec.ofNat 64 (80 * i)) v' ⋆
      AcbArrayAt st (p + BitVec.ofNat 64 (80 * (i + 1))) (vs.drop (i + 1)) ⋆ R) m) :
    (AcbArrayAt st p (vs.set i v') ⋆ R) m := by
  have hi' : i < (vs.set i v').length := by simp [hi]
  rw [acbArrayAt_split_at (vs.set i v') p i hi']
  have h1 : (vs.set i v').take i = vs.take i := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2; simp only [List.getElem_take, List.getElem_set]
    have hne : i ≠ k := by simp at hk1; omega
    simp [hne]
  have h2 : (vs.set i v')[i]'hi' = v' := List.getElem_set_self ..
  have h3 : (vs.set i v').drop (i + 1) = vs.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2; simp only [List.getElem_drop, List.getElem_set]
    have hne : i ≠ i + 1 + k := by omega
    simp [hne]
  rw [h1, h2, h3]; exact hm

theorem qqbarIsoIntervalArrayAt_append_one {st : PoolState} :
    ∀ (ivs : List (Rat × Rat)) (p : BitVec 64) (iv : Rat × Rat) {R : Mem 64 → Prop} {m : Mem 64},
      (QqbarIsoIntervalArrayAt st p ivs ⋆
       QqbarIsoIntervalAt st (p + BitVec.ofNat 64 (32 * ivs.length)) iv.1 iv.2 ⋆ R) m ↔
      (QqbarIsoIntervalArrayAt st p (ivs ++ [iv]) ⋆ R) m
  | [], p, iv, R, m => by
    simp only [QqbarIsoIntervalArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.nil_append]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | (a, b) :: rest, p, iv, R, m => by
    simp only [QqbarIsoIntervalArrayAt, List.length_cons, List.cons_append]
    have ih := qqbarIsoIntervalArrayAt_append_one (st := st) rest (p + 32#64) iv
      (R := QqbarIsoIntervalAt st p a b ⋆ R) (m := m)
    rw [bv64_stride_step p 32 rest.length] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem qqbarIsoIntervalArrayAt_split_at {st : PoolState} :
    ∀ (ivs : List (Rat × Rat)) (p : BitVec 64) (i : Nat) (hi : i < ivs.length)
      {R : Mem 64 → Prop} {m : Mem 64},
      (QqbarIsoIntervalArrayAt st p ivs ⋆ R) m ↔
      (QqbarIsoIntervalArrayAt st p (ivs.take i) ⋆
       QqbarIsoIntervalAt st (p + BitVec.ofNat 64 (32 * i)) (ivs[i]'hi).1 (ivs[i]'hi).2 ⋆
       QqbarIsoIntervalArrayAt st (p + BitVec.ofNat 64 (32 * (i + 1))) (ivs.drop (i + 1)) ⋆ R) m
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | (a, b) :: rest, p, 0, _, R, m => by
    simp only [List.take_zero, QqbarIsoIntervalArrayAt, Nat.mul_zero, BitVec.add_zero,
      List.getElem_cons_zero, Nat.zero_add, Nat.mul_one, List.drop_succ_cons, List.drop_zero]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | (a, b) :: rest, p, i + 1, hi, R, m => by
    simp only [QqbarIsoIntervalArrayAt, List.take_succ_cons, List.getElem_cons_succ,
      List.drop_succ_cons]
    have ih := qqbarIsoIntervalArrayAt_split_at (st := st) rest (p + 32#64) i (by simp at hi; omega)
      (R := QqbarIsoIntervalAt st p a b ⋆ R) (m := m)
    rw [bv64_stride_step p 32 i, bv64_stride_step p 32 (i + 1)] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem qqbarIsoArrayAt_append_one {st : PoolState} :
    ∀ (rs : List (FmpzPoly × CComplex)) (p : BitVec 64) (r : FmpzPoly × CComplex)
      {R : Mem 64 → Prop} {m : Mem 64},
      (QqbarIsoArrayAt st p rs ⋆
       QqbarIsoAt st (p + BitVec.ofNat 64 (104 * rs.length)) r.1 r.2 ⋆ R) m ↔
      (QqbarIsoArrayAt st p (rs ++ [r]) ⋆ R) m
  | [], p, r, R, m => by
    simp only [QqbarIsoArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.nil_append]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | (P, z) :: rest, p, r, R, m => by
    simp only [QqbarIsoArrayAt, List.length_cons, List.cons_append]
    have ih := qqbarIsoArrayAt_append_one (st := st) rest (p + 104#64) r
      (R := QqbarIsoAt st p P z ⋆ R) (m := m)
    rw [bv64_stride_step p 104 rest.length] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem qqbarIsoArrayAt_split_adj {st : PoolState} :
    ∀ (rs : List (FmpzPoly × CComplex)) (p : BitVec 64) (i : Nat) (hi : i + 1 < rs.length)
      {R : Mem 64 → Prop} {m : Mem 64},
      (QqbarIsoArrayAt st p rs ⋆ R) m ↔
      (QqbarIsoArrayAt st p (rs.take i) ⋆
       (QqbarIsoAt st (p + BitVec.ofNat 64 (104 * i)) (rs[i]'(by omega)).1 (rs[i]'(by omega)).2 ⋆
        QqbarIsoAt st (p + BitVec.ofNat 64 (104 * (i + 1))) (rs[i + 1]'hi).1 (rs[i + 1]'hi).2) ⋆
       QqbarIsoArrayAt st (p + BitVec.ofNat 64 (104 * (i + 2))) (rs.drop (i + 2)) ⋆ R) m
  | [], _, _, hi, _, _ => by simp at hi
  | [_], _, _, hi, _, _ => by simp at hi
  | (P0, z0) :: (P1, z1) :: rest, p, 0, _, R, m => by
    simp only [List.take_zero, QqbarIsoArrayAt, Nat.mul_zero, BitVec.add_zero,
      List.getElem_cons_zero, Nat.zero_add, Nat.mul_one, List.getElem_cons_succ,
      List.drop_succ_cons, List.drop_zero]
    have h208 : p + 104#64 + 104#64 = p + BitVec.ofNat 64 (104 * 2) := by
      rw [BitVec.add_assoc]; rfl
    rw [h208]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | (P0, z0) :: (P1, z1) :: rest, p, i + 1, hi, R, m => by
    have ih := qqbarIsoArrayAt_split_adj (st := st) ((P1, z1) :: rest) (p + 104#64) i
      (by simp at hi ⊢; omega) (R := QqbarIsoAt st p P0 z0 ⋆ R) (m := m)
    rw [bv64_stride_step p 104 i, bv64_stride_step p 104 (i + 1),
      bv64_stride_step p 104 (i + 2), show i + 2 + 1 = i + 1 + 2 by omega] at ih
    change ((QqbarIsoAt st p P0 z0 ⋆ QqbarIsoArrayAt st (p + 104#64) ((P1, z1) :: rest)) ⋆ R) m ↔
      ((QqbarIsoAt st p P0 z0 ⋆ QqbarIsoArrayAt st (p + 104#64) (((P1, z1) :: rest).take i)) ⋆
       (QqbarIsoAt st (p + BitVec.ofNat 64 (104 * (i + 1)))
          (((P1, z1) :: rest)[i]'(by simp at hi ⊢; omega)).1
          (((P1, z1) :: rest)[i]'(by simp at hi ⊢; omega)).2 ⋆
        QqbarIsoAt st (p + BitVec.ofNat 64 (104 * (i + 1 + 1)))
          (((P1, z1) :: rest)[i + 1]'(by simp at hi ⊢; omega)).1
          (((P1, z1) :: rest)[i + 1]'(by simp at hi ⊢; omega)).2) ⋆
       QqbarIsoArrayAt st (p + BitVec.ofNat 64 (104 * (i + 1 + 2)))
         (((P1, z1) :: rest).drop (i + 2)) ⋆ R) m
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem qqbarAnySlotsAt_append (p : BitVec 64) :
    ∀ (n1 n2 : Nat) {R : Mem 64 → Prop} {m : Mem 64},
      (QqbarAnySlotsAt p n1 ⋆ QqbarAnySlotsAt (p + BitVec.ofNat 64 (104 * n1)) n2 ⋆ R) m ↔
      (QqbarAnySlotsAt p (n1 + n2) ⋆ R) m
  | 0, n2, R, m => by
    simp only [QqbarAnySlotsAt, Nat.mul_zero, BitVec.add_zero, Nat.zero_add]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | n1 + 1, n2, R, m => by
    simp only [QqbarAnySlotsAt, Nat.add_right_comm n1 1 n2]
    have ih := qqbarAnySlotsAt_append (p + 104#64) n1 n2 (R := QqbarAnySlot p ⋆ R) (m := m)
    rw [bv64_stride_step p 104 n1] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem qqbarIsoIntervalSlotsAt_append (p : BitVec 64) :
    ∀ (n1 n2 : Nat) {R : Mem 64 → Prop} {m : Mem 64},
      (QqbarIsoIntervalSlotsAt p n1 ⋆
       QqbarIsoIntervalSlotsAt (p + BitVec.ofNat 64 (32 * n1)) n2 ⋆ R) m ↔
      (QqbarIsoIntervalSlotsAt p (n1 + n2) ⋆ R) m
  | 0, n2, R, m => by
    simp only [QqbarIsoIntervalSlotsAt, Nat.mul_zero, BitVec.add_zero,
      Nat.zero_add]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | n1 + 1, n2, R, m => by
    simp only [QqbarIsoIntervalSlotsAt, Nat.add_right_comm n1 1 n2]
    have ih := qqbarIsoIntervalSlotsAt_append (p + 32#64) n1 n2
      (R := (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64)) ⋆ R) (m := m)
    rw [bv64_stride_step p 32 n1] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

theorem acbSlotsAt_append (p : BitVec 64) :
    ∀ (n1 n2 : Nat) {R : Mem 64 → Prop} {m : Mem 64},
      (AcbSlotsAt p n1 ⋆ AcbSlotsAt (p + BitVec.ofNat 64 (80 * n1)) n2 ⋆ R) m ↔
      (AcbSlotsAt p (n1 + n2) ⋆ R) m
  | 0, n2, R, m => by
    simp only [AcbSlotsAt, Nat.mul_zero, BitVec.add_zero, Nat.zero_add]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | n1 + 1, n2, R, m => by
    simp only [AcbSlotsAt, Nat.add_right_comm n1 1 n2]
    have ih := acbSlotsAt_append (p + 80#64) n1 n2 (R := AcbSlot p ⋆ R) (m := m)
    rw [bv64_stride_step p 80 n1] at ih
    exact ⟨fun h => by
      have h1 := ih.mp (by framecalc using h)
      framecalc using h1, fun h => by
      have h1 := ih.mpr (by framecalc using h)
      framecalc using h1⟩

/-! ## 5. `BigRat` / `Arb` / `FmpqPoly` Helpers -/

theorem bigRatAtRat_unpack {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hn, hden, hsep, hdn, hdd⟩, hm2⟩ := sep_iff.mp hm
  have h12 : ((cell64 p hn ⋆ cell64 (p + 8#64) hden) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hm2⟩
  exact ⟨hn, hden, hdn, hdd, by framecalc using h12⟩

theorem bigRatAtRat_pack {st : PoolState} {p hn hd : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdn : BigInt.Denotes st hn q.num) (hdd : BigInt.Denotes st hd (q.den : Int))
    (hm : (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m) :
    (BigRat.AtRat st p q ⋆ R) m := by
  have h0 : ((cell64 p hn ⋆ cell64 (p + 8#64) hd) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd', h1, h2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd', ⟨hn, hd, h1, hdn, hdd⟩, h2⟩

theorem bigRatAtRat_of_int {st : PoolState} {p hn : BitVec 64} {z : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdn : BigInt.Denotes st hn z)
    (hm : (cell64 p hn ⋆ cell64 (p + 8#64) 3#64 ⋆ R) m) :
    (BigRat.AtRat st p (z : Rat) ⋆ R) m := by
  have h1 : BigInt.Denotes st 3#64 (1 : Int) :=
    Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
  exact bigRatAtRat_pack (q := (z : Rat)) (by simpa using hdn) (by simpa using h1) hm

theorem bigRatSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w0, w1, hsep⟩, hm2⟩ := sep_iff.mp hm
  have h12 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hm2⟩
  exact ⟨w0, w1, by framecalc using h12⟩

theorem rootsBigRatBinPre_disj {st : PoolState} {outPtr aPtr bPtr : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ R) m) :
    outPtr ≠ aPtr ∧ outPtr ≠ bPtr ∧ aPtr ≠ bPtr ∧
    (RootsBigRatBinPre st outPtr aPtr bPtr qa qb ⋆ R) m := by
  have h1 : outPtr ≠ aPtr := by
    intro heq; subst heq
    obtain ⟨w0, _, hs⟩ := bigRatSlot_unpack (by framecalc using hm : (BigRat.Slot outPtr ⋆ _) m)
    obtain ⟨hn, _, _, _, ha⟩ :=
      bigRatAtRat_unpack (by framecalc using hs : (BigRat.AtRat st outPtr qa ⋆ _) m)
    exact cell64_sep_ne (by framecalc using ha : (cell64 outPtr w0 ⋆ cell64 outPtr hn ⋆ _) m) rfl
  have h2 : outPtr ≠ bPtr := by
    intro heq; subst heq
    obtain ⟨w0, _, hs⟩ := bigRatSlot_unpack (by framecalc using hm : (BigRat.Slot outPtr ⋆ _) m)
    obtain ⟨hn, _, _, _, hb⟩ :=
      bigRatAtRat_unpack (by framecalc using hs : (BigRat.AtRat st outPtr qb ⋆ _) m)
    exact cell64_sep_ne (by framecalc using hb : (cell64 outPtr w0 ⋆ cell64 outPtr hn ⋆ _) m) rfl
  have h3 : aPtr ≠ bPtr := by
    intro heq; subst heq
    obtain ⟨hn1, _, _, _, ha⟩ :=
      bigRatAtRat_unpack (by framecalc using hm : (BigRat.AtRat st aPtr qa ⋆ _) m)
    obtain ⟨hn2, _, _, _, hb⟩ :=
      bigRatAtRat_unpack (by framecalc using ha : (BigRat.AtRat st aPtr qb ⋆ _) m)
    exact cell64_sep_ne (by framecalc using hb : (cell64 aPtr hn1 ⋆ cell64 aPtr hn2 ⋆ _) m) rfl
  refine ⟨h1, h2, h3, ?_⟩
  unfold RootsBigRatBinPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hm

theorem rootsBigRatBinPre_inplaceL {st : PoolState} {outPtr bPtr : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st outPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ R) m) :
    outPtr ≠ bPtr ∧ (RootsBigRatBinPre st outPtr outPtr bPtr qa qb ⋆ R) m := by
  have hne : outPtr ≠ bPtr := by
    intro heq; subst heq
    obtain ⟨hn1, _, _, _, ha⟩ :=
      bigRatAtRat_unpack (by framecalc using hm : (BigRat.AtRat st outPtr qa ⋆ _) m)
    obtain ⟨hn2, _, _, _, hb⟩ :=
      bigRatAtRat_unpack (by framecalc using ha : (BigRat.AtRat st outPtr qb ⋆ _) m)
    exact cell64_sep_ne (by framecalc using hb : (cell64 outPtr hn1 ⋆ cell64 outPtr hn2 ⋆ _) m) rfl
  refine ⟨hne, ?_⟩; unfold RootsBigRatBinPre; simp only [hne, ↓reduceIte]; framecalc using hm

theorem rootsBigRatBinPre_inplaceR {st : PoolState} {outPtr aPtr : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st outPtr qb ⋆ BigRat.AtRat st aPtr qa ⋆ R) m) :
    outPtr ≠ aPtr ∧ (RootsBigRatBinPre st outPtr aPtr outPtr qa qb ⋆ R) m := by
  have hne : outPtr ≠ aPtr := by
    intro heq; subst heq
    obtain ⟨hn1, _, _, _, ha⟩ :=
      bigRatAtRat_unpack (by framecalc using hm : (BigRat.AtRat st outPtr qb ⋆ _) m)
    obtain ⟨hn2, _, _, _, hb⟩ :=
      bigRatAtRat_unpack (by framecalc using ha : (BigRat.AtRat st outPtr qa ⋆ _) m)
    exact cell64_sep_ne (by framecalc using hb : (cell64 outPtr hn1 ⋆ cell64 outPtr hn2 ⋆ _) m) rfl
  refine ⟨hne, ?_⟩; unfold RootsBigRatBinPre; simp only [hne, ↓reduceIte]; framecalc using hm

theorem arbAt_zero_rad_repack {st : PoolState} {p : BitVec 64} {mv : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p mv ⋆ MagAt (p + 24#64) (some 0) ⋆ R) m) :
    ∃ v' : ArbVal, (ArbAt st p v' ⋆ R) m := by
  cases mv with
  | finite q =>
    exact ⟨.ball (RatBall.point q), q_arbAt_pack (v := .ball (RatBall.point q)) ⟨rfl, rfl⟩ hm⟩
  | posInf =>
    exact ⟨.indet, q_arbAt_pack (v := .indet) (Or.inl fun _ h => by cases h) hm⟩
  | negInf =>
    exact ⟨.indet, q_arbAt_pack (v := .indet) (Or.inl fun _ h => by cases h) hm⟩
  | nan =>
    exact ⟨.indet, q_arbAt_pack (v := .indet) (Or.inl fun _ h => by cases h) hm⟩

theorem fmpqPolyAt_unpackR {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      0 < den ∧ zPolyIsNormal cs ∧ (cs = [] → den = 1) ∧
      (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧
      P = qPolyOfZPoly cs den ∧
      hs.length = cs.length ∧ hs.length + tail.length < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd (den : Int) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
       array64 cPtr (hs ++ tail) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨cs, den, hdpos, hnorm, hnil, hgcd, hP,
    cPtr, hden, hs, tail, _, hlen, hlt, hdenL, hdd, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hden ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail)) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨cs, den, cPtr, hden, hs, tail, hdpos, hnorm, hnil, hgcd, hP, hlen, hlt, hdenL, hdd,
    by framecalc using h12⟩

theorem fmpqPolyAt_pack {st : PoolState} {p cPtr hd : BitVec 64} {P : FmpqPoly}
    {cs : FmpzPoly} {den : Nat} {hs tail : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hdpos : 0 < den) (hnorm : zPolyIsNormal cs) (hnil : cs = [] → den = 1)
    (hgcd : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1)
    (hP : P = qPolyOfZPoly cs den)
    (hlen : hs.length = cs.length) (hlt : hs.length + tail.length < 2 ^ 58)
    (hdenL : BigIntListDenotes st hs cs) (hdd : BigInt.Denotes st hd (den : Int))
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail) ⋆ R) m) :
    (FmpqPolyAt st p P ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd', hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd',
    ⟨cs, den, hdpos, hnorm, hnil, hgcd, hP, cPtr, hd, hs, tail, by omega, hlen, hlt, hdenL, hdd,
      hm1⟩,
    hm2⟩

end

meta section

open Lean

private def isQqbarRootsSpatialHead (n : Name) : Bool :=
  match n with
  | ``FmpzPolyArrayAt | ``FmpzPolyHdrSlotsAt
  | ``QqbarIsoArrayAt | ``QqbarHdrSlotsAt | ``QqbarAnySlotsAt | ``QqbarAnySlot
  | ``OptQqbarHdrSlotsAt | ``OptQqbarIsoTailAt | ``OptQqbarAnySlotsAt
  | ``QqbarIsoIntervalAt | ``QqbarIsoIntervalSlot
  | ``QqbarIsoIntervalArrayAt | ``QqbarIsoIntervalSlotsAt
  | ``OptQqbarIsoIntervalSlotsAt | ``OptQqbarIsoIntervalTailAt
  | ``AcbSlotsAt | ``AcbArrayAt
  | ``RootsBigRatBinRest | ``RootsBigRatBinPre | ``RootsBigRatBinPost | ``RootsBigRatBinFail => true
  | _ => false

initialize FC.registerProtectedSpatialHead isQqbarRootsSpatialHead
initialize LeanQbe.T.C0Grind.registerHeavyHead isQqbarRootsSpatialHead

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpzPolyArrayAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpzPolyArrayAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarIsoArrayAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarIsoArrayAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarIsoIntervalAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarIsoIntervalAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarIsoIntervalArrayAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarIsoIntervalArrayAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``AcbArrayAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``AcbArrayAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``RootsBigRatBinRest
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``RootsBigRatBinRest.mono
}

end

end LeanQbe.T.Examples.Flint.Proofs
