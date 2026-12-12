/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `fmpq_poly` Core (`Flint/Proofs/FmpqPolyCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/FmpqPoly.lean` core functions (`1`–`12`):
* Reusable 32-byte `FmpqPoly{BufAt,RawAtCap,AtCap,SlotCap,UnaryCap*}` exact-domain & monotonicity
  helpers.
* `fmpq_poly_arena_alloc`, `fmpq_poly_fit_length`, `fmpq_poly_pow_bi`, `fmpq_poly_normalise`,
  `fmpq_poly_canonicalise`, `fmpq_poly_zero`, `fmpq_poly_one`, `fmpq_poly_is_zero`,
  `fmpq_poly_equal`, `fmpq_poly_set`, `fmpq_poly_neg`, `fmpq_poly_make_monic`.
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
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable `array64`, `FlintPolyCtxPtrs`, & `FmpqPoly` Exact-Domain Helpers -/

theorem qp_array64_load_idx {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + i * 8#64) = some (xs[i.toNat]'hi) := by
  rw [FC.Ext.bv64_ptr_add_mul8]; exact loadVal_array64 hi hm

theorem qp_array64_store_idx {a : BitVec 64} {xs : List (BitVec 64)} {i v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + i * 8#64) ∧
    (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + i * 8#64) v) := by
  rw [FC.Ext.bv64_ptr_add_mul8]; exact store_array64 v hi hm

theorem qp_array_i64_to_array64 :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64},
      array (t := i64) a xs m → array64 a xs m
  | _, [], _, hm => hm
  | a, v :: vs, m, hm => by
    simp only [array, array64] at hm ⊢
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, qp_array_i64_to_array64 h2⟩

theorem qp_region_to_array64 {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : region a (8 * n) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ array64 a ws m := by
  obtain ⟨ws, hlen, hws⟩ := region_to_array_bits (b := 8) a n hfit hm
  exact ⟨ws, hlen, qp_array_i64_to_array64 hws⟩

theorem qp_region_to_array64_sep {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : (region a (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 a ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨ws, hlen, hws⟩ := qp_region_to_array64 hfit h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hws, h2⟩⟩

theorem qp_region_to_hdr_sep {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 32 ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      (cell64 a w0 ⋆ cell64 (a + 8#64) w1 ⋆ cell64 (a + 16#64) w2 ⋆
       cell64 (a + 24#64) w3 ⋆ R) m := by
  obtain ⟨ws, hlen, hws⟩ := qp_region_to_array64_sep (n := 4) (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, w3, ?_⟩
  simp only [array64] at hws
  framecalc using hws

theorem qp_sep_mono2 {P P' Q Q' : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ m', P m' → P' m') (hq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P' ⋆ Q') m := by
  have h1 : (P' ⋆ Q) m := sep_mono hp h
  rw [sep_comm] at h1 ⊢
  exact sep_mono hq h1

theorem qp_hdr_memDom {p w0 w1 w2 w3 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3) m) : MemDom (inRange p 32) m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆
      (cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3)) m := by framecalc using hm
  have h1 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆
      (region (p + 16#64) 8 ⋆ region (p + 24#64) 8)) m :=
    qp_sep_mono2
      (fun _ h =>
        qp_sep_mono2 (fun _ h0 => cell64_to_region h0) (fun _ h1 => cell64_to_region h1) h)
      (fun _ h =>
        qp_sep_mono2 (fun _ h2 => cell64_to_region h2) (fun _ h3 => cell64_to_region h3) h)
      h0
  have hm01 : (region p 8 ⋆ region (p + 8#64) 8) = region p 16 :=
    region_merge_eq rfl (by decide)
  have hm23 : (region (p + 16#64) 8 ⋆ region (p + 24#64) 8) = region (p + 16#64) 16 := by
    have ha : p + 16#64 + BitVec.ofNat 64 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha]; exact region_merge_eq rfl (by decide)
  rw [hm01, hm23] at h1
  have hm03 : (region p 16 ⋆ region (p + 16#64) 16) = region p 32 :=
    region_merge_eq rfl (by decide)
  rw [hm03] at h1
  exact region_to_memDom (by decide) h1

theorem qp_bufCells_memDom {p cPtr hd v2 v3 : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    (hlt : ws.length < 2 ^ 58)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ array64 cPtr ws) m) :
    MemDom (fun k => inRange p 32 k ∨ inRange cPtr (8 * ws.length) k) m := by
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3) ⋆ array64 cPtr ws) m := by framecalc using hm
  have h2 : (MemDom (inRange p 32) ⋆ MemDom (inRange cPtr (8 * ws.length))) m :=
    qp_sep_mono2 (fun _ h => qp_hdr_memDom h)
      (fun _ h => region_to_memDom (by omega) (array64_to_region (by omega) h)) h1
  exact memDom_sep_merge h2

theorem qp_memDom_iff_of_both {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h1 : MemDom D1 m) (h2 : MemDom D2 m) (k : BitVec 64) : D1 k ↔ D2 k :=
  (h1 k).symm.trans (h2 k)

theorem qp_ctxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m :=
  flintPolyCtx_repack (by unfold FlintPolyCtxPtrs at hm; framecalc using hm)

theorem qp_ctxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  obtain ⟨pool, arena, h⟩ := flintPolyCtx_unpack hm
  exact ⟨pool, arena, by unfold FlintPolyCtxPtrs; framecalc using h⟩

theorem qp_ctxPtrs_unpack {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm; framecalc using hm

theorem qp_ctxPtrs_pack {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs; framecalc using hm

theorem FmpqPolyRawAtCap.mono {st st' : PoolState} {p : BitVec 64} {cs : FmpzPoly} {den : Int}
    {alloc : Nat} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpqPolyRawAtCap st p cs den alloc m) : FmpqPolyRawAtCap st' p cs den alloc m := by
  rcases hm with ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hmem⟩
  exact ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, BigIntListDenotes.mono hExt hden,
    BigInt.Denotes.mono hExt hdd, hmem⟩

theorem FmpqPolyAtCap.mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyAtCap st p P alloc m) :
    FmpqPolyAtCap st' p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, hraw⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, FmpqPolyRawAtCap.mono hExt hraw⟩

theorem FmpqPolyUnaryCapRest.mono {st st' : PoolState} {resPtr aPtr : BitVec 64} {A : FmpqPoly}
    {allocA : Nat} {dA : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA m) :
    FmpqPolyUnaryCapRest st' resPtr aPtr A allocA dA m := by
  unfold FmpqPolyUnaryCapRest at hm ⊢
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact ⟨FmpqPolyAtCap.mono hExt hm.1, hm.2⟩

theorem FmpqPolyOptAtCap.mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {d : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpqPolyOptAtCap st p P alloc d m) : FmpqPolyOptAtCap st' p P alloc d m := by
  unfold FmpqPolyOptAtCap at hm ⊢
  by_cases h : p = 0#64
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact ⟨FmpqPolyAtCap.mono hExt hm.1, hm.2⟩

instance (p : BitVec 64) (P : FmpqPoly) (alloc : Nat) :
    MonoHeap (fun st : PoolState => FmpqPolyAtCap st p P alloc) where
  mono hExt h := FmpqPolyAtCap.mono hExt h

instance (resPtr aPtr : BitVec 64) (A : FmpqPoly) (allocA : Nat) (dA : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA) where
  mono hExt h := FmpqPolyUnaryCapRest.mono hExt h

instance (p : BitVec 64) (P : FmpqPoly) (alloc : Nat) (d : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => FmpqPolyOptAtCap st p P alloc d) where
  mono hExt h := FmpqPolyOptAtCap.mono hExt h

theorem fmpqPolyRawAt_to_rawAtCap {st : PoolState} {p : BitVec 64} {cs : FmpzPoly} {den : Int}
    {m : Mem 64} (hm : FmpqPolyRawAt st p cs den m) :
    ∃ alloc, FmpqPolyRawAtCap st p cs den alloc m := by
  rcases hm with ⟨cPtr, hd, hs, tail, hdnz, hlen, hlt, hden, hdd, hmem⟩
  exact ⟨hs.length + tail.length, cPtr, hd, hs, tail, hdnz, hlen, rfl, hlt, hden, hdd, hmem⟩

theorem fmpqPolyAt_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {m : Mem 64}
    (hm : FmpqPolyAt st p P m) : ∃ alloc, FmpqPolyAtCap st p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, hraw⟩
  obtain ⟨alloc, hrc⟩ := fmpqPolyRawAt_to_rawAtCap hraw
  exact ⟨alloc, cs, den, hd, hn, hz, hg, hP, hrc⟩

theorem fmpqPolyAtCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolyAt st p P m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, by omega, hden, hdd,
    by simpa [hal] using hmem⟩

theorem fmpqPolySlotCap_to_slot {p : BitVec 64} {alloc : Nat} {m : Mem 64}
    (hm : FmpqPolySlotCap p alloc m) : FmpqPolySlot p m := ⟨alloc, hm⟩

theorem fmpqPolyBufAt_to_slotCap {p hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)} {m : Mem 64}
    (hm : FmpqPolyBufAt p n hd ws m) : FmpqPolySlotCap p ws.length m := by
  rcases hm with ⟨cPtr, hle, hlt, hmem⟩
  exact ⟨cPtr, hd, n, ws, hle, rfl, hlt, hmem⟩

theorem fmpqPolyRawAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {cs : FmpzPoly} {den : Int}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyRawAtCap st p cs den alloc m) :
    FmpqPolySlotCap p alloc m := by
  rcases hm with ⟨cPtr, hd, hs, tail, _, hlen, hal, hlt, _, _, hmem⟩
  exact ⟨cPtr, hd, cs.length, hs ++ tail, by simp; omega, by simp [hal], hlt, hmem⟩

theorem fmpqPolyAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolySlotCap p alloc m := by
  rcases hm with ⟨_, _, _, _, _, _, _, hraw⟩
  exact fmpqPolyRawAtCap_to_slotCap hraw

theorem fmpqPolyBufAt_withDom_unpack {p hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyBufAt p n hd ws) D ⋆ R) m) :
    ∃ cPtr : BitVec 64,
      n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * ws.length) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0, ⟨⟨cPtr, hle, hlt, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := qp_bufCells_memDom hlt hm1
  refine ⟨cPtr, hle, hlt, qp_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, hm1, hm2⟩
  framecalc using h12

theorem fmpqPolyBufAt_withDom_pack {p cPtr hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ ws.length) (hlt : ws.length < 2 ^ 58)
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * ws.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpqPolyBufAt p n hd ws) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m := by
    framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd0, hm1, hm2⟩
  have hdom := qp_bufCells_memDom hlt hm1
  exact sep_iff.mpr ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hle, hlt, hm1⟩, fun k => (hdom k).trans (hD k).symm⟩, hm2⟩

theorem fmpqPolySlotCap_withDom_unpack {p : BitVec 64} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m) :
    ∃ (cPtr hd : BitVec 64) (n : Nat) (ws : List (BitVec 64)),
      n ≤ alloc ∧ ws.length = alloc ∧ alloc < 2 ^ 58 ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0, ⟨⟨cPtr, hd, n, ws, hle, hlen, hlt, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := qp_bufCells_memDom (by omega) hm1
  refine ⟨cPtr, hd, n, ws, by omega, hlen, hlt,
    by simpa [hlen] using qp_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, hm1, hm2⟩
  framecalc using h12

theorem fmpqPolySlotCap_withDom_pack {p cPtr hd : BitVec 64} {n alloc : Nat}
    {ws : List (BitVec 64)} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ alloc) (hlen : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m := by
  have hb := fmpqPolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (hd := hd) (n := n) (ws := ws)
    (D := D) (by omega) (by omega) (by simpa [hlen] using hD) (by simpa [hlen] using hm)
  exact withDom_mono_pred (fun _ h => by rw [← hlen]; exact fmpqPolyBufAt_to_slotCap h) hb

theorem fmpqPolyRawAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {den : Int} {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyRawAtCap st p cs den alloc) D ⋆ R) m) :
    ∃ (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      den ≠ 0 ∧ hs.length = cs.length ∧ hs.length + tail.length = alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd den ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := qp_bufCells_memDom (ws := hs ++ tail) (by simp [hal, hlt]) hm1
  refine ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd,
    by simpa [hal] using qp_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, hm1, hm2⟩
  framecalc using h12

theorem fmpqPolyRawAtCap_withDom_pack {st : PoolState} {p cPtr hd : BitVec 64} {cs : FmpzPoly}
    {den : Int} {hs tail : List (BitVec 64)} {alloc : Nat} {D : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdnz : den ≠ 0) (hlen : hs.length = cs.length) (hal : hs.length + tail.length = alloc)
    (hlt : alloc < 2 ^ 58) (hden : BigIntListDenotes st hs cs) (hdd : BigInt.Denotes st hd den)
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpqPolyRawAtCap st p cs den alloc) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := by
    framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd0, hm1, hm2⟩
  have hdom := qp_bufCells_memDom (ws := hs ++ tail) (by simp [hal, hlt]) hm1
  have hdom' : MemDom D m1 := fun k => (hdom k).trans (by simpa [hal] using (hD k).symm)
  exact sep_iff.mpr ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hm1⟩, hdom'⟩, hm2⟩

theorem fmpqPolyAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      0 < den ∧ zPolyIsNormal cs ∧ (cs = [] → den = 1) ∧
      (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧ P = qPolyOfZPoly cs den ∧
      P.length = cs.length ∧
      hs.length = cs.length ∧ hs.length + tail.length = alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd (den : Int) ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0, ⟨⟨cs, den, hdp, hn, hz, hg, hP, hraw⟩, hdom⟩, hm2⟩
  have h1 : (WithDom (FmpqPolyRawAtCap st p cs (den : Int) alloc) D ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, ⟨hraw, hdom⟩, hm2⟩
  obtain ⟨cPtr, hd, hs, tail, _, hlen, hal, hlt, hden, hdd, hD, hflat⟩ :=
    fmpqPolyRawAtCap_withDom_unpack h1
  refine ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, hz, hg, hP, ?_, hlen, hal, hlt,
    hden, hdd, hD, hflat⟩
  rw [hP, qPolyOfZPoly_length hn hdp]

theorem fmpqPolyAtCap_withDom_pack {st : PoolState} {p cPtr hd : BitVec 64} {cs : FmpzPoly}
    {den : Nat} {P : FmpqPoly} {hs tail : List (BitVec 64)} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hdp : 0 < den) (hn : zPolyIsNormal cs) (hz : cs = [] → den = 1)
    (hg : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) (hP : P = qPolyOfZPoly cs den)
    (hlen : hs.length = cs.length) (hal : hs.length + tail.length = alloc) (hlt : alloc < 2 ^ 58)
    (hden : BigIntListDenotes st hs cs) (hdd : BigInt.Denotes st hd (den : Int))
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ hraw => ⟨cs, den, hdp, hn, hz, hg, hP, hraw⟩)
    (fmpqPolyRawAtCap_withDom_pack (by omega) hlen hal hlt hden hdd hD hm)

theorem fmpqPolyAt_unpack {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      0 < den ∧ zPolyIsNormal cs ∧ (cs = [] → den = 1) ∧
      (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧ P = qPolyOfZPoly cs den ∧
      P.length = cs.length ∧
      hs.length = cs.length ∧ hs.length + tail.length < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd (den : Int) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
       array64 cPtr (hs ++ tail) ⋆ R) m := by
  obtain ⟨dP, hdom⟩ := withDom_intro hm
  rcases sep_iff.mp hdom with ⟨m1, m2, hu, hd0, ⟨hat, hd1⟩, hm2⟩
  obtain ⟨alloc, hcap⟩ := fmpqPolyAt_to_atCap hat
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, hz, hg, hP, hPl, hlen, hal, hlt,
      hden, hdd, _, hflat⟩ :=
    fmpqPolyAtCap_withDom_unpack (sep_iff.mpr ⟨m1, m2, hu, hd0, ⟨hcap, hd1⟩, hm2⟩)
  exact ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, hz, hg, hP, hPl, hlen, by omega, hden, hdd,
    by simpa [hal] using hflat⟩

theorem fmpqPolyUnaryCapPre_to_buf {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpqPoly}
    {alloc allocA : Nat} {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpqPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m) :
    ∃ (csA : FmpzPoly) (denA : Nat) (n0 : Nat) (hd0 hdA : BitVec 64)
      (ws0 hsA : List (BitVec 64)),
      0 < denA ∧ zPolyIsNormal csA ∧ (csA = [] → denA = 1) ∧
      (csA ≠ [] → Nat.gcd (zPolyContent csA) denA = 1) ∧ A = qPolyOfZPoly csA denA ∧
      A.length = csA.length ∧ ws0.length = alloc ∧ hsA.length = csA.length ∧
      BigIntListDenotes st hsA csA ∧ BigInt.Denotes st hdA (denA : Int) ∧
      (resPtr = aPtr → n0 = csA.length ∧ hd0 = hdA ∧ ws0.take n0 = hsA) ∧
      (WithDom (FmpqPolyBufAt resPtr n0 hd0 ws0) dRes ⋆
       FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m := by
  unfold FmpqPolyUnaryCapPre at hm; unfold FmpqPolyUnaryCapRest
  by_cases h : resPtr = aPtr
  · subst h; simp only [↓reduceIte] at hm ⊢
    obtain ⟨csA, denA, cPtr, hdA, hsA, tailA, hdp, hn, hz, hg, hP, hPl, hlen, hal, hlt,
      hden, hdd, hD, hflat⟩ := fmpqPolyAtCap_withDom_unpack hm
    refine ⟨csA, denA, csA.length, hdA, hdA, hsA ++ tailA, hsA, hdp, hn, hz, hg, hP, hPl,
      by simp [hal], hlen, hden, hdd,
      fun _ => ⟨rfl, rfl, by rw [← hlen, List.take_left]⟩, ?_⟩
    have hb := fmpqPolyBufAt_withDom_pack (p := resPtr) (cPtr := cPtr) (hd := hdA)
      (n := csA.length) (ws := hsA ++ tailA) (D := dRes) (by simp [hlen]) (by simp [hal, hlt])
      (by simpa [hal] using hD) (by simpa [List.length_append, hal] using hflat)
    framecalc using hb
  · simp only [h, ↓reduceIte] at hm ⊢
    obtain ⟨csA, denA, _, hdA, hsA, _, hdp, hn, hz, hg, hP, hPl, hlenA, _, _, hdenA, hddA, _, _⟩ :=
      fmpqPolyAtCap_withDom_unpack
        (by framecalc using hm : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m)
    obtain ⟨cPtr, hd0, n0, ws0, hle0, hlen0, hlt0, hD0, hflat0⟩ :=
      fmpqPolySlotCap_withDom_unpack
        (by framecalc using hm : (WithDom (FmpqPolySlotCap resPtr alloc) dRes ⋆ _) m)
    refine ⟨csA, denA, n0, hd0, hdA, ws0, hsA, hdp, hn, hz, hg, hP, hPl, hlen0, hlenA,
      hdenA, hddA, fun heq => False.elim heq, ?_⟩
    have hb := fmpqPolyBufAt_withDom_pack (p := resPtr) (cPtr := cPtr) (hd := hd0)
      (n := n0) (ws := ws0) (D := dRes) (by omega) (by omega)
      (by simpa [hlen0] using hD0) (by simpa [hlen0] using hflat0)
    framecalc using hb

theorem qp_unary_load_a_len {st : PoolState} {resPtr aPtr cRes hdRes : BitVec 64} {A : FmpqPoly}
    {csA : FmpzPoly} {denA n0 allocA : Nat} {dA : BitVec 64 → Prop} {wsL : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hP : A = qPolyOfZPoly csA denA) (hn : zPolyIsNormal csA) (hdp : 0 < denA)
    (hAlias : resPtr = aPtr → n0 = csA.length)
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m) :
    loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 csA.length) := by
  by_cases hEq : resPtr = aPtr
  · subst hEq; rw [← hAlias rfl]; exact loadVal_cell64 (by framecalc using hm)
  · have hRest : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
      have hm' : (FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
          (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
        framecalc using hm
      unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
    obtain ⟨csA', denA', _, _, _, _, hdp', hn', _, _, hP', hPl', _, _, _, _, _, _, hflatA⟩ :=
      fmpqPolyAtCap_withDom_unpack hRest
    have hlenEq : csA'.length = csA.length := by
      rw [← hPl', hP, qPolyOfZPoly_length hn hdp]
    rw [← hlenEq]
    exact loadVal_cell64 (by framecalc using hflatA)

theorem qp_unary_load_a_den {st : PoolState} {resPtr aPtr cRes hdRes hdA : BitVec 64} {A : FmpqPoly}
    {csA : FmpzPoly} {denA n0 allocA : Nat} {dA : BitVec 64 → Prop} {wsL : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdp : 0 < denA) (hn : zPolyIsNormal csA) (hz : csA = [] → denA = 1)
    (hg : csA ≠ [] → Nat.gcd (zPolyContent csA) denA = 1) (hP : A = qPolyOfZPoly csA denA)
    (hddA : BigInt.Denotes st hdA (denA : Int))
    (hAlias : resPtr = aPtr → hdRes = hdA)
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m) :
    ∃ hdA' : BitVec 64, loadVal m i64 (aPtr + 8#64) = some hdA' ∧
      BigInt.Denotes st hdA' (denA : Int) := by
  by_cases hEq : resPtr = aPtr
  · subst hEq; rw [hAlias rfl] at hm
    exact ⟨hdA, loadVal_cell64 (by framecalc using hm), hddA⟩
  · have hRest : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
      have hm' : (FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
          (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
        framecalc using hm
      unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
    obtain ⟨csA', denA', _, hdA', _, _, hdp', hn', hz', hg', hP', _, _, _, _, _,
        hddA', _, hflatA⟩ :=
      fmpqPolyAtCap_withDom_unpack hRest
    have hU := fmpq_poly_canon_unique hdp hdp' hn hn' hz hz' hg hg' (hP.symm.trans hP')
    exact ⟨hdA', loadVal_cell64 (by framecalc using hflatA), by rw [hU.2]; exact hddA'⟩

theorem qp_unary_load_a_coeff {st : PoolState} {resPtr aPtr cRes hdRes : BitVec 64} {A : FmpqPoly}
    {csA : FmpzPoly} {denA n0 allocA : Nat} {dA : BitVec 64 → Prop} {wsL hsA : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64}
    (hi : i.toNat < csA.length) (hdp : 0 < denA) (hn : zPolyIsNormal csA)
    (hz : csA = [] → denA = 1) (hg : csA ≠ [] → Nat.gcd (zPolyContent csA) denA = 1)
    (hP : A = qPolyOfZPoly csA denA) (hlenA : hsA.length = csA.length)
    (hwsLen : csA.length ≤ wsL.length) (hdenA : BigIntListDenotes st hsA csA)
    (hAlias : resPtr = aPtr → wsL[i.toNat]'(by omega) = hsA[i.toNat]'(by omega))
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m) :
    ∃ cA hAi : BitVec 64,
      loadVal m i64 aPtr = some cA ∧
      loadVal m i64 (cA + i * 8#64) = some hAi ∧
      BigInt.Denotes st hAi (csA[i.toNat]'hi) := by
  by_cases hEq : resPtr = aPtr
  · subst hEq
    refine ⟨cRes, wsL[i.toNat]'(by omega),
      loadVal_cell64 (by framecalc using hm),
      qp_array64_load_idx (by omega) (by framecalc using hm), ?_⟩
    rw [hAlias rfl]
    exact BigIntListDenotes.getElem hdenA i.toNat (by omega) hi
  · have hRest : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
      have hm' : (FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
          (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
        framecalc using hm
      unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
    obtain ⟨csA', denA', cA', _, hsA', tailA', hdp', hn', hz', hg', hP', _, hlen', _, _,
      hden', _, _, hflatA⟩ := fmpqPolyAtCap_withDom_unpack hRest
    have hU := fmpq_poly_canon_unique hdp hdp' hn hn' hz hz' hg hg' (hP.symm.trans hP')
    have hi' : i.toNat < csA'.length := by rw [← hU.1]; exact hi
    have hltArr : i.toNat < (hsA' ++ tailA').length := by simp [hlen']; omega
    refine ⟨cA', (hsA' ++ tailA')[i.toNat]'hltArr,
      loadVal_cell64 (by framecalc using hflatA),
      qp_array64_load_idx hltArr (by framecalc using hflatA), ?_⟩
    rw [List.getElem_append_left (by omega)]
    have hd := BigIntListDenotes.getElem hden' i.toNat (by omega) hi'
    simpa [hU.1] using hd

/-! ## 2. Arena Allocator, `fit_length`, & `pow_bi` (`1`–`3`) -/

/-- `fmpq_poly_arena_alloc(arena, bytes) -> ptr`: 8-byte aligned bump alloc from `FlintArena`. -/
theorem fmpq_poly_arena_alloc_wp (Γ : Env) :
    ∀ xs m Q X, fmpqPolyArenaAllocSpec xs m Q X →
      Func.wp Γ fmpq_poly_arena_alloc.body xs m Q X := by
  rintro ⟨arena, bytes, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hm, hQ⟩
  have ⟨htop, hcap, hmod, hpos, hfit⟩ := hwf
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcapNat : (BitVec.ofNat 64 ar.cap).toNat = ar.cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldBuf : loadVal m i64 arena = some ar.bufPtr :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  have hldCap : loadVal m i64 (arena + 16#64) = some (BitVec.ofNat 64 ar.cap) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  let req := if bytes.toNat = 0 then 8 else bytes.toNat
  let al := ((req + 7) / 8) * 8
  dsimp only [Func.wp, fmpq_poly_arena_alloc, fmpq_poly_arena_alloc_body]
  fjoin_vars (inv := fun b m0 => m0 = m ∧ b.toNat = req)
  · rintro ⟨rfl, hbEq⟩
    wp_unfold; refine ⟨BitVec.ofNat 64 ar.cap, hldCap, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    have hremNat : (BitVec.ofNat 64 ar.cap - BitVec.ofNat 64 ar.top).toNat = ar.cap - ar.top := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htopNat, hcapNat]; exact htop),
        hcapNat, htopNat]
    fbranch hgt hle
    · exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
    · have hbLeRem : req ≤ ar.cap - ar.top := by rw [← hbEq, ← hremNat]; omega
      have hmask : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 := by decide
      have halToNat : ((b + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = al := by
        change ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = al
        rw [hmask, bv64_align8_toNat b (by unfold align8; omega), hbEq]; rfl
      fbranch hwrap hnowrap
      · exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
      · fbranch hgt2 hle2
        · exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
        · have halLeRem : al ≤ ar.cap - ar.top := by
            have : ((b + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤
                (BitVec.ofNat 64 ar.cap - BitVec.ofNat 64 ar.top).toNat := hle2
            rwa [halToNat, hremNat] at this
          have htopAdd : BitVec.ofNat 64 ar.top + ((b + 7) &&& 0xFFFFFFFFFFFFFFF8) =
              BitVec.ofNat 64 (ar.top + al) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, htopNat, halToNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨hstOk, hm1⟩ := arena_alloc_step (al := al) hwf halLeRem hm
          have hptrNe : ar.bufPtr + BitVec.ofNat 64 ar.top ≠ 0#64 := by
            intro h0; have := congrArg BitVec.toNat h0
            rw [BitVec.toNat_add, htopNat, Nat.mod_eq_of_lt (by omega)] at this
            simp at this; omega
          refine ⟨ar.bufPtr, hldBuf, BitVec.ofNat 64 ar.top, hldTop,
            BitVec.ofNat 64 ar.top, hldTop, hstOk, ?_⟩
          rw [htopAdd]
          exact hQ (ar.bufPtr + BitVec.ofNat 64 ar.top) _ (Or.inr ⟨rfl, hptrNe, halLeRem,
            ArenaState.Wf.bump hwf halLeRem (show ((req + 7) / 8 * 8) % 8 = 0 by omega),
            ArenaState.Extends.bump ar al, hm1⟩)
  · fbranch h0 hnz
    · have hb0 : bytes.toNat = 0 := bv64_eq_zero_toNat h0
      wp_unfold; exact hJ 8#64 m ⟨rfl, by simp [req, hb0]⟩
    · have hbnz : bytes.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      wp_unfold; exact hJ bytes m ⟨rfl, by simp [req, hbnz]⟩

/-- `fmpq_poly_fit_length(arena, p, len) -> {0, 1}`: ensures `p->alloc ≥ len`, preserving
`den` and `ws.take n`, retiring old `coeffs` into `ar'.retired`, and conserving domain. -/
theorem fmpq_poly_fit_length_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec) :
    ∀ xs m Q X, fmpqPolyFitLengthSpec xs m Q X →
      Func.wp Γ fmpq_poly_fit_length.body xs m Q X := by
  rintro ⟨arena, p, len, ⟨⟩⟩ m Q X ⟨ar, n, hd, ws, dOld, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hnle, hlt, hdOld, hflat⟩ := fmpqPolyBufAt_withDom_unpack (by framecalc using hm :
    (WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ (FlintArenaAt arena ar ⋆ R)) m)
  have hwsNat : (BitVec.ofNat 64 ws.length).toNat = ws.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAlloc : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 ws.length) :=
    loadVal_cell64 (by framecalc using hflat)
  dsimp only [Func.wp, fmpq_poly_fit_length, fmpq_poly_fit_length_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 ws.length, hldAlloc, ?_⟩
  fbranch hge hltLen
  · exact (hQ 1#64 ar ws dOld m (Or.inr rfl) hwf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dOld) (fun _ => ⟨rfl, rfl, rfl⟩)).1
      rfl (Nat.le_refl _) (by rw [← hwsNat]; exact hge) rfl hm
  · have hltNat : ws.length < len.toNat := by rw [← hwsNat]; exact hltLen
    fbranch hbig hsmall
    · exact (hQ 0#64 ar ws dOld m (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dOld) (fun h => by omega)).2 rfl rfl rfl hm
    · have hlenLe : len.toNat ≤ 0x0FFFFFFF := hsmall
      have hbytesNat : (len * 8).toNat = 8 * len.toNat := by
        rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hreqEq : (if (len * 8).toNat = 0 then 8 else (len * 8).toNat) = 8 * len.toNat := by
        rw [hbytesNat]; split <;> omega
      have halEq : (((if (len * 8).toNat = 0 then 8 else (len * 8).toNat) + 7) / 8) * 8 =
          8 * len.toNat := by rw [hreqEq]; omega
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ R, hwf, by framecalc using hm, ?_⟩
      dsimp only; intro nbuf m1 hAllocRes
      fbranch hnull hnn
      · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · exact (hQ 0#64 ar ws dOld m1 (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dOld) (fun h => by omega)).2 rfl rfl rfl
            (by framecalc using hm1)
        · exact absurd hnull hne
      · rcases hAllocRes with ⟨h0, _⟩ | ⟨hnbufEq, _, halLe, hwf1, hExt1, hm1⟩
        · exact absurd h0 hnn
        rw [halEq] at halLe hwf1 hExt1 hm1
        obtain ⟨wsInit, hwsInitLen, hm1Arr⟩ := qp_region_to_array64_sep (n := len.toNat) (by omega)
          (by framecalc using hm1 : (region nbuf (8 * len.toNat) ⋆ _) m1)
        obtain ⟨cPtr', _, _, hdOld', hflat1⟩ := fmpqPolyBufAt_withDom_unpack
          (by framecalc using hm1Arr : (WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ _) m1)
        fwhile_vars (μ := fun i => n - i.toNat)
          (inv := fun i ml =>
            ∃ wsL : List (BitVec 64),
              i.toNat ≤ n ∧ wsL.length = len.toNat ∧
              wsL.take i.toNat = ws.take i.toNat ∧
              (FlintArenaAt arena (ar.bump (8 * len.toNat)) ⋆ array64 nbuf wsL ⋆
               cell64 p cPtr' ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
               cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr' ws ⋆ R) ml)
        · rintro ⟨wsL, hile, hwsLLen, htake, hml⟩
          have hldL : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 n) :=
            loadVal_cell64 (by framecalc using hml)
          wp_unfold; refine ⟨BitVec.ofNat 64 n, hldL, ?_⟩
          fbranch hilt hige
          · rw [hnNat] at hilt
            have hldP : loadVal ml i64 p = some cPtr' := loadVal_cell64 (by framecalc using hml)
            have hldCi : loadVal ml i64 (cPtr' + i * 8#64) = some (ws[i.toNat]'(by omega)) :=
              qp_array64_load_idx (by omega) (by framecalc using hml)
            obtain ⟨hstOk, hml1⟩ := qp_array64_store_idx (i := i) (v := ws[i.toNat]'(by omega))
              (by omega) (by framecalc using hml : (array64 nbuf wsL ⋆ _) ml)
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨cPtr', hldP, ws[i.toNat]'(by omega), hldCi, hstOk, ?_⟩
            refine hBack (i + 1#64) _ (by omega) ⟨wsL.set i.toNat (ws[i.toNat]'(by omega)),
              by omega, by simp [hwsLLen], ?_, by framecalc using hml1⟩
            rw [hi1, List.take_succ_eq_append_getElem (by simp [hwsLLen]; omega),
              List.take_succ_eq_append_getElem (by omega), List.getElem_set_self]
            have htk : (wsL.set i.toNat (ws[i.toNat]'(by omega))).take i.toNat =
                wsL.take i.toNat := by
              apply List.ext_getElem (by simp [hwsLLen])
              intro k hk1 hk2
              simp only [List.length_take, List.length_set] at hk1
              simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
            rw [htk, htake]
          · rw [hnNat] at hige
            have hiEq : i.toNat = n := by omega
            rw [hiEq] at htake
            obtain ⟨hst1, hml1⟩ := store_cell64 nbuf
              (by framecalc using hml : (cell64 p cPtr' ⋆ _) ml)
            obtain ⟨hst2, hml2⟩ := store_cell64 len
              (by framecalc using hml1 :
                (cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ _) (storeMem ml i64 p nbuf))
            have hlenBv : len = BitVec.ofNat 64 wsL.length := BitVec.eq_of_toNat_eq
              (by rw [BitVec.toNat_ofNat, hwsLLen, Nat.mod_eq_of_lt (by omega)])
            have hAbs := arena_absorb_array64 (by omega : 8 * ws.length ≤ 2 ^ 64)
              (by framecalc using hml2 :
                (FlintArenaAt arena (ar.bump (8 * len.toNat)) ⋆ array64 cPtr' ws ⋆ _)
                  (storeMem (storeMem ml i64 p nbuf) i64 (p + 24#64) len))
            let ar' := (ar.bump (8 * len.toNat)).retire (inRange cPtr' (8 * ws.length))
            let dNew : BitVec 64 → Prop :=
              fun k => inRange p 32 k ∨ inRange nbuf (8 * wsL.length) k
            have hpack : (WithDom (FmpqPolyBufAt p n hd wsL) dNew ⋆
                (FlintArenaAt arena ar' ⋆ R))
                  (storeMem (storeMem ml i64 p nbuf) i64 (p + 24#64) len) :=
              fmpqPolyBufAt_withDom_pack (p := p) (cPtr := nbuf) (hd := hd) (n := n) (ws := wsL)
                (D := dNew) (by omega) (by omega) (fun _ => Iff.rfl)
                (by rw [← hlenBv]; framecalc using hAbs)
            have hcons : ar.Conserves ar' dOld dNew := by
              intro k
              have hd1 := hdOld' k
              have hdlt : ar.Delta ar' k ↔ inRange nbuf (8 * len.toNat) k := by
                rw [hnbufEq]; simp [ar', ArenaState.Delta, ArenaState.retire, ArenaState.bump]
              dsimp only [ar', dNew, ArenaState.retire, ArenaState.bump] at hdlt ⊢
              rw [hwsLLen]; grind
            refine ⟨hst1, hst2, ?_⟩
            exact (hQ 1#64 ar' wsL dNew _ (Or.inr rfl)
              (ArenaState.Wf.retire hwf1)
              (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _))
              hcons (fun h => by omega)).1
              rfl (by omega) (by omega) htake (by framecalc using hpack)
        · wp_unfold
          exact hJ 0#64 m1 ⟨wsInit, Nat.zero_le _, hwsInitLen, by simp, by framecalc using hflat1⟩

/-- `fmpq_poly_pow_bi(pool, base, exp) -> h`: exact binary exponentiation `zb ^ exp.toNat`. -/
theorem fmpq_poly_pow_bi_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs m Q X, fmpqPolyPowBiSpec xs m Q X → Func.wp Γ fmpq_poly_pow_bi.body xs m Q X := by
  rintro ⟨pool, base, exp, ⟨⟩⟩ m Q X ⟨st, zb, R, hwf, hdb, hm, hQ⟩
  dsimp only [Func.wp, fmpq_poly_pow_bi, fmpq_poly_pow_bi_body]
  fbranch hexp0 hexpNz
  · have h0 : exp.toNat = 0 := bv64_eq_zero_toNat hexp0
    exact hQ 3#64 st m hwf (PoolState.Extends.refl st)
      (Or.inr (by rw [h0, polyIntPow]; exact BigInt.Denotes.one st)) hm
  have hexpPos : 0 < exp.toNat := bv64_ne_zero_toNat_pos hexpNz
  fbranch hb0 hbNe0
  · have hzb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hb0
    have hp0 : polyIntPow zb exp.toNat = 0 := by
      rw [hzb0, polyIntPow_eq_pow]; cases h : exp.toNat with
      | zero => omega
      | succ k => simp [Int.pow_succ]
    exact hQ 1#64 st m hwf (PoolState.Extends.refl st)
      (Or.inr (by rw [hp0]; exact BigInt.Denotes.zero st)) hm
  fbranch hb1 hbNe1
  · have hzb1 : zb = 1 := (BigInt.Denotes.eq_three_iff hdb).mp hb1
    have hp1 : polyIntPow zb exp.toNat = 1 := by
      rw [hzb1, polyIntPow_eq_pow]; exact Int.one_pow
    exact hQ 3#64 st m hwf (PoolState.Extends.refl st)
      (Or.inr (by rw [hp1]; exact BigInt.Denotes.one st)) hm
  fwhile_vars (μ := fun _ _ e => e.toNat)
    (inv := fun acc b e ml =>
      ∃ (stl : PoolState) (zacc zbl : Int),
        stl.Wf ∧ st.Extends stl ∧
        BigInt.Denotes stl acc zacc ∧ BigInt.Denotes stl b zbl ∧
        zacc * zbl ^ e.toNat = zb ^ exp.toNat ∧ (BiPool.At pool stl ⋆ R) ml)
  · rintro ⟨stl, zacc, zbl, hwfL, hExtL, hdacc, hdbL, hInv, hml⟩
    fbranch heNz he0
    · have hePos : 0 < e.toNat := bv64_ne_zero_toNat_pos heNz
      have heShr : (e >>> 1).toNat = e.toNat / 2 := by
        change (e >>> 1#64).toNat = e.toNat / 2
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      fjoin_vars (inv := fun acc2 m2 =>
        ∃ (st2 : PoolState) (zacc2 : Int),
          st2.Wf ∧ st.Extends st2 ∧
          BigInt.Denotes st2 acc2 zacc2 ∧ BigInt.Denotes st2 b zbl ∧
          zacc2 * (zbl * zbl) ^ (e.toNat / 2) = zb ^ exp.toNat ∧ (BiPool.At pool st2 ⋆ R) m2)
      · rintro ⟨st2, zacc2, hwf2, hExt2, hdacc2, hdb2, hInv2, hm2⟩
        wp_unfold
        fjoin_vars (inv := fun b3 m3 =>
          ∃ (st3 : PoolState) (zb3 : Int),
            st3.Wf ∧ st.Extends st3 ∧
            BigInt.Denotes st3 acc2 zacc2 ∧ BigInt.Denotes st3 b3 zb3 ∧
            zacc2 * zb3 ^ (e >>> 1).toNat = zb ^ exp.toNat ∧ (BiPool.At pool st3 ⋆ R) m3)
        · rintro ⟨st3, zb3, hwf3, hExt3, hdacc3, hdb3, hInv3, hm3⟩
          wp_unfold
          exact hBack acc2 b3 (e >>> 1) m3 (by omega)
            ⟨st3, zacc2, zb3, hwf3, hExt3, hdacc3, hdb3, hInv3, hm3⟩
        · fbranch hne0 heq0
          · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, zbl, zbl, R, hwf2, hdb2, hdb2, hm2, ?_⟩
            dsimp only; intro b3 st3 m3 hwf3 hExt23 hb3Res hm3
            have hExt03 := PoolState.Extends.trans hExt2 hExt23
            fbranch hb30 hb3Ne
            · exact hQ 0#64 st3 m3 hwf3 hExt03 (Or.inl rfl) hm3
            · have hb3D : BigInt.Denotes st3 b3 (zbl * zbl) := hb3Res.resolve_left hb3Ne
              exact hJ b3 m3 ⟨st3, zbl * zbl, hwf3, hExt03, BigInt.Denotes.mono hExt23 hdacc2,
                hb3D, by rw [heShr]; exact hInv2, hm3⟩
          · have hdiv0 : e.toNat / 2 = 0 := by
              have := congrArg BitVec.toNat heq0; rw [heShr] at this; exact this
            refine hJ b m2 ⟨st2, zbl, hwf2, hExt2, hdacc2, hdb2, ?_, hm2⟩
            rw [heShr, hdiv0]; rw [hdiv0] at hInv2; simpa using hInv2
      · have hbit : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        have hsq : zbl * zbl = zbl ^ 2 := by simp [Int.pow_succ]
        fbranch hodd heven
        · have hmod1 : e.toNat % 2 = 1 := by
            have hne : e.toNat % 2 ≠ 0 := fun h0 =>
              hodd (BitVec.eq_of_toNat_eq (by change (e &&& 1#64).toNat = 0; rw [hbit]; exact h0))
            omega
          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, zacc, zbl, R, hwfL, hdacc, hdbL, hml, ?_⟩
          dsimp only; intro acc2 st2 m2 hwf2 hExtL2 hacc2Res hm2
          have hExt02 := PoolState.Extends.trans hExtL hExtL2
          fbranch hacc0 haccNe
          · exact hQ 0#64 st2 m2 hwf2 hExt02 (Or.inl rfl) hm2
          · have hacc2D : BigInt.Denotes st2 acc2 (zacc * zbl) := hacc2Res.resolve_left haccNe
            refine hJ acc2 m2 ⟨st2, zacc * zbl, hwf2, hExt02, hacc2D,
              BigInt.Denotes.mono hExtL2 hdbL, ?_, hm2⟩
            have hpow : (zbl * zbl) ^ (e.toNat / 2) = zbl ^ (2 * (e.toNat / 2)) := by
              rw [hsq, ← Int.pow_mul]
            rw [hpow, Int.mul_assoc, ← Int.pow_succ',
                show 2 * (e.toNat / 2) + 1 = e.toNat by omega]
            exact hInv
        · have hmod0 : e.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat heven; simpa [hbit] using this
          refine hJ acc ml ⟨stl, zacc, hwfL, hExtL, hdacc, hdbL, ?_, hml⟩
          have hpow : (zbl * zbl) ^ (e.toNat / 2) = zbl ^ (2 * (e.toNat / 2)) := by
            rw [hsq, ← Int.pow_mul]
          rw [hpow, show 2 * (e.toNat / 2) = e.toNat by omega]; exact hInv
    · have he0N : e.toNat = 0 := bv64_eq_zero_toNat he0
      rw [he0N, Int.pow_zero, Int.mul_one] at hInv
      exact hQ acc stl ml hwfL hExtL (Or.inr (by rw [polyIntPow_eq_pow, ← hInv]; exact hdacc)) hml
  · wp_unfold
    exact hJ 3#64 base exp m ⟨st, 1, zb, hwf, PoolState.Extends.refl st,
      BigInt.Denotes.one st, hdb, Int.one_mul _, hm⟩

/-! ## 3. Normalization & Canonicalisation (`4`–`5`) -/

/-- `fmpq_poly_normalise(p)`: strips trailing `BI_ZERO` handles and resets `den = 1` if zero. -/
theorem fmpq_poly_normalise_wp (Γ : Env) :
    ∀ xs m Q X, fmpqPolyNormaliseSpec xs m Q X →
      Func.wp Γ fmpq_poly_normalise.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, cs, den, alloc, dP, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hdP, hflat⟩ :=
    fmpqPolyRawAtCap_withDom_unpack hm
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldPtr : loadVal m i64 p = some cPtr := loadVal_cell64 (by framecalc using hflat)
  dsimp only [Func.wp, fmpq_poly_normalise, fmpq_poly_normalise_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 cs.length, hldLen, ?_⟩
  fwhile_vars (μ := fun len => len.toNat)
    (inv := fun len ml =>
      ml = m ∧ len.toNat ≤ cs.length ∧
      ∀ i, len.toNat ≤ i → i < cs.length → cs.getD i 0 = 0)
  · rintro ⟨rfl, hle, hzeros⟩
    refine wp_join_state0 (α := Unit) (fun _ ml' =>
      ml' = ml ∧ zPolyNormalise cs = cs.take len.toNat) (fun _ _ ml' hExit => ?_) (fun J hJ => ?_)
    · rcases hExit with ⟨rfl, hnormEq⟩
      obtain ⟨hok1, hm1⟩ := store_cell64 len
        (by framecalc using hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆ _) ml')
      wp_unfold; refine ⟨hok1, ?_⟩
      refine wp_join_state0 (α := Unit) (fun _ m2 =>
        (WithDom (FmpqPolyRawAtCap st p (zPolyNormalise cs)
          (if zPolyNormalise cs = [] then 1 else den) alloc) dP ⋆ R) m2)
        (fun _ _ m2 hm2 => by wp_unfold; exact hQ _ hm2) (fun J2 hJ2 => ?_)
      fbranch hlen0 hlenNz
      · have h0 : len.toNat = 0 := bv64_eq_zero_toNat hlen0
        have hnormNil : zPolyNormalise cs = [] := by rw [hnormEq, h0]; rfl
        obtain ⟨hok2, hm2⟩ := store_cell64 3#64
          (by framecalc using hm1 :
            (cell64 (p + 8#64) hd ⋆ _) (storeMem ml' i64 (p + 16#64) len))
        wp_unfold; refine ⟨hok2, hJ2 () _ ?_⟩
        simp only [hnormNil, ↓reduceIte]
        have hm2' : (cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 ([] : FmpzPoly).length) ⋆
            cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R)
              (storeMem (storeMem ml' i64 (p + 16#64) len) i64 (p + 8#64) 3#64) := by
          have hlenZero : len = 0#64 := hlen0
          have hm2a := hm2
          rw [hlenZero] at hm2a
          rw [hlenZero]
          framecalc using hm2a
        exact fmpqPolyRawAtCap_withDom_pack (hs := []) (tail := hs ++ tail) (by decide) rfl
          (by simp [hal]) hlt trivial (BigInt.Denotes.one st) hdP hm2'
      · have hpos : 0 < len.toNat := bv64_ne_zero_toNat_pos hlenNz
        have hnormNe : zPolyNormalise cs ≠ [] := by
          intro h; rw [hnormEq, List.take_eq_nil_iff] at h
          rcases h with h1 | h2
          · omega
          · subst h2; simp at hle; omega
        have hlenBv : len = BitVec.ofNat 64 (zPolyNormalise cs).length := by
          rw [hnormEq, List.length_take_of_le hle]; simp
        have hsplit : hs ++ tail = hs.take len.toNat ++ (hs.drop len.toNat ++ tail) := by
          rw [← List.append_assoc, List.take_append_drop]
        refine hJ2 () _ ?_
        simp only [hnormNe, ↓reduceIte]
        refine fmpqPolyRawAtCap_withDom_pack (hs := hs.take len.toNat)
          (tail := hs.drop len.toNat ++ tail) hdnz
          (by rw [hnormEq, List.length_take_of_le (by omega), List.length_take_of_le hle])
          (by simp only [List.length_take, List.length_append, List.length_drop]; omega) hlt
          (by rw [hnormEq]; exact BigIntListDenotes.take len.toNat hden) hdd hdP ?_
        rw [hlenBv] at hm1; rw [← hsplit]; framecalc using hm1
    · fbranch hgt h0
      · have hpos : 0 < len.toNat := by simp at hgt; exact hgt
        have hidx : (len - 1#64).toNat = len.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ len.toNat; omega)]; rfl
        have hltArr : (len - 1#64).toNat < (hs ++ tail).length := by simp [hlen]; omega
        have hldElem : loadVal ml i64 (cPtr + (len - 1#64) * 8#64) =
            some ((hs ++ tail)[(len - 1#64).toNat]'hltArr) :=
          qp_array64_load_idx hltArr (by framecalc using hflat)
        have hgetHs : (hs ++ tail)[(len - 1#64).toNat]'hltArr = hs[len.toNat - 1]'(by omega) := by
          rw [List.getElem_append_left (by omega)]; congr 1
        have hdenLast : BigInt.Denotes st (hs[len.toNat - 1]'(by omega))
            (cs[len.toNat - 1]'(by omega)) :=
          BigIntListDenotes.getElem hden (len.toNat - 1) (by omega) (by omega)
        refine ⟨cPtr, hldPtr, (hs ++ tail)[(len - 1#64).toNat]'hltArr, hldElem, ?_⟩
        fbranch hzero hnz
        · rw [hgetHs] at hzero
          have hcs0 : cs[len.toNat - 1]'(by omega) = 0 :=
            (BigInt.Denotes.eq_one_iff hdenLast).mp hzero
          refine hBack (len - 1#64) ml (by omega) ⟨rfl, by omega, fun i hi1 hi2 => ?_⟩
          by_cases he : i = len.toNat - 1
          · subst he; rw [list_getD_lt (by omega)]; exact hcs0
          · exact hzeros i (by omega) hi2
        · rw [hgetHs] at hnz
          have hcsNz : cs.getD (len.toNat - 1) 0 ≠ 0 := by
            rw [list_getD_lt (by omega)]
            exact fun h0 => hnz ((BigInt.Denotes.eq_one_iff hdenLast).mpr h0)
          exact hJ () ml ⟨rfl, zPolyNormalise_eq_take hle hzeros (Or.inr hcsNz)⟩
      · have hlen0 : len.toNat = 0 := by simp at h0; exact h0
        exact hJ () ml ⟨rfl, zPolyNormalise_eq_take hle hzeros (Or.inl hlen0)⟩
  · wp_unfold
    have hcsToNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hJ (BitVec.ofNat 64 cs.length) m ⟨rfl, by omega, fun i h1 h2 => by omega⟩

private theorem qp_can_set_den_drop {st st' : PoolState} {hsI hs0 : List (BitVec 64)}
    {csDst : FmpzPoly} {idx : Nat} {vH : BitVec 64}
    (hExt : st.Extends st') (hidx : idx < hsI.length) (hcs : idx < csDst.length)
    (hlen0 : hs0.length = hsI.length)
    (hden : BigIntListDenotes st (hsI.take idx) (csDst.take idx))
    (hdrop : hsI.drop idx = hs0.drop idx)
    (hv : BigInt.Denotes st' vH (csDst[idx]'hcs)) :
    BigIntListDenotes st' ((hsI.set idx vH).take (idx + 1)) (csDst.take (idx + 1)) ∧
    (hsI.set idx vH).drop (idx + 1) = hs0.drop (idx + 1) := by
  constructor
  · rw [List.take_succ_eq_append_getElem (by simp; exact hidx),
        List.take_succ_eq_append_getElem hcs, List.getElem_set_self]
    have htk : (hsI.set idx vH).take idx = hsI.take idx := by
      apply List.ext_getElem (by simp)
      intro k hk1 _; simp only [List.length_take, List.length_set] at hk1
      simp [List.getElem_set_ne (by omega : idx ≠ k)]
    rw [htk]
    exact BigIntListDenotes.append (BigIntListDenotes.mono hExt hden) ⟨hv, trivial⟩
  · apply List.ext_getElem (by simp [hlen0])
    intro k hk1 _
    have hk1' : k < hsI.length - (idx + 1) := by simpa [List.length_drop] using hk1
    simp only [List.getElem_drop]
    rw [List.getElem_set_ne (by omega : idx ≠ idx + 1 + k)]
    have h1 : (hsI.drop idx)[k + 1]'(by simp; omega) =
        (hs0.drop idx)[k + 1]'(by simp [hlen0]; omega) := by simp [hdrop]
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

private theorem qp_can_load_drop {st st' : PoolState} {p cPtr : BitVec 64}
    {hsI hs0 tail : List (BitVec 64)} {cs : FmpzPoly} {idx : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hilt : idx.toNat < cs.length) (hhsI : hsI.length = cs.length)
    (hhs0 : hs0.length = cs.length) (hden0 : BigIntListDenotes st hs0 cs)
    (hdrop : hsI.drop idx.toNat = hs0.drop idx.toNat)
    (hm : (cell64 p cPtr ⋆ array64 cPtr (hsI ++ tail) ⋆ R) m) :
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (cPtr + idx * 8#64) = some (hs0[idx.toNat]'(by omega)) ∧
    BigInt.Denotes st' (hs0[idx.toNat]'(by omega)) (cs[idx.toNat]'hilt) := by
  have hltArr : idx.toNat < (hsI ++ tail).length := by simp [hhsI]; omega
  have hget : (hsI ++ tail)[idx.toNat]'hltArr = hs0[idx.toNat]'(by omega) := by
    rw [List.getElem_append_left (by omega)]
    have h1 : (hsI.drop idx.toNat)[0]'(by simp [hhsI]; omega) =
        (hs0.drop idx.toNat)[0]'(by simp [hhs0]; omega) := by simp [hdrop]
    simpa using h1
  refine ⟨loadVal_cell64 (by framecalc using hm),
    by rw [← hget]; exact qp_array64_load_idx hltArr (by framecalc using hm),
    BigIntListDenotes.getElem (BigIntListDenotes.mono hExt hden0) idx.toNat (by omega) hilt⟩

private theorem qp_can_fail_slot {pool p cPtr hd : BitVec 64} {st : PoolState}
    {n alloc : Nat} {ws : List (BitVec 64)} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ alloc) (hws : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hdP : ∀ k, dP k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (BiPool.At pool st ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cPtr ws ⋆ R) m) :
    (BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap p alloc) dP ⋆ R) m := by
  have h := fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd)
    (n := n) (alloc := alloc) (ws := ws) (D := dP) (m := m) hn hws hlt hdP (by framecalc using hm)
  framecalc using h

/-- `fmpq_poly_canonicalise(pool, p) -> {0, 1}` preserving exact `alloc` and domain `dP`. -/
theorem fmpq_poly_canonicalise_cap_wp (Γ : Env)
    (hNorm : Γ.Has "fmpq_poly_normalise" fmpqPolyNormaliseSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpqPolyCanonicaliseCapSpec xs m Q X →
      Func.wp Γ fmpq_poly_canonicalise.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, cs, den, alloc, dP, R, hwf, hm, hQ⟩
  let P : FmpqPoly := qPolyNormalise (cs.map fun (c : Int) => (c : Rat) / (den : Rat))
  dsimp only [Func.wp, fmpq_poly_canonicalise, fmpq_poly_canonicalise_body]
  refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st, cs, den, alloc, dP, BiPool.At pool st ⋆ R, hwf, by framecalc using hm, ?_⟩
  dsimp only; intro m1 hm1
  let cs0 := zPolyNormalise cs
  let den0 : Int := if cs0 = [] then 1 else den
  have hP0 : P = qPolyNormalise (cs0.map fun (c : Int) => (c : Rat) / (den0 : Rat)) := by
    by_cases h0 : cs0 = []
    · simp only [P, cs0, den0, h0, ↓reduceIte, List.map_nil, qPolyNormalise]
      apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) qPolyIsNormal_nil
      intro i
      rw [qPolyNormalise_getD, qPolyDivMap_getD]
      have hci : cs.getD i 0 = 0 := by
        dsimp only [cs0] at h0; rw [← zPolyNormalise_getD, h0]; rfl
      rw [hci]; change (0 : Rat) / (den : Rat) = 0; grind
    · simp only [P, cs0, den0, h0, ↓reduceIte]
      apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
      intro i
      rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDivMap_getD, qPolyDivMap_getD,
          zPolyNormalise_getD]
  obtain ⟨cPtr, hd0, hs0, tail0, hdnz0, hlen0, hal0, hlt0, hden0, hdd0, hdP0, hflat1⟩ :=
    fmpqPolyRawAtCap_withDom_unpack hm1
  have hlen0' : hs0.length = cs0.length := hlen0
  have hldDen0 : loadVal m1 i64 (p + 8#64) = some hd0 := loadVal_cell64 (by framecalc using hflat1)
  wp_unfold; refine ⟨hd0, hldDen0, ?_⟩
  fbranch hdenZero hdenNz
  · exact absurd ((BigInt.Denotes.eq_one_iff hdd0).mp hdenZero) hdnz0
  have hldLen0 : loadVal m1 i64 (p + 16#64) = some (BitVec.ofNat 64 cs0.length) :=
    loadVal_cell64 (by framecalc using hflat1)
  refine ⟨BitVec.ofNat 64 cs0.length, hldLen0, ?_⟩
  fbranch hlenZero hlenNz
  · have hcs0Nil : cs0 = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlenZero
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cs0.length < 2 ^ 64)] at this)
    obtain ⟨hok, hm2⟩ := store_cell64 3#64
      (by framecalc using hflat1 : (cell64 (p + 8#64) hd0 ⋆ _) m1)
    refine ⟨hok, ?_⟩
    have hPnil : P = qPolyOfZPoly [] 1 := by rw [hP0, hcs0Nil]; rfl
    have hpack : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R))
        (storeMem m1 i64 (p + 8#64) 3#64) :=
      fmpqPolyAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := 3#64)
        (cs := []) (den := 1) (P := P) (hs := []) (tail := hs0 ++ tail0) (alloc := alloc) (D := dP)
        (by decide) rfl (fun _ => rfl) (fun h => absurd rfl h) hPnil rfl (by simp [hal0]) hlt0
        trivial (BigInt.Denotes.one st) hdP0
        (by have hm2' := hm2; rw [show cs0.length = 0 by rw [hcs0Nil]; rfl] at hm2'
            framecalc using hm2')
    exact (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (by framecalc using hpack)
  -- cs0 ≠ []
  have hcs0Ne : cs0 ≠ [] := fun h => hlenNz (by rw [h]; rfl)
  have hcs0Nat : (BitVec.ofNat 64 cs0.length).toNat = cs0.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cs0.length < 2 ^ 64)]
  -- Join point after optional sign flip (now den > 0)
  refine wp_join_state0 (α := Unit) (fun _ m2 =>
    ∃ (st2 : PoolState) (cs1 : FmpzPoly) (den1 : Nat) (hd1 : BitVec 64) (hs1 : List (BitVec 64)),
      st2.Wf ∧ st.Extends st2 ∧
      0 < den1 ∧ zPolyIsNormal cs1 ∧ cs1 ≠ [] ∧ cs1.length = cs0.length ∧
      P = qPolyOfZPoly cs1 den1 ∧
      hs1.length = cs1.length ∧ hs1.length + tail0.length = alloc ∧
      BigIntListDenotes st2 hs1 cs1 ∧ BigInt.Denotes st2 hd1 (den1 : Int) ∧
      (BiPool.At pool st2 ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd1 ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs1 ++ tail0) ⋆ R) m2)
    (fun _ _ m2 hm2 => ?_) (fun J hJ => ?_)
  · rcases hm2 with ⟨st2, cs1, den1, hd1, hs1, hwf2, hExt2, hdp1, hn1, hne1, hcs1Len, hP1,
      hlen1, hal1, hden1, hdd1, hflat2⟩
    have hcs1Nat : (BitVec.ofNat 64 cs1.length).toNat = cs1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hldDen1 : loadVal m2 i64 (p + 8#64) = some hd1 :=
      loadVal_cell64 (by framecalc using hflat2)
    wp_unfold; refine ⟨hd1, hldDen1, ?_⟩
    fbranch hdenOne hdenNeOne
    · have hd1Eq : den1 = 1 := by
        have := (BigInt.Denotes.eq_three_iff hdd1).mp hdenOne; omega
      have hpack : (WithDom (FmpqPolyAtCap st2 p P alloc) dP ⋆ (BiPool.At pool st2 ⋆ R)) m2 :=
        fmpqPolyAtCap_withDom_pack (st := st2) (p := p) (cPtr := cPtr) (hd := hd1)
          (cs := cs1) (den := den1) (P := P) (hs := hs1) (tail := tail0) (alloc := alloc) (D := dP)
          hdp1 hn1 (fun h => absurd h hne1) (fun _ => by rw [hd1Eq]; exact Nat.gcd_one_right _)
          hP1 hlen1 hal1 hlt0 hden1 hdd1 hdP0 (by framecalc using hflat2)
      exact (hQ 1#64 st2 m2 (Or.inr rfl) hwf2 hExt2).1 rfl (by framecalc using hpack)
    -- Loop to compute g = gcd(den1, content(cs1))
    refine ⟨hd1, hldDen1, ?_⟩
    fwhile_vars (μ := fun _ i => cs1.length - i.toNat)
      (inv := fun gH i ml =>
        ∃ (stl : PoolState) (g : Nat),
          stl.Wf ∧ st2.Extends stl ∧ i.toNat ≤ cs1.length ∧ 0 < g ∧
          g = (cs1.take i.toNat).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 ∧
          BigInt.Denotes stl gH (g : Int) ∧
          (BiPool.At pool stl ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd1 ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs1 ++ tail0) ⋆ R) ml)
    · rintro ⟨stl, g, hwfL, hExtL, hile, hgPos, hgEq, hdg, hml⟩
      have hExt0L := PoolState.Extends.trans hExt2 hExtL
      have hldLen1 : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 cs1.length) :=
        loadVal_cell64 (by framecalc using hml)
      wp_unfold; refine ⟨BitVec.ofNat 64 cs1.length, hldLen1, ?_⟩
      fbranch hilt hige
      · rw [hcs1Nat] at hilt
        have hldP : loadVal ml i64 p = some cPtr := loadVal_cell64 (by framecalc using hml)
        have hltArr : i.toNat < (hs1 ++ tail0).length := by simp [hal1]; omega
        have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some ((hs1 ++ tail0)[i.toNat]'hltArr) :=
          qp_array64_load_idx hltArr (by framecalc using hml)
        have hgetHs : (hs1 ++ tail0)[i.toNat]'hltArr = hs1[i.toNat]'(by omega) :=
          List.getElem_append_left (by omega)
        have hciDen : BigInt.Denotes stl (hs1[i.toNat]'(by omega)) (cs1[i.toNat]'hilt) :=
          BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden1) i.toNat (by omega) hilt
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hfoldNext : (cs1.take (i.toNat + 1)).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 =
            Nat.gcd g (cs1[i.toNat]'hilt).natAbs := by
          rw [List.take_succ_eq_append_getElem hilt, List.foldl_append, ← hgEq]; rfl
        refine ⟨cPtr, hldP, (hs1 ++ tail0)[i.toNat]'hltArr, hldCi, ?_⟩
        fjoin_vars (inv := fun gNext mNext =>
          ∃ (stN : PoolState) (gN : Nat),
            stN.Wf ∧ st2.Extends stN ∧ 0 < gN ∧
            gN = (cs1.take (i.toNat + 1)).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 ∧
            BigInt.Denotes stN gNext (gN : Int) ∧
            (BiPool.At pool stN ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd1 ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs1 ++ tail0) ⋆ R) mNext)
        · rintro ⟨stN, gN, hwfN, hExtN, hgNPos, hgNEq, hdgN, hmN⟩
          wp_unfold
          exact hBack gNext (i + 1#64) mNext (by omega)
            ⟨stN, gN, hwfN, hExtN, by omega, hgNPos, by rw [hi1]; exact hgNEq, hdgN, hmN⟩
        · fbranch hciNz hciZero
          · rw [hgetHs] at hciNz ⊢
            refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, (g : Int), cs1[i.toNat]'hilt, _, hwfL, hdg, hciDen,
              by framecalc using hml, ?_⟩
            dsimp only; intro g2 st3 m3 hwf3 hExtL3 hg2Res hm3
            have hExt23 := PoolState.Extends.trans hExtL hExtL3
            have hExt03 := PoolState.Extends.trans hExt2 hExt23
            fbranch hgOom hgOk
            · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
                fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd1)
                  (n := cs1.length) (alloc := alloc) (ws := hs1 ++ tail0) (D := dP)
                  (by omega) (by simp [hal1]) hlt0 hdP0 (by framecalc using hm3)
              exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (by framecalc using hslot)
            · have hg2Den : BigInt.Denotes st3 g2 (Nat.gcd g (cs1[i.toNat]'hilt).natAbs : Int) := by
                have h := hg2Res.resolve_left hgOk
                simpa [Int.natAbs_natCast] using h
              fbranch hgOne hgNeOne
              · have hg1 : Nat.gcd g (cs1[i.toNat]'hilt).natAbs = 1 := by
                  have := (BigInt.Denotes.eq_three_iff hg2Den).mp hgOne; omega
                have hgcdAll : Nat.gcd (zPolyContent cs1) den1 = 1 := by
                  have hdvd : Nat.gcd (zPolyContent cs1) den1 ∣
                      (cs1.take (i.toNat + 1)).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 := by
                    rw [zPolyContent_foldl_gcd]
                    have hdvdTake : zPolyContent cs1 ∣ zPolyContent (cs1.take (i.toNat + 1)) :=
                      dvd_zPolyContent_of_forall fun c hc =>
                        zPolyContent_dvd_mem (List.mem_of_mem_take hc)
                    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hdvdTake)
                      (Nat.gcd_dvd_right _ _)
                  rw [hfoldNext, hg1] at hdvd
                  exact Nat.eq_one_of_dvd_one hdvd
                have hpack :
                    (WithDom (FmpqPolyAtCap st3 p P alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
                  fmpqPolyAtCap_withDom_pack (st := st3) (p := p) (cPtr := cPtr)
                    (hd := hd1) (cs := cs1) (den := den1) (P := P) (hs := hs1) (tail := tail0)
                    (alloc := alloc) (D := dP) hdp1 hn1 (fun h => absurd h hne1) (fun _ => hgcdAll)
                    hP1 hlen1 hal1 hlt0 (BigIntListDenotes.mono hExt23 hden1)
                    (BigInt.Denotes.mono hExt23 hdd1) hdP0 (by framecalc using hm3)
                exact (hQ 1#64 st3 m3 (Or.inr rfl) hwf3 hExt03).1 rfl (by framecalc using hpack)
              · have hg2Pos : 0 < Nat.gcd g (cs1[i.toNat]'hilt).natAbs :=
                  Nat.pos_of_ne_zero fun h => (by omega : g ≠ 0) (Nat.gcd_eq_zero_iff.mp h).1
                exact hJ g2 m3 ⟨st3, Nat.gcd g (cs1[i.toNat]'hilt).natAbs, hwf3, hExt23, hg2Pos,
                  hfoldNext.symm, hg2Den, by framecalc using hm3⟩
          · rw [hgetHs] at hciZero
            have hci0 : cs1[i.toNat]'hilt = 0 := (BigInt.Denotes.eq_one_iff hciDen).mp hciZero
            refine hJ gH ml ⟨stl, g, hwfL, hExtL, hgPos, ?_, hdg, hml⟩
            rw [hfoldNext, hci0]; simp
      · rw [hcs1Nat] at hige
        have hiEq : i.toNat = cs1.length := by omega
        rw [hiEq, List.take_length, zPolyContent_foldl_gcd] at hgEq
        -- g = Nat.gcd (zPolyContent cs1) den1; now divide p->den and coeffs by g
        have hcan := fmpq_poly_canonicalise_div hdp1 hn1 hne1
        dsimp only at hcan
        obtain ⟨_, hden'Pos, hcs'Norm, hcs'Ne, hgcd1', hP'⟩ := hcan
        have hldD : loadVal ml i64 (p + 8#64) = some hd1 := loadVal_cell64 (by framecalc using hml)
        refine ⟨hd1, hldD, ?_⟩
        refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (den1 : Int), (g : Int), 0#64, _, hwfL, BigInt.Denotes.mono hExtL hdd1, hdg,
          by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte]
             framecalc using hml, ?_⟩
        dsimp only; intro ndH _ st3 m3 hwf3 hExtL3 hdivRes hm3
        simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm3
        have hExt23 := PoolState.Extends.trans hExtL hExtL3
        have hExt03 := PoolState.Extends.trans hExt2 hExt23
        fbranch hndOom hndOk
        · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
            fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd1)
              (n := cs1.length) (alloc := alloc) (ws := hs1 ++ tail0) (D := dP)
              (by omega) (by simp [hal1]) hlt0 hdP0 (by framecalc using hm3)
          exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (by framecalc using hslot)
        · have hndDen : BigInt.Denotes st3 ndH ((den1 / g : Nat) : Int) := by
            rcases hdivRes with h | ⟨_, hqd, _⟩
            · exact absurd h hndOk
            · have heq : (den1 : Int).ediv (g : Int) = ((den1 / g : Nat) : Int) := rfl
              rwa [heq] at hqd
          obtain ⟨hstD, hm4⟩ := store_cell64 ndH
            (by framecalc using hm3 :
              (cell64 (p + 8#64) hd1 ⋆
                (BiPool.At pool st3 ⋆ cell64 p cPtr ⋆
                 cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
                 cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                 array64 cPtr (hs1 ++ tail0) ⋆ R)) m3)
          wp_unfold; refine ⟨hstD, ?_⟩
          let cs' := cs1.map fun c => c.ediv (g : Int)
          fwhile_vars (μ := fun j => cs1.length - j.toNat)
            (inv := fun j mj =>
              ∃ (stj : PoolState) (hsJ : List (BitVec 64)),
                stj.Wf ∧ st3.Extends stj ∧ j.toNat ≤ cs1.length ∧ hsJ.length = cs1.length ∧
                BigIntListDenotes stj (hsJ.take j.toNat) (cs'.take j.toNat) ∧
                hsJ.drop j.toNat = hs1.drop j.toNat ∧
                (BiPool.At pool stj ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
                 cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
                 cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                 array64 cPtr (hsJ ++ tail0) ⋆ R) mj)
          · rintro ⟨stj, hsJ, hwfJ, hExt3J, hjle, hhsJLen, hdenJ, hdropJ, hmj⟩
            have hExt0J := PoolState.Extends.trans hExt03 hExt3J
            have hldL : loadVal mj i64 (p + 16#64) = some (BitVec.ofNat 64 cs1.length) :=
              loadVal_cell64 (by framecalc using hmj)
            wp_unfold; refine ⟨BitVec.ofNat 64 cs1.length, hldL, ?_⟩
            fbranch hjlt hjge
            · rw [hcs1Nat] at hjlt
              obtain ⟨hldP, hldCi, hciDen⟩ := qp_can_load_drop (m := mj)
                (PoolState.Extends.trans hExt23 hExt3J) hjlt hhsJLen hlen1 hden1 hdropJ
                (by framecalc using hmj)
              have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨cPtr, hldP, hs1[j.toNat]'(by omega), hldCi, ?_⟩
              refine wp_join_state0 (α := Unit) (fun _ mN =>
                ∃ (stN : PoolState) (hsN : List (BitVec 64)),
                  stN.Wf ∧ st3.Extends stN ∧ hsN.length = cs1.length ∧
                  BigIntListDenotes stN (hsN.take (j.toNat + 1)) (cs'.take (j.toNat + 1)) ∧
                  hsN.drop (j.toNat + 1) = hs1.drop (j.toNat + 1) ∧
                  (BiPool.At pool stN ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
                   cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
                   cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                   array64 cPtr (hsN ++ tail0) ⋆ R) mN)
                (fun _ _ mN hmN => by
                  rcases hmN with ⟨stN, hsN, hwfN, hExtN, hhsNLen, hdenN, hdropN, hmN'⟩
                  wp_unfold
                  exact hBack (j + 1#64) mN (by omega)
                    ⟨stN, hsN, hwfN, hExtN, by omega, hhsNLen,
                     by rw [hj1]; exact hdenN, by rw [hj1]; exact hdropN, hmN'⟩)
                (fun J2 hJ2 => ?_)
              fbranch hciNz hciZero
              · refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
                refine ⟨stj, cs1[j.toNat]'hjlt, (g : Int), 0#64, _, hwfJ, hciDen,
                  BigInt.Denotes.mono (PoolState.Extends.trans hExtL3 hExt3J) hdg,
                  by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte];
                     framecalc using hmj, ?_⟩
                dsimp only; intro qH _ st4 m4 hwf4 hExtJ4 hdivQ hm4
                simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm4
                have hExt34 := PoolState.Extends.trans hExt3J hExtJ4
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                fbranch hqOom hqOk
                · exact (hQ 0#64 st4 m4 (Or.inl rfl) hwf4 hExt04).2 rfl
                    (qp_can_fail_slot (n := cs1.length) (ws := hsJ ++ tail0) (m := m4)
                      (by omega) (by simp [hhsJLen]; omega) hlt0 hdP0 (by framecalc using hm4))
                · have hqDen : BigInt.Denotes st4 qH ((cs1[j.toNat]'hjlt).ediv (g : Int)) := by
                    rcases hdivQ with h | ⟨_, hqd, _⟩
                    · exact absurd h hqOk
                    · exact hqd
                  have hltArr : j.toNat < (hsJ ++ tail0).length := by simp [hhsJLen]; omega
                  have hldP4 : loadVal m4 i64 p = some cPtr :=
                    loadVal_cell64 (by framecalc using hm4)
                  obtain ⟨hstQ, hm5⟩ := qp_array64_store_idx (i := j) (v := qH) hltArr
                    (by framecalc using hm4 : (array64 cPtr (hsJ ++ tail0) ⋆ _) m4)
                  rw [List.set_append_left j.toNat qH (by omega)] at hm5
                  obtain ⟨hdenN, hdropN⟩ := qp_can_set_den_drop
                    hExtJ4 (by omega) (by simp [cs']; omega) (by omega) hdenJ hdropJ
                    (by simpa [cs'] using hqDen)
                  wp_unfold; refine ⟨cPtr, hldP4, hstQ, hJ2 () _ ⟨st4, hsJ.set j.toNat qH, hwf4,
                    hExt34, by simp [hhsJLen], hdenN, hdropN, by framecalc using hm5⟩⟩
              · have hci0 : cs1[j.toNat]'hjlt = 0 := (BigInt.Denotes.eq_one_iff hciDen).mp hciZero
                refine hJ2 () mj ⟨stj, hsJ, hwfJ, hExt3J, hhsJLen, ?_, ?_, hmj⟩
                · rw [List.take_succ_eq_append_getElem (by omega),
                      List.take_succ_eq_append_getElem (by simp [cs']; omega)]
                  have hgetJ' : hsJ[j.toNat]'(by omega) = 1#64 := by
                    have h1 : (hsJ.drop j.toNat)[0]'(by simp [hhsJLen]; omega) =
                        (hs1.drop j.toNat)[0]'(by simp [hlen1]; omega) := by simp [hdropJ]
                    simpa [hciZero] using h1
                  rw [hgetJ']
                  refine BigIntListDenotes.append hdenJ ⟨?_, trivial⟩
                  simp only [cs', List.getElem_map, hci0]
                  rw [show (0 : Int).ediv (g : Int) = 0 from Int.zero_ediv _]
                  exact BigInt.Denotes.zero stj
                · have := congrArg (List.drop 1) hdropJ
                  simpa [List.drop_drop, Nat.add_comm] using this
            · rw [hcs1Nat] at hjge
              have hjEq : j.toNat = cs1.length := by omega
              rw [hjEq, List.take_of_length_le (by omega),
                  List.take_of_length_le (by simp [cs'])] at hdenJ
              have hpack :
                  (WithDom (FmpqPolyAtCap stj p P alloc) dP ⋆ (BiPool.At pool stj ⋆ R)) mj :=
                fmpqPolyAtCap_withDom_pack (st := stj) (p := p) (cPtr := cPtr)
                  (hd := ndH) (cs := cs') (den := den1 / g) (P := P) (hs := hsJ) (tail := tail0)
                  (alloc := alloc) (D := dP)
                  (by rw [hgEq]; exact hden'Pos) (by dsimp only [cs']; rw [hgEq]; exact hcs'Norm)
                  (fun h => absurd h (by dsimp only [cs']; rw [hgEq]; exact hcs'Ne))
                  (fun _ => by dsimp only [cs']; rw [hgEq]; exact hgcd1')
                  (by dsimp only [cs']; rw [hP1, hgEq]; exact hP'.symm)
                  (by simp [cs', hhsJLen]) (by omega) hlt0 hdenJ
                  (BigInt.Denotes.mono hExt3J hndDen) hdP0
                  (by have hmj' : (cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
                        cell64 (p + 16#64) (BitVec.ofNat 64 cs'.length) ⋆
                        cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                        array64 cPtr (hsJ ++ tail0) ⋆ (BiPool.At pool stj ⋆ R)) mj := by
                        simp only [cs', List.length_map]; framecalc using hmj
                      exact hmj')
              exact (hQ 1#64 stj mj (Or.inr rfl) hwfJ hExt0J).1 rfl (by framecalc using hpack)
          · wp_unfold
            exact hJ 0#64 _ ⟨st3, hs1, hwf3, PoolState.Extends.refl st3, Nat.zero_le _, hlen1,
              by simp [BigIntListDenotes], by simp, by framecalc using hm4⟩
    · wp_unfold
      exact hJ hd1 0#64 m2 ⟨st2, den1, hwf2, PoolState.Extends.refl st2, Nat.zero_le _, hdp1,
        by simp, hdd1, hflat2⟩
  · -- Optional sign flip when den0 < 0
    refine ⟨hd0, hldDen0, ?_⟩
    refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, den0, _, hwf, hdd0, by framecalc using hflat1, ?_⟩
    dsimp only
    fbranch hnegTrue hnegFalse
    · have hdenNeg : den0 < 0 := by
        by_cases hlt : den0 < 0
        · exact hlt
        · simp [hlt] at hnegTrue
      have hldD : loadVal m1 i64 (p + 8#64) = some hd0 := loadVal_cell64 (by framecalc using hflat1)
      refine ⟨hd0, hldD, ?_⟩
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, den0, _, hwf, hdd0, by framecalc using hflat1, ?_⟩
      dsimp only; intro ndH st2 m2 hwf2 hExt02 hndRes hm2
      fbranch hndOom hndOk
      · exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl
          (qp_can_fail_slot (n := cs0.length) (ws := hs0 ++ tail0) (m := m2)
            (by omega) (by simp [hal0]) hlt0 hdP0 (by framecalc using hm2))
      · have hndDen : BigInt.Denotes st2 ndH (-den0) := hndRes.resolve_left hndOk
        obtain ⟨hstD, hm3⟩ := store_cell64 ndH
          (by framecalc using hm2 : (cell64 (p + 8#64) hd0 ⋆ _) m2)
        refine ⟨hstD, ?_⟩
        let csNeg := cs0.map (- ·)
        fwhile_vars (μ := fun i => cs0.length - i.toNat)
          (inv := fun i mi =>
            ∃ (sti : PoolState) (hsI : List (BitVec 64)),
              sti.Wf ∧ st2.Extends sti ∧ i.toNat ≤ cs0.length ∧ hsI.length = cs0.length ∧
              BigIntListDenotes sti (hsI.take i.toNat) (csNeg.take i.toNat) ∧
              hsI.drop i.toNat = hs0.drop i.toNat ∧
              (BiPool.At pool sti ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
               cell64 (p + 16#64) (BitVec.ofNat 64 cs0.length) ⋆
               cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
               array64 cPtr (hsI ++ tail0) ⋆ R) mi)
        · rintro ⟨sti, hsI, hwfI, hExt2I, hile, hhsILen, hdenI, hdropI, hmi⟩
          have hExt0I := PoolState.Extends.trans hExt02 hExt2I
          have hldL : loadVal mi i64 (p + 16#64) = some (BitVec.ofNat 64 cs0.length) :=
            loadVal_cell64 (by framecalc using hmi)
          wp_unfold; refine ⟨BitVec.ofNat 64 cs0.length, hldL, ?_⟩
          fbranch hilt hige
          · rw [hcs0Nat] at hilt
            obtain ⟨hldP, hldCi, hciDen⟩ := qp_can_load_drop (m := mi) hExt0I hilt hhsILen hlen0'
              hden0 hdropI (by framecalc using hmi)
            refine ⟨cPtr, hldP, hs0[i.toNat]'(by omega), hldCi, ?_⟩
            refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨sti, cs0[i.toNat]'hilt, _, hwfI, hciDen, by framecalc using hmi, ?_⟩
            dsimp only; intro ciH st3 m3 hwf3 hExtI3 hciRes hm3'
            have hExt23 := PoolState.Extends.trans hExt2I hExtI3
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            fbranch hciOom hciOk
            · exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl
                (qp_can_fail_slot (n := cs0.length) (ws := hsI ++ tail0) (m := m3)
                  (by omega) (by simp [hhsILen]; omega) hlt0 hdP0 (by framecalc using hm3'))
            · have hciNegDen : BigInt.Denotes st3 ciH (-(cs0[i.toNat]'hilt)) :=
                hciRes.resolve_left hciOk
              have hltArr : i.toNat < (hsI ++ tail0).length := by simp [hhsILen]; omega
              have hldP3 : loadVal m3 i64 p = some cPtr := loadVal_cell64 (by framecalc using hm3')
              obtain ⟨hstC, hm4⟩ := qp_array64_store_idx (i := i) (v := ciH) hltArr
                (by framecalc using hm3' : (array64 cPtr (hsI ++ tail0) ⋆ _) m3)
              rw [List.set_append_left i.toNat ciH (by omega)] at hm4
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              obtain ⟨hdenN, hdropN⟩ := qp_can_set_den_drop
                hExtI3 (by omega) (by simp [csNeg]; omega) (by omega) hdenI hdropI
                (by simpa [csNeg] using hciNegDen)
              wp_unfold; refine ⟨cPtr, hldP3, hstC, hBack (i + 1#64) _ (by omega)
                ⟨st3, hsI.set i.toNat ciH, hwf3, hExt23, by omega, by simp [hhsILen],
                 by rw [hi1]; exact hdenN, by rw [hi1]; exact hdropN, by framecalc using hm4⟩⟩
          · rw [hcs0Nat] at hige
            have hiEq : i.toNat = cs0.length := by omega
            rw [hiEq, List.take_of_length_le (by omega),
                List.take_of_length_le (by simp [csNeg])] at hdenI
            let den1 : Nat := (-den0).toNat
            have hden1Eq : (den1 : Int) = -den0 := by simp only [den1]; omega
            have hden1Pos : 0 < den1 := by omega
            have hnormNeg : zPolyIsNormal csNeg := by
              have h := fmpq_poly_neg_canon (den := 1) (by decide) (zPolyIsNormal_normalise cs)
                (fun _ => rfl) (fun _ => Nat.gcd_one_right _)
              exact h.1
            have hPneg : P = qPolyOfZPoly csNeg den1 := by
              rw [hP0, ← fmpq_poly_neg_both_raw cs0 den0]
              unfold qPolyOfZPoly csNeg
              have hfn : (fun c : Int => (c : Rat) / ((-den0 : Int) : Rat)) =
                  (fun c : Int => (c : Rat) / ((den1 : Nat) : Rat)) := by
                funext c; rw [← hden1Eq]; rfl
              rw [hfn]
            refine hJ () mi ⟨sti, csNeg, den1, ndH, hsI, hwfI, hExt0I, hden1Pos, hnormNeg,
              by intro h; exact hcs0Ne (List.map_eq_nil_iff.mp h), by simp [csNeg], hPneg,
              by simp [csNeg, hhsILen], by omega, hdenI,
              by rw [hden1Eq]; exact BigInt.Denotes.mono hExt2I hndDen,
              by simpa [csNeg] using hmi⟩
        · wp_unfold
          exact hJ 0#64 _ ⟨st2, hs0, hwf2, PoolState.Extends.refl st2, Nat.zero_le _, hlen0',
            by simp [BigIntListDenotes], by simp, by framecalc using hm3⟩
    · have hdenPosI : 0 < den0 := by
        have hden0Eq : den0 = den := by simp [den0, hcs0Ne]
        have hdenNz' : den0 ≠ 0 := hdnz0
        by_cases hlt : den0 < 0
        · simp only [hlt, ↓reduceIte] at hnegFalse; exact absurd hnegFalse (by decide)
        · omega
      let den1 : Nat := den0.toNat
      have hden1Eq : (den1 : Int) = den0 := by simp only [den1]; omega
      have hden1Pos : 0 < den1 := by omega
      have hP1 : P = qPolyOfZPoly cs0 den1 := by
        rw [hP0]; unfold qPolyOfZPoly
        have hfn : (fun c : Int => (c : Rat) / (den0 : Rat)) =
            (fun c : Int => (c : Rat) / ((den1 : Nat) : Rat)) := by
          funext c; rw [← hden1Eq]; rfl
        rw [hfn]
      exact hJ () m1 ⟨st, cs0, den1, hd0, hs0, hwf, PoolState.Extends.refl st, hden1Pos,
        zPolyIsNormal_normalise cs, hcs0Ne, rfl, hP1, hlen0', hal0, hden0,
        by rw [hden1Eq]; exact hdd0, by framecalc using hflat1⟩

/-- `fmpq_poly_canonicalise(pool, p) -> {0, 1}`: `Spec/Poly.lean` corollary. -/
theorem fmpq_poly_canonicalise_wp (Γ : Env)
    (hNorm : Γ.Has "fmpq_poly_normalise" fmpqPolyNormaliseSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpqPolyCanonicaliseSpec xs m Q X →
      Func.wp Γ fmpq_poly_canonicalise.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, cs, den, R, hwf, hm, hQ⟩
  have h1 : (FmpqPolyRawAt st p cs den ⋆ (BiPool.At pool st ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hraw, hr⟩
  obtain ⟨alloc, hcap⟩ := fmpqPolyRawAt_to_rawAtCap hraw
  obtain ⟨dP, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hr⟩)
  exact fmpq_poly_canonicalise_cap_wp Γ hNorm hIsNeg hNeg hGcd hDiv (pool, p, ()) m Q X
    ⟨st, cs, den, alloc, dP, R, hwf, by framecalc using hdom, fun rc st' m' hrc hwf' hExt =>
      ⟨fun h1 hm' => (hQ rc st' m' hrc hwf' hExt).1 h1
        (by
          have h2 := withDom_elim (by framecalc using hm' :
            (WithDom (FmpqPolyAtCap st' p _ alloc) dP ⋆ (BiPool.At pool st' ⋆ R)) m')
          have h3 :
              (FmpqPolyAt st' p (qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))) ⋆
               (BiPool.At pool st' ⋆ R)) m' := sep_mono (fun _ h => fmpqPolyAtCap_to_at h) h2
          framecalc using h3),
       fun h0 hm' => (hQ rc st' m' hrc hwf' hExt).2 h0
        (by
          have h2 := withDom_elim (by framecalc using hm' :
            (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st' ⋆ R)) m')
          have h3 : (FmpqPolySlot p ⋆ (BiPool.At pool st' ⋆ R)) m' :=
            sep_mono (fun _ h => fmpqPolySlotCap_to_slot h) h2
          framecalc using h3)⟩⟩

theorem fmpq_poly_canonicalise_full_wp (Γ : Env)
    (hNorm : Γ.Has "fmpq_poly_normalise" fmpqPolyNormaliseSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpqPolyCanonicaliseFullSpec xs m Q X →
      Func.wp Γ fmpq_poly_canonicalise.body xs m Q X :=
  Spec.impl_or (fmpq_poly_canonicalise_wp Γ hNorm hIsNeg hNeg hGcd hDiv)
    (fmpq_poly_canonicalise_cap_wp Γ hNorm hIsNeg hNeg hGcd hDiv)

/-! ## 4. Constants, Predicates, Copy, Negation, & Make Monic (`6`–`12`) -/

/-- `fmpq_poly_zero(p)`: sets `p->length = 0` and `p->den = 1`. -/
theorem fmpq_poly_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpqPolyZeroSpec xs m Q X → Func.wp Γ fmpq_poly_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, alloc, dP, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hd, n, ws, _, hlen, hlt, hdP, hflat⟩ := fmpqPolySlotCap_withDom_unpack hm
  obtain ⟨hok1, hm1⟩ := store_cell64 0#64
    (by framecalc using hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 3#64
    (by framecalc using hm1 :
      (cell64 (p + 8#64) hd ⋆ _) (storeMem m i64 (p + 16#64) 0#64))
  dsimp only [Func.wp, fmpq_poly_zero, fmpq_poly_zero_body]
  wp_unfold; refine ⟨hok1, hok2, hQ _ ?_⟩
  refine fmpqPolyAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := 3#64)
    (cs := []) (den := 1) (P := qPolyZero) (hs := []) (tail := ws) (alloc := alloc) (D := dP)
    (by decide) rfl (fun _ => rfl) (fun h => absurd rfl h) rfl rfl (by simpa using hlen) hlt
    trivial (BigInt.Denotes.one st) hdP ?_
  simpa using (by framecalc using hm2 :
    (cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) _)

/-- `fmpq_poly_one(arena, p) -> {0, 1}`: sets `p = 1`, zero-realloc when `1 ≤ alloc`. -/
theorem fmpq_poly_one_wp (Γ : Env)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec) :
    ∀ xs m Q X, fmpqPolyOneSpec xs m Q X → Func.wp Γ fmpq_poly_one.body xs m Q X := by
  rintro ⟨arena, p, ⟨⟩⟩ m Q X ⟨st, ar, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨cPtr, hd, n, ws, hnle, hlen, hlt, hdRes, hflat⟩ := fmpqPolySlotCap_withDom_unpack
    (by framecalc using hm : (WithDom (FmpqPolySlotCap p alloc) dRes ⋆ _) m)
  have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolyBufAt p n hd ws) dRes ⋆ R) m := by
    have hb := fmpqPolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (hd := hd) (n := n) (ws := ws)
      (D := dRes) (by omega) (by omega) (by simpa [hlen] using hdRes) (by simpa [hlen] using hflat)
    framecalc using hb
  dsimp only [Func.wp, fmpq_poly_one, fmpq_poly_one_body]
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n, hd, ws, dRes, R, harWf, hbuf, ?_⟩
  dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRealloc
  constructor
  · intro _ hgeOld hge1 _ hm1
    fbranch h0 hnz
    · exact absurd h0 (by decide)
    · obtain ⟨cPtr1, _, hlt1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (by framecalc using hm1 : (WithDom (FmpqPolyBufAt p n hd ws1) dNew ⋆ _) m1)
      have hldPtr : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (by framecalc using hflat1)
      have hwsPos : 0 < ws1.length := by change 1 ≤ ws1.length at hge1; omega
      obtain ⟨hst1, hm2⟩ := qp_array64_store_idx (i := 0#64) (v := 3#64) hwsPos
        (by framecalc using hflat1 : (array64 cPtr1 ws1 ⋆ _) m1)
      obtain ⟨hst2, hm3⟩ := store_cell64 3#64 (by framecalc using hm2 :
        (cell64 (p + 8#64) hd ⋆ _) (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64))
      obtain ⟨hst3, hm4⟩ := store_cell64 1#64
        (by framecalc using hm3 : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _)
          (storeMem (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 8#64) 3#64))
      have hwsSplit : ws1.set 0 3#64 = [3#64] ++ ws1.drop 1 := by
        cases ws1 with | nil => simp at hwsPos | cons _ t => rfl
      have hpack : (WithDom (FmpqPolyAtCap st p qPolyOne ws1.length) dNew ⋆
          (FlintArenaAt arena ar1 ⋆ R))
            (storeMem (storeMem (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 8#64) 3#64)
              i64 (p + 16#64) 1#64) :=
        fmpqPolyAtCap_withDom_pack (cs := [1]) (den := 1) (hs := [3#64]) (tail := ws1.drop 1)
          (by decide) (by simp [zPolyIsNormal, zPolyNormalise]) (fun h => by simp at h)
          (fun _ => Nat.gcd_one_right _)
          qPolyOfZPoly_one.symm rfl (by simp; omega) hlt1 ⟨BigInt.Denotes.one st, trivial⟩
          (BigInt.Denotes.one st) hdNew
          (by
            have hm4' : (cell64 p cPtr1 ⋆ cell64 (p + 8#64) 3#64 ⋆
              cell64 (p + 16#64) (BitVec.ofNat 64 [1].length) ⋆
              cell64 (p + 24#64) (BitVec.ofNat 64 ws1.length) ⋆
              array64 cPtr1 (ws1.set 0 3#64) ⋆ (FlintArenaAt arena ar1 ⋆ R))
                (storeMem (storeMem (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64)
                  i64 (p + 8#64) 3#64) i64 (p + 16#64) 1#64) :=
                by framecalc using hm4
            rw [hwsSplit] at hm4'; exact hm4')
      wp_unfold; refine ⟨cPtr1, hldPtr, hst1, hst2, hst3, ?_⟩
      exact (hQ 1#64 ar1 ws1.length dNew _ (Or.inr rfl) har1 hExt1 hCons1
        (fun h1 => by
          obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (by change 1 ≤ ws.length; omega)
          exact ⟨rfl, rfl, by rw [hwsEq, hlen]⟩)).1 rfl (by framecalc using hpack)
  · intro _ harEq hdEq hm1
    subst harEq; subst hdEq
    fbranch h0 hnz
    · exact (hQ 0#64 ar1 alloc dNew m1 (Or.inl rfl) harWf (ArenaState.Extends.refl ar1)
        (ArenaState.Conserves.refl ar1 dNew) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
        (by
          have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
            (by framecalc using hm1 : (WithDom (FmpqPolyBufAt p n hd ws) dNew ⋆ _) m1)
          rw [hlen] at hsp; framecalc using hsp)
    · exact absurd rfl hnz

/-- `fmpq_poly_is_zero(p) -> 1` iff `P = []`. -/
theorem fmpq_poly_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpqPolyIsZeroSpec xs m Q X → Func.wp Γ fmpq_poly_is_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, P, R, hwf, hm, hQ⟩
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, _, _, hP, hPl, hlen, hlt, _, _, hflat⟩ :=
    fmpqPolyAt_unpack hm
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hcsNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_is_zero, fmpq_poly_is_zero_body]
  fjoin_vars (inv := fun v m0 => m0 = m ∧ v = if P = [] then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · wp_unfold; refine ⟨BitVec.ofNat 64 cs.length, hldLen, ?_⟩
    fbranch h0 hnz
    · have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat h0; rw [hcsNat] at this; omega)
      exact hJ 1#64 m ⟨rfl, by simp only [hP0, ↓reduceIte]⟩
    · have hPne : P ≠ [] := by
        intro h; apply hnz; rw [h] at hPl; simp at hPl; rw [← hPl]; rfl
      exact hJ 0#64 m ⟨rfl, by simp only [hPne, ↓reduceIte]⟩

private theorem int_eq_of_cmpInt64_eq_zero {a b : Int}
    (h : cmpInt64 a b = 0#64) : a = b := by
  unfold cmpInt64 at h
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte] at h; exact absurd h (by decide)
  · simp only [hlt, ↓reduceIte] at h
    by_cases hgt : b < a
    · simp only [hgt, ↓reduceIte] at h; exact absurd h (by decide)
    · omega

private theorem cmpInt64_self (a : Int) : cmpInt64 a a = 0#64 := by
  unfold cmpInt64
  simp only [show ¬ a < a by omega, ↓reduceIte]

/-- `fmpq_poly_equal(pool, a, b) -> 1` iff `A = B`. -/
theorem fmpq_poly_equal_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, fmpqPolyEqualSpec xs m Q X → Func.wp Γ fmpq_poly_equal.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwf, hm, hQ⟩
  obtain ⟨csA, denA, cA, hdA, hsA, tailA, hdpA, hnA, hzA, hgA, hPA, hPlA, hlenA, hltA,
    hdenA, hddA, hflatA⟩ := fmpqPolyAt_unpack (by framecalc using hm : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨csB, denB, cB, hdB, hsB, tailB, hdpB, hnB, hzB, hgB, hPB, hPlB, hlenB, hltB,
    hdenB, hddB, hflat⟩ := fmpqPolyAt_unpack (by framecalc using hflatA : (FmpqPolyAt st b B ⋆ _) m)
  have hldLenA : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldLenB : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 csB.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hlenANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenBNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_equal, fmpq_poly_equal_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLenA, BitVec.ofNat 64 csB.length, hldLenB, ?_⟩
  fbranch hneLen heqLen
  · have hABne : A ≠ B := fun h => by
      apply hneLen; have := congrArg List.length h; rw [hPlA, hPlB] at this; rw [this]
    simp only [hABne, ↓reduceIte] at hQ; exact hQ
  have hlenEq : csA.length = csB.length := by
    have := congrArg BitVec.toNat heqLen; rwa [hlenANat, hlenBNat] at this
  refine ⟨BitVec.ofNat 64 csA.length, hldLenA, ?_⟩
  fbranch hlen0 hlenNz
  · have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlen0; rw [hlenANat] at this; omega)
    have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlen0; rw [hlenANat] at this; omega)
    simp only [hA0, hB0, ↓reduceIte] at hQ; exact hQ
  have hldDA : loadVal m i64 (a + 8#64) = some hdA := loadVal_cell64 (by framecalc using hflat)
  have hldDB : loadVal m i64 (b + 8#64) = some hdB := loadVal_cell64 (by framecalc using hflat)
  refine ⟨hdA, hldDA, hdB, hldDB, ?_⟩
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (denA : Int), (denB : Int), _, hwf, hddA, hddB, by framecalc using hflat, ?_⟩
  dsimp only
  fbranch hdNe hdEq
  · have hABne : A ≠ B := by
      intro h; subst h
      have hU := fmpq_poly_canon_unique hdpA hdpB hnA hnB hzA hzB hgA hgB (hPA.symm.trans hPB)
      exact hdNe (by rw [hU.2]; exact cmpInt64_self _)
    simp only [hABne, ↓reduceIte] at hQ; exact hQ
  have hdenEq : denA = denB := by
    have := int_eq_of_cmpInt64_eq_zero hdEq; omega
  fwhile_vars (μ := fun i => csA.length - i.toNat)
    (inv := fun i mi =>
      mi = m ∧ i.toNat ≤ csA.length ∧
      ∀ k, k < i.toNat → csA.getD k 0 = csB.getD k 0)
  · rintro ⟨rfl, hile, hpref⟩
    have hldL : loadVal mi i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
      loadVal_cell64 (by framecalc using hflat)
    wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldL, ?_⟩
    fbranch hilt hige
    · rw [hlenANat] at hilt
      have hldPA : loadVal mi i64 a = some cA := loadVal_cell64 (by framecalc using hflat)
      have hldPB : loadVal mi i64 b = some cB := loadVal_cell64 (by framecalc using hflat)
      have hltA' : i.toNat < (hsA ++ tailA).length := by simp; omega
      have hltB' : i.toNat < (hsB ++ tailB).length := by simp; omega
      have hldAi : loadVal mi i64 (cA + i * 8#64) = some ((hsA ++ tailA)[i.toNat]'hltA') :=
        qp_array64_load_idx hltA' (by framecalc using hflat)
      have hldBi : loadVal mi i64 (cB + i * 8#64) = some ((hsB ++ tailB)[i.toNat]'hltB') :=
        qp_array64_load_idx hltB' (by framecalc using hflat)
      have hgetA : (hsA ++ tailA)[i.toNat]'hltA' = hsA[i.toNat]'(by omega) :=
        List.getElem_append_left (by omega)
      have hgetB : (hsB ++ tailB)[i.toNat]'hltB' = hsB[i.toNat]'(by omega) :=
        List.getElem_append_left (by omega)
      have hAiDen := BigIntListDenotes.getElem hdenA i.toNat (by omega) hilt
      have hBiDen := BigIntListDenotes.getElem hdenB i.toNat (by omega) (by omega)
      refine ⟨cA, hldPA, (hsA ++ tailA)[i.toNat]'hltA', hldAi,
        cB, hldPB, (hsB ++ tailB)[i.toNat]'hltB', hldBi, ?_⟩
      rw [hgetA, hgetB]
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, csA[i.toNat]'hilt, csB[i.toNat]'(by omega), _, hwf, hAiDen, hBiDen,
        by framecalc using hflat, ?_⟩
      dsimp only
      fbranch hciNe hciEq
      · have hABne : A ≠ B := by
          intro h; subst h
          have hU := fmpq_poly_canon_unique hdpA hdpB hnA hnB hzA hzB hgA hgB (hPA.symm.trans hPB)
          have heqC : csA[i.toNat]'hilt = csB[i.toNat]'(by omega) := by simp [hU.1]
          exact hciNe (by rw [heqC]; exact cmpInt64_self _)
        simp only [hABne, ↓reduceIte] at hQ; exact hQ
      · have heqC : csA[i.toNat]'hilt = csB[i.toNat]'(by omega) :=
          int_eq_of_cmpInt64_eq_zero hciEq
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine hBack (i + 1#64) mi (by omega) ⟨rfl, by omega, fun k hk => ?_⟩
        by_cases hki : k = i.toNat
        · subst hki; rw [list_getD_lt hilt, list_getD_lt (by omega)]; exact heqC
        · exact hpref k (by omega)
    · rw [hlenANat] at hige
      have hcsEq : csA = csB := by
        apply List.ext_getElem hlenEq
        intro k hk1 hk2
        have := hpref k (by omega)
        rwa [list_getD_lt hk1, list_getD_lt hk2] at this
      have hABeq : A = B := by rw [hPA, hPB, hcsEq, hdenEq]
      simp only [hABeq, ↓reduceIte] at hQ; exact hQ
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩

/-- `fmpq_poly_set(arena, res, a) -> {0, 1}`: aliasing-safe copy preserving capacity/domain. -/
theorem fmpq_poly_set_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec) :
    ∀ xs m Q X, fmpqPolySetSpec xs m Q X → Func.wp Γ fmpq_poly_set.body xs m Q X := by
  rintro ⟨arena, res, a, ⟨⟩⟩ m Q X ⟨st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, hQ⟩
  dsimp only [Func.wp, fmpq_poly_set, fmpq_poly_set_body]
  fbranch hEq hNe
  · subst hEq
    unfold FmpqPolyUnaryCapPre at hm; simp only [↓reduceIte] at hm
    wp_unfold
    refine (hQ 1#64 ar alloc dRes m (Or.inr rfl) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl ?_
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest; simp only [↓reduceIte]; framecalc using hm
  -- res ≠ a
  unfold FmpqPolyUnaryCapPre at hm; simp only [hNe, ↓reduceIte] at hm
  obtain ⟨csA, denA, cA, hdA, hsA, tailA, hdpA, hnA, hzA, hgA, hPA, hPlA, hlenA, halA, hltA,
    hdenA, hddA, hdA', hflatA⟩ := fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  have hldLenA : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (by framecalc using hflatA)
  have hcsANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLenA, ?_⟩
  fbranch hlen0 hlenNz
  · have hA0 : A = qPolyZero := by
      have h0 : csA.length = 0 := by have := bv64_eq_zero_toNat hlen0; rwa [hcsANat] at this
      have hnil : csA = [] := List.eq_nil_of_length_eq_zero h0
      rw [hPA, hnil]; rfl
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dRes, FlintArenaAt arena ar ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R,
      hwf, by framecalc using hm, ?_⟩
    dsimp only; intro m1 hm1
    wp_unfold
    refine (hQ 1#64 ar alloc dRes m1 (Or.inr rfl) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl ?_
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest; simp only [hNe, ↓reduceIte]
    rw [hA0]; framecalc using hm1
  -- len > 0
  obtain ⟨cRes0, hdRes0, n0, ws0, hn0le, hws0Len, hltRes0, hdomRes0, hflatRes⟩ :=
    fmpqPolySlotCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ _) m)
  have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dRes ⋆
      (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R)) m := by
    have hb := fmpqPolyBufAt_withDom_pack (p := res) (cPtr := cRes0) (hd := hdRes0) (n := n0)
      (ws := ws0) (D := dRes) (by omega) (by omega) (by simpa [hws0Len] using hdomRes0)
      (by simpa [hws0Len] using hflatRes)
    framecalc using hb
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n0, hdRes0, ws0, dRes, WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R, harWf, hbuf, ?_⟩
  dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRealloc
  constructor
  · intro _ hgeOld hgeLen _ hm1
    fbranch hfit0 hfitNz
    · exact absurd hfit0 (by decide)
    · rw [hcsANat] at hgeLen
      obtain ⟨cRes1, _, hltRes1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (by framecalc using hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws1) dNew ⋆ _) m1)
      fwhile_vars (μ := fun i => csA.length - i.toNat)
        (inv := fun i mi =>
          ∃ wsI : List (BitVec 64),
            i.toNat ≤ csA.length ∧ wsI.length = ws1.length ∧
            BigIntListDenotes st (wsI.take i.toNat) (csA.take i.toNat) ∧
            (FlintArenaAt arena ar1 ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
             cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
             cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
             WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R) mi)
      · rintro ⟨wsI, hile, hwsILen, hdenI, hmi⟩
        fbranch hilt hige
        · rw [hcsANat] at hilt
          obtain ⟨csA', denA', cA', _, hsA', tailA', hdpA', hnA', hzA', hgA', hPA', _, hlenA',
            _, _, hdenA', _, _, hflatA'⟩ := fmpqPolyAtCap_withDom_unpack
              (by framecalc using hmi : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mi)
          have hU := fmpq_poly_canon_unique hdpA hdpA' hnA hnA' hzA hzA' hgA hgA'
            (hPA.symm.trans hPA')
          have hltA' : i.toNat < (hsA' ++ tailA').length := by simp [hlenA', ← hU.1]; omega
          have hldPA : loadVal mi i64 a = some cA' := loadVal_cell64 (by framecalc using hflatA')
          have hldAi : loadVal mi i64 (cA' + i * 8#64) = some ((hsA' ++ tailA')[i.toNat]'hltA') :=
            qp_array64_load_idx hltA' (by framecalc using hflatA')
          have hldPRes : loadVal mi i64 res = some cRes1 := loadVal_cell64 (by framecalc using hmi)
          obtain ⟨hstI, hmi1⟩ := qp_array64_store_idx (i := i)
            (v := (hsA' ++ tailA')[i.toNat]'hltA') (by omega)
            (by framecalc using hmi : (array64 cRes1 wsI ⋆ _) mi)
          have hAiDen :
              BigInt.Denotes st ((hsA' ++ tailA')[i.toNat]'hltA') (csA[i.toNat]'hilt) := by
            rw [List.getElem_append_left (by rw [hlenA', ← hU.1]; exact hilt)]
            have hd := BigIntListDenotes.getElem hdenA' i.toNat
              (by rw [hlenA', ← hU.1]; exact hilt) (by rw [← hU.1]; exact hilt)
            simpa [hU.1] using hd
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          wp_unfold; refine ⟨cRes1, hldPRes, cA', hldPA, (hsA' ++ tailA')[i.toNat]'hltA', hldAi,
            hstI, ?_⟩
          refine hBack (i + 1#64) _ (by omega) ⟨wsI.set i.toNat ((hsA' ++ tailA')[i.toNat]'hltA'),
            by omega, by simp [hwsILen], ?_, by framecalc using hmi1⟩
          rw [hi1, List.take_succ_eq_append_getElem (by simp [hwsILen]; omega),
              List.take_succ_eq_append_getElem hilt, List.getElem_set_self]
          have htk : (wsI.set i.toNat ((hsA' ++ tailA')[i.toNat]'hltA')).take i.toNat =
              wsI.take i.toNat := by
            apply List.ext_getElem (by simp [hwsILen])
            intro k hk1 hk2
            simp only [List.length_take, List.length_set] at hk1
            simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
          rw [htk]
          exact BigIntListDenotes.append hdenI ⟨hAiDen, trivial⟩
        · rw [hcsANat] at hige
          have hiEq : i.toNat = csA.length := by omega
          rw [hiEq, List.take_length] at hdenI
          obtain ⟨csA', denA', _, hdA', _, _, hdpA', hnA', hzA', hgA', hPA', _, _, _, _, _,
            hddA', _, hflatA'⟩ := fmpqPolyAtCap_withDom_unpack
              (by framecalc using hmi : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mi)
          have hU := fmpq_poly_canon_unique hdpA hdpA' hnA hnA' hzA hzA' hgA hgA'
            (hPA.symm.trans hPA')
          have hldDA : loadVal mi i64 (a + 8#64) = some hdA' :=
            loadVal_cell64 (by framecalc using hflatA')
          obtain ⟨hstD, hmi1⟩ := store_cell64 hdA'
            (by framecalc using hmi : (cell64 (res + 8#64) hdRes0 ⋆ _) mi)
          obtain ⟨hstL, hmi2⟩ := store_cell64 (BitVec.ofNat 64 csA.length)
            (by framecalc using hmi1 :
              (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) (storeMem mi i64 (res + 8#64) hdA'))
          have hsplit : wsI = wsI.take csA.length ++ wsI.drop csA.length :=
            (List.take_append_drop csA.length wsI).symm
          have hpack : (WithDom (FmpqPolyAtCap st res A ws1.length) dNew ⋆
              (FlintArenaAt arena ar1 ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R))
                (storeMem (storeMem mi i64 (res + 8#64) hdA') i64 (res + 16#64)
                  (BitVec.ofNat 64 csA.length)) :=
            fmpqPolyAtCap_withDom_pack (st := st) (p := res) (cPtr := cRes1) (hd := hdA')
              (cs := csA) (den := denA) (P := A) (hs := wsI.take csA.length)
              (tail := wsI.drop csA.length) (alloc := ws1.length) (D := dNew)
              hdpA hnA hzA hgA hPA (by rw [List.length_take_of_le (by omega)])
              (by simp [hwsILen]; omega) hltRes1 hdenI (by rw [hU.2]; exact hddA') hdNew
              (by rw [← hsplit]; framecalc using hmi2)
          wp_unfold; refine ⟨hdA', hldDA, hstD, hstL, ?_⟩
          refine (hQ 1#64 ar1 ws1.length dNew _ (Or.inr rfl) har1 hExt1 hCons1
            (fun hle => by
              obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (by rw [hcsANat]; omega)
              exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩)).1 rfl ?_
          unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest; simp only [hNe, ↓reduceIte]
          framecalc using hpack
      · wp_unfold
        exact hJ 0#64 m1 ⟨ws1, Nat.zero_le _, rfl, by simp [BigIntListDenotes],
          by framecalc using hflat1⟩
  · intro _ harEq hdEq hm1
    subst harEq; subst hdEq
    fbranch hfit0 hfitNz
    · refine (hQ 0#64 ar1 alloc dNew m1 (Or.inl rfl) harWf (ArenaState.Extends.refl ar1)
        (ArenaState.Conserves.refl ar1 dNew) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl ?_
      unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest; simp only [hNe, ↓reduceIte]
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (by framecalc using hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dNew ⋆ _) m1)
      rw [hws0Len] at hsp; framecalc using hsp
    · exact absurd rfl hfitNz

/-- `fmpq_poly_neg(ctx, res, a) -> {0, 1}`: aliasing-safe `res = -A`. -/
theorem fmpq_poly_neg_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpqPolyNegSpec xs m Q X → Func.wp Γ fmpq_poly_neg.body xs m Q X := by
  rintro ⟨ctx, res, a, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, hQ⟩
  obtain ⟨csA, denA, n0, hd0, hdA, ws0, hsA, hdpA, hnA, hzA, hgA, hPA, hPlA, hws0Len, hlenA,
    hdenA, hddA, hAlias0, hpre⟩ := fmpqPolyUnaryCapPre_to_buf
      (by framecalc using hm : (FmpqPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
  obtain ⟨cRes0, hn0le, hltRes0, hdRes0, hflat0⟩ := fmpqPolyBufAt_withDom_unpack
    (by framecalc using hpre : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆ _) m)
  have hldLenA : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    qp_unary_load_a_len hPA hnA hdpA (fun h => (hAlias0 h).1) (by framecalc using hflat0)
  have hcsANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    have hltA : csA.length < 2 ^ 58 := by
      by_cases hEq : res = a
      · have := (hAlias0 hEq).1; omega
      · have hRest : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
            (cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
             cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
             cell64 (res + 24#64) (BitVec.ofNat 64 ws0.length) ⋆ array64 cRes0 ws0 ⋆
             FlintPolyCtxPtrs ctx pool arena st ar ⋆ R)) m := by
          have hm' : (FmpqPolyUnaryCapRest st res a A allocA dA ⋆
              (cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 24#64) (BitVec.ofNat 64 ws0.length) ⋆ array64 cRes0 ws0 ⋆
               FlintPolyCtxPtrs ctx pool arena st ar ⋆ R)) m := by framecalc using hflat0
          unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
        obtain ⟨csA', denA', _, _, _, _, hdp', hn', _, _, hP', hPl', hlen', hal',
            hlt', _, _, _, _⟩ :=
          fmpqPolyAtCap_withDom_unpack hRest
        have : csA'.length = csA.length := by rw [← hPl', hPA, qPolyOfZPoly_length hnA hdpA]
        omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_neg, fmpq_poly_neg_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLenA, ?_⟩
  fbranch hlen0 hlenNz
  · have hcsNil : csA = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlen0; rwa [hcsANat] at this)
    have hNeg0 : qPolyNeg A = qPolyZero := by rw [hPA, hcsNil]; rfl
    have hslot0 : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆
        (FlintPolyCtxPtrs ctx pool arena st ar ⋆
         FmpqPolyUnaryCapRest st res a A allocA dA ⋆ R)) m := by
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (by framecalc using hpre : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆ _) m)
      rw [hws0Len] at hsp; framecalc using hsp
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dRes, _, hwf, hslot0, ?_⟩
    dsimp only; intro m1 hm1
    wp_unfold
    refine (hQ 1#64 st ar alloc dRes m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl ?_
    unfold FmpqPolyUnaryCapPost; rw [hNeg0]; framecalc using hm1
  -- len > 0
  have hctxFlat := qp_ctxPtrs_unpack (by framecalc using hpre :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hctxFlat)
  refine ⟨arena, hldArena, ?_⟩
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n0, hd0, ws0, dRes, _, harWf, by framecalc using hctxFlat, ?_⟩
  dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRealloc
  constructor
  · intro _ hgeOld hgeLen htake1 hm1
    fbranch hfit0 hfitNz
    · exact absurd hfit0 (by decide)
    · rw [hcsANat] at hgeLen
      have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (by framecalc using hm1)
      obtain ⟨cRes1, _, hltRes1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (by framecalc using hm1 : (WithDom (FmpqPolyBufAt res n0 hd0 ws1) dNew ⋆ _) m1)
      refine ⟨pool, hldPool, ?_⟩
      let csNeg := csA.map (- ·)
      have hcanNeg := fmpq_poly_neg_canon hdpA hnA hzA hgA
      fwhile_vars (μ := fun i => csA.length - i.toNat)
        (inv := fun i mi =>
          ∃ (sti : PoolState) (wsI : List (BitVec 64)),
            sti.Wf ∧ st.Extends sti ∧ i.toNat ≤ csA.length ∧ wsI.length = ws1.length ∧
            BigIntListDenotes sti (wsI.take i.toNat) (csNeg.take i.toNat) ∧
            (res = a → ∀ k (hk : k < csA.length) (hkw : k < wsI.length), i.toNat ≤ k →
              wsI[k]'hkw = hsA[k]'(by omega)) ∧
            (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
             cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
             cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
             cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
             FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ R) mi)
      · rintro ⟨sti, wsI, hwfI, hExtI, hile, hwsILen, hdenI, hAliasI, hmi⟩
        fbranch hilt hige
        · rw [hcsANat] at hilt
          obtain ⟨cA', hAi, hldPA, hldAi, hAiDen⟩ := qp_unary_load_a_coeff (i := i) hilt hdpA hnA
            hzA hgA hPA hlenA (by omega) (BigIntListDenotes.mono hExtI hdenA)
            (fun h => hAliasI h i.toNat hilt (by omega) (Nat.le_refl _))
            (by rw [← hwsILen] at hmi; framecalc using hmi :
              (cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 24#64) (BitVec.ofNat 64 wsI.length) ⋆ array64 cRes1 wsI ⋆
               FmpqPolyUnaryCapRest sti res a A allocA dA ⋆
               (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                cell64 (ctx + 8#64) arena ⋆ R)) mi)
          refine ⟨cA', hldPA, hAi, hldAi, ?_⟩
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨sti, csA[i.toNat]'hilt, _, hwfI, hAiDen, by framecalc using hmi, ?_⟩
          dsimp only; intro ciH st2 m2 hwf2 hExtI2 hciRes hm2
          have hExt02 := PoolState.Extends.trans hExtI hExtI2
          fbranch hciOom hciOk
          · have hslot : (WithDom (FmpqPolySlotCap res ws1.length) dNew ⋆
                (BiPool.At pool st2 ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                 cell64 (ctx + 8#64) arena ⋆ FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ R)) m2 :=
              fmpqPolySlotCap_withDom_pack (p := res) (cPtr := cRes1) (hd := hd0)
                (n := n0) (alloc := ws1.length) (ws := wsI) (D := dNew)
                (by omega) hwsILen hltRes1 hdNew (by framecalc using hm2)
            have hrest : (FmpqPolyUnaryCapRest st2 res a A allocA dA ⋆ _) m2 :=
              sep_mono (P' := FmpqPolyUnaryCapRest st2 res a A allocA dA)
                (fun _ h => FmpqPolyUnaryCapRest.mono hExtI2 h)
                (by framecalc using hslot : (FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ _) m2)
            have hctx2 := qp_ctxPtrs_pack (by framecalc using hrest :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
               FlintArenaAt arena ar1 ⋆ _) m2)
            refine (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1 hExt1 hCons1
              (fun hle => by
                obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (by rw [hcsANat]; omega)
                exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩)).2 rfl ?_
            unfold FmpqPolyUnaryCapFail; framecalc using hctx2
          · have hciDen : BigInt.Denotes st2 ciH (-(csA[i.toNat]'hilt)) :=
              hciRes.resolve_left hciOk
            have hldPRes : loadVal m2 i64 res = some cRes1 :=
              loadVal_cell64 (by framecalc using hm2)
            obtain ⟨hstI, hm3⟩ := qp_array64_store_idx (i := i) (v := ciH) (by omega)
              (by framecalc using hm2 : (array64 cRes1 wsI ⋆ _) m2)
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hrest : (FmpqPolyUnaryCapRest st2 res a A allocA dA ⋆ _)
                (storeMem m2 i64 (cRes1 + i * 8#64) ciH) :=
              sep_mono (P' := FmpqPolyUnaryCapRest st2 res a A allocA dA)
                (fun _ h => FmpqPolyUnaryCapRest.mono hExtI2 h)
                (by framecalc using hm3 :
                  (FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ _)
                    (storeMem m2 i64 (cRes1 + i * 8#64) ciH))
            wp_unfold; refine ⟨cRes1, hldPRes, hstI, ?_⟩
            refine hBack (i + 1#64) _ (by omega) ⟨st2, wsI.set i.toNat ciH, hwf2, hExt02,
              by omega, by simp [hwsILen], ?_, ?_, by framecalc using hrest⟩
            · rw [hi1, List.take_succ_eq_append_getElem (by simp [hwsILen]; omega),
                  List.take_succ_eq_append_getElem (by simp [csNeg]; omega),
                  List.getElem_set_self]
              have htk : (wsI.set i.toNat ciH).take i.toNat = wsI.take i.toNat := by
                apply List.ext_getElem (by simp [hwsILen])
                intro k hk1 hk2
                simp only [List.length_take, List.length_set] at hk1
                simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
              rw [htk]
              exact BigIntListDenotes.append (BigIntListDenotes.mono hExtI2 hdenI)
                ⟨by simpa [csNeg] using hciDen, trivial⟩
            · intro hEq k hk hkw hgeK
              rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
              exact hAliasI hEq k hk (by simp [hwsILen] at hkw ⊢; omega) (by omega)
        · rw [hcsANat] at hige
          have hiEq : i.toNat = csA.length := by omega
          rw [hiEq, show csNeg.take csA.length = csNeg from
            List.take_of_length_le (by simp [csNeg])] at hdenI
          obtain ⟨hdA', hldDA, hddA'⟩ := qp_unary_load_a_den hdpA hnA hzA hgA hPA
            (BigInt.Denotes.mono hExtI hddA) (fun h => (hAlias0 h).2.1)
            (by rw [← hwsILen] at hmi; framecalc using hmi :
              (cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 24#64) (BitVec.ofNat 64 wsI.length) ⋆ array64 cRes1 wsI ⋆
               FmpqPolyUnaryCapRest sti res a A allocA dA ⋆
               (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                cell64 (ctx + 8#64) arena ⋆ R)) mi)
          obtain ⟨hstD, hm2⟩ := store_cell64 hdA'
            (by framecalc using hmi : (cell64 (res + 8#64) hd0 ⋆ _) mi)
          obtain ⟨hstL, hm3⟩ := store_cell64 (BitVec.ofNat 64 csA.length)
            (by framecalc using hm2 :
              (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) (storeMem mi i64 (res + 8#64) hdA'))
          have hsplit : wsI = wsI.take csA.length ++ wsI.drop csA.length :=
            (List.take_append_drop csA.length wsI).symm
          have hpack : (WithDom (FmpqPolyAtCap sti res (qPolyNeg A) ws1.length) dNew ⋆
              (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
               cell64 (ctx + 8#64) arena ⋆ FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ R))
                (storeMem (storeMem mi i64 (res + 8#64) hdA') i64 (res + 16#64)
                  (BitVec.ofNat 64 csA.length)) :=
            fmpqPolyAtCap_withDom_pack (st := sti) (p := res) (cPtr := cRes1) (hd := hdA')
              (cs := csNeg) (den := denA) (P := qPolyNeg A) (hs := wsI.take csA.length)
              (tail := wsI.drop csA.length) (alloc := ws1.length) (D := dNew)
              hdpA hcanNeg.1 hcanNeg.2.1 hcanNeg.2.2.1 (by rw [hPA]; exact hcanNeg.2.2.2.symm)
              (by rw [List.length_take_of_le (by omega)]; simp [csNeg])
              (by simp [hwsILen]; omega) hltRes1 hdenI hddA' hdNew
              (by
                have hm3' : (cell64 res cRes1 ⋆ cell64 (res + 8#64) hdA' ⋆
                  cell64 (res + 16#64) (BitVec.ofNat 64 csNeg.length) ⋆
                  cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
                  (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                  cell64 (ctx + 8#64) arena ⋆ FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ R))
                    (storeMem (storeMem mi i64 (res + 8#64) hdA') i64 (res + 16#64)
                      (BitVec.ofNat 64 csA.length)) := by
                  simp only [csNeg, List.length_map]; framecalc using hm3
                rw [← hsplit]; exact hm3')
          have hctx2 := qp_ctxPtrs_pack (by framecalc using hpack :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool sti ⋆
             FlintArenaAt arena ar1 ⋆ _)
              (storeMem (storeMem mi i64 (res + 8#64) hdA') i64 (res + 16#64)
                (BitVec.ofNat 64 csA.length)))
          wp_unfold; refine ⟨hdA', hldDA, hstD, hstL, ?_⟩
          refine (hQ 1#64 sti ar1 ws1.length dNew _ (Or.inr rfl) hwfI hExtI har1 hExt1 hCons1
            (fun hle => by
              obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (by rw [hcsANat]; omega)
              exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩)).1 rfl ?_
          unfold FmpqPolyUnaryCapPost; framecalc using hctx2
      · wp_unfold
        refine hJ 0#64 m1 ⟨st, ws1, hwf, PoolState.Extends.refl st, Nat.zero_le _, rfl,
          by simp [BigIntListDenotes], ?_, by framecalc using hflat1⟩
        intro hEq k hk _ _
        obtain ⟨hn0Eq, _, htk0⟩ := hAlias0 hEq
        have htk : ws1.take csA.length = hsA := by rw [← hn0Eq, htake1, htk0]
        have h1 : (ws1.take csA.length)[k]'(by rw [htk, hlenA]; exact hk) = hsA[k]'(by omega) := by
          simp [htk]
        simpa [List.getElem_take] using h1
  · intro _ harEq hdEq hm1
    subst harEq; subst hdEq
    fbranch hfit0 hfitNz
    · refine (hQ 0#64 st ar1 alloc dNew m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar1) (ArenaState.Conserves.refl ar1 dNew)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl ?_
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (by framecalc using hm1 : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dNew ⋆ _) m1)
      rw [hws0Len] at hsp
      have hctx1 := qp_ctxPtrs_pack (by framecalc using hsp :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar1 ⋆ _) m1)
      unfold FmpqPolyUnaryCapFail; framecalc using hctx1
    · exact absurd rfl hfitNz

/-- `fmpq_poly_make_monic(ctx, res, a) -> {0, 1}`: aliasing-safe `res = qPolyMakeMonic A`. -/
theorem fmpq_poly_make_monic_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyMakeMonicSpec xs m Q X →
      Func.wp Γ fmpq_poly_make_monic.body xs m Q X := by
  rintro ⟨ctx, res, a, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, hQ⟩
  obtain ⟨csA, denA, n0, hd0, _, ws0, _, hdpA, hnA, _, _, hPA, hPlA, hws0Len, _, _, _, hAlias0,
    hpre⟩ := fmpqPolyUnaryCapPre_to_buf
      (by framecalc using hm : (FmpqPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
  obtain ⟨cRes0, hn0le, hltRes0, hdRes0, hflat0⟩ := fmpqPolyBufAt_withDom_unpack
    (by framecalc using hpre : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆ _) m)
  have hldLenA : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    qp_unary_load_a_len hPA hnA hdpA (fun h => (hAlias0 h).1) (by framecalc using hflat0)
  have hcsANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    have hltA : csA.length < 2 ^ 58 := by
      by_cases hEq : res = a
      · have := (hAlias0 hEq).1; omega
      · have hRest : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
            (cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
             cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
             cell64 (res + 24#64) (BitVec.ofNat 64 ws0.length) ⋆ array64 cRes0 ws0 ⋆
             FlintPolyCtxPtrs ctx pool arena st ar ⋆ R)) m := by
          have hm' : (FmpqPolyUnaryCapRest st res a A allocA dA ⋆
              (cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 24#64) (BitVec.ofNat 64 ws0.length) ⋆ array64 cRes0 ws0 ⋆
               FlintPolyCtxPtrs ctx pool arena st ar ⋆ R)) m := by framecalc using hflat0
          unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
        obtain ⟨csA', denA', _, _, _, _, hdp', hn', _, _, hP', hPl', hlen', hal',
            hlt', _, _, _, _⟩ :=
          fmpqPolyAtCap_withDom_unpack hRest
        have : csA'.length = csA.length := by rw [← hPl', hPA, qPolyOfZPoly_length hnA hdpA]
        omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_make_monic, fmpq_poly_make_monic_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLenA, ?_⟩
  fbranch hlen0 hlenNz
  · have hcsNil : csA = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlen0; rwa [hcsANat] at this)
    have hM0 : qPolyMakeMonic A = qPolyZero := by rw [hPA, hcsNil]; rfl
    have hslot0 : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆
        (FlintPolyCtxPtrs ctx pool arena st ar ⋆
         FmpqPolyUnaryCapRest st res a A allocA dA ⋆ R)) m := by
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (by framecalc using hpre : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆ _) m)
      rw [hws0Len] at hsp; framecalc using hsp
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dRes, _, hwf, hslot0, ?_⟩
    dsimp only; intro m1 hm1
    wp_unfold
    refine (hQ 1#64 st ar alloc dRes m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl ?_
    unfold FmpqPolyUnaryCapPost; rw [hM0]; framecalc using hm1
  -- a->length > 0
  have hctxFlat := qp_ctxPtrs_unpack (by framecalc using hm :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hctxFlat)
  refine ⟨arena, hldArena, ?_⟩
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, alloc, allocA, dRes, dA, _, hwf, harWf, by framecalc using hctxFlat, ?_⟩
  dsimp only; intro rc1 ar1 alloc1 dRes1 m1 hrc1 har1 hExt1 hCons1 hNoRealloc1
  constructor
  · intro _ hm1
    fbranch hset0 hsetNz
    · exact absurd hset0 (by decide)
    · unfold FmpqPolyUnaryCapPost at hm1
      obtain ⟨csR, denR, cR, hdR, hsR, tailR, hdpR, hnR, hzR, hgR, hPR, hPlR, hlenR, halR, hltR,
        hdenR, hddR, hdRes1, hflat1⟩ := fmpqPolyAtCap_withDom_unpack
          (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st res A alloc1) dRes1 ⋆ _) m1)
      have hcsRNe : csR ≠ [] := by
        intro h; apply hlenNz
        have : csA.length = 0 := by rw [← hPlA, hPlR, h]; rfl
        rw [this]; rfl
      have hcsRPos : 0 < csR.length := by
        cases csR with | nil => exact absurd rfl hcsRNe | cons _ _ => simp
      have hcsRNat : (BitVec.ofNat 64 csR.length).toNat = csR.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hidxNat : (BitVec.ofNat 64 csR.length - 1#64).toNat = csR.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcsRNat]; exact hcsRPos), hcsRNat]; rfl
      have hldPR : loadVal m1 i64 res = some cR := loadVal_cell64 (by framecalc using hflat1)
      have hldLR : loadVal m1 i64 (res + 16#64) = some (BitVec.ofNat 64 csR.length) :=
        loadVal_cell64 (by framecalc using hflat1)
      have hltArr : (BitVec.ofNat 64 csR.length - 1#64).toNat < (hsR ++ tailR).length := by
        simp [halR]; omega
      have hldLc : loadVal m1 i64 (cR + (BitVec.ofNat 64 csR.length - 1#64) * 8#64) =
          some ((hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr) :=
        qp_array64_load_idx hltArr (by framecalc using hflat1)
      have hgetLc : (hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr =
          hsR[csR.length - 1]'(by omega) := by
        rw [List.getElem_append_left (by omega)]; congr 1
      have hlcDen : BigInt.Denotes st (hsR[csR.length - 1]'(by omega))
          (csR.getD (csR.length - 1) 0) := by
        rw [list_getD_lt (by omega)]
        exact BigIntListDenotes.getElem hdenR (csR.length - 1) (by omega) (by omega)
      have hmonic := fmpq_poly_make_monic_raw hdpR hnR hcsRNe
      obtain ⟨hstD, hm2⟩ :=
        store_cell64 ((hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr)
          (by framecalc using hflat1 : (cell64 (res + 8#64) hdR ⋆ _) m1)
      have hldPool : loadVal (storeMem m1 i64 (res + 8#64)
          ((hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr)) i64 ctx = some pool :=
        loadVal_cell64 (by framecalc using hm2)
      have hraw2 :
          (WithDom (FmpqPolyRawAtCap st res csR (csR.getD (csR.length - 1) 0) alloc1) dRes1 ⋆
           (FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
            BiPool.At pool st ⋆ FmpqPolyUnaryCapRest st res a A allocA dA ⋆ R))
            (storeMem m1 i64 (res + 8#64)
              ((hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr)) :=
        fmpqPolyRawAtCap_withDom_pack (st := st) (p := res) (cPtr := cR)
          (hd := hsR[csR.length - 1]'(by omega)) (cs := csR) (den := csR.getD (csR.length - 1) 0)
          (hs := hsR) (tail := tailR) (alloc := alloc1) (D := dRes1)
          hmonic.1 hlenR halR hltR hdenR hlcDen hdRes1
          (by rw [← hgetLc]; framecalc using hm2)
      wp_unfold; refine ⟨cR, hldPR, BitVec.ofNat 64 csR.length, hldLR,
        (hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr, hldLc, hstD,
        pool, hldPool, ?_⟩
      refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
      refine ⟨st, csR, csR.getD (csR.length - 1) 0, alloc1, dRes1, _, hwf,
        by framecalc using hraw2, ?_⟩
      dsimp only; intro rc2 st2 m3 hrc2 hwf2 hExt02
      constructor
      · intro _ hm3
        rw [hmonic.2, ← hPR] at hm3
        have hrest3 : (FmpqPolyUnaryCapRest st2 res a A allocA dA ⋆ _) m3 :=
          sep_mono (P' := FmpqPolyUnaryCapRest st2 res a A allocA dA)
            (fun _ h => FmpqPolyUnaryCapRest.mono hExt02 h)
            (by framecalc using hm3 : (FmpqPolyUnaryCapRest st res a A allocA dA ⋆ _) m3)
        have hctx3 := qp_ctxPtrs_pack (by framecalc using hrest3 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
           FlintArenaAt arena ar1 ⋆ _) m3)
        refine (hQ 1#64 st2 ar1 alloc1 dRes1 m3 (Or.inr rfl) hwf2 hExt02 har1 hExt1 hCons1
          hNoRealloc1).1 rfl ?_
        unfold FmpqPolyUnaryCapPost; framecalc using hctx3
      · intro _ hm3
        have hrest3 : (FmpqPolyUnaryCapRest st2 res a A allocA dA ⋆ _) m3 :=
          sep_mono (P' := FmpqPolyUnaryCapRest st2 res a A allocA dA)
            (fun _ h => FmpqPolyUnaryCapRest.mono hExt02 h)
            (by framecalc using hm3 : (FmpqPolyUnaryCapRest st res a A allocA dA ⋆ _) m3)
        have hctx3 := qp_ctxPtrs_pack (by framecalc using hrest3 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
           FlintArenaAt arena ar1 ⋆ _) m3)
        refine (hQ 0#64 st2 ar1 alloc1 dRes1 m3 (Or.inl rfl) hwf2 hExt02 har1 hExt1 hCons1
          hNoRealloc1).2 rfl ?_
        unfold FmpqPolyUnaryCapFail; framecalc using hctx3
  · intro _ hm1
    fbranch hset0 hsetNz
    · have hctx1 := qp_ctxPtrs_pack (by framecalc using hm1 :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar1 ⋆ _) m1)
      exact (hQ 0#64 st ar1 alloc1 dRes1 m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) har1 hExt1
        hCons1 hNoRealloc1).2 rfl (by framecalc using hctx1)
    · exact absurd rfl hsetNz

end

end LeanQbe.T.Examples.Flint.Proofs
