/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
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
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Arena & `fmpq_poly` Helper WP Proofs for FLINT `fmpq_mat` (`Flint/Proofs/FmpqMatPolyKit.lean`)

Self-contained FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for
the `3` arena/`fmpq_poly` helper functions in `Flint/Src/FmpqMat.lean`:
* `fmpq_mat_arena_alloc_wp` (`fmpqMatArenaAllocSpec`)
* `fmpq_mat_poly_fit_length_wp` (`fmpqMatPolyFitLengthSpec`)
* `fmpq_mat_poly_canonicalise_wp` (`fmpqMatPolyCanonicaliseSpec`)
plus reusable `FmpqPoly` exact-domain and `FlintPolyCtxPtrs` pack/unpack lemmas.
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
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable `array64`, `FlintPolyCtxPtrs`, & `FmpqPoly` Exact-Domain Helpers -/

theorem fm_array64_load_idx {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + i * 8#64) = some (xs[i.toNat]'hi) := by
  rw [FC.Ext.bv64_ptr_add_mul8]; exact loadVal_array64 hi hm

theorem fm_array64_store_idx {a : BitVec 64} {xs : List (BitVec 64)} {i v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + i * 8#64) ∧
    (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + i * 8#64) v) := by
  rw [FC.Ext.bv64_ptr_add_mul8]; exact store_array64 v hi hm

theorem fm_array_i64_to_array64 :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64},
      array (t := i64) a xs m → array64 a xs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm => by
    simp only [array, array64] at hm ⊢
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, fm_array_i64_to_array64 h2⟩

theorem fm_region_to_array64_sep {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : (region a (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 a ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨ws, hlen, hws⟩ := region_to_array_bits (b := 8) a n hfit h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, fm_array_i64_to_array64 hws, h2⟩⟩

theorem fm_sep_mono2 {P P' Q Q' : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ m', P m' → P' m') (hq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P' ⋆ Q') m := by
  have h1 : (P' ⋆ Q) m := sep_mono hp h
  rw [sep_comm] at h1 ⊢
  exact sep_mono hq h1

theorem fm_hdr32_memDom {p w0 w1 w2 w3 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3) m) : MemDom (inRange p 32) m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆
      (cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3)) m := fperm% hm
  have h1 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆
      (region (p + 16#64) 8 ⋆ region (p + 24#64) 8)) m :=
    fm_sep_mono2
      (fun _ h => fm_sep_mono2 (fun _ h0 => cell64_to_region h0)
        (fun _ h1 => cell64_to_region h1) h)
      (fun _ h => fm_sep_mono2 (fun _ h2 => cell64_to_region h2)
        (fun _ h3 => cell64_to_region h3) h) h0
  have hm01 : (region p 8 ⋆ region (p + 8#64) 8) = region p 16 := region_merge_eq rfl (by decide)
  have hm23 : (region (p + 16#64) 8 ⋆ region (p + 24#64) 8) = region (p + 16#64) 16 := by
    have ha : p + 16#64 + BitVec.ofNat 64 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha]; exact region_merge_eq rfl (by decide)
  rw [hm01, hm23] at h1
  have hm03 : (region p 16 ⋆ region (p + 16#64) 16) = region p 32 := region_merge_eq rfl (by decide)
  rw [hm03] at h1
  exact region_to_memDom (by decide) h1

theorem fm_bufCells_memDom {p cPtr hd v2 v3 : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    (hlt : ws.length < 2 ^ 58)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ array64 cPtr ws) m) :
    MemDom (fun k => inRange p 32 k ∨ inRange cPtr (8 * ws.length) k) m := by
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3) ⋆ array64 cPtr ws) m := fperm% hm
  have h2 : (MemDom (inRange p 32) ⋆ MemDom (inRange cPtr (8 * ws.length))) m :=
    fm_sep_mono2 (fun _ h => fm_hdr32_memDom h)
      (fun _ h => region_to_memDom (by omega) (array64_to_region (by omega) h)) h1
  exact memDom_sep_merge h2

theorem fm_memDom_iff_of_both {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h1 : MemDom D1 m) (h2 : MemDom D2 m) (k : BitVec 64) : D1 k ↔ D2 k :=
  (h1 k).symm.trans (h2 k)

theorem fm_ctxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m :=
  flintPolyCtx_repack (by unfold FlintPolyCtxPtrs at hm; fperm hm)

theorem fm_ctxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  obtain ⟨pool, arena, h⟩ := flintPolyCtx_unpack hm
  exact ⟨pool, arena, by unfold FlintPolyCtxPtrs; fperm h⟩

theorem fm_ctxPtrs_unpack {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm; fperm hm

theorem fm_ctxPtrs_pack {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs; fperm hm

theorem fm_fmpqPolyAtCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolyAt st p P m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, by omega, hden, hdd,
    by simpa [hal] using hmem⟩

theorem fm_fmpqPolySlotCap_to_slot {p : BitVec 64} {alloc : Nat} {m : Mem 64}
    (hm : FmpqPolySlotCap p alloc m) : FmpqPolySlot p m := ⟨alloc, hm⟩

theorem fm_fmpqPolyBufAt_to_slotCap {p hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {m : Mem 64} (hm : FmpqPolyBufAt p n hd ws m) : FmpqPolySlotCap p ws.length m := by
  rcases hm with ⟨cPtr, hle, hlt, hmem⟩
  exact ⟨cPtr, hd, n, ws, hle, rfl, hlt, hmem⟩

theorem fm_fmpqPolyBufAt_withDom_unpack {p hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyBufAt p n hd ws) D ⋆ R) m) :
    ∃ cPtr : BitVec 64,
      n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * ws.length) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0, ⟨⟨cPtr, hle, hlt, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := fm_bufCells_memDom hlt hm1
  refine ⟨cPtr, hle, hlt, fm_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, hm1, hm2⟩
  fperm h12

theorem fm_fmpqPolyBufAt_withDom_pack {p cPtr hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ ws.length) (hlt : ws.length < 2 ^ 58)
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * ws.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpqPolyBufAt p n hd ws) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m := fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd0, hm1, hm2⟩
  have hdom := fm_bufCells_memDom hlt hm1
  exact sep_iff.mpr ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hle, hlt, hm1⟩, fun k => (hdom k).trans (hD k).symm⟩, hm2⟩

theorem fm_fmpqPolySlotCap_withDom_pack {p cPtr hd : BitVec 64} {n alloc : Nat}
    {ws : List (BitVec 64)} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ alloc) (hlen : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m := by
  have hb := fm_fmpqPolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (hd := hd) (n := n) (ws := ws)
    (D := D) (by omega) (by omega) (by simpa [hlen] using hD) (by simpa [hlen] using hm)
  exact withDom_mono_pred (fun _ h => by rw [← hlen]; exact fm_fmpqPolyBufAt_to_slotCap h) hb

theorem fm_fmpqPolySlot_withDom_to_buf {p : BitVec 64} {D : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlot p) D ⋆ R) m) :
    ∃ (n : Nat) (hd : BitVec 64) (ws : List (BitVec 64)),
      (WithDom (FmpqPolyBufAt p n hd ws) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0, ⟨⟨alloc, cPtr, hd, n, ws, hle, hlen, hlt, hm1⟩, hdom⟩,
    hm2⟩
  refine ⟨n, hd, ws, sep_iff.mpr ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hle, by omega, by simpa [hlen] using hm1⟩, hdom⟩, hm2⟩⟩

theorem fm_fmpqPolyRawAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {cs : FmpzPoly}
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
  have hdom2 := fm_bufCells_memDom (ws := hs ++ tail) (by simp [hal, hlt]) hm1
  refine ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd,
    by simpa [hal] using fm_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, hm1, hm2⟩
  fperm h12

theorem fm_fmpqPolyRawAtCap_withDom_pack {st : PoolState} {p cPtr hd : BitVec 64} {cs : FmpzPoly}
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
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd0, hm1, hm2⟩
  have hdom := fm_bufCells_memDom (ws := hs ++ tail) (by simp [hal, hlt]) hm1
  have hdom' : MemDom D m1 := fun k => (hdom k).trans (by simpa [hal] using (hD k).symm)
  exact sep_iff.mpr ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hm1⟩, hdom'⟩, hm2⟩

theorem fm_fmpqPolyAtCap_withDom_pack {st : PoolState} {p cPtr hd : BitVec 64} {cs : FmpzPoly}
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
    (fm_fmpqPolyRawAtCap_withDom_pack (by omega) hlen hal hlt hden hdd hD hm)

/-! ## 2. Self-Contained Pure Rational-Polynomial Canonicalisation Lemmas -/

private theorem fm_qPolyNormalise_getD (p : FmpqPoly) (i : Nat) :
    (qPolyNormalise p).getD i 0 = p.getD i 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hq : qPolyNormalise cs with
    | nil =>
      by_cases hc : c = 0
      · subst hc; simp only [↓reduceIte]
        cases i with
        | zero => rfl
        | succ j => have := ih j; rw [hq] at this; simpa using this
      · simp only [hc, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ j => have := ih j; rw [hq] at this; simpa using this
    | cons d ds =>
      cases i with
      | zero => rfl
      | succ j => have := ih j; rw [hq] at this; simpa using this

private theorem fm_qPolyDivMap_getD (cs : FmpzPoly) (den : Int) (i : Nat) :
    (cs.map fun c : Int => (c : Rat) / (den : Rat)).getD i 0 =
      (cs.getD i 0 : Rat) / (den : Rat) := by
  by_cases hi : i < cs.length
  · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
  · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]
    change (0 : Rat) = (0 : Rat) / (den : Rat); grind

private theorem fm_nat_gcd_foldl_mul (d : Nat) (cs : FmpzPoly) :
    ∀ acc : Nat,
      (cs.map (· * (d : Int))).foldl (fun g c => Nat.gcd g c.natAbs) (acc * d) =
        (cs.foldl (fun g c => Nat.gcd g c.natAbs) acc) * d := by
  induction cs with
  | nil => intro acc; rfl
  | cons c rest ih =>
    intro acc; simp only [List.map_cons, List.foldl_cons]
    have habs : (c * (d : Int)).natAbs = c.natAbs * d := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [habs, Nat.gcd_mul_right acc d c.natAbs]
    exact ih (Nat.gcd acc c.natAbs)

private theorem fm_dvd_zPolyContent_of_forall {d : Nat} {cs : FmpzPoly}
    (h : ∀ c ∈ cs, d ∣ c.natAbs) : d ∣ zPolyContent cs := by
  unfold zPolyContent
  suffices ∀ (l : FmpzPoly), (∀ c ∈ l, d ∣ c.natAbs) → ∀ acc, d ∣ acc →
      d ∣ l.foldl (fun g c => Nat.gcd g c.natAbs) acc from
    this cs h 0 (Nat.dvd_zero d)
  intro l
  induction l with
  | nil => intro _ acc hacc; exact hacc
  | cons c rest ih =>
    intro hl acc hacc; simp only [List.foldl_cons]
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (Nat.gcd acc c.natAbs)
      (Nat.dvd_gcd hacc (hl c (List.mem_cons_self ..)))

private theorem fm_zPolyContent_dvd_mem {cs : FmpzPoly} :
    ∀ {c : Int}, c ∈ cs → zPolyContent cs ∣ c.natAbs := by
  unfold zPolyContent
  suffices ∀ acc (l : FmpzPoly), ∀ c ∈ l,
      l.foldl (fun g x => Nat.gcd g x.natAbs) acc ∣ c.natAbs ∧
      l.foldl (fun g x => Nat.gcd g x.natAbs) acc ∣ acc from
    fun {c} hc => (this 0 cs c hc).1
  intro acc l
  induction l generalizing acc with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
    intro c hc; simp only [List.foldl_cons]
    have hfold : ∀ x, (rest.foldl (fun g y => Nat.gcd g y.natAbs) x) ∣ x := by
      clear ih hc c a acc
      induction rest with
      | nil => intro x; exact Nat.dvd_refl x
      | cons b bs ihb =>
        intro x; simp only [List.foldl_cons]
        exact Nat.dvd_trans (ihb _) (Nat.gcd_dvd_left _ _)
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨Nat.dvd_trans (hfold _) (Nat.gcd_dvd_right _ _),
        Nat.dvd_trans (hfold _) (Nat.gcd_dvd_left _ _)⟩
    · obtain ⟨h1, h2⟩ := ih (Nat.gcd acc a.natAbs) c hmem
      exact ⟨h1, Nat.dvd_trans h2 (Nat.gcd_dvd_left _ _)⟩

private theorem fm_zPolyContent_foldl_gcd (d : Nat) (cs : FmpzPoly) :
    cs.foldl (fun g c => Nat.gcd g c.natAbs) d = Nat.gcd (zPolyContent cs) d := by
  unfold zPolyContent
  suffices ∀ (l : FmpzPoly) (a b : Nat),
      l.foldl (fun g c => Nat.gcd g c.natAbs) (Nat.gcd a b) =
        Nat.gcd (l.foldl (fun g c => Nat.gcd g c.natAbs) a) b by
    simpa [Nat.gcd_zero_left] using this cs 0 d
  intro l
  induction l with
  | nil => intro a b; rfl
  | cons c rest ih =>
    intro a b; simp only [List.foldl_cons]
    have hcomm : Nat.gcd (Nat.gcd a b) c.natAbs = Nat.gcd (Nat.gcd a c.natAbs) b := by
      rw [Nat.gcd_assoc, Nat.gcd_comm b c.natAbs, ← Nat.gcd_assoc]
    rw [hcomm, ih]

private theorem fm_int_ediv_exact_nat {c : Int} {g : Nat} (hg : 0 < g) (hdvd : g ∣ c.natAbs) :
    c.ediv (g : Int) * (g : Int) = c := by
  rcases Int.ofNat_dvd_left.mpr hdvd with ⟨k, rfl⟩
  have hgnz : (g : Int) ≠ 0 := by omega
  have h1 : ((g : Int) * k).ediv (g : Int) = k := Int.mul_ediv_cancel_left k hgnz
  rw [h1, Int.mul_comm]

private theorem fm_zPolyIsNormal_map_neg {cs : FmpzPoly} (hn : zPolyIsNormal cs) :
    zPolyIsNormal (cs.map (- ·)) := by
  apply zPolyIsNormal_of_last_ne_zero
  cases cs with
  | nil => exact Or.inl rfl
  | cons a as =>
    right
    have hne : a :: as ≠ [] := by simp
    have hlast := zPolyIsNormal_last_ne_zero hn hne
    have hi : (a :: as).length - 1 < (a :: as).length := by simp
    have hget : ((a :: as).map (- ·)).getD (((a :: as).map (- ·)).length - 1) 0 =
        -((a :: as)[(a :: as).length - 1]'hi) := by
      have hi' : ((a :: as).map (- ·)).length - 1 < ((a :: as).map (- ·)).length := by simp
      rw [list_getD_lt hi', List.getElem_map]
      simp
    rw [hget]; rw [list_getD_lt hi] at hlast; omega

private theorem fm_fmpq_canonicalise_div {cs : FmpzPoly} {den : Nat}
    (hd : 0 < den) (hn : zPolyIsNormal cs) (hne : cs ≠ []) :
    let g := Nat.gcd (zPolyContent cs) den
    let cs' := cs.map fun c => c.ediv (g : Int)
    let den' := den / g
    0 < g ∧ 0 < den' ∧ zPolyIsNormal cs' ∧ cs' ≠ [] ∧
    Nat.gcd (zPolyContent cs') den' = 1 ∧
    qPolyOfZPoly cs' den' = qPolyOfZPoly cs den := by
  intro g cs' den'
  have hgPos : 0 < g := Nat.pos_of_ne_zero (fun h0 =>
    (by omega : den ≠ 0) ((Nat.gcd_eq_zero_iff.mp h0).2))
  have hgDvdDen : g ∣ den := Nat.gcd_dvd_right _ _
  have hgDvdCont : g ∣ zPolyContent cs := Nat.gcd_dvd_left _ _
  have hgDvdMem : ∀ c ∈ cs, g ∣ c.natAbs := fun c hc =>
    Nat.dvd_trans hgDvdCont (fm_zPolyContent_dvd_mem hc)
  have hden'Pos : 0 < den' := Nat.div_pos (Nat.le_of_dvd hd hgDvdDen) hgPos
  have hden'Mul : den' * g = den := Nat.div_mul_cancel hgDvdDen
  have hcs'Ne : cs' ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  have hcs'Norm : zPolyIsNormal cs' := by
    apply zPolyIsNormal_of_last_ne_zero; right
    have hlast := zPolyIsNormal_last_ne_zero hn hne
    have hidx : cs.length - 1 < cs.length := by
      cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
    have hget : cs'.getD (cs'.length - 1) 0 = (cs[cs.length - 1]'hidx).ediv (g : Int) := by
      rw [list_getD_lt (by simp [cs']; omega)]; simp only [cs', List.length_map, List.getElem_map]
    rw [hget]; intro h0
    have hm := fm_int_ediv_exact_nat hgPos (hgDvdMem _ (List.getElem_mem hidx))
    rw [h0, Int.zero_mul] at hm; rw [list_getD_lt hidx] at hlast; exact hlast hm.symm
  have hcontMul : zPolyContent cs' * g = zPolyContent cs := by
    have hmap : cs'.map (· * (g : Int)) = cs := by
      apply List.ext_getElem (by simp [cs'])
      intro i hi1 hi2; simp only [cs', List.getElem_map]
      exact fm_int_ediv_exact_nat hgPos (hgDvdMem _ (List.getElem_mem hi2))
    have h1 := fm_nat_gcd_foldl_mul g cs' 0
    simp only [Nat.zero_mul] at h1
    change zPolyContent (cs'.map (· * (g : Int))) = zPolyContent cs' * g at h1
    rw [hmap] at h1; exact h1.symm
  have hgcd1 : Nat.gcd (zPolyContent cs') den' = 1 := by
    have hmul : Nat.gcd (zPolyContent cs') den' * g = 1 * g := by
      rw [← Nat.gcd_mul_right (zPolyContent cs') g den', hcontMul, hden'Mul, Nat.one_mul]
    exact Nat.eq_of_mul_eq_mul_right hgPos hmul
  have hpoly : qPolyOfZPoly cs' den' = qPolyOfZPoly cs den := by
    unfold qPolyOfZPoly
    apply qPolyNormalise_eq_of_getD; intro i
    have hfn : ∀ (l : FmpzPoly) (d : Nat), (l.map fun c : Int => (c : Rat) / (d : Rat)).getD i 0 =
        (l.getD i 0 : Rat) / ((d : Int) : Rat) := fun l d => fm_qPolyDivMap_getD l (d : Int) i
    rw [hfn, hfn]
    have hgR : ((g : Int) : Rat) ≠ 0 := by
      intro h; have := congrArg Rat.num h; simp at this; omega
    have hden'R : ((den' : Int) : Rat) ≠ 0 := by
      intro h; have := congrArg Rat.num h; simp at this; omega
    have hdenEq : ((den : Int) : Rat) = ((den' : Int) : Rat) * ((g : Int) : Rat) := by
      have h1 : (den : Int) = (den' : Int) * (g : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) hden'Mul.symm; simpa using this
      rw [h1]; grind
    by_cases hi : i < cs.length
    · have hget' : cs'.getD i 0 = (cs[i]'hi).ediv (g : Int) := by
        rw [list_getD_lt (by simp [cs', hi])]; simp only [cs', List.getElem_map]
      rw [hget', list_getD_lt hi]
      have hmc := fm_int_ediv_exact_nat hgPos (hgDvdMem _ (List.getElem_mem hi))
      have hmcR : (((cs[i]'hi).ediv (g : Int) : Int) : Rat) * ((g : Int) : Rat) =
          ((cs[i]'hi : Int) : Rat) := by
        have := congrArg (fun z : Int => (z : Rat)) hmc
        simpa using this
      rw [hdenEq]; grind
    · rw [list_getD_eq_zero_of_le (by simp [cs']; omega), list_getD_eq_zero_of_le (by omega)]
      change (0 : Rat) / _ = (0 : Rat) / _; grind
  exact ⟨hgPos, hden'Pos, hcs'Norm, hcs'Ne, hgcd1, hpoly⟩

/-! ## 3. `fmpq_mat_arena_alloc_wp` & `fmpq_mat_poly_fit_length_wp` -/

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs} (h : loadVal m i64 p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩
private theorem wp_st {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
private theorem wp_st_imm {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

theorem fmpq_mat_arena_alloc_wp (Γ : Env) :
    ∀ xs m Q X, fmpqMatArenaAllocSpec xs m Q X →
      Func.wp Γ fmpq_mat_arena_alloc.body xs m Q X := by
  rintro ⟨arena, bytes, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hm, hQ⟩
  have ⟨htop, hcap, hmod, hpos, hfit⟩ := hwf
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcapNat : (BitVec.ofNat 64 ar.cap).toNat = ar.cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldBuf : loadVal m i64 arena = some ar.bufPtr :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; fperm hm)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; fperm hm)
  have hldCap : loadVal m i64 (arena + 16#64) = some (BitVec.ofNat 64 ar.cap) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; fperm hm)
  let req := if bytes.toNat = 0 then 8 else bytes.toNat
  let al := ((req + 7) / 8) * 8
  dsimp only [Func.wp, fmpq_mat_arena_alloc, fmpq_mat_arena_alloc_body]
  fjoin_vars (inv := fun b m0 => m0 = m ∧ b.toNat = req)
  · rintro ⟨rfl, hbEq⟩
    fsteps_straight; refine wp_ld hldCap ?_; fsteps_straight
    refine wp_ld hldTop ?_; fsteps_straight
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
          fsteps_straight; refine wp_ld hldBuf ?_; fsteps_straight; refine wp_ld hldTop ?_
          fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight; refine wp_st hstOk ?_
          fsteps_straight; rw [htopAdd]
          exact hQ (ar.bufPtr + BitVec.ofNat 64 ar.top) _ (Or.inr ⟨rfl, hptrNe, halLeRem,
            ArenaState.Wf.bump hwf halLeRem (show ((req + 7) / 8 * 8) % 8 = 0 by omega),
            ArenaState.Extends.bump ar al, hm1⟩)
  · fbranch h0 hnz
    · have hb0 : bytes.toNat = 0 := bv64_eq_zero_toNat h0
      fsteps_straight; exact hJ 8#64 m ⟨rfl, by simp [req, hb0]⟩
    · have hbnz : bytes.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      fsteps_straight; exact hJ bytes m ⟨rfl, by simp [req, hbnz]⟩

theorem fmpq_mat_poly_fit_length_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec) :
    ∀ xs m Q X, fmpqMatPolyFitLengthSpec xs m Q X →
      Func.wp Γ fmpq_mat_poly_fit_length.body xs m Q X := by
  rintro ⟨arena, p, len, ⟨⟩⟩ m Q X ⟨ar, n, hd, ws, dOld, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hnle, hlt, hdOld, hflat⟩ := fm_fmpqPolyBufAt_withDom_unpack
    (fperm% hm : (WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ (FlintArenaAt arena ar ⋆ R)) m)
  have hwsNat : (BitVec.ofNat 64 ws.length).toNat = ws.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAlloc : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 ws.length) :=
    loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpq_mat_poly_fit_length, fmpq_mat_poly_fit_length_body]
  fsteps_straight; refine wp_ld hldAlloc ?_; fsteps_straight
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
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨ar, WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ R, hwf, fperm% hm, ?_⟩
      dsimp only; intro nbuf m1 hAllocRes
      fbranch hnull hnn
      · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · exact (hQ 0#64 ar ws dOld m1 (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dOld) (fun h => by omega)).2 rfl rfl rfl
            (fperm% hm1)
        · exact absurd hnull hne
      · rcases hAllocRes with ⟨h0, _⟩ | ⟨hnbufEq, _, halLe, hwf1, hExt1, hm1⟩
        · exact absurd h0 hnn
        rw [halEq] at halLe hwf1 hExt1 hm1
        obtain ⟨wsInit, hwsInitLen, hm1Arr⟩ := fm_region_to_array64_sep (n := len.toNat) (by omega)
          (fperm% hm1 : (region nbuf (8 * len.toNat) ⋆ _) m1)
        obtain ⟨cPtr', _, _, hdOld', hflat1⟩ := fm_fmpqPolyBufAt_withDom_unpack
          (fperm% hm1Arr : (WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ _) m1)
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
            loadVal_cell64 (fperm% hml)
          fsteps_straight; refine wp_ld hldL ?_; fsteps_straight
          fbranch hilt hige
          · rw [hnNat] at hilt
            have hldP : loadVal ml i64 p = some cPtr' := loadVal_cell64 (fperm% hml)
            have hldCi : loadVal ml i64 (cPtr' + i * 8#64) = some (ws[i.toNat]'(by omega)) :=
              fm_array64_load_idx (by omega) (fperm% hml)
            obtain ⟨hstOk, hml1⟩ := fm_array64_store_idx (i := i) (v := ws[i.toNat]'(by omega))
              (by omega) (fperm% hml : (array64 nbuf wsL ⋆ _) ml)
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            fsteps_straight; refine wp_ld hldP ?_; fsteps_straight; refine wp_ld hldCi ?_
            fsteps_straight; dsimp only; refine wp_st hstOk ?_; fsteps_straight
            refine hBack (i + 1#64) _ (by omega) ⟨wsL.set i.toNat (ws[i.toNat]'(by omega)),
              by omega, by simp [hwsLLen], ?_, fperm% hml1⟩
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
            obtain ⟨hst1, hml1⟩ := store_cell64 nbuf (fperm% hml : (cell64 p cPtr' ⋆ _) ml)
            obtain ⟨hst2, hml2⟩ := store_cell64 len (fperm% hml1 :
                (cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ _) (storeMem ml i64 p nbuf))
            have hlenBv : len = BitVec.ofNat 64 wsL.length := BitVec.eq_of_toNat_eq
                (by rw [BitVec.toNat_ofNat, hwsLLen, Nat.mod_eq_of_lt (by omega)])
            have hAbs := arena_absorb_array64 (by omega : 8 * ws.length ≤ 2 ^ 64)
              (fperm% hml2 : (FlintArenaAt arena (ar.bump (8 * len.toNat)) ⋆ array64 cPtr' ws ⋆ _)
                  (storeMem (storeMem ml i64 p nbuf) i64 (p + 24#64) len))
            let ar' := (ar.bump (8 * len.toNat)).retire (inRange cPtr' (8 * ws.length))
            let dNew : BitVec 64 → Prop :=
              fun k => inRange p 32 k ∨ inRange nbuf (8 * wsL.length) k
            have hpack : (WithDom (FmpqPolyBufAt p n hd wsL) dNew ⋆
                (FlintArenaAt arena ar' ⋆ R))
                  (storeMem (storeMem ml i64 p nbuf) i64 (p + 24#64) len) :=
              fm_fmpqPolyBufAt_withDom_pack (p := p) (cPtr := nbuf) (hd := hd) (n := n) (ws := wsL)
                (D := dNew) (by omega) (by omega) (fun _ => Iff.rfl)
                (by rw [← hlenBv]; fperm hAbs)
            have hcons : ar.Conserves ar' dOld dNew := by
              intro k
              have hd1 := hdOld' k
              have hdlt : ar.Delta ar' k ↔ inRange nbuf (8 * len.toNat) k := by
                rw [hnbufEq]; simp [ar', ArenaState.Delta, ArenaState.retire, ArenaState.bump]
              dsimp only [ar', dNew, ArenaState.retire, ArenaState.bump] at hdlt ⊢
              rw [hwsLLen]; grind
            fsteps_straight; refine wp_st hst1 ?_; fsteps_straight; dsimp only
            refine wp_st hst2 ?_; fsteps_straight
            exact (hQ 1#64 ar' wsL dNew _ (Or.inr rfl)
              (ArenaState.Wf.retire hwf1)
              (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _))
              hcons (fun h => by omega)).1
              rfl (by omega) (by omega) htake (fperm% hpack)
        · fsteps_straight
          exact hJ 0#64 m1 ⟨wsInit, Nat.zero_le _, hwsInitLen, by simp, fperm% hflat1⟩

/-! ## 4. `fmpq_mat_poly_canonicalise_wp` -/

/-- Phase 2 of `fmpq_mat_poly_canonicalise`: given `den1 > 0` and normal nonzero `cs1`, computes
`g = gcd(den1, content(cs1))` and divides `den1` and every nonzero coefficient by `g`. -/
private theorem fmpq_mat_poly_canon_gcd_phase {Γ : Env}
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    {pool p cPtr hd1 : BitVec 64} {st st2 : PoolState} {cs1 : FmpzPoly} {den1 alloc : Nat}
    {P : FmpqPoly} {hs1 tail0 : List (BitVec 64)} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf2 : st2.Wf) (hExt2 : st.Extends st2) (hdp1 : 0 < den1) (hn1 : zPolyIsNormal cs1)
    (hne1 : cs1 ≠ []) (hP1 : P = qPolyOfZPoly cs1 den1) (hlen1 : hs1.length = cs1.length)
    (hal1 : hs1.length + tail0.length = alloc) (hlt0 : alloc < 2 ^ 58)
    (hden1 : BigIntListDenotes st2 hs1 cs1) (hdd1 : BigInt.Denotes st2 hd1 (den1 : Int))
    (hdP0 : ∀ k, dP k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hflat2 : (BiPool.At pool st2 ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd1 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs1 ++ tail0) ⋆ R) m2)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (BiPool.At pool st' ⋆ WithDom (FmpqPolyAtCap st' p P alloc) dP ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (BiPool.At pool st' ⋆ WithDom (FmpqPolySlotCap p alloc) dP ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm 8, ())) fun p_1 =>
      Expr.load i64 (Arg.var p_1.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld, Arg.imm 3, ())) fun p_2 =>
      Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 1, ()))
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm 8, ())) fun p_3 =>
        Expr.load i64 (Arg.var p_3.fst) fun ld_1 =>
        Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun xs =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
            (Arg.var xs.snd.fst, Arg.var (BitVec.ofNat 64 cs1.length), ())) fun p_4 =>
          Expr.jnz (Arg.var p_4.fst)
            (Expr.load i64 (Arg.var p) fun ld_2 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var xs.snd.fst, Arg.imm 8, ())) fun p_5 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_2, Arg.var p_5.fst, ())) fun p_6 =>
            Expr.load i64 (Arg.var p_6.fst) fun ld_3 =>
            Expr.group (sig := [[i64]]) (fun _Js2 => Blocks.cons (fun ys =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.fst, Arg.imm 1, ())) fun p_7 =>
              Expr.jump Js.fst (Arg.var ys.fst, Arg.var p_7.fst, ())) Blocks.nil) fun Js2 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
              (Arg.var ld_3, Arg.imm 1, ())) fun p_8 =>
            Expr.jnz (Arg.var p_8.fst)
              (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_gcd"
                (Arg.var pool, Arg.var xs.fst, Arg.var ld_3, ()) fun p_9 =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var p_9.fst, Arg.imm 0, ())) fun p_10 =>
              Expr.jnz (Arg.var p_10.fst) (Expr.ret (Arg.imm 0, ()))
                (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                  (Arg.var p_9.fst, Arg.imm 3, ())) fun p_11 =>
                Expr.jnz (Arg.var p_11.fst) (Expr.ret (Arg.imm 1, ()))
                  (Expr.jump Js2.fst (Arg.var p_9.fst, ()))))
              (Expr.jump Js2.fst (Arg.var xs.fst, ())))
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm 8, ())) fun p_12 =>
            Expr.load i64 (Arg.var p_12.fst) fun ld_4 =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
              (Arg.var pool, Arg.var ld_4, Arg.var xs.fst, Arg.imm 0, ()) fun p_13 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p_13.fst, Arg.imm 0, ())) fun p_14 =>
            Expr.jnz (Arg.var p_14.fst) (Expr.ret (Arg.imm 0, ()))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm 8, ())) fun p_15 =>
              Expr.store (t := i64) (Arg.var p_13.fst) (Arg.var p_15.fst)
                (Expr.group (sig := [[i64]]) (fun Js3 => Blocks.cons (fun zs =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                    (Arg.var zs.fst, Arg.var (BitVec.ofNat 64 cs1.length), ())) fun p_16 =>
                  Expr.jnz (Arg.var p_16.fst)
                    (Expr.load i64 (Arg.var p) fun ld_5 =>
                    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var zs.fst, Arg.imm 8, ())) fun p_17 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_5, Arg.var p_17.fst, ()))
                      fun p_18 =>
                    Expr.load i64 (Arg.var p_18.fst) fun ld_6 =>
                    Expr.group (sig := [[]]) (fun _Js4 => Blocks.cons (fun _ =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var zs.fst, Arg.imm 1, ())) fun p_19 =>
                      Expr.jump Js3.fst (Arg.var p_19.fst, ())) Blocks.nil) fun Js4 =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                      (Arg.var ld_6, Arg.imm 1, ())) fun p_20 =>
                    Expr.jnz (Arg.var p_20.fst)
                      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
                        (Arg.var pool, Arg.var ld_6, Arg.var xs.fst, Arg.imm 0, ()) fun p_21 =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                        (Arg.var p_21.fst, Arg.imm 0, ())) fun p_22 =>
                      Expr.jnz (Arg.var p_22.fst) (Expr.ret (Arg.imm 0, ()))
                        (Expr.load i64 (Arg.var p) fun ld_7 =>
                        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var zs.fst, Arg.imm 8, ()))
                          fun p_23 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_7, Arg.var p_23.fst, ()))
                          fun p_24 =>
                        Expr.store (t := i64) (Arg.var p_21.fst) (Arg.var p_24.fst)
                          (Expr.jump Js4.fst ())))
                      (Expr.jump Js4.fst ()))
                    (Expr.ret (Arg.imm 1, ()))) Blocks.nil) fun Js3 =>
                  Expr.jump Js3.fst (Arg.imm 0, ()))))) Blocks.nil) fun Js =>
          Expr.jump Js.fst (Arg.var ld_1, Arg.imm 0, ()))) m2 := by
  have hcs1Nat : (BitVec.ofNat 64 cs1.length).toNat = cs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldDen1 : loadVal m2 i64 (p + 8#64) = some hd1 := loadVal_cell64 (fperm% hflat2)
  fsteps_straight; refine wp_ld hldDen1 ?_; fsteps_straight
  fbranch hdenOne hdenNeOne
  · have hd1Eq : den1 = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdd1).mp hdenOne)
    have hpack : (WithDom (FmpqPolyAtCap st2 p P alloc) dP ⋆ (BiPool.At pool st2 ⋆ R)) m2 :=
      fm_fmpqPolyAtCap_withDom_pack (st := st2) (p := p) (cPtr := cPtr) (hd := hd1)
        (cs := cs1) (den := den1) (P := P) (hs := hs1) (tail := tail0) (alloc := alloc) (D := dP)
        hdp1 hn1 (fun h => absurd h hne1) (fun _ => by rw [hd1Eq]; exact Nat.gcd_one_right _)
        hP1 hlen1 hal1 hlt0 hden1 hdd1 hdP0 (fperm% hflat2)
    exact (hQ 1#64 st2 m2 (Or.inr rfl) hwf2 hExt2).1 rfl (fperm% hpack)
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
    fsteps_straight; fbranch hilt hige
    · rw [hcs1Nat] at hilt
      have hldP : loadVal ml i64 p = some cPtr := loadVal_cell64 (fperm% hml)
      have hltArr : i.toNat < (hs1 ++ tail0).length := by simp [hal1]; omega
      have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some ((hs1 ++ tail0)[i.toNat]'hltArr) :=
        fm_array64_load_idx hltArr (fperm% hml)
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
        fsteps_straight; exact hBack gNext (i + 1#64) mNext (by omega)
          ⟨stN, gN, hwfN, hExtN, by omega, hgNPos, by rw [hi1]; exact hgNEq, hdgN, hmN⟩
      · fbranch hciNz hciZero
        · rw [hgetHs] at hciNz ⊢
          refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, (g : Int), cs1[i.toNat]'hilt, _, hwfL, hdg, hciDen,
            fperm% hml, ?_⟩
          dsimp only; intro g2 st3 m3 hwf3 hExtL3 hg2Res hm3
          have hExt23 := PoolState.Extends.trans hExtL hExtL3
          have hExt03 := PoolState.Extends.trans hExt2 hExt23
          fbranch hgOom hgOk
          · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
              fm_fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd1)
                (n := cs1.length) (alloc := alloc) (ws := hs1 ++ tail0) (D := dP)
                (by omega) (by simp [hal1]) hlt0 hdP0 (fperm% hm3)
            exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (fperm% hslot)
          · have hg2Den : BigInt.Denotes st3 g2 (Nat.gcd g (cs1[i.toNat]'hilt).natAbs : Int) := by
              simpa [Int.natAbs_natCast] using hg2Res.resolve_left hgOk
            fbranch hgOne hgNeOne
            · have hg1 : Nat.gcd g (cs1[i.toNat]'hilt).natAbs = 1 :=
                Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hg2Den).mp hgOne)
              have hgcdAll : Nat.gcd (zPolyContent cs1) den1 = 1 := by
                have hdvd : Nat.gcd (zPolyContent cs1) den1 ∣
                    (cs1.take (i.toNat + 1)).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 := by
                  rw [fm_zPolyContent_foldl_gcd]
                  have hdvdTake : zPolyContent cs1 ∣ zPolyContent (cs1.take (i.toNat + 1)) :=
                    fm_dvd_zPolyContent_of_forall fun c hc =>
                      fm_zPolyContent_dvd_mem (List.mem_of_mem_take hc)
                  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hdvdTake)
                    (Nat.gcd_dvd_right _ _)
                rw [hfoldNext, hg1] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
              have hpack :
                  (WithDom (FmpqPolyAtCap st3 p P alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
                fm_fmpqPolyAtCap_withDom_pack (st := st3) (p := p) (cPtr := cPtr) (hd := hd1)
                  (cs := cs1) (den := den1) (P := P) (hs := hs1) (tail := tail0) (alloc := alloc)
                  (D := dP) hdp1 hn1 (fun h => absurd h hne1) (fun _ => hgcdAll) hP1 hlen1 hal1
                  hlt0 (BigIntListDenotes.mono hExt23 hden1) (BigInt.Denotes.mono hExt23 hdd1)
                  hdP0 (fperm% hm3)
              exact (hQ 1#64 st3 m3 (Or.inr rfl) hwf3 hExt03).1 rfl (fperm% hpack)
            · have hg2Pos : 0 < Nat.gcd g (cs1[i.toNat]'hilt).natAbs :=
                Nat.pos_of_ne_zero fun h => (by omega : g ≠ 0) (Nat.gcd_eq_zero_iff.mp h).1
              exact hJ g2 m3 ⟨st3, Nat.gcd g (cs1[i.toNat]'hilt).natAbs, hwf3, hExt23, hg2Pos,
                hfoldNext.symm, hg2Den, fperm% hm3⟩
        · rw [hgetHs] at hciZero
          have hci0 : cs1[i.toNat]'hilt = 0 := (BigInt.Denotes.eq_one_iff hciDen).mp hciZero
          refine hJ gH ml ⟨stl, g, hwfL, hExtL, hgPos, ?_, hdg, hml⟩
          rw [hfoldNext, hci0]; simp
    · rw [hcs1Nat] at hige
      have hiEq : i.toNat = cs1.length := by omega
      rw [hiEq, List.take_length, fm_zPolyContent_foldl_gcd] at hgEq
      have hcan := fm_fmpq_canonicalise_div hdp1 hn1 hne1
      dsimp only at hcan
      obtain ⟨_, hden'Pos, hcs'Norm, hcs'Ne, hgcd1', hP'⟩ := hcan
      have hldD : loadVal ml i64 (p + 8#64) = some hd1 := loadVal_cell64 (fperm% hml)
      refine ⟨hd1, hldD, ?_⟩
      refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨stl, (den1 : Int), (g : Int), 0#64, _, hwfL, BigInt.Denotes.mono hExtL hdd1, hdg,
        by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte]
           fperm hml, ?_⟩
      dsimp only; intro ndH _ st3 m3 hwf3 hExtL3 hdivRes hm3
      simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm3
      have hExt23 := PoolState.Extends.trans hExtL hExtL3
      have hExt03 := PoolState.Extends.trans hExt2 hExt23
      fbranch hndOom hndOk
      · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
          fm_fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd1) (n := cs1.length)
            (alloc := alloc) (ws := hs1 ++ tail0) (D := dP) (by omega) (by simp [hal1]) hlt0 hdP0
            (fperm% hm3)
        exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (fperm% hslot)
      · have hndDen : BigInt.Denotes st3 ndH ((den1 / g : Nat) : Int) := by
          rcases hdivRes with h | ⟨_, hqd, _⟩
          · exact absurd h hndOk
          · exact hqd
        obtain ⟨hstD, hm4⟩ := store_cell64 ndH (fperm% hm3 : (cell64 (p + 8#64) hd1 ⋆
              (BiPool.At pool st3 ⋆ cell64 p cPtr ⋆
               cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
               cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
               array64 cPtr (hs1 ++ tail0) ⋆ R)) m3)
        fsteps_straight; refine wp_st hstD ?_; fsteps_straight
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
          fsteps_straight; fbranch hjlt hjge
          · rw [hcs1Nat] at hjlt
            have hldP : loadVal mj i64 p = some cPtr := loadVal_cell64 (fperm% hmj)
            have hltArr : j.toNat < (hsJ ++ tail0).length := by simp [hhsJLen]; omega
            have hldCi : loadVal mj i64 (cPtr + j * 8#64) =
                some ((hsJ ++ tail0)[j.toNat]'hltArr) := fm_array64_load_idx hltArr (fperm% hmj)
            have hgetJ : (hsJ ++ tail0)[j.toNat]'hltArr = hs1[j.toNat]'(by omega) := by
              rw [List.getElem_append_left (by omega)]
              have h1 : (hsJ.drop j.toNat)[0]'(by simp [hhsJLen]; omega) =
                  (hs1.drop j.toNat)[0]'(by simp [hlen1]; omega) := by simp [hdropJ]
              simpa using h1
            have hciDen : BigInt.Denotes stj (hs1[j.toNat]'(by omega)) (cs1[j.toNat]'hjlt) :=
              BigIntListDenotes.getElem
                (BigIntListDenotes.mono (PoolState.Extends.trans hExt23 hExt3J) hden1)
                j.toNat (by omega) hjlt
            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨cPtr, hldP, (hsJ ++ tail0)[j.toNat]'hltArr, hldCi, ?_⟩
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
                fsteps_straight; exact hBack (j + 1#64) mN (by omega)
                  ⟨stN, hsN, hwfN, hExtN, by omega, hhsNLen,
                   by rw [hj1]; exact hdenN, by rw [hj1]; exact hdropN, hmN'⟩)
              (fun J2 hJ2 => ?_)
            fbranch hciNz hciZero
            · rw [hgetJ] at hciNz ⊢
              refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
              refine ⟨stj, cs1[j.toNat]'hjlt, (g : Int), 0#64, _, hwfJ, hciDen,
                BigInt.Denotes.mono (PoolState.Extends.trans hExtL3 hExt3J) hdg,
                by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte];
                   fperm hmj, ?_⟩
              dsimp only; intro qH _ st4 m4 hwf4 hExtJ4 hdivQ hm4
              simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm4
              have hExt34 := PoolState.Extends.trans hExt3J hExtJ4
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              fbranch hqOom hqOk
              · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st4 ⋆ R)) m4 :=
                  fm_fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := ndH)
                    (n := cs1.length) (alloc := alloc) (ws := hsJ ++ tail0) (D := dP)
                    (by omega) (by simp [hhsJLen]; omega) hlt0 hdP0 (fperm% hm4)
                exact (hQ 0#64 st4 m4 (Or.inl rfl) hwf4 hExt04).2 rfl (fperm% hslot)
              · have hqDen : BigInt.Denotes st4 qH ((cs1[j.toNat]'hjlt).ediv (g : Int)) := by
                  rcases hdivQ with h | ⟨_, hqd, _⟩
                  · exact absurd h hqOk
                  · exact hqd
                have hldP4 : loadVal m4 i64 p = some cPtr := loadVal_cell64 (fperm% hm4)
                obtain ⟨hstQ, hm5⟩ := fm_array64_store_idx (i := j) (v := qH) hltArr
                  (fperm% hm4 : (array64 cPtr (hsJ ++ tail0) ⋆ _) m4)
                rw [List.set_append_left j.toNat qH (by omega)] at hm5
                fsteps_straight; refine wp_ld hldP4 ?_; fsteps_straight
                refine wp_st hstQ ?_; fsteps_straight
                refine hJ2 () _ ⟨st4, hsJ.set j.toNat qH, hwf4, hExt34, by simp [hhsJLen],
                  ?_, ?_, fperm% hm5⟩
                · rw [List.take_succ_eq_append_getElem (by simp [hhsJLen]; omega),
                      List.take_succ_eq_append_getElem (by simp [cs']; omega),
                      List.getElem_set_self]
                  have htk : (hsJ.set j.toNat qH).take j.toNat = hsJ.take j.toNat := by
                    apply List.ext_getElem (by simp [hhsJLen])
                    intro k hk1 hk2
                    simp only [List.length_take, List.length_set] at hk1
                    simp [List.getElem_set_ne (by omega : j.toNat ≠ k)]
                  rw [htk]
                  exact BigIntListDenotes.append (BigIntListDenotes.mono hExtJ4 hdenJ)
                    ⟨by simpa [cs'] using hqDen, trivial⟩
                · apply List.ext_getElem (by simp [hhsJLen, hlen1])
                  intro k hk1 hk2
                  have hk1' : k < hsJ.length - (j.toNat + 1) := by
                    simpa [List.length_drop, hhsJLen] using hk1
                  simp only [List.getElem_drop]
                  rw [List.getElem_set_ne (by omega : j.toNat ≠ j.toNat + 1 + k)]
                  have h1 : (hsJ.drop j.toNat)[k + 1]'(by simp [hhsJLen]; omega) =
                      (hs1.drop j.toNat)[k + 1]'(by simp [hlen1]; omega) := by simp [hdropJ]
                  simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1
            · rw [hgetJ] at hciZero
              have hci0 : cs1[j.toNat]'hjlt = 0 := (BigInt.Denotes.eq_one_iff hciDen).mp hciZero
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
            have hpack : (WithDom (FmpqPolyAtCap stj p P alloc) dP ⋆ (BiPool.At pool stj ⋆ R)) mj :=
              fm_fmpqPolyAtCap_withDom_pack (st := stj) (p := p) (cPtr := cPtr) (hd := ndH)
                (cs := cs') (den := den1 / g) (P := P) (hs := hsJ) (tail := tail0) (alloc := alloc)
                (D := dP) (by rw [hgEq]; exact hden'Pos)
                (by dsimp only [cs']; rw [hgEq]; exact hcs'Norm)
                (fun h => absurd h (by dsimp only [cs']; rw [hgEq]; exact hcs'Ne))
                (fun _ => by dsimp only [cs']; rw [hgEq]; exact hgcd1')
                (by dsimp only [cs']; rw [hP1, hgEq]; exact hP'.symm)
                (by simp [cs', hhsJLen]) (by omega) hlt0 hdenJ (BigInt.Denotes.mono hExt3J hndDen)
                hdP0 (by
                  have hmj' : (cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
                    cell64 (p + 16#64) (BitVec.ofNat 64 cs'.length) ⋆
                    cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                    array64 cPtr (hsJ ++ tail0) ⋆ (BiPool.At pool stj ⋆ R)) mj := by
                    simp only [cs', List.length_map]; fperm hmj
                  exact hmj')
            exact (hQ 1#64 stj mj (Or.inr rfl) hwfJ hExt0J).1 rfl (fperm% hpack)
        · fsteps_straight
          exact hJ 0#64 _ ⟨st3, hs1, hwf3, PoolState.Extends.refl st3, Nat.zero_le _, hlen1,
            by simp [BigIntListDenotes], by simp, fperm% hm4⟩
  · fsteps_straight
    exact hJ hd1 0#64 m2 ⟨st2, den1, hwf2, PoolState.Extends.refl st2, Nat.zero_le _, hdp1,
      by simp, hdd1, hflat2⟩

/-- `fmpq_mat_poly_canonicalise(pool, p) -> {0, 1}` preserving exact capacity `alloc` and `dP`. -/
theorem fmpq_mat_poly_canonicalise_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpqMatPolyCanonicaliseSpec xs m Q X →
      Func.wp Γ fmpq_mat_poly_canonicalise.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, cs, den, alloc, dP, R, hwf, hm, hQ⟩
  let P : FmpqPoly := qPolyNormalise (cs.map fun (c : Int) => (c : Rat) / (den : Rat))
  obtain ⟨cPtr, hd0, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hdP, hflat⟩ :=
    fm_fmpqPolyRawAtCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolyRawAtCap st p cs den alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m)
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (fperm% hflat)
  have hldPtr : loadVal m i64 p = some cPtr := loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpq_mat_poly_canonicalise, fmpq_mat_poly_canonicalise_body]
  fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
  -- Phase 1: strip trailing BI_ZERO handles
  fwhile_vars (μ := fun len => len.toNat)
    (inv := fun len ml =>
      ml = m ∧ len.toNat ≤ cs.length ∧
      ∀ i, len.toNat ≤ i → i < cs.length → cs.getD i 0 = 0)
  · rintro ⟨rfl, hle, hzeros⟩
    refine wp_join_state0 (α := Unit) (fun _ ml' =>
      ml' = ml ∧ zPolyNormalise cs = cs.take len.toNat) (fun _ _ ml' hExit => ?_) (fun J hJ => ?_)
    · rcases hExit with ⟨rfl, hnormEq⟩
      let cs0 := zPolyNormalise cs
      let hs0 := hs.take len.toNat
      let tail0 := hs.drop len.toNat ++ tail
      have hlen0Eq : cs0.length = len.toNat := by
        dsimp only [cs0]; rw [hnormEq, List.length_take_of_le hle]
      have hhs0Len : hs0.length = cs0.length := by
        simp only [hs0, List.length_take, hlen, hlen0Eq]; omega
      have hal0 : hs0.length + tail0.length = alloc := by
        simp only [hs0, tail0, List.length_take, List.length_append, List.length_drop]; omega
      have hsplit : hs ++ tail = hs0 ++ tail0 := by
        dsimp only [hs0, tail0]; rw [← List.append_assoc, List.take_append_drop]
      have hden0 : BigIntListDenotes st hs0 cs0 := by
        dsimp only [hs0, cs0]; rw [hnormEq]; exact BigIntListDenotes.take len.toNat hden
      have hlenBv : len = BitVec.ofNat 64 cs0.length := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hlen0Eq, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨hokLen, hm1⟩ := store_cell64 len
        (fperm% hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆ _) ml')
      have hldDen1 : loadVal (storeMem ml' i64 (p + 16#64) len) i64 (p + 8#64) = some hd0 :=
        loadVal_cell64 (fperm% hm1)
      rw [hsplit] at hm1
      fsteps_straight; dsimp only; refine wp_st hokLen ?_; fsteps_straight; refine wp_ld hldDen1 ?_
      fsteps_straight; fbranch hdenZero hdenNz
      · exact absurd ((BigInt.Denotes.eq_one_iff hdd).mp hdenZero) hdnz
      fbranch hlenZero hlenNz
      · have h0 : len.toNat = 0 := bv64_eq_zero_toNat hlenZero
        have hcs0Nil : cs0 = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨hokD, hm2⟩ := store_cell64 3#64
          (fperm% hm1 : (cell64 (p + 8#64) hd0 ⋆ _) (storeMem ml' i64 (p + 16#64) len))
        fsteps_straight; dsimp only; refine wp_st_imm hokD ?_; fsteps_straight
        have hPnil : P = qPolyOfZPoly [] 1 := by
          unfold P qPolyOfZPoly; apply qPolyNormalise_eq_of_getD; intro i
          rw [fm_qPolyDivMap_getD]; simp only [List.map_nil, List.getD_nil]
          have hci : cs.getD i 0 = 0 := by
            rw [← zPolyNormalise_getD, show zPolyNormalise cs = [] from hcs0Nil]; rfl
          rw [hci]; change (0 : Rat) / (den : Rat) = 0; grind
        have hpack : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R))
            (storeMem (storeMem ml' i64 (p + 16#64) len) i64 (p + 8#64) 3#64) :=
          fm_fmpqPolyAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := 3#64)
            (cs := []) (den := 1) (P := P) (hs := []) (tail := hs0 ++ tail0) (alloc := alloc)
            (D := dP) (by decide) rfl (fun _ => rfl) (fun h => absurd rfl h) hPnil rfl
            (by simp [hal0]) hlt trivial (BigInt.Denotes.one st) hdP
            (by
              have hlen0Zero : len = BitVec.ofNat 64 0 := by
                rw [hlenBv, hcs0Nil]; rfl
              have hm2' : (cell64 (p + 8#64) 3#64 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆
                  cell64 p cPtr ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                  array64 cPtr (hs0 ++ tail0) ⋆ (BiPool.At pool st ⋆ R))
                  (storeMem (storeMem ml' i64 (p + 16#64) len) i64 (p + 8#64) 3#64) := by
                rw [← hlen0Zero]; fperm hm2
              fperm hm2')
        exact (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fperm% hpack)
      -- cs0 ≠ []
      have hcs0Ne : cs0 ≠ [] := fun h => hlenNz (by rw [hlenBv, h]; rfl)
      have hcs0Nat : (BitVec.ofNat 64 cs0.length).toNat = cs0.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hP0 : P = qPolyNormalise (cs0.map fun c : Int => (c : Rat) / (den : Rat)) := by
        unfold P; apply qPolyNormalise_eq_of_getD; intro i
        rw [fm_qPolyDivMap_getD, fm_qPolyDivMap_getD]; dsimp only [cs0]; rw [zPolyNormalise_getD]
      -- Join after optional sign flip (den1 > 0)
      refine wp_join_state0 (α := Unit) (fun _ m2 =>
        ∃ (st2 : PoolState) (cs1 : FmpzPoly) (den1 : Nat) (hd1 : BitVec 64)
          (hs1 : List (BitVec 64)),
          st2.Wf ∧ st.Extends st2 ∧ 0 < den1 ∧ zPolyIsNormal cs1 ∧ cs1 ≠ [] ∧
          cs1.length = cs0.length ∧ P = qPolyOfZPoly cs1 den1 ∧
          hs1.length = cs1.length ∧ hs1.length + tail0.length = alloc ∧
          BigIntListDenotes st2 hs1 cs1 ∧ BigInt.Denotes st2 hd1 (den1 : Int) ∧
          (BiPool.At pool st2 ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd1 ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs1 ++ tail0) ⋆ R) m2)
        (fun _ _ m2 hm2 => by
          rcases hm2 with ⟨st2, cs1, den1, hd1, hs1, hwf2, hExt2, hdp1, hn1, hne1, hcs1Len, hP1,
            hlen1, hal1, hden1, hdd1, hflat2⟩
          dsimp only [Blocks.get_here]
          rw [hlenBv, ← hcs1Len]
          exact fmpq_mat_poly_canon_gcd_phase hGcd hDiv hwf2 hExt2 hdp1 hn1 hne1 hP1 hlen1 hal1
            hlt hden1 hdd1 hdP hflat2 hQ)
        (fun J2 hJ2 => ?_)
      fsteps_straight; refine wp_ld hldDen1 ?_; fsteps_straight
      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, den, _, hwf, hdd, fperm% hm1, ?_⟩
      dsimp only
      fbranch hnegTrue hnegFalse
      · have hdenNeg : den < 0 := by
          by_cases hltD : den < 0
          · exact hltD
          · simp only [hltD, ↓reduceIte] at hnegTrue; exact absurd rfl hnegTrue
        fsteps_straight; refine wp_ld hldDen1 ?_; fsteps_straight
        refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, den, _, hwf, hdd, fperm% hm1, ?_⟩
        dsimp only; intro ndH st2 m2 hwf2 hExt02 hndRes hm2
        fbranch hndOom hndOk
        · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st2 ⋆ R)) m2 :=
            fm_fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd0) (n := cs0.length)
              (alloc := alloc) (ws := hs0 ++ tail0) (D := dP) (by omega) (by simp [hal0]) hlt hdP
              (by rw [← hlenBv]; fperm hm2)
          exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hslot)
        · have hndDen : BigInt.Denotes st2 ndH (-den) := hndRes.resolve_left hndOk
          obtain ⟨hstD, hm3⟩ := store_cell64 ndH (fperm% hm2 : (cell64 (p + 8#64) hd0 ⋆ _) m2)
          fsteps_straight; dsimp only; refine wp_st hstD ?_; fsteps_straight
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
            fsteps_straight; rw [hlenBv]
            fbranch hilt hige
            · rw [hcs0Nat] at hilt
              have hldP : loadVal mi i64 p = some cPtr := loadVal_cell64 (fperm% hmi)
              have hltArr : i.toNat < (hsI ++ tail0).length := by simp [hhsILen]; omega
              have hldCi : loadVal mi i64 (cPtr + i * 8#64) =
                  some ((hsI ++ tail0)[i.toNat]'hltArr) := fm_array64_load_idx hltArr (fperm% hmi)
              have hgetI : (hsI ++ tail0)[i.toNat]'hltArr = hs0[i.toNat]'(by omega) := by
                rw [List.getElem_append_left (by omega)]
                have h1 : (hsI.drop i.toNat)[0]'(by simp [hhsILen]; omega) =
                    (hs0.drop i.toNat)[0]'(by simp [hhs0Len]; omega) := by simp [hdropI]
                simpa using h1
              have hciDen : BigInt.Denotes sti (hs0[i.toNat]'(by omega)) (cs0[i.toNat]'hilt) :=
                BigIntListDenotes.getElem (BigIntListDenotes.mono hExt0I hden0)
                  i.toNat (by omega) hilt
              refine ⟨cPtr, hldP, (hsI ++ tail0)[i.toNat]'hltArr, hldCi, ?_⟩
              rw [hgetI]
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨sti, cs0[i.toNat]'hilt, _, hwfI, hciDen, fperm% hmi, ?_⟩
              dsimp only; intro ciH st3 m3 hwf3 hExtI3 hciRes hm3'
              have hExt23 := PoolState.Extends.trans hExt2I hExtI3
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              fbranch hciOom hciOk
              · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
                  fm_fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := ndH)
                    (n := cs0.length) (alloc := alloc) (ws := hsI ++ tail0) (D := dP)
                    (by omega) (by simp [hhsILen]; omega) hlt hdP (fperm% hm3')
                exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (fperm% hslot)
              · have hciNegDen : BigInt.Denotes st3 ciH (-(cs0[i.toNat]'hilt)) :=
                  hciRes.resolve_left hciOk
                have hldP3 : loadVal m3 i64 p = some cPtr := loadVal_cell64 (fperm% hm3')
                obtain ⟨hstC, hm4⟩ := fm_array64_store_idx (i := i) (v := ciH) hltArr
                  (fperm% hm3' : (array64 cPtr (hsI ++ tail0) ⋆ _) m3)
                rw [List.set_append_left i.toNat ciH (by omega)] at hm4
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                fsteps_straight; refine wp_ld hldP3 ?_; fsteps_straight
                refine wp_st hstC ?_; fsteps_straight
                refine hBack (i + 1#64) _ (by omega) ⟨st3, hsI.set i.toNat ciH, hwf3, hExt23,
                  by omega, by simp [hhsILen], ?_, ?_, fperm% hm4⟩
                · rw [hi1, List.take_succ_eq_append_getElem (by simp [hhsILen]; omega),
                      List.take_succ_eq_append_getElem (by simp [csNeg]; omega),
                      List.getElem_set_self]
                  have htk : (hsI.set i.toNat ciH).take i.toNat = hsI.take i.toNat := by
                    apply List.ext_getElem (by simp [hhsILen])
                    intro k hk1 hk2
                    simp only [List.length_take, List.length_set] at hk1
                    simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                  rw [htk]
                  exact BigIntListDenotes.append (BigIntListDenotes.mono hExtI3 hdenI)
                    ⟨by simpa [csNeg] using hciNegDen, trivial⟩
                · rw [hi1]
                  apply List.ext_getElem (by simp [hhsILen, hhs0Len])
                  intro k hk1 hk2
                  have hk1' : k < hsI.length - (i.toNat + 1) := by
                    simpa [List.length_drop, hhsILen] using hk1
                  simp only [List.getElem_drop]
                  rw [List.getElem_set_ne (by omega : i.toNat ≠ i.toNat + 1 + k)]
                  have h1 : (hsI.drop i.toNat)[k + 1]'(by simp [hhsILen]; omega) =
                      (hs0.drop i.toNat)[k + 1]'(by simp [hhs0Len]; omega) := by simp [hdropI]
                  simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1
            · rw [hcs0Nat] at hige
              have hiEq : i.toNat = cs0.length := by omega
              rw [hiEq, List.take_of_length_le (by omega),
                  List.take_of_length_le (by simp [csNeg])] at hdenI
              let den1 : Nat := (-den).toNat
              have hden1Eq : (den1 : Int) = -den := by simp only [den1]; omega
              have hPneg : P = qPolyOfZPoly csNeg den1 := by
                rw [hP0]; unfold qPolyOfZPoly
                apply qPolyNormalise_eq_of_getD; intro k
                have hfn : (csNeg.map fun c : Int => (c : Rat) / ((den1 : Nat) : Rat)).getD k 0 =
                    (csNeg.getD k 0 : Rat) / ((den1 : Int) : Rat) :=
                  fm_qPolyDivMap_getD csNeg (den1 : Int) k
                rw [fm_qPolyDivMap_getD, hfn, hden1Eq]
                by_cases hk : k < cs0.length
                · rw [list_getD_lt hk, list_getD_lt (by simp [csNeg, hk])]
                  simp only [csNeg, List.getElem_map]; grind
                · rw [list_getD_eq_zero_of_le (by omega),
                    list_getD_eq_zero_of_le (by simp [csNeg]; omega)]
                  change (0 : Rat) / _ = (0 : Rat) / _; grind
              refine hJ2 () mi ⟨sti, csNeg, den1, ndH, hsI, hwfI, hExt0I, by omega,
                fm_zPolyIsNormal_map_neg (zPolyIsNormal_normalise cs),
                fun h => hcs0Ne (List.map_eq_nil_iff.mp h), by simp [csNeg], hPneg,
                by simp [csNeg, hhsILen], by omega, hdenI,
                by rw [hden1Eq]; exact BigInt.Denotes.mono hExt2I hndDen,
                by simpa [csNeg] using hmi⟩
          · fsteps_straight
            exact hJ 0#64 _ ⟨st2, hs0, hwf2, PoolState.Extends.refl st2, Nat.zero_le _, hhs0Len,
              by simp [BigIntListDenotes], by simp, by rw [← hlenBv]; fperm hm3⟩
      · have hdenPosI : 0 < den := by
          by_cases hltD : den < 0
          · simp only [hltD, ↓reduceIte] at hnegFalse; exact absurd hnegFalse (by decide)
          · omega
        let den1 : Nat := den.toNat
        have hden1Eq : (den1 : Int) = den := by simp only [den1]; omega
        have hPpos : P = qPolyOfZPoly cs0 den1 := by
          rw [hP0]; unfold qPolyOfZPoly
          have hfn : (fun c : Int => (c : Rat) / (den : Rat)) =
              (fun c : Int => (c : Rat) / ((den1 : Nat) : Rat)) := by
            funext c; rw [← hden1Eq]; rfl
          rw [hfn]
        exact hJ2 () _ ⟨st, cs0, den1, hd0, hs0, hwf, PoolState.Extends.refl st, by omega,
          zPolyIsNormal_normalise cs, hcs0Ne, rfl, hPpos, hhs0Len, hal0, hden0,
          by rw [hden1Eq]; exact hdd, by rw [← hlenBv]; fperm hm1⟩
    · fbranch hgt h0
      · have hpos : 0 < len.toNat := by simp at hgt; exact hgt
        have hidx : (len - 1#64).toNat = len.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ len.toNat; omega)]; rfl
        have hltArr : (len - 1#64).toNat < (hs ++ tail).length := by simp [hlen]; omega
        have hldElem : loadVal ml i64 (cPtr + (len - 1#64) * 8#64) =
            some ((hs ++ tail)[(len - 1#64).toNat]'hltArr) :=
          fm_array64_load_idx hltArr (fperm% hflat)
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
  · fsteps_straight
    have hcsToNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hJ (BitVec.ofNat 64 cs.length) m ⟨rfl, by omega, fun i h1 h2 => by omega⟩

/-! ## 5. Reusable `WithDom` Pack/Unpack Helpers for `FmpqMatSlot` & `FmpqMatAt` -/

theorem fm_withDom_intro_sep {P R : Mem 64 → Prop} {m : Mem 64} (hm : (P ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (WithDom P D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨fun k => m1.contains k, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨h1, fun _ => Iff.rfl⟩, h2⟩⟩

theorem fm_withDom_drop_sep {P R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom P D ⋆ R) m) : (P ⋆ R) m :=
  sep_mono (fun _ h => h.1) hm

theorem fm_withDom_to_memDom_sep {P R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom P D ⋆ R) m) : (MemDom D ⋆ R) m :=
  sep_mono (fun _ h => h.2) hm

theorem fm_hdr24_memDom {p w0 w1 w2 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m) :
    MemDom (inRange p 24) m := by
  have h1 : (((region p 8 ⋆ region (p + 8#64) 8) ⋆ region (p + 16#64) 8)) m := fm_sep_mono2
      (fun _ h01 => fm_sep_mono2 (fun _ h0 => cell64_to_region h0)
        (fun _ h1 => cell64_to_region h1) h01)
      (fun _ h2 => cell64_to_region h2) hm
  have hm01 : (region p 8 ⋆ region (p + 8#64) 8) = region p 16 := region_merge_eq rfl (by decide)
  rw [hm01] at h1
  have hm02 : (region p 16 ⋆ region (p + 16#64) 8) = region p 24 := region_merge_eq rfl (by decide)
  rw [hm02] at h1
  exact region_to_memDom (by decide) h1

theorem fm_matSlots_memDom {p ePtr : BitVec 64} {r c : Nat} {m : Mem 64}
    (hlt : r * c < 2 ^ 56)
    (hm : (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatSlotsAt ePtr (r * c)) m) :
    MemDom (fun k => inRange p 24 k ∨ inRange ePtr (16 * (r * c)) k) m := by
  have h2 : (MemDom (inRange p 24) ⋆ MemDom (inRange ePtr (16 * (r * c)))) m :=
    fm_sep_mono2 (fun _ h => fm_hdr24_memDom h)
      (fun _ h => region_to_memDom (by omega) (bigRatSlotsAt_to_region (by omega) h)) hm
  exact memDom_sep_merge h2

theorem fm_matArr_memDom {st : PoolState} {p ePtr : BitVec 64} {M : FmpqMat} {m : Mem 64}
    (hwf : M.Wf) (hlt : M.rows * M.cols < 2 ^ 56)
    (hm : (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatArrayAt st ePtr M.entries) m) :
    MemDom (fun k => inRange p 24 k ∨ inRange ePtr (16 * (M.rows * M.cols)) k) m := by
  have h1 : (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatSlotsAt ePtr (M.rows * M.cols)) m :=
    fm_sep_mono2 (fun _ h => h) (fun _ h => by rw [← hwf]; exact bigRatArrayAt_to_slotsAt h) hm
  exact fm_matSlots_memDom hlt h1

theorem fm_fmpqMatSlot_withDom_unpack {p : BitVec 64} {r c : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqMatSlot p r c) D ⋆ R) m) :
    ∃ ePtr : BitVec 64,
      r * c < 2 ^ 56 ∧
      (∀ k, D k ↔ inRange p 24 k ∨ inRange ePtr (16 * (r * c)) k) ∧
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatSlotsAt ePtr (r * c) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨ePtr, hlt, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := fm_matSlots_memDom hlt hm1
  refine ⟨ePtr, hlt, fm_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatSlotsAt ePtr (r * c)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  fperm h12

theorem fm_fmpqMatSlot_withDom_pack {p ePtr : BitVec 64} {r c : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : r * c < 2 ^ 56)
    (hD : ∀ k, D k ↔ inRange p 24 k ∨ inRange ePtr (16 * (r * c)) k)
    (hm : (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatSlotsAt ePtr (r * c) ⋆ R) m) :
    (WithDom (FmpqMatSlot p r c) D ⋆ R) m := by
  have h0 : ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatSlotsAt ePtr (r * c)) ⋆ R) m := fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hdom := fm_matSlots_memDom hlt hm1
  exact sep_iff.mpr ⟨m1, m2, hu, hd,
    ⟨⟨ePtr, hlt, hm1⟩, fun k => (hdom k).trans (hD k).symm⟩, hm2⟩

theorem fm_fmpqMatAt_withDom_unpack {st : PoolState} {p : BitVec 64} {M : FmpqMat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqMatAt st p M) D ⋆ R) m) :
    ∃ ePtr : BitVec 64,
      M.Wf ∧ M.rows * M.cols < 2 ^ 56 ∧
      (∀ k, D k ↔ inRange p 24 k ∨ inRange ePtr (16 * (M.rows * M.cols)) k) ∧
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatArrayAt st ePtr M.entries ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨ePtr, hwf, hlt, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := fm_matArr_memDom hwf hlt hm1
  refine ⟨ePtr, hwf, hlt, fm_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatArrayAt st ePtr M.entries) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  fperm h12

theorem fm_fmpqMatAt_withDom_pack {st : PoolState} {p ePtr : BitVec 64} {M : FmpqMat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : M.Wf) (hlt : M.rows * M.cols < 2 ^ 56)
    (hD : ∀ k, D k ↔ inRange p 24 k ∨ inRange ePtr (16 * (M.rows * M.cols)) k)
    (hm : (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatArrayAt st ePtr M.entries ⋆ R) m) :
    (WithDom (FmpqMatAt st p M) D ⋆ R) m := by
  have h0 : ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatArrayAt st ePtr M.entries) ⋆ R) m :=
    fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hdom := fm_matArr_memDom hwf hlt hm1
  exact sep_iff.mpr ⟨m1, m2, hu, hd,
    ⟨⟨ePtr, hwf, hlt, hm1⟩, fun k => (hdom k).trans (hD k).symm⟩, hm2⟩

theorem fm_fmpqMatAt_withDom_mono {st st' : PoolState} {p : BitVec 64} {M : FmpqMat}
    {D : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : WithDom (FmpqMatAt st p M) D m) : WithDom (FmpqMatAt st' p M) D m :=
  ⟨FmpqMatAt.mono hExt hm.1, hm.2⟩

theorem fm_fmpqMatAt_withDom_to_slot {st : PoolState} {p : BitVec 64} {M : FmpqMat}
    {D : BitVec 64 → Prop} {m : Mem 64} (hm : WithDom (FmpqMatAt st p M) D m) :
    WithDom (FmpqMatSlot p M.rows M.cols) D m := by
  refine ⟨?_, hm.2⟩
  rcases hm.1 with ⟨ePtr, hwf, hlt, hmem⟩
  refine ⟨ePtr, hlt, ?_⟩
  exact fm_sep_mono2 (fun _ h => h)
    (fun _ h => by rw [← hwf]; exact bigRatArrayAt_to_slotsAt h) hmem

end

end LeanQbe.T.Examples.Flint.Proofs
