/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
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
# FrameCalc WP Proofs for FLINT `fmpz_poly` Core (`Flint/Proofs/FmpzPolyCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/FmpzPoly.lean` core functions (`1`–`10` and `17`):
* Exact-domain, region-to-`array64`, and capacity-preserving aliasing helpers
  (`FmpzPolyUnaryCap*`, `FmpzPolyBinCap*`).
* `fmpz_poly_arena_alloc`, `fmpz_poly_fit_length`, `fmpz_poly_pow_bi`, `fmpz_poly_normalise`,
  `fmpz_poly_zero`, `fmpz_poly_one`, `fmpz_poly_set_si`, `fmpz_poly_set`, `fmpz_poly_is_zero`,
  `fmpz_poly_equal`, and `fmpz_poly_content`.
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
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## 1. Exact-Domain, Region, `FmpzPoly`, & Aliasing Bundle Helpers -/

public section

theorem fmpzPolyRawAt_unpack {st : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyRawAt st p cs ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
      hs.length = cs.length ∧
      hs.length + tail.length < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧
      (cell64 p cPtr ⋆
       cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
       array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨cPtr, hs, tail, hlen, hlt, hden, hm1⟩, hm2⟩
  refine ⟨cPtr, hs, tail, hlen, hlt, hden, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail)) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem fmpzPolyRawAt_pack {st : PoolState} {p cPtr : BitVec 64} {cs : FmpzPoly}
    {hs tail : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : hs.length = cs.length) (hlt : hs.length + tail.length < 2 ^ 58)
    (hden : BigIntListDenotes st hs cs)
    (hm : (cell64 p cPtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail) ⋆ R) m) :
    (FmpzPolyRawAt st p cs ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail)) ⋆ R) m := by framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨cPtr, hs, tail, hlen, hlt, hden, hm1⟩, hm2⟩

theorem fmpzPolyRawAtCap_unpack {st : PoolState} {p : BitVec 64} {cs : FmpzPoly} {alloc : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyRawAtCap st p cs alloc ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
      hs.length = cs.length ∧ hs.length + tail.length = alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧
      (cell64 p cPtr ⋆
       cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
       array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hm2⟩
  refine ⟨cPtr, hs, tail, hlen, hal, hlt, hden, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem fmpzPolyRawAtCap_pack {st : PoolState} {p cPtr : BitVec 64} {cs : FmpzPoly}
    {hs tail : List (BitVec 64)} {alloc : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : hs.length = cs.length) (hal : hs.length + tail.length = alloc)
    (hlt : alloc < 2 ^ 58) (hden : BigIntListDenotes st hs cs)
    (hm : (cell64 p cPtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cPtr (hs ++ tail) ⋆ R) m) :
    (FmpzPolyRawAtCap st p cs alloc ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := by
    framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hm2⟩

theorem fmpzPolyAt_unpack {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
      zPolyIsNormal P ∧
      hs.length = P.length ∧
      hs.length + tail.length < 2 ^ 58 ∧
      BigIntListDenotes st hs P ∧
      (cell64 p cPtr ⋆
       cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
       array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hnorm, hraw⟩, hm2⟩
  have hr : (FmpzPolyRawAt st p P ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hraw, hm2⟩
  obtain ⟨cPtr, hs, tail, hlen, hlt, hden, hmem⟩ := fmpzPolyRawAt_unpack hr
  exact ⟨cPtr, hs, tail, hnorm, hlen, hlt, hden, hmem⟩

theorem fmpzPolyAt_pack {st : PoolState} {p cPtr : BitVec 64} {P : FmpzPoly}
    {hs tail : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnorm : zPolyIsNormal P) (hlen : hs.length = P.length)
    (hlt : hs.length + tail.length < 2 ^ 58) (hden : BigIntListDenotes st hs P)
    (hm : (cell64 p cPtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail) ⋆ R) m) :
    (FmpzPolyAt st p P ⋆ R) m := by
  have hr := fmpzPolyRawAt_pack hlen hlt hden hm
  rcases sep_iff.mp hr with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hnorm, hm1⟩, hm2⟩

theorem fmpzPolySlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolySlot p ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (n : Nat) (ws : List (BitVec 64)),
      n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨alloc, hcap⟩, hm2⟩
  obtain ⟨cPtr, n, ws, hle, hlen, hlt, hmem⟩ :=
    fmpzPolySlotCap_unpack (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨cPtr, n, ws, by omega, by omega, by simpa [hlen] using hmem⟩

theorem array64_load_idx {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + i * 8#64) = some (xs[i.toNat]'hi) := by
  rw [Ext.bv64_ptr_add_mul8]; exact loadVal_array64 hi hm

theorem array64_store_idx {a : BitVec 64} {xs : List (BitVec 64)} {i v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + i * 8#64) ∧
    (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + i * 8#64) v) := by
  rw [Ext.bv64_ptr_add_mul8]; exact store_array64 v hi hm

theorem region_to_cell64 {a : BitVec 64} {m : Mem 64} (hm : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m :=
  region_to_cell_bits (b := 8) hm

theorem region_to_array64 {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : region a (8 * n) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ array64 a ws m := by
  induction n generalizing a m with
  | zero =>
    obtain ⟨bs, hlen, rfl⟩ := hm
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    exact ⟨[], rfl, by simp only [array64]; exact (congrFun (eq_nil_At a) ([].At a)).mpr rfl⟩
  | succ k ih =>
    have hmul : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [hmul, region_split (by omega)] at hm
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    obtain ⟨w, hw⟩ := region_to_cell64 h1
    obtain ⟨ws, hlen, hws⟩ := ih (a := a + 8#64) (by omega) h2
    exact ⟨w :: ws, by simp [hlen], sep_iff.mpr ⟨m1, m2, hu, hd, hw, hws⟩⟩

theorem region_to_array64_sep {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : (region a (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 a ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨ws, hlen, hws⟩ := region_to_array64 hfit h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hws, h2⟩⟩

theorem region_to_fmpzPolyHdr_sep {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 a w0 ⋆ cell64 (a + 8#64) w1 ⋆ cell64 (a + 16#64) w2 ⋆ R) m := by
  obtain ⟨ws, hlen, hws⟩ := region_to_array64_sep (n := 3) (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩
  simp only [array64] at hws
  have ha1 : a + (8 : BitVec 64) + 8 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha0 : (8 : BitVec 64) = 8#64 := rfl
  rw [ha1, ha0] at hws
  framecalc using hws

theorem fmpzPolyHdr_memDom {p w0 w1 w2 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m) :
    MemDom (inRange p 24) m := by
  have hm' : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2)) m := by
    framecalc using hm
  have h1 : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8)) m :=
    sep_mono2 (fun _ h => cell64_to_region h)
      (fun _ h => sep_mono2 (fun _ h1 => cell64_to_region h1)
        (fun _ h2 => cell64_to_region h2) _ h) _ hm'
  have h2 : (region p 8 ⋆ region (p + 8#64) 16) m := by
    have hm16 : (region (p + 8#64) 8 ⋆ region (p + 16#64) 8) = region (p + 8#64) 16 := by
      have ha : p + 8#64 + BitVec.ofNat 64 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [← ha]; exact region_merge_eq rfl (by decide)
    rw [hm16] at h1; exact h1
  have h3 : region p 24 m := by
    have hm24 : (region p 8 ⋆ region (p + 8#64) 16) = region p 24 :=
      region_merge_eq rfl (by decide)
    rw [hm24] at h2; exact h2
  exact region_to_memDom (by decide) h3

theorem fmpzPolyBufCells_memDom {p cPtr v1 v2 : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    (hlt : ws.length < 2 ^ 58)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ array64 cPtr ws) m) :
    MemDom (fun k => inRange p 24 k ∨ inRange cPtr (8 * ws.length) k) m := by
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2) ⋆
      array64 cPtr ws) m := by framecalc using hm
  have h2 : (MemDom (inRange p 24) ⋆ MemDom (inRange cPtr (8 * ws.length))) m :=
    sep_mono2 (fun _ h => fmpzPolyHdr_memDom h)
      (fun _ h => region_to_memDom (by omega) (array64_to_region (by omega) h)) _ h1
  exact memDom_sep_merge h2

theorem memDom_iff_of_both {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h1 : MemDom D1 m) (h2 : MemDom D2 m) (k : BitVec 64) : D1 k ↔ D2 k :=
  (h1 k).symm.trans (h2 k)

theorem fmpzPolyBufAt_withDom_unpack {p : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) D ⋆ R) m) :
    ∃ cPtr : BitVec 64,
      n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (∀ k, D k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨cPtr, hle, hlt, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := fmpzPolyBufCells_memDom hlt hm1
  refine ⟨cPtr, hle, hlt, memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem fmpzPolyBufAt_withDom_pack {p cPtr : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ ws.length) (hlt : ws.length < 2 ^ 58)
    (hD : ∀ k, D k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpzPolyBufAt p n ws) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m := by
    framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hdom := fmpzPolyBufCells_memDom hlt hm1
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨cPtr, hle, hlt, hm1⟩, fun k => (hdom k).trans (hD k).symm⟩,
    hm2⟩

theorem fmpzPolySlotCap_withDom_unpack {p : BitVec 64} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p alloc) D ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (n : Nat) (ws : List (BitVec 64)),
      n ≤ alloc ∧ ws.length = alloc ∧ alloc < 2 ^ 58 ∧
      (∀ k, D k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨n, ws, hlen, hbuf⟩, hdom⟩, hm2⟩
  have h1 : (WithDom (FmpzPolyBufAt p n ws) D ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
  obtain ⟨cPtr, hle, hlt, hD, hmem⟩ := fmpzPolyBufAt_withDom_unpack h1
  refine ⟨cPtr, n, ws, by omega, hlen, by omega, by simpa [hlen] using hD, ?_⟩
  simpa [hlen] using hmem

theorem fmpzPolySlotCap_withDom_pack {p cPtr : BitVec 64} {n alloc : Nat}
    {ws : List (BitVec 64)} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ alloc) (hlen : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hD : ∀ k, D k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p alloc) D ⋆ R) m := by
  have hb := fmpzPolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (n := n) (ws := ws) (D := D)
    (by omega) (by omega) (by simpa [hlen] using hD) (by simpa [hlen] using hm)
  exact withDom_mono_pred (fun _ h => ⟨n, ws, hlen, h⟩) hb

theorem fmpzPolyRawAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyRawAtCap st p cs alloc) D ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
      hs.length = cs.length ∧ hs.length + tail.length = alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧
      (∀ k, D k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hdom⟩,
    hm2⟩
  have hdom2 := fmpzPolyBufCells_memDom (ws := hs ++ tail) (by simp [hal, hlt]) hm1
  refine ⟨cPtr, hs, tail, hlen, hal, hlt, hden, by simpa [hal] using memDom_iff_of_both hdom hdom2,
    ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem fmpzPolyRawAtCap_withDom_pack {st : PoolState} {p cPtr : BitVec 64} {cs : FmpzPoly}
    {hs tail : List (BitVec 64)} {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hlen : hs.length = cs.length) (hal : hs.length + tail.length = alloc) (hlt : alloc < 2 ^ 58)
    (hden : BigIntListDenotes st hs cs)
    (hD : ∀ k, D k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpzPolyRawAtCap st p cs alloc) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := by
    framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hdom := fmpzPolyBufCells_memDom (ws := hs ++ tail) (by simp [hal, hlt]) hm1
  have hdom' : MemDom D m1 := fun k => (hdom k).trans (by simpa [hal] using (hD k).symm)
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hdom'⟩, hm2⟩

theorem fmpzPolyAtCap_withDom_pack {st : PoolState} {p cPtr : BitVec 64} {P : FmpzPoly}
    {hs tail : List (BitVec 64)} {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hnorm : zPolyIsNormal P) (hlen : hs.length = P.length)
    (hal : hs.length + tail.length = alloc) (hlt : alloc < 2 ^ 58)
    (hden : BigIntListDenotes st hs P)
    (hD : ∀ k, D k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st p P alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ hr => ⟨hnorm, hr⟩)
    (fmpzPolyRawAtCap_withDom_pack hlen hal hlt hden hD hm)

theorem store_zero_poly_withDom {st : PoolState} {p : BitVec 64} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p alloc) D ⋆ R) m) :
    storeOk m i64 (p + 8#64) ∧
    (WithDom (FmpzPolyAtCap st p [] alloc) D ⋆ R) (storeMem m i64 (p + 8#64) 0#64) := by
  obtain ⟨cPtr, n, ws, _, hlen, hlt, hD, hflat⟩ := fmpzPolySlotCap_withDom_unpack hm
  obtain ⟨hok, hm1⟩ := store_cell64 0#64
    (by framecalc using hflat : (cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆ _) m)
  refine ⟨hok, ?_⟩
  refine fmpzPolyAtCap_withDom_pack (hs := []) (tail := ws) rfl rfl (by simpa using hlen)
    hlt trivial hD ?_
  simpa using (by framecalc using hm1 :
    (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) _)

theorem fmpzPolySlotCap_atCap_ne {st : PoolState} {p q : BitVec 64} {al1 al2 : Nat}
    {P : FmpzPoly} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p al1) d1 ⋆ WithDom (FmpzPolyAtCap st q P al2) d2 ⋆ R) m) :
    p ≠ q := by
  obtain ⟨c1, n1, ws1, _, _, _, _, h1⟩ := fmpzPolySlotCap_withDom_unpack
    (by framecalc using hm : (WithDom (FmpzPolySlotCap p al1) d1 ⋆ _) m)
  have h2 : (WithDom (FmpzPolyRawAtCap st q P al2) d2 ⋆ (cell64 p c1 ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 n1) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 al1) ⋆
      array64 c1 ws1 ⋆ R)) m :=
    withDom_mono_pred (fun _ h => h.2)
      (by framecalc using h1 : (WithDom (FmpzPolyAtCap st q P al2) d2 ⋆ _) m)
  obtain ⟨c2, hs2, t2, _, _, _, _, _, h3⟩ := fmpzPolyRawAtCap_withDom_unpack h2
  exact cell64_sep_ne (by framecalc using h3 : (cell64 p c1 ⋆ cell64 q c2 ⋆ _) m)

theorem fmpzPolyAtCap_atCap_ne {st : PoolState} {p q : BitVec 64} {al1 al2 : Nat}
    {P Q : FmpzPoly} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P al1) d1 ⋆ WithDom (FmpzPolyAtCap st q Q al2) d2 ⋆ R) m) :
    p ≠ q := by
  have hm' : (WithDom (FmpzPolySlotCap p al1) d1 ⋆ WithDom (FmpzPolyAtCap st q Q al2) d2 ⋆ R) m :=
    withDom_mono_pred (fun _ h => fmpzPolyAtCap_to_slotCap h)
      (by framecalc using hm : (WithDom (FmpzPolyAtCap st p P al1) d1 ⋆ _) m) |>
      fun h => by framecalc using h
  exact fmpzPolySlotCap_atCap_ne hm'

theorem flintPolyCtxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m :=
  flintPolyCtx_repack (by unfold FlintPolyCtxPtrs at hm; framecalc using hm)

theorem flintPolyCtxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  obtain ⟨pool, arena, h⟩ := flintPolyCtx_unpack hm
  exact ⟨pool, arena, by unfold FlintPolyCtxPtrs; framecalc using h⟩

theorem flintPolyCtxPtrs_pack {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs; framecalc using hm

theorem flintPolyCtxPtrs_unpack {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R) m) :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm; framecalc using hm

/-! ### Capacity-Preserving Aliasing Bundle Lemmas (`FmpzPolyUnaryCap*`, `FmpzPolyBinCap*`) -/

theorem FmpzPolyUnaryCapRest.mono {st st' : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {allocA : Nat} {dA : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA m) :
    FmpzPolyUnaryCapRest st' resPtr aPtr A allocA dA m := by
  unfold FmpzPolyUnaryCapRest at hm ⊢
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact ⟨FmpzPolyAtCap.mono hExt hm.1, hm.2⟩

theorem FmpzPolyBinCapRest.mono {st st' : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzPoly} {allocA allocB : Nat} {dA dB : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hm : FmpzPolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB m) :
    FmpzPolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB m := by
  unfold FmpzPolyBinCapRest at hm ⊢
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact hm
    · simp only [h2, ↓reduceIte] at hm ⊢; exact ⟨FmpzPolyAtCap.mono hExt hm.1, hm.2⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact ⟨FmpzPolyAtCap.mono hExt hm.1, hm.2⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢; exact ⟨FmpzPolyAtCap.mono hExt hm.1, hm.2⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact sep_mono2 (fun _ ha => ⟨FmpzPolyAtCap.mono hExt ha.1, ha.2⟩)
          (fun _ hb => ⟨FmpzPolyAtCap.mono hExt hb.1, hb.2⟩) _ hm

theorem fmpzPolyUnaryCapPre_reads {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc allocA : Nat} {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m) :
    FmpzPolyReads st m aPtr A := by
  unfold FmpzPolyUnaryCapPre at hm
  by_cases h : resPtr = aPtr
  · subst h; simp only [↓reduceIte] at hm
    exact fmpzPolyAtCap_reads (withDom_elim hm)
  · simp only [h, ↓reduceIte] at hm
    exact fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm))

theorem fmpzPolyUnaryCapPre_to_res {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc allocA : Nat} {dRes dA : BitVec 64 → Prop} {m : Mem 64}
    (hm : FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
      FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA) m := by
  unfold FmpzPolyUnaryCapPre at hm; unfold FmpzPolyUnaryCapRest
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; rw [sep_emp]; exact ⟨fmpzPolyAtCap_to_slotCap hm.1, hm.2⟩
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm

theorem fmpzPolyUnaryCapPre_of_unaryPre {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryPre st resPtr aPtr A alloc dRes ⋆ R) m) :
    ∃ (allocA : Nat) (dA : BitVec 64 → Prop),
      (FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m := by
  unfold FmpzPolyUnaryPre at hm; unfold FmpzPolyUnaryCapPre
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact ⟨0, fun _ => False, hm⟩
  · simp only [h, ↓reduceIte] at hm ⊢
    have h1 : (FmpzPolyAt st aPtr A ⋆ (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R)) m := by
      framecalc using hm
    rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hA, hrest⟩
    obtain ⟨allocA, hAcap⟩ := fmpzPolyAt_to_atCap hA
    obtain ⟨dA, hAdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hAcap, hrest⟩)
    exact ⟨allocA, dA, by framecalc using hAdom⟩

theorem fmpzPolyUnaryCapRest_to_unaryRest {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {allocA : Nat} {dA : BitVec 64 → Prop} {m : Mem 64}
    (hm : FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA m) :
    FmpzPolyUnaryRest st resPtr aPtr A m := by
  unfold FmpzPolyUnaryCapRest at hm; unfold FmpzPolyUnaryRest
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact fmpzPolyAtCap_to_at hm.1

theorem fmpzPolyBinCapPre_reads {st : PoolState} {resPtr aPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    FmpzPolyReads st m aPtr A ∧ FmpzPolyReads st m bPtr B := by
  unfold FmpzPolyBinCapPre at hm
  by_cases h1 : resPtr = aPtr
  · subst h1; simp only [↓reduceIte] at hm
    by_cases h2 : resPtr = bPtr
    · subst h2; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hres⟩, hr⟩
      subst hAB
      have hrd := fmpzPolyAtCap_reads (withDom_elim (sep_iff.mpr ⟨m1, m2, hu, hd, hres, hr⟩))
      exact ⟨hrd, hrd⟩
    · simp only [h2, ↓reduceIte] at hm
      exact ⟨fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm)),
        fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm))⟩
  · simp only [h1, ↓reduceIte] at hm
    by_cases h2 : resPtr = bPtr
    · subst h2; simp only [↓reduceIte] at hm
      exact ⟨fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm)),
        fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm))⟩
    · simp only [h2, ↓reduceIte] at hm
      by_cases h3 : aPtr = bPtr
      · subst h3; simp only [↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, h12⟩, hr⟩
        subst hAB
        have hm' : (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
            (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R)) m := by
          have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, h12, hr⟩; framecalc using h0
        have hrd := fmpzPolyAtCap_reads (withDom_elim hm')
        exact ⟨hrd, hrd⟩
      · simp only [h3, ↓reduceIte] at hm
        exact ⟨fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm)),
          fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm))⟩

theorem fmpzPolyBinCapPre_to_res {st : PoolState} {resPtr aPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {m : Mem 64}
    (hm : FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
      FmpzPolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB) m := by
  unfold FmpzPolyBinCapPre at hm; unfold FmpzPolyBinCapRest
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      rw [sep_emp]; exact ⟨fmpzPolyAtCap_to_slotCap hm.2.1, hm.2.2⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact sep_mono (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩) hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact sep_mono (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩) hm
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢; exact hm.2
      · simp only [h3, ↓reduceIte] at hm ⊢; framecalc using hm

theorem fmpzPolyBinCapPre_of_binPre {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes ⋆ R) m) :
    ∃ (allocA allocB : Nat) (dA dB : BitVec 64 → Prop),
      (FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m := by
  unfold FmpzPolyBinPre at hm; unfold FmpzPolyBinCapPre
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact ⟨0, 0, fun _ => False, fun _ => False, hm⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      have hB : (FmpzPolyAt st bPtr B ⋆ (WithDom (FmpzPolyAtCap st aPtr A alloc) dRes ⋆ R)) m := by
        framecalc using hm
      rcases sep_iff.mp hB with ⟨m1, m2, hu, hd, hb, hr⟩
      obtain ⟨allocB, hBcap⟩ := fmpzPolyAt_to_atCap hb
      obtain ⟨dB, hBdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hBcap, hr⟩)
      exact ⟨0, allocB, fun _ => False, dB, by framecalc using hBdom⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      have hA : (FmpzPolyAt st aPtr A ⋆ (WithDom (FmpzPolyAtCap st bPtr B alloc) dRes ⋆ R)) m := by
        framecalc using hm
      rcases sep_iff.mp hA with ⟨m1, m2, hu, hd, ha, hr⟩
      obtain ⟨allocA, hAcap⟩ := fmpzPolyAt_to_atCap ha
      obtain ⟨dA, hAdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hAcap, hr⟩)
      exact ⟨allocA, 0, dA, fun _ => False, by framecalc using hAdom⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, h12⟩, hr⟩
        have hA : (FmpzPolyAt st aPtr A ⋆
            (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R)) m := by
          have := sep_iff.mpr ⟨m1, m2, hu, hd, h12, hr⟩; framecalc using this
        rcases sep_iff.mp hA with ⟨ma, mb, hua, hda, ha, hrb⟩
        obtain ⟨allocA, hAcap⟩ := fmpzPolyAt_to_atCap ha
        obtain ⟨dA, hAdom⟩ := withDom_intro (sep_iff.mpr ⟨ma, mb, hua, hda, hAcap, hrb⟩)
        have hpack : ((WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
            WithDom (FmpzPolyAtCap st aPtr A allocA) dA) ⋆ R) m := by framecalc using hAdom
        exact ⟨allocA, 0, dA, fun _ => False, sep_mono (fun _ hx => ⟨hAB, hx⟩) hpack⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        have hA : (FmpzPolyAt st aPtr A ⋆
            (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st bPtr B ⋆ R)) m := by
          framecalc using hm
        rcases sep_iff.mp hA with ⟨ma, mb, hua, hda, ha, hrb⟩
        obtain ⟨allocA, hAcap⟩ := fmpzPolyAt_to_atCap ha
        obtain ⟨dA, hAdom⟩ := withDom_intro (sep_iff.mpr ⟨ma, mb, hua, hda, hAcap, hrb⟩)
        have hB : (FmpzPolyAt st bPtr B ⋆ (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
            WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R)) m := by framecalc using hAdom
        rcases sep_iff.mp hB with ⟨m1, m2, hu1, hd1, hb, hr1⟩
        obtain ⟨allocB, hBcap⟩ := fmpzPolyAt_to_atCap hb
        obtain ⟨dB, hBdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu1, hd1, hBcap, hr1⟩)
        exact ⟨allocA, allocB, dA, dB, by framecalc using hBdom⟩

theorem fmpzPolyBinCapRest_to_binRest {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzPoly} {allocA allocB : Nat} {dA dB : BitVec 64 → Prop} {m : Mem 64}
    (hm : FmpzPolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB m) :
    FmpzPolyBinRest st resPtr aPtr bPtr A B m := by
  unfold FmpzPolyBinCapRest at hm; unfold FmpzPolyBinRest
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact hm
    · simp only [h2, ↓reduceIte] at hm ⊢; exact fmpzPolyAtCap_to_at hm.1
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact fmpzPolyAtCap_to_at hm.1
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢; exact fmpzPolyAtCap_to_at hm.1
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact sep_mono2 (fun _ h => fmpzPolyAtCap_to_at h.1)
          (fun _ h => fmpzPolyAtCap_to_at h.1) _ hm

/-- Extract `WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes` from `FmpzPolyUnaryCapPre`, preserving
the exact backing prefix `ws0.take A.length` whenever `resPtr = aPtr`. -/
theorem fmpzPolyUnaryCapPre_to_buf {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc allocA : Nat} {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m) :
    ∃ (n0 : Nat) (ws0 hsA : List (BitVec 64)),
      ws0.length = alloc ∧ zPolyIsNormal A ∧ hsA.length = A.length ∧
      BigIntListDenotes st hsA A ∧
      (resPtr = aPtr → n0 = A.length ∧ ws0.take n0 = hsA) ∧
      (WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes ⋆
       FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m := by
  unfold FmpzPolyUnaryCapPre at hm; unfold FmpzPolyUnaryCapRest
  by_cases h : resPtr = aPtr
  · subst h; simp only [↓reduceIte] at hm ⊢
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨hnorm, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩,
      hdom⟩, hm2⟩
    refine ⟨A.length, hs ++ tail, hs, by simp [hal], hnorm, hlen, hden,
      fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩, ?_⟩
    have hbuf : FmpzPolyBufAt resPtr A.length (hs ++ tail) m1 :=
      ⟨cPtr, by simp [hlen], by simp [hal, hlt], by simpa [List.length_append, hal] using hm1⟩
    have h12 : (WithDom (FmpzPolyBufAt resPtr A.length (hs ++ tail)) dRes ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
    framecalc using h12
  · simp only [h, ↓reduceIte] at hm
    have hRd := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm :
      (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ _) m))
    rcases hRd with ⟨_, hsA, _, hnorm, hlenA, _, _, hdenA, _, _, _, _⟩
    have hslot : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
        (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R)) m := by framecalc using hm
    rcases sep_iff.mp hslot with ⟨m1, m2, hu, hd, ⟨⟨n0, ws0, hlen0, hbuf⟩, hdom⟩, hm2⟩
    refine ⟨n0, ws0, hsA, hlen0, hnorm, hlenA, hdenA, fun heq => absurd heq h, ?_⟩
    simp only [h, ↓reduceIte]
    have h12 : (WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes ⋆
        (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
    framecalc using h12

/-- Extract `WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes` from `FmpzPolyBinPre`, preserving the
backing prefix of `a` (if `res = a`) and `b` (if `res = b`). -/
theorem fmpzPolyBinPre_to_buf {st : PoolState} {resPtr aPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes ⋆ R) m) :
    ∃ (n0 : Nat) (ws0 hsA hsB : List (BitVec 64)),
      ws0.length = alloc ∧ zPolyIsNormal A ∧ zPolyIsNormal B ∧
      hsA.length = A.length ∧ hsB.length = B.length ∧
      BigIntListDenotes st hsA A ∧ BigIntListDenotes st hsB B ∧
      (resPtr = aPtr → n0 = A.length ∧ ws0.take n0 = hsA) ∧
      (resPtr = bPtr → n0 = B.length ∧ ws0.take n0 = hsB) ∧
      (WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes ⋆
       FmpzPolyBinRest st resPtr aPtr bPtr A B ⋆ R) m := by
  have ⟨hRdA, hRdB⟩ := fmpzPolyBinPre_reads hm
  rcases hRdA with ⟨_, hsA0, _, hnormA, hlenA0, _, _, hdenA0, _, _, _, _⟩
  rcases hRdB with ⟨_, hsB0, _, hnormB, hlenB0, _, _, hdenB0, _, _, _, _⟩
  unfold FmpzPolyBinPre at hm; unfold FmpzPolyBinRest
  by_cases h1 : resPtr = aPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd,
        ⟨hAB, ⟨_, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hdom⟩, hm2⟩
      subst hAB
      refine ⟨A.length, hs ++ tail, hs, hs, by simp [hal], hnormA, hnormA, hlen, hlen, hden, hden,
        fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩,
        fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩, ?_⟩
      have hbuf : FmpzPolyBufAt resPtr A.length (hs ++ tail) m1 :=
        ⟨cPtr, by simp [hlen], by simp [hal, hlt], by simpa [List.length_append, hal] using hm1⟩
      have h12 : (WithDom (FmpzPolyBufAt resPtr A.length (hs ++ tail)) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
      framecalc using h12
    · simp only [h2, ↓reduceIte] at hm
      have h0 : (WithDom (FmpzPolyAtCap st resPtr A alloc) dRes ⋆
          (FmpzPolyAt st bPtr B ⋆ R)) m := by framecalc using hm
      rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd,
        ⟨⟨_, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hdom⟩, hm2⟩
      refine ⟨A.length, hs ++ tail, hs, hsB0, by simp [hal], hnormA, hnormB, hlen, hlenB0,
        hden, hdenB0, fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩, fun h => absurd h h2, ?_⟩
      simp only [h2, ↓reduceIte]
      have hbuf : FmpzPolyBufAt resPtr A.length (hs ++ tail) m1 :=
        ⟨cPtr, by simp [hlen], by simp [hal, hlt], by simpa [List.length_append, hal] using hm1⟩
      have h12 : (WithDom (FmpzPolyBufAt resPtr A.length (hs ++ tail)) dRes ⋆
          (FmpzPolyAt st bPtr B ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
      framecalc using h12
  · simp only [h1, ↓reduceIte] at hm
    by_cases h2 : resPtr = bPtr
    · subst h2; simp only [↓reduceIte] at hm
      have h0 : (WithDom (FmpzPolyAtCap st resPtr B alloc) dRes ⋆
          (FmpzPolyAt st aPtr A ⋆ R)) m := by framecalc using hm
      rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd,
        ⟨⟨_, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hdom⟩, hm2⟩
      refine ⟨B.length, hs ++ tail, hsA0, hs, by simp [hal], hnormA, hnormB, hlenA0, hlen,
        hdenA0, hden, fun h => absurd h h1, fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩, ?_⟩
      simp only [h1, ↓reduceIte]
      have hbuf : FmpzPolyBufAt resPtr B.length (hs ++ tail) m1 :=
        ⟨cPtr, by simp [hlen], by simp [hal, hlt], by simpa [List.length_append, hal] using hm1⟩
      have h12 : (WithDom (FmpzPolyBufAt resPtr B.length (hs ++ tail)) dRes ⋆
          (FmpzPolyAt st aPtr A ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
      framecalc using h12
    · simp only [h2, ↓reduceIte] at hm
      by_cases h3 : aPtr = bPtr
      · subst h3; simp only [↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m12, m3, hu12, hd12, ⟨hAB, h12⟩, hm3⟩
        have h0 : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
            (FmpzPolyAt st aPtr A ⋆ R)) m := by
          have := sep_iff.mpr ⟨m12, m3, hu12, hd12, h12, hm3⟩; framecalc using this
        rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, ⟨⟨n0, ws0, hlen0, hbuf⟩, hdom⟩, hm2⟩
        refine ⟨n0, ws0, hsA0, hsB0, hlen0, hnormA, hnormB, hlenA0, hlenB0, hdenA0, hdenB0,
          fun h => absurd h h1, fun h => absurd h h2, ?_⟩
        simp only [h1, ↓reduceIte]
        have hres : (WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes ⋆
            (FmpzPolyAt st aPtr A ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
        framecalc using hres
      · simp only [h3, ↓reduceIte] at hm
        have h0 : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
            ((FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B) ⋆ R)) m := by framecalc using hm
        rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, ⟨⟨n0, ws0, hlen0, hbuf⟩, hdom⟩, hm2⟩
        refine ⟨n0, ws0, hsA0, hsB0, hlen0, hnormA, hnormB, hlenA0, hlenB0, hdenA0, hdenB0,
          fun h => absurd h h1, fun h => absurd h h2, ?_⟩
        simp only [h1, h2, h3, ↓reduceIte]
        have hres : (WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes ⋆
            ((FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B) ⋆ R)) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
        framecalc using hres

/-- Load `a->coeffs[i]` cleanly inside an in-order unary loop over `res` (aliasing-safe). -/
theorem unary_load_a_coeff {st : PoolState} {resPtr aPtr cRes : BitVec 64} {A : FmpzPoly}
    {n0 allocA : Nat} {dA : BitVec 64 → Prop} {wsL hsA : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64}
    (hi : i.toNat < A.length) (hlenA : hsA.length = A.length)
    (hwsLen : A.length ≤ wsL.length)
    (hdenA : BigIntListDenotes st hsA A)
    (hAlias : resPtr = aPtr → wsL[i.toNat]'(by omega) = hsA[i.toNat]'(by omega))
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m) :
    ∃ cA hAi : BitVec 64,
      loadVal m i64 aPtr = some cA ∧
      loadVal m i64 (cA + i * 8#64) = some hAi ∧
      BigInt.Denotes st hAi (A[i.toNat]'hi) := by
  by_cases hEq : resPtr = aPtr
  · subst hEq
    refine ⟨cRes, wsL[i.toNat]'(by omega),
      loadVal_cell64 (by framecalc using hm),
      array64_load_idx (by omega) (by framecalc using hm), ?_⟩
    rw [hAlias rfl]
    exact BigIntListDenotes.getElem hdenA i.toNat (by omega) hi
  · have hm' : (FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
      framecalc using hm
    unfold FmpzPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'
    obtain ⟨cA, hs', _, _, hlen', _, _, hden', h0, _, _, hall⟩ :=
      fmpzPolyAtCap_reads (withDom_elim hm')
    refine ⟨cA, hs'[i.toNat]'(by omega), h0, ?_,
      BigIntListDenotes.getElem hden' i.toNat (by omega) hi⟩
    rw [Ext.bv64_ptr_add_mul8]
    exact hall i.toNat (by omega)

/-- Load `a->coeffs[i]` cleanly inside an in-order binary loop over `res` (all 5 aliasing modes). -/
theorem bin_load_a_coeff {st : PoolState} {resPtr aPtr bPtr cRes : BitVec 64} {A B : FmpzPoly}
    {n0 : Nat} {wsL hsA : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64}
    (hi : i.toNat < A.length) (hlenA : hsA.length = A.length)
    (hwsLen : A.length ≤ wsL.length)
    (hdenA : BigIntListDenotes st hsA A)
    (hAlias : resPtr = aPtr → wsL[i.toNat]'(by omega) = hsA[i.toNat]'(by omega))
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpzPolyBinRest st resPtr aPtr bPtr A B ⋆ R) m) :
    ∃ cA hAi : BitVec 64,
      loadVal m i64 aPtr = some cA ∧
      loadVal m i64 (cA + i * 8#64) = some hAi ∧
      BigInt.Denotes st hAi (A[i.toNat]'hi) := by
  by_cases h1 : resPtr = aPtr
  · subst h1
    refine ⟨cRes, wsL[i.toNat]'(by omega),
      loadVal_cell64 (by framecalc using hm),
      array64_load_idx (by omega) (by framecalc using hm), ?_⟩
    rw [hAlias rfl]
    exact BigIntListDenotes.getElem hdenA i.toNat (by omega) hi
  · have hA : ∃ R' : Mem 64 → Prop, (FmpzPolyAt st aPtr A ⋆ R') m := by
      have hm' : (FmpzPolyBinRest st resPtr aPtr bPtr A B ⋆
          (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
        framecalc using hm
      unfold FmpzPolyBinRest at hm'; simp only [h1, ↓reduceIte] at hm'
      by_cases h2 : resPtr = bPtr
      · simp only [h2, ↓reduceIte] at hm'; exact ⟨_, hm'⟩
      · simp only [h2, ↓reduceIte] at hm'
        by_cases h3 : aPtr = bPtr
        · subst h3; simp only [↓reduceIte] at hm'; exact ⟨_, hm'⟩
        · simp only [h3, ↓reduceIte] at hm'; exact ⟨_, by framecalc using hm'⟩
    obtain ⟨_, hA'⟩ := hA
    obtain ⟨cA, hs', _, _, hlen', _, _, hden', h0, _, _, hall⟩ := fmpzPolyAt_reads hA'
    refine ⟨cA, hs'[i.toNat]'(by omega), h0, ?_,
      BigIntListDenotes.getElem hden' i.toNat (by omega) hi⟩
    rw [Ext.bv64_ptr_add_mul8]; exact hall i.toNat (by omega)

/-- Load `b->coeffs[i]` cleanly inside an in-order binary loop over `res` (all 5 aliasing modes). -/
theorem bin_load_b_coeff {st : PoolState} {resPtr aPtr bPtr cRes : BitVec 64} {A B : FmpzPoly}
    {n0 : Nat} {wsL hsB : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64}
    (hi : i.toNat < B.length) (hlenB : hsB.length = B.length)
    (hwsLen : B.length ≤ wsL.length)
    (hdenB : BigIntListDenotes st hsB B)
    (hAB : aPtr = bPtr → A = B)
    (hAlias : resPtr = bPtr → wsL[i.toNat]'(by omega) = hsB[i.toNat]'(by omega))
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpzPolyBinRest st resPtr aPtr bPtr A B ⋆ R) m) :
    ∃ cB hBi : BitVec 64,
      loadVal m i64 bPtr = some cB ∧
      loadVal m i64 (cB + i * 8#64) = some hBi ∧
      BigInt.Denotes st hBi (B[i.toNat]'hi) := by
  by_cases h2 : resPtr = bPtr
  · subst h2
    refine ⟨cRes, wsL[i.toNat]'(by omega),
      loadVal_cell64 (by framecalc using hm),
      array64_load_idx (by omega) (by framecalc using hm), ?_⟩
    rw [hAlias rfl]
    exact BigIntListDenotes.getElem hdenB i.toNat (by omega) hi
  · have hB : ∃ R' : Mem 64 → Prop, (FmpzPolyAt st bPtr B ⋆ R') m := by
      have hm' : (FmpzPolyBinRest st resPtr aPtr bPtr A B ⋆
          (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
        framecalc using hm
      unfold FmpzPolyBinRest at hm'
      by_cases h1 : resPtr = aPtr
      · simp only [h1, ↓reduceIte] at hm'
        have hne : aPtr ≠ bPtr := h1 ▸ h2
        simp only [hne, ↓reduceIte] at hm'; exact ⟨_, hm'⟩
      · simp only [h1, h2, ↓reduceIte] at hm'
        by_cases h3 : aPtr = bPtr
        · simp only [h3, ↓reduceIte] at hm'
          have hEq := hAB h3; subst h3; subst hEq; exact ⟨_, hm'⟩
        · simp only [h3, ↓reduceIte] at hm'; exact ⟨_, by framecalc using hm'⟩
    obtain ⟨_, hB'⟩ := hB
    obtain ⟨cB, hs', _, _, hlen', _, _, hden', h0, _, _, hall⟩ := fmpzPolyAt_reads hB'
    refine ⟨cB, hs'[i.toNat]'(by omega), h0, ?_,
      BigIntListDenotes.getElem hden' i.toNat (by omega) hi⟩
    rw [Ext.bv64_ptr_add_mul8]; exact hall i.toNat (by omega)

/-! ## 2. Arena Allocator, `fit_length`, & Scalar Powering (`1`–`3`) -/

/-- `fmpz_poly_arena_alloc(arena, bytes) -> ptr`: 8-byte aligned bump alloc from `FlintArena`. -/
theorem fmpz_poly_arena_alloc_wp (Γ : Env) :
    ∀ xs m Q X, fmpzPolyArenaAllocSpec xs m Q X →
      Func.wp Γ fmpz_poly_arena_alloc.body xs m Q X := by
  rintro ⟨arena, bytes, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hm, hQ⟩
  have ⟨htop, hcap, htm, hpos, hfit⟩ := hwf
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
  dsimp only [Func.wp, fmpz_poly_arena_alloc, fmpz_poly_arena_alloc_body]
  fjoin_vars (inv := fun b m0 => m = m0 ∧ b.toNat = req)
  · rintro ⟨rfl, hbEq⟩
    wp_unfold; refine ⟨BitVec.ofNat 64 ar.cap, hldCap, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    have hremNat : (BitVec.ofNat 64 ar.cap - BitVec.ofNat 64 ar.top).toNat = ar.cap - ar.top := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htopNat, hcapNat]; exact htop),
        hcapNat, htopNat]
    fbranch hgt hle
    · exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
    · have hbLeRem : req ≤ ar.cap - ar.top := by rw [← hbEq, ← hremNat]; omega
      have hmask : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 := by decide
      have halToNat : ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = al := by
        rw [hmask, bv64_align8_toNat b (by unfold align8; omega), hbEq]; rfl
      fbranch hbad1 hok1
      · exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
      · fbranch hbad2 hok2
        · exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
        · have halLeRem : al ≤ ar.cap - ar.top := by
            rw [show (7 : BitVec 64) = 7#64 from rfl,
              show (0xFFFFFFFFFFFFFFF8 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
              halToNat, hremNat] at hok2
            exact hok2
          have htopAdd : BitVec.ofNat 64 ar.top + ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
              BitVec.ofNat 64 (ar.top + al) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, htopNat, halToNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨hstOk, hm1⟩ := arena_alloc_step (al := al) hwf halLeRem hm
          have hptrNe : ar.bufPtr + BitVec.ofNat 64 ar.top ≠ 0#64 := by
            intro h0; have := congrArg BitVec.toNat h0
            rw [BitVec.toNat_add, htopNat, Nat.mod_eq_of_lt (by omega),
              show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
          refine ⟨ar.bufPtr, hldBuf, BitVec.ofNat 64 ar.top, hldTop,
            BitVec.ofNat 64 ar.top, hldTop, hstOk, ?_⟩
          rw [show (7 : BitVec 64) = 7#64 from rfl,
            show (0xFFFFFFFFFFFFFFF8 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl, htopAdd]
          exact hQ (ar.bufPtr + BitVec.ofNat 64 ar.top) _ (Or.inr ⟨rfl, hptrNe, halLeRem,
            ArenaState.Wf.bump hwf halLeRem (by omega),
            ArenaState.Extends.bump ar al, hm1⟩)
  · fbranch h0 hnz
    · have hb0 : bytes.toNat = 0 := bv64_eq_zero_toNat h0
      wp_unfold; exact hJ 8#64 m ⟨rfl, by simp [req, hb0]⟩
    · have hbnz : bytes.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      wp_unfold; exact hJ bytes m ⟨rfl, by simp [req, hbnz]⟩

/-- `fmpz_poly_fit_length(arena, p, len) -> {0, 1}`: ensures `p->alloc ≥ len`, preserving
`ws.take n`, retiring old `coeffs` into `ar'.retired`, and conserving exact byte domain. -/
theorem fmpz_poly_fit_length_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, fmpzPolyFitLengthSpec xs m Q X →
      Func.wp Γ fmpz_poly_fit_length.body xs m Q X := by
  rintro ⟨arena, p, len, ⟨⟩⟩ m Q X ⟨ar, n, ws, dOld, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hnle, hlt, hdOld, hflat⟩ := fmpzPolyBufAt_withDom_unpack
    (by framecalc using hm : (WithDom (FmpzPolyBufAt p n ws) dOld ⋆ (FlintArenaAt arena ar ⋆ R)) m)
  have hwsNat : (BitVec.ofNat 64 ws.length).toNat = ws.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAlloc : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 ws.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldLen : loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 n) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldPtr : loadVal m i64 p = some cPtr := loadVal_cell64 (by framecalc using hflat)
  dsimp only [Func.wp, fmpz_poly_fit_length, fmpz_poly_fit_length_body]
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
      have hbytesNat : (len * 8#64).toNat = 8 * len.toNat := by
        rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hreqEq : (if (len * 8#64).toNat = 0 then 8 else (len * 8#64).toNat) = 8 * len.toNat := by
        rw [hbytesNat]; split <;> omega
      have halEq : (((if (len * 8#64).toNat = 0 then 8 else (len * 8#64).toNat) + 7) / 8) * 8 =
          8 * len.toNat := by rw [hreqEq]; omega
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, WithDom (FmpzPolyBufAt p n ws) dOld ⋆ R, hwf, by framecalc using hm, ?_⟩
      dsimp only; intro nbuf m1 hAllocRes
      fbranch hnull hnn
      · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · wp_unfold
          exact (hQ 0#64 ar ws dOld m1 (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dOld) (fun h => by omega)).2 rfl rfl rfl
            (by framecalc using hm1)
        · exact absurd hnull hne
      · rcases hAllocRes with ⟨h0, _⟩ | ⟨hnbufEq, _, halLe, hwf1, hExt1, hm1⟩
        · exact absurd h0 hnn
        rw [show (8 : BitVec 64) = 8#64 from rfl, halEq] at halLe hwf1 hExt1 hm1
        obtain ⟨wsInit, hwsInitLen, hm1Arr⟩ := region_to_array64_sep (n := len.toNat) (by omega)
          (by framecalc using hm1 : (region nbuf (8 * len.toNat) ⋆ _) m1)
        obtain ⟨cPtr', _, _, hdOld', hflat1⟩ := fmpzPolyBufAt_withDom_unpack
          (by framecalc using hm1Arr : (WithDom (FmpzPolyBufAt p n ws) dOld ⋆ _) m1)
        fwhile_vars (μ := fun i => n - i.toNat)
          (inv := fun i ml =>
            ∃ wsL : List (BitVec 64),
              i.toNat ≤ n ∧ wsL.length = len.toNat ∧
              wsL.take i.toNat = ws.take i.toNat ∧
              (FlintArenaAt arena (ar.bump (8 * len.toNat)) ⋆ array64 nbuf wsL ⋆
               cell64 p cPtr' ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
               cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr' ws ⋆ R) ml)
        · rintro ⟨wsL, hile, hwsLLen, htake, hml⟩
          have hldL : loadVal ml i64 (p + 8#64) = some (BitVec.ofNat 64 n) :=
            loadVal_cell64 (by framecalc using hml)
          wp_unfold; refine ⟨BitVec.ofNat 64 n, hldL, ?_⟩
          fbranch hilt hige
          · rw [hnNat] at hilt
            have hldP : loadVal ml i64 p = some cPtr' := loadVal_cell64 (by framecalc using hml)
            have hldCi : loadVal ml i64 (cPtr' + i * 8#64) = some (ws[i.toNat]'(by omega)) :=
              array64_load_idx (by omega) (by framecalc using hml)
            obtain ⟨hstOk, hml1⟩ := array64_store_idx (i := i) (v := ws[i.toNat]'(by omega))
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
              apply List.ext_getElem (by simp)
              intro k hk1 hk2; simp at hk1
              simp only [List.getElem_take, List.getElem_set_ne (by omega : i.toNat ≠ k)]
            rw [htk, htake]
          · rw [hnNat] at hige
            have hiEq : i.toNat = n := by omega
            rw [hiEq] at htake
            obtain ⟨hst1, hml1⟩ := store_cell64 nbuf
              (by framecalc using hml : (cell64 p cPtr' ⋆ _) ml)
            obtain ⟨hst2, hml2⟩ := store_cell64 len
              (by framecalc using hml1 :
                (cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ _) (storeMem ml i64 p nbuf))
            have hlenBv : len = BitVec.ofNat 64 wsL.length := by
              rw [hwsLLen]; exact BitVec.eq_of_toNat_eq
                (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt len.isLt])
            have hAbs := arena_absorb_array64 (by omega : 8 * ws.length ≤ 2 ^ 64)
              (by framecalc using hml2 :
                (FlintArenaAt arena (ar.bump (8 * len.toNat)) ⋆ array64 cPtr' ws ⋆ _)
                  (storeMem (storeMem ml i64 p nbuf) i64 (p + 16#64) len))
            let ar' := (ar.bump (8 * len.toNat)).retire (inRange cPtr' (8 * ws.length))
            let dNew : BitVec 64 → Prop := fun k => inRange p 24 k ∨ inRange nbuf (8 * wsL.length) k
            have hpack : (WithDom (FmpzPolyBufAt p n wsL) dNew ⋆ (FlintArenaAt arena ar' ⋆ R))
                (storeMem (storeMem ml i64 p nbuf) i64 (p + 16#64) len) :=
              fmpzPolyBufAt_withDom_pack (p := p) (cPtr := nbuf) (n := n) (ws := wsL) (D := dNew)
                (by omega) (by omega) (fun _ => Iff.rfl)
                (by rw [← hlenBv]; framecalc using hAbs)
            have hcons : ar.Conserves ar' dOld dNew := by
              intro k
              have hd1 := hdOld' k
              have hdlt : ar.Delta ar' k ↔ inRange nbuf (8 * len.toNat) k := by
                rw [hnbufEq]; simp [ar', ArenaState.Delta, ArenaState.retire, ArenaState.bump]
              dsimp only [ar', dNew, ArenaState.retire, ArenaState.bump] at hdlt ⊢
              rw [hwsLLen]
              grind
            refine ⟨hst1, hst2, ?_⟩
            exact (hQ 1#64 ar' wsL dNew _ (Or.inr rfl)
              (ArenaState.Wf.retire hwf1)
              (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _))
              hcons (fun h => by omega)).1
              rfl (by omega) (by omega) htake (by framecalc using hpack)
        · wp_unfold
          exact hJ 0#64 m1 ⟨wsInit, Nat.zero_le _, hwsInitLen, by simp, by framecalc using hflat1⟩

/-- `fmpz_poly_pow_bi(pool, base, exp) -> h`: exact binary exponentiation `zb ^ exp.toNat`. -/
theorem fmpz_poly_pow_bi_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs m Q X, fmpzPolyPowBiSpec xs m Q X → Func.wp Γ fmpz_poly_pow_bi.body xs m Q X := by
  rintro ⟨pool, base, exp, ⟨⟩⟩ m Q X ⟨st, zb, R, hwf, hdb, hm, hQ⟩
  dsimp only [Func.wp, fmpz_poly_pow_bi, fmpz_poly_pow_bi_body]
  fbranch hexp0 hexpNz
  · have h0 : exp.toNat = 0 := bv64_eq_zero_toNat hexp0
    rw [h0, polyIntPow] at hQ
    exact hQ 3#64 st m hwf (PoolState.Extends.refl st) (Or.inr (BigInt.Denotes.one st)) hm
  have hexpPos : 0 < exp.toNat := bv64_ne_zero_toNat_pos hexpNz
  fbranch hb0 hbNe0
  · have hzb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hb0
    have hp0 : polyIntPow zb exp.toNat = 0 := by
      rw [hzb0, polyIntPow_eq_pow]; cases h : exp.toNat with
      | zero => omega
      | succ k => simp [Int.pow_succ]
    rw [hp0] at hQ
    exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (Or.inr (BigInt.Denotes.zero st)) hm
  fbranch hb1 hbNe1
  · have hzb1 : zb = 1 := (BigInt.Denotes.eq_three_iff hdb).mp hb1
    have hp1 : polyIntPow zb exp.toNat = 1 := by
      rw [hzb1, polyIntPow_eq_pow]
      induction exp.toNat with
      | zero => rfl
      | succ k ih => simp [Int.pow_succ, ih]
    rw [hp1] at hQ
    exact hQ 3#64 st m hwf (PoolState.Extends.refl st) (Or.inr (BigInt.Denotes.one st)) hm
  fwhile_vars (μ := fun _ _ e => e.toNat)
    (inv := fun acc b e ml =>
      ∃ (stl : PoolState) (zacc zbl : Int),
        stl.Wf ∧ st.Extends stl ∧
        BigInt.Denotes stl acc zacc ∧ BigInt.Denotes stl b zbl ∧
        zacc * zbl ^ e.toNat = zb ^ exp.toNat ∧ (BiPool.At pool stl ⋆ R) ml)
  · rintro ⟨stl, zacc, zbl, hwfL, hExtL, hdacc, hdbL, hInv, hml⟩
    fbranch heNz he0
    · have hePos : 0 < e.toNat := bv64_ne_zero_toNat_pos heNz
      have heShr : (e >>> 1#64).toNat = e.toNat / 2 := by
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
            zacc2 * zb3 ^ (e >>> 1#64).toNat = zb ^ exp.toNat ∧ (BiPool.At pool st3 ⋆ R) m3)
        · rintro ⟨st3, zb3, hwf3, hExt3, hdacc3, hdb3, hInv3, hm3⟩
          wp_unfold
          exact hBack acc2 b3 (e >>> 1#64) m3 (by omega)
            ⟨st3, zacc2, zb3, hwf3, hExt3, hdacc3, hdb3, hInv3, hm3⟩
        · fbranch hne0 heq0
          · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, zbl, zbl, R, hwf2, hdb2, hdb2, hm2, ?_⟩
            dsimp only; intro b3 st3 m3 hwf3 hExt23 hb3Res hm3
            have hExt03 := PoolState.Extends.trans hExt2 hExt23
            fbranch hb30 hb3Ne
            · wp_unfold; exact hQ 0#64 st3 m3 hwf3 hExt03 (Or.inl rfl) hm3
            · have hb3D : BigInt.Denotes st3 b3 (zbl * zbl) := by
                rcases hb3Res with h | h
                · exact absurd h hb3Ne
                · exact h
              wp_unfold
              exact hJ b3 m3 ⟨st3, zbl * zbl, hwf3, hExt03, BigInt.Denotes.mono hExt23 hdacc2,
                hb3D, by rw [heShr]; exact hInv2, hm3⟩
          · have hdiv0 : e.toNat / 2 = 0 := by
              have := congrArg BitVec.toNat heq0
              rw [show e >>> (1 : Nat) = e >>> 1#64 from rfl, heShr] at this; exact this
            wp_unfold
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
          · wp_unfold; exact hQ 0#64 st2 m2 hwf2 hExt02 (Or.inl rfl) hm2
          · have hacc2D : BigInt.Denotes st2 acc2 (zacc * zbl) := by
              rcases hacc2Res with h | h
              · exact absurd h haccNe
              · exact h
            wp_unfold
            refine hJ acc2 m2 ⟨st2, zacc * zbl, hwf2, hExt02, hacc2D,
              BigInt.Denotes.mono hExtL2 hdbL, ?_, hm2⟩
            have hpow : (zbl * zbl) ^ (e.toNat / 2) = zbl ^ (2 * (e.toNat / 2)) := by
              rw [hsq, ← Int.pow_mul]
            rw [hpow, Int.mul_assoc, ← Int.pow_succ', show 2 * (e.toNat / 2) + 1 = e.toNat by omega]
            exact hInv
        · have hmod0 : e.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat heven; simpa [hbit] using this
          wp_unfold
          refine hJ acc ml ⟨stl, zacc, hwfL, hExtL, hdacc, hdbL, ?_, hml⟩
          have hpow : (zbl * zbl) ^ (e.toNat / 2) = zbl ^ (2 * (e.toNat / 2)) := by
            rw [hsq, ← Int.pow_mul]
          rw [hpow, show 2 * (e.toNat / 2) = e.toNat by omega]; exact hInv
    · have he0N : e.toNat = 0 := bv64_eq_zero_toNat he0
      rw [he0N, Int.pow_zero, Int.mul_one] at hInv
      wp_unfold
      exact hQ acc stl ml hwfL hExtL (Or.inr (by rw [polyIntPow_eq_pow, ← hInv]; exact hdacc)) hml
  · wp_unfold
    exact hJ 3#64 base exp m ⟨st, 1, zb, hwf, PoolState.Extends.refl st,
      BigInt.Denotes.one st, hdb, Int.one_mul _, hm⟩

/-! ## 3. Normalization, Constants, Copy, Predicates, & Content (`4`–`10`, `17`) -/

/-- `fmpz_poly_normalise(p)` preserving `alloc` and exact domain `dP`. -/
theorem fmpz_poly_normalise_cap_wp (Γ : Env) :
    ∀ xs m Q X, fmpzPolyNormaliseCapSpec xs m Q X →
      Func.wp Γ fmpz_poly_normalise.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, cs, alloc, dP, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hs, tail, hlen, hal, hlt, hden, hdP, hflat⟩ := fmpzPolyRawAtCap_withDom_unpack hm
  have hldLen : loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldPtr : loadVal m i64 p = some cPtr := loadVal_cell64 (by framecalc using hflat)
  dsimp only [Func.wp, fmpz_poly_normalise, fmpz_poly_normalise_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 cs.length, hldLen, ?_⟩
  fwhile_vars (μ := fun len => len.toNat)
    (inv := fun len ml =>
      m = ml ∧ len.toNat ≤ cs.length ∧
      ∀ i, len.toNat ≤ i → i < cs.length → cs.getD i 0 = 0)
  · rintro ⟨rfl, hle, hzeros⟩
    refine wp_join0_same (len.toNat = 0 ∨ cs.getD (len.toNat - 1) 0 ≠ 0) ?_ ?_
    · intro _ hdone; dsimp only [Blocks.get_here]
      have hnormEq : zPolyNormalise cs = cs.take len.toNat :=
        zPolyNormalise_eq_take hle hzeros hdone
      obtain ⟨hok, hm1⟩ := store_cell64 len (by framecalc using hflat :
        (cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆ _) m)
      wp_unfold; refine ⟨hok, hQ _ ?_⟩
      have hlenBv : len = BitVec.ofNat 64 (zPolyNormalise cs).length := by
        rw [hnormEq, List.length_take_of_le hle]; simp
      have hsplit : hs ++ tail = hs.take len.toNat ++ (hs.drop len.toNat ++ tail) := by
        rw [← List.append_assoc, List.take_append_drop]
      refine fmpzPolyAtCap_withDom_pack (cPtr := cPtr)
        (hs := hs.take len.toNat) (tail := hs.drop len.toNat ++ tail) (zPolyIsNormal_normalise cs)
        (by rw [hnormEq, List.length_take_of_le (by omega), List.length_take_of_le hle])
        (by simp; omega) hlt
        (by rw [hnormEq]; exact BigIntListDenotes.take len.toNat hden) hdP ?_
      rw [hlenBv] at hm1; rw [← hsplit]; framecalc using hm1
    · intro J hJ
      fbranch hgt h0
      · have hpos : 0 < len.toNat := by simpa using hgt
        have hidx : (len - 1#64).toNat = len.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ len.toNat; omega)]; rfl
        have hltArr : (len - 1#64).toNat < (hs ++ tail).length := by simp [hlen]; omega
        have hldElem : loadVal m i64 (cPtr + (len - 1#64) * 8#64) =
            some ((hs ++ tail)[(len - 1#64).toNat]'hltArr) :=
          array64_load_idx hltArr (by framecalc using hflat)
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
          refine hBack (len - 1#64) m (by omega) ⟨rfl, by omega, fun i hi1 hi2 => ?_⟩
          by_cases he : i = len.toNat - 1
          · subst he; rw [list_getD_lt (by omega)]; exact hcs0
          · exact hzeros i (by omega) hi2
        · rw [hgetHs] at hnz
          have hcsNz : cs.getD (len.toNat - 1) 0 ≠ 0 := by
            rw [list_getD_lt (by omega)]
            exact fun h0 => hnz ((BigInt.Denotes.eq_one_iff hdenLast).mpr h0)
          exact hJ (Or.inr hcsNz)
      · have hlen0 : len.toNat = 0 := by
          rw [show (0 : BitVec 64).toNat = 0 from rfl] at h0; omega
        exact hJ (Or.inl hlen0)
  · wp_unfold
    have hcsToNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hJ (BitVec.ofNat 64 cs.length) m ⟨rfl, by omega, fun i h1 h2 => by omega⟩

/-- `fmpz_poly_normalise(p)`: `Spec/Poly.lean` corollary of `fmpz_poly_normalise_cap_wp`. -/
theorem fmpz_poly_normalise_wp (Γ : Env) :
    ∀ xs m Q X, fmpzPolyNormaliseSpec xs m Q X → Func.wp Γ fmpz_poly_normalise.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, cs, R, hwf, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hraw, hr⟩
  obtain ⟨alloc, hcap⟩ := fmpzPolyRawAt_to_rawAtCap hraw
  obtain ⟨dP, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hr⟩)
  exact fmpz_poly_normalise_cap_wp Γ (p, ()) m Q X
    ⟨st, cs, alloc, dP, R, hwf, hdom, fun m' hm' =>
      hQ m' (sep_mono (fun _ h => fmpzPolyAtCap_to_at h) (withDom_elim hm'))⟩

theorem fmpz_poly_normalise_full_wp (Γ : Env) :
    ∀ xs m Q X, fmpzPolyNormaliseFullSpec xs m Q X →
      Func.wp Γ fmpz_poly_normalise.body xs m Q X :=
  Spec.impl_or (fmpz_poly_normalise_wp Γ) (fmpz_poly_normalise_cap_wp Γ)

/-- `fmpz_poly_zero(p)`: sets `p->length = 0`. -/
theorem fmpz_poly_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpzPolyZeroSpec xs m Q X → Func.wp Γ fmpz_poly_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, n, ws, _, hlt, hflat⟩ := fmpzPolySlot_unpack hm
  obtain ⟨hok, hm1⟩ := store_cell64 0#64
    (by framecalc using hflat : (cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆ _) m)
  dsimp only [Func.wp, fmpz_poly_zero, fmpz_poly_zero_body]
  wp_unfold; refine ⟨hok, hQ _ ?_⟩
  refine fmpzPolyAt_pack (cPtr := cPtr) (hs := []) (tail := ws) rfl rfl (by simpa using hlt)
    trivial ?_
  simpa [zPolyZero] using (by framecalc using hm1 :
    (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) _)

/-- `fmpz_poly_one(arena, p) -> {0, 1}`: sets `p = 1` with `WithDom`, `Conserves`, and
zero-realloc when `1 ≤ alloc`. -/
theorem fmpz_poly_one_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec) :
    ∀ xs m Q X, fmpzPolyOneSpec xs m Q X → Func.wp Γ fmpz_poly_one.body xs m Q X := by
  rintro ⟨arena, p, ⟨⟩⟩ m Q X ⟨st, ar, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨cPtr, n, ws, hnle, hlen, hlt, hdRes, hflat⟩ := fmpzPolySlotCap_withDom_unpack
    (by framecalc using hm : (WithDom (FmpzPolySlotCap p alloc) dRes ⋆ _) m)
  have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpzPolyBufAt p n ws) dRes ⋆ R) m := by
    have hb := fmpzPolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (n := n) (ws := ws) (D := dRes)
      (by omega) (by omega) (by simpa [hlen] using hdRes) (by simpa [hlen] using hflat)
    framecalc using hb
  dsimp only [Func.wp, fmpz_poly_one, fmpz_poly_one_body]
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n, ws, dRes, R, harWf, hbuf, ?_⟩
  dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRealloc
  constructor
  · intro hrc1 hgeOld hge1 _ hm1
    subst hrc1
    fbranch h0 hnz
    · exact absurd h0 (by decide)
    · obtain ⟨cPtr1, _, hlt1, hdNew, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
        (by framecalc using hm1 : (WithDom (FmpzPolyBufAt p n ws1) dNew ⋆ _) m1)
      have hldPtr : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (by framecalc using hflat1)
      have hwsPos : 0 < ws1.length := by change 1 ≤ ws1.length at hge1; omega
      obtain ⟨hst1, hm2⟩ := array64_store_idx (i := 0#64) (v := 3#64) hwsPos
        (by framecalc using hflat1 : (array64 cPtr1 ws1 ⋆ _) m1)
      obtain ⟨hst2, hm3⟩ := store_cell64 1#64
        (by framecalc using hm2 :
          (cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆ _) (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64))
      have hnoR : 1 ≤ alloc → ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc := fun h => by
        obtain ⟨ha, hd, hw⟩ := hNoRealloc (by change 1 ≤ ws.length; omega)
        exact ⟨ha, hd, by rw [hw, hlen]⟩
      refine ⟨cPtr1, hldPtr, hst1, hst2, ?_⟩
      dsimp only [Arg.val, lift2]
      have hsetSplit : ws1.set 0 3#64 = [3#64] ++ ws1.drop 1 := by
        cases ws1 with
        | nil => simp at hwsPos
        | cons _ tl => simp
      have hnorm1 : zPolyIsNormal zPolyOne := by simp [zPolyIsNormal, zPolyOne, zPolyNormalise]
      have hpack : (WithDom (FmpzPolyAtCap st p zPolyOne ws1.length) dNew ⋆
          (FlintArenaAt arena ar1 ⋆ R))
          (storeMem (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 8#64) 1#64) :=
        fmpzPolyAtCap_withDom_pack (cPtr := cPtr1) (hs := [3#64]) (tail := ws1.drop 1)
          hnorm1 rfl (by simp; omega) hlt1 ⟨BigInt.Denotes.one st, trivial⟩ hdNew
          (by rw [← hsetSplit]; simpa [zPolyOne] using (by framecalc using hm3 :
            (cell64 p cPtr1 ⋆ cell64 (p + 8#64) 1#64 ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
             array64 cPtr1 (ws1.set 0 3#64) ⋆ (FlintArenaAt arena ar1 ⋆ R))
              (storeMem (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 8#64) 1#64)))
      exact (hQ 1#64 ar1 ws1.length dNew _ (Or.inr rfl) har1 hExt1 hCons1 hnoR).1 rfl
        (by framecalc using hpack)
  · intro hrc0 h1 h2 hm1
    subst hrc0; subst ar1; subst dNew
    fbranch h0 hnz
    · exact (hQ 0#64 ar alloc dRes m1 (Or.inl rfl) harWf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
        (by
          have hsp := withDom_mono_pred (fun _ h => fmpzPolyBufAt_to_slotCap h)
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt p n ws) dRes ⋆ _) m1)
          rw [hlen] at hsp; framecalc using hsp)
    · exact absurd rfl hnz

/-- `fmpz_poly_set_si(ctx, p, v) -> {0, 1}`: sets `p = v` with `WithDom` and `Conserves`. -/
theorem fmpz_poly_set_si_wp (Γ : Env)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec) :
    ∀ xs m Q X, fmpzPolySetSiSpec xs m Q X → Func.wp Γ fmpz_poly_set_si.body xs m Q X := by
  rintro ⟨ctx, p, v, ⟨⟩⟩ m Q X ⟨st, ar, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  dsimp only [Func.wp, fmpz_poly_set_si, fmpz_poly_set_si_body]
  fbranch hv0 hvnz
  · subst hv0
    obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
      (by framecalc using hm : (WithDom (FmpzPolySlotCap p alloc) dRes ⋆ _) m)
    wp_unfold; refine ⟨hst, ?_⟩
    exact (hQ 1#64 st ar alloc dRes _ (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl (by simpa [zPolyConst] using (by framecalc using hm1 :
        (FlintPolyCtxAt ctx st ar ⋆ WithDom (FmpzPolyAtCap st p [] alloc) dRes ⋆ R) _))
  · have hvIntNz : v.toInt ≠ 0 := fun h => hvnz (BitVec.eq_of_toInt_eq h)
    obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
      (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
    have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hctx)
    refine ⟨pool, hldPool, ?_⟩
    refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
      WithDom (FmpzPolySlotCap p alloc) dRes ⋆ R, hwf, by framecalc using hctx, ?_⟩
    dsimp only; intro h st1 m1 hwf1 hExt1 hhRes hm1
    fbranch hh0 hhnz
    · have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st1) (ar := ar)
        (by framecalc using hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
           FlintArenaAt arena ar ⋆ (WithDom (FmpzPolySlotCap p alloc) dRes ⋆ R)) m1)
      exact (hQ 0#64 st1 ar alloc dRes m1 (Or.inl rfl) hwf1 hExt1 harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (by framecalc using hctx1)
    · have hhDen : BigInt.Denotes st1 h v.toInt := by
        rcases hhRes with h0 | hd
        · exact absurd h0 hhnz
        · exact hd
      have hldAr : loadVal m1 i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (by framecalc using hm1)
      obtain ⟨cPtr, n, ws, hnle, hlen, hlt, hdRes, hflat⟩ := fmpzPolySlotCap_withDom_unpack
        (by framecalc using hm1 : (WithDom (FmpzPolySlotCap p alloc) dRes ⋆ _) m1)
      have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpzPolyBufAt p n ws) dRes ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆ R)) m1 := by
        have hb := fmpzPolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (n := n) (ws := ws)
          (D := dRes) (by omega) (by omega) (by simpa [hlen] using hdRes)
          (by simpa [hlen] using hflat)
        framecalc using hb
      refine ⟨arena, hldAr, ?_⟩
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, n, ws, dRes,
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆ R, harWf, hbuf, ?_⟩
      dsimp only; intro rc ar1 ws1 dNew m2 hrc har1 hExtAr hCons hNoRe
      constructor
      · intro hrc1 _ hge1 _ hm2
        subst hrc1
        fbranch hrc0 hrcNz
        · exact absurd hrc0 (by decide)
        · obtain ⟨cPtr1, _, hlt1, hdNew, hflat2⟩ := fmpzPolyBufAt_withDom_unpack
            (by framecalc using hm2 : (WithDom (FmpzPolyBufAt p n ws1) dNew ⋆ _) m2)
          have hldPtr : loadVal m2 i64 p = some cPtr1 := loadVal_cell64 (by framecalc using hflat2)
          have hwsPos : 0 < ws1.length := by change 1 ≤ ws1.length at hge1; omega
          obtain ⟨hst1, hm3⟩ := array64_store_idx (i := 0#64) (v := h) hwsPos
            (by framecalc using hflat2 : (array64 cPtr1 ws1 ⋆ _) m2)
          obtain ⟨hst2, hm4⟩ := store_cell64 1#64
            (by framecalc using hm3 :
              (cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆ _) (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h))
          have hnoR : (if v = 0#64 then 0 else 1) ≤ alloc →
              ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc := fun hle => by
            simp only [hvnz, ↓reduceIte] at hle
            obtain ⟨ha, hd, hw⟩ := hNoRe (by change 1 ≤ ws.length; omega)
            exact ⟨ha, hd, by rw [hw, hlen]⟩
          have hsetSplit : ws1.set 0 h = [h] ++ ws1.drop 1 := by
            cases ws1 with | nil => simp at hwsPos | cons _ tl => simp
          have hconst : zPolyConst v.toInt = [v.toInt] := by simp [zPolyConst, hvIntNz]
          have hnorm : zPolyIsNormal (zPolyConst v.toInt) := by
            rw [hconst]; simp [zPolyIsNormal, zPolyNormalise, hvIntNz]
          have hpack : (WithDom (FmpzPolyAtCap st1 p (zPolyConst v.toInt) ws1.length) dNew ⋆
              (FlintPolyCtxAt ctx st1 ar1 ⋆ R))
              (storeMem (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h) i64 (p + 8#64) 1#64) := by
            have hctx' := flintPolyCtx_repack (ctxPtr := ctx) (st := st1) (ar := ar1)
              (by framecalc using hm4 :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
                 FlintArenaAt arena ar1 ⋆ _)
                  (storeMem (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h) i64 (p + 8#64) 1#64))
            refine fmpzPolyAtCap_withDom_pack (cPtr := cPtr1) (hs := [h]) (tail := ws1.drop 1)
              hnorm (by rw [hconst]; rfl) (by simp; omega) hlt1
              (by rw [hconst]; exact ⟨hhDen, trivial⟩) hdNew ?_
            rw [hconst, ← hsetSplit]; simpa using (by framecalc using hctx' :
              (cell64 p cPtr1 ⋆ cell64 (p + 8#64) 1#64 ⋆
               cell64 (p + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
               array64 cPtr1 (ws1.set 0 h) ⋆ (FlintPolyCtxAt ctx st1 ar1 ⋆ R))
                (storeMem (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h) i64 (p + 8#64) 1#64))
          refine ⟨cPtr1, hldPtr, hst1, hst2, ?_⟩
          dsimp only [Arg.val, lift2]
          exact (hQ 1#64 st1 ar1 ws1.length dNew _ (Or.inr rfl) hwf1 hExt1 har1 hExtAr hCons
            hnoR).1 rfl (by framecalc using hpack)
      · intro hrc0 h1 h2 hm2
        subst hrc0; subst ar1; subst dNew
        fbranch hrc0' hrcNz
        · have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
            (by framecalc using hm2 : (WithDom (FmpzPolyBufAt p n ws) dRes ⋆ _) m2)
          rw [hlen] at hsp
          have hctx2 := flintPolyCtx_repack (ctxPtr := ctx) (st := st1) (ar := ar)
            (by framecalc using hsp :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
               FlintArenaAt arena ar ⋆ (WithDom (FmpzPolySlotCap p alloc) dRes ⋆ R)) m2)
          exact (hQ 0#64 st1 ar alloc dRes m2 (Or.inl rfl) hwf1 hExt1 harWf
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
            (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (by framecalc using hctx2)
        · exact absurd rfl hrcNz

/-- `fmpz_poly_set(arena, res, a) -> {0, 1}` preserving `a`'s capacity & domain. -/
theorem fmpz_poly_set_cap_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec) :
    ∀ xs m Q X, fmpzPolySetCapSpec xs m Q X → Func.wp Γ fmpz_poly_set.body xs m Q X := by
  rintro ⟨arena, res, a, ⟨⟩⟩ m Q X ⟨st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, hQ⟩
  dsimp only [Func.wp, fmpz_poly_set, fmpz_poly_set_body]
  fbranch heq hne
  · subst heq
    have hpost : (FlintArenaAt arena ar ⋆
        FmpzPolyUnaryCapPost st res res A A alloc allocA dRes dA ⋆ R) m := by
      unfold FmpzPolyUnaryCapPre at hm; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest
      simp only [↓reduceIte] at hm ⊢; framecalc using hm
    wp_unfold
    exact (hQ 1#64 ar alloc dRes m (Or.inr rfl) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl hpost
  · unfold FmpzPolyUnaryCapPre at hm; simp only [hne, ↓reduceIte] at hm
    have hRdA0 := fmpzPolyAtCap_reads (withDom_elim
      (by framecalc using hm : (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ _) m))
    rcases hRdA0 with ⟨_, _, _, hnormA, _, hAle0, hltA0, _, _, hldLA, _, _⟩
    have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨BitVec.ofNat 64 A.length, hldLA, ?_⟩
    fbranch hlen0 hlenNz
    · have hA0 : A = [] := by
        have := congrArg BitVec.toNat hlen0; rw [hANat] at this
        exact List.eq_nil_of_length_eq_zero this
      obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
        (by framecalc using hm : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
      refine ⟨hst, ?_⟩
      have hpost : (FlintArenaAt arena ar ⋆
          FmpzPolyUnaryCapPost st res a A A alloc allocA dRes dA ⋆ R)
          (storeMem m i64 (res + 8#64) 0#64) := by
        unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest
        simp only [hne, ↓reduceIte]; rw [hA0] at hm1 ⊢; framecalc using hm1
      exact (hQ 1#64 ar alloc dRes _ (Or.inr rfl) harWf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl hpost
    · obtain ⟨cR, nR, wsR, hnRle, hlenR, hltR, hdRes, hflatR⟩ := fmpzPolySlotCap_withDom_unpack
        (by framecalc using hm : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
      have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpzPolyBufAt res nR wsR) dRes ⋆
          (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ R)) m := by
        have hb := fmpzPolyBufAt_withDom_pack (p := res) (cPtr := cR) (n := nR) (ws := wsR)
          (D := dRes) (by omega) (by omega) (by simpa [hlenR] using hdRes)
          (by simpa [hlenR] using hflatR)
        framecalc using hb
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, nR, wsR, dRes, WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ R, harWf, hbuf, ?_⟩
      dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRe
      constructor
      · intro hrc1 _ hgeA _ hm1
        subst hrc1
        fbranch hrc0 hrcNz
        · exact absurd hrc0 (by decide)
        · rw [hANat] at hgeA
          obtain ⟨cR1, _, hlt1, hdNew, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res nR ws1) dNew ⋆ _) m1)
          fwhile_vars (μ := fun i => A.length - i.toNat)
            (inv := fun i ml =>
              ∃ wsL : List (BitVec 64),
                i.toNat ≤ A.length ∧ wsL.length = ws1.length ∧
                BigIntListDenotes st (wsL.take i.toNat) (A.take i.toNat) ∧
                (FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆
                 cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
                 WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ R) ml)
          · rintro ⟨wsL, hile, hwsLLen, hdenL, hml⟩
            fbranch hilt hige
            · rw [hANat] at hilt
              have hRdA := fmpzPolyAtCap_reads (withDom_elim
                (by framecalc using hml : (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ _) ml))
              rcases hRdA with ⟨cA', hsA', _, _, hlenA', _, _, hdenA', hldCA, _, _, hallA⟩
              have hldAi : loadVal ml i64 (cA' + i * 8#64) = some (hsA'[i.toNat]'(by omega)) := by
                rw [Ext.bv64_ptr_add_mul8]; exact hallA i.toNat (by omega)
              have hldCR : loadVal ml i64 res = some cR1 := loadVal_cell64 (by framecalc using hml)
              obtain ⟨hstOk, hml1⟩ := array64_store_idx (i := i) (v := hsA'[i.toNat]'(by omega))
                (by omega) (by framecalc using hml : (array64 cR1 wsL ⋆ _) ml)
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨cR1, hldCR, cA', hldCA, hsA'[i.toNat]'(by omega), hldAi, hstOk, ?_⟩
              dsimp only [Arg.val, lift2]
              refine hBack (i + 1#64) _ (by omega) ⟨wsL.set i.toNat (hsA'[i.toNat]'(by omega)),
                by omega, by simp [hwsLLen], ?_, by framecalc using hml1⟩
              rw [hi1, List.take_succ_eq_append_getElem (by simp [hwsLLen]; omega),
                List.take_succ_eq_append_getElem hilt, List.getElem_set_self]
              have htk : (wsL.set i.toNat (hsA'[i.toNat]'(by omega))).take i.toNat =
                  wsL.take i.toNat := by
                apply List.ext_getElem (by simp)
                intro k hk1 hk2; simp at hk1
                simp only [List.getElem_take, List.getElem_set_ne (by omega : i.toNat ≠ k)]
              rw [htk]
              exact BigIntListDenotes.append hdenL
                ⟨BigIntListDenotes.getElem hdenA' i.toNat (by omega) hilt, trivial⟩
            · rw [hANat] at hige
              have hiEq : i.toNat = A.length := by omega
              rw [hiEq, List.take_of_length_le (Nat.le_refl _)] at hdenL
              obtain ⟨hstOk, hml1⟩ := store_cell64 (BitVec.ofNat 64 A.length)
                (by framecalc using hml : (cell64 (res + 8#64) (BitVec.ofNat 64 nR) ⋆ _) ml)
              have hsplit : wsL = wsL.take A.length ++ wsL.drop A.length :=
                (List.take_append_drop A.length wsL).symm
              have hpack : (WithDom (FmpzPolyAtCap st res A ws1.length) dNew ⋆
                  (FlintArenaAt arena ar1 ⋆ WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ R))
                  (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 A.length)) :=
                fmpzPolyAtCap_withDom_pack (cPtr := cR1) (hs := wsL.take A.length)
                  (tail := wsL.drop A.length) hnormA (by simp [hwsLLen]; omega)
                  (by simp [hwsLLen]; omega) hlt1 hdenL hdNew
                  (by rw [← hsplit]; framecalc using hml1)
              have hpost : (FlintArenaAt arena ar1 ⋆
                  FmpzPolyUnaryCapPost st res a A A ws1.length allocA dNew dA ⋆ R)
                  (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 A.length)) := by
                unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest
                simp only [hne, ↓reduceIte]; framecalc using hpack
              have hnoR : A.length ≤ alloc → ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc :=
                fun h => by
                  obtain ⟨ha, hd, hw⟩ := hNoRe (by rw [hANat, hlenR]; exact h)
                  exact ⟨ha, hd, by rw [hw, hlenR]⟩
              refine ⟨hstOk, ?_⟩
              exact (hQ 1#64 ar1 ws1.length dNew _ (Or.inr rfl) har1 hExt1 hCons1 hnoR).1 rfl
                hpost
          · wp_unfold
            exact hJ 0#64 m1 ⟨ws1, Nat.zero_le _, rfl, by simp [BigIntListDenotes],
              by framecalc using hflat1⟩
      · intro hrc0 h1 h2 hm1
        subst hrc0; subst ar1; subst dNew
        fbranch hrc0' hrcNz
        · have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res nR wsR) dRes ⋆ _) m1)
          rw [hlenR] at hsp
          have hfail : (FlintArenaAt arena ar ⋆
              FmpzPolyUnaryCapFail st res a A alloc allocA dRes dA ⋆ R) m1 := by
            unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest
            simp only [hne, ↓reduceIte]; framecalc using hsp
          exact (hQ 0#64 ar alloc dRes m1 (Or.inl rfl) harWf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hfail
        · exact absurd rfl hrcNz

/-- `fmpz_poly_set(arena, res, a)`: `Spec/Poly.lean` corollary of `fmpz_poly_set_cap_wp`. -/
theorem fmpz_poly_set_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec) :
    ∀ xs m Q X, fmpzPolySetSpec xs m Q X → Func.wp Γ fmpz_poly_set.body xs m Q X := by
  rintro ⟨arena, res, a, ⟨⟩⟩ m Q X ⟨st, ar, A, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨allocA, dA, hcap⟩ := fmpzPolyUnaryCapPre_of_unaryPre
    (by framecalc using hm : (FmpzPolyUnaryPre st res a A alloc dRes ⋆ _) m)
  refine fmpz_poly_set_cap_wp Γ hFit (arena, res, a, ()) m Q X
    ⟨st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, by framecalc using hcap, ?_⟩
  intro rc ar' alloc' dRes' m' hrc har' hExt hCons hNoRe
  constructor
  · intro h1 hm'
    have h1' : (FmpzPolyUnaryCapRest st res a A allocA dA ⋆
        (FlintArenaAt arena ar' ⋆ WithDom (FmpzPolyAtCap st res A alloc') dRes' ⋆ R)) m' := by
      unfold FmpzPolyUnaryCapPost at hm'; framecalc using hm'
    have h2' := sep_mono (P' := FmpzPolyUnaryRest st res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest) h1'
    exact (hQ rc ar' alloc' dRes' m' hrc har' hExt hCons hNoRe).1 h1
      (by unfold FmpzPolyUnaryPost; framecalc using h2')
  · intro h0 hm'
    have h1' : (FmpzPolyUnaryCapRest st res a A allocA dA ⋆
        (FlintArenaAt arena ar' ⋆ WithDom (FmpzPolySlotCap res alloc') dRes' ⋆ R)) m' := by
      unfold FmpzPolyUnaryCapFail at hm'; framecalc using hm'
    have h2' := sep_mono (P' := FmpzPolyUnaryRest st res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest) h1'
    exact (hQ rc ar' alloc' dRes' m' hrc har' hExt hCons hNoRe).2 h0
      (by unfold FmpzPolyUnaryFail; framecalc using h2')

theorem fmpz_poly_set_full_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec) :
    ∀ xs m Q X, fmpzPolySetFullSpec xs m Q X → Func.wp Γ fmpz_poly_set.body xs m Q X :=
  Spec.impl_or (fmpz_poly_set_wp Γ hFit) (fmpz_poly_set_cap_wp Γ hFit)

/-- `fmpz_poly_is_zero(p) -> 1` iff `P = []`. -/
theorem fmpz_poly_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpzPolyIsZeroSpec xs m Q X → Func.wp Γ fmpz_poly_is_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, P, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hs, tail, _, hlen, hlt, _, hflat⟩ := fmpzPolyAt_unpack hm
  have hldLen : loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have htoNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_is_zero, fmpz_poly_is_zero_body]
  refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
  intro J hJ
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fbranch h0 hnz
  · have hP0 : P = [] := by
      have := congrArg BitVec.toNat h0; rw [htoNat] at this
      exact List.eq_nil_of_length_eq_zero this
    exact hJ _ _ (by simpa [hP0] using hQ)
  · have hPne : P ≠ [] := fun h => hnz (by rw [h]; rfl)
    exact hJ _ _ (by simpa [hPne] using hQ)

/-- `fmpz_poly_equal(pool, a, b) -> 1` iff `A = B`. -/
theorem fmpz_poly_equal_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, fmpzPolyEqualSpec xs m Q X → Func.wp Γ fmpz_poly_equal.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwf, hm, hQ⟩
  obtain ⟨cA, hA, tA, _, hlA, hltA, hdA, hfA⟩ := fmpzPolyAt_unpack
    (by framecalc using hm : (FmpzPolyAt st a A ⋆ (BiPool.At pool st ⋆ FmpzPolyAt st b B ⋆ R)) m)
  obtain ⟨cB, hB, tB, _, hlB, hltB, hdB, hfAB⟩ := fmpzPolyAt_unpack
    (by framecalc using hfA : (FmpzPolyAt st b B ⋆ _) m)
  have hldLA : loadVal m i64 (a + 8#64) = some (BitVec.ofNat 64 A.length) :=
    loadVal_cell64 (by framecalc using hfAB)
  have hldLB : loadVal m i64 (b + 8#64) = some (BitVec.ofNat 64 B.length) :=
    loadVal_cell64 (by framecalc using hfAB)
  have hldCA : loadVal m i64 a = some cA := loadVal_cell64 (by framecalc using hfAB)
  have hldCB : loadVal m i64 b = some cB := loadVal_cell64 (by framecalc using hfAB)
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_equal, fmpz_poly_equal_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA, BitVec.ofNat 64 B.length, hldLB, ?_⟩
  fbranch hneLen heqLen
  · have hABne : A ≠ B := fun h => hneLen (by rw [h])
    simpa [hABne] using hQ
  · have hlenEq : A.length = B.length := by
      have := congrArg BitVec.toNat heqLen; rwa [hANat, hBNat] at this
    fwhile_vars (μ := fun i => A.length - i.toNat)
      (inv := fun i ml => m = ml ∧ i.toNat ≤ A.length ∧
        ∀ k, k < i.toNat → ∀ (h1 : k < A.length) (h2 : k < B.length), A[k]'h1 = B[k]'h2)
    · rintro ⟨rfl, hile, hprev⟩
      wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA, ?_⟩
      fbranch hilt hige
      · rw [hANat] at hilt
        have hltArrA : i.toNat < (hA ++ tA).length := by simp [hlA]; omega
        have hltArrB : i.toNat < (hB ++ tB).length := by simp [hlB]; omega
        have hldAi : loadVal m i64 (cA + i * 8#64) = some ((hA ++ tA)[i.toNat]'hltArrA) :=
          array64_load_idx hltArrA (by framecalc using hfAB)
        have hldBi : loadVal m i64 (cB + i * 8#64) = some ((hB ++ tB)[i.toNat]'hltArrB) :=
          array64_load_idx hltArrB (by framecalc using hfAB)
        have hAiEq : (hA ++ tA)[i.toNat]'hltArrA = hA[i.toNat]'(by omega) :=
          List.getElem_append_left (by omega)
        have hBiEq : (hB ++ tB)[i.toNat]'hltArrB = hB[i.toNat]'(by omega) :=
          List.getElem_append_left (by omega)
        refine ⟨cA, hldCA, (hA ++ tA)[i.toNat]'hltArrA, hldAi,
          cB, hldCB, (hB ++ tB)[i.toNat]'hltArrB, hldBi, ?_⟩
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st, A[i.toNat]'hilt, B[i.toNat]'(by omega),
          FmpzPolyAt st a A ⋆ FmpzPolyAt st b B ⋆ R, hwf,
          hAiEq ▸ BigIntListDenotes.getElem hdA i.toNat (by omega) hilt,
          hBiEq ▸ BigIntListDenotes.getElem hdB i.toNat (by omega) (by omega),
          by framecalc using hm, ?_⟩
        fbranch hcmpNe hcmp0
        · have hne : A[i.toNat]'hilt ≠ B[i.toNat]'(by omega) := fun h =>
            hcmpNe ((cmpInt64_eq_zero_iff_kit _ _).mpr h)
          have hABne : A ≠ B := fun h => hne (by subst h; rfl)
          simpa [hABne] using hQ
        · have heqi : A[i.toNat]'hilt = B[i.toNat]'(by omega) :=
            (cmpInt64_eq_zero_iff_kit _ _).mp hcmp0
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine hBack (i + 1#64) m (by omega) ⟨rfl, by omega, fun k hk h1 h2 => ?_⟩
          by_cases hki : k = i.toNat
          · subst hki; exact heqi
          · exact hprev k (by omega) h1 h2
      · rw [hANat] at hige
        have hABeq : A = B := List.ext_getElem hlenEq fun k h1 h2 => hprev k (by omega) h1 h2
        simpa [hABeq] using hQ
    · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- `fmpz_poly_content(pool, p) -> h` preserving exact backing capacity `alloc` and domain `dP`. -/
theorem fmpz_poly_content_cap_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hGcdOom : Γ.Has "bi_gcd" biGcdOomSpec) :
    ∀ xs m Q X, fmpzPolyContentCapSpec xs m Q X → Func.wp Γ fmpz_poly_content.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, alloc, dP, R, hwf, hm, hQ⟩
  have hRd0 := fmpzPolyAtCap_reads (withDom_elim
    (by framecalc using hm : (WithDom (FmpzPolyAtCap st p P alloc) dP ⋆ _) m))
  rcases hRd0 with ⟨_, _, _, _, _, hPle, hlt0, _, _, _, _, _⟩
  have hPNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfold_step : ∀ (k : Nat) (hk : k < P.length),
      (P.take (k + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 =
        Nat.gcd ((P.take k).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0)
          (P[k]'hk).natAbs := by
    intro k hk; rw [List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl
  have hfold_one : ∀ (xs : List Int),
      xs.foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 1 = 1 := by
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.foldl_cons, Nat.gcd_one_left, ih]
  dsimp only [Func.wp, fmpz_poly_content, fmpz_poly_content_body]
  fwhile_vars (μ := fun _ i => P.length - i.toNat)
    (inv := fun g i ml =>
      ∃ (stl : PoolState),
        stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ P.length ∧
        BigInt.Denotes stl g
          (((P.take i.toNat).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 : Nat) : Int) ∧
        (BiPool.At pool stl ⋆ WithDom (FmpzPolyAtCap stl p P alloc) dP ⋆ R) ml)
  · rintro ⟨stl, hwfL, hExtL, hile, hdg, hml⟩
    have hRdL := fmpzPolyAtCap_reads (withDom_elim
      (by framecalc using hml : (WithDom (FmpzPolyAtCap stl p P alloc) dP ⋆ _) ml))
    rcases hRdL with ⟨cPtr', hs', _, _, hlen', _, _, hden', hldPtr, hldLen, _, hall⟩
    wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
    fbranch hilt hige
    · rw [hPNat] at hilt
      have hldCi : loadVal ml i64 (cPtr' + i * 8#64) = some (hs'[i.toNat]'(by omega)) := by
        rw [Ext.bv64_ptr_add_mul8]; exact hall i.toNat (by omega)
      have hdci : BigInt.Denotes stl (hs'[i.toNat]'(by omega)) (P[i.toNat]'hilt) :=
        BigIntListDenotes.getElem hden' i.toNat (by omega) hilt
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨cPtr', hldPtr, hs'[i.toNat]'(by omega), hldCi, ?_⟩
      fjoin_vars (inv := fun gNext mNext =>
        ∃ (stN : PoolState),
          stN.Wf ∧ st.Extends stN ∧
          BigInt.Denotes stN gNext
            (((P.take (i.toNat + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 : Nat) :
              Int) ∧
          (BiPool.At pool stN ⋆ WithDom (FmpzPolyAtCap stN p P alloc) dP ⋆ R) mNext)
      · rintro ⟨stN, hwfN, hExtN, hdgN, hmN⟩
        wp_unfold
        exact hBack gNext (i + 1#64) mNext (by omega)
          ⟨stN, hwfN, hExtN, by omega, by rw [hi1]; exact hdgN, hmN⟩
      · fbranch hciNe hci0
        · fjoin_vars (inv := fun g2 m2 =>
            ∃ (st2 : PoolState),
              st2.Wf ∧ st.Extends st2 ∧
              (g2 = 0#64 ∨ BigInt.Denotes st2 g2
                (((P.take (i.toNat + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 :
                  Nat) : Int)) ∧
              (BiPool.At pool st2 ⋆ WithDom (FmpzPolyAtCap st2 p P alloc) dP ⋆ R) m2)
          · rintro ⟨st2, hwf2, hExt2, hdg2, hm2⟩
            fbranch hg0 hgNe
            · exact hQ 0#64 st2 m2 hwf2 hExt2 (Or.inl rfl) hm2
            · have hdg2' : BigInt.Denotes st2 g2
                  (((P.take (i.toNat + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 :
                    Nat) : Int) := by
                rcases hdg2 with h | h
                · exact absurd h hgNe
                · exact h
              fbranch hg1 hgNe1
              · have hcur1 :
                    (P.take (i.toNat + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 =
                    1 := by
                  have := (BigInt.Denotes.eq_three_iff hdg2').mp hg1; omega
                have htot1 : zPolyContent P = 1 := by
                  unfold zPolyContent
                  rw [← List.take_append_drop (i.toNat + 1) P, List.foldl_append, hcur1]
                  exact hfold_one (P.drop (i.toNat + 1))
                exact hQ 3#64 st2 m2 hwf2 hExt2
                  (Or.inr (by rw [htot1]; exact BigInt.Denotes.one st2)) hm2
              · exact hJ g2 m2 ⟨st2, hwf2, hExt2, hdg2', hm2⟩
          · fbranch hgZero hgNz
            · have hprev0 :
                  (P.take i.toNat).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 = 0 := by
                have := (BigInt.Denotes.eq_one_iff hdg).mp hgZero; omega
              have hstepEq :
                  (P.take (i.toNat + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 =
                  (P[i.toNat]'hilt).natAbs := by
                rw [hfold_step i.toNat hilt, hprev0, Nat.gcd_zero_left]
              refine wp_join_group (ts := [i64]) (fun g2 m2 => J g2 m2) (fun _ _ _ h => h) ?_
              intro J2 hJ2
              refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨stl, P[i.toNat]'hilt, WithDom (FmpzPolyAtCap stl p P alloc) dP ⋆ R,
                hwfL, hdci, by framecalc using hml, ?_⟩
              fbranch hnegC hnnC
              · have hltC : P[i.toNat]'hilt < 0 := by
                  by_cases h : P[i.toNat]'hilt < 0
                  · exact h
                  · simp [h] at hnegC
                refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, P[i.toNat]'hilt, WithDom (FmpzPolyAtCap stl p P alloc) dP ⋆ R,
                  hwfL, hdci, by framecalc using hml, ?_⟩
                dsimp only; intro g2 st2 m2 hwf2 hExtL2 hg2Res hm2; wp_unfold
                have heqAbs :
                    (((P.take (i.toNat + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 :
                      Nat) : Int) = -(P[i.toNat]'hilt) := by rw [hstepEq]; omega
                rw [← heqAbs] at hg2Res
                have hm2' := withDom_mono_pred (fun _ h => FmpzPolyAtCap.mono hExtL2 h)
                  (by framecalc using hm2 : (WithDom (FmpzPolyAtCap stl p P alloc) dP ⋆ _) m2)
                exact hJ2 (g2, ()) m2 (hJ g2 m2 ⟨st2, hwf2, PoolState.Extends.trans hExtL hExtL2,
                  hg2Res, by framecalc using hm2'⟩)
              · have hnn : ¬ P[i.toNat]'hilt < 0 := fun h => by simp [h] at hnnC
                have heqAbs :
                    (((P.take (i.toNat + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 :
                      Nat) : Int) = P[i.toNat]'hilt := by rw [hstepEq]; omega
                exact hJ2 (_, ()) ml
                  (hJ _ ml ⟨stl, hwfL, hExtL, Or.inr (by rw [heqAbs]; exact hdci), hml⟩)
            · refine wp_call_spec hGcdOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stl,
                (((P.take i.toNat).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 : Nat) :
                  Int),
                P[i.toNat]'hilt, WithDom (FmpzPolyAtCap stl p P alloc) dP ⋆ R, hwfL, hdg, hdci,
                by framecalc using hml, ?_⟩
              dsimp only; intro g2 st2 m2 hwf2 hExtL2 hg2Res hm2; wp_unfold
              simp only [Int.natAbs_natCast, ← hfold_step i.toNat hilt] at hg2Res
              have hm2' := withDom_mono_pred (fun _ h => FmpzPolyAtCap.mono hExtL2 h)
                (by framecalc using hm2 : (WithDom (FmpzPolyAtCap stl p P alloc) dP ⋆ _) m2)
              exact hJ g2 m2 ⟨st2, hwf2, PoolState.Extends.trans hExtL hExtL2, hg2Res,
                by framecalc using hm2'⟩
        · have hc0 : P[i.toNat]'hilt = 0 := (BigInt.Denotes.eq_one_iff hdci).mp hci0
          have hsame :
              (P.take (i.toNat + 1)).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 =
              (P.take i.toNat).foldl (fun (acc : Nat) c => Nat.gcd acc c.natAbs) 0 := by
            rw [hfold_step i.toNat hilt, hc0, Int.natAbs_zero, Nat.gcd_zero_right]
          exact hJ g ml ⟨stl, hwfL, hExtL, by rw [hsame]; exact hdg, hml⟩
    · rw [hPNat] at hige
      have htake : P.take i.toNat = P := List.take_of_length_le hige
      rw [htake] at hdg
      exact hQ g stl ml hwfL hExtL (Or.inr hdg) hml
  · wp_unfold
    exact hJ 1#64 0#64 m ⟨st, hwf, PoolState.Extends.refl st, Nat.zero_le _,
      BigInt.Denotes.zero st, hm⟩

/-- `fmpz_poly_content(pool, p)`: `Spec/Poly.lean` corollary of `fmpz_poly_content_cap_wp`. -/
theorem fmpz_poly_content_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hGcdOom : Γ.Has "bi_gcd" biGcdOomSpec) :
    ∀ xs m Q X, fmpzPolyContentSpec xs m Q X → Func.wp Γ fmpz_poly_content.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, R, hwf, hm, hQ⟩
  have h1 : (FmpzPolyAt st p P ⋆ (BiPool.At pool st ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hp, hr⟩
  obtain ⟨alloc, hcap⟩ := fmpzPolyAt_to_atCap hp
  obtain ⟨dP, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hr⟩)
  refine fmpz_poly_content_cap_wp Γ hIsNeg hNegOom hGcdOom (pool, p, ()) m Q X
    ⟨st, P, alloc, dP, R, hwf, by framecalc using hdom, ?_⟩
  intro res st' m' hwf' hExt hres hm'
  have h2 := sep_mono (P' := FmpzPolyAt st' p P) (fun _ => fmpzPolyAtCap_to_at)
    (withDom_elim (by framecalc using hm' : (WithDom (FmpzPolyAtCap st' p P alloc) dP ⋆ _) m'))
  exact hQ res st' m' hwf' hExt hres (by framecalc using h2)

theorem fmpz_poly_content_full_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hGcdOom : Γ.Has "bi_gcd" biGcdOomSpec) :
    ∀ xs m Q X, fmpzPolyContentFullSpec xs m Q X → Func.wp Γ fmpz_poly_content.body xs m Q X :=
  Spec.impl_or (fmpz_poly_content_wp Γ hIsNeg hNegOom hGcdOom)
    (fmpz_poly_content_cap_wp Γ hIsNeg hNegOom hGcdOom)

end

end LeanQbe.T.Examples.Flint.Proofs
