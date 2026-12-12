/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import Kraken.Mem
import Kraken.Separation
import Init.Omega

/-!
# Reusable FrameCalc Heap, `array i32`, & Aliasing Helpers (`Flint/Proofs/FmpzMpolyHeap.lean`)

Provides:
* `array (t := i32)` indexed load/store, row-slice focus/repack (1-row and 2-row), wrap-free
  length bounds (`array32_len_le`, `array32_sep_cell64_lt`), and `region_to_array32_sep`.
* `mpolyEncodeExps` length, append, and row-extraction lemmas.
* Exact-domain (`WithDom`), `FmpzMpolyBufAt` / `RawAtCap` / `AtCap` / `SlotCapNv` / `SlotCap` /
  `Slot` / `Q*` pack/unpack, weakening, and `MpolyCtxPtrs` helpers.
* `PoolState.Extends` monotonicity + `MonoHeap` instances and `FmpzMpoly{Unary,Bin}Cap*` /
  `FmpzMpolyQ{Unary,Bin}*` aliasing-bundle lifts.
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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC

/-! ## 1. `array (t := i32)` Load/Store, Row-Slice Focus/Repack, & `mpolyEncodeExps` -/

public section

theorem bv64_ptr_add_mul4 (p i : BitVec 64) :
    p + i * 4#64 = p + BitVec.ofNat 64 (4 * i.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]

theorem bv64_ptr_add_mul40 (p i : BitVec 64) :
    p + i * 40#64 = p + BitVec.ofNat 64 (40 * i.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 40 < 2 ^ 64), Nat.mul_comm]

theorem array32_load_idx {a : BitVec 64} {xs : List (BitVec 32)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    loadVal m i32 (a + i * 4#64) = some (xs[i.toNat]'hi) := by
  rw [bv64_ptr_add_mul4]
  exact loadVal_array (t := i32) (by decide) hi hm

theorem array32_store_idx {a : BitVec 64} {xs : List (BitVec 32)} {i : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    storeOk m i32 (a + i * 4#64) ∧
    (array (t := i32) a (xs.set i.toNat v) ⋆ R) (storeMem m i32 (a + i * 4#64) v) := by
  rw [bv64_ptr_add_mul4]
  exact store_array (t := i32) v (by decide) hi hm

theorem array64_load_idx_mp {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + i * 8#64) = some (xs[i.toNat]'hi) := by
  rw [bv64_ptr_add_mul8]; exact loadVal_array64 hi hm

theorem array64_store_idx_mp {a : BitVec 64} {xs : List (BitVec 64)} {i v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + i * 8#64) ∧
    (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + i * 8#64) v) := by
  rw [bv64_ptr_add_mul8]; exact store_array64 v hi hm

theorem region_to_array64_sep_mp {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : (region a (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 a ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨ws, hlen, hws⟩ := region_to_array_bits (b := 8) a n hfit h1
  rw [← array64_eq_array] at hws
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hws, h2⟩⟩

theorem region_to_array32_sep {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 4 * n ≤ 2 ^ 64) (hm : (region a (4 * n) ⋆ R) m) :
    ∃ es : List (BitVec 32), es.length = n ∧ (array (t := i32) a es ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨es, hlen, hes⟩ := region_to_array_bits (b := 4) a n hfit h1
  exact ⟨es, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hes, h2⟩⟩

/-- Focus contiguous slice `[off, off + len)` inside `array (t := i32) a xs`. -/
theorem array32_slice_focus {a : BitVec 64} {xs : List (BitVec 32)} {off len : Nat}
    (hfit : off + len ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) (a + BitVec.ofNat 64 (4 * off)) ((xs.drop off).take len) ⋆
       (array (t := i32) a (xs.take off) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * (off + len))) (xs.drop (off + len)))) := by
  have hdrop : xs.drop (off + len) = (xs.drop off).drop len := by
    rw [List.drop_drop, Nat.add_comm]
  have hsplit : xs = xs.take off ++ ((xs.drop off).take len ++ xs.drop (off + len)) := by
    rw [hdrop, List.take_append_drop, List.take_append_drop]
  have h1 : (xs.take off).length = off := List.length_take_of_le (by omega)
  have h2 : ((xs.drop off).take len).length = len := by
    rw [List.length_take_of_le (by simp; omega)]
  have hb : (i32).bytes = 4 := rfl
  have hptr : a + BitVec.ofNat 64 (4 * off) + BitVec.ofNat 64 (4 * len) =
      a + BitVec.ofNat 64 (4 * (off + len)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have hEq : array (t := i32) a xs =
      (array (t := i32) a (xs.take off) ⋆
       (array (t := i32) (a + BitVec.ofNat 64 (4 * off)) ((xs.drop off).take len) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * (off + len))) (xs.drop (off + len)))) := by
    calc
      array (t := i32) a xs
          = array (t := i32) a (xs.take off ++ ((xs.drop off).take len ++ xs.drop (off + len))) :=
            congrArg (array (t := i32) a) hsplit
      _ = _ := by rw [array_append (t := i32), array_append (t := i32), hb, h1, h2, hptr]
  rw [hEq]
  funext m; apply propext
  constructor <;> (intro h; framecalc using h)

/-- Repack `array (t := i32) a` after replacing slice `[off, off + len)` with `ys`. -/
theorem array32_slice_repack {a : BitVec 64} {xs ys : List (BitVec 32)} {off len : Nat}
    (hfit : off + len ≤ xs.length) (hyl : ys.length = len) :
    (array (t := i32) (a + BitVec.ofNat 64 (4 * off)) ys ⋆
     (array (t := i32) a (xs.take off) ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * (off + len))) (xs.drop (off + len)))) =
    array (t := i32) a (xs.take off ++ ys ++ xs.drop (off + len)) := by
  rw [List.append_assoc, array_append (t := i32), array_append (t := i32)]
  have h1 : (xs.take off).length = off := List.length_take_of_le (by omega)
  have hb : (i32).bytes = 4 := rfl
  rw [hb, h1, hyl]
  have hptr : a + BitVec.ofNat 64 (4 * off) + BitVec.ofNat 64 (4 * len) =
      a + BitVec.ofNat 64 (4 * (off + len)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  rw [hptr]
  funext m; apply propext
  constructor <;> (intro h; framecalc using h)

/-- Focus two disjoint slices `[off1, off1 + len)` and `[off2, off2 + len)`. -/
theorem array32_slice_focus2 {a : BitVec 64} {xs : List (BitVec 32)} {off1 off2 len : Nat}
    (h12 : off1 + len ≤ off2) (hfit : off2 + len ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) (a + BitVec.ofNat 64 (4 * off1)) ((xs.drop off1).take len) ⋆
       array (t := i32) (a + BitVec.ofNat 64 (4 * off2)) ((xs.drop off2).take len) ⋆
       (array (t := i32) a (xs.take off1) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * (off1 + len)))
          ((xs.drop (off1 + len)).take (off2 - (off1 + len))) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * (off2 + len))) (xs.drop (off2 + len)))) := by
  rw [array32_slice_focus (off := off1) (len := len) (by omega)]
  have hdrop : xs.drop (off1 + len) =
      (xs.drop (off1 + len)).take (off2 - (off1 + len)) ++
      ((xs.drop off2).take len ++ xs.drop (off2 + len)) := by
    have heq1 : (xs.drop (off1 + len)).drop (off2 - (off1 + len)) = xs.drop off2 := by
      rw [List.drop_drop]; congr 1; omega
    have heq2 : xs.drop (off2 + len) = (xs.drop off2).drop len := by
      rw [List.drop_drop, Nat.add_comm]
    have heq3 : xs.drop off2 = (xs.drop off2).take len ++ xs.drop (off2 + len) := by
      rw [heq2, List.take_append_drop]
    rw [← heq3, ← heq1, List.take_append_drop]
  have h1 : ((xs.drop (off1 + len)).take (off2 - (off1 + len))).length = off2 - (off1 + len) :=
    List.length_take_of_le (by simp; omega)
  have h2 : ((xs.drop off2).take len).length = len :=
    List.length_take_of_le (by simp; omega)
  have hb : (i32).bytes = 4 := rfl
  have hp1 : a + BitVec.ofNat 64 (4 * (off1 + len)) +
      BitVec.ofNat 64 (4 * (off2 - (off1 + len))) = a + BitVec.ofNat 64 (4 * off2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hp2 : a + BitVec.ofNat 64 (4 * off2) + BitVec.ofNat 64 (4 * len) =
      a + BitVec.ofNat 64 (4 * (off2 + len)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hsub : array (t := i32) (a + BitVec.ofNat 64 (4 * (off1 + len))) (xs.drop (off1 + len)) =
      (array (t := i32) (a + BitVec.ofNat 64 (4 * (off1 + len)))
        ((xs.drop (off1 + len)).take (off2 - (off1 + len))) ⋆
       (array (t := i32) (a + BitVec.ofNat 64 (4 * off2)) ((xs.drop off2).take len) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * (off2 + len))) (xs.drop (off2 + len)))) := by
    calc
      array (t := i32) (a + BitVec.ofNat 64 (4 * (off1 + len))) (xs.drop (off1 + len))
          = array (t := i32) (a + BitVec.ofNat 64 (4 * (off1 + len)))
              ((xs.drop (off1 + len)).take (off2 - (off1 + len)) ++
               ((xs.drop off2).take len ++ xs.drop (off2 + len))) :=
            congrArg (array (t := i32) _) hdrop
      _ = _ := by rw [array_append (t := i32), array_append (t := i32), hb, h1, h2, hp1, hp2]
  rw [hsub]
  funext m; apply propext
  constructor <;> (intro h; framecalc using h)

private theorem cell32_sep_same_false {p : BitVec 64} {v1 v2 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p v1 ⋆ cell (t := i32) p v2 ⋆ R) m) : False := by
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp h
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp h12
  have hp1 : p ∈ m1 := by
    obtain ⟨bs, hbs, rfl⟩ := cell_to_region (b := 4) h1
    rw [mem_At_iff, hbs]; exact ⟨0, by decide, by simp⟩
  have hp2 : p ∈ m2 := by
    obtain ⟨bs, hbs, rfl⟩ := cell_to_region (b := 4) h2
    rw [mem_At_iff, hbs]; exact ⟨0, by decide, by simp⟩
  have hmem := eq_empty_iff_forall_not_mem.mp hd12 p
  exact hmem (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

/-- Any inhabited `array (t := i32)` in 64-bit memory has byte size `4 * xs.length ≤ 2 ^ 64`. -/
theorem array32_len_le {a : BitVec 64} {xs : List (BitVec 32)} {m : Mem 64}
    (hm : array (t := i32) a xs m) : 4 * xs.length ≤ 2 ^ 64 := by
  refine Classical.byContradiction fun hgt => ?_
  have h262 : 2 ^ 62 + 1 ≤ xs.length := by omega
  have hf := array32_slice_focus2 (a := a) (xs := xs) (off1 := 0) (off2 := 2 ^ 62) (len := 1)
    (by decide) h262
  rw [hf] at hm
  have hlen1 : ((xs.drop 0).take 1).length = 1 := List.length_take_of_le (by simp; omega)
  have hlen2 : ((xs.drop (2 ^ 62)).take 1).length = 1 := List.length_take_of_le (by simp; omega)
  cases h1 : (xs.drop 0).take 1 with
  | nil => rw [h1] at hlen1; simp at hlen1
  | cons v1 t1 =>
    cases t1 with
    | cons _ _ => rw [h1] at hlen1; simp at hlen1
    | nil =>
      cases h2 : (xs.drop (2 ^ 62)).take 1 with
      | nil => rw [h2] at hlen2; simp at hlen2
      | cons v2 t2 =>
        cases t2 with
        | cons _ _ => rw [h2] at hlen2; simp at hlen2
        | nil =>
          rw [h1, h2, array_cons, array_nil, array_cons, array_nil] at hm
          have ha0 : a + BitVec.ofNat 64 (4 * 0) = a := by simp
          have ha1 : a + BitVec.ofNat 64 (4 * 2 ^ 62) = a := by
            have hz : BitVec.ofNat 64 (4 * 2 ^ 62) = 0#64 := by decide
            rw [hz]; simp
          rw [ha0, ha1] at hm
          exact cell32_sep_same_false (by framecalc using hm :
            (cell (t := i32) a v1 ⋆ cell (t := i32) a v2 ⋆ _) m)

/-- An `array (t := i32)` separated from any `cell64` occupies strictly `< 2 ^ 64` bytes. -/
theorem array32_sep_cell64_lt {p v a : BitVec 64} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ array (t := i32) a xs ⋆ R) m) : 4 * xs.length < 2 ^ 64 := by
  have hm' : (array (t := i32) a xs ⋆ (cell64 p v ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hm' with ⟨m1, m2, _, hd, ha, hrest⟩
  have hle : 4 * xs.length ≤ 2 ^ 64 := array32_len_le ha
  refine Classical.byContradiction fun hge => ?_
  have heq : 4 * xs.length = 2 ^ 64 := by omega
  have hdom : MemDom (inRange a (4 * xs.length)) m1 :=
    region_to_memDom hle (array_bits_to_region (b := 4) hle ha)
  have hp1 : p ∈ m1 := (hdom p).mpr (by unfold inRange; rw [heq]; exact BitVec.isLt _)
  rcases sep_iff.mp hrest with ⟨mc, _, hu, _, hc, _⟩
  have hpC : p ∈ mc := by
    rw [← hc, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ m2 := by rw [← hu, union_eq, mem_union_iff]; exact Or.inl hpC
  have hne := eq_empty_iff_forall_not_mem.mp hd p
  exact hne (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

@[simp] theorem mpolyEncodeExps_nil : mpolyEncodeExps [] = [] := rfl

theorem mpolyEncodeExps_cons (t : MpolyTerm) (ts : List MpolyTerm) :
    mpolyEncodeExps (t :: ts) = t.exp.map (BitVec.ofNat 32) ++ mpolyEncodeExps ts := rfl

theorem mpolyEncodeExps_append (ts1 ts2 : List MpolyTerm) :
    mpolyEncodeExps (ts1 ++ ts2) = mpolyEncodeExps ts1 ++ mpolyEncodeExps ts2 := by
  simp [mpolyEncodeExps, List.flatMap_append]

theorem mpolyEncodeExps_length {nv : Nat} : ∀ {ts : List MpolyTerm},
    (∀ t ∈ ts, t.exp.length = nv) → (mpolyEncodeExps ts).length = ts.length * nv
  | [], _ => by simp
  | t :: ts, hall => by
    rw [mpolyEncodeExps_cons, List.length_append, List.length_map,
      hall t (List.mem_cons_self ..),
      mpolyEncodeExps_length (fun u hu => hall u (List.mem_cons_of_mem t hu)),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem mpolyEncodeExps_row {nv : Nat} : ∀ {ts : List MpolyTerm} {eTail : List (BitVec 32)}
    (_hall : ∀ t ∈ ts, t.exp.length = nv) (i : Nat) (hi : i < ts.length),
    ((mpolyEncodeExps ts ++ eTail).drop (i * nv)).take nv =
      (ts[i]'hi).exp.map (BitVec.ofNat 32)
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t :: ts, eTail, hall, 0, _ => by
    rw [Nat.zero_mul, List.drop_zero, mpolyEncodeExps_cons, List.append_assoc]
    have hl : (t.exp.map (BitVec.ofNat 32)).length = nv := by
      rw [List.length_map, hall t (List.mem_cons_self ..)]
    rw [List.take_left' hl]; rfl
  | t :: ts, eTail, hall, i + 1, hi => by
    rw [mpolyEncodeExps_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm (i * nv) nv]
    have hl : (t.exp.map (BitVec.ofNat 32)).length = nv := by
      rw [List.length_map, hall t (List.mem_cons_self ..)]
    rw [← List.drop_drop, List.drop_left' hl]
    exact mpolyEncodeExps_row (fun u hu => hall u (List.mem_cons_of_mem t hu))
      i (Nat.lt_of_succ_lt_succ hi)

theorem bv32_map_ofNat_toNat {e : MpolyExp} (hu : ∀ x ∈ e, x < 2 ^ 32) :
    (e.map (BitVec.ofNat 32)).map BitVec.toNat = e := by
  induction e with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons]
    have ha : (BitVec.ofNat 32 a).toNat = a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hu a (List.mem_cons_self ..))]
    rw [ha, ih (fun x hx => hu x (List.mem_cons_of_mem a hx))]

theorem bv32_map_toNat_ofNat (es : List (BitVec 32)) :
    (es.map BitVec.toNat).map (BitVec.ofNat 32) = es := by
  induction es with
  | nil => rfl
  | cons a as ih => simp [ih]

/-! ## 2. 40-Byte Header, Exact-Domain (`WithDom`), & `MpolyCtxPtrs` Helpers -/

theorem region_to_fmpzMpolyHdr_sep {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 40 ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64,
      (cell64 a w0 ⋆ cell64 (a + 8#64) w1 ⋆ cell64 (a + 16#64) w2 ⋆
       cell64 (a + 24#64) w3 ⋆ cell64 (a + 32#64) w4 ⋆ R) m := by
  obtain ⟨ws, hlen, hws⟩ := region_to_array64_sep_mp (n := 5) (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, w3, w4, ?_⟩
  simp only [array64] at hws
  have ha1 : a + 8 + 8 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : a + 16#64 + 8 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : a + 24#64 + 8 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3] at hws
  framecalc using hws

theorem region_to_fmpzMpolyQHdr_sep {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 80 ⋆ R) m) :
    (region a 40 ⋆ region (a + 40#64) 40 ⋆ R) m := by
  have hsp : region a 80 = (region a 40 ⋆ region (a + 40#64) 40) :=
    region_split (a := a) (n1 := 40) (n2 := 40) (by decide)
  rw [hsp] at hm
  framecalc using hm

theorem sep_mono2_mp {P P' Q Q' : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ m', P m' → P' m') (hq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P' ⋆ Q') m := by
  have h1 : (P' ⋆ Q) m := sep_mono hp h
  rw [sep_comm] at h1 ⊢
  exact sep_mono hq h1

theorem fmpzMpolyHdr_to_region {p w0 w1 w2 w3 w4 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) m) : region p 40 m := by
  have h0 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ (cell64 (p + 16#64) w2 ⋆
      (cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4)))) m := by framecalc using hm
  have h1 : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆
      (region (p + 24#64) 8 ⋆ region (p + 32#64) 8)))) m :=
    sep_mono2_mp (fun _ h => cell64_to_region h)
      (fun _ h => sep_mono2_mp (fun _ h => cell64_to_region h)
        (fun _ h => sep_mono2_mp (fun _ h => cell64_to_region h)
          (fun _ h => sep_mono2_mp (fun _ h => cell64_to_region h)
            (fun _ h => cell64_to_region h) h) h) h) h0
  have hm1 : (region (p + 24#64) 8 ⋆ region (p + 32#64) 8) = region (p + 24#64) 16 := by
    have ha : p + 24#64 + BitVec.ofNat 64 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha]; exact region_merge_eq rfl (by decide)
  have hm2 : (region (p + 16#64) 8 ⋆ region (p + 24#64) 16) = region (p + 16#64) 24 := by
    have ha : p + 16#64 + BitVec.ofNat 64 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha]; exact region_merge_eq rfl (by decide)
  have hm3 : (region (p + 8#64) 8 ⋆ region (p + 16#64) 24) = region (p + 8#64) 32 := by
    have ha : p + 8#64 + BitVec.ofNat 64 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha]; exact region_merge_eq rfl (by decide)
  have hm4 : (region p 8 ⋆ region (p + 8#64) 32) = region p 40 :=
    region_merge_eq rfl (by decide)
  rw [hm1, hm2, hm3, hm4] at h1
  exact h1

theorem fmpzMpolyHdr_memDom {p w0 w1 w2 w3 w4 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) m) : MemDom (inRange p 40) m :=
  region_to_memDom (by decide) (fmpzMpolyHdr_to_region hm)

theorem fmpzMpolyBufCells_memDom {p cPtr ePtr v2 v3 v4 : BitVec 64}
    {cs : List (BitVec 64)} {es : List (BitVec 32)} {m : Mem 64}
    (hcs : 8 * cs.length ≤ 2 ^ 64)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4 ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es) m) :
    4 * es.length < 2 ^ 64 ∧
    MemDom (fun k => inRange p 40 k ∨ inRange cPtr (8 * cs.length) k ∨
      inRange ePtr (4 * es.length) k) m := by
  have hesLt : 4 * es.length < 2 ^ 64 :=
    array32_sep_cell64_lt (by framecalc using hm : (cell64 p cPtr ⋆ array (t := i32) ePtr es ⋆ _) m)
  refine ⟨hesLt, ?_⟩
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4) ⋆
      (array64 cPtr cs ⋆ array (t := i32) ePtr es)) m := by framecalc using hm
  have h2 : (MemDom (inRange p 40) ⋆
      (MemDom (inRange cPtr (8 * cs.length)) ⋆ MemDom (inRange ePtr (4 * es.length)))) m :=
    sep_mono2_mp (fun _ h => fmpzMpolyHdr_memDom h)
      (fun _ h => sep_mono2_mp
        (fun _ h => region_to_memDom hcs (array64_to_region hcs h))
        (fun _ h => region_to_memDom (Nat.le_of_lt hesLt)
          (array_bits_to_region (b := 4) (Nat.le_of_lt hesLt) h)) h) h1
  have h3 : (MemDom (inRange p 40) ⋆
      MemDom (fun k => inRange cPtr (8 * cs.length) k ∨ inRange ePtr (4 * es.length) k)) m :=
    sep_mono2_mp (fun _ h => h) (fun _ h => memDom_sep_merge h) h2
  exact memDom_sep_merge h3

theorem memDom_iff_both_mp {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h1 : MemDom D1 m) (h2 : MemDom D2 m) (k : BitVec 64) : D1 k ↔ D2 k :=
  (h1 k).symm.trans (h2 k)

/-! ## 3. Pack / Unpack, Weakening, & `MpolyCtxPtrs` Helpers -/

theorem mpolyCtxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m :=
  flintPolyCtx_repack (by unfold MpolyCtxPtrs at hm; framecalc using hm)

theorem mpolyCtxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (MpolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  obtain ⟨pool, arena, h⟩ := flintPolyCtx_unpack hm
  exact ⟨pool, arena, by unfold MpolyCtxPtrs; framecalc using h⟩

theorem mpolyCtxPtrs_pack {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R) m) :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R) m := by
  unfold MpolyCtxPtrs; framecalc using hm

theorem mpolyCtxPtrs_unpack {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R) m) :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R) m := by
  unfold MpolyCtxPtrs at hm; framecalc using hm

theorem fmpzMpolyBufAt_withDom_unpack {p : BitVec 64} {nv n : Nat}
    {cs : List (BitVec 64)} {es : List (BitVec 32)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyBufAt p nv n cs es) D ⋆ R) m) :
    ∃ cPtr ePtr : BitVec 64,
      n ≤ cs.length ∧ cs.length < 2 ^ 56 ∧ nv < 2 ^ 64 ∧
      es.length = cs.length * nv ∧ 4 * es.length < 2 ^ 64 ∧
      (∀ k, D k ↔ inRange p 40 k ∨ inRange cPtr (8 * cs.length) k ∨
        inRange ePtr (4 * es.length) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
       array64 cPtr cs ⋆ array (t := i32) ePtr es ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨cPtr, ePtr, hle, hlt, hnv, hes, hm1⟩, hdom⟩, hm2⟩
  obtain ⟨hesLt, hdom2⟩ := fmpzMpolyBufCells_memDom (by omega) hm1
  refine ⟨cPtr, ePtr, hle, hlt, hnv, hes, hesLt, memDom_iff_both_mp hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem fmpzMpolyBufAt_withDom_pack {p cPtr ePtr : BitVec 64} {nv n : Nat}
    {cs : List (BitVec 64)} {es : List (BitVec 32)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ cs.length) (hlt : cs.length < 2 ^ 56) (hnv : nv < 2 ^ 64)
    (hes : es.length = cs.length * nv)
    (hD : ∀ k, D k ↔ inRange p 40 k ∨ inRange cPtr (8 * cs.length) k ∨
      inRange ePtr (4 * es.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es ⋆ R) m) :
    (WithDom (FmpzMpolyBufAt p nv n cs es) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es) ⋆ R) m := by framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  obtain ⟨_, hdom⟩ := fmpzMpolyBufCells_memDom (by omega) hm1
  exact sep_iff.mpr ⟨m1, m2, hu, hd,
    ⟨⟨cPtr, ePtr, hle, hlt, hnv, hes, hm1⟩, fun k => (hdom k).trans (hD k).symm⟩, hm2⟩

theorem fmpzMpolyRawAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyRawAtCap st p P alloc) D ⋆ R) m) :
    ∃ (cPtr ePtr : BitVec 64) (hs cTail : List (BitVec 64)) (eTail : List (BitVec 32)),
      (∀ t ∈ P.terms, t.exp.length = P.nvars) ∧
      mpolyExpsU32 P.terms ∧ P.nvars < 2 ^ 64 ∧
      hs.length = P.terms.length ∧ hs.length + cTail.length = alloc ∧ alloc < 2 ^ 56 ∧
      eTail.length = cTail.length * P.nvars ∧ 4 * (alloc * P.nvars) < 2 ^ 64 ∧
      BigIntListDenotes st hs (P.terms.map fun t => t.coeff) ∧
      (∀ k, D k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
        inRange ePtr (4 * (alloc * P.nvars)) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
       cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
       array64 cPtr (hs ++ cTail) ⋆
       array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) m := by
  rcases sep_iff.mp hm with
    ⟨m1, m2, hu, hd, ⟨⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnv, hlen, hal, hlt, het,
      hden, hm1⟩, hdom⟩, hm2⟩
  have heLen : (mpolyEncodeExps P.terms ++ eTail).length = alloc * P.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenE, het, ← hlen, ← Nat.add_mul, hal]
  obtain ⟨hesLt, hdom2⟩ := fmpzMpolyBufCells_memDom (by simp [hal]; omega) hm1
  rw [heLen] at hesLt hdom2
  simp only [List.length_append, hal] at hdom2
  refine ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnv, hlen, hal, hlt, het, hesLt, hden,
    memDom_iff_both_mp hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem fmpzMpolyRawAtCap_withDom_pack {st : PoolState} {p cPtr ePtr : BitVec 64} {P : FmpzMpoly}
    {hs cTail : List (BitVec 64)} {eTail : List (BitVec 32)} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlenE : ∀ t ∈ P.terms, t.exp.length = P.nvars)
    (hu32 : mpolyExpsU32 P.terms) (hnv : P.nvars < 2 ^ 64)
    (hlen : hs.length = P.terms.length) (hal : hs.length + cTail.length = alloc)
    (hlt : alloc < 2 ^ 56) (het : eTail.length = cTail.length * P.nvars)
    (hden : BigIntListDenotes st hs (P.terms.map fun t => t.coeff))
    (hD : ∀ k, D k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * P.nvars)) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) m) :
    (WithDom (FmpzMpolyRawAtCap st p P alloc) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)) ⋆ R) m := by framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  have heLen : (mpolyEncodeExps P.terms ++ eTail).length = alloc * P.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenE, het, ← hlen, ← Nat.add_mul, hal]
  obtain ⟨_, hdom⟩ := fmpzMpolyBufCells_memDom (by simp [hal]; omega) hm1
  rw [heLen] at hdom
  simp only [List.length_append, hal] at hdom
  exact sep_iff.mpr ⟨m1, m2, hu, hd,
    ⟨⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnv, hlen, hal, hlt, het, hden, hm1⟩,
     fun k => (hdom k).trans (hD k).symm⟩, hm2⟩

theorem fmpzMpolyAtCap_withDom_pack {st : PoolState} {p cPtr ePtr : BitVec 64} {P : FmpzMpoly}
    {hs cTail : List (BitVec 64)} {eTail : List (BitVec 32)} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hcan : mpolyIsCanonical P)
    (hu32 : mpolyExpsU32 P.terms) (hnv : P.nvars < 2 ^ 64)
    (hlen : hs.length = P.terms.length) (hal : hs.length + cTail.length = alloc)
    (hlt : alloc < 2 ^ 56) (het : eTail.length = cTail.length * P.nvars)
    (hden : BigIntListDenotes st hs (P.terms.map fun t => t.coeff))
    (hD : ∀ k, D k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * P.nvars)) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st p P alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ hr => ⟨hcan, hr⟩)
    (fmpzMpolyRawAtCap_withDom_pack (fun t ht => (hcan.1 t ht).2) hu32 hnv hlen hal hlt het
      hden hD hm)

theorem fmpzMpolyAtCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpzMpoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpzMpolyAtCap st p P alloc m) : FmpzMpolyAt st p P m := by
  rcases hm with ⟨hcan, cPtr, ePtr, hs, cTail, eTail, _, hu32, _, hlen, hal, hlt, het, hden, hmem⟩
  exact ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, by omega, het, hden,
    by simpa [hal] using hmem⟩

theorem fmpzMpolyAt_nvars_lt_of_ne_nil {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hne : P.terms ≠ []) (hm : FmpzMpolyAt st p P m) : P.nvars < 2 ^ 62 := by
  rcases hm with ⟨cPtr, ePtr, hs, cTail, eTail, hcan, _, hlen, _, het, _, hmem⟩
  have hlt := array32_sep_cell64_lt (by framecalc using hmem :
    (cell64 p cPtr ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ _) m)
  have heLen : (mpolyEncodeExps P.terms ++ eTail).length =
      (P.terms.length + cTail.length) * P.nvars := by
    rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcan.1 t ht).2), het, Nat.add_mul]
  rw [heLen] at hlt
  have hpos : 1 ≤ P.terms.length + cTail.length := by
    cases h : P.terms with
    | nil => exact absurd h hne
    | cons _ _ => simp; omega
  have hle : 1 * P.nvars ≤ (P.terms.length + cTail.length) * P.nvars :=
    Nat.mul_le_mul_right P.nvars hpos
  omega

theorem fmpzMpolyAt_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpzMpoly} {m : Mem 64}
    (hnv : P.nvars < 2 ^ 64) (hm : FmpzMpolyAt st p P m) :
    ∃ alloc, FmpzMpolyAtCap st p P alloc m := by
  rcases hm with ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, hlt, het, hden, hmem⟩
  exact ⟨hs.length + cTail.length, hcan, cPtr, ePtr, hs, cTail, eTail,
    fun t ht => (hcan.1 t ht).2, hu32, hnv, hlen, rfl, hlt, het, hden, hmem⟩

theorem fmpzMpolyRawAtCap_to_bufAt {st : PoolState} {p : BitVec 64} {P : FmpzMpoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpzMpolyRawAtCap st p P alloc m) :
    ∃ (cs : List (BitVec 64)) (es : List (BitVec 32)),
      cs.length = alloc ∧ FmpzMpolyBufAt p P.nvars P.terms.length cs es m := by
  rcases hm with ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, _, hnv, hlen, hal, hlt, het, _, hmem⟩
  refine ⟨hs ++ cTail, mpolyEncodeExps P.terms ++ eTail, by simp [hal],
    cPtr, ePtr, by simp [hlen], by simp [hal, hlt], hnv, ?_,
    by simpa [List.length_append, hal] using hmem⟩
  rw [List.length_append, mpolyEncodeExps_length hlenE, het, List.length_append, ← hlen,
    Nat.add_mul]

theorem fmpzMpolyAtCap_to_slotCapNv {st : PoolState} {p : BitVec 64} {P : FmpzMpoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpzMpolyAtCap st p P alloc m) : FmpzMpolySlotCapNv p P.nvars alloc m := by
  obtain ⟨cs, es, hlen, hbuf⟩ := fmpzMpolyRawAtCap_to_bufAt hm.2
  exact ⟨P.terms.length, cs, es, hlen, hbuf⟩

theorem fmpzMpolySlotCapNv_to_slotCap {p : BitVec 64} {nv alloc : Nat} {m : Mem 64}
    (hm : FmpzMpolySlotCapNv p nv alloc m) : FmpzMpolySlotCap p alloc m := by
  rcases hm with ⟨n, cs, es, hlen, cPtr, ePtr, hle, hlt, hnv, hes, hmem⟩
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨cPtr, ePtr, BitVec.ofNat 64 nv, n, cs, es, hle, hlen, by omega,
    by rw [hnvNat, ← hlen]; exact hes, by simpa [hlen] using hmem⟩

theorem fmpzMpolySlotCap_to_slotCapNv {p : BitVec 64} {alloc : Nat} {m : Mem 64}
    (hm : FmpzMpolySlotCap p alloc m) :
    ∃ nv : Nat, nv < 2 ^ 64 ∧
      ∃ (cPtr ePtr : BitVec 64) (n : Nat) (cs : List (BitVec 64)) (es : List (BitVec 32)),
        n ≤ alloc ∧ cs.length = alloc ∧ alloc < 2 ^ 56 ∧ es.length = alloc * nv ∧
        (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
         array64 cPtr cs ⋆ array (t := i32) ePtr es) m := by
  rcases hm with ⟨cPtr, ePtr, nvBv, n, cs, es, hle, hlen, hlt, hes, hmem⟩
  have hself : BitVec.ofNat 64 nvBv.toNat = nvBv :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
  refine ⟨nvBv.toNat, BitVec.isLt _, cPtr, ePtr, n, cs, es, by omega, hlen, hlt, hes, ?_⟩
  simpa [hself] using hmem

theorem fmpzMpolySlotCap_to_slot {p : BitVec 64} {alloc : Nat} {m : Mem 64}
    (hm : FmpzMpolySlotCap p alloc m) : FmpzMpolySlot p m := ⟨alloc, hm⟩

theorem fmpzMpolyAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpzMpoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpzMpolyAtCap st p P alloc m) : FmpzMpolySlotCap p alloc m :=
  fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv hm)

theorem fmpzMpolyAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzMpoly} {m : Mem 64}
    (hm : FmpzMpolyAt st p P m) : FmpzMpolySlot p m := by
  rcases hm with ⟨cPtr, ePtr, hs, cTail, eTail, hcan, _, hlen, hlt, het, _, hmem⟩
  refine ⟨hs.length + cTail.length, cPtr, ePtr, BitVec.ofNat 64 P.nvars, P.terms.length,
    hs ++ cTail, mpolyEncodeExps P.terms ++ eTail, by simp [hlen], by simp, hlt, ?_, hmem⟩
  by_cases hal : hs.length + cTail.length = 0
  · rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcan.1 t ht).2), het,
      ← hlen, ← Nat.add_mul, hal, Nat.zero_mul, Nat.zero_mul]
  · have hesLt := array32_sep_cell64_lt (by framecalc using hmem :
      (cell64 p cPtr ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ _) m)
    have heLen : (mpolyEncodeExps P.terms ++ eTail).length =
        (hs.length + cTail.length) * P.nvars := by
      rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcan.1 t ht).2), het,
        ← hlen, Nat.add_mul]
    rw [heLen] at hesLt
    have hnvLt : P.nvars < 2 ^ 64 := by
      have h1 : 1 * P.nvars ≤ (hs.length + cTail.length) * P.nvars :=
        Nat.mul_le_mul_right P.nvars (by omega)
      omega
    have hnv : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
    rw [heLen, hnv]

/-! ## 4. `PoolState.Extends` Monotonicity & `MonoHeap` Instances -/

theorem FmpzMpolyRawAtCap.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly} {alloc : Nat}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzMpolyRawAtCap st p P alloc m) :
    FmpzMpolyRawAtCap st' p P alloc m := by
  rcases hm with ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnv, hlen, hal, hlt, het, hden, hmem⟩
  exact ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnv, hlen, hal, hlt, het,
    BigIntListDenotes.mono hExt hden, hmem⟩

theorem FmpzMpolyAtCap.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly} {alloc : Nat}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzMpolyAtCap st p P alloc m) :
    FmpzMpolyAtCap st' p P alloc m :=
  ⟨hm.1, FmpzMpolyRawAtCap.mono hExt hm.2⟩

theorem FmpzMpolyUnaryCapRest.mono {st st' : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzMpoly}
    {allocA : Nat} {dA : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpzMpolyUnaryCapRest st resPtr aPtr A allocA dA m) :
    FmpzMpolyUnaryCapRest st' resPtr aPtr A allocA dA m := by
  unfold FmpzMpolyUnaryCapRest at hm ⊢
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact ⟨FmpzMpolyAtCap.mono hExt hm.1, hm.2⟩

theorem FmpzMpolyBinCapRest.mono {st st' : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocA allocB : Nat} {dA dB : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hm : FmpzMpolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB m) :
    FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB m := by
  unfold FmpzMpolyBinCapRest at hm ⊢
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact hm
    · simp only [h2, ↓reduceIte] at hm ⊢; exact ⟨FmpzMpolyAtCap.mono hExt hm.1, hm.2⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact ⟨FmpzMpolyAtCap.mono hExt hm.1, hm.2⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢; exact ⟨FmpzMpolyAtCap.mono hExt hm.1, hm.2⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact sep_mono2_mp (fun _ ha => ⟨FmpzMpolyAtCap.mono hExt ha.1, ha.2⟩)
          (fun _ hb => ⟨FmpzMpolyAtCap.mono hExt hb.1, hb.2⟩) hm

theorem FmpzMpolyArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {gs : List FmpzMpoly} {m : Mem 64},
      FmpzMpolyArrayAt st p gs m → FmpzMpolyArrayAt st' p gs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm =>
    sep_mono2_mp (fun _ h1 => FmpzMpolyAt.mono hExt h1)
      (fun _ h2 => FmpzMpolyArrayAt.mono hExt h2) hm

theorem optFmpzMpolyArrayAt.mono {st st' : PoolState} {p : BitVec 64} {qs : List FmpzMpoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : optFmpzMpolyArrayAt st p qs m) :
    optFmpzMpolyArrayAt st' p qs m := by
  unfold optFmpzMpolyArrayAt at hm ⊢
  by_cases h : p = 0#64
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact FmpzMpolyArrayAt.mono hExt hm

theorem FmpzMpolyQRawAt.mono {st st' : PoolState} {p : BitVec 64} {Q : FmpzMpolyQ}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzMpolyQRawAt st p Q m) :
    FmpzMpolyQRawAt st' p Q m :=
  ⟨hm.1, hm.2.1,
   sep_mono2_mp (fun _ h1 => FmpzMpolyAt.mono hExt h1)
     (fun _ h2 => FmpzMpolyAt.mono hExt h2) hm.2.2⟩

theorem FmpzMpolyQUnaryRest.mono {st st' : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzMpolyQ}
    {dA : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpzMpolyQUnaryRest st resPtr aPtr A dA m) :
    FmpzMpolyQUnaryRest st' resPtr aPtr A dA m := by
  unfold FmpzMpolyQUnaryRest at hm ⊢
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact ⟨FmpzMpolyQAt.mono hExt hm.1, hm.2⟩

theorem FmpzMpolyQBinRest.mono {st st' : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpzMpolyQBinRest st resPtr aPtr bPtr A B m) :
    FmpzMpolyQBinRest st' resPtr aPtr bPtr A B m := by
  unfold FmpzMpolyQBinRest at hm ⊢
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact hm
    · simp only [h2, ↓reduceIte] at hm ⊢; exact FmpzMpolyQAt.mono hExt hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact FmpzMpolyQAt.mono hExt hm
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢; exact FmpzMpolyQAt.mono hExt hm
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact sep_mono2_mp (fun _ ha => FmpzMpolyQAt.mono hExt ha)
          (fun _ hb => FmpzMpolyQAt.mono hExt hb) hm

instance (p : BitVec 64) (P : FmpzMpoly) (alloc : Nat) :
    MonoHeap (fun st : PoolState => FmpzMpolyRawAtCap st p P alloc) where
  mono hExt h := FmpzMpolyRawAtCap.mono hExt h

instance (p : BitVec 64) (P : FmpzMpoly) (alloc : Nat) :
    MonoHeap (fun st : PoolState => FmpzMpolyAtCap st p P alloc) where
  mono hExt h := FmpzMpolyAtCap.mono hExt h

instance (resPtr aPtr : BitVec 64) (A : FmpzMpoly) (allocA : Nat) (dA : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => FmpzMpolyUnaryCapRest st resPtr aPtr A allocA dA) where
  mono hExt h := FmpzMpolyUnaryCapRest.mono hExt h

instance (resPtr aPtr bPtr : BitVec 64) (A B : FmpzMpoly) (allocA allocB : Nat)
    (dA dB : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState =>
      FmpzMpolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB) where
  mono hExt h := FmpzMpolyBinCapRest.mono hExt h

instance (p : BitVec 64) (gs : List FmpzMpoly) :
    MonoHeap (fun st : PoolState => FmpzMpolyArrayAt st p gs) where
  mono hExt h := FmpzMpolyArrayAt.mono hExt h

instance (p : BitVec 64) (Q : FmpzMpolyQ) :
    MonoHeap (fun st : PoolState => FmpzMpolyQRawAt st p Q) where
  mono hExt h := FmpzMpolyQRawAt.mono hExt h

instance (p : BitVec 64) (Q : FmpzMpolyQ) :
    MonoHeap (fun st : PoolState => FmpzMpolyQAt st p Q) where
  mono hExt h := FmpzMpolyQAt.mono hExt h

instance (resPtr aPtr : BitVec 64) (A : FmpzMpolyQ) (dA : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => FmpzMpolyQUnaryRest st resPtr aPtr A dA) where
  mono hExt h := FmpzMpolyQUnaryRest.mono hExt h

instance (resPtr aPtr bPtr : BitVec 64) (A B : FmpzMpolyQ) :
    MonoHeap (fun st : PoolState => FmpzMpolyQBinRest st resPtr aPtr bPtr A B) where
  mono hExt h := FmpzMpolyQBinRest.mono hExt h

/-! ## 5. Disjoint-Pointer & Aliasing Bundle Lifts (`Spec/Poly.lean` Bridges) -/

theorem fmpzMpolySlot_at_ne {st : PoolState} {p q : BitVec 64} {A : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolySlot p ⋆ FmpzMpolyAt st q A ⋆ R) m) : p ≠ q := by
  have hm0 : (FmpzMpolySlot p ⋆ (FmpzMpolyAt st q A ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨_, c1, _, _, _, _, _, _, _, _, _, hm1⟩, hrest⟩
  rcases sep_iff.mp hrest with ⟨m2a, m2b, hu2, hd2, ⟨c2, _, _, _, _, _, _, _, _, _, _, hm2⟩, hr⟩
  have hm' := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, sep_iff.mpr ⟨m2a, m2b, hu2, hd2, hm2, hr⟩⟩
  exact cell64_sep_ne (m := m) (by framecalc using hm' : (cell64 p c1 ⋆ cell64 q c2 ⋆ _) m)

theorem fmpzMpolyAt_at_ne {st : PoolState} {p q : BitVec 64} {A B : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyAt st p A ⋆ FmpzMpolyAt st q B ⋆ R) m) : p ≠ q := by
  have hm0 : (FmpzMpolyAt st p A ⋆ (FmpzMpolyAt st q B ⋆ R)) m := by framecalc using hm
  have hm1 : (FmpzMpolySlot p ⋆ (FmpzMpolyAt st q B ⋆ R)) m :=
    sep_mono (fun _ h => fmpzMpolyAt_to_slot h) hm0
  exact fmpzMpolySlot_at_ne (m := m) (by framecalc using hm1)

theorem fmpzMpolyQSlot_at_ne {st : PoolState} {p q : BitVec 64} {A : FmpzMpolyQ}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQSlot p ⋆ FmpzMpolyQAt st q A ⋆ R) m) : p ≠ q := by
  unfold FmpzMpolyQSlot at hm
  have h1 : (FmpzMpolyQAt st q A ⋆ (FmpzMpolySlot p ⋆ FmpzMpolySlot (p + 40#64) ⋆ R)) m := by
    framecalc using hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, ⟨_, hq⟩, hrest⟩
  have h12 : ((FmpzMpolyAt st q A.num ⋆ FmpzMpolyAt st (q + 40#64) A.den) ⋆
      (FmpzMpolySlot p ⋆ FmpzMpolySlot (p + 40#64) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hq, hrest⟩
  exact fmpzMpolySlot_at_ne (m := m)
    (R := FmpzMpolyAt st (q + 40#64) A.den ⋆ FmpzMpolySlot (p + 40#64) ⋆ R)
    (by framecalc using h12)

theorem fmpzMpolyQAt_at_ne {st : PoolState} {p q : BitVec 64} {A B : FmpzMpolyQ}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQAt st p A ⋆ FmpzMpolyQAt st q B ⋆ R) m) : p ≠ q := by
  have hslot : ∀ m1, FmpzMpolyQAt st p A m1 → FmpzMpolyQSlot p m1 := by
    intro m1 ⟨_, h⟩
    exact sep_mono2_mp (fun _ h1 => fmpzMpolyAt_to_slot h1) (fun _ h2 => fmpzMpolyAt_to_slot h2) h
  have hm0 : (FmpzMpolyQAt st p A ⋆ (FmpzMpolyQAt st q B ⋆ R)) m := by framecalc using hm
  have hm1 : (FmpzMpolyQSlot p ⋆ (FmpzMpolyQAt st q B ⋆ R)) m := sep_mono hslot hm0
  exact fmpzMpolyQSlot_at_ne (m := m) (by framecalc using hm1)

theorem fmpzMpolyBinCapPre_of_disj {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvA : A.nvars < 2 ^ 64) (hnvB : B.nvars < 2 ^ 64)
    (hm : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st aPtr A ⋆
      FmpzMpolyAt st bPtr B ⋆ R) m) :
    ∃ (allocRes allocA allocB : Nat) (dA dB : BitVec 64 → Prop),
      resPtr ≠ aPtr ∧ resPtr ≠ bPtr ∧ aPtr ≠ bPtr ∧
      (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m := by
  have hne1 : resPtr ≠ aPtr := by
    have h0 : (WithDom (FmpzMpolySlot resPtr) dRes ⋆
        (FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R)) m := by framecalc using hm
    exact fmpzMpolySlot_at_ne (m := m) (by have h := withDom_elim h0; framecalc using h)
  have hne2 : resPtr ≠ bPtr := by
    have h0 : (WithDom (FmpzMpolySlot resPtr) dRes ⋆
        (FmpzMpolyAt st bPtr B ⋆ FmpzMpolyAt st aPtr A ⋆ R)) m := by framecalc using hm
    exact fmpzMpolySlot_at_ne (m := m) (by have h := withDom_elim h0; framecalc using h)
  have hne3 : aPtr ≠ bPtr :=
    fmpzMpolyAt_at_ne (m := m) (by framecalc using hm :
      (FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ _) m)
  have hm0 : (WithDom (FmpzMpolySlot resPtr) dRes ⋆
      (FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨⟨allocRes, hcapRes⟩, hdomRes⟩, hrest⟩
  have hm1 : (FmpzMpolyAt st aPtr A ⋆ (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
      FmpzMpolyAt st bPtr B ⋆ R)) m := by
    have h0 : (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
        (FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hcapRes, hdomRes⟩, hrest⟩
    framecalc using h0
  rcases sep_iff.mp hm1 with ⟨mA, mR1, huA, hdA, hA, hR1⟩
  obtain ⟨allocA, hAcap⟩ := fmpzMpolyAt_to_atCap hnvA hA
  obtain ⟨dA, hmA⟩ := withDom_intro (sep_iff.mpr ⟨mA, mR1, huA, hdA, hAcap, hR1⟩)
  have hm2 : (FmpzMpolyAt st bPtr B ⋆ (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
      WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := by framecalc using hmA
  rcases sep_iff.mp hm2 with ⟨mB, mR2, huB, hdB, hB, hR2⟩
  obtain ⟨allocB, hBcap⟩ := fmpzMpolyAt_to_atCap hnvB hB
  obtain ⟨dB, hmB⟩ := withDom_intro (sep_iff.mpr ⟨mB, mR2, huB, hdB, hBcap, hR2⟩)
  refine ⟨allocRes, allocA, allocB, dA, dB, hne1, hne2, hne3, ?_⟩
  unfold FmpzMpolyBinCapPre
  simp only [hne1, hne2, hne3, ↓reduceIte]
  framecalc using hmB

theorem fmpzMpolyQBinPre_of_disj {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ FmpzMpolyQAt st aPtr A ⋆
      FmpzMpolyQAt st bPtr B ⋆ R) m) :
    resPtr ≠ aPtr ∧ resPtr ≠ bPtr ∧ aPtr ≠ bPtr ∧
    (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m := by
  have hne1 : resPtr ≠ aPtr := by
    have h0 : (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
        (FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R)) m := by framecalc using hm
    exact fmpzMpolyQSlot_at_ne (m := m) (by have h := withDom_elim h0; framecalc using h)
  have hne2 : resPtr ≠ bPtr := by
    have h0 : (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
        (FmpzMpolyQAt st bPtr B ⋆ FmpzMpolyQAt st aPtr A ⋆ R)) m := by framecalc using hm
    exact fmpzMpolyQSlot_at_ne (m := m) (by have h := withDom_elim h0; framecalc using h)
  have hne3 : aPtr ≠ bPtr :=
    fmpzMpolyQAt_at_ne (m := m) (by framecalc using hm :
      (FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ _) m)
  refine ⟨hne1, hne2, hne3, ?_⟩
  unfold FmpzMpolyQBinPre
  simp only [hne1, hne2, hne3, ↓reduceIte]
  exact hm

theorem fmpzMpolyQUnaryPre_of_disj {st : PoolState} {resPtr aPtr : BitVec 64}
    {A : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ FmpzMpolyQAt st aPtr A ⋆ R) m) :
    ∃ dA : BitVec 64 → Prop, resPtr ≠ aPtr ∧
      (FmpzMpolyQUnaryPre st resPtr aPtr A dRes dA ⋆ R) m := by
  have hne : resPtr ≠ aPtr := by
    have h0 : (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ (FmpzMpolyQAt st aPtr A ⋆ R)) m := by
      framecalc using hm
    exact fmpzMpolyQSlot_at_ne (m := m) (by have h := withDom_elim h0; framecalc using h)
  obtain ⟨dA, hmA⟩ := withDom_intro (by framecalc using hm :
    (FmpzMpolyQAt st aPtr A ⋆ (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ R)) m)
  refine ⟨dA, hne, ?_⟩
  unfold FmpzMpolyQUnaryPre
  simp only [hne, ↓reduceIte]
  framecalc using hmA

end

end LeanQbe.T.Examples.Flint.Proofs
