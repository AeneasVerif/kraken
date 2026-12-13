/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure Helpers for `Proofs.Driver` (`Arisca.Proofs.Driver.Driver0Helpers`)

Pure `List`, `BitVec`, dense 4-variable polynomial, and `ArCtx` length lemmas shared across
`Proofs/Driver/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std.ExtHashMap
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver

public theorem d_getD_eq_getElem {α : Type _} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

public theorem d_getD_set_eq {α : Type _} (xs : List α) (d v : α) {i : Nat}
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, hi]

public theorem getD_set_ne {α : Type _} (xs : List α) (d v : α) {i j : Nat}
    (hne : j ≠ i) : (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

public theorem bv32_sub1_toNat {v : BitVec 32} (h : 1 ≤ v.toNat) :
    (v - 1).toNat = v.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using h)),
    show (1 : BitVec 32).toNat = 1 from rfl]

public theorem bv32_mul5_toNat {v : BitVec 32} (h : 5 * v.toNat < 2 ^ 32) :
    (5 * v).toNat = 5 * v.toNat := by
  rw [BitVec.toNat_mul, show (5 : BitVec 32).toNat = 5 from rfl, Nat.mod_eq_of_lt h]

public theorem bv32_mul5_r_toNat {v : BitVec 32} (h : 5 * v.toNat < 2 ^ 32) :
    (v * 5).toNat = 5 * v.toNat := by
  rw [BitVec.toNat_mul, show (5 : BitVec 32).toNat = 5 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem bv64_sw_toNat {v : BitVec 32} : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

public theorem set_eq_of_eq {α : Type _} {xs : List α} {i j : Nat} {v w : α}
    (hij : i = j) (hvw : v = w) : xs.set i v = xs.set j w := by subst hij hvw; rfl

public theorem getElem_eq_getD {α : Type _} {xs : List α} {i j : Nat} (d : α)
    (hi : i < xs.length) (hij : i = j) : xs[i]'hi = xs.getD j d := by
  subst hij; exact (d_getD_eq_getElem xs d hi).symm

public theorem bv32_ushr1 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv32_and1_ne (x : BitVec 32) : (x &&& 1 ≠ 0#32) ↔ x.toNat % 2 = 1 := by
  rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and, show (1 : BitVec 32).toNat = 1 from rfl,
    show (0#32).toNat = 0 from rfl, Nat.and_one_is_mod]
  omega

public theorem bv64_not_and_testBit (v all : BitVec 64) {t : Nat} (ht : t < 64)
    (hall : all.toNat.testBit t = true) :
    (~~~v &&& all).toNat.testBit t = !v.toNat.testBit t := by
  have hb : ∀ (x : BitVec 64), x.toNat.testBit t = x[t] := fun x =>
    (BitVec.getElem_eq_testBit_toNat x t ht).symm
  rw [hb (~~~v &&& all), BitVec.getElem_and, BitVec.getElem_not, ← hb v, ← hb all, hall,
    Bool.and_true]

public theorem bv64_and_testBit (a b : BitVec 64) {t : Nat} (ht : t < 64) :
    (a &&& b).toNat.testBit t = (a.toNat.testBit t && b.toNat.testBit t) := by
  have hb : ∀ (x : BitVec 64), x.toNat.testBit t = x[t] := fun x =>
    (BitVec.getElem_eq_testBit_toNat x t ht).symm
  rw [hb (a &&& b), BitVec.getElem_and, ← hb a, ← hb b]

private theorem arCtxLengths_of_mem {cx : BitVec 64} {s : ArCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (arCtxMem cx s ⋆ R) m) : ArCtxLengthsOk s := by
  have hm' : (arCtxMem cx s ⋆ R) m := hm; unfold arCtxMem at hm'
  exact (sep_pure_l (φ := ArCtxLengthsOk s) (P := fun m => (arCtxTree cx s).eval m)
    (R := R) |>.mp hm').1

private theorem denseMono_iff (σ4 : Nat → Bool) (mask : Nat) :
    denseMono σ4 mask = true ↔ ∀ j < 4, mask.testBit j = true → σ4 j = true := by
  simp only [denseMono, List.all_eq_true, List.mem_range]
  exact ⟨fun h j hj hb => by simpa [hb] using h j hj,
    fun h j hj => by cases hb : mask.testBit j <;> simp [h j hj, hb]⟩

private theorem denseMono_zero (σ4 : Nat → Bool) : denseMono σ4 0 = true := by
  rw [denseMono_iff]; intro j _ h; simp at h

private theorem denseMono_two_pow (σ4 : Nat → Bool) {j : Nat} (hj : j < 4) :
    denseMono σ4 (2 ^ j) = σ4 j := by
  cases h : σ4 j
  · rw [Bool.eq_false_iff]; intro ht
    have := (denseMono_iff σ4 (2 ^ j)).mp ht j hj (by simp); rw [h] at this; cases this
  · rw [denseMono_iff]; intro k _ hb
    obtain rfl : j = k := by simpa [Nat.testBit_two_pow] using hb
    exact h

private theorem denseMono_or {σ4 : Nat → Bool} {a b : Nat} :
    denseMono σ4 (a ||| b) = (denseMono σ4 a && denseMono σ4 b) := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, denseMono_iff, Nat.testBit_or, Bool.or_eq_true]
  exact ⟨fun h => ⟨fun j hj ha => h j hj (Or.inl ha), fun j hj hb => h j hj (Or.inr hb)⟩,
    fun ⟨ha, hb⟩ j hj h => h.elim (ha j hj) (hb j hj)⟩

public theorem denseTerm64_or_mul (σ4 : Nat → Bool) (a b : List (BitVec 64)) (i j : Nat) :
    (if denseMono σ4 (i ||| j) then a.getD i 0#64 * b.getD j 0#64 else 0#64) =
      denseTerm64 σ4 a i * denseTerm64 σ4 b j := by
  rw [denseMono_or]; unfold denseTerm64
  cases denseMono σ4 i <;> cases denseMono σ4 j <;> simp

public theorem range_foldl_add_succ {w : Nat} (f : Nat → BitVec w) (n : Nat) :
    (List.range (n + 1)).foldl (fun acc k => acc + f k) 0#w =
      (List.range n).foldl (fun acc k => acc + f k) 0#w + f n := by simp [List.range_succ]

private theorem range_foldl_add_congr {w : Nat} {f g : Nat → BitVec w} (n : Nat)
    (h : ∀ k < n, f k = g k) :
    (List.range n).foldl (fun acc k => acc + f k) 0#w =
      (List.range n).foldl (fun acc k => acc + g k) 0#w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range_foldl_add_succ, range_foldl_add_succ,
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem range_foldl_add_eq_zero {w : Nat} (f : Nat → BitVec w) (n : Nat)
    (h : ∀ k < n, f k = 0#w) :
    (List.range n).foldl (fun acc k => acc + f k) 0#w = 0#w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range_foldl_add_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n), BitVec.add_zero]

private theorem range_foldl_set_add {w : Nat} (f g : Nat → BitVec w) (n idx : Nat) (v : BitVec w)
    (hidx : idx < n) (heq : ∀ k < n, g k = if k = idx then f k + v else f k) :
    (List.range n).foldl (fun acc k => acc + g k) 0#w =
      (List.range n).foldl (fun acc k => acc + f k) 0#w + v := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [range_foldl_add_succ, range_foldl_add_succ]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hidx) with hlast | hlt
    · rw [range_foldl_add_congr m (fun k hk => by
        rw [heq k (Nat.lt_succ_of_lt hk), ite_eq_right (by omega)])]
      rw [heq m (Nat.lt_succ_self m), hlast, ite_eq_left rfl, BitVec.add_assoc]
    · rw [ih hlt (fun k hk => heq k (Nat.lt_succ_of_lt hk)),
        heq m (Nat.lt_succ_self m), ite_eq_right (by omega),
        BitVec.add_assoc, BitVec.add_comm v (f m), ← BitVec.add_assoc]

public theorem denseEval64_set_add (σ4 : Nat → Bool) (d : List (BitVec 64))
    {idx : Nat} (hidx : idx < 16) (hlen : 16 ≤ d.length) (v : BitVec 64) :
    denseEval64 σ4 (d.set idx (d.getD idx 0#64 + v)) =
      denseEval64 σ4 d + (if denseMono σ4 idx then v else 0#64) := by
  unfold denseEval64
  refine range_foldl_set_add _ _ 16 idx _ hidx fun k hk => ?_
  by_cases hki : k = idx
  · subst hki; simp only [denseTerm64, d_getD_set_eq d 0#64 _ (i := k) (by omega), ↓reduceIte]
    cases denseMono σ4 k <;> simp
  · simp only [denseTerm64, getD_set_ne d 0#64 _ hki, ite_eq_right hki]

public theorem denseEval64_zero (σ4 : Nat → Bool) (d : List (BitVec 64))
    (h : ∀ i < 16, d.getD i 0#64 = 0#64) : denseEval64 σ4 d = 0#64 := by
  refine range_foldl_add_eq_zero _ 16 fun k hk => ?_
  unfold denseTerm64; rw [h k hk]; cases denseMono σ4 k <;> rfl

private theorem range_foldl_one_nonzero {w : Nat} (f : Nat → BitVec w) (n idx : Nat)
    (hidx : idx < n) (h0 : ∀ k < n, k ≠ idx → f k = 0#w) :
    (List.range n).foldl (fun acc k => acc + f k) 0#w = f idx := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [range_foldl_add_succ]
    by_cases h : idx = n
    · subst h; rw [range_foldl_add_eq_zero _ idx (fun k hk => h0 k (by omega) (by omega)),
        BitVec.zero_add]
    · rw [ih (by omega) (fun k hk hne => h0 k (by omega) hne), h0 n (by omega) (by omega),
        BitVec.add_zero]

private theorem range_foldl_two_nonzero {w : Nat} (f : Nat → BitVec w) (n i1 i2 : Nat)
    (hi1 : i1 < n) (hi2 : i2 < n) (hne : i1 ≠ i2) (h0 : ∀ k < n, k ≠ i1 → k ≠ i2 → f k = 0#w) :
    (List.range n).foldl (fun acc k => acc + f k) 0#w = f i1 + f i2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [range_foldl_add_succ]
    by_cases h1 : i1 = n
    · subst h1; rw [range_foldl_one_nonzero f i1 i2 (by omega)
        (fun k hk hk2 => h0 k (by omega) (by omega) hk2), BitVec.add_comm]
    · by_cases h2 : i2 = n
      · subst h2; rw [range_foldl_one_nonzero f i2 i1 (by omega)
          (fun k hk hk1 => h0 k (by omega) hk1 (by omega))]
      · rw [ih (by omega) (by omega) (fun k hk => h0 k (by omega)), h0 n (by omega) (by omega)
          (by omega), BitVec.add_zero]

public theorem two_pow_lt_16 {j : Nat} (hj : j < 4) : 2 ^ j < 16 := by
  have : 2 ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega); omega

public theorem two_pow_ne_zero (j : Nat) : 2 ^ j ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))

public theorem denseEval64_lit_pos (σ4 : Nat → Bool) (d : List (BitVec 64)) {j : Nat} (hj : j < 4)
    (h1 : d.getD (2 ^ j) 0#64 = 1#64) (h0 : ∀ k < 16, k ≠ 2 ^ j → d.getD k 0#64 = 0#64) :
    denseEval64 σ4 d = if σ4 j then 1#64 else 0#64 := by
  unfold denseEval64
  rw [range_foldl_one_nonzero _ 16 (2 ^ j) (two_pow_lt_16 hj) (fun k hk hne => by
    unfold denseTerm64; rw [h0 k hk hne]; cases denseMono σ4 k <;> rfl)]
  simp only [denseTerm64, denseMono_two_pow σ4 hj, h1]

public theorem denseEval64_lit_neg (σ4 : Nat → Bool) (d : List (BitVec 64)) {j : Nat} (hj : j < 4)
    (hz : d.getD 0 0#64 = 1#64) (h1 : d.getD (2 ^ j) 0#64 = -1#64)
    (h0 : ∀ k < 16, k ≠ 0 → k ≠ 2 ^ j → d.getD k 0#64 = 0#64) :
    denseEval64 σ4 d = 1#64 - (if σ4 j then 1#64 else 0#64) := by
  unfold denseEval64
  rw [range_foldl_two_nonzero _ 16 0 (2 ^ j) (by decide) (two_pow_lt_16 hj)
    (two_pow_ne_zero j).symm (fun k hk hne0 hnej => by
      unfold denseTerm64; rw [h0 k hk hne0 hnej]; cases denseMono σ4 k <;> rfl)]
  simp only [denseTerm64, denseMono_zero, ↓reduceIte, hz, denseMono_two_pow σ4 hj, h1]
  cases σ4 j <;> simp [BitVec.sub_eq_add_neg]

/-! ## Monomial Slice, Permutation & Dcanon Pure Invariants -/

@[expose] public def slice5 (xs : List (BitVec 32)) (off : Nat) : List (BitVec 32) :=
  (List.range 5).map (fun r => xs.getD (off + r) 0#32)

public theorem slice5_getD (xs : List (BitVec 32)) (off r : Nat) (hr : r < 5) :
    (slice5 xs off).getD r 0#32 = xs.getD (off + r) 0#32 := by
  simp [slice5, List.getD_eq_getElem?_getD, hr]

public theorem slice5_eq_of_eq {xs1 xs2 : List (BitVec 32)} {off1 off2 : Nat}
    (h : ∀ r < 5, xs1.getD (off1 + r) 0#32 = xs2.getD (off2 + r) 0#32) :
    slice5 xs1 off1 = slice5 xs2 off2 := by
  apply List.ext_getElem <;> simp [slice5]; intro r hr; exact h r hr

public theorem symListAt_congr_slice5 {xs1 xs2 : List (BitVec 32)} {off1 off2 : Nat}
    (hs : slice5 xs1 off1 = slice5 xs2 off2) (hle : (xs1.getD off1 0#32).toNat ≤ 4) :
    symListAt xs1 off1 = symListAt xs2 off2 := by
  have h0 : xs1.getD off1 0#32 = xs2.getD off2 0#32 := by
    have := congrArg (fun l => l.getD 0 0#32) hs
    rw [slice5_getD _ _ 0 (by decide), slice5_getD _ _ 0 (by decide)] at this
    simpa using this
  have h0n : (xs2.getD off2 0#32).toNat = (xs1.getD off1 0#32).toNat :=
    congrArg BitVec.toNat h0.symm
  simp only [symListAt, h0]; apply List.map_congr_left
  intro r hr; rw [List.mem_range] at hr
  have h1 := congrArg (fun l => l.getD (1 + r) 0#32) hs
  rw [slice5_getD _ _ (1 + r) (by omega), slice5_getD _ _ (1 + r) (by omega)] at h1
  rw [Nat.add_assoc, Nat.add_assoc off2, h1]

public theorem symListAt_congr_eq {xs1 xs2 : List (BitVec 32)} {off1 off2 : Nat}
    (h : ∀ r < 5, xs1.getD (off1 + r) 0#32 = xs2.getD (off2 + r) 0#32)
    (hle : (xs2.getD off2 0#32).toNat ≤ 4) :
    symListAt xs1 off1 = symListAt xs2 off2 :=
  (symListAt_congr_slice5 (slice5_eq_of_eq h).symm hle).symm

public theorem symListAt_drop_take5 {xs : List (BitVec 32)} {off : Nat}
    (hoff : off + 5 ≤ xs.length) (hle : (xs.getD off 0#32).toNat ≤ 4) :
    symListAt ((xs.drop off).take 5) 0 = symListAt xs off := by
  refine symListAt_congr_slice5 (slice5_eq_of_eq fun r hr => ?_) ?_
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.zero_add,
      ite_eq_left (by omega : r < 5), List.getElem?_drop, List.getElem?_eq_getElem (by omega),
      Option.getD_some, d_getD_eq_getElem xs 0#32 (by omega)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by decide),
      List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← d_getD_eq_getElem xs 0#32 (by omega)]
    exact hle

public theorem monoSliceOk_drop_take5 {xs : List (BitVec 32)} {off : Nat}
    (hoff : off + 5 ≤ xs.length) (hle : (xs.getD off 0#32).toNat ≤ 4) :
    MonoSliceOk ((xs.drop off).take 5) 0 ((xs.drop off).take 5).length := by
  have hlen : ((xs.drop off).take 5).length = 5 := by
    rw [List.length_take_of_le]; rw [List.length_drop]; omega
  refine ⟨by rw [hlen]; decide, ?_⟩
  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by decide),
    List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega), Option.getD_some,
    ← d_getD_eq_getElem xs 0#32 (by omega), Nat.add_zero]
  omega

public theorem monoSliceOk_of_le4 {xs : List (BitVec 32)} {off bound : Nat}
    (hle : (xs.getD off 0#32).toNat ≤ 4) (hb : off + 5 ≤ bound) : MonoSliceOk xs off bound :=
  ⟨by omega, by omega⟩

public theorem gsyMOff_getD (i : Nat) (hi : i < 16) : (gsyMOff.getD i 0#32).toNat = 5 * i := by
  simp only [gsyMOff, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range, hi, Option.map_some, Option.getD_some]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem monoValL_eq_denseMono (σ : Nat → Bool) (vs gsy : List (BitVec 32))
    (off mask : Nat) (hmem : ∀ z, z ∈ symListAt gsy off ↔
      ∃ j < 4, mask.testBit j = true ∧ (vs.getD j 0#32).toNat = z) :
    monoValL σ (symListAt gsy off) = denseMono (fun j => σ (vs.getD j 0#32).toNat) mask := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [monoValL_eq_decide, decide_eq_true_eq, denseMono_iff]
  exact ⟨fun h j hj hb => h _ ((hmem _).mpr ⟨j, hj, hb, rfl⟩), fun h z hz => by
    obtain ⟨j, hj, hb, rfl⟩ := (hmem z).mp hz; exact h j hj hb⟩

public theorem polyEval_eq_of_perm (nOut : Nat) (σ : Nat → Bool)
    (gsy1 gsy2 : List (BitVec 32)) (gcl1 gch1 gcl2 gch2 : List (BitVec 64)) (n : Nat) (hn : n ≤ 16)
    (hp : ((List.range n).map (fun t =>
        (symListAt gsy1 (5 * t), gcl1.getD t 0#64, gch1.getD t 0#64))).Perm
      ((List.range n).map (fun t =>
        (symListAt gsy2 (5 * t), gcl2.getD t 0#64, gch2.getD t 0#64)))) :
    polyEval nOut σ gsy1 gsyMOff gcl1 gch1 n = polyEval nOut σ gsy2 gsyMOff gcl2 gch2 n := by
  let f : List Nat × BitVec 64 × BitVec 64 → BitVec nOut := fun ⟨syms, lo, hi⟩ =>
    if monoValL σ syms then coeff128 nOut lo hi else 0#nOut
  have h1 : ∀ gsy gcl gch k, k ≤ 16 → polyEval nOut σ gsy gsyMOff gcl gch k =
      ((List.range k).map (fun t =>
        (symListAt gsy (5 * t), gcl.getD t 0#64, gch.getD t 0#64))).foldl
        (fun acc x => acc + f x) 0#nOut := fun gsy gcl gch k hk => by
    simp only [polyEval, polyEvalRange, Nat.zero_add, List.foldl_map]
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, ih (by omega)]
      simp only [termEval, gsyMOff_getD m (by omega), f]
  rw [h1 gsy1 gcl1 gch1 n hn, h1 gsy2 gcl2 gch2 n hn]; exact foldl_add_perm f hp

public theorem polyEvalRange_combine_raw (nOut : Nat) (σ : Nat → Bool)
    (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64)) (i m : Nat) (him : i + m ≤ 16)
    (hsym : ∀ d < m, symListAt gsy (5 * (i + d)) = symListAt gsy (5 * i)) :
    polyEvalRange nOut σ gsy gsyMOff gcl gch i m =
      if monoValL σ (symListAt gsy (5 * i)) then
        (List.range m).foldl (fun acc d =>
          acc + coeff128 nOut (gcl.getD (i + d) 0#64) (gch.getD (i + d) 0#64)) 0#nOut
      else 0#nOut := by
  induction m with
  | zero => rw [polyEvalRange_zero, List.range_zero, List.foldl_nil]; cases monoValL σ _ <;> rfl
  | succ m ih =>
    rw [polyEvalRange_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (by omega) (fun d hd => hsym d (by omega))]
    simp only [termEval, gsyMOff_getD (i + m) (by omega), hsym m (Nat.lt_succ_self m)]
    cases monoValL σ (symListAt gsy (5 * i)) <;> simp

@[expose] public def DcanonTermInv (s : ArCtxState) (gsy : List (BitVec 32)) (n : Nat) : Prop :=
  n ≤ 16 ∧
  (∀ i < n, MonoSliceOk gsy (5 * i) 80 ∧ (gsy.getD (5 * i) 0#32).toNat ≤ 4 ∧
    ∀ sym ∈ symListAt gsy (5 * i), ∃ j < 4, sym = (s.g_vs.getD j 0#32).toNat) ∧
  (∀ i < n, MonoSorted gsy (5 * i))

@[expose] public def Copy5Inv (gsy0 gsy : List (BitVec 32)) (dst src k : Nat) : Prop :=
  k ≤ 5 ∧ gsy.length = gsy0.length ∧ (∀ r < k, gsy.getD (dst + r) 0#32 = gsy0.getD (src + r) 0#32) ∧
  (∀ idx, (idx < dst ∨ dst + 5 ≤ idx) → gsy.getD idx 0#32 = gsy0.getD idx 0#32) ∧
  (dst = src → ∀ r, k ≤ r → r < 5 → gsy.getD (dst + r) 0#32 = gsy0.getD (dst + r) 0#32)

public theorem copy5Inv_init (gsy0 : List (BitVec 32)) (dst src : Nat) :
    Copy5Inv gsy0 gsy0 dst src 0 :=
  ⟨Nat.zero_le 5, rfl, fun _ hr => absurd hr (Nat.not_lt_zero _),
    fun _ _ => rfl, fun _ _ _ _ => rfl⟩

public theorem copy5Inv_step {gsy0 gsy : List (BitVec 32)} {dst src k : Nat}
    (h : Copy5Inv gsy0 gsy dst src k) (hk : k < 5)
    (hd : dst + 5 ≤ gsy.length) (hs : src + 5 ≤ gsy.length)
    (hdisj : dst = src ∨ dst + 5 ≤ src ∨ src + 5 ≤ dst) :
    Copy5Inv gsy0 (gsy.set (dst + k) (gsy.getD (src + k) 0#32)) dst src (k + 1) := by
  rcases h with ⟨_, hlen, hdone, hout, hsame⟩
  have hval : gsy.getD (src + k) 0#32 = gsy0.getD (src + k) 0#32 := by
    rcases hdisj with rfl | hlt | hlt
    · exact hsame rfl k (Nat.le_refl _) hk
    · exact hout (src + k) (Or.inr (by omega))
    · exact hout (src + k) (Or.inl (by omega))
  refine ⟨by omega, by simp [hlen], fun r hr => ?_, fun idx hidx => ?_, fun hds r hr1 hr2 => ?_⟩
  · by_cases hrk : r = k
    · subst hrk; rw [d_getD_set_eq gsy 0#32 _ (by omega), hval]
    · rw [getD_set_ne gsy 0#32 _ (by omega)]; exact hdone r (by omega)
  · rw [getD_set_ne gsy 0#32 _ (by omega)]; exact hout idx hidx
  · rw [getD_set_ne gsy 0#32 _ (by omega)]; exact hsame hds r (by omega) hr2

public theorem copy5Inv_slice5 {gsy0 gsy : List (BitVec 32)} {dst src : Nat}
    (h : Copy5Inv gsy0 gsy dst src 5) : slice5 gsy dst = slice5 gsy0 src :=
  slice5_eq_of_eq h.2.2.1

public theorem range_map_swap_perm {α : Type _} (f g : Nat → α) (n j : Nat)
    (hj0 : 0 < j) (hjn : j < n) (hf1 : g (j - 1) = f j) (hf2 : g j = f (j - 1))
    (hother : ∀ t < n, t ≠ j - 1 → t ≠ j → g t = f t) :
    ((List.range n).map g).Perm ((List.range n).map f) := by
  have hsplit : ∀ k, k ≤ n → ∀ h : Nat → α, (List.range n).map h =
        (List.range k).map h ++ (List.range (n - k)).map (fun d => h (k + d)) :=
    fun k hk h => by
      rw [show n = k + (n - k) by omega, List.range_add, List.map_append, List.map_map]
      simp [Function.comp_def]
  have htail : ∀ h : Nat → α, (List.range (n - (j - 1))).map (fun d => h (j - 1 + d)) =
      h (j - 1) :: h j :: (List.range (n - (j + 1))).map (fun d => h (j + 1 + d)) := fun h => by
    rw [show n - (j - 1) = 2 + (n - (j + 1)) by omega, List.range_add, List.map_append]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, Nat.add_zero, show j - 1 + 1 = j by omega, List.map_map, Function.comp_def,
      show ∀ x, j - 1 + (2 + x) = j + 1 + x by intro x; omega]
  rw [hsplit (j - 1) (by omega) f, hsplit (j - 1) (by omega) g, htail f, htail g, hf1, hf2]
  have hp1 : (List.range (j - 1)).map g = (List.range (j - 1)).map f :=
    List.map_congr_left fun t ht => hother t (by rw [List.mem_range] at ht; omega)
      (by rw [List.mem_range] at ht; omega) (by rw [List.mem_range] at ht; omega)
  have hp2 : (List.range (n - (j + 1))).map (fun d => g (j + 1 + d)) =
      (List.range (n - (j + 1))).map (fun d => f (j + 1 + d)) :=
    List.map_congr_left fun d hd => hother (j + 1 + d) (by rw [List.mem_range] at hd; omega)
      (by rw [List.mem_range] at hd; omega) (by rw [List.mem_range] at hd; omega)
  rw [hp1, hp2]; exact List.Perm.append_left _ (List.Perm.swap _ _ _)

@[expose] public def Phase1MaskInv (s : ArCtxState) (d : List (BitVec 64))
    (gsy0 gsy : List (BitVec 32)) (gcl0 gcl gch0 gch : List (BitVec 64)) (n mask : Nat) : Prop :=
  n ≤ mask ∧ gsy.length = gsy0.length ∧ gcl.length = gcl0.length ∧ gch.length = gch0.length ∧
  DcanonTermInv s gsy n ∧ ∀ σ : Nat → Bool, polyEval s.modW σ gsy gsyMOff gcl gch n =
    (List.range mask).foldl (fun acc msk =>
      acc + if denseMono (fun j => σ (s.g_vs.getD j 0#32).toNat) msk then
        BitVec.ofInt s.modW (d.getD msk 0#64).toInt else 0#(s.modW))
      0#(s.modW)

public theorem phase1MaskInv_step_zero {s : ArCtxState} {d : List (BitVec 64)}
    {gsy0 gsy : List (BitVec 32)} {gcl0 gcl gch0 gch : List (BitVec 64)} {n mask : Nat}
    (h : Phase1MaskInv s d gsy0 gsy gcl0 gcl gch0 gch n mask)
    (hz : BitVec.ofInt s.modW (d.getD mask 0#64).toInt = 0#(s.modW)) :
    Phase1MaskInv s d gsy0 gsy gcl0 gcl gch0 gch n (mask + 1) := by
  rcases h with ⟨hn, h1, h2, h3, hinv, hev⟩; refine ⟨by omega, h1, h2, h3, hinv, fun σ => ?_⟩
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hev σ, hz]
  cases denseMono (fun j => σ (s.g_vs.getD j 0#32).toNat) mask <;> simp

@[expose] public def Phase1JInv (s : ArCtxState) (gsy0 gsy1 gsy : List (BitVec 32))
    (n mask j len : Nat) : Prop :=
  j ≤ 4 ∧ len ≤ j ∧ gsy.length = gsy0.length ∧
  (∀ idx, (idx < 5 * n + 1 ∨ 5 * n + 5 ≤ idx) → gsy.getD idx 0#32 = gsy1.getD idx 0#32) ∧
  (∀ z, (∃ r < len, (gsy.getD (5 * n + 1 + r) 0#32).toNat = z) ↔
    (∃ b < j, mask.testBit b = true ∧ (s.g_vs.getD b 0#32).toNat = z)) ∧
  ((List.range len).map (fun r => (gsy.getD (5 * n + 1 + r) 0#32).toNat)).Pairwise (· < ·)

public theorem phase1JInv_skip {s : ArCtxState} {gsy0 gsy1 gsy : List (BitVec 32)}
    {n mask j len : Nat} (h : Phase1JInv s gsy0 gsy1 gsy n mask j len)
    (hj4 : j < 4) (hnbit : mask.testBit j = false) :
    Phase1JInv s gsy0 gsy1 gsy n mask (j + 1) len := by
  rcases h with ⟨_, hlen, hgl, hout, hmem, hpair⟩
  refine ⟨by omega, by omega, hgl, hout, fun z => ?_, hpair⟩
  rw [hmem z]
  refine ⟨fun ⟨b, hb, hbt, hbz⟩ => ⟨b, by omega, hbt, hbz⟩, fun ⟨b, hb, hbt, hbz⟩ => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hb) with rfl | hblt
  · rw [hnbit] at hbt; cases hbt
  · exact ⟨b, hblt, hbt, hbz⟩

public theorem phase1JInv_dup {s : ArCtxState} {gsy0 gsy1 gsy : List (BitVec 32)}
    {n mask j len q : Nat} (h : Phase1JInv s gsy0 gsy1 gsy n mask j len)
    (hj4 : j < 4) (hbit : mask.testBit j = true) (hq1 : 1 ≤ q) (hqlen : q ≤ len)
    (heq : gsy.getD (5 * n + q) 0#32 = s.g_vs.getD j 0#32) :
    Phase1JInv s gsy0 gsy1 gsy n mask (j + 1) len := by
  rcases h with ⟨_, hlen, hgl, hout, hmem, hpair⟩
  refine ⟨by omega, by omega, hgl, hout, fun z => ?_, hpair⟩
  refine ⟨fun ⟨r, hr, hrz⟩ => ?_, fun ⟨b, hb, hbt, hbz⟩ => ?_⟩
  · obtain ⟨b, hb, hbt, hbz⟩ := (hmem z).mp ⟨r, hr, hrz⟩; exact ⟨b, by omega, hbt, hbz⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hb) with rfl | hblt
    · refine ⟨q - 1, by omega, ?_⟩
      rw [show 5 * n + 1 + (q - 1) = 5 * n + q by omega, heq, hbz]
    · exact (hmem z).mpr ⟨b, hblt, hbt, hbz⟩

private theorem bv64_sw_mul5_add_eq {x k : BitVec 32} (hx : x.toNat < 16) (hk : k.toNat < 5) :
    (BitVec.setWidth 64 (5 * x + k)).toNat = 5 * x.toNat + k.toNat := by
  rw [bv64_sw_toNat, BitVec.toNat_add, BitVec.toNat_mul, show (5 : BitVec 32).toNat = 5 from rfl,
    Nat.mod_eq_of_lt (by omega : 5 * x.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 5 * x.toNat + k.toNat < 2 ^ 32)]

private theorem bv64_sw_mul5_add_lt {x k : BitVec 32} {len : Nat}
    (hx : x.toNat < 16) (hk : k.toNat < 5) (hlen : 85 ≤ len) :
    (BitVec.setWidth 64 (5 * x + k)).toNat < len := by rw [bv64_sw_mul5_add_eq hx hk]; omega

end LeanQbe.T.Examples.Arisca.Proofs.Driver
