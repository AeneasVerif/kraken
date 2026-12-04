/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# Shared `lcnf_nat_to_str` Helpers & Factored AST Pieces (`Runtime.Proofs.Strings.L4dHelpers`)

Pure arithmetic, decimal-digit, MPZ-limb, heap/array/byte accessor lemmas, FrameCalc adapters,
and factored AST sub-expressions for `lcnf_nat_to_str`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public theorem msep_left_comm (p q r : Mem 64 → Prop) : p ⋆ (q ⋆ r) = q ⋆ (p ⋆ r) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm p q, Std.ExtHashMap.sep_assoc]

/-! ## 1. Pure Arithmetic, Decimal-Digit, MPZ-Limb, and Heap Helpers -/

public theorem bv64_toNat_ofNat_lt4 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_and_mask32 {a : BitVec 64} :
    (a &&& 4294967295#64).toNat = a.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem bv64_ushiftRight32 {a : BitVec 64} : (a >>> 32).toNat = a.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv64_pack32_toNat {hi lo : BitVec 64}
    (hhi : hi.toNat < 2 ^ 32) (hlo : lo.toNat < 2 ^ 32) :
    ((hi <<< 32) ||| lo).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  have hdisj : ((hi <<< 32) &&& lo) = 0#64 := by
    ext i hi_lt
    simp only [BitVec.getElem_and, BitVec.getElem_zero, Bool.and_eq_false_iff,
      BitVec.getElem_shiftLeft]
    by_cases h : i < 32
    · left; simp [h]
    · right
      rw [← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmod1 : (hi.toNat * 2 ^ 32) % 2 ^ 64 = hi.toNat * 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod1, Nat.mod_eq_of_lt (by omega)]

public theorem bv64_pack32_low {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) :
    ((a ||| (b <<< 32)) &&& 4294967295#64) = a := by
  ext i hi_lt
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
  by_cases h : i < 32
  · have hm : (4294967295#64)[i] = true := by
      rw [← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat,
        show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp [h]
    simp [h, hm]
  · have hm : (4294967295#64)[i] = false := by
      rw [← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat,
        show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp [h]
    have ha0 : a[i] = false := by
      rw [← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hm, ha0]

private theorem bv64_pack32_high {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    ((a ||| (b <<< 32)) >>> 32) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm, bv64_ushiftRight32, bv64_pack32_toNat hb ha]
  omega

private theorem align8_mono {a b : Nat} (h : a ≤ b) : align8 a ≤ align8 b := by
  unfold align8; exact Nat.mul_le_mul_right 8 (Nat.div_le_div_right (by omega))

public theorem align8_mod8 (n : Nat) : align8 n % 8 = 0 := by
  unfold align8; exact Nat.mul_mod_left _ 8

public theorem strAllocBytes_mono4 {a b : Nat} (h : a ≤ b) :
    strAllocBytes a ≤ strAllocBytes b := by
  unfold strAllocBytes; exact align8_mono (by omega)

public theorem natDigitsRev_zero : natDigitsRev 0 = [] := by
  rw [natDigitsRev.eq_def]; simp

public theorem natDigitsRev_ne {n : Nat} (hn : n ≠ 0) :
    natDigitsRev n = UInt8.ofNat (48 + n % 10) :: natDigitsRev (n / 10) := by
  rw [natDigitsRev.eq_def, dite_eq_right hn]

public theorem natDigitsRev_length_pos {n : Nat} (hn : 0 < n) :
    1 ≤ (natDigitsRev n).length := by
  rw [natDigitsRev_ne (by omega)]; simp

public theorem natDigitsRev_length_le {k n : Nat} (hk : n < 10 ^ k) :
    (natDigitsRev n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hk
    subst hn0
    rw [natDigitsRev_zero]
    simp
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; rw [natDigitsRev_zero]; simp
    · have hlt : n / 10 < 10 ^ k :=
        Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hk; omega)
      rw [natDigitsRev_ne hn]
      simp only [List.length_cons]
      exact Nat.succ_le_succ (ih hlt)

public theorem pow2_63_lt_pow10_19 : 2 ^ 63 < 10 ^ 19 := by decide
private theorem pow2_64_lt_pow10_20 : 2 ^ 64 < 10 ^ 20 := by decide

public theorem pow_64_lt_pow10_20 {k : Nat} (hk : 0 < k) :
    (2 ^ 64) ^ k < (10 ^ 20) ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => exact pow2_64_lt_pow10_20
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : (2 ^ 64) ^ (k + 1) * 2 ^ 64 < (10 ^ 20) ^ (k + 1) * 2 ^ 64 :=
        Nat.mul_lt_mul_of_pos_right (ih (Nat.succ_pos _)) (by decide)
      have h2 : (10 ^ 20) ^ (k + 1) * 2 ^ 64 < (10 ^ 20) ^ (k + 1) * 10 ^ 20 :=
        Nat.mul_lt_mul_of_pos_left pow2_64_lt_pow10_20 (Nat.pow_pos (by decide))
      exact Nat.lt_trans h1 h2

public theorem natDigitsRev_take_step {val v : Nat} {dlen : Nat}
    (hv : 0 < v) (hpref : (natDigitsRev val).take dlen ++ natDigitsRev v = natDigitsRev val) :
    (h1 : dlen < (natDigitsRev val).length) →
      (natDigitsRev val)[dlen] = UInt8.ofNat (48 + v % 10) ∧
        (natDigitsRev val).take (dlen + 1) ++ natDigitsRev (v / 10) = natDigitsRev val := by
  intro h1
  have hrev := natDigitsRev_ne (by omega : v ≠ 0)
  rw [hrev] at hpref
  have htakeLen : ((natDigitsRev val).take dlen).length = dlen :=
    List.length_take_of_le (Nat.le_of_lt h1)
  have hget : (natDigitsRev val)[dlen] = UInt8.ofNat (48 + v % 10) := by
    have hidx : (natDigitsRev val)[dlen] =
        ((natDigitsRev val).take dlen ++
          UInt8.ofNat (48 + v % 10) :: natDigitsRev (v / 10))[dlen]'(by
            rw [hpref]; exact h1) := by
      congr 1; exact hpref.symm
    rw [hidx, List.getElem_append_right (by omega)]
    simp [htakeLen]
  refine ⟨hget, ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem h1]
  simp only [Option.toList_some, List.append_assoc, List.cons_append, List.nil_append]
  rw [hget]
  exact hpref

public theorem mpzLimbsVal_nil : mpzLimbsVal [] = 0 := rfl

private theorem mpzLimbsVal_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    mpzLimbsVal (x :: xs) = x.toNat + 2 ^ 64 * mpzLimbsVal xs := rfl

private theorem mpzLimbsVal_append_singleton (xs : List (BitVec 64)) (x : BitVec 64) :
    mpzLimbsVal (xs ++ [x]) = mpzLimbsVal xs + (2 ^ 64) ^ xs.length * x.toNat := by
  induction xs with
  | nil => simp [mpzLimbsVal]
  | cons y ys ih =>
    simp only [List.cons_append, mpzLimbsVal_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_add, Nat.pow_succ (2 ^ 64), Nat.mul_comm ((2 ^ 64) ^ ys.length) (2 ^ 64),
      ← Nat.mul_assoc, Nat.add_assoc]

public theorem mpzLimbsVal_lt_pow (xs : List (BitVec 64)) :
    mpzLimbsVal xs < (2 ^ 64) ^ xs.length := by
  induction xs with
  | nil => simp [mpzLimbsVal]
  | cons x xs ih =>
    simp only [mpzLimbsVal_cons, List.length_cons]
    have hx : x.toNat < 2 ^ 64 := x.isLt
    have hpos : 1 ≤ (2 ^ 64) ^ xs.length := Nat.pow_pos (by decide)
    have hmul : 2 ^ 64 * mpzLimbsVal xs ≤ 2 ^ 64 * ((2 ^ 64) ^ xs.length - 1) :=
      Nat.mul_le_mul_left (2 ^ 64) (Nat.le_pred_of_lt ih)
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm (2 ^ 64) ((2 ^ 64) ^ xs.length),
      ← Nat.pow_succ (2 ^ 64)] at hmul
    have hge : 2 ^ 64 ≤ (2 ^ 64) ^ (xs.length + 1) := by
      rw [Nat.pow_succ (2 ^ 64)]
      exact Nat.le_mul_of_pos_left (2 ^ 64) hpos
    omega

public theorem list_take_succ_append4 {α : Type _} (xs : List α) {k : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ xs.length) :
    List.take k xs = List.take (k - 1) xs ++ [xs[k - 1]] := by
  have hk' : k - 1 < xs.length := by omega
  have heq : k = (k - 1) + 1 := by omega
  conv => lhs; rw [heq, List.take_add_one]
  rw [List.getElem?_eq_getElem hk']
  simp only [Option.toList_some]

public theorem mpzLimbsVal_pos_of_last_ne {xs : List (BitVec 64)} {k : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ xs.length) (hne : xs[k - 1] ≠ 0#64) :
    0 < mpzLimbsVal (List.take k xs) := by
  rw [list_take_succ_append4 xs hk1 hk2, mpzLimbsVal_append_singleton]
  have hnz : 0 < (xs[k - 1]).toNat :=
    Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hmul := Nat.mul_pos
    (Nat.pow_pos (by decide) : 1 ≤ (2 ^ 64) ^ (List.take (k - 1) xs).length) hnz
  omega

public theorem trimZeroLimbsLen_val (xs : List (BitVec 64)) (k : Nat) :
    mpzLimbsVal (List.take (trimZeroLimbsLen xs k) xs) = mpzLimbsVal (List.take k xs) := by
  induction k with
  | zero => rw [trimZeroLimbsLen.eq_1]
  | succ k ih =>
    rw [trimZeroLimbsLen.eq_2]
    by_cases h : xs.getD k 0#64 = 0#64
    · rw [ite_eq_left h, ih]
      by_cases hlt : k < xs.length
      · have hxk : xs[k] = 0#64 := by
          have hgetD : xs.getD k 0#64 = xs[k] := by simp [List.getD, hlt]
          rw [← hgetD, h]
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]
        simp only [Option.toList_some]
        rw [mpzLimbsVal_append_singleton, hxk]
        simp
      · have hle : xs.length ≤ k := Nat.le_of_not_lt hlt
        rw [List.take_of_length_le (Nat.le_trans hle (Nat.le_succ k)),
          List.take_of_length_le hle]
    · rw [ite_eq_right h]

public theorem trimZeroLimbsLen_last_ne (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) (hpos : 0 < trimZeroLimbsLen xs k) :
    ∀ {c}, c = trimZeroLimbsLen xs k → c ≤ xs.length ∧ (0 < c) ∧
      ∃ hlt : c - 1 < xs.length, xs[c - 1]'hlt ≠ 0#64 := by
  induction k with
  | zero =>
    intro c hc
    rw [trimZeroLimbsLen.eq_1] at hc hpos
    omega
  | succ k ih =>
    intro c hc
    rw [trimZeroLimbsLen.eq_2] at hc hpos
    by_cases h : xs.getD k 0#64 = 0#64
    · rw [ite_eq_left h] at hc hpos
      exact ih (by omega) hpos hc
    · rw [ite_eq_right h] at hc
      subst hc
      have hlt : k + 1 - 1 < xs.length := by omega
      refine ⟨hk, by omega, hlt, ?_⟩
      simp only [Nat.add_sub_cancel]
      have hgetD : xs.getD k 0#64 = xs[k] := by
        simp [List.getD, List.getElem?_eq_getElem (by omega : k < xs.length)]
      rwa [← hgetD]

public theorem list_take_set_of_le4 {α : Type _} (xs : List α) {i j : Nat} (v : α)
    (hle : i ≤ j) : List.take i (xs.set j v) = List.take i xs := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]
  · intro idx h1 h2
    have hidx : idx < i := by simp only [List.length_take] at h2; omega
    simp only [List.getElem_take]
    rw [List.getElem_set_ne (by omega)]

private theorem list_drop_take_set_succ {xs : List (BitVec 64)} {k len : Nat}
    (w : BitVec 64) (hk1 : 1 ≤ k) (hk2 : k ≤ len) (hlen : len ≤ xs.length) :
    List.drop (k - 1) (List.take len (xs.set (k - 1) w)) =
      w :: List.drop k (List.take len xs) := by
  have hlen1 : (List.take len (xs.set (k - 1) w)).length = len := by
    rw [List.length_take, List.length_set]; exact Nat.min_eq_left hlen
  have hlen2 : (List.take len xs).length = len := List.length_take_of_le hlen
  apply List.ext_getElem
  · simp only [List.length_drop, hlen1, hlen2, List.length_cons]
    omega
  · intro idx h1 h2
    cases idx with
    | zero =>
      simp only [List.getElem_drop, Nat.add_zero, List.getElem_take, List.getElem_cons_zero]
      have hkl : k - 1 < (xs.set (k - 1) w).length := by rw [List.length_set]; omega
      rw [List.getElem_set_self hkl]
    | succ m =>
      simp only [List.getElem_cons_succ, List.getElem_drop, List.getElem_take]
      have hm : k + m < len := by
        simp only [List.length_drop, hlen2, List.length_cons] at h2
        omega
      have hidx : k - 1 + (m + 1) = k + m := by omega
      have hset : (xs.set (k - 1) w)[k - 1 + (m + 1)]'(by rw [List.length_set]; omega) =
          xs[k + m]'(by omega) := by
        rw [List.getElem_set_ne (by omega)]
        simp only [hidx]
      exact hset

public theorem u32_split_div10_step (remIn hi lo : Nat)
    (hrem : remIn < 10) (hhi : hi < 2 ^ 32) (hlo : lo < 2 ^ 32) :
    (remIn * 2 ^ 32 + hi) / 10 < 2 ^ 32 ∧
      ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) / 10 < 2 ^ 32 ∧
      ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) % 10 < 10 ∧
      remIn * 2 ^ 64 + (hi * 2 ^ 32 + lo) =
        10 * ((remIn * 2 ^ 32 + hi) / 10 * 2 ^ 32 +
          ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) / 10) +
          ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) % 10 := by
  have hc1 : remIn * 2 ^ 32 + hi < 10 * 2 ^ 32 := by omega
  have hq1 : (remIn * 2 ^ 32 + hi) / 10 < 2 ^ 32 := Nat.div_lt_of_lt_mul hc1
  have hr1 : (remIn * 2 ^ 32 + hi) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hm1 : (remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 ≤ 9 * 2 ^ 32 :=
    Nat.mul_le_mul_right (2 ^ 32) (Nat.le_pred_of_lt hr1)
  have hc2 : (remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo < 10 * 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hm1 hlo) (by decide)
  have hq2 : ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) / 10 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul hc2
  have hr2 : ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) % 10 < 10 := Nat.mod_lt _ (by decide)
  refine ⟨hq1, hq2, hr2, ?_⟩
  have hdiv1 := Nat.div_add_mod (remIn * 2 ^ 32 + hi) 10
  have hdiv2 := Nat.div_add_mod ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) 10
  have h2 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  calc remIn * 2 ^ 64 + (hi * 2 ^ 32 + lo)
      = (remIn * 2 ^ 32 + hi) * 2 ^ 32 + lo := by
          rw [h2, ← Nat.mul_assoc, Nat.add_mul, Nat.add_assoc]
    _ = (10 * ((remIn * 2 ^ 32 + hi) / 10) + (remIn * 2 ^ 32 + hi) % 10) * 2 ^ 32 + lo := by
          rw [hdiv1]
    _ = 10 * ((remIn * 2 ^ 32 + hi) / 10 * 2 ^ 32) +
          ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    _ = 10 * ((remIn * 2 ^ 32 + hi) / 10 * 2 ^ 32) +
          (10 * (((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) / 10) +
            ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) % 10) := by
          rw [hdiv2]
    _ = 10 * ((remIn * 2 ^ 32 + hi) / 10 * 2 ^ 32 +
          ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) / 10) +
          ((remIn * 2 ^ 32 + hi) % 10 * 2 ^ 32 + lo) % 10 := by
          rw [← Nat.add_assoc, ← Nat.mul_add]

public theorem mpz_div10_invariant_step {xs : List (BitVec 64)} {k len remIn r2 V : Nat}
    (w : BitVec 64) (hk1 : 1 ≤ k) (hk2 : k ≤ len) (hlen : len ≤ xs.length)
    (hstep : remIn * 2 ^ 64 + (xs[k - 1]'(by omega)).toNat = 10 * w.toNat + r2)
    (hinv : mpzLimbsVal (List.take k xs) +
      (2 ^ 64) ^ k * (10 * mpzLimbsVal (List.drop k (List.take len xs)) + remIn) = V) :
    let xs' := xs.set (k - 1) w
    mpzLimbsVal (List.take (k - 1) xs') +
      (2 ^ 64) ^ (k - 1) * (10 * mpzLimbsVal (List.drop (k - 1) (List.take len xs')) + r2) =
      V := by
  intro xs'
  rw [list_take_set_of_le4 xs w (by omega), list_drop_take_set_succ w hk1 hk2 hlen,
    mpzLimbsVal_cons]
  rw [list_take_succ_append4 xs hk1 (by omega), mpzLimbsVal_append_singleton] at hinv
  have hpow : (2 ^ 64) ^ k = (2 ^ 64) ^ (k - 1) * 2 ^ 64 := by
    rw [← Nat.pow_succ (2 ^ 64), show (k - 1).succ = k by omega]
  rw [List.length_take_of_le (by omega), hpow] at hinv
  have hdist :
      10 * (w.toNat + 2 ^ 64 * mpzLimbsVal (List.drop k (List.take len xs))) + r2 =
        (10 * w.toNat + r2) +
          2 ^ 64 * (10 * mpzLimbsVal (List.drop k (List.take len xs))) := by
    omega
  rw [hdist, ← hstep]
  have hm1 : (2 ^ 64) ^ (k - 1) * (remIn * 2 ^ 64 + (xs[k - 1]'(by omega)).toNat +
      2 ^ 64 * (10 * mpzLimbsVal (List.drop k (List.take len xs)))) =
      (2 ^ 64) ^ (k - 1) * (xs[k - 1]'(by omega)).toNat +
        (2 ^ 64) ^ (k - 1) * 2 ^ 64 *
          (10 * mpzLimbsVal (List.drop k (List.take len xs)) + remIn) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
      show (2 ^ 64) ^ (k - 1) * (remIn * 2 ^ 64) = (2 ^ 64) ^ (k - 1) * 2 ^ 64 * remIn by
        rw [Nat.mul_comm remIn (2 ^ 64), Nat.mul_assoc],
      ← Nat.mul_assoc ((2 ^ 64) ^ (k - 1)) (2 ^ 64)]
    omega
  rw [hm1]; omega

public theorem mpz_div10_exit_eq {q r V : Nat} (hr : r < 10) (h : 10 * q + r = V) :
    r = V % 10 ∧ q = V / 10 := by omega

public theorem lcnfHeap_addr_uniq {objs : List LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    {o1 o2 : LcnfObj} {a : BitVec 64} (hm : (lcnfHeap objs ⋆ R) m)
    (h1 : o1 ∈ objs) (ha1 : o1.addr = a) (h2 : o2 ∈ objs) (ha2 : o2.addr = a) :
    o1 = o2 := by
  obtain ⟨i1, hi1, he1⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨i2, hi2, he2⟩ := List.mem_iff_getElem.mp h2
  by_cases hlt : i1 < i2
  · exact absurd (by rw [he1, he2, ha1, ha2]) (lcnfHeap_addr_ne hlt hi2 hm)
  · by_cases hgt : i2 < i1
    · exact absurd (by rw [he1, he2, ha1, ha2]) (lcnfHeap_addr_ne hgt hi1 hm).symm
    · have hij : i1 = i2 := by omega
      subst hij
      rw [← he1, ← he2]

public theorem lcnfObjMem_mpz_meta_shift {o : LcnfObj} (hcanon : MpzCanon o) :
    o.mpzMeta >>> 32 = BitVec.ofNat 64 o.arrSize := by
  unfold LcnfObj.mpzMeta
  have h1 := hcanon.2.2.2.2.2.2.2.1; have h2 := hcanon.2.2.2.2.2.2.2.2
  exact bv64_pack32_high (by rw [bv64_toNat_ofNat_lt4 (by omega)]; omega)
    (by rw [bv64_toNat_ofNat_lt4 (by omega)]; omega)

public theorem r2b_c0_load_array64_add16_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 16#64) xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 16#64 + 8#64 * i) = some xs[i.toNat] := by
  rw [bv64_8mul_eq_ofNat]
  exact loadVal_array64 hi h

public theorem r2b_c0_store_array64_add16_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 16#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 16#64 + 8#64 * i) ∧
      (array64 (a + 16#64) (xs.set i.toNat v) ⋆ R)
        (storeMem m i64 (a + 16#64 + 8#64 * i) v) := by
  rw [bv64_8mul_eq_ofNat]
  exact store_array64 v hi h

public theorem bytes_set_store8 {a i : BitVec 64} {bs : List UInt8} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h24 : (bytes (a + 24#64) bs ⋆ R) m) (hi : i.toNat < bs.length) (hle : bs.length ≤ 2 ^ 64) :
    storeOk m i8 (a + 24#64 + i) ∧
      (bytes (a + 24#64) (bs.set i.toNat (UInt8.ofNat (BitVec.truncate 8 v).toNat)) ⋆ R)
        (storeMem m i8 (a + 24#64 + i) (BitVec.truncate 8 v)) :=
  store_bytes_at_bv (a := a + 24#64) (BitVec.truncate 8 v) hi hle h24

public theorem bytes_set_store8_32 {a i : BitVec 64} {bs : List UInt8} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h32 : (bytes (a + 32#64) bs ⋆ R) m) (hi : i.toNat < bs.length) (hle : bs.length ≤ 2 ^ 64) :
    storeOk m i8 (a + 32#64 + i) ∧
      (bytes (a + 32#64) (bs.set i.toNat (UInt8.ofNat v.toNat)) ⋆ R)
        (storeMem m i8 (a + 32#64 + i) v) :=
  store_bytes_at_bv (a := a + 32#64) v hi hle h32

/-! ## 2. Factored AST Sub-Expressions for `lcnf_nat_to_str` -/

@[expose] public def boxedNonzeroExpr (rt valBv : Val i64) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun (p_6 : Tup Val [i64, i64]) =>
          Expr.let_
            (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p_6.fst, Arg.imm 0, ()))
            fun p_7 =>
            Expr.jnz (Arg.var p_7.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_6.snd.fst, Arg.imm 1, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var p_6.fst, Arg.imm 10, ())) fun p_8 =>
               Expr.jump Js.fst (Arg.var p_8.fst, Arg.var p.fst, ()))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_6.snd.fst, Arg.imm 1, ())) fun p_8 =>
               Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "r2b_str_alloc_cap"
                 (Arg.var rt, Arg.var p_8.fst, Arg.var p_6.snd.fst, Arg.var p_6.snd.fst, ())
                 fun (p_s : Tup Val [i64]) =>
               Expr.group
                 (fun Js =>
                   Blocks.cons
                     (fun (p_9 : Tup Val [i64, i64]) =>
                       Expr.let_
                         (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool)
                           (Arg.var p_9.snd.fst, Arg.imm 0, ()))
                         fun p_10 =>
                         Expr.jnz (Arg.var p_10.fst)
                           (Expr.let_
                              (Op.mk (OpCode.sub i64) (Arg.var p_9.snd.fst, Arg.imm 1, ()))
                              fun p_11 =>
                            Expr.let_ (Op.mk (OpCode.urem 64) (Arg.var p_9.fst, Arg.imm 10, ()))
                              fun p_12 =>
                            Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var p_9.fst, Arg.imm 10, ()))
                              fun p_13 =>
                            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_s.fst, Arg.imm 32, ()))
                              fun p =>
                            Expr.let_
                              (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_11.fst, ()))
                              fun p =>
                            Expr.let_ (Op.mk (OpCode.add i64) (Arg.imm 48, Arg.var p_12.fst, ()))
                              fun p_14 =>
                            Expr.let_ (Op.mk (OpCode.trunc 64 8) (Arg.var p_14.fst, ())) fun p_15 =>
                            Expr.store (Arg.var p_15.fst) (Arg.var p.fst)
                              (Expr.jump Js.fst (Arg.var p_13.fst, Arg.var p_11.fst, ())))
                           (Expr.ret (Arg.var p_s.fst, ())))
                     Blocks.nil)
                 (fun Js => Expr.jump Js.fst (Arg.var valBv, Arg.var p_6.snd.fst, ()))))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var valBv, Arg.imm 0, ()))

@[expose] public def trimLimbsExpr (addr sz : Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun (p_6 : Tup Val [i64, i64]) =>
          Expr.let_
            (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool) (Arg.var p_6.snd.fst, Arg.imm 0, ()))
            fun p_7 =>
            Expr.jnz (Arg.var p_7.fst)
              (Expr.group
                (fun _Js_1 =>
                  Blocks.cons
                    (fun (p : Tup Val [i64, i64]) =>
                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
                    Blocks.nil)
                fun Js =>
                Expr.let_
                  (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p_6.fst, Arg.imm 0, ()))
                  fun p_8 =>
                  Expr.jnz (Arg.var p_8.fst)
                    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var addr, Arg.imm 16, ())) fun p =>
                      Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var p_6.fst, Arg.imm 1, ()))
                        fun p_9 =>
                        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 8, Arg.var p_9.fst, ()))
                          fun p_10 =>
                          Expr.let_
                            (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_10.fst, ()))
                            fun p =>
                            Expr.load i64 (Arg.var p.fst) fun ld =>
                              Expr.group
                                (fun _Js_1 =>
                                  Blocks.cons
                                    (fun (p : Tup Val [i64, i64]) =>
                                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
                                    Blocks.nil)
                                fun Js =>
                                Expr.let_
                                  (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool)
                                    (Arg.var ld, Arg.imm 0, ()))
                                  fun p =>
                                  Expr.jnz (Arg.var p.fst)
                                    (Expr.let_
                                      (Op.mk (OpCode.sub i64) (Arg.var p_6.fst, Arg.imm 1, ()))
                                      fun p =>
                                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p_6.snd.fst, ()))
                                    (Expr.jump Js.fst (Arg.var p_6.fst, Arg.imm 0, ())))
                    (Expr.jump Js.fst (Arg.var p_6.fst, Arg.imm 0, ())))
              (k p_6.fst))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var sz, Arg.imm 1, ()))

@[expose] public def copyLoopExpr (tmp n cnBv : Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun (p_11 : Tup Val [i64]) =>
          Expr.let_
            (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool) (Arg.var p_11.fst, Arg.var cnBv, ()))
            fun p_12 =>
            Expr.jnz (Arg.var p_12.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.imm 16, ())) fun p_13 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 8, Arg.var p_11.fst, ())) fun p_14 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_13.fst, Arg.var p_14.fst, ()))
                    fun p_15 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var n, Arg.imm 16, ())) fun p =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 8, Arg.var p_11.fst, ()))
                        fun p_16 =>
                        Expr.let_
                          (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_16.fst, ()))
                          fun p =>
                          Expr.load i64 (Arg.var p.fst) fun ld =>
                            Expr.store (Arg.var ld) (Arg.var p_15.fst)
                              (Expr.let_
                                (Op.mk (OpCode.add i64) (Arg.var p_11.fst, Arg.imm 1, ()))
                                fun p => Expr.jump Js.fst (Arg.var p.fst, ())))
              k)
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

@[expose] public def innerDiv10Expr (tmp curLenBv : Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js_1 =>
      Blocks.cons
        (fun (p : Tup Val [i64, i64]) =>
          Expr.let_
            (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p.snd.fst, Arg.imm 0, ()))
            fun p_18 =>
            Expr.jnz (Arg.var p_18.fst)
              (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var p.snd.fst, Arg.imm 1, ())) fun p_19 =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.imm 16, ())) fun p_20 =>
               Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 8, Arg.var p_19.fst, ())) fun p_21 =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_20.fst, Arg.var p_21.fst, ()))
                 fun p_22 =>
               Expr.load i64 (Arg.var p_22.fst) fun ld =>
               Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm (t := i32) 32, ())) fun p_23 =>
               Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p.fst, Arg.var p_23.fst, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm (t := i32) 32, ())) fun p_24 =>
               Expr.let_ (Op.mk (OpCode.lshr i64) (Arg.var ld, Arg.var p_24.fst, ())) fun p_25 =>
               Expr.let_ (Op.mk (OpCode.or i64) (Arg.var p.fst, Arg.var p_25.fst, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var p.fst, Arg.imm 10, ())) fun p_26 =>
               Expr.let_ (Op.mk (OpCode.urem 64) (Arg.var p.fst, Arg.imm 10, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm (t := i32) 32, ())) fun p_27 =>
               Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p.fst, Arg.var p_27.fst, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.and i64) (Arg.var ld, Arg.imm 4294967295, ())) fun p_28 =>
               Expr.let_ (Op.mk (OpCode.or i64) (Arg.var p.fst, Arg.var p_28.fst, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var p.fst, Arg.imm 10, ())) fun p_29 =>
               Expr.let_ (Op.mk (OpCode.urem 64) (Arg.var p.fst, Arg.imm 10, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.imm 16, ())) fun p_30 =>
               Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 8, Arg.var p_19.fst, ())) fun p_31 =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_30.fst, Arg.var p_31.fst, ()))
                 fun p_32 =>
               Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm (t := i32) 32, ())) fun p_33 =>
               Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p_26.fst, Arg.var p_33.fst, ()))
                 fun p_34 =>
               Expr.let_ (Op.mk (OpCode.or i64) (Arg.var p_34.fst, Arg.var p_29.fst, ()))
                 fun p_35 =>
               Expr.store (Arg.var p_35.fst) (Arg.var p_32.fst)
                 (Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_19.fst, ())))
              (k p.fst))
        Blocks.nil)
    (fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, Arg.var curLenBv, ()))

@[expose] public def outerDivExpr (tmp buf cnBv maxDig : Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun (p_16 : Tup Val [i64, i64]) =>
          Expr.let_
            (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p_16.snd.fst, Arg.imm 0, ()))
            fun p_17 =>
            Expr.jnz (Arg.var p_17.fst)
              (innerDiv10Expr tmp p_16.snd.fst fun remBv =>
                Expr.group
                  (fun _Js_2 =>
                    Blocks.cons
                      (fun (p : Tup Val [i64, i64]) =>
                        trimLimbsExpr tmp p.snd.fst
                          (fun cnNext => Expr.jump Js.fst (Arg.var p.fst, Arg.var cnNext, ())))
                      Blocks.nil)
                  fun Js =>
                  Expr.let_
                    (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool)
                      (Arg.var p_16.fst, Arg.var maxDig, ()))
                    fun p_19 =>
                    Expr.jnz (Arg.var p_19.fst)
                      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var buf, Arg.imm 24, ())) fun p_20 =>
                       Expr.let_
                         (Op.mk (OpCode.add i64) (Arg.var p_20.fst, Arg.var p_16.fst, ()))
                         fun p_21 =>
                       Expr.let_ (Op.mk (OpCode.add i64) (Arg.imm 48, Arg.var remBv, ())) fun p =>
                       Expr.let_ (Op.mk (OpCode.trunc 64 8) (Arg.var p.fst, ())) fun p =>
                       Expr.store (Arg.var p.fst) (Arg.var p_21.fst)
                         (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_16.fst, Arg.imm 1, ()))
                            fun p =>
                          Expr.jump Js.fst (Arg.var p.fst, Arg.var p_16.snd.fst, ())))
                      (Expr.jump Js.fst (Arg.var p_16.fst, Arg.imm 0, ())))
              (k p_16.fst))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.var cnBv, ()))

@[expose] public def revLoopExpr (buf s dlenBv : Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun (p_21 : Tup Val [i64]) =>
          Expr.let_
            (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool) (Arg.var p_21.fst, Arg.var dlenBv, ()))
            fun p_22 =>
            Expr.jnz (Arg.var p_22.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var buf, Arg.imm 24, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var dlenBv, Arg.imm 1, ())) fun p_23 =>
               Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var p_23.fst, Arg.var p_21.fst, ()))
                 fun p_24 =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_24.fst, ())) fun p =>
               Expr.load i8 (Arg.var p.fst) fun ld =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var s, Arg.imm 32, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_21.fst, ())) fun p =>
               Expr.store (Arg.var ld) (Arg.var p.fst)
                 (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_21.fst, Arg.imm 1, ())) fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, ())))
              k)
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

@[expose] public def boxedExpr (rt n : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm (t := i32) 1, ())) fun p_3 =>
  Expr.let_ (Op.mk (OpCode.lshr i64) (Arg.var n, Arg.var p_3.fst, ())) fun p_4 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool) (Arg.var p_4.fst, Arg.imm 0, ())) fun p_5 =>
  Expr.jnz (Arg.var p_5.fst)
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "r2b_str_alloc_cap"
       (Arg.var rt, Arg.imm 2, Arg.imm 1, Arg.imm 1, ()) fun (p : Tup Val [i64]) =>
     Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 32, ())) fun p_6 =>
     Expr.let_ (Op.mk (OpCode.trunc 64 8) (Arg.imm (t := i64) 48, ())) fun p_7 =>
     Expr.store (Arg.var p_7.fst) (Arg.var p_6.fst) (Expr.ret (Arg.var p.fst, ())))
    (boxedNonzeroExpr rt p_4.fst)

@[expose] public def mpzFreeExpr (rt tmp buf s : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := []) "lcnf_free_obj"
    (Arg.var rt, Arg.var buf, ()) fun _p_23 =>
  Expr.call (as := [i64, i64]) (bs := []) "lcnf_free_obj"
    (Arg.var rt, Arg.var tmp, ()) fun _p =>
  Expr.ret (Arg.var s, ())

@[expose] public def revFreeExpr (rt tmp buf s dlen : Val i64) : Expr Val Cont [i64] :=
  revLoopExpr buf s dlen (mpzFreeExpr rt tmp buf s)

@[expose] public def afterDecExpr (rt tmp cnBv : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 20, Arg.var cnBv, ())) fun p_14 =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "r2_alloc_sarray"
    (Arg.var rt, Arg.imm 0, Arg.var p_14.fst, ()) fun p_15 =>
  outerDivExpr tmp p_15.fst cnBv p_14.fst fun dlen =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_15.fst, Arg.imm 8, ())) fun p_18 =>
  Expr.store (Arg.var dlen) (Arg.var p_18.fst)
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var dlen, Arg.imm 1, ())) fun p_19 =>
     Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "r2b_str_alloc_cap"
       (Arg.var rt, Arg.var p_19.fst, Arg.var dlen, Arg.var dlen, ()) fun p_20 =>
     revFreeExpr rt tmp p_15.fst p_20.fst dlen)

@[expose] public def afterTrimExpr (rt n cnBv : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool) (Arg.var cnBv, Arg.imm 0, ())) fun p_8 =>
  Expr.jnz (Arg.var p_8.fst)
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "r2b_str_alloc_cap"
       (Arg.var rt, Arg.imm 2, Arg.imm 1, Arg.imm 1, ()) fun (p : Tup Val [i64]) =>
     Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 32, ())) fun p_10 =>
     Expr.let_ (Op.mk (OpCode.trunc 64 8) (Arg.imm (t := i64) 48, ())) fun p_11 =>
     Expr.store (Arg.var p_11.fst) (Arg.var p_10.fst)
       (Expr.call (as := [i64, i64]) (bs := []) "r2_dec_obj" (Arg.var rt, Arg.var n, ())
         fun _p_9 => Expr.ret (Arg.var p.fst, ())))
    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var cnBv, Arg.imm 13421770, ()))
       fun p_9 =>
     Expr.jnz (Arg.var p_9.fst)
       (Expr.exit (as := [i64, i64]) "lcnf_panic" (Arg.var rt, Arg.imm 2, ()))
       (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "r2b_alloc_mpz"
          (Arg.var rt, Arg.var cnBv, Arg.var cnBv, ()) fun p_10 =>
        copyLoopExpr p_10.fst n cnBv
          (Expr.call (as := [i64, i64]) (bs := []) "r2_dec_obj" (Arg.var rt, Arg.var n, ())
             fun _p_13 => afterDecExpr rt p_10.fst cnBv)))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
