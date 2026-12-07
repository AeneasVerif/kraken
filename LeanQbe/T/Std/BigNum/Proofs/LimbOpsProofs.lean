/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ProofKit
import Kraken.Separation

/-!
# WP Soundness Proofs for Self-Contained Unsigned Limb Mul & Div (`Proofs/LimbOpsProofs.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for the 6 self-contained
unsigned limb operations in `Src/BigInt.lean` (`biLimbOps`):
1. `bi_bn_mul_add_row_wp` (`biBnMulAddRowSpec`)
2. `bi_bn_mul_wp` (`bnMulSpec`)
3. `bi_bn_shl1_add_wp` (`biBnShl1AddSpec`)
4. `bi_bn_sub_inplace_wp` (`biBnSubInplaceSpec`)
5. `bi_bn_divmod_word_wp` (`biBnDivmodWordSpec`)
6. `bi_bn_divmod_wp` (`bnDivModSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open scoped LeanQbe.T.FC

/-! ## 1. Pure `limbsVal` & Bit-Level Arithmetic Helpers -/

private theorem limbsVal_append_lo (xs ys : List (BitVec 64)) :
    limbsVal (xs ++ ys) = limbsVal xs + 2 ^ (64 * xs.length) * limbsVal ys := by
  induction xs with
  | nil => simp [limbsVal]
  | cons x rest ih =>
    simp only [List.cons_append, limbsVal, ih, List.length_cons]
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [show 64 * (rest.length + 1) = 64 + 64 * rest.length by omega, Nat.pow_add]
    rw [hpow, Nat.mul_add, ← Nat.mul_assoc]; omega

private theorem limbsVal_take_succ_lo {xs : List (BitVec 64)} {k : Nat} (hk : k < xs.length) :
    limbsVal (xs.take (k + 1)) = limbsVal (xs.take k) + 2 ^ (64 * k) * (xs[k]'hk).toNat := by
  rw [List.take_succ_eq_append_getElem hk, limbsVal_append_lo,
    List.length_take_of_le (Nat.le_of_lt hk), limbsVal, limbsVal]
  simp only [Nat.mul_zero, Nat.add_zero]

private theorem list_take_set_of_le {α : Type} {xs : List α} {k : Nat} {v : α} :
    (xs.set k v).take k = xs.take k := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_set_ne (by omega)]
  · simp [List.getElem?_take, show ¬ i < k by omega]

private theorem list_drop_set_of_lt {α : Type} {xs : List α} {k : Nat} {v : α} :
    (xs.set k v).drop (k + 1) = xs.drop (k + 1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]

private theorem limbsVal_take_succ_set_lo {xs : List (BitVec 64)} {k : Nat} {v : BitVec 64}
    (hk : k < xs.length) :
    limbsVal ((xs.set k v).take (k + 1)) = limbsVal (xs.take k) + 2 ^ (64 * k) * v.toNat := by
  have hk' : k < (xs.set k v).length := by simp [hk]
  rw [limbsVal_take_succ_lo hk', list_take_set_of_le, List.getElem_set_self hk']

private theorem limbsVal_lt_pow64_lo (xs : List (BitVec 64)) :
    limbsVal xs < 2 ^ (64 * xs.length) := by
  induction xs with
  | nil => simp [limbsVal]
  | cons x rest ih =>
    simp only [limbsVal, List.length_cons]
    have hx := x.isLt
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [show 64 * (rest.length + 1) = 64 + 64 * rest.length by omega, Nat.pow_add]
    rw [hpow]
    have hmul : 2 ^ 64 * limbsVal rest + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * rest.length) := by
      have h1 : limbsVal rest + 1 ≤ 2 ^ (64 * rest.length) := ih
      have := Nat.mul_le_mul_left (2 ^ 64) h1
      simpa [Nat.mul_add] using this
    omega

private theorem limbsVal_replicate_zero_lo (n : Nat) :
    limbsVal (List.replicate n 0#64) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem limbsVal_drop_cons_lo {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    limbsVal (xs.drop i) = (xs[i]'hi).toNat + 2 ^ 64 * limbsVal (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, limbsVal]

private theorem limbsVal_pos_of_top_lo {xs : List (BitVec 64)} {n : Nat}
    (hn : 0 < n) (hle : n ≤ xs.length) (htop : xs[n - 1]! ≠ 0#64) :
    0 < limbsVal (xs.take n) := by
  have hk : n - 1 < xs.length := by omega
  have heq : xs.take n = xs.take (n - 1 + 1) := by congr 1; omega
  rw [heq, limbsVal_take_succ_lo hk]
  have hget : xs[n - 1]! = xs[n - 1]'hk := by simp [hk]
  rw [hget] at htop
  have hpos : 0 < (xs[n - 1]'hk).toNat := by
    have : (xs[n - 1]'hk).toNat ≠ 0 := fun h0 => htop (BitVec.eq_of_toNat_eq h0)
    omega
  have hp := Nat.two_pow_pos (64 * (n - 1))
  have hmul : 0 < 2 ^ (64 * (n - 1)) * (xs[n - 1]'hk).toNat := Nat.mul_pos hp hpos
  omega

private theorem nat_or_pow2_of_bit0 {x k : Nat} (hbit : (x / 2 ^ k) % 2 = 0) :
    (x ||| 2 ^ k) = x + 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hik : i < k
  · have hne : ¬ (k = i) := by omega
    simp only [hne, decide_false, Bool.or_false]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
    have hp : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (x + 2 ^ k) / 2 ^ i = x / 2 ^ i + 2 ^ (k - i) := by
      rw [hp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hev : 2 ^ (k - i) % 2 = 0 := by
      have : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        conv => lhs; rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hdiv]; congr 1; omega
  · by_cases heq : k = i
    · subst heq
      simp only [decide_true, Bool.or_true]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two,
        Nat.add_div_right _ (Nat.two_pow_pos k)]
      have : (x / 2 ^ k + 1) % 2 = 1 := by omega
      rw [this]; rfl
    · have hgt : k < i := by omega
      simp only [heq, decide_false, Bool.or_false]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
      have hdiv1 : (x + 2 ^ k) / 2 ^ (k + 1) = x / 2 ^ (k + 1) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_right _ (Nat.two_pow_pos k)]
        omega
      have hdivi : (x + 2 ^ k) / 2 ^ i = x / 2 ^ i := by
        have hp : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1]
      rw [hdivi]

private theorem bv64_shl1_or_add (w c : BitVec 64) (hc : c.toNat ≤ 1) :
    ((w <<< 1#64) ||| c).toNat + 2 ^ 64 * (w >>> 63#64).toNat = 2 * w.toNat + c.toNat ∧
    (w >>> 63#64).toNat ≤ 1 := by
  have hw := w.isLt
  have hshl : (w <<< 1#64).toNat = (2 * w.toNat) % 2 ^ 64 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl]
    simp [Nat.shiftLeft_eq, Nat.mul_comm]
  have hshr : (w >>> 63#64).toNat = w.toNat / 2 ^ 63 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      show (63#64 : BitVec 64).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
  have hsplit : (2 * w.toNat) % 2 ^ 64 + 2 ^ 64 * (w.toNat / 2 ^ 63) = 2 * w.toNat := by omega
  constructor
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
    · rw [BitVec.toNat_or, h0, Nat.or_zero, hshl, hshr]; omega
    · rw [BitVec.toNat_or, h1, hshl, hshr]
      have hev : (((2 * w.toNat) % 2 ^ 64) / 2 ^ 0) % 2 = 0 := by omega
      have hor := nat_or_pow2_of_bit0 hev
      simp only [Nat.pow_zero] at hor
      rw [hor]; omega
  · rw [hshr]; omega

private theorem bv64_shr_and1_bit (aw : BitVec 64) {k : Nat} (hk : k < 64) :
    ((aw >>> BitVec.ofNat 64 k) &&& 1#64).toNat = (aw.toNat / 2 ^ k) % 2 := by
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private theorem bv64_or_shl_bit (qw : BitVec 64) {qHi k : Nat} (hk : k < 64)
    (hqw : qw.toNat = qHi * 2 ^ (k + 1)) :
    (qw ||| (1#64 <<< k)).toNat = (2 * qHi + 1) * 2 ^ k := by
  have hshl : (1#64 <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)
  have hbit0 : (qw.toNat / 2 ^ k) % 2 = 0 := by
    rw [hqw, Nat.pow_succ,
      show qHi * (2 ^ k * 2) = (qHi * 2) * 2 ^ k by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc],
      Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
    omega
  rw [BitVec.toNat_or, hshl, nat_or_pow2_of_bit0 hbit0, hqw, Nat.pow_succ]
  have : qHi * (2 ^ k * 2) = 2 * qHi * 2 ^ k := by
    rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm qHi 2]
  rw [this, Nat.add_mul, Nat.one_mul]

private theorem mul_add_step_arith_gen (M : Nat) (hMpos : 2 ≤ M)
    {ai bj oj carry lo hi s1 h1 s2 h2 : Nat} {c1 d1 c2 d2 : Bool}
    (hai : ai ≤ M - 1) (hbj : bj ≤ M - 1) (hoj : oj ≤ M - 1) (hca : carry ≤ M - 1)
    (hmul : hi * M + lo = ai * bj)
    (ha1 : c1.toNat * M + s1 = oj + lo + 0)
    (hh1 : d1.toNat * M + h1 = hi + 0 + c1.toNat)
    (ha2 : c2.toNat * M + s2 = s1 + carry + 0)
    (hh2 : d2.toNat * M + h2 = h1 + 0 + c2.toNat) :
    s2 + M * h2 = oj + carry + ai * bj := by
  have hprod : ai * bj ≤ (M - 1) * (M - 1) := Nat.mul_le_mul hai hbj
  have hsq : (M - 1) * (M - 1) + (M - 1) + (M - 1) + 1 = M * M := by
    have h1 : (M - 1) * (M - 1) + (M - 1) = (M - 1) * M := by
      have : (M - 1) * (M - 1 + 1) = (M - 1) * (M - 1) + (M - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [← this, Nat.sub_add_cancel (by omega)]
    have h2 : (M - 1) * M + M = M * M := by
      have : (M - 1 + 1) * M = (M - 1) * M + M := by rw [Nat.add_mul, Nat.one_mul]
      rw [← this, Nat.sub_add_cancel (by omega)]
    omega
  have htot : oj + carry + ai * bj < M * M := by omega
  have ha1' : c1.toNat * M + s1 = oj + lo := by simpa [Nat.add_zero] using ha1
  have hh1' : d1.toNat * M + h1 = hi + c1.toNat := by simpa [Nat.add_zero] using hh1
  have ha2' : c2.toNat * M + s2 = s1 + carry := by simpa [Nat.add_zero] using ha2
  have hh2' : d2.toNat * M + h2 = h1 + c2.toNat := by simpa [Nat.add_zero] using hh2
  have hhiLe : hi ≤ M - 2 := by
    have hltM1 : hi * M < (M - 1) * M := by
      have h1 : (M - 1) * (M - 1) < (M - 1) * M :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    have hlt : hi < M - 1 := Nat.lt_of_mul_lt_mul_right hltM1
    omega
  have hd10 : d1.toNat = 0 := by
    cases d1
    · rfl
    · simp only [Bool.toNat_true, Nat.one_mul] at hh1'
      have hc1 : c1.toNat ≤ 1 := by cases c1 <;> simp
      omega
  rw [hd10, Nat.zero_mul, Nat.zero_add] at hh1'
  have hcomb : s2 + (h2 + d2.toNat * M) * M = oj + carry + ai * bj := by
    calc s2 + (h2 + d2.toNat * M) * M
        = s2 + (h1 + c2.toNat) * M := by rw [Nat.add_comm h2, hh2']
      _ = s2 + c2.toNat * M + h1 * M := by
            rw [Nat.add_mul, Nat.add_comm (h1 * M), ← Nat.add_assoc]
      _ = s1 + carry + (hi + c1.toNat) * M := by rw [Nat.add_comm s2, ha2', hh1']
      _ = oj + lo + carry + hi * M := by
            rw [Nat.add_mul, Nat.add_comm (hi * M) (c1.toNat * M)]
            have : s1 + carry + (c1.toNat * M + hi * M) =
                (c1.toNat * M + s1) + carry + hi * M := by omega
            rw [this, ha1']
      _ = oj + carry + ai * bj := by omega
  have hd20 : d2.toNat = 0 := by
    cases d2
    · rfl
    · simp only [Bool.toNat_true, Nat.one_mul] at hcomb
      have hge : M * M ≤ (h2 + M) * M := Nat.mul_le_mul_right M (by omega)
      omega
  rw [hd20, Nat.zero_mul, Nat.add_zero, Nat.mul_comm h2 M] at hcomb
  exact hcomb

private theorem mul_add_step_arith {ai bj oj carry lo hi s1 h1 s2 h2 : BitVec 64}
    {c1 d1 c2 d2 : Bool}
    (hmul : hi.toNat * 2 ^ 64 + lo.toNat = ai.toNat * bj.toNat)
    (ha1 : c1.toNat * 2 ^ 64 + s1.toNat = oj.toNat + lo.toNat + 0)
    (hh1 : d1.toNat * 2 ^ 64 + h1.toNat = hi.toNat + 0 + c1.toNat)
    (ha2 : c2.toNat * 2 ^ 64 + s2.toNat = s1.toNat + carry.toNat + 0)
    (hh2 : d2.toNat * 2 ^ 64 + h2.toNat = h1.toNat + 0 + c2.toNat) :
    s2.toNat + 2 ^ 64 * h2.toNat = oj.toNat + carry.toNat + ai.toNat * bj.toNat :=
  mul_add_step_arith_gen (2 ^ 64) (by decide)
    (Nat.le_sub_one_of_lt ai.isLt) (Nat.le_sub_one_of_lt bj.isLt)
    (Nat.le_sub_one_of_lt oj.isLt) (Nat.le_sub_one_of_lt carry.isLt)
    hmul ha1 hh1 ha2 hh2

private theorem drop_head_eq {xs ys : List (BitVec 64)} {k : Nat}
    (hdrop : xs.drop k = ys.drop k) (hx : k < xs.length) (hy : k < ys.length) :
    xs[k]'hx = ys[k]'hy := by
  have h0 := congrArg (fun l => l[0]?) hdrop
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy, Option.some.injEq] at h0
  exact h0

private theorem trim_eq_limbLenNat_lo (xs : List (BitVec 64)) (n : Nat) (hn : n ≤ xs.length) :
    trimLenLoop xs n = limbLenNat (limbsVal (xs.take n)) := by
  have hval := limbsVal_trimLenLoop xs n hn
  let m := trimLenLoop xs n
  have hmLe : m ≤ n := trimLenLoop_le xs n
  by_cases hm0 : m = 0
  · have hv0 : limbsVal (xs.take n) = 0 := by
      rw [← hval, show trimLenLoop xs n = m from rfl, hm0, List.take_zero]; rfl
    rw [hv0, limbLenNat_zero]; exact hm0
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    have htop : xs[m - 1]! ≠ 0#64 := trimLenLoop_nonzero xs n hpos
    have hmk : m - 1 < xs.length := by omega
    have hget : xs[m - 1]! = xs[m - 1]'hmk := by simp [hmk]
    rw [hget] at htop
    have htopPos : 0 < (xs[m - 1]'hmk).toNat := by
      have : (xs[m - 1]'hmk).toNat ≠ 0 := fun h0 => htop (BitVec.eq_of_toNat_eq h0)
      omega
    have hlo : 2 ^ (64 * (m - 1)) ≤ limbsVal (xs.take n) := by
      rw [← hval, show xs.take (trimLenLoop xs n) = xs.take (m - 1 + 1) by congr 1; omega,
        limbsVal_take_succ_lo hmk]
      have : 2 ^ (64 * (m - 1)) * 1 ≤ 2 ^ (64 * (m - 1)) * (xs[m - 1]'hmk).toNat :=
        Nat.mul_le_mul_left _ htopPos
      omega
    have hhi : limbsVal (xs.take n) < 2 ^ (64 * m) := by
      rw [← hval]
      have := limbsVal_lt_pow64_lo (xs.take m)
      rwa [List.length_take_of_le (by omega)] at this
    have hvPos : limbsVal (xs.take n) ≠ 0 := by
      have := Nat.two_pow_pos (64 * (m - 1)); omega
    unfold limbLenNat
    simp only [hvPos, ↓reduceIte]
    have hlogLo : 64 * (m - 1) ≤ (limbsVal (xs.take n)).log2 :=
      (Nat.le_log2 hvPos).mpr hlo
    have hlogHi : (limbsVal (xs.take n)).log2 < 64 * m :=
      (Nat.log2_lt hvPos).mpr hhi
    omega

private theorem ptr_add_mul8_lo (p j : BitVec 64) :
    p + j * 8 = p + BitVec.ofNat 64 (8 * j.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem ptr_add_8mul_lo (p j : BitVec 64) :
    p + 8 * j = p + BitVec.ofNat 64 (8 * j.toNat) := by
  rw [BitVec.mul_comm 8 j]; exact ptr_add_mul8_lo p j

private theorem cmpResult64_sge_zero_iff (a b : Nat) :
    (BitVec.sle 0#64 (cmpResult64 a b) = true) ↔ b ≤ a := by
  unfold cmpResult64
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · by_cases hgt : a > b
    · simp only [hlt, hgt, ↓reduceIte]
      exact ⟨fun _ => by omega, fun _ => by decide⟩
    · simp only [hlt, hgt, ↓reduceIte]
      exact ⟨fun _ => by omega, fun _ => by decide⟩

/-! ## 2. `bi_bn_mul_add_row_wp` -/

public section

theorem bi_bn_mul_add_row_wp (Γ : Env) :
    ∀ xs m Q X, biBnMulAddRowSpec xs m Q X → Func.wp Γ bi_bn_mul_add_row.body xs m Q X := by
  rintro ⟨out, b, nb, ai, ⟨⟩⟩ m Q X ⟨outXs, bXs, R, houtLen, hbLen, hm, hQ⟩
  have houtMax : outXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (m := m) (R := array64 b bXs ⋆ R) (by framecalc using hm)
  dsimp only [Func.wp, bi_bn_mul_add_row, bi_bn_mul_add_row_body]
  refine wp_loop_group (fun n st ml =>
    ∃ (cur : List (BitVec 64)),
      let carry := st.1
      let j := st.2.1
      j.toNat ≤ nb.toNat ∧
      n = nb.toNat - j.toNat ∧
      cur.length = outXs.length ∧
      cur.drop j.toNat = outXs.drop j.toNat ∧
      limbsVal (cur.take j.toNat) + 2 ^ (64 * j.toNat) * carry.toNat =
        limbsVal (outXs.take j.toNat) + ai.toNat * limbsVal (bXs.take j.toNat) ∧
      (array64 out cur ⋆ array64 b bXs ⋆ R) ml) ?_ ?_
  · rintro J n ⟨carry, j, ⟨⟩⟩ ml hBack ⟨cur, hjLe, hnEq, hcurL, hdrop, hinv, hml⟩
    dsimp only [Blocks.get_here]
    dsimp only at hjLe hnEq hdrop hinv
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hjLt : j.toNat < nb.toNat := by simpa [BitVec.ult] using hlt
      have hjOut : j.toNat < cur.length := by omega
      have hjB : j.toNat < bXs.length := by omega
      have hpB : b + j * 8 = b + BitVec.ofNat 64 (8 * j.toNat) := ptr_add_mul8_lo b j
      have hpO : out + j * 8 = out + BitVec.ofNat 64 (8 * j.toNat) := ptr_add_mul8_lo out j
      have hLdB : loadVal ml i64 (b + j * 8) = some (bXs[j.toNat]'hjB) := by
        rw [hpB]; exact loadVal_array64 (R := array64 out cur ⋆ R) hjB (by framecalc using hml)
      have hLdO : loadVal ml i64 (out + j * 8) = some (cur[j.toNat]'hjOut) := by
        rw [hpO]; exact loadVal_array64 (R := array64 b bXs ⋆ R) hjOut (by framecalc using hml)
      have hcurEq : cur[j.toNat]'hjOut = outXs[j.toNat]'(by omega) :=
        drop_head_eq hdrop hjOut (by omega)
      refine ⟨bXs[j.toNat]'hjB, hLdB, ?_⟩
      refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
      wp_unfold
      refine ⟨cur[j.toNat]'hjOut, hLdO, ?_⟩
      refine wp_addc_mk _ _ _ _ fun s1 c1 ha1 => ?_
      refine wp_addc_mk _ _ _ _ fun h1 d1 hh1 => ?_
      refine wp_addc_mk _ _ _ _ fun s2 c2 ha2 => ?_
      refine wp_addc_mk _ _ _ _ fun h2 d2 hh2 => ?_
      wp_unfold
      obtain ⟨hok, hm'⟩ := store_array64 (m := ml) (R := array64 b bXs ⋆ R) s2 hjOut
        (by framecalc using hml)
      rw [← hpO] at hok hm'
      refine ⟨hok, ?_⟩
      have hj1ToNat : (j + 1).toNat = j.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hstep := mul_add_step_arith hmul ha1 hh1 ha2 hh2
      dsimp only [Arg.val] at hstep
      rw [hcurEq] at hstep
      have hpow1 : 2 ^ (64 * (j.toNat + 1)) = 2 ^ (64 * j.toNat) * 2 ^ 64 := by
        rw [show 64 * (j.toNat + 1) = 64 * j.toNat + 64 by omega, Nat.pow_add]
      have hinv' : limbsVal ((cur.set j.toNat s2).take (j.toNat + 1)) +
          2 ^ (64 * (j.toNat + 1)) * h2.toNat =
          limbsVal (outXs.take (j.toNat + 1)) + ai.toNat * limbsVal (bXs.take (j.toNat + 1)) := by
        rw [limbsVal_take_succ_set_lo hjOut, limbsVal_take_succ_lo (by omega),
          limbsVal_take_succ_lo hjB, hpow1, Nat.mul_add, Nat.mul_assoc]
        have hmulStep : 2 ^ (64 * j.toNat) * (s2.toNat + 2 ^ 64 * h2.toNat) =
            2 ^ (64 * j.toNat) *
              ((outXs[j.toNat]'(by omega)).toNat + carry.toNat +
                ai.toNat * (bXs[j.toNat]'hjB).toNat) := by rw [hstep]
        simp only [Nat.mul_add] at hmulStep
        have hcomm : ai.toNat * (2 ^ (64 * j.toNat) * (bXs[j.toNat]'hjB).toNat) =
            2 ^ (64 * j.toNat) * (ai.toNat * (bXs[j.toNat]'hjB).toNat) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ai.toNat, Nat.mul_assoc]
        omega
      refine hBack (nb.toNat - (j.toNat + 1)) (h2, j + 1, ()) _ (by omega)
        ⟨cur.set j.toNat s2, by rw [hj1ToNat]; omega, by rw [hj1ToNat],
         by simp [hcurL], ?_, by rw [hj1ToNat]; exact hinv', by framecalc using hm'⟩
      rw [hj1ToNat, list_drop_set_of_lt]
      have hdrop1 := congrArg List.tail hdrop
      simpa [List.tail_drop] using hdrop1
    · have hjEq : j.toNat = nb.toNat := by
        have : ¬ j.toNat < nb.toNat := by simpa [BitVec.ult] using hge
        omega
      have hnbOut : nb.toNat < cur.length := by omega
      have hpEnd : out + nb * 8 = out + BitVec.ofNat 64 (8 * nb.toNat) := ptr_add_mul8_lo out nb
      obtain ⟨hok, hm'⟩ := store_array64 (m := ml) (R := array64 b bXs ⋆ R) carry hnbOut
        (by framecalc using hml)
      rw [← hpEnd] at hok hm'
      refine ⟨hok, hQ (cur.set nb.toNat carry) _ (by simp [hcurL]) ?_ ?_ (by framecalc using hm')⟩
      · rw [list_drop_set_of_lt]
        have hdrop1 := congrArg List.tail hdrop
        rw [hjEq] at hdrop1
        simpa [List.tail_drop] using hdrop1
      · rw [limbsVal_take_succ_set_lo hnbOut, ← hjEq]; exact hinv
  · intro J hJ
    wp_unfold
    refine hJ nb.toNat (0, 0, ()) m ⟨outXs, by simp, by simp, rfl, rfl, by simp, hm⟩

/-! ## 3. `bi_bn_mul_wp` -/

theorem bi_bn_mul_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hRow : Γ.Has "bi_bn_mul_add_row" biBnMulAddRowSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnMulSpec xs m Q X → Func.wp Γ bi_bn_mul.body xs m Q X := by
  rintro ⟨a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨aXs, bXs, outXs, R, hna, hnb, hnout, hsumLt, hm, hQ⟩
  have hLenMax : outXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (m := m) (R := array64 a aXs ⋆ array64 b bXs ⋆ R)
      (by framecalc using hm)
  have hnaAdd : (na + nb).toNat = na.toNat + nb.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt]
  dsimp only [Func.wp, bi_bn_mul, bi_bn_mul_body]
  wp_unfold
  refine wp_call_spec hZero ?_
  dsimp only [vals, Arg.val]
  refine ⟨outXs, array64 a aXs ⋆ array64 b bXs ⋆ R, by rw [hnaAdd]; exact hnout,
    by framecalc using hm, ?_⟩
  intro m1 hm1
  let z0 := List.replicate (na.toNat + nb.toNat) 0#64 ++ outXs.drop (na.toNat + nb.toNat)
  have hz0L : z0.length = outXs.length := by simp [z0, List.length_drop]; omega
  rw [hnaAdd] at hm1
  wp_unfold
  refine ⟨fun hna0 => ?_, fun hnaNe0 => ?_⟩
  · have hnaZ : na.toNat = 0 := by bv_omega
    have hprod : limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) = 0 := by
      rw [hnaZ, List.take_zero, limbsVal, Nat.zero_mul]
    simpa [hprod, limbLenNat_zero, limbsVal_take_zero] using
      hQ z0 m1 hz0L (by rw [hprod, limbLenNat_zero]; omega)
        (by rw [hprod, limbLenNat_zero, List.take_zero, limbsVal])
        (by framecalc using hm1)
  · refine ⟨fun hnb0 => ?_, fun hnbNe0 => ?_⟩
    · have hnbZ : nb.toNat = 0 := by bv_omega
      have hprod : limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) = 0 := by
        rw [hnbZ, List.take_zero, limbsVal, Nat.mul_zero]
      simpa [hprod, limbLenNat_zero, limbsVal_take_zero] using
        hQ z0 m1 hz0L (by rw [hprod, limbLenNat_zero]; omega)
          (by rw [hprod, limbLenNat_zero, List.take_zero, limbsVal])
          (by framecalc using hm1)
    · refine wp_loop_group (fun n st ml =>
        ∃ (cur : List (BitVec 64)),
          let i := st.1
          i.toNat ≤ na.toNat ∧
          n = na.toNat - i.toNat ∧
          cur.length = outXs.length ∧
          limbsVal (cur.take (i.toNat + nb.toNat)) =
            limbsVal (aXs.take i.toNat) * limbsVal (bXs.take nb.toNat) ∧
          (array64 out cur ⋆ array64 a aXs ⋆ array64 b bXs ⋆ R) ml) ?_ ?_
      · rintro J n ⟨i, ⟨⟩⟩ ml hBack ⟨cur, hiLe, hnEq, hcurL, hinv, hml⟩
        dsimp only [Blocks.get_here]
        dsimp only at hiLe hnEq hinv
        wp_unfold
        refine ⟨fun hlt => ?_, fun hge => ?_⟩
        · have hiLt : i.toNat < na.toNat := by simpa [BitVec.ult] using hlt
          have hiA : i.toNat < aXs.length := by omega
          have hpA : a + i * 8 = a + BitVec.ofNat 64 (8 * i.toNat) := ptr_add_mul8_lo a i
          have hLdA : loadVal ml i64 (a + i * 8) = some (aXs[i.toNat]'hiA) := by
            rw [hpA]; exact loadVal_array64 (R := array64 out cur ⋆ array64 b bXs ⋆ R) hiA
              (by framecalc using hml)
          refine ⟨aXs[i.toNat]'hiA, hLdA, ?_⟩
          have hsp := array64_split2 out cur i.toNat (by omega)
          have hmlSp : (array64 (out + BitVec.ofNat 64 (8 * i.toNat)) (cur.drop i.toNat) ⋆
              array64 b bXs ⋆ (array64 out (cur.take i.toNat) ⋆ array64 a aXs ⋆ R)) ml := by
            rw [hsp] at hml; framecalc using hml
          have hpOut : out + 8 * i = out + BitVec.ofNat 64 (8 * i.toNat) := ptr_add_8mul_lo out i
          refine wp_call_spec hRow ?_
          dsimp only [vals, Arg.val]
          refine ⟨cur.drop i.toNat, bXs, array64 out (cur.take i.toNat) ⋆ array64 a aXs ⋆ R,
            by simp [hcurL]; omega, hnb, by rw [hpOut]; exact hmlSp, ?_⟩
          dsimp only
          intro tail' m2 htailL _ htailVal hm2
          rw [hpOut] at hm2
          let cur' := cur.take i.toNat ++ tail'
          have hcur'L : cur'.length = outXs.length := by
            simp [cur', List.length_take, htailL, List.length_drop, hcurL]; omega
          have hpreL : (cur.take i.toNat).length = i.toNat := List.length_take_of_le (by omega)
          have hjn : (array64 out (cur.take i.toNat) ⋆
              array64 (out + BitVec.ofNat 64 (8 * i.toNat)) tail') = array64 out cur' := by
            rw [array64_append, hpreL]
          have hm2' : (array64 out cur' ⋆ array64 a aXs ⋆ array64 b bXs ⋆ R) m2 := by
            rw [← hjn]; framecalc using hm2
          have hi1ToNat : (i + 1).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hinv' : limbsVal (cur'.take (i.toNat + 1 + nb.toNat)) =
              limbsVal (aXs.take (i.toNat + 1)) * limbsVal (bXs.take nb.toNat) := by
            have htk1 : cur'.take (i.toNat + 1 + nb.toNat) =
                cur.take i.toNat ++ tail'.take (nb.toNat + 1) := by
              dsimp only [cur']
              rw [List.take_append, List.take_of_length_le (by omega), hpreL,
                show i.toNat + 1 + nb.toNat - i.toNat = nb.toNat + 1 by omega]
            have htk0 : cur.take (i.toNat + nb.toNat) =
                cur.take i.toNat ++ (cur.drop i.toNat).take nb.toNat := by
              rw [← List.take_append_drop i.toNat (cur.take (i.toNat + nb.toNat)),
                List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              congr 2; omega
            rw [htk1, limbsVal_append_lo, hpreL, htailVal, Nat.mul_add, ← Nat.add_assoc]
            have hprev : limbsVal (cur.take i.toNat) +
                2 ^ (64 * i.toNat) * limbsVal ((cur.drop i.toNat).take nb.toNat) =
                limbsVal (cur.take (i.toNat + nb.toNat)) := by
              conv => rhs; rw [htk0, limbsVal_append_lo, hpreL]
            rw [hprev, hinv, limbsVal_take_succ_lo hiA, Nat.add_mul, Nat.mul_assoc]
          wp_unfold
          refine hBack (na.toNat - (i.toNat + 1)) (i + 1, ()) m2 (by omega)
            ⟨cur', by rw [hi1ToNat]; omega, by rw [hi1ToNat], hcur'L,
             by rw [hi1ToNat]; exact hinv', hm2'⟩
        · have hiEq : i.toNat = na.toNat := by
            have : ¬ i.toNat < na.toNat := by simpa [BitVec.ult] using hge
            omega
          rw [hiEq] at hinv
          refine wp_call_spec hTrim ?_
          dsimp only [vals, Arg.val]
          refine ⟨cur, array64 a aXs ⋆ array64 b bXs ⋆ R, by rw [hnaAdd]; omega,
            by framecalc using hml, ?_⟩
          rw [hnaAdd]
          have htrimEq : trimLenLoop cur (na.toNat + nb.toNat) =
              limbLenNat (limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)) := by
            rw [← hinv]
            exact trim_eq_limbLenNat_lo cur (na.toNat + nb.toNat) (by omega)
          have hvalEq : limbsVal (cur.take (limbLenNat
              (limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)))) =
              limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) := by
            rw [← htrimEq, limbsVal_trimLenLoop cur (na.toNat + nb.toNat) (by omega), hinv]
          rw [htrimEq]
          refine hQ cur ml hcurL ?_ hvalEq (by framecalc using hml)
          have hle := trimLenLoop_le cur (na.toNat + nb.toNat)
          rw [htrimEq] at hle; omega
      · intro J hJ
        wp_unfold
        refine hJ na.toNat (0, ()) m1 ⟨z0, by simp, by simp, hz0L, ?_, by framecalc using hm1⟩
        have h0n : (0 : BitVec 64).toNat = 0 := rfl
        rw [h0n, Nat.zero_add, List.take_zero, limbsVal, Nat.zero_mul]
        have htk : z0.take nb.toNat = List.replicate nb.toNat 0#64 := by
          dsimp only [z0]
          rw [List.take_append_of_le_length (by simp), List.take_replicate,
            Nat.min_eq_left (by omega)]
        rw [htk, limbsVal_replicate_zero_lo]

/-! ## 4. `bi_bn_shl1_add_wp` -/

theorem bi_bn_shl1_add_wp (Γ : Env) :
    ∀ xs m Q X, biBnShl1AddSpec xs m Q X → Func.wp Γ bi_bn_shl1_add.body xs m Q X := by
  rintro ⟨r, nb, cin, ⟨⟩⟩ m Q X ⟨rXs, R, hnb, hcin, hm, hQ⟩
  have hrMax : rXs.length ≤ 2 ^ 61 := array64_length_le_pow61 hm
  dsimp only [Func.wp, bi_bn_shl1_add, bi_bn_shl1_add_body]
  refine wp_loop_group (fun n st ml =>
    ∃ (cur : List (BitVec 64)),
      let carry := st.1
      let j := st.2.1
      j.toNat ≤ nb.toNat ∧
      n = nb.toNat - j.toNat ∧
      carry.toNat ≤ 1 ∧
      cur.length = rXs.length ∧
      cur.drop j.toNat = rXs.drop j.toNat ∧
      limbsVal (cur.take j.toNat) + 2 ^ (64 * j.toNat) * carry.toNat =
        2 * limbsVal (rXs.take j.toNat) + cin.toNat ∧
      (array64 r cur ⋆ R) ml) ?_ ?_
  · rintro J n ⟨carry, j, ⟨⟩⟩ ml hBack ⟨cur, hjLe, hnEq, hcaLe, hcurL, hdrop, hinv, hml⟩
    dsimp only [Blocks.get_here]
    dsimp only at hjLe hnEq hcaLe hdrop hinv
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hjLt : j.toNat < nb.toNat := by simpa [BitVec.ult] using hlt
      have hjR : j.toNat < cur.length := by omega
      have hpR : r + j * 8 = r + BitVec.ofNat 64 (8 * j.toNat) := ptr_add_mul8_lo r j
      have hLdR : loadVal ml i64 (r + j * 8) = some (cur[j.toNat]'hjR) := by
        rw [hpR]; exact loadVal_array64 (R := R) hjR hml
      have hcurEq : cur[j.toNat]'hjR = rXs[j.toNat]'(by omega) :=
        drop_head_eq hdrop hjR (by omega)
      let w := cur[j.toNat]'hjR
      let w' := (w <<< 1#64) ||| carry
      let nxt := w >>> 63#64
      obtain ⟨hok, hm'⟩ := store_array64 (R := R) w' hjR hml
      rw [← hpR] at hok hm'
      refine ⟨w, hLdR, hok, ?_⟩
      have hj1ToNat : (j + 1).toNat = j.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have ⟨hstep, hnxtLe⟩ := bv64_shl1_or_add w carry hcaLe
      have hpow1 : 2 ^ (64 * (j.toNat + 1)) = 2 ^ (64 * j.toNat) * 2 ^ 64 := by
        rw [show 64 * (j.toNat + 1) = 64 * j.toNat + 64 by omega, Nat.pow_add]
      have hinv' : limbsVal ((cur.set j.toNat w').take (j.toNat + 1)) +
          2 ^ (64 * (j.toNat + 1)) * nxt.toNat =
          2 * limbsVal (rXs.take (j.toNat + 1)) + cin.toNat := by
        rw [limbsVal_take_succ_set_lo hjR, limbsVal_take_succ_lo (by omega), hpow1, Nat.mul_assoc]
        have hmulStep : 2 ^ (64 * j.toNat) * (w'.toNat + 2 ^ 64 * nxt.toNat) =
            2 ^ (64 * j.toNat) * (2 * w.toNat + carry.toNat) := by rw [hstep]
        simp only [Nat.mul_add] at hmulStep
        have hweq : w.toNat = (rXs[j.toNat]'(by omega)).toNat := by simp [w, hcurEq]
        rw [hweq] at hmulStep
        have h2c : 2 * (2 ^ (64 * j.toNat) * (rXs[j.toNat]'(by omega)).toNat) =
            2 ^ (64 * j.toNat) * (2 * (rXs[j.toNat]'(by omega)).toNat) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
        omega
      refine hBack (nb.toNat - (j.toNat + 1)) (nxt, j + 1, ()) _ (by omega)
        ⟨cur.set j.toNat w', by rw [hj1ToNat]; omega, by rw [hj1ToNat], hnxtLe,
         by simp [hcurL], ?_, by rw [hj1ToNat]; exact hinv', hm'⟩
      rw [hj1ToNat, list_drop_set_of_lt]
      have hdrop1 := congrArg List.tail hdrop
      simpa [List.tail_drop] using hdrop1
    · have hjEq : j.toNat = nb.toNat := by
        have : ¬ j.toNat < nb.toNat := by simpa [BitVec.ult] using hge
        omega
      rw [hjEq] at hdrop hinv
      exact hQ carry cur ml hcurL hdrop hcaLe hinv hml
  · intro J hJ
    wp_unfold
    refine hJ nb.toNat (cin, 0, ()) m
      ⟨rXs, by simp, by simp, hcin, rfl, rfl, by simp, hm⟩

/-! ## 5. `bi_bn_sub_inplace_wp` -/

theorem bi_bn_sub_inplace_wp (Γ : Env) :
    ∀ xs m Q X, biBnSubInplaceSpec xs m Q X → Func.wp Γ bi_bn_sub_inplace.body xs m Q X := by
  rintro ⟨r, b, nb, ⟨⟩⟩ m Q X ⟨rXs, bXs, R, hnbR, hnbB, hm, hQ⟩
  have hrMax : rXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (m := m) (R := array64 b bXs ⋆ R) (by framecalc using hm)
  dsimp only [Func.wp, bi_bn_sub_inplace, bi_bn_sub_inplace_body]
  refine wp_loop_group (fun n st ml =>
    ∃ (cur : List (BitVec 64)),
      let brw := st.1
      let j := st.2.1
      j.toNat ≤ nb.toNat ∧
      n = nb.toNat - j.toNat ∧
      cur.length = rXs.length ∧
      cur.drop j.toNat = rXs.drop j.toNat ∧
      limbsVal (cur.take j.toNat) + limbsVal (bXs.take j.toNat) =
        limbsVal (rXs.take j.toNat) + 2 ^ (64 * j.toNat) * brw.toNat ∧
      (array64 r cur ⋆ array64 b bXs ⋆ R) ml) ?_ ?_
  · rintro J n ⟨brw, j, ⟨⟩⟩ ml hBack ⟨cur, hjLe, hnEq, hcurL, hdrop, hinv, hml⟩
    dsimp only [Blocks.get_here]
    dsimp only at hjLe hnEq hdrop hinv
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hjLt : j.toNat < nb.toNat := by simpa [BitVec.ult] using hlt
      have hjR : j.toNat < cur.length := by omega
      have hjB : j.toNat < bXs.length := by omega
      have hpR : r + j * 8 = r + BitVec.ofNat 64 (8 * j.toNat) := ptr_add_mul8_lo r j
      have hpB : b + j * 8 = b + BitVec.ofNat 64 (8 * j.toNat) := ptr_add_mul8_lo b j
      have hLdR : loadVal ml i64 (r + j * 8) = some (cur[j.toNat]'hjR) := by
        rw [hpR]; exact loadVal_array64 (R := array64 b bXs ⋆ R) hjR (by framecalc using hml)
      have hLdB : loadVal ml i64 (b + j * 8) = some (bXs[j.toNat]'hjB) := by
        rw [hpB]; exact loadVal_array64 (R := array64 r cur ⋆ R) hjB (by framecalc using hml)
      have hcurEq : cur[j.toNat]'hjR = rXs[j.toNat]'(by omega) :=
        drop_head_eq hdrop hjR (by omega)
      refine ⟨cur[j.toNat]'hjR, hLdR, bXs[j.toNat]'hjB, hLdB, ?_⟩
      refine wp_subb_mk _ _ _ _ fun d brw' hsub => ?_
      wp_unfold
      obtain ⟨hok, hm'⟩ := store_array64 (m := ml) (R := array64 b bXs ⋆ R) d hjR
        (by framecalc using hml)
      rw [← hpR] at hok hm'
      refine ⟨hok, ?_⟩
      have hj1ToNat : (j + 1).toNat = j.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hpow1 : 2 ^ (64 * (j.toNat + 1)) = 2 ^ (64 * j.toNat) * 2 ^ 64 := by
        rw [show 64 * (j.toNat + 1) = 64 * j.toNat + 64 by omega, Nat.pow_add]
      have hinv' : limbsVal ((cur.set j.toNat d).take (j.toNat + 1)) +
          limbsVal (bXs.take (j.toNat + 1)) =
          limbsVal (rXs.take (j.toNat + 1)) + 2 ^ (64 * (j.toNat + 1)) * brw'.toNat := by
        rw [limbsVal_take_succ_set_lo hjR, limbsVal_take_succ_lo hjB,
          limbsVal_take_succ_lo (by omega), hpow1, Nat.mul_assoc]
        dsimp only [Arg.val] at hsub
        rw [hcurEq] at hsub
        have hmulSub : 2 ^ (64 * j.toNat) *
            (d.toNat + (bXs[j.toNat]'hjB).toNat + brw.toNat) =
            2 ^ (64 * j.toNat) *
            ((rXs[j.toNat]'(by omega)).toNat + brw'.toNat * 2 ^ 64) := by rw [hsub]
        simp only [Nat.mul_add] at hmulSub
        rw [Nat.mul_comm brw'.toNat (2 ^ 64)] at hmulSub
        omega
      refine hBack (nb.toNat - (j.toNat + 1)) (brw', j + 1, ()) _ (by omega)
        ⟨cur.set j.toNat d, by rw [hj1ToNat]; omega, by rw [hj1ToNat],
         by simp [hcurL], ?_, by rw [hj1ToNat]; exact hinv', by framecalc using hm'⟩
      rw [hj1ToNat, list_drop_set_of_lt]
      have hdrop1 := congrArg List.tail hdrop
      simpa [List.tail_drop] using hdrop1
    · have hjEq : j.toNat = nb.toNat := by
        have : ¬ j.toNat < nb.toNat := by simpa [BitVec.ult] using hge
        omega
      rw [hjEq] at hdrop hinv
      exact hQ brw.toNat cur ml hcurL hdrop (by cases brw <;> simp) hinv hml
  · intro J hJ
    wp_unfold
    refine hJ nb.toNat (false, 0, ()) m ⟨rXs, by simp, by simp, rfl, rfl, by simp, hm⟩

/-! ## 6. `bi_bn_divmod_word_wp` -/

theorem bi_bn_divmod_word_wp (Γ : Env)
    (hShl : Γ.Has "bi_bn_shl1_add" biBnShl1AddSpec)
    (hCmpF : Γ.Has "bn_cmp_fixed" bnCmpFixedSpec)
    (hSubI : Γ.Has "bi_bn_sub_inplace" biBnSubInplaceSpec) :
    ∀ xs m Q X, biBnDivmodWordSpec xs m Q X → Func.wp Γ bi_bn_divmod_word.body xs m Q X := by
  rintro ⟨aw, b, nb, r, ⟨⟩⟩ m Q X ⟨bXs, rXs, R, hnbPos, hnbB, hnbR, hBPos, hRLtB, hm, hQ⟩
  let B := limbsVal (bXs.take nb.toNat)
  let R0 := limbsVal (rXs.take nb.toNat)
  have hBLtPow : B < 2 ^ (64 * nb.toNat) := by
    have := limbsVal_lt_pow64_lo (bXs.take nb.toNat)
    rwa [List.length_take_of_le hnbB] at this
  dsimp only [Func.wp, bi_bn_divmod_word, bi_bn_divmod_word_body]
  refine wp_loop_group (fun n st ml =>
    ∃ (rCur : List (BitVec 64)) (qHi : Nat),
      let qw := st.1
      let bit := st.2.1
      bit.toNat ≤ 64 ∧
      n = bit.toNat ∧
      rCur.length = rXs.length ∧
      rCur.drop nb.toNat = rXs.drop nb.toNat ∧
      limbsVal (rCur.take nb.toNat) < B ∧
      qw.toNat = qHi * 2 ^ bit.toNat ∧
      2 ^ (64 - bit.toNat) * R0 + aw.toNat / 2 ^ bit.toNat =
        B * qHi + limbsVal (rCur.take nb.toNat) ∧
      (array64 b bXs ⋆ array64 r rCur ⋆ R) ml) ?_ ?_
  · rintro J n ⟨qw, bit, ⟨⟩⟩ ml hBack
      ⟨rCur, qHi, hbitLe, hnEq, hrCurL, hrDrop, hrLtB, hqwEq, hinv, hml⟩
    dsimp only [Blocks.get_here]
    dsimp only at hbitLe hnEq hrLtB hqwEq hinv
    wp_unfold
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · have hbitPos : 0 < bit.toNat := by simpa [BitVec.ult] using hgt
      let k := bit.toNat - 1
      have hkLt64 : k < 64 := by omega
      have hbitSubNat : (bit - 1).toNat = k := by
        rw [BitVec.toNat_sub_of_le (by bv_omega), show (1 : BitVec 64).toNat = 1 from rfl]
      have hbitMod : (bit - 1).toNat % 64 = k := by
        rw [hbitSubNat, Nat.mod_eq_of_lt hkLt64]
      let cinBv : BitVec 64 := (aw >>> ((bit - 1).toNat % 64)) &&& 1
      have hcinEq : cinBv.toNat = (aw.toNat / 2 ^ k) % 2 := by
        dsimp only [cinBv]
        rw [hbitMod, BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have hcinLe : cinBv.toNat ≤ 1 := by rw [hcinEq]; omega
      have hdivStep : 2 ^ (64 - k) * R0 + aw.toNat / 2 ^ k =
          B * (2 * qHi) + (2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat) := by
        have hpow : 2 ^ (64 - k) = 2 * 2 ^ (64 - bit.toNat) := by
          rw [show 64 - k = (64 - bit.toNat) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have hawDiv :
            aw.toNat / 2 ^ k = 2 * (aw.toNat / 2 ^ bit.toNat) + (aw.toNat / 2 ^ k) % 2 := by
          have hpb : 2 ^ bit.toNat = 2 ^ k * 2 := by
            rw [show bit.toNat = k + 1 by omega, Nat.pow_succ]
          rw [hpb, ← Nat.div_div_eq_div_mul]
          have := Nat.div_add_mod (aw.toNat / 2 ^ k) 2
          omega
        rw [hpow, hawDiv, hcinEq, Nat.mul_assoc]
        have h2inv := congrArg (2 * ·) hinv
        rw [Nat.mul_add, Nat.mul_add] at h2inv
        have h2B : 2 * (B * qHi) = B * (2 * qHi) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 B, Nat.mul_assoc]
        omega
      refine wp_call_spec hShl ?_
      dsimp only [vals, Arg.val]
      refine ⟨rCur, array64 b bXs ⋆ R, by omega, hcinLe, by framecalc using hml, ?_⟩
      dsimp only
      intro carry r1 m1 hr1L hr1Drop hcaLe hshlEq hm1
      change limbsVal (r1.take nb.toNat) + 2 ^ (64 * nb.toNat) * carry.toNat =
        2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat at hshlEq
      refine wp_join_group (ts := [i64]) (fun gv m' =>
        m' = m1 ∧
        (gv.1 ≠ 0#64 ↔ B ≤ 2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat))
        ?_ ?_
      · rintro _ ⟨ge, ⟨⟩⟩ m1' ⟨hm1Eq, hgeIff⟩
        subst m1'
        dsimp only [Blocks.get_here]
        dsimp only at hgeIff
        refine wp_join_group (ts := [i64]) (fun qv m' =>
          ∃ (r2 : List (BitVec 64)) (qHi' : Nat),
            r2.length = rXs.length ∧
            r2.drop nb.toNat = rXs.drop nb.toNat ∧
            limbsVal (r2.take nb.toNat) < B ∧
            qv.1.toNat = qHi' * 2 ^ k ∧
            2 ^ (64 - k) * R0 + aw.toNat / 2 ^ k = B * qHi' + limbsVal (r2.take nb.toNat) ∧
            (array64 b bXs ⋆ array64 r r2 ⋆ R) m') ?_ ?_
        · rintro _ ⟨qw', ⟨⟩⟩ m2 ⟨r2, qHi', hr2L, hr2Drop, hr2LtB, hqw'Eq, hinv2, hm2⟩
          dsimp only [Blocks.get_here]
          wp_unfold
          refine hBack k (qw', bit - 1, ()) m2 (by omega)
            ⟨r2, qHi', by rw [hbitSubNat]; omega, hbitSubNat.symm,
             hr2L, hr2Drop, hr2LtB, by rw [hbitSubNat]; exact hqw'Eq,
             by rw [hbitSubNat]; exact hinv2, hm2⟩
        · intro J2 hJ2
          wp_unfold
          refine ⟨fun hgeNe0 => ?_, fun hge0 => ?_⟩
          · have hgeB : B ≤ 2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat :=
              hgeIff.mp hgeNe0
            refine wp_call_spec hSubI ?_
            dsimp only [vals, Arg.val]
            refine ⟨r1, bXs, R, by omega, hnbB, by framecalc using hm1, ?_⟩
            dsimp only
            intro brw r2 m2 hr2L hr2Drop hbrwLe hsubEq hm2
            have hr2LtPow : limbsVal (r2.take nb.toNat) < 2 ^ (64 * nb.toNat) := by
              have := limbsVal_lt_pow64_lo (r2.take nb.toNat)
              rwa [List.length_take_of_le (by omega)] at this
            have hremLtB : 2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat - B < B := by omega
            have hsubB : limbsVal (r2.take nb.toNat) + B =
                limbsVal (r1.take nb.toNat) + 2 ^ (64 * nb.toNat) * brw := hsubEq
            have hbrwEq : brw = carry.toNat := by
              have h3 : limbsVal (r2.take nb.toNat) + B + 2 ^ (64 * nb.toNat) * carry.toNat =
                  (2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat) +
                    2 ^ (64 * nb.toNat) * brw := by omega
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbrwLe with hbr | hbr <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcaLe with hca | hca <;>
                simp only [hbr, hca, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h3 <;>
                omega
            have hr2Val : limbsVal (r2.take nb.toNat) =
                2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat - B := by
              rw [hbrwEq] at hsubB; omega
            wp_unfold
            refine hJ2 (qw ||| ((1 : BitVec 64) <<< ((bit - 1).toNat % 64)), ()) m2
              ⟨r2, 2 * qHi + 1, by omega, by rw [hr2Drop, hr1Drop, hrDrop],
               by rw [hr2Val]; exact hremLtB, ?_, ?_, by framecalc using hm2⟩
            · rw [hbitMod]
              have hqw' : qw.toNat = qHi * 2 ^ (k + 1) := by
                rwa [show k + 1 = bit.toNat by omega]
              exact bv64_or_shl_bit qw hkLt64 hqw'
            · rw [hr2Val, hdivStep, Nat.mul_add, Nat.mul_one]; omega
          · have hltB : 2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat < B := by
              have hnot : ¬ B ≤ 2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat :=
                fun h => hgeIff.mpr h hge0
              omega
            have hca0 : carry.toNat = 0 := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcaLe with h0 | h1
              · exact h0
              · have hs1 := hshlEq
                rw [h1, Nat.mul_one] at hs1
                omega
            have hr1Val : limbsVal (r1.take nb.toNat) =
                2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat := by
              rw [hca0, Nat.mul_zero, Nat.add_zero] at hshlEq; exact hshlEq
            refine hJ2 (qw, ()) m1
              ⟨r1, 2 * qHi, by omega, by rw [hr1Drop, hrDrop],
               by rw [hr1Val]; exact hltB, ?_, by rw [hr1Val]; exact hdivStep,
               by framecalc using hm1⟩
            rw [hqwEq, show bit.toNat = k + 1 by omega, Nat.pow_succ,
              Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm qHi 2]
      · intro J1 hJ1
        wp_unfold
        refine ⟨fun hca0 => ?_, fun hcaNe0 => ?_⟩
        · have hcaNat0 : carry.toNat = 0 := by rw [hca0]; rfl
          have hr1Val : limbsVal (r1.take nb.toNat) =
              2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat := by
            rw [hcaNat0, Nat.mul_zero, Nat.add_zero] at hshlEq; exact hshlEq
          refine wp_join_group (ts := [i64]) (fun gv m' => J1 gv m') (fun _ _ _ h => h) ?_
          intro J1b hJ1b
          refine wp_call_spec hCmpF ?_
          dsimp only [vals, Arg.val]
          refine ⟨r1, bXs, R, by omega, hnbB, by framecalc using hm1, ?_⟩
          wp_unfold
          refine ⟨fun hge0 => ?_, fun hlt0 => ?_⟩
          · have hBle : B ≤ limbsVal (r1.take nb.toNat) :=
              (cmpResult64_sge_zero_iff _ _).mp (by simpa using hge0)
            exact hJ1b (1, ()) m1
              (hJ1 (1, ()) m1 ⟨rfl, ⟨fun _ => by rwa [← hr1Val], fun _ => by decide⟩⟩)
          · have hnot : ¬ B ≤ limbsVal (r1.take nb.toNat) := fun h => by
              have hlt0' : (0#64 : BitVec 64).sle
                  (cmpResult64 (limbsVal (r1.take nb.toNat)) (limbsVal (bXs.take nb.toNat))) =
                  false := by simpa using hlt0
              rw [(cmpResult64_sge_zero_iff _ _).mpr h] at hlt0'
              cases hlt0'
            exact hJ1b (carry, ()) m1
              (hJ1 (carry, ()) m1
                ⟨rfl, ⟨fun h => absurd hca0 h, fun h => absurd (by rwa [hr1Val]) hnot⟩⟩)
        · have hcaNat1 : carry.toNat = 1 := by
            have hne : carry.toNat ≠ 0 := fun h0 => hcaNe0 (BitVec.eq_of_toNat_eq h0)
            omega
          have hs1 := hshlEq
          rw [hcaNat1, Nat.mul_one] at hs1
          have hBle : B ≤ 2 * limbsVal (rCur.take nb.toNat) + cinBv.toNat := by omega
          exact hJ1 (carry, ()) m1 ⟨rfl, ⟨fun _ => hBle, fun _ => hcaNe0⟩⟩
    · have hbit0 : bit.toNat = 0 := by
        have : ¬ 0 < bit.toNat := by simpa [BitVec.ult] using hle
        omega
      rw [hbit0] at hqwEq hinv
      simp only [Nat.pow_zero, Nat.mul_one, Nat.div_one, Nat.sub_zero] at hqwEq hinv
      rw [← hqwEq] at hinv
      exact hQ qw rCur ml hrCurL hrDrop hrLtB hinv hml
  · intro J hJ
    wp_unfold
    refine hJ 64 (0, 64, ()) m ⟨rXs, 0, by decide, by decide, rfl, rfl, hRLtB, by simp, ?_, hm⟩
    have hlt := aw.isLt
    have h64 : (64 : BitVec 64).toNat = 64 := rfl
    rw [h64, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.div_eq_of_lt hlt,
      Nat.add_zero, Nat.mul_zero, Nat.zero_add]

/-! ## 7. `bi_bn_divmod_wp` -/

theorem bi_bn_divmod_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hWord : Γ.Has "bi_bn_divmod_word" biBnDivmodWordSpec) :
    ∀ xs m Q X, bnDivModSpec xs m Q X → Func.wp Γ bi_bn_divmod.body xs m Q X := by
  rintro ⟨a, na, b, nb, qOut, rOut, ⟨⟩⟩ m Q X
    ⟨aXs, bXs, qXs, rXs, R, hnaPos, hnbPos, hnaA, hnbB, hnaQ, hnbR, hbTop, hm, hQ⟩
  let B := limbsVal (bXs.take nb.toNat)
  have hBPos : 0 < B := limbsVal_pos_of_top_lo hnbPos hnbB hbTop
  dsimp only [Func.wp, bi_bn_divmod, bi_bn_divmod_body]
  refine wp_call_spec hZero ?_
  dsimp only [vals, Arg.val]
  refine ⟨qXs, array64 a aXs ⋆ array64 b bXs ⋆ array64 rOut rXs ⋆ R, hnaQ,
    by framecalc using hm, ?_⟩
  intro m1 hm1
  let q0 := List.replicate na.toNat 0#64 ++ qXs.drop na.toNat
  have hq0L : q0.length = qXs.length := by simp [q0, List.length_drop]; omega
  refine wp_call_spec hZero ?_
  dsimp only [vals, Arg.val]
  refine ⟨rXs, array64 a aXs ⋆ array64 b bXs ⋆ array64 qOut q0 ⋆ R, hnbR,
    by framecalc using hm1, ?_⟩
  intro m2 hm2
  let r0 := List.replicate nb.toNat 0#64 ++ rXs.drop nb.toNat
  have hr0L : r0.length = rXs.length := by simp [r0, List.length_drop]; omega
  have hr0Val : limbsVal (r0.take nb.toNat) = 0 := by
    have htk : r0.take nb.toNat = List.replicate nb.toNat 0#64 := by
      dsimp only [r0]
      rw [List.take_append_of_le_length (by simp), List.take_replicate, Nat.min_self]
    rw [htk, limbsVal_replicate_zero_lo]
  refine wp_loop_group (fun n st ml =>
    ∃ (qCur rCur : List (BitVec 64)),
      let i := st.1
      i.toNat ≤ na.toNat ∧
      n = i.toNat ∧
      qCur.length = qXs.length ∧
      rCur.length = rXs.length ∧
      limbsVal (rCur.take nb.toNat) < B ∧
      limbsVal ((aXs.take na.toNat).drop i.toNat) =
        B * limbsVal ((qCur.take na.toNat).drop i.toNat) + limbsVal (rCur.take nb.toNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 qOut qCur ⋆ array64 rOut rCur ⋆ R) ml) ?_ ?_
  · rintro J n ⟨i, ⟨⟩⟩ ml hBack ⟨qCur, rCur, hiLe, hnEq, hqL, hrL, hrLtB, hinv, hml⟩
    dsimp only [Blocks.get_here]
    dsimp only at hiLe hnEq hrLtB hinv
    wp_unfold
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · have hiPos : 0 < i.toNat := by simpa [BitVec.ult] using hgt
      let k := i.toNat - 1
      have hiSub : (i - 1).toNat = k := by
        rw [BitVec.toNat_sub_of_le (by bv_omega), show (1 : BitVec 64).toNat = 1 from rfl]
      have hkA : k < aXs.length := by omega
      have hkQ : k < qCur.length := by omega
      have hpA : a + (i - 1) * 8 = a + BitVec.ofNat 64 (8 * k) := by
        rw [ptr_add_mul8_lo, hiSub]
      have hpQ : qOut + (i - 1) * 8 = qOut + BitVec.ofNat 64 (8 * k) := by
        rw [ptr_add_mul8_lo, hiSub]
      have hLdA : loadVal ml i64 (a + (i - 1) * 8) = some (aXs[k]'hkA) := by
        rw [hpA]
        exact loadVal_array64 (R := array64 b bXs ⋆ array64 qOut qCur ⋆ array64 rOut rCur ⋆ R)
          hkA (by framecalc using hml)
      refine ⟨aXs[k]'hkA, hLdA, ?_⟩
      refine wp_call_spec hWord ?_
      dsimp only [vals, Arg.val]
      refine ⟨bXs, rCur, array64 a aXs ⋆ array64 qOut qCur ⋆ R,
        hnbPos, hnbB, by omega, hBPos, hrLtB, by framecalc using hml, ?_⟩
      dsimp only
      intro qw rCur' m3 hr'L _ hr'LtB hwordEq hm3
      wp_unfold
      obtain ⟨hok, hm4⟩ := store_array64 (m := m3)
        (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 rOut rCur' ⋆ R) qw hkQ
        (by framecalc using hm3)
      rw [← hpQ] at hok hm4
      refine ⟨hok, ?_⟩
      have hinv' : limbsVal ((aXs.take na.toNat).drop k) =
          B * limbsVal (((qCur.set k qw).take na.toNat).drop k) +
            limbsVal (rCur'.take nb.toNat) := by
        have hkTkA : k < (aXs.take na.toNat).length := by simp [List.length_take]; omega
        have hkTkQ : k < ((qCur.set k qw).take na.toNat).length := by
          simp [List.length_take, hqL]; omega
        rw [limbsVal_drop_cons_lo hkTkA, limbsVal_drop_cons_lo hkTkQ,
          List.getElem_take, List.getElem_take, List.getElem_set_self (by simp [hkQ]),
          show k + 1 = i.toNat by omega]
        have hdropQ : ((qCur.set k qw).take na.toNat).drop i.toNat =
            (qCur.take na.toNat).drop i.toNat := by
          rw [List.drop_take, List.drop_take, show i.toNat = k + 1 by omega, list_drop_set_of_lt]
        rw [hdropQ, hinv, Nat.mul_add, Nat.mul_add]
        have hwordB : 2 ^ 64 * limbsVal (rCur.take nb.toNat) + (aXs[k]'hkA).toNat =
            B * qw.toNat + limbsVal (rCur'.take nb.toNat) := hwordEq
        have hcomm : 2 ^ 64 * (B * limbsVal ((qCur.take na.toNat).drop i.toNat)) =
            B * (2 ^ 64 * limbsVal ((qCur.take na.toNat).drop i.toNat)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 64) B, Nat.mul_assoc]
        omega
      refine hBack k (i - 1, ()) _ (by omega)
        ⟨qCur.set k qw, rCur', by rw [hiSub]; omega, by rw [hiSub],
         by simp [hqL], by omega, hr'LtB, by rw [hiSub]; exact hinv',
         by framecalc using hm4⟩
    · have hi0 : i.toNat = 0 := by
        have : ¬ 0 < i.toNat := by simpa [BitVec.ult] using hle
        omega
      rw [hi0, List.drop_zero, List.drop_zero] at hinv
      have hdivEq : limbsVal (qCur.take na.toNat) =
          limbsVal (aXs.take na.toNat) / B := by
        rw [hinv, Nat.mul_add_div hBPos, Nat.div_eq_of_lt hrLtB, Nat.add_zero]
      have hmodEq : limbsVal (rCur.take nb.toNat) =
          limbsVal (aXs.take na.toNat) % B := by
        rw [hinv, Nat.mul_add_mod, Nat.mod_eq_of_lt hrLtB]
      exact hQ qCur rCur ml hqL hrL hdivEq hmodEq hml
  · intro J hJ
    wp_unfold
    refine hJ na.toNat (na, ()) m2 ⟨q0, r0, Nat.le_refl _, rfl, hq0L, hr0L,
      by rw [hr0Val]; exact hBPos, ?_, by framecalc using hm2⟩
    have hda : (aXs.take na.toNat).drop na.toNat = [] :=
      List.drop_eq_nil_of_le (by simp [List.length_take]; omega)
    have hdq : (q0.take na.toNat).drop na.toNat = [] :=
      List.drop_eq_nil_of_le (by simp [List.length_take]; omega)
    rw [hda, hdq, hr0Val]; rfl

end

end LeanQbe.T.Std.BigNum.Proofs
