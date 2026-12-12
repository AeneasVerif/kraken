/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.MagMath
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Pure Arithmetic, Rounding-Error & Spatial Helpers for `arf` (`Flint/Proofs/ArfMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical soundness and separation-logic bridge library
supporting all `32` FrameCalc WP proofs in `Flint/Proofs/ArfCore.lean` and `ArfOps.lean`:
1. Exact `natBitLen` / `limbsVal` / `biLimbs` identities & bit-shift bounds
2. Multi-limb top-64 extraction (`arf_bi_top64`), exact left shift (`arf_bi_shl`), and directed
   rounding right shift (`arf_bi_shr_rnd`: `DOWN`/`UP`/`FLOOR`/`CEIL`/`NEAR`)
3. `ArfWord.Wf`, `ArfVal`, `dyadicVal` sign/abs/order/floor lemmas & exact `ArfRatErrCovers` /
   `ArfRealErrCovers` bounds (`add`, `sub`, `mul`, `div`, `set_fmpq`, `sqrt` via `RealGrind`)
4. `ArfSlot` / `ArfAt` / `ArfLimbsLe` / `region` separation-logic framing helpers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

public section

/-! ## 1. `natBitLen`, `limbsVal`, & `biLimbs` Exact Identities -/

theorem natBitLen_zero : natBitLen 0 = 0 := by
  unfold natBitLen; simp

theorem natBitLen_succ_eq (n : Nat) : natBitLen (n + 1) = 1 + natBitLen ((n + 1) / 2) := by
  conv => lhs; unfold natBitLen
  simp

theorem natBitLen_eq_log2_succ : ∀ {n : Nat}, n ≠ 0 → natBitLen n = Nat.log2 n + 1 := by
  intro n
  refine Nat.strongRecOn n fun k ih hk => ?_
  by_cases h1 : k < 2
  · have hk1 : k = 1 := by omega
    subst hk1; unfold natBitLen; simp [natBitLen_zero]
  · have hdiv_pos : k / 2 ≠ 0 := by omega
    have hdiv_lt : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
    have hbl : natBitLen k = 1 + natBitLen (k / 2) := by
      conv => lhs; unfold natBitLen
      simp [hk]
    have hlog : Nat.log2 k = Nat.log2 (k / 2) + 1 := by
      have hlo1 : 2 ^ Nat.log2 (k / 2) ≤ k / 2 := Nat.log2_self_le hdiv_pos
      have hhi1 : k / 2 < 2 ^ (Nat.log2 (k / 2) + 1) := Nat.lt_log2_self
      have hlo2 : 2 ^ (Nat.log2 (k / 2) + 1) ≤ k := by rw [Nat.pow_succ]; omega
      have hhi2 : k < 2 ^ (Nat.log2 (k / 2) + 2) := by
        rw [Nat.pow_succ 2 (Nat.log2 (k / 2) + 1)]; omega
      have hge := (Nat.le_log2 hk).mpr hlo2
      have hlt := (Nat.log2_lt hk).mpr hhi2
      omega
    rw [hbl, ih (k / 2) hdiv_lt hdiv_pos, hlog]; omega

theorem natBitLen_pos {n : Nat} (hn : 0 < n) : 1 ≤ natBitLen n := by
  rw [natBitLen_eq_log2_succ (by omega)]; omega

theorem natBitLen_bounds {n : Nat} (hn : n ≠ 0) :
    2 ^ (natBitLen n - 1) ≤ n ∧ n < 2 ^ natBitLen n := by
  rw [natBitLen_eq_log2_succ hn, Nat.add_sub_cancel]
  exact ⟨Nat.log2_self_le hn, Nat.lt_log2_self⟩

theorem natBitLen_lt_pow (n : Nat) : n < 2 ^ natBitLen n := by
  by_cases hn : n = 0
  · subst hn; simp [natBitLen_zero]
  · exact (natBitLen_bounds hn).2

theorem natBitLen_le_iff {n k : Nat} : natBitLen n ≤ k ↔ n < 2 ^ k := by
  by_cases hn : n = 0
  · subst hn; simp [natBitLen_zero, Nat.two_pow_pos]
  · rw [natBitLen_eq_log2_succ hn]
    have hlt := Nat.log2_lt hn (k := k)
    omega

theorem natBitLen_eq_of_bounds {n k : Nat} (hk : 1 ≤ k)
    (hlo : 2 ^ (k - 1) ≤ n) (hhi : n < 2 ^ k) : natBitLen n = k := by
  have hle : natBitLen n ≤ k := natBitLen_le_iff.mpr hhi
  have hge : k ≤ natBitLen n := by
    by_cases hlt : natBitLen n < k
    · have hle' : natBitLen n ≤ k - 1 := by omega
      have h1 : n < 2 ^ (k - 1) := natBitLen_le_iff.mp hle'
      omega
    · omega
  omega

theorem natBitLen_mono {a b : Nat} (h : a ≤ b) : natBitLen a ≤ natBitLen b :=
  natBitLen_le_iff.mpr (Nat.lt_of_le_of_lt h (natBitLen_lt_pow b))

theorem natBitLen_mul_two_pow {n : Nat} (hn : n ≠ 0) (k : Nat) :
    natBitLen (n * 2 ^ k) = natBitLen n + k := by
  obtain ⟨hlo, hhi⟩ := natBitLen_bounds hn
  have hpos : 1 ≤ natBitLen n := natBitLen_pos (Nat.pos_of_ne_zero hn)
  apply natBitLen_eq_of_bounds (by omega)
  · have heq : natBitLen n + k - 1 = (natBitLen n - 1) + k := by omega
    rw [heq, Nat.pow_add]
    exact Nat.mul_le_mul_right (2 ^ k) hlo
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos k)

theorem natBitLen_bv64_eq_sub_clz {x : BitVec 64} (hx : x ≠ 0#64) :
    natBitLen x.toNat = 64 - x.clz.toNat := by
  obtain ⟨h1, _, hlo, hhi, _⟩ := bv64_clz_bits_bounds hx
  exact natBitLen_eq_of_bounds h1 hlo hhi

private theorem limbLenNat_lt_pow {n : Nat} : n < 2 ^ (64 * limbLenNat n) := by
  by_cases h0 : n = 0
  · subst h0; simp [limbLenNat]
  · unfold limbLenNat; simp only [h0, ↓reduceIte]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem natBitLen_le_64_mul_biLimbs (z : Int) : natBitLen z.natAbs ≤ 64 * biLimbs z :=
  natBitLen_le_iff.mpr limbLenNat_lt_pow

theorem natBitLen_gt_64_mul_biLimbs_pred {z : Int} (hz : z ≠ 0) :
    64 * (biLimbs z - 1) < natBitLen z.natAbs := by
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  rw [natBitLen_eq_log2_succ hne]
  unfold biLimbs limbLenNat
  simp only [hne, ↓reduceIte]
  omega

theorem biLimbs_le_of_natBitLen {z : Int} {p : Nat} (h : natBitLen z.natAbs ≤ p) :
    biLimbs z ≤ (p + 63) / 64 := by
  unfold biLimbs
  apply limbLenNat_le_of_lt_pow
  have h1 : z.natAbs < 2 ^ p := natBitLen_le_iff.mp h
  have h2 : p ≤ 64 * ((p + 63) / 64) := by omega
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

theorem biLimbs_mul_two_pow_le (z : Int) (k : Nat) :
    biLimbs (z * ((2 ^ k : Nat) : Int)) ≤ arfShlLimbs (biLimbs z) k := by
  unfold biLimbs arfShlLimbs
  apply limbLenNat_le_of_lt_pow
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h1 : z.natAbs < 2 ^ (64 * limbLenNat z.natAbs) := limbLenNat_lt_pow
  have h2 : z.natAbs * 2 ^ k < 2 ^ (64 * limbLenNat z.natAbs + k) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k)
  have h3 : 64 * limbLenNat z.natAbs + k ≤
      64 * (limbLenNat z.natAbs + k / 64 + if k % 64 ≠ 0 then 1 else 0) := by
    split <;> omega
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) h3)

theorem biLimbs_of_shr_rnd_le {z q : Int} {sh : Nat} (hz : z ≠ 0) (hsh : 1 ≤ sh)
    (hq : q.natAbs ≤ z.natAbs / 2 ^ sh + 1) : biLimbs q ≤ biLimbs z := by
  unfold biLimbs
  apply limbLenNat_le_of_lt_pow
  have hna : 1 ≤ limbLenNat z.natAbs := by
    unfold limbLenNat; simp [Int.natAbs_ne_zero.mpr hz]
  have hzlt : z.natAbs < 2 ^ (64 * limbLenNat z.natAbs) := limbLenNat_lt_pow
  have h2le : 2 ≤ 2 ^ sh := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsh; simpa using this
  have hdiv : z.natAbs / 2 ^ sh ≤ z.natAbs / 2 := Nat.div_le_div_left h2le (by decide)
  have hpow2 : 2 ^ (64 * limbLenNat z.natAbs) = 2 * 2 ^ (64 * limbLenNat z.natAbs - 1) := by
    have heq : 64 * limbLenNat z.natAbs = (64 * limbLenNat z.natAbs - 1) + 1 := by omega
    conv => lhs; rw [heq]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hhalf : 1 ≤ 2 ^ (64 * limbLenNat z.natAbs - 1) := Nat.one_le_two_pow
  have hge2 : 2 ≤ 2 ^ (64 * limbLenNat z.natAbs - 1) := by
    have h1 : 1 ≤ 64 * limbLenNat z.natAbs - 1 := by omega
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1; simpa using this
  omega

theorem natBitLen_limbsVal_eq {xs : List (BitVec 64)} {n : Nat}
    (hn : 1 ≤ n) (hlen : xs.length = n) (htop : xs[n - 1]'(by omega) ≠ 0#64) :
    natBitLen (limbsVal xs) = (n - 1) * 64 + (64 - (xs[n - 1]'(by omega)).clz.toNat) := by
  have hsplit : xs = xs.take (n - 1) ++ [xs[n - 1]'(by omega)] := by
    have h1 := list_take_succ_append (xs := xs) (i := n - 1) (by omega)
    have h2 : xs.take (n - 1 + 1) = xs := by
      rw [show n - 1 + 1 = xs.length by omega, List.take_length]
    rw [h2] at h1; exact h1
  have hval : limbsVal xs = limbsVal (xs.take (n - 1)) +
      2 ^ (64 * (n - 1)) * (xs[n - 1]'(by omega)).toNat := by
    conv => lhs; rw [hsplit]
    rw [limbsVal_snoc, List.length_take_of_le (by omega)]
  have hlow : limbsVal (xs.take (n - 1)) < 2 ^ (64 * (n - 1)) := limbsVal_take_lt_pow xs (n - 1)
  obtain ⟨hb1, _, hlo, hhi, _⟩ := bv64_clz_bits_bounds htop
  let bt := 64 - (xs[n - 1]'(by omega)).clz.toNat
  apply natBitLen_eq_of_bounds (by omega)
  · have heq : (n - 1) * 64 + bt - 1 = 64 * (n - 1) + (bt - 1) := by omega
    rw [heq, Nat.pow_add, hval]
    have hm := Nat.mul_le_mul_left (2 ^ (64 * (n - 1))) hlo
    dsimp only [bt]; omega
  · have heq : (n - 1) * 64 + bt = 64 * (n - 1) + bt := by omega
    rw [heq, Nat.pow_add, hval]
    have h1 : (xs[n - 1]'(by omega)).toNat + 1 ≤ 2 ^ bt := by dsimp only [bt]; omega
    have hm := Nat.mul_le_mul_left (2 ^ (64 * (n - 1))) h1
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

/-! ## 2. Bit-Level Helpers for `arf_bi_top64`, `arf_bi_shl`, & `arf_bi_shr_rnd` -/

theorem bv64_shl_clz_bounds {w : BitVec 64} (hw : w ≠ 0#64) :
    2 ^ 63 ≤ (w <<< (w.clz.toNat % 64)).toNat ∧
    (w <<< (w.clz.toNat % 64)).toNat = w.toNat * 2 ^ (64 - natBitLen w.toNat) := by
  obtain ⟨h1, h64, hlo, hhi, _⟩ := bv64_clz_bits_bounds hw
  have hbl : natBitLen w.toNat = 64 - w.clz.toNat := natBitLen_bv64_eq_sub_clz hw
  have hclzLt : w.clz.toNat < 64 := by omega
  have hmod : w.clz.toNat % 64 = w.clz.toNat := Nat.mod_eq_of_lt hclzLt
  have hfit : w.toNat * 2 ^ w.clz.toNat < 2 ^ 64 := by
    have hm := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos w.clz.toNat)
    rw [← Nat.pow_add, show 64 - w.clz.toNat + w.clz.toNat = 64 by omega] at hm
    exact hm
  have heq : (w <<< (w.clz.toNat % 64)).toNat = w.toNat * 2 ^ w.clz.toNat := by
    rw [hmod]; exact bv64_shl_toNat_eq hfit
  have hge : 2 ^ 63 ≤ w.toNat * 2 ^ w.clz.toNat := by
    have hm := Nat.mul_le_mul_right (2 ^ w.clz.toNat) hlo
    rw [← Nat.pow_add, show 64 - w.clz.toNat - 1 + w.clz.toNat = 63 by omega] at hm
    exact hm
  rw [heq, hbl, show 64 - (64 - w.clz.toNat) = w.clz.toNat by omega]
  exact ⟨hge, rfl⟩

theorem top64_multi_lz0 {xs : List (BitVec 64)} {n : Nat}
    (hn : 2 ≤ n) (hlen : xs.length = n)
    (htop : xs[n - 1]'(by omega) ≠ 0#64) (hlz0 : (xs[n - 1]'(by omega)).clz = 0#64) :
    let w_top := xs[n - 1]'(by omega)
    let v := limbsVal xs
    let bl := natBitLen v
    64 < bl ∧ 2 ^ 63 ≤ w_top.toNat ∧
    w_top.toNat = v / 2 ^ (bl - 64) ∧
    (v % 2 ^ (bl - 64) = 0 ↔ ∀ i (hi : i < n - 1), xs[i]'(by omega) = 0#64) := by
  dsimp only
  have hbl : natBitLen (limbsVal xs) = (n - 1) * 64 + 64 := by
    rw [natBitLen_limbsVal_eq (by omega) hlen htop, hlz0]; simp
  have hsplit : xs = xs.take (n - 1) ++ [xs[n - 1]'(by omega)] := by
    have h1 := list_take_succ_append (xs := xs) (i := n - 1) (by omega)
    have h2 : xs.take (n - 1 + 1) = xs := by
      rw [show n - 1 + 1 = xs.length by omega, List.take_length]
    rw [h2] at h1; exact h1
  have hval : limbsVal xs = limbsVal (xs.take (n - 1)) +
      2 ^ (64 * (n - 1)) * (xs[n - 1]'(by omega)).toNat := by
    conv => lhs; rw [hsplit]
    rw [limbsVal_snoc, List.length_take_of_le (by omega)]
  have hlow : limbsVal (xs.take (n - 1)) < 2 ^ (64 * (n - 1)) := limbsVal_take_lt_pow xs (n - 1)
  have hsub : natBitLen (limbsVal xs) - 64 = 64 * (n - 1) := by rw [hbl]; omega
  obtain ⟨_, _, hlo, _, _⟩ := bv64_clz_bits_bounds htop
  rw [hlz0] at hlo
  have htop63 : 2 ^ 63 ≤ (xs[n - 1]'(by omega)).toNat := by simpa using hlo
  have hdiv : limbsVal xs / 2 ^ (64 * (n - 1)) = (xs[n - 1]'(by omega)).toNat := by
    rw [hval, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hmod : limbsVal xs % 2 ^ (64 * (n - 1)) = limbsVal (xs.take (n - 1)) := by
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  refine ⟨by rw [hbl]; omega, htop63, by rw [hsub, hdiv], ?_⟩
  rw [hsub, hmod, limbsVal_zero_iff]
  constructor
  · intro hall i hi
    have hmem : xs[i]'(by omega) ∈ xs.take (n - 1) := by
      have : (xs.take (n - 1))[i]'(by simp [hlen]; omega) = xs[i]'(by omega) :=
        List.getElem_take
      rw [← this]; exact List.getElem_mem _
    exact hall _ hmem
  · intro hall y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hilt : i < n - 1 := by simp [hlen] at hi; omega
    simpa [List.getElem_take] using hall i hilt

theorem top64_multi_lz_pos {xs : List (BitVec 64)} {n : Nat}
    (hn : 2 ≤ n) (hlen : xs.length = n)
    (htop : xs[n - 1]'(by omega) ≠ 0#64) (hlzPos : (xs[n - 1]'(by omega)).clz ≠ 0#64) :
    let w_top := xs[n - 1]'(by omega)
    let w_prev := xs[n - 2]'(by omega)
    let lz := w_top.clz
    let top := (w_top <<< (lz.toNat % 64)) ||| (w_prev >>> ((64#64 - lz).toNat % 64))
    let v := limbsVal xs
    let bl := natBitLen v
    64 < bl ∧ 2 ^ 63 ≤ top.toNat ∧
    top.toNat = v / 2 ^ (bl - 64) ∧
    (v % 2 ^ (bl - 64) = 0 ↔
      ((w_prev <<< (lz.toNat % 64)) = 0#64 ∧ ∀ i (hi : i < n - 2), xs[i]'(by omega) = 0#64)) := by
  dsimp only
  let w_top := xs[n - 1]'(by omega)
  let w_prev := xs[n - 2]'(by omega)
  let lz := w_top.clz
  obtain ⟨hb1, hb64, hlo, hhi, hsub64⟩ := bv64_clz_bits_bounds htop
  have hlz0 : 0 < lz.toNat := bv64_ne_zero_toNat_pos hlzPos
  have hlzLt : lz.toNat < 64 := by dsimp only [lz, w_top]; omega
  have hrshLt : (64#64 - lz).toNat < 64 := by dsimp only [lz, w_top] at hlz0 hsub64 ⊢; omega
  have hrshEq : (64#64 - lz).toNat = 64 - lz.toNat := hsub64
  have hbl : natBitLen (limbsVal xs) = (n - 1) * 64 + (64 - lz.toNat) :=
    natBitLen_limbsVal_eq (by omega) hlen htop
  have hbl64 : 64 < natBitLen (limbsVal xs) := by rw [hbl]; omega
  have hshEq : natBitLen (limbsVal xs) - 64 = 64 * (n - 2) + (64 - lz.toNat) := by
    rw [hbl]; omega
  have hsplit : xs = (xs.take (n - 2) ++ [w_prev]) ++ [w_top] := by
    have h1 := list_take_succ_append (xs := xs) (i := n - 1) (by omega)
    have h1' : xs.take (n - 1 + 1) = xs := by
      rw [show n - 1 + 1 = xs.length by omega, List.take_length]
    rw [h1'] at h1
    have h2 := list_take_succ_append (xs := xs) (i := n - 2) (by omega)
    have h2' : xs.take (n - 2 + 1) = xs.take (n - 1) := by congr 1; omega
    rw [h2'] at h2
    rw [h2] at h1; exact h1
  have hval : limbsVal xs = limbsVal (xs.take (n - 2)) +
      2 ^ (64 * (n - 2)) * w_prev.toNat + 2 ^ (64 * (n - 1)) * w_top.toNat := by
    conv => lhs; rw [hsplit]
    rw [limbsVal_snoc, limbsVal_snoc, List.length_append, List.length_singleton,
      List.length_take_of_le (by omega), show n - 2 + 1 = n - 1 by omega]
  have hlow : limbsVal (xs.take (n - 2)) < 2 ^ (64 * (n - 2)) := limbsVal_take_lt_pow xs (n - 2)
  have htopShl : (w_top <<< (lz.toNat % 64)).toNat = w_top.toNat * 2 ^ lz.toNat := by
    rw [Nat.mod_eq_of_lt hlzLt]
    apply bv64_shl_toNat_eq
    have hm := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos lz.toNat)
    rw [← Nat.pow_add, show 64 - lz.toNat + lz.toNat = 64 by omega] at hm
    exact hm
  have hprevShr : (w_prev >>> ((64#64 - lz).toNat % 64)).toNat =
      w_prev.toNat / 2 ^ (64 - lz.toNat) := by
    rw [Nat.mod_eq_of_lt hrshLt, hrshEq]; exact bv64_shr_toNat_eq w_prev _
  have hprevHiLt : w_prev.toNat / 2 ^ (64 - lz.toNat) < 2 ^ lz.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show lz.toNat + (64 - lz.toNat) = 64 by omega]
    exact w_prev.isLt
  have htopOr : ((w_top <<< (lz.toNat % 64)) ||| (w_prev >>> ((64#64 - lz).toNat % 64))).toNat =
      w_top.toNat * 2 ^ lz.toNat + w_prev.toNat / 2 ^ (64 - lz.toNat) := by
    rw [BitVec.toNat_or, htopShl, hprevShr,
      show w_top.toNat * 2 ^ lz.toNat = w_top.toNat <<< lz.toNat by rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt hprevHiLt, Nat.shiftLeft_eq]
  have htop63 : 2 ^ 63 ≤ ((w_top <<< (lz.toNat % 64)) |||
      (w_prev >>> ((64#64 - lz).toNat % 64))).toNat := by
    rw [htopOr]
    have hm := Nat.mul_le_mul_right (2 ^ lz.toNat) hlo
    have hpow63 : 2 ^ (64 - lz.toNat - 1) * 2 ^ lz.toNat = 2 ^ 63 := by
      rw [← Nat.pow_add]; congr 1; omega
    dsimp only [lz, w_top] at hm hpow63 ⊢
    rw [hpow63] at hm
    exact Nat.le_add_right_of_le hm
  let q := w_top.toNat * 2 ^ lz.toNat + w_prev.toNat / 2 ^ (64 - lz.toNat)
  let r := limbsVal (xs.take (n - 2)) +
      2 ^ (64 * (n - 2)) * (w_prev.toNat % 2 ^ (64 - lz.toNat))
  have hdecomp : limbsVal xs = r + 2 ^ (64 * (n - 2) + (64 - lz.toNat)) * q := by
    have hdivmod := (Nat.div_add_mod w_prev.toNat (2 ^ (64 - lz.toNat))).symm
    have hpow1 : 2 ^ (64 * (n - 1)) =
        2 ^ (64 * (n - 2) + (64 - lz.toNat)) * 2 ^ lz.toNat := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (64 * (n - 2) + (64 - lz.toNat)) =
        2 ^ (64 * (n - 2)) * 2 ^ (64 - lz.toNat) := Nat.pow_add ..
    dsimp only [q, r]
    rw [hval, hpow1]
    conv => lhs; arg 1; arg 2; arg 2; rw [hdivmod]
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← hpow2]
    have hcomm : 2 ^ (64 * (n - 2) + (64 - lz.toNat)) * 2 ^ lz.toNat * w_top.toNat =
        2 ^ (64 * (n - 2) + (64 - lz.toNat)) * (w_top.toNat * 2 ^ lz.toNat) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ lz.toNat)]
    rw [hcomm]; omega
  have hrLt : r < 2 ^ (64 * (n - 2) + (64 - lz.toNat)) := by
    dsimp only [r]
    rw [Nat.pow_add]
    have hmlt := Nat.mod_lt w_prev.toNat (Nat.two_pow_pos (64 - lz.toNat))
    have h1 : w_prev.toNat % 2 ^ (64 - lz.toNat) + 1 ≤ 2 ^ (64 - lz.toNat) := by omega
    have hm := Nat.mul_le_mul_left (2 ^ (64 * (n - 2))) h1
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  have hdiv : limbsVal xs / 2 ^ (64 * (n - 2) + (64 - lz.toNat)) = q := by
    rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrLt, Nat.zero_add]
  have hmod : limbsVal xs % 2 ^ (64 * (n - 2) + (64 - lz.toNat)) = r := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrLt]
  have hprevShlZero : (w_prev <<< (lz.toNat % 64) = 0#64) ↔
      w_prev.toNat % 2 ^ (64 - lz.toNat) = 0 := by
    rw [Nat.mod_eq_of_lt hlzLt]
    have hto : (w_prev <<< lz.toNat).toNat =
        (w_prev.toNat % 2 ^ (64 - lz.toNat)) * 2 ^ lz.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hdivm := (Nat.div_add_mod w_prev.toNat (2 ^ (64 - lz.toNat))).symm
      have hpow64 : 2 ^ (64 - lz.toNat) * 2 ^ lz.toNat = 2 ^ 64 := by
        rw [← Nat.pow_add, show 64 - lz.toNat + lz.toNat = 64 by omega]
      have hlt64 : (w_prev.toNat % 2 ^ (64 - lz.toNat)) * 2 ^ lz.toNat < 2 ^ 64 := by
        rw [← hpow64]
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      conv => lhs; arg 1; arg 1; rw [hdivm]
      rw [Nat.add_mul, Nat.mul_comm (2 ^ (64 - lz.toNat)), Nat.mul_assoc, hpow64,
        Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt64]
    constructor
    · intro h0
      have h1 := congrArg BitVec.toNat h0
      rw [hto, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
      have hp := Nat.two_pow_pos lz.toNat
      exact (Nat.mul_eq_zero.mp h1).resolve_right (by omega)
    · intro h0
      apply BitVec.eq_of_toNat_eq; rw [hto, h0, Nat.zero_mul]; rfl
  refine ⟨hbl64, htop63, by rw [hshEq, hdiv, htopOr], ?_⟩
  rw [hshEq, hmod, hprevShlZero]
  have hr0 : r = 0 ↔ w_prev.toNat % 2 ^ (64 - lz.toNat) = 0 ∧ limbsVal (xs.take (n - 2)) = 0 := by
    dsimp only [r]
    have hp := Nat.two_pow_pos (64 * (n - 2))
    constructor
    · intro h0
      have hm0 : 2 ^ (64 * (n - 2)) * (w_prev.toNat % 2 ^ (64 - lz.toNat)) = 0 := by omega
      exact ⟨(Nat.mul_eq_zero.mp hm0).resolve_left (by omega), by omega⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
  rw [hr0, limbsVal_zero_iff]
  constructor
  · rintro ⟨h1, hall⟩
    refine ⟨h1, fun i hi => ?_⟩
    have hmem : xs[i]'(by omega) ∈ xs.take (n - 2) := by
      have : (xs.take (n - 2))[i]'(by simp [hlen]; omega) = xs[i]'(by omega) := List.getElem_take
      rw [← this]; exact List.getElem_mem _
    exact hall _ hmem
  · rintro ⟨h1, hall⟩
    refine ⟨h1, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hilt : i < n - 2 := by simp [hlen] at hi; omega
    simpa [List.getElem_take] using hall i hilt

theorem bv64_shl_or_carry {w carry : BitVec 64} {bs : Nat}
    (hbs1 : 1 ≤ bs) (hbs63 : bs < 64) (hc : carry.toNat < 2 ^ bs) :
    ((w <<< (bs % 64)) ||| carry).toNat + 2 ^ 64 * (w >>> ((64 - bs) % 64)).toNat =
      w.toNat * 2 ^ bs + carry.toNat ∧
    (w >>> ((64 - bs) % 64)).toNat < 2 ^ bs := by
  have hm1 : bs % 64 = bs := Nat.mod_eq_of_lt hbs63
  have hm2 : (64 - bs) % 64 = 64 - bs := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2, bv64_shr_toNat_eq]
  have hpow64 : 2 ^ (64 - bs) * 2 ^ bs = 2 ^ 64 := by
    rw [← Nat.pow_add, show 64 - bs + bs = 64 by omega]
  have hshl : (w <<< bs).toNat = (w.toNat % 2 ^ (64 - bs)) * 2 ^ bs := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hdivm := (Nat.div_add_mod w.toNat (2 ^ (64 - bs))).symm
    have hlt64 : (w.toNat % 2 ^ (64 - bs)) * 2 ^ bs < 2 ^ 64 := by
      rw [← hpow64]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    conv => lhs; arg 1; arg 1; rw [hdivm]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ (64 - bs)), Nat.mul_assoc, hpow64,
      Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt64]
  have hor : ((w <<< bs) ||| carry).toNat = (w.toNat % 2 ^ (64 - bs)) * 2 ^ bs + carry.toNat := by
    rw [BitVec.toNat_or, hshl,
      show (w.toNat % 2 ^ (64 - bs)) * 2 ^ bs = (w.toNat % 2 ^ (64 - bs)) <<< bs by
        rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt hc, Nat.shiftLeft_eq]
  have hdivLt : w.toNat / 2 ^ (64 - bs) < 2 ^ bs := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hpow64]; exact w.isLt
  refine ⟨?_, hdivLt⟩
  rw [hor]
  have hdivm := (Nat.div_add_mod w.toNat (2 ^ (64 - bs))).symm
  conv => rhs; arg 1; arg 1; rw [hdivm]
  rw [Nat.add_mul, Nat.mul_comm (2 ^ (64 - bs)), Nat.mul_assoc, hpow64]
  omega

theorem limbsVal_shl_bs0 (src : List (BitVec 64)) (ws : Nat) :
    limbsVal (List.replicate ws 0#64 ++ src) = limbsVal src * 2 ^ (64 * ws) := by
  rw [limbsVal_append, limbsVal_replicate_zero, List.length_replicate, Nat.zero_add, Nat.mul_comm]

theorem bv64_shr_combine_mul {loW hiW : BitVec 64} {bs : Nat}
    (hbs1 : 1 ≤ bs) (hbs63 : bs < 64) :
    (((loW >>> (bs % 64)) ||| (hiW <<< ((64 - bs) % 64))).toNat) * 2 ^ bs +
        loW.toNat % 2 ^ bs =
      loW.toNat + 2 ^ 64 * (hiW.toNat % 2 ^ bs) := by
  have hm1 : bs % 64 = bs := Nat.mod_eq_of_lt hbs63
  have hm2 : (64 - bs) % 64 = 64 - bs := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2]
  have hpow64 : 2 ^ (64 - bs) * 2 ^ bs = 2 ^ 64 := by
    rw [← Nat.pow_add, show 64 - bs + bs = 64 by omega]
  have hlo : (loW >>> bs).toNat = loW.toNat / 2 ^ bs := bv64_shr_toNat_eq loW bs
  have hloLt : loW.toNat / 2 ^ bs < 2 ^ (64 - bs) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow64]; exact loW.isLt
  have hhi : (hiW <<< (64 - bs)).toNat = (hiW.toNat % 2 ^ bs) * 2 ^ (64 - bs) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hdivm := (Nat.div_add_mod hiW.toNat (2 ^ bs)).symm
    have hlt64 : (hiW.toNat % 2 ^ bs) * 2 ^ (64 - bs) < 2 ^ 64 := by
      rw [← hpow64, Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    conv => lhs; arg 1; arg 1; rw [hdivm]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ bs), Nat.mul_assoc, Nat.mul_comm (2 ^ bs), hpow64,
      Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt64]
  have hor : ((loW >>> bs) ||| (hiW <<< (64 - bs))).toNat =
      (hiW.toNat % 2 ^ bs) * 2 ^ (64 - bs) + loW.toNat / 2 ^ bs := by
    rw [BitVec.toNat_or, Nat.or_comm, hhi, hlo,
      show (hiW.toNat % 2 ^ bs) * 2 ^ (64 - bs) = (hiW.toNat % 2 ^ bs) <<< (64 - bs) by
        rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt hloLt, Nat.shiftLeft_eq]
  rw [hor, Nat.add_mul, Nat.mul_assoc, hpow64]
  have hdm := Nat.div_add_mod loW.toNat (2 ^ bs)
  rw [Nat.mul_comm (2 ^ bs)] at hdm
  omega

theorem limbsVal_shr_bs0 {src : List (BitVec 64)} {ws na : Nat}
    (hws : ws < na) (hna : na ≤ src.length) :
    limbsVal ((src.drop ws).take (na - ws)) = limbsVal (src.take na) / 2 ^ (64 * ws) := by
  have hsp : src.take na = src.take ws ++ (src.drop ws).take (na - ws) := by
    have h1 := (List.take_append_drop ws (src.take na)).symm
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h1
    exact h1
  have hval : limbsVal (src.take na) =
      limbsVal (src.take ws) + 2 ^ (64 * ws) * limbsVal ((src.drop ws).take (na - ws)) := by
    conv => lhs; rw [hsp]
    rw [limbsVal_append, List.length_take_of_le (by omega)]
  have hlow : limbsVal (src.take ws) < 2 ^ (64 * ws) := limbsVal_take_lt_pow src ws
  rw [hval, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]

theorem limbsVal_shr_bit_extract {src : List (BitVec 64)} {na shift : Nat}
    (hna : na ≤ src.length) (hsh : 1 ≤ shift) :
    let hw := (shift - 1) / 64
    let hb := (shift - 1) % 64
    let v := limbsVal (src.take na)
    let halfBit := if hw < na then ((src[hw]! >>> hb) &&& 1#64) else 0#64
    let belowHalf := (∃ i < min hw na, src[i]! ≠ 0#64) ∨
      (hw < na ∧ 0 < hb ∧ (src[hw]! &&& ((1#64 <<< hb) - 1#64)) ≠ 0#64)
    (halfBit ≠ 0#64 ↔ 2 ^ (shift - 1) ≤ v % 2 ^ shift) ∧
    (belowHalf ↔ v % 2 ^ (shift - 1) ≠ 0) := by
  dsimp only
  let hw := (shift - 1) / 64
  let hb := (shift - 1) % 64
  let v := limbsVal (src.take na)
  have hshEq : shift - 1 = 64 * hw + hb := by omega
  have hhbLt : hb < 64 := by omega
  by_cases hlt : hw < na
  · have hhwLen : hw < src.length := by omega
    have hsp : src.take na = src.take hw ++ src[hw] :: (src.drop (hw + 1)).take (na - hw - 1) := by
      have h1 := (List.take_append_drop hw (src.take na)).symm
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h1
      have h2 : (src.drop hw).take (na - hw) =
          src[hw] :: (src.drop (hw + 1)).take (na - hw - 1) := by
        have hd := List.drop_eq_getElem_cons hhwLen
        have hsub : na - hw = (na - hw - 1) + 1 := by omega
        conv => lhs; rw [hd, hsub, List.take_succ_cons]
      rw [h2] at h1; exact h1
    have hvEq : v = limbsVal (src.take hw) +
        2 ^ (64 * hw) * (src[hw].toNat +
          2 ^ 64 * limbsVal ((src.drop (hw + 1)).take (na - hw - 1))) := by
      dsimp only [v]; conv => lhs; rw [hsp]
      rw [limbsVal_append, limbsVal_cons, List.length_take_of_le (by omega)]
    have hlow : limbsVal (src.take hw) < 2 ^ (64 * hw) := limbsVal_take_lt_pow src hw
    let hi := limbsVal ((src.drop (hw + 1)).take (na - hw - 1))
    let w := src[hw]
    have hgetBang : src[hw]! = w := getElem!_pos src hw hhwLen
    have hpowS1 : 2 ^ (shift - 1) = 2 ^ (64 * hw) * 2 ^ hb := by rw [hshEq, Nat.pow_add]
    have hpowS : 2 ^ shift = 2 ^ (64 * hw) * 2 ^ (hb + 1) := by
      rw [show shift = 64 * hw + (hb + 1) by omega, Nat.pow_add]
    have hmodS1 : v % 2 ^ (shift - 1) =
        limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ hb) := by
      have hdvd : 2 ^ hb ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdvd
      have hdm := (Nat.div_add_mod w.toNat (2 ^ hb)).symm
      have hlt_r : limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ hb) <
          2 ^ (64 * hw) * 2 ^ hb := by
        have hm0 := Nat.mod_lt w.toNat (Nat.two_pow_pos hb)
        have h1 : w.toNat % 2 ^ hb + 1 ≤ 2 ^ hb := by omega
        have hm := Nat.mul_le_mul_left (2 ^ (64 * hw)) h1
        rw [Nat.mul_add, Nat.mul_one] at hm; omega
      have hrep : v = (limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ hb)) +
          (2 ^ (64 * hw) * 2 ^ hb) * (w.toNat / 2 ^ hb + c * hi) := by
        rw [hvEq, hc]
        dsimp only [w, hi]
        conv => lhs; arg 2; arg 2; arg 1; rw [hdm]
        grind
      rw [hpowS1, hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_r]
    have hmodS : v % 2 ^ shift =
        limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ (hb + 1)) := by
      have hdvd : 2 ^ (hb + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdvd
      have hdm := (Nat.div_add_mod w.toNat (2 ^ (hb + 1))).symm
      have hlt_r : limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ (hb + 1)) <
          2 ^ (64 * hw) * 2 ^ (hb + 1) := by
        have hm0 := Nat.mod_lt w.toNat (Nat.two_pow_pos (hb + 1))
        have h1 : w.toNat % 2 ^ (hb + 1) + 1 ≤ 2 ^ (hb + 1) := by omega
        have hm := Nat.mul_le_mul_left (2 ^ (64 * hw)) h1
        rw [Nat.mul_add, Nat.mul_one] at hm; omega
      have hrep : v = (limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ (hb + 1))) +
          (2 ^ (64 * hw) * 2 ^ (hb + 1)) * (w.toNat / 2 ^ (hb + 1) + c * hi) := by
        rw [hvEq, hc]
        dsimp only [w, hi]
        conv => lhs; arg 2; arg 2; arg 1; rw [hdm]
        grind
      rw [hpowS, hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_r]
    constructor
    · change (if hw < na then (src[hw]! >>> hb) &&& 1#64 else 0#64) ≠ 0#64 ↔
        2 ^ (shift - 1) ≤ v % 2 ^ shift
      simp only [hlt, ↓reduceIte, hgetBang]
      have hbit : ((w >>> hb) &&& 1#64).toNat = (w.toNat / 2 ^ hb) % 2 := by
        rw [BitVec.toNat_and, bv64_shr_toNat_eq, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.and_one_is_mod]
      have hmod2 : (w.toNat / 2 ^ hb) % 2 = 1 ↔ 2 ^ hb ≤ w.toNat % 2 ^ (hb + 1) := by
        let P := 2 ^ hb
        have hP : 0 < P := Nat.two_pow_pos hb
        have h2P : 2 ^ (hb + 1) = P * 2 := Nat.pow_succ ..
        have hd1 := Nat.div_add_mod w.toNat P
        have hd2 := Nat.div_add_mod (w.toNat / P) 2
        have hm1 := Nat.mod_lt w.toNat hP
        have hm2 : (w.toNat / P) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hrep : w.toNat =
            (P * 2) * (w.toNat / P / 2) + (P * ((w.toNat / P) % 2) + w.toNat % P) := by
          have hmul : P * (w.toNat / P) = P * (2 * (w.toNat / P / 2) + (w.toNat / P) % 2) := by
            rw [hd2]
          rw [Nat.mul_add, ← Nat.mul_assoc] at hmul; omega
        have hlt2P : P * ((w.toNat / P) % 2) + w.toNat % P < P * 2 := by
          rcases Nat.mod_two_eq_zero_or_one (w.toNat / P) with h | h <;> rw [h] <;> omega
        have hmodEq : w.toNat % 2 ^ (hb + 1) = P * ((w.toNat / P) % 2) + w.toNat % P := by
          conv => lhs; rw [h2P, hrep, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2P]
        rw [hmodEq]
        rcases Nat.mod_two_eq_zero_or_one (w.toNat / P) with h | h <;>
          (dsimp only [P] at h hm1 hP ⊢; rw [h]; omega)
      rw [hmodS, hpowS1]
      have hcmp : 2 ^ (64 * hw) * 2 ^ hb ≤
          limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ (hb + 1)) ↔
          2 ^ hb ≤ w.toNat % 2 ^ (hb + 1) := by
        constructor
        · intro h
          by_cases hge : 2 ^ hb ≤ w.toNat % 2 ^ (hb + 1)
          · exact hge
          · have h1 : w.toNat % 2 ^ (hb + 1) + 1 ≤ 2 ^ hb := by omega
            have hm := Nat.mul_le_mul_left (2 ^ (64 * hw)) h1
            rw [Nat.mul_add, Nat.mul_one] at hm; omega
        · intro h
          have hm := Nat.mul_le_mul_left (2 ^ (64 * hw)) h; omega
      rw [hcmp, ← hmod2]
      have h01 : (w.toNat / 2 ^ hb) % 2 < 2 := Nat.mod_lt _ (by decide)
      constructor
      · intro hne
        have hpos : ((w >>> hb) &&& 1#64).toNat ≠ 0 := fun h0 =>
          hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        rw [hbit] at hpos; omega
      · intro h1 h0
        have := congrArg BitVec.toNat h0; rw [hbit] at this; simp at this; omega
    · rw [hmodS1]
      have hmin : min hw na = hw := Nat.min_eq_left (by omega)
      have hmask : ((w &&& ((1#64 <<< hb) - 1#64)) ≠ 0#64) ↔ w.toNat % 2 ^ hb ≠ 0 := by
        have hbv : (w &&& ((1#64 <<< ((BitVec.ofNat 64 hb).toNat % 64)) - 1#64)).toNat =
            w.toNat % 2 ^ (BitVec.ofNat 64 hb).toNat :=
          bv64_and_mask_toNat (x := w) (sh := BitVec.ofNat 64 hb) (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hhbLt)
        have hbn : (BitVec.ofNat 64 hb).toNat = hb := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hbn, Nat.mod_eq_of_lt hhbLt] at hbv
        constructor
        · intro hne h0; exact hne (BitVec.eq_of_toNat_eq (by rw [hbv, h0]; rfl))
        · intro hne h0
          exact hne (by have := congrArg BitVec.toNat h0; rw [hbv] at this; exact this)
      have hlowNz : (∃ i < hw, src[i]! ≠ 0#64) ↔ limbsVal (src.take hw) ≠ 0 := by
        constructor
        · rintro ⟨i, hi, hne⟩ h0
          have hall := limbsVal_zero_iff.mp h0
          have hmem : src[i]'(by omega) ∈ src.take hw := by
            have : (src.take hw)[i]'(by simp; omega) = src[i]'(by omega) := List.getElem_take
            rw [← this]; exact List.getElem_mem _
          exact hne (by rw [getElem!_pos src i (by omega)]; exact hall _ hmem)
        · intro hne
          apply Classical.byContradiction; intro hno
          apply hne; apply limbsVal_zero_iff.mpr; intro y hy
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
          have hilt : i < hw := by simp at hi; omega
          have heq : src[i]! = 0#64 :=
            Classical.byContradiction fun hn => hno ⟨i, hilt, hn⟩
          simpa [List.getElem_take, getElem!_pos src i (by omega)] using heq
      rw [hmin, hlowNz, hgetBang]
      have hne0_iff :
          limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ hb) ≠ 0 ↔
          limbsVal (src.take hw) ≠ 0 ∨ w.toNat % 2 ^ hb ≠ 0 := by
        have hp := Nat.two_pow_pos (64 * hw)
        constructor
        · intro h
          by_cases h1 : limbsVal (src.take hw) = 0
          · right; intro h2; apply h; rw [h1, h2]; simp
          · left; exact h1
        · rintro (h1 | h2) h0
          · omega
          · have hm : 2 ^ (64 * hw) * (w.toNat % 2 ^ hb) = 0 := by omega
            exact h2 ((Nat.mul_eq_zero.mp hm).resolve_left (by omega))
      rw [hne0_iff]
      constructor
      · rintro (h1 | ⟨_, _, h2⟩)
        · exact Or.inl h1
        · exact Or.inr (hmask.mp h2)
      · rintro (h1 | h2)
        · exact Or.inl h1
        · right
          have hhbPos : 0 < hb := by
            by_cases h0 : hb = 0
            · rw [h0] at h2; simp [Nat.pow_zero, Nat.mod_one] at h2
            · omega
          exact ⟨hlt, hhbPos, hmask.mpr h2⟩
  · have hvLt : v < 2 ^ (shift - 1) := by
      have h1 : v < 2 ^ (64 * na) := limbsVal_take_lt_pow src na
      have h2 : 64 * na ≤ shift - 1 := by omega
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
    have hvLtS : v < 2 ^ shift :=
      Nat.lt_of_lt_of_le hvLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hmin : min hw na = na := Nat.min_eq_right (by omega)
    constructor
    · change (if hw < na then (src[hw]! >>> hb) &&& 1#64 else 0#64) ≠ 0#64 ↔
        2 ^ (shift - 1) ≤ v % 2 ^ shift
      simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
      rw [Nat.mod_eq_of_lt hvLtS]; omega
    · change ((∃ i < min hw na, src[i]! ≠ 0#64) ∨
        (hw < na ∧ 0 < hb ∧ (src[hw]! &&& ((1#64 <<< hb) - 1#64)) ≠ 0#64)) ↔
        v % 2 ^ (shift - 1) ≠ 0
      simp only [hlt, false_and, or_false, hmin, Nat.mod_eq_of_lt hvLt]
      constructor
      · rintro ⟨i, hi, hne⟩ h0
        have hall := limbsVal_zero_iff.mp h0
        have hmem : src[i]'(by omega) ∈ src.take na := by
          have : (src.take na)[i]'(by simp; omega) = src[i]'(by omega) := List.getElem_take
          rw [← this]; exact List.getElem_mem _
        exact hne (by rw [getElem!_pos src i (by omega)]; exact hall _ hmem)
      · intro hne
        apply Classical.byContradiction; intro hno
        apply hne; apply limbsVal_zero_iff.mpr; intro y hy
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        have hilt : i < na := by simp at hi; omega
        have heq : src[i]! = 0#64 :=
          Classical.byContradiction fun hn => hno ⟨i, hilt, hn⟩
        simpa [List.getElem_take, getElem!_pos src i (by omega)] using heq

/-- Exact mathematical soundness of all 5 rounding modes in `arf_bi_shr_rnd`. -/
theorem shr_rnd_modes {z : Int} {shift : Nat} {rnd : BitVec 64}
    {halfBit belowHalf remNz incMag : Bool}
    (hsh : 1 ≤ shift)
    (hhalf : halfBit = true ↔ 2 ^ (shift - 1) ≤ z.natAbs % 2 ^ shift)
    (hbelow : belowHalf = true ↔ z.natAbs % 2 ^ (shift - 1) ≠ 0)
    (hrem : remNz = (halfBit || belowHalf))
    (hinc : incMag =
      if remNz then
        if rnd = 1#64 then true
        else if rnd = 2#64 then decide (z < 0)
        else if rnd = 3#64 then decide (¬ z < 0)
        else if rnd = 4#64 then halfBit && (belowHalf || decide ((z.natAbs / 2 ^ shift) % 2 = 1))
        else false
      else false) :
    let qMag := z.natAbs / 2 ^ shift + if incMag then 1 else 0
    let q : Int := if z < 0 then -(qMag : Int) else (qMag : Int)
    q.natAbs ≤ z.natAbs / 2 ^ shift + 1 ∧
    (remNz = false → z = q * ((2 ^ shift : Nat) : Int)) ∧
    (remNz = true →
      (q - 1) * ((2 ^ shift : Nat) : Int) ≤ z ∧ z ≤ (q + 1) * ((2 ^ shift : Nat) : Int)) ∧
    (rnd = 0#64 → q = z.tdiv ((2 ^ shift : Nat) : Int)) ∧
    (rnd = 2#64 → q = z.ediv ((2 ^ shift : Nat) : Int)) ∧
    (rnd = 4#64 →
      (2 * q - 1) * ((2 ^ shift : Nat) : Int) ≤ 2 * z ∧
      2 * z ≤ (2 * q + 1) * ((2 ^ shift : Nat) : Int)) := by
  dsimp only
  let S := 2 ^ shift
  let H := 2 ^ (shift - 1)
  have hS2H : S = 2 * H := by
    dsimp only [S, H]
    have hs : shift = (shift - 1) + 1 := by omega
    conv => lhs; rw [hs]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hHpos : 0 < H := Nat.two_pow_pos _
  have hSpos : 0 < S := Nat.two_pow_pos _
  let q0 := z.natAbs / S
  let r0 := z.natAbs % S
  have hdm : z.natAbs = q0 * S + r0 := by
    have := (Nat.div_add_mod z.natAbs S).symm; rw [Nat.mul_comm S q0] at this; exact this
  have hrLt : r0 < S := Nat.mod_lt _ hSpos
  have hr0_iff : remNz = false ↔ r0 = 0 := by
    rw [hrem, Bool.or_eq_false_iff]
    constructor
    · rintro ⟨hh, hb⟩
      have h1 : ¬ H ≤ r0 := fun h => by rw [hhalf.mpr h] at hh; cases hh
      have h2 : z.natAbs % H = 0 := by
        by_cases h : z.natAbs % H = 0; · exact h
        · rw [hbelow.mpr h] at hb; cases hb
      have hmodH : r0 % H = 0 := by
        have hdvd : H ∣ S := ⟨2, by omega⟩
        rw [← Nat.mod_mod_of_dvd z.natAbs hdvd] at h2; exact h2
      have hltH : r0 < H := by dsimp only [H, r0] at h1 ⊢; omega
      rw [Nat.mod_eq_of_lt hltH] at hmodH; exact hmodH
    · intro h0
      have hmodH : z.natAbs % H = 0 := by
        have hdvd : H ∣ S := ⟨2, by omega⟩
        rw [← Nat.mod_mod_of_dvd z.natAbs hdvd]
        change r0 % H = 0; rw [h0]; simp
      constructor
      · cases hh : halfBit
        · rfl
        · have := hhalf.mp hh; dsimp only [r0, H, S] at h0 ⊢; omega
      · cases hb : belowHalf
        · rfl
        · exact absurd hmodH (hbelow.mp hb)
  have hqMagLe : (if z < 0 then -((q0 + if incMag then 1 else 0 : Nat) : Int)
      else ((q0 + if incMag then 1 else 0 : Nat) : Int)).natAbs ≤ q0 + 1 := by
    by_cases hz : z < 0 <;> cases incMag <;>
      simp only [hz, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  have hdmI : (z.natAbs : Int) = (q0 : Int) * (S : Int) + (r0 : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hdm
    simpa [Int.natCast_add, Int.natCast_mul] using this
  refine ⟨hqMagLe, ?_, ?_, ?_, ?_, ?_⟩
  · intro hremF
    have hr0z : r0 = 0 := hr0_iff.mp hremF
    have hincF : incMag = false := by rw [hinc, hremF]; rfl
    rw [hincF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split
    · rw [Int.neg_mul]; dsimp only [S, q0, r0] at hdmI hr0z ⊢; omega
    · dsimp only [S, q0, r0] at hdmI hr0z ⊢; omega
  · intro _
    cases hincV : incMag <;> split
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.natCast_add, Int.natCast_one,
        Int.sub_mul, Int.add_mul, Int.neg_mul, Int.one_mul]
      dsimp only [S, q0, r0] at hdmI hrLt ⊢
      omega
  · intro hrnd0
    have h01 : (0#64 : BitVec 64) ≠ 1#64 := by decide
    have h02 : (0#64 : BitVec 64) ≠ 2#64 := by decide
    have h03 : (0#64 : BitVec 64) ≠ 3#64 := by decide
    have h04 : (0#64 : BitVec 64) ≠ 4#64 := by decide
    have hincF : incMag = false := by
      rw [hinc, hrnd0]; cases remNz <;> simp [h01, h02, h03, h04]
    rw [hincF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases hz : z with
    | ofNat m =>
      have hnn : ¬ (Int.ofNat m < 0) := by change ¬ ((m : Int) < 0); omega
      simp only [hnn, ↓reduceIte, Int.tdiv]; rfl
    | negSucc m =>
      have hlt : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      simp only [hlt, ↓reduceIte, Int.natAbs_negSucc, Int.tdiv]; rfl
  · intro hrnd2
    have hed := (int_ediv_emod_of_mag z (S : Int) (by omega)).1
    have hSneg : ¬ ((S : Int) < 0) := by omega
    rw [hed]
    simp only [hSneg, Int.natAbs_natCast, ne_eq, eq_iff_iff, iff_false, Decidable.not_not]
    have hincEq : incMag = (decide (z < 0) && decide (r0 ≠ 0)) := by
      rw [hinc, hrnd2]
      by_cases hr : r0 = 0
      · have hrf : remNz = false := hr0_iff.mpr hr
        simp [hrf, hr]
      · have hrt : remNz = true := by
          cases hrv : remNz
          · exact absurd (hr0_iff.mp hrv) hr
          · rfl
        have h21 : (2#64 : BitVec 64) ≠ 1#64 := by decide
        simp [hrt, hr, h21]
    rw [hincEq]
    dsimp only [r0, q0, S] at *
    by_cases hz : z < 0 <;> by_cases hr : z.natAbs % 2 ^ shift = 0 <;> simp [hz, hr]
  · intro hrnd4
    have h41 : (4#64 : BitVec 64) ≠ 1#64 := by decide
    have h42 : (4#64 : BitVec 64) ≠ 2#64 := by decide
    have h43 : (4#64 : BitVec 64) ≠ 3#64 := by decide
    by_cases hr : r0 = 0
    · have hrf : remNz = false := hr0_iff.mpr hr
      have hincF : incMag = false := by rw [hinc, hrf]; rfl
      rw [hincF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split <;>
        (simp only [Int.sub_mul, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.one_mul, Int.mul_assoc]
         dsimp only [S, q0, r0] at hdmI hr ⊢; omega)
    · have hrt : remNz = true := by
        cases hrv : remNz
        · exact absurd (hr0_iff.mp hrv) hr
        · rfl
      have hincEq : incMag = (halfBit && (belowHalf || decide (q0 % 2 = 1))) := by
        rw [hinc, hrt, hrnd4]; dsimp only [q0, S]; simp [h41, h42, h43]
      rw [hincEq]
      cases hh : halfBit
      · have hrLtH : r0 < H := by
          by_cases hge : H ≤ r0
          · rw [hhalf.mpr hge] at hh; cases hh
          · omega
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split <;>
          (simp only [Int.sub_mul, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.one_mul,
            Int.mul_assoc]
           dsimp only [S, H, q0, r0] at hdmI hS2H hrLtH ⊢; omega)
      · have hrGeH : H ≤ r0 := hhalf.mp hh
        cases hb : belowHalf
        · have hrEqH : r0 = H := by
            have hmodH : z.natAbs % H = 0 := by
              by_cases h : z.natAbs % H = 0; · exact h
              · rw [hbelow.mpr h] at hb; cases hb
            have hrm : r0 % H = 0 := by
              have hdvd : H ∣ S := ⟨2, by omega⟩
              rw [← Nat.mod_mod_of_dvd z.natAbs hdvd] at hmodH; exact hmodH
            have hltS : r0 < 2 * H := by omega
            have hsub : (r0 - H) % H = 0 := by
              rw [show r0 = (r0 - H) + H by omega, Nat.add_mod_right] at hrm; exact hrm
            rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
          cases hodd : decide (q0 % 2 = 1) <;>
            simp only [Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              Int.natCast_add, Int.natCast_one] <;>
            split <;>
            (simp only [Int.sub_mul, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.one_mul,
              Int.mul_assoc]
             dsimp only [S, H, q0, r0] at hdmI hS2H hrEqH ⊢; omega)
        · simp only [Bool.true_and, Bool.true_or, ↓reduceIte, Int.natCast_add, Int.natCast_one]
          split <;>
            (simp only [Int.sub_mul, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.one_mul,
              Int.mul_assoc]
             dsimp only [S, H, q0, r0] at hdmI hS2H hrGeH hrLt ⊢; omega)

/-! ## 3. `dyadicVal`, `ArfWord.Wf`, `ArfRatErrCovers`, `ArfRealErrCovers` -/

theorem dyadicVal_neg (m e : Int) : dyadicVal (-m) e = -dyadicVal m e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_neg, Rat.neg_mul]

theorem dyadicVal_abs (m e : Int) : (dyadicVal m e).abs = dyadicVal (m.natAbs : Int) e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
  have hp : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
  by_cases hm : 0 ≤ m
  · have hm' : (m.natAbs : Int) = m := Int.natAbs_of_nonneg hm
    rw [hm', Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm) (Rat.le_of_lt hp))]
  · have hneg : m ≤ 0 := by omega
    have hm' : (m.natAbs : Int) = -m := by omega
    have hprod : (m : Rat) * (2 : Rat) ^ e ≤ 0 := by
      have := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (show 0 ≤ -m by omega)) (Rat.le_of_lt hp)
      rw [Rat.intCast_neg, Rat.neg_mul] at this; grind
    rw [Rat.abs_of_nonpos hprod, hm', Rat.intCast_neg, Rat.neg_mul]

theorem dyadicVal_eq_zero_iff (m e : Int) : dyadicVal m e = 0 ↔ m = 0 := by
  rw [dyadicVal_eq_mul_zpow]
  have hp : (2 : Rat) ^ e ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide))
  constructor
  · intro h
    rcases Rat.mul_eq_zero.mp h with hm | h2
    · exact Rat.intCast_inj.mp hm
    · exact absurd h2 hp
  · rintro rfl; simp

theorem dyadicVal_lt_zero_iff (m e : Int) : dyadicVal m e < 0 ↔ m < 0 := by
  rw [dyadicVal_eq_mul_zpow]
  have hp : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
  constructor
  · intro h
    by_cases hm : m < 0
    · exact hm
    · have := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (show 0 ≤ m by omega)) (Rat.le_of_lt hp)
      grind
  · intro hm
    have := Rat.mul_pos (Rat.intCast_pos.mpr (show 0 < -m by omega)) hp
    rw [Rat.intCast_neg, Rat.neg_mul] at this; grind

theorem dyadicVal_gt_zero_iff (m e : Int) : 0 < dyadicVal m e ↔ 0 < m := by
  rw [dyadicVal_eq_mul_zpow]
  have hp : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
  constructor
  · intro h
    by_cases hm : 0 < m
    · exact hm
    · have := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (show 0 ≤ -m by omega)) (Rat.le_of_lt hp)
      rw [Rat.intCast_neg, Rat.neg_mul] at this; grind
  · intro hm; exact Rat.mul_pos (Rat.intCast_pos.mpr hm) hp

theorem dyadicVal_shift_int (z : Int) (k : Nat) (e : Int) :
    dyadicVal (z * ((2 ^ k : Nat) : Int)) (e - (k : Int)) = dyadicVal z e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_mul, Rat.intCast_natCast,
    Rat.natCast_pow]
  have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  rw [h2, ← Rat.zpow_natCast, Rat.mul_assoc, ← Rat.zpow_add (by decide)]
  congr 2; omega

theorem dyadicVal_lt_two_pow_bl {z : Int} (e : Int) :
    (dyadicVal z e).abs < dyadicVal 1 (e + (natBitLen z.natAbs : Int)) := by
  rw [dyadicVal_abs]
  have hlt : z.natAbs < 2 ^ natBitLen z.natAbs := natBitLen_lt_pow z.natAbs
  have h1 : dyadicVal (z.natAbs : Int) e < dyadicVal ((2 ^ natBitLen z.natAbs : Nat) : Int) e := by
    rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
    exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega))
      (Rat.zpow_pos (by decide))
  have h2 : dyadicVal ((2 ^ natBitLen z.natAbs : Nat) : Int) e =
      dyadicVal 1 (e + (natBitLen z.natAbs : Int)) := by
    have h := dyadicVal_shift_left 1 (natBitLen z.natAbs) (e + (natBitLen z.natAbs : Int))
    simpa [Nat.one_mul, Int.add_sub_cancel] using h
  rwa [h2] at h1

theorem dyadicVal_ge_two_pow_bl_pred {z : Int} (hz : z ≠ 0) (e : Int) :
    dyadicVal 1 (e + (natBitLen z.natAbs : Int) - 1) ≤ (dyadicVal z e).abs := by
  rw [dyadicVal_abs]
  have hbl := natBitLen_pos (Int.natAbs_pos.mpr hz)
  have hlo : 2 ^ (natBitLen z.natAbs - 1) ≤ z.natAbs :=
    (natBitLen_bounds (Int.natAbs_ne_zero.mpr hz)).1
  have h1 : dyadicVal ((2 ^ (natBitLen z.natAbs - 1) : Nat) : Int) e ≤
      dyadicVal (z.natAbs : Int) e := dyadicVal_mono_mant (by omega) e
  have h2 : dyadicVal ((2 ^ (natBitLen z.natAbs - 1) : Nat) : Int) e =
      dyadicVal 1 (e + (natBitLen z.natAbs : Int) - 1) := by
    have h := dyadicVal_shift_left 1 (natBitLen z.natAbs - 1)
      (e + (natBitLen z.natAbs : Int) - 1)
    have heq : e + (natBitLen z.natAbs : Int) - 1 - ((natBitLen z.natAbs - 1 : Nat) : Int) = e := by
      omega
    simpa [Nat.one_mul, heq] using h
  rwa [h2] at h1

theorem arfWord_wf_zero (st : PoolState) :
    ArfWord.Wf st 1#64 0#64 0#64 (.finite 0) :=
  ⟨rfl, 0, BigInt.Denotes.zero st, fun _ => rfl,
    by unfold arfExpBound; rw [bv64_zero_toInt]; omega,
    by unfold arfExpBound; rw [bv64_zero_toInt]; omega,
    by rw [bv64_zero_toInt, dyadicVal_zero_mant]⟩

theorem arfWord_wf_one (st : PoolState) :
    ArfWord.Wf st 3#64 0#64 0#64 (.finite 1) :=
  ⟨rfl, 1, BigInt.Denotes.one st, fun h => absurd h (by decide),
    by unfold arfExpBound; rw [bv64_zero_toInt]; omega,
    by unfold arfExpBound; rw [bv64_zero_toInt]; omega,
    by rw [bv64_zero_toInt, dyadicVal_one_zero]⟩

theorem arfWord_wf_posInf (st : PoolState) : ArfWord.Wf st 1#64 0#64 1#64 .posInf :=
  ⟨rfl, rfl, rfl⟩

theorem arfWord_wf_negInf (st : PoolState) : ArfWord.Wf st 1#64 0#64 2#64 .negInf :=
  ⟨rfl, rfl, rfl⟩

theorem arfWord_wf_nan (st : PoolState) : ArfWord.Wf st 1#64 0#64 3#64 .nan :=
  ⟨rfl, rfl, rfl⟩

theorem arfWord_wf_finite_zero_iff {st : PoolState} {mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) :
    (spec = 0#64 ∧ mant = 1#64) ↔ v = .finite 0 := by
  cases v with
  | finite q =>
    obtain ⟨rfl, z, hden, _, _, _, rfl⟩ := hwf
    constructor
    · rintro ⟨_, hm1⟩
      have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
      rw [hz0, dyadicVal_zero_mant]
    · intro hq0
      have hz0 : z = 0 := (dyadicVal_eq_zero_iff z exp.toInt).mp (ArfVal.finite.inj hq0)
      exact ⟨rfl, (BigInt.Denotes.eq_one_iff hden).mpr hz0⟩
  | posInf => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun h => nomatch h⟩
  | negInf => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun h => nomatch h⟩
  | nan => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun h => nomatch h⟩

theorem arfWord_wf_finite_iff {st : PoolState} {mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) :
    spec = 0#64 ↔ (∃ q : Rat, v = .finite q) := by
  cases v with
  | finite q => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun _ => ⟨q, rfl⟩, fun _ => rfl⟩
  | posInf => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => nomatch h⟩
  | negInf => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => nomatch h⟩
  | nan => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => nomatch h⟩

theorem arfWord_wf_nan_iff {st : PoolState} {mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) :
    spec = 3#64 ↔ v = .nan := by
  cases v with
  | finite _ => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun h => absurd h (by decide), fun h => nomatch h⟩
  | posInf => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun h => absurd h (by decide), fun h => nomatch h⟩
  | negInf => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun h => absurd h (by decide), fun h => nomatch h⟩
  | nan => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem arfRatErrCovers_refl (q : Rat) : ArfRatErrCovers q (.finite q) (some 0) :=
  ⟨Rat.le_refl, by grind, by grind⟩

theorem arfRatErrCovers_inf (q : Rat) (vr : ArfVal) : ArfRatErrCovers q vr none := by
  cases vr <;> trivial

theorem arfRatErrCovers_nonfinite (q : Rat) {vr : ArfVal} (h : ∀ m, vr ≠ .finite m)
    (er : Option Rat) : ArfRatErrCovers q vr er := by
  cases vr with
  | finite m => exact absurd rfl (h m)
  | posInf => trivial
  | negInf => trivial
  | nan => trivial

theorem arfRatErrCovers_widen {q : Rat} {vr : ArfVal} {e1 e2 : Option Rat}
    (hc : ArfRatErrCovers q vr e1) (hle : magLe e1 e2) : ArfRatErrCovers q vr e2 := by
  cases vr with
  | finite m =>
    cases e2 with
    | none => trivial
    | some r2 =>
      cases e1 with
      | none => cases hle
      | some r1 =>
        obtain ⟨hnn, hlo, hhi⟩ := hc
        simp only [magLe] at hle
        exact ⟨by grind, by grind, by grind⟩
  | posInf => trivial
  | negInf => trivial
  | nan => trivial

theorem arfRatErrCovers_zero_of_abs_le {q : Rat} {er : Option Rat}
    (hle : magLe (some q.abs) er) : ArfRatErrCovers q (.finite 0) er := by
  cases er with
  | none => trivial
  | some r =>
    simp only [magLe] at hle
    have habs : 0 ≤ q.abs := Rat.abs_nonneg
    have h1 : -r ≤ q ∧ q ≤ r := by unfold Rat.abs at hle; split at hle <;> grind
    exact ⟨by grind, by grind, by grind⟩

theorem arfRatErrCovers_near_half_ulp {z q : Int} {e : Int} {sh : Nat} {er : Option Rat}
    (hsh : 1 ≤ sh)
    (hlo : (2 * q - 1) * ((2 ^ sh : Nat) : Int) ≤ 2 * z)
    (hhi : 2 * z ≤ (2 * q + 1) * ((2 ^ sh : Nat) : Int))
    (hle : magLe (some (dyadicVal 1 (e + (sh : Int) - 1))) er) :
    ArfRatErrCovers (dyadicVal z e) (.finite (dyadicVal q (e + (sh : Int)))) er := by
  have _ := hsh
  cases er with
  | none => trivial
  | some r =>
    simp only [magLe] at hle
    have hrad_nn : 0 ≤ dyadicVal 1 (e + (sh : Int) - 1) := dyadicVal_nonneg (by omega) _
    have hpow : (2 : Rat) ^ (e + (sh : Int) - 1) * (2 : Rat) = (2 : Rat) ^ (e + (sh : Int)) := by
      calc (2 : Rat) ^ (e + (sh : Int) - 1) * (2 : Rat)
          = (2 : Rat) ^ (e + (sh : Int) - 1) * (2 : Rat) ^ (1 : Int) := by simp
        _ = (2 : Rat) ^ ((e + (sh : Int) - 1) + 1) := (Rat.zpow_add (by decide) _ _).symm
        _ = (2 : Rat) ^ (e + (sh : Int)) := by congr 1; omega
    have h2pos : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
    have hsh2 : ((2 ^ sh : Nat) : Rat) = (2 : Rat) ^ (sh : Int) := by
      rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl
    have hmul_lo : (((2 * q - 1) * ((2 ^ sh : Nat) : Int) : Int) : Rat) * (2 : Rat) ^ e ≤
        ((2 * z : Int) : Rat) * (2 : Rat) ^ e :=
      Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hlo) (Rat.le_of_lt h2pos)
    have hmul_hi : ((2 * z : Int) : Rat) * (2 : Rat) ^ e ≤
        (((2 * q + 1) * ((2 ^ sh : Nat) : Int) : Int) : Rat) * (2 : Rat) ^ e :=
      Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hhi) (Rat.le_of_lt h2pos)
    have hshift : (2 : Rat) ^ (sh : Int) * (2 : Rat) ^ e = (2 : Rat) ^ (e + (sh : Int)) := by
      rw [← Rat.zpow_add (by decide)]; congr 1; omega
    simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add, Rat.intCast_ofNat,
      Rat.intCast_natCast, hsh2] at hmul_lo hmul_hi
    conv at hmul_lo => lhs; rw [Rat.mul_assoc, hshift]
    conv at hmul_hi => rhs; rw [Rat.mul_assoc, hshift]
    simp only [dyadicVal_eq_mul_zpow] at hle hrad_nn ⊢
    simp only [Rat.intCast_one, Rat.one_mul] at hle hrad_nn
    have hlo' : (q : Rat) * (2 : Rat) ^ (e + (sh : Int)) - (2 : Rat) ^ (e + (sh : Int) - 1) ≤
        (z : Rat) * (2 : Rat) ^ e := by grind
    have hhi' : (z : Rat) * (2 : Rat) ^ e ≤
        (q : Rat) * (2 : Rat) ^ (e + (sh : Int)) + (2 : Rat) ^ (e + (sh : Int) - 1) := by grind
    exact ⟨by grind, by grind, by grind⟩

theorem arfRatErrCovers_combine3 {qx qy qx1 qy1 : Rat} {vr : ArfVal}
    {ex ey ez e1 e2 : Option Rat}
    (hx : ArfRatErrCovers qx (.finite qx1) ex)
    (hy : ArfRatErrCovers qy (.finite qy1) ey)
    (hz : ArfRatErrCovers (qx1 + qy1) vr ez)
    (h1 : magLe (magAddOpt ex ey) e1)
    (h2 : magLe (magAddOpt e1 ez) e2) :
    ArfRatErrCovers (qx + qy) vr e2 := by
  cases vr with
  | posInf => trivial
  | negInf => trivial
  | nan => trivial
  | finite m =>
    cases e2 with
    | none => trivial
    | some r2 =>
      cases e1 with
      | none => cases ez <;> simp [magAddOpt, magLe] at h2
      | some r1 =>
        cases ez with
        | none => simp [magAddOpt, magLe] at h2
        | some rz =>
          cases ex with
          | none => cases ey <;> simp [magAddOpt, magLe] at h1
          | some rx =>
            cases ey with
            | none => simp [magAddOpt, magLe] at h1
            | some ry =>
              simp only [magAddOpt, magLe] at h1 h2
              obtain ⟨hx0, hxL, hxH⟩ := hx
              obtain ⟨hy0, hyL, hyH⟩ := hy
              obtain ⟨hz0, hzL, hzH⟩ := hz
              exact ⟨by grind, by grind, by grind⟩

theorem arfRatErrCovers_combine4_gap {qx qy qx1 qy1 : Rat} {vr : ArfVal}
    {ex ey ez ym e1 e2 e3 : Option Rat}
    (hx : ArfRatErrCovers qx (.finite qx1) ex)
    (hy : ArfRatErrCovers qy (.finite qy1) ey)
    (hz : ArfRatErrCovers qx1 vr ez)
    (hym : magLe (some qy1.abs) ym)
    (h1 : magLe (magAddOpt ex ey) e1)
    (h2 : magLe (magAddOpt e1 ez) e2)
    (h3 : magLe (magAddOpt e2 ym) e3) :
    ArfRatErrCovers (qx + qy) vr e3 := by
  cases vr with
  | posInf => trivial
  | negInf => trivial
  | nan => trivial
  | finite m =>
    cases e3 with
    | none => trivial
    | some r3 =>
      cases e2 with
      | none => cases ym <;> simp [magAddOpt, magLe] at h3
      | some r2 =>
        cases ym with
        | none => simp [magAddOpt, magLe] at h3
        | some rym =>
          cases e1 with
          | none => cases ez <;> simp [magAddOpt, magLe] at h2
          | some r1 =>
            cases ez with
            | none => simp [magAddOpt, magLe] at h2
            | some rz =>
              cases ex with
              | none => cases ey <;> simp [magAddOpt, magLe] at h1
              | some rx =>
                cases ey with
                | none => simp [magAddOpt, magLe] at h1
                | some ry =>
                  simp only [magAddOpt, magLe] at h1 h2 h3 hym
                  obtain ⟨hx0, hxL, hxH⟩ := hx
                  obtain ⟨hy0, hyL, hyH⟩ := hy
                  obtain ⟨hz0, hzL, hzH⟩ := hz
                  have hyabs : -rym ≤ qy1 ∧ qy1 ≤ rym := by
                    unfold Rat.abs at hym; split at hym <;> grind
                  exact ⟨by grind, by grind, by grind⟩

theorem arfRatErrCovers_chain2 {q mid : Rat} {vr : ArfVal} {e1 e2 esum : Option Rat}
    (h1 : ArfRatErrCovers q (.finite mid) e1)
    (h2 : ArfRatErrCovers mid vr e2)
    (hadd : magLe (magAddOpt e2 e1) esum) :
    ArfRatErrCovers q vr esum := by
  cases vr with
  | posInf => trivial
  | negInf => trivial
  | nan => trivial
  | finite m =>
    cases esum with
    | none => trivial
    | some rs =>
      cases e2 with
      | none => cases e1 <;> simp [magAddOpt, magLe] at hadd
      | some r2 =>
        cases e1 with
        | none => simp [magAddOpt, magLe] at hadd
        | some r1 =>
          simp only [magAddOpt, magLe] at hadd
          obtain ⟨h10, h1L, h1H⟩ := h1
          obtain ⟨h20, h2L, h2H⟩ := h2
          exact ⟨by grind, by grind, by grind⟩

/-- Exact division rounding error: given `num = q * den + r` (`0 ≤ r < den`), rounding `q` to
`q' = q + (2*r ≥ den ? 1 : 0)` gives `|num / den - q'| ≤ 1/2`. -/
theorem arf_div_round_half {num den q r : Int} (hden : 0 < den)
    (hdm : num = den * q + r) (hr0 : 0 ≤ r) (hrLt : r < den)
    (q' : Int) (hq' : q' = if den ≤ 2 * r then q + 1 else q)
    (re : Int) {ediv : Option Rat}
    (hle : magLe (some (dyadicVal 1 (re - 1))) ediv) :
    ArfRatErrCovers ((num : Rat) / (den : Rat) * (2 : Rat) ^ re)
      (.finite (dyadicVal q' re)) ediv := by
  cases ediv with
  | none => trivial
  | some er =>
    simp only [magLe] at hle
    have hdPos : (0 : Rat) < (den : Rat) := Rat.intCast_pos.mpr hden
    have hdNe : (den : Rat) ≠ 0 := Rat.ne_of_gt hdPos
    have h2Pos : (0 : Rat) < (2 : Rat) ^ re := Rat.zpow_pos (by decide)
    have h2h : (2 : Rat) ^ (re - 1) * 2 = (2 : Rat) ^ re := by
      calc (2 : Rat) ^ (re - 1) * (2 : Rat)
          = (2 : Rat) ^ (re - 1) * (2 : Rat) ^ (1 : Int) := by simp
        _ = (2 : Rat) ^ ((re - 1) + 1) := (Rat.zpow_add (by decide) _ _).symm
        _ = (2 : Rat) ^ re := by congr 1; omega
    have hnn : 0 ≤ dyadicVal 1 (re - 1) := dyadicVal_nonneg (by omega) _
    rw [dyadicVal_eq_mul_zpow] at hle hnn ⊢
    simp only [Rat.intCast_one, Rat.one_mul] at hle hnn
    have hnumR : (num : Rat) = (den : Rat) * (q : Rat) + (r : Rat) := by
      have := congrArg (fun x : Int => (x : Rat)) hdm
      simpa [Rat.intCast_add, Rat.intCast_mul] using this
    have hdivEq : (num : Rat) / (den : Rat) = (q : Rat) + (r : Rat) / (den : Rat) := by
      rw [hnumR, Rat.div_def, Rat.add_mul, Rat.mul_comm (den : Rat) (q : Rat), Rat.mul_assoc,
        Rat.mul_inv_cancel _ hdNe, Rat.mul_one, ← Rat.div_def]
    have hrGe0 : (0 : Rat) ≤ (r : Rat) := Rat.intCast_nonneg.mpr hr0
    have hrLtD : (r : Rat) < (den : Rat) := Rat.intCast_lt_intCast.mpr hrLt
    have hhalf : -(1 / 2 : Rat) ≤ (num : Rat) / (den : Rat) - (q' : Rat) ∧
        (num : Rat) / (den : Rat) - (q' : Rat) ≤ (1 / 2 : Rat) := by
      rw [hdivEq, hq']
      by_cases hc : den ≤ 2 * r
      · simp only [hc, ↓reduceIte, Rat.intCast_add, Rat.intCast_one]
        have h2r : (den : Rat) ≤ 2 * (r : Rat) := by
          have := Rat.intCast_le_intCast.mpr hc; simpa [Rat.intCast_mul] using this
        have h1 : (1 / 2 : Rat) ≤ (r : Rat) / (den : Rat) := by
          have := Rat.mul_le_mul_of_nonneg_right h2r (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
          rw [Rat.mul_inv_cancel _ hdNe, Rat.mul_assoc, ← Rat.div_def] at this; grind
        have h2 : (r : Rat) / (den : Rat) ≤ 1 := by
          have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hrLtD)
            (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
          rw [Rat.mul_inv_cancel _ hdNe, ← Rat.div_def] at this; exact this
        grind
      · simp only [hc, ↓reduceIte]
        have h2r : 2 * (r : Rat) ≤ (den : Rat) := by
          have := Rat.intCast_le_intCast.mpr (show 2 * r ≤ den by omega)
          simpa [Rat.intCast_mul] using this
        have h1 : (0 : Rat) ≤ (r : Rat) / (den : Rat) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg hrGe0 (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
        have h2 : (r : Rat) / (den : Rat) ≤ (1 / 2 : Rat) := by
          have := Rat.mul_le_mul_of_nonneg_right h2r (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
          rw [Rat.mul_inv_cancel _ hdNe, Rat.mul_assoc, ← Rat.div_def] at this; grind
        grind
    have hloM := Rat.mul_le_mul_of_nonneg_right hhalf.1 (Rat.le_of_lt h2Pos)
    have hhiM := Rat.mul_le_mul_of_nonneg_right hhalf.2 (Rat.le_of_lt h2Pos)
    exact ⟨by grind, by grind, by grind⟩

theorem arfRatErrCovers_neg {q m : Rat} {er : Option Rat}
    (h : ArfRatErrCovers q (.finite m) er) : ArfRatErrCovers (-q) (.finite (-m)) er := by
  cases er with
  | none => trivial
  | some r => obtain ⟨hnn, hlo, hhi⟩ := h; exact ⟨hnn, by grind, by grind⟩

/-- Unified top-30-bit magnitude bounds proving `arf_get_mag`, `arf_get_mag_lower`, and
`arf_cmp_abs_mag` from `arfBiTop64Spec`. -/
theorem arf_top30_mag_bounds {z : Int} (hz : z ≠ 0) (e : Int) {top sticky : BitVec 64}
    (h63 : 2 ^ 63 ≤ top.toNat)
    (hsmall : natBitLen z.natAbs ≤ 64 →
      sticky = 0#64 ∧ top.toNat = z.natAbs * 2 ^ (64 - natBitLen z.natAbs))
    (hbig : 64 < natBitLen z.natAbs →
      top.toNat = z.natAbs / 2 ^ (natBitLen z.natAbs - 64) ∧
      (sticky = 0#64 ↔ z.natAbs % 2 ^ (natBitLen z.natAbs - 64) = 0)) :
    have _ := hz
  let bl := natBitLen z.natAbs
    let m := top.toNat / 2 ^ 34
    let rem := top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64
    magLimbMin ≤ m ∧ m < magLimbTop ∧
    dyadicVal (m : Int) (e + (bl : Int) - 30) ≤ (dyadicVal z e).abs ∧
    (rem → (dyadicVal z e).abs < dyadicVal ((m + 1 : Nat) : Int) (e + (bl : Int) - 30)) ∧
    (¬ rem → (dyadicVal z e).abs = dyadicVal (m : Int) (e + (bl : Int) - 30)) := by
  dsimp only
  have _ := hz
  let bl := natBitLen z.natAbs
  let m := top.toNat / 2 ^ 34
  have htopLt := top.isLt
  have hmLo : magLimbMin ≤ m := by unfold magLimbMin; omega
  have hmHi : m < magLimbTop := by unfold magLimbTop; omega
  have htdm : top.toNat = m * 2 ^ 34 + top.toNat % 2 ^ 34 := by
    have := (Nat.div_add_mod top.toNat (2 ^ 34)).symm; rw [Nat.mul_comm] at this; exact this
  have htrLt : top.toNat % 2 ^ 34 < 2 ^ 34 := Nat.mod_lt _ (Nat.two_pow_pos 34)
  rw [dyadicVal_abs]
  by_cases hle64 : bl ≤ 64
  · obtain ⟨hs0, htopEq⟩ := hsmall hle64
    have hshift : dyadicVal (z.natAbs : Int) e =
        dyadicVal (top.toNat : Int) (e + (bl : Int) - 64) := by
      have h := (dyadicVal_shift_left z.natAbs (64 - bl) e).symm
      rw [← htopEq] at h
      have heq : e - ((64 - bl : Nat) : Int) = e + (bl : Int) - 64 := by omega
      rwa [heq] at h
    have hmShift : dyadicVal (m : Int) (e + (bl : Int) - 30) =
        dyadicVal ((m * 2 ^ 34 : Nat) : Int) (e + (bl : Int) - 64) := by
      have h := (dyadicVal_shift_left m 34 (e + (bl : Int) - 30)).symm
      have heq : e + (bl : Int) - 30 - ((34 : Nat) : Int) = e + (bl : Int) - 64 := by omega
      rwa [heq] at h
    have hm1Shift : dyadicVal ((m + 1 : Nat) : Int) (e + (bl : Int) - 30) =
        dyadicVal (((m + 1) * 2 ^ 34 : Nat) : Int) (e + (bl : Int) - 64) := by
      have h := (dyadicVal_shift_left (m + 1) 34 (e + (bl : Int) - 30)).symm
      have heq : e + (bl : Int) - 30 - ((34 : Nat) : Int) = e + (bl : Int) - 64 := by omega
      rwa [heq] at h
    rw [hshift, hmShift, hm1Shift]
    refine ⟨hmLo, hmHi, dyadicVal_mono_mant (by omega) _, ?_, ?_⟩
    · intro _
      rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
      exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by rw [Nat.add_mul]; omega))
        (Rat.zpow_pos (by decide))
    · intro hnr
      have ht0 : top.toNat % 2 ^ 34 = 0 := by
        by_cases h : top.toNat % 2 ^ 34 = 0; · exact h
        · exact absurd (Or.inl h) hnr
      congr 1; omega
  · have hgt64 : 64 < bl := by omega
    obtain ⟨htopEq, hstIff⟩ := hbig hgt64
    let low := z.natAbs % 2 ^ (bl - 64)
    have hlowLt : low < 2 ^ (bl - 64) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hzDecomp : z.natAbs = m * 2 ^ (bl - 30) +
        ((top.toNat % 2 ^ 34) * 2 ^ (bl - 64) + low) := by
      have h1 := (Nat.div_add_mod z.natAbs (2 ^ (bl - 64))).symm
      rw [Nat.mul_comm, ← htopEq, htdm, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
        show 34 + (bl - 64) = bl - 30 by omega] at h1
      omega
    have hremLt : (top.toNat % 2 ^ 34) * 2 ^ (bl - 64) + low < 2 ^ (bl - 30) := by
      have h1 : top.toNat % 2 ^ 34 + 1 ≤ 2 ^ 34 := by omega
      have hm := Nat.mul_le_mul_right (2 ^ (bl - 64)) h1
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show 34 + (bl - 64) = bl - 30 by omega] at hm
      omega
    have hmShift : dyadicVal (m : Int) (e + (bl : Int) - 30) =
        dyadicVal ((m * 2 ^ (bl - 30) : Nat) : Int) e := by
      have h := (dyadicVal_shift_left m (bl - 30) (e + (bl : Int) - 30)).symm
      have heq : e + (bl : Int) - 30 - ((bl - 30 : Nat) : Int) = e := by omega
      rwa [heq] at h
    have hm1Shift : dyadicVal ((m + 1 : Nat) : Int) (e + (bl : Int) - 30) =
        dyadicVal (((m + 1) * 2 ^ (bl - 30) : Nat) : Int) e := by
      have h := (dyadicVal_shift_left (m + 1) (bl - 30) (e + (bl : Int) - 30)).symm
      have heq : e + (bl : Int) - 30 - ((bl - 30 : Nat) : Int) = e := by omega
      rwa [heq] at h
    rw [hmShift, hm1Shift]
    refine ⟨hmLo, hmHi, dyadicVal_mono_mant (by omega) _, ?_, ?_⟩
    · intro _
      rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
      exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by rw [Nat.add_mul]; omega))
        (Rat.zpow_pos (by decide))
    · intro hnr
      have ht0 : top.toNat % 2 ^ 34 = 0 := by
        by_cases h : top.toNat % 2 ^ 34 = 0; · exact h
        · exact absurd (Or.inl h) hnr
      have hs0 : sticky = 0#64 := by
        by_cases h : sticky = 0#64; · exact h
        · exact absurd (Or.inr h) hnr
      have hlow0 : low = 0 := hstIff.mp hs0
      congr 1; rw [hzDecomp, ht0, hlow0]; simp

/-- Exact `Rat.floor` sandwich characterization. -/
theorem rat_floor_eq_iff (q : Rat) (k : Int) :
    q.floor = k ↔ (k : Rat) ≤ q ∧ q < ((k + 1 : Int) : Rat) := by
  have hfl : q.floor = q.num.ediv (q.den : Int) := by
    unfold Rat.floor; split
    · rename_i h1
      rw [h1, Int.ofNat_one]; exact (Int.ediv_one q.num).symm
    · rfl
  have hdPos : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  have hdNe : (q.den : Int) ≠ 0 := by omega
  have hleI : (k : Rat) ≤ q ↔ k * (q.den : Int) ≤ q.num := by
    rw [Rat.le_iff, Rat.num_intCast, Rat.den_intCast]; simp
  have hltI : q < ((k + 1 : Int) : Rat) ↔ q.num < (k + 1) * (q.den : Int) := by
    rw [Rat.lt_iff, Rat.num_intCast, Rat.den_intCast]; simp
  rw [hfl, hleI, hltI]
  have hdm : q.num.ediv (q.den : Int) * (q.den : Int) + q.num.emod (q.den : Int) = q.num := by
    rw [Int.mul_comm]; exact Int.mul_ediv_add_emod q.num (q.den : Int)
  have hrem0 : 0 ≤ q.num.emod (q.den : Int) := Int.emod_nonneg q.num hdNe
  have hremLt : q.num.emod (q.den : Int) < (q.den : Int) := Int.emod_lt_of_pos q.num hdPos
  constructor
  · rintro rfl
    rw [Int.add_mul, Int.one_mul]; omega
  · rintro ⟨h1, h2⟩
    by_cases hlt : q.num.ediv (q.den : Int) < k
    · have : (q.num.ediv (q.den : Int) + 1) * (q.den : Int) ≤ k * (q.den : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul] at this; omega
    · by_cases hgt : k < q.num.ediv (q.den : Int)
      · have : (k + 1) * (q.den : Int) ≤ q.num.ediv (q.den : Int) * (q.den : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · omega

theorem dyadicVal_floor_neg_exp (z : Int) (sh : Nat) :
    (dyadicVal z (-(sh : Int))).floor = z.ediv ((2 ^ sh : Nat) : Int) := by
  apply (rat_floor_eq_iff _ _).mpr
  let d : Int := ((2 ^ sh : Nat) : Int)
  have hdPos : 0 < d := by have := Nat.two_pow_pos sh; omega
  have hdNe : d ≠ 0 := by omega
  have hdm := Int.mul_ediv_add_emod z d
  have hr0 : 0 ≤ z.emod d := Int.emod_nonneg z hdNe
  have hrLt : z.emod d < d := Int.emod_lt_of_pos z hdPos
  have hdR : (d : Rat) = (2 : Rat) ^ (sh : Int) := by
    dsimp only [d]; rw [Rat.zpow_natCast, Rat.intCast_natCast, Rat.natCast_pow]; rfl
  have hdRpos : (0 : Rat) < (2 : Rat) ^ (sh : Int) := Rat.zpow_pos (by decide)
  have hdy : dyadicVal z (-(sh : Int)) = (z : Rat) / (2 : Rat) ^ (sh : Int) := by
    rw [dyadicVal_eq_mul_zpow, Rat.zpow_neg, ← Rat.div_def]
  rw [hdy]
  have hdm' : z.ediv d * d + z.emod d = z := by rw [Int.mul_comm]; exact hdm
  have hloI : z.ediv d * d ≤ z := by omega
  have hhiI : z < (z.ediv d + 1) * d := by rw [Int.add_mul, Int.one_mul]; omega
  have hloR : (z.ediv d : Rat) * (2 : Rat) ^ (sh : Int) ≤ (z : Rat) := by
    have := Rat.intCast_le_intCast.mpr hloI; rwa [Rat.intCast_mul, hdR] at this
  have hhiR : (z : Rat) < ((z.ediv d + 1 : Int) : Rat) * (2 : Rat) ^ (sh : Int) := by
    have := Rat.intCast_lt_intCast.mpr hhiI; rwa [Rat.intCast_mul, hdR] at this
  constructor
  · have := Rat.mul_le_mul_of_nonneg_right hloR (Rat.le_of_lt (Rat.inv_pos.mpr hdRpos))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hdRpos), Rat.mul_one,
      ← Rat.div_def] at this
  · have := Rat.mul_lt_mul_of_pos_right hhiR (Rat.inv_pos.mpr hdRpos)
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hdRpos), Rat.mul_one,
      ← Rat.div_def] at this

/-! ## 4. Integer Newton `sqrt` Convergence & `CReal` Ball Inclusion (`RealGrind`) -/

/-- Exact integer Newton step invariant: for any `u ≥ 1`, `s ≥ 1`, let `r = Nat.sqrt u` and
`nxt = (s + u / s) / 2`. Then `r ≤ nxt`, and if `nxt < s` then `r < s` and
`nxt - r ≤ (s - r) / 2`; if `s ≤ nxt` and `r ≤ s` then `s = r`. -/
theorem newton_sqrt_step {u s : Nat} (hu : 1 ≤ u) (hs : 1 ≤ s) :
    let r := Nat.sqrt u
    let nxt := (s + u / s) / 2
    r ≤ nxt ∧
    (nxt < s → r < s ∧ nxt - r ≤ (s - r) / 2 ∧ natBitLen (nxt - r) < natBitLen (s - r)) ∧
    (s ≤ nxt → r ≤ s → s = r) := by
  dsimp only
  let r := Nat.sqrt u
  let q := u / s
  let nxt := (s + q) / 2
  have hrSq : r * r ≤ u := Nat.sqrt_le u
  have huLt : u < (r + 1) * (r + 1) := Nat.lt_succ_sqrt u
  have hrPos : 1 ≤ r := by
    by_cases h0 : r = 0
    · rw [h0] at huLt; omega
    · omega
  -- Prove `r ≤ nxt` (equivalently `u < (nxt + 1)^2`)
  have hrLeNxt : r ≤ nxt := by
    by_cases hle : r ≤ nxt
    · exact hle
    · exfalso
      have hlt : nxt + 1 ≤ r := by omega
      have hsq1 : (nxt + 1) * (nxt + 1) ≤ u := Nat.le_trans (Nat.mul_le_mul hlt hlt) hrSq
      have h2nxt : s + q + 1 ≤ 2 * (nxt + 1) := by omega
      have h4sq : (s + q + 1) * (s + q + 1) ≤ 4 * ((nxt + 1) * (nxt + 1)) := by
        have hm := Nat.mul_le_mul h2nxt h2nxt
        have h4 : 2 * (nxt + 1) * (2 * (nxt + 1)) = 4 * ((nxt + 1) * (nxt + 1)) := by grind
        omega
      have hamgm : 4 * s * (q + 1) ≤ (s + q + 1) * (s + q + 1) := by
        have hsq : ((s : Int) - ((q + 1 : Nat) : Int)) *
            ((s : Int) - ((q + 1 : Nat) : Int)) ≥ 0 := by
          by_cases h : (s : Int) - ((q + 1 : Nat) : Int) ≥ 0
          · exact Int.mul_nonneg h h
          · have h' := Int.mul_nonneg (show -((s : Int) - ((q + 1 : Nat) : Int)) ≥ 0 by omega)
              (show -((s : Int) - ((q + 1 : Nat) : Int)) ≥ 0 by omega)
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h'; exact h'
        have hexp : (((s + q + 1) * (s + q + 1) : Nat) : Int) - ((4 * s * (q + 1) : Nat) : Int) =
            ((s : Int) - ((q + 1 : Nat) : Int)) * ((s : Int) - ((q + 1 : Nat) : Int)) := by
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        omega
      have hdivGt : u < s * (q + 1) := by
        have hdm := Nat.div_add_mod u s
        have hrm := Nat.mod_lt u (by omega : 0 < s)
        dsimp only [q]; rw [Nat.mul_add, Nat.mul_one]; omega
      have h4u : 4 * s * u < 4 * s * (s * (q + 1)) :=
        Nat.mul_lt_mul_of_pos_left hdivGt (by omega)
      have h4u2 : 4 * s * (s * (q + 1)) ≤ 4 * s * u := by
        have hm1 : s * ((s + q + 1) * (s + q + 1)) ≤ s * (4 * u) :=
          Nat.mul_le_mul_left s (Nat.le_trans h4sq (Nat.mul_le_mul_left 4 hsq1))
        have hm2 : s * (4 * s * (q + 1)) ≤ s * ((s + q + 1) * (s + q + 1)) :=
          Nat.mul_le_mul_left s hamgm
        have h1 : 4 * s * (s * (q + 1)) = s * (4 * s * (q + 1)) := by grind
        have h2 : s * (4 * u) = 4 * s * u := by grind
        omega
      omega
  refine ⟨hrLeNxt, ?_, ?_⟩
  · intro hlt
    have hrLtS : r < s := by omega
    have hqLeR : q ≤ r := by
      by_cases hgt : r < q
      · exfalso
        have h1 : r + 1 ≤ q := by omega
        have h2 : r + 1 ≤ s := by omega
        have h3 : (r + 1) * (r + 1) ≤ s * q := Nat.mul_le_mul h2 h1
        have h4 : s * q ≤ u := Nat.mul_div_le u s
        omega
      · omega
    have hhalf : nxt - r ≤ (s - r) / 2 := by omega
    have hblLt : natBitLen (nxt - r) < natBitLen (s - r) := by
      have hpos : s - r ≠ 0 := by omega
      have hblEq : natBitLen (s - r) = 1 + natBitLen ((s - r) / 2) := by
        conv => lhs; unfold natBitLen; simp [hpos]
      have hmono := natBitLen_mono hhalf
      omega
    exact ⟨hrLtS, hhalf, hblLt⟩
  · intro hge hrLeS
    have hqGeS : s ≤ q := by omega
    have hsqLe : s * s ≤ u := Nat.le_trans (Nat.mul_le_mul_left s hqGeS) (Nat.mul_div_le u s)
    by_cases hgt : r < s
    · have h1 : r + 1 ≤ s := by omega
      have h2 := Nat.mul_le_mul h1 h1
      omega
    · omega

theorem newton_sqrt_init_bounds {u : Nat} (hu : 1 ≤ u) :
    let k := (natBitLen u + 1) / 2
    let s0 := 2 ^ k
    let r := Nat.sqrt u
    1 ≤ s0 ∧ r ≤ s0 ∧ natBitLen (s0 - r) ≤ k := by
  dsimp only
  let k := (natBitLen u + 1) / 2
  let s0 := 2 ^ k
  let r := Nat.sqrt u
  obtain ⟨hlo, hhi⟩ := natBitLen_bounds (by omega : u ≠ 0)
  have hkPos : 1 ≤ k := by have := natBitLen_pos hu; omega
  have hs0Pos : 1 ≤ s0 := Nat.one_le_two_pow
  have huLtSq : u < s0 * s0 := by
    have heq : s0 * s0 = 2 ^ (2 * k) := by
      dsimp only [s0]; rw [← Nat.pow_add, show k + k = 2 * k by omega]
    rw [heq]
    exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
  have hrLe : r ≤ s0 := by
    by_cases hgt : s0 < r
    · have := Nat.mul_le_mul (Nat.le_of_lt hgt) (Nat.le_of_lt hgt)
      have := Nat.sqrt_le u; dsimp only [r] at *; omega
    · omega
  have hrGe : 2 ^ (k - 1) ≤ r := by
    have hsq : 2 ^ (k - 1) * 2 ^ (k - 1) ≤ u := by
      rw [← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hlo
    by_cases hlt : r < 2 ^ (k - 1)
    · have h1 : Nat.sqrt u + 1 ≤ 2 ^ (k - 1) := by dsimp only [r] at hlt; omega
      have h2 := Nat.mul_le_mul h1 h1
      have h3 := Nat.lt_succ_sqrt u; simp only [Nat.succ_eq_add_one] at h3; omega
    · omega
  have hdiffLt : s0 - r < 2 ^ k := by
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
  exact ⟨hs0Pos, hrLe, natBitLen_le_iff.mpr hdiffLt⟩

/-- Exact `CReal` square-root enclosure from integer Newton sqrt `s^2 ≤ u < (s + 1)^2`. -/
theorem arf_sqrt_real_covers {u s : Nat} {re : Int} {vr : ArfVal} {ernd esq err : Option Rat}
    (hs_sq : s * s ≤ u) (hu_lt : u < (s + 1) * (s + 1))
    (hrnd : ArfRatErrCovers (dyadicVal (s : Int) re) vr ernd)
    (hesq : if s * s = u then esq = some 0 else magLe (some (dyadicVal 1 re)) esq)
    (hadd : magLe (magAddOpt ernd esq) err) :
    ArfRealErrCovers (cSqrt (CReal.ofRat (dyadicVal (u : Int) (2 * re)))) vr err := by
  cases vr with
  | posInf => trivial
  | negInf => trivial
  | nan => trivial
  | finite m =>
    cases err with
    | none => trivial
    | some rErr =>
      cases ernd with
      | none => cases esq <;> simp [magAddOpt, magLe] at hadd
      | some rRnd =>
        cases esq with
        | none => simp [magAddOpt, magLe] at hadd
        | some rSq =>
          simp only [magAddOpt, magLe] at hadd
          obtain ⟨hrndNn, hrndLo, hrndHi⟩ := hrnd
          let q : Rat := dyadicVal (u : Int) (2 * re)
          let a : Rat := dyadicVal (s : Int) re
          let b : Rat := dyadicVal ((s + 1 : Nat) : Int) re
          have hqNn : (0 : Rat) ≤ q := dyadicVal_nonneg (by omega) _
          have haNn : (0 : Rat) ≤ a := dyadicVal_nonneg (by omega) _
          have hbNn : (0 : Rat) ≤ b := dyadicVal_nonneg (by omega) _
          have hcsNn : (0 : CReal) ≤ cSqrt (CReal.ofRat q) := cSqrt_nonneg _
          have hcsSq : cSqrt (CReal.ofRat q) * cSqrt (CReal.ofRat q) = CReal.ofRat q :=
            cSqrt_mul_self ((CReal.ofRat_le_iff 0 q).mpr hqNn)
          have haSq : a * a ≤ q := by
            dsimp only [a, q]; rw [dyadicVal_mul, show re + re = 2 * re by omega]
            exact dyadicVal_mono_mant (by exact_mod_cast hs_sq) _
          have hbSq : q ≤ b * b := by
            dsimp only [b, q]; rw [dyadicVal_mul, show re + re = 2 * re by omega]
            exact dyadicVal_mono_mant (by exact_mod_cast Nat.le_of_lt hu_lt) _
          have haLeSqrt : CReal.ofRat a ≤ cSqrt (CReal.ofRat q) := by
            rcases CReal.le_total (CReal.ofRat a) (cSqrt (CReal.ofRat q)) with h | h
            · exact h
            · by_cases heq : CReal.ofRat a = cSqrt (CReal.ofRat q)
              · rw [heq]; exact CReal.le_refl _
              · have hlt : cSqrt (CReal.ofRat q) < CReal.ofRat a :=
                  (CReal.lt_iff _ _).mpr ⟨h, fun hle => heq (CReal.le_antisymm hle h)⟩
                have haPos : (0 : CReal) < CReal.ofRat a := by
                  have := (CReal.ofRat_le_iff 0 a).mpr haNn; grind
                have h1 := CReal.mul_le_mul_of_nonneg_right h hcsNn
                have h2 := CReal.mul_lt_mul_of_pos_left hlt haPos
                have h3 : CReal.ofRat q < CReal.ofRat (a * a) := by
                  rw [CReal.ofRat_mul, ← hcsSq]; grind
                have h4 := (CReal.ofRat_lt_iff q (a * a)).mp h3
                grind
          have hsqrtLeB : cSqrt (CReal.ofRat q) ≤ CReal.ofRat b := by
            rcases CReal.le_total (cSqrt (CReal.ofRat q)) (CReal.ofRat b) with h | h
            · exact h
            · by_cases heq : cSqrt (CReal.ofRat q) = CReal.ofRat b
              · rw [heq]; exact CReal.le_refl _
              · have hlt : CReal.ofRat b < cSqrt (CReal.ofRat q) :=
                  (CReal.lt_iff _ _).mpr ⟨h, fun hle => heq (CReal.le_antisymm hle h)⟩
                have hbNnR : (0 : CReal) ≤ CReal.ofRat b := (CReal.ofRat_le_iff 0 b).mpr hbNn
                have hcsPos : (0 : CReal) < cSqrt (CReal.ofRat q) := by grind
                have h1 := CReal.mul_le_mul_of_nonneg_right h hbNnR
                have h2 := CReal.mul_lt_mul_of_pos_left hlt hcsPos
                have h3 : CReal.ofRat (b * b) < CReal.ofRat q := by
                  rw [CReal.ofRat_mul, ← hcsSq]; grind
                have h4 := (CReal.ofRat_lt_iff (b * b) q).mp h3
                grind
          by_cases hExact : s * s = u
          · simp only [hExact, ↓reduceIte, Option.some.injEq] at hesq
            subst hesq
            have haEqQ : a * a = q := by
              dsimp only [a, q]; rw [dyadicVal_mul, show re + re = 2 * re by omega]
              congr 1; exact_mod_cast hExact
            have hsqrtEq : cSqrt (CReal.ofRat q) = CReal.ofRat a := by
              have hle2 : cSqrt (CReal.ofRat q) ≤ CReal.ofRat a := by
                rcases CReal.le_total (cSqrt (CReal.ofRat q)) (CReal.ofRat a) with h | h
                · exact h
                · by_cases heq : cSqrt (CReal.ofRat q) = CReal.ofRat a
                  · rw [heq]; exact CReal.le_refl _
                  · have hlt : CReal.ofRat a < cSqrt (CReal.ofRat q) :=
                      (CReal.lt_iff _ _).mpr ⟨h, fun hle => heq (CReal.le_antisymm hle h)⟩
                    have haNnR : (0 : CReal) ≤ CReal.ofRat a := (CReal.ofRat_le_iff 0 a).mpr haNn
                    have hcsPos : (0 : CReal) < cSqrt (CReal.ofRat q) := by grind
                    have h1 := CReal.mul_le_mul_of_nonneg_right h haNnR
                    have h2 := CReal.mul_lt_mul_of_pos_left hlt hcsPos
                    have h3 : CReal.ofRat (a * a) < CReal.ofRat q := by
                      rw [CReal.ofRat_mul, ← hcsSq]; grind
                    rw [haEqQ] at h3; grind
              exact CReal.le_antisymm hle2 haLeSqrt
            refine ⟨by grind, ?_, ?_⟩
            · rw [hsqrtEq, CReal.ofRat_le_iff]; grind
            · rw [hsqrtEq, CReal.ofRat_le_iff]; grind
          · simp only [hExact, ↓reduceIte, magLe] at hesq
            have hd1Nn : 0 ≤ dyadicVal 1 re := dyadicVal_nonneg (by omega) _
            have hbEq : b = a + dyadicVal 1 re := by
              dsimp only [a, b]; rw [dyadicVal_add_same_exp]; congr 1
            refine ⟨by grind, ?_, ?_⟩
            · exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) haLeSqrt
            · exact CReal.le_trans hsqrtLeB ((CReal.ofRat_le_iff _ _).mpr (by rw [hbEq]; grind))

/-! ## 5. `ArfSlot` / `ArfAt` / `ArfLimbsLe` / `region` Separation-Logic Helpers -/

theorem arfSlot_store_triple {st : PoolState} {p mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p mant) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) i64 (p + 16#64) ∧
    (ArfAt st p v ⋆ R)
      (storeMem (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) i64 (p + 16#64) spec) ∧
    loadVal (storeMem (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) i64 (p + 16#64) spec)
      i64 p = some mant := by
  obtain ⟨m1, m2, hu, hd, ⟨w0, w1, w2, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R)) m := by
    have ht : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
    framecalc using ht
  obtain ⟨hok0, hm1'⟩ := store_cell64 mant h0
  have h1 : (cell64 (p + 8#64) w1 ⋆ (cell64 p mant ⋆ cell64 (p + 16#64) w2 ⋆ R))
      (storeMem m i64 p mant) := by framecalc using hm1'
  obtain ⟨hok1, hm2'⟩ := store_cell64 exp h1
  have h2 : (cell64 (p + 16#64) w2 ⋆ (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ R))
      (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) := by framecalc using hm2'
  obtain ⟨hok2, hm3'⟩ := store_cell64 spec h2
  have hback : ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R)
      (storeMem (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) i64 (p + 16#64) spec) := by
    framecalc using hm3'
  have hld : loadVal
      (storeMem (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) i64 (p + 16#64) spec)
      i64 p = some mant := loadVal_cell64 (by framecalc using hback)
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hback
  exact ⟨hok0, hok1, hok2, sep_iff.mpr ⟨ma, mb, hua, hda, ⟨mant, exp, spec, hwf, hma⟩, hmb⟩, hld⟩

theorem arfAt_load_triple {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) :
    ∃ mant exp spec : BitVec 64,
      ArfWord.Wf st mant exp spec v ∧
      loadVal m i64 p = some mant ∧
      loadVal m i64 (p + 8#64) = some exp ∧
      loadVal m i64 (p + 16#64) = some spec ∧
      (ArfSlot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hwf, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hld0 : loadVal m i64 p = some mant := loadVal_cell64 (by framecalc using h0)
  have hld1 : loadVal m i64 (p + 8#64) = some exp := loadVal_cell64 (by framecalc using h0)
  have hld2 : loadVal m i64 (p + 16#64) = some spec := loadVal_cell64 (by framecalc using h0)
  exact ⟨mant, exp, spec, hwf, hld0, hld1, hld2,
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hm1⟩, hm2⟩⟩

theorem arfAt_to_slot {st : PoolState} {p : BitVec 64} {v : ArfVal} {m : Mem 64}
    (hm : ArfAt st p v m) : ArfSlot p m := by
  obtain ⟨a, b, c, _, h⟩ := hm; exact ⟨a, b, c, h⟩

theorem magAt_to_slot {p : BitVec 64} {v : Option Rat} {m : Mem 64}
    (hm : MagAt p v m) : MagSlot p m := by
  obtain ⟨a, b, _, _, h⟩ := hm; exact ⟨a, b, h⟩

theorem arfLimbsLe_of_denotes {st : PoolState} {m : Mem 64} {p mant : BitVec 64}
    {z : Int} {b : Nat} (hld : loadVal m i64 p = some mant)
    (hden : BigInt.Denotes st mant z) (hle : biLimbs z ≤ b) :
    ArfLimbsLe st m p b := by
  intro m' hm' z' hz'
  have hmEq : m' = mant := Option.some.inj (hm'.symm.trans hld)
  subst hmEq
  rw [BigInt.Denotes.eq_unique hz' hden]
  exact hle

theorem arfLimbsLe_of_one {st : PoolState} {m : Mem 64} {p : BitVec 64} {b : Nat}
    (hld : loadVal m i64 p = some 1#64) : ArfLimbsLe st m p b :=
  arfLimbsLe_of_denotes hld (BigInt.Denotes.zero st) (by rw [biLimbs_zero]; exact Nat.zero_le b)

theorem arfLimbsLe_extract {st : PoolState} {m : Mem 64} {p mant : BitVec 64}
    {z : Int} {b : Nat} (hb : ArfLimbsLe st m p b)
    (hld : loadVal m i64 p = some mant) (hden : BigInt.Denotes st mant z) :
    biLimbs z ≤ b :=
  hb mant hld z hden

theorem arfLimbsLe_weaken {st : PoolState} {m : Mem 64} {p : BitVec 64} {b1 b2 : Nat}
    (h : ArfLimbsLe st m p b1) (hle : b1 ≤ b2) : ArfLimbsLe st m p b2 :=
  fun mant hm z hz => Nat.le_trans (h mant hm z hz) hle

theorem arfLimbsLe_mono_ext {st st' : PoolState} {m m' : Mem 64} {p mant : BitVec 64}
    {v : ArfVal} {b : Nat} (hExt : st.Extends st')
    (hld : loadVal m i64 p = some mant) (hld' : loadVal m' i64 p = some mant)
    (hwf : ∃ exp spec, ArfWord.Wf st mant exp spec v)
    (hb : ArfLimbsLe st m p b) : ArfLimbsLe st' m' p b := by
  obtain ⟨exp, spec, hw⟩ := hwf
  cases v with
  | finite q =>
    obtain ⟨_, z, hden, _⟩ := hw
    have hle := hb mant hld z hden
    exact arfLimbsLe_of_denotes hld' (BigInt.Denotes.mono hExt hden) hle
  | posInf => obtain ⟨_, rfl, _⟩ := hw; exact arfLimbsLe_of_one hld'
  | negInf => obtain ⟨_, rfl, _⟩ := hw; exact arfLimbsLe_of_one hld'
  | nan => obtain ⟨_, rfl, _⟩ := hw; exact arfLimbsLe_of_one hld'

theorem region8_to_cell64 {p : BitVec 64} {m : Mem 64} (hm : region p 8 m) :
    ∃ w : BitVec 64, cell64 p w m := by
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) hm
  exact ⟨v, hv⟩

theorem cell64_to_region8 {p w : BitVec 64} {m : Mem 64} (hm : cell64 p w m) :
    region p 8 m :=
  cell_to_region (b := 8) hm

theorem region16_to_magSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    MagSlot p m := by
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨w0, hw0⟩ := region8_to_cell64 h1
  obtain ⟨w1, hw1⟩ := region8_to_cell64 h2
  exact ⟨w0, w1, sep_iff.mpr ⟨m1, m2, hu, hd, hw0, hw1⟩⟩

theorem magSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : MagSlot p m) :
    region p 16 m := by
  obtain ⟨w0, w1, h⟩ := hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region8 h1, cell64_to_region8 h2⟩

theorem region24_to_arfSlot {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ArfSlot p m := by
  rw [show (24 : Nat) = 8 + 16 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨w0, hw0⟩ := region8_to_cell64 h1
  obtain ⟨w1, w2, h23⟩ := region16_to_magSlot h2
  have hp16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; congr 1
  rw [hp16] at h23
  exact ⟨w0, w1, w2, sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, hw0, h23⟩) (by ac_rfl)⟩

theorem arfSlot_to_region24 {p : BitVec 64} {m : Mem 64} (hm : ArfSlot p m) :
    region p 24 m := by
  obtain ⟨w0, w1, w2, h⟩ := hm
  have h' : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2)) m := by
    framecalc using h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h'
  have hp16 : p + 16#64 = p + 8#64 + 8#64 := by rw [BitVec.add_assoc]; congr 1
  rw [hp16] at h2
  rw [show (24 : Nat) = 8 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region8 h1, magSlot_to_region16 ⟨w1, w2, h2⟩⟩

/-- Exact rounding carry lemma: if `|z|` has bit-length `bl > prec ≥ 1`, `sh = bl - prec`,
`|2*z - 2*q*2^sh| ≤ 2^sh`, and `natBitLen |q| > prec`, then `|q| = 2^prec`, so `q` is even and
`q.tdiv 2` is exact (`2 * (q.tdiv 2) = q`, `natBitLen |q.tdiv 2| = prec`, `q.tdiv 2 ≠ 0`). -/
theorem arf_round_carry_pow2 {z q : Int} {prec : Nat} (hprec : 1 ≤ prec)
    (hbl : prec < natBitLen z.natAbs)
    (hlo : (2 * q - 1) * ((2 ^ (natBitLen z.natAbs - prec) : Nat) : Int) ≤ 2 * z)
    (hhi : 2 * z ≤ (2 * q + 1) * ((2 ^ (natBitLen z.natAbs - prec) : Nat) : Int))
    (hqGt : prec < natBitLen q.natAbs) :
    q.natAbs = 2 ^ prec ∧
    2 * q.tdiv 2 = q ∧
    natBitLen (q.tdiv 2).natAbs = prec ∧
    q.tdiv 2 ≠ 0 := by
  let sh := natBitLen z.natAbs - prec
  have hshPos : 1 ≤ sh := by omega
  have hzLt : z.natAbs < 2 ^ natBitLen z.natAbs := natBitLen_lt_pow z.natAbs
  have hpow : 2 ^ natBitLen z.natAbs = 2 ^ prec * 2 ^ sh := by
    rw [← Nat.pow_add, show prec + sh = natBitLen z.natAbs by omega]
  have hqGe : 2 ^ prec ≤ q.natAbs := by
    have h1 : 2 ^ (natBitLen q.natAbs - 1) ≤ q.natAbs :=
      (natBitLen_bounds (by intro h0; rw [h0, natBitLen_zero] at hqGt; omega)).1
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
  have hqLe : q.natAbs ≤ 2 ^ prec := by
    by_cases hgt : 2 ^ prec < q.natAbs
    · exfalso
      have hge1 : 2 ^ prec + 1 ≤ q.natAbs := by omega
      have h2q : (2 * 2 ^ prec + 1) * 2 ^ sh ≤ (2 * q.natAbs - 1) * 2 ^ sh :=
        Nat.mul_le_mul_right _ (by omega)
      have h2z : 2 * z.natAbs < 2 * (2 ^ prec * 2 ^ sh) := by rw [← hpow]; omega
      have hSpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
      have habs : (2 * q.natAbs - 1) * 2 ^ sh ≤ 2 * z.natAbs := by
        by_cases hq0 : q < 0
        · have hqm : (q.natAbs : Int) = -q := by omega
          have h1 : (2 * q + 1) * ((2 ^ sh : Nat) : Int) =
              -((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) := by
            congr 1; omega
          rw [h1, Int.neg_mul] at hhi
          have hzn : z ≤ 0 := by
            have : (0 : Int) < ((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) :=
              Int.mul_pos (by omega) (by omega)
            omega
          have hzm : (z.natAbs : Int) = -z := by omega
          have hnat : ((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) ≤
              2 * (z.natAbs : Int) := by omega
          exact_mod_cast hnat
        · have hqm : (q.natAbs : Int) = q := by omega
          have hqPos : 1 ≤ q.natAbs := by
            have hne : q.natAbs ≠ 0 := fun h0 => by rw [h0, natBitLen_zero] at hqGt; omega
            omega
          have h1 : (2 * q - 1) * ((2 ^ sh : Nat) : Int) =
              ((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) := by
            congr 1; omega
          rw [h1] at hlo
          have hzp : 0 ≤ z := by
            have : (0 : Int) ≤ ((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) :=
              Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
            omega
          have hzm : (z.natAbs : Int) = z := by omega
          have hnat : ((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) ≤
              2 * (z.natAbs : Int) := by omega
          exact_mod_cast hnat
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h2q; omega
    · omega
  have hqEq : q.natAbs = 2 ^ prec := by omega
  have hpowP : 2 ^ prec = 2 ^ (prec - 1) * 2 := by
    have hp : prec = (prec - 1) + 1 := by omega
    conv => lhs; rw [hp]
    exact Nat.pow_succ ..
  have hhalf : q.natAbs / 2 = 2 ^ (prec - 1) := by
    rw [hqEq, hpowP, Nat.mul_div_cancel _ (by decide)]
  have htdAbs : (q.tdiv 2).natAbs = 2 ^ (prec - 1) := by
    rw [Int.natAbs_tdiv]; exact hhalf
  have h2td : 2 * q.tdiv 2 = q := by
    have heven : q.natAbs % 2 = 0 := by rw [hqEq, hpowP]; omega
    cases hqC : q with
    | ofNat m =>
      rw [hqC] at heven; change m % 2 = 0 at heven
      change 2 * ((m / 2 : Nat) : Int) = (m : Int); omega
    | negSucc m =>
      rw [hqC] at heven; simp only [Int.natAbs_negSucc] at heven
      change 2 * -(((m + 1) / 2 : Nat) : Int) = Int.negSucc m
      simp only [Int.negSucc_eq]; omega
  have hblHalf : natBitLen (q.tdiv 2).natAbs = prec := by
    rw [htdAbs]
    apply natBitLen_eq_of_bounds hprec (Nat.le_refl _)
    rw [hpowP]
    have := Nat.two_pow_pos (prec - 1); omega
  have hne0 : q.tdiv 2 ≠ 0 := by
    intro h0; rw [h0] at htdAbs; simp at htdAbs
    have := Nat.two_pow_pos (prec - 1); omega
  exact ⟨hqEq, h2td, hblHalf, hne0⟩

/-- Rounding a nonzero `|z| ≥ 2^(prec - 1) * 2^sh` via `ARF_RND_NEAR` always yields `q ≠ 0`. -/
theorem arf_round_near_ne_zero {z q : Int} {prec : Nat} (hprec : 1 ≤ prec)
    (hbl : prec < natBitLen z.natAbs)
    (hlo : (2 * q - 1) * ((2 ^ (natBitLen z.natAbs - prec) : Nat) : Int) ≤ 2 * z)
    (hhi : 2 * z ≤ (2 * q + 1) * ((2 ^ (natBitLen z.natAbs - prec) : Nat) : Int)) :
    q ≠ 0 := by
  intro hq0; subst hq0
  let sh := natBitLen z.natAbs - prec
  have hzNe : z.natAbs ≠ 0 := by intro h0; rw [h0, natBitLen_zero] at hbl; omega
  have hzGe : 2 ^ (natBitLen z.natAbs - 1) ≤ z.natAbs := (natBitLen_bounds hzNe).1
  have hpow : 2 ^ sh ≤ 2 ^ (natBitLen z.natAbs - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hSpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  simp only [Int.mul_zero, Int.zero_sub, Int.zero_add, Int.neg_mul, Int.one_mul] at hlo hhi
  have habs : 2 * z.natAbs ≤ 2 ^ sh := by
    dsimp only [sh] at *
    by_cases hz : z < 0
    · have : (z.natAbs : Int) = -z := by omega
      have : 2 * (z.natAbs : Int) ≤ ((2 ^ (natBitLen z.natAbs - prec) : Nat) : Int) := by omega
      exact_mod_cast this
    · have : (z.natAbs : Int) = z := by omega
      have : 2 * (z.natAbs : Int) ≤ ((2 ^ (natBitLen z.natAbs - prec) : Nat) : Int) := by omega
      exact_mod_cast this
  omega

theorem cSqrt_zero_eq : cSqrt (CReal.ofRat 0) = CReal.ofRat 0 := by
  have hsq : cSqrt (CReal.ofRat 0) * cSqrt (CReal.ofRat 0) = CReal.ofRat 0 :=
    cSqrt_mul_self (CReal.le_refl _)
  rcases CReal.mul_eq_zero_iff.mp hsq with h | h <;> exact h

theorem rat_num_div_den (q : Rat) : (q.num : Rat) / (q.den : Rat) = q := by
  rw [← Rat.mkRat_eq_div, Rat.mkRat_self]

theorem bv64_arfExpBound_toInt : (288230376151711744 : BitVec 64).toInt = arfExpBound :=
  bv64_val_bound_toInt

theorem bv64_neg_arfExpBound_toInt :
    ((0 : BitVec 64) - 288230376151711744).toInt = -arfExpBound :=
  bv64_val_neg_bound_toInt

theorem bv64_sdivDefined_two (a : BitVec 64) :
    sdivDefined a (BitVec.signExtend 64 (2 : BitVec 32)) = true := by
  rw [bv64_sext32_2]; unfold sdivDefined
  have hne0 : ((2#64 : BitVec 64) != 0) = true := by decide
  have hne1 : ((2#64 : BitVec 64) == BitVec.allOnes 64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_allOnes] at ht
    change 2 = 2 ^ 64 - 1 at ht; omega
  rw [hne0, hne1]; simp

/-! ## 6. Shared Pure Lemmas for `ArfOps` (Compare, Mag, Floor, Div, Sqrt) -/

theorem arfAt_unpack {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) :
    ∃ mant exp spec : BitVec 64,
      ArfWord.Wf st mant exp spec v ∧
      (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hwf, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨mant, exp, spec, hwf, by framecalc using h0⟩

theorem arfAt_pack {st : PoolState} {p mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R) m) :
    (ArfAt st p v ⋆ R) m := by
  have h0 : ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hwf, hm1⟩, hm2⟩

theorem arfSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w0, w1, w2, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨w0, w1, w2, by framecalc using h0⟩

theorem arf_top64_rem_ne_zero_iff (top sticky : BitVec 64) :
    (((top &&& 0x3FFFFFFFF#64) ||| sticky) ≠ 0#64) ↔
      (top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64) := by
  have hmask : (top &&& 0x3FFFFFFFF#64).toNat = top.toNat % 2 ^ 34 := by
    rw [BitVec.toNat_and, show (0x3FFFFFFFF#64 : BitVec 64).toNat = 2 ^ 34 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro hne
    by_cases ht : top.toNat % 2 ^ 34 = 0
    · right; intro hs; apply hne; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, hmask, ht, hs]; rfl
    · left; exact ht
  · rintro (ht | hs) h0
    · have h1 := congrArg BitVec.toNat h0; rw [BitVec.toNat_or, hmask] at h1
      exact ht (Nat.or_eq_zero_iff.mp h1).1
    · have h1 := congrArg BitVec.toNat h0; rw [BitVec.toNat_or] at h1
      exact hs (BitVec.eq_of_toNat_eq (by simpa using (Nat.or_eq_zero_iff.mp h1).2))

theorem arf_top30_mag_gt_of_rem {z : Int} (hz : z ≠ 0) {e me : Int} {top sticky : BitVec 64}
    {mm : Nat} (hmx : e + (natBitLen z.natAbs : Int) = me) (hmm : top.toNat / 2 ^ 34 = mm)
    (h63 : 2 ^ 63 ≤ top.toNat)
    (hsm : natBitLen z.natAbs ≤ 64 →
      sticky = 0#64 ∧ top.toNat = z.natAbs * 2 ^ (64 - natBitLen z.natAbs))
    (hbg : 64 < natBitLen z.natAbs →
      top.toNat = z.natAbs / 2 ^ (natBitLen z.natAbs - 64) ∧
      (sticky = 0#64 ↔ z.natAbs % 2 ^ (natBitLen z.natAbs - 64) = 0))
    (hrem : top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64) :
    dyadicVal (mm : Int) (me - 30) < (dyadicVal z e).abs := by
  obtain ⟨_, _, hle, _, _⟩ := arf_top30_mag_bounds hz e h63 hsm hbg
  rw [hmx, hmm] at hle
  apply Rat.lt_of_le_of_ne hle; intro heq
  have _ := hz
  let bl := natBitLen z.natAbs
  rw [dyadicVal_abs] at heq
  by_cases h64 : bl ≤ 64
  · obtain ⟨hs0, htopEq⟩ := hsm h64
    have htdm := Nat.div_add_mod top.toNat (2 ^ 34)
    have hsh : dyadicVal (z.natAbs : Int) e = dyadicVal (top.toNat : Int) (me - 64) := by
      have h := (dyadicVal_shift_left z.natAbs (64 - bl) e).symm
      rw [← htopEq] at h; rwa [show e - ((64 - bl : Nat) : Int) = me - 64 by omega] at h
    have hmsh : dyadicVal (mm : Int) (me - 30) =
        dyadicVal ((mm * 2 ^ 34 : Nat) : Int) (me - 64) := by
      have h := (dyadicVal_shift_left mm 34 (me - 30)).symm
      rwa [show me - 30 - ((34 : Nat) : Int) = me - 64 by omega] at h
    rw [hsh, hmsh, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow] at heq
    have hne2 : (2 : Rat) ^ (me - 64) ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide))
    have hmEq : ((mm * 2 ^ 34 : Nat) : Int) = (top.toNat : Int) := by
      apply Rat.intCast_inj.mp
      have h1 := congrArg (· * ((2 : Rat) ^ (me - 64))⁻¹) heq
      rwa [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hne2, Rat.mul_one, Rat.mul_one] at h1
    rcases hrem with ht | hs
    · exact ht (by omega)
    · exact hs hs0
  · have hgt64 : 64 < bl := by omega
    obtain ⟨htopEq, hstIff⟩ := hbg hgt64
    have hmsh : dyadicVal (mm : Int) (me - 30) =
        dyadicVal ((mm * 2 ^ (bl - 30) : Nat) : Int) e := by
      have h := (dyadicVal_shift_left mm (bl - 30) (me - 30)).symm
      rwa [show me - 30 - ((bl - 30 : Nat) : Int) = e by omega] at h
    rw [hmsh, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow] at heq
    have hne2 : (2 : Rat) ^ e ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide))
    have hzEq : mm * 2 ^ (bl - 30) = z.natAbs := by
      have h1 := congrArg (· * ((2 : Rat) ^ e)⁻¹) heq
      rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hne2, Rat.mul_one, Rat.mul_one] at h1
      have := Rat.intCast_inj.mp h1; omega
    have htdm := (Nat.div_add_mod top.toNat (2 ^ 34)).symm
    have hzdm := (Nat.div_add_mod z.natAbs (2 ^ (bl - 64))).symm
    rw [Nat.mul_comm, ← htopEq, htdm, Nat.mul_comm (2 ^ 34), hmm, Nat.add_mul, Nat.mul_assoc,
      ← Nat.pow_add, show 34 + (bl - 64) = bl - 30 by omega] at hzdm
    have h2p := Nat.two_pow_pos (bl - 64)
    rcases hrem with ht | hs
    · have : 1 * 2 ^ (bl - 64) ≤ top.toNat % 2 ^ 34 * 2 ^ (bl - 64) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have : z.natAbs % 2 ^ (bl - 64) ≠ 0 := fun h0 => hs (hstIff.mpr h0)
      omega

theorem cmpInt64_eq_arfCmpVal_same_exp (a b e : Int) :
    cmpInt64 a b =
      BitVec.ofInt 64 (arfCmpVal (.finite (dyadicVal a e)) (.finite (dyadicVal b e))) := by
  unfold cmpInt64 arfCmpVal; dsimp only
  have h2pos : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
  have hlt : ∀ u v : Int, dyadicVal u e < dyadicVal v e ↔ u < v := fun u v => by
    rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
    constructor
    · intro h; by_cases hc : u < v; · exact hc
      · have := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (show v ≤ u by omega))
          (Rat.le_of_lt h2pos); grind
    · intro h; exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr h) h2pos
  by_cases h1 : a < b
  · have h1' : dyadicVal a e < dyadicVal b e := (hlt a b).mpr h1
    simp only [h1, h1', ↓reduceIte]; rfl
  · have h1' : ¬ dyadicVal a e < dyadicVal b e := fun h => h1 ((hlt a b).mp h)
    by_cases h2 : b < a
    · have h2' : dyadicVal b e < dyadicVal a e := (hlt b a).mpr h2
      simp only [h1, h1', h2, h2', ↓reduceIte]; rfl
    · have h2' : ¬ dyadicVal b e < dyadicVal a e := fun h => h2 ((hlt b a).mp h)
      simp only [h1, h1', h2, h2', ↓reduceIte]; rfl

theorem arf_cmp_same_sign_exp_lt {zx zy xe ye : Int} (hzx : zx ≠ 0) (hzy : zy ≠ 0)
    (hsEq : arfSgnVal (.finite (dyadicVal zx xe)) = arfSgnVal (.finite (dyadicVal zy ye)))
    (hmxLt : xe + (natBitLen zx.natAbs : Int) < ye + (natBitLen zy.natAbs : Int)) :
    arfCmpVal (.finite (dyadicVal zx xe)) (.finite (dyadicVal zy ye)) =
      if 0 < arfSgnVal (.finite (dyadicVal zx xe)) then -1 else 1 := by
  have habsLt : (dyadicVal zx xe).abs < (dyadicVal zy ye).abs := by
    have h1 := dyadicVal_lt_two_pow_bl (z := zx) xe
    have h2 := dyadicVal_ge_two_pow_bl_pred hzy ye
    have h3 := dyadicVal_mono_exp (m := 1) (by omega)
      (show xe + (natBitLen zx.natAbs : Int) ≤ ye + (natBitLen zy.natAbs : Int) - 1 by omega)
    grind
  unfold arfSgnVal at hsEq ⊢; unfold arfCmpVal; dsimp only at hsEq ⊢
  by_cases hzp : 0 < zx
  · have hxP := (dyadicVal_gt_zero_iff zx xe).mpr hzp
    have hxNN : ¬ dyadicVal zx xe < 0 := by grind
    have hzyP : 0 < zy := by
      simp only [hxNN, hxP, ↓reduceIte] at hsEq
      split at hsEq
      · omega
      · split at hsEq
        · exact (dyadicVal_gt_zero_iff zy ye).mp ‹_›
        · omega
    have hyP := (dyadicVal_gt_zero_iff zy ye).mpr hzyP
    rw [Rat.abs_of_nonneg (Rat.le_of_lt hxP), Rat.abs_of_nonneg (Rat.le_of_lt hyP)] at habsLt
    simp only [hxNN, hxP, habsLt, ↓reduceIte]; decide
  · have hzxN : zx < 0 := by omega
    have hxN := (dyadicVal_lt_zero_iff zx xe).mpr hzxN
    have hzyN : zy < 0 := by
      simp only [hxN, ↓reduceIte] at hsEq
      split at hsEq
      · exact (dyadicVal_lt_zero_iff zy ye).mp ‹_›
      · split at hsEq <;> omega
    have hyN := (dyadicVal_lt_zero_iff zy ye).mpr hzyN
    rw [Rat.abs_of_nonpos (Rat.le_of_lt hxN), Rat.abs_of_nonpos (Rat.le_of_lt hyN)] at habsLt
    have hgt : dyadicVal zy ye < dyadicVal zx xe := by grind
    have hnlt : ¬ dyadicVal zx xe < dyadicVal zy ye := by grind
    simp only [hxN, hgt, hnlt, ↓reduceIte]; decide

theorem arf_get_si_floor_large_clamp {z xe : Int} (hz : z ≠ 0)
    (hme : 60 < xe + (natBitLen z.natAbs : Int))
    (hlo : -(2 ^ 60 : Int) ≤ (dyadicVal z xe).floor)
    (hhi : (dyadicVal z xe).floor ≤ (2 ^ 60 : Int)) :
    (dyadicVal z xe).floor = if z < 0 then -(2 ^ 60 : Int) else (2 ^ 60 : Int) := by
  have hge260 : dyadicVal 1 60 ≤ (dyadicVal z xe).abs :=
    Rat.le_trans (dyadicVal_mono_exp (m := 1) (by omega) (by omega))
      (dyadicVal_ge_two_pow_bl_pred hz xe)
  have hd60 : dyadicVal 1 60 = ((2 ^ 60 : Int) : Rat) := by
    rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]; decide
  have hfl := (rat_floor_eq_iff (dyadicVal z xe) (dyadicVal z xe).floor).mp rfl
  by_cases hzn : z < 0
  · simp only [hzn, ↓reduceIte]
    have hqN := (dyadicVal_lt_zero_iff z xe).mpr hzn
    rw [Rat.abs_of_nonpos (Rat.le_of_lt hqN), hd60] at hge260
    have h1 : ((dyadicVal z xe).floor : Rat) ≤ ((-(2 ^ 60 : Int) : Int) : Rat) := by
      rw [Rat.intCast_neg]; grind
    have h2 := Rat.intCast_le_intCast.mp h1; omega
  · simp only [hzn, ↓reduceIte]
    have hqP := (dyadicVal_gt_zero_iff z xe).mpr (by omega)
    rw [Rat.abs_of_nonneg (Rat.le_of_lt hqP), hd60] at hge260
    by_cases hlt : (dyadicVal z xe).floor < (2 ^ 60 : Int)
    · have : (((dyadicVal z xe).floor + 1 : Int) : Rat) ≤ ((2 ^ 60 : Int) : Rat) :=
        Rat.intCast_le_intCast.mpr (by omega)
      grind
    · omega

theorem arf_get_si_floor_small_eq {z xe : Int} (hz : z ≠ 0)
    (hme : xe + (natBitLen z.natAbs : Int) ≤ 0) :
    (dyadicVal z xe).floor = if z < 0 then -1 else 0 := by
  have hlt1 : (dyadicVal z xe).abs < 1 := by
    have h1 := dyadicVal_lt_two_pow_bl (z := z) xe
    have h2 := dyadicVal_mono_exp (m := 1) (by omega) hme
    rw [dyadicVal_one_zero] at h2; grind
  by_cases hzn : z < 0
  · simp only [hzn, ↓reduceIte]
    have hqN := (dyadicVal_lt_zero_iff z xe).mpr hzn
    rw [Rat.abs_of_nonpos (Rat.le_of_lt hqN)] at hlt1
    exact (rat_floor_eq_iff _ (-1)).mpr ⟨by grind, by grind⟩
  · simp only [hzn, ↓reduceIte]
    have hqP := (dyadicVal_gt_zero_iff z xe).mpr (by omega)
    rw [Rat.abs_of_nonneg (Rat.le_of_lt hqP)] at hlt1
    exact (rat_floor_eq_iff _ 0).mpr ⟨Rat.le_of_lt hqP, hlt1⟩

theorem arf_get_si_floor_bound60 {z xe : Int}
    (hme : xe + (natBitLen z.natAbs : Int) ≤ 60) :
    -(2 ^ 60 : Int) ≤ (dyadicVal z xe).floor ∧ (dyadicVal z xe).floor ≤ (2 ^ 60 : Int) := by
  have hlt60 : (dyadicVal z xe).abs < ((2 ^ 60 : Int) : Rat) := by
    have h1 := dyadicVal_lt_two_pow_bl (z := z) xe
    have h2 := dyadicVal_mono_exp (m := 1) (by omega) hme
    have hd60 : dyadicVal 1 60 = ((2 ^ 60 : Int) : Rat) := by
      rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]; decide
    grind
  have hfl := (rat_floor_eq_iff (dyadicVal z xe) (dyadicVal z xe).floor).mp rfl
  have hlo : ((-(2 ^ 60 : Int) : Int) : Rat) < (((dyadicVal z xe).floor + 1 : Int) : Rat) := by
    have : -((2 ^ 60 : Int) : Rat) < dyadicVal z xe := by
      unfold Rat.abs at hlt60; split at hlt60 <;> grind
    rw [Rat.intCast_neg]; grind
  have hhi : ((dyadicVal z xe).floor : Rat) < ((2 ^ 60 : Int) : Rat) := by
    have : dyadicVal z xe < ((2 ^ 60 : Int) : Rat) := by
      unfold Rat.abs at hlt60; split at hlt60 <;> grind
    grind
  have h1 := Rat.intCast_lt_intCast.mp hlo
  have h2 := Rat.intCast_lt_intCast.mp hhi
  omega

theorem dyadicVal_div_abs {zx zy xe ye : Int} (hzy : zy ≠ 0) :
    ((zx.natAbs : Int) : Rat) / ((zy.natAbs : Int) : Rat) * (2 : Rat) ^ (xe - ye) =
      (dyadicVal zx xe / dyadicVal zy ye).abs := by
  have hinvNeg : ∀ r : Rat, r < 0 → (-r)⁻¹ = -r⁻¹ ∧ r⁻¹ < 0 := fun r hr => by
    have hi : (-r)⁻¹ = -r⁻¹ := by
      apply Rat.inv_eq_of_mul_eq_one; have := Rat.mul_inv_cancel r (Rat.ne_of_lt hr); grind
    have hp := Rat.inv_pos.mpr (show 0 < -r by grind); rw [hi] at hp
    exact ⟨hi, by grind⟩
  have habsDiv : (dyadicVal zx xe / dyadicVal zy ye).abs =
      (dyadicVal zx xe).abs / (dyadicVal zy ye).abs := by
    rw [Rat.div_def, Rat.div_def]
    by_cases ha : 0 ≤ dyadicVal zx xe <;> by_cases hb : 0 ≤ dyadicVal zy ye
    · have hbP : 0 < dyadicVal zy ye := Rat.lt_of_le_of_ne hb
        (Ne.symm fun h => hzy ((dyadicVal_eq_zero_iff _ _).mp h))
      rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb,
        Rat.abs_of_nonneg (Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hbP)))]
    · have hbN : dyadicVal zy ye < 0 := Rat.not_le.mp hb
      obtain ⟨hi, hlt⟩ := hinvNeg _ hbN
      have hp : dyadicVal zx xe * (dyadicVal zy ye)⁻¹ ≤ 0 := by
        have := Rat.mul_nonneg ha (show 0 ≤ -(dyadicVal zy ye)⁻¹ by grind); grind
      rw [Rat.abs_of_nonpos hp, Rat.abs_of_nonneg ha, Rat.abs_of_nonpos (Rat.le_of_lt hbN), hi]
      grind
    · have haN : dyadicVal zx xe < 0 := Rat.not_le.mp ha
      have hbP : 0 < dyadicVal zy ye := Rat.lt_of_le_of_ne hb
        (Ne.symm fun h => hzy ((dyadicVal_eq_zero_iff _ _).mp h))
      have hp : dyadicVal zx xe * (dyadicVal zy ye)⁻¹ ≤ 0 := by
        have := Rat.mul_nonneg (show 0 ≤ -dyadicVal zx xe by grind)
          (Rat.le_of_lt (Rat.inv_pos.mpr hbP)); grind
      rw [Rat.abs_of_nonpos hp, Rat.abs_of_nonpos (Rat.le_of_lt haN), Rat.abs_of_nonneg hb]; grind
    · have haN : dyadicVal zx xe < 0 := Rat.not_le.mp ha
      have hbN : dyadicVal zy ye < 0 := Rat.not_le.mp hb
      obtain ⟨hi, hlt⟩ := hinvNeg _ hbN
      have hp : 0 ≤ dyadicVal zx xe * (dyadicVal zy ye)⁻¹ := by
        have := Rat.mul_nonneg (show 0 ≤ -dyadicVal zx xe by grind)
          (show 0 ≤ -(dyadicVal zy ye)⁻¹ by grind); grind
      rw [Rat.abs_of_nonneg hp, Rat.abs_of_nonpos (Rat.le_of_lt haN),
        Rat.abs_of_nonpos (Rat.le_of_lt hbN), hi]
      grind
  have hpowSub : (2 : Rat) ^ (xe - ye) = (2 : Rat) ^ xe * ((2 : Rat) ^ ye)⁻¹ := by
    rw [Int.sub_eq_add_neg, Rat.zpow_add (by decide), Rat.zpow_neg]
  rw [habsDiv, dyadicVal_abs, dyadicVal_abs, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow,
    Rat.div_def, Rat.div_def, Rat.inv_mul_rev, hpowSub]
  grind

theorem dyadicVal_div_sign_eq {zx zy xe ye : Int} (hzx : zx ≠ 0) (hzy : zy ≠ 0) :
    ((zx < 0) ≠ (zy < 0) →
      dyadicVal zx xe / dyadicVal zy ye = -(dyadicVal zx xe / dyadicVal zy ye).abs) ∧
    (((zx < 0) ↔ (zy < 0)) →
      dyadicVal zx xe / dyadicVal zy ye = (dyadicVal zx xe / dyadicVal zy ye).abs) := by
  have hinvNeg : ∀ r : Rat, r < 0 → r⁻¹ < 0 := fun r hr => by
    have hi : (-r)⁻¹ = -r⁻¹ := by
      apply Rat.inv_eq_of_mul_eq_one; have := Rat.mul_inv_cancel r (Rat.ne_of_lt hr); grind
    have hp := Rat.inv_pos.mpr (show 0 < -r by grind); rw [hi] at hp; grind
  constructor
  · intro hdiff
    have hle0 : dyadicVal zx xe / dyadicVal zy ye ≤ 0 := by
      rw [Rat.div_def]
      by_cases hx : zx < 0
      · have hy : 0 < zy := by
          by_cases hy' : zy < 0
          · exact absurd (by simp [hx, hy']) hdiff
          · omega
        have hxR := (dyadicVal_lt_zero_iff zx xe).mpr hx
        have hyR := Rat.inv_pos.mpr ((dyadicVal_gt_zero_iff zy ye).mpr hy)
        have := Rat.mul_nonneg (show 0 ≤ -dyadicVal zx xe by grind) (Rat.le_of_lt hyR); grind
      · have hy : zy < 0 := by
          by_cases hy' : zy < 0
          · exact hy'
          · exact absurd (by simp [hx, hy']) hdiff
        have hxR := (dyadicVal_gt_zero_iff zx xe).mpr (by omega)
        have hyR := hinvNeg _ ((dyadicVal_lt_zero_iff zy ye).mpr hy)
        have := Rat.mul_nonneg (Rat.le_of_lt hxR) (show 0 ≤ -(dyadicVal zy ye)⁻¹ by grind); grind
    rw [Rat.abs_of_nonpos hle0]; grind
  · intro hsame
    have hnn : 0 ≤ dyadicVal zx xe / dyadicVal zy ye := by
      rw [Rat.div_def]
      by_cases hx : zx < 0
      · have hxR := (dyadicVal_lt_zero_iff zx xe).mpr hx
        have hyR := hinvNeg _ ((dyadicVal_lt_zero_iff zy ye).mpr (hsame.mp hx))
        have := Rat.mul_nonneg (show 0 ≤ -dyadicVal zx xe by grind)
          (show 0 ≤ -(dyadicVal zy ye)⁻¹ by grind); grind
      · have hxR := (dyadicVal_gt_zero_iff zx xe).mpr (by omega)
        have hyR := Rat.inv_pos.mpr ((dyadicVal_gt_zero_iff zy ye).mpr (by
          have := hsame.mpr; omega))
        exact Rat.mul_nonneg (Rat.le_of_lt hxR) (Rat.le_of_lt hyR)
    rw [Rat.abs_of_nonneg hnn]

theorem bv64_sub_add1_even {a b : BitVec 64} (hodd : (a - b) &&& 1#64 ≠ 0#64) :
    (a - (b + BitVec.signExtend 64 (1 : BitVec 32))) &&& 1#64 = 0#64 := by
  rw [bv64_sext32_1, show a - (b + 1#64) = (a - b) - 1#64 by bv_omega]
  apply BitVec.eq_of_toNat_eq
  have h1 : ((a - b) &&& 1#64).toNat = (a - b).toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hne : (a - b).toNat % 2 ≠ 0 := fun h0 => hodd (BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl))
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]
  have hlt := (a - b).isLt
  change (2 ^ 64 - 1 + (a - b).toNat) % 2 ^ 64 % 2 = 0
  have hpos : 1 ≤ (a - b).toNat := by omega
  have hmod : (2 ^ 64 - 1 + (a - b).toNat) % 2 ^ 64 = (a - b).toNat - 1 := by omega
  rw [hmod]; omega

end

end LeanQbe.T.Examples.Flint.Proofs
