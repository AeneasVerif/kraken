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

/-! ## 0. Pure-Kernel Micro-Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem nat_sub_add_assoc_1 {a b : Nat} (ha : 1 ≤ a) : a + b - 1 = (a - 1) + b := by
  rw [Nat.add_comm a b, Nat.add_sub_assoc ha, Nat.add_comm]
private theorem nat_mul_add_lt_mul {a b c d : Nat} (ha : a < c) (hb : b < d) :
    a + c * b < c * d := by
  have h1 := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hb); rw [Nat.mul_succ] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (c * b)) (Nat.add_comm c (c * b) ▸ h1)
private theorem nat_add_mul_lt_mul {a b c d : Nat} (ha : a < c) (hb : b < d) :
    b * c + a < d * c := by
  rw [Nat.mul_comm b c, Nat.mul_comm d c, Nat.add_comm]; exact nat_mul_add_lt_mul ha hb
private theorem int_add_sub_cancel_left (k e : Int) : k + (e - k) = e := by
  rw [Int.add_comm, Int.sub_add_cancel]
private theorem int_natAbs_of_neg {z : Int} (h : z < 0) : (z.natAbs : Int) = -z := by
  have h1 : 0 ≤ -z := Int.le_of_lt (Int.neg_pos.mpr h)
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg h1]
private theorem int_natAbs_of_not_lt {z : Int} (h : ¬ z < 0) : (z.natAbs : Int) = z :=
  Int.natAbs_of_nonneg (Int.not_lt.mp h)
private theorem int_lt_of_not_pos {z : Int} (hne : z ≠ 0) (hn : ¬ 0 < z) : z < 0 :=
  Decidable.byContradiction fun hlt =>
    hne (Int.le_antisymm (Int.not_lt.mp hn) (Int.not_lt.mp hlt))
private theorem int_pos_of_not_neg {z : Int} (hne : z ≠ 0) (hn : ¬ z < 0) : 0 < z :=
  Decidable.byContradiction fun hlt =>
    hne (Int.le_antisymm (Int.not_lt.mp hlt) (Int.not_lt.mp hn))
private theorem rat_not_lt_of_le {a b : Rat} (h : b ≤ a) : ¬ a < b := Rat.not_lt.mpr h
private theorem rat_not_lt_of_lt {a b : Rat} (h : a < b) : ¬ b < a :=
  Rat.not_lt.mpr (Rat.le_of_lt h)
private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Decidable.byContradiction fun h => Rat.not_lt.mpr (Rat.le_trans h2 (Rat.not_lt.mp h)) h1
private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Decidable.byContradiction fun h => Rat.not_lt.mpr (Rat.le_trans (Rat.not_lt.mp h) h1) h2
private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1)
    (by rw [Rat.add_comm b c, Rat.add_comm b d]; exact Rat.add_le_add_right.mpr h2)
private theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Rat.add_le_add_right (c := -a - b).mpr h
  have l : a + (-a - b) = -b := by
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  have r : b + (-a - b) = -a := by
    rw [Rat.sub_eq_add_neg, Rat.add_comm (-a) (-b), ← Rat.add_assoc, Rat.add_neg_cancel,
      Rat.zero_add]
  rwa [l, r] at h1
private theorem rat_neg_lt_neg {a b : Rat} (h : a < b) : -b < -a :=
  Decidable.byContradiction fun hn => Rat.not_le.mpr h (by
    have := rat_neg_le_neg (Rat.not_lt.mp hn); rwa [Rat.neg_neg, Rat.neg_neg] at this)
private theorem rat_nonpos_of_neg_nonneg {a : Rat} (h : 0 ≤ -a) : a ≤ 0 := by
  have := rat_neg_le_neg h; rwa [Rat.neg_neg, Rat.neg_zero] at this
private theorem rat_neg_of_neg_pos {a : Rat} (h : 0 < -a) : a < 0 := by
  have := rat_neg_lt_neg h; rwa [Rat.neg_neg, Rat.neg_zero] at this
private theorem rat_neg_pos_of_neg {a : Rat} (h : a < 0) : 0 < -a := by
  have := rat_neg_lt_neg h; rwa [Rat.neg_zero] at this
private theorem rat_neg_nonneg_of_nonpos {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have := rat_neg_le_neg h; rwa [Rat.neg_zero] at this
private theorem rat_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le_add h1 (rat_neg_le_neg h2)
private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  simpa only [Rat.zero_add] using rat_add_le_add ha hb
private theorem rat_abs_le_iff {q r : Rat} (h : q.abs ≤ r) : -r ≤ q ∧ q ≤ r := by
  by_cases hq : 0 ≤ q
  · rw [Rat.abs_of_nonneg hq] at h
    have hnr : -r ≤ 0 := rat_nonpos_of_neg_nonneg (by rw [Rat.neg_neg]; exact Rat.le_trans hq h)
    exact ⟨Rat.le_trans hnr hq, h⟩
  · have hlt := Rat.not_le.mp hq; rw [Rat.abs_of_nonpos (Rat.le_of_lt hlt)] at h
    have hr := rat_neg_le_neg h; rw [Rat.neg_neg] at hr
    exact ⟨hr, Rat.le_trans (Rat.le_of_lt hlt)
      (Rat.le_trans (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hlt)) h)⟩
private theorem rat_abs_lt_iff {q r : Rat} (h : q.abs < r) : -r < q ∧ q < r := by
  by_cases hq : 0 ≤ q
  · rw [Rat.abs_of_nonneg hq] at h; have hrpos := rat_lt_of_le_of_lt hq h
    exact ⟨rat_lt_of_lt_of_le (rat_neg_of_neg_pos (by rw [Rat.neg_neg]; exact hrpos)) hq, h⟩
  · have hlt := Rat.not_le.mp hq; rw [Rat.abs_of_nonpos (Rat.le_of_lt hlt)] at h
    have hr := rat_neg_lt_neg h; rw [Rat.neg_neg] at hr
    exact ⟨hr, rat_lt_of_le_of_lt (Rat.le_of_lt hlt)
      (rat_lt_of_le_of_lt (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hlt)) h)⟩
private theorem creal_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  obtain ⟨hbc, hncb⟩ := (CReal.lt_iff b c).mp h2
  exact (CReal.lt_iff a c).mpr ⟨CReal.le_trans h1 hbc, fun hca => hncb (CReal.le_trans hca h1)⟩
private theorem creal_not_lt_of_le {a b : CReal} (h : b ≤ a) : ¬ a < b := fun hlt =>
  ((CReal.lt_iff a b).mp hlt).2 h
private theorem bv64_shr_64_sub_mod (k : Nat) (hk1 : 1 ≤ k) (_hk64 : k < 64) :
    (64 - k) % 64 = 64 - k := Nat.mod_eq_of_lt (Nat.sub_lt (d_true rfl) hk1)
private theorem bv64_shl_mod_toNat (w : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    (w <<< k).toNat = (w.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hpow64 : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have hlt64 : (w.toNat % 2 ^ (64 - k)) * 2 ^ k < 2 ^ 64 := by
    rw [← hpow64]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  conv => lhs; arg 1; arg 1; rw [(Nat.div_add_mod w.toNat (2 ^ (64 - k))).symm]
  rw [Nat.add_mul, Nat.mul_comm (2 ^ (64 - k)), Nat.mul_assoc, hpow64,
    Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt64]
private theorem exists_nz_iff_limbsVal_take_ne_zero {src : List (BitVec 64)} {k : Nat}
    (hk : k ≤ src.length) :
    (∃ i < k, src[i]! ≠ 0#64) ↔ limbsVal (src.take k) ≠ 0 := by
  constructor
  · rintro ⟨i, hi, hne⟩ h0
    have hltT : i < (src.take k).length := by rw [List.length_take_of_le hk]; exact hi
    have hmem : src[i]'(Nat.lt_of_lt_of_le hi hk) ∈ src.take k :=
      (List.getElem_take (xs := src) (i := i) (j := k) (h := hltT)) ▸ List.getElem_mem hltT
    exact hne (by
      rw [getElem!_pos src i (Nat.lt_of_lt_of_le hi hk)]; exact limbsVal_zero_iff.mp h0 _ hmem)
  · intro hne; apply Classical.byContradiction; intro hno
    apply hne; apply limbsVal_zero_iff.mpr; intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hilt : i < k := by rwa [List.length_take_of_le hk] at hi
    have heq : src[i]! = 0#64 := Classical.byContradiction fun hn => hno ⟨i, hilt, hn⟩
    simpa [List.getElem_take, getElem!_pos src i (Nat.lt_of_lt_of_le hilt hk)] using heq
private theorem nat_34_add_sub64 {bl : Nat} (h : 64 < bl) : 34 + (bl - 64) = bl - 30 := by
  rw [← Nat.add_sub_assoc (Nat.le_of_lt h), Nat.add_comm 34 bl, show 64 = 34 + 30 from rfl,
    ← Nat.sub_sub, Nat.add_sub_cancel]
private theorem int_sub_64_sub {e : Int} {bl : Nat} (h : bl ≤ 64) :
    e - ((64 - bl : Nat) : Int) = e + (bl : Int) - 64 := by
  rw [Int.ofNat_sub h, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-(64 : Nat) : Int)]; rfl
private theorem int_sub30_sub34 (x : Int) : x - 30 - ((34 : Nat) : Int) = x - 64 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]; rfl
private theorem int_add_bl_sub30_cancel (e : Int) {bl : Nat} (h : 64 < bl) :
    e + (bl : Int) - 30 - ((bl - 30 : Nat) : Int) = e := by
  rw [Int.ofNat_sub (Nat.le_trans (d_true rfl) (Nat.le_of_lt h)),
    show ((30 : Nat) : Int) = 30 from rfl, Int.add_sub_assoc, Int.add_sub_cancel]

public section

/-! ## 1. `natBitLen`, `limbsVal`, & `biLimbs` Exact Identities -/

theorem natBitLen_zero : natBitLen 0 = 0 := by unfold natBitLen; simp
theorem natBitLen_succ_eq (n : Nat) : natBitLen (n + 1) = 1 + natBitLen ((n + 1) / 2) := by
  conv => lhs; unfold natBitLen
  simp

theorem natBitLen_eq_log2_succ : ∀ {n : Nat}, n ≠ 0 → natBitLen n = Nat.log2 n + 1 := by
  intro n
  refine Nat.strongRecOn n fun k ih hk => ?_
  by_cases h1 : k < 2
  · have hk1 : k = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.pos_of_ne_zero hk)
    subst hk1; unfold natBitLen; simp [natBitLen_zero]
  · have hk2 : 2 ≤ k := Nat.not_lt.mp h1
    have hdiv_pos : k / 2 ≠ 0 := Nat.ne_of_gt (Nat.div_pos hk2 (d_true rfl))
    have hdiv_lt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (d_true rfl)
    have hbl : natBitLen k = 1 + natBitLen (k / 2) := by
      conv => lhs; unfold natBitLen
      simp [hk]
    have hlog : Nat.log2 k = Nat.log2 (k / 2) + 1 := by
      have hlo1 : 2 ^ Nat.log2 (k / 2) ≤ k / 2 := Nat.log2_self_le hdiv_pos
      have hhi1 : k / 2 < 2 ^ (Nat.log2 (k / 2) + 1) := Nat.lt_log2_self
      have hdm := Nat.div_add_mod k 2; have hm2 : k % 2 < 2 := Nat.mod_lt k (d_true rfl)
      have hlo2 : 2 ^ (Nat.log2 (k / 2) + 1) ≤ k := by
        rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.le_trans (Nat.mul_le_mul_left 2 hlo1)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdm))
      have hhi2 : k < 2 ^ (Nat.log2 (k / 2) + 2) := by
        rw [Nat.pow_succ 2 (Nat.log2 (k / 2) + 1), Nat.mul_comm]
        have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hhi1); rw [Nat.mul_succ] at h1
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq hdm.symm)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm2 _) h1)
      exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hk).mpr hhi2))
        ((Nat.le_log2 hk).mpr hlo2)
    rw [hbl, ih (k / 2) hdiv_lt hdiv_pos, hlog, Nat.add_comm 1]

theorem natBitLen_pos {n : Nat} (hn : 0 < n) : 1 ≤ natBitLen n := by
  rw [natBitLen_eq_log2_succ (Nat.ne_of_gt hn)]; exact Nat.succ_le_succ (Nat.zero_le _)
theorem natBitLen_bounds {n : Nat} (hn : n ≠ 0) :
    2 ^ (natBitLen n - 1) ≤ n ∧ n < 2 ^ natBitLen n := by
  rw [natBitLen_eq_log2_succ hn, Nat.add_sub_cancel]; exact ⟨Nat.log2_self_le hn, Nat.lt_log2_self⟩
theorem natBitLen_lt_pow (n : Nat) : n < 2 ^ natBitLen n := by
  by_cases hn : n = 0
  · subst hn; simp [natBitLen_zero]
  · exact (natBitLen_bounds hn).2
theorem natBitLen_le_iff {n k : Nat} : natBitLen n ≤ k ↔ n < 2 ^ k := by
  by_cases hn : n = 0
  · subst hn; simp [natBitLen_zero, Nat.two_pow_pos]
  · rw [natBitLen_eq_log2_succ hn, Nat.succ_le_iff]; exact Nat.log2_lt hn
theorem natBitLen_eq_of_bounds {n k : Nat} (hk : 1 ≤ k)
    (hlo : 2 ^ (k - 1) ≤ n) (hhi : n < 2 ^ k) : natBitLen n = k := by
  have _ := hk
  exact Nat.le_antisymm (natBitLen_le_iff.mpr hhi) (Decidable.byContradiction fun hlt =>
    Nat.not_lt.mpr hlo (natBitLen_le_iff.mp (Nat.le_sub_one_of_lt (Nat.not_le.mp hlt))))
theorem natBitLen_mono {a b : Nat} (h : a ≤ b) : natBitLen a ≤ natBitLen b :=
  natBitLen_le_iff.mpr (Nat.lt_of_le_of_lt h (natBitLen_lt_pow b))
theorem natBitLen_mul_two_pow {n : Nat} (hn : n ≠ 0) (k : Nat) :
    natBitLen (n * 2 ^ k) = natBitLen n + k := by
  obtain ⟨hlo, hhi⟩ := natBitLen_bounds hn; have hpos := natBitLen_pos (Nat.pos_of_ne_zero hn)
  apply natBitLen_eq_of_bounds (Nat.le_add_right_of_le hpos)
  · rw [nat_sub_add_assoc_1 hpos, Nat.pow_add]; exact Nat.mul_le_mul_right (2 ^ k) hlo
  · rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos k)
theorem natBitLen_bv64_eq_sub_clz {x : BitVec 64} (hx : x ≠ 0#64) :
    natBitLen x.toNat = 64 - x.clz.toNat := by
  obtain ⟨h1, _, hlo, hhi, _⟩ := bv64_clz_bits_bounds hx; exact natBitLen_eq_of_bounds h1 hlo hhi

private theorem limbLenNat_lt_pow {n : Nat} : n < 2 ^ (64 * limbLenNat n) := by
  by_cases h0 : n = 0
  · subst h0; simp [limbLenNat]
  · unfold limbLenNat; simp only [h0, ↓reduceIte]; have hdm := Nat.div_add_mod (Nat.log2 n) 64
    have hm := Nat.mod_lt (Nat.log2 n) (d_true (p := 0 < 64) rfl)
    have hle : Nat.log2 n + 1 ≤ 64 * (Nat.log2 n / 64 + 1) :=
      calc Nat.log2 n + 1 = (64 * (Nat.log2 n / 64) + Nat.log2 n % 64) + 1 := by rw [hdm]
        _ = 64 * (Nat.log2 n / 64) + (Nat.log2 n % 64 + 1) := Nat.add_assoc _ _ _
        _ ≤ 64 * (Nat.log2 n / 64) + 64 := Nat.add_le_add_left (Nat.succ_le_of_lt hm) _
        _ = 64 * (Nat.log2 n / 64 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (d_true rfl) hle)

theorem natBitLen_le_64_mul_biLimbs (z : Int) : natBitLen z.natAbs ≤ 64 * biLimbs z :=
  natBitLen_le_iff.mpr limbLenNat_lt_pow

theorem natBitLen_gt_64_mul_biLimbs_pred {z : Int} (hz : z ≠ 0) :
    64 * (biLimbs z - 1) < natBitLen z.natAbs := by
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz; rw [natBitLen_eq_log2_succ hne]
  unfold biLimbs limbLenNat; simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  exact Nat.lt_succ_of_le (Nat.mul_div_le (Nat.log2 z.natAbs) 64)

theorem biLimbs_le_of_natBitLen {z : Int} {p : Nat} (h : natBitLen z.natAbs ≤ p) :
    biLimbs z ≤ (p + 63) / 64 := by
  unfold biLimbs
  apply limbLenNat_le_of_lt_pow
  have h1 : z.natAbs < 2 ^ p := natBitLen_le_iff.mp h
  have h2 : p ≤ 64 * ((p + 63) / 64) := by
    have hdm := Nat.div_add_mod (p + 63) 64
    have hm : (p + 63) % 64 ≤ 63 := Nat.le_of_lt_succ (Nat.mod_lt _ (d_true rfl))
    exact Nat.le_of_add_le_add_right (Nat.le_trans (Nat.le_of_eq hdm.symm)
      (Nat.add_le_add_left hm _) : p + 63 ≤ 64 * ((p + 63) / 64) + 63)
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (d_true rfl) h2)

theorem biLimbs_mul_two_pow_le (z : Int) (k : Nat) :
    biLimbs (z * ((2 ^ k : Nat) : Int)) ≤ arfShlLimbs (biLimbs z) k := by
  unfold biLimbs arfShlLimbs
  apply limbLenNat_le_of_lt_pow
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h2 : z.natAbs * 2 ^ k < 2 ^ (64 * limbLenNat z.natAbs + k) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right limbLenNat_lt_pow (Nat.two_pow_pos k)
  have h3 : 64 * limbLenNat z.natAbs + k ≤
      64 * (limbLenNat z.natAbs + k / 64 + if k % 64 ≠ 0 then 1 else 0) := by
    have hdm := Nat.div_add_mod k 64
    by_cases hr : k % 64 = 0
    · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero, Nat.mul_add]
      rw [hr, Nat.add_zero] at hdm; rw [hdm]; exact Nat.le_refl _
    · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hdm.symm)
          (Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt k (d_true rfl))) _)) _
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (d_true rfl) h3)

theorem biLimbs_of_shr_rnd_le {z q : Int} {sh : Nat} (hz : z ≠ 0) (hsh : 1 ≤ sh)
    (hq : q.natAbs ≤ z.natAbs / 2 ^ sh + 1) : biLimbs q ≤ biLimbs z := by
  unfold biLimbs
  apply limbLenNat_le_of_lt_pow
  have hna : 1 ≤ limbLenNat z.natAbs := by
    unfold limbLenNat; simp [Int.natAbs_ne_zero.mpr hz]
  have hzlt : z.natAbs < 2 ^ (64 * limbLenNat z.natAbs) := limbLenNat_lt_pow
  have h2le : 2 ≤ 2 ^ sh := by simpa using Nat.pow_le_pow_right (d_true (p := 1 ≤ 2) rfl) hsh
  have hdiv : z.natAbs / 2 ^ sh ≤ z.natAbs / 2 := Nat.div_le_div_left h2le (d_true rfl)
  have h64pos : 1 ≤ 64 * limbLenNat z.natAbs :=
    Nat.le_trans (d_true rfl) (Nat.mul_le_mul_left 64 hna)
  have hpow2 : 2 ^ (64 * limbLenNat z.natAbs) = 2 * 2 ^ (64 * limbLenNat z.natAbs - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel h64pos]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hhalfLt : z.natAbs / 2 < 2 ^ (64 * limbLenNat z.natAbs - 1) := by
    rw [Nat.div_lt_iff_lt_mul (d_true rfl), Nat.mul_comm, ← hpow2]; exact hzlt
  have hge2 : 2 ≤ 2 ^ (64 * limbLenNat z.natAbs - 1) := by
    have h1 : 1 ≤ 64 * limbLenNat z.natAbs - 1 :=
      Nat.le_sub_of_add_le (Nat.le_trans (d_true rfl) (Nat.mul_le_mul_left 64 hna))
    simpa using Nat.pow_le_pow_right (d_true (p := 1 ≤ 2) rfl) h1
  have hsum : z.natAbs / 2 ^ sh + 1 < 2 * 2 ^ (64 * limbLenNat z.natAbs - 1) := by
    rw [Nat.two_mul]; exact Nat.add_lt_add_of_le_of_lt (Nat.le_trans hdiv (Nat.le_of_lt hhalfLt))
      (Nat.lt_of_lt_of_le (d_true rfl) hge2)
  exact hpow2 ▸ Nat.lt_of_le_of_lt hq hsum

theorem natBitLen_limbsVal_eq {xs : List (BitVec 64)} {n : Nat}
    (hn : 1 ≤ n) (hlen : xs.length = n)
    (htop : xs[n - 1]'(by exact hlen.symm ▸ Nat.sub_lt hn Nat.zero_lt_one) ≠ 0#64) :
    natBitLen (limbsVal xs) =
      (n - 1) * 64 +
        (64 - (xs[n - 1]'(by exact hlen.symm ▸ Nat.sub_lt hn Nat.zero_lt_one)).clz.toNat) := by
  have hlt1 : n - 1 < xs.length := hlen.symm ▸ Nat.sub_lt hn Nat.zero_lt_one
  have hsplit : xs = xs.take (n - 1) ++ [xs[n - 1]'hlt1] := by
    have h1 := list_take_succ_append (xs := xs) (i := n - 1) hlt1
    have htk : xs.take (n - 1 + 1) = xs := by rw [Nat.sub_add_cancel hn, ← hlen, List.take_length]
    rwa [htk] at h1
  have hval : limbsVal xs = limbsVal (xs.take (n - 1)) +
      2 ^ (64 * (n - 1)) * (xs[n - 1]'hlt1).toNat := by
    conv => lhs; rw [hsplit]
    rw [limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hlt1)]
  have hlow : limbsVal (xs.take (n - 1)) < 2 ^ (64 * (n - 1)) := limbsVal_take_lt_pow xs (n - 1)
  obtain ⟨hb1, _, hlo, hhi, _⟩ := bv64_clz_bits_bounds htop
  let bt := 64 - (xs[n - 1]'hlt1).clz.toNat
  apply natBitLen_eq_of_bounds (Nat.le_add_left_of_le hb1)
  · rw [Nat.add_sub_assoc hb1, Nat.mul_comm (n - 1) 64, Nat.pow_add, hval]
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left (2 ^ (64 * (n - 1))) hlo)
  · rw [Nat.mul_comm (n - 1) 64, Nat.pow_add, hval]; exact nat_mul_add_lt_mul hlow hhi

/-! ## 2. Bit-Level Helpers for `arf_bi_top64`, `arf_bi_shl`, & `arf_bi_shr_rnd` -/

theorem bv64_shl_clz_bounds {w : BitVec 64} (hw : w ≠ 0#64) :
    2 ^ 63 ≤ (w <<< (w.clz.toNat % 64)).toNat ∧
    (w <<< (w.clz.toNat % 64)).toNat = w.toNat * 2 ^ (64 - natBitLen w.toNat) := by
  obtain ⟨h1, _, hlo, hhi, _⟩ := bv64_clz_bits_bounds hw
  have hbl : natBitLen w.toNat = 64 - w.clz.toNat := natBitLen_bv64_eq_sub_clz hw
  have hclzLt : w.clz.toNat < 64 := Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  have hclzLe : w.clz.toNat ≤ 64 := Nat.le_of_lt hclzLt
  have hfit : w.toNat * 2 ^ w.clz.toNat < 2 ^ 64 := by
    have hm := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos w.clz.toNat)
    rwa [← Nat.pow_add, Nat.sub_add_cancel hclzLe] at hm
  have heq : (w <<< (w.clz.toNat % 64)).toNat = w.toNat * 2 ^ w.clz.toNat := by
    rw [Nat.mod_eq_of_lt hclzLt]; exact bv64_shl_toNat_eq hfit
  have hge : 2 ^ 63 ≤ w.toNat * 2 ^ w.clz.toNat := by
    have hm := Nat.mul_le_mul_right (2 ^ w.clz.toNat) hlo
    have h63 : 64 - w.clz.toNat - 1 + w.clz.toNat = 63 := by
      rw [Nat.sub_right_comm, show 64 - 1 = 63 from rfl,
        Nat.sub_add_cancel (Nat.le_of_lt_succ hclzLt)]
    rwa [← Nat.pow_add, h63] at hm
  rw [heq, hbl, Nat.sub_sub_self hclzLe]; exact ⟨hge, rfl⟩

theorem top64_multi_lz0 {xs : List (BitVec 64)} {n : Nat}
    (hn : 2 ≤ n) (hlen : xs.length = n)
    (htop : xs[n - 1]'(by
      exact hlen.symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
        Nat.zero_lt_one) ≠ 0#64)
    (hlz0 : (xs[n - 1]'(by
      exact hlen.symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
        Nat.zero_lt_one)).clz = 0#64) :
    let w_top := xs[n - 1]'(by
      exact hlen.symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn) Nat.zero_lt_one)
    let v := limbsVal xs; let bl := natBitLen v
    64 < bl ∧ 2 ^ 63 ≤ w_top.toNat ∧
    w_top.toNat = v / 2 ^ (bl - 64) ∧
    (v % 2 ^ (bl - 64) = 0 ↔
      ∀ i (hi : i < n - 1),
        xs[i]'(by exact hlen.symm ▸ Nat.lt_of_lt_of_le hi (Nat.sub_le n 1)) = 0#64) := by
  dsimp only; have hn1 : 1 ≤ n := Nat.le_trans (d_true rfl) hn
  have hlt1 : n - 1 < xs.length := hlen.symm ▸ Nat.sub_lt hn1 Nat.zero_lt_one
  have hbl : natBitLen (limbsVal xs) = (n - 1) * 64 + 64 := by
    rw [natBitLen_limbsVal_eq hn1 hlen htop, hlz0]; simp
  have hsplit : xs = xs.take (n - 1) ++ [xs[n - 1]'hlt1] := by
    have h1 := list_take_succ_append (xs := xs) (i := n - 1) hlt1
    have htk : xs.take (n - 1 + 1) = xs := by rw [Nat.sub_add_cancel hn1, ← hlen, List.take_length]
    rwa [htk] at h1
  have hval : limbsVal xs = limbsVal (xs.take (n - 1)) +
      2 ^ (64 * (n - 1)) * (xs[n - 1]'hlt1).toNat := by
    conv => lhs; rw [hsplit]
    rw [limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hlt1)]
  have hlow : limbsVal (xs.take (n - 1)) < 2 ^ (64 * (n - 1)) := limbsVal_take_lt_pow xs (n - 1)
  have hsub : natBitLen (limbsVal xs) - 64 = 64 * (n - 1) := by
    rw [hbl, Nat.add_sub_cancel, Nat.mul_comm]
  obtain ⟨_, _, hlo, _, _⟩ := bv64_clz_bits_bounds htop; rw [hlz0] at hlo
  have htop63 : 2 ^ 63 ≤ (xs[n - 1]'hlt1).toNat := by simpa using hlo
  have hdiv : limbsVal xs / 2 ^ (64 * (n - 1)) = (xs[n - 1]'hlt1).toNat := by
    rw [hval, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hmod : limbsVal xs % 2 ^ (64 * (n - 1)) = limbsVal (xs.take (n - 1)) := by
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  have h64lt : 64 < natBitLen (limbsVal xs) := by
    rw [hbl]; exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.sub_pos_of_lt hn) (d_true rfl))
  refine ⟨h64lt, htop63, by rw [hsub, hdiv], ?_⟩
  rw [hsub, hmod, limbsVal_zero_iff]; constructor
  · intro hall i hi
    have hltT : i < (xs.take (n - 1)).length := by
      rw [List.length_take_of_le (Nat.le_of_lt hlt1)]; exact hi
    have : (xs.take (n - 1))[i]'hltT = xs[i]'(hlen.symm ▸ Nat.lt_of_lt_of_le hi (Nat.sub_le n 1)) :=
      List.getElem_take
    exact this ▸ hall _ (List.getElem_mem hltT)
  · intro hall y hy; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hilt : i < n - 1 := by rwa [List.length_take_of_le (Nat.le_of_lt hlt1)] at hi
    simpa [List.getElem_take] using hall i hilt

theorem top64_multi_lz_pos {xs : List (BitVec 64)} {n : Nat}
    (hn : 2 ≤ n) (hlen : xs.length = n)
    (htop : xs[n - 1]'(by
      exact hlen.symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
        Nat.zero_lt_one) ≠ 0#64)
    (hlzPos : (xs[n - 1]'(by
      exact hlen.symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
        Nat.zero_lt_one)).clz ≠ 0#64) :
    let w_top := xs[n - 1]'(by
      exact hlen.symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn) Nat.zero_lt_one)
    let w_prev := xs[n - 2]'(by
      exact hlen.symm ▸
        Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn) (Nat.zero_lt_succ 1))
    let lz := w_top.clz
    let top := (w_top <<< (lz.toNat % 64)) ||| (w_prev >>> ((64#64 - lz).toNat % 64))
    let v := limbsVal xs; let bl := natBitLen v
    64 < bl ∧ 2 ^ 63 ≤ top.toNat ∧
    top.toNat = v / 2 ^ (bl - 64) ∧
    (v % 2 ^ (bl - 64) = 0 ↔
      ((w_prev <<< (lz.toNat % 64)) = 0#64 ∧
        ∀ i (hi : i < n - 2),
          xs[i]'(by exact hlen.symm ▸ Nat.lt_of_lt_of_le hi (Nat.sub_le n 2)) = 0#64)) := by
  dsimp only; have hn1 : 1 ≤ n := Nat.le_trans (d_true rfl) hn
  have hlt1 : n - 1 < xs.length := hlen.symm ▸ Nat.sub_lt hn1 Nat.zero_lt_one
  have hlt2 : n - 2 < xs.length :=
    hlen.symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le (d_true rfl) hn) (d_true rfl)
  let w_top := xs[n - 1]'hlt1; let w_prev := xs[n - 2]'hlt2
  let lz := w_top.clz; obtain ⟨hb1, _, hlo, hhi, hsub64⟩ := bv64_clz_bits_bounds htop
  have hlz0 : 0 < lz.toNat := bv64_ne_zero_toNat_pos hlzPos
  have hlzLt : lz.toNat < 64 := Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb1)
  have hlzLe : lz.toNat ≤ 64 := Nat.le_of_lt hlzLt
  have hrshEq : (64#64 - lz).toNat = 64 - lz.toNat := hsub64
  have hrshLt : (64#64 - lz).toNat < 64 := hrshEq ▸ Nat.sub_lt (d_true rfl) hlz0
  have hbl : natBitLen (limbsVal xs) = (n - 1) * 64 + (64 - lz.toNat) :=
    natBitLen_limbsVal_eq hn1 hlen htop
  have hn1Eq : n - 1 = (n - 2) + 1 := by
    rw [show 2 = 1 + 1 from rfl, ← Nat.sub_sub, Nat.sub_add_cancel (Nat.le_sub_of_add_le hn)]
  have hbl64 : 64 < natBitLen (limbsVal xs) := by
    rw [hbl, hn1Eq, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hlzLt))
      (Nat.le_add_left _ _)
  have hshEq : natBitLen (limbsVal xs) - 64 = 64 * (n - 2) + (64 - lz.toNat) := by
    rw [hbl, hn1Eq, Nat.add_mul, Nat.one_mul, Nat.add_right_comm, Nat.add_sub_cancel, Nat.mul_comm]
  have hsplit : xs = (xs.take (n - 2) ++ [w_prev]) ++ [w_top] := by
    have h1 := list_take_succ_append (xs := xs) (i := n - 1) hlt1
    have htk : xs.take (n - 1 + 1) = xs := by rw [Nat.sub_add_cancel hn1, ← hlen, List.take_length]
    rw [htk] at h1; have h2 := list_take_succ_append (xs := xs) (i := n - 2) hlt2
    rw [← hn1Eq] at h2; rwa [h2] at h1
  have hval : limbsVal xs = limbsVal (xs.take (n - 2)) +
      2 ^ (64 * (n - 2)) * w_prev.toNat + 2 ^ (64 * (n - 1)) * w_top.toNat := by
    conv => lhs; rw [hsplit]
    rw [limbsVal_snoc, limbsVal_snoc, List.length_append, List.length_singleton,
      List.length_take_of_le (Nat.le_of_lt hlt2), ← hn1Eq]
  have hlow : limbsVal (xs.take (n - 2)) < 2 ^ (64 * (n - 2)) := limbsVal_take_lt_pow xs (n - 2)
  have htopShl : (w_top <<< (lz.toNat % 64)).toNat = w_top.toNat * 2 ^ lz.toNat := by
    rw [Nat.mod_eq_of_lt hlzLt]; apply bv64_shl_toNat_eq
    have hm := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos lz.toNat)
    rwa [← Nat.pow_add, Nat.sub_add_cancel hlzLe] at hm
  have hprevShr : (w_prev >>> ((64#64 - lz).toNat % 64)).toNat =
      w_prev.toNat / 2 ^ (64 - lz.toNat) := by
    rw [Nat.mod_eq_of_lt hrshLt, hrshEq]; exact bv64_shr_toNat_eq w_prev _
  have hprevHiLt : w_prev.toNat / 2 ^ (64 - lz.toNat) < 2 ^ lz.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm,
      Nat.sub_add_cancel hlzLe]
    exact w_prev.isLt
  have htopOr : ((w_top <<< (lz.toNat % 64)) ||| (w_prev >>> ((64#64 - lz).toNat % 64))).toNat =
      w_top.toNat * 2 ^ lz.toNat + w_prev.toNat / 2 ^ (64 - lz.toNat) := by
    rw [BitVec.toNat_or, htopShl, hprevShr,
      show w_top.toNat * 2 ^ lz.toNat = w_top.toNat <<< lz.toNat by rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt hprevHiLt, Nat.shiftLeft_eq]
  have htop63 : 2 ^ 63 ≤ ((w_top <<< (lz.toNat % 64)) |||
      (w_prev >>> ((64#64 - lz).toNat % 64))).toNat := by
    rw [htopOr]; have hm := Nat.mul_le_mul_right (2 ^ lz.toNat) hlo
    have h63 : 64 - lz.toNat - 1 + lz.toNat = 63 := by
      rw [Nat.sub_right_comm, show 64 - 1 = 63 from rfl,
        Nat.sub_add_cancel (Nat.le_of_lt_succ hlzLt)]
    have hpow63 : 2 ^ (64 - lz.toNat - 1) * 2 ^ lz.toNat = 2 ^ 63 := by rw [← Nat.pow_add, h63]
    dsimp only [lz, w_top] at hm hpow63 ⊢; rw [hpow63] at hm; exact Nat.le_add_right_of_le hm
  let q := w_top.toNat * 2 ^ lz.toNat + w_prev.toNat / 2 ^ (64 - lz.toNat)
  let r := limbsVal (xs.take (n - 2)) +
      2 ^ (64 * (n - 2)) * (w_prev.toNat % 2 ^ (64 - lz.toNat))
  have hdecomp : limbsVal xs = r + 2 ^ (64 * (n - 2) + (64 - lz.toNat)) * q := by
    have hdivmod := (Nat.div_add_mod w_prev.toNat (2 ^ (64 - lz.toNat))).symm
    have hpow1 : 2 ^ (64 * (n - 1)) =
        2 ^ (64 * (n - 2) + (64 - lz.toNat)) * 2 ^ lz.toNat := by
      rw [← Nat.pow_add, Nat.add_assoc, Nat.sub_add_cancel hlzLe, hn1Eq, Nat.mul_add, Nat.mul_one]
    have hpow2 : 2 ^ (64 * (n - 2) + (64 - lz.toNat)) =
        2 ^ (64 * (n - 2)) * 2 ^ (64 - lz.toNat) := Nat.pow_add ..
    dsimp only [q, r]; rw [hval, hpow1]
    conv => lhs; arg 1; arg 2; arg 2; rw [hdivmod]
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← hpow2,
      Nat.mul_assoc (2 ^ (64 * (n - 2) + (64 - lz.toNat))) (2 ^ lz.toNat),
      Nat.mul_comm (2 ^ lz.toNat) w_top.toNat]
    ac_rfl
  have hrLt : r < 2 ^ (64 * (n - 2) + (64 - lz.toNat)) := by
    dsimp only [r]; rw [Nat.pow_add]
    exact nat_mul_add_lt_mul hlow (Nat.mod_lt w_prev.toNat (Nat.two_pow_pos (64 - lz.toNat)))
  have hdiv : limbsVal xs / 2 ^ (64 * (n - 2) + (64 - lz.toNat)) = q := by
    rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrLt, Nat.zero_add]
  have hmod : limbsVal xs % 2 ^ (64 * (n - 2) + (64 - lz.toNat)) = r := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrLt]
  have hprevShlZero : (w_prev <<< (lz.toNat % 64) = 0#64) ↔
      w_prev.toNat % 2 ^ (64 - lz.toNat) = 0 := by
    rw [Nat.mod_eq_of_lt hlzLt]; have hto := bv64_shl_mod_toNat w_prev hlzLe
    exact ⟨fun h0 => (Nat.mul_eq_zero.mp (hto ▸ congrArg BitVec.toNat h0)).resolve_right
        (Nat.ne_of_gt (Nat.two_pow_pos _)),
      fun h0 => BitVec.eq_of_toNat_eq (by rw [hto, h0, Nat.zero_mul]; rfl)⟩
  refine ⟨hbl64, htop63, by rw [hshEq, hdiv, htopOr], ?_⟩
  rw [hshEq, hmod, hprevShlZero]
  have hr0 : r = 0 ↔ w_prev.toNat % 2 ^ (64 - lz.toNat) = 0 ∧ limbsVal (xs.take (n - 2)) = 0 := by
    dsimp only [r]; constructor
    · intro h0; obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h0
      exact ⟨(Nat.mul_eq_zero.mp h2).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _)), h1⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
  rw [hr0, limbsVal_zero_iff]; constructor
  · rintro ⟨h1, hall⟩
    refine ⟨h1, fun i hi => ?_⟩
    have hltT : i < (xs.take (n - 2)).length := by
      rw [List.length_take_of_le (Nat.le_of_lt hlt2)]; exact hi
    have : (xs.take (n - 2))[i]'hltT = xs[i]'(hlen.symm ▸ Nat.lt_of_lt_of_le hi (Nat.sub_le n 2)) :=
      List.getElem_take
    exact this ▸ hall _ (List.getElem_mem hltT)
  · rintro ⟨h1, hall⟩
    refine ⟨h1, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hilt : i < n - 2 := by rwa [List.length_take_of_le (Nat.le_of_lt hlt2)] at hi
    simpa [List.getElem_take] using hall i hilt

theorem bv64_shl_or_carry {w carry : BitVec 64} {bs : Nat}
    (hbs1 : 1 ≤ bs) (hbs63 : bs < 64) (hc : carry.toNat < 2 ^ bs) :
    ((w <<< (bs % 64)) ||| carry).toNat + 2 ^ 64 * (w >>> ((64 - bs) % 64)).toNat =
      w.toNat * 2 ^ bs + carry.toNat ∧
    (w >>> ((64 - bs) % 64)).toNat < 2 ^ bs := by
  rw [Nat.mod_eq_of_lt hbs63, bv64_shr_64_sub_mod bs hbs1 hbs63, bv64_shr_toNat_eq]
  have hpow64 : 2 ^ (64 - bs) * 2 ^ bs = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hbs63)]
  have hshl := bv64_shl_mod_toNat w (Nat.le_of_lt hbs63)
  have hor : ((w <<< bs) ||| carry).toNat = (w.toNat % 2 ^ (64 - bs)) * 2 ^ bs + carry.toNat := by
    rw [BitVec.toNat_or, hshl, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hc,
      Nat.shiftLeft_eq]
  have hdivLt : w.toNat / 2 ^ (64 - bs) < 2 ^ bs := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hpow64]; exact w.isLt
  refine ⟨?_, hdivLt⟩
  rw [hor]; have hdivm := (Nat.div_add_mod w.toNat (2 ^ (64 - bs))).symm
  conv => rhs; arg 1; arg 1; rw [hdivm]
  rw [Nat.add_mul, Nat.mul_comm (2 ^ (64 - bs)), Nat.mul_assoc, hpow64, Nat.mul_comm _ (2 ^ 64),
    Nat.add_right_comm, Nat.add_comm (2 ^ 64 * _)]

theorem limbsVal_shl_bs0 (src : List (BitVec 64)) (ws : Nat) :
    limbsVal (List.replicate ws 0#64 ++ src) = limbsVal src * 2 ^ (64 * ws) := by
  rw [limbsVal_append, limbsVal_replicate_zero, List.length_replicate, Nat.zero_add, Nat.mul_comm]

theorem bv64_shr_combine_mul {loW hiW : BitVec 64} {bs : Nat}
    (hbs1 : 1 ≤ bs) (hbs63 : bs < 64) :
    (((loW >>> (bs % 64)) ||| (hiW <<< ((64 - bs) % 64))).toNat) * 2 ^ bs +
        loW.toNat % 2 ^ bs =
      loW.toNat + 2 ^ 64 * (hiW.toNat % 2 ^ bs) := by
  rw [Nat.mod_eq_of_lt hbs63, bv64_shr_64_sub_mod bs hbs1 hbs63]
  have hpow64 : 2 ^ (64 - bs) * 2 ^ bs = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hbs63)]
  have hlo : (loW >>> bs).toNat = loW.toNat / 2 ^ bs := bv64_shr_toNat_eq loW bs
  have hloLt : loW.toNat / 2 ^ bs < 2 ^ (64 - bs) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow64]; exact loW.isLt
  have hhi : (hiW <<< (64 - bs)).toNat = (hiW.toNat % 2 ^ bs) * 2 ^ (64 - bs) := by
    have h := bv64_shl_mod_toNat hiW (Nat.sub_le 64 bs)
    rwa [Nat.sub_sub_self (Nat.le_of_lt hbs63)] at h
  have hor : ((loW >>> bs) ||| (hiW <<< (64 - bs))).toNat =
      (hiW.toNat % 2 ^ bs) * 2 ^ (64 - bs) + loW.toNat / 2 ^ bs := by
    rw [BitVec.toNat_or, Nat.or_comm, hhi, hlo, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt hloLt, Nat.shiftLeft_eq]
  rw [hor, Nat.add_mul, Nat.mul_assoc, hpow64, Nat.add_assoc, Nat.mul_comm (loW.toNat / 2 ^ bs),
    Nat.div_add_mod, Nat.add_comm, Nat.mul_comm (hiW.toNat % 2 ^ bs)]

theorem limbsVal_shr_bs0 {src : List (BitVec 64)} {ws na : Nat}
    (hws : ws < na) (hna : na ≤ src.length) :
    limbsVal ((src.drop ws).take (na - ws)) = limbsVal (src.take na) / 2 ^ (64 * ws) := by
  have hsp : src.take na = src.take ws ++ (src.drop ws).take (na - ws) := by
    have h1 := (List.take_append_drop ws (src.take na)).symm
    rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hws), List.drop_take] at h1
  have hval : limbsVal (src.take na) =
      limbsVal (src.take ws) + 2 ^ (64 * ws) * limbsVal ((src.drop ws).take (na - ws)) := by
    conv => lhs; rw [hsp]
    rw [limbsVal_append, List.length_take_of_le (Nat.le_trans (Nat.le_of_lt hws) hna)]
  have hlow : limbsVal (src.take ws) < 2 ^ (64 * ws) := limbsVal_take_lt_pow src ws
  rw [hval, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]

theorem limbsVal_shr_bit_extract {src : List (BitVec 64)} {na shift : Nat}
    (hna : na ≤ src.length) (hsh : 1 ≤ shift) :
    let hw := (shift - 1) / 64; let hb := (shift - 1) % 64; let v := limbsVal (src.take na)
    let halfBit := if hw < na then ((src[hw]! >>> hb) &&& 1#64) else 0#64
    let belowHalf := (∃ i < min hw na, src[i]! ≠ 0#64) ∨
      (hw < na ∧ 0 < hb ∧ (src[hw]! &&& ((1#64 <<< hb) - 1#64)) ≠ 0#64)
    (halfBit ≠ 0#64 ↔ 2 ^ (shift - 1) ≤ v % 2 ^ shift) ∧
    (belowHalf ↔ v % 2 ^ (shift - 1) ≠ 0) := by
  dsimp only; let hw := (shift - 1) / 64
  let hb := (shift - 1) % 64; let v := limbsVal (src.take na)
  have hshEq : shift - 1 = 64 * hw + hb := (Nat.div_add_mod (shift - 1) 64).symm
  have hhbLt : hb < 64 := Nat.mod_lt _ (d_true rfl)
  by_cases hlt : hw < na
  · have hhwLen : hw < src.length := Nat.lt_of_lt_of_le hlt hna
    have hsp : src.take na = src.take hw ++ src[hw] :: (src.drop (hw + 1)).take (na - hw - 1) := by
      have h1 := (List.take_append_drop hw (src.take na)).symm
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt), List.drop_take] at h1
      have h2 : (src.drop hw).take (na - hw) =
          src[hw] :: (src.drop (hw + 1)).take (na - hw - 1) := by
        have hd := List.drop_eq_getElem_cons hhwLen
        have hsub : na - hw = (na - hw - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)).symm
        conv => lhs; rw [hd, hsub, List.take_succ_cons]
      rwa [h2] at h1
    have hvEq : v = limbsVal (src.take hw) +
        2 ^ (64 * hw) * (src[hw].toNat +
          2 ^ 64 * limbsVal ((src.drop (hw + 1)).take (na - hw - 1))) := by
      dsimp only [v]; conv => lhs; rw [hsp]
      rw [limbsVal_append, limbsVal_cons, List.length_take_of_le (Nat.le_of_lt hhwLen)]
    have hlow : limbsVal (src.take hw) < 2 ^ (64 * hw) := limbsVal_take_lt_pow src hw
    let hi := limbsVal ((src.drop (hw + 1)).take (na - hw - 1)); let w := src[hw]
    have hgetBang : src[hw]! = w := getElem!_pos src hw hhwLen
    have hpowS1 : 2 ^ (shift - 1) = 2 ^ (64 * hw) * 2 ^ hb := by rw [hshEq, Nat.pow_add]
    have hpowS : 2 ^ shift = 2 ^ (64 * hw) * 2 ^ (hb + 1) := by
      have hs : shift = 64 * hw + (hb + 1) := by
        rw [← Nat.add_assoc, ← hshEq, Nat.sub_add_cancel hsh]
      rw [hs, Nat.pow_add]
    have hmod_gen : ∀ k : Nat, k ≤ 64 →
        v % (2 ^ (64 * hw) * 2 ^ k) =
          limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ k) := fun k hk => by
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hk; have hdm := (Nat.div_add_mod w.toNat (2 ^ k)).symm
      have hlt_r : limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ k) <
          2 ^ (64 * hw) * 2 ^ k :=
        nat_mul_add_lt_mul hlow (Nat.mod_lt w.toNat (Nat.two_pow_pos k))
      have hrep : v = (limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ k)) +
          (2 ^ (64 * hw) * 2 ^ k) * (w.toNat / 2 ^ k + c * hi) := by
        rw [hvEq, hc]; dsimp only [w, hi]
        conv => lhs; arg 2; arg 2; arg 1; rw [hdm]
        rw [Nat.mul_assoc (2 ^ k) c hi, Nat.add_right_comm, ← Nat.mul_add (2 ^ k), Nat.mul_add,
          ← Nat.mul_assoc (2 ^ (64 * hw)), Nat.add_assoc, Nat.add_comm (2 ^ (64 * hw) * _)]
      rw [hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_r]
    have hmodS1 : v % 2 ^ (shift - 1) =
        limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ hb) :=
      hpowS1 ▸ hmod_gen hb (Nat.le_of_lt hhbLt)
    have hmodS : v % 2 ^ shift =
        limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ (hb + 1)) :=
      hpowS ▸ hmod_gen (hb + 1) (Nat.succ_le_of_lt hhbLt)
    constructor
    · change (if hw < na then (src[hw]! >>> hb) &&& 1#64 else 0#64) ≠ 0#64 ↔
        2 ^ (shift - 1) ≤ v % 2 ^ shift
      simp only [hlt, ↓reduceIte, hgetBang]
      have hbit : ((w >>> hb) &&& 1#64).toNat = (w.toNat / 2 ^ hb) % 2 := by
        rw [BitVec.toNat_and, bv64_shr_toNat_eq, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.and_one_is_mod]
      have hmod2 : (w.toNat / 2 ^ hb) % 2 = 1 ↔ 2 ^ hb ≤ w.toNat % 2 ^ (hb + 1) := by
        let P := 2 ^ hb; have hP : 0 < P := Nat.two_pow_pos hb
        have h2P : 2 ^ (hb + 1) = P * 2 := Nat.pow_succ ..; have hd1 := Nat.div_add_mod w.toNat P
        have hd2 := Nat.div_add_mod (w.toNat / P) 2; have hm1 := Nat.mod_lt w.toNat hP
        have hrep : w.toNat =
            (P * 2) * (w.toNat / P / 2) + (P * ((w.toNat / P) % 2) + w.toNat % P) := by
          have hmul : P * (w.toNat / P) = P * (2 * (w.toNat / P / 2) + (w.toNat / P) % 2) := by
            rw [hd2]
          rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
          calc w.toNat = P * (w.toNat / P) + w.toNat % P := hd1.symm
            _ = _ := by rw [hmul, Nat.add_assoc]
        have hlt2P : P * ((w.toNat / P) % 2) + w.toNat % P < P * 2 := by
          rcases Nat.mod_two_eq_zero_or_one (w.toNat / P) with h | h <;> rw [h]
          · rw [Nat.mul_zero, Nat.zero_add]
            exact Nat.lt_of_lt_of_le hm1 (Nat.le_mul_of_pos_right P (d_true rfl))
          · rw [Nat.mul_one, Nat.mul_two]; exact Nat.add_lt_add_left hm1 P
        have hmodEq : w.toNat % 2 ^ (hb + 1) = P * ((w.toNat / P) % 2) + w.toNat % P := by
          conv => lhs; rw [h2P, hrep, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2P]
        rw [hmodEq]
        rcases Nat.mod_two_eq_zero_or_one (w.toNat / P) with h | h <;> rw [h]
        · rw [Nat.mul_zero, Nat.zero_add]
          exact ⟨fun h0 => absurd h0 (d_true rfl), fun hle => absurd hm1 (Nat.not_lt.mpr hle)⟩
        · rw [Nat.mul_one]; exact ⟨fun _ => Nat.le_add_right _ _, fun _ => rfl⟩
      rw [hmodS, hpowS1]
      have hcmp : 2 ^ (64 * hw) * 2 ^ hb ≤
          limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ (hb + 1)) ↔
          2 ^ hb ≤ w.toNat % 2 ^ (hb + 1) := by
        constructor
        · intro h
          exact Decidable.byContradiction fun hlt' =>
            Nat.not_lt.mpr h (nat_mul_add_lt_mul hlow (Nat.not_le.mp hlt'))
        · intro h; exact Nat.le_add_left_of_le (Nat.mul_le_mul_left (2 ^ (64 * hw)) h)
      rw [hcmp, ← hmod2]; constructor
      · intro hne
        have hpos : ((w >>> hb) &&& 1#64).toNat ≠ 0 := fun h0 =>
          hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        rw [hbit] at hpos; exact (Nat.mod_two_eq_zero_or_one _).resolve_left hpos
      · intro h1 h0
        have h := congrArg BitVec.toNat h0; rw [hbit, h1] at h; exact absurd h (d_true rfl)
    · rw [hmodS1]; have hmin : min hw na = hw := Nat.min_eq_left (Nat.le_of_lt hlt)
      have hmask : ((w &&& ((1#64 <<< hb) - 1#64)) ≠ 0#64) ↔ w.toNat % 2 ^ hb ≠ 0 := by
        have hbn : (BitVec.ofNat 64 hb).toNat = hb := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhbLt (d_true rfl))]
        have hbnLt : (BitVec.ofNat 64 hb).toNat < 64 := by rw [hbn]; exact hhbLt
        have hbv := bv64_and_mask_toNat (x := w) (sh := BitVec.ofNat 64 hb) hbnLt
        rw [hbn, Nat.mod_eq_of_lt hhbLt] at hbv
        exact ⟨fun hne h0 => hne (BitVec.eq_of_toNat_eq (by rw [hbv, h0]; rfl)),
          fun hne h0 => hne (by have h := congrArg BitVec.toNat h0; rwa [hbv] at h)⟩
      have hlowNz := exists_nz_iff_limbsVal_take_ne_zero (src := src) (Nat.le_of_lt hhwLen)
      rw [hmin, hlowNz, hgetBang]
      have hne0_iff :
          limbsVal (src.take hw) + 2 ^ (64 * hw) * (w.toNat % 2 ^ hb) ≠ 0 ↔
          limbsVal (src.take hw) ≠ 0 ∨ w.toNat % 2 ^ hb ≠ 0 := by
        constructor
        · intro h
          by_cases h1 : limbsVal (src.take hw) = 0
          · right; intro h2; apply h; rw [h1, h2]; simp
          · left; exact h1
        · rintro (h1 | h2) h0
          · exact h1 (Nat.add_eq_zero_iff.mp h0).1
          · exact h2 ((Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp h0).2).resolve_left
              (Nat.ne_of_gt (Nat.two_pow_pos _)))
      rw [hne0_iff]; constructor
      · rintro (h1 | ⟨_, _, h2⟩)
        · exact Or.inl h1
        · exact Or.inr (hmask.mp h2)
      · rintro (h1 | h2)
        · exact Or.inl h1
        · right
          have hhbPos : 0 < hb := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, Nat.pow_zero, Nat.mod_one] at h2; exact h2 rfl
          exact ⟨hlt, hhbPos, hmask.mpr h2⟩
  · have hge : na ≤ hw := Nat.not_lt.mp hlt
    have hvLt : v < 2 ^ (shift - 1) := by
      have h1 : v < 2 ^ (64 * na) := limbsVal_take_lt_pow src na
      have h2 : 64 * na ≤ shift - 1 := hshEq ▸ Nat.le_add_right_of_le (Nat.mul_le_mul_left 64 hge)
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (d_true rfl) h2)
    have hvLtS : v < 2 ^ shift :=
      Nat.lt_of_lt_of_le hvLt (Nat.pow_le_pow_right (d_true rfl) (Nat.sub_le shift 1))
    have hmin : min hw na = na := Nat.min_eq_right hge; constructor
    · change (if hw < na then (src[hw]! >>> hb) &&& 1#64 else 0#64) ≠ 0#64 ↔
        2 ^ (shift - 1) ≤ v % 2 ^ shift
      simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
      rw [Nat.mod_eq_of_lt hvLtS]; exact Nat.not_le.mpr hvLt
    · change ((∃ i < min hw na, src[i]! ≠ 0#64) ∨
        (hw < na ∧ 0 < hb ∧ (src[hw]! &&& ((1#64 <<< hb) - 1#64)) ≠ 0#64)) ↔
        v % 2 ^ (shift - 1) ≠ 0
      simp only [hlt, false_and, or_false, hmin, Nat.mod_eq_of_lt hvLt]
      exact exists_nz_iff_limbsVal_take_ne_zero hna

private theorem int_sym_bounds {z q0 S : Int} (hlo : (q0 - 1) * S ≤ z.natAbs)
    (hhi : (z.natAbs : Int) ≤ (q0 + 1) * S) :
    let q := if z < 0 then -q0 else q0
    (q - 1) * S ≤ z ∧ z ≤ (q + 1) * S := by
  dsimp only
  by_cases hz : z < 0
  · simp only [hz, ↓reduceIte]; rw [int_natAbs_of_neg hz] at hlo hhi
    have h1 := Int.neg_le_neg hhi; have h2 := Int.neg_le_neg hlo; rw [Int.neg_neg] at h1 h2
    have hl : (-q0 - 1) * S = -((q0 + 1) * S) := by
      rw [Int.sub_eq_add_neg, Int.add_mul, Int.add_mul, Int.neg_add, Int.neg_mul, Int.neg_mul,
        Int.one_mul]
    have hr : (-q0 + 1) * S = -((q0 - 1) * S) := by
      rw [Int.add_mul, Int.sub_eq_add_neg, Int.add_mul, Int.neg_add, Int.neg_mul, Int.neg_mul,
        Int.neg_neg, Int.one_mul]
    exact ⟨hl ▸ h1, hr ▸ h2⟩
  · simp only [hz, ↓reduceIte]; rw [int_natAbs_of_not_lt hz] at hlo hhi; exact ⟨hlo, hhi⟩

private theorem shr_rnd_unit_bounds {z : Int} {q0 r0 S : Nat}
    (hdm : (z.natAbs : Int) = (q0 : Int) * (S : Int) + (r0 : Int)) (hrLt : r0 < S) (inc : Bool) :
    let q : Int := if z < 0 then -((q0 + if inc then 1 else 0 : Nat) : Int)
      else ((q0 + if inc then 1 else 0 : Nat) : Int)
    (q - 1) * (S : Int) ≤ z ∧ z ≤ (q + 1) * (S : Int) := by
  have hr0 : (0 : Int) ≤ (r0 : Int) := Int.natCast_nonneg r0
  have hrS : (r0 : Int) ≤ (S : Int) := Int.ofNat_le.mpr (Nat.le_of_lt hrLt)
  have hS0 : (0 : Int) ≤ (S : Int) := Int.natCast_nonneg S
  have h2S : (r0 : Int) ≤ (S : Int) + (S : Int) := Int.le_trans hrS (Int.le_add_of_nonneg_right hS0)
  apply int_sym_bounds
  · rw [hdm]
    cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.natCast_add,
      Int.natCast_one, Int.sub_mul, Int.add_mul, Int.one_mul]
    · exact Int.le_trans (Int.sub_le_self _ hS0) (Int.le_add_of_nonneg_right hr0)
    · rw [Int.add_sub_cancel]; exact Int.le_add_of_nonneg_right hr0
  · rw [hdm]
    cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul]
    · exact Int.add_le_add_left hrS _
    · rw [Int.add_assoc]; exact Int.add_le_add_left h2S _

private theorem shr_rnd_near_bounds {z : Int} {q0 r0 H S : Nat}
    (hdm : (z.natAbs : Int) = (q0 : Int) * (S : Int) + (r0 : Int)) (hS2H : S = 2 * H)
    {inc : Bool} (hlo : if inc then H ≤ r0 else True) (hhi : if inc then r0 ≤ S else r0 ≤ H) :
    let q : Int := if z < 0 then -((q0 + if inc then 1 else 0 : Nat) : Int)
      else ((q0 + if inc then 1 else 0 : Nat) : Int)
    (2 * q - 1) * (S : Int) ≤ 2 * z ∧ 2 * z ≤ (2 * q + 1) * (S : Int) := by
  have hSI : (S : Int) = 2 * (H : Int) := by rw [hS2H, Int.natCast_mul]; rfl
  have h2rLo : (0 : Int) ≤ 2 * (r0 : Int) := Int.mul_nonneg (d_true rfl) (Int.natCast_nonneg _)
  have hS0 : (0 : Int) ≤ (S : Int) := Int.natCast_nonneg _
  have h2dm : ((2 * z).natAbs : Int) = 2 * ((q0 : Int) * (S : Int)) + 2 * (r0 : Int) := by
    rw [Int.natAbs_mul, show (2 : Int).natAbs = 2 from rfl, Int.natCast_mul, hdm, Int.mul_add]; rfl
  let qm : Int := ((q0 + if inc then 1 else 0 : Nat) : Int)
  have hpos : (2 * qm - 1) * (S : Int) ≤ ((2 * z).natAbs : Int) ∧
      ((2 * z).natAbs : Int) ≤ (2 * qm + 1) * (S : Int) := by
    dsimp only [qm]; rw [h2dm]
    cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.natCast_add,
      Int.natCast_one, Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc] at hlo hhi ⊢
    · have h2rS : 2 * (r0 : Int) ≤ (S : Int) :=
        hSI ▸ Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hhi) (d_true rfl)
      exact ⟨Int.le_trans (Int.sub_le_self _ hS0) (Int.le_add_of_nonneg_right h2rLo),
        Int.add_le_add_left h2rS _⟩
    · have hS2r : (S : Int) ≤ 2 * (r0 : Int) :=
        hSI ▸ Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlo) (d_true rfl)
      have h2r2S : 2 * (r0 : Int) ≤ 3 * (S : Int) :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hhi) (d_true rfl))
          (Int.mul_le_mul_of_nonneg_right (d_true rfl) hS0)
      rw [Int.mul_add]
      exact ⟨by rw [Int.add_sub_assoc, show 2 * (S : Int) - (S : Int) = (S : Int) by
          rw [Int.two_mul, Int.add_sub_cancel]]; exact Int.add_le_add_left hS2r _,
        by rw [Int.add_assoc, show 2 * (S : Int) + (S : Int) = 3 * (S : Int) by
          rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]]
           exact Int.add_le_add_left h2r2S _⟩
  have hsym := int_sym_bounds (z := 2 * z) (q0 := 2 * qm) hpos.1 hpos.2
  have h2zNeg : (2 * z < 0) ↔ (z < 0) :=
    ⟨fun h => Decidable.byContradiction fun hn =>
      Int.not_le.mpr h (Int.mul_nonneg (d_true rfl) (Int.not_lt.mp hn)),
     fun h => Int.mul_neg_of_pos_of_neg (d_true rfl) h⟩
  dsimp only [qm] at hsym ⊢
  by_cases hz : z < 0
  · simp only [hz, h2zNeg.mpr hz, ↓reduceIte, Int.mul_neg] at hsym ⊢; exact hsym
  · have hn : ¬ 2 * z < 0 := fun h => hz (h2zNeg.mp h)
    simp only [hz, hn, ↓reduceIte] at hsym ⊢; exact hsym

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
  dsimp only; let S := 2 ^ shift; let H := 2 ^ (shift - 1)
  have hS2H : S = 2 * H := by
    dsimp only [S, H]; conv => lhs; rw [← Nat.sub_add_cancel hsh]; rw [Nat.pow_succ, Nat.mul_comm]
  have hdvdHS : H ∣ S := ⟨2, by rw [hS2H, Nat.mul_comm]⟩; let q0 := z.natAbs / S
  let r0 := z.natAbs % S
  have hdm : z.natAbs = q0 * S + r0 := by
    have := (Nat.div_add_mod z.natAbs S).symm; rwa [Nat.mul_comm S q0] at this
  have hrLt : r0 < S := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hr0_iff : remNz = false ↔ r0 = 0 := by
    rw [hrem, Bool.or_eq_false_iff]; constructor
    · rintro ⟨hh, hb⟩; have h1 : ¬ H ≤ r0 := fun h => by rw [hhalf.mpr h] at hh; cases hh
      have h2 : z.natAbs % H = 0 :=
        Decidable.byContradiction fun h => by rw [hbelow.mpr h] at hb; cases hb
      have hmodH : r0 % H = 0 := by rwa [← Nat.mod_mod_of_dvd z.natAbs hdvdHS] at h2
      rwa [Nat.mod_eq_of_lt (Nat.not_le.mp h1)] at hmodH
    · intro h0
      have hmodH : z.natAbs % H = 0 := by
        rw [← Nat.mod_mod_of_dvd z.natAbs hdvdHS]; change r0 % H = 0; rw [h0]; simp
      constructor
      · cases hh : halfBit
        · rfl
        · exact absurd (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (hhalf.mp hh))
            (by change ¬ 0 < r0; rw [h0]; exact d_true rfl)
      · cases hb : belowHalf
        · rfl
        · exact absurd hmodH (hbelow.mp hb)
  have hqMagLe : (if z < 0 then -((q0 + if incMag then 1 else 0 : Nat) : Int)
      else ((q0 + if incMag then 1 else 0 : Nat) : Int)).natAbs ≤ q0 + 1 := by
    by_cases hz : z < 0 <;> cases incMag <;>
      simp only [hz, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
        Nat.add_zero]
    all_goals first | exact Nat.le_refl _ | exact Nat.le_succ _
  have hdmI : (z.natAbs : Int) = (q0 : Int) * (S : Int) + (r0 : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hdm
    simpa [Int.natCast_add, Int.natCast_mul] using this
  refine ⟨hqMagLe, ?_, ?_, ?_, ?_, ?_⟩
  · intro hremF; have hr0z : r0 = 0 := hr0_iff.mp hremF
    have hincF : incMag = false := by rw [hinc, hremF]; rfl
    rw [hincF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [hr0z, Int.natCast_zero, Int.add_zero] at hdmI; dsimp only [S, q0] at hdmI
    by_cases hz : z < 0
    · simp only [hz, ↓reduceIte]; rw [Int.neg_mul, ← hdmI, int_natAbs_of_neg hz, Int.neg_neg]
    · simp only [hz, ↓reduceIte]; rw [← hdmI, int_natAbs_of_not_lt hz]
  · intro _; exact shr_rnd_unit_bounds hdmI hrLt incMag
  · intro hrnd0; have h01 : (0#64 : BitVec 64) ≠ 1#64 := d_true rfl
    have h02 : (0#64 : BitVec 64) ≠ 2#64 := d_true rfl
    have h03 : (0#64 : BitVec 64) ≠ 3#64 := d_true rfl
    have h04 : (0#64 : BitVec 64) ≠ 4#64 := d_true rfl
    have hincF : incMag = false := by rw [hinc, hrnd0]; cases remNz <;> simp [h01, h02, h03, h04]
    rw [hincF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases hz : z with
    | ofNat m =>
      have hnn : ¬ (Int.ofNat m < 0) := Int.not_lt.mpr (Int.natCast_nonneg m)
      simp only [hnn, ↓reduceIte, Int.tdiv]; rfl
    | negSucc m =>
      simp only [Int.negSucc_lt_zero m, ↓reduceIte, Int.natAbs_negSucc, Int.tdiv]; rfl
  · intro hrnd2
    have hSne : (S : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos _))
    have hed := (int_ediv_emod_of_mag z (S : Int) hSne).1
    have hSneg : ¬ ((S : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _); rw [hed]
    simp only [hSneg, Int.natAbs_natCast, ne_eq, eq_iff_iff, iff_false, Decidable.not_not]
    have hincEq : incMag = (decide (z < 0) && decide (r0 ≠ 0)) := by
      rw [hinc, hrnd2]
      by_cases hr : r0 = 0
      · simp [hr0_iff.mpr hr, hr]
      · have hrt : remNz = true := by
          cases hrv : remNz
          · exact absurd (hr0_iff.mp hrv) hr
          · rfl
        have h21 : (2#64 : BitVec 64) ≠ 1#64 := d_true rfl; simp [hrt, hr, h21]
    rw [hincEq]; dsimp only [r0, q0, S] at *
    by_cases hz : z < 0 <;> by_cases hr : z.natAbs % 2 ^ shift = 0 <;> simp [hz, hr]
  · intro hrnd4; have h41 : (4#64 : BitVec 64) ≠ 1#64 := d_true rfl
    have h42 : (4#64 : BitVec 64) ≠ 2#64 := d_true rfl
    have h43 : (4#64 : BitVec 64) ≠ 3#64 := d_true rfl
    by_cases hr : r0 = 0
    · have hincF : incMag = false := by rw [hinc, hr0_iff.mpr hr]; rfl
      rw [hincF]; exact shr_rnd_near_bounds hdmI hS2H (inc := false) trivial (hr ▸ Nat.zero_le H)
    · have hrt : remNz = true := by
        cases hrv : remNz
        · exact absurd (hr0_iff.mp hrv) hr
        · rfl
      have hincEq : incMag = (halfBit && (belowHalf || decide (q0 % 2 = 1))) := by
        rw [hinc, hrt, hrnd4]; dsimp only [q0, S]; simp [h41, h42, h43]
      rw [hincEq]
      cases hh : halfBit
      · have hrLtH : r0 < H :=
          Nat.not_le.mp fun hge => by rw [hhalf.mpr hge] at hh; cases hh
        exact shr_rnd_near_bounds hdmI hS2H (inc := false) trivial (Nat.le_of_lt hrLtH)
      · have hrGeH : H ≤ r0 := hhalf.mp hh
        cases hb : belowHalf
        · have hrEqH : r0 = H := by
            have hmodH : z.natAbs % H = 0 :=
              Decidable.byContradiction fun h => by rw [hbelow.mpr h] at hb; cases hb
            have hrm : r0 % H = 0 := by rwa [← Nat.mod_mod_of_dvd z.natAbs hdvdHS] at hmodH
            have hsubLt : r0 - H < H := by
              have hlt2H : r0 < H + H := by rw [← Nat.two_mul, ← hS2H]; exact hrLt
              exact Nat.sub_lt_left_of_lt_add hrGeH hlt2H
            have hsub : (r0 - H) % H = 0 := by
              rw [← Nat.add_mod_right, Nat.sub_add_cancel hrGeH]; exact hrm
            rw [Nat.mod_eq_of_lt hsubLt] at hsub
            exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hsub) hrGeH
          cases decide (q0 % 2 = 1)
          · exact shr_rnd_near_bounds hdmI hS2H (inc := false) trivial (Nat.le_of_eq hrEqH)
          · exact shr_rnd_near_bounds hdmI hS2H (inc := true) hrGeH (Nat.le_of_lt hrLt)
        · exact shr_rnd_near_bounds hdmI hS2H (inc := true) hrGeH (Nat.le_of_lt hrLt)

/-! ## 3. `dyadicVal`, `ArfWord.Wf`, `ArfRatErrCovers`, `ArfRealErrCovers` -/

theorem dyadicVal_neg (m e : Int) : dyadicVal (-m) e = -dyadicVal m e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_neg, Rat.neg_mul]

theorem dyadicVal_abs (m e : Int) : (dyadicVal m e).abs = dyadicVal (m.natAbs : Int) e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
  have hp : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (d_true rfl)
  by_cases hm : 0 ≤ m
  · rw [Int.natAbs_of_nonneg hm,
      Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm) (Rat.le_of_lt hp))]
  · have hlt : m < 0 := Int.not_le.mp hm
    have hprod : (m : Rat) * (2 : Rat) ^ e ≤ 0 := by
      have h1 := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.le_of_lt (Int.neg_pos.mpr hlt)))
        (Rat.le_of_lt hp)
      rw [Rat.intCast_neg, Rat.neg_mul] at h1; exact rat_nonpos_of_neg_nonneg h1
    rw [Rat.abs_of_nonpos hprod, int_natAbs_of_neg hlt, Rat.intCast_neg, Rat.neg_mul]

theorem dyadicVal_eq_zero_iff (m e : Int) : dyadicVal m e = 0 ↔ m = 0 := by
  rw [dyadicVal_eq_mul_zpow]
  have hp : (2 : Rat) ^ e ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (d_true rfl))
  exact ⟨fun h => (Rat.mul_eq_zero.mp h).elim Rat.intCast_inj.mp (fun h2 => absurd h2 hp),
    fun h => by rw [h]; simp⟩

theorem dyadicVal_lt_zero_iff (m e : Int) : dyadicVal m e < 0 ↔ m < 0 := by
  rw [dyadicVal_eq_mul_zpow]; have hp : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (d_true rfl)
  constructor
  · intro h
    exact Decidable.byContradiction fun hn =>
      rat_not_lt_of_le
        (Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.not_lt.mp hn)) (Rat.le_of_lt hp)) h
  · intro hm; have h1 := Rat.mul_pos (Rat.intCast_pos.mpr (Int.neg_pos.mpr hm)) hp
    rw [Rat.intCast_neg, Rat.neg_mul] at h1; exact rat_neg_of_neg_pos h1

theorem dyadicVal_gt_zero_iff (m e : Int) : 0 < dyadicVal m e ↔ 0 < m := by
  rw [dyadicVal_eq_mul_zpow]; have hp : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (d_true rfl)
  constructor
  · intro h
    exact Decidable.byContradiction fun hn => by
      have h1 := Rat.mul_nonneg
        (Rat.intCast_nonneg.mpr (Int.neg_nonneg_of_nonpos (Int.not_lt.mp hn))) (Rat.le_of_lt hp)
      rw [Rat.intCast_neg, Rat.neg_mul] at h1
      exact rat_not_lt_of_le (rat_nonpos_of_neg_nonneg h1) h
  · intro hm; exact Rat.mul_pos (Rat.intCast_pos.mpr hm) hp

theorem dyadicVal_shift_int (z : Int) (k : Nat) (e : Int) :
    dyadicVal (z * ((2 ^ k : Nat) : Int)) (e - (k : Int)) = dyadicVal z e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_mul, Rat.intCast_natCast,
    Rat.natCast_pow]
  have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  rw [h2, ← Rat.zpow_natCast, Rat.mul_assoc, ← Rat.zpow_add (d_true rfl), int_add_sub_cancel_left]

theorem dyadicVal_lt_two_pow_bl {z : Int} (e : Int) :
    (dyadicVal z e).abs < dyadicVal 1 (e + (natBitLen z.natAbs : Int)) := by
  rw [dyadicVal_abs]
  have h1 : dyadicVal (z.natAbs : Int) e < dyadicVal ((2 ^ natBitLen z.natAbs : Nat) : Int) e := by
    rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]; exact Rat.mul_lt_mul_of_pos_right
      (Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr (natBitLen_lt_pow _)))
      (Rat.zpow_pos (d_true rfl))
  have h2 : dyadicVal ((2 ^ natBitLen z.natAbs : Nat) : Int) e =
      dyadicVal 1 (e + (natBitLen z.natAbs : Int)) := by
    simpa [Nat.one_mul, Int.add_sub_cancel] using
      dyadicVal_shift_left 1 (natBitLen z.natAbs) (e + (natBitLen z.natAbs : Int))
  rwa [h2] at h1

theorem dyadicVal_ge_two_pow_bl_pred {z : Int} (hz : z ≠ 0) (e : Int) :
    dyadicVal 1 (e + (natBitLen z.natAbs : Int) - 1) ≤ (dyadicVal z e).abs := by
  rw [dyadicVal_abs]; have hbl := natBitLen_pos (Int.natAbs_pos.mpr hz)
  have hlo : 2 ^ (natBitLen z.natAbs - 1) ≤ z.natAbs :=
    (natBitLen_bounds (Int.natAbs_ne_zero.mpr hz)).1
  have h1 := dyadicVal_mono_mant (Int.ofNat_le.mpr hlo) e
  have h2 : dyadicVal ((2 ^ (natBitLen z.natAbs - 1) : Nat) : Int) e =
      dyadicVal 1 (e + (natBitLen z.natAbs : Int) - 1) := by
    have h := dyadicVal_shift_left 1 (natBitLen z.natAbs - 1) (e + (natBitLen z.natAbs : Int) - 1)
    have heq : e + (natBitLen z.natAbs : Int) - 1 - ((natBitLen z.natAbs - 1 : Nat) : Int) = e := by
      rw [Int.ofNat_sub hbl, Int.natCast_one, Int.add_sub_assoc, Int.add_sub_cancel]
    simpa [Nat.one_mul, heq] using h
  rwa [h2] at h1

theorem arfWord_wf_zero (st : PoolState) : ArfWord.Wf st 1#64 0#64 0#64 (.finite 0) :=
  ⟨rfl, 0, BigInt.Denotes.zero st, fun _ => rfl, by rw [bv64_zero_toInt]; exact d_true rfl,
    by rw [bv64_zero_toInt]; exact d_true rfl, by rw [bv64_zero_toInt, dyadicVal_zero_mant]⟩
theorem arfWord_wf_one (st : PoolState) : ArfWord.Wf st 3#64 0#64 0#64 (.finite 1) :=
  ⟨rfl, 1, BigInt.Denotes.one st, fun h => absurd h (d_true rfl),
    by rw [bv64_zero_toInt]; exact d_true rfl, by rw [bv64_zero_toInt]; exact d_true rfl,
    by rw [bv64_zero_toInt, dyadicVal_one_zero]⟩
theorem arfWord_wf_posInf (st : PoolState) : ArfWord.Wf st 1#64 0#64 1#64 .posInf := ⟨rfl, rfl, rfl⟩
theorem arfWord_wf_negInf (st : PoolState) : ArfWord.Wf st 1#64 0#64 2#64 .negInf := ⟨rfl, rfl, rfl⟩
theorem arfWord_wf_nan (st : PoolState) : ArfWord.Wf st 1#64 0#64 3#64 .nan := ⟨rfl, rfl, rfl⟩

theorem arfWord_wf_finite_zero_iff {st : PoolState} {mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) :
    (spec = 0#64 ∧ mant = 1#64) ↔ v = .finite 0 := by
  cases v with
  | finite q =>
    obtain ⟨rfl, z, hden, _, _, _, rfl⟩ := hwf; constructor
    · rintro ⟨_, hm1⟩; rw [(BigInt.Denotes.eq_one_iff hden).mp hm1, dyadicVal_zero_mant]
    · intro hq0
      exact ⟨rfl, (BigInt.Denotes.eq_one_iff hden).mpr
        ((dyadicVal_eq_zero_iff z exp.toInt).mp (ArfVal.finite.inj hq0))⟩
  | posInf | negInf | nan =>
    obtain ⟨rfl, _⟩ := hwf; exact ⟨fun ⟨h, _⟩ => absurd h (d_true rfl), fun h => nomatch h⟩

theorem arfWord_wf_finite_iff {st : PoolState} {mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) :
    spec = 0#64 ↔ (∃ q : Rat, v = .finite q) := by
  cases v with
  | finite q => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun _ => ⟨q, rfl⟩, fun _ => rfl⟩
  | posInf | negInf | nan =>
    obtain ⟨rfl, _⟩ := hwf; exact ⟨fun h => absurd h (d_true rfl), fun ⟨_, h⟩ => nomatch h⟩

theorem arfWord_wf_nan_iff {st : PoolState} {mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) :
    spec = 3#64 ↔ v = .nan := by
  cases v with
  | nan => obtain ⟨rfl, _⟩ := hwf; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | finite _ | posInf | negInf =>
    obtain ⟨rfl, _⟩ := hwf; exact ⟨fun h => absurd h (d_true rfl), fun h => nomatch h⟩

theorem arfRatErrCovers_refl (q : Rat) : ArfRatErrCovers q (.finite q) (some 0) :=
  ⟨Rat.le_refl, by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]; exact Rat.le_refl,
   by rw [Rat.add_zero]; exact Rat.le_refl⟩
theorem arfRatErrCovers_inf (q : Rat) (vr : ArfVal) : ArfRatErrCovers q vr none := by
  cases vr <;> trivial
theorem arfRatErrCovers_nonfinite (q : Rat) {vr : ArfVal} (h : ∀ m, vr ≠ .finite m)
    (er : Option Rat) : ArfRatErrCovers q vr er := by
  cases vr with | finite m => exact absurd rfl (h m) | _ => trivial
theorem arfRatErrCovers_widen {q : Rat} {vr : ArfVal} {e1 e2 : Option Rat}
    (hc : ArfRatErrCovers q vr e1) (hle : magLe e1 e2) : ArfRatErrCovers q vr e2 := by
  cases vr with
  | finite m =>
    cases e2 with | none => trivial | some r2 =>
      cases e1 with | none => cases hle | some r1 =>
        obtain ⟨hnn, hlo, hhi⟩ := hc; simp only [magLe] at hle
        exact ⟨Rat.le_trans hnn hle, Rat.le_trans (rat_sub_le_sub Rat.le_refl hle) hlo,
          Rat.le_trans hhi (rat_add_le_add Rat.le_refl hle)⟩
  | _ => trivial
theorem arfRatErrCovers_zero_of_abs_le {q : Rat} {er : Option Rat}
    (hle : magLe (some q.abs) er) : ArfRatErrCovers q (.finite 0) er := by
  cases er with | none => trivial | some r =>
    simp only [magLe] at hle; have ⟨hlo, hhi⟩ := rat_abs_le_iff hle
    exact ⟨Rat.le_trans Rat.abs_nonneg hle,
      by rw [Rat.sub_eq_add_neg, Rat.zero_add]; exact hlo, by rw [Rat.zero_add]; exact hhi⟩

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
    have hrad_nn : 0 ≤ dyadicVal 1 (e + (sh : Int) - 1) := dyadicVal_nonneg (d_true rfl) _
    have hpow : (2 : Rat) ^ (e + (sh : Int) - 1) * (2 : Rat) = (2 : Rat) ^ (e + (sh : Int)) := by
      calc (2 : Rat) ^ (e + (sh : Int) - 1) * (2 : Rat)
          = (2 : Rat) ^ (e + (sh : Int) - 1) * (2 : Rat) ^ (1 : Int) := by simp
        _ = (2 : Rat) ^ ((e + (sh : Int) - 1) + 1) := (Rat.zpow_add (d_true rfl) _ _).symm
        _ = (2 : Rat) ^ (e + (sh : Int)) := by rw [Int.sub_add_cancel]
    have h2pos : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (d_true rfl)
    have hsh2 : ((2 ^ sh : Nat) : Rat) = (2 : Rat) ^ (sh : Int) := by
      rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl
    have hmul_lo := Rat.mul_le_mul_of_nonneg_right
      (Rat.intCast_le_intCast.mpr hlo) (Rat.le_of_lt h2pos)
    have hmul_hi := Rat.mul_le_mul_of_nonneg_right
      (Rat.intCast_le_intCast.mpr hhi) (Rat.le_of_lt h2pos)
    have hshift : (2 : Rat) ^ (sh : Int) * (2 : Rat) ^ e = (2 : Rat) ^ (e + (sh : Int)) := by
      rw [← Rat.zpow_add (d_true rfl), Int.add_comm]
    simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add, Rat.intCast_ofNat,
      Rat.intCast_natCast, hsh2] at hmul_lo hmul_hi
    conv at hmul_lo => lhs; rw [Rat.mul_assoc, hshift]
    conv at hmul_hi => rhs; rw [Rat.mul_assoc, hshift]
    simp only [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul] at hle hrad_nn ⊢
    have hhalf_pos : (0 : Rat) ≤ (2 : Rat)⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr (d_true (p := (0 : Rat) < 2) rfl))
    have h2inv : (2 : Rat)⁻¹ * 2 = 1 := Rat.inv_mul_cancel 2 (d_true rfl)
    have hpowInv : (2 : Rat)⁻¹ * (2 : Rat) ^ (e + (sh : Int)) =
        (2 : Rat) ^ (e + (sh : Int) - 1) := by
      rw [← hpow, Rat.mul_comm _ (2 : Rat), ← Rat.mul_assoc, h2inv, Rat.one_mul]
    have hlo' : (q : Rat) * (2 : Rat) ^ (e + (sh : Int)) - (2 : Rat) ^ (e + (sh : Int) - 1) ≤
        (z : Rat) * (2 : Rat) ^ e := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hmul_lo hhalf_pos
      rw [rat_sub_mul, Rat.one_mul, rat_mul_sub, ← Rat.mul_assoc, ← Rat.mul_assoc,
        ← Rat.mul_assoc, ← Rat.mul_assoc, h2inv, Rat.one_mul, Rat.one_mul, hpowInv] at h1
      exact h1
    have hhi' : (z : Rat) * (2 : Rat) ^ e ≤
        (q : Rat) * (2 : Rat) ^ (e + (sh : Int)) + (2 : Rat) ^ (e + (sh : Int) - 1) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hmul_hi hhalf_pos
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc,
        ← Rat.mul_assoc, ← Rat.mul_assoc, h2inv, Rat.one_mul, Rat.one_mul, hpowInv] at h1
      exact h1
    exact ⟨Rat.le_trans hrad_nn hle,
      Rat.le_trans (rat_sub_le_sub Rat.le_refl hle) hlo',
      Rat.le_trans hhi' (rat_add_le_add Rat.le_refl hle)⟩

private theorem arfRatErrCovers_add_opt {qx qy mx my : Rat} {ex ey : Option Rat}
    (hx : ArfRatErrCovers qx (.finite mx) ex) (hy : ArfRatErrCovers qy (.finite my) ey) :
    ArfRatErrCovers (qx + qy) (.finite (mx + my)) (magAddOpt ex ey) := by
  cases ex with
  | none => cases ey <;> trivial
  | some rx =>
    cases ey with
    | none => trivial
    | some ry =>
      obtain ⟨hx0, hxL, hxH⟩ := hx; obtain ⟨hy0, hyL, hyH⟩ := hy
      have hL : (mx + my) - (rx + ry) = (mx - rx) + (my - ry) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
      have hR : (mx + my) + (rx + ry) = (mx + rx) + (my + ry) := by ac_rfl
      exact ⟨rat_add_nonneg hx0 hy0, hL ▸ rat_add_le_add hxL hyL, hR ▸ rat_add_le_add hxH hyH⟩

private theorem magAddOpt_comm (a b : Option Rat) : magAddOpt a b = magAddOpt b a := by
  cases a <;> cases b <;> simp only [magAddOpt]
  · rw [Rat.add_comm]

private theorem magAddOpt_mono_both {a1 a2 b1 b2 : Option Rat} (ha : magLe a1 a2)
    (hb : magLe b1 b2) : magLe (magAddOpt a1 b1) (magAddOpt a2 b2) :=
  magLe_trans (magAddOpt_mono_right hb)
    (by rw [magAddOpt_comm a1, magAddOpt_comm a2]; exact magAddOpt_mono_right ha)

theorem arfRatErrCovers_chain2 {q mid : Rat} {vr : ArfVal} {e1 e2 esum : Option Rat}
    (h1 : ArfRatErrCovers q (.finite mid) e1)
    (h2 : ArfRatErrCovers mid vr e2)
    (hadd : magLe (magAddOpt e2 e1) esum) :
    ArfRatErrCovers q vr esum := by
  cases vr with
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
          obtain ⟨h10, h1L, h1H⟩ := h1; obtain ⟨h20, h2L, h2H⟩ := h2
          have hnn : 0 ≤ rs := Rat.le_trans (rat_add_nonneg h20 h10) hadd
          have hlo : m - rs ≤ q := by
            have h := rat_add_le_add h2L (Rat.le_refl (a := -r1))
            have hL : m - (r2 + r1) = m - r2 + -r1 := by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
            rw [← Rat.sub_eq_add_neg mid] at h
            exact Rat.le_trans (rat_sub_le_sub Rat.le_refl hadd) (Rat.le_trans (hL ▸ h) h1L)
          have hhi : q ≤ m + rs := by
            have h := rat_add_le_add h2H (Rat.le_refl (a := r1)); rw [Rat.add_assoc] at h
            exact Rat.le_trans h1H (Rat.le_trans h (rat_add_le_add Rat.le_refl hadd))
          exact ⟨hnn, hlo, hhi⟩
  | _ => trivial

theorem arfRatErrCovers_combine3 {qx qy qx1 qy1 : Rat} {vr : ArfVal}
    {ex ey ez e1 e2 : Option Rat}
    (hx : ArfRatErrCovers qx (.finite qx1) ex)
    (hy : ArfRatErrCovers qy (.finite qy1) ey)
    (hz : ArfRatErrCovers (qx1 + qy1) vr ez)
    (h1 : magLe (magAddOpt ex ey) e1)
    (h2 : magLe (magAddOpt e1 ez) e2) :
    ArfRatErrCovers (qx + qy) vr e2 :=
  arfRatErrCovers_chain2 (arfRatErrCovers_widen (arfRatErrCovers_add_opt hx hy) h1) hz
    (by rw [magAddOpt_comm]; exact h2)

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
  have hxy : ArfRatErrCovers (qx + qy) (.finite (qx1 + qy1)) e1 :=
    arfRatErrCovers_widen (arfRatErrCovers_add_opt hx hy) h1
  have hzero : ArfRatErrCovers (qx1 + qy1) (.finite qx1) ym := by
    have h0 := arfRatErrCovers_add_opt (arfRatErrCovers_refl qx1)
      (arfRatErrCovers_zero_of_abs_le hym)
    rw [Rat.add_zero] at h0
    have h0' : magAddOpt (some 0) ym = ym := by
      cases ym <;> simp [magAddOpt, Rat.zero_add]
    rwa [h0'] at h0
  have hdrop : ArfRatErrCovers (qx + qy) (.finite qx1) (magAddOpt ym e1) :=
    arfRatErrCovers_chain2 hxy hzero (magLe_refl _)
  refine arfRatErrCovers_chain2 hdrop hz ?_
  have hassoc : magAddOpt ez (magAddOpt ym e1) = magAddOpt (magAddOpt e1 ez) ym := by
    cases ez <;> cases ym <;> cases e1 <;> simp only [magAddOpt]
    · congr 1; ac_rfl
  rw [hassoc]; exact magLe_trans (magAddOpt_mono_both h2 (magLe_refl _)) h3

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
    simp only [magLe] at hle; have hdPos : (0 : Rat) < (den : Rat) := Rat.intCast_pos.mpr hden
    have hdNe : (den : Rat) ≠ 0 := Rat.ne_of_gt hdPos
    have h2Pos : (0 : Rat) < (2 : Rat) ^ re := Rat.zpow_pos (d_true rfl)
    have h2h : (2 : Rat) ^ (re - 1) * 2 = (2 : Rat) ^ re := by
      calc (2 : Rat) ^ (re - 1) * (2 : Rat)
          = (2 : Rat) ^ (re - 1) * (2 : Rat) ^ (1 : Int) := by simp
        _ = (2 : Rat) ^ ((re - 1) + 1) := (Rat.zpow_add (d_true rfl) _ _).symm
        _ = (2 : Rat) ^ re := by rw [Int.sub_add_cancel]
    have hnn : 0 ≤ dyadicVal 1 (re - 1) := dyadicVal_nonneg (d_true rfl) _
    rw [dyadicVal_eq_mul_zpow] at hle hnn ⊢; simp only [Rat.intCast_one, Rat.one_mul] at hle hnn
    have hnumR : (num : Rat) = (den : Rat) * (q : Rat) + (r : Rat) := by
      simpa [Rat.intCast_add, Rat.intCast_mul] using congrArg (fun x : Int => (x : Rat)) hdm
    have hdivEq : (num : Rat) / (den : Rat) = (q : Rat) + (r : Rat) / (den : Rat) := by
      rw [hnumR, Rat.div_def, Rat.add_mul, Rat.mul_comm (den : Rat) (q : Rat), Rat.mul_assoc,
        Rat.mul_inv_cancel _ hdNe, Rat.mul_one, ← Rat.div_def]
    have hrGe0 : (0 : Rat) ≤ (r : Rat) := Rat.intCast_nonneg.mpr hr0
    have hrLtD : (r : Rat) < (den : Rat) := Rat.intCast_lt_intCast.mpr hrLt
    have hhalf_pos : (0 : Rat) ≤ (1 / 2 : Rat) := by
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr (d_true (p := (0 : Rat) < 2) rfl))
    have hhalf_mul2 : (1 / 2 : Rat) * 2 = 1 := by
      rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_mul_cancel 2 (d_true rfl)
    have hhalf : -(1 / 2 : Rat) ≤ (num : Rat) / (den : Rat) - (q' : Rat) ∧
        (num : Rat) / (den : Rat) - (q' : Rat) ≤ (1 / 2 : Rat) := by
      rw [hdivEq, hq']
      by_cases hc : den ≤ 2 * r
      · simp only [hc, ↓reduceIte, Rat.intCast_add, Rat.intCast_one]
        have h2r : (den : Rat) ≤ 2 * (r : Rat) := by
          simpa [Rat.intCast_mul] using Rat.intCast_le_intCast.mpr hc
        have h1 : (1 / 2 : Rat) ≤ (r : Rat) / (den : Rat) := by
          have h := Rat.mul_le_mul_of_nonneg_right h2r (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
          rw [Rat.mul_inv_cancel _ hdNe, Rat.mul_assoc, ← Rat.div_def] at h
          have h' := Rat.mul_le_mul_of_nonneg_left h hhalf_pos
          rwa [Rat.mul_one, ← Rat.mul_assoc, hhalf_mul2, Rat.one_mul] at h'
        have h2 : (r : Rat) / (den : Rat) ≤ 1 := by
          have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hrLtD)
            (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
          rwa [Rat.mul_inv_cancel _ hdNe, ← Rat.div_def] at h
        have hsimp : (q : Rat) + (r : Rat) / (den : Rat) - ((q : Rat) + 1) =
            (r : Rat) / (den : Rat) - 1 := by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]
          calc (q : Rat) + (r : Rat) / (den : Rat) + (-(q : Rat) + -1)
              = ((q : Rat) + -(q : Rat)) + ((r : Rat) / (den : Rat) + -1) := by ac_rfl
            _ = (r : Rat) / (den : Rat) + -1 := by rw [Rat.add_neg_cancel, Rat.zero_add]
        rw [hsimp]; have h1 := rat_sub_le_sub h1 (Rat.le_refl (a := 1))
        have hm1 : (1 / 2 : Rat) - 1 = -(1 / 2 : Rat) := by
          have h2eq : (1 / 2 : Rat) + (1 / 2 : Rat) = 1 :=
            calc (1 / 2 : Rat) + (1 / 2 : Rat) = (1 / 2 : Rat) * (1 + 1) := by
                  rw [Rat.mul_add, Rat.mul_one]
              _ = (1 / 2 : Rat) * 2 := by congr 1; exact (Rat.intCast_add 1 1).symm
              _ = 1 := hhalf_mul2
          rw [Rat.sub_eq_add_neg]
          conv => lhs; arg 2; rw [← h2eq]
          rw [Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        exact ⟨hm1 ▸ h1,
               Rat.le_trans (rat_sub_le_sub h2 (Rat.le_refl (a := 1)))
                 (by rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]; exact hhalf_pos)⟩
      · simp only [hc, ↓reduceIte]
        have h2r : 2 * (r : Rat) ≤ (den : Rat) := by
          simpa [Rat.intCast_mul] using Rat.intCast_le_intCast.mpr (Int.le_of_lt (Int.not_le.mp hc))
        have h1 : (0 : Rat) ≤ (r : Rat) / (den : Rat) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg hrGe0 (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
        have h2 : (r : Rat) / (den : Rat) ≤ (1 / 2 : Rat) := by
          have h := Rat.mul_le_mul_of_nonneg_right h2r (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
          rw [Rat.mul_inv_cancel _ hdNe, Rat.mul_assoc, ← Rat.div_def] at h
          have h' := Rat.mul_le_mul_of_nonneg_left h hhalf_pos
          rwa [Rat.mul_one, ← Rat.mul_assoc, hhalf_mul2, Rat.one_mul] at h'
        have hsimp : (q : Rat) + (r : Rat) / (den : Rat) - (q : Rat) = (r : Rat) / (den : Rat) := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm (q : Rat), Rat.add_assoc, Rat.add_neg_cancel,
            Rat.add_zero]
        rw [hsimp]
        have hnh : -(1 / 2 : Rat) ≤ 0 :=
          rat_nonpos_of_neg_nonneg (by rw [Rat.neg_neg]; exact hhalf_pos)
        exact ⟨Rat.le_trans hnh h1, h2⟩
    have hloM := Rat.mul_le_mul_of_nonneg_right hhalf.1 (Rat.le_of_lt h2Pos)
    have hhiM := Rat.mul_le_mul_of_nonneg_right hhalf.2 (Rat.le_of_lt h2Pos)
    have hhalfPow : (1 / 2 : Rat) * (2 : Rat) ^ re = (2 : Rat) ^ (re - 1) := by
      rw [← h2h, Rat.mul_comm _ (2 : Rat), ← Rat.mul_assoc, hhalf_mul2, Rat.one_mul]
    rw [Rat.neg_mul, hhalfPow, rat_sub_mul] at hloM; rw [hhalfPow, rat_sub_mul] at hhiM
    have hlo' : (q' : Rat) * (2 : Rat) ^ re - (2 : Rat) ^ (re - 1) ≤
        (num : Rat) / (den : Rat) * (2 : Rat) ^ re := by
      have h := rat_add_le_add hloM (Rat.le_refl (a := (q' : Rat) * (2 : Rat) ^ re))
      rw [Rat.add_comm (-(2 : Rat) ^ (re - 1)), ← Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg ((num : Rat) / (den : Rat) * (2 : Rat) ^ re),
        Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h
      exact h
    have hhi' : (num : Rat) / (den : Rat) * (2 : Rat) ^ re ≤
        (q' : Rat) * (2 : Rat) ^ re + (2 : Rat) ^ (re - 1) := by
      have h := rat_add_le_add hhiM (Rat.le_refl (a := (q' : Rat) * (2 : Rat) ^ re))
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at h
      exact h
    exact ⟨Rat.le_trans hnn hle,
      Rat.le_trans (rat_sub_le_sub Rat.le_refl hle) hlo',
      Rat.le_trans hhi' (rat_add_le_add Rat.le_refl hle)⟩

theorem arfRatErrCovers_neg {q m : Rat} {er : Option Rat}
    (h : ArfRatErrCovers q (.finite m) er) : ArfRatErrCovers (-q) (.finite (-m)) er := by
  cases er with
  | none => trivial
  | some r =>
    obtain ⟨hnn, hlo, hhi⟩ := h; have h1 := rat_neg_le_neg hhi
    rw [Rat.neg_add, ← Rat.sub_eq_add_neg] at h1; have h2 := rat_neg_le_neg hlo
    rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg] at h2; exact ⟨hnn, h1, h2⟩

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
    let m := top.toNat / 2 ^ 34; let rem := top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64
    magLimbMin ≤ m ∧ m < magLimbTop ∧
    dyadicVal (m : Int) (e + (bl : Int) - 30) ≤ (dyadicVal z e).abs ∧
    (rem → (dyadicVal z e).abs < dyadicVal ((m + 1 : Nat) : Int) (e + (bl : Int) - 30)) ∧
    (¬ rem → (dyadicVal z e).abs = dyadicVal (m : Int) (e + (bl : Int) - 30)) := by
  dsimp only; have _ := hz; let bl := natBitLen z.natAbs; let m := top.toNat / 2 ^ 34
  have hmLo : magLimbMin ≤ m :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos 34)).mpr (Nat.le_trans (d_true rfl) h63)
  have hmHi : m < magLimbTop :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 34)).mpr (Nat.lt_of_lt_of_eq top.isLt (d_true rfl))
  have htdm : top.toNat = m * 2 ^ 34 + top.toNat % 2 ^ 34 := by
    have := (Nat.div_add_mod top.toNat (2 ^ 34)).symm; rwa [Nat.mul_comm] at this
  have htrLt : top.toNat % 2 ^ 34 < 2 ^ 34 := Nat.mod_lt _ (Nat.two_pow_pos 34); rw [dyadicVal_abs]
  by_cases hle64 : bl ≤ 64
  · obtain ⟨hs0, htopEq⟩ := hsmall hle64
    have hshift : dyadicVal (z.natAbs : Int) e =
        dyadicVal (top.toNat : Int) (e + (bl : Int) - 64) := by
      have h := (dyadicVal_shift_left z.natAbs (64 - bl) e).symm
      rw [← htopEq, int_sub_64_sub hle64] at h; exact h
    have hmShift : dyadicVal (m : Int) (e + (bl : Int) - 30) =
        dyadicVal ((m * 2 ^ 34 : Nat) : Int) (e + (bl : Int) - 64) := by
      have h := (dyadicVal_shift_left m 34 (e + (bl : Int) - 30)).symm; rwa [int_sub30_sub34] at h
    have hm1Shift : dyadicVal ((m + 1 : Nat) : Int) (e + (bl : Int) - 30) =
        dyadicVal (((m + 1) * 2 ^ 34 : Nat) : Int) (e + (bl : Int) - 64) := by
      have h := (dyadicVal_shift_left (m + 1) 34 (e + (bl : Int) - 30)).symm
      rwa [int_sub30_sub34] at h
    rw [hshift, hmShift, hm1Shift]
    refine ⟨hmLo, hmHi, dyadicVal_mono_mant (Int.ofNat_le.mpr (htdm ▸ Nat.le_add_right _ _)) _,
      ?_, ?_⟩
    · intro _; rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
      have hltM : top.toNat < (m + 1) * 2 ^ 34 := by
        rw [htdm, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left htrLt _
      exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hltM))
        (Rat.zpow_pos (d_true rfl))
    · intro hnr
      have ht0 : top.toNat % 2 ^ 34 = 0 := Decidable.byContradiction fun h => hnr (Or.inl h)
      congr 1; rw [htdm, ht0, Nat.add_zero]
  · have hgt64 : 64 < bl := Nat.not_le.mp hle64; obtain ⟨htopEq, hstIff⟩ := hbig hgt64
    let low := z.natAbs % 2 ^ (bl - 64)
    have hlowLt : low < 2 ^ (bl - 64) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hzDecomp : z.natAbs = m * 2 ^ (bl - 30) +
        ((top.toNat % 2 ^ 34) * 2 ^ (bl - 64) + low) := by
      have h1 := (Nat.div_add_mod z.natAbs (2 ^ (bl - 64))).symm
      rw [Nat.mul_comm, ← htopEq, htdm, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
        nat_34_add_sub64 hgt64, Nat.add_assoc] at h1
      exact h1
    have hremLt : (top.toNat % 2 ^ 34) * 2 ^ (bl - 64) + low < 2 ^ (bl - 30) := by
      rw [← nat_34_add_sub64 hgt64, Nat.pow_add]; exact nat_add_mul_lt_mul hlowLt htrLt
    have hmShift : dyadicVal (m : Int) (e + (bl : Int) - 30) =
        dyadicVal ((m * 2 ^ (bl - 30) : Nat) : Int) e := by
      have h := (dyadicVal_shift_left m (bl - 30) (e + (bl : Int) - 30)).symm
      rwa [int_add_bl_sub30_cancel e hgt64] at h
    have hm1Shift : dyadicVal ((m + 1 : Nat) : Int) (e + (bl : Int) - 30) =
        dyadicVal (((m + 1) * 2 ^ (bl - 30) : Nat) : Int) e := by
      have h := (dyadicVal_shift_left (m + 1) (bl - 30) (e + (bl : Int) - 30)).symm
      rwa [int_add_bl_sub30_cancel e hgt64] at h
    rw [hmShift, hm1Shift]
    refine ⟨hmLo, hmHi, dyadicVal_mono_mant (Int.ofNat_le.mpr (hzDecomp ▸ Nat.le_add_right _ _)) _,
      ?_, ?_⟩
    · intro _; rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
      have hltM : z.natAbs < (m + 1) * 2 ^ (bl - 30) := by
        rw [hzDecomp, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hremLt _
      exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hltM))
        (Rat.zpow_pos (d_true rfl))
    · intro hnr
      have ht0 : top.toNat % 2 ^ 34 = 0 := Decidable.byContradiction fun h => hnr (Or.inl h)
      have hs0 : sticky = 0#64 := Decidable.byContradiction fun h => hnr (Or.inr h)
      have hlow0 : low = 0 := hstIff.mp hs0
      congr 1; rw [hzDecomp, ht0, hlow0]; simp

/-- Exact `Rat.floor` sandwich characterization. -/
theorem rat_floor_eq_iff (q : Rat) (k : Int) :
    q.floor = k ↔ (k : Rat) ≤ q ∧ q < ((k + 1 : Int) : Rat) := by
  have hfl : q.floor = q.num.ediv (q.den : Int) := by
    unfold Rat.floor
    by_cases h1 : q.den = 1
    · simp only [h1, ↓reduceIte, Int.ofNat_one]; exact (Int.ediv_one q.num).symm
    · simp only [h1, ↓reduceIte]; rfl
  have hdPos : (0 : Int) < (q.den : Int) := Int.ofNat_lt.mpr q.den_pos
  have hleI : (k : Rat) ≤ q ↔ k * (q.den : Int) ≤ q.num := by
    rw [Rat.le_iff, Rat.num_intCast, Rat.den_intCast]; simp
  have hltI : q < ((k + 1 : Int) : Rat) ↔ q.num < (k + 1) * (q.den : Int) := by
    rw [Rat.lt_iff, Rat.num_intCast, Rat.den_intCast]; simp
  rw [hfl, hleI, hltI]
  have hdm : q.num.ediv (q.den : Int) * (q.den : Int) + q.num.emod (q.den : Int) = q.num := by
    rw [Int.mul_comm]; exact Int.mul_ediv_add_emod q.num (q.den : Int)
  have hleQ : q.num.ediv (q.den : Int) * (q.den : Int) ≤ q.num :=
    calc q.num.ediv (q.den : Int) * (q.den : Int)
        ≤ q.num.ediv (q.den : Int) * (q.den : Int) + q.num.emod (q.den : Int) :=
          Int.le_add_of_nonneg_right (Int.emod_nonneg q.num (Int.ne_of_gt hdPos))
      _ = q.num := hdm
  have hltQ : q.num < q.num.ediv (q.den : Int) * (q.den : Int) + (q.den : Int) :=
    calc q.num = q.num.ediv (q.den : Int) * (q.den : Int) + q.num.emod (q.den : Int) := hdm.symm
      _ < q.num.ediv (q.den : Int) * (q.den : Int) + (q.den : Int) :=
          Int.add_lt_add_left (Int.emod_lt_of_pos q.num hdPos) _
  constructor
  · rintro rfl; rw [Int.add_mul, Int.one_mul]; exact ⟨hleQ, hltQ⟩
  · rintro ⟨h1, h2⟩
    refine Int.le_antisymm (Decidable.byContradiction fun hgt => ?_)
      (Decidable.byContradiction fun hlt => ?_)
    · have h := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr (Int.not_le.mp hgt))
        (Int.le_of_lt hdPos)
      exact Int.not_lt.mpr (Int.le_trans h hleQ) h2
    · have h := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr (Int.not_le.mp hlt))
        (Int.le_of_lt hdPos)
      rw [Int.add_mul, Int.one_mul] at h; exact Int.not_lt.mpr (Int.le_trans h h1) hltQ

theorem dyadicVal_floor_neg_exp (z : Int) (sh : Nat) :
    (dyadicVal z (-(sh : Int))).floor = z.ediv ((2 ^ sh : Nat) : Int) := by
  apply (rat_floor_eq_iff _ _).mpr
  let d : Int := ((2 ^ sh : Nat) : Int); have hdPos : 0 < d := Int.ofNat_lt.mpr (Nat.two_pow_pos sh)
  have hdNe : d ≠ 0 := Int.ne_of_gt hdPos
  have hdm' : z.ediv d * d + z.emod d = z := by rw [Int.mul_comm]; exact Int.mul_ediv_add_emod z d
  have hloI : z.ediv d * d ≤ z :=
    calc z.ediv d * d ≤ z.ediv d * d + z.emod d :=
          Int.le_add_of_nonneg_right (Int.emod_nonneg z hdNe)
      _ = z := hdm'
  have hhiI : z < (z.ediv d + 1) * d := by
    rw [Int.add_mul, Int.one_mul]; exact calc z = z.ediv d * d + z.emod d := hdm'.symm
      _ < z.ediv d * d + d := Int.add_lt_add_left (Int.emod_lt_of_pos z hdPos) _
  have hdR : (d : Rat) = (2 : Rat) ^ (sh : Int) := by
    dsimp only [d]; rw [Rat.zpow_natCast, Rat.intCast_natCast, Rat.natCast_pow]; rfl
  have hdRpos : (0 : Rat) < (2 : Rat) ^ (sh : Int) := Rat.zpow_pos (d_true rfl)
  rw [dyadicVal_eq_mul_zpow, Rat.zpow_neg, ← Rat.div_def]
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
    let r := Nat.sqrt u; let nxt := (s + u / s) / 2
    r ≤ nxt ∧
    (nxt < s → r < s ∧ nxt - r ≤ (s - r) / 2 ∧ natBitLen (nxt - r) < natBitLen (s - r)) ∧
    (s ≤ nxt → r ≤ s → s = r) := by
  dsimp only; have _ := hu; let r := Nat.sqrt u; let q := u / s
  let nxt := (s + q) / 2; have hrSq : r * r ≤ u := Nat.sqrt_le u
  have huLt : u < (r + 1) * (r + 1) := Nat.lt_succ_sqrt u
  have hrLeNxt : r ≤ nxt := by
    refine Decidable.byContradiction fun hle => ?_
    have hlt : nxt + 1 ≤ r := Nat.succ_le_of_lt (Nat.not_le.mp hle)
    have hsq1 : (nxt + 1) * (nxt + 1) ≤ u := Nat.le_trans (Nat.mul_le_mul hlt hlt) hrSq
    have h2nxt : s + q + 1 ≤ 2 * (nxt + 1) := by
      have hdm := Nat.div_add_mod (s + q) 2
      have hm : (s + q) % 2 + 1 ≤ 2 := Nat.succ_le_of_lt (Nat.mod_lt _ (d_true rfl))
      rw [Nat.mul_add, Nat.mul_one]
      exact calc s + q + 1 = (2 * nxt + (s + q) % 2) + 1 := by rw [hdm]
        _ = 2 * nxt + ((s + q) % 2 + 1) := Nat.add_assoc _ _ _
        _ ≤ 2 * nxt + 2 := Nat.add_le_add_left hm _
    have h4sq : (s + q + 1) * (s + q + 1) ≤ 4 * ((nxt + 1) * (nxt + 1)) := by
      have h4 : 2 * (nxt + 1) * (2 * (nxt + 1)) = 4 * ((nxt + 1) * (nxt + 1)) := by
        rw [Nat.mul_assoc 2, Nat.mul_left_comm (nxt + 1) 2, ← Nat.mul_assoc 2 2]
      exact h4 ▸ Nat.mul_le_mul h2nxt h2nxt
    have hamgm : 4 * s * (q + 1) ≤ (s + q + 1) * (s + q + 1) := by
      have hsq : 0 ≤ ((s : Int) - ((q + 1 : Nat) : Int)) * ((s : Int) - ((q + 1 : Nat) : Int)) := by
        by_cases h : 0 ≤ (s : Int) - ((q + 1 : Nat) : Int)
        · exact Int.mul_nonneg h h
        · have hn : 0 ≤ -((s : Int) - ((q + 1 : Nat) : Int)) :=
            Int.le_of_lt (Int.neg_pos.mpr (Int.not_le.mp h))
          have h' := Int.mul_nonneg hn hn; rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h'
      have hexp : (((s + q + 1) * (s + q + 1) : Nat) : Int) - ((4 * s * (q + 1) : Nat) : Int) =
          ((s : Int) - ((q + 1 : Nat) : Int)) * ((s : Int) - ((q + 1 : Nat) : Int)) := by
        have hx : ((s + q + 1 : Nat) : Int) = (s : Int) + ((q + 1 : Nat) : Int) := by
          rw [Nat.add_assoc, Int.natCast_add]
        rw [Int.natCast_mul, hx, Int.natCast_mul, Int.natCast_mul]
        let a : Int := s; let b : Int := ((q + 1 : Nat) : Int)
        change (a + b) * (a + b) - 4 * a * b = (a - b) * (a - b)
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.mul_comm b a]
        have h4ab : 4 * a * b = a * b + a * b + a * b + a * b := by
          rw [Int.mul_assoc]; simp only [show (4 : Int) = 1 + 1 + 1 + 1 from rfl, Int.add_mul,
            Int.one_mul]
        rw [h4ab]; simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
        calc a * a + a * b + (a * b + b * b) + (-(a * b) + -(a * b) + -(a * b) + -(a * b))
            = (a * a + -(a * b) + (-(a * b) + b * b)) +
                ((a * b + -(a * b)) + (a * b + -(a * b))) := by ac_rfl
          _ = a * a + -(a * b) + (-(a * b) + b * b) := by
              rw [Int.add_right_neg, Int.add_zero, Int.add_zero]
      exact Int.ofNat_le.mp (Int.sub_nonneg.mp (hexp.symm ▸ hsq))
    have hdivGt : u < s * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.div_add_mod u s]
      exact Nat.add_lt_add_left (Nat.mod_lt u hs) _
    have h4u : 4 * s * u < 4 * s * (s * (q + 1)) :=
      Nat.mul_lt_mul_of_pos_left hdivGt (Nat.mul_pos (d_true rfl) hs)
    have h4u2 : 4 * s * (s * (q + 1)) ≤ 4 * s * u := by
      have hm1 := Nat.mul_le_mul_left s (Nat.le_trans h4sq (Nat.mul_le_mul_left 4 hsq1))
      have hm2 := Nat.mul_le_mul_left s hamgm
      have h1 : 4 * s * (s * (q + 1)) = s * (4 * s * (q + 1)) := by
        rw [Nat.mul_left_comm (4 * s) s, Nat.mul_assoc]
      have h2 : s * (4 * u) = 4 * s * u := by rw [← Nat.mul_assoc, Nat.mul_comm s 4]
      exact h1 ▸ h2 ▸ Nat.le_trans hm2 hm1
    exact Nat.not_lt.mpr h4u2 h4u
  refine ⟨hrLeNxt, ?_, ?_⟩
  · intro hlt; have hrLtS : r < s := Nat.lt_of_le_of_lt hrLeNxt hlt
    have hqLeR : q ≤ r := Decidable.byContradiction fun hgt => by
      have h1 := Nat.succ_le_of_lt (Nat.not_le.mp hgt); have h2 := Nat.succ_le_of_lt hrLtS
      exact Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul h2 h1) (Nat.mul_div_le u s)) huLt
    have hhalf : nxt - r ≤ (s - r) / 2 := by
      have hle1 : s + q ≤ s + r := Nat.add_le_add_left hqLeR s
      have h2 : s + r = (s - r) + 2 * r := by
        rw [Nat.two_mul, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hrLtS)]
      have hdiv : nxt ≤ (s - r) / 2 + r := by
        have h := Nat.div_le_div_right (c := 2) hle1
        rw [h2, Nat.mul_comm 2 r, Nat.add_mul_div_right _ _ (d_true rfl)] at h; exact h
      exact Nat.sub_le_of_le_add hdiv
    have hblLt : natBitLen (nxt - r) < natBitLen (s - r) := by
      have hpos : s - r ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hrLtS)
      have hblEq : natBitLen (s - r) = 1 + natBitLen ((s - r) / 2) := by
        conv => lhs; unfold natBitLen; simp [hpos]
      rw [hblEq, Nat.add_comm 1]; exact Nat.lt_succ_of_le (natBitLen_mono hhalf)
    exact ⟨hrLtS, hhalf, hblLt⟩
  · intro hge hrLeS
    have hqGeS : s ≤ q := by
      have hdm := Nat.div_add_mod (s + q) 2; have h1 : 2 * s ≤ 2 * nxt := Nat.mul_le_mul_left 2 hge
      have h2 : 2 * nxt ≤ s + q := hdm ▸ Nat.le_add_right _ _; rw [Nat.two_mul] at h1
      exact Nat.le_of_add_le_add_left (Nat.le_trans h1 h2)
    have hsqLe : s * s ≤ u := Nat.le_trans (Nat.mul_le_mul_left s hqGeS) (Nat.mul_div_le u s)
    exact Nat.le_antisymm (Decidable.byContradiction fun hgt =>
      Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul (Nat.succ_le_of_lt (Nat.not_le.mp hgt))
        (Nat.succ_le_of_lt (Nat.not_le.mp hgt))) hsqLe) huLt) hrLeS

theorem newton_sqrt_init_bounds {u : Nat} (hu : 1 ≤ u) :
    let k := (natBitLen u + 1) / 2; let s0 := 2 ^ k; let r := Nat.sqrt u
    1 ≤ s0 ∧ r ≤ s0 ∧ natBitLen (s0 - r) ≤ k := by
  dsimp only; let k := (natBitLen u + 1) / 2; let s0 := 2 ^ k; let r := Nat.sqrt u
  obtain ⟨hlo, hhi⟩ := natBitLen_bounds (Nat.ne_of_gt hu)
  have hkPos : 1 ≤ k := Nat.div_pos (Nat.add_le_add_right (natBitLen_pos hu) 1) (d_true rfl)
  have hs0Pos : 1 ≤ s0 := Nat.one_le_two_pow
  have h2kGe : natBitLen u ≤ 2 * k := by
    have hdm := Nat.div_add_mod (natBitLen u + 1) 2
    have hm : (natBitLen u + 1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (d_true rfl))
    exact Nat.le_of_add_le_add_right
      (Nat.le_trans (Nat.le_of_eq hdm.symm) (Nat.add_le_add_left hm _))
  have huLtSq : u < s0 * s0 := by
    have heq : s0 * s0 = 2 ^ (2 * k) := by dsimp only [s0]; rw [← Nat.pow_add, ← Nat.two_mul]
    rw [heq]; exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (d_true rfl) h2kGe)
  have hrLe : r ≤ s0 := Decidable.byContradiction fun hgt =>
    Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt (Nat.not_le.mp hgt))
      (Nat.le_of_lt (Nat.not_le.mp hgt))) (Nat.sqrt_le u)) huLtSq
  have hrGe : 2 ^ (k - 1) ≤ r := by
    have h2k1 : (k - 1) + (k - 1) ≤ natBitLen u - 1 := by
      have h1 : 2 * k ≤ natBitLen u + 1 := Nat.mul_div_le (natBitLen u + 1) 2
      have h2 : (k - 1) + (k - 1) + 2 = 2 * k := by
        rw [← Nat.two_mul, show 2 = 2 * 1 from rfl, ← Nat.mul_add, Nat.sub_add_cancel hkPos]
      have h3 : (k - 1) + (k - 1) + 1 ≤ natBitLen u :=
        Nat.le_of_add_le_add_right (Nat.le_trans (Nat.le_of_eq h2) h1)
      exact Nat.le_sub_of_add_le h3
    have hsq : 2 ^ (k - 1) * 2 ^ (k - 1) ≤ u := by
      rw [← Nat.pow_add]; exact Nat.le_trans (Nat.pow_le_pow_right (d_true rfl) h2k1) hlo
    exact Decidable.byContradiction fun hlt =>
      Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul (Nat.succ_le_of_lt (Nat.not_le.mp hlt))
        (Nat.succ_le_of_lt (Nat.not_le.mp hlt))) hsq) (Nat.lt_succ_sqrt u)
  have hdiffLt : s0 - r < 2 ^ k :=
    Nat.sub_lt (Nat.two_pow_pos k) (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hrGe)
  exact ⟨hs0Pos, hrLe, natBitLen_le_iff.mpr hdiffLt⟩

private theorem creal_le_of_sq_le {a b : CReal} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact h
  · by_cases heq : a = b
    · rw [heq]; exact CReal.le_refl _
    · have hlt : b < a := (CReal.lt_iff b a).mpr ⟨h, fun hle => heq (CReal.le_antisymm hle h)⟩
      have haPos : (0 : CReal) < a := creal_lt_of_le_of_lt hb hlt
      have h1 := CReal.mul_le_mul_of_nonneg_right h hb
      have h2 := CReal.mul_lt_mul_of_pos_left hlt haPos
      exact absurd (creal_lt_of_le_of_lt h1 h2) (creal_not_lt_of_le hsq)

/-- Exact `CReal` square-root enclosure from integer Newton sqrt `s^2 ≤ u < (s + 1)^2`. -/
theorem arf_sqrt_real_covers {u s : Nat} {re : Int} {vr : ArfVal} {ernd esq err : Option Rat}
    (hs_sq : s * s ≤ u) (hu_lt : u < (s + 1) * (s + 1))
    (hrnd : ArfRatErrCovers (dyadicVal (s : Int) re) vr ernd)
    (hesq : if s * s = u then esq = some 0 else magLe (some (dyadicVal 1 re)) esq)
    (hadd : magLe (magAddOpt ernd esq) err) :
    ArfRealErrCovers (cSqrt (CReal.ofRat (dyadicVal (u : Int) (2 * re)))) vr err := by
  cases vr with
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
          simp only [magAddOpt, magLe] at hadd; obtain ⟨hrndNn, hrndLo, hrndHi⟩ := hrnd
          let q : Rat := dyadicVal (u : Int) (2 * re); let a : Rat := dyadicVal (s : Int) re
          let b : Rat := dyadicVal ((s + 1 : Nat) : Int) re
          have hqNn : (0 : Rat) ≤ q := dyadicVal_nonneg (Int.natCast_nonneg _) _
          have haNn : (0 : Rat) ≤ a := dyadicVal_nonneg (Int.natCast_nonneg _) _
          have hbNn : (0 : Rat) ≤ b := dyadicVal_nonneg (Int.natCast_nonneg _) _
          have hcsNn : (0 : CReal) ≤ cSqrt (CReal.ofRat q) := cSqrt_nonneg _
          have hcsSq : cSqrt (CReal.ofRat q) * cSqrt (CReal.ofRat q) = CReal.ofRat q :=
            cSqrt_mul_self ((CReal.ofRat_le_iff 0 q).mpr hqNn)
          have haSq : a * a ≤ q := by
            dsimp only [a, q]; rw [dyadicVal_mul, ← Int.two_mul]
            exact dyadicVal_mono_mant (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hs_sq) _
          have hbSq : q ≤ b * b := by
            dsimp only [b, q]; rw [dyadicVal_mul, ← Int.two_mul]
            exact dyadicVal_mono_mant
              (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr (Nat.le_of_lt hu_lt)) _
          have haLeSqrt : CReal.ofRat a ≤ cSqrt (CReal.ofRat q) :=
            creal_le_of_sq_le ((CReal.ofRat_le_iff 0 a).mpr haNn) hcsNn
              (by rw [hcsSq, ← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr haSq)
          have hsqrtLeB : cSqrt (CReal.ofRat q) ≤ CReal.ofRat b :=
            creal_le_of_sq_le hcsNn ((CReal.ofRat_le_iff 0 b).mpr hbNn)
              (by rw [hcsSq, ← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hbSq)
          by_cases hExact : s * s = u
          · simp only [hExact, ↓reduceIte, Option.some.injEq] at hesq
            subst hesq; rw [Rat.add_zero] at hadd
            have haEqQ : a * a = q := by
              dsimp only [a, q]; rw [dyadicVal_mul, ← Int.two_mul, ← Int.natCast_mul, hExact]
            have hsqrtEq : cSqrt (CReal.ofRat q) = CReal.ofRat a :=
              CReal.le_antisymm (creal_le_of_sq_le hcsNn ((CReal.ofRat_le_iff 0 a).mpr haNn)
                (by rw [hcsSq, ← CReal.ofRat_mul, haEqQ]; exact CReal.le_refl _)) haLeSqrt
            refine ⟨Rat.le_trans hrndNn hadd, ?_, ?_⟩
            · rw [hsqrtEq, CReal.ofRat_le_iff]
              exact Rat.le_trans (rat_sub_le_sub Rat.le_refl hadd) hrndLo
            · rw [hsqrtEq, CReal.ofRat_le_iff]
              exact Rat.le_trans hrndHi (rat_add_le_add Rat.le_refl hadd)
          · simp only [hExact, ↓reduceIte, magLe] at hesq
            have hd1Nn : 0 ≤ dyadicVal 1 re := dyadicVal_nonneg (d_true rfl) _
            have hrSqNn : 0 ≤ rSq := Rat.le_trans hd1Nn hesq
            have hbEq : b = a + dyadicVal 1 re := by
              dsimp only [a, b]; rw [dyadicVal_add_same_exp]; congr 1
            have hleErr : rRnd ≤ rErr := by
              have h0 : rRnd ≤ rRnd + rSq := by
                simpa only [Rat.add_zero] using rat_add_le_add (Rat.le_refl (a := rRnd)) hrSqNn
              exact Rat.le_trans h0 hadd
            refine ⟨Rat.le_trans hrndNn hleErr, ?_, ?_⟩
            · exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr
                (Rat.le_trans (rat_sub_le_sub Rat.le_refl hleErr) hrndLo)) haLeSqrt
            · have hbLe : b ≤ m + rErr := by
                rw [hbEq]; have h := rat_add_le_add hrndHi hesq
                rw [Rat.add_assoc] at h; exact Rat.le_trans h (rat_add_le_add Rat.le_refl hadd)
              exact CReal.le_trans hsqrtLeB ((CReal.ofRat_le_iff _ _).mpr hbLe)
  | _ => trivial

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
    fperm ht
  obtain ⟨hok0, hm1'⟩ := store_cell64 mant h0
  have h1 : (cell64 (p + 8#64) w1 ⋆ (cell64 p mant ⋆ cell64 (p + 16#64) w2 ⋆ R))
      (storeMem m i64 p mant) := fperm% hm1'
  obtain ⟨hok1, hm2'⟩ := store_cell64 exp h1
  have h2 : (cell64 (p + 16#64) w2 ⋆ (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ R))
      (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) := fperm% hm2'
  obtain ⟨hok2, hm3'⟩ := store_cell64 spec h2
  have hback : ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R)
      (storeMem (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) i64 (p + 16#64) spec) :=
    fperm% hm3'
  have hld : loadVal
      (storeMem (storeMem (storeMem m i64 p mant) i64 (p + 8#64) exp) i64 (p + 16#64) spec)
      i64 p = some mant := loadVal_cell64 (fperm% hback)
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
  have hld0 : loadVal m i64 p = some mant := loadVal_cell64 (fperm% h0)
  have hld1 : loadVal m i64 (p + 8#64) = some exp := loadVal_cell64 (fperm% h0)
  have hld2 : loadVal m i64 (p + 16#64) = some spec := loadVal_cell64 (fperm% h0)
  exact ⟨mant, exp, spec, hwf, hld0, hld1, hld2,
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hm1⟩, hm2⟩⟩

theorem arfAt_to_slot {st : PoolState} {p : BitVec 64} {v : ArfVal} {m : Mem 64}
    (hm : ArfAt st p v m) : ArfSlot p m := by obtain ⟨a, b, c, _, h⟩ := hm; exact ⟨a, b, c, h⟩
theorem magAt_to_slot {p : BitVec 64} {v : Option Rat} {m : Mem 64}
    (hm : MagAt p v m) : MagSlot p m := by obtain ⟨a, b, _, _, h⟩ := hm; exact ⟨a, b, h⟩
theorem arfLimbsLe_of_denotes {st : PoolState} {m : Mem 64} {p mant : BitVec 64}
    {z : Int} {b : Nat} (hld : loadVal m i64 p = some mant)
    (hden : BigInt.Denotes st mant z) (hle : biLimbs z ≤ b) : ArfLimbsLe st m p b := by
  intro m' hm' z' hz'; cases Option.some.inj (hm'.symm.trans hld)
  rwa [BigInt.Denotes.eq_unique hz' hden]
theorem arfLimbsLe_of_one {st : PoolState} {m : Mem 64} {p : BitVec 64} {b : Nat}
    (hld : loadVal m i64 p = some 1#64) : ArfLimbsLe st m p b :=
  arfLimbsLe_of_denotes hld (BigInt.Denotes.zero st) (by rw [biLimbs_zero]; exact Nat.zero_le b)
theorem arfLimbsLe_extract {st : PoolState} {m : Mem 64} {p mant : BitVec 64}
    {z : Int} {b : Nat} (hb : ArfLimbsLe st m p b)
    (hld : loadVal m i64 p = some mant) (hden : BigInt.Denotes st mant z) : biLimbs z ≤ b :=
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
    exact arfLimbsLe_of_denotes hld' (BigInt.Denotes.mono hExt hden) (hb mant hld z hden)
  | posInf | negInf | nan => obtain ⟨_, rfl, _⟩ := hw; exact arfLimbsLe_of_one hld'
theorem region8_to_cell64 {p : BitVec 64} {m : Mem 64} (hm : region p 8 m) :
    ∃ w : BitVec 64, cell64 p w m := region_to_cell_bits (b := 8) hm
theorem cell64_to_region8 {p w : BitVec 64} {m : Mem 64} (hm : cell64 p w m) : region p 8 m :=
  cell_to_region (b := 8) hm
theorem region16_to_magSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) : MagSlot p m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (d_true rfl)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨w0, hw0⟩ := region8_to_cell64 h1; obtain ⟨w1, hw1⟩ := region8_to_cell64 h2
  exact ⟨w0, w1, sep_iff.mpr ⟨m1, m2, hu, hd, hw0, hw1⟩⟩
theorem magSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : MagSlot p m) : region p 16 m := by
  obtain ⟨w0, w1, h⟩ := hm; obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (d_true rfl)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region8 h1, cell64_to_region8 h2⟩
theorem region24_to_arfSlot {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) : ArfSlot p m := by
  rw [show (24 : Nat) = 8 + 16 from rfl, region_split (d_true rfl)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨w0, hw0⟩ := region8_to_cell64 h1; obtain ⟨w1, w2, h23⟩ := region16_to_magSlot h2
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; congr 1] at h23
  exact ⟨w0, w1, w2, sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, hw0, h23⟩) (by ac_rfl)⟩
theorem arfSlot_to_region24 {p : BitVec 64} {m : Mem 64} (hm : ArfSlot p m) : region p 24 m := by
  obtain ⟨w0, w1, w2, h⟩ := hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (fperm% h :
    (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2)) m)
  rw [show p + 16#64 = p + 8#64 + 8#64 by rw [BitVec.add_assoc]; congr 1] at h2
  rw [show (24 : Nat) = 8 + 16 from rfl, region_split (d_true rfl)]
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
  let sh := natBitLen z.natAbs - prec; have hshPos : 1 ≤ sh := Nat.sub_pos_of_lt hbl
  have hzLt : z.natAbs < 2 ^ natBitLen z.natAbs := natBitLen_lt_pow z.natAbs
  have hpow : 2 ^ natBitLen z.natAbs = 2 ^ prec * 2 ^ sh := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hbl)]
  have hqNe : q.natAbs ≠ 0 := fun h0 => by
    rw [h0, natBitLen_zero] at hqGt; exact Nat.not_lt_zero prec hqGt
  have hqGe : 2 ^ prec ≤ q.natAbs :=
    Nat.le_trans (Nat.pow_le_pow_right (d_true rfl) (Nat.le_sub_one_of_lt hqGt))
      (natBitLen_bounds hqNe).1
  have hqPos : 1 ≤ q.natAbs := Nat.pos_of_ne_zero hqNe
  have h2qPos : 1 ≤ 2 * q.natAbs := Nat.le_trans hqPos (Nat.le_mul_of_pos_left _ (d_true rfl))
  have hqLe : q.natAbs ≤ 2 ^ prec := by
    refine Decidable.byContradiction fun hgt => ?_
    have hge1 : 2 ^ prec + 1 ≤ q.natAbs := Nat.succ_le_of_lt (Nat.not_le.mp hgt)
    have h2q1 : 2 * 2 ^ prec + 1 ≤ 2 * q.natAbs - 1 := by
      have hm := Nat.mul_le_mul_left 2 hge1; rw [Nat.mul_add, Nat.mul_one] at hm
      exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact hm)
    have h2q : (2 * 2 ^ prec + 1) * 2 ^ sh ≤ (2 * q.natAbs - 1) * 2 ^ sh :=
      Nat.mul_le_mul_right _ h2q1
    have h2z : 2 * z.natAbs < 2 * (2 ^ prec * 2 ^ sh) := by
      rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left hzLt (d_true rfl)
    have hSpos : (0 : Int) < ((2 ^ sh : Nat) : Int) := Int.ofNat_lt.mpr (Nat.two_pow_pos sh)
    have h2qm1Pos : (0 : Int) < ((2 * q.natAbs - 1 : Nat) : Int) :=
      Int.ofNat_lt.mpr (Nat.sub_pos_of_lt
        (Nat.lt_of_lt_of_le (d_true rfl) (Nat.mul_le_mul_left 2 hqPos)))
    have habs : (2 * q.natAbs - 1) * 2 ^ sh ≤ 2 * z.natAbs := by
      by_cases hq0 : q < 0
      · have h1 : (2 * q + 1) * ((2 ^ sh : Nat) : Int) =
            -((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) := by
          congr 1; rw [Int.ofNat_sub h2qPos, Int.natCast_mul, int_natAbs_of_neg hq0,
            Int.mul_neg, Int.natCast_one, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.neg_neg]
          rfl
        rw [h1, Int.neg_mul] at hhi
        have h2zNeg : 2 * z < 0 :=
          Int.lt_of_le_of_lt hhi (Int.neg_neg_of_pos (Int.mul_pos h2qm1Pos hSpos))
        have hzNeg : z < 0 := Decidable.byContradiction fun hnn =>
          Int.not_le.mpr h2zNeg (Int.mul_nonneg (d_true rfl) (Int.not_lt.mp hnn))
        have hnat : ((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) ≤
            2 * (z.natAbs : Int) := by
          rw [int_natAbs_of_neg hzNeg, Int.mul_neg]
          have := Int.neg_le_neg hhi; rwa [Int.neg_neg] at this
        exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using hnat)
      · have h1 : (2 * q - 1) * ((2 ^ sh : Nat) : Int) =
            ((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) := by
          congr 1; rw [Int.ofNat_sub h2qPos, Int.natCast_mul, int_natAbs_of_not_lt hq0,
            Int.natCast_one]; rfl
        rw [h1] at hlo
        have h2zPos : 0 < 2 * z := Int.lt_of_lt_of_le (Int.mul_pos h2qm1Pos hSpos) hlo
        have hzNn : ¬ z < 0 := fun hlt =>
          Int.not_le.mpr (Int.mul_neg_of_pos_of_neg (d_true rfl) hlt) (Int.le_of_lt h2zPos)
        have hnat : ((2 * q.natAbs - 1 : Nat) : Int) * ((2 ^ sh : Nat) : Int) ≤
            2 * (z.natAbs : Int) := by rwa [int_natAbs_of_not_lt hzNn]
        exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using hnat)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h2q
    have hlt := Nat.lt_of_le_of_lt (Nat.le_trans h2q habs) h2z
    exact Nat.not_le.mpr hlt (Nat.le_add_right _ _)
  have hqEq : q.natAbs = 2 ^ prec := Nat.le_antisymm hqLe hqGe
  have hpowP : 2 ^ prec = 2 ^ (prec - 1) * 2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hprec]
    exact Nat.pow_succ ..
  have hhalf : q.natAbs / 2 = 2 ^ (prec - 1) := by
    rw [hqEq, hpowP, Nat.mul_div_cancel _ (d_true rfl)]
  have htdAbs : (q.tdiv 2).natAbs = 2 ^ (prec - 1) := by rw [Int.natAbs_tdiv]; exact hhalf
  have h2td : 2 * q.tdiv 2 = q := by
    have heven : q.natAbs % 2 = 0 := by rw [hqEq, hpowP, Nat.mul_mod_left]
    cases hqC : q with
    | ofNat m =>
      rw [hqC] at heven; change m % 2 = 0 at heven; change 2 * ((m / 2 : Nat) : Int) = (m : Int)
      have hdm := Nat.div_add_mod m 2; rw [heven, Nat.add_zero] at hdm
      rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_mul, hdm]
    | negSucc m =>
      rw [hqC] at heven; simp only [Int.natAbs_negSucc] at heven
      change 2 * -(((m + 1) / 2 : Nat) : Int) = Int.negSucc m
      have hdm := Nat.div_add_mod (m + 1) 2; rw [heven, Nat.add_zero] at hdm
      rw [Int.mul_neg, show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_mul, hdm]; rfl
  have hblHalf : natBitLen (q.tdiv 2).natAbs = prec := by
    rw [htdAbs]
    apply natBitLen_eq_of_bounds hprec (Nat.le_refl _)
    rw [hpowP, Nat.mul_two]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have hne0 : q.tdiv 2 ≠ 0 := fun h0 => by
    rw [h0, Int.natAbs_zero] at htdAbs; exact Nat.ne_of_gt (Nat.two_pow_pos (prec - 1)) htdAbs.symm
  exact ⟨hqEq, h2td, hblHalf, hne0⟩

/-- Rounding a nonzero `|z| ≥ 2^(prec - 1) * 2^sh` via `ARF_RND_NEAR` always yields `q ≠ 0`. -/
theorem arf_round_near_ne_zero {z q : Int} {prec : Nat} (hprec : 1 ≤ prec)
    (hbl : prec < natBitLen z.natAbs)
    (hlo : (2 * q - 1) * ((2 ^ (natBitLen z.natAbs - prec) : Nat) : Int) ≤ 2 * z)
    (hhi : 2 * z ≤ (2 * q + 1) * ((2 ^ (natBitLen z.natAbs - prec) : Nat) : Int)) :
    q ≠ 0 := by
  intro hq0; subst hq0; let sh := natBitLen z.natAbs - prec
  have hzNe : z.natAbs ≠ 0 := fun h0 => by
    rw [h0, natBitLen_zero] at hbl; exact Nat.not_lt_zero prec hbl
  have hzGe : 2 ^ (natBitLen z.natAbs - 1) ≤ z.natAbs := (natBitLen_bounds hzNe).1
  have hpow : 2 ^ sh ≤ 2 ^ (natBitLen z.natAbs - 1) :=
    Nat.pow_le_pow_right (d_true rfl) (Nat.sub_le_sub_left hprec _)
  simp only [Int.mul_zero, Int.zero_sub, Int.zero_add, Int.neg_mul, Int.one_mul] at hlo hhi
  have habs : 2 * z.natAbs ≤ 2 ^ sh := by
    dsimp only [sh] at *
    by_cases hz : z < 0
    · have h1 := Int.neg_le_neg hlo; rw [Int.neg_neg, ← Int.mul_neg, ← int_natAbs_of_neg hz] at h1
      exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using h1)
    · rw [← int_natAbs_of_not_lt hz] at hhi
      exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using hhi)
  have h2le : 2 * 2 ^ sh ≤ 2 ^ sh :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans hpow hzGe)) habs
  rw [Nat.two_mul] at h2le; exact Nat.not_le.mpr (Nat.lt_add_of_pos_left (Nat.two_pow_pos sh)) h2le

theorem cSqrt_zero_eq : cSqrt (CReal.ofRat 0) = CReal.ofRat 0 := by
  rcases CReal.mul_eq_zero_iff.mp (cSqrt_mul_self (CReal.le_refl (0 : CReal))) with h | h
  · exact h
  · exact h
theorem rat_num_div_den (q : Rat) : (q.num : Rat) / (q.den : Rat) = q := by
  rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
theorem bv64_arfExpBound_toInt : (288230376151711744 : BitVec 64).toInt = arfExpBound :=
  bv64_val_bound_toInt
theorem bv64_neg_arfExpBound_toInt :
    ((0 : BitVec 64) - 288230376151711744).toInt = -arfExpBound := bv64_val_neg_bound_toInt
theorem bv64_sdivDefined_two (a : BitVec 64) :
    sdivDefined a (BitVec.signExtend 64 (2 : BitVec 32)) = true := by
  rw [bv64_sext32_2]; unfold sdivDefined; have hne0 : ((2#64 : BitVec 64) != 0) = true := d_true rfl
  have hne1 : ((2#64 : BitVec 64) == BitVec.allOnes 64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_allOnes] at ht; exact absurd ht (d_true rfl)
  rw [hne0, hne1]; simp

/-! ## 6. Shared Pure Lemmas for `ArfOps` (Compare, Mag, Floor, Div, Sqrt) -/

theorem arfAt_unpack {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) :
    ∃ mant exp spec : BitVec 64, ArfWord.Wf st mant exp spec v ∧
      (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hwf, hm1⟩, hm2⟩ := sep_iff.mp hm
  exact ⟨mant, exp, spec, hwf, fperm% (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩ :
    ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R) m)⟩
theorem arfAt_pack {st : PoolState} {p mant exp spec : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st mant exp spec v) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R) m) :
    (ArfAt st p v ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (fperm% hm :
    ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hwf, hm1⟩, hm2⟩
theorem arfSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w0, w1, w2, hm1⟩, hm2⟩ := sep_iff.mp hm
  exact ⟨w0, w1, w2, fperm% (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩ :
    ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆ R) m)⟩

theorem arf_top64_rem_ne_zero_iff (top sticky : BitVec 64) :
    (((top &&& 0x3FFFFFFFF#64) ||| sticky) ≠ 0#64) ↔
      (top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64) := by
  have hmask : (top &&& 0x3FFFFFFFF#64).toNat = top.toNat % 2 ^ 34 := by
    rw [BitVec.toNat_and, show (0x3FFFFFFFF#64 : BitVec 64).toNat = 2 ^ 34 - 1 from d_true rfl,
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
  obtain ⟨_, _, hle, _, _⟩ := arf_top30_mag_bounds hz e h63 hsm hbg; rw [hmx, hmm] at hle
  apply Rat.lt_of_le_of_ne hle; intro heq
  have _ := hz; let bl := natBitLen z.natAbs; rw [dyadicVal_abs] at heq
  by_cases h64 : bl ≤ 64
  · obtain ⟨hs0, htopEq⟩ := hsm h64; have htdm := Nat.div_add_mod top.toNat (2 ^ 34)
    have hsh : dyadicVal (z.natAbs : Int) e = dyadicVal (top.toNat : Int) (me - 64) := by
      have h := (dyadicVal_shift_left z.natAbs (64 - bl) e).symm
      rw [← htopEq, int_sub_64_sub h64, hmx] at h; exact h
    have hmsh : dyadicVal (mm : Int) (me - 30) =
        dyadicVal ((mm * 2 ^ 34 : Nat) : Int) (me - 64) := by
      have h := (dyadicVal_shift_left mm 34 (me - 30)).symm; rwa [int_sub30_sub34] at h
    rw [hsh, hmsh, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow] at heq
    have hne2 : (2 : Rat) ^ (me - 64) ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (d_true rfl))
    have hmEq : mm * 2 ^ 34 = top.toNat := by
      apply Int.ofNat.inj; apply Rat.intCast_inj.mp
      have h1 := congrArg (· * ((2 : Rat) ^ (me - 64))⁻¹) heq
      rwa [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hne2, Rat.mul_one, Rat.mul_one] at h1
    rcases hrem with ht | hs
    · rw [hmm, Nat.mul_comm (2 ^ 34), hmEq] at htdm
      exact ht (Nat.add_left_cancel (htdm.trans (Nat.add_zero top.toNat).symm))
    · exact hs hs0
  · have hgt64 : 64 < bl := Nat.not_le.mp h64; obtain ⟨htopEq, hstIff⟩ := hbg hgt64
    have hmsh : dyadicVal (mm : Int) (me - 30) =
        dyadicVal ((mm * 2 ^ (bl - 30) : Nat) : Int) e := by
      have h := (dyadicVal_shift_left mm (bl - 30) (me - 30)).symm
      rw [← hmx, int_add_bl_sub30_cancel e hgt64, hmx] at h; exact h
    rw [hmsh, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow] at heq
    have hne2 : (2 : Rat) ^ e ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (d_true rfl))
    have hzEq : mm * 2 ^ (bl - 30) = z.natAbs := by
      apply Int.ofNat.inj; apply Rat.intCast_inj.mp
      have h1 := congrArg (· * ((2 : Rat) ^ e)⁻¹) heq
      rwa [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hne2, Rat.mul_one, Rat.mul_one] at h1
    have htdm := (Nat.div_add_mod top.toNat (2 ^ 34)).symm
    have hzdm := (Nat.div_add_mod z.natAbs (2 ^ (bl - 64))).symm
    rw [Nat.mul_comm, ← htopEq, htdm, Nat.mul_comm (2 ^ 34), hmm, Nat.add_mul, Nat.mul_assoc,
      ← Nat.pow_add, nat_34_add_sub64 hgt64, Nat.add_assoc, hzEq] at hzdm
    have hsum0 : top.toNat % 2 ^ 34 * 2 ^ (bl - 64) + z.natAbs % 2 ^ (bl - 64) = 0 :=
      Nat.add_left_cancel (hzdm.symm.trans (Nat.add_zero z.natAbs).symm)
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp hsum0
    rcases hrem with ht | hs
    · exact ht ((Nat.mul_eq_zero.mp h1).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos _)))
    · exact hs (hstIff.mpr h2)

theorem cmpInt64_eq_arfCmpVal_same_exp (a b e : Int) :
    cmpInt64 a b =
      BitVec.ofInt 64 (arfCmpVal (.finite (dyadicVal a e)) (.finite (dyadicVal b e))) := by
  unfold cmpInt64 arfCmpVal; dsimp only
  have h2pos : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (d_true rfl)
  have hlt : ∀ u v : Int, dyadicVal u e < dyadicVal v e ↔ u < v := fun u v => by
    rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]; constructor
    · intro h
      exact Decidable.byContradiction fun hc =>
        rat_not_lt_of_le (Rat.mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (Int.not_lt.mp hc)) (Rat.le_of_lt h2pos)) h
    · intro h; exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr h) h2pos
  by_cases h1 : a < b
  · simp only [h1, (hlt a b).mpr h1, ↓reduceIte]; rfl
  · have h1' : ¬ dyadicVal a e < dyadicVal b e := fun h => h1 ((hlt a b).mp h)
    by_cases h2 : b < a
    · simp only [h1, h1', h2, (hlt b a).mpr h2, ↓reduceIte]; rfl
    · have h2' : ¬ dyadicVal b e < dyadicVal a e := fun h => h2 ((hlt b a).mp h)
      simp only [h1, h1', h2, h2', ↓reduceIte]; rfl

theorem arf_cmp_same_sign_exp_lt {zx zy xe ye : Int} (hzx : zx ≠ 0) (hzy : zy ≠ 0)
    (hsEq : arfSgnVal (.finite (dyadicVal zx xe)) = arfSgnVal (.finite (dyadicVal zy ye)))
    (hmxLt : xe + (natBitLen zx.natAbs : Int) < ye + (natBitLen zy.natAbs : Int)) :
    arfCmpVal (.finite (dyadicVal zx xe)) (.finite (dyadicVal zy ye)) =
      if 0 < arfSgnVal (.finite (dyadicVal zx xe)) then -1 else 1 := by
  have habsLt : (dyadicVal zx xe).abs < (dyadicVal zy ye).abs := by
    have h1 := dyadicVal_lt_two_pow_bl (z := zx) xe; have h2 := dyadicVal_ge_two_pow_bl_pred hzy ye
    have h3 := dyadicVal_mono_exp (m := 1) (d_true rfl) (Int.le_sub_one_of_lt hmxLt)
    exact rat_lt_of_lt_of_le h1 (Rat.le_trans h3 h2)
  unfold arfSgnVal at hsEq ⊢; unfold arfCmpVal; dsimp only at hsEq ⊢
  by_cases hzp : 0 < zx
  · have hxP := (dyadicVal_gt_zero_iff zx xe).mpr hzp
    have hxNN : ¬ dyadicVal zx xe < 0 := rat_not_lt_of_lt hxP
    have hzyP : 0 < zy := by
      simp only [hxNN, hxP, ↓reduceIte] at hsEq
      by_cases hyN : dyadicVal zy ye < 0
      · simp only [hyN, ↓reduceIte] at hsEq; exact absurd hsEq (d_true rfl)
      · simp only [hyN, ↓reduceIte] at hsEq
        by_cases hyP : 0 < dyadicVal zy ye
        · exact (dyadicVal_gt_zero_iff zy ye).mp hyP
        · simp only [hyP, ↓reduceIte] at hsEq; exact absurd hsEq (d_true rfl)
    have hyP := (dyadicVal_gt_zero_iff zy ye).mpr hzyP
    rw [Rat.abs_of_nonneg (Rat.le_of_lt hxP), Rat.abs_of_nonneg (Rat.le_of_lt hyP)] at habsLt
    simp only [hxNN, hxP, habsLt, ↓reduceIte]; exact d_true rfl
  · have hzxN : zx < 0 := int_lt_of_not_pos hzx hzp
    have hxN := (dyadicVal_lt_zero_iff zx xe).mpr hzxN
    have hzyN : zy < 0 := by
      simp only [hxN, ↓reduceIte] at hsEq
      by_cases hyN : dyadicVal zy ye < 0
      · exact (dyadicVal_lt_zero_iff zy ye).mp hyN
      · simp only [hyN, ↓reduceIte] at hsEq
        by_cases hyP : 0 < dyadicVal zy ye <;> simp only [hyP, ↓reduceIte] at hsEq <;>
          exact absurd hsEq (d_true rfl)
    have hyN := (dyadicVal_lt_zero_iff zy ye).mpr hzyN
    rw [Rat.abs_of_nonpos (Rat.le_of_lt hxN), Rat.abs_of_nonpos (Rat.le_of_lt hyN)] at habsLt
    have hgt : dyadicVal zy ye < dyadicVal zx xe := by
      have := rat_neg_lt_neg habsLt; rwa [Rat.neg_neg, Rat.neg_neg] at this
    simp only [hxN, hgt, rat_not_lt_of_lt hgt, ↓reduceIte]; exact d_true rfl

theorem arf_get_si_floor_large_clamp {z xe : Int} (hz : z ≠ 0)
    (hme : 60 < xe + (natBitLen z.natAbs : Int))
    (hlo : -(2 ^ 60 : Int) ≤ (dyadicVal z xe).floor)
    (hhi : (dyadicVal z xe).floor ≤ (2 ^ 60 : Int)) :
    (dyadicVal z xe).floor = if z < 0 then -(2 ^ 60 : Int) else (2 ^ 60 : Int) := by
  have hge260 : dyadicVal 1 60 ≤ (dyadicVal z xe).abs :=
    Rat.le_trans (dyadicVal_mono_exp (m := 1) (d_true rfl) (Int.le_sub_one_of_lt hme))
      (dyadicVal_ge_two_pow_bl_pred hz xe)
  have hd60 : dyadicVal 1 60 = ((2 ^ 60 : Int) : Rat) := by
    rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]; exact d_true rfl
  have hfl := (rat_floor_eq_iff (dyadicVal z xe) (dyadicVal z xe).floor).mp rfl
  by_cases hzn : z < 0
  · simp only [hzn, ↓reduceIte]; have hqN := (dyadicVal_lt_zero_iff z xe).mpr hzn
    rw [Rat.abs_of_nonpos (Rat.le_of_lt hqN), hd60] at hge260
    have hneg := rat_neg_le_neg hge260; rw [Rat.neg_neg] at hneg
    have h1 : ((dyadicVal z xe).floor : Rat) ≤ ((-(2 ^ 60 : Int) : Int) : Rat) := by
      rw [Rat.intCast_neg]; exact Rat.le_trans hfl.1 hneg
    exact Int.le_antisymm (Rat.intCast_le_intCast.mp h1) hlo
  · simp only [hzn, ↓reduceIte]
    have hqP := (dyadicVal_gt_zero_iff z xe).mpr (int_pos_of_not_neg hz hzn)
    rw [Rat.abs_of_nonneg (Rat.le_of_lt hqP), hd60] at hge260
    have hge : (2 ^ 60 : Int) ≤ (dyadicVal z xe).floor := Decidable.byContradiction fun hlt =>
      rat_not_lt_of_le (Rat.le_trans (Rat.intCast_le_intCast.mpr
        (Int.add_one_le_iff.mpr (Int.not_le.mp hlt))) hge260) hfl.2
    exact Int.le_antisymm hhi hge

theorem arf_get_si_floor_small_eq {z xe : Int} (hz : z ≠ 0)
    (hme : xe + (natBitLen z.natAbs : Int) ≤ 0) :
    (dyadicVal z xe).floor = if z < 0 then -1 else 0 := by
  have hlt1 : (dyadicVal z xe).abs < 1 := by
    have h1 := dyadicVal_lt_two_pow_bl (z := z) xe
    have h2 := dyadicVal_mono_exp (m := 1) (d_true rfl) hme
    rw [dyadicVal_one_zero] at h2; exact rat_lt_of_lt_of_le h1 h2
  by_cases hzn : z < 0
  · simp only [hzn, ↓reduceIte]; have hqN := (dyadicVal_lt_zero_iff z xe).mpr hzn
    rw [Rat.abs_of_nonpos (Rat.le_of_lt hqN)] at hlt1
    have hgt := rat_neg_lt_neg hlt1; rw [Rat.neg_neg] at hgt
    exact (rat_floor_eq_iff _ (-1)).mpr ⟨Rat.le_of_lt hgt, hqN⟩
  · simp only [hzn, ↓reduceIte]
    have hqP := (dyadicVal_gt_zero_iff z xe).mpr (int_pos_of_not_neg hz hzn)
    rw [Rat.abs_of_nonneg (Rat.le_of_lt hqP)] at hlt1
    exact (rat_floor_eq_iff _ 0).mpr ⟨Rat.le_of_lt hqP, hlt1⟩

theorem arf_get_si_floor_bound60 {z xe : Int}
    (hme : xe + (natBitLen z.natAbs : Int) ≤ 60) :
    -(2 ^ 60 : Int) ≤ (dyadicVal z xe).floor ∧ (dyadicVal z xe).floor ≤ (2 ^ 60 : Int) := by
  have hd60 : dyadicVal 1 60 = ((2 ^ 60 : Int) : Rat) := by
    rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]; exact d_true rfl
  have hlt60 : (dyadicVal z xe).abs < ((2 ^ 60 : Int) : Rat) :=
    hd60 ▸ rat_lt_of_lt_of_le (dyadicVal_lt_two_pow_bl (z := z) xe)
      (dyadicVal_mono_exp (m := 1) (d_true rfl) hme)
  have ⟨habLo, habHi⟩ := rat_abs_lt_iff hlt60
  have hfl := (rat_floor_eq_iff (dyadicVal z xe) (dyadicVal z xe).floor).mp rfl
  have hlo : ((-(2 ^ 60 : Int) : Int) : Rat) < (((dyadicVal z xe).floor + 1 : Int) : Rat) := by
    rw [Rat.intCast_neg]; exact rat_lt_of_lt_of_le habLo (Rat.le_of_lt hfl.2)
  have hhi : ((dyadicVal z xe).floor : Rat) < ((2 ^ 60 : Int) : Rat) :=
    rat_lt_of_le_of_lt hfl.1 habHi
  have h1 := Int.add_one_le_iff.mpr (Rat.intCast_lt_intCast.mp hlo)
  exact ⟨Int.le_of_add_le_add_right h1, Int.le_of_lt (Rat.intCast_lt_intCast.mp hhi)⟩

private theorem rat_inv_neg_pair {r : Rat} (hr : r < 0) : (-r)⁻¹ = -r⁻¹ ∧ r⁻¹ < 0 := by
  have hi : (-r)⁻¹ = -r⁻¹ := by
    apply Rat.inv_eq_of_mul_eq_one
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]; exact Rat.mul_inv_cancel r (Rat.ne_of_lt hr)
  have hp := Rat.inv_pos.mpr (rat_neg_pos_of_neg hr); rw [hi] at hp
  exact ⟨hi, rat_neg_of_neg_pos hp⟩

theorem dyadicVal_div_abs {zx zy xe ye : Int} (hzy : zy ≠ 0) :
    ((zx.natAbs : Int) : Rat) / ((zy.natAbs : Int) : Rat) * (2 : Rat) ^ (xe - ye) =
      (dyadicVal zx xe / dyadicVal zy ye).abs := by
  have habsDiv : (dyadicVal zx xe / dyadicVal zy ye).abs =
      (dyadicVal zx xe).abs / (dyadicVal zy ye).abs := by
    rw [Rat.div_def, Rat.div_def]
    by_cases ha : 0 ≤ dyadicVal zx xe <;> by_cases hb : 0 ≤ dyadicVal zy ye
    · have hbP : 0 < dyadicVal zy ye := Rat.lt_of_le_of_ne hb
        (Ne.symm fun h => hzy ((dyadicVal_eq_zero_iff _ _).mp h))
      rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb,
        Rat.abs_of_nonneg (Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hbP)))]
    · have hbN : dyadicVal zy ye < 0 := Rat.not_le.mp hb; obtain ⟨hi, hlt⟩ := rat_inv_neg_pair hbN
      have hp : dyadicVal zx xe * (dyadicVal zy ye)⁻¹ ≤ 0 := by
        have h := Rat.mul_nonneg ha (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hlt))
        rw [Rat.mul_neg] at h; exact rat_nonpos_of_neg_nonneg h
      rw [Rat.abs_of_nonpos hp, Rat.abs_of_nonneg ha, Rat.abs_of_nonpos (Rat.le_of_lt hbN), hi,
        Rat.mul_neg]
    · have haN : dyadicVal zx xe < 0 := Rat.not_le.mp ha
      have hbP : 0 < dyadicVal zy ye := Rat.lt_of_le_of_ne hb
        (Ne.symm fun h => hzy ((dyadicVal_eq_zero_iff _ _).mp h))
      have hp : dyadicVal zx xe * (dyadicVal zy ye)⁻¹ ≤ 0 := by
        have h := Rat.mul_nonneg (rat_neg_nonneg_of_nonpos (Rat.le_of_lt haN))
          (Rat.le_of_lt (Rat.inv_pos.mpr hbP))
        rw [Rat.neg_mul] at h; exact rat_nonpos_of_neg_nonneg h
      rw [Rat.abs_of_nonpos hp, Rat.abs_of_nonpos (Rat.le_of_lt haN), Rat.abs_of_nonneg hb,
        Rat.neg_mul]
    · have haN : dyadicVal zx xe < 0 := Rat.not_le.mp ha
      have hbN : dyadicVal zy ye < 0 := Rat.not_le.mp hb; obtain ⟨hi, hlt⟩ := rat_inv_neg_pair hbN
      have hp : 0 ≤ dyadicVal zx xe * (dyadicVal zy ye)⁻¹ := by
        have h := Rat.mul_nonneg (rat_neg_nonneg_of_nonpos (Rat.le_of_lt haN))
          (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hlt))
        rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
      rw [Rat.abs_of_nonneg hp, Rat.abs_of_nonpos (Rat.le_of_lt haN),
        Rat.abs_of_nonpos (Rat.le_of_lt hbN), hi, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  have hpowSub : (2 : Rat) ^ (xe - ye) = (2 : Rat) ^ xe * ((2 : Rat) ^ ye)⁻¹ := by
    rw [Int.sub_eq_add_neg, Rat.zpow_add (d_true rfl), Rat.zpow_neg]
  rw [habsDiv, dyadicVal_abs, dyadicVal_abs, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow,
    Rat.div_def, Rat.div_def, Rat.inv_mul_rev, hpowSub]
  let x : Rat := (zx.natAbs : Int); let y : Rat := (zy.natAbs : Int)
  calc x * y⁻¹ * ((2 : Rat) ^ xe * ((2 : Rat) ^ ye)⁻¹)
      = x * (y⁻¹ * (2 : Rat) ^ xe) * ((2 : Rat) ^ ye)⁻¹ := by simp only [Rat.mul_assoc]
    _ = x * (2 : Rat) ^ xe * (((2 : Rat) ^ ye)⁻¹ * y⁻¹) := by
        rw [Rat.mul_comm y⁻¹ ((2 : Rat) ^ xe), ← Rat.mul_assoc,
          Rat.mul_assoc (x * (2 : Rat) ^ xe), Rat.mul_comm y⁻¹]

theorem dyadicVal_div_sign_eq {zx zy xe ye : Int} (hzx : zx ≠ 0) (hzy : zy ≠ 0) :
    ((zx < 0) ≠ (zy < 0) →
      dyadicVal zx xe / dyadicVal zy ye = -(dyadicVal zx xe / dyadicVal zy ye).abs) ∧
    (((zx < 0) ↔ (zy < 0)) →
      dyadicVal zx xe / dyadicVal zy ye = (dyadicVal zx xe / dyadicVal zy ye).abs) := by
  constructor
  · intro hdiff
    have hle0 : dyadicVal zx xe / dyadicVal zy ye ≤ 0 := by
      rw [Rat.div_def]
      by_cases hx : zx < 0
      · have hy : 0 < zy := int_pos_of_not_neg hzy fun hy' => hdiff (by simp [hx, hy'])
        have hxR := (dyadicVal_lt_zero_iff zx xe).mpr hx
        have hyR := Rat.inv_pos.mpr ((dyadicVal_gt_zero_iff zy ye).mpr hy)
        have h := Rat.mul_nonneg (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hxR)) (Rat.le_of_lt hyR)
        rw [Rat.neg_mul] at h; exact rat_nonpos_of_neg_nonneg h
      · have hy : zy < 0 := Decidable.byContradiction fun hy' => hdiff (by simp [hx, hy'])
        have hxR := (dyadicVal_gt_zero_iff zx xe).mpr (int_pos_of_not_neg hzx hx)
        have hyR := (rat_inv_neg_pair ((dyadicVal_lt_zero_iff zy ye).mpr hy)).2
        have h := Rat.mul_nonneg (Rat.le_of_lt hxR) (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hyR))
        rw [Rat.mul_neg] at h; exact rat_nonpos_of_neg_nonneg h
    rw [Rat.abs_of_nonpos hle0, Rat.neg_neg]
  · intro hsame
    have hnn : 0 ≤ dyadicVal zx xe / dyadicVal zy ye := by
      rw [Rat.div_def]
      by_cases hx : zx < 0
      · have hxR := (dyadicVal_lt_zero_iff zx xe).mpr hx
        have hyR := (rat_inv_neg_pair ((dyadicVal_lt_zero_iff zy ye).mpr (hsame.mp hx))).2
        have h := Rat.mul_nonneg (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hxR))
          (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hyR))
        rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
      · have hxR := (dyadicVal_gt_zero_iff zx xe).mpr (int_pos_of_not_neg hzx hx)
        have hyR := Rat.inv_pos.mpr ((dyadicVal_gt_zero_iff zy ye).mpr
          (int_pos_of_not_neg hzy (fun hy => hx (hsame.mpr hy))))
        exact Rat.mul_nonneg (Rat.le_of_lt hxR) (Rat.le_of_lt hyR)
    rw [Rat.abs_of_nonneg hnn]

theorem bv64_sub_add1_even {a b : BitVec 64} (hodd : (a - b) &&& 1#64 ≠ 0#64) :
    (a - (b + BitVec.signExtend 64 (1 : BitVec 32))) &&& 1#64 = 0#64 := by
  rw [bv64_sext32_1, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  have h1 : ((a - b) &&& 1#64).toNat = (a - b).toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hne : (a - b).toNat % 2 ≠ 0 := fun h0 => hodd (BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl))
  have hpos : 1 ≤ (a - b).toNat := Nat.pos_of_ne_zero fun h0 => hne (by rw [h0])
  have hsubN : ((a - b) - 1#64).toNat = (a - b).toNat - 1 := by
    rw [BitVec.toNat_sub_of_le ((BitVec.le_def (x := 1#64) (y := a - b)).mpr hpos)]; rfl
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, hsubN]
  have hm1 : (a - b).toNat % 2 = 1 := (Nat.mod_two_eq_zero_or_one _).resolve_left hne
  have hdm := Nat.div_add_mod (a - b).toNat 2; rw [hm1] at hdm
  rw [Nat.sub_eq_of_eq_add hdm.symm, Nat.mul_mod_right]; rfl

end

end LeanQbe.T.Examples.Flint.Proofs
