/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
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
# Shared Helpers for FLINT `pseudo_rem` & `divexact` (`FmpzPolyDivHelpers.lean`)

Pure polynomial division step invariants, memory/arena frame helpers, and generic loop WP
lemmas shared by `fmpz_poly_pseudo_rem` (`20`) and `fmpz_poly_divexact` (`21`).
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

public section

/-! ## 1. Pure Polynomial Division Step Invariant & List Helpers -/

theorem intSum_single_val {f : Nat → Int} {n idx : Nat}
    (hother : ∀ j, j < n → j ≠ idx → f j = 0) :
    intSum f n = if idx < n then f idx else 0 := by
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum]
    by_cases h1 : idx < m
    · rw [ih (fun j hj hne => hother j (by omega) hne), hother m (by omega) (by omega)]
      simp [h1, show idx < m + 1 by omega]
    · by_cases h2 : idx = m
      · subst h2
        rw [ih (fun j hj hne => hother j (by omega) hne)]
        simp [h1]
      · rw [ih (fun j hj hne => hother j (by omega) hne), hother m (by omega) (by omega)]
        simp [h1, show ¬ idx < m + 1 by omega]

theorem zPolyMul_shift_singleton_getD (n : Nat) (c : Int) (B : FmpzPoly) (k : Nat) :
    (zPolyMul (zPolyShift n [c]) B).getD k 0 = if k < n then 0 else c * B.getD (k - n) 0 := by
  rw [zPolyMul_getD]
  have h0 : ∀ j, j < k + 1 → j ≠ n → (zPolyShift n [c]).getD j 0 * B.getD (k - j) 0 = 0 := by
    intro j _ hne
    rw [zPolyShift_getD]
    by_cases hlt : j < n
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      rw [list_getD_eq_zero_of_le (by simp; omega), Int.zero_mul]
  rw [intSum_single_val h0]
  by_cases hk : k < n
  · simp [hk, show ¬ n < k + 1 by omega]
  · simp only [hk, show n < k + 1 by omega, ↓reduceIte, zPolyShift_getD, Nat.lt_irrefl,
      Nat.sub_self]
    rfl

theorem pseudoRem_step_poly_inv {A B wOld wNew Q : FmpzPoly} {cur steps : Nat}
    (hnormB : zPolyIsNormal B) (hBne : B ≠ [])
    (hcurGe : B.length ≤ cur) (hwLen : wOld.length = A.length) (hwNewLen : wNew.length = A.length)
    (hcurLe : cur ≤ A.length)
    (hhiOld : ∀ k, cur ≤ k → k < A.length → wOld.getD k 0 = 0)
    (hrel : zPolyScale (polyIntPow (zPolyLead B) steps) A =
      zPolyAdd (zPolyMul Q B) (zPolyNormalise wOld))
    (hnew : ∀ k, k < A.length → wNew.getD k 0 =
      if k < cur - B.length then wOld.getD k 0 * zPolyLead B
      else if k + 1 < cur then
        wOld.getD k 0 * zPolyLead B - wOld.getD (cur - 1) 0 * B.getD (k - (cur - B.length)) 0
      else 0) :
    ∃ Q' : FmpzPoly,
      zPolyScale (polyIntPow (zPolyLead B) (steps + 1)) A =
        zPolyAdd (zPolyMul Q' B) (zPolyNormalise wNew) := by
  let lb := zPolyLead B
  let c := wOld.getD (cur - 1) 0
  let sh := cur - B.length
  have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have hlbEq : B.getD (B.length - 1) 0 = lb := (zPolyLead_eq_getD hnormB hBne).symm
  have hwSub : zPolyNormalise wNew =
      zPolySub (zPolyScale lb wOld) (zPolyMul (zPolyShift sh [c]) B) := by
    have hEq : zPolyNormalise wNew =
        zPolyNormalise (zPolySub (zPolyScale lb wOld) (zPolyMul (zPolyShift sh [c]) B)) := by
      apply zPolyNormalise_eq_of_getD; intro k
      rw [zPolySub_getD, zPolyScale_getD, zPolyMul_shift_singleton_getD]
      by_cases hkA : k < A.length
      · rw [hnew k hkA]
        by_cases h1 : k < cur - B.length
        · simp only [sh, h1, ↓reduceIte, Int.sub_zero]; rw [Int.mul_comm]
        · simp only [sh, h1, ↓reduceIte]
          by_cases h2 : k + 1 < cur
          · simp only [h2, ↓reduceIte]; rw [Int.mul_comm (wOld.getD k 0) lb]
          · simp only [h2, ↓reduceIte]
            by_cases h3 : k = cur - 1
            · subst h3
              have hidx : cur - 1 - (cur - B.length) = B.length - 1 := by omega
              rw [hidx, hlbEq]; dsimp [c, lb]; rw [Int.mul_comm]; exact (Int.sub_self _).symm
            · have hB0 : B.getD (k - (cur - B.length)) 0 = 0 := list_getD_eq_zero_of_le (by omega)
              rw [hhiOld k (by omega) hkA, hB0]; simp
      · rw [list_getD_eq_zero_of_le (by omega), list_getD_eq_zero_of_le (by omega), Int.mul_zero]
        simp only [show ¬ k < sh by omega, ↓reduceIte]
        rw [list_getD_eq_zero_of_le (by omega), Int.mul_zero, Int.sub_self]
    exact hEq.trans (zPolyIsNormal_normalise _).symm
  refine ⟨zPolyAdd (zPolyScale lb Q) (zPolyShift sh [c]), ?_⟩
  have hsc : zPolyScale (polyIntPow lb (steps + 1)) A =
      zPolyScale lb (zPolyScale (polyIntPow lb steps) A) := by
    rw [polyIntPow, zPolyScale_scale]
  rw [hsc, hrel, zPolyScale_add, zPolyScale_mul_left, zPolyAdd_mul,
    ← zPolyScale_normalise_right, hwSub]
  apply zPolyNormalise_eq_of_getD; intro k
  rw [zPolyAddRaw_getD, zPolyAddRaw_getD, zPolyAdd_getD, zPolySub_getD,
    zPolyScale_getD, zPolyScale_getD, zPolyNormalise_getD]
  omega

theorem pseudoRem_final_scale_inv {A B R Q : FmpzPoly} {steps tot : Nat}
    (hle : steps ≤ tot)
    (hrel : zPolyScale (polyIntPow (zPolyLead B) steps) A = zPolyAdd (zPolyMul Q B) R) :
    ∃ Q' : FmpzPoly,
      zPolyScale (polyIntPow (zPolyLead B) tot) A =
        zPolyAdd (zPolyMul Q' B) (zPolyScale (polyIntPow (zPolyLead B) (tot - steps)) R) := by
  let lb := zPolyLead B
  refine ⟨zPolyScale (polyIntPow lb (tot - steps)) Q, ?_⟩
  have hpow : polyIntPow lb tot = polyIntPow lb (tot - steps) * polyIntPow lb steps := by
    rw [polyIntPow_eq_pow, polyIntPow_eq_pow, polyIntPow_eq_pow, ← Int.pow_add,
      Nat.sub_add_cancel hle]
  rw [hpow, ← zPolyScale_scale, hrel, zPolyScale_add, zPolyScale_mul_left]

theorem divexact_step_poly_inv {A B wOld wNew qOld : FmpzPoly} {k : Nat} {qv : Int}
    (hnormB : zPolyIsNormal B) (hBne : B ≠ [])
    (hkLt : k < A.length - B.length + 1) (hAB : B.length ≤ A.length)
    (hwLen : wOld.length = A.length) (hwNewLen : wNew.length = A.length)
    (hqLen : qOld.length = A.length - B.length + 1)
    (hhiOld : ∀ t, k + B.length ≤ t → t < A.length → wOld.getD t 0 = 0)
    (hdiv : wOld.getD (k + B.length - 1) 0 = qv * zPolyLead B)
    (hrel : A = zPolyAdd (zPolyMul (zPolyShift (k + 1) (qOld.drop (k + 1))) B)
      (zPolyNormalise wOld))
    (hnew : ∀ t, t < A.length → wNew.getD t 0 =
      if k ≤ t ∧ t < k + B.length then wOld.getD t 0 - qv * B.getD (t - k) 0
      else wOld.getD t 0) :
    (∀ t, k + B.length - 1 ≤ t → t < A.length → wNew.getD t 0 = 0) ∧
    A = zPolyAdd (zPolyMul (zPolyShift k ((qOld.set k qv).drop k)) B) (zPolyNormalise wNew) := by
  have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have hlbEq : B.getD (B.length - 1) 0 = zPolyLead B := (zPolyLead_eq_getD hnormB hBne).symm
  have hhiNew : ∀ t, k + B.length - 1 ≤ t → t < A.length → wNew.getD t 0 = 0 := by
    intro t ht1 ht2; rw [hnew t ht2]
    by_cases h1 : t = k + B.length - 1
    · subst h1
      split
      · rw [show k + B.length - 1 - k = B.length - 1 by omega, hlbEq, hdiv, Int.sub_self]
      · omega
    · split
      · omega
      · exact hhiOld t (by omega) ht2
  have hwSub : zPolyNormalise wNew =
      zPolySub (zPolyNormalise wOld) (zPolyMul (zPolyShift k [qv]) B) := by
    have hEq : zPolyNormalise wNew =
        zPolyNormalise (zPolySub (zPolyNormalise wOld) (zPolyMul (zPolyShift k [qv]) B)) := by
      apply zPolyNormalise_eq_of_getD; intro t
      rw [zPolySub_getD, zPolyNormalise_getD, zPolyMul_shift_singleton_getD]
      by_cases htA : t < A.length
      · rw [hnew t htA]
        by_cases h1 : t < k
        · simp only [h1, ↓reduceIte, show ¬ (k ≤ t ∧ t < k + B.length) by omega, Int.sub_zero]
        · simp only [h1, ↓reduceIte, show k ≤ t by omega, true_and]
          by_cases h2 : t < k + B.length
          · simp only [h2, ↓reduceIte]
          · simp only [h2, ↓reduceIte]
            rw [list_getD_eq_zero_of_le (l := B) (by omega), Int.mul_zero, Int.sub_zero]
      · rw [list_getD_eq_zero_of_le (l := wNew) (by omega),
          list_getD_eq_zero_of_le (l := wOld) (by omega)]
        by_cases h1 : t < k
        · simp only [h1, ↓reduceIte, Int.sub_zero]
        · simp only [h1, ↓reduceIte]
          rw [list_getD_eq_zero_of_le (l := B) (by omega), Int.mul_zero, Int.sub_self]
    exact hEq.trans (zPolyIsNormal_normalise _).symm
  have hqDrop : zPolyNormalise (zPolyShift k ((qOld.set k qv).drop k)) =
      zPolyAdd (zPolyShift (k + 1) (qOld.drop (k + 1))) (zPolyShift k [qv]) := by
    have hEq : zPolyNormalise (zPolyShift k ((qOld.set k qv).drop k)) =
        zPolyNormalise (zPolyAdd (zPolyShift (k + 1) (qOld.drop (k + 1))) (zPolyShift k [qv])) := by
      apply zPolyNormalise_eq_of_getD; intro t
      rw [zPolyAdd_getD, zPolyShift_getD, zPolyShift_getD, zPolyShift_getD]
      by_cases h1 : t < k
      · simp [h1, show t < k + 1 by omega]
      · by_cases h2 : t = k
        · subst t
          simp only [Nat.lt_irrefl, ↓reduceIte, show k < k + 1 by omega, Nat.sub_self, Int.zero_add]
          rw [list_getD_lt (by simp; omega), List.getElem_drop]
          simp only [Nat.add_zero, List.getElem_set_self]; rfl
        · simp only [h1, show ¬ t < k + 1 by omega, ↓reduceIte]
          have hsing0 : ([qv] : FmpzPoly).getD (t - k) 0 = 0 :=
            list_getD_eq_zero_of_le (by simp; omega)
          rw [hsing0, Int.add_zero]
          by_cases hlt : t - k < (qOld.set k qv).length - k
          · rw [list_getD_lt (l := (qOld.set k qv).drop k) (by simp at hlt ⊢; omega),
              List.getElem_drop, List.getElem_set_ne (by omega : k ≠ k + (t - k)),
              list_getD_lt (l := qOld.drop (k + 1)) (by simp at hlt ⊢; omega), List.getElem_drop]
            congr 1; omega
          · rw [list_getD_eq_zero_of_le (l := (qOld.set k qv).drop k) (by simp at hlt ⊢; omega),
              list_getD_eq_zero_of_le (l := qOld.drop (k + 1)) (by simp at hlt ⊢; omega)]
    exact hEq.trans (zPolyIsNormal_normalise _).symm
  refine ⟨hhiNew, ?_⟩
  rw [← zPolyMul_normalise_left, hqDrop, zPolyAdd_mul, hwSub, hrel]
  apply zPolyNormalise_eq_of_getD; intro t
  rw [zPolyAddRaw_getD, zPolyAddRaw_getD, zPolyAdd_getD, zPolySub_getD]
  omega

theorem div_set_denotes {st1 st2 : PoolState} {ws : List (BitVec 64)} {zs : List Int}
    {idx : Nat} {h : BitVec 64} {v : Int}
    (hExt : st1.Extends st2) (hlen : ws.length = zs.length) (hden : BigIntListDenotes st1 ws zs)
    (hv : BigInt.Denotes st2 h v) :
    BigIntListDenotes st2 (ws.set idx h) (zs.set idx v) := by
  apply BigIntListDenotes.of_getElem (by simp [hlen])
  intro k hk1 hk2
  by_cases hke : k = idx
  · subst hke; simpa using hv
  · simp only [List.getElem_set_ne (Ne.symm hke)]
    exact BigInt.Denotes.mono hExt
      (BigIntListDenotes.getElem hden k (by simp at hk1; omega) (by simp at hk2; omega))

theorem div_drop_set_denotes {st1 st2 : PoolState} {qWs : List (BitVec 64)} {qZs : List Int}
    {k : Nat} {qv : BitVec 64} {qz : Int}
    (hExt : st1.Extends st2) (hkPos : 1 ≤ k) (hkLe : k ≤ qWs.length)
    (hlen : qWs.length = qZs.length)
    (hden : BigIntListDenotes st1 (qWs.drop k) (qZs.drop k)) (hqv : BigInt.Denotes st2 qv qz) :
    BigIntListDenotes st2 ((qWs.set (k - 1) qv).drop (k - 1))
      ((qZs.set (k - 1) qz).drop (k - 1)) := by
  rw [List.drop_eq_getElem_cons (l := qWs.set (k - 1) qv) (by rw [List.length_set]; omega),
    List.drop_eq_getElem_cons (l := qZs.set (k - 1) qz) (by rw [List.length_set, ← hlen]; omega),
    List.getElem_set_self, List.getElem_set_self]
  refine ⟨hqv, ?_⟩
  have hd1 : (qWs.set (k - 1) qv).drop k = qWs.drop k := by
    apply List.ext_getElem (by simp)
    intro t _ _; simp [List.getElem_drop, List.getElem_set_ne (by omega : k - 1 ≠ k + t)]
  have hd2 : (qZs.set (k - 1) qz).drop k = qZs.drop k := by
    apply List.ext_getElem (by simp)
    intro t _ _; simp [List.getElem_drop, List.getElem_set_ne (by omega : k - 1 ≠ k + t)]
  simpa [show k - 1 + 1 = k by omega, hd1, hd2] using BigIntListDenotes.mono hExt hden

theorem prem_loop1_set_inv {wZs2 wZs3 : List Int} {lb : Int} {i aLen : Nat}
    (hi : i < aLen) (hz3 : wZs3.length = aLen)
    (hinv : ∀ k, k < aLen → wZs3.getD k 0 = if k < i then wZs2.getD k 0 * lb else wZs2.getD k 0)
    (k : Nat) (hk : k < aLen) :
    (wZs3.set i (wZs2.getD i 0 * lb)).getD k 0 =
      if k < i + 1 then wZs2.getD k 0 * lb else wZs2.getD k 0 := by
  rw [list_getD_lt (by simp [hz3]; exact hk)]
  by_cases hke : k = i
  · subst hke; simp
  · simp only [List.getElem_set_ne (Ne.symm hke)]
    have h1 := hinv k hk; rw [list_getD_lt (by omega)] at h1; rw [h1]
    by_cases hlt : k < i
    · simp [hlt, show k < i + 1 by omega]
    · simp [hlt, show ¬ k < i + 1 by omega]

theorem prem_loop1_zero_inv {wZs2 wZs3 : List Int} {lb : Int} {i aLen : Nat}
    (hz0 : wZs2.getD i 0 = 0)
    (hinv : ∀ k, k < aLen → wZs3.getD k 0 = if k < i then wZs2.getD k 0 * lb else wZs2.getD k 0)
    (k : Nat) (hk : k < aLen) :
    wZs3.getD k 0 = if k < i + 1 then wZs2.getD k 0 * lb else wZs2.getD k 0 := by
  rw [hinv k hk]
  by_cases hke : k = i
  · subst hke; rw [hz0]; simp
  · by_cases hlt : k < i
    · simp [hlt, show k < i + 1 by omega]
    · simp [hlt, show ¬ k < i + 1 by omega]

theorem prem_loop2_set_inv {B wZs2 wZs4 : List Int} {lb : Int} {cur i aLen : Nat}
    (hgeSh : cur - B.length ≤ i) (hz4 : wZs4.length = aLen)
    (hinv : ∀ k, k < aLen → wZs4.getD k 0 =
      if k < cur - B.length then wZs2.getD k 0 * lb
      else if k < i then
        wZs2.getD k 0 * lb - wZs2.getD (cur - 1) 0 * B.getD (k - (cur - B.length)) 0
      else wZs2.getD k 0)
    (k : Nat) (hk : k < aLen) :
    (wZs4.set i (wZs2.getD i 0 * lb - wZs2.getD (cur - 1) 0 * B.getD (i - (cur - B.length)) 0)).getD
      k 0 =
      if k < cur - B.length then wZs2.getD k 0 * lb
      else if k < i + 1 then
        wZs2.getD k 0 * lb - wZs2.getD (cur - 1) 0 * B.getD (k - (cur - B.length)) 0
      else wZs2.getD k 0 := by
  rw [list_getD_lt (by simp [hz4]; exact hk)]
  by_cases hke : k = i
  · subst k
    simp only [List.getElem_set_self, show ¬ i < cur - B.length by omega,
      show i < i + 1 by omega, ↓reduceIte]
  · simp only [List.getElem_set_ne (Ne.symm hke)]
    have h1 := hinv k hk; rw [list_getD_lt (by omega)] at h1; rw [h1]
    by_cases hlt : k < cur - B.length
    · simp [hlt]
    · by_cases hlt2 : k < i
      · simp [hlt, hlt2, show k < i + 1 by omega]
      · simp [hlt, hlt2, show ¬ k < i + 1 by omega]

theorem prem_step_end_inv {B wZs2 wZs4 : List Int} {lb : Int} {cur aLen : Nat}
    (hBpos : 1 ≤ B.length) (hcurGe : B.length ≤ cur)
    (hz4 : wZs4.length = aLen) (hhi2 : ∀ k, cur ≤ k → k < aLen → wZs2.getD k 0 = 0)
    (hinv : ∀ k, k < aLen → wZs4.getD k 0 =
      if k < cur - B.length then wZs2.getD k 0 * lb
      else if k < cur - 1 then
        wZs2.getD k 0 * lb - wZs2.getD (cur - 1) 0 * B.getD (k - (cur - B.length)) 0
      else wZs2.getD k 0)
    (k : Nat) (hk : k < aLen) :
    (wZs4.set (cur - 1) 0).getD k 0 =
      if k < cur - B.length then wZs2.getD k 0 * lb
      else if k + 1 < cur then
        wZs2.getD k 0 * lb - wZs2.getD (cur - 1) 0 * B.getD (k - (cur - B.length)) 0
      else 0 := by
  rw [list_getD_lt (by simp [hz4]; exact hk)]
  by_cases hke : k = cur - 1
  · subst hke
    simp only [List.getElem_set_self, show ¬ cur - 1 < cur - B.length by omega,
      show ¬ cur - 1 + 1 < cur by omega, ↓reduceIte]
  · simp only [List.getElem_set_ne (Ne.symm hke)]
    have h1 := hinv k hk; rw [list_getD_lt (by omega)] at h1; rw [h1]
    by_cases hlt1 : k < cur - B.length
    · simp [hlt1]
    · by_cases hlt2 : k + 1 < cur
      · simp [hlt1, hlt2, show k < cur - 1 by omega]
      · simp only [hlt1, hlt2, show ¬ k < cur - 1 by omega, ↓reduceIte]
        exact hhi2 k (by omega) hk

theorem divexact_inner_set_inv {B wZs4 wZs6 : List Int} {qvZ : Int} {k' j aLen : Nat}
    (hj : j < B.length) (hz6 : wZs6.length = aLen)
    (hinv : ∀ t, t < aLen → wZs6.getD t 0 =
      if k' ≤ t ∧ t < k' + j then wZs4.getD t 0 - qvZ * B.getD (t - k') 0 else wZs4.getD t 0)
    (t : Nat) (ht : t < aLen) :
    (wZs6.set (k' + j) (wZs4.getD (k' + j) 0 - qvZ * (B[j]'hj))).getD t 0 =
      if k' ≤ t ∧ t < k' + (j + 1) then wZs4.getD t 0 - qvZ * B.getD (t - k') 0
      else wZs4.getD t 0 := by
  rw [list_getD_lt (by simp [hz6]; exact ht)]
  by_cases hte : t = k' + j
  · subst hte; simp only [List.getElem_set_self]
    split
    · rw [Nat.add_sub_cancel_left, list_getD_lt hj]
    · omega
  · simp only [List.getElem_set_ne (by omega : k' + j ≠ t)]
    have h1 := hinv t ht; rw [list_getD_lt (by omega)] at h1; rw [h1]
    by_cases hc1 : k' ≤ t ∧ t < k' + j
    · simp [hc1, show k' ≤ t ∧ t < k' + (j + 1) by omega]
    · simp [hc1, show ¬ (k' ≤ t ∧ t < k' + (j + 1)) by omega]

theorem divexact_inner_zero_inv {B wZs4 wZs6 : List Int} {qvZ : Int} {k' j aLen : Nat}
    (hj : j < B.length) (hB0 : B[j]'hj = 0)
    (hinv : ∀ t, t < aLen → wZs6.getD t 0 =
      if k' ≤ t ∧ t < k' + j then wZs4.getD t 0 - qvZ * B.getD (t - k') 0 else wZs4.getD t 0)
    (t : Nat) (ht : t < aLen) :
    wZs6.getD t 0 =
      if k' ≤ t ∧ t < k' + (j + 1) then wZs4.getD t 0 - qvZ * B.getD (t - k') 0
      else wZs4.getD t 0 := by
  rw [hinv t ht]
  by_cases hte : t = k' + j
  · subst hte
    split
    · omega
    · split
      · rw [Nat.add_sub_cancel_left, list_getD_lt hj, hB0, Int.mul_zero, Int.sub_zero]
      · omega
  · by_cases hc1 : k' ≤ t ∧ t < k' + j
    · simp [hc1, show k' ≤ t ∧ t < k' + (j + 1) by omega]
    · simp [hc1, show ¬ (k' ≤ t ∧ t < k' + (j + 1)) by omega]

theorem bv64_add1_nat {x : BitVec 64} {n : Nat} (h : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem bv64_sub1_nat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ x.toNat; omega)]; rfl

theorem bv64_eq_ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) :
    x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ x.isLt)]

theorem zPolyShift_nil_norm (n : Nat) : zPolyNormalise (zPolyShift n []) = [] := by
  change zPolyNormalise (zPolyShift n []) = zPolyNormalise []
  apply zPolyNormalise_eq_of_getD; intro k
  rw [zPolyShift_getD]; split <;> simp

/-! ## 2. Shared Memory, Arena-Frame, & Context Helpers -/

theorem binCap_ctx_enter {ctx pool arena r a b : BitVec 64} {st : PoolState}
    {ar : ArenaState} {A B : FmpzPoly} {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some arena ∧ loadVal m i64 ctx = some pool ∧
    loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) ∧
    (FlintArenaAt arena ar.clearRetired ⋆
      (MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R)) m := by
  have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆
      R) m := by unfold FlintPolyCtxPtrs at hm; framecalc using hm
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hctx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hctx)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hctx; framecalc using hctx)
  have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
    (by framecalc using hctx : (FlintArenaAt arena ar ⋆ _) m)
  exact ⟨hldAr, hldPool, hldTop, by framecalc using hmFrm⟩

theorem binCap_fail_m {ctx pool arena r a b : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapFail st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m := by
  have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap r alloc) dRes ⋆
      FmpzPolyBinCapRest st r a b A B allocA allocB dA dB)
    (fun _ => fmpzPolyBinCapPre_to_res)
    (by framecalc using hm :
      (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  unfold FmpzPolyBinCapFail; framecalc using hmRes

theorem binCap_read_a {st : PoolState} {r a b i : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < A.length)
    (hm : (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    ∃ cA vA, loadVal m i64 a = some cA ∧ loadVal m i64 (cA + i * 8#64) = some vA ∧
      BigInt.Denotes st vA (A[i.toNat]'hi) := by
  have ⟨hRdA, _⟩ := fmpzPolyBinCapPre_reads hm
  rcases hRdA with ⟨cA, hsA, _, _, hlenA, _, _, hdenA, hldCA, _, _, hallA⟩
  refine ⟨cA, hsA[i.toNat]'(by omega), hldCA, ?_,
    BigIntListDenotes.getElem hdenA i.toNat (by omega) hi⟩
  rw [Ext.bv64_ptr_add_mul8]; exact hallA i.toNat (by omega)

theorem binCap_read_b {st : PoolState} {r a b j : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hj : j.toNat < B.length)
    (hm : (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    ∃ cB vB, loadVal m i64 b = some cB ∧ loadVal m i64 (cB + j * 8#64) = some vB ∧
      BigInt.Denotes st vB (B[j.toNat]'hj) := by
  have ⟨_, hRdB⟩ := fmpzPolyBinCapPre_reads hm
  rcases hRdB with ⟨cB, hsB, _, _, hlenB, _, _, hdenB, hldCB, _, _, hallB⟩
  refine ⟨cB, hsB[j.toNat]'(by omega), hldCB, ?_,
    BigIntListDenotes.getElem hdenB j.toNat (by omega) hj⟩
  rw [Ext.bv64_ptr_add_mul8]; exact hallB j.toNat (by omega)

theorem binCap_read_lead_b {st : PoolState} {r a b : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnormB : zPolyIsNormal B) (hBne : B ≠ []) (hBlt : B.length < 2 ^ 58)
    (hm : (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    ∃ cB lb, loadVal m i64 b = some cB ∧
      loadVal m i64 (cB + (BitVec.ofNat 64 B.length - 1#64) * 8#64) = some lb ∧
      BigInt.Denotes st lb (zPolyLead B) := by
  have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have hBN : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (BitVec.ofNat 64 B.length - 1#64).toNat = B.length - 1 := by
    rw [bv64_sub1_nat (by omega), hBN]
  obtain ⟨cB, lb, hldCB, hldLb, hdenLb⟩ := binCap_read_b (j := BitVec.ofNat 64 B.length - 1#64)
    (by rw [hsub]; omega) hm
  refine ⟨cB, lb, hldCB, hldLb, ?_⟩
  rw [zPolyLead_eq_getD hnormB hBne, list_getD_lt (by omega)]
  simpa [hsub] using hdenLb

theorem binCap_ab_ne_of_len_lt {st : PoolState} {r a b : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : A.length < B.length)
    (hm : (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    (r = a → r ≠ b) ∧ (a = b → r = b) := by
  rcases sep_iff.mp hm with ⟨m1, _, _, _, h1, _⟩
  constructor
  · intro hra hrb; subst hra; subst hrb
    unfold FmpzPolyBinCapPre at h1; simp only [↓reduceIte] at h1
    rcases h1 with ⟨hEq, _⟩; subst hEq; omega
  · intro hab; by_cases hrb : r = b
    · exact hrb
    · subst hab; unfold FmpzPolyBinCapPre at h1; simp only [hrb, ↓reduceIte] at h1
      rcases h1 with ⟨hEq, _⟩; subst hEq; omega

theorem binCap_lt_set_unpack {ctx pool arena r a b : BitVec 64} {st : PoolState}
    {ar : ArenaState} {A B : FmpzPoly} {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hlt : A.length < B.length)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some arena ∧
    (FlintArenaAt arena ar ⋆ FmpzPolyUnaryCapPre st r a A alloc allocA dRes dA ⋆
      (if r = b then cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R
       else cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
            WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ R)) m := by
  obtain ⟨hneq, habEq⟩ := binCap_ab_ne_of_len_lt hlt
    (by framecalc using hm : (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆
      R) m := by unfold FlintPolyCtxPtrs at hm; framecalc using hm
  refine ⟨loadVal_cell64 (by framecalc using hctx), ?_⟩
  by_cases hrb : r = b
  · subst hrb
    have hrNeA : r ≠ a := fun h => hneq h rfl
    simp only [↓reduceIte]; unfold FmpzPolyBinCapPre at hctx; unfold FmpzPolyUnaryCapPre
    simp only [hrNeA, ↓reduceIte] at hctx ⊢
    have h1 := withDom_mono_pred (fun _ h => fmpzPolyAtCap_to_slotCap h)
      (by framecalc using hctx : (WithDom (FmpzPolyAtCap st r B alloc) dRes ⋆ _) m)
    framecalc using h1
  · have hab : a ≠ b := fun h => hrb (habEq h)
    simp only [hrb, ↓reduceIte]; unfold FmpzPolyBinCapPre at hctx; unfold FmpzPolyUnaryCapPre
    by_cases hra : r = a
    · subst hra; simp only [hrb, ↓reduceIte] at hctx ⊢; framecalc using hctx
    · simp only [hra, hrb, hab, ↓reduceIte] at hctx ⊢; framecalc using hctx

theorem binCap_lt_set_repack_post {ctx pool arena r a b : BitVec 64} {st : PoolState}
    {ar1 : ArenaState} {A B : FmpzPoly} {alloc1 allocA allocB : Nat}
    {dRes1 dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hlt : A.length < B.length) (hneq : r = a → r ≠ b) (hab : a = b → r = b)
    (hm1 : (FlintArenaAt arena ar1 ⋆ FmpzPolyUnaryCapPost st r a A A alloc1 allocA dRes1 dA ⋆
      (if r = b then cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R
       else cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
            WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ R)) m1) :
    (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆
      FmpzPolyBinCapPost st r a b A B A alloc1 allocA allocB dRes1 dA dB ⋆ R) m1 := by
  have _ := hlt
  unfold FlintPolyCtxPtrs FmpzPolyBinCapPost FmpzPolyBinCapRest
  unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1
  by_cases hrb : r = b
  · subst hrb
    have hra : r ≠ a := fun h => hneq h rfl
    simp only [↓reduceIte, hra] at hm1 ⊢; framecalc using hm1
  · have hab' : a ≠ b := fun h => hrb (hab h)
    by_cases hra : r = a
    · subst hra; simp only [hrb, ↓reduceIte] at hm1 ⊢; framecalc using hm1
    · simp only [hra, hrb, ↓reduceIte] at hm1
      simp only [hra, hrb, hab', ↓reduceIte]; framecalc using hm1

theorem binCap_lt_set_repack_fail {ctx pool arena r a b : BitVec 64} {st : PoolState}
    {ar1 : ArenaState} {A B : FmpzPoly} {alloc1 allocA allocB : Nat}
    {dRes1 dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hneq : r = a → r ≠ b) (hab : a = b → r = b)
    (hm1 : (FlintArenaAt arena ar1 ⋆ FmpzPolyUnaryCapFail st r a A alloc1 allocA dRes1 dA ⋆
      (if r = b then cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R
       else cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
            WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ R)) m1) :
    (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆
      FmpzPolyBinCapFail st r a b A B alloc1 allocA allocB dRes1 dA dB ⋆ R) m1 := by
  unfold FlintPolyCtxPtrs FmpzPolyBinCapFail FmpzPolyBinCapRest
  unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1
  by_cases hrb : r = b
  · subst hrb
    have hra : r ≠ a := fun h => hneq h rfl
    simp only [↓reduceIte, hra] at hm1 ⊢; framecalc using hm1
  · have hab' : a ≠ b := fun h => hrb (hab h)
    by_cases hra : r = a
    · subst hra; simp only [hrb, ↓reduceIte] at hm1 ⊢; framecalc using hm1
    · simp only [hra, hrb, ↓reduceIte] at hm1
      simp only [hra, hrb, hab', ↓reduceIte]; framecalc using hm1

theorem prem_alloc_fail_m {ctx pool arena r a b : BitVec 64} {st : PoolState}
    {ar : ArenaState} {A B : FmpzPoly} {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm1 : (FlintArenaAt arena ar.clearRetired ⋆
      (MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R)) m1) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpzPolyBinCapFail st r a b A B alloc allocA allocB dRes dA dB ⋆ R) m1 := by
  have hm1R : (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆
      R) m1 := by
    unfold FlintArenaAt at hm1 ⊢; dsimp only [ArenaState.clearRetired] at hm1
    rw [memDom_empty] at hm1; framecalc using hm1
  exact binCap_fail_m (by unfold FlintPolyCtxPtrs; framecalc using hm1R)

theorem prem_release_fail_m {ctx pool arena r a b w : BitVec 64} {stF : PoolState}
    {ar arF : ArenaState} {A B : FmpzPoly} {alloc allocA allocB : Nat}
    {dRes dA dB : BitVec 64 → Prop} {wWs : List (BitVec 64)} {R : Mem 64 → Prop} {mF : Mem 64}
    (hwfF : arF.Wf) (hbuf : arF.bufPtr = ar.bufPtr) (hcap : arF.cap = ar.cap)
    (htop : ar.top ≤ arF.top) (hlenF : wWs.length = A.length) (hfit : 8 * A.length ≤ 2 ^ 64)
    (hArDom : ∀ k, inRange w (8 * A.length) k ∨ arF.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hmF : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
      FlintArenaAt arena arF ⋆ array64 w wWs ⋆ MemDom ar.retired ⋆
      FmpzPolyBinCapPre stF r a b A B alloc allocA allocB dRes dA dB ⋆ R) mF) :
    storeOk mF i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stF ar ⋆
      FmpzPolyBinCapFail stF r a b A B alloc allocA allocB dRes dA dB ⋆ R)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hr := sep_mono (P' := MemDom (inRange w (8 * wWs.length)))
    (fun _ ha => region_to_memDom (by omega) (array64_to_region (by omega) ha))
    (by framecalc using hmF : (array64 w wWs ⋆ _) mF)
  rw [hlenF] at hr
  obtain ⟨hstTop, mF'⟩ := arena_release_frame (ar0 := ar) (arF := arF)
    (dDead := inRange w (8 * A.length)) hwfF hbuf hcap htop hArDom
    (by framecalc using hr : (FlintArenaAt arena arF ⋆ MemDom (inRange w (8 * A.length)) ⋆
      MemDom ar.retired ⋆ _) mF)
  exact ⟨hstTop, binCap_fail_m (by unfold FlintPolyCtxPtrs; framecalc using mF')⟩

theorem prem_copy_finish_m {ctx pool arena r a b w cR rl : BitVec 64} {st4 : PoolState}
    {ar arF : ArenaState} {A B P : FmpzPoly} {nR alloc allocA allocB : Nat}
    {dRes dA dB : BitVec 64 → Prop} {wWs4 wsC : List (BitVec 64)} {R : Mem 64 → Prop} {mc : Mem 64}
    (hwfF : arF.Wf) (hbuf : arF.bufPtr = ar.bufPtr) (hcap : arF.cap = ar.cap)
    (htop : ar.top ≤ arF.top) (hwLen4 : wWs4.length = A.length) (hfit : 8 * A.length ≤ 2 ^ 64)
    (hlenC : wsC.length = alloc) (hltR : alloc < 2 ^ 58) (hfitAl : rl.toNat ≤ alloc)
    (hPlen : P.length = rl.toNat) (hPnorm : zPolyIsNormal P)
    (htkC : wsC.take rl.toNat = wWs4.take rl.toNat)
    (hdenP : BigIntListDenotes st4 (wWs4.take rl.toNat) P)
    (hdRes : ∀ k, dRes k ↔ inRange r 24 k ∨ inRange cR (8 * alloc) k)
    (hArDom : ∀ k, inRange w (8 * A.length) k ∨ arF.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hmc : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
      FlintArenaAt arena arF ⋆ array64 w wWs4 ⋆ MemDom ar.retired ⋆ cell64 r cR ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 nR) ⋆ cell64 (r + 16#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cR wsC ⋆ FmpzPolyBinCapRest st4 r a b A B allocA allocB dA dB ⋆ R) mc) :
    storeOk mc i64 (r + 8#64) ∧
    storeOk (storeMem mc i64 (r + 8#64) rl) i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st4 ar ⋆
      FmpzPolyBinCapPost st4 r a b A B P alloc allocA allocB dRes dA dB ⋆ R)
      (storeMem (storeMem mc i64 (r + 8#64) rl) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨hstLen, hmc1⟩ := store_cell64 rl
    (by framecalc using hmc : (cell64 (r + 8#64) (BitVec.ofNat 64 nR) ⋆ _) mc)
  have hr := sep_mono (P' := MemDom (inRange w (8 * wWs4.length)))
    (fun _ ha => region_to_memDom (by omega) (array64_to_region (by omega) ha))
    (by framecalc using hmc1 : (array64 w wWs4 ⋆ _) (storeMem mc i64 (r + 8#64) rl))
  rw [hwLen4] at hr
  obtain ⟨hstTop, hmc2⟩ := arena_release_frame (ar0 := ar) (arF := arF)
    (dDead := inRange w (8 * A.length)) hwfF hbuf hcap htop hArDom
    (by framecalc using hr : (FlintArenaAt arena arF ⋆ MemDom (inRange w (8 * A.length)) ⋆
      MemDom ar.retired ⋆ _) (storeMem mc i64 (r + 8#64) rl))
  have hsplit : wsC = wsC.take rl.toNat ++ wsC.drop rl.toNat :=
    (List.take_append_drop rl.toNat wsC).symm
  have hrlBv : rl = BitVec.ofNat 64 P.length := bv64_eq_ofNat_of_toNat hPlen.symm
  have hpack := fmpzPolyAtCap_withDom_pack (st := st4) (p := r) (cPtr := cR) (P := P)
    (hs := wsC.take rl.toNat) (tail := wsC.drop rl.toNat) (alloc := alloc) (D := dRes)
    (m := storeMem (storeMem mc i64 (r + 8#64) rl) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
    hPnorm (by simp [hlenC, hPlen]; omega) (by simp [hlenC]; omega) hltR
    (by rw [htkC]; exact hdenP) hdRes (by rw [← hsplit, ← hrlBv]; framecalc using hmc2)
  exact ⟨hstLen, hstTop, by unfold FlintPolyCtxPtrs FmpzPolyBinCapPost; framecalc using hpack⟩

theorem prem_steal_finish_m {ctx pool arena r a b w cR rl : BitVec 64} {st4 : PoolState}
    {ar : ArenaState} {A B P : FmpzPoly} {nR alloc allocA allocB : Nat}
    {dA dB : BitVec 64 → Prop} {wWs4 wsR : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hwLen4 : wWs4.length = A.length) (hlenR : wsR.length = alloc)
    (hltR : alloc < 2 ^ 58) (hltA : A.length < 2 ^ 58) (hrlLe : rl.toNat ≤ A.length)
    (hPlen : P.length = rl.toNat) (hPnorm : zPolyIsNormal P)
    (hdenP : BigIntListDenotes st4 (wWs4.take rl.toNat) P)
    (hflatR : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
      FlintArenaAt arena (ar.clearRetired.bump (8 * A.length)) ⋆ array64 w wWs4 ⋆
      MemDom ar.retired ⋆ cell64 r cR ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 nR) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsR ⋆
      FmpzPolyBinCapRest st4 r a b A B allocA allocB dA dB ⋆ R) m4) :
    let m1 := storeMem m4 i64 r w
    let m2 := storeMem m1 i64 (r + 16#64) (BitVec.ofNat 64 A.length)
    let m3 := storeMem m2 i64 (r + 8#64) rl
    storeOk m4 i64 r ∧ storeOk m1 i64 (r + 16#64) ∧ storeOk m2 i64 (r + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st4
      ((ar.bump (8 * A.length)).retire (inRange cR (8 * alloc))) ⋆
      FmpzPolyBinCapPost st4 r a b A B P A.length allocA allocB
        (fun k => inRange r 24 k ∨ inRange w (8 * A.length) k) dA dB ⋆ R) m3 := by
  obtain ⟨hst1, hms1⟩ := store_cell64 w (by framecalc using hflatR : (cell64 r cR ⋆ _) m4)
  obtain ⟨hst2, hms2⟩ := store_cell64 (BitVec.ofNat 64 A.length)
    (by framecalc using hms1 :
      (cell64 (r + 16#64) (BitVec.ofNat 64 alloc) ⋆ _) (storeMem m4 i64 r w))
  obtain ⟨hst3, hms3⟩ := store_cell64 rl
    (by framecalc using hms2 : (cell64 (r + 8#64) (BitVec.ofNat 64 nR) ⋆ _)
      (storeMem (storeMem m4 i64 r w) i64 (r + 16#64) (BitVec.ofNat 64 A.length)))
  have hAbs0 : (FlintArenaAt arena (ar.bump (8 * A.length)) ⋆ array64 cR wsR ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆ array64 w wWs4 ⋆
       cell64 r w ⋆ cell64 (r + 8#64) rl ⋆ cell64 (r + 16#64) (BitVec.ofNat 64 A.length) ⋆
       FmpzPolyBinCapRest st4 r a b A B allocA allocB dA dB ⋆ R))
      (storeMem (storeMem (storeMem m4 i64 r w) i64 (r + 16#64)
        (BitVec.ofNat 64 A.length)) i64 (r + 8#64) rl) := by
    unfold FlintArenaAt at hms3 ⊢
    dsimp only [ArenaState.bump, ArenaState.clearRetired] at hms3 ⊢
    rw [memDom_empty] at hms3; framecalc using hms3
  have hAbs := arena_absorb_array64 (by omega : 8 * wsR.length ≤ 2 ^ 64) hAbs0
  rw [hlenR] at hAbs
  have hsplit : wWs4 = wWs4.take rl.toNat ++ wWs4.drop rl.toNat :=
    (List.take_append_drop rl.toNat wWs4).symm
  have hrlBv : rl = BitVec.ofNat 64 P.length := bv64_eq_ofNat_of_toNat hPlen.symm
  have hpack := fmpzPolyAtCap_withDom_pack (st := st4) (p := r) (cPtr := w) (P := P)
    (hs := wWs4.take rl.toNat) (tail := wWs4.drop rl.toNat) (alloc := A.length)
    (D := fun k => inRange r 24 k ∨ inRange w (8 * A.length) k)
    (m := storeMem (storeMem (storeMem m4 i64 r w) i64 (r + 16#64)
      (BitVec.ofNat 64 A.length)) i64 (r + 8#64) rl)
    hPnorm (by simp [hwLen4, hPlen]; omega) (by simp [hwLen4]; omega) hltA hdenP
    (fun _ => Iff.rfl) (by rw [← hsplit, ← hrlBv]; framecalc using hAbs)
  exact ⟨hst1, hst2, hst3, by unfold FlintPolyCtxPtrs FmpzPolyBinCapPost; framecalc using hpack⟩

theorem prem_steal_conserves {ar : ArenaState} {r cR w : BitVec 64} {alloc aLen : Nat}
    {dRes : BitVec 64 → Prop}
    (hdRes : ∀ k, dRes k ↔ inRange r 24 k ∨ inRange cR (8 * alloc) k)
    (hwEq : w = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top) :
    ar.Conserves ((ar.bump (8 * aLen)).retire (inRange cR (8 * alloc))) dRes
      (fun k => inRange r 24 k ∨ inRange w (8 * aLen) k) := by
  have hc := arena_steal_conserves (ar := ar) (resPtr := r) (cOld := cR) (tmpPtr := w)
    (allocOld := alloc) (tmpBytes := 8 * aLen) (totalBytes := 8 * aLen) (dRes := dRes)
    (dScratch := fun _ => False) hdRes
    (by intro k; dsimp only [ArenaState.clearRetired] at hwEq; rw [hwEq]; simp)
  intro k; have hk := hc k; dsimp only [ArenaState.retire] at hk ⊢; grind

theorem prem_scaled_spec {A B wZs2 Q2 : FmpzPoly} {rl steps : Nat}
    (hnormA : zPolyIsNormal A) (hnormB : zPolyIsNormal B) (hBne : B ≠ [])
    (hgeAB : B.length ≤ A.length) (hrlPos : 0 < rl) (hrlLe : rl ≤ B.length - 1)
    (hBsub : B.length - 1 ≤ A.length) (hzLen2 : wZs2.length = A.length)
    (hstLe : steps ≤ A.length - B.length + 1)
    (hnormW : zPolyNormalise wZs2 = wZs2.take rl)
    (hnzW : wZs2.getD (rl - 1) 0 ≠ 0)
    (hrel2 : zPolyScale (polyIntPow (zPolyLead B) steps) A =
      zPolyAdd (zPolyMul Q2 B) (zPolyNormalise wZs2)) :
    let mVal := polyIntPow (zPolyLead B) (A.length - B.length + 1 - steps)
    let P := (wZs2.take rl).map fun x => x * mVal
    P.length = rl ∧ zPolyPseudoRemSpec P A B := by
  intro mVal P
  have hlbNz : zPolyLead B ≠ 0 := by
    rw [zPolyLead_eq_getD hnormB hBne]; exact zPolyIsNormal_last_ne_zero hnormB hBne
  have hmValNz : mVal ≠ 0 := by
    dsimp [mVal]; rw [polyIntPow_eq_pow]; exact Int.pow_ne_zero hlbNz
  have hPlen : P.length = rl := by simp [P]; omega
  have hPsc : zPolyScale mVal (wZs2.take rl) = P := by
    unfold zPolyScale
    have hmap : (wZs2.take rl).map (fun x => mVal * x) = P := by
      apply List.ext_getElem (by simp [P]); intro k _ _; simp [P, Int.mul_comm]
    rw [hmap]
    have hlastNz : P.getD (P.length - 1) 0 ≠ 0 := by
      rw [list_getD_lt (by omega)]
      simp only [P, hPlen, List.getElem_map, List.getElem_take]
      rw [list_getD_lt (by omega)] at hnzW
      exact Int.mul_ne_zero hnzW hmValNz
    exact (zPolyIsNormal_of_last_ne_zero (Or.inr hlastNz)).symm
  have hPnorm : zPolyIsNormal P := by rw [← hPsc]; exact zPolyIsNormal_normalise _
  obtain ⟨Qfin, hQfin⟩ := pseudoRem_final_scale_inv hstLe hrel2
  rw [hnormW, hPsc] at hQfin
  refine ⟨hPlen, by rwa [← hnormB], hPnorm, Or.inr (by rw [← hnormB]; omega), ⟨Qfin, ?_⟩⟩
  rw [← hnormA, ← hnormB]; simp only [show ¬ A.length < B.length by omega, ↓reduceIte]; exact hQfin

theorem divexact_alloc_step {arena : BitVec 64} {ar arPrev : ArenaState}
    {dPrev : BitVec 64 → Prop} {p : BitVec 64} {nBytes : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfP : arPrev.Wf) (hbufP : arPrev.bufPtr = ar.bufPtr) (hcapP : arPrev.cap = ar.cap)
    (htopP : ar.top ≤ arPrev.top) (hnFit : nBytes ≤ 2 ^ 64)
    (hcovP : ∀ k, (dPrev k ∨ arPrev.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arPrev.top - ar.top) k)
    (hRes : (p = 0#64 ∧ (FlintArenaAt arena arPrev ⋆ MemDom dPrev ⋆ R) m) ∨
      (p = arPrev.bufPtr + BitVec.ofNat 64 arPrev.top ∧ p ≠ 0#64 ∧
       nBytes ≤ arPrev.cap - arPrev.top ∧ (arPrev.bump nBytes).Wf ∧
       arPrev.Extends (arPrev.bump nBytes) ∧
       (FlintArenaAt arena (arPrev.bump nBytes) ⋆ region p nBytes ⋆ MemDom dPrev ⋆ R) m)) :
    let dCur : BitVec 64 → Prop := if p = 0#64 then fun _ => False else inRange p nBytes
    let arNext := if p = 0#64 then arPrev else arPrev.bump nBytes
    arNext.Wf ∧ arNext.bufPtr = ar.bufPtr ∧ arNext.cap = ar.cap ∧ ar.top ≤ arNext.top ∧
    (∀ k, ((dPrev k ∨ dCur k) ∨ arNext.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arNext.top - ar.top) k) ∧
    (FlintArenaAt arena arNext ⋆ MemDom dPrev ⋆ MemDom dCur ⋆ R) m := by
  intro dCur arNext
  rcases hRes with ⟨rfl, hm⟩ | ⟨hpEq, hpNe, _, hwfN, _, hm⟩
  · refine ⟨hwfP, hbufP, hcapP, htopP, ?_, ?_⟩
    · intro k; simp only [dCur, arNext, ↓reduceIte, or_false]; exact hcovP k
    · simp only [dCur, arNext, ↓reduceIte, memDom_empty]; framecalc using hm
  · refine ⟨by simp only [arNext, hpNe, ↓reduceIte]; exact hwfN,
      by simp only [arNext, hpNe, ↓reduceIte]; exact hbufP,
      by simp only [arNext, hpNe, ↓reduceIte]; exact hcapP,
      by simp only [arNext, hpNe, ↓reduceIte, ArenaState.bump]; omega, ?_, ?_⟩
    · intro k; simp only [dCur, arNext, hpNe, ↓reduceIte]
      have h1 := hcovP k
      have hsub : (arPrev.top - ar.top) + nBytes = arPrev.top + nBytes - ar.top := by omega
      have hptr : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (arPrev.top - ar.top) =
          arPrev.bufPtr + BitVec.ofNat 64 arPrev.top := by
        rw [hbufP, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      have hlt64 : (arPrev.top - ar.top) + nBytes ≤ 2 ^ 64 := by
        have := hwfN.2.1; have := hwfN.1; dsimp [ArenaState.bump] at *; omega
      dsimp only [ArenaState.bump] at h1 ⊢
      rw [← hsub, inRange_add_iff hlt64, hptr, ← hpEq]; grind
    · simp only [dCur, arNext, hpNe, ↓reduceIte]
      rw [region_eq_memDom hnFit] at hm; framecalc using hm

theorem divexact_release3_fail_m {ctx pool arena q a b w qbuf remSlot rV : BitVec 64}
    {stF : PoolState} {ar ar3 : ArenaState} {A B : FmpzPoly} {alloc allocA allocB lenQN : Nat}
    {dRes dA dB : BitVec 64 → Prop} {wWs qWs : List (BitVec 64)} {R : Mem 64 → Prop} {mF : Mem 64}
    (hwf3 : ar3.Wf) (hbuf3 : ar3.bufPtr = ar.bufPtr) (hcap3 : ar3.cap = ar.cap)
    (htop3 : ar.top ≤ ar3.top) (hlW : wWs.length = A.length) (hlQ : qWs.length = lenQN)
    (hfitA : 8 * A.length ≤ 2 ^ 64) (hfitQ : 8 * lenQN ≤ 2 ^ 64)
    (hcov : ∀ k, ((inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
      inRange remSlot 8 k) ∨ ar3.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hmF : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
      FlintArenaAt arena ar3 ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆ cell64 remSlot rV ⋆
      MemDom ar.retired ⋆ FmpzPolyBinCapPre stF q a b A B alloc allocA allocB dRes dA dB ⋆ R) mF) :
    storeOk mF i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stF ar ⋆
      FmpzPolyBinCapFail stF q a b A B alloc allocA allocB dRes dA dB ⋆ R)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := sep_mono (P' := MemDom (inRange w (8 * wWs.length)))
    (fun _ ha => region_to_memDom (by omega) (array64_to_region (by omega) ha))
    (by framecalc using hmF : (array64 w wWs ⋆ _) mF)
  rw [hlW] at h1
  have h2 := sep_mono (P' := MemDom (inRange qbuf (8 * qWs.length)))
    (fun _ ha => region_to_memDom (by omega) (array64_to_region (by omega) ha))
    (by framecalc using h1 : (array64 qbuf qWs ⋆ _) mF)
  rw [hlQ] at h2
  have h3 := sep_mono (P' := MemDom (inRange remSlot 8))
    (fun _ hc => region_to_memDom (by decide) (cell64_to_region hc))
    (by framecalc using h2 : (cell64 remSlot rV ⋆ _) mF)
  have h4 := memDom_merge (by framecalc using h3 :
    (MemDom (inRange qbuf (8 * lenQN)) ⋆ MemDom (inRange remSlot 8) ⋆ _) mF)
  have h5 := memDom_merge (by framecalc using h4 :
    (MemDom (inRange w (8 * A.length)) ⋆
     MemDom (fun k => inRange qbuf (8 * lenQN) k ∨ inRange remSlot 8 k) ⋆ _) mF)
  obtain ⟨hstTop, mF'⟩ := arena_release_frame (ar0 := ar) (arF := ar3)
    (dDead := fun k => inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
      inRange remSlot 8 k) hwf3 hbuf3 hcap3 htop3 hcov
    (by framecalc using h5 : (FlintArenaAt arena ar3 ⋆
      MemDom (fun k => inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
        inRange remSlot 8 k) ⋆ MemDom ar.retired ⋆ _) mF)
  exact ⟨hstTop, binCap_fail_m (by unfold FlintPolyCtxPtrs; framecalc using mF')⟩

theorem divexact_copy3_finish_m {ctx pool arena q a b w qbuf remSlot rV cR ql : BitVec 64}
    {st4 : PoolState} {ar ar3 : ArenaState} {A B Qp : FmpzPoly} {nR alloc allocA allocB lenQN : Nat}
    {dRes dA dB : BitVec 64 → Prop} {wWs4 qWs4 wsC : List (BitVec 64)} {R : Mem 64 → Prop}
    {mc : Mem 64}
    (hwf3 : ar3.Wf) (hbuf3 : ar3.bufPtr = ar.bufPtr) (hcap3 : ar3.cap = ar.cap)
    (htop3 : ar.top ≤ ar3.top) (hlW : wWs4.length = A.length) (hlQ : qWs4.length = lenQN)
    (hfitA : 8 * A.length ≤ 2 ^ 64) (hfitQ : 8 * lenQN ≤ 2 ^ 64)
    (hlenC : wsC.length = alloc) (hltR : alloc < 2 ^ 58) (hfitAl : ql.toNat ≤ alloc)
    (hQpLen : Qp.length = ql.toNat) (hQpNorm : zPolyIsNormal Qp)
    (htkC : wsC.take ql.toNat = qWs4.take ql.toNat)
    (hdenQp : BigIntListDenotes st4 (qWs4.take ql.toNat) Qp)
    (hdRes : ∀ k, dRes k ↔ inRange q 24 k ∨ inRange cR (8 * alloc) k)
    (hcov : ∀ k, ((inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
      inRange remSlot 8 k) ∨ ar3.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hmc : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
      FlintArenaAt arena ar3 ⋆ array64 w wWs4 ⋆ array64 qbuf qWs4 ⋆ cell64 remSlot rV ⋆
      MemDom ar.retired ⋆ cell64 q cR ⋆ cell64 (q + 8#64) (BitVec.ofNat 64 nR) ⋆
      cell64 (q + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsC ⋆
      FmpzPolyBinCapRest st4 q a b A B allocA allocB dA dB ⋆ R) mc) :
    storeOk mc i64 (q + 8#64) ∧
    storeOk (storeMem mc i64 (q + 8#64) ql) i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st4 ar ⋆
      FmpzPolyBinCapPost st4 q a b A B Qp alloc allocA allocB dRes dA dB ⋆ R)
      (storeMem (storeMem mc i64 (q + 8#64) ql) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨hstLen, hmc1⟩ := store_cell64 ql
    (by framecalc using hmc : (cell64 (q + 8#64) (BitVec.ofNat 64 nR) ⋆ _) mc)
  have h1 := sep_mono (P' := MemDom (inRange w (8 * wWs4.length)))
    (fun _ ha => region_to_memDom (by omega) (array64_to_region (by omega) ha))
    (by framecalc using hmc1 : (array64 w wWs4 ⋆ _) (storeMem mc i64 (q + 8#64) ql))
  rw [hlW] at h1
  have h2 := sep_mono (P' := MemDom (inRange qbuf (8 * qWs4.length)))
    (fun _ ha => region_to_memDom (by omega) (array64_to_region (by omega) ha))
    (by framecalc using h1 : (array64 qbuf qWs4 ⋆ _) (storeMem mc i64 (q + 8#64) ql))
  rw [hlQ] at h2
  have h3 := sep_mono (P' := MemDom (inRange remSlot 8))
    (fun _ hc => region_to_memDom (by decide) (cell64_to_region hc))
    (by framecalc using h2 : (cell64 remSlot rV ⋆ _) (storeMem mc i64 (q + 8#64) ql))
  have h4 := memDom_merge (by framecalc using h3 :
    (MemDom (inRange qbuf (8 * lenQN)) ⋆ MemDom (inRange remSlot 8) ⋆ _)
      (storeMem mc i64 (q + 8#64) ql))
  have h5 := memDom_merge (by framecalc using h4 :
    (MemDom (inRange w (8 * A.length)) ⋆
     MemDom (fun k => inRange qbuf (8 * lenQN) k ∨ inRange remSlot 8 k) ⋆ _)
      (storeMem mc i64 (q + 8#64) ql))
  obtain ⟨hstTop, hmc2⟩ := arena_release_frame (ar0 := ar) (arF := ar3)
    (dDead := fun k => inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
      inRange remSlot 8 k) hwf3 hbuf3 hcap3 htop3 hcov
    (by framecalc using h5 : (FlintArenaAt arena ar3 ⋆
      MemDom (fun k => inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
        inRange remSlot 8 k) ⋆ MemDom ar.retired ⋆ _) (storeMem mc i64 (q + 8#64) ql))
  have hsplit : wsC = wsC.take ql.toNat ++ wsC.drop ql.toNat :=
    (List.take_append_drop ql.toNat wsC).symm
  have hqlBv : ql = BitVec.ofNat 64 Qp.length := bv64_eq_ofNat_of_toNat hQpLen.symm
  have hpack := fmpzPolyAtCap_withDom_pack (st := st4) (p := q) (cPtr := cR) (P := Qp)
    (hs := wsC.take ql.toNat) (tail := wsC.drop ql.toNat) (alloc := alloc) (D := dRes)
    (m := storeMem (storeMem mc i64 (q + 8#64) ql) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
    hQpNorm (by simp [hlenC, hQpLen]; omega) (by simp [hlenC]; omega) hltR
    (by rw [htkC]; exact hdenQp) hdRes (by rw [← hsplit, ← hqlBv]; framecalc using hmc2)
  exact ⟨hstLen, hstTop, by unfold FlintPolyCtxPtrs FmpzPolyBinCapPost; framecalc using hpack⟩

theorem divexact_steal3_finish_m {ctx pool arena q a b w qbuf remSlot rV cR ql : BitVec 64}
    {st4 : PoolState} {ar ar3 : ArenaState} {A B Qp : FmpzPoly} {nR alloc allocA allocB lenQN : Nat}
    {dRes dA dB : BitVec 64 → Prop} {wWs4 qWs4 wsR : List (BitVec 64)} {R : Mem 64 → Prop}
    {m4 : Mem 64}
    (hwf3 : ar3.Wf) (hbuf3 : ar3.bufPtr = ar.bufPtr) (hcap3 : ar3.cap = ar.cap)
    (htop3 : ar.top ≤ ar3.top) (hretEmpty : ar3.retired = fun _ => False)
    (hlW : wWs4.length = A.length) (hlQ : qWs4.length = lenQN) (hlenR : wsR.length = alloc)
    (hltR : alloc < 2 ^ 58) (hltA : A.length < 2 ^ 58) (hltQ : lenQN < 2 ^ 58)
    (hqlLe : ql.toNat ≤ lenQN) (hQpLen : Qp.length = ql.toNat) (hQpNorm : zPolyIsNormal Qp)
    (hdenQp : BigIntListDenotes st4 (qWs4.take ql.toNat) Qp)
    (hdRes : ∀ k, dRes k ↔ inRange q 24 k ∨ inRange cR (8 * alloc) k)
    (hcov : ∀ k, ((inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
      inRange remSlot 8 k) ∨ ar3.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hflatR : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
      FlintArenaAt arena ar3 ⋆ array64 w wWs4 ⋆ array64 qbuf qWs4 ⋆ cell64 remSlot rV ⋆
      MemDom ar.retired ⋆ cell64 q cR ⋆ cell64 (q + 8#64) (BitVec.ofNat 64 nR) ⋆
      cell64 (q + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsR ⋆
      FmpzPolyBinCapRest st4 q a b A B allocA allocB dA dB ⋆ R) m4) :
    let m1 := storeMem m4 i64 q qbuf
    let m2 := storeMem m1 i64 (q + 16#64) (BitVec.ofNat 64 lenQN)
    let m3 := storeMem m2 i64 (q + 8#64) ql
    let ar' := ((((⟨ar.bufPtr, ar3.top, ar.cap, ar.retired⟩ : ArenaState).retire
      (inRange cR (8 * alloc))).retire (inRange w (8 * A.length))).retire (inRange remSlot 8))
    let dNew : BitVec 64 → Prop := fun k => inRange q 24 k ∨ inRange qbuf (8 * lenQN) k
    storeOk m4 i64 q ∧ storeOk m1 i64 (q + 16#64) ∧ storeOk m2 i64 (q + 8#64) ∧
    ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' dRes dNew ∧
    (FlintPolyCtxPtrs ctx pool arena st4 ar' ⋆
      FmpzPolyBinCapPost st4 q a b A B Qp lenQN allocA allocB dNew dA dB ⋆ R) m3 := by
  obtain ⟨hst1, hms1⟩ := store_cell64 qbuf (by framecalc using hflatR : (cell64 q cR ⋆ _) m4)
  obtain ⟨hst2, hms2⟩ := store_cell64 (BitVec.ofNat 64 lenQN)
    (by framecalc using hms1 :
      (cell64 (q + 16#64) (BitVec.ofNat 64 alloc) ⋆ _) (storeMem m4 i64 q qbuf))
  obtain ⟨hst3, hms3⟩ := store_cell64 ql
    (by framecalc using hms2 : (cell64 (q + 8#64) (BitVec.ofNat 64 nR) ⋆ _)
      (storeMem (storeMem m4 i64 q qbuf) i64 (q + 16#64) (BitVec.ofNat 64 lenQN)))
  have hRe : (FlintArenaAt arena ⟨ar.bufPtr, ar3.top, ar.cap, ar.retired⟩ ⋆ array64 cR wsR ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆ array64 w wWs4 ⋆
       array64 qbuf qWs4 ⋆ cell64 remSlot rV ⋆ cell64 q qbuf ⋆ cell64 (q + 8#64) ql ⋆
       cell64 (q + 16#64) (BitVec.ofNat 64 lenQN) ⋆
       FmpzPolyBinCapRest st4 q a b A B allocA allocB dA dB ⋆ R))
      (storeMem (storeMem (storeMem m4 i64 q qbuf) i64 (q + 16#64)
        (BitVec.ofNat 64 lenQN)) i64 (q + 8#64) ql) := by
    unfold FlintArenaAt at hms3 ⊢
    rw [hbuf3, hcap3, hretEmpty, memDom_empty] at hms3; framecalc using hms3
  have hA1 := arena_absorb_array64 (by omega : 8 * wsR.length ≤ 2 ^ 64) hRe
  rw [hlenR] at hA1
  have hA2 := arena_absorb_array64 (by omega : 8 * wWs4.length ≤ 2 ^ 64)
    (by framecalc using hA1 : (FlintArenaAt arena _ ⋆ array64 w wWs4 ⋆ _)
      (storeMem (storeMem (storeMem m4 i64 q qbuf) i64 (q + 16#64)
        (BitVec.ofNat 64 lenQN)) i64 (q + 8#64) ql))
  rw [hlW] at hA2
  have hc := sep_mono (P' := region remSlot 8) (fun _ h => cell64_to_region h)
    (by framecalc using hA2 : (cell64 remSlot rV ⋆ _)
      (storeMem (storeMem (storeMem m4 i64 q qbuf) i64 (q + 16#64)
        (BitVec.ofNat 64 lenQN)) i64 (q + 8#64) ql))
  have hA3 := arena_absorb_region (a := remSlot) (n := 8) (by decide)
    (by framecalc using hc : (FlintArenaAt arena _ ⋆ region remSlot 8 ⋆ _)
      (storeMem (storeMem (storeMem m4 i64 q qbuf) i64 (q + 16#64)
        (BitVec.ofNat 64 lenQN)) i64 (q + 8#64) ql))
  have hsplit : qWs4 = qWs4.take ql.toNat ++ qWs4.drop ql.toNat :=
    (List.take_append_drop ql.toNat qWs4).symm
  have hqlBv : ql = BitVec.ofNat 64 Qp.length := bv64_eq_ofNat_of_toNat hQpLen.symm
  have hpack := fmpzPolyAtCap_withDom_pack (st := st4) (p := q) (cPtr := qbuf) (P := Qp)
    (hs := qWs4.take ql.toNat) (tail := qWs4.drop ql.toNat) (alloc := lenQN)
    (D := fun k => inRange q 24 k ∨ inRange qbuf (8 * lenQN) k)
    (m := storeMem (storeMem (storeMem m4 i64 q qbuf) i64 (q + 16#64)
      (BitVec.ofNat 64 lenQN)) i64 (q + 8#64) ql)
    hQpNorm (by simp [hlQ, hQpLen]; omega) (by simp [hlQ]; omega) hltQ hdenQp
    (fun _ => Iff.rfl) (by rw [← hsplit, ← hqlBv]; framecalc using hA3)
  have har'Wf : ((((⟨ar.bufPtr, ar3.top, ar.cap, ar.retired⟩ : ArenaState).retire
      (inRange cR (8 * alloc))).retire (inRange w (8 * A.length))).retire
      (inRange remSlot 8)).Wf := by
    obtain ⟨ht3, hc3, hm3, hp3, hf3⟩ := hwf3
    rw [hcap3] at ht3 hc3 hf3; rw [hbuf3] at hp3 hf3
    exact ⟨ht3, hc3, hm3, hp3, hf3⟩
  have har'Ext : ar.Extends ((((⟨ar.bufPtr, ar3.top, ar.cap, ar.retired⟩ : ArenaState).retire
      (inRange cR (8 * alloc))).retire (inRange w (8 * A.length))).retire (inRange remSlot 8)) :=
    ⟨rfl, rfl, htop3, fun k hk => Or.inl (Or.inl (Or.inl hk))⟩
  have har'Cons : ar.Conserves ((((⟨ar.bufPtr, ar3.top, ar.cap, ar.retired⟩ : ArenaState).retire
      (inRange cR (8 * alloc))).retire (inRange w (8 * A.length))).retire (inRange remSlot 8))
      dRes (fun k => inRange q 24 k ∨ inRange qbuf (8 * lenQN) k) := by
    intro k; have hd1 := hdRes k; have hc0 := hcov k; rw [hretEmpty] at hc0
    dsimp only [ArenaState.retire, ArenaState.Delta]; grind
  exact ⟨hst1, hst2, hst3, har'Wf, har'Ext, har'Cons,
    by unfold FlintPolyCtxPtrs FmpzPolyBinCapPost; framecalc using hpack⟩

/-! ## 3. Shared Generic Loop `Expr` Builders & WP Lemmas -/

end

@[expose] public section

/-- C0 loop `u64 i = 0; while (i < lenA) { w[i] = a->coeffs[i]; i = i + 1; }` followed by
`onDone p`. -/
abbrev polyCopyAToWExpr (a w lenA : BitVec 64) (onDone : Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var p.1, Arg.var lenA, ()) } fun p1 =>
    .jnz (Arg.var p1.1)
      (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.1, Arg.imm 8, ()) }
        fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p2.1, ()) }
        fun p3 =>
       .load i64 (Arg.var a) fun ldA =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.1, Arg.imm 8, ()) }
        fun p4 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ldA, Arg.var p4.1, ()) }
        fun p5 =>
       .load i64 (Arg.var p5.1) fun ldV =>
       .store (Arg.var ldV) (Arg.var p3.1)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.1, Arg.imm 1, ()) } fun pN =>
          .jump Js.1 (Arg.var pN.1, ())))
      (onDone p)) .nil) fun Js => .jump Js.1 (Arg.imm 0, ())

/-- C0 loop `while (len > 0 && src[len - 1] == BI_ZERO) { len = len - 1; }` starting from
`initLen`, followed by `onDone p`. -/
abbrev polyTrimLoopExpr (src initLen : BitVec 64) (onDone : Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => onDone p) .nil) fun Js1 =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
              args := (Arg.var p.1, Arg.imm 0, ()) } fun p1 =>
      .jnz (Arg.var p1.1)
        (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p.1, Arg.imm 1, ()) }
          fun p2 =>
         .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p2.1, Arg.imm 8, ()) }
          fun p3 =>
         .let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var src, Arg.var p3.1, ()) } fun p4 =>
         .load i64 (Arg.var p4.1) fun ld =>
         .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                 args := (Arg.var ld, Arg.imm 1, ()) } fun p5 =>
         .jnz (Arg.var p5.1)
           (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.var p.1, Arg.imm 1, ()) } fun pN =>
            .jump Js.1 (Arg.var pN.1, ()))
           (.jump Js1.1 ()))
        (.jump Js1.1 ())) .nil) fun Js => .jump Js.1 (Arg.var initLen, ())

/-- C0 copy-or-steal tail shared by `fmpz_poly_pseudo_rem` and `fmpz_poly_divexact`. -/
abbrev polyCopyOrStealExpr (resPtr srcPtr arenaPtr savedTop outLen srcCap : BitVec 64) :
    Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var resPtr, Arg.imm 16, ()) }
    fun p3 => .load i64 (Arg.var p3.1) fun ld =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
            args := (Arg.var ld, Arg.var outLen, ()) } fun p4 =>
    .jnz (Arg.var p4.1)
      (.group (sig := [[i64]]) (fun Js => .cons (fun p5 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                args := (Arg.var p5.1, Arg.var outLen, ()) } fun p6 =>
        .jnz (Arg.var p6.1)
          (.load i64 (Arg.var resPtr) fun ldR =>
           .let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p5.1, Arg.imm 8, ()) } fun pA =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ldR, Arg.var pA.1, ()) } fun pB =>
           .let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p5.1, Arg.imm 8, ()) } fun p7 =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var srcPtr, Arg.var p7.1, ()) } fun p8 =>
           .load i64 (Arg.var p8.1) fun ldS =>
           .store (Arg.var ldS) (Arg.var pB.1)
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p5.1, Arg.imm 1, ()) } fun pN =>
              .jump Js.1 (Arg.var pN.1, ())))
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var resPtr, Arg.imm 8, ()) } fun p7 =>
           .store (Arg.var (t := i64) outLen) (Arg.var p7.1)
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.imm 8, ()) } fun p8 =>
              .store (Arg.var (t := i64) savedTop) (Arg.var p8.1) (.ret (Arg.imm 1, ()))))) .nil)
       fun Js => .jump Js.1 (Arg.imm 0, ()))
      (.store (Arg.var (t := i64) srcPtr) (Arg.var resPtr)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var resPtr, Arg.imm 16, ()) } fun p5 =>
         .store (Arg.var (t := i64) srcCap) (Arg.var p5.1)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var resPtr, Arg.imm 8, ()) } fun p6 =>
            .store (Arg.var (t := i64) outLen) (Arg.var p6.1) (.ret (Arg.imm 1, ())))))

/-- C0 loop `i = 0; while (i < bound) { if (w[i] != BI_ZERO) { t = bi_mul(pool, w[i], fac);
if (t == BI_OOM) { arena->top = savedTop; return 0; } w[i] = t; } i = i + 1; }` followed by
`onDone p`. -/
abbrev polyScaleBufLoopExpr (pool arena savedTop w bound fac : BitVec 64)
    (onDone : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var p.1, Arg.var bound, ()) } fun p1 =>
    .jnz (Arg.var p1.1)
      (.group (sig := [[]]) (fun _ => .cons (fun _ =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.1, Arg.imm 1, ()) } fun pN =>
        .jump Js.1 (Arg.var pN.1, ())) .nil) fun Js1 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.1, Arg.imm 8, ()) }
         fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p2.1, ()) }
         fun p3 =>
       .load i64 (Arg.var p3.1) fun ld =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (Arg.var ld, Arg.imm 1, ()) } fun p4 =>
       .jnz (Arg.var p4.1)
         (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.1, Arg.imm 8, ()) }
           fun p5 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p5.1, ()) }
           fun p6 =>
          .load i64 (Arg.var p6.1) fun ld2 =>
          .call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
            (Arg.var pool, Arg.var ld2, Arg.var fac, ()) fun pt =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var pt.1, Arg.imm 0, ()) } fun p7 =>
          .jnz (Arg.var p7.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
             .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
            (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p.1, Arg.imm 8, ()) } fun p8 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var w, Arg.var p8.1, ()) } fun p9 =>
             .store (Arg.var (t := i64) pt.1) (Arg.var p9.1) (.jump Js1.1 ())))
         (.jump Js1.1 ()))
      (onDone p)) .nil) fun Js => .jump Js.1 (Arg.imm 0, ())

/-- C0 inner loop `j = 0; while (j < lenB) { bj = b->coeffs[j]; if (bj != BI_ZERO) { ... } j++; }`
used by `fmpz_poly_divexact`, ending with `onDone`. -/
abbrev divexactInnerJExpr (pool arena savedTop b w lenB kPrev qv : BitVec 64)
    (onDone : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var p.1, Arg.var lenB, ()) } fun p1 =>
    .jnz (Arg.var p1.1)
      (.load i64 (Arg.var b) fun ldB =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.1, Arg.imm 8, ()) }
         fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ldB, Arg.var p2.1, ()) }
         fun p3 =>
       .load i64 (Arg.var p3.1) fun ldBj =>
       .group (sig := [[]]) (fun _ => .cons (fun _ =>
         .let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.1, Arg.imm 1, ()) } fun pN =>
         .jump Js.1 (Arg.var pN.1, ())) .nil) fun Js1 =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (Arg.var ldBj, Arg.imm 1, ()) } fun p4 =>
       .jnz (Arg.var p4.1)
         (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
            (Arg.var pool, Arg.var qv, Arg.var ldBj, ()) fun p5 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var p5.1, Arg.imm 0, ()) } fun p6 =>
          .jnz (Arg.var p6.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
             .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var kPrev, Arg.var p.1, ()) } fun p7 =>
             .let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p7.1, Arg.imm 8, ()) } fun p8 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var w, Arg.var p8.1, ()) } fun p9 =>
             .load i64 (Arg.var p9.1) fun ldW =>
             .call (as := [i64, i64, i64]) (bs := [i64]) "bi_sub"
               (Arg.var pool, Arg.var ldW, Arg.var p5.1, ()) fun p10 =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var p10.1, Arg.imm 0, ()) } fun p11 =>
             .jnz (Arg.var p11.1)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
                .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var kPrev, Arg.var p.1, ()) } fun pa =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var pa.1, Arg.imm 8, ()) } fun pb =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var w, Arg.var pb.1, ()) } fun pc =>
                .store (Arg.var (t := i64) p10.1) (Arg.var pc.1) (.jump Js1.1 ()))))
         (.jump Js1.1 ()))
      onDone) .nil) fun Js => .jump Js.1 (Arg.imm 0, ())

end

public section

theorem poly_copy_a_to_w_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r a b w : BitVec 64} {st : PoolState} {A B : FmpzPoly} {alloc allocA allocB : Nat}
    {dRes dA dB : BitVec 64 → Prop} {wInit : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {onDone : Tup Val [i64] → Expr Val Cont [i64]}
    (hAlt : A.length < 2 ^ 58) (hwInitLen : wInit.length = A.length)
    (hm1 : (array64 w wInit ⋆ FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆
      R) m1)
    (hCont : ∀ (i : BitVec 64) (wWs : List (BitVec 64)) (ml : Mem 64),
      i.toNat = A.length → wWs.length = A.length → BigIntListDenotes st wWs A →
      (array64 w wWs ⋆ FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) ml →
      wp Γ Q X (onDone (i, ())) ml) :
    wp Γ Q X (polyCopyAToWExpr a w (BitVec.ofNat 64 A.length) onDone) m1 := by
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold polyCopyAToWExpr
  refine wp_loop_vars1 (fun i => A.length - i.toNat)
    (fun i ml => ∃ wWs : List (BitVec 64), i.toNat ≤ A.length ∧ wWs.length = A.length ∧
      BigIntListDenotes st (wWs.take i.toNat) (A.take i.toNat) ∧
      (array64 w wWs ⋆ FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ R) ml) ?_ ?_
  · rintro _ i ml hBack ⟨wWs, hile, hwLen, hdenW, hml⟩; dsimp only [Blocks.get_here]
    fbranch hilt hige
    · rw [hANat] at hilt
      obtain ⟨cA, vA, hldCA, hldAi, hdAi⟩ := binCap_read_a hilt
        (by framecalc using hml :
          (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ _) ml)
      obtain ⟨hstOk, hm2⟩ := array64_store_idx (i := i) (v := vA) (by omega)
        (by framecalc using hml : (array64 w wWs ⋆ _) ml)
      have hi1 := bv64_add1_nat hilt (by omega)
      refine ⟨cA, hldCA, vA, hldAi, hstOk, ?_⟩; dsimp only [Arg.val, lift2]
      refine hBack (i + 1#64) _ (by omega) ⟨wWs.set i.toNat vA, by omega, by simp [hwLen], ?_,
        by framecalc using hm2⟩
      rw [hi1, list_take_set_prefix (by omega), List.take_succ_eq_append_getElem hilt]
      exact BigIntListDenotes.append hdenW ⟨hdAi, trivial⟩
    · rw [hANat] at hige; have hiEq : i.toNat = A.length := by omega
      rw [hiEq, List.take_of_length_le (l := wWs) (by omega),
        List.take_of_length_le (l := A) (Nat.le_refl _)] at hdenW
      exact hCont i wWs ml hiEq hwLen hdenW hml
  · intro J1 hJ1; wp_unfold
    exact hJ1 0#64 m1 ⟨wInit, Nat.zero_le _, hwInitLen, by simp [BigIntListDenotes], hm1⟩

theorem poly_trim_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {src initLen : BitVec 64} {st : PoolState} {ws : List (BitVec 64)} {zs : List Int}
    {R : Mem 64 → Prop} {m : Mem 64} {onDone : Tup Val [i64] → Expr Val Cont [i64]}
    (hinitLe : initLen.toNat ≤ ws.length) (hlenEq : ws.length = zs.length)
    (hden : BigIntListDenotes st ws zs)
    (hhi : ∀ k, initLen.toNat ≤ k → k < zs.length → zs.getD k 0 = 0)
    (hm : (array64 src ws ⋆ R) m)
    (hCont : ∀ (rl : BitVec 64), rl.toNat ≤ initLen.toNat →
      (∀ k, rl.toNat ≤ k → k < zs.length → zs.getD k 0 = 0) →
      (rl.toNat = 0 ∨ zs.getD (rl.toNat - 1) 0 ≠ 0) → wp Γ Q X (onDone (rl, ())) m) :
    wp Γ Q X (polyTrimLoopExpr src initLen onDone) m := by
  unfold polyTrimLoopExpr
  refine wp_loop_vars1 (fun rl => rl.toNat)
    (fun rl ml => m = ml ∧ rl.toNat ≤ initLen.toNat ∧
      ∀ k, rl.toNat ≤ k → k < zs.length → zs.getD k 0 = 0) ?_ ?_
  · rintro _ rl ml hBack ⟨rfl, hrlLe, hrlZ⟩; dsimp only [Blocks.get_here]
    refine wp_join0_same (rl.toNat = 0 ∨ zs.getD (rl.toNat - 1) 0 ≠ 0) ?_ ?_
    · intro _ hdone; dsimp only [Blocks.get_here]; exact hCont rl hrlLe hrlZ hdone
    · intro Jd hJd
      fbranch hpos h0
      · have hgt : 0 < rl.toNat := by simpa using hpos
        have hidx := bv64_sub1_nat (x := rl) (by omega)
        have hld : loadVal m i64 (src + (rl - 1#64) * 8#64) =
            some (ws[(rl - 1#64).toNat]'(by omega)) := array64_load_idx (by omega) hm
        have hd : BigInt.Denotes st (ws[rl.toNat - 1]'(by omega)) (zs[rl.toNat - 1]'(by omega)) :=
          BigIntListDenotes.getElem hden (rl.toNat - 1) (by omega) (by omega)
        refine ⟨ws[(rl - 1#64).toNat]'(by omega), hld, ?_⟩
        fbranch hz0 hzNz
        · simp only [hidx] at hz0
          have hz : zs[rl.toNat - 1]'(by omega) = 0 := (BigInt.Denotes.eq_one_iff hd).mp hz0
          refine hBack (rl - 1#64) m (by omega) ⟨rfl, by omega, fun k hk1 hk2 => ?_⟩
          by_cases hke : k = rl.toNat - 1
          · subst hke; rw [list_getD_lt (by omega)]; exact hz
          · exact hrlZ k (by omega) hk2
        · simp only [hidx] at hzNz
          have hnz : zs.getD (rl.toNat - 1) 0 ≠ 0 := by
            rw [list_getD_lt (by omega)]
            exact fun h => hzNz ((BigInt.Denotes.eq_one_iff hd).mpr h)
          exact hJd (Or.inr hnz)
      · have h0N : rl.toNat = 0 := by rw [show (0 : BitVec 64).toNat = 0 from rfl] at h0; omega
        exact hJd (Or.inl h0N)
  · intro Jr hJr; wp_unfold; exact hJr initLen m ⟨rfl, Nat.le_refl _, hhi⟩

theorem poly_copy_or_steal_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {resPtr srcPtr arenaPtr savedTop outLen srcCap : BitVec 64}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {srcWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (houtLe : outLen.toNat ≤ srcWs.length)
    (hm : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ array64 srcPtr srcWs ⋆ R) m)
    (hCopy : ∀ (cR : BitVec 64) (nR : Nat) (wsC : List (BitVec 64)) (mc : Mem 64),
      outLen.toNat ≤ alloc → wsC.length = alloc → alloc < 2 ^ 58 →
      wsC.take outLen.toNat = srcWs.take outLen.toNat →
      (∀ k, dRes k ↔ inRange resPtr 24 k ∨ inRange cR (8 * alloc) k) →
      (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 nR) ⋆
       cell64 (resPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsC ⋆
       array64 srcPtr srcWs ⋆ R) mc →
      storeOk mc i64 (resPtr + 8#64) ∧
      storeOk (storeMem mc i64 (resPtr + 8#64) outLen) i64 (arenaPtr + 8#64) ∧
      Q (1#64, ()) (storeMem (storeMem mc i64 (resPtr + 8#64) outLen) i64
        (arenaPtr + 8#64) savedTop))
    (hSteal : ∀ (cR : BitVec 64) (nR : Nat) (wsR : List (BitVec 64)),
      alloc < outLen.toNat → wsR.length = alloc → alloc < 2 ^ 58 →
      (∀ k, dRes k ↔ inRange resPtr 24 k ∨ inRange cR (8 * alloc) k) →
      (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 nR) ⋆
       cell64 (resPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsR ⋆
       array64 srcPtr srcWs ⋆ R) m →
      let m1 := storeMem m i64 resPtr srcPtr
      let m2 := storeMem m1 i64 (resPtr + 16#64) srcCap
      let m3 := storeMem m2 i64 (resPtr + 8#64) outLen
      storeOk m i64 resPtr ∧ storeOk m1 i64 (resPtr + 16#64) ∧
      storeOk m2 i64 (resPtr + 8#64) ∧ Q (1#64, ()) m3) :
    wp Γ Q X (polyCopyOrStealExpr resPtr srcPtr arenaPtr savedTop outLen srcCap) m := by
  obtain ⟨cR, nR, wsR, _, hlenR, hltR, hdRes, hflatR⟩ :=
    fmpzPolySlotCap_withDom_unpack (by framecalc using hm :
      (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ _) m)
  have hldAl : loadVal m i64 (resPtr + 16#64) = some (BitVec.ofNat 64 alloc) :=
    loadVal_cell64 (by framecalc using hflatR)
  have halNat : (BitVec.ofNat 64 alloc).toNat = alloc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold polyCopyOrStealExpr; wp_unfold; refine ⟨BitVec.ofNat 64 alloc, hldAl, ?_⟩
  fbranch hgeAl hltAl
  · have hfitAl : outLen.toNat ≤ alloc := by rw [← halNat]; exact hgeAl
    refine wp_loop_vars1 (fun i => outLen.toNat - i.toNat)
      (fun i mc => ∃ wsC : List (BitVec 64), i.toNat ≤ outLen.toNat ∧ wsC.length = alloc ∧
        wsC.take i.toNat = srcWs.take i.toNat ∧
        (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 nR) ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cR wsC ⋆
         array64 srcPtr srcWs ⋆ R) mc) ?_ ?_
    · rintro _ i mc hBackC ⟨wsC, hileC, hlenC, htkC, hmc⟩; dsimp only [Blocks.get_here]
      fbranch hiltC higeC
      · have hldCR : loadVal mc i64 resPtr = some cR := loadVal_cell64 (by framecalc using hmc)
        have hldSi : loadVal mc i64 (srcPtr + i * 8#64) = some (srcWs[i.toNat]'(by omega)) :=
          array64_load_idx (by omega) (by framecalc using hmc)
        obtain ⟨hstOk, hmc1⟩ := array64_store_idx (i := i) (v := srcWs[i.toNat]'(by omega))
          (by omega) (by framecalc using hmc : (array64 cR wsC ⋆ _) mc)
        have hi1 := bv64_add1_nat hiltC (by omega)
        refine ⟨cR, hldCR, srcWs[i.toNat]'(by omega), hldSi, hstOk, ?_⟩
        dsimp only [Arg.val, lift2]
        refine hBackC (i + 1#64) _ (by omega) ⟨wsC.set i.toNat (srcWs[i.toNat]'(by omega)),
          by omega, by simp [hlenC], ?_, by framecalc using hmc1⟩
        rw [hi1, list_take_set_prefix (by omega), htkC, List.take_succ_eq_append_getElem (by omega)]
      · have hiEqC : i.toNat = outLen.toNat := by omega
        rw [hiEqC] at htkC
        exact hCopy cR nR wsC mc hfitAl hlenC hltR htkC hdRes hmc
    · intro Jc hJc; wp_unfold
      exact hJc 0#64 m ⟨wsR, Nat.zero_le _, hlenR, by simp, by framecalc using hflatR⟩
  · have hltAlN : alloc < outLen.toNat := by rw [← halNat]; exact hltAl
    exact hSteal cR nR wsR hltAlN hlenR hltR hdRes (by framecalc using hflatR)

theorem poly_scale_buf_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    {pool arena savedTop w bound fac : BitVec 64} {st0 : PoolState} {facZ : Int}
    {wWs0 : List (BitVec 64)} {wZs0 : List Int} {P : PoolState → Mem 64 → Prop} {m0 : Mem 64}
    {onDone : Tup Val [i64] → Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hbLe : bound.toNat ≤ wWs0.length) (hlenEq : wWs0.length = wZs0.length)
    (hden0 : BigIntListDenotes st0 wWs0 wZs0)
    (hfac : BigInt.Denotes st0 fac facZ)
    (hPmono : ∀ {s1 s2 m}, s1.Extends s2 → P s1 m → P s2 m)
    (hm0 : (BiPool.At pool st0 ⋆ array64 w wWs0 ⋆ P st0) m0)
    (hFail : ∀ (stF : PoolState) (wWsF : List (BitVec 64)) (mF : Mem 64),
      stF.Wf → st0.Extends stF → wWsF.length = wWs0.length →
      (BiPool.At pool stF ⋆ array64 w wWsF ⋆ P stF) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hDone : ∀ (i : BitVec 64) (stF : PoolState) (wWsF : List (BitVec 64)) (wZsF : List Int)
      (mF : Mem 64), i.toNat = bound.toNat → stF.Wf → st0.Extends stF →
      wWsF.length = wWs0.length → wZsF.length = wZs0.length →
      BigIntListDenotes stF wWsF wZsF →
      (∀ k, k < wZs0.length → wZsF.getD k 0 =
        if k < bound.toNat then wZs0.getD k 0 * facZ else wZs0.getD k 0) →
      (BiPool.At pool stF ⋆ array64 w wWsF ⋆ P stF) mF → wp Γ Q X (onDone (i, ())) mF) :
    wp Γ Q X (polyScaleBufLoopExpr pool arena savedTop w bound fac onDone) m0 := by
  unfold polyScaleBufLoopExpr
  refine wp_loop_vars1 (fun i => bound.toNat - i.toNat)
    (fun i ml => ∃ (stl : PoolState) (wWsL : List (BitVec 64)) (wZsL : List Int),
      stl.Wf ∧ st0.Extends stl ∧ i.toNat ≤ bound.toNat ∧
      wWsL.length = wWs0.length ∧ wZsL.length = wZs0.length ∧ BigIntListDenotes stl wWsL wZsL ∧
      (∀ k, k < wZs0.length → wZsL.getD k 0 =
        if k < i.toNat then wZs0.getD k 0 * facZ else wZs0.getD k 0) ∧
      (BiPool.At pool stl ⋆ array64 w wWsL ⋆ P stl) ml) ?_ ?_
  · rintro _ i ml hBack ⟨stl, wWsL, wZsL, hwfL, hExtL, hile, hwLen, hzLen, hdenL, hinvL, hml⟩
    dsimp only [Blocks.get_here]
    fbranch hilt hige
    · have hldWi : loadVal ml i64 (w + i * 8#64) = some (wWsL[i.toNat]'(by omega)) :=
        array64_load_idx (by omega) (by framecalc using hml)
      have hdWi : BigInt.Denotes stl (wWsL[i.toNat]'(by omega)) (wZs0.getD i.toNat 0) := by
        have h1 := BigIntListDenotes.getElem hdenL i.toNat (by omega) (by omega)
        have h2 := hinvL i.toNat (by omega); rw [list_getD_lt (by omega)] at h2
        simp only [Nat.lt_irrefl, ↓reduceIte] at h2; rwa [← h2]
      have hi1 := bv64_add1_nat hilt (by omega)
      refine wp_join0 (fun mNext =>
        ∃ (stN : PoolState) (wWsN : List (BitVec 64)) (wZsN : List Int),
          stN.Wf ∧ st0.Extends stN ∧ wWsN.length = wWs0.length ∧ wZsN.length = wZs0.length ∧
          BigIntListDenotes stN wWsN wZsN ∧
          (∀ k, k < wZs0.length → wZsN.getD k 0 =
            if k < i.toNat + 1 then wZs0.getD k 0 * facZ else wZs0.getD k 0) ∧
          (BiPool.At pool stN ⋆ array64 w wWsN ⋆ P stN) mNext) ?_ ?_
      · rintro _ mNext ⟨stN, wWsN, wZsN, hwfN, hExtN, hwN, hzN, hdenN, hinvN, hmN⟩
        dsimp only [Blocks.get_here]; wp_unfold
        exact hBack (i + 1#64) mNext (by omega) ⟨stN, wWsN, wZsN, hwfN, hExtN, by omega, hwN, hzN,
          hdenN, by rw [hi1]; exact hinvN, hmN⟩
      · intro J1 hJ1; wp_unfold; refine ⟨wWsL[i.toNat]'(by omega), hldWi, ?_⟩
        fbranch hwiNz hwi0
        · refine ⟨wWsL[i.toNat]'(by omega), hldWi, ?_⟩
          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, wZs0.getD i.toNat 0, facZ, _, hwfL, hdWi, BigInt.Denotes.mono hExtL hfac,
            by framecalc using hml, ?_⟩
          dsimp only; intro t stN mN hwfN hExtLN htRes hmN
          have hExt0N := PoolState.Extends.trans hExtL hExtLN
          have hmN' := sep_mono (P' := P stN) (fun _ => hPmono hExtLN)
            (by framecalc using hmN : (P stl ⋆ _) mN)
          fbranch ht0 htNz
          · exact hFail stN wWsL mN hwfN hExt0N hwLen (by framecalc using hmN')
          · have htDen : BigInt.Denotes stN t (wZs0.getD i.toNat 0 * facZ) := by
              rcases htRes with h0 | hd
              · exact absurd h0 htNz
              · exact hd
            obtain ⟨hstOk, hmS⟩ := array64_store_idx (i := i) (v := t) (by omega)
              (by framecalc using hmN' : (array64 w wWsL ⋆ _) mN)
            refine ⟨hstOk, ?_⟩; dsimp only [Arg.val, lift2]
            exact hJ1 _ ⟨stN, wWsL.set i.toNat t, wZsL.set i.toNat (wZs0.getD i.toNat 0 * facZ),
              hwfN, hExt0N, by simp [hwLen], by simp [hzLen],
              div_set_denotes hExtLN (by omega) hdenL htDen,
              prem_loop1_set_inv (by omega) hzLen hinvL, by framecalc using hmS⟩
        · have hz0 : wZs0.getD i.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hdWi).mp hwi0
          exact hJ1 ml ⟨stl, wWsL, wZsL, hwfL, hExtL, hwLen, hzLen, hdenL,
            prem_loop1_zero_inv hz0 hinvL, hml⟩
    · have hiEq : i.toNat = bound.toNat := by omega
      rw [hiEq] at hinvL; exact hDone i stl wWsL wZsL ml hiEq hwfL hExtL hwLen hzLen hdenL hinvL hml
  · intro J0 hJ0; wp_unfold
    exact hJ0 0#64 m0 ⟨st0, wWs0, wZs0, hwf0, PoolState.Extends.refl st0, Nat.zero_le _, rfl, rfl,
      hden0, fun _ _ => by simp [show (0#64 : BitVec 64).toNat = 0 from rfl], hm0⟩

theorem divexact_inner_j_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    {pool arena savedTop q a b w kPrev qv : BitVec 64} {st5 : PoolState}
    {A B wZs4 : FmpzPoly} {qvZ : Int} {alloc allocA allocB : Nat}
    {dRes dA dB : BitVec 64 → Prop} {wWs4 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {onDone : Expr Val Cont [i64]}
    (hwf5 : st5.Wf) (hkPrevLe : kPrev.toNat + B.length ≤ A.length) (hAlt : A.length < 2 ^ 58)
    (hwLen4 : wWs4.length = A.length) (hzLen4 : wZs4.length = A.length)
    (hdenW4 : BigIntListDenotes st5 wWs4 wZs4) (hqvDen : BigInt.Denotes st5 qv qvZ)
    (hm0 : (BiPool.At pool st5 ⋆ array64 w wWs4 ⋆
      FmpzPolyBinCapPre st5 q a b A B alloc allocA allocB dRes dA dB ⋆ R) m0)
    (hFail : ∀ (stF : PoolState) (wWsF : List (BitVec 64)) (mF : Mem 64),
      stF.Wf → st5.Extends stF → wWsF.length = A.length →
      (BiPool.At pool stF ⋆ array64 w wWsF ⋆
       FmpzPolyBinCapPre stF q a b A B alloc allocA allocB dRes dA dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hDone : ∀ (st6 : PoolState) (wWs6 : List (BitVec 64)) (wZs6 : List Int) (m6 : Mem 64),
      st6.Wf → st5.Extends st6 → wWs6.length = A.length → wZs6.length = A.length →
      BigIntListDenotes st6 wWs6 wZs6 →
      (∀ t, t < A.length → wZs6.getD t 0 =
        if kPrev.toNat ≤ t ∧ t < kPrev.toNat + B.length
          then wZs4.getD t 0 - qvZ * B.getD (t - kPrev.toNat) 0
        else wZs4.getD t 0) →
      (BiPool.At pool st6 ⋆ array64 w wWs6 ⋆
       FmpzPolyBinCapPre st6 q a b A B alloc allocA allocB dRes dA dB ⋆ R) m6 →
      wp Γ Q X onDone m6) :
    wp Γ Q X (divexactInnerJExpr pool arena savedTop b w (BitVec.ofNat 64 B.length) kPrev qv
      onDone) m0 := by
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold divexactInnerJExpr
  refine wp_loop_vars1 (fun j => B.length - j.toNat)
    (fun j m6 => ∃ (st6 : PoolState) (wWs6 : List (BitVec 64)) (wZs6 : List Int),
      st6.Wf ∧ st5.Extends st6 ∧ j.toNat ≤ B.length ∧
      wWs6.length = A.length ∧ wZs6.length = A.length ∧ BigIntListDenotes st6 wWs6 wZs6 ∧
      (∀ t, t < A.length → wZs6.getD t 0 =
        if kPrev.toNat ≤ t ∧ t < kPrev.toNat + j.toNat
          then wZs4.getD t 0 - qvZ * B.getD (t - kPrev.toNat) 0
        else wZs4.getD t 0) ∧
      (BiPool.At pool st6 ⋆ array64 w wWs6 ⋆
       FmpzPolyBinCapPre st6 q a b A B alloc allocA allocB dRes dA dB ⋆ R) m6) ?_ ?_
  · rintro _ j m6 hBackJ ⟨st6, wWs6, wZs6, hwf6, hExt56, hjle, hwLen6, hzLen6, hdenW6, hinv6, hm6⟩
    dsimp only [Blocks.get_here]
    fbranch hjlt hjge
    · rw [hBNat] at hjlt
      obtain ⟨cB6, vB6, hldCB6, hldBj, hdBj⟩ := binCap_read_b hjlt
        (by framecalc using hm6 :
          (FmpzPolyBinCapPre st6 q a b A B alloc allocA allocB dRes dA dB ⋆ _) m6)
      have hj1 := bv64_add1_nat hjlt (by omega)
      have hkjNat : (kPrev + j).toNat = kPrev.toNat + j.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨cB6, hldCB6, vB6, hldBj, ?_⟩
      refine wp_join0 (fun m7 =>
        ∃ (st7 : PoolState) (wWs7 : List (BitVec 64)) (wZs7 : List Int),
          st7.Wf ∧ st5.Extends st7 ∧ wWs7.length = A.length ∧ wZs7.length = A.length ∧
          BigIntListDenotes st7 wWs7 wZs7 ∧
          (∀ t, t < A.length → wZs7.getD t 0 =
            if kPrev.toNat ≤ t ∧ t < kPrev.toNat + (j.toNat + 1)
              then wZs4.getD t 0 - qvZ * B.getD (t - kPrev.toNat) 0
            else wZs4.getD t 0) ∧
          (BiPool.At pool st7 ⋆ array64 w wWs7 ⋆
           FmpzPolyBinCapPre st7 q a b A B alloc allocA allocB dRes dA dB ⋆ R) m7) ?_ ?_
      · rintro _ m7 ⟨st7, wWs7, wZs7, hwf7, hExt57, hw7, hz7, hden7, hinv7, hm7⟩
        dsimp only [Blocks.get_here]; wp_unfold
        exact hBackJ (j + 1#64) m7 (by omega) ⟨st7, wWs7, wZs7, hwf7, hExt57, by omega, hw7, hz7,
          hden7, by rw [hj1]; exact hinv7, hm7⟩
      · intro Jbj hJbj; fbranch hbjNz hbj0
        · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨st6, qvZ, B[j.toNat]'hjlt, _, hwf6, BigInt.Denotes.mono hExt56 hqvDen, hdBj,
            by framecalc using hm6, ?_⟩
          dsimp only; intro prod st7 m7 hwf7 hExt67 hpRes hm7
          have hExt57 := PoolState.Extends.trans hExt56 hExt67
          have hm7' := sep_mono
            (P' := FmpzPolyBinCapPre st7 q a b A B alloc allocA allocB dRes dA dB)
            (fun _ => fmpzPolyBinCapPre_mono hExt67)
            (by framecalc using hm7 :
              (FmpzPolyBinCapPre st6 q a b A B alloc allocA allocB dRes dA dB ⋆ _) m7)
          fbranch hp0 hpNz
          · exact hFail st7 wWs6 m7 hwf7 hExt57 hwLen6 (by framecalc using hm7')
          · have hpDen : BigInt.Denotes st7 prod (qvZ * B[j.toNat]'hjlt) := by
              rcases hpRes with h0 | hd
              · exact absurd h0 hpNz
              · exact hd
            have hldWkj : loadVal m7 i64 (w + (kPrev + j) * 8#64) =
                some (wWs6[(kPrev + j).toNat]'(by omega)) :=
              array64_load_idx (by omega) (by framecalc using hm7')
            have hdWkj : BigInt.Denotes st7 (wWs6[(kPrev + j).toNat]'(by omega))
                (wZs4.getD (kPrev.toNat + j.toNat) 0) := by
              have h1 := BigInt.Denotes.mono hExt67
                (BigIntListDenotes.getElem hdenW6 (kPrev + j).toNat (by omega) (by omega))
              have h2 := hinv6 (kPrev.toNat + j.toNat) (by omega)
              rw [list_getD_lt (by omega)] at h2
              simp only [show ¬ (kPrev.toNat ≤ kPrev.toNat + j.toNat ∧
                kPrev.toNat + j.toNat < kPrev.toNat + j.toNat) by omega, ↓reduceIte] at h2
              simp only [hkjNat] at h1; rw [h2] at h1; simpa [hkjNat] using h1
            refine ⟨wWs6[(kPrev + j).toNat]'(by omega), hldWkj, ?_⟩
            refine wp_call_spec hSubOom ?_; dsimp only [vals, Arg.val]
            refine ⟨st7, wZs4.getD (kPrev.toNat + j.toNat) 0, qvZ * B[j.toNat]'hjlt, _, hwf7,
              hdWkj, hpDen, by framecalc using hm7', ?_⟩
            dsimp only; intro diff st8 m8 hwf8 hExt78 hdRes8 hm8
            have hExt58 := PoolState.Extends.trans hExt57 hExt78
            have hm8' := sep_mono
              (P' := FmpzPolyBinCapPre st8 q a b A B alloc allocA allocB dRes dA dB)
              (fun _ => fmpzPolyBinCapPre_mono hExt78)
              (by framecalc using hm8 :
                (FmpzPolyBinCapPre st7 q a b A B alloc allocA allocB dRes dA dB ⋆ _) m8)
            fbranch hd0 hdNz
            · exact hFail st8 wWs6 m8 hwf8 hExt58 hwLen6 (by framecalc using hm8')
            · have hdDen : BigInt.Denotes st8 diff
                  (wZs4.getD (kPrev.toNat + j.toNat) 0 - qvZ * B[j.toNat]'hjlt) := by
                rcases hdRes8 with h0 | hd
                · exact absurd h0 hdNz
                · exact hd
              obtain ⟨hstOk, hm9⟩ := array64_store_idx (i := kPrev + j) (v := diff) (by omega)
                (by framecalc using hm8' : (array64 w wWs6 ⋆ _) m8)
              refine ⟨hstOk, ?_⟩; dsimp only [Arg.val, lift2]
              exact hJbj _ ⟨st8, wWs6.set (kPrev + j).toNat diff,
                wZs6.set (kPrev + j).toNat
                  (wZs4.getD (kPrev.toNat + j.toNat) 0 - qvZ * B[j.toNat]'hjlt),
                hwf8, hExt58, by simp [hwLen6], by simp [hzLen6],
                div_set_denotes (PoolState.Extends.trans hExt67 hExt78) (by omega) hdenW6 hdDen,
                fun t ht => by rw [hkjNat]; exact divexact_inner_set_inv hjlt hzLen6 hinv6 t ht,
                by framecalc using hm9⟩
        · have hB0z : B[j.toNat]'hjlt = 0 := (BigInt.Denotes.eq_one_iff hdBj).mp hbj0
          exact hJbj m6 ⟨st6, wWs6, wZs6, hwf6, hExt56, hwLen6, hzLen6, hdenW6,
            divexact_inner_zero_inv hjlt hB0z hinv6, hm6⟩
    · rw [hBNat] at hjge; have hjEq : j.toNat = B.length := by omega
      rw [hjEq] at hinv6; exact hDone st6 wWs6 wZs6 m6 hwf6 hExt56 hwLen6 hzLen6 hdenW6 hinv6 hm6
  · intro Jj hJj; wp_unfold
    exact hJj 0#64 m0 ⟨st5, wWs4, wZs4, hwf5, PoolState.Extends.refl st5, Nat.zero_le _, hwLen4,
      hzLen4, hdenW4, fun t _ => by
        simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
        split
        · omega
        · rfl, hm0⟩

end

end LeanQbe.T.Examples.Flint.Proofs
