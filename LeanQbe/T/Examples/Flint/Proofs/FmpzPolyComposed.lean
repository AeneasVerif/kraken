/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyNewtonMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarNewtonMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyNewton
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT Newton–Girard Composed Ops (`Flint/Proofs/FmpzPolyComposed.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `34`–`36`:
* `fmpz_poly_mulmod_monic` (all 3 aliasing modes via unified `Args`-framed core proof).
* `fmpz_poly_composed_pow_monic` (`charpoly (C_monic ^ e)` via `evalMatPoly_mul_mod` +
  `qMatTrace_evalMatPoly` + `powerSumsToPoly_eq_charpoly`).
* `fmpz_poly_composed_op_monic` (`charpoly (C_A ⊕ C_B)` and `charpoly (C_A ⊗ C_B)` via
  Pascal binomial recurrence + `kronecker{Sum,Prod}_pow_trace` + `powerSumsToPoly_eq_charpoly`).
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

/-! ## 1. Spec-Copy Bridges & Modular Monic Reduction Math Helpers -/

theorem zPolyIntSumSpec_eq_intSum (f : Nat → Int) (n : Nat) :
    zPolyIntSumSpec f n = intSum f n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [zPolyIntSumSpec, intSum, ih]

theorem zPolyPowerSumSpec_eq (p : FmpzPoly) (k : Nat) :
    zPolyPowerSumSpec p k = zPolyPowerSum p k := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => rw [zPolyPowerSumSpec_zero, zPolyPowerSum_zero]
    | succ k' =>
      rw [zPolyPowerSumSpec_succ, zPolyPowerSum_succ]; dsimp only
      rw [zPolyIntSumSpec_eq_intSum]
      congr 2; apply intSum_congr; intro j hj
      rw [ih (k' - j) (by omega)]

theorem companionMatSpec_eq (A : FmpqPoly) : companionMatSpec A = companionMat A := rfl

theorem qMatPowSpec_eq (M : FmpqMat) (e : Nat) : qMatPowSpec M e = qMatPow M e := by
  induction e with | zero => rfl | succ k ih => simp only [qMatPowSpec, qMatPow, ih]

theorem kroneckerSumSpec_eq (A B : FmpqMat) : kroneckerSumSpec A B = kroneckerSum A B := rfl

theorem kroneckerProdSpec_eq (A B : FmpqMat) : kroneckerProdSpec A B = kroneckerProd A B := rfl

theorem monic_red_step_inv {M A B Q wOld wNew : FmpzPoly} {k : Nat}
    (hmon : zPolyIsMonic M) (hM2 : 2 ≤ M.length)
    (hkGe : M.length - 1 ≤ k) (hkLt : k < 2 * (M.length - 1))
    (hwLen : wOld.length = 2 * (M.length - 1)) (hwNewLen : wNew.length = 2 * (M.length - 1))
    (hhiOld : ∀ t, k + 1 ≤ t → t < 2 * (M.length - 1) → wOld.getD t 0 = 0)
    (hrel : zPolyMul A B = zPolyAdd (zPolyMul Q M) (zPolyNormalise wOld))
    (hnew : ∀ t, t < 2 * (M.length - 1) → wNew.getD t 0 =
      if k - (M.length - 1) ≤ t ∧ t < k then
        wOld.getD t 0 - wOld.getD k 0 * M.getD (t - (k - (M.length - 1))) 0
      else if t = k then 0 else wOld.getD t 0) :
    (∀ t, k ≤ t → t < 2 * (M.length - 1) → wNew.getD t 0 = 0) ∧
    ∃ Q' : FmpzPoly, zPolyMul A B = zPolyAdd (zPolyMul Q' M) (zPolyNormalise wNew) := by
  let d := M.length - 1
  let sh := k - d
  let c := wOld.getD k 0
  have hMlead : M.getD d 0 = 1 := by
    rw [← zPolyLead_eq_getD hmon.1 hmon.2.1, hmon.2.2]
  have hhiNew : ∀ t, k ≤ t → t < 2 * d → wNew.getD t 0 = 0 := by
    intro t ht1 ht2; rw [hnew t ht2]
    by_cases hte : t = k
    · subst t; simp
    · simp only [show ¬ (k - (M.length - 1) ≤ t ∧ t < k) by omega, hte, ↓reduceIte]
      exact hhiOld t (by omega) ht2
  have hwSub : zPolyNormalise wNew =
      zPolySub (zPolyNormalise wOld) (zPolyMul (zPolyShift sh [c]) M) := by
    have hsn : zPolySub (zPolyNormalise wOld) (zPolyMul (zPolyShift sh [c]) M) =
        zPolyNormalise (zPolySub (zPolyNormalise wOld) (zPolyMul (zPolyShift sh [c]) M)) :=
      (zPolyNormalise_idemp _).symm
    rw [hsn]
    apply zPolyNormalise_eq_of_getD
    have hmulSh : ∀ t, (zPolyMul (zPolyShift sh [c]) M).getD t 0 =
        if sh ≤ t then c * M.getD (t - sh) 0 else 0 := by
      intro t; rw [zPolyMul_getD]
      have hget : ∀ r, (zPolyShift sh [c]).getD r 0 = if r = sh then c else 0 := by
        intro r; rw [zPolyShift_getD]
        by_cases h1 : r < sh
        · simp [h1, show r ≠ sh by omega]
        · by_cases h2 : r = sh
          · subst h2; simp
          · have h0 := list_getD_eq_zero_of_le (l := [c]) (d := 0) (i := r - sh) (by simp; omega)
            simp only [h1, h2, ↓reduceIte]; exact h0
      by_cases hsh : sh ≤ t
      · rw [intSum_single _ (idx := sh) (by omega)
          (fun r _ hne => by rw [hget r]; simp [hne]), hget sh]
        simp [hsh]
      · rw [intSum_congr (g := fun _ => 0) (fun r hr => by
          rw [hget r]; simp [show r ≠ sh by omega]), intSum_zero]
        simp [hsh]
    intro t
    rw [zPolySub_getD, zPolyNormalise_getD, hmulSh]
    by_cases ht2d : t < 2 * d
    · rw [hnew t ht2d]
      by_cases h1 : sh ≤ t ∧ t < k
      · simp only [show k - (M.length - 1) ≤ t ∧ t < k from h1, h1.1, ↓reduceIte]
        rfl
      · by_cases h2 : t = k
        · subst t
          simp only [show ¬ (k - (M.length - 1) ≤ k ∧ k < k) by omega, ↓reduceIte,
            show sh ≤ k by omega, show k - sh = d by omega, hMlead, Int.mul_one]
          dsimp [c]; omega
        · simp only [show ¬ (k - (M.length - 1) ≤ t ∧ t < k) from h1, h2, ↓reduceIte]
          by_cases h3 : sh ≤ t
          · simp only [h3, ↓reduceIte]
            have hM0 : M.getD (t - sh) 0 = 0 := list_getD_eq_zero_of_le (by omega)
            rw [hM0, Int.mul_zero, Int.sub_zero]
          · simp only [h3, ↓reduceIte, Int.sub_zero]
    · rw [list_getD_eq_zero_of_le (by omega), list_getD_eq_zero_of_le (by omega)]
      have h3 : sh ≤ t := by omega
      simp only [h3, ↓reduceIte]
      rw [list_getD_eq_zero_of_le (by omega), Int.mul_zero, Int.sub_self]
  refine ⟨hhiNew, zPolyAdd Q (zPolyShift sh [c]), ?_⟩
  rw [hwSub, hrel]
  have h1 := zPolyNormalise_eq_of_eval_complex
    (a := zPolyAdd (zPolyMul Q M) (zPolyNormalise wOld))
    (b := zPolyAdd (zPolyMul (zPolyAdd Q (zPolyShift sh [c])) M)
      (zPolySub (zPolyNormalise wOld) (zPolyMul (zPolyShift sh [c]) M))) fun z => by
      simp only [evalZPolyComplex_add, evalZPolyComplex_mul, evalZPolyComplex_sub]
      have hsub : ∀ a b : CComplex, CComplex.cAdd a (CComplex.cSub b a) = b := fun a b => by
        apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cSub]
        · rw [CReal.sub_eq_add_neg, CReal.add_comm b.1, ← CReal.add_assoc,
            CReal.add_neg_cancel, CReal.zero_add]
        · rw [CReal.sub_eq_add_neg, CReal.add_comm b.2, ← CReal.add_assoc,
            CReal.add_neg_cancel, CReal.zero_add]
      change CComplex.cAdd (CComplex.cMul _ _) _ =
        CComplex.cAdd (CComplex.cMul (CComplex.cAdd _ _) _) (CComplex.cSub _ (CComplex.cMul _ _))
      rw [CComplex.cAdd_cMul, CComplex.cAdd_assoc, hsub]
  simpa [zPolyAdd, zPolyNormalise_idemp] using h1

theorem evalMatPoly_one {C : FmpqMat} {d : Nat} (hC : C.rows = d) (hsq : C.rows = C.cols)
    (hd : 1 ≤ d) :
    ∀ i j, i < d → j < d →
      (evalMatPoly C (1 :: List.replicate (d - 1) 0) d).get i j = (qMatPow C 0).get i j := by
  intro i j hi hj
  unfold evalMatPoly
  rw [qMatOfFn_get C.rows C.rows _ (hC ▸ hi) (hC ▸ hj)]
  rw [polyRatSum_single _ (idx := 0) (by omega)]
  · simp
  · intro k hk hne
    have h0 : ((1 :: List.replicate (d - 1) 0 : FmpzPoly).getD k 0) = 0 := by
      cases k with
      | zero => exact absurd rfl hne
      | succ k' => simp [List.getD_eq_getElem?_getD, show k' < d - 1 by omega]
    rw [h0, Rat.intCast_zero, Rat.zero_mul]

theorem evalMatPoly_x {C : FmpqMat} {d : Nat} (hC : C.rows = d) (hsq : C.rows = C.cols)
    (hd : 2 ≤ d) :
    ∀ i j, i < d → j < d →
      (evalMatPoly C (0 :: 1 :: List.replicate (d - 2) 0) d).get i j = (qMatPow C 1).get i j := by
  intro i j hi hj
  unfold evalMatPoly
  rw [qMatOfFn_get C.rows C.rows _ (hC ▸ hi) (hC ▸ hj)]
  rw [polyRatSum_single _ (idx := 1) (by omega)]
  · simp
  · intro k hk hne
    have h0 : ((0 :: 1 :: List.replicate (d - 2) 0 : FmpzPoly).getD k 0) = 0 := by
      cases k with
      | zero => rfl
      | succ k' => cases k' with
        | zero => exact absurd rfl hne
        | succ k'' => simp [List.getD_eq_getElem?_getD, show k'' < d - 2 by omega]
    rw [h0, Rat.intCast_zero, Rat.zero_mul]

theorem evalMatPoly_deg1_pow {c0 : Int} {e : Nat} :
    ([-(polyIntPow (-c0) e), 1].map fun (c : Int) => (c : Rat)) =
      charpoly (qMatPow (companionMat (zPolyToQ [c0, 1])) e) := by
  let C : FmpqMat := companionMat (zPolyToQ [c0, 1])
  have hCr : C.rows = 1 := rfl
  have hCc : C.cols = 1 := rfl
  have hC00 : C.get 0 0 = ((-c0 : Int) : Rat) := by
    dsimp only [C, companionMat, zPolyToQ]
    change (FmpqMat.ofFn 1 1 fun i j =>
      if i + 1 < 1 then if j = i + 1 then 1 else 0 else -([(c0 : Rat), 1].getD j 0)).get 0 0 = _
    rw [qMatOfFn_get 1 1 _ (by decide) (by decide)]
    simp [Rat.intCast_neg]
  let M : FmpqMat := qMatPow C e
  have hMdim : M.rows = 1 ∧ M.cols = 1 := qMatPow_dims C rfl e
  have hM00 : M.get 0 0 = ((-c0 : Int) : Rat) ^ e := by
    dsimp only [M]
    clear M hMdim
    induction e with
    | zero =>
      change (FmpqMat.ofFn 1 1 fun i j => if i = j then (1 : Rat) else 0).get 0 0 = _
      rw [qMatOfFn_get 1 1 _ (by decide) (by decide)]; simp
    | succ k ih =>
      have hk := qMatPow_dims C rfl k
      change (qMatMul C (qMatPow C k)).get 0 0 = _
      rw [qMatMul_get (by rw [hk.1]; exact hCc) (by omega) (by rw [hk.2]; omega)]
      rw [hCc]; simp only [polyRatSum, Rat.zero_add, hC00, ih, Rat.pow_succ]; exact Rat.mul_comm _ _
  have hpowCast : (polyIntPow (-c0) e : Rat) = ((-c0 : Int) : Rat) ^ e := by
    clear M hMdim hM00
    rw [polyIntPow_eq_pow]; induction e with
    | zero => rfl | succ n ih => rw [Int.pow_succ, Rat.intCast_mul, ih, Rat.pow_succ]
  -- `charpoly` of `1 × 1` matrix `[[v]]` is `[-v, 1]`
  have hcp1 : charpoly M = [-M.get 0 0, 1] := by
    rw [← newtonGirard_eq_charpoly (by omega)]
    have htr1 : qMatTrace (qMatPow M 1) = M.get 0 0 := by
      unfold qMatTrace qMatPow
      rw [show (qMatMul M (qMatPow M 0)).rows = 1 from hMdim.1]
      simp only [polyRatSum, Rat.zero_add]
      have hmr : M.cols = (qMatPow M 0).rows := by
        change M.cols = M.rows; omega
      rw [qMatMul_get hmr (by omega) (by change 0 < M.rows; omega)]
      rw [show M.cols = 1 from hMdim.2]
      simp only [polyRatSum, Rat.zero_add, qMatPow, qMatOne]
      rw [qMatOfFn_get M.rows M.rows _ (by omega) (by omega)]; simp
    simp only [newtonGirardPoly, hMdim.1, newtonGirardLoop, polyRatSum, htr1,
      qPolyNormalise, List.getD_cons_zero]
    have h1ne : ¬ (1 : Rat) = 0 := by decide
    simp only [h1ne, ↓reduceIte, Rat.zero_add, Rat.one_mul]
    congr 1
    have h1 := Rat.div_mul_cancel (a := -M.get 0 0) (b := ((1 : Nat) : Rat)) (by decide)
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one] at h1; exact h1
  rw [hcp1, hM00, ← hpowCast]; simp

/-! ## 2. `fmpz_poly_mulmod_monic` (`34`, All 3 Aliasing Modes) -/

private theorem mulmod_arena_release {arena tmp : BitVec 64} {ar : ArenaState} {d : Nat}
    {tw : List (BitVec 64)} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hd : 2 * d < 2 ^ 61) (hl : tw.length = 2 * d)
    (hwfF : (ar.clearRetired.bump (16 * d)).Wf)
    (htmpEq : tmp = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top)
    (hm : (FlintArenaAt arena (ar.clearRetired.bump (16 * d)) ⋆ array64 tmp tw ⋆
      MemDom ar.retired ⋆ Rest) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ Rest) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h0 := sep_mono (P' := MemDom (inRange tmp (8 * tw.length)))
    (fun _ ha => region_to_memDom (by omega) (array64_to_region (by omega) ha))
    (fperm% hm : (array64 tmp tw ⋆ _) m)
  rw [hl, show 8 * (2 * d) = 16 * d by omega] at h0
  obtain ⟨hstTop, m'⟩ := arena_release_frame (ar0 := ar) (arF := ar.clearRetired.bump (16 * d))
    (dDead := inRange tmp (16 * d)) hwfF rfl rfl
    (by dsimp [ArenaState.bump, ArenaState.clearRetired]; exact Nat.le_add_right _ _)
    (by intro k; rw [htmpEq]; dsimp [ArenaState.bump, ArenaState.clearRetired]
        rw [Nat.add_sub_cancel_left]; simp only [or_false])
    (fperm% h0)
  exact ⟨hstTop, fperm% m'⟩

private theorem mulmod_denotes_set {st1 st2 : PoolState} {tw : List (BitVec 64)} {tz : List Int}
    {pos : Nat} {sH : BitVec 64} {sv : Int}
    (hExt : st1.Extends st2) (htw : tw.length = tz.length) (hpos : pos < tw.length)
    (hden : BigIntListDenotes st1 tw tz) (hsDen : BigInt.Denotes st2 sH sv) :
    BigIntListDenotes st2 (tw.set pos sH) (tz.set pos sv) := by
  apply BigIntListDenotes.of_getElem (by simp [htw])
  intro k hk1 hk2
  have hkL : k < tw.length := by simp at hk1; exact hk1
  by_cases hke : k = pos
  · subst hke; simpa using hsDen
  · simp only [List.getElem_set_ne (Ne.symm hke)]
    exact BigInt.Denotes.mono hExt (BigIntListDenotes.getElem hden k hkL (by omega))

private theorem mulmod_sb_upd {A B tz : List Int} {d i j : Nat}
    (hi : i < d) (hj : j < d) (hB : B.length = d) (htz : tz.length = 2 * d)
    (hinv : ∀ t, t < 2 * d → tz.getD t 0 = (zPolyMul (A.take i) B).getD t 0 +
      if i ≤ t ∧ t < i + j then A.getD i 0 * B.getD (t - i) 0 else 0) :
    ∀ t, t < 2 * d →
      (tz.set (i + j) (tz[i + j]'(by omega) + A.getD i 0 * B.getD j 0)).getD t 0 =
        (zPolyMul (A.take i) B).getD t 0 +
        if i ≤ t ∧ t < i + (j + 1) then A.getD i 0 * B.getD (t - i) 0 else 0 := by
  intro t ht
  by_cases hte : t = i + j
  · subst hte
    rw [list_getD_lt (by simp [htz]; exact ht), List.getElem_set_self]
    have ht0 := hinv (i + j) ht
    rw [list_getD_lt (by omega)] at ht0
    simp only [show ¬ (i ≤ i + j ∧ i + j < i + j) by omega, ↓reduceIte, Int.add_zero] at ht0
    rw [ht0]
    simp only [show i ≤ i + j ∧ i + j < i + (j + 1) by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
  · rw [list_getD_lt (by simp [htz]; exact ht), List.getElem_set_ne (Ne.symm hte)]
    have ht0 := hinv t ht; rw [list_getD_lt (by omega)] at ht0; rw [ht0]; congr 1
    by_cases hc : i ≤ t ∧ t < i + j
    · simp only [hc, show i ≤ t ∧ t < i + (j + 1) by omega, and_self, ↓reduceIte]
    · simp only [hc, show ¬ (i ≤ t ∧ t < i + (j + 1)) by omega, ↓reduceIte]

private theorem mulmod_sb_zero {A B tz : List Int} {d i j : Nat}
    (hB0 : B.getD j 0 = 0)
    (hinv : ∀ t, t < 2 * d → tz.getD t 0 = (zPolyMul (A.take i) B).getD t 0 +
      if i ≤ t ∧ t < i + j then A.getD i 0 * B.getD (t - i) 0 else 0) :
    ∀ t, t < 2 * d → tz.getD t 0 = (zPolyMul (A.take i) B).getD t 0 +
      if i ≤ t ∧ t < i + (j + 1) then A.getD i 0 * B.getD (t - i) 0 else 0 := by
  intro t ht; rw [hinv t ht]; congr 1
  by_cases hte : t = i + j
  · subst hte
    simp only [show i ≤ i + j ∧ i + j < i + (j + 1) by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left, hB0, Int.mul_zero, ite_self]
  · by_cases hc : i ≤ t ∧ t < i + j
    · simp only [hc, show i ≤ t ∧ t < i + (j + 1) by omega, and_self, ↓reduceIte]
    · simp only [hc, show ¬ (i ≤ t ∧ t < i + (j + 1)) by omega, ↓reduceIte]

private theorem mulmod_red_upd {M tz3 tz4 : List Int} {d k j : Nat}
    (hk1 : d ≤ k) (hM : M.length = d + 1) (htz4 : tz4.length = 2 * d)
    (hinv : ∀ t, t < 2 * d → tz4.getD t 0 =
      if k - d ≤ t ∧ t < k - d + j then tz3.getD t 0 - tz3.getD k 0 * M.getD (t - (k - d)) 0
      else tz3.getD t 0) :
    ∀ t, t < 2 * d →
      (tz4.set (k - d + j) (tz3.getD (k - d + j) 0 - tz3.getD k 0 * M.getD j 0)).getD t 0 =
        if k - d ≤ t ∧ t < k - d + (j + 1)
          then tz3.getD t 0 - tz3.getD k 0 * M.getD (t - (k - d)) 0
        else tz3.getD t 0 := by
  intro t ht
  by_cases hte : t = k - d + j
  · subst hte
    rw [list_getD_lt (by simp [htz4]; exact ht), List.getElem_set_self]
    simp only [show k - d ≤ k - d + j ∧ k - d + j < k - d + (j + 1) by omega,
      and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  · rw [list_getD_lt (by simp [htz4]; exact ht), List.getElem_set_ne (Ne.symm hte)]
    have h1 := hinv t ht; rw [list_getD_lt (by omega)] at h1; rw [h1]
    by_cases hc : k - d ≤ t ∧ t < k - d + j
    · simp only [hc, show k - d ≤ t ∧ t < k - d + (j + 1) by omega, and_self, ↓reduceIte]
    · simp only [hc, show ¬ (k - d ≤ t ∧ t < k - d + (j + 1)) by omega, ↓reduceIte]

private theorem mulmod_red_zero {M tz3 tz4 : List Int} {d k j : Nat}
    (hM0 : M.getD j 0 = 0)
    (hinv : ∀ t, t < 2 * d → tz4.getD t 0 =
      if k - d ≤ t ∧ t < k - d + j then tz3.getD t 0 - tz3.getD k 0 * M.getD (t - (k - d)) 0
      else tz3.getD t 0) :
    ∀ t, t < 2 * d → tz4.getD t 0 =
      if k - d ≤ t ∧ t < k - d + (j + 1)
        then tz3.getD t 0 - tz3.getD k 0 * M.getD (t - (k - d)) 0
      else tz3.getD t 0 := by
  intro t ht; rw [hinv t ht]
  by_cases hte : t = k - d + j
  · subst hte
    simp only [show k - d ≤ k - d + j ∧ k - d + j < k - d + (j + 1) by omega, and_self,
      ↓reduceIte, Nat.add_sub_cancel_left, hM0, Int.mul_zero, Int.sub_zero, ite_self]
  · by_cases hc : k - d ≤ t ∧ t < k - d + j
    · simp only [hc, show k - d ≤ t ∧ t < k - d + (j + 1) by omega, and_self, ↓reduceIte]
    · simp only [hc, show ¬ (k - d ≤ t ∧ t < k - d + (j + 1)) by omega, ↓reduceIte]

private theorem mulmod_red_finish {M tz3 tz4 : List Int} {d k : Nat}
    (hk1 : d ≤ k) (htz4 : tz4.length = 2 * d)
    (hinv : ∀ t, t < 2 * d → tz4.getD t 0 =
      if k - d ≤ t ∧ t < k - d + d then tz3.getD t 0 - tz3.getD k 0 * M.getD (t - (k - d)) 0
      else tz3.getD t 0) :
    ∀ t, t < 2 * d → (tz4.set k 0).getD t 0 =
      if k - d ≤ t ∧ t < k then tz3.getD t 0 - tz3.getD k 0 * M.getD (t - (k - d)) 0
      else if t = k then 0 else tz3.getD t 0 := by
  intro t ht
  by_cases hte : t = k
  · subst t
    rw [list_getD_lt (by simp [htz4]; exact ht), List.getElem_set_self]
    simp only [show ¬ (k - d ≤ k ∧ k < k) by omega, ↓reduceIte]
  · rw [list_getD_lt (by simp [htz4]; exact ht), List.getElem_set_ne (Ne.symm hte)]
    simp only [hte, ↓reduceIte]
    have h1 := hinv t ht; rw [list_getD_lt (by omega)] at h1
    rw [h1, show k - d + d = k by omega]

private theorem mulmod_init_mul_poly {A B tz : FmpzPoly} {d : Nat}
    (hA : A.length = d) (hB : B.length = d) (htz : tz.length = 2 * d)
    (hinv : ∀ t, t < 2 * d → tz.getD t 0 = (zPolyMul A B).getD t 0) :
    zPolyMul A B = zPolyNormalise tz ∧ (zPolyMul A B).getD (2 * d - 1) 0 = 0 := by
  have hlen : (zPolyMul A B).length ≤ 2 * d - 1 := by
    by_cases hA0 : A = []
    · rw [hA0, zPolyZero_mul]; simp
    · by_cases hB0 : B = []
      · rw [hB0, zPolyMul_zero]; simp
      · have := zPolyMul_length_le_add_sub hA0 hB0; omega
  exact ⟨(zPolyNormalise_eq_of_len_getD (zPolyIsNormal_mulI A B) (by omega)
    (by rw [htz]; exact hinv)).symm, list_getD_eq_zero_of_le hlen⟩

private theorem mulmod_take_norm_eq {tz : FmpzPoly} {d : Nat}
    (htz : tz.length = 2 * d) (hhi : ∀ t, d ≤ t → t < 2 * d → tz.getD t 0 = 0) :
    zPolyNormalise tz = zPolyNormalise (tz.take d) := by
  apply zPolyNormalise_eq_of_getD; intro t
  by_cases hlt : t < d
  · rw [list_getD_lt (by omega), list_getD_lt (by simp [htz]; omega), List.getElem_take]
  · rw [list_getD_eq_zero_of_le (l := tz.take d) (by simp [htz]; omega)]
    by_cases hlt2 : t < 2 * d
    · exact hhi t (by omega) hlt2
    · exact list_getD_eq_zero_of_le (l := tz) (by omega)

private theorem zPolyAdd_norm_right_eq (a b : FmpzPoly) :
    zPolyAdd a (zPolyNormalise b) = zPolyAdd a b := by
  have h1 : zPolyAdd a (zPolyNormalise b) = zPolyNormalise (zPolyAdd a (zPolyNormalise b)) :=
    (zPolyNormalise_idemp _).symm
  have h2 : zPolyAdd a b = zPolyNormalise (zPolyAdd a b) := (zPolyNormalise_idemp _).symm
  rw [h1, h2]; apply zPolyNormalise_eq_of_getD; intro t
  rw [zPolyAdd_getD, zPolyAdd_getD, zPolyNormalise_getD]

private noncomputable abbrev MulModHeap (ctx pool arena tmp monic : BitVec 64)
    (st : PoolState) (ar : ArenaState) (d : Nat) (tw : List (BitVec 64))
    (Args : Mem 64 → Prop) (M : FmpzPoly) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
  FlintArenaAt arena (ar.clearRetired.bump (16 * d)) ⋆ array64 tmp tw ⋆
  MemDom ar.retired ⋆ Args ⋆ FmpzPolyAt st monic M ⋆ R

private theorem mulmod_zero_loop_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {ctx pool arena tmp monic : BitVec 64} {st : PoolState} {ar : ArenaState}
    {d : Nat} {tmpInit : List (BitVec 64)} {Args : Mem 64 → Prop} {M : FmpzPoly}
    {R : Mem 64 → Prop} {m1 : Mem 64} {eAfter : Expr Val Cont [i64]}
    (hd60 : 2 * d < 2 ^ 60) (h2dNat : (2 * BitVec.ofNat 64 d).toNat = 2 * d)
    (htmpInitLen : tmpInit.length = 2 * d)
    (hm1 : MulModHeap ctx pool arena tmp monic st ar d tmpInit Args M R m1)
    (hAfter : ∀ (tmpWs : List (BitVec 64)) (ml : Mem 64),
      tmpWs.length = 2 * d → BigIntListDenotes st tmpWs (List.replicate (2 * d) 0) →
      MulModHeap ctx pool arena tmp monic st ar d tmpWs Args M R ml → wp Γ Q X eAfter ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 2, Arg.var (BitVec.ofNat 64 d), ()) } fun p3 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                    args := (Arg.var p.1, Arg.var p3.1, ()) } fun p4 =>
        Expr.jnz (Arg.var p4.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.1, Arg.imm 8, ()) } fun p5 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var tmp, Arg.var p5.1, ()) } fun p6 =>
           Expr.store (t := i64) (Arg.imm 1) (Arg.var p6.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p.1, Arg.imm 1, ()) } fun p7 =>
              Expr.jump Js.1 (Arg.var p7.1, ())))
          eAfter) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.imm 0, ()))) m1 := by
  fwhile_vars (μ := fun i => 2 * d - i.toNat)
    (inv := fun i ml =>
      ∃ tmpWs : List (BitVec 64), i.toNat ≤ 2 * d ∧ tmpWs.length = 2 * d ∧
        BigIntListDenotes st (tmpWs.take i.toNat) (List.replicate i.toNat 0) ∧
        MulModHeap ctx pool arena tmp monic st ar d tmpWs Args M R ml)
  · rintro ⟨tmpWs, hile, htmpLen, hdenZ, hml⟩
    fguard => hilt hige
    · rw [show (2#64 : BitVec 64) = 2 from rfl, h2dNat] at hilt
      have hiltW : i.toNat < tmpWs.length := htmpLen.symm ▸ hilt
      obtain ⟨hstOk, hm2⟩ := array64_store_idx (i := i) (v := 1#64) hiltW
        (fperm% hml : (array64 tmp tmpWs ⋆ _) ml)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hilt (Nat.lt_trans hd60 (by decide)))]
      fsteps_straight; refine ⟨hstOk, ?_⟩; dsimp only [Arg.val, Prod.fst]; fsteps_straight
      refine hBack (i + 1#64) _ (by rw [hi1]; exact Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
        ⟨tmpWs.set i.toNat 1#64, hi1 ▸ hilt, by rw [List.length_set, htmpLen], ?_,
         fperm% [MulModHeap] hm2⟩
      rw [hi1, list_take_set_prefix hiltW, List.replicate_succ']
      exact BigIntListDenotes.append hdenZ ⟨BigInt.Denotes.zero st, trivial⟩
    · rw [show (2#64 : BitVec 64) = 2 from rfl, h2dNat] at hige
      have hiEq : i.toNat = 2 * d := Nat.le_antisymm hile hige
      rw [hiEq, List.take_of_length_le (Nat.le_of_eq htmpLen)] at hdenZ
      exact hAfter tmpWs ml htmpLen hdenZ hml
  · fsteps_straight
    exact hJ 0#64 m1 ⟨tmpInit, Nat.zero_le _, htmpInitLen, by simp [BigIntListDenotes], hm1⟩

private theorem mulmod_copy_loop_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {ctx pool arena res tmp monic : BitVec 64} {st3 : PoolState} {ar : ArenaState}
    {d : Nat} {tw3 ws0 : List (BitVec 64)} {Rest R : Mem 64 → Prop} {M : FmpzPoly} {m3 : Mem 64}
    (hd58 : 2 * d < 2 ^ 61) (hdNat : (BitVec.ofNat 64 d).toNat = d)
    (htw3 : tw3.length = 2 * d) (hws0Len : ws0.length = d)
    (hwfF : (ar.clearRetired.bump (16 * d)).Wf)
    (htmpEq : tmp = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top)
    (hm3 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
      FlintArenaAt arena (ar.clearRetired.bump (16 * d)) ⋆ array64 tmp tw3 ⋆ MemDom ar.retired ⋆
      array64 res ws0 ⋆ Rest ⋆ FmpzPolyAt st3 monic M ⋆ R) m3)
    (hDone : ∀ mEnd,
      (FlintPolyCtxPtrs ctx pool arena st3 ar ⋆ array64 res (tw3.take d) ⋆ Rest ⋆
        FmpzPolyAt st3 monic M ⋆ R) mEnd → Q (1#64, ()) mEnd) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                    args := (Arg.var p.1, Arg.var (BitVec.ofNat 64 d), ()) } fun p2 =>
        Expr.jnz (Arg.var p2.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.1, Arg.imm 8, ()) } fun p3 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var res, Arg.var p3.1, ()) } fun p4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.1, Arg.imm 8, ()) } fun p5 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var tmp, Arg.var p5.1, ()) } fun p6 =>
           Expr.load i64 (Arg.var p6.1) fun ld =>
           Expr.store (t := i64) (Arg.var ld) (Arg.var p4.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p.1, Arg.imm 1, ()) } fun p7 =>
              Expr.jump Js.1 (Arg.var p7.1, ())))
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var arena, Arg.imm 8, ()) } fun p8 =>
           Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var p8.1)
             (Expr.ret (Arg.imm 1, ())))) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.imm 0, ()))) m3 := by
  have hd2d : d ≤ 2 * d := Nat.le_mul_of_pos_left d (by decide)
  have hdLt64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt hd2d (Nat.lt_trans hd58 (by decide))
  fwhile_vars (μ := fun i => d - i.toNat)
    (inv := fun i mc =>
      ∃ wsC : List (BitVec 64), i.toNat ≤ d ∧ wsC.length = d ∧ wsC.take i.toNat = tw3.take i.toNat ∧
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
         FlintArenaAt arena (ar.clearRetired.bump (16 * d)) ⋆ array64 tmp tw3 ⋆ MemDom ar.retired ⋆
         array64 res wsC ⋆ Rest ⋆ FmpzPolyAt st3 monic M ⋆ R) mc)
  · rintro ⟨wsC, hileC, hlenC, htkC, hmc⟩
    fguard => hiltC higeC
    · rw [hdNat] at hiltC
      have hiTw : i.toNat < tw3.length := htw3.symm ▸ Nat.lt_of_lt_of_le hiltC hd2d
      have hiWs : i.toNat < wsC.length := hlenC.symm ▸ hiltC
      have hldTi : loadVal mc i64 (tmp + i * 8#64) = some (tw3[i.toNat]'hiTw) :=
        array64_load_idx hiTw (fperm% hmc : (array64 tmp tw3 ⋆ _) mc)
      obtain ⟨hstOk, hmc1⟩ := array64_store_idx (i := i) (v := tw3[i.toNat]'hiTw)
        hiWs (fperm% hmc : (array64 res wsC ⋆ _) mc)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hiltC hdLt64)]
      fsteps_straight; refine ⟨tw3[i.toNat]'hiTw, hldTi, hstOk, ?_⟩
      dsimp only [Arg.val, Prod.fst]; fsteps_straight
      refine hBack (i + 1#64) _ (by rw [hi1]; exact Nat.sub_lt_sub_left hiltC (Nat.lt_succ_self _))
        ⟨wsC.set i.toNat (tw3[i.toNat]'hiTw), hi1 ▸ hiltC, by rw [List.length_set, hlenC], ?_,
         fperm% hmc1⟩
      rw [hi1, list_take_set_prefix hiWs, htkC, List.take_succ_eq_append_getElem hiTw]
    · rw [hdNat] at higeC
      have hiEqC : i.toNat = d := Nat.le_antisymm hileC higeC
      rw [hiEqC, List.take_of_length_le (Nat.le_of_eq hlenC)] at htkC
      obtain ⟨hstTop, hmc2⟩ := mulmod_arena_release (m := mc)
        (Rest := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
          array64 res wsC ⋆ Rest ⋆ FmpzPolyAt st3 monic M ⋆ R)
        hd58 htw3 hwfF htmpEq (fperm% hmc)
      rw [htkC] at hmc2
      fsteps_straight; refine ⟨hstTop, ?_⟩; dsimp only [Arg.val, Prod.fst]; fsteps_straight
      exact hDone _ (fperm% [FlintPolyCtxPtrs] hmc2)
  · fsteps_straight; exact hJ 0#64 m3 ⟨ws0, Nat.zero_le _, hws0Len, by simp, hm3⟩

private theorem mulmod_oom_join_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    {ctx pool arena tmp monic xH yH : BitVec 64} {st0 stB : PoolState} {ar : ArenaState}
    {d : Nat} {tw : List (BitVec 64)} {Args R : Mem 64 → Prop} {M : FmpzPoly}
    {xv yv sv : Int} {mB : Mem 64}
    {eOnOk : Tup Val [i64] → Expr Val Cont [i64]}
    {eOnNonNull : Tup Val [i64] → Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hwfB : stB.Wf) (hExt0B : st0.Extends stB) (htw : tw.length = 2 * d)
    (hdx : BigInt.Denotes stB xH xv) (hdy : BigInt.Denotes stB yH yv)
    (hmB : MulModHeap ctx pool arena tmp monic stB ar d tw Args M R mB)
    (hRelFail : ∀ (stF : PoolState) (tmpWs : List (BitVec 64)) (mF : Mem 64),
      stF.Wf → st0.Extends stF → tmpWs.length = 2 * d →
      MulModHeap ctx pool arena tmp monic stF ar d tmpWs Args M R mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    (hOnNonNull : ∀ (tH : Val i64) (st4 : PoolState) (m4 : Mem 64) (J : Cont [i64]),
      st4.Wf → stB.Extends st4 → BigInt.Denotes st4 tH (xv * yv) →
      MulModHeap ctx pool arena tmp monic st4 ar d tw Args M R m4 →
      (∀ (sH : Val i64) (m5 : Mem 64),
        (∃ st5 : PoolState, st5.Wf ∧ stB.Extends st5 ∧
          (sH = 0#64 ∨ BigInt.Denotes st5 sH sv) ∧
          MulModHeap ctx pool arena tmp monic st5 ar d tw Args M R m5) → J (sH, ()) m5) →
      wp Γ Q X (eOnNonNull (tH, ()) (J, ())) m4)
    (hOnOk : ∀ (sH : Val i64) (st5 : PoolState) (m5 : Mem 64),
      st5.Wf → stB.Extends st5 → BigInt.Denotes st5 sH sv →
      MulModHeap ctx pool arena tmp monic st5 ar d tw Args M R m5 →
      wp Γ Q X (eOnOk (sH, ())) m5) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
        (Arg.var pool, Arg.var xH, Arg.var yH, ()) fun pt =>
        Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun ps =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      args := (Arg.var ps.1, Arg.imm 0, ()) } fun pc =>
          Expr.jnz (Arg.var pc.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
             Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var pa.1)
               (Expr.ret (Arg.imm 0, ())))
            (eOnOk ps)) Blocks.nil)
          (fun Js =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                        args := (Arg.var pt.1, Arg.imm 0, ()) } fun pc =>
            Expr.jnz (Arg.var pc.1) (Expr.jump Js.1 (Arg.imm 0, ()))
              (eOnNonNull pt Js))) mB := by
  refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
  refine ⟨stB, xv, yv, _, hwfB, hdx, hdy, fperm% hmB, ?_⟩
  dsimp only; intro tH st4 m4 hwf4 hExtB4 htRes hm4
  fsep_apply [FmpzPolyAt.mono_sep hExtB4] at hm4
  have hm4'' : MulModHeap ctx pool arena tmp monic st4 ar d tw Args M R m4 :=
    fperm% [MulModHeap] hm4
  fjoin_vars (inv := fun sH m5 =>
    ∃ st5 : PoolState, st5.Wf ∧ stB.Extends st5 ∧
      (sH = 0#64 ∨ BigInt.Denotes st5 sH sv) ∧
      MulModHeap ctx pool arena tmp monic st5 ar d tw Args M R m5)
  · rintro ⟨st5, hwf5, hExtB5, hsRes, hm5⟩
    fguard => hs0 hsNz
    · obtain ⟨hstTop, hQ0⟩ := hRelFail st5 tw m5 hwf5 (PoolState.Extends.trans hExt0B hExtB5)
        htw hm5
      fsteps_straight; exact ⟨hstTop, hQ0⟩
    · exact hOnOk sH st5 m5 hwf5 hExtB5 (hsRes.resolve_left hsNz) hm5
  · fguard => ht0 htNz
    · fsteps_straight; exact hJ 0#64 m4 ⟨st4, hwf4, hExtB4, Or.inl rfl, hm4''⟩
    · exact hOnNonNull tH st4 m4 J hwf4 hExtB4 (htRes.resolve_left htNz) hm4'' hJ

private theorem mulmod_bv_facts {n : Nat} (hn2 : 2 ≤ n) (hn58 : n < 2 ^ 58) :
    let d := n - 1
    (BitVec.ofNat 64 n).toNat = n ∧
    BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 d ∧
    (BitVec.ofNat 64 d).toNat = d ∧
    (2 * BitVec.ofNat 64 d).toNat = 2 * d ∧
    (2 * BitVec.ofNat 64 d - 1).toNat = 2 * d - 1 ∧
    (((if (2 * BitVec.ofNat 64 d * 8).toNat = 0 then 8
      else (2 * BitVec.ofNat 64 d * 8).toNat) + 7) / 8) * 8 = 16 * d := by
  intro d
  have hMNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdNat : (BitVec.ofNat 64 d).toNat = d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2dNat : (2 * BitVec.ofNat 64 d).toNat = 2 * d := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, hdNat,
      Nat.mod_eq_of_lt (by omega)]
  have hbytes : (2 * BitVec.ofNat 64 d * 8).toNat = 16 * d := by
    rw [BitVec.toNat_mul, h2dNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hMNat, ?_, hdNat, h2dNat, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hMNat]; change 1 ≤ n; omega),
      hMNat, show (1 : BitVec 64).toNat = 1 from rfl, hdNat]
  · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h2dNat]; change 1 ≤ 2 * d; omega), h2dNat]
    rfl
  · rw [hbytes]; split <;> omega

private theorem bv64_add1_c {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem mulmod_d_bounds {mLen : Nat} (hM2 : 2 ≤ mLen) (hMlt : mLen < 2 ^ 58) :
    let d := mLen - 1
    1 ≤ d ∧ d + 1 = mLen ∧ 2 * d < 2 ^ 60 ∧ 2 * d < 2 ^ 61 ∧ 8 * (2 * d) ≤ 2 ^ 64 ∧
    d < 2 ^ 64 ∧ 8 * (2 * d) = 16 * d ∧ d ≤ 2 * d ∧ d ≤ 2 * d - 1 ∧ 2 * d - 1 < 2 * d ∧
    mLen < 2 ^ 58 := by dsimp only; omega

private theorem mulmod_sb_ij_bounds {d i j : Nat} (hd60 : 2 * d < 2 ^ 60)
    (hi : i < d) (hj : j < d) :
    j + 1 ≤ d ∧ j + 1 < 2 ^ 64 ∧ d - (j + 1) < d - j ∧
    i + j < 2 * d ∧ i + j < 2 ^ 64 := by omega

private theorem mulmod_red_k_bounds {d k : Nat} (hd60 : 2 * d < 2 ^ 60)
    (hkGt : d < k) (hkLe : k ≤ 2 * d - 1) :
    1 ≤ k ∧ d ≤ k - 1 ∧ k - 1 ≤ 2 * d - 1 ∧ k - 1 < k ∧ k - 1 < 2 * d ∧
    k - 1 + 1 = k ∧ (∀ t, k - 1 ≤ t → t ≠ k - 1 → k ≤ t) :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ _ _ => by omega⟩

private theorem mulmod_red_kj_bounds {d k j : Nat} (hd60 : 2 * d < 2 ^ 60)
    (hkGt : d < k) (hkLe : k ≤ 2 * d - 1) (hj : j < d) :
    j < d + 1 ∧ j + 1 ≤ d ∧ j + 1 < 2 ^ 64 ∧ d - (j + 1) < d - j ∧
    k - 1 - d + j < 2 * d ∧ k - 1 - d + j < 2 ^ 64 ∧
    ¬ (k - 1 - d ≤ k - 1 - d + j ∧ k - 1 - d + j < k - 1 - d + j) := by omega

/-- Unified core WP proof for `fmpz_poly_mulmod_monic` parameterized over any aliasing-safe
argument heap predicate `Args` exposing read-only `a, b` and final writable `res`. -/
private theorem fmpz_poly_mulmod_monic_core_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    {ctx pool arena res a b monic : BitVec 64} {st : PoolState} {ar : ArenaState} {M A B : FmpzPoly}
    {aHs bHs : List (BitVec 64)} {Args : Mem 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (harWf : ar.Wf) (hM2 : 2 ≤ M.length) (hMlead : zPolyLead M = 1)
    (haLen : aHs.length = M.length - 1) (hbLen : bHs.length = M.length - 1)
    (hALen : A.length = M.length - 1) (hBLen : B.length = M.length - 1)
    (hdA : BigIntListDenotes st aHs A) (hdB : BigIntListDenotes st bHs B)
    (hRdA : ∀ {m1} {i : BitVec 64} {R1}, (hi : i.toNat < aHs.length) → (Args ⋆ R1) m1 →
      loadVal m1 i64 (a + i * 8#64) = some (aHs[i.toNat]'hi))
    (hRdB : ∀ {m1} {i : BitVec 64} {R1}, (hi : i.toNat < bHs.length) → (Args ⋆ R1) m1 →
      loadVal m1 i64 (b + i * 8#64) = some (bHs[i.toNat]'hi))
    (hSplitRes : ∀ {m1 R1}, (Args ⋆ R1) m1 →
      ∃ (resWs : List (BitVec 64)) (Rest : Mem 64 → Prop),
        resWs.length = M.length - 1 ∧ (array64 res resWs ⋆ Rest ⋆ R1) m1 ∧
        ∀ (st' : PoolState) (tmpWs : List (BitVec 64)) (Res Qp : FmpzPoly) (m2 : Mem 64),
          st'.Wf → st.Extends st' →
          tmpWs.length = M.length - 1 → Res.length = M.length - 1 →
          BigIntListDenotes st' tmpWs Res →
          zPolyMul A B = zPolyAdd (zPolyMul Qp M) Res →
          (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 res tmpWs ⋆ Rest ⋆
           FmpzPolyAt st' monic M ⋆ R) m2 → Q (1#64, ()) m2)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ Args ⋆ FmpzPolyAt st monic M ⋆ R) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ Args ⋆ FmpzPolyAt st' monic M ⋆ R) m' →
        Q (0#64, ()) m') :
    Func.wp Γ fmpz_poly_mulmod_monic.body (ctx, res, a, b, monic, ()) m Q X := by
  have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ Args ⋆ FmpzPolyAt st monic M ⋆ R) m :=
    fperm% [FlintPolyCtxPtrs] hm
  have hRdM := fmpzPolyAt_reads (fperm% hctx : (FmpzPolyAt st monic M ⋆ _) m)
  rcases hRdM with ⟨cM0, hsM0, _, hnormM, hlenM0, hMle0, hltM0, hdenM0, hldCM0, hldLM0, _, hallM0⟩
  have hMne : M ≠ [] := by cases M with | nil => simp at hM2 | cons _ _ => simp
  have hmonM : zPolyIsMonic M := ⟨hnormM, hMne, hMlead⟩
  let d := M.length - 1
  have ⟨hd1, hdP1, hd60, hd61, h8_2d_le, hd64, h8_16, hdLe2d, hdLe2dm1, h2dm1Lt, hMlt58⟩ :=
    mulmod_d_bounds hM2 (Nat.lt_of_le_of_lt hMle0 hltM0)
  obtain ⟨hMNat, hdBv, hdNat, h2dNat, h2dm1, halEq⟩ := mulmod_bv_facts hM2 hMlt58
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hctx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hctx)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (fperm% [FlintArenaAt] hctx)
  have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
    (fperm% hctx : (FlintArenaAt arena ar ⋆ _) m)
  dsimp only [Func.wp, fmpz_poly_mulmod_monic, fmpz_poly_mulmod_monic_body]
  fsteps_straight; refine wp_load_of hldLM0 ?_
  fguard_split hle1, _hgt1 =>
    exfalso; rw [hMNat] at hle1; exact Nat.not_lt_of_ge hle1 (Nat.lt_of_lt_of_le (by decide) hM2)
  · fsteps_straight; refine wp_load_of hldLM0 ?_
    fsteps_straight; refine wp_load_of hldAr ?_
    fsteps_straight; refine wp_load_of hldPool ?_
    fsteps_straight; refine wp_load_of hldTop ?_
    fsteps_straight; rw [hdBv]
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.clearRetired, MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ Args ⋆ FmpzPolyAt st monic M ⋆ R,
      ArenaState.Wf.clearRetired harWf, fperm% hmFrm, ?_⟩
    dsimp only; intro tmp m1 hAllocRes
    fguard => htmp0 htmpNz
    · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · fsteps_straight
        have hm1R : (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
            BiPool.At pool st ⋆ Args ⋆ FmpzPolyAt st monic M ⋆ R) m1 := by
          unfold FlintArenaAt at hm1 ⊢; dsimp only [ArenaState.clearRetired] at hm1
          rw [memDom_empty] at hm1; exact fperm% hm1
        exact hFail st m1 hwf (PoolState.Extends.refl st) (fperm% [FlintPolyCtxPtrs] hm1R)
      · exact absurd htmp0 hne
    · rcases hAllocRes with ⟨h0, _⟩ | ⟨htmpEq, _, halLe, hwfF, _, hm1⟩
      · exact absurd h0 htmpNz
      rw [halEq] at halLe hwfF hm1
      obtain ⟨tmpInit, htmpInitLen, hm1Arr⟩ := region_to_array64_sep (n := 2 * d) h8_2d_le
        (show (region tmp (8 * (2 * d)) ⋆ _) m1 by rw [h8_16]; exact fperm% hm1)
      have hRelFail : ∀ (stF : PoolState) (tmpWs : List (BitVec 64)) (mF : Mem 64),
          stF.Wf → st.Extends stF → tmpWs.length = 2 * d →
          MulModHeap ctx pool arena tmp monic stF ar d tmpWs Args M R mF →
          storeOk mF i64 (arena + 8#64) ∧
          Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
        intro stF tmpWs mF hwfF' hExtF' hlF hmF
        obtain ⟨hstTop, mF'⟩ := mulmod_arena_release (m := mF)
          (Rest := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
            Args ⋆ FmpzPolyAt stF monic M ⋆ R)
          hd61 hlF hwfF htmpEq (fperm% hmF)
        exact ⟨hstTop, hFail stF _ hwfF' hExtF' (fperm% [FlintPolyCtxPtrs] mF')⟩
      -- Loop 1: zero `tmp[0..2*d)`
      refine mulmod_zero_loop_wp Γ (ctx := ctx) (pool := pool) (arena := arena)
        (monic := monic) (st := st) (ar := ar) (Args := Args) (M := M) (R := R)
        hd60 h2dNat htmpInitLen (fperm% [MulModHeap] hm1Arr) ?_
      intro tmpWs ml htmpLen hdenZ hml
      let SbSt (k : Nat) (m' : Mem 64) : Prop :=
        ∃ (st' : PoolState) (tw' : List (BitVec 64)) (tz' : List Int),
          st'.Wf ∧ st.Extends st' ∧ tw'.length = 2 * d ∧ tz'.length = 2 * d ∧
          BigIntListDenotes st' tw' tz' ∧
          (∀ t, t < 2 * d → tz'.getD t 0 = (zPolyMul (A.take k) B).getD t 0) ∧
          MulModHeap ctx pool arena tmp monic st' ar d tw' Args M R m'
      let RedSt (k : Nat) (m' : Mem 64) : Prop :=
        ∃ (st' : PoolState) (tw' : List (BitVec 64)) (tz' : List Int) (Q' : FmpzPoly),
          st'.Wf ∧ st.Extends st' ∧ tw'.length = 2 * d ∧ tz'.length = 2 * d ∧
          BigIntListDenotes st' tw' tz' ∧
          (∀ t, k ≤ t → t < 2 * d → tz'.getD t 0 = 0) ∧
          zPolyMul A B = zPolyAdd (zPolyMul Q' M) (zPolyNormalise tz') ∧
          MulModHeap ctx pool arena tmp monic st' ar d tw' Args M R m'
      -- Loop 2: schoolbook `tmp = A * B`
      fwhile_vars (μ := fun i => d - i.toNat) (inv := fun i m2 => i.toNat ≤ d ∧ SbSt i.toNat m2)
      · rintro ⟨hile2, st2, tw2, tz2, hwf2, hExt2, htwLen2, htzLen2, hden2, hinv2, hm2⟩
        have hBackI := hBack
        fguard => hilt2 hige2
        · rw [hdNat] at hilt2
          have ⟨hi1Le, hi1Lt64, hiDec, _, _⟩ := mulmod_sb_ij_bounds hd60 hilt2 hilt2
          have hiA : i.toNat < A.length := hALen.symm ▸ hilt2
          have hiAh : i.toNat < aHs.length := haLen.symm ▸ hilt2
          have hldAi : loadVal m2 i64 (a + i * 8#64) = some (aHs[i.toNat]'hiAh) :=
            hRdA (i := i) hiAh (fperm% hm2 : (Args ⋆ _) m2)
          have hdAi : BigInt.Denotes st2 (aHs[i.toNat]'hiAh) (A[i.toNat]'hiA) :=
            BigInt.Denotes.mono hExt2 (BigIntListDenotes.getElem hdA i.toNat hiAh hiA)
          have hi1 := bv64_add1_c (x := i) hi1Lt64
          fsteps_straight; refine wp_load_of hldAi ?_
          refine wp_join_state0 (α := Unit) (Inv := fun _ mN => SbSt (i.toNat + 1) mN) ?_ ?_
          · rintro _ _ mN hN
            dsimp only [Blocks.get_here]; fsteps_straight
            exact hBackI (i + 1#64) mN (hi1 ▸ hiDec) ⟨hi1 ▸ hi1Le, hi1 ▸ hN⟩
          · intro _ hJI
            fguard => haiNz hai0
            · let SbJ (j : Nat) (m3 : Mem 64) : Prop :=
                ∃ (st3 : PoolState) (tw3 : List (BitVec 64)) (tz3 : List Int),
                  st3.Wf ∧ st.Extends st3 ∧ tw3.length = 2 * d ∧ tz3.length = 2 * d ∧
                  BigIntListDenotes st3 tw3 tz3 ∧
                  (∀ t, t < 2 * d → tz3.getD t 0 = (zPolyMul (A.take i.toNat) B).getD t 0 +
                    if i.toNat ≤ t ∧ t < i.toNat + j
                      then (A[i.toNat]'hiA) * B.getD (t - i.toNat) 0 else 0) ∧
                  MulModHeap ctx pool arena tmp monic st3 ar d tw3 Args M R m3
              fwhile_vars (μ := fun j => d - j.toNat)
                (inv := fun j m3 => j.toNat ≤ d ∧ SbJ j.toNat m3)
              · rintro ⟨hjle, st3, tw3, tz3, hwf3, hExt3, htw3, htz3, hden3, hinv3, hm3⟩
                fguard => hjlt hjge
                · rw [hdNat] at hjlt
                  have ⟨hj1Le, hj1Lt64, hjDec, hijLt2d, hijLt64⟩ :=
                    mulmod_sb_ij_bounds hd60 hilt2 hjlt
                  have hjB : j.toNat < B.length := hBLen.symm ▸ hjlt
                  have hjBh : j.toNat < bHs.length := hbLen.symm ▸ hjlt
                  have hijTw : i.toNat + j.toNat < tw3.length := htw3.symm ▸ hijLt2d
                  have hijTz : i.toNat + j.toNat < tz3.length := htz3.symm ▸ hijLt2d
                  have hldBj : loadVal m3 i64 (b + j * 8#64) = some (bHs[j.toNat]'hjBh) :=
                    hRdB (i := j) hjBh (fperm% hm3 : (Args ⋆ _) m3)
                  have hdBj : BigInt.Denotes st3 (bHs[j.toNat]'hjBh) (B[j.toNat]'hjB) :=
                    BigInt.Denotes.mono hExt3 (BigIntListDenotes.getElem hdB j.toNat hjBh hjB)
                  have hj1 := bv64_add1_c (x := j) hj1Lt64
                  have hijNat : (i + j).toNat = i.toNat + j.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hijLt64]
                  fsteps_straight; refine wp_load_of hldBj ?_
                  refine wp_join_state0 (α := Unit) (Inv := fun _ m4 => SbJ (j.toNat + 1) m4) ?_ ?_
                  · rintro _ _ m4 h4
                    dsimp only [Blocks.get_here]; fsteps_straight
                    exact hBack (j + 1#64) m4 (hj1 ▸ hjDec) ⟨hj1 ▸ hj1Le, hj1 ▸ h4⟩
                  · intro _ hJJ
                    fguard => hbjNz hbj0
                    · refine mulmod_oom_join_wp Γ hMulOom hwf3 hExt3 htw3
                        (BigInt.Denotes.mono hExt3
                          (BigIntListDenotes.getElem hdA i.toNat hiAh hiA))
                        hdBj hm3 hRelFail (sv := tz3[i.toNat + j.toNat]'hijTz +
                          (A[i.toNat]'hiA) * (B[j.toNat]'hjB)) ?_ ?_
                      · intro tH st4 m4 J hwf4 hExt34 htDen hm4'' hJs
                        have hijTw' : (i + j).toNat < tw3.length := by rw [hijNat]; exact hijTw
                        have hldT : loadVal m4 i64 (tmp + (i + j) * 8#64) =
                            some (tw3[(i + j).toNat]'hijTw') :=
                          array64_load_idx hijTw'
                            (fperm% hm4'' : (array64 tmp tw3 ⋆ _) m4)
                        have hdT : BigInt.Denotes st4 (tw3[(i + j).toNat]'hijTw')
                            (tz3[i.toNat + j.toNat]'hijTz) := by
                          have hijTz' : (i + j).toNat < tz3.length := by rw [hijNat]; exact hijTz
                          simpa only [hijNat] using BigInt.Denotes.mono hExt34
                            (BigIntListDenotes.getElem hden3 (i + j).toNat hijTw' hijTz')
                        fsteps_straight; refine wp_load_of hldT ?_
                        refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                        refine ⟨st4, tz3[i.toNat + j.toNat]'hijTz,
                          (A[i.toNat]'hiA) * (B[j.toNat]'hjB), _,
                          hwf4, hdT, htDen, fperm% hm4'', ?_⟩
                        dsimp only; intro sH st5 m5 hwf5 hExt45 hsRes hm5
                        fsep_apply [FmpzPolyAt.mono_sep hExt45] at hm5
                        fsteps_straight
                        exact hJs sH m5 ⟨st5, hwf5, PoolState.Extends.trans hExt34 hExt45,
                          hsRes, fperm% [MulModHeap] hm5⟩
                      · intro sH st5 m5 hwf5 hExt35 hsDen hm5
                        obtain ⟨hstOk, hm6⟩ := array64_store_idx (i := i + j) (v := sH)
                          (hijNat.symm ▸ hijTw) (fperm% hm5 : (array64 tmp tw3 ⋆ _) m5)
                        rw [hijNat] at hm6
                        have hden5 := mulmod_denotes_set (pos := i.toNat + j.toNat) hExt35
                          (htw3.trans htz3.symm) hijTw hden3 hsDen
                        have hinv5 := mulmod_sb_upd (A := A) (B := B) (tz := tz3) (d := d)
                          (i := i.toNat) (j := j.toNat) hilt2 hjlt hBLen htz3
                          (fun t ht => by simpa only [list_getD_lt hiA] using hinv3 t ht)
                        fsteps_straight; refine ⟨hstOk, ?_⟩; dsimp only [Arg.val, Prod.fst]
                        fsteps_straight
                        exact hJJ () _
                          ⟨st5, tw3.set (i.toNat + j.toNat) sH,
                           tz3.set (i.toNat + j.toNat)
                             (tz3[i.toNat + j.toNat]'hijTz + (A[i.toNat]'hiA) * (B[j.toNat]'hjB)),
                           hwf5, PoolState.Extends.trans hExt3 hExt35,
                           by rw [List.length_set, htw3], by rw [List.length_set, htz3], hden5,
                           fun t ht => by
                             have := hinv5 t ht
                             simpa only [list_getD_lt hiA, list_getD_lt hjB] using this,
                           fperm% [MulModHeap] hm6⟩
                    · have hB0z : B.getD j.toNat 0 = 0 := by
                        rw [list_getD_lt hjB]
                        exact (BigInt.Denotes.eq_one_iff hdBj).mp hbj0
                      have hinvZ := mulmod_sb_zero (A := A) (B := B) (tz := tz3) (d := d)
                        (i := i.toNat) (j := j.toNat) hB0z (fun t ht => by
                          simpa only [list_getD_lt hiA] using hinv3 t ht)
                      fsteps_straight
                      exact hJJ () m3 ⟨st3, tw3, tz3, hwf3, hExt3, htw3, htz3, hden3, fun t ht =>
                        by simpa only [list_getD_lt hiA] using hinvZ t ht, hm3⟩
                · rw [hdNat] at hjge; have hjEq : j.toNat = d := Nat.le_antisymm hjle hjge
                  fsteps_straight
                  refine hJI () m3 ⟨st3, tw3, tz3, hwf3, hExt3, htw3, htz3, hden3, ?_, hm3⟩
                  intro t ht; rw [hinv3 t ht, hjEq, show d = B.length from hBLen.symm]
                  exact (zPolyMul_take_succ_getD A B hiA t).symm
              · fsteps_straight
                refine hJ 0#64 m2 ⟨Nat.zero_le _, st2, tw2, tz2, hwf2, hExt2, htwLen2,
                  htzLen2, hden2, fun t ht => by
                    rw [hinv2 t ht]
                    have hNot : ¬ (i.toNat ≤ t ∧ t < i.toNat) := fun h => Nat.not_lt_of_ge h.1 h.2
                    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
                      hNot, ↓reduceIte, Int.add_zero], hm2⟩
            · have hA0z : A[i.toNat]'hiA = 0 := (BigInt.Denotes.eq_one_iff hdAi).mp hai0
              fsteps_straight
              refine hJI () m2 ⟨st2, tw2, tz2, hwf2, hExt2, htwLen2, htzLen2, hden2, ?_, hm2⟩
              intro t ht; rw [zPolyMul_take_succ_getD A B hiA t, hA0z, Int.zero_mul]
              simp only [ite_self, Int.add_zero]; exact hinv2 t ht
        · rw [hdNat] at hige2; have hiEq2 : i.toNat = d := Nat.le_antisymm hile2 hige2
          have hinv2' : ∀ t, t < 2 * d → tz2.getD t 0 = (zPolyMul A B).getD t 0 := by
            intro t ht; have h := hinv2 t ht
            rwa [hiEq2, show d = A.length from hALen.symm,
              List.take_of_length_le (Nat.le_refl _)] at h
          obtain ⟨hMulInit, hMulTop0⟩ := mulmod_init_mul_poly hALen hBLen htzLen2 hinv2'
          -- Loop 3: monic reduction `k` from `2*d - 1` down to `d`
          fsteps_straight
          fwhile_vars (μ := fun k => k.toNat)
            (inv := fun k m3 => d ≤ k.toNat ∧ k.toNat ≤ 2 * d - 1 ∧ RedSt k.toNat m3)
          · rintro ⟨hkGe, hkLe, st3, tw3, tz3, Q3, hwf3, hExt3, htw3, htz3, hden3, hhi3,
              hrel3, hm3⟩
            have hBackK := hBack
            fguard => hkGtD hkLeD
            · rw [hdNat] at hkGtD
              have ⟨hk1, hdLeKm1, hkm1Le, hkm1LtK, hkm1Lt2d, hkm1P1, hgeOfNe⟩ :=
                mulmod_red_k_bounds hd60 hkGtD hkLe
              have hkm1Tw : k.toNat - 1 < tw3.length := htw3.symm ▸ hkm1Lt2d
              have hkm1Tz : k.toNat - 1 < tz3.length := htz3.symm ▸ hkm1Lt2d
              have hkSub : (k - 1#64).toNat = k.toNat - 1 := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hk1)]; rfl
              have hldLead : loadVal m3 i64 (tmp + (k - 1#64) * 8#64) =
                  some (tw3[k.toNat - 1]'hkm1Tw) := by
                have h := array64_load_idx (hkSub.symm ▸ hkm1Tw)
                  (fperm% hm3 : (array64 tmp tw3 ⋆ _) m3)
                simp only [hkSub] at h; exact h
              have hdLead : BigInt.Denotes st3 (tw3[k.toNat - 1]'hkm1Tw)
                  (tz3[k.toNat - 1]'hkm1Tz) :=
                BigIntListDenotes.getElem hden3 (k.toNat - 1) hkm1Tw hkm1Tz
              fsteps_straight; refine wp_load_of hldLead ?_
              refine wp_join_state0 (α := Unit) (Inv := fun _ mK => RedSt (k.toNat - 1) mK) ?_ ?_
              · rintro _ _ mK hK
                dsimp only [Blocks.get_here]; fsteps_straight
                exact hBackK (k - 1#64) mK (hkSub ▸ hkm1LtK)
                  ⟨hkSub ▸ hdLeKm1, hkSub ▸ hkm1Le, hkSub ▸ hK⟩
              · intro _ hJK
                fguard => hlNz hl0
                · let RedJ (j : Nat) (m4 : Mem 64) : Prop :=
                    ∃ (st4 : PoolState) (tw4 : List (BitVec 64)) (tz4 : List Int),
                      st4.Wf ∧ st.Extends st4 ∧ st3.Extends st4 ∧
                      tw4.length = 2 * d ∧ tz4.length = 2 * d ∧ BigIntListDenotes st4 tw4 tz4 ∧
                      (∀ t, t < 2 * d → tz4.getD t 0 =
                        if k.toNat - 1 - d ≤ t ∧ t < k.toNat - 1 - d + j
                          then tz3.getD t 0 - tz3.getD (k.toNat - 1) 0 *
                            M.getD (t - (k.toNat - 1 - d)) 0
                        else tz3.getD t 0) ∧
                      MulModHeap ctx pool arena tmp monic st4 ar d tw4 Args M R m4
                  fwhile_vars (μ := fun j => d - j.toNat)
                    (inv := fun j m4 => j.toNat ≤ d ∧ RedJ j.toNat m4)
                  · rintro ⟨hjle, st4, tw4, tz4, hwf4, hExt4, hExt34, htw4, htz4, hden4, hinv4, hm4⟩
                    fguard => hjlt hjge
                    · rw [hdNat] at hjlt
                      have ⟨hjLtDP1, hj1Le, hj1Lt64, hjDec, hidxLt2d, hidxLt64, hNotSelf⟩ :=
                        mulmod_red_kj_bounds hd60 hkGtD hkLe hjlt
                      have hjM : j.toNat < M.length := hdP1 ▸ hjLtDP1
                      have hRdM4 := fmpzPolyAt_reads (fperm% hm4 : (FmpzPolyAt st4 monic M ⋆ _) m4)
                      rcases hRdM4 with
                        ⟨cM4, hsM4, _, _, hlenM4, _, _, hdenM4, hldCM4, _, _, hallM4⟩
                      have hjHs : j.toNat < hsM4.length := hlenM4.symm ▸ hjM
                      have hidxTw : k.toNat - 1 - d + j.toNat < tw4.length := htw4.symm ▸ hidxLt2d
                      have hidxTz : k.toNat - 1 - d + j.toNat < tz4.length := htz4.symm ▸ hidxLt2d
                      have hldMj : loadVal m4 i64 (cM4 + j * 8#64) = some (hsM4[j.toNat]'hjHs) := by
                        rw [Ext.bv64_ptr_add_mul8]; exact hallM4 j.toNat hjHs
                      have hdMj : BigInt.Denotes st4 (hsM4[j.toNat]'hjHs) (M[j.toNat]'hjM) :=
                        BigIntListDenotes.getElem hdenM4 j.toNat hjHs hjM
                      have hj1 := bv64_add1_c (x := j) hj1Lt64
                      have hidxNat : (k - 1#64 - BitVec.ofNat 64 d + j).toNat =
                          k.toNat - 1 - d + j.toNat := by
                        have hs : (k - 1#64 - BitVec.ofNat 64 d).toNat = k.toNat - 1 - d := by
                          rw [BitVec.toNat_sub_of_le
                            (by rw [BitVec.le_def, hkSub, hdNat]; exact hdLeKm1), hkSub, hdNat]
                        rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt hidxLt64]
                      fsteps_straight; refine wp_load_of hldCM4 ?_
                      fsteps_straight; refine wp_load_of hldMj ?_
                      refine wp_join_state0 (α := Unit) (Inv := fun _ m5 => RedJ (j.toNat + 1) m5)
                        ?_ ?_
                      · rintro _ _ m5 h5
                        dsimp only [Blocks.get_here]; fsteps_straight
                        exact hBack (j + 1#64) m5 (hj1 ▸ hjDec) ⟨hj1 ▸ hj1Le, hj1 ▸ h5⟩
                      · intro _ hJR
                        fguard => hmjNz hmj0
                        · refine mulmod_oom_join_wp Γ hMulOom hwf4 hExt4 htw4
                            (BigInt.Denotes.mono hExt34 hdLead) hdMj hm4 hRelFail
                            (sv := tz3.getD (k.toNat - 1 - d + j.toNat) 0 -
                              (tz3[k.toNat - 1]'hkm1Tz) * (M[j.toNat]'hjM)) ?_ ?_
                          · intro tH st5 m5 J hwf5 hExt45 htDen hm5'' hJs
                            have hldT : loadVal m5 i64
                                (tmp + (k - 1#64 - BitVec.ofNat 64 d + j) * 8#64) =
                                some (tw4[k.toNat - 1 - d + j.toNat]'hidxTw) := by
                              have h := array64_load_idx (hidxNat.symm ▸ hidxTw)
                                (fperm% hm5'' : (array64 tmp tw4 ⋆ _) m5)
                              simp only [hidxNat] at h; exact h
                            have hdT : BigInt.Denotes st5
                                (tw4[k.toNat - 1 - d + j.toNat]'hidxTw)
                                (tz3.getD (k.toNat - 1 - d + j.toNat) 0) := by
                              have h1 := BigInt.Denotes.mono hExt45
                                (BigIntListDenotes.getElem hden4 (k.toNat - 1 - d + j.toNat)
                                  hidxTw hidxTz)
                              have h2 := hinv4 (k.toNat - 1 - d + j.toNat) hidxLt2d
                              rw [list_getD_lt hidxTz, ite_eq_right (fun h => absurd h hNotSelf)]
                                at h2
                              rwa [← h2]
                            fsteps_straight; refine wp_load_of hldT ?_
                            refine wp_call_spec hSubOom ?_; dsimp only [vals, Arg.val]
                            refine ⟨st5, tz3.getD (k.toNat - 1 - d + j.toNat) 0,
                              (tz3[k.toNat - 1]'hkm1Tz) * (M[j.toNat]'hjM), _,
                              hwf5, hdT, htDen, fperm% hm5'', ?_⟩
                            dsimp only; intro sH st6 m6 hwf6 hExt56 hsRes hm6
                            fsep_apply [FmpzPolyAt.mono_sep hExt56] at hm6
                            fsteps_straight
                            exact hJs sH m6 ⟨st6, hwf6, PoolState.Extends.trans hExt45 hExt56,
                              hsRes, fperm% [MulModHeap] hm6⟩
                          · intro sH st6 m6 hwf6 hExt46 hsDen hm6
                            obtain ⟨hstOk, hm7⟩ := array64_store_idx
                              (i := k - 1#64 - BitVec.ofNat 64 d + j) (v := sH)
                              (hidxNat.symm ▸ hidxTw) (fperm% hm6 : (array64 tmp tw4 ⋆ _) m6)
                            rw [hidxNat] at hm7
                            have hden6 := mulmod_denotes_set (pos := k.toNat - 1 - d + j.toNat)
                              hExt46 (htw4.trans htz4.symm) hidxTw hden4 hsDen
                            have hinv6 := mulmod_red_upd (M := M) (tz3 := tz3) (tz4 := tz4)
                              (d := d) (k := k.toNat - 1) (j := j.toNat) hdLeKm1 hdP1.symm
                              htz4 hinv4
                            fsteps_straight; refine ⟨hstOk, ?_⟩; dsimp only [Arg.val, Prod.fst]
                            fsteps_straight
                            exact hJR () _
                              ⟨st6, tw4.set (k.toNat - 1 - d + j.toNat) sH,
                               tz4.set (k.toNat - 1 - d + j.toNat)
                                 (tz3.getD (k.toNat - 1 - d + j.toNat) 0 -
                                   (tz3[k.toNat - 1]'hkm1Tz) * (M[j.toNat]'hjM)),
                               hwf6, PoolState.Extends.trans hExt4 hExt46,
                               PoolState.Extends.trans hExt34 hExt46,
                               by rw [List.length_set, htw4], by rw [List.length_set, htz4], hden6,
                               fun t ht => by
                                 have := hinv6 t ht
                                 simpa only [list_getD_lt hkm1Tz, list_getD_lt hjM] using this,
                               fperm% [MulModHeap] hm7⟩
                        · have hM0z : M.getD j.toNat 0 = 0 := by
                            rw [list_getD_lt hjM]; exact (BigInt.Denotes.eq_one_iff hdMj).mp hmj0
                          fsteps_straight
                          exact hJR () m4 ⟨st4, tw4, tz4, hwf4, hExt4, hExt34,
                            htw4, htz4, hden4, mulmod_red_zero hM0z hinv4, hm4⟩
                    · rw [hdNat] at hjge; have hjEq : j.toNat = d := Nat.le_antisymm hjle hjge
                      have hkm1Tw4 : k.toNat - 1 < tw4.length := htw4.symm ▸ hkm1Lt2d
                      obtain ⟨hstZ, hm5⟩ := array64_store_idx (i := k - 1#64) (v := 1#64)
                        (hkSub.symm ▸ hkm1Tw4) (fperm% hm4 : (array64 tmp tw4 ⋆ _) m4)
                      rw [hkSub] at hm5
                      have hnew5 := mulmod_red_finish (k := k.toNat - 1) hdLeKm1 htz4
                        (by rw [hjEq] at hinv4; exact hinv4)
                      obtain ⟨hhi5, Q4, hrel4⟩ := monic_red_step_inv (k := k.toNat - 1) hmonM
                        hM2 hdLeKm1 hkm1Lt2d htz3 (by rw [List.length_set, htz4])
                        (by simpa only [hkm1P1] using hhi3) hrel3 hnew5
                      have hden5 := mulmod_denotes_set (pos := k.toNat - 1)
                        (PoolState.Extends.refl st4) (htw4.trans htz4.symm) hkm1Tw4 hden4
                        (BigInt.Denotes.zero st4)
                      fsteps_straight; refine ⟨hstZ, ?_⟩; dsimp only [Arg.val, Prod.fst]
                      fsteps_straight
                      exact hJK () _
                        ⟨st4, tw4.set (k.toNat - 1) 1#64, tz4.set (k.toNat - 1) 0, Q4, hwf4,
                         hExt4, by rw [List.length_set, htw4], by rw [List.length_set, htz4],
                         hden5, hhi5, hrel4, fperm% [MulModHeap] hm5⟩
                  · fsteps_straight
                    exact hJ 0#64 m3 ⟨Nat.zero_le _, st3, tw3, tz3, hwf3, hExt3,
                      PoolState.Extends.refl st3, htw3, htz3, hden3, fun t _ => by
                        have hN : ¬ (k.toNat - 1 - d ≤ t ∧ t < k.toNat - 1 - d) := fun h =>
                          Nat.not_lt_of_ge h.1 h.2
                        simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
                          hN, ↓reduceIte], hm3⟩
                · have hlZero : tz3.getD (k.toNat - 1) 0 = 0 := by
                    rw [list_getD_lt hkm1Tz]; exact (BigInt.Denotes.eq_one_iff hdLead).mp hl0
                  fsteps_straight
                  refine hJK () m3 ⟨st3, tw3, tz3, Q3, hwf3, hExt3, htw3, htz3, hden3,
                    fun t ht1 ht2 => ?_, hrel3, hm3⟩
                  by_cases hte : t = k.toNat - 1
                  · subst hte; exact hlZero
                  · exact hhi3 t (hgeOfNe t ht1 hte) ht2
            · rw [hdNat] at hkLeD; have hkEqD : k.toNat = d := Nat.le_antisymm hkLeD hkGe
              rw [hkEqD] at hhi3
              rw [mulmod_take_norm_eq htz3 hhi3, zPolyAdd_norm_right_eq] at hrel3
              obtain ⟨ws0, Rest, hws0Len, hmRes0, hPackQ1⟩ := hSplitRes
                (fperm% hm3 : (Args ⋆ _) m3)
              exact mulmod_copy_loop_wp Γ (Rest := Rest) (R := R) hd61 hdNat htw3 hws0Len
                hwfF htmpEq (fperm% hmRes0) fun mEnd hmEnd =>
                  hPackQ1 st3 (tw3.take d) (tz3.take d) Q3 mEnd hwf3 hExt3
                    (by rw [List.length_take, htw3, Nat.min_eq_left hdLe2d])
                    (by rw [List.length_take, htz3, Nat.min_eq_left hdLe2d])
                    (BigIntListDenotes.take d hden3) hrel3 hmEnd
          · fsteps_straight
            refine hJ (2 * BitVec.ofNat 64 d - 1) m2
              ⟨h2dm1 ▸ hdLe2dm1, h2dm1 ▸ Nat.le_refl _, st2, tw2, tz2, [], hwf2, hExt2,
               htwLen2, htzLen2, hden2, fun t h1 h2 => ?_,
               by rw [zPolyZero_mul, zPolyZero_add, zPolyNormalise_idemp]; exact hMulInit, hm2⟩
            rw [h2dm1] at h1
            have htEq : t = 2 * d - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt h2) h1
            subst htEq; rw [hinv2' (2 * d - 1) h2dm1Lt]; exact hMulTop0
      · fsteps_straight
        refine hJ 0#64 ml ⟨Nat.zero_le _, st, tmpWs, List.replicate (2 * d) 0, hwf,
          PoolState.Extends.refl st, htmpLen, List.length_replicate, hdenZ,
          fun t ht => by simp [List.getD_eq_getElem?_getD, ht]; rfl, hml⟩

theorem fmpz_poly_mulmod_monic_disj_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyMulmodMonicDisjSpec xs m Q X →
      Func.wp Γ fmpz_poly_mulmod_monic.body xs m Q X := by
  rintro ⟨ctx, res, a, b, monic, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, M, A, B, resWs, aHs, bHs, R, hwf, harWf, hM2, hMlead,
     hrLen, haLen, hbLen, hALen, hBLen, hdA, hdB, hm, hQ⟩
  refine fmpz_poly_mulmod_monic_core_wp Γ hAlloc hMulOom hAddOom hSubOom
    (Args := array64 res resWs ⋆ array64 a aHs ⋆ array64 b bHs) (R := R)
    hwf harWf hM2 hMlead haLen hbLen hALen hBLen hdA hdB
        (fun {m1} {_} {R1} hi hm1 => array64_load_idx hi (fperm% hm1 : (array64 a aHs ⋆ _) m1))
        (fun {m1} {_} {R1} hi hm1 => array64_load_idx hi (fperm% hm1 : (array64 b bHs ⋆ _) m1))
    (fun {m1} {R1} hm1 => ⟨resWs, array64 a aHs ⋆ array64 b bHs, hrLen, fperm% hm1,
      fun st' tw Res Qp m2 hwf' hExt htwL hRL hden hmul hm2 =>
        (hQ 1#64 st' tw m2 (Or.inr rfl) hwf' hExt htwL).1 rfl Res Qp hRL hden hmul
          (fperm% hm2)⟩)
    (fperm% hm)
    (fun st' m' hwf' hExt hm' =>
      (hQ 0#64 st' resWs m' (Or.inl rfl) hwf' hExt hrLen).2 rfl (fperm% hm'))

theorem fmpz_poly_mulmod_monic_inplace_a_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyMulmodMonicInplaceASpec xs m Q X →
      Func.wp Γ fmpz_poly_mulmod_monic.body xs m Q X := by
  rintro ⟨ctx, res, a, b, monic, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, M, A, B, aHs, bHs, R, hEqA, hwf, harWf, hM2, hMlead,
     haLen, hbLen, hALen, hBLen, hdA, hdB, hm, hQ⟩
  subst hEqA
  refine fmpz_poly_mulmod_monic_core_wp Γ hAlloc hMulOom hAddOom hSubOom
    (Args := array64 res aHs ⋆ array64 b bHs) (R := R)
    hwf harWf hM2 hMlead haLen hbLen hALen hBLen hdA hdB
    (fun {m1} {_} {R1} hi hm1 => array64_load_idx hi (fperm% hm1 : (array64 res aHs ⋆ _) m1))
    (fun {m1} {_} {R1} hi hm1 => array64_load_idx hi (fperm% hm1 : (array64 b bHs ⋆ _) m1))
    (fun {m1} {R1} hm1 => ⟨aHs, array64 b bHs, haLen, fperm% hm1,
      fun st' tw Res Qp m2 hwf' hExt htwL hRL hden hmul hm2 =>
        (hQ 1#64 st' tw m2 (Or.inr rfl) hwf' hExt htwL).1 rfl Res Qp hRL hden hmul
          (fperm% hm2)⟩)
    (fperm% hm)
    (fun st' m' hwf' hExt hm' =>
      (hQ 0#64 st' aHs m' (Or.inl rfl) hwf' hExt haLen).2 rfl (fperm% hm'))

theorem fmpz_poly_mulmod_monic_sq_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyMulmodMonicSqSpec xs m Q X →
      Func.wp Γ fmpz_poly_mulmod_monic.body xs m Q X := by
  rintro ⟨ctx, res, a, b, monic, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, M, A, aHs, R, hEqA, hEqB, hwf, harWf, hM2, hMlead,
     haLen, hALen, hdA, hm, hQ⟩
  subst hEqA; subst hEqB
  refine fmpz_poly_mulmod_monic_core_wp Γ hAlloc hMulOom hAddOom hSubOom
    (Args := array64 b aHs) (R := R)
    hwf harWf hM2 hMlead haLen haLen hALen hALen hdA hdA
    (fun {m1} {_} {R1} hi hm1 => array64_load_idx hi hm1)
    (fun {m1} {_} {R1} hi hm1 => array64_load_idx hi hm1)
    (fun {m1} {R1} hm1 => ⟨aHs, emp, haLen, fperm% hm1,
      fun st' tw Res Qp m2 hwf' hExt htwL hRL hden hmul hm2 =>
        (hQ 1#64 st' tw m2 (Or.inr rfl) hwf' hExt htwL).1 rfl Res Qp hRL hden hmul
          (fperm% hm2)⟩)
    (fperm% hm)
    (fun st' m' hwf' hExt hm' =>
      (hQ 0#64 st' aHs m' (Or.inl rfl) hwf' hExt haLen).2 rfl (fperm% hm'))

theorem fmpz_poly_mulmod_monic_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyMulmodMonicSpec xs m Q X →
      Func.wp Γ fmpz_poly_mulmod_monic.body xs m Q X :=
  Spec.impl_or (fmpz_poly_mulmod_monic_disj_wp Γ hAlloc hMulOom hAddOom hSubOom)
    (Spec.impl_or (fmpz_poly_mulmod_monic_inplace_a_wp Γ hAlloc hMulOom hAddOom hSubOom)
      (fmpz_poly_mulmod_monic_sq_wp Γ hAlloc hMulOom hAddOom hSubOom))

#assert_std3 fmpz_poly_mulmod_monic_disj_wp
#assert_std3 fmpz_poly_mulmod_monic_inplace_a_wp
#assert_std3 fmpz_poly_mulmod_monic_sq_wp
#assert_std3 fmpz_poly_mulmod_monic_wp

/-! ## 3. Arena Frame Tracking Helpers for Composed Ops -/

/-- Arena frame invariant tracking bumped allocations since `ar0.top` for `O(1)` release. -/
@[expose] def CompArenaFrameInv (ar0 arCur : ArenaState) (dCur : BitVec 64 → Prop) : Prop :=
  arCur.Wf ∧ arCur.bufPtr = ar0.bufPtr ∧ arCur.cap = ar0.cap ∧ ar0.top ≤ arCur.top ∧
  arCur.retired = (fun _ => False) ∧
  ∀ k, dCur k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arCur.top - ar0.top) k

theorem compArenaFrameInv_init {ar0 : ArenaState} (hwf : ar0.Wf) :
    CompArenaFrameInv ar0 ar0.clearRetired (fun _ => False) :=
  ⟨ArenaState.Wf.clearRetired hwf, rfl, rfl, Nat.le_refl _, rfl,
   fun k => by simp [ArenaState.clearRetired, inRange]⟩

/-- Advance `CompArenaFrameInv` across one `fmpz_poly_arena_alloc(arena, bytes)` result,
immediately merging `MemDom dCur` and `MemDom dStep` into `MemDom (fun k => dCur k ∨ dStep k)`. -/
theorem comp_arena_alloc_track {arenaPtr : BitVec 64} {ar0 arCur : ArenaState}
    {dCur : BitVec 64 → Prop} {R : Mem 64 → Prop} {bytes ptr : BitVec 64} {m : Mem 64}
    (hInv : CompArenaFrameInv ar0 arCur dCur)
    (hRes :
      let req := if bytes.toNat = 0 then 8 else bytes.toNat
      let al := ((req + 7) / 8) * 8
      (ptr = 0#64 ∧ (FlintArenaAt arenaPtr arCur ⋆ (MemDom dCur ⋆ R)) m) ∨
      (ptr = arCur.bufPtr + BitVec.ofNat 64 arCur.top ∧ ptr ≠ 0#64 ∧ al ≤ arCur.cap - arCur.top ∧
       (arCur.bump al).Wf ∧ arCur.Extends (arCur.bump al) ∧
       (FlintArenaAt arenaPtr (arCur.bump al) ⋆ region ptr al ⋆ (MemDom dCur ⋆ R)) m)) :
    let req := if bytes.toNat = 0 then 8 else bytes.toNat
    let al := ((req + 7) / 8) * 8
    let dStep : BitVec 64 → Prop := if ptr = 0#64 then fun _ => False else inRange ptr al
    let arNext := if ptr = 0#64 then arCur else arCur.bump al
    CompArenaFrameInv ar0 arNext (fun k => dCur k ∨ dStep k) ∧
    (FlintArenaAt arenaPtr arNext ⋆ (MemDom (fun k => dCur k ∨ dStep k) ⋆ R)) m := by
  obtain ⟨hwfC, hbuf, hcap, htop, hret, hcov⟩ := hInv
  dsimp only at hRes ⊢
  rcases hRes with ⟨rfl, hm⟩ | ⟨hptrEq, hptrNe, halLe, hwfN, _, hm⟩
  · refine ⟨⟨hwfC, hbuf, hcap, htop, hret, fun k => by simp [hcov k]⟩, ?_⟩
    simp only [↓reduceIte]
    have h0 : (MemDom dCur ⋆ MemDom (fun _ => False) ⋆ (FlintArenaAt arenaPtr arCur ⋆ R)) m := by
      rw [memDom_empty]; exact fperm% hm
    exact fperm% (memDom_merge h0)
  · have halFit : ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8 ≤ 2 ^ 64 := by
      have := hwfC.2.1; omega
    refine ⟨⟨by simp only [hptrNe, ↓reduceIte]; exact hwfN,
      by simp only [hptrNe, ↓reduceIte]; exact hbuf,
      by simp only [hptrNe, ↓reduceIte]; exact hcap,
      by simp only [hptrNe, ↓reduceIte, ArenaState.bump]; omega,
      by simp only [hptrNe, ↓reduceIte, ArenaState.bump]; exact hret,
      fun k => ?_⟩, ?_⟩
    · simp only [hptrNe, ↓reduceIte, ArenaState.bump]
      have h1 := hcov k
      let al := ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8
      have hsum : (arCur.top - ar0.top) + al = arCur.top + al - ar0.top := by omega
      have hptr : ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 (arCur.top - ar0.top) =
          arCur.bufPtr + BitVec.ofNat 64 arCur.top := by
        rw [hbuf, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      have hfit2 : (arCur.top - ar0.top) + al ≤ 2 ^ 64 := by
        have := hwfC.2.1; have := hwfC.1; omega
      rw [← hsum, inRange_add_iff hfit2, hptr, ← hptrEq]
      exact ⟨Or.imp_left h1.mp, Or.imp_left h1.mpr⟩
    · simp only [hptrNe, ↓reduceIte]
      rw [region_eq_memDom halFit] at hm
      exact fperm% (memDom_merge (fperm% hm :
        (MemDom dCur ⋆ MemDom _ ⋆ (FlintArenaAt arenaPtr _ ⋆ R)) m))

/-- Release a complete arena frame `CompArenaFrameInv ar0 arF dDead` via `arena->top = saved_top`.
-/
theorem comp_arena_release_of_inv {arenaPtr : BitVec 64} {ar0 arF : ArenaState}
    {dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hInv : CompArenaFrameInv ar0 arF dDead)
    (hm : (FlintArenaAt arenaPtr arF ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr ar0 ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  obtain ⟨hwfF, hbuf, hcap, htop, hret, hcov⟩ := hInv
  exact arena_release_frame hwfF hbuf hcap htop (fun k => by rw [hret]; simpa using hcov k) hm


/-! ## 4. Newton–Girard Trace Uniqueness & Composed Helpers -/

private theorem qPolyNormalise_getD_co (p : FmpqPoly) (i : Nat) :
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

/-- If two power-sum sequences `p1, p2` produce the same `newtonGirardPoly` of degree `n`, then
`p1 k = p2 k` for all `1 ≤ k ≤ n`. -/
theorem newtonGirardPoly_eq_imp_powers {p1 p2 : Nat → Rat} {n : Nat}
    (heq : newtonGirardPoly n p1 = newtonGirardPoly n p2) :
    ∀ k, 1 ≤ k → k ≤ n → p1 k = p2 k := by
  have hloop_get : ∀ (p : Nat → Rat) (rem k : Nat) (cs : List Rat),
      cs.length = k →
      (∀ idx, idx < cs.length →
        (newtonGirardLoop p rem k cs).getD (rem + idx) 0 = cs.getD idx 0) ∧
      (1 ≤ rem →
        (newtonGirardLoop p rem k cs).getD (rem - 1) 0 =
          -polyRatSum (fun j => cs.getD j 0 * p (j + 1)) k / (k : Rat)) := by
    intro p rem; induction rem with
    | zero =>
      intro k cs _; exact ⟨fun idx _ => by simp [newtonGirardLoop], fun h => by omega⟩
    | succ r ih =>
      intro k cs hlen
      let ck := -polyRatSum (fun j => cs.getD j 0 * p (j + 1)) k / (k : Rat)
      have h1 := (ih (k + 1) (ck :: cs) (by simp [hlen])).1
      refine ⟨fun idx hidx => ?_, fun _ => ?_⟩
      · have h2 := h1 (idx + 1) (by simp; omega)
        simp only [newtonGirardLoop, List.getD_cons_succ,
          show r + (idx + 1) = r + 1 + idx by omega] at h2 ⊢
        exact h2
      · have h2 := h1 0 (by simp)
        simp only [newtonGirardLoop, Nat.add_zero, Nat.add_sub_cancel, List.getD_cons_zero] at h2 ⊢
        exact h2
  have hpoly_getD : ∀ (p : Nat → Rat) (i : Nat),
      (newtonGirardPoly n p).getD i 0 = (newtonGirardLoop p n 1 [1]).getD i 0 := fun p i => by
    unfold newtonGirardPoly; exact qPolyNormalise_getD_co _ i
  have hstep : ∀ (p : Nat → Rat) (s : Nat), s ≤ n →
      ∃ cs : List Rat, cs.length = s + 1 ∧
        newtonGirardLoop p n 1 [1] = newtonGirardLoop p (n - s) (s + 1) cs ∧
        (∀ j, j ≤ s → cs.getD j 0 = (newtonGirardPoly n p).getD (n - s + j) 0) := by
    intro p s; induction s with
    | zero =>
      intro _; refine ⟨[1], rfl, rfl, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      have h0 := (hloop_get p n 1 [1] rfl).1 0 (by decide)
      rw [hpoly_getD, Nat.sub_zero, ← h0]
    | succ u ih =>
      intro hun; obtain ⟨cs, hlen, hlp, hget⟩ := ih (by omega)
      have hrem : n - u = (n - (u + 1)) + 1 := by omega
      rw [hrem, newtonGirardLoop] at hlp
      let ck := -polyRatSum (fun j => cs.getD j 0 * p (j + 1)) (u + 1) / ((u + 1 : Nat) : Rat)
      refine ⟨ck :: cs, by simp [hlen], hlp, fun j hj => ?_⟩
      cases j with
      | zero =>
        have h1 := (hloop_get p (n - (u + 1)) (u + 2) (ck :: cs) (by simp [hlen])).1 0 (by simp)
        rw [hpoly_getD, hlp, ← h1]
      | succ j' =>
        simp only [List.getD_cons_succ, hget j' (by omega)]
        congr 1; omega
  intro k; induction k using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hmn
    cases m with
    | zero => omega
    | succ m' =>
      obtain ⟨cs1, hl1, hlp1, hg1⟩ := hstep p1 m' (by omega)
      obtain ⟨cs2, hl2, hlp2, hg2⟩ := hstep p2 m' (by omega)
      have hcsEq : ∀ j, j ≤ m' → cs1.getD j 0 = cs2.getD j 0 := fun j hj => by
        rw [hg1 j hj, hg2 j hj, heq]
      have h1 := (hloop_get p1 (n - m') (m' + 1) cs1 hl1).2 (by omega)
      have h2 := (hloop_get p2 (n - m') (m' + 1) cs2 hl2).2 (by omega)
      rw [← hlp1, ← hpoly_getD] at h1; rw [← hlp2, ← hpoly_getD, ← heq] at h2
      have hdivEq := h1.symm.trans h2
      have hmNe : ((m' + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
      have hmul := congrArg (· * ((m' + 1 : Nat) : Rat)) hdivEq
      rw [Rat.div_mul_cancel hmNe, Rat.div_mul_cancel hmNe] at hmul
      have hsumEq : polyRatSum (fun j => cs1.getD j 0 * p1 (j + 1)) (m' + 1) =
          polyRatSum (fun j => cs2.getD j 0 * p2 (j + 1)) (m' + 1) := by
        have := congrArg Neg.neg hmul; rwa [Rat.neg_neg, Rat.neg_neg] at this
      simp only [polyRatSum] at hsumEq
      have hprev : polyRatSum (fun j => cs1.getD j 0 * p1 (j + 1)) m' =
          polyRatSum (fun j => cs2.getD j 0 * p2 (j + 1)) m' := by
        apply polyRatSum_congr; intro j hj
        rw [hcsEq j (by omega), ih (j + 1) (by omega) (by omega) (by omega)]
      have hlead1 : cs1.getD m' 0 = 1 := by
        rw [hg1 m' (Nat.le_refl _), show n - m' + m' = n by omega, hpoly_getD]
        have := (hloop_get p1 n 1 [1] rfl).1 0 (by decide)
        simpa using this
      have hlead2 : cs2.getD m' 0 = 1 := by rw [← hcsEq m' (Nat.le_refl _), hlead1]
      rw [hprev, hlead1, hlead2, Rat.one_mul, Rat.one_mul] at hsumEq
      have := congrArg (· + -polyRatSum (fun j => cs2.getD j 0 * p2 (j + 1)) m') hsumEq
      rwa [Rat.add_comm (polyRatSum _ m'), Rat.add_comm (polyRatSum _ m'), Rat.add_assoc,
        Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero] at this

theorem qMatTrace_kroneckerSum_pow_pub {A B : FmpqPoly} {k : Nat}
    (hk1 : 1 ≤ k) (hkle : k ≤ (A.length - 1) * (B.length - 1)) :
    qMatTrace (qMatPow (kroneckerSum (companionMat A) (companionMat B)) k) =
      newtonGirardSumPower (fun j => qMatTrace (qMatPow (companionMat A) j))
        (fun j => qMatTrace (qMatPow (companionMat B) j)) k := by
  have h1 := newtonGirardComposedSum_eq_composedSum A B
  unfold newtonGirardComposedSum composedSum at h1
  rw [← newtonGirard_eq_charpoly (M := kroneckerSum (companionMat A) (companionMat B)) rfl] at h1
  exact (newtonGirardPoly_eq_imp_powers h1 k hk1 hkle).symm

theorem qMatTrace_kroneckerProd_pow_pub {A B : FmpqPoly} {k : Nat}
    (hk1 : 1 ≤ k) (hkle : k ≤ (A.length - 1) * (B.length - 1)) :
    qMatTrace (qMatPow (kroneckerProd (companionMat A) (companionMat B)) k) =
      newtonGirardProdPower (fun j => qMatTrace (qMatPow (companionMat A) j))
        (fun j => qMatTrace (qMatPow (companionMat B) j)) k := by
  have h1 := newtonGirardComposedProd_eq_composedProd A B
  unfold newtonGirardComposedProd composedProd at h1
  rw [← newtonGirard_eq_charpoly (M := kroneckerProd (companionMat A) (companionMat B)) rfl] at h1
  exact (newtonGirardPoly_eq_imp_powers h1 k hk1 hkle).symm

theorem qMatPow_mul_eq_add {M : FmpqMat} (hsq : M.rows = M.cols) (a b : Nat)
    {i j : Nat} (hi : i < M.rows) (hj : j < M.rows) :
    (qMatMul (qMatPow M a) (qMatPow M b)).get i j = (qMatPow M (a + b)).get i j := by
  induction a generalizing i j with
  | zero =>
    have hdb := qMatPow_dims M hsq b
    rw [Nat.zero_add, qMatMul_get (a := qMatPow M 0) (b := qMatPow M b)
      (by change M.rows = (qMatPow M b).rows; exact hdb.1.symm)
      (by change i < M.rows; exact hi) (by rw [hdb.2]; exact hj)]
    change polyRatSum (fun k => (qMatOne M.rows).get i k * (qMatPow M b).get k j) M.rows = _
    rw [polyRatSum_single _ (idx := i) hi (fun k hk hne => by
      dsimp only [qMatOne]; rw [qMatOfFn_get M.rows M.rows _ hi hk]; simp [Ne.symm hne])]
    dsimp only [qMatOne]; rw [qMatOfFn_get M.rows M.rows _ hi hi]; simp
  | succ t ih =>
    have hdt := qMatPow_dims M hsq t
    have hdb := qMatPow_dims M hsq b
    have hdtb := qMatPow_dims M hsq (t + b)
    rw [Nat.succ_add]
    change (qMatMul (qMatMul M (qMatPow M t)) (qMatPow M b)).get i j =
      (qMatMul M (qMatPow M (t + b))).get i j
    rw [qMatMul_get (by rw [hdb.1]; exact hdt.2) (by exact hi) (by rw [hdb.2]; exact hj),
      qMatMul_get (by rw [hdtb.1]; exact hsq.symm) hi (by rw [hdtb.2]; exact hj)]
    rw [show (qMatMul M (qMatPow M t)).cols = M.rows from hdt.2, ← hsq]
    have hL : polyRatSum (fun k => (qMatMul M (qMatPow M t)).get i k * (qMatPow M b).get k j)
          M.rows =
        polyRatSum (fun k => polyRatSum (fun l => M.get i l * (qMatPow M t).get l k *
          (qMatPow M b).get k j) M.rows) M.rows := by
      apply polyRatSum_congr; intro k hk
      rw [qMatMul_get (by rw [hdt.1]; exact hsq.symm) hi (by rw [hdt.2]; exact hk), ← hsq,
        polyRatSum_mul_right]
    rw [hL, polyRatSum_swap]; apply polyRatSum_congr; intro l hl
    rw [← ih hl hj, qMatMul_get (by rw [hdt.2, hdb.1]) (by rw [hdt.1]; exact hl)
      (by rw [hdb.2]; exact hj), hdt.2, polyRatSum_mul_left]
    apply polyRatSum_congr; intro k _; exact Rat.mul_assoc _ _ _

theorem qMatPow_pow_eq_mul {M : FmpqMat} (hsq : M.rows = M.cols) (e k : Nat)
    {i j : Nat} (hi : i < M.rows) (hj : j < M.rows) :
    (qMatPow (qMatPow M e) k).get i j = (qMatPow M (e * k)).get i j := by
  induction k generalizing i j with
  | zero =>
    rw [Nat.mul_zero]
    have hde := qMatPow_dims M hsq e
    change (qMatOne (qMatPow M e).rows).get i j = (qMatOne M.rows).get i j
    rw [hde.1]
  | succ t ih =>
    have hde := qMatPow_dims M hsq e
    have hdt := qMatPow_dims (qMatPow M e) (by rw [hde.1, hde.2]) t
    have hdet := qMatPow_dims M hsq (e * t)
    rw [Nat.mul_succ, Nat.add_comm (e * t) e, ← qMatPow_mul_eq_add hsq e (e * t) hi hj]
    change (qMatMul (qMatPow M e) (qMatPow (qMatPow M e) t)).get i j = _
    rw [qMatMul_get (by rw [hdt.1, hde.1, hde.2]) (by rw [hde.1]; exact hi)
        (by rw [hdt.2, hde.1]; exact hj),
      qMatMul_get (by rw [hde.2, hdet.1]) (by rw [hde.1]; exact hi) (by rw [hdet.2]; exact hj),
      hde.2]
    apply polyRatSum_congr; intro l hl; rw [ih hl hj]

theorem qMat_ext_entries {A B : FmpqMat} (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (hsq : A.rows = A.cols)
    (hget : ∀ i j, i < A.rows → j < A.cols → A.get i j = B.get i j) :
    qMatTrace A = qMatTrace B := by
  unfold qMatTrace; rw [hr]; apply polyRatSum_congr; intro i hi
  exact hget i i (hr ▸ hi) (by omega)

theorem comp_qMatPow_one {A : FmpqMat} (hsq : A.rows = A.cols) {i j : Nat}
    (hi : i < A.rows) (hj : j < A.rows) : (qMatPow A 1).get i j = A.get i j := by
  change (qMatMul A (qMatOne A.rows)).get i j = A.get i j
  rw [qMatMul_get (by change A.cols = A.rows; exact hsq.symm) hi (by change j < A.rows; exact hj),
    ← hsq, polyRatSum_single _ (idx := j) hj (fun k hk hne => by
      dsimp only [qMatOne]; rw [qMatOfFn_get A.rows A.rows _ hk hj]; simp [hne])]
  dsimp only [qMatOne]; rw [qMatOfFn_get A.rows A.rows _ hj hj]; simp

/-! ### 4b. Shared Pure BitVec, Trace, & Newton–Girard Helpers -/

theorem comp_bv64_add1 {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

theorem comp_bv64_sub1 {x : BitVec 64} (hx : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hx)]; rfl

theorem comp_sz_8n {n : Nat} (hn : 1 ≤ n) (hn58 : n < 2 ^ 58) :
    (((if (BitVec.ofNat 64 n * 8).toNat = 0 then 8
      else (BitVec.ofNat 64 n * 8).toNat) + 7) / 8) * 8 = 8 * n := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb : (BitVec.ofNat 64 n * 8).toNat = 8 * n := by
    rw [BitVec.toNat_mul, hnNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [hb]; split <;> omega

theorem comp_sz_8n1 {n : Nat} (hn58 : n < 2 ^ 58) :
    (((if ((BitVec.ofNat 64 n + 1) * 8).toNat = 0 then 8
      else ((BitVec.ofNat 64 n + 1) * 8).toNat) + 7) / 8) * 8 = 8 * (n + 1) := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha : (BitVec.ofNat 64 n + 1).toNat = n + 1 := by
    rw [BitVec.toNat_add, hnNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hb : ((BitVec.ofNat 64 n + 1) * 8).toNat = 8 * (n + 1) := by
    rw [BitVec.toNat_mul, ha, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [hb]; split <;> omega

theorem comp_rz_lead_of_len {Rz : FmpzPoly} {d : Nat}
    (hL : Rz.length = d + 1) (hLead : Rz.getD d 0 = 1) : zPolyLead Rz = 1 := by
  have hN : zPolyIsNormal Rz := zPolyIsNormal_of_last_ne_zero
    (Or.inr (by rw [hL, Nat.add_sub_cancel, hLead]; decide))
  rw [zPolyLead_eq_getD hN (by intro h; rw [h] at hL; simp at hL),
    hL, Nat.add_sub_cancel, hLead]

theorem comp_id_trace (n : Nat) : qMatTrace (qMatOne n) = (n : Rat) := by
  unfold qMatTrace qMatOne
  change polyRatSum (fun i => (FmpqMat.ofFn n n fun r c =>
    if r = c then (1 : Rat) else 0).get i i) n = (n : Rat)
  have hcon : polyRatSum (fun i => (FmpqMat.ofFn n n fun r c =>
      if r = c then (1 : Rat) else 0).get i i) n = polyRatSum (fun _ => (1 : Rat)) n :=
    polyRatSum_congr fun i hi => by rw [qMatOfFn_get n n _ hi hi]; simp
  rw [hcon]; clear hcon
  induction n with
  | zero => rfl
  | succ t ih => simp [polyRatSum, ih, Rat.natCast_add]

theorem comp_choose_self (k : Nat) : nat_choose_rec k k = 1 := by
  induction k with
  | zero => rfl
  | succ t ih => simp [nat_choose_rec, nat_choose_gt (Nat.lt_succ_self t), ih]

theorem comp_choose_pascal {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (nat_choose_rec (k - 1) r : Int) + (nat_choose_rec (k - 1) (r - 1) : Int) =
      (nat_choose_rec k r : Int) := by
  have hkS : k = (k - 1) + 1 := by omega
  have hrS : r = (r - 1) + 1 := by omega
  conv => rhs; rw [hkS, hrS]; simp only [nat_choose_rec]
  rw [← hrS]; omega

theorem comp_ps_append {st : PoolState} {psK : List (BitVec 64)} {psZK : List Int}
    {s : BitVec 64} {skVal : Int} {k : Nat} {tgt : Nat → Rat}
    (hkLt : k < psK.length) (hZLen : psZK.length = k)
    (hDen : BigIntListDenotes st (psK.take k) psZK)
    (hDs : BigInt.Denotes st s skVal)
    (hPrev : ∀ r, r < k → (psZK.getD r 0 : Rat) = tgt r)
    (hCur : (skVal : Rat) = tgt k) :
    (psZK ++ [skVal]).length = k + 1 ∧
    BigIntListDenotes st ((psK.set k s).take (k + 1)) (psZK ++ [skVal]) ∧
    (∀ r, r < k + 1 → ((psZK ++ [skVal]).getD r 0 : Rat) = tgt r) := by
  refine ⟨by simp [hZLen], ?_, fun r hr => ?_⟩
  · rw [list_take_set_prefix hkLt]
    exact BigIntListDenotes.append hDen ⟨hDs, trivial⟩
  · by_cases hrk : r < k
    · rw [list_getD_lt (by simp [hZLen]; omega), List.getElem_append_left (by omega),
        ← list_getD_lt (by omega)]
      exact hPrev r hrk
    · have hre : r = k := by omega
      subst hre
      rw [list_getD_lt (by simp [hZLen]), List.getElem_append_right (by omega)]
      simp [hZLen, hCur]

theorem comp_pow_mul_ev {M p1 p2 p3 Qp : FmpzPoly} {B : FmpqMat} {d a b : Nat}
    (hmonM : zPolyIsMonic M) (hM2 : 2 ≤ M.length) (hd : d = M.length - 1)
    (hBrows : B.rows = d) (hBsq : B.rows = B.cols)
    (hp1 : p1.length = d) (hp2 : p2.length = d) (hp3 : p3.length = d)
    (hmul : zPolyMul p1 p2 = zPolyAdd (zPolyMul Qp M) p3)
    (hEv1 : ∀ i j, i < d → j < d →
      (evalMatPoly (companionMat (zPolyToQ M)) p1 d).get i j = (qMatPow B a).get i j)
    (hEv2 : ∀ i j, i < d → j < d →
      (evalMatPoly (companionMat (zPolyToQ M)) p2 d).get i j = (qMatPow B b).get i j) :
    ∀ i j, i < d → j < d →
      (evalMatPoly (companionMat (zPolyToQ M)) p3 d).get i j =
        (qMatPow B (a + b)).get i j := by
  intro i j hi hj
  let CM := companionMat (zPolyToQ M)
  have hCMrows : CM.rows = d := by
    dsimp [CM, companionMat, zPolyToQ, FmpqMat.ofFn]; rw [List.length_map]; omega
  have hevD : ∀ p, (evalMatPoly CM p d).rows = d ∧ (evalMatPoly CM p d).cols = d := fun p => by
    dsimp [evalMatPoly, FmpqMat.ofFn]; exact ⟨hCMrows, hCMrows⟩
  have h1 := evalMatPoly_mul_mod hmonM hM2 (by omega) (by omega) (by omega) hmul i j
    (by omega) (by omega)
  rw [← hd] at h1; rw [← h1]
  have hda := qMatPow_dims B hBsq a
  have hdb := qMatPow_dims B hBsq b
  have hmulEq : (qMatMul (evalMatPoly CM p1 d) (evalMatPoly CM p2 d)).get i j =
      (qMatMul (qMatPow B a) (qMatPow B b)).get i j := by
    rw [qMatMul_get (by rw [(hevD p1).2, (hevD p2).1]) (by rw [(hevD p1).1]; exact hi)
        (by rw [(hevD p2).2]; exact hj),
      qMatMul_get (by rw [hda.2, hdb.1]) (by rw [hda.1, hBrows]; exact hi)
        (by rw [hdb.2, hBrows]; exact hj), (hevD p1).2, hda.2, hBrows]
    apply polyRatSum_congr; intro l hl
    rw [hEv1 i l hi hl, hEv2 l j hl hj]
  rw [hmulEq, qMatPow_mul_eq_add hBsq a b (by rw [hBrows]; exact hi) (by rw [hBrows]; exact hj)]

theorem comp_pow_sk_trace {M curZK paZs : FmpzPoly} {d eN kN : Nat}
    (hd : d = M.length - 1)
    (hpaTraces : ∀ j, j < d →
      (paZs.getD j 0 : Rat) = qMatTrace (qMatPow (companionMat (zPolyToQ M)) j))
    (hEvCurK : ∀ i l, i < d → l < d →
      (evalMatPoly (companionMat (zPolyToQ M)) curZK d).get i l =
        (qMatPow (qMatPow (companionMat (zPolyToQ M)) eN) kN).get i l) :
    (intSum (fun r => curZK.getD r 0 * paZs.getD r 0) d : Rat) =
      qMatTrace (qMatPow (qMatPow (companionMat (zPolyToQ M)) eN) kN) := by
  let CM := companionMat (zPolyToQ M)
  have hCMrows : CM.rows = d := by
    dsimp [CM, companionMat, zPolyToQ, FmpqMat.ofFn]; rw [List.length_map]; omega
  have hCMsq : CM.rows = CM.cols := rfl
  rw [intSum_cast_rat]
  have hcon : polyRatSum (fun r => ((curZK.getD r 0 * paZs.getD r 0 : Int) : Rat)) d =
      polyRatSum (fun r => (curZK.getD r 0 : Rat) * qMatTrace (qMatPow CM r)) d := by
    apply polyRatSum_congr; intro r hr
    rw [Rat.intCast_mul, hpaTraces r hr]
  rw [hcon, ← qMatTrace_evalMatPoly CM curZK d hCMrows]
  have hde := qMatPow_dims CM hCMsq eN
  have hdk := qMatPow_dims (qMatPow CM eN) (by rw [hde.1, hde.2]) kN
  exact qMat_ext_entries (by change CM.rows = _; rw [hdk.1, hde.1])
    (by change CM.rows = _; rw [hdk.2, hde.1, hCMrows]) rfl
    (fun i l hi hl => hEvCurK i l (by rwa [← hCMrows]) (by rwa [← hCMrows]))

theorem comp_pow_ps_to_poly_cp {M Rz psZK : FmpzPoly} {d eN : Nat}
    (hd : d = M.length - 1) (hd1 : 1 ≤ d)
    (hRzLen : Rz.length = d + 1) (hRzLead : Rz.getD d 0 = 1)
    (hpsTr : ∀ r, r < d + 1 →
      (psZK.getD r 0 : Rat) = qMatTrace (qMatPow (qMatPow (companionMat (zPolyToQ M)) eN) r))
    (hRzRec : ∀ r, 1 ≤ r → r ≤ d →
      let acc := psZK.getD r 0 +
        zPolyIntSumSpec (fun j =>
          Rz.getD (d - (j + 1)) 0 * psZK.getD (r - (j + 1)) 0) (r - 1)
      Rz.getD (d - r) 0 = (-acc).ediv (r : Int)) :
    (Rz.map fun c : Int => (c : Rat)) =
      charpoly (qMatPowSpec (companionMatSpec (M.map fun c : Int => (c : Rat))) eN) := by
  let CM := companionMat (zPolyToQ M)
  have hCMrows : CM.rows = d := by
    dsimp [CM, companionMat, zPolyToQ, FmpqMat.ofFn]; rw [List.length_map]; omega
  have hCMsq : CM.rows = CM.cols := rfl
  rw [qMatPowSpec_eq, companionMatSpec_eq]
  have hde := qMatPow_dims CM hCMsq eN
  have hInt := qMatIsInt_pow hCMsq (qMatIsInt_companion (p := M)) eN
  exact powerSumsToPoly_eq_charpoly (M := qMatPow CM eN) (ps := psZK) (out := Rz)
    (by rw [hde.1, hde.2]) hInt (by rw [hde.1, hCMrows]; exact hd1)
    (fun r hr => by rw [hde.1, hCMrows] at hr; exact hpsTr r (by omega))
    (by rw [hde.1, hCMrows]; exact hRzLen)
    (by rw [hde.1, hCMrows]; exact hRzLead)
    (fun r hr1 hr2 => by
      rw [hde.1, hCMrows] at hr2 ⊢
      simpa [zPolyIntSumSpec_eq_intSum] using hRzRec r hr1 hr2)

theorem comp_op_sum_sk_trace {PA PB psaZ psbZ : FmpzPoly} {mnN kN : Nat}
    (hmonA : zPolyIsMonic PA) (hmonB : zPolyIsMonic PB)
    (hPA2 : 2 ≤ PA.length) (hPB2 : 2 ≤ PB.length)
    (hmn : mnN = (PA.length - 1) * (PB.length - 1))
    (hk1 : 1 ≤ kN) (hkle : kN ≤ mnN)
    (hpsaVals : ∀ r, r ≤ mnN → psaZ.getD r 0 = zPolyPowerSumSpec PA r)
    (hpsbVals : ∀ r, r ≤ mnN → psbZ.getD r 0 = zPolyPowerSumSpec PB r) :
    (intSum (fun j => (nat_choose_rec kN j : Int) *
      (psaZ.getD j 0 * psbZ.getD (kN - j) 0)) (kN + 1) : Rat) =
      qMatTrace (qMatPow (kroneckerSum (companionMat (zPolyToQ PA))
        (companionMat (zPolyToQ PB))) kN) := by
  have hlenA : (zPolyToQ PA).length = PA.length := List.length_map _
  have hlenB : (zPolyToQ PB).length = PB.length := List.length_map _
  rw [qMatTrace_kroneckerSum_pow_pub hk1 (by rw [hlenA, hlenB]; omega)]
  unfold newtonGirardSumPower; rw [intSum_cast_rat]
  apply polyRatSum_congr; intro j hj
  rw [Rat.intCast_mul, Rat.intCast_mul, hpsaVals j (by omega),
    hpsbVals (kN - j) (by omega), zPolyPowerSumSpec_eq, zPolyPowerSumSpec_eq,
    zPolyPowerSum_eq_companionTrace hmonA hPA2 j,
    zPolyPowerSum_eq_companionTrace hmonB hPB2 (kN - j)]
  rw [Rat.intCast_natCast, Rat.mul_assoc]

theorem comp_op_prod_sk_trace {PA PB psaZ psbZ : FmpzPoly} {mnN kN : Nat}
    (hmonA : zPolyIsMonic PA) (hmonB : zPolyIsMonic PB)
    (hPA2 : 2 ≤ PA.length) (hPB2 : 2 ≤ PB.length)
    (hmn : mnN = (PA.length - 1) * (PB.length - 1)) (hkle : kN ≤ mnN)
    (hpsaVals : ∀ r, r ≤ mnN → psaZ.getD r 0 = zPolyPowerSumSpec PA r)
    (hpsbVals : ∀ r, r ≤ mnN → psbZ.getD r 0 = zPolyPowerSumSpec PB r) :
    ((psaZ.getD kN 0 * psbZ.getD kN 0 : Int) : Rat) =
      qMatTrace (qMatPow (kroneckerProd (companionMat (zPolyToQ PA))
        (companionMat (zPolyToQ PB))) kN) := by
  have hlenA : (zPolyToQ PA).length = PA.length := List.length_map _
  have hlenB : (zPolyToQ PB).length = PB.length := List.length_map _
  rw [Rat.intCast_mul, hpsaVals kN hkle, hpsbVals kN hkle,
    zPolyPowerSumSpec_eq, zPolyPowerSumSpec_eq,
    zPolyPowerSum_eq_companionTrace hmonA hPA2 kN,
    zPolyPowerSum_eq_companionTrace hmonB hPB2 kN]
  cases kN with
  | zero =>
    change qMatTrace (qMatOne _) * qMatTrace (qMatOne _) = qMatTrace (qMatOne _)
    rw [comp_id_trace, comp_id_trace, comp_id_trace]
    simp [kroneckerProd, companionMat, zPolyToQ, FmpqMat.ofFn, Rat.natCast_mul]
  | succ t =>
    rw [qMatTrace_kroneckerProd_pow_pub (by omega) (by rw [hlenA, hlenB]; omega)]
    rfl

/-! ## 5. `fmpz_poly_composed_pow_monic` Helpers -/

abbrev CompPowHeap (ctx pool arena rz monic paP psP accP pwrP curP : BitVec 64)
    (st : PoolState) (ar arF : ArenaState) (paWs psWs accWs pwrWs curWs : List (BitVec 64))
    (cap : Nat) (M : FmpzPoly) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  FlintPolyCtxPtrs ctx pool arena st arF ⋆ (array64 paP paWs ⋆ array64 psP psWs ⋆
  array64 accP accWs ⋆ array64 pwrP pwrWs ⋆ array64 curP curWs ⋆ MemDom ar.retired ⋆
  FmpzPolySlotCap rz cap ⋆ FmpzPolyAt st monic M ⋆ R)

theorem comp_pow_unpack_5allocs {ctx pool arena rz monic paP psP accP pwrP curP : BitVec 64}
    {st : PoolState} {ar : ArenaState} {d cap : Nat} {M : FmpzPoly} {R : Mem 64 → Prop}
    {d5 : BitVec 64 → Prop} {m5 : Mem 64}
    (hdGe2 : 2 ≤ d) (hd58 : d < 2 ^ 58)
    (hInv5 : CompArenaFrameInv ar
      (ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1)) |>.bump (8 * d)
        |>.bump (8 * d) |>.bump (8 * d)) d5)
    (hpaEq : paP = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top)
    (hpsEq : psP = (ar.clearRetired.bump (8 * d)).bufPtr +
      BitVec.ofNat 64 (ar.clearRetired.bump (8 * d)).top)
    (haccEq : accP = (ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1))).bufPtr +
      BitVec.ofNat 64 (ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1))).top)
    (hpwrEq : pwrP = (ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1)) |>.bump (8 * d)).bufPtr +
      BitVec.ofNat 64 (ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1)) |>.bump (8 * d)).top)
    (hcurEq : curP = (ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1)) |>.bump (8 * d)
      |>.bump (8 * d)).bufPtr + BitVec.ofNat 64 (ar.clearRetired.bump (8 * d)
      |>.bump (8 * (d + 1)) |>.bump (8 * d) |>.bump (8 * d)).top)
    (hd5 : ∀ k, d5 k ↔ inRange paP (8 * d) k ∨ inRange psP (8 * (d + 1)) k ∨
      inRange accP (8 * d) k ∨ inRange pwrP (8 * d) k ∨ inRange curP (8 * d) k)
    (hmA5 : (FlintArenaAt arena (ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1))
      |>.bump (8 * d) |>.bump (8 * d) |>.bump (8 * d)) ⋆
      (MemDom d5 ⋆ (MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
        BiPool.At pool st ⋆ FmpzPolySlotCap rz cap ⋆ FmpzPolyAt st monic M ⋆ R))) m5) :
    let arF := ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1)) |>.bump (8 * d)
      |>.bump (8 * d) |>.bump (8 * d)
    ∃ paWs0 psWs0 accWs0 pwrWs0 curWs0 : List (BitVec 64),
      paWs0.length = d ∧ psWs0.length = d + 1 ∧ accWs0.length = d ∧
      pwrWs0.length = d ∧ curWs0.length = d ∧
      CompArenaFrameInv ar arF
        (fun k => inRange paP (8 * d) k ∨ inRange psP (8 * (d + 1)) k ∨
          inRange accP (8 * d) k ∨ inRange pwrP (8 * d) k ∨ inRange curP (8 * d) k) ∧
      CompPowHeap ctx pool arena rz monic paP psP accP pwrP curP st ar arF
        paWs0 psWs0 accWs0 pwrWs0 curWs0 cap M R m5 := by
  let arF := ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1)) |>.bump (8 * d)
    |>.bump (8 * d) |>.bump (8 * d)
  have hInvF : CompArenaFrameInv ar arF
      (fun k => inRange paP (8 * d) k ∨ inRange psP (8 * (d + 1)) k ∨
        inRange accP (8 * d) k ∨ inRange pwrP (8 * d) k ∨ inRange curP (8 * d) k) := by
    obtain ⟨hwfF, hbufF, hcapF, htopF, hretF, hcovF⟩ := hInv5
    exact ⟨hwfF, hbufF, hcapF, htopF, hretF, fun k => (hd5 k).symm.trans (hcovF k)⟩
  have hm5Raw : (FlintArenaAt arena arF ⋆ region paP (8 * d) ⋆ region psP (8 * (d + 1)) ⋆
      region accP (8 * d) ⋆ region pwrP (8 * d) ⋆ region curP (8 * d) ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzPolySlotCap rz cap ⋆ FmpzPolyAt st monic M ⋆ R) m5 := by
    have hcov5 := hInv5.2.2.2.2.2
    have htopCap : arF.top ≤ arF.cap := hInvF.1.1
    have hcap58 : arF.cap < 2 ^ 58 := hInvF.1.2.1
    have hfit : arF.top - ar.top ≤ 2 ^ 64 := by omega
    rw [memDom_congr hcov5, ← region_eq_memDom hfit] at hmA5
    have hsum : arF.top - ar.top = 8 * d + (8 * (d + 1) + (8 * d + (8 * d + 8 * d))) := by
      dsimp only [arF, ArenaState.bump, ArenaState.clearRetired]; omega
    rw [hsum] at hmA5; repeat rw [region_split (by omega)] at hmA5
    have hptrs : paP = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
        psP = paP + BitVec.ofNat 64 (8 * d) ∧
        accP = psP + BitVec.ofNat 64 (8 * (d + 1)) ∧
        pwrP = accP + BitVec.ofNat 64 (8 * d) ∧
        curP = pwrP + BitVec.ofNat 64 (8 * d) := by
      refine ⟨by simpa [ArenaState.clearRetired] using hpaEq,
        by rw [hpsEq, hpaEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add],
        by rw [haccEq, hpsEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add],
        by rw [hpwrEq, haccEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add],
        by rw [hcurEq, hpwrEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add]⟩
    rw [← hptrs.1, ← hptrs.2.1, ← hptrs.2.2.1, ← hptrs.2.2.2.1, ← hptrs.2.2.2.2] at hmA5
    exact fperm% hmA5
  have h8d : 8 * d ≤ 2 ^ 64 := by omega
  have h8d1 : 8 * (d + 1) ≤ 2 ^ 64 := by omega
  obtain ⟨paWs0, hpaL, hm5a⟩ := region_to_array64_sep (n := d) h8d
    (fperm% hm5Raw : (region paP (8 * d) ⋆ _) m5)
  obtain ⟨psWs0, hpsL, hm5b⟩ := region_to_array64_sep (n := d + 1) h8d1
    (fperm% hm5a : (region psP (8 * (d + 1)) ⋆ _) m5)
  obtain ⟨accWs0, haccL, hm5c⟩ := region_to_array64_sep (n := d) h8d
    (fperm% hm5b : (region accP (8 * d) ⋆ _) m5)
  obtain ⟨pwrWs0, hpwrL, hm5d⟩ := region_to_array64_sep (n := d) h8d
    (fperm% hm5c : (region pwrP (8 * d) ⋆ _) m5)
  obtain ⟨curWs0, hcurL, hm5e⟩ := region_to_array64_sep (n := d) h8d
    (fperm% hm5d : (region curP (8 * d) ⋆ _) m5)
  have hctx5 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := arF) (fperm% hm5e : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena arF ⋆ _) m5)
  exact ⟨paWs0, psWs0, accWs0, pwrWs0, curWs0, hpaL, hpsL, haccL, hpwrL, hcurL, hInvF,
    fperm% [CompPowHeap] hctx5⟩

theorem array64_to_memDom_sep {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : n < 2 ^ 60) (hl : xs.length = n)
    (hm : (array64 a xs ⋆ R) m) : (MemDom (inRange a (8 * n)) ⋆ R) m :=
  sep_mono (fun _ ha => by
    have := region_to_memDom (by omega) (array64_to_region (by omega) ha)
    rwa [hl] at this) hm

theorem comp_pow_release {ctx pool arena paP psP accP pwrP curP : BitVec 64}
    {stE : PoolState} {ar arF : ArenaState} {d : Nat}
    {paE psE accE pwrE curE : List (BitVec 64)} {OutP : Mem 64 → Prop} {mE : Mem 64}
    (hd58 : d < 2 ^ 58)
    (hInvF : CompArenaFrameInv ar arF
      (fun k => inRange paP (8 * d) k ∨ inRange psP (8 * (d + 1)) k ∨
        inRange accP (8 * d) k ∨ inRange pwrP (8 * d) k ∨ inRange curP (8 * d) k))
    (hl1 : paE.length = d) (hl2 : psE.length = d + 1) (hl3 : accE.length = d)
    (hl4 : pwrE.length = d) (hl5 : curE.length = d)
    (hmE : (FlintPolyCtxPtrs ctx pool arena stE arF ⋆ array64 paP paE ⋆ array64 psP psE ⋆
      array64 accP accE ⋆ array64 pwrP pwrE ⋆ array64 curP curE ⋆ MemDom ar.retired ⋆ OutP) mE) :
    storeOk mE i64 (arena + 8#64) ∧
    (FlintPolyCtxAt ctx stE ar ⋆ OutP)
      (storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hd60 : d < 2 ^ 60 := Nat.lt_trans hd58 (by decide)
  have hd1_60 : d + 1 < 2 ^ 60 := Nat.lt_trans (Nat.succ_lt_succ hd58) (by decide)
  fsep_apply [flintPolyCtxPtrs_unpack,
    array64_to_memDom_sep (a := paP) hd60 hl1,
    array64_to_memDom_sep (a := psP) hd1_60 hl2,
    array64_to_memDom_sep (a := accP) hd60 hl3,
    array64_to_memDom_sep (a := pwrP) hd60 hl4,
    array64_to_memDom_sep (a := curP) hd60 hl5,
    memDom_merge (D1 := inRange pwrP (8 * d)) (D2 := inRange curP (8 * d)),
    memDom_merge (D1 := inRange accP (8 * d)),
    memDom_merge (D1 := inRange psP (8 * (d + 1))),
    memDom_merge (D1 := inRange paP (8 * d))] at hmE
  obtain ⟨hstTop, hmRel⟩ := comp_arena_release_of_inv (arenaPtr := arena) (m := mE) hInvF
    (fperm% hmE)
  exact ⟨hstTop, flintPolyCtx_repack (ctxPtr := ctx) (st := stE) (ar := ar)
    (m := storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (fperm% hmRel)⟩

theorem comp_pow_init_denotes {st : PoolState} {accWs pwrWs : List (BitVec 64)} {d : Nat}
    (hdGe2 : 2 ≤ d) (haccL : accWs.length = d) (hpwrL : pwrWs.length = d)
    (hallZ : ∀ k, k < d → accWs.getD k 0#64 = 1#64 ∧ pwrWs.getD k 0#64 = 1#64) :
    BigIntListDenotes st (accWs.set 0 3#64) (1 :: List.replicate (d - 1) 0) ∧
    BigIntListDenotes st (pwrWs.set 1 3#64) (0 :: 1 :: List.replicate (d - 2) 0) := by
  refine ⟨?_, ?_⟩
  · apply BigIntListDenotes.of_getElem (by simp [haccL]; omega)
    intro k hk1 hk2
    cases k with
    | zero => simpa using BigInt.Denotes.one st
    | succ k' =>
      simp only [List.getElem_set_ne (by omega : 0 ≠ k' + 1),
        List.getElem_cons_succ, List.getElem_replicate]
      simp only [List.length_set, haccL] at hk1
      have h1 := (hallZ (k' + 1) (by omega)).1
      rw [list_getD_lt (by omega)] at h1; rw [h1]; exact BigInt.Denotes.zero st
  · apply BigIntListDenotes.of_getElem (by simp [hpwrL]; omega)
    intro k hk1 hk2
    cases k with
    | zero =>
      simp only [List.getElem_set_ne (by decide : 1 ≠ 0), List.getElem_cons_zero]
      have h2 := (hallZ 0 (by omega)).2
      rw [list_getD_lt (by omega)] at h2; rw [h2]; exact BigInt.Denotes.zero st
    | succ k' =>
      cases k' with
      | zero => simpa using BigInt.Denotes.one st
      | succ k'' =>
        simp only [List.getElem_set_ne (by omega : 1 ≠ k'' + 2),
          List.getElem_cons_succ, List.getElem_replicate]
        simp only [List.length_set, hpwrL] at hk1
        have h2 := (hallZ (k'' + 2) (by omega)).2
        rw [list_getD_lt (by omega)] at h2; rw [h2]; exact BigInt.Denotes.zero st

theorem comp_pow_deg1_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    {ctx rz monic e pool arena cRz m0H : BitVec 64} {st : PoolState} {ar : ArenaState}
    {c0 : Int} {nRz cap : Nat} {wsRz : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (hePos : 1 ≤ e.toNat) (hnRzLe : nRz ≤ cap)
    (hwsRzLen : wsRz.length = cap) (hcapGe : 2 ≤ cap) (hltRz : cap < 2 ^ 58)
    (hdM0 : BigInt.Denotes st m0H c0)
    (hflatRz : (cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
      cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar ⋆ FmpzPolyAt st monic [c0, 1] ⋆ R)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rz : FmpzPoly, 1 ≤ e.toNat → Rz.length = 2 → zPolyLead Rz = 1 →
        (Rz.map fun c : Int => (c : Rat)) =
          charpoly (qMatPowSpec (companionMatSpec
            (([c0, 1] : FmpzPoly).map fun c : Int => (c : Rat))) e.toNat) →
        (FlintPolyCtxAt ctx st' ar ⋆ FmpzPolyAtCap st' rz Rz cap ⋆
          FmpzPolyAt st' monic [c0, 1] ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctx st' ar ⋆ FmpzPolySlotCap rz cap ⋆
          FmpzPolyAt st' monic [c0, 1] ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg" (Arg.var pool, Arg.var m0H, ())
        fun p_12 =>
        Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_13 =>
          Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_14 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                        args := (Arg.var p_14.1, Arg.imm 0, ()) } fun p_15 =>
            Expr.jnz (Arg.var p_15.1) (Expr.ret (Arg.imm 0, ()))
              (Expr.load i64 (Arg.var rz) fun ld =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.imm 0, Arg.imm 8, ()) } fun p_16 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ld, Arg.var p_16.1, ()) } fun p_17 =>
               Expr.store (t := i64) (Arg.var p_14.1) (Arg.var p_17.1)
                 (Expr.load i64 (Arg.var rz) fun ld =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.imm 1, Arg.imm 8, ()) } fun p_18 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var ld, Arg.var p_18.1, ()) } fun p_19 =>
                  Expr.store (t := i64) (Arg.imm 3) (Arg.var p_19.1)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var rz, Arg.imm 8, ()) } fun p =>
                     Expr.store (t := i64) (Arg.imm 2) (Arg.var p.1)
                       (Expr.ret (Arg.imm 1, ())))))) Blocks.nil)
            (fun Js =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                          args := (Arg.var p_13.1, Arg.imm 0, ()) } fun p =>
              Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
                  (Arg.var pool, Arg.var p_13.1, ()) fun p =>
                  Expr.jump Js.1 (Arg.var p.1, ())))) Blocks.nil)
          (fun Js =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                        args := (Arg.var p_12.1, Arg.imm 0, ()) } fun p_13 =>
            Expr.jnz (Arg.var p_13.1) (Expr.jump Js.1 (Arg.imm 0, ()))
              (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
                (Arg.var pool, Arg.var p_12.1, Arg.var e, ()) fun p =>
                Expr.jump Js.1 (Arg.var p.1, ())))) m := by
  let Deg1H (stX : PoolState) : Mem 64 → Prop :=
    BiPool.At pool stX ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
    cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
    cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆ FmpzPolyAt stX monic [c0, 1] ⋆ R
  refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, c0, _, hwf, hdM0, fperm% hflatRz, ?_⟩
  dsimp only; intro r0 st1 m1 hwf1 hExt1 hr0Res hm1
  fsep_apply [FmpzPolyAt.mono_sep hExt1] at hm1
  fjoin_vars (inv := fun reH m2 =>
    ∃ st2 : PoolState, st2.Wf ∧ st.Extends st2 ∧
      (reH = 0#64 ∨ BigInt.Denotes st2 reH (polyIntPow (-c0) e.toNat)) ∧ Deg1H st2 m2)
  · rintro ⟨st2, hwf2, hExt02, hreRes, hm2⟩
    fjoin_vars (inv := fun c0H m3 =>
      ∃ st3 : PoolState, st3.Wf ∧ st.Extends st3 ∧
        (c0H = 0#64 ∨ BigInt.Denotes st3 c0H (-(polyIntPow (-c0) e.toNat))) ∧ Deg1H st3 m3)
    · rintro ⟨st3, hwf3, hExt03, hc0Res, hm3⟩
      dsimp only [Deg1H] at hm3
      fguard => hc00 hc0Nz
      · fsteps_straight
        fsep_apply [fmpzPolySlotCap_pack (p := rz) hnRzLe hwsRzLen hltRz,
          flintPolyCtx_repack (ctxPtr := ctx) (st := st3) (ar := ar)] at hm3
        exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (fperm% hm3)
      · have hc0Den := hc0Res.resolve_left hc0Nz
        have hldCRz : loadVal m3 i64 rz = some cRz := loadVal_cell64 (fperm% hm3)
        obtain ⟨hs1, hmr1⟩ := array64_store_idx (i := 0#64) (v := c0H)
          (hwsRzLen.symm ▸ Nat.lt_of_lt_of_le (by decide : 0 < 2) hcapGe)
          (fperm% hm3 : (array64 cRz wsRz ⋆ _) m3)
        obtain ⟨hs2, hmr2⟩ := array64_store_idx (m := storeMem m3 i64 (cRz + 0#64 * 8#64) c0H)
          (i := 1#64) (v := 3#64)
          (by rw [List.length_set, hwsRzLen]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hcapGe)
          (fperm% hmr1)
        obtain ⟨hs3, hmr3⟩ := store_cell64 (a := rz + 8#64)
          (m := storeMem (storeMem m3 i64 (cRz + 0#64 * 8#64) c0H) i64 (cRz + 1#64 * 8#64) 3#64)
          2#64 (fperm% hmr2)
        have hset2 : (wsRz.set 0 c0H).set 1 3#64 = [c0H, 3#64] ++ wsRz.drop 2 := by
          cases wsRz with
          | nil => simp at hwsRzLen; omega
          | cons a0 tl =>
            cases tl with
            | nil => simp at hwsRzLen; omega
            | cons a1 tl2 => rfl
        let Rz : FmpzPoly := [-(polyIntPow (-c0) e.toNat), 1]
        have hRzNorm : zPolyIsNormal Rz := by simp [Rz, zPolyIsNormal, zPolyNormalise]
        have hmr3' : (cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 Rz.length) ⋆
            cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆
            array64 cRz ([c0H, 3#64] ++ wsRz.drop 2) ⋆
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
              FlintArenaAt arena ar ⋆ FmpzPolyAt st3 monic [c0, 1] ⋆ R))
            (storeMem (storeMem (storeMem m3 i64 (cRz + 0#64 * 8#64) c0H) i64
              (cRz + 1#64 * 8#64) 3#64) i64 (rz + 8#64) 2#64) := by
          rw [← hset2]; exact fperm% hmr3
        have hpackRz := fmpzPolyAtCap_pack (st := st3) (p := rz) (cPtr := cRz)
          (P := Rz) (hs := [c0H, 3#64]) (tail := wsRz.drop 2) (alloc := cap)
          hRzNorm rfl (by simp [hwsRzLen]; omega) hltRz
          ⟨hc0Den, BigInt.Denotes.one st3, trivial⟩ hmr3'
        have hctx3 := flintPolyCtx_repack (ctxPtr := ctx) (st := st3) (ar := ar)
          (m := storeMem (storeMem (storeMem m3 i64 (cRz + 0#64 * 8#64) c0H) i64
            (cRz + 1#64 * 8#64) 3#64) i64 (rz + 8#64) 2#64) (fperm% hpackRz)
        refine wp_load_of hldCRz ?_; fsteps_straight
        refine ⟨hs1, ?_⟩; dsimp only [Arg.val, Prod.fst]
        refine wp_load_of (loadVal_cell64 (a := rz) (fperm% hmr1)) ?_; fsteps_straight
        refine ⟨hs2, ?_⟩; dsimp only [Arg.val, Prod.fst]
        fsteps_straight; refine ⟨hs3, ?_⟩; dsimp only [Arg.val, Prod.fst]; fsteps_straight
        exact (hQ 1#64 st3 _ (Or.inr rfl) hwf3 hExt03).1 rfl Rz hePos rfl
          (by simp [Rz, zPolyLead, zPolyNormalise, polyLastD])
          (by rw [qMatPowSpec_eq, companionMatSpec_eq]; exact evalMatPoly_deg1_pow) (fperm% hctx3)
    · fguard => hre0 hreNz
      · fsteps_straight; exact hJ 0#64 m2 ⟨st2, hwf2, hExt02, Or.inl rfl, hm2⟩
      · have hreDen := hreRes.resolve_left hreNz
        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, polyIntPow (-c0) e.toNat, _, hwf2, hreDen, fperm% [Deg1H] hm2, ?_⟩
        dsimp only; intro c0H st3 m3 hwf3 hExt23 hc0Res hm3
        fsep_apply [FmpzPolyAt.mono_sep hExt23] at hm3
        fsteps_straight
        exact hJ c0H m3 ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt23, hc0Res,
          fperm% [Deg1H] hm3⟩
  · fguard => hr00 hr0Nz
    · fsteps_straight; exact hJ 0#64 m1 ⟨st1, hwf1, hExt1, Or.inl rfl, fperm% [Deg1H] hm1⟩
    · have hr0Den := hr0Res.resolve_left hr0Nz
      refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, -c0, _, hwf1, hr0Den, fperm% hm1, ?_⟩
      dsimp only; intro reH st2 m2 hwf2 hExt12 hreRes hm2
      fsep_apply [FmpzPolyAt.mono_sep hExt12] at hm2
      fsteps_straight
      exact hJ reH m2 ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt12, hreRes,
        fperm% [Deg1H] hm2⟩

theorem comp_pow_binpow_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hMulModA : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicInplaceASpec)
    (hMulModSq : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicSqSpec)
    {ctx pool arena rz monic e paP psP accP pwrP curP : BitVec 64}
    {st st1 : PoolState} {ar arF : ArenaState} {d cap : Nat}
    {paWs1 psWs0 accWs0 pwrWs0 curWs0 : List (BitVec 64)} {accZ0 pwrZ0 M : FmpzPoly}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    {eAfter : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hmonM : zPolyIsMonic M) (hM2 : 2 ≤ M.length) (hd : d = M.length - 1)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (harFWf : arF.Wf)
    (haccL0 : accWs0.length = d) (hpwrL0 : pwrWs0.length = d)
    (haccZL0 : accZ0.length = d) (hpwrZL0 : pwrZ0.length = d)
    (haccDen0 : BigIntListDenotes st1 accWs0 accZ0)
    (hpwrDen0 : BigIntListDenotes st1 pwrWs0 pwrZ0)
    (hEvAcc0 : ∀ i j, i < d → j < d →
      (evalMatPoly (companionMat (zPolyToQ M)) accZ0 d).get i j =
        (qMatPow (companionMat (zPolyToQ M)) 0).get i j)
    (hEvPwr0 : ∀ i j, i < d → j < d →
      (evalMatPoly (companionMat (zPolyToQ M)) pwrZ0 d).get i j =
        (qMatPow (companionMat (zPolyToQ M)) 1).get i j)
    (hm0 : CompPowHeap ctx pool arena rz monic paP psP accP pwrP curP st1 ar arF
      paWs1 psWs0 accWs0 pwrWs0 curWs0 cap M R m0)
    (hAfter : ∀ (okL curE : BitVec 64) (stL : PoolState) (accL pwrL : List (BitVec 64))
      (accZ : FmpzPoly) (mL : Mem 64),
      stL.Wf → st.Extends stL → st1.Extends stL →
      (okL = 0#64 ∨ okL = 1#64) → (curE = 0#64 ∨ okL = 0#64) →
      accL.length = d → pwrL.length = d →
      (okL = 1#64 → accZ.length = d ∧ BigIntListDenotes stL accL accZ ∧
        ∀ i j, i < d → j < d →
          (evalMatPoly (companionMat (zPolyToQ M)) accZ d).get i j =
            (qMatPow (companionMat (zPolyToQ M)) e.toNat).get i j) →
      CompPowHeap ctx pool arena rz monic paP psP accP pwrP curP stL ar arF
        paWs1 psWs0 accL pwrL curWs0 cap M R mL →
      wp Γ Q X (eAfter (okL, curE, ())) mL) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]]) (fun Js_2 => Blocks.cons (fun p_36 =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eAfter p_36) Blocks.nil)
          fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                      args := (Arg.var p_36.2.1, Arg.imm 0, ()) } fun p_37 =>
          Expr.jnz (Arg.var p_37.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                         args := (Arg.var p_36.1, Arg.imm 0, ()) } fun p_38 =>
             Expr.jnz (Arg.var p_38.1)
               (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_39 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                              args := (Arg.var p_36.2.1, Arg.imm 1, ()) } fun p_40 =>
                  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                    Expr.jump Js_2.1 (Arg.var p.1, Arg.var p_40.1, ())) Blocks.nil)
                    fun Js =>
                    Expr.let_ { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                                args := (Arg.var p_40.1, Arg.imm 0, ()) } fun p_41 =>
                    Expr.jnz (Arg.var p_41.1)
                      (Expr.let_ { sig := [i64, i64],
                                   code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                                   args := (Arg.var p_39.1, Arg.imm 0, ()) } fun p_42 =>
                       Expr.jnz (Arg.var p_42.1)
                         (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                           "fmpz_poly_mulmod_monic"
                           (Arg.var ctx, Arg.var pwrP, Arg.var pwrP, Arg.var pwrP,
                            Arg.var monic, ()) fun p =>
                          Expr.let_ { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                      args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                          Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                            (Expr.jump Js.1 (Arg.var p_39.1, ())))
                         (Expr.jump Js.1 (Arg.var p_39.1, ())))
                      (Expr.jump Js.1 (Arg.var p_39.1, ()))) Blocks.nil)
                  fun Js =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                              args := (Arg.var p_36.2.1, Arg.imm 1, ()) } fun p_39 =>
                  Expr.let_ { sig := [i64, i64],
                              code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                              args := (Arg.var p_39.1, Arg.imm 0, ()) } fun p_40 =>
                  Expr.jnz (Arg.var p_40.1)
                    (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                      "fmpz_poly_mulmod_monic"
                      (Arg.var ctx, Arg.var accP, Arg.var accP, Arg.var pwrP,
                       Arg.var monic, ()) fun p =>
                     Expr.let_ { sig := [i64, i64],
                                 code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                 args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                     Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                       (Expr.jump Js.1 (Arg.var p_36.1, ())))
                    (Expr.jump Js.1 (Arg.var p_36.1, ())))
               (Expr.jump Js.1 ()))
            (Expr.jump Js.1 ())) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.imm 1, Arg.var e, ()))) m0 := by
  let CM := companionMat (zPolyToQ M)
  have hCMrows : CM.rows = d := by
    dsimp [CM, companionMat, zPolyToQ, FmpqMat.ofFn]; rw [List.length_map]; omega
  have hCMsq : CM.rows = CM.cols := rfl
  fwhile_vars (μ := fun _ ce => ce.toNat)
    (inv := fun okL curE mL =>
      ∃ (stL : PoolState) (accL pwrL : List (BitVec 64)) (accZ pwrZ : FmpzPoly) (eAcc ePwr : Nat),
        stL.Wf ∧ st.Extends stL ∧ st1.Extends stL ∧ (okL = 0#64 ∨ okL = 1#64) ∧
        accL.length = d ∧ pwrL.length = d ∧
        (okL = 1#64 → accZ.length = d ∧ pwrZ.length = d ∧
          BigIntListDenotes stL accL accZ ∧ BigIntListDenotes stL pwrL pwrZ ∧
          eAcc + ePwr * curE.toNat = e.toNat ∧
          (∀ i j, i < d → j < d → (evalMatPoly CM accZ d).get i j = (qMatPow CM eAcc).get i j) ∧
          (curE ≠ 0#64 → ∀ i j, i < d → j < d →
            (evalMatPoly CM pwrZ d).get i j = (qMatPow CM ePwr).get i j)) ∧
        CompPowHeap ctx pool arena rz monic paP psP accP pwrP curP stL ar arF
          paWs1 psWs0 accL pwrL curWs0 cap M R mL)
  · rintro ⟨stL, accL, pwrL, accZ, pwrZ, eAcc, ePwr, hwfL, hExt0L, hExt1L,
      hokL01, haccLL, hpwrLL, hinvOkL, hmL⟩
    refine wp_join_state0 (α := Unit)
      (Inv := fun _ m' => m' = mL ∧ (curE = 0#64 ∨ okL = 0#64)) ?_ ?_
    · rintro _ _ m' ⟨hm', hExit⟩; subst m'
      refine hAfter okL curE stL accL pwrL accZ mL hwfL hExt0L hExt1L hokL01 hExit
        haccLL hpwrLL (fun h1 => ?_) hmL
      have hce0 : curE.toNat = 0 := by
        rcases hExit with rfl | h0
        · rfl
        · exact absurd (h1.symm.trans h0) (by decide)
      obtain ⟨haccZL, _, hdAccL, _, heSum, hEvAcc, _⟩ := hinvOkL h1
      rw [hce0, Nat.mul_zero, Nat.add_zero] at heSum; rw [heSum] at hEvAcc
      exact ⟨haccZL, hdAccL, hEvAcc⟩
    · intro J0 hJ0
      fguard => hceNz hce0
      · fguard => hokL1Nz hokL0
        · have hokL1 : okL = 1#64 := hokL01.resolve_left hokL1Nz
          obtain ⟨haccZL, hpwrZL, hdAccL, hdPwrL, heSum, hEvAcc, hEvPwr0⟩ := hinvOkL hokL1
          have hEvPwr := hEvPwr0 hceNz
          have hcePos : 0 < curE.toNat := bv64_ne_zero_toNat_pos hceNz
          have hbit : (curE &&& 1#64).toNat = curE.toNat % 2 := by
            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
          have hshr : (curE >>> 1).toNat = curE.toNat / 2 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          fjoin_vars (inv := fun ok2 m2 =>
            ∃ (st2 : PoolState) (acc2 : List (BitVec 64)) (accZ2 : FmpzPoly) (eAcc2 : Nat),
              st2.Wf ∧ st.Extends st2 ∧ st1.Extends st2 ∧ stL.Extends st2 ∧
              (ok2 = 0#64 ∨ ok2 = 1#64) ∧ acc2.length = d ∧
              (ok2 = 1#64 → accZ2.length = d ∧ BigIntListDenotes st2 acc2 accZ2 ∧
                eAcc2 + (2 * ePwr) * (curE.toNat / 2) = e.toNat ∧
                (∀ i j, i < d → j < d →
                  (evalMatPoly CM accZ2 d).get i j = (qMatPow CM eAcc2).get i j)) ∧
              CompPowHeap ctx pool arena rz monic paP psP accP pwrP curP st2 ar arF
                paWs1 psWs0 acc2 pwrL curWs0 cap M R m2)
          · rintro ⟨st2, acc2, accZ2, eAcc2, hwf2, hExt02, hExt12, hExtL2,
              hok201, hacc2L, hinv2, hm2⟩
            fsteps_straight
            fjoin_vars (inv := fun ok3 m3 =>
              ∃ (st3 : PoolState) (pwr3 : List (BitVec 64)) (pwrZ3 : FmpzPoly),
                st3.Wf ∧ st.Extends st3 ∧ st1.Extends st3 ∧ st2.Extends st3 ∧
                (ok3 = 0#64 ∨ ok3 = 1#64) ∧ pwr3.length = d ∧
                (ok3 = 1#64 → accZ2.length = d ∧ pwrZ3.length = d ∧
                  BigIntListDenotes st3 acc2 accZ2 ∧ BigIntListDenotes st3 pwr3 pwrZ3 ∧
                  eAcc2 + (2 * ePwr) * (curE >>> 1).toNat = e.toNat ∧
                  (∀ i j, i < d → j < d →
                    (evalMatPoly CM accZ2 d).get i j = (qMatPow CM eAcc2).get i j) ∧
                  ((curE >>> 1) ≠ 0#64 → ∀ i j, i < d → j < d →
                    (evalMatPoly CM pwrZ3 d).get i j = (qMatPow CM (2 * ePwr)).get i j)) ∧
                CompPowHeap ctx pool arena rz monic paP psP accP pwrP curP st3 ar arF
                  paWs1 psWs0 acc2 pwr3 curWs0 cap M R m3)
            · rintro ⟨st3, pwr3, pwrZ3, hwf3, hExt03, hExt13, _, hok301, hpwr3L, hinv3, hm3⟩
              fsteps_straight
              exact hBack ok3 (curE >>> 1) m3
                (by rw [hshr]; exact Nat.div_lt_self hcePos (by decide))
                ⟨st3, acc2, pwr3, accZ2, pwrZ3, eAcc2, 2 * ePwr, hwf3, hExt03, hExt13,
                 hok301, hacc2L, hpwr3L, hinv3, hm3⟩
            · fguard => hshrNz hshr0
              · fguard => hok2Nz hok20
                · have hok21 : ok2 = 1#64 := hok201.resolve_left hok2Nz
                  obtain ⟨haccZ2L, hdAcc2, heSum2, hEvAcc2⟩ := hinv2 hok21
                  refine wp_call_spec hMulModSq ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, arena, st2, arF, M, pwrZ, pwrL, _, rfl, rfl, hwf2, harFWf,
                    hM2, hmonM.2.2, by rw [← hd]; exact hpwrLL, by rw [← hd]; exact hpwrZL,
                    BigIntListDenotes.mono hExtL2 hdPwrL, fperm% [CompPowHeap] hm2, ?_⟩
                  dsimp only; intro rcSq st3 pwr3 m3 hrcSq hwf3 hExt23 hpwr3L
                  have hExt03 := PoolState.Extends.trans hExt02 hExt23
                  have hExt13 := PoolState.Extends.trans hExt12 hExt23
                  rw [← hd] at hpwr3L
                  constructor
                  · intro _ pwrZ3 Qp hpwrZ3L hdPwr3 hmul3 hm3
                    rw [← hd] at hpwrZ3L
                    fguard_ok (fun h => absurd h (by decide)); fsteps_straight
                    refine hJ ok2 m3 ⟨st3, pwr3, pwrZ3, hwf3, hExt03, hExt13, hExt23, hok201,
                      hpwr3L, fun _ => ⟨haccZ2L, hpwrZ3L, BigIntListDenotes.mono hExt23 hdAcc2,
                        hdPwr3, by rw [hshr]; exact heSum2, hEvAcc2, fun _ i j hi hj => ?_⟩,
                      fperm% [CompPowHeap] hm3⟩
                    rw [Nat.two_mul]
                    exact comp_pow_mul_ev hmonM hM2 hd hCMrows hCMsq hpwrZL hpwrZL hpwrZ3L hmul3
                      hEvPwr hEvPwr i j hi hj
                  · intro _ hm3
                    fguard_split _, _ =>
                      exact hJ 0#64 m3 ⟨st3, pwr3, pwrZ, hwf3, hExt03, hExt13, hExt23, Or.inl rfl,
                        hpwr3L, fun h => absurd h (by decide), fperm% [CompPowHeap] hm3⟩
                · fsteps_straight
                  exact hJ ok2 m2 ⟨st2, pwrL, pwrZ, hwf2, hExt02, hExt12,
                    PoolState.Extends.refl st2, hok201, hpwrLL,
                    fun h => absurd (hok20.symm.trans h) (by decide), hm2⟩
              · fsteps_straight
                refine hJ ok2 m2 ⟨st2, pwrL, pwrZ, hwf2, hExt02, hExt12,
                  PoolState.Extends.refl st2, hok201, hpwrLL, fun hok21 => ?_, hm2⟩
                obtain ⟨haccZ2L, hdAcc2, heSum2, hEvAcc2⟩ := hinv2 hok21
                exact ⟨haccZ2L, hpwrZL, hdAcc2, BigIntListDenotes.mono hExtL2 hdPwrL,
                  by rw [hshr]; exact heSum2, hEvAcc2, fun hne => absurd hshr0 hne⟩
          · fguard => hodd heven
            · have hmod1 : curE.toNat % 2 = 1 := by
                have : curE.toNat % 2 ≠ 0 := fun h0 =>
                  hodd (BitVec.eq_of_toNat_eq (by rw [hbit]; exact h0))
                omega
              refine wp_call_spec hMulModA ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, stL, arF, M, accZ, pwrZ, accL, pwrL, _, rfl, hwfL, harFWf,
                hM2, hmonM.2.2, by rw [← hd]; exact haccLL, by rw [← hd]; exact hpwrLL,
                by rw [← hd]; exact haccZL, by rw [← hd]; exact hpwrZL, hdAccL, hdPwrL,
                fperm% [CompPowHeap] hmL, ?_⟩
              dsimp only; intro rcA st2 acc2 m2 hrcA hwf2 hExtL2 hacc2L
              have hExt02 := PoolState.Extends.trans hExt0L hExtL2
              have hExt12 := PoolState.Extends.trans hExt1L hExtL2
              rw [← hd] at hacc2L
              constructor
              · intro _ accZ2 Qp haccZ2L hdAcc2 hmul2 hm2
                rw [← hd] at haccZ2L
                fguard_ok (fun h => absurd h (by decide)); fsteps_straight
                refine hJ okL m2 ⟨st2, acc2, accZ2, eAcc + ePwr, hwf2, hExt02, hExt12, hExtL2,
                  hokL01, hacc2L, fun _ => ⟨haccZ2L, hdAcc2, by
                    have hdiv := Nat.div_add_mod curE.toNat 2
                    rw [hmod1] at hdiv
                    rw [← hdiv, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm ePwr 2]
                      at heSum
                    omega,
                    comp_pow_mul_ev hmonM hM2 hd hCMrows hCMsq haccZL hpwrZL haccZ2L hmul2
                      hEvAcc hEvPwr⟩,
                  fperm% [CompPowHeap] hm2⟩
              · intro _ hm2
                fguard_split _, _ =>
                  exact hJ 0#64 m2 ⟨st2, acc2, accZ, eAcc + ePwr, hwf2, hExt02, hExt12, hExtL2,
                    Or.inl rfl, hacc2L, fun h => absurd h (by decide), fperm% [CompPowHeap] hm2⟩
            · fsteps_straight
              have hmod0 : curE.toNat % 2 = 0 := by
                have := congrArg BitVec.toNat heven; simpa [hbit] using this
              refine hJ okL mL ⟨stL, accL, accZ, eAcc, hwfL, hExt0L, hExt1L,
                PoolState.Extends.refl stL, hokL01, haccLL, fun _ => ⟨haccZL, hdAccL, by
                  have hdiv := Nat.div_add_mod curE.toNat 2
                  rw [hmod0, Nat.add_zero] at hdiv
                  rw [← hdiv, ← Nat.mul_assoc, Nat.mul_comm ePwr 2] at heSum; exact heSum,
                  hEvAcc⟩, hmL⟩
        · fsteps_straight; exact hJ0 () mL ⟨rfl, Or.inr hokL0⟩
      · fsteps_straight; exact hJ0 () mL ⟨rfl, Or.inl hce0⟩
  · fsteps_straight
    exact hJ 1#64 e m0 ⟨st1, accWs0, pwrWs0, accZ0, pwrZ0, 0, 1, hwf1, hExt1,
      PoolState.Extends.refl st1, Or.inr rfl, haccL0, hpwrL0,
      fun _ => ⟨haccZL0, hpwrZL0, haccDen0, hpwrDen0, by simp, hEvAcc0, fun _ => hEvPwr0⟩, hm0⟩


end

end LeanQbe.T.Examples.Flint.Proofs
