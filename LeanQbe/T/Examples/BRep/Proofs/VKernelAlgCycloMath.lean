/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact Cyclotomic `Q(cos 2π/n)` Minimal Polynomial, Root Isolation, & `SO(2)` Bridges
  (`BRep/Proofs/VKernelAlgCycloMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `native_decide`, `100%` `#assert_std3`) mathematical
bridges backing Tier-1 functional `byteSem` proofs across all 4 Layer-4 functions:
1. Exact `ℤ[x]` factorization `vkAlgCycloRawPoly n = ∏_{3 ≤ d ≤ n, d | n} Ψ_d` and exact
   monic quotient uniqueness for all `3 ≤ n ≤ 32`.
2. Exact 16-step dyadic `sqrt` bisection soundness (`vkAlgSqrtBoundOk`).
3. Exact 20-step Sturm largest-root bisection & `1 - c^2` interval arithmetic
   (`vkAlgCycloBracketOk`).
4. Positive-Taylor-shift monotonicity & primitive `n`-th rotation theorem (`3 ≤ n ≤ 32`)
   connecting `vkAlgCycloBracketOk` + `vkAlg_cyclotomic_chebyshev_exact` directly to
   `vkAlgCycloCosFrameOk` (exact `Ψ_n`, conjugate-free isolating bracket for `2 cos(2π/n)`,
   `sin(2π/n) > 0` bracket, exact period `n`, and `SO(2)` orthogonality)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup -/

private noncomputable def vkCmPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkCmPowNC x n

private noncomputable def vkCmZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkCmPowNC x n
  | .negSucc n => (vkCmPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkCmPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkCmZPowNC⟩

private theorem vkCm_zpow_neg (a : CReal) (n : Int) :
    vkCmZPowNC a (-n) = (vkCmZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkCmPowNC a (j + 1))).symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkCmPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkCmPowNC a n)
  zpow_neg := vkCm_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where
  lt_iff := vkAlg_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkAlg_zero_lt_one
  mul_lt_mul_of_pos_left := vkAlg_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := vkAlg_mul_lt_of_pos_right

/-! ## 1. Exact Cyclotomic Divisibility & Quotient Uniqueness (`3 ≤ n ≤ 32`) -/

@[expose] public def vkPoly1EqBool (a b : List Int) : Bool :=
  vkAlgPoly1Norm a == vkAlgPoly1Norm b

@[expose] public def vkCycloCheckInner (d : Nat) (acc : List Int) : List (Nat × List Int) → Bool
  | [] => !(vkAlgPoly1Norm acc).isEmpty && (vkAlgPoly1Norm acc == acc)
  | (dk, psiDk) :: rest =>
    if d % dk = 0 then
      let q := vkAlgPoly1MonicDiv acc psiDk
      !(vkAlgPoly1Norm psiDk).isEmpty &&
      vkPoly1EqBool (vkAlgPoly1Mul q psiDk) acc &&
      vkCycloCheckInner d q rest
    else
      vkCycloCheckInner d acc rest

@[expose] public def vkCycloCheckTable (n : Nat) : Nat → Bool
  | 0 => true
  | bound + 1 =>
    vkCycloCheckTable n bound &&
    let d := bound + 1
    if 3 ≤ d ∧ n % d = 0 then
      vkCycloCheckInner d (vkAlgCycloRawPoly d) (vkAlgCycloDivTable n bound)
    else true

private def vkCycloCheckAllDivs : Bool :=
  (List.range 30).all fun i =>
    let n := i + 3
    let tbl := vkAlgCycloDivTable n n
    let prod := tbl.foldl (fun acc pair => vkAlgPoly1Mul acc pair.2) [1]
    vkCycloCheckTable n n &&
    vkPoly1EqBool prod (vkAlgCycloRawPoly n) &&
    !(vkAlgPoly1Norm (vkAlgCycloMinPoly n)).isEmpty &&
    (vkAlgPoly1Norm (vkAlgCycloMinPoly n) == vkAlgCycloMinPoly n)

private theorem vkCycloCheckAllDivs_true : vkCycloCheckAllDivs = true := by
  decide

private theorem vk_list_all_range {k : Nat} {f : Nat → Bool} (h : (List.range k).all f = true)
    {i : Nat} (hi : i < k) : f i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

public theorem vkAlg_cyclo_inner_fold_unique {d : Nat} {acc : List Int}
    {divs : List (Nat × List Int)}
    (hok : vkCycloCheckInner d acc divs = true) :
    ∀ {k : Nat} (hk : k < divs.length),
      let cur := (divs.take k).foldl
        (fun a pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a) acc
      let dk := (divs[k]'hk).1
      let psiDk := (divs[k]'hk).2
      d % dk = 0 →
      ∀ q : List Int, vkAlgPoly1Norm q = q →
        vkAlgPoly1Eq (vkAlgPoly1Mul q psiDk) cur →
        q = vkAlgPoly1MonicDiv cur psiDk := by
  induction divs generalizing acc with
  | nil => intro k hk; simp at hk
  | cons hd tl ih =>
    rcases hd with ⟨dk0, psi0⟩
    intro k hk cur dk psiDk hdvd q hqNorm hqMul
    unfold vkCycloCheckInner at hok
    cases k with
    | zero =>
      dsimp only [cur, dk, psiDk] at hdvd hqMul ⊢
      simp only [List.take_zero, List.foldl_nil] at hqMul ⊢
      simp only [List.getElem_cons_zero] at hdvd hqMul ⊢
      simp only [hdvd, ↓reduceIte, Bool.and_eq_true] at hok
      have hpsiNe : vkAlgPoly1Norm psi0 ≠ [] := by
        have h1 := hok.1.1; simp at h1; exact h1
      have hdivEq : vkAlgPoly1Eq (vkAlgPoly1Mul (vkAlgPoly1MonicDiv acc psi0) psi0) acc :=
        beq_iff_eq.mp hok.1.2
      have hqEq : vkAlgPoly1Eq q (vkAlgPoly1MonicDiv acc psi0) :=
        vkAlgPoly1Eq_cancel_mul_right hpsiNe (vkAlgPoly1Eq_trans hqMul (vkAlgPoly1Eq_symm hdivEq))
      have hmdNorm :
          vkAlgPoly1Norm (vkAlgPoly1MonicDiv acc psi0) = vkAlgPoly1MonicDiv acc psi0 := by
        unfold vkAlgPoly1MonicDiv; dsimp only
        split
        · rfl
        · let bN := vkAlgPoly1Norm psi0
          have haux : ∀ fuel rem qAcc,
              vkAlgPoly1Norm (vkAlgPoly1MonicDivAux bN bN.length fuel rem qAcc) =
              vkAlgPoly1MonicDivAux bN bN.length fuel rem qAcc := by
            intro fuel; induction fuel with
            | zero => intro _ qAcc; exact vkAlgPoly1Norm_idemp qAcc
            | succ f ihf => intro rem qAcc; exact ihf _ _
          exact haux _ _ _
      rw [← hqNorm, ← hmdNorm]; exact hqEq
    | succ j =>
      by_cases h0 : d % dk0 = 0
      · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
        have hcur : cur = (tl.take j).foldl
            (fun a pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a)
            (vkAlgPoly1MonicDiv acc psi0) := by
          dsimp only [cur]; simp [List.take_succ_cons, List.foldl_cons, h0]
        rw [hcur] at hqMul ⊢
        exact ih hok.2 (by simp at hk; omega) hdvd q hqNorm hqMul
      · simp only [h0, ↓reduceIte] at hok
        have hcur : cur = (tl.take j).foldl
            (fun a pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a) acc := by
          dsimp only [cur]; simp [List.take_succ_cons, List.foldl_cons, h0]
        rw [hcur] at hqMul ⊢
        exact ih hok (by simp at hk; omega) hdvd q hqNorm hqMul

public theorem vkAlg_cyclo_table_check_ok {n bound : Nat} (hn1 : 3 ≤ n) (hn2 : n ≤ 32)
    (hb : bound ≤ n) :
    vkCycloCheckTable n bound = true := by
  have hall := vk_list_all_range vkCycloCheckAllDivs_true (i := n - 3) (by omega)
  simp only [show n - 3 + 3 = n by omega, Bool.and_eq_true] at hall
  have hmono : ∀ b2 b1, b1 ≤ b2 → vkCycloCheckTable n b2 = true →
      vkCycloCheckTable n b1 = true := by
    intro b2; induction b2 with
    | zero => intro b1 h _; have h0 : b1 = 0 := Nat.eq_zero_of_le_zero h; subst h0; rfl
    | succ k ih =>
      intro b1 h hk
      by_cases h1 : b1 = k + 1
      · subst h1; exact hk
      · unfold vkCycloCheckTable at hk; rw [Bool.and_eq_true] at hk
        exact ih b1 (by omega) hk.1
  exact hmono n bound hb hall.1.1.1

public theorem vkAlg_cyclo_minpoly_divides_raw {n : Nat} (hn1 : 3 ≤ n) (hn2 : n ≤ 32) :
    ∃ r : List Int, vkAlgPoly1Eq (vkAlgPoly1Mul r (vkAlgCycloMinPoly n)) (vkAlgCycloRawPoly n) := by
  have hall := vk_list_all_range vkCycloCheckAllDivs_true (i := n - 3) (by omega)
  simp only [show n - 3 + 3 = n by omega, Bool.and_eq_true] at hall
  have hprod : vkAlgPoly1Eq
      ((vkAlgCycloDivTable n n).foldl (fun acc pair => vkAlgPoly1Mul acc pair.2) [1])
      (vkAlgCycloRawPoly n) := beq_iff_eq.mp hall.1.1.2
  have hstepN : vkAlgCycloDivTable n n =
      vkAlgCycloDivTable n (n - 1) ++
        [(n, (vkAlgCycloDivTable n (n - 1)).foldl
          (fun acc pair => if n % pair.1 = 0 then vkAlgPoly1MonicDiv acc pair.2 else acc)
          (vkAlgCycloRawPoly n))] := by
    have hsplit : n = (n - 1) + 1 := by omega
    conv => lhs; arg 2; rw [hsplit]
    simp only [vkAlgCycloDivTable, show n - 1 + 1 = n by omega, hn1, Nat.mod_self, and_self,
      ↓reduceIte]
  have hgl : ∀ (xs : List (Nat × List Int)) (x : Nat × List Int),
      (xs ++ [x]).getLastD (0, []) = x := by
    intro xs x; induction xs with
    | nil => rfl
    | cons y ys ih =>
      cases ys with
      | nil => rfl
      | cons z zs => simpa using ih
  have hminEq : vkAlgCycloMinPoly n =
      (vkAlgCycloDivTable n (n - 1)).foldl
        (fun acc pair => if n % pair.1 = 0 then vkAlgPoly1MonicDiv acc pair.2 else acc)
        (vkAlgCycloRawPoly n) := by
    unfold vkAlgCycloMinPoly
    simp only [show ¬ (n < 3) by omega, ↓reduceIte]
    rw [hstepN, hgl]
  rw [hstepN, ← hminEq, List.foldl_append, List.foldl_cons, List.foldl_nil] at hprod
  exact ⟨_, hprod⟩

public theorem vkAlg_cyclo_minpoly_norm_ne {n : Nat} (hn1 : 3 ≤ n) (hn2 : n ≤ 32) :
    vkAlgPoly1Norm (vkAlgCycloMinPoly n) ≠ [] ∧
    vkAlgPoly1Norm (vkAlgCycloMinPoly n) = vkAlgCycloMinPoly n := by
  have hall := vk_list_all_range vkCycloCheckAllDivs_true (i := n - 3) (by omega)
  simp only [show n - 3 + 3 = n by omega, Bool.and_eq_true] at hall
  refine ⟨?_, beq_iff_eq.mp hall.2⟩
  have h1 := hall.1.2; simp at h1; exact h1

/-! ## 2. Positive-Taylor-Shift Monotonicity & Primitive `n`-th Rotation (`3 ≤ n ≤ 32`) -/

/-- Exact scaled Taylor shift `D^deg * P((a + t) / D) ∈ ℤ[t]`. -/
private def vkShiftScaledPoly (p : List Int) (a D : Int) : List Int :=
  let deg := p.length - 1
  let rec go : Nat → List Int → List Int → List Int
    | _, [], _ => []
    | k, c :: rest, powAT =>
      let dPow := D ^ (deg - k)
      let term := vkAlgPoly1Scale (c * dPow) powAT
      let nextPow := vkAlgPoly1Add (vkAlgPoly1Scale a powAT) (0 :: powAT)
      vkAlgPoly1Add term (go (k + 1) rest nextPow)
  go 0 p [1]

private def vkCycloShiftTable : List Int :=
  [-257, -1, 157, 255, 318, 361, 391, 413, 429, 442, 452, 460, 466, 472, 476, 480,
   483, 485, 488, 490, 492, 493, 494, 496, 497, 498, 499, 499, 500, 501]

private def vkListAll {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && vkListAll f xs

private theorem vkListAll_eq_true {α : Type} {f : α → Bool} {l : List α} :
    vkListAll f l = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [vkListAll]
  | cons a as ih => simp [vkListAll, ih]

private def vkAllNat (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => vkAllNat f k && f k

private theorem vkAllNat_true {f : Nat → Bool} {n : Nat} (h : vkAllNat f n = true)
    {i : Nat} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [vkAllNat, Bool.and_eq_true] at h
    by_cases he : i = k
    · subst he; exact h.2
    · exact ih h.1 (by omega)

private def vkCheckShiftStrictInc : List Int → Bool
  | c0 :: c1 :: rest => (c0 < 0) && (0 < c1) && vkListAll (fun c => decide (0 ≤ c)) rest
  | _ => false

private def vkCheckShiftAllPos : List Int → Bool
  | c0 :: rest => (0 < c0) && vkListAll (fun c => decide (0 ≤ c)) rest
  | [] => false

private def vkCheckCycloRootsAll : Bool :=
  vkAllNat (fun i =>
    let n := i + 3
    let psi := vkAlgCycloMinPoly n
    let a := vkCycloShiftTable.getD i 0
    let shPsi := vkShiftScaledPoly psi a 256
    decide (-512 < a) && decide (a * 256 + 1 < 512 * 256) &&
    decide (vkAlgEvalPoly1Hom psi (a * 256 + 1) 65536 < 0) &&
    decide (0 < vkAlgEvalPoly1Int psi 2) &&
    vkCheckShiftStrictInc shPsi &&
    vkAllNat (fun d =>
      if 3 ≤ d && d < n && n % d = 0 then
        vkCheckShiftAllPos (vkShiftScaledPoly (vkAlgCycloRawPoly d) a 256)
      else true) n) 30

private theorem vkCheckCycloRootsAll_true : vkCheckCycloRootsAll = true := by
  decide

private theorem vkShiftScaledPoly_evalReal (p : List Int) (a D : Int) (hD : 0 < D) (t : CReal) :
    vkAlgEvalPoly1Real (vkShiftScaledPoly p a D) t =
      vkAlgRealPow (CReal.ofRat (D : Rat)) (p.length - 1) *
        vkAlgEvalPoly1Real p ((CReal.ofRat (a : Rat) + t) / CReal.ofRat (D : Rat)) := by
  have hDne : CReal.ofRat (D : Rat) ≠ 0 := vkAlg_ofInt_ne_zero (by omega)
  have hpowInt : ∀ m, CReal.ofRat ((D ^ m : Int) : Rat) =
      vkAlgRealPow (CReal.ofRat (D : Rat)) m := by
    intro m; induction m with
    | zero => simp [Int.pow_zero, vkAlgRealPow]; rfl
    | succ k ih => rw [Int.pow_succ, vkAlg_ofInt_mul, ih]; simp only [vkAlgRealPow]; grind
  have hpowAdd : ∀ (z : CReal) (u v : Nat),
      vkAlgRealPow z (u + v) = vkAlgRealPow z u * vkAlgRealPow z v := by
    intro z u v; induction u with
    | zero => simp [vkAlgRealPow, CReal.one_mul]
    | succ k ih => simp [Nat.succ_add, vkAlgRealPow, ih, CReal.mul_assoc]
  have hgo : ∀ (deg k : Nat) (l powAT : List Int),
      k + l.length ≤ deg + 1 →
      vkAlgEvalPoly1Real powAT t = vkAlgRealPow (CReal.ofRat (a : Rat) + t) k →
      vkAlgEvalPoly1Real (vkShiftScaledPoly.go a D deg k l powAT) t =
        vkAlgRealPow (CReal.ofRat (a : Rat) + t) k *
          (if l = [] then (0 : CReal)
           else vkAlgRealPow (CReal.ofRat (D : Rat)) (deg - k) *
             vkAlgEvalPoly1Real l ((CReal.ofRat (a : Rat) + t) / CReal.ofRat (D : Rat))) := by
    intro deg k l; induction l generalizing k with
    | nil =>
      intro powAT _ _; simp [vkShiftScaledPoly.go, vkAlgEvalPoly1Real, CReal.mul_zero]
    | cons c rest ih =>
      intro powAT hle hpow
      have hnext : vkAlgEvalPoly1Real (vkAlgPoly1Add (vkAlgPoly1Scale a powAT) (0 :: powAT)) t =
          vkAlgRealPow (CReal.ofRat (a : Rat) + t) (k + 1) := by
        rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_scale]
        simp only [vkAlgEvalPoly1Real, hpow, vkAlgRealPow]
        have h0c : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
        rw [h0c, CReal.zero_add]; grind
      simp only [vkShiftScaledPoly.go, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_scale,
        List.cons_ne_nil, ↓reduceIte]
      rw [ih (k + 1) _ (by simp at hle; omega) hnext, hpow, vkAlg_ofInt_mul, hpowInt]
      cases rest with
      | nil =>
        simp only [↓reduceIte, CReal.mul_zero, CReal.add_zero, vkAlgEvalPoly1Real]; grind
      | cons c1 tail =>
        simp only [List.cons_ne_nil, ↓reduceIte]
        have hdk : deg - k = (deg - (k + 1)) + 1 := by simp at hle; omega
        rw [hdk, hpowAdd, show vkAlgRealPow (CReal.ofRat (D : Rat)) 1 = CReal.ofRat (D : Rat) by
          simp [vkAlgRealPow, CReal.mul_one]]
        simp only [vkAlgRealPow, vkAlgEvalPoly1Real]
        grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hDne]
  unfold vkShiftScaledPoly
  cases p with
  | nil => simp [vkShiftScaledPoly.go, vkAlgEvalPoly1Real, CReal.mul_zero]
  | cons c rest =>
    dsimp only
    simp only [List.length_cons, Nat.add_sub_cancel]
    have h1 : vkAlgEvalPoly1Real [1] t = vkAlgRealPow (CReal.ofRat (a : Rat) + t) 0 := by
      simp only [vkAlgEvalPoly1Real, vkAlgRealPow, CReal.mul_zero, CReal.add_zero]; rfl
    rw [hgo rest.length 0 (c :: rest) [1] (by simp) h1]
    simp only [List.cons_ne_nil, ↓reduceIte, vkAlgRealPow, Nat.sub_zero, CReal.one_mul]

private theorem vkShiftPos_nonneg_mono (rest : List Int) (hnn : ∀ c ∈ rest, 0 ≤ c)
    {t1 t2 : CReal} (ht1 : (0 : CReal) ≤ t1) (hlt : t1 ≤ t2) :
    (0 : CReal) ≤ vkAlgEvalPoly1Real rest t1 ∧
    vkAlgEvalPoly1Real rest t1 ≤ vkAlgEvalPoly1Real rest t2 := by
  have ht2 : (0 : CReal) ≤ t2 := CReal.le_trans ht1 hlt
  induction rest with
  | nil => simp only [vkAlgEvalPoly1Real]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  | cons c cs ih =>
    have ⟨hnn1, hle1⟩ := ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
    have hc0 : (0 : CReal) ≤ CReal.ofRat (c : Rat) :=
      (CReal.ofRat_le_iff 0 _).mpr (by exact_mod_cast hnn c (List.mem_cons_self ..))
    have hmul0 : (0 : CReal) ≤ t1 * vkAlgEvalPoly1Real cs t1 := by
      have := CReal.mul_le_mul_of_nonneg_left hnn1 ht1; rwa [CReal.mul_zero] at this
    have hmulLe : t1 * vkAlgEvalPoly1Real cs t1 ≤ t2 * vkAlgEvalPoly1Real cs t2 :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hlt hnn1)
        (CReal.mul_le_mul_of_nonneg_left hle1 ht2)
    simp only [vkAlgEvalPoly1Real]; exact ⟨by grind, by grind⟩

private theorem vkShiftStrictInc_mono {sh : List Int} (hok : vkCheckShiftStrictInc sh = true)
    {t1 t2 : CReal} (ht1 : (0 : CReal) ≤ t1) (hlt : t1 < t2) :
    vkAlgEvalPoly1Real sh t1 < vkAlgEvalPoly1Real sh t2 := by
  match sh, hok with
  | c0 :: c1 :: rest, h =>
    simp only [vkCheckShiftStrictInc, Bool.and_eq_true, decide_eq_true_eq, vkListAll_eq_true] at h
    have hc1Pos : (0 : CReal) < CReal.ofRat (c1 : Rat) := vkAlg_ofInt_pos h.1.2
    have hrest := vkShiftPos_nonneg_mono rest h.2 ht1 hlt.1
    have ht2Pos : (0 : CReal) < t2 := (vkAlg_lt_iff _ _).mpr
      ⟨CReal.le_trans ht1 hlt.1, fun h0 => (vkAlg_lt_iff _ _).mp hlt |>.2 (CReal.le_trans h0 ht1)⟩
    have hlin : t1 * CReal.ofRat (c1 : Rat) < t2 * CReal.ofRat (c1 : Rat) :=
      vkAlg_mul_lt_of_pos_right hlt hc1Pos
    have hquad : t1 * (t1 * vkAlgEvalPoly1Real rest t1) ≤
        t2 * (t2 * vkAlgEvalPoly1Real rest t2) := by
      have hinner : t1 * vkAlgEvalPoly1Real rest t1 ≤ t2 * vkAlgEvalPoly1Real rest t2 :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hlt.1 hrest.1)
          (CReal.mul_le_mul_of_nonneg_left hrest.2 ht2Pos.1)
      have hinner0 : (0 : CReal) ≤ t1 * vkAlgEvalPoly1Real rest t1 := by
        have := CReal.mul_le_mul_of_nonneg_left hrest.1 ht1; rwa [CReal.mul_zero] at this
      exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hlt.1 hinner0)
        (CReal.mul_le_mul_of_nonneg_left hinner ht2Pos.1)
    simp only [vkAlgEvalPoly1Real]; grind

private theorem vkShiftAllPos_pos {sh : List Int} (hok : vkCheckShiftAllPos sh = true)
    {t : CReal} (ht : (0 : CReal) ≤ t) :
    (0 : CReal) < vkAlgEvalPoly1Real sh t := by
  match sh, hok with
  | c0 :: rest, h =>
    simp only [vkCheckShiftAllPos, Bool.and_eq_true, decide_eq_true_eq, vkListAll_eq_true] at h
    have hc0Pos : (0 : CReal) < CReal.ofRat (c0 : Rat) := vkAlg_ofInt_pos h.1
    have hrest := (vkShiftPos_nonneg_mono rest h.2 ht (CReal.le_refl _)).1
    have hmul0 : (0 : CReal) ≤ t * vkAlgEvalPoly1Real rest t := by
      have := CReal.mul_le_mul_of_nonneg_left hrest ht; rwa [CReal.mul_zero] at this
    simp only [vkAlgEvalPoly1Real]; grind

private theorem vkRotStep_unit (c s : CReal) (hu : c * c + s * s = (1 : CReal)) (k : Nat) :
    (vkAlgRotStep c s k).1 * (vkAlgRotStep c s k).1 +
    (vkAlgRotStep c s k).2 * (vkAlgRotStep c s k).2 = (1 : CReal) := by
  induction k with
  | zero => simp [vkAlgRotStep]; grind
  | succ m ih => simp only [vkAlgRotStep]; grind

private theorem vkRotStep_add (c s : CReal) (a b : Nat) :
    vkAlgRotStep c s (a + b) =
      ((vkAlgRotStep c s a).1 * (vkAlgRotStep c s b).1 -
       (vkAlgRotStep c s a).2 * (vkAlgRotStep c s b).2,
       (vkAlgRotStep c s a).2 * (vkAlgRotStep c s b).1 +
       (vkAlgRotStep c s a).1 * (vkAlgRotStep c s b).2) := by
  induction a with
  | zero => simp [vkAlgRotStep]; grind
  | succ k ih =>
    rw [Nat.succ_add]; simp only [vkAlgRotStep, ih]; ext <;> grind

private theorem vkRotStep_period_mod (c s : CReal) (_hu : c * c + s * s = (1 : CReal))
    {a b : Nat} (ha : vkAlgRotStep c s a = ((1 : CReal), (0 : CReal)))
    (hb : vkAlgRotStep c s b = ((1 : CReal), (0 : CReal))) :
    vkAlgRotStep c s (Nat.gcd a b) = ((1 : CReal), (0 : CReal)) := by
  have hsub : ∀ u v, v ≤ u → vkAlgRotStep c s u = (1, 0) → vkAlgRotStep c s v = (1, 0) →
      vkAlgRotStep c s (u - v) = (1, 0) := by
    intro u v hvu hu1 hv1
    have hadd := vkRotStep_add c s (u - v) v
    rw [Nat.sub_add_cancel hvu, hu1, hv1] at hadd
    have h1 := congrArg Prod.fst hadd
    have h2 := congrArg Prod.snd hadd
    ext <;> simp only at h1 h2 <;> grind
  suffices ∀ s0, ∀ u v, u + v ≤ s0 → vkAlgRotStep c s u = (1, 0) → vkAlgRotStep c s v = (1, 0) →
      vkAlgRotStep c s (Nat.gcd u v) = (1, 0) from this (a + b) a b (Nat.le_refl _) ha hb
  intro s0; induction s0 with
  | zero =>
    intro u v h _ _; have : u = 0 := by omega
    have : v = 0 := by omega
    subst_vars; rfl
  | succ k ih =>
    intro u v h hu1 hv1
    by_cases hv0 : v = 0
    · subst hv0; simpa using hu1
    · by_cases hu0 : u = 0
      · subst hu0; simpa using hv1
      · rcases Nat.le_total u v with huv | hvu
        · rw [Nat.gcd_comm, ← Nat.gcd_sub_self_left huv, Nat.gcd_comm]
          exact ih u (v - u) (by omega) hu1 (hsub v u huv hv1 hu1)
        · rw [← Nat.gcd_sub_self_left hvu]
          exact ih (u - v) v (by omega) (hsub u v hvu hu1 hv1) hv1

private theorem vkRotStep_eq_one_of_raw_zero {c s : CReal} {n : Nat}
    (hu : c * c + s * s = (1 : CReal)) (hs : (0 : CReal) < s) (hn : 3 ≤ n)
    (hraw : vkAlgEvalPoly1Real (vkAlgCycloRawPoly n) ((2 : CReal) * c) = (0 : CReal)) :
    vkAlgRotStep c s n = ((1 : CReal), (0 : CReal)) := by
  have ⟨_, hS, _, _⟩ := vkAlg_cyclotomic_chebyshev_exact c s hu
  unfold vkAlgCycloRawPoly at hraw
  simp only [show ¬ (n < 3) by omega, ↓reduceIte] at hraw
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte] at hraw
    let m := n / 2
    have hmPos : 1 ≤ m := by omega
    have hsm : (vkAlgRotStep c s m).2 = (0 : CReal) := by
      have h1 := hS (m - 1); rw [Nat.sub_add_cancel hmPos] at h1
      rw [← h1, hraw, CReal.mul_zero]
    have hunit := vkRotStep_unit c s hu m
    rw [show n = m + m by omega, vkRotStep_add, hsm]
    ext <;> grind
  · simp only [hev, ↓reduceIte] at hraw
    let m := n / 2
    have hmPos : 1 ≤ m := by omega
    rw [vkAlgEvalPoly1Real_add] at hraw
    have hsSum : (vkAlgRotStep c s (m + 1)).2 + (vkAlgRotStep c s m).2 = (0 : CReal) := by
      have h1 := hS m
      have h2 := hS (m - 1); rw [Nat.sub_add_cancel hmPos] at h2
      rw [← h1, ← h2, ← CReal.mul_add, hraw, CReal.mul_zero]
    have hunitM := vkRotStep_unit c s hu m
    have hunitM1 := vkRotStep_unit c s hu (m + 1)
    have hstepM : vkAlgRotStep c s (m + 1) =
        (c * (vkAlgRotStep c s m).1 - s * (vkAlgRotStep c s m).2,
         s * (vkAlgRotStep c s m).1 + c * (vkAlgRotStep c s m).2) := rfl
    have hcSq : (vkAlgRotStep c s (m + 1)).1 * (vkAlgRotStep c s (m + 1)).1 =
        (vkAlgRotStep c s m).1 * (vkAlgRotStep c s m).1 := by grind
    have hcEqOrNeg : (vkAlgRotStep c s (m + 1)).1 = (vkAlgRotStep c s m).1 ∨
        (vkAlgRotStep c s (m + 1)).1 = -(vkAlgRotStep c s m).1 := by
      have hdiff : ((vkAlgRotStep c s (m + 1)).1 - (vkAlgRotStep c s m).1) *
          ((vkAlgRotStep c s (m + 1)).1 + (vkAlgRotStep c s m).1) = 0 := by grind
      rcases CReal.mul_eq_zero_iff.mp hdiff with h1 | h2
      · exact Or.inl (by grind)
      · exact Or.inr (by grind)
    rcases hcEqOrNeg with hceq | hcneg
    · rw [show n = (m + 1) + m by omega, vkRotStep_add]
      ext <;> grind
    · exfalso
      have hs0 : s = (0 : CReal) := by
        have h1 := congrArg Prod.fst hstepM
        have h2 := congrArg Prod.snd hstepM
        simp only at h1 h2
        grind
      exact hs.2 hs0.symm

private theorem vkRaw_zero_of_rotStep_eq_one {c s : CReal} {d : Nat}
    (hu : c * c + s * s = (1 : CReal)) (hs : (0 : CReal) < s) (hd : 3 ≤ d)
    (hrot : vkAlgRotStep c s d = ((1 : CReal), (0 : CReal))) :
    vkAlgEvalPoly1Real (vkAlgCycloRawPoly d) ((2 : CReal) * c) = (0 : CReal) := by
  have ⟨_, hS, _, _⟩ := vkAlg_cyclotomic_chebyshev_exact c s hu
  unfold vkAlgCycloRawPoly
  simp only [show ¬ (d < 3) by omega, ↓reduceIte]
  by_cases hev : d % 2 = 0
  · simp only [hev, ↓reduceIte]
    let m := d / 2
    have hmPos : 1 ≤ m := by omega
    rw [show d = m + m by omega, vkRotStep_add] at hrot
    have h1 := congrArg Prod.fst hrot
    have hunit := vkRotStep_unit c s hu m
    have hsmSq : (vkAlgRotStep c s m).2 * (vkAlgRotStep c s m).2 = (0 : CReal) := by
      simp only at h1; grind
    have hsm : (vkAlgRotStep c s m).2 = (0 : CReal) :=
      (CReal.mul_eq_zero_iff.mp hsmSq).elim id id
    have h2 := hS (m - 1); rw [Nat.sub_add_cancel hmPos, hsm] at h2
    exact (CReal.mul_eq_zero_iff.mp h2).resolve_left hs.2.symm
  · simp only [hev, ↓reduceIte]
    let m := d / 2
    have hmPos : 1 ≤ m := by omega
    rw [show d = (m + 1) + m by omega, vkRotStep_add] at hrot
    have h1 := congrArg Prod.fst hrot
    have h2 := congrArg Prod.snd hrot
    have hunit := vkRotStep_unit c s hu m
    have hsSum : (vkAlgRotStep c s (m + 1)).2 + (vkAlgRotStep c s m).2 = (0 : CReal) := by
      simp only at h1 h2; grind
    have hA := hS m
    have hB := hS (m - 1); rw [Nat.sub_add_cancel hmPos] at hB
    rw [vkAlgEvalPoly1Real_add]
    have hmul : s * (vkAlgEvalPoly1Real (vkAlgChebS m) ((2 : CReal) * c) +
        vkAlgEvalPoly1Real (vkAlgChebS (m - 1)) ((2 : CReal) * c)) = 0 := by
      rw [CReal.mul_add, hA, hB]; exact hsSum
    exact (CReal.mul_eq_zero_iff.mp hmul).resolve_left hs.2.symm

/-- **Exact Cyclotomic `Q(cos 2π/n)` Frame Soundness (`3 ≤ n ≤ 32`)**:
combines `vkAlgCycloBracketOk` on `Ψ_n = vkAlgCycloMinPoly n` with
`vkAlg_cyclotomic_chebyshev_exact` to produce the exact primitive `n`-th rotation
`(c, s) = (cos(2π/n), sin(2π/n))` isolated conjugate-freely inside `[cLo, cHi] × [sLo, sHi]`! -/
public theorem vkAlg_cyclo_cos_frame_of_bracket {n : Nat} {cLo cHi sLo sHi : VkAlgRat}
    (hn1 : 3 ≤ n) (hn2 : n ≤ 32)
    (hbrk : vkAlgCycloBracketOk (vkAlgCycloMinPoly n) cLo cHi sLo sHi) :
    vkAlgCycloCosFrameOk n (vkAlgCycloMinPoly n) cLo cHi sLo sHi := by
  let psi := vkAlgCycloMinPoly n
  have ⟨hpsiNormNe, _⟩ := vkAlg_cyclo_minpoly_norm_ne hn1 hn2
  have hchk := vkAllNat_true vkCheckCycloRootsAll_true (i := n - 3) (by omega)
  simp only [show n - 3 + 3 = n by omega, Bool.and_eq_true, decide_eq_true_eq] at hchk
  let a := vkCycloShiftTable.getD (n - 3) 0
  have haLo : -512 < a := hchk.1.1.1.1.1
  have haHi : a * 256 + 1 < 512 * 256 := hchk.1.1.1.1.2
  have hqPlusNeg : vkAlgEvalPoly1Hom psi (a * 256 + 1) 65536 < 0 := hchk.1.1.1.2
  have h2Pos : 0 < vkAlgEvalPoly1Int psi 2 := hchk.1.1.2
  have hshPsi : vkCheckShiftStrictInc (vkShiftScaledPoly psi a 256) = true := hchk.1.2
  have hdivs : ∀ d, 3 ≤ d → d < n → n % d = 0 →
      vkCheckShiftAllPos (vkShiftScaledPoly (vkAlgCycloRawPoly d) a 256) = true := by
    intro d hd1 hd2 hdvd
    have h1 := vkAllNat_true hchk.2 hd2
    simp only [hd1, hd2, hdvd, and_self, ↓reduceIte] at h1
    exact h1
  let qN : CReal := CReal.ofRat (a : Rat) / CReal.ofRat 256
  let qPlus : VkAlgRat := ⟨a * 256 + 1, 65536⟩
  have h256Pos : (0 : CReal) < CReal.ofRat 256 := vkAlg_ofInt_pos (z := 256) (by omega)
  have h256Ne : CReal.ofRat 256 ≠ 0 := h256Pos.2.symm
  have h65536Pos : (0 : CReal) < CReal.ofRat 65536 := vkAlg_ofInt_pos (z := 65536) (by omega)
  have h65536Ne : CReal.ofRat 65536 ≠ 0 := h65536Pos.2.symm
  have hqPlusEq : vkAlgRatToReal qPlus = qN + (1 : CReal) / CReal.ofRat 65536 := by
    unfold qPlus qN vkAlgRatToReal
    have h1 : CReal.ofRat ((a * 256 + 1 : Int) : Rat) =
        CReal.ofRat (a : Rat) * CReal.ofRat 256 + (1 : CReal) := by
      rw [vkAlg_ofInt_add, vkAlg_ofInt_mul]; rfl
    have h2 : CReal.ofRat ((65536 : Int) : Rat) = CReal.ofRat 256 * CReal.ofRat 256 := by
      change CReal.ofRat ((65536 : Int) : Rat) =
        CReal.ofRat ((256 : Int) : Rat) * CReal.ofRat ((256 : Int) : Rat)
      rw [← vkAlg_ofInt_mul]; rfl
    rw [h1, h2]
    grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h256Ne]
  have hqPlusLt2 : vkAlgRatToReal qPlus < (2 : CReal) := by
    unfold qPlus vkAlgRatToReal
    have h1 : CReal.ofRat ((a * 256 + 1 : Int) : Rat) < (2 : CReal) * CReal.ofRat 65536 := by
      have h2 : (2 : CReal) * CReal.ofRat 65536 = CReal.ofRat ((512 * 256 : Int) : Rat) := by
        change CReal.ofRat ((2 : Int) : Rat) * CReal.ofRat ((65536 : Int) : Rat) = _
        rw [← vkAlg_ofInt_mul]; rfl
      rw [h2]
      have hp := vkAlg_ofInt_pos (z := 512 * 256 - (a * 256 + 1)) (by omega)
      rw [vkAlg_ofInt_sub] at hp; grind
    have h3 := vkAlg_mul_lt_of_pos_right h1 (vkAlg_inv_pos h65536Pos)
    change CReal.ofRat ((a * 256 + 1 : Int) : Rat) / CReal.ofRat 65536 < (2 : CReal)
    rw [CReal.div_eq_mul_inv]
    rwa [CReal.mul_assoc, CReal.mul_inv_cancel h65536Ne, CReal.mul_one] at h3
  have hqNGtNeg2 : -(2 : CReal) < qN := by
    unfold qN
    have h1 : -(2 : CReal) * CReal.ofRat 256 < CReal.ofRat (a : Rat) := by
      have h2 : -(2 : CReal) * CReal.ofRat 256 = CReal.ofRat ((-512 : Int) : Rat) := by
        change -(CReal.ofRat ((2 : Int) : Rat)) * CReal.ofRat ((256 : Int) : Rat) = _
        rw [← vkAlg_ofInt_neg, ← vkAlg_ofInt_mul]; rfl
      rw [h2]
      have hp := vkAlg_ofInt_pos (z := a - (-512)) (by omega)
      rw [vkAlg_ofInt_sub] at hp; grind
    have h3 := vkAlg_mul_lt_of_pos_right h1 (vkAlg_inv_pos h256Pos)
    rw [CReal.div_eq_mul_inv]
    rwa [CReal.mul_assoc, CReal.mul_inv_cancel h256Ne, CReal.mul_one] at h3
  have hPsiQPlusNeg : vkAlgEvalPoly1Real psi (vkAlgRatToReal qPlus) < (0 : CReal) := by
    have hsgn := vkAlg_poly1_eval_rat_sgn_exact psi qPlus (by dsimp [qPlus, VkAlgRat.Valid]; omega)
    have hneg : vkAlgIntSign (vkAlgEvalPoly1Hom psi qPlus.num qPlus.den) = -1 := by
      unfold vkAlgIntSign
      change (if vkAlgEvalPoly1Hom psi (a * 256 + 1) 65536 < 0 then -1 else _) = -1
      simp only [hqPlusNeg, ↓reduceIte]
    rcases hsgn with ⟨h1, _⟩ | ⟨_, hn⟩ | ⟨h1, _⟩
    · exact absurd (h1.symm.trans hneg) (by decide)
    · exact hn
    · exact absurd (h1.symm.trans hneg) (by decide)
  have hPsi2Pos : (0 : CReal) < vkAlgEvalPoly1Real psi (2 : CReal) := by
    have h1 : (2 : CReal) = CReal.ofRat ((2 : Int) : Rat) := rfl
    rw [h1, vkAlgEvalPoly1Real_ofInt]; exact vkAlg_ofInt_pos h2Pos
  obtain ⟨α, hαLo, hαHi, hαRoot⟩ :=
    vkAlg_poly_ivt_creal psi hqPlusLt2 (Or.inl ⟨hPsiQPlusNeg, hPsi2Pos⟩)
  have hPsiStrictInc : ∀ x y : CReal, qN ≤ x → x < y →
      vkAlgEvalPoly1Real psi x < vkAlgEvalPoly1Real psi y := by
    intro x y hqx hxy
    let t1 := CReal.ofRat 256 * x - CReal.ofRat (a : Rat)
    let t2 := CReal.ofRat 256 * y - CReal.ofRat (a : Rat)
    have ht1 : (0 : CReal) ≤ t1 := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hqx h256Pos.1
      dsimp [qN] at h1
      rw [CReal.div_eq_mul_inv, CReal.mul_comm (CReal.ofRat (a : Rat)) _, ← CReal.mul_assoc,
        CReal.mul_inv_cancel h256Ne, CReal.one_mul] at h1
      dsimp [t1]; grind
    have htLt : t1 < t2 := by
      have h1 := vkAlg_mul_lt_of_pos_left hxy h256Pos; dsimp [t1, t2]; grind
    have hsh := vkShiftStrictInc_mono hshPsi ht1 htLt
    rw [vkShiftScaledPoly_evalReal psi a 256 (by omega) t1,
      vkShiftScaledPoly_evalReal psi a 256 (by omega) t2] at hsh
    have hxEq : (CReal.ofRat (a : Rat) + t1) / CReal.ofRat ((256 : Int) : Rat) = x := by
      have hs : CReal.ofRat (a : Rat) + t1 = CReal.ofRat 256 * x := by dsimp [t1]; grind
      change (CReal.ofRat (a : Rat) + t1) / CReal.ofRat 256 = x
      rw [hs, CReal.div_eq_mul_inv, CReal.mul_comm _ x, CReal.mul_assoc,
        CReal.mul_inv_cancel h256Ne, CReal.mul_one]
    have hyEq : (CReal.ofRat (a : Rat) + t2) / CReal.ofRat ((256 : Int) : Rat) = y := by
      have hs : CReal.ofRat (a : Rat) + t2 = CReal.ofRat 256 * y := by dsimp [t2]; grind
      change (CReal.ofRat (a : Rat) + t2) / CReal.ofRat 256 = y
      rw [hs, CReal.div_eq_mul_inv, CReal.mul_comm _ y, CReal.mul_assoc,
        CReal.mul_inv_cancel h256Ne, CReal.mul_one]
    rw [hxEq, hyEq] at hsh
    have hpowPos := vkAlg_realPow_pos h256Pos (psi.length - 1)
    have hpowNe : vkAlgRealPow (CReal.ofRat 256) (psi.length - 1) ≠ 0 := hpowPos.2.symm
    have hinv := vkAlg_mul_lt_of_pos_left hsh (vkAlg_inv_pos hpowPos)
    change (vkAlgRealPow (CReal.ofRat 256) (psi.length - 1))⁻¹ *
        (vkAlgRealPow (CReal.ofRat 256) (psi.length - 1) * vkAlgEvalPoly1Real psi x) <
      (vkAlgRealPow (CReal.ofRat 256) (psi.length - 1))⁻¹ *
        (vkAlgRealPow (CReal.ofRat 256) (psi.length - 1) * vkAlgEvalPoly1Real psi y) at hinv
    rwa [← CReal.mul_assoc, ← CReal.mul_assoc, CReal.inv_mul_cancel hpowNe, CReal.one_mul,
      CReal.one_mul] at hinv
  have hαNoAbove : ∀ r : CReal, α < r → r ≤ (2 : CReal) → vkAlgEvalPoly1Real psi r ≠ 0 := by
    intro r hr _ hr0
    have hqLeα : qN ≤ α := by
      have hpos : (0 : CReal) < (1 : CReal) / CReal.ofRat ((65536 : Int) : Rat) :=
        vkAlg_div_pos vkAlg_zero_lt_one h65536Pos
      rw [hqPlusEq] at hαLo; grind
    have hlt := hPsiStrictInc α r hqLeα hr
    rw [hαRoot, hr0] at hlt; exact hlt.2 rfl
  have hαGtNeg2 : -(2 : CReal) < α := by
    have hpos : (0 : CReal) < (1 : CReal) / CReal.ofRat ((65536 : Int) : Rat) :=
      vkAlg_div_pos vkAlg_zero_lt_one h65536Pos
    rw [hqPlusEq] at hαLo; grind
  have hbrk' := hbrk
  dsimp only [vkAlgCycloBracketOk] at hbrk'
  obtain ⟨_, _, _, hwidth, _, _, _, hsinBrk, hrootBrk⟩ := hbrk'
  obtain ⟨h2cLoLe, hαLe2cHi, _⟩ := hrootBrk hpsiNormNe α hαGtNeg2 hαHi.1 hαRoot hαNoAbove
  have hqNLt2cLo : qN < (2 : CReal) * vkAlgRatToReal cLo := by
    have hpow19 : vkAlgRealPow (2 : CReal) 19 = CReal.ofRat ((524288 : Int) : Rat) := by
      have haux : ∀ k, vkAlgRealPow (2 : CReal) k = CReal.ofRat (((2 ^ k : Nat) : Int) : Rat) := by
        intro k; induction k with
        | zero => rfl
        | succ m ih =>
          rw [vkAlgRealPow, ih, Nat.pow_succ]
          change CReal.ofRat ((2 : Int) : Rat) * CReal.ofRat (((2 ^ m : Nat) : Int) : Rat) = _
          rw [← vkAlg_ofInt_mul]; congr 1; exact_mod_cast (show 2 * 2 ^ m = 2 ^ m * 2 by omega)
      rw [haux 19]; rfl
    have h524Pos : (0 : CReal) < CReal.ofRat ((524288 : Int) : Rat) := vkAlg_ofInt_pos (by omega)
    have h524Ne : CReal.ofRat ((524288 : Int) : Rat) ≠ 0 := h524Pos.2.symm
    have h2w : (2 : CReal) * vkAlgRatToReal cHi - (2 : CReal) * vkAlgRatToReal cLo <
        (1 : CReal) / CReal.ofRat ((65536 : Int) : Rat) := by
      have h1 : (2 : CReal) * (vkAlgRatToReal cHi - vkAlgRatToReal cLo) ≤
          (2 : CReal) * ((1 : CReal) / CReal.ofRat ((524288 : Int) : Rat)) := by
        rw [← hpow19]; exact CReal.mul_le_mul_of_nonneg_left hwidth vkAlg_zero_lt_two.1
      have h2 : (2 : CReal) * ((1 : CReal) / CReal.ofRat ((524288 : Int) : Rat)) <
          (1 : CReal) / CReal.ofRat ((65536 : Int) : Rat) := by
        have hlt8 : CReal.ofRat ((2 * 65536 : Int) : Rat) < CReal.ofRat ((524288 : Int) : Rat) :=
          (vkAlg_ofRat_lt_iff _ _).mpr (by decide)
        have hprodPos : (0 : CReal) < CReal.ofRat ((65536 : Int) : Rat) *
            CReal.ofRat ((524288 : Int) : Rat) := by
          have := vkAlg_mul_lt_of_pos_right h65536Pos h524Pos; rwa [CReal.zero_mul] at this
        have hmul := vkAlg_mul_lt_of_pos_right hlt8 (vkAlg_inv_pos hprodPos)
        have hneProd : CReal.ofRat ((65536 : Int) : Rat) * CReal.ofRat ((524288 : Int) : Rat) ≠ 0 :=
          fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim h65536Ne h524Ne
        have h131 : CReal.ofRat ((2 * 65536 : Int) : Rat) =
            (2 : CReal) * CReal.ofRat ((65536 : Int) : Rat) := by
          rw [vkAlg_ofInt_mul]; rfl
        rw [h131] at hmul
        grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h65536Ne, CReal.mul_inv_cancel h524Ne,
          CReal.mul_inv_cancel hneProd]
      grind
    rw [hqPlusEq] at hαLo; grind
  let c : CReal := α / (2 : CReal)
  have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  have h2c : (2 : CReal) * c = α := by
    dsimp [c]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  have hcBounds : -(1 : CReal) < c ∧ c < (1 : CReal) := by
    have h1 := vkAlg_mul_lt_of_pos_right hαGtNeg2 (vkAlg_inv_pos vkAlg_zero_lt_two)
    have h2 := vkAlg_mul_lt_of_pos_right hαHi (vkAlg_inv_pos vkAlg_zero_lt_two)
    dsimp [c]; exact ⟨by grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne],
      by grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]⟩
  have h1mc2Pos : (0 : CReal) < (1 : CReal) - c * c := by
    have hfac : (1 : CReal) - c * c = ((1 : CReal) - c) * ((1 : CReal) + c) := by grind
    rw [hfac]
    have := vkAlg_mul_lt_of_pos_right (by grind : (0 : CReal) < (1 : CReal) - c)
      (by grind : (0 : CReal) < (1 : CReal) + c)
    rwa [CReal.zero_mul] at this
  let s : CReal := cSqrt ((1 : CReal) - c * c)
  have hsNonneg : (0 : CReal) ≤ s := cSqrt_nonneg _
  have hunit : c * c + s * s = (1 : CReal) := by
    dsimp [s]; rw [cSqrt_mul_self h1mc2Pos.1]; grind
  have hsPos : (0 : CReal) < s := ⟨hsNonneg, fun h0 => by
    rw [← h0, CReal.mul_zero, CReal.add_zero] at hunit; grind⟩
  have hcLoLe : vkAlgRatToReal cLo ≤ c := by
    have h1 := CReal.mul_le_mul_of_nonneg_right (by rw [← h2c] at h2cLoLe; exact h2cLoLe)
      (vkAlg_inv_pos vkAlg_zero_lt_two).1
    grind [CReal.mul_inv_cancel h2ne]
  have hcLeHi : c ≤ vkAlgRatToReal cHi := by
    have h1 := CReal.mul_le_mul_of_nonneg_right (by rw [← h2c] at hαLe2cHi; exact hαLe2cHi)
      (vkAlg_inv_pos vkAlg_zero_lt_two).1
    grind [CReal.mul_inv_cancel h2ne]
  have ⟨hsLoLe, hsLeHi⟩ := hsinBrk c s hunit hsNonneg hcLoLe hcLeHi
  have ⟨_, _, hdet1, hortho⟩ := vkAlg_cyclotomic_chebyshev_exact c s hunit
  have hrawN0 : vkAlgEvalPoly1Real (vkAlgCycloRawPoly n) ((2 : CReal) * c) = (0 : CReal) := by
    obtain ⟨rP, hrEq⟩ := vkAlg_cyclo_minpoly_divides_raw hn1 hn2
    have h1 := vkAlgPoly1Eq_evalReal hrEq ((2 : CReal) * c)
    have h2 : vkAlgEvalPoly1Real (vkAlgCycloMinPoly n) ((2 : CReal) * c) = 0 := by
      rw [h2c]; exact hαRoot
    rw [vkAlgEvalPoly1Real_mul, h2, CReal.mul_zero] at h1; exact h1.symm
  have hrotN : vkAlgRotStep c s n = ((1 : CReal), (0 : CReal)) :=
    vkRotStep_eq_one_of_raw_zero hunit hsPos hn1 hrawN0
  have hprim : ∀ k, 1 ≤ k → k < n → vkAlgRotStep c s k ≠ ((1 : CReal), (0 : CReal)) := by
    intro k hk1 hk2 hrotK
    let d := Nat.gcd k n
    have hdPos : 1 ≤ d := Nat.gcd_pos_of_pos_left n (by omega)
    have hdLt : d < n := Nat.lt_of_le_of_lt (Nat.gcd_le_left n (by omega)) hk2
    have hdDvd : n % d = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right k n)
    have hrotD : vkAlgRotStep c s d = ((1 : CReal), (0 : CReal)) :=
      vkRotStep_period_mod c s hunit hrotK hrotN
    by_cases hd1 : d = 1
    · rw [hd1] at hrotD
      have h2 := congrArg Prod.snd hrotD
      simp only [vkAlgRotStep, CReal.mul_one, CReal.mul_zero, CReal.add_zero] at h2
      exact hsPos.2 h2.symm
    · by_cases hd2 : d = 2
      · rw [hd2] at hrotD
        have h1 := congrArg Prod.fst hrotD; have h2 := congrArg Prod.snd hrotD
        simp only [vkAlgRotStep] at h1 h2
        have hcs : (2 : CReal) * c * s = 0 := by grind
        have hc0 : c = 0 := by
          rcases CReal.mul_eq_zero_iff.mp hcs with h2c0 | hs0
          · exact (CReal.mul_eq_zero_iff.mp h2c0).resolve_left h2ne
          · exact absurd hs0 hsPos.2.symm
        rw [hc0] at h1 hunit; grind
      · have hdGe3 : 3 ≤ d := by omega
        have hrawD0 := vkRaw_zero_of_rotStep_eq_one hunit hsPos hdGe3 hrotD
        have hshD := hdivs d hdGe3 hdLt hdDvd
        let tα := CReal.ofRat 256 * α - CReal.ofRat (a : Rat)
        have htα : (0 : CReal) ≤ tα := by
          have hqLeα : qN ≤ α := by
            have hpos : (0 : CReal) < (1 : CReal) / CReal.ofRat 65536 :=
              vkAlg_div_pos vkAlg_zero_lt_one h65536Pos
            rw [hqPlusEq] at hαLo; grind
          have h1 := CReal.mul_le_mul_of_nonneg_left hqLeα h256Pos.1
          dsimp [qN] at h1
          rw [CReal.div_eq_mul_inv, CReal.mul_comm (CReal.ofRat (a : Rat)) _, ← CReal.mul_assoc,
            CReal.mul_inv_cancel h256Ne, CReal.one_mul] at h1
          dsimp [tα]; grind
        have hposD := vkShiftAllPos_pos hshD htα
        rw [vkShiftScaledPoly_evalReal _ a 256 (by omega) tα] at hposD
        have hαEq : (CReal.ofRat (a : Rat) + tα) / CReal.ofRat ((256 : Int) : Rat) =
            (2 : CReal) * c := by
          have hs : CReal.ofRat (a : Rat) + tα = CReal.ofRat 256 * α := by dsimp [tα]; grind
          change (CReal.ofRat (a : Rat) + tα) / CReal.ofRat 256 = (2 : CReal) * c
          rw [hs, h2c, CReal.div_eq_mul_inv, CReal.mul_comm _ α, CReal.mul_assoc,
            CReal.mul_inv_cancel h256Ne, CReal.mul_one]
        rw [hαEq, hrawD0, CReal.mul_zero] at hposD; exact hposD.2 rfl
  refine ⟨rfl, hbrk, c, s, hunit, hsPos, hdet1, hortho, hrotN, hprim,
    by rw [h2c]; exact hαRoot, fun r hr1 hr2 hr0 => ?_,
    fun r hr1 hr2 => hαNoAbove r (h2c ▸ hr1) hr2, hcLoLe, hcLeHi, hsLoLe, hsLeHi⟩
  rw [h2c]
  rcases CReal.le_total r α with hle | hge
  · by_cases heq : r = α
    · exact heq
    · exfalso
      have hlt := hPsiStrictInc r α (by grind) ⟨hle, heq⟩
      rw [hr0, hαRoot] at hlt; exact hlt.2 rfl
  · by_cases heq : r = α
    · exact heq
    · exfalso
      have hlt := hPsiStrictInc α r (by grind) ⟨hge, Ne.symm heq⟩
      rw [hr0, hαRoot] at hlt; exact hlt.2 rfl

/-! ## 3. Exact `sqrt` Bisection & Cyclotomic Bracket Loop Helpers -/

public theorem vkAlg_sqrt_bisect_step {_t lo hi mid : CReal} {k : Nat}
    (hlo0 : (0 : CReal) ≤ lo) (hle : lo ≤ hi) (hhi1 : hi ≤ (1 : CReal))
    (hw : hi - lo ≤ (1 : CReal) / vkAlgRealPow (2 : CReal) k)
    (hmid : mid = (lo + hi) / (2 : CReal)) :
    (0 : CReal) ≤ mid ∧ lo ≤ mid ∧ mid ≤ hi ∧ mid ≤ (1 : CReal) ∧
    hi - mid ≤ (1 : CReal) / vkAlgRealPow (2 : CReal) (k + 1) ∧
    mid - lo ≤ (1 : CReal) / vkAlgRealPow (2 : CReal) (k + 1) := by
  have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  have hpowPos := vkAlg_realPow_pos vkAlg_zero_lt_two k
  have hpowNe : vkAlgRealPow (2 : CReal) k ≠ 0 := hpowPos.2.symm
  have hpow1Ne : vkAlgRealPow (2 : CReal) (k + 1) ≠ 0 :=
    (vkAlg_realPow_pos vkAlg_zero_lt_two (k + 1)).2.symm
  have hloM : lo ≤ mid := by
    have h1 := CReal.mul_le_mul_of_nonneg_right (by grind : lo * (2 : CReal) ≤ lo + hi)
      (vkAlg_inv_pos vkAlg_zero_lt_two).1
    rw [hmid]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  have hMhi : mid ≤ hi := by
    have h1 := CReal.mul_le_mul_of_nonneg_right (by grind : lo + hi ≤ hi * (2 : CReal))
      (vkAlg_inv_pos vkAlg_zero_lt_two).1
    rw [hmid]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  have hhalf : hi - mid = (hi - lo) / (2 : CReal) ∧ mid - lo = (hi - lo) / (2 : CReal) := by
    rw [hmid]; constructor <;> grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  have hdiv2 : (hi - lo) / (2 : CReal) ≤ (1 : CReal) / vkAlgRealPow (2 : CReal) (k + 1) := by
    have h1 := CReal.mul_le_mul_of_nonneg_right hw (vkAlg_inv_pos vkAlg_zero_lt_two).1
    have h2 : ((1 : CReal) / vkAlgRealPow (2 : CReal) k) * (2 : CReal)⁻¹ =
        (1 : CReal) / vkAlgRealPow (2 : CReal) (k + 1) := by
      have hpow : vkAlgRealPow (2 : CReal) (k + 1) = (2 : CReal) * vkAlgRealPow (2 : CReal) k := rfl
      rw [hpow]
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne, CReal.mul_inv_cancel hpowNe,
        CReal.mul_inv_cancel hpow1Ne]
    rw [CReal.div_eq_mul_inv, ← h2]; exact h1
  exact ⟨CReal.le_trans hlo0 hloM, hloM, hMhi, CReal.le_trans hMhi hhi1,
    hhalf.1 ▸ hdiv2, hhalf.2 ▸ hdiv2⟩

public theorem vkAlg_sqrt_bound_of_exact {t r : CReal} {wantUpper : Nat}
    (hr0 : (0 : CReal) ≤ r) (hr1 : r ≤ (1 : CReal)) (heq : r * r = t) :
    vkAlgSqrtBoundOk t r wantUpper := by
  have hpowPos := vkAlg_realPow_pos vkAlg_zero_lt_two 16
  have hδPos : (0 : CReal) < (1 : CReal) / vkAlgRealPow (2 : CReal) 16 :=
    vkAlg_div_pos vkAlg_zero_lt_one hpowPos
  refine ⟨hr0, hr1, fun _ _ => ⟨fun _ => ⟨heq ▸ CReal.le_refl _, ?_⟩,
    fun _ => ⟨heq ▸ CReal.le_refl _, ?_⟩⟩⟩
  · have hle : r ≤ r + (1 : CReal) / vkAlgRealPow (2 : CReal) 16 := by grind
    have h1 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hle hr0)
      (CReal.mul_le_mul_of_nonneg_left hle (by grind))
    rwa [heq] at h1
  · rcases CReal.le_total r ((1 : CReal) / vkAlgRealPow (2 : CReal) 16) with hle | hge
    · exact Or.inl hle
    · right
      have hle' : r - (1 : CReal) / vkAlgRealPow (2 : CReal) 16 ≤ r := by grind
      have h1 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hle' (by grind))
        (CReal.mul_le_mul_of_nonneg_left hle' hr0)
      rwa [heq] at h1

public theorem vkAlg_sqrt_bound_of_final {t lo hi : CReal} {wantUpper : Nat}
    (hlo0 : (0 : CReal) ≤ lo) (hle : lo ≤ hi) (hhi1 : hi ≤ (1 : CReal))
    (hw : hi - lo ≤ (1 : CReal) / vkAlgRealPow (2 : CReal) 16)
    (hinv : (0 : CReal) ≤ t → t ≤ (1 : CReal) → lo * lo ≤ t ∧ t ≤ hi * hi) :
    vkAlgSqrtBoundOk t (if wantUpper = 0 then lo else hi) wantUpper := by
  by_cases hu : wantUpper = 0
  · simp only [hu, ↓reduceIte]
    refine ⟨hlo0, CReal.le_trans hle hhi1, fun ht0 ht1 =>
      ⟨fun _ => ⟨(hinv ht0 ht1).1, ?_⟩, fun h => absurd rfl h⟩⟩
    have hhiLe : hi ≤ lo + (1 : CReal) / vkAlgRealPow (2 : CReal) 16 := by grind
    have hhi0 : (0 : CReal) ≤ hi := CReal.le_trans hlo0 hle
    exact CReal.le_trans (hinv ht0 ht1).2
      (CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hhiLe hhi0)
        (CReal.mul_le_mul_of_nonneg_left hhiLe (CReal.le_trans hhi0 hhiLe)))
  · simp only [hu, ↓reduceIte]
    refine ⟨CReal.le_trans hlo0 hle, hhi1, fun ht0 ht1 =>
      ⟨fun h => absurd h hu, fun _ => ⟨(hinv ht0 ht1).2, ?_⟩⟩⟩
    rcases CReal.le_total hi ((1 : CReal) / vkAlgRealPow (2 : CReal) 16) with h1 | h1
    · exact Or.inl h1
    · right
      have hsubLe : hi - (1 : CReal) / vkAlgRealPow (2 : CReal) 16 ≤ lo := by grind
      exact CReal.le_trans
        (CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hsubLe (by grind))
          (CReal.mul_le_mul_of_nonneg_left hsubLe hlo0))
        (hinv ht0 ht1).1

public theorem vkAlg_cyclo_sin_interval_ok {cLo cHi s2Lo s2Hi sLo sHi : CReal}
    (hc1 : -(1 : CReal) ≤ cLo) (hc2 : cLo ≤ cHi) (hc3 : cHi ≤ (1 : CReal))
    (hs2Lo1 : cHi * cHi ≤ cLo * cLo → s2Lo = (1 : CReal) - cLo * cLo)
    (hs2Lo2 : cLo * cLo ≤ cHi * cHi → s2Lo = (1 : CReal) - cHi * cHi)
    (hs2HiStrad : cLo < (0 : CReal) → (0 : CReal) ≤ cHi → s2Hi = (1 : CReal))
    (hs2HiNo1 : ¬ (cLo < (0 : CReal) ∧ (0 : CReal) ≤ cHi) → cLo * cLo ≤ cHi * cHi →
      s2Hi = (1 : CReal) - cLo * cLo)
    (hs2HiNo2 : ¬ (cLo < (0 : CReal) ∧ (0 : CReal) ≤ cHi) → cHi * cHi ≤ cLo * cLo →
      s2Hi = (1 : CReal) - cHi * cHi)
    (hbLo : vkAlgSqrtBoundOk s2Lo sLo 0) (hbHi : vkAlgSqrtBoundOk s2Hi sHi 1) :
    (0 : CReal) ≤ sLo ∧ sLo ≤ sHi ∧ sHi ≤ (1 : CReal) ∧
    ∀ c s : CReal, c * c + s * s = (1 : CReal) → (0 : CReal) ≤ s →
      cLo ≤ c → c ≤ cHi → sLo ≤ s ∧ s ≤ sHi := by
  have hsqLe1 : ∀ x : CReal, -(1 : CReal) ≤ x → x ≤ (1 : CReal) →
      (0 : CReal) ≤ x * x ∧ x * x ≤ (1 : CReal) := by
    intro x hx1 hx2
    have hdiff : (1 : CReal) - x * x = ((1 : CReal) - x) * ((1 : CReal) + x) := by grind
    have hnn1 : (0 : CReal) ≤ (1 : CReal) - x * x := by
      rw [hdiff]
      have := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ (1 : CReal) + x)
        (by grind : (0 : CReal) ≤ (1 : CReal) - x)
      rwa [CReal.mul_zero] at this
    have hsq0 : (0 : CReal) ≤ x * x := by
      rcases CReal.le_total 0 x with h | h
      · have := CReal.mul_le_mul_of_nonneg_left h h; rwa [CReal.mul_zero] at this
      · have := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ -x)
          (by grind : (0 : CReal) ≤ -x)
        rw [CReal.mul_zero] at this; have heq : (-x) * (-x) = x * x := by grind
        rwa [heq] at this
    exact ⟨hsq0, by grind⟩
  have hloSq := hsqLe1 cLo hc1 (CReal.le_trans hc2 hc3)
  have hhiSq := hsqLe1 cHi (CReal.le_trans hc1 hc2) hc3
  have hs2LoB : (0 : CReal) ≤ s2Lo ∧ s2Lo ≤ (1 : CReal) := by
    rcases CReal.le_total (cHi * cHi) (cLo * cLo) with h | h
    · rw [hs2Lo1 h]; exact ⟨by grind, by grind⟩
    · rw [hs2Lo2 h]; exact ⟨by grind, by grind⟩
  have hs2HiB : (0 : CReal) ≤ s2Hi ∧ s2Hi ≤ (1 : CReal) := by
    by_cases hst : cLo < (0 : CReal) ∧ (0 : CReal) ≤ cHi
    · rw [hs2HiStrad hst.1 hst.2]; exact ⟨vkAlg_zero_lt_one.1, CReal.le_refl _⟩
    · rcases CReal.le_total (cLo * cLo) (cHi * cHi) with h | h
      · rw [hs2HiNo1 hst h]; exact ⟨by grind, by grind⟩
      · rw [hs2HiNo2 hst h]; exact ⟨by grind, by grind⟩
  have hs2Order : s2Lo ≤ s2Hi := by
    by_cases hst : cLo < (0 : CReal) ∧ (0 : CReal) ≤ cHi
    · rw [hs2HiStrad hst.1 hst.2]; exact hs2LoB.2
    · rcases CReal.le_total (cLo * cLo) (cHi * cHi) with h | h
      · rw [hs2Lo2 h, hs2HiNo1 hst h]; grind
      · rw [hs2Lo1 h, hs2HiNo2 hst h]; grind
  have hsLoSq : sLo * sLo ≤ s2Lo := ((hbLo.2.2 hs2LoB.1 hs2LoB.2).1 rfl).1
  have hsHiSq : s2Hi ≤ sHi * sHi := ((hbHi.2.2 hs2HiB.1 hs2HiB.2).2 (by decide)).1
  have hleOfSq : ∀ a b : CReal, (0 : CReal) ≤ a → (0 : CReal) ≤ b → a * a ≤ b * b → a ≤ b := by
    intro a b ha hb hsq
    rcases CReal.le_total a b with h | h
    · exact h
    · by_cases heq : a = b
      · exact heq ▸ CReal.le_refl _
      · exfalso
        have hlt : b < a := ⟨h, Ne.symm heq⟩
        have hposA : (0 : CReal) < a := (vkAlg_lt_iff _ _).mpr
          ⟨CReal.le_trans hb h, fun h0 => hlt.2 (CReal.le_antisymm h (CReal.le_trans h0 hb))⟩
        have h1 : b * a < a * a := vkAlg_mul_lt_of_pos_right hlt hposA
        have h2 : b * b ≤ b * a := CReal.mul_le_mul_of_nonneg_left h hb
        have hltSq : b * b < a * a := (vkAlg_lt_iff _ _).mpr
          ⟨CReal.le_trans h2 h1.1, fun hz => (vkAlg_lt_iff _ _).mp h1 |>.2 (CReal.le_trans hz h2)⟩
        exact (vkAlg_lt_iff _ _).mp hltSq |>.2 hsq
  refine ⟨hbLo.1,
    hleOfSq sLo sHi hbLo.1 hbHi.1 (CReal.le_trans hsLoSq (CReal.le_trans hs2Order hsHiSq)),
    hbHi.2.1, fun c s hunit hs0 hcl hch => ?_⟩
  have hcSqBounds : s2Lo ≤ (1 : CReal) - c * c ∧ (1 : CReal) - c * c ≤ s2Hi := by
    have hmax : s2Lo ≤ (1 : CReal) - c * c := by
      rcases CReal.le_total 0 c with hc0 | hc0
      · have hle : c * c ≤ cHi * cHi :=
          CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hch hc0)
            (CReal.mul_le_mul_of_nonneg_left hch (CReal.le_trans hc0 hch))
        rcases CReal.le_total (cHi * cHi) (cLo * cLo) with h | h
        · rw [hs2Lo1 h]; grind
        · rw [hs2Lo2 h]; grind
      · have hle : c * c ≤ cLo * cLo := by
          have h1 : -c ≤ -cLo := by grind
          have h2 := CReal.le_trans
            (CReal.mul_le_mul_of_nonneg_right h1 (by grind : (0 : CReal) ≤ -c))
            (CReal.mul_le_mul_of_nonneg_left h1 (by grind : (0 : CReal) ≤ -cLo))
          have e1 : (-c) * (-c) = c * c := by grind
          have e2 : (-cLo) * (-cLo) = cLo * cLo := by grind
          rwa [e1, e2] at h2
        rcases CReal.le_total (cHi * cHi) (cLo * cLo) with h | h
        · rw [hs2Lo1 h]; grind
        · rw [hs2Lo2 h]; grind
    have hmin : (1 : CReal) - c * c ≤ s2Hi := by
      by_cases hst : cLo < (0 : CReal) ∧ (0 : CReal) ≤ cHi
      · rw [hs2HiStrad hst.1 hst.2]
        have hsq0 := (hsqLe1 c (CReal.le_trans hc1 hcl) (CReal.le_trans hch hc3)).1; grind
      · rcases CReal.le_total 0 cLo with hlo0 | hloNeg
        · have h1 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hcl hlo0)
            (CReal.mul_le_mul_of_nonneg_left hcl (CReal.le_trans hlo0 hcl))
          rcases CReal.le_total (cLo * cLo) (cHi * cHi) with h | h
          · rw [hs2HiNo1 hst h]; grind
          · rw [hs2HiNo2 hst h]; grind
        · by_cases hloEq : cLo = 0
          · subst hloEq
            have hsq0 := (hsqLe1 c (CReal.le_trans hc1 hcl) (CReal.le_trans hch hc3)).1
            have h0le : (0 : CReal) * (0 : CReal) ≤ cHi * cHi := by
              rw [CReal.mul_zero]; exact hhiSq.1
            rw [hs2HiNo1 hst h0le, CReal.mul_zero]; grind
          · have hhiNeg : cHi < (0 : CReal) := by
              rcases CReal.le_total 0 cHi with hhi0 | hhiN
              · exact absurd ⟨⟨hloNeg, hloEq⟩, hhi0⟩ hst
              · exact ⟨hhiN, fun h0 => hst ⟨⟨hloNeg, hloEq⟩, h0 ▸ CReal.le_refl _⟩⟩
            have h1 : -cHi ≤ -c := by grind
            have h2 := CReal.le_trans
              (CReal.mul_le_mul_of_nonneg_right h1 (by grind : (0 : CReal) ≤ -cHi))
              (CReal.mul_le_mul_of_nonneg_left h1 (by grind : (0 : CReal) ≤ -c))
            have e1 : (-cHi) * (-cHi) = cHi * cHi := by grind
            have e2 : (-c) * (-c) = c * c := by grind
            rw [e1, e2] at h2
            rcases CReal.le_total (cLo * cLo) (cHi * cHi) with h | h
            · rw [hs2HiNo1 hst h]; grind
            · rw [hs2HiNo2 hst h]; grind
    exact ⟨hmax, hmin⟩
  have hss : s * s = (1 : CReal) - c * c := by grind
  exact ⟨hleOfSq sLo s hbLo.1 hs0 (by rw [hss]; exact CReal.le_trans hsLoSq hcSqBounds.1),
    hleOfSq s sHi hs0 hbHi.1 (by rw [hss]; exact CReal.le_trans hcSqBounds.2 hsHiSq)⟩

#assert_std3 vkPoly1EqBool
#assert_std3 vkCycloCheckInner
#assert_std3 vkCycloCheckTable
#assert_std3 vkAlg_cyclo_inner_fold_unique
#assert_std3 vkAlg_cyclo_table_check_ok
#assert_std3 vkAlg_cyclo_minpoly_divides_raw
#assert_std3 vkAlg_cyclo_minpoly_norm_ne
#assert_std3 vkAlg_cyclo_cos_frame_of_bracket
#assert_std3 vkAlg_sqrt_bisect_step
#assert_std3 vkAlg_sqrt_bound_of_exact
#assert_std3 vkAlg_sqrt_bound_of_final
#assert_std3 vkAlg_cyclo_sin_interval_ok

end LeanQbe.T.Examples.BRep.Proofs
