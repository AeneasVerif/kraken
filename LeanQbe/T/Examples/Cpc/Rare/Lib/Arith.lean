/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import Init.Data.Nat.Log2
import Init.Omega

/-!
# CPC Phase 2 Library C (Part 1): Arithmetic RARE Rules & `arith_reduction` (`Cpc.Rare.Lib.Arith`)

Verified (`<= std3`, `0` unsafe) arithmetic RARE rule library for `cpc_rare_vm` covering:

1. **Arithmetic RARE Rewrite Rules (`60` verified `VerifiedRewriteRule`s)** across all `38` cvc5
   1.3.2 `Rewrites.eo` arithmetic rule families plus `arith_geq_norm2`, `arith_mod_over_mod_1`,
   `arith_mod_over_mod_mult`, and sort-specialized `Int` / `Real` instances:
   - Inequality & equality eliminations / normalizations (`arith_elim_gt`, `arith_elim_lt`,
     `arith_elim_leq`, `arith_elim_int_gt`, `arith_elim_int_lt`, `arith_leq_norm`,
     `arith_geq_tighten`, `arith_geq_norm1_int`, `arith_geq_norm1_real`, `arith_geq_norm2`,
     `arith_eq_elim_int`, `arith_eq_elim_real`).
   - Absolute value, ITE-lifting, and min/max rewrites (`arith_abs_eq`, `arith_abs_int_gt`,
     `arith_abs_real_gt`, `arith_geq_ite_lift`, `arith_leq_ite_lift`, `arith_max_geq1`,
     `arith_max_geq2`, `arith_min_lt1`, `arith_min_lt2` over both `Int` and `Real`).
   - Total division, modulo, and divisibility rewrites (`arith_int_div_total`,
     `arith_int_div_total_one`, `arith_int_div_total_zero`, `arith_div_total_zero_int`,
     `arith_int_div_total_neg`, `arith_int_mod_total`, `arith_int_mod_total_one`,
     `arith_int_mod_total_zero`, `arith_int_mod_total_neg`, `arith_mod_over_mod_1`,
     `arith_mod_over_mod`, `arith_mod_over_mod_mult`, `arith_divisible_elim`,
     `arith_real_div_total`, `arith_div_total_zero_real`, `arith_real_div_total_one`).
   - Mixed `Reals_Ints` casting, floor, integrality, and conflict rules
     (`arith_to_int_elim_to_real`, `arith_to_int_elim`, `arith_to_int_add_to_real`,
     `arith_is_int_to_real`, `arith_div_elim_to_real1`, `arith_div_elim_to_real2`,
     `arith_int_eq_conflict`, `arith_int_eq_conflict_symm`, `arith_int_geq_tighten`,
     `arith_to_real_eq`, `arith_to_real_le`, `arith_to_real_lt`).
2. **`arith_reduction` Schemas (`15` verified `VerifiedRule`s)** covering `abs` (`Int`/`Real`),
   `div`, `mod`, real `/`, `is_int`, `to_int`, `int.log2`, `div_total` (positive literal,
   negative literal, symbolic), and `mod_total` (positive literal, negative literal, symbolic).
3. **Deterministic `"CPCR"` ROM Packaging**: `arithVerifiedRules` (`75` total verified rules),
   `arithRomBytes`, and `arithRom_sound : SemRomSound arithRomBytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.Arith

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit

/-! ## 1. Arithmetic, Real, `Reals_Ints`, and Skolem Pattern Combinators -/


@[expose] public section
abbrev pIntDiv (a b : Pat) : Pat := papp .intDiv [a, b]
end
@[expose] public section
abbrev pIntMod (a b : Pat) : Pat := papp .intMod [a, b]
end
@[expose] public section
abbrev pIntDivByZero (a : Pat) : Pat := papp .intDivByZero [a]
end
@[expose] public section
abbrev pModByZero (a : Pat) : Pat := papp .modByZero [a]
end
@[expose] public section
abbrev pPurify (a : Pat) : Pat := papp .purify [a]

abbrev pToReal (a : Pat) : Pat := papp .toReal [a]
end
@[expose] public section
abbrev pToInt (x : Pat) : Pat := papp .toInt [x]
end
@[expose] public section
abbrev pIsInt (x : Pat) : Pat := papp .isInt [x]
end
@[expose] public section
abbrev pRealNeg (x : Pat) : Pat := papp .realNegOp [x]
end
@[expose] public section
abbrev pRealAbs (x : Pat) : Pat := papp .realAbs [x]
end
@[expose] public section
abbrev pRealDivByZero (x : Pat) : Pat := papp .realDivByZero [x]
end
@[expose] public section
abbrev pRealAdd2 (x y : Pat) : Pat := papp .realAdd [x, y]
end
@[expose] public section
abbrev pRealSub (x y : Pat) : Pat := papp .realSub [x, y]
end
@[expose] public section
abbrev pRealMul2 (x y : Pat) : Pat := papp .realMul [x, y]
end
@[expose] public section
abbrev pRealDiv (x y : Pat) : Pat := papp .realDiv [x, y]
end
@[expose] public section
abbrev pRealDivTotal (x y : Pat) : Pat := papp .realDivTotal [x, y]
end
@[expose] public section
abbrev pRealLe (x y : Pat) : Pat := papp .realLe [x, y]
end
@[expose] public section
abbrev pRealLt (x y : Pat) : Pat := papp .realLt [x, y]
end
@[expose] public section
abbrev pRealGe (x y : Pat) : Pat := papp .realGe [x, y]
end
@[expose] public section
abbrev pRealGt (x y : Pat) : Pat := papp .realGt [x, y]

abbrev pRealZero : Pat := papp .toReal [pnumx (eLit 0)]
end
@[expose] public section
abbrev pRealOne : Pat := papp .toReal [pnumx (eLit 1)]
end
@[expose] public section
abbrev pIntNegOneOp : Pat := papp .intNegOp [pnumx (eLit 1)]
end


/-! ## 2. Domain Lemmas (`Int`, `RealField`, Floor, Euclidean Div/Mod, & `int.log2`) -/

private theorem int_ediv_eq (a b : Int) : Int.ediv a b = a / b := rfl
private theorem int_emod_eq (a b : Int) : Int.emod a b = a % b := rfl

private theorem realAbs_eq_iff {R : Type} [RealField R] (x y : R) :
    Ops.Reals.realAbs x = Ops.Reals.realAbs y ↔ x = y ∨ x = -y := by
  open Lean.Grind in
  constructor
  · intro h
    cases Std.le_total (a := (0 : R)) (b := x) with
    | inl hx =>
      rw [Ops.Reals.realAbs_of_nonneg hx] at h
      cases Std.le_total (a := (0 : R)) (b := y) with
      | inl hy => rw [Ops.Reals.realAbs_of_nonneg hy] at h; exact .inl h
      | inr hy => rw [Ops.Reals.realAbs_of_nonpos hy] at h; exact .inr h
    | inr hx =>
      rw [Ops.Reals.realAbs_of_nonpos hx] at h
      cases Std.le_total (a := (0 : R)) (b := y) with
      | inl hy =>
        rw [Ops.Reals.realAbs_of_nonneg hy] at h
        exact .inr (by rw [← h, AddCommGroup.neg_neg])
      | inr hy =>
        rw [Ops.Reals.realAbs_of_nonpos hy] at h
        exact .inl (by simpa [AddCommGroup.neg_neg] using congrArg (- ·) h)
  · rintro (rfl | rfl)
    · rfl
    · exact Ops.Reals.realAbs_neg y

private theorem realAbs_eq_smtIte_lt {R : Type} [RealField R] (x : R) :
    Ops.Reals.realAbs x = Ops.Core.smtIte (x < 0) (-x) x := by
  open Lean.Grind in
  by_cases hx : (0 : R) ≤ x
  · have hnl : ¬ (x < 0) := fun hlt => Preorder.not_ge_of_lt hlt hx
    rw [Ops.Reals.realAbs_of_nonneg hx, Ops.Core.ite_of_neg hnl]
  · have hlt : x < 0 := LinearOrder.lt_of_not_le hx
    rw [Ops.Reals.realAbs_of_nonpos (Preorder.le_of_lt hlt), Ops.Core.ite_of_pos hlt]

private theorem toInt_divTotal_toReal {R : Type} [RealField R] (x : Int) {y : Int} (hy : 0 < y) :
    RealField.floor (RealField.ofInt (R := R) x / RealField.ofInt y) =
      Ops.Ints.intDivTotal x y := by
  open Lean.Grind in
  have hyNe : y ≠ 0 := by omega
  rw [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]
  have hyPos : (0 : R) < RealField.ofInt y := by
    rw [← RealField.ofInt_zero (R := R)]
    exact RealField.ofInt_lt_iff.mpr hy
  have hyRNe : RealField.ofInt (R := R) y ≠ 0 :=
    RealField.ofInt_ne_zero_iff.mpr hyNe
  have hdiv : y * (x / y) + x % y = x := Int.mul_ediv_add_emod x y
  have hr0 : 0 ≤ x % y := Int.emod_nonneg x hyNe
  have hry : x % y < y := Int.emod_lt_of_pos x hy
  apply RealField.floor_unique
  · rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hyPos,
        Field.div_mul_cancel hyRNe, ← RealField.ofInt_mul, RealField.ofInt_le_iff, Int.mul_comm]
    omega
  · rw [Std.LawfulOrderLT.lt_iff]
    refine ⟨?_, ?_⟩
    · rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hyPos,
          Field.div_mul_cancel hyRNe, ← RealField.ofInt_mul, RealField.ofInt_le_iff,
          Int.add_mul, Int.one_mul, Int.mul_comm]
      omega
    · intro hge
      rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hyPos,
          Field.div_mul_cancel hyRNe, ← RealField.ofInt_mul, RealField.ofInt_le_iff,
          Int.add_mul, Int.one_mul, Int.mul_comm] at hge
      omega

private theorem int_divTotal_bounds_pos (u c : Int) (hc : 0 < c) :
    let k := Ops.Ints.intDivTotal u c
    c * k ≤ u ∧ u < c * (k + 1) := by
  have hcNe : c ≠ 0 := by omega
  dsimp only
  rw [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]
  have hdiv : c * (u / c) + u % c = u := Int.mul_ediv_add_emod u c
  have hr0 : 0 ≤ u % c := Int.emod_nonneg u hcNe
  have hrc : u % c < c := Int.emod_lt_of_pos u hc
  rw [Int.mul_add, Int.mul_one]
  omega

private theorem int_divTotal_bounds_neg (u c : Int) (hc : c < 0) :
    let k := Ops.Ints.intDivTotal u c
    c * k ≤ u ∧ u < c * (k + -1) := by
  have hcNe : c ≠ 0 := by omega
  dsimp only
  rw [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]
  have hdiv : c * (u / c) + u % c = u := Int.mul_ediv_add_emod u c
  have hr0 : 0 ≤ u % c := Int.emod_nonneg u hcNe
  have hrc : u % c < (c.natAbs : Int) := Int.emod_lt u hcNe
  have habs : (c.natAbs : Int) = -c := by omega
  have hmul : c * (u / c + -1) = c * (u / c) - c := by
    have h1 : c * (u / c + -1) = c * (u / c) + c * (-1) := Int.mul_add c (u / c) (-1)
    omega
  omega

private theorem int_modTotal_eq_sub_mul_divTotal (u v : Int) :
    Ops.Ints.intModTotal u v = u - v * Ops.Ints.intDivTotal u v := by
  by_cases hv : v = 0
  · subst hv; simp [Ops.Ints.intModTotal, Ops.Ints.intDivTotal]
  · rw [Ops.Ints.intModTotal_eq_emod, Ops.Ints.intDivTotal_eq_ediv, int_emod_eq, int_ediv_eq]
    have hdiv : v * (u / v) + u % v = u := Int.mul_ediv_add_emod u v
    omega

private theorem int_log2_reduction_bounds (u : Int) :
    let k := Ops.Ints.intLog2 u
    (0 < u → Ops.Ints.intPow2 k ≤ u ∧ u < Ops.Ints.intPow2 (k + 1)) ∧
    (¬ (0 < u) → k = 0) := by
  dsimp only
  refine ⟨fun hu => ?_, fun hnu => by simp [Ops.Ints.intLog2, hnu]⟩
  have hkEq : Ops.Ints.intLog2 u = (u.toNat.log2 : Int) := by simp [Ops.Ints.intLog2, hu]
  rw [hkEq]
  have hnNe : u.toNat ≠ 0 := by omega
  have hlo : 2 ^ u.toNat.log2 ≤ u.toNat := Nat.log2_self_le hnNe
  have hhi : u.toNat < 2 ^ (u.toNat.log2 + 1) := Nat.lt_log2_self
  have hk0 : (0 : Int) ≤ (u.toNat.log2 : Int) := Int.natCast_nonneg _
  have hk1 : (0 : Int) ≤ (u.toNat.log2 : Int) + 1 := by omega
  have hp0 : Ops.Ints.intPow2 (u.toNat.log2 : Int) = ((2 ^ u.toNat.log2 : Nat) : Int) := by
    simp [Ops.Ints.intPow2, hk0]
  have hp1 : Ops.Ints.intPow2 ((u.toNat.log2 : Int) + 1) =
      ((2 ^ (u.toNat.log2 + 1) : Nat) : Int) := by
    have ht : ((u.toNat.log2 : Int) + 1).toNat = u.toNat.log2 + 1 := by omega
    simp [Ops.Ints.intPow2, hk1, ht]
  rw [hp0, hp1]
  omega

private theorem int_mod_over_mod_add (xs ys : List Int) (r c : Int) :
    Ops.Ints.intModTotal
      (intVariadicFold .intAdd (xs ++ (Ops.Ints.intModTotal r c :: ys))) c =
    Ops.Ints.intModTotal (intVariadicFold .intAdd (xs ++ (r :: ys))) c := by
  rw [Ops.Ints.intModTotal_eq_emod, Ops.Ints.intModTotal_eq_emod, Ops.Ints.intModTotal_eq_emod,
      int_emod_eq, int_emod_eq, int_emod_eq,
      intVariadicFold_intAdd_append, intVariadicFold_intAdd_cons,
      intVariadicFold_intAdd_append, intVariadicFold_intAdd_cons]
  unfold Ops.Ints.intAdd
  rw [Int.add_emod (intVariadicFold .intAdd xs),
      Int.add_emod (r % c), Int.emod_emod,
      ← Int.add_emod r, ← Int.add_emod (intVariadicFold .intAdd xs)]

private theorem int_mod_over_mod_mul (xs ys : List Int) (r c : Int) :
    Ops.Ints.intModTotal
      (intVariadicFold .intMul (xs ++ (Ops.Ints.intModTotal r c :: ys))) c =
    Ops.Ints.intModTotal (intVariadicFold .intMul (xs ++ (r :: ys))) c := by
  rw [Ops.Ints.intModTotal_eq_emod, Ops.Ints.intModTotal_eq_emod, Ops.Ints.intModTotal_eq_emod,
      int_emod_eq, int_emod_eq, int_emod_eq,
      intVariadicFold_intMul_append, intVariadicFold_intMul_cons,
      intVariadicFold_intMul_append, intVariadicFold_intMul_cons]
  unfold Ops.Ints.intMul
  rw [Int.mul_emod (intVariadicFold .intMul xs),
      Int.mul_emod (r % c), Int.emod_emod,
      ← Int.mul_emod r, ← Int.mul_emod (intVariadicFold .intMul xs)]

private theorem patDenotes_intModTotal {tm : TheoryModel} {si : SemInst tm}
    {p1 p2 : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pIntModTotal p1 p2) v) :
    ∃ a b : Int, PatDenotes tm si p1 ⟨.int, a⟩ ∧ PatDenotes tm si p2 ⟨.int, b⟩ ∧
      v = ⟨.int, Ops.Ints.intModTotal a b⟩ := by
  rcases (patDenotes_app_op_iff .intModTotal [p1, p2] v).mp h with ⟨_, dvs, hl, hev⟩
  rcases hl with ⟨d1, _, rfl, h1, d2, _, rfl, h2, rfl⟩
  rcases (evalPatPureOp?_int_bin_iff (op := .intModTotal) rfl).mp hev with ⟨a, b, hd, rfl⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨a, b, h1, h2, rfl⟩

private theorem sound_int_mod_over_mod_v {op : NodeOp} (hop : op = .intAdd ∨ op = .intMul)
    (hmod : ∀ (xs ys : List Int) (r c : Int),
      Ops.Ints.intModTotal (intVariadicFold op (xs ++ (Ops.Ints.intModTotal r c :: ys))) c =
        Ops.Ints.intModTotal (intVariadicFold op (xs ++ (r :: ys))) c) :
    (mkRewriteRule
      (pIntModTotal (pappv op [plist 0, pIntModTotal (pvar 1) (pvar 0), plist 1] true) (pvar 0))
      (pIntModTotal (pappv op [plist 0, pvar 1, plist 1] true) (pvar 0))
      [pEq (pEq (pvar 0) (pnumx (eLit 0))) pFalse] []).Sound := by
  have hintV : isIntVariadicOp op = true := by rcases hop with rfl | rfl <;> rfl
  intro tm si _ _ vL vR hL hR _
  rcases patDenotes_intModTotal hL with ⟨sL, c, hSumL, hcL, rfl⟩
  rcases patDenotes_intModTotal hR with ⟨sR, c', hSumR, hcR, rfl⟩
  cases dynVal_int_inj (Option.some.inj (hcL.symm.trans hcR))
  rcases (patDenotes_appv_op_iff op true _ _).mp hSumL with ⟨_, _, hItL, hSemL⟩
  rcases hItL with ⟨sl0, _, rfl, hsl0, _, _, rfl, hMod, sl1, _, rfl, hsl1, rfl⟩
  rcases patDenotes_intModTotal hMod with ⟨r, _, hr, hcM, rfl⟩
  cases dynVal_int_inj (Option.some.inj (hcL.symm.trans hcM))
  rcases (patDenotes_appv_op_iff op true _ _).mp hSumR with ⟨_, _, hItR, hSemR⟩
  rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hr', _, _, rfl, hsl1', rfl⟩
  cases Option.some.inj (hsl0.symm.trans hsl0')
  cases Option.some.inj (hsl1.symm.trans hsl1')
  cases Option.some.inj (hr.symm.trans hr')
  rcases (appvSemOp_int_iff hintV).mp hSemL with ⟨ns1, hmap1, hv1⟩
  rcases (appvSemOp_int_iff hintV).mp hSemR with ⟨ns2, hmap2, hv2⟩
  cases dynVal_int_inj hv1; cases dynVal_int_inj hv2
  rcases append_eq_map hmap1 with ⟨xs1, rest1, rfl, hxs1, hrest1⟩
  rcases cons_eq_map hrest1 with ⟨_, ys1, rfl, hm1, hys1⟩; cases dynVal_int_inj hm1
  rcases append_eq_map hmap2 with ⟨xs2, rest2, rfl, hxs2, hrest2⟩
  rcases cons_eq_map hrest2 with ⟨_, ys2, rfl, hm2, hys2⟩; cases dynVal_int_inj hm2
  have hxsEq : xs1 = xs2 := map_dyn_int_eq_iff.mp (hxs1.symm.trans hxs2)
  have hysEq : ys1 = ys2 := map_dyn_int_eq_iff.mp (hys1.symm.trans hys2)
  subst hxsEq hysEq
  exact dyn_mk_eq (hmod xs1 ys1 r c)


/-! ## 3. Verified Arithmetic RARE Rewrite Rules (`60` Rules Across Int, Real, & `Reals_Ints`) -/


/-! ### 3.1 Inequality & Equality Eliminations and Normalizations (`16` Rules) -/

kit_rewrite ruleArithElimGtInt :
  pIntGt (pvar 0) (pvar 1) ↦ pNot (pIntGe (pvar 1) (pvar 0))
  by rare_prep int2 0 a 1 b; apply dyn_mk_eq; apply propext; omega

public section
kit_rewrite ruleArithElimGtReal :
  pRealGt (pvar 0) (pvar 1) ↦ pNot (pRealGe (pvar 1) (pvar 0))
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (propext (Ops.Reals.realLt_iff_not_ge y x))
end

kit_rewrite ruleArithElimLtInt :
  pIntLt (pvar 0) (pvar 1) ↦ pNot (pIntGe (pvar 0) (pvar 1))
  by rare_prep int2 0 a 1 b; apply dyn_mk_eq; apply propext; omega

kit_rewrite ruleArithElimLtReal :
  pRealLt (pvar 0) (pvar 1) ↦ pNot (pRealGe (pvar 0) (pvar 1))
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (propext (Ops.Reals.realLt_iff_not_ge x y))



@[expose] public section
kit_rewrite ruleArithElimLeqInt :
  pIntLe (pvar 0) (pvar 1) ↦ pIntGe (pvar 1) (pvar 0)
  by rare_prep int2 0 a 1 b
end



kit_rewrite ruleArithElimLeqReal :
  pRealLe (pvar 0) (pvar 1) ↦ pRealGe (pvar 1) (pvar 0)
  by rare_prep real2 0 x 1 y

kit_rewrite ruleArithElimIntGt :
  pIntGt (pvar 0) (pvar 1) ↦ pIntGe (pvar 0) (pIntAdd2 (pvar 1) (pnumx (eLit 1)))
  by rare_prep int2 0 a 1 b; apply dyn_mk_eq; apply propext; omega

kit_rewrite ruleArithElimIntLt :
  pIntLt (pvar 0) (pvar 1) ↦ pIntGe (pvar 1) (pIntAdd2 (pvar 0) (pnumx (eLit 1)))
  by rare_prep int2 0 a 1 b; apply dyn_mk_eq; apply propext; omega

kit_rewrite ruleArithLeqNorm :
  pIntLe (pvar 0) (pvar 1) ↦ pNot (pIntGe (pvar 0) (pIntAdd2 (pvar 1) (pnumx (eLit 1))))
  by rare_prep int2 0 a 1 b; apply dyn_mk_eq; apply propext; omega

kit_rewrite ruleArithGeqTighten :
  pNot (pIntGe (pvar 0) (pvar 1)) ↦ pIntGe (pvar 1) (pIntAdd2 (pvar 0) (pnumx (eLit 1)))
  by rare_prep int2 0 a 1 b; apply dyn_mk_eq; apply propext; omega

kit_rewrite ruleArithGeqNorm1Int :
  pIntGe (pvar 0) (pvar 1) ↦ pIntGe (pIntSub (pvar 0) (pvar 1)) (pnumx (eLit 0))
  by rare_prep int2 0 a 1 b; apply dyn_mk_eq; apply propext; omega

kit_rewrite ruleArithGeqNorm1Real :
  pRealGe (pvar 0) (pvar 1) ↦ pRealGe (pRealSub (pvar 0) (pvar 1)) pRealZero
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (propext Lean.Grind.OrderedAdd.sub_nonneg_iff.symm)

kit_rewrite ruleArithGeqNorm2Int :
  pIntGe (pvar 0) (pvar 1) ↦ pIntLe (pIntNeg (pvar 0)) (pIntNeg (pvar 1))
  by rare_prep int2 0 a 1 b; apply dyn_mk_eq; apply propext; omega

kit_rewrite ruleArithGeqNorm2Real :
  pRealGe (pvar 0) (pvar 1) ↦ pRealLe (pRealNeg (pvar 0)) (pRealNeg (pvar 1))
  by
    rare_prep real2 0 x 1 y; apply dyn_mk_eq; apply propext
    rw [Lean.Grind.OrderedAdd.neg_le_iff, Lean.Grind.AddCommGroup.neg_neg]

kit_rewrite ruleArithEqElimInt :
  pEq (pvar 0) (pvar 1) ↦ pAnd2 (pIntGe (pvar 0) (pvar 1)) (pIntLe (pvar 0) (pvar 1))
    with [gInt 0, gInt 1]
  by
    intro tm si hg _ vL vR hL hR _
    rcases sg_gInt.mp (hg _ (List.mem_cons_self ..)) with ⟨x, hx⟩
    rcases sg_gInt.mp (hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with ⟨y, hy⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx, hy] at eL eR
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext; omega

kit_rewrite ruleArithEqElimReal :
  pEq (pvar 0) (pvar 1) ↦ pAnd2 (pRealGe (pvar 0) (pvar 1)) (pRealLe (pvar 0) (pvar 1))
    with [gReal 0, gReal 1]
  by
    intro tm si hg _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases sg_gReal.mp (hg _ (List.mem_cons_self ..)) with ⟨x, hx⟩
    rcases sg_gReal.mp (hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with ⟨y, hy⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx, hy] at eL eR
    eval_pat_simp; rw [← eL, ← eR]
    exact dyn_mk_eq (propext ⟨fun h => ⟨h ▸ Std.le_refl _, h ▸ Std.le_refl _⟩,
      fun ⟨h1, h2⟩ => Std.le_antisymm h2 h1⟩)

/-! ### 3.2 Absolute Value, ITE-Lifting, and Min/Max Rewrites (`16` Rules) -/

kit_rewrite ruleArithAbsEqInt :
  pEq (pIntAbs (pvar 0)) (pIntAbs (pvar 1)) ↦
    pOr2 (pEq (pvar 0) (pvar 1)) (pEq (pvar 0) (pIntNeg (pvar 1)))
  by
    rare_prep int2 0 x 1 y; apply dyn_mk_eq; apply propext
    rw [Ops.Ints.intAbs_eq_ite, Ops.Ints.intAbs_eq_ite]; omega

kit_rewrite ruleArithAbsEqReal :
  pEq (pRealAbs (pvar 0)) (pRealAbs (pvar 1)) ↦
    pOr2 (pEq (pvar 0) (pvar 1)) (pEq (pvar 0) (pRealNeg (pvar 1)))
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (propext (realAbs_eq_iff x y))

public section
kit_rewrite ruleArithAbsIntGt :
  pIntGt (pIntAbs (pvar 0)) (pIntAbs (pvar 1)) ↦
    pIte (pIntGe (pvar 0) (pnumx (eLit 0)))
      (pIte (pIntGe (pvar 1) (pnumx (eLit 0)))
        (pIntGt (pvar 0) (pvar 1))
        (pIntGt (pvar 0) (pIntNeg (pvar 1))))
      (pIte (pIntGe (pvar 1) (pnumx (eLit 0)))
        (pIntGt (pIntNeg (pvar 0)) (pvar 1))
        (pIntGt (pIntNeg (pvar 0)) (pIntNeg (pvar 1))))
  by
    rare_prep int2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : (0 : Int) ≤ x <;> by_cases h1 : (0 : Int) ≤ y <;>
      by_cases hn0 : x < 0 <;> by_cases hn1 : y < 0 <;>
      simp only [Ops.Core.smtIte, Ops.Ints.intAbs_eq_ite, h0, h1, hn0, hn1, ↓reduceIte] <;> omega
end

kit_rewrite ruleArithAbsRealGt :
  pRealGt (pRealAbs (pvar 0)) (pRealAbs (pvar 1)) ↦
    pIte (pRealGe (pvar 0) pRealZero)
      (pIte (pRealGe (pvar 1) pRealZero)
        (pRealGt (pvar 0) (pvar 1))
        (pRealGt (pvar 0) (pRealNeg (pvar 1))))
      (pIte (pRealGe (pvar 1) pRealZero)
        (pRealGt (pRealNeg (pvar 0)) (pvar 1))
        (pRealGt (pRealNeg (pvar 0)) (pRealNeg (pvar 1))))
  by
    rare_prep real2 0 x 1 y; apply dyn_mk_eq
    by_cases h0 : 0 ≤ x <;> by_cases h1 : 0 ≤ y <;>
      simp only [Ops.Reals.realAbs, Ops.Core.smtIte, h0, h1, ↓reduceIte]

kit_rewrite ruleArithGeqIteLiftInt :
  pIntGe (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pvar 0) (pIntGe (pvar 1) (pvar 3)) (pIntGe (pvar 2) (pvar 3))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind multi si bool 0 c eR int 1 x eR int 2 y eR int 3 a eR
    eval_pat_simp_core; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases hc : c <;> simp only [Ops.Core.smtIte, hc, ↓reduceIte]

kit_rewrite ruleArithGeqIteLiftReal :
  pRealGe (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pvar 0) (pRealGe (pvar 1) (pvar 3)) (pRealGe (pvar 2) (pvar 3))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind multi si bool 0 c eR real 1 x eR real 2 y eR real 3 a eR
    eval_pat_simp_core; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases hc : c <;> simp only [Ops.Core.smtIte, hc, ↓reduceIte]

kit_rewrite ruleArithLeqIteLiftInt :
  pIntLe (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pvar 0) (pIntLe (pvar 1) (pvar 3)) (pIntLe (pvar 2) (pvar 3))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind multi si bool 0 c eR int 1 x eR int 2 y eR int 3 a eR
    eval_pat_simp_core; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases hc : c <;> simp only [Ops.Core.smtIte, hc, ↓reduceIte]

kit_rewrite ruleArithLeqIteLiftReal :
  pRealLe (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pvar 0) (pRealLe (pvar 1) (pvar 3)) (pRealLe (pvar 2) (pvar 3))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind multi si bool 0 c eR real 1 x eR real 2 y eR real 3 a eR
    eval_pat_simp_core; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases hc : c <;> simp only [Ops.Core.smtIte, hc, ↓reduceIte]

kit_rewrite ruleArithMaxGeq1Int :
  pIntGe (pIte (pIntGe (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 0) ↦ pTrue
  by
    rare_prep int2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : y ≤ x <;> simp only [Ops.Core.smtIte, h0, ↓reduceIte] <;>
      exact ⟨fun _ => trivial, fun _ => by omega⟩

kit_rewrite ruleArithMaxGeq1Real :
  pRealGe (pIte (pRealGe (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 0) ↦ pTrue
  by
    rare_prep real2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : y ≤ x <;> simp only [Ops.Core.smtIte, h0, ↓reduceIte]
    · exact ⟨fun _ => trivial, fun _ => Std.le_refl _⟩
    · exact ⟨fun _ => trivial, fun _ =>
        Lean.Grind.Preorder.le_of_lt (Lean.Grind.LinearOrder.lt_of_not_le h0)⟩

kit_rewrite ruleArithMaxGeq2Int :
  pIntGe (pIte (pIntGe (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 1) ↦ pTrue
  by
    rare_prep int2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : y ≤ x <;> simp only [Ops.Core.smtIte, h0, ↓reduceIte] <;>
      exact ⟨fun _ => trivial, fun _ => by omega⟩

kit_rewrite ruleArithMaxGeq2Real :
  pRealGe (pIte (pRealGe (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 1) ↦ pTrue
  by
    rare_prep real2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : y ≤ x <;> simp only [Ops.Core.smtIte, h0, ↓reduceIte]
    exact ⟨fun _ => trivial, fun _ => Std.le_refl _⟩

kit_rewrite ruleArithMinLt1Int :
  pIntLe (pIte (pIntLt (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 0) ↦ pTrue
  by
    rare_prep int2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : x < y <;> simp only [Ops.Core.smtIte, h0, ↓reduceIte] <;>
      exact ⟨fun _ => trivial, fun _ => by omega⟩

kit_rewrite ruleArithMinLt1Real :
  pRealLe (pIte (pRealLt (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 0) ↦ pTrue
  by
    rare_prep real2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : x < y <;> simp only [Ops.Core.smtIte, h0, ↓reduceIte]
    · exact ⟨fun _ => trivial, fun _ => Std.le_refl _⟩
    · refine ⟨fun _ => trivial, fun _ => ?_⟩
      cases Std.le_total (a := x) (b := y) with
      | inl hle =>
        by_cases heq' : x = y
        · rw [heq']; exact Std.le_refl _
        · exact absurd ((Std.LawfulOrderLT.lt_iff _ _).mpr
            ⟨hle, fun h => heq' (Std.le_antisymm hle h)⟩) h0
      | inr hle => exact hle

kit_rewrite ruleArithMinLt2Int :
  pIntLe (pIte (pIntLt (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 1) ↦ pTrue
  by
    rare_prep int2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : x < y <;> simp only [Ops.Core.smtIte, h0, ↓reduceIte] <;>
      exact ⟨fun _ => trivial, fun _ => by omega⟩

kit_rewrite ruleArithMinLt2Real :
  pRealLe (pIte (pRealLt (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 1) ↦ pTrue
  by
    rare_prep real2 0 x 1 y; apply dyn_mk_eq; apply propext
    by_cases h0 : x < y <;> simp only [Ops.Core.smtIte, h0, ↓reduceIte]
    · exact ⟨fun _ => trivial, fun _ => Lean.Grind.Preorder.le_of_lt h0⟩
    · exact ⟨fun _ => trivial, fun _ => Std.le_refl _⟩

/-! ### 3.3 Total Division, Modulo, and Divisibility Rewrites (`16` Rules) -/

kit_rewrite ruleArithIntDivTotal :
  [pEq (pEq (pvar 1) (pnumx (eLit 0))) pFalse] ⊢
    pIntDiv (pvar 0) (pvar 1) ↦ pIntDivTotal (pvar 0) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    have hne : b ≠ 0 := of_eq_false hvp
    simp only [Ops.Ints.intDivTotal, hne, ↓reduceIte]

kit_rewrite ruleArithIntDivTotalOne :
  pIntDivTotal (pvar 0) (pnumx (eLit 1)) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 a; apply dyn_mk_eq; simp [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]

kit_rewrite ruleArithIntDivTotalZero :
  pIntDivTotal (pvar 0) (pnumx (eLit 0)) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_prep int1 0 a; apply dyn_mk_eq; simp [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]

kit_rewrite ruleArithDivTotalZeroInt :
  pIntDivTotal (pnumx (eLit 0)) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_prep int1 0 a; apply dyn_mk_eq; simp [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]

kit_rewrite ruleArithIntDivTotalNeg :
  [pEq (pIntLt (pvar 1) (pnumx (eLit 0))) pTrue] ⊢
    pIntDivTotal (pvar 0) (pvar 1) ↦ pIntNeg (pIntDivTotal (pvar 0) (pIntNeg (pvar 1)))
  by
    rare_prep int2 0 a 1 b; apply dyn_mk_eq
    rw [Ops.Ints.intDivTotal_eq_ediv, Ops.Ints.intDivTotal_eq_ediv,
        int_ediv_eq, int_ediv_eq, Int.ediv_neg, Int.neg_neg]

kit_rewrite ruleArithIntModTotal :
  [pEq (pEq (pvar 1) (pnumx (eLit 0))) pFalse] ⊢
    pIntMod (pvar 0) (pvar 1) ↦ pIntModTotal (pvar 0) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    have hne : b ≠ 0 := of_eq_false hvp
    simp only [Ops.Ints.intModTotal, hne, ↓reduceIte]

kit_rewrite ruleArithIntModTotalOne :
  pIntModTotal (pvar 0) (pnumx (eLit 1)) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_prep int1 0 a; apply dyn_mk_eq; simp [Ops.Ints.intModTotal_eq_emod, int_emod_eq]

kit_rewrite ruleArithIntModTotalZero :
  pIntModTotal (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 a; apply dyn_mk_eq; simp [Ops.Ints.intModTotal_eq_emod, int_emod_eq]

kit_rewrite ruleArithIntModTotalNeg :
  [pEq (pIntLt (pvar 1) (pnumx (eLit 0))) pTrue] ⊢
    pIntModTotal (pvar 0) (pvar 1) ↦ pIntModTotal (pvar 0) (pIntNeg (pvar 1))
  by
    rare_prep int2 0 a 1 b; apply dyn_mk_eq
    rw [Ops.Ints.intModTotal_eq_emod, Ops.Ints.intModTotal_eq_emod,
        int_emod_eq, int_emod_eq, Int.emod_neg]

kit_rewrite ruleArithModOverMod1 :
  [pEq (pEq (pvar 0) (pnumx (eLit 0))) pFalse] ⊢
    pIntModTotal (pIntModTotal (pvar 1) (pvar 0)) (pvar 0) ↦ pIntModTotal (pvar 1) (pvar 0)
  by rare_prep int2 1 r 0 c; apply dyn_mk_eq; simp [Ops.Ints.intModTotal_eq_emod, int_emod_eq]



@[expose] public section
kit_rewrite ruleArithModOverMod :
  [pEq (pEq (pvar 0) (pnumx (eLit 0))) pFalse] ⊢
    pIntModTotal (pIntAddV [plist 0, pIntModTotal (pvar 1) (pvar 0), plist 1] true) (pvar 0) ↦
      pIntModTotal (pIntAddV [plist 0, pvar 1, plist 1] true) (pvar 0)
  by exact sound_int_mod_over_mod_v (.inl rfl) int_mod_over_mod_add



kit_rewrite ruleArithModOverModMult :
  [pEq (pEq (pvar 0) (pnumx (eLit 0))) pFalse] ⊢
    pIntModTotal (pIntMulV [plist 0, pIntModTotal (pvar 1) (pvar 0), plist 1] true) (pvar 0) ↦
      pIntModTotal (pIntMulV [plist 0, pvar 1, plist 1] true) (pvar 0)
  by exact sound_int_mod_over_mod_v (.inr rfl) int_mod_over_mod_mul

kit_rewrite ruleArithDivisibleElim :
  pEq (pIntMod (pvar 0) (pnum 1)) (pnumx (eLit 0)) ↦
    pEq (pIntModTotal (pvar 0) (pnum 1)) (pnumx (eLit 0))
    with [gLitPos 1]
  by
    intro tm si hg _ vL vR hL hR _
    have hg1 := hg _ (List.mem_cons_self ..)
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind int2 si 1 c 0 a eL
    have hpos : 0 < c := sg_gLitPos_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eL, ← eR]
    have hne : c ≠ 0 := by omega
    simp only [Ops.Ints.intModTotal, hne, ↓reduceIte]
end

kit_rewrite ruleArithRealDivTotal :
  [pEq (pEq (pvar 1) pRealZero) pFalse] ⊢
    pRealDiv (pvar 0) (pvar 1) ↦ pRealDivTotal (pvar 0) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    have hne : y ≠ 0 := of_eq_false hvp
    simp only [hne, ↓reduceIte]

kit_rewrite ruleArithDivTotalZeroReal :
  pRealDivTotal (pvar 0) pRealZero ↦ pRealZero with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq Lean.Grind.Field.div_zero

kit_rewrite ruleArithRealDivTotalOne :
  pRealDivTotal (pvar 0) pRealOne ↦ pvar 0 with [gReal 0]
  by
    rare_prep real1 0 x; apply dyn_mk_eq
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_one, Lean.Grind.Semiring.mul_one]

/-! ### 3.4 `Reals_Ints` Casting, Floor, Integrality, and Conflict Rewrites (`12` Rules) -/

kit_rewrite ruleArithToIntElimToReal :
  pToInt (pToReal (pvar 0)) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 n; exact dyn_mk_eq (RealField.floor_ofInt n)

public section
kit_rewrite ruleArithToIntElim :
  [pEq (pIntLt (pnumx (eLit 0)) (pvar 1)) pTrue] ⊢
    pToInt (pRealDivTotal (pToReal (pvar 0)) (pToReal (pvar 1))) ↦
      pIntDivTotal (pvar 0) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind int2 si 0 x 1 y eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    exact dyn_mk_eq (toInt_divTotal_toReal x (of_eq_true hvp))
end

kit_rewrite ruleArithToIntAddToReal :
  pToInt (pRealAdd2 (pvar 0) (pToReal (pvar 1))) ↦
    pIntAdd2 (pToInt (pvar 0)) (pvar 1)
  by rare_prep intReal 1 n 0 x; exact dyn_mk_eq (RealField.floor_add_ofInt x n)

kit_rewrite ruleArithIsIntToReal :
  pIsInt (pToReal (pvar 0)) ↦ pTrue
  by
    rare_prep int1 0 n; apply dyn_mk_eq; apply propext
    exact ⟨fun _ => trivial, fun _ => RealField.isInt_ofInt n⟩

kit_rewrite ruleArithDivElimToReal1 :
  [pEq (pEq (pvar 1) pRealZero) pFalse] ⊢
    pRealDiv (pToReal (pvar 0)) (pvar 1) ↦ pRealDivTotal (pToReal (pvar 0)) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind intReal si 0 n 1 y eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    have hne : y ≠ 0 := of_eq_false hvp
    simp only [hne, ↓reduceIte]

kit_rewrite ruleArithDivElimToReal2 :
  [pEq (pEq (pvar 1) (pnumx (eLit 0))) pFalse] ⊢
    pRealDiv (pvar 0) (pToReal (pvar 1)) ↦ pRealDivTotal (pvar 0) (pToReal (pvar 1))
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind intReal si 1 n 0 x eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    have hneR : RealField.ofInt (R := tm.R) n ≠ 0 :=
      RealField.ofInt_ne_zero_iff.mpr (of_eq_false hvp)
    simp only [hneR, ↓reduceIte]



@[expose] public section
kit_rewrite ruleArithIntEqConflict :
  [pEq (pEq (pToReal (pToInt (pvar 1))) (pvar 1)) pFalse] ⊢
    pEq (pToReal (pvar 0)) (pvar 1) ↦ pFalse
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind intReal si 0 n 1 c eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    have hni : ¬ (RealField.ofInt (RealField.floor c) = c) := of_eq_false hvp
    exact dyn_mk_eq (propext ⟨fun heqR => hni (by rw [← heqR, RealField.floor_ofInt]), False.elim⟩)
end



kit_rewrite ruleArithIntEqConflictSymm :
  [pEq (pEq (pToReal (pToInt (pvar 1))) (pvar 1)) pFalse] ⊢
    pEq (pvar 1) (pToReal (pvar 0)) ↦ pFalse
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind multi si int 0 n eL real 1 c eP
    eval_pat_simp_core; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    have hni : ¬ (RealField.ofInt (RealField.floor c) = c) := of_eq_false hvp
    exact dyn_mk_eq (propext ⟨fun heqR => hni (by rw [heqR, RealField.floor_ofInt]), False.elim⟩)

public section
kit_rewrite ruleArithIntGeqTighten :
  [pEq (pEq (pToReal (pToInt (pvar 1))) (pvar 1)) pFalse] ⊢
    pRealGe (pToReal (pvar 0)) (pvar 1) ↦
      pIntGe (pvar 0) (pIntAdd2 (pToInt (pvar 1)) (pnumx (eLit 1)))
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind intReal si 0 n 1 c eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    dsimp only at hvp
    have hni : ¬ (RealField.ofInt (RealField.floor c) = c) := of_eq_false hvp
    apply dyn_mk_eq; apply propext
    constructor
    · intro hge
      have hfl := RealField.floor_le_self c
      have hlt : RealField.ofInt (RealField.floor c) < c :=
        (Std.LawfulOrderLT.lt_iff _ _).mpr ⟨hfl, fun h => hni (Std.le_antisymm hfl h)⟩
      have hltInt := RealField.ofInt_lt_iff.mp (Lean.Grind.Preorder.lt_of_lt_of_le hlt hge)
      omega
    · intro hge
      have hlt := RealField.lt_floor_add_one_self c
      have hleR := (RealField.ofInt_le_iff (R := tm.R)).mpr hge
      exact Lean.Grind.Preorder.le_of_lt (Lean.Grind.Preorder.lt_of_lt_of_le hlt hleR)
end

kit_rewrite ruleArithToRealEq :
  pEq (pToReal (pvar 0)) (pToReal (pvar 1)) ↦ pEq (pvar 0) (pvar 1)
  by rare_prep int2 0 a 1 b; exact dyn_mk_eq (propext RealField.ofInt_inj)

kit_rewrite ruleArithToRealLe :
  pRealLe (pToReal (pvar 0)) (pToReal (pvar 1)) ↦ pIntLe (pvar 0) (pvar 1)
  by rare_prep int2 0 a 1 b; exact dyn_mk_eq (propext RealField.ofInt_le_iff)

kit_rewrite ruleArithToRealLt :
  pRealLt (pToReal (pvar 0)) (pToReal (pvar 1)) ↦ pIntLt (pvar 0) (pvar 1)
  by rare_prep int2 0 a 1 b; exact dyn_mk_eq (propext RealField.ofInt_lt_iff)

/-! ## 4. Verified `arith_reduction` Schemas (`15` `VerifiedRule`s) -/

kit_step schemaArithRedIntAbs :
  pEq (pIntAbs (pvar 0))
    (pIte (pIntLt (pvar 0) (pnumx (eLit 0))) (pIntNeg (pvar 0)) (pvar 0))
  by
    rare_prep stepInt1 0 u
    by_cases hu : u < 0 <;> simp only [Ops.Core.smtIte, Ops.Ints.intAbs_eq_ite, hu, ↓reduceIte]

kit_step schemaArithRedRealAbs :
  pEq (pRealAbs (pvar 0))
    (pIte (pRealLt (pvar 0) pRealZero) (pRealNeg (pvar 0)) (pvar 0))
  by rare_prep stepReal1 0 x; exact realAbs_eq_smtIte_lt x

kit_step schemaArithRedIntDiv :
  pEq (pIntDiv (pvar 0) (pvar 1))
    (pIte (pEq (pvar 1) (pnumx (eLit 0)))
      (pIntDivByZero (pvar 0))
      (pIntDivTotal (pvar 0) (pvar 1)))
  by
    rare_prep stepInt2 0 a 1 b
    by_cases hb : b = 0 <;> simp only [Ops.Core.smtIte, Ops.Ints.intDivTotal, hb, ↓reduceIte]

kit_step schemaArithRedIntMod :
  pEq (pIntMod (pvar 0) (pvar 1))
    (pIte (pEq (pvar 1) (pnumx (eLit 0)))
      (pModByZero (pvar 0))
      (pIntModTotal (pvar 0) (pvar 1)))
  by
    rare_prep stepInt2 0 a 1 b
    by_cases hb : b = 0 <;> simp only [Ops.Core.smtIte, Ops.Ints.intModTotal, hb, ↓reduceIte]

kit_step schemaArithRedRealDiv :
  pEq (pRealDiv (pvar 0) (pvar 1))
    (pIte (pEq (pvar 1) pRealZero)
      (pRealDivByZero (pvar 0))
      (pRealDivTotal (pvar 0) (pvar 1)))
  by rare_prep stepReal2 0 x 1 y; trivial



@[expose] public section
kit_step schemaArithRedIsInt :
  pEq (pIsInt (pvar 0)) (pEq (pToReal (pToInt (pvar 0))) (pvar 0))
  by rare_prep stepReal1 0 x; trivial



kit_step schemaArithRedToInt :
  pAnd2
    (pEq (pToInt (pvar 0)) (pPurify (pToInt (pvar 0))))
    (pAnd2
      (pRealLe (pToReal (pPurify (pToInt (pvar 0)))) (pvar 0))
      (pRealLt (pvar 0) (pRealAdd2 (pToReal (pPurify (pToInt (pvar 0)))) pRealOne)))
  by
    rare_prep stepReal1 0 x
    exact ⟨trivial, RealField.floor_le_self x, RealField.lt_floor_self_add_one x⟩

kit_step schemaArithRedIntLog2 :
  pAnd2
    (pEq (pIntLog2 (pvar 0)) (pPurify (pIntLog2 (pvar 0))))
    (pAnd2
      (pImp (pIntLt (pnumx (eLit 0)) (pvar 0))
        (pAnd2
          (pIntLe (pIntPow2 (pPurify (pIntLog2 (pvar 0)))) (pvar 0))
          (pIntLt (pvar 0)
            (pIntPow2 (pIntAdd2 (pPurify (pIntLog2 (pvar 0))) (pnumx (eLit 1)))))))
      (pImp (pNot (pIntLt (pnumx (eLit 0)) (pvar 0)))
        (pEq (pPurify (pIntLog2 (pvar 0))) (pnumx (eLit 0)))))
  by
    rare_prep stepInt1 0 u
    have hb := int_log2_reduction_bounds u
    exact ⟨trivial, hb.1, hb.2⟩
end

kit_step schemaArithRedDivTotalPos :
  pAnd2
    (pEq (pIntDivTotal (pvar 0) (pnum 1)) (pPurify (pIntDivTotal (pvar 0) (pnum 1))))
    (pAnd2
      (pIntLe (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1)))) (pvar 0))
      (pIntLt (pvar 0)
        (pIntMul2 (pnum 1)
          (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pnum 1))) (pnumx (eLit 1))))))
    with [gLitPos 1]
  by
    intro tm si hg _ _ hc
    have hg1 := hg _ (List.mem_cons_self ..)
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    rare_bind int2 si 1 c 0 u eC
    have hpos : 0 < c := sg_gLitPos_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eC]
    exact ⟨trivial, int_divTotal_bounds_pos u c hpos⟩

kit_step schemaArithRedDivTotalNegOp :
  pAnd2
    (pEq (pIntDivTotal (pvar 0) (pnum 1)) (pPurify (pIntDivTotal (pvar 0) (pnum 1))))
    (pAnd2
      (pIntLe (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1)))) (pvar 0))
      (pIntLt (pvar 0)
        (pIntMul2 (pnum 1)
          (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pnum 1))) pIntNegOneOp))))
    with [gLitNeg 1]
  by
    intro tm si hg _ _ hc
    have hg1 := hg _ (List.mem_cons_self ..)
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    rare_bind int2 si 1 c 0 u eC
    have hneg : c < 0 := sg_gLitNeg_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eC]
    exact ⟨trivial, int_divTotal_bounds_neg u c hneg⟩

public section
kit_step schemaArithRedDivTotalNegLit :
  [pEq (pIntAdd2 (pnum 2) (pnumx (eLit 1))) (pnumx (eLit 0))] ⊢
    pAnd2
      (pEq (pIntDivTotal (pvar 0) (pnum 1)) (pPurify (pIntDivTotal (pvar 0) (pnum 1))))
      (pAnd2
        (pIntLe (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1)))) (pvar 0))
        (pIntLt (pvar 0)
          (pIntMul2 (pnum 1)
            (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pnum 1))) (pnum 2)))))
    with [gLitNeg 1]
  by
    intro tm si hg hp _ hc
    have hg1 := hg _ (List.mem_cons_self ..)
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    rare_bind multi si int 1 c eC int 0 u eC int 2 m eP
    have hneg : c < 0 := sg_gLitNeg_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp_core; rw [← eP] at hvp; rw [← eC]
    dsimp only at hvp
    have hmEq : m = -1 := by omega
    subst hmEq
    exact ⟨trivial, int_divTotal_bounds_neg u c hneg⟩
end

kit_step schemaArithRedDivTotalSym :
  pAnd2
    (pEq (pIntDivTotal (pvar 0) (pvar 1)) (pPurify (pIntDivTotal (pvar 0) (pvar 1))))
    (pAnd2
      (pImp (pIntLt (pnumx (eLit 0)) (pvar 1))
        (pAnd2
          (pIntLe (pIntMul2 (pvar 1) (pPurify (pIntDivTotal (pvar 0) (pvar 1)))) (pvar 0))
          (pIntLt (pvar 0)
            (pIntMul2 (pvar 1)
              (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pvar 1))) (pnumx (eLit 1)))))))
      (pImp (pIntLt (pvar 1) (pnumx (eLit 0)))
        (pAnd2
          (pIntLe (pIntMul2 (pvar 1) (pPurify (pIntDivTotal (pvar 0) (pvar 1)))) (pvar 0))
          (pIntLt (pvar 0)
            (pIntMul2 (pvar 1)
              (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pvar 1))) pIntNegOneOp))))))
  by
    rare_prep stepInt2 0 u 1 v
    exact ⟨trivial, int_divTotal_bounds_pos u v, int_divTotal_bounds_neg u v⟩

kit_step schemaArithRedModTotalPos :
  pAnd2
    (pEq (pIntModTotal (pvar 0) (pnum 1))
      (pIntSub (pvar 0) (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1))))))
    (pAnd2
      (pIntLe (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1)))) (pvar 0))
      (pIntLt (pvar 0)
        (pIntMul2 (pnum 1)
          (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pnum 1))) (pnumx (eLit 1))))))
    with [gLitPos 1]
  by
    intro tm si hg _ _ hc
    have hg1 := hg _ (List.mem_cons_self ..)
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    rare_bind int2 si 1 c 0 u eC
    have hpos : 0 < c := sg_gLitPos_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eC]
    exact ⟨int_modTotal_eq_sub_mul_divTotal u c, int_divTotal_bounds_pos u c hpos⟩

kit_step schemaArithRedModTotalNegOp :
  pAnd2
    (pEq (pIntModTotal (pvar 0) (pnum 1))
      (pIntSub (pvar 0) (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1))))))
    (pAnd2
      (pIntLe (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1)))) (pvar 0))
      (pIntLt (pvar 0)
        (pIntMul2 (pnum 1)
          (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pnum 1))) pIntNegOneOp))))
    with [gLitNeg 1]
  by
    intro tm si hg _ _ hc
    have hg1 := hg _ (List.mem_cons_self ..)
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    rare_bind int2 si 1 c 0 u eC
    have hneg : c < 0 := sg_gLitNeg_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eC]
    exact ⟨int_modTotal_eq_sub_mul_divTotal u c, int_divTotal_bounds_neg u c hneg⟩

public section
kit_step schemaArithRedModTotalSym :
  pAnd2
    (pEq (pIntModTotal (pvar 0) (pvar 1))
      (pIntSub (pvar 0) (pIntMul2 (pvar 1) (pPurify (pIntDivTotal (pvar 0) (pvar 1))))))
    (pAnd2
      (pImp (pIntLt (pnumx (eLit 0)) (pvar 1))
        (pAnd2
          (pIntLe (pIntMul2 (pvar 1) (pPurify (pIntDivTotal (pvar 0) (pvar 1)))) (pvar 0))
          (pIntLt (pvar 0)
            (pIntMul2 (pvar 1)
              (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pvar 1))) (pnumx (eLit 1)))))))
      (pImp (pIntLt (pvar 1) (pnumx (eLit 0)))
        (pAnd2
          (pIntLe (pIntMul2 (pvar 1) (pPurify (pIntDivTotal (pvar 0) (pvar 1)))) (pvar 0))
          (pIntLt (pvar 0)
            (pIntMul2 (pvar 1)
              (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pvar 1))) pIntNegOneOp))))))
  by
    rare_prep stepInt2 0 u 1 v
    exact ⟨int_modTotal_eq_sub_mul_divTotal u v,
      int_divTotal_bounds_pos u v, int_divTotal_bounds_neg u v⟩
end

/-! ## 5. Bundled Rule Lists & Deterministic `"CPCR"` ROM Packaging -/

public section
/-- All 60 verified arithmetic RARE rewrite rules (`VerifiedRewriteRule`). -/
def arithRewriteRules : List VerifiedRewriteRule :=
  [ ruleArithElimGtInt, ruleArithElimGtReal
  , ruleArithElimLtInt, ruleArithElimLtReal
  , ruleArithElimLeqInt, ruleArithElimLeqReal
  , ruleArithElimIntGt, ruleArithElimIntLt
  , ruleArithLeqNorm, ruleArithGeqTighten
  , ruleArithGeqNorm1Int, ruleArithGeqNorm1Real
  , ruleArithGeqNorm2Int, ruleArithGeqNorm2Real
  , ruleArithEqElimInt, ruleArithEqElimReal
  , ruleArithAbsEqInt, ruleArithAbsEqReal
  , ruleArithAbsIntGt, ruleArithAbsRealGt
  , ruleArithGeqIteLiftInt, ruleArithGeqIteLiftReal
  , ruleArithLeqIteLiftInt, ruleArithLeqIteLiftReal
  , ruleArithMaxGeq1Int, ruleArithMaxGeq1Real
  , ruleArithMaxGeq2Int, ruleArithMaxGeq2Real
  , ruleArithMinLt1Int, ruleArithMinLt1Real
  , ruleArithMinLt2Int, ruleArithMinLt2Real
  , ruleArithIntDivTotal, ruleArithIntDivTotalOne
  , ruleArithIntDivTotalZero, ruleArithDivTotalZeroInt
  , ruleArithIntDivTotalNeg, ruleArithIntModTotal
  , ruleArithIntModTotalOne, ruleArithIntModTotalZero
  , ruleArithIntModTotalNeg, ruleArithModOverMod1
  , ruleArithModOverMod, ruleArithModOverModMult
  , ruleArithDivisibleElim, ruleArithRealDivTotal
  , ruleArithDivTotalZeroReal, ruleArithRealDivTotalOne
  , ruleArithToIntElimToReal, ruleArithToIntElim
  , ruleArithToIntAddToReal, ruleArithIsIntToReal
  , ruleArithDivElimToReal1, ruleArithDivElimToReal2
  , ruleArithIntEqConflict, ruleArithIntEqConflictSymm
  , ruleArithIntGeqTighten, ruleArithToRealEq
  , ruleArithToRealLe, ruleArithToRealLt ]

/-- All 15 verified `arith_reduction` schemas (`VerifiedRule`). -/
def arithReductionSchemas : List VerifiedRule :=
  [ schemaArithRedIntAbs, schemaArithRedRealAbs
  , schemaArithRedIntDiv, schemaArithRedIntMod, schemaArithRedRealDiv
  , schemaArithRedIsInt, schemaArithRedToInt, schemaArithRedIntLog2
  , schemaArithRedDivTotalPos, schemaArithRedDivTotalNegOp
  , schemaArithRedDivTotalNegLit, schemaArithRedDivTotalSym
  , schemaArithRedModTotalPos, schemaArithRedModTotalNegOp, schemaArithRedModTotalSym ]

/-- Complete `Cpc.Rare.Lib.Arith` verified rule table (`75` rules: `60` rewrites + `15` schemas). -/
def arithVerifiedRules : List VerifiedRule :=
  [ toVerifiedRule ruleArithElimGtInt, toVerifiedRule ruleArithElimGtReal
  , toVerifiedRule ruleArithElimLtInt, toVerifiedRule ruleArithElimLtReal
  , toVerifiedRule ruleArithElimLeqInt, toVerifiedRule ruleArithElimLeqReal
  , toVerifiedRule ruleArithElimIntGt, toVerifiedRule ruleArithElimIntLt
  , toVerifiedRule ruleArithLeqNorm, toVerifiedRule ruleArithGeqTighten
  , toVerifiedRule ruleArithGeqNorm1Int, toVerifiedRule ruleArithGeqNorm1Real
  , toVerifiedRule ruleArithGeqNorm2Int, toVerifiedRule ruleArithGeqNorm2Real
  , toVerifiedRule ruleArithEqElimInt, toVerifiedRule ruleArithEqElimReal
  , toVerifiedRule ruleArithAbsEqInt, toVerifiedRule ruleArithAbsEqReal
  , toVerifiedRule ruleArithAbsIntGt, toVerifiedRule ruleArithAbsRealGt
  , toVerifiedRule ruleArithGeqIteLiftInt, toVerifiedRule ruleArithGeqIteLiftReal
  , toVerifiedRule ruleArithLeqIteLiftInt, toVerifiedRule ruleArithLeqIteLiftReal
  , toVerifiedRule ruleArithMaxGeq1Int, toVerifiedRule ruleArithMaxGeq1Real
  , toVerifiedRule ruleArithMaxGeq2Int, toVerifiedRule ruleArithMaxGeq2Real
  , toVerifiedRule ruleArithMinLt1Int, toVerifiedRule ruleArithMinLt1Real
  , toVerifiedRule ruleArithMinLt2Int, toVerifiedRule ruleArithMinLt2Real
  , toVerifiedRule ruleArithIntDivTotal, toVerifiedRule ruleArithIntDivTotalOne
  , toVerifiedRule ruleArithIntDivTotalZero, toVerifiedRule ruleArithDivTotalZeroInt
  , toVerifiedRule ruleArithIntDivTotalNeg, toVerifiedRule ruleArithIntModTotal
  , toVerifiedRule ruleArithIntModTotalOne, toVerifiedRule ruleArithIntModTotalZero
  , toVerifiedRule ruleArithIntModTotalNeg, toVerifiedRule ruleArithModOverMod1
  , toVerifiedRule ruleArithModOverMod, toVerifiedRule ruleArithModOverModMult
  , toVerifiedRule ruleArithDivisibleElim, toVerifiedRule ruleArithRealDivTotal
  , toVerifiedRule ruleArithDivTotalZeroReal, toVerifiedRule ruleArithRealDivTotalOne
  , toVerifiedRule ruleArithToIntElimToReal, toVerifiedRule ruleArithToIntElim
  , toVerifiedRule ruleArithToIntAddToReal, toVerifiedRule ruleArithIsIntToReal
  , toVerifiedRule ruleArithDivElimToReal1, toVerifiedRule ruleArithDivElimToReal2
  , toVerifiedRule ruleArithIntEqConflict, toVerifiedRule ruleArithIntEqConflictSymm
  , toVerifiedRule ruleArithIntGeqTighten, toVerifiedRule ruleArithToRealEq
  , toVerifiedRule ruleArithToRealLe, toVerifiedRule ruleArithToRealLt
  ] ++ arithReductionSchemas

/-- Deterministic `"CPCR"` binary ROM compiled from `arithVerifiedRules`. -/
def arithRomBytes : ByteArray :=
  (encodeVerifiedRom arithVerifiedRules).getD ByteArray.empty

theorem arithRom_encode_isSome : (encodeVerifiedRom arithVerifiedRules).isSome = true :=
  encodeRom_isSome_of_bounded (by decide) (by decide)

/-- Semantic ROM soundness (`SemRomSound`) for `arithRomBytes` (`<= std3`). -/
theorem arithRom_sound : SemRomSound arithRomBytes :=
  encodeVerifiedRom_getD_sound arithRom_encode_isSome
end


end LeanQbe.T.Examples.Cpc.Rare.Lib.Arith
