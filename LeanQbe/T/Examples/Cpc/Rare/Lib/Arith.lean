/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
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

/-! ## 1. Arithmetic, Real, `Reals_Ints`, and Skolem Pattern Combinators -/

@[expose] public section

abbrev pIntDiv (a b : Pat) : Pat := papp .intDiv [a, b]
abbrev pIntMod (a b : Pat) : Pat := papp .intMod [a, b]
abbrev pIntDivByZero (a : Pat) : Pat := papp .intDivByZero [a]
abbrev pModByZero (a : Pat) : Pat := papp .modByZero [a]
abbrev pPurify (a : Pat) : Pat := papp .purify [a]

abbrev pToReal (a : Pat) : Pat := papp .toReal [a]
abbrev pToInt (x : Pat) : Pat := papp .toInt [x]
abbrev pIsInt (x : Pat) : Pat := papp .isInt [x]
abbrev pRealNeg (x : Pat) : Pat := papp .realNegOp [x]
abbrev pRealAbs (x : Pat) : Pat := papp .realAbs [x]
abbrev pRealDivByZero (x : Pat) : Pat := papp .realDivByZero [x]
abbrev pRealAdd2 (x y : Pat) : Pat := papp .realAdd [x, y]
abbrev pRealSub (x y : Pat) : Pat := papp .realSub [x, y]
abbrev pRealMul2 (x y : Pat) : Pat := papp .realMul [x, y]
abbrev pRealDiv (x y : Pat) : Pat := papp .realDiv [x, y]
abbrev pRealDivTotal (x y : Pat) : Pat := papp .realDivTotal [x, y]
abbrev pRealLe (x y : Pat) : Pat := papp .realLe [x, y]
abbrev pRealLt (x y : Pat) : Pat := papp .realLt [x, y]
abbrev pRealGe (x y : Pat) : Pat := papp .realGe [x, y]
abbrev pRealGt (x y : Pat) : Pat := papp .realGt [x, y]

abbrev pRealZero : Pat := papp .toReal [pnumx (eLit 0)]
abbrev pRealOne : Pat := papp .toReal [pnumx (eLit 1)]
abbrev pIntNegOneOp : Pat := papp .intNegOp [pnumx (eLit 1)]

end

/-! ## 2. Functional Pattern Evaluator & Domain Helpers (`O(|pat|)` Zero-Existential Unpacking) -/

mutual

private def isSimplePat : Pat → Bool
  | .var _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ | .const _ => true
  | .withGuard _ body => isSimplePat body
  | .app _ args => isSimplePatList args
  | .wild _ | .appv _ _ _ | .list _ => false

private def isSimplePatList : List Pat → Bool
  | [] => true
  | p :: ps => isSimplePat p && isSimplePatList ps

end

private def asIntDyn? {R : Type} {U D : Nat → Type} :
    Option (DynVal R U D) → Option (DynVal R U D)
  | some ⟨.int, z⟩ => some ⟨.int, z⟩
  | _ => none

mutual

private noncomputable def evalSimplePat? (tm : TheoryModel) (si : SemInst tm) :
    Pat → Option (DynVal tm.R tm.U tm.D)
  | .var r => si.terms r
  | .num r => asIntDyn? (si.terms r)
  | .numx e =>
    match evalExpr si.nums e with
    | some v => some ⟨.int, Int.ofNat v⟩
    | none => none
  | .bvlit rv _ => si.terms rv
  | .bvx k e1 e2 =>
    match evalBvx si.nums k e1 e2 with
    | some (w, z) => some ⟨.bv w, BitVec.ofNat w z.toNat⟩
    | none => none
  | .const c =>
    match NodeOp.ofUInt16? c with
    | some sop => if isRareConstOp sop then evalPatPureOp? tm sop [] else none
    | none => none
  | .withGuard _ body => evalSimplePat? tm si body
  | .app op args =>
    match NodeOp.ofUInt16? op, evalSimplePatList? tm si args with
    | some sop, some dvs => if isRarePureOp sop then evalPatPureOp? tm sop dvs else none
    | _, _ => none
  | .wild _ | .appv _ _ _ | .list _ => none

private noncomputable def evalSimplePatList? (tm : TheoryModel) (si : SemInst tm) :
    List Pat → Option (List (DynVal tm.R tm.U tm.D))
  | [] => some []
  | p :: ps =>
    match evalSimplePat? tm si p, evalSimplePatList? tm si ps with
    | some v, some vs => some (v :: vs)
    | _, _ => none

end

mutual

private theorem patDenotes_imp_evalSimplePat? {tm : TheoryModel} {si : SemInst tm} :
    ∀ {p : Pat} {v : DynVal tm.R tm.U tm.D},
      isSimplePat p = true → PatDenotes tm si p v → evalSimplePat? tm si p = some v
  | .var _, _, _, h => h
  | .num _, _, _, ⟨z, rfl, h⟩ => by simp [evalSimplePat?, asIntDyn?, h]
  | .numx _, _, _, ⟨n, he, rfl⟩ => by simp [evalSimplePat?, he]
  | .bvlit _ _, _, _, ⟨_, _, _, _, _, _, _, hrv, _⟩ => hrv
  | .bvx _ _ _, _, _, ⟨w, z, hb, rfl⟩ => by simp [evalSimplePat?, hb]
  | .const _, _, _, ⟨sop, hop, hc, hev⟩ => by simp [evalSimplePat?, hop, hc, hev]
  | .withGuard _ body, _, hs, ⟨_, hb⟩ => patDenotes_imp_evalSimplePat? (p := body) hs hb
  | .app _ _, _, hs, ⟨sop, dvs, hop, hp, hlist, hev⟩ => by
    have hl := patListDenotes_imp_evalSimplePatList? hs hlist
    simp [evalSimplePat?, hop, hl, hp, hev]
  | .wild _, _, hs, _ => by cases hs
  | .appv _ _ _, _, hs, _ => by cases hs
  | .list _, _, hs, _ => by cases hs

private theorem patListDenotes_imp_evalSimplePatList? {tm : TheoryModel} {si : SemInst tm} :
    ∀ {ps : List Pat} {dvs : List (DynVal tm.R tm.U tm.D)},
      isSimplePatList ps = true → PatListDenotes tm si ps dvs →
        evalSimplePatList? tm si ps = some dvs
  | [], _, _, rfl => rfl
  | p :: ps, _, hs, ⟨dv, rest, rfl, hp, hps⟩ => by
    simp only [isSimplePatList, Bool.and_eq_true] at hs
    have h1 := patDenotes_imp_evalSimplePat? hs.1 hp
    have h2 := patListDenotes_imp_evalSimplePatList? hs.2 hps
    simp [evalSimplePatList?, h1, h2]

end

private noncomputable def optApp1 {α β : Type} (f : α → Option β) : Option α → Option β
  | some a => f a
  | none => none

private noncomputable def optApp2 {α β γ : Type} (f : α → β → Option γ) :
    Option α → Option β → Option γ
  | some a, some b => f a b
  | _, _ => none

private noncomputable def optApp3 {α β γ δ : Type} (f : α → β → γ → Option δ) :
    Option α → Option β → Option γ → Option δ
  | some a, some b, some c => f a b c
  | _, _, _ => none

@[simp] private theorem optApp1_some {α β : Type} (f : α → Option β) (a : α) :
    optApp1 f (some a) = f a := rfl
@[simp] private theorem optApp1_none {α β : Type} (f : α → Option β) :
    optApp1 f none = none := rfl
@[simp] private theorem optApp2_some {α β γ : Type} (f : α → β → Option γ) (a : α) (b : β) :
    optApp2 f (some a) (some b) = f a b := rfl
@[simp] private theorem optApp2_none1 {α β γ : Type} (f : α → β → Option γ) (o2 : Option β) :
    optApp2 f none o2 = none := rfl
@[simp] private theorem optApp2_none2 {α β γ : Type} (f : α → β → Option γ) (o1 : Option α) :
    optApp2 f o1 none = none := by cases o1 <;> rfl
@[simp] private theorem optApp3_some {α β γ δ : Type} (f : α → β → γ → Option δ)
    (a : α) (b : β) (c : γ) : optApp3 f (some a) (some b) (some c) = f a b c := rfl
@[simp] private theorem optApp3_none1 {α β γ δ : Type} (f : α → β → γ → Option δ)
    (o2 : Option β) (o3 : Option γ) : optApp3 f none o2 o3 = none := rfl
@[simp] private theorem optApp3_none2 {α β γ δ : Type} (f : α → β → γ → Option δ)
    (o1 : Option α) (o3 : Option γ) : optApp3 f o1 none o3 = none := by cases o1 <;> rfl
@[simp] private theorem optApp3_none3 {α β γ δ : Type} (f : α → β → γ → Option δ)
    (o1 : Option α) (o2 : Option β) : optApp3 f o1 o2 none = none := by
  cases o1 <;> cases o2 <;> rfl

private theorem asIntDyn?_none {R : Type} {U D : Nat → Type} :
    asIntDyn? (none : Option (DynVal R U D)) = none := rfl

private theorem asIntDyn?_int {R : Type} {U D : Nat → Type} (z : Int) :
    asIntDyn? (some (⟨.int, z⟩ : DynVal R U D)) = some ⟨.int, z⟩ := rfl

private theorem asIntDyn?_ne_int {R : Type} {U D : Nat → Type} {s : SmtSort}
    (hs : s ≠ .int) (x : Value R U D s) :
    asIntDyn? (some (⟨s, x⟩ : DynVal R U D)) = none := by
  cases s <;> first | exact absurd rfl hs | rfl

private theorem dyn_mk_eq {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {a b : Value R U D σ} (h : a = b) :
    (⟨σ, a⟩ : DynVal R U D) = ⟨σ, b⟩ :=
  congrArg (Sigma.mk (β := Value R U D) σ) h

private theorem eval_papp1 {tm : TheoryModel} {si : SemInst tm} (op : NodeOp) (a : Pat) :
    evalSimplePat? tm si (papp op [a]) =
      if isRarePureOp op then
        optApp1 (fun d0 => evalPatPureOp? tm op [d0]) (evalSimplePat? tm si a)
      else none := by
  simp only [papp, evalSimplePat?, evalSimplePatList?, NodeOp.ofUInt16?_toUInt16]
  cases hop : isRarePureOp op <;> cases evalSimplePat? tm si a <;> simp [hop, optApp1]

private theorem eval_papp2 {tm : TheoryModel} {si : SemInst tm} (op : NodeOp) (a b : Pat) :
    evalSimplePat? tm si (papp op [a, b]) =
      if isRarePureOp op then
        optApp2 (fun d0 d1 => evalPatPureOp? tm op [d0, d1])
          (evalSimplePat? tm si a) (evalSimplePat? tm si b)
      else none := by
  simp only [papp, evalSimplePat?, evalSimplePatList?, NodeOp.ofUInt16?_toUInt16]
  cases hop : isRarePureOp op <;> cases evalSimplePat? tm si a <;>
    cases evalSimplePat? tm si b <;> simp [hop, optApp2]

private theorem eval_papp3 {tm : TheoryModel} {si : SemInst tm} (op : NodeOp) (a b c : Pat) :
    evalSimplePat? tm si (papp op [a, b, c]) =
      if isRarePureOp op then
        optApp3 (fun d0 d1 d2 => evalPatPureOp? tm op [d0, d1, d2])
          (evalSimplePat? tm si a) (evalSimplePat? tm si b) (evalSimplePat? tm si c)
      else none := by
  simp only [papp, evalSimplePat?, evalSimplePatList?, NodeOp.ofUInt16?_toUInt16]
  cases hop : isRarePureOp op <;> cases evalSimplePat? tm si a <;>
    cases evalSimplePat? tm si b <;> cases evalSimplePat? tm si c <;> simp [hop, optApp3]

private theorem eval_var {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    evalSimplePat? tm si (.var r) = si.terms r := rfl

private theorem eval_num {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    evalSimplePat? tm si (.num r) = asIntDyn? (si.terms r) := rfl

private theorem eval_withGuard {tm : TheoryModel} {si : SemInst tm} (g : Guard) (b : Pat) :
    evalSimplePat? tm si (.withGuard g b) = evalSimplePat? tm si b := rfl

private theorem eval_pTrue {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si pTrue = some ⟨.bool, True⟩ := rfl

private theorem eval_pFalse {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si pFalse = some ⟨.bool, False⟩ := rfl

private theorem eval_numx0 {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si (pnumx (eLit 0)) = some ⟨.int, 0⟩ := rfl

private theorem eval_numx1 {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si (pnumx (eLit 1)) = some ⟨.int, 1⟩ := rfl

private theorem castDynVal?_same {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (x : Value R U D σ) : castDynVal? σ ⟨σ, x⟩ = some x := by
  simp [castDynVal?]

private theorem castDynVal?_diff {R : Type} {U D : Nat → Type} {σ σ' : SmtSort}
    (hne : σ' ≠ σ) (x : Value R U D σ') : castDynVal? σ ⟨σ', x⟩ = none := by
  simp [castDynVal?, hne]

private theorem sg_gReal {tm : TheoryModel} {si : SemInst tm} {r : Nat} :
    SemGuardHolds tm si (gReal r) ↔ ∃ x : tm.R, si.terms r = some ⟨.real, x⟩ := by
  simp only [gReal, semGuardHolds_sort_real_iff]
  exact ⟨fun ⟨⟨s, v⟩, h, hs⟩ => by subst hs; exact ⟨v, h⟩,
    fun ⟨x, h⟩ => ⟨⟨.real, x⟩, h, rfl⟩⟩

private theorem sg_gInt {tm : TheoryModel} {si : SemInst tm} {r : Nat} :
    SemGuardHolds tm si (gInt r) ↔ ∃ x : Int, si.terms r = some ⟨.int, x⟩ := by
  simp only [gInt, semGuardHolds_sort_int_iff]
  exact ⟨fun ⟨⟨s, v⟩, h, hs⟩ => by subst hs; exact ⟨v, h⟩,
    fun ⟨x, h⟩ => ⟨⟨.int, x⟩, h, rfl⟩⟩

private theorem sg_gLitPos_int {tm : TheoryModel} {si : SemInst tm} {r : Nat} {c : Int}
    (hr : si.terms r = some ⟨.int, c⟩) :
    SemGuardHolds tm si (gLitPos r) → 0 < c := by
  simp only [gLitPos, semGuardHolds_glit_iff, hr, Option.some.injEq,
    SemLitVal, evalLitPred, decide_eq_true_eq]
  rintro ⟨dv, w, z, rfl, (⟨_, h⟩ | ⟨_, _, _, h⟩), hz⟩
  · cases eq_of_heq (Sigma.mk.inj h).2; exact hz
  · cases (Sigma.mk.inj h).1

private theorem sg_gLitNeg_int {tm : TheoryModel} {si : SemInst tm} {r : Nat} {c : Int}
    (hr : si.terms r = some ⟨.int, c⟩) :
    SemGuardHolds tm si (gLitNeg r) → c < 0 := by
  simp only [gLitNeg, semGuardHolds_glit_iff, hr, Option.some.injEq,
    SemLitVal, evalLitPred, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rintro ⟨dv, w, z, rfl, (⟨_, h⟩ | ⟨_, _, _, h⟩), _, hz⟩
  · cases eq_of_heq (Sigma.mk.inj h).2; exact hz
  · cases (Sigma.mk.inj h).1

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

private def ruleCodeBounded (r : Rule) : Bool :=
  let len := (encodeInstrsWords (compileRuleInstrs r)).length
  len < 400 && r.nPrem < 256 && r.nList < 256

private theorem buildRomSections_of_all_bounded :
    ∀ (rules : List Rule) (curOff : Nat),
      rules.all ruleCodeBounded = true →
      curOff + 400 * rules.length < 4294967296 →
      ∃ idxWords codeWords,
        buildRomSections curOff rules = some (idxWords, codeWords) ∧
        codeWords.length ≤ 400 * rules.length
  | [], _, _, _ => ⟨[], [], rfl, by simp⟩
  | r :: rs, curOff, hall, hbound => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨hr, hrs⟩
    simp only [ruleCodeBounded, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨⟨hlen400, hnp⟩, hnl⟩
    simp only [List.length_cons] at hbound
    have hcur : curOff < 4294967296 := by omega
    have hlen64k : (encodeInstrsWords (compileRuleInstrs r)).length < 65536 := by omega
    have hnext : (curOff + (encodeInstrsWords (compileRuleInstrs r)).length) +
        400 * rs.length < 4294967296 := by omega
    rcases buildRomSections_of_all_bounded rs
        (curOff + (encodeInstrsWords (compileRuleInstrs r)).length) hrs hnext with
      ⟨idxTail, codeTail, htail, hclen⟩
    have hcond : (decide (curOff < 4294967296) &&
        decide ((encodeInstrsWords (compileRuleInstrs r)).length < 65536) &&
        decide (r.nPrem < 256) && decide (r.nList < 256)) = true := by
      simp [hcur, hlen64k, hnp, hnl]
    refine ⟨romIndexEntryToWords
        { off := UInt32.ofNat curOff
          len := UInt16.ofNat (encodeInstrsWords (compileRuleInstrs r)).length
          nPrem := UInt8.ofNat r.nPrem
          nList := UInt8.ofNat r.nList } ++ idxTail,
      encodeInstrsWords (compileRuleInstrs r) ++ codeTail, ?_, ?_⟩
    · unfold buildRomSections
      simp only [hcond, ↓reduceIte, htail]
    · rw [List.length_append]; simp only [List.length_cons]; omega

private theorem encodeRom_isSome_of_bounded {rules : List Rule}
    (hlen : rules.length < 1000)
    (hall : rules.all ruleCodeBounded = true) :
    (encodeRom rules).isSome = true := by
  have hlen32 : rules.length < 4294967296 := by omega
  have hbound : 0 + 400 * rules.length < 4294967296 := by omega
  rcases buildRomSections_of_all_bounded rules 0 hall hbound with
    ⟨idxWords, codeWords, hsec, hclen⟩
  have hclen32 : codeWords.length < 4294967296 := by omega
  unfold encodeRom
  simp [hlen32, hsec, hclen32]

/-- Deterministic fast evaluator simp step once `si.terms` slots are bound. -/
local macro "eval_pat_simp" : tactic =>
  `(tactic| (
    try dsimp only [mkRule, mkRewriteRule] at *
    simp only [
      pNot, pImp, pAnd2, pOr2, pEq, pIte, pguard,
      pIntNeg, pIntAbs, pIntPow2, pIntLog2, pIntAdd2, pIntSub, pIntMul2,
      pIntDivTotal, pIntModTotal, pIntLe, pIntLt, pIntGe, pIntGt,
      pvar, pnum,
      eval_var, eval_num, eval_withGuard,
      eval_pTrue, eval_pFalse, eval_numx0, eval_numx1,
      eval_papp1, eval_papp2, eval_papp3, isRarePureOp, ↓reduceIte,
      optApp1_some, optApp1_none,
      optApp2_some, optApp2_none1, optApp2_none2,
      optApp3_some, optApp3_none1, optApp3_none2, optApp3_none3,
      asIntDyn?_none, asIntDyn?_int,
      evalPatPureOp?, evalTheoryOp?,
      castDynList?, castDynVal?_same, castDynVal?_diff, castDynVal?,
      ↓reduceDIte, foldLeft1, Bind.bind, Option.bind,
      Ops.Core.smtPurify, Ops.Core.smtNot, Ops.Core.smtAnd, Ops.Core.smtOr, Ops.Core.smtImp,
      Ops.Ints.intNeg, Ops.Ints.intAdd, Ops.Ints.intSub, Ops.Ints.intMul,
      Ops.Ints.intLe, Ops.Ints.intLt, Ops.Ints.intGe, Ops.Ints.intGt,
      Ops.Ints.intDiv, Ops.Ints.intMod, Model.intDiv, Model.intMod,
      Ops.Reals.realNeg, Ops.Reals.realAdd, Ops.Reals.realSub, Ops.Reals.realMul,
      Ops.Reals.realDivTotal, Ops.Reals.realDiv, Model.realDiv,
      Ops.Reals.realLe, Ops.Reals.realLt, Ops.Reals.realGe, Ops.Reals.realGt,
      Ops.Reals.toReal, Ops.Reals.toInt, Ops.Reals.isInt,
      RealField.ofInt_zero, RealField.ofInt_one,
      Option.some.injEq, dynHolds
    ] at *
    try dsimp only [Value] at *))

/-- Expand pattern AST to `optApp*` / `si.terms` before register generalization. -/
local macro "eval_pat_tree" : tactic =>
  `(tactic| (
    try dsimp only [mkRule, mkRewriteRule] at *
    try simp only [
      pNot, pImp, pAnd2, pOr2, pEq, pIte, pguard,
      pIntNeg, pIntAbs, pIntPow2, pIntLog2, pIntAdd2, pIntSub, pIntMul2,
      pIntDivTotal, pIntModTotal, pIntLe, pIntLt, pIntGe, pIntGt,
      pvar, pnum,
      eval_var, eval_num, eval_withGuard,
      eval_pTrue, eval_pFalse, eval_numx0, eval_numx1,
      eval_papp1, eval_papp2, eval_papp3, isRarePureOp, ↓reduceIte
    ] at *))

/-- Step 1: bind `si.terms idx = some ⟨s, x⟩`, discharging `none` via `optApp*_none*`. -/
local macro "bind_opt" si:ident idx:num s:ident x:ident hEval:ident : tactic =>
  `(tactic| (
    eval_pat_tree
    generalize _hReg : SemInst.terms $si $idx = _rv at *
    rcases _rv with _ | ⟨$s, $x⟩
    focus (
      exfalso
      simp only [optApp1_some, optApp1_none,
        optApp2_some, optApp2_none1, optApp2_none2,
        optApp3_some, optApp3_none1, optApp3_none2, optApp3_none3,
        asIntDyn?_none] at $hEval:ident
      cases $hEval:ident)))

/-- Step 2: once all registers are `some ⟨s_i, x_i⟩`, specialize `s` in 2 branches. -/
local macro "req_sort_of" s:ident "(" targetSort:term ")" x:ident hEval:ident : tactic =>
  `(tactic| (
    by_cases _hs : $s = $targetSort
    rotate_left
    focus (
      exfalso
      have _hcd : castDynVal? (R := _) (U := _) (D := _) $targetSort ⟨$s, $x⟩ = none :=
        castDynVal?_diff _hs $x
      have _hsSymm : ¬ ($targetSort = $s) := fun _h => _hs _h.symm
      try have _hnum : asIntDyn? (some ⟨$s, $x⟩) = none := asIntDyn?_ne_int _hs $x
      simp only [optApp1_some, optApp1_none,
        optApp2_some, optApp2_none1, optApp2_none2,
        optApp3_some, optApp3_none1, optApp3_none2, optApp3_none3,
        asIntDyn?_none, asIntDyn?_int,
        evalPatPureOp?, evalTheoryOp?,
        castDynList?, castDynVal?_same, castDynVal?, _hcd, _hs, _hsSymm, ↓reduceDIte,
        foldLeft1, Bind.bind, Option.bind] at $hEval:ident
      try simp only [_hnum, optApp1_none, optApp2_none1, optApp2_none2,
        optApp3_none1, optApp3_none2, optApp3_none3] at $hEval:ident
      cases $hEval:ident)
    subst _hs
    try dsimp only [Value] at $x:ident))

local macro "req_int" s:ident x:ident hE:ident : tactic =>
  `(tactic| req_sort_of $s (SmtSort.int) $x $hE)
local macro "req_real" s:ident x:ident hE:ident : tactic =>
  `(tactic| req_sort_of $s (SmtSort.real) $x $hE)
local macro "req_bool" s:ident x:ident hE:ident : tactic =>
  `(tactic| req_sort_of $s (SmtSort.bool) $x $hE)

local macro "bind_int1" si:ident i0:num x0:ident hE:ident : tactic =>
  `(tactic| (bind_opt $si $i0 _s0 $x0 $hE; req_int _s0 $x0 $hE))
local macro "bind_real1" si:ident i0:num x0:ident hE:ident : tactic =>
  `(tactic| (bind_opt $si $i0 _s0 $x0 $hE; req_real _s0 $x0 $hE))
local macro "bind_int2" si:ident i0:num x0:ident i1:num x1:ident hE:ident : tactic =>
  `(tactic| (
    bind_opt $si $i0 _s0 $x0 $hE
    bind_opt $si $i1 _s1 $x1 $hE
    req_int _s0 $x0 $hE
    req_int _s1 $x1 $hE))
local macro "bind_real2" si:ident i0:num x0:ident i1:num x1:ident hE:ident : tactic =>
  `(tactic| (
    bind_opt $si $i0 _s0 $x0 $hE
    bind_opt $si $i1 _s1 $x1 $hE
    req_real _s0 $x0 $hE
    req_real _s1 $x1 $hE))
local macro "bind_int_real" si:ident i0:num x0:ident i1:num x1:ident hE:ident : tactic =>
  `(tactic| (
    bind_opt $si $i0 _s0 $x0 $hE
    bind_opt $si $i1 _s1 $x1 $hE
    req_int _s0 $x0 $hE
    req_real _s1 $x1 $hE))
local macro "bind_real_int" si:ident i0:num x0:ident i1:num x1:ident hE:ident : tactic =>
  `(tactic| (
    bind_opt $si $i0 _s0 $x0 $hE
    bind_opt $si $i1 _s1 $x1 $hE
    req_real _s0 $x0 $hE
    req_int _s1 $x1 $hE))

/-! ## 3. Verified Arithmetic RARE Rewrite Rules (`60` Rules Across Int, Real, & `Reals_Ints`) -/

@[expose] public section

/-! ### 3.1 Inequality & Equality Eliminations and Normalizations (`16` Rules) -/

rare_rewrite ruleArithElimGtInt :
  pIntGt (pvar 0) (pvar 1) ↦ pNot (pIntGe (pvar 1) (pvar 0))
  by rare_arith

rare_rewrite ruleArithElimGtReal :
  pRealGt (pvar 0) (pvar 1) ↦ pNot (pRealGe (pvar 1) (pvar 0))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact Ops.Reals.realLt_iff_not_ge y x

rare_rewrite ruleArithElimLtInt :
  pIntLt (pvar 0) (pvar 1) ↦ pNot (pIntGe (pvar 0) (pvar 1))
  by rare_arith

rare_rewrite ruleArithElimLtReal :
  pRealLt (pvar 0) (pvar 1) ↦ pNot (pRealGe (pvar 0) (pvar 1))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact Ops.Reals.realLt_iff_not_ge x y

rare_rewrite ruleArithElimLeqInt :
  pIntLe (pvar 0) (pvar 1) ↦ pIntGe (pvar 1) (pvar 0)
  by rare_arith

rare_rewrite ruleArithElimLeqReal :
  pRealLe (pvar 0) (pvar 1) ↦ pRealGe (pvar 1) (pvar 0)
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]

rare_rewrite ruleArithElimIntGt :
  pIntGt (pvar 0) (pvar 1) ↦ pIntGe (pvar 0) (pIntAdd2 (pvar 1) (pnumx (eLit 1)))
  by rare_arith

rare_rewrite ruleArithElimIntLt :
  pIntLt (pvar 0) (pvar 1) ↦ pIntGe (pvar 1) (pIntAdd2 (pvar 0) (pnumx (eLit 1)))
  by rare_arith

rare_rewrite ruleArithLeqNorm :
  pIntLe (pvar 0) (pvar 1) ↦ pNot (pIntGe (pvar 0) (pIntAdd2 (pvar 1) (pnumx (eLit 1))))
  by rare_arith

rare_rewrite ruleArithGeqTighten :
  pNot (pIntGe (pvar 0) (pvar 1)) ↦ pIntGe (pvar 1) (pIntAdd2 (pvar 0) (pnumx (eLit 1)))
  by rare_arith

rare_rewrite ruleArithGeqNorm1Int :
  pIntGe (pvar 0) (pvar 1) ↦ pIntGe (pIntSub (pvar 0) (pvar 1)) (pnumx (eLit 0))
  by rare_arith

rare_rewrite ruleArithGeqNorm1Real :
  pRealGe (pvar 0) (pvar 1) ↦ pRealGe (pRealSub (pvar 0) (pvar 1)) pRealZero
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact Lean.Grind.OrderedAdd.sub_nonneg_iff.symm

rare_rewrite ruleArithGeqNorm2Int :
  pIntGe (pvar 0) (pvar 1) ↦ pIntLe (pIntNeg (pvar 0)) (pIntNeg (pvar 1))
  by rare_arith

rare_rewrite ruleArithGeqNorm2Real :
  pRealGe (pvar 0) (pvar 1) ↦ pRealLe (pRealNeg (pvar 0)) (pRealNeg (pvar 1))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    rw [Lean.Grind.OrderedAdd.neg_le_iff, Lean.Grind.AddCommGroup.neg_neg]

rare_rewrite ruleArithEqElimInt :
  pEq (pvar 0) (pvar 1) ↦ pAnd2 (pIntGe (pvar 0) (pvar 1)) (pIntLe (pvar 0) (pvar 1))
    with [gInt 0, gInt 1]
  by
    intro tm si hg _ vL vR hL hR _
    simp only [mkRewriteRule, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, sg_gInt] at hg
    rcases hg with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_simp
    rw [hx, hy] at eL eR
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext; omega

rare_rewrite ruleArithEqElimReal :
  pEq (pvar 0) (pvar 1) ↦ pAnd2 (pRealGe (pvar 0) (pvar 1)) (pRealLe (pvar 0) (pvar 1))
    with [gReal 0, gReal 1]
  by
    intro tm si hg _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    simp only [mkRewriteRule, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, sg_gReal] at hg
    rcases hg with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_simp
    rw [hx, hy] at eL eR
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact ⟨fun h => ⟨h ▸ Std.le_refl _, h ▸ Std.le_refl _⟩,
      fun ⟨h1, h2⟩ => Std.le_antisymm h2 h1⟩

/-! ### 3.2 Absolute Value, ITE-Lifting, and Min/Max Rewrites (`16` Rules) -/

rare_rewrite ruleArithAbsEqInt :
  pEq (pIntAbs (pvar 0)) (pIntAbs (pvar 1)) ↦
    pOr2 (pEq (pvar 0) (pvar 1)) (pEq (pvar 0) (pIntNeg (pvar 1)))
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    rw [Ops.Ints.intAbs_eq_ite, Ops.Ints.intAbs_eq_ite]; omega

rare_rewrite ruleArithAbsEqReal :
  pEq (pRealAbs (pvar 0)) (pRealAbs (pvar 1)) ↦
    pOr2 (pEq (pvar 0) (pvar 1)) (pEq (pvar 0) (pRealNeg (pvar 1)))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact realAbs_eq_iff x y

rare_rewrite ruleArithAbsIntGt :
  pIntGt (pIntAbs (pvar 0)) (pIntAbs (pvar 1)) ↦
    pIte (pIntGe (pvar 0) (pnumx (eLit 0)))
      (pIte (pIntGe (pvar 1) (pnumx (eLit 0)))
        (pIntGt (pvar 0) (pvar 1))
        (pIntGt (pvar 0) (pIntNeg (pvar 1))))
      (pIte (pIntGe (pvar 1) (pnumx (eLit 0)))
        (pIntGt (pIntNeg (pvar 0)) (pvar 1))
        (pIntGt (pIntNeg (pvar 0)) (pIntNeg (pvar 1))))
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    by_cases h0 : (0 : Int) ≤ x <;> by_cases h1 : (0 : Int) ≤ y <;>
      by_cases hn0 : x < 0 <;> by_cases hn1 : y < 0 <;>
      simp [Ops.Core.smtIte, Ops.Ints.intAbs_eq_ite, h0, h1, hn0, hn1] <;> omega

rare_rewrite ruleArithAbsRealGt :
  pRealGt (pRealAbs (pvar 0)) (pRealAbs (pvar 1)) ↦
    pIte (pRealGe (pvar 0) pRealZero)
      (pIte (pRealGe (pvar 1) pRealZero)
        (pRealGt (pvar 0) (pvar 1))
        (pRealGt (pvar 0) (pRealNeg (pvar 1))))
      (pIte (pRealGe (pvar 1) pRealZero)
        (pRealGt (pRealNeg (pvar 0)) (pvar 1))
        (pRealGt (pRealNeg (pvar 0)) (pRealNeg (pvar 1))))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases h0 : (0 : tm.R) ≤ x <;> by_cases h1 : (0 : tm.R) ≤ y <;>
      simp [Ops.Reals.realAbs, Ops.Core.smtIte, h0, h1]

rare_rewrite ruleArithGeqIteLiftInt :
  pIntGe (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pvar 0) (pIntGe (pvar 1) (pvar 3)) (pIntGe (pvar 2) (pvar 3))
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si 0 s0 c eL; bind_opt si 1 s1 x eL
    bind_opt si 2 s2 y eL; bind_opt si 3 s3 a eL
    req_int s1 x eR; req_int s3 a eR
    req_int s2 y eR; req_bool s0 c eR
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases hc : c <;> simp [Ops.Core.smtIte, hc]

rare_rewrite ruleArithGeqIteLiftReal :
  pRealGe (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pvar 0) (pRealGe (pvar 1) (pvar 3)) (pRealGe (pvar 2) (pvar 3))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si 0 s0 c eL; bind_opt si 1 s1 x eL
    bind_opt si 2 s2 y eL; bind_opt si 3 s3 a eL
    req_real s1 x eR; req_real s3 a eR
    req_real s2 y eR; req_bool s0 c eR
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases hc : c <;> simp [Ops.Core.smtIte, hc]

rare_rewrite ruleArithLeqIteLiftInt :
  pIntLe (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pvar 0) (pIntLe (pvar 1) (pvar 3)) (pIntLe (pvar 2) (pvar 3))
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si 0 s0 c eL; bind_opt si 1 s1 x eL
    bind_opt si 2 s2 y eL; bind_opt si 3 s3 a eL
    req_int s1 x eR; req_int s3 a eR
    req_int s2 y eR; req_bool s0 c eR
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases hc : c <;> simp [Ops.Core.smtIte, hc]

rare_rewrite ruleArithLeqIteLiftReal :
  pRealLe (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pvar 0) (pRealLe (pvar 1) (pvar 3)) (pRealLe (pvar 2) (pvar 3))
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si 0 s0 c eL; bind_opt si 1 s1 x eL
    bind_opt si 2 s2 y eL; bind_opt si 3 s3 a eL
    req_real s1 x eR; req_real s3 a eR
    req_real s2 y eR; req_bool s0 c eR
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    by_cases hc : c <;> simp [Ops.Core.smtIte, hc]

rare_rewrite ruleArithMaxGeq1Int :
  pIntGe (pIte (pIntGe (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 0) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    by_cases h0 : y ≤ x <;> simp [Ops.Core.smtIte, h0] <;> omega

rare_rewrite ruleArithMaxGeq1Real :
  pRealGe (pIte (pRealGe (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 0) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    unfold Ops.Core.smtIte; split
    · exact ⟨fun _ => trivial, fun _ => Std.le_refl _⟩
    · rename_i hnot
      exact ⟨fun _ => trivial, fun _ =>
        Lean.Grind.Preorder.le_of_lt (Lean.Grind.LinearOrder.lt_of_not_le hnot)⟩

rare_rewrite ruleArithMaxGeq2Int :
  pIntGe (pIte (pIntGe (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 1) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    by_cases h0 : y ≤ x <;> simp [Ops.Core.smtIte, h0] <;> omega

rare_rewrite ruleArithMaxGeq2Real :
  pRealGe (pIte (pRealGe (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 1) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    unfold Ops.Core.smtIte; split
    · rename_i hge; exact ⟨fun _ => trivial, fun _ => hge⟩
    · exact ⟨fun _ => trivial, fun _ => Std.le_refl _⟩

rare_rewrite ruleArithMinLt1Int :
  pIntLe (pIte (pIntLt (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 0) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    by_cases h0 : x < y <;> simp [Ops.Core.smtIte, h0] <;> omega

rare_rewrite ruleArithMinLt1Real :
  pRealLe (pIte (pRealLt (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 0) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    unfold Ops.Core.smtIte; split
    · exact ⟨fun _ => trivial, fun _ => Std.le_refl _⟩
    · rename_i hnot
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      cases Std.le_total (a := x) (b := y) with
      | inl hle =>
        by_cases heq' : x = y
        · rw [heq']; exact Std.le_refl _
        · exact absurd ((Std.LawfulOrderLT.lt_iff _ _).mpr
            ⟨hle, fun h => heq' (Std.le_antisymm hle h)⟩) hnot
      | inr hle => exact hle

rare_rewrite ruleArithMinLt2Int :
  pIntLe (pIte (pIntLt (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 1) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    by_cases h0 : x < y <;> simp [Ops.Core.smtIte, h0] <;> omega

rare_rewrite ruleArithMinLt2Real :
  pRealLe (pIte (pRealLt (pvar 0) (pvar 1)) (pvar 0) (pvar 1)) (pvar 1) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    unfold Ops.Core.smtIte; split
    · rename_i hlt; exact ⟨fun _ => trivial, fun _ => Lean.Grind.Preorder.le_of_lt hlt⟩
    · exact ⟨fun _ => trivial, fun _ => Std.le_refl _⟩

/-! ### 3.3 Total Division, Modulo, and Divisibility Rewrites (`16` Rules) -/

rare_rewrite ruleArithIntDivTotal :
  [pEq (pEq (pvar 1) (pnumx (eLit 0))) pFalse] ⊢
    pIntDiv (pvar 0) (pvar 1) ↦ pIntDivTotal (pvar 0) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hne : b ≠ 0 := by simpa using hvp
    simp [Ops.Ints.intDivTotal, hne]

rare_rewrite ruleArithIntDivTotalOne :
  pIntDivTotal (pvar 0) (pnumx (eLit 1)) ↦ pvar 0 with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int1 si 0 a eL
    eval_pat_simp; rw [← eL, ← eR]
    simp [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]

rare_rewrite ruleArithIntDivTotalZero :
  pIntDivTotal (pvar 0) (pnumx (eLit 0)) ↦ pnumx (eLit 0) with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int1 si 0 a eL
    eval_pat_simp; rw [← eL, ← eR]
    simp [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]

rare_rewrite ruleArithDivTotalZeroInt :
  pIntDivTotal (pnumx (eLit 0)) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int1 si 0 a eL
    eval_pat_simp; rw [← eL, ← eR]
    simp [Ops.Ints.intDivTotal_eq_ediv, int_ediv_eq]

rare_rewrite ruleArithIntDivTotalNeg :
  [pEq (pIntLt (pvar 1) (pnumx (eLit 0))) pTrue] ⊢
    pIntDivTotal (pvar 0) (pvar 1) ↦ pIntNeg (pIntDivTotal (pvar 0) (pIntNeg (pvar 1)))
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    rw [Ops.Ints.intDivTotal_eq_ediv, Ops.Ints.intDivTotal_eq_ediv,
        int_ediv_eq, int_ediv_eq, Int.ediv_neg, Int.neg_neg]

rare_rewrite ruleArithIntModTotal :
  [pEq (pEq (pvar 1) (pnumx (eLit 0))) pFalse] ⊢
    pIntMod (pvar 0) (pvar 1) ↦ pIntModTotal (pvar 0) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hne : b ≠ 0 := by simpa using hvp
    simp [Ops.Ints.intModTotal, hne]

rare_rewrite ruleArithIntModTotalOne :
  pIntModTotal (pvar 0) (pnumx (eLit 1)) ↦ pnumx (eLit 0) with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int1 si 0 a eL
    eval_pat_simp; rw [← eL, ← eR]
    simp [Ops.Ints.intModTotal_eq_emod, int_emod_eq]

rare_rewrite ruleArithIntModTotalZero :
  pIntModTotal (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int1 si 0 a eL
    eval_pat_simp; rw [← eL, ← eR]
    simp [Ops.Ints.intModTotal_eq_emod, int_emod_eq]

rare_rewrite ruleArithIntModTotalNeg :
  [pEq (pIntLt (pvar 1) (pnumx (eLit 0))) pTrue] ⊢
    pIntModTotal (pvar 0) (pvar 1) ↦ pIntModTotal (pvar 0) (pIntNeg (pvar 1))
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    rw [Ops.Ints.intModTotal_eq_emod, Ops.Ints.intModTotal_eq_emod,
        int_emod_eq, int_emod_eq, Int.emod_neg]

rare_rewrite ruleArithModOverMod1 :
  [pEq (pEq (pvar 0) (pnumx (eLit 0))) pFalse] ⊢
    pIntModTotal (pIntModTotal (pvar 1) (pvar 0)) (pvar 0) ↦ pIntModTotal (pvar 1) (pvar 0)
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 1 r 0 c eL
    eval_pat_simp; rw [← eL, ← eR]
    simp [Ops.Ints.intModTotal_eq_emod, int_emod_eq]

rare_rewrite ruleArithModOverMod :
  [pEq (pEq (pvar 0) (pnumx (eLit 0))) pFalse] ⊢
    pIntModTotal (pIntAddV [plist 0, pIntModTotal (pvar 1) (pvar 0), plist 1] true) (pvar 0) ↦
      pIntModTotal (pIntAddV [plist 0, pvar 1, plist 1] true) (pvar 0)
  by
    intro tm si _ _ vL vR hL hR _
    rcases patDenotes_intModTotal hL with ⟨sL, c, hSumL, hcL, rfl⟩
    rcases patDenotes_intModTotal hR with ⟨sR, c', hSumR, hcR, rfl⟩
    cases dynVal_int_inj (Option.some.inj (hcL.symm.trans hcR))
    rcases (patDenotes_appv_op_iff .intAdd true _ _).mp hSumL with ⟨_, _, hItL, hSemL⟩
    rcases hItL with ⟨sl0, _, rfl, hsl0, _, _, rfl, hMod, sl1, _, rfl, hsl1, rfl⟩
    rcases patDenotes_intModTotal hMod with ⟨r, _, hr, hcM, rfl⟩
    cases dynVal_int_inj (Option.some.inj (hcL.symm.trans hcM))
    rcases (patDenotes_appv_op_iff .intAdd true _ _).mp hSumR with ⟨_, _, hItR, hSemR⟩
    rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hr', _, _, rfl, hsl1', rfl⟩
    cases Option.some.inj (hsl0.symm.trans hsl0')
    cases Option.some.inj (hsl1.symm.trans hsl1')
    cases Option.some.inj (hr.symm.trans hr')
    rcases (appvSemOp_int_iff (sop := .intAdd) rfl).mp hSemL with ⟨ns1, hmap1, hv1⟩
    rcases (appvSemOp_int_iff (sop := .intAdd) rfl).mp hSemR with ⟨ns2, hmap2, hv2⟩
    cases dynVal_int_inj hv1; cases dynVal_int_inj hv2
    rcases append_eq_map hmap1 with ⟨xs1, rest1, rfl, hxs1, hrest1⟩
    rcases cons_eq_map hrest1 with ⟨_, ys1, rfl, hm1, hys1⟩; cases dynVal_int_inj hm1
    rcases append_eq_map hmap2 with ⟨xs2, rest2, rfl, hxs2, hrest2⟩
    rcases cons_eq_map hrest2 with ⟨_, ys2, rfl, hm2, hys2⟩; cases dynVal_int_inj hm2
    have hxsEq : xs1 = xs2 := map_dyn_int_eq_iff.mp (hxs1.symm.trans hxs2)
    have hysEq : ys1 = ys2 := map_dyn_int_eq_iff.mp (hys1.symm.trans hys2)
    subst hxsEq hysEq
    exact dyn_mk_eq (int_mod_over_mod_add xs1 ys1 r c)

rare_rewrite ruleArithModOverModMult :
  [pEq (pEq (pvar 0) (pnumx (eLit 0))) pFalse] ⊢
    pIntModTotal (pIntMulV [plist 0, pIntModTotal (pvar 1) (pvar 0), plist 1] true) (pvar 0) ↦
      pIntModTotal (pIntMulV [plist 0, pvar 1, plist 1] true) (pvar 0)
  by
    intro tm si _ _ vL vR hL hR _
    rcases patDenotes_intModTotal hL with ⟨sL, c, hSumL, hcL, rfl⟩
    rcases patDenotes_intModTotal hR with ⟨sR, c', hSumR, hcR, rfl⟩
    cases dynVal_int_inj (Option.some.inj (hcL.symm.trans hcR))
    rcases (patDenotes_appv_op_iff .intMul true _ _).mp hSumL with ⟨_, _, hItL, hSemL⟩
    rcases hItL with ⟨sl0, _, rfl, hsl0, _, _, rfl, hMod, sl1, _, rfl, hsl1, rfl⟩
    rcases patDenotes_intModTotal hMod with ⟨r, _, hr, hcM, rfl⟩
    cases dynVal_int_inj (Option.some.inj (hcL.symm.trans hcM))
    rcases (patDenotes_appv_op_iff .intMul true _ _).mp hSumR with ⟨_, _, hItR, hSemR⟩
    rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hr', _, _, rfl, hsl1', rfl⟩
    cases Option.some.inj (hsl0.symm.trans hsl0')
    cases Option.some.inj (hsl1.symm.trans hsl1')
    cases Option.some.inj (hr.symm.trans hr')
    rcases (appvSemOp_int_iff (sop := .intMul) rfl).mp hSemL with ⟨ns1, hmap1, hv1⟩
    rcases (appvSemOp_int_iff (sop := .intMul) rfl).mp hSemR with ⟨ns2, hmap2, hv2⟩
    cases dynVal_int_inj hv1; cases dynVal_int_inj hv2
    rcases append_eq_map hmap1 with ⟨xs1, rest1, rfl, hxs1, hrest1⟩
    rcases cons_eq_map hrest1 with ⟨_, ys1, rfl, hm1, hys1⟩; cases dynVal_int_inj hm1
    rcases append_eq_map hmap2 with ⟨xs2, rest2, rfl, hxs2, hrest2⟩
    rcases cons_eq_map hrest2 with ⟨_, ys2, rfl, hm2, hys2⟩; cases dynVal_int_inj hm2
    have hxsEq : xs1 = xs2 := map_dyn_int_eq_iff.mp (hxs1.symm.trans hxs2)
    have hysEq : ys1 = ys2 := map_dyn_int_eq_iff.mp (hys1.symm.trans hys2)
    subst hxsEq hysEq
    exact dyn_mk_eq (int_mod_over_mod_mul xs1 ys1 r c)

rare_rewrite ruleArithDivisibleElim :
  pEq (pIntMod (pvar 0) (pnum 1)) (pnumx (eLit 0)) ↦
    pEq (pIntModTotal (pvar 0) (pnum 1)) (pnumx (eLit 0))
    with [gLitPos 1]
  by
    intro tm si hg _ vL vR hL hR _
    have hg1 := hg _ (List.mem_cons_self ..)
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 1 c 0 a eL
    have hpos : 0 < c := sg_gLitPos_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eL, ← eR]
    have hne : c ≠ 0 := by omega
    simp [Ops.Ints.intModTotal, hne]

rare_rewrite ruleArithRealDivTotal :
  [pEq (pEq (pvar 1) pRealZero) pFalse] ⊢
    pRealDiv (pvar 0) (pvar 1) ↦ pRealDivTotal (pvar 0) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si 0 x 1 y eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hne : y ≠ 0 := by simpa using hvp
    simp [hne]

rare_rewrite ruleArithDivTotalZeroReal :
  pRealDivTotal (pvar 0) pRealZero ↦ pRealZero with [gReal 0]
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real1 si 0 x eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    exact Lean.Grind.Field.div_zero

rare_rewrite ruleArithRealDivTotalOne :
  pRealDivTotal (pvar 0) pRealOne ↦ pvar 0 with [gReal 0]
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real1 si 0 x eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_one,
        Lean.Grind.Semiring.mul_one]

/-! ### 3.4 `Reals_Ints` Casting, Floor, Integrality, and Conflict Rewrites (`12` Rules) -/

rare_rewrite ruleArithToIntElimToReal :
  pToInt (pToReal (pvar 0)) ↦ pvar 0 with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int1 si 0 n eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    exact RealField.floor_ofInt n

rare_rewrite ruleArithToIntElim :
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
    bind_int2 si 0 x 1 y eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hyPos : 0 < y := by simpa using hvp
    apply dyn_mk_eq
    exact toInt_divTotal_toReal x hyPos

rare_rewrite ruleArithToIntAddToReal :
  pToInt (pRealAdd2 (pvar 0) (pToReal (pvar 1))) ↦
    pIntAdd2 (pToInt (pvar 0)) (pvar 1)
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int_real si 1 n 0 x eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq
    exact RealField.floor_add_ofInt x n

rare_rewrite ruleArithIsIntToReal :
  pIsInt (pToReal (pvar 0)) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int1 si 0 n eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact ⟨fun _ => trivial, fun _ => RealField.isInt_ofInt n⟩

rare_rewrite ruleArithDivElimToReal1 :
  [pEq (pEq (pvar 1) pRealZero) pFalse] ⊢
    pRealDiv (pToReal (pvar 0)) (pvar 1) ↦ pRealDivTotal (pToReal (pvar 0)) (pvar 1)
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int_real si 0 n 1 y eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hne : y ≠ 0 := by simpa using hvp
    simp [hne]

rare_rewrite ruleArithDivElimToReal2 :
  [pEq (pEq (pvar 1) (pnumx (eLit 0))) pFalse] ⊢
    pRealDiv (pvar 0) (pToReal (pvar 1)) ↦ pRealDivTotal (pvar 0) (pToReal (pvar 1))
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int_real si 1 n 0 x eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hne : n ≠ 0 := by simpa using hvp
    have hneR : RealField.ofInt (R := tm.R) n ≠ 0 := RealField.ofInt_ne_zero_iff.mpr hne
    simp [hneR]

rare_rewrite ruleArithIntEqConflict :
  [pEq (pEq (pToReal (pToInt (pvar 1))) (pvar 1)) pFalse] ⊢
    pEq (pToReal (pvar 0)) (pvar 1) ↦ pFalse
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int_real si 0 n 1 c eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hni : ¬ (RealField.ofInt (RealField.floor c) = c) := by simpa using hvp
    apply dyn_mk_eq; apply propext
    exact ⟨fun heqR => hni (by rw [← heqR, RealField.floor_ofInt]), False.elim⟩

rare_rewrite ruleArithIntEqConflictSymm :
  [pEq (pEq (pToReal (pToInt (pvar 1))) (pvar 1)) pFalse] ⊢
    pEq (pvar 1) (pToReal (pvar 0)) ↦ pFalse
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si 1 s1 c eL; bind_opt si 0 s0 n eL
    req_int s0 n eL; req_real s1 c eP
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hni : ¬ (RealField.ofInt (RealField.floor c) = c) := by simpa using hvp
    apply dyn_mk_eq; apply propext
    exact ⟨fun heqR => hni (by rw [heqR, RealField.floor_ofInt]), False.elim⟩

rare_rewrite ruleArithIntGeqTighten :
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
    bind_int_real si 0 n 1 c eL
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hni : ¬ (RealField.ofInt (RealField.floor c) = c) := by simpa using hvp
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

rare_rewrite ruleArithToRealEq :
  pEq (pToReal (pvar 0)) (pToReal (pvar 1)) ↦ pEq (pvar 0) (pvar 1)
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact RealField.ofInt_inj

rare_rewrite ruleArithToRealLe :
  pRealLe (pToReal (pvar 0)) (pToReal (pvar 1)) ↦ pIntLe (pvar 0) (pvar 1)
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact RealField.ofInt_le_iff

rare_rewrite ruleArithToRealLt :
  pRealLt (pToReal (pvar 0)) (pToReal (pvar 1)) ↦ pIntLt (pvar 0) (pvar 1)
  by
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si 0 a 1 b eL
    eval_pat_simp; rw [← eL, ← eR]
    apply dyn_mk_eq; apply propext
    exact RealField.ofInt_lt_iff

/-! ## 4. Verified `arith_reduction` Schemas (`15` `VerifiedRule`s) -/

rare_step schemaArithRedIntAbs :
  pEq (pIntAbs (pvar 0))
    (pIte (pIntLt (pvar 0) (pnumx (eLit 0))) (pIntNeg (pvar 0)) (pvar 0))
  by
    intro tm si _ _ vc hc
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int1 si 0 u eC
    eval_pat_simp; rw [← eC]
    by_cases hu : u < 0 <;> simp [Ops.Core.smtIte, Ops.Ints.intAbs_eq_ite, hu]

rare_step schemaArithRedRealAbs :
  pEq (pRealAbs (pvar 0))
    (pIte (pRealLt (pvar 0) pRealZero) (pRealNeg (pvar 0)) (pvar 0))
  by
    intro tm si _ _ vc hc
    letI : RealField tm.R := tm.realField
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_real1 si 0 x eC
    eval_pat_simp; rw [← eC]
    exact realAbs_eq_smtIte_lt x

rare_step schemaArithRedIntDiv :
  pEq (pIntDiv (pvar 0) (pvar 1))
    (pIte (pEq (pvar 1) (pnumx (eLit 0)))
      (pIntDivByZero (pvar 0))
      (pIntDivTotal (pvar 0) (pvar 1)))
  by
    intro tm si _ _ vc hc
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int2 si 0 a 1 b eC
    eval_pat_simp; rw [← eC]
    unfold Ops.Core.smtIte Ops.Ints.intDivTotal
    split <;> simp_all

rare_step schemaArithRedIntMod :
  pEq (pIntMod (pvar 0) (pvar 1))
    (pIte (pEq (pvar 1) (pnumx (eLit 0)))
      (pModByZero (pvar 0))
      (pIntModTotal (pvar 0) (pvar 1)))
  by
    intro tm si _ _ vc hc
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int2 si 0 a 1 b eC
    eval_pat_simp; rw [← eC]
    unfold Ops.Core.smtIte Ops.Ints.intModTotal
    split <;> simp_all

rare_step schemaArithRedRealDiv :
  pEq (pRealDiv (pvar 0) (pvar 1))
    (pIte (pEq (pvar 1) pRealZero)
      (pRealDivByZero (pvar 0))
      (pRealDivTotal (pvar 0) (pvar 1)))
  by
    intro tm si _ _ vc hc
    letI : RealField tm.R := tm.realField
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_real2 si 0 x 1 y eC
    eval_pat_simp; rw [← eC]; rfl

rare_step schemaArithRedIsInt :
  pEq (pIsInt (pvar 0)) (pEq (pToReal (pToInt (pvar 0))) (pvar 0))
  by
    intro tm si _ _ vc hc
    letI : RealField tm.R := tm.realField
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_real1 si 0 x eC
    eval_pat_simp; rw [← eC]; rfl

rare_step schemaArithRedToInt :
  pAnd2
    (pEq (pToInt (pvar 0)) (pPurify (pToInt (pvar 0))))
    (pAnd2
      (pRealLe (pToReal (pPurify (pToInt (pvar 0)))) (pvar 0))
      (pRealLt (pvar 0) (pRealAdd2 (pToReal (pPurify (pToInt (pvar 0)))) pRealOne)))
  by
    intro tm si _ _ vc hc
    letI : RealField tm.R := tm.realField
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_real1 si 0 x eC
    eval_pat_simp; rw [← eC]
    exact ⟨trivial, RealField.floor_le_self x, RealField.lt_floor_self_add_one x⟩

rare_step schemaArithRedIntLog2 :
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
    intro tm si _ _ vc hc
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int1 si 0 u eC
    eval_pat_simp; rw [← eC]
    have hb := int_log2_reduction_bounds u
    exact ⟨trivial, hb.1, hb.2⟩

rare_step schemaArithRedDivTotalPos :
  pAnd2
    (pEq (pIntDivTotal (pvar 0) (pnum 1)) (pPurify (pIntDivTotal (pvar 0) (pnum 1))))
    (pAnd2
      (pIntLe (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1)))) (pvar 0))
      (pIntLt (pvar 0)
        (pIntMul2 (pnum 1)
          (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pnum 1))) (pnumx (eLit 1))))))
    with [gLitPos 1]
  by
    intro tm si hg _ vc hc
    have hg1 := hg _ (List.mem_cons_self ..)
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int2 si 1 c 0 u eC
    have hpos : 0 < c := sg_gLitPos_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eC]
    exact ⟨trivial, int_divTotal_bounds_pos u c hpos⟩

rare_step schemaArithRedDivTotalNegOp :
  pAnd2
    (pEq (pIntDivTotal (pvar 0) (pnum 1)) (pPurify (pIntDivTotal (pvar 0) (pnum 1))))
    (pAnd2
      (pIntLe (pIntMul2 (pnum 1) (pPurify (pIntDivTotal (pvar 0) (pnum 1)))) (pvar 0))
      (pIntLt (pvar 0)
        (pIntMul2 (pnum 1)
          (pIntAdd2 (pPurify (pIntDivTotal (pvar 0) (pnum 1))) pIntNegOneOp))))
    with [gLitNeg 1]
  by
    intro tm si hg _ vc hc
    have hg1 := hg _ (List.mem_cons_self ..)
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int2 si 1 c 0 u eC
    have hneg : c < 0 := sg_gLitNeg_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eC]
    exact ⟨trivial, int_divTotal_bounds_neg u c hneg⟩

rare_step schemaArithRedDivTotalNegLit :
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
    intro tm si hg hp vc hc
    have hg1 := hg _ (List.mem_cons_self ..)
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_opt si 0 s0 u eC; bind_opt si 1 s1 c eC; bind_opt si 2 s2 m eP
    req_int s1 c eC; req_int s0 u eC; req_int s2 m eP
    have hneg : c < 0 := sg_gLitNeg_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eP] at hvp; rw [← eC]
    have hmEq : m = -1 := by omega
    subst hmEq
    exact ⟨trivial, int_divTotal_bounds_neg u c hneg⟩

rare_step schemaArithRedDivTotalSym :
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
    intro tm si _ _ vc hc
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int2 si 0 u 1 v eC
    eval_pat_simp; rw [← eC]
    exact ⟨trivial, int_divTotal_bounds_pos u v, int_divTotal_bounds_neg u v⟩

rare_step schemaArithRedModTotalPos :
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
    intro tm si hg _ vc hc
    have hg1 := hg _ (List.mem_cons_self ..)
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int2 si 1 c 0 u eC
    have hpos : 0 < c := sg_gLitPos_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eC]
    exact ⟨int_modTotal_eq_sub_mul_divTotal u c, int_divTotal_bounds_pos u c hpos⟩

rare_step schemaArithRedModTotalNegOp :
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
    intro tm si hg _ vc hc
    have hg1 := hg _ (List.mem_cons_self ..)
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int2 si 1 c 0 u eC
    have hneg : c < 0 := sg_gLitNeg_int ‹si.terms 1 = some ⟨.int, c⟩› hg1
    eval_pat_simp; rw [← eC]
    exact ⟨int_modTotal_eq_sub_mul_divTotal u c, int_divTotal_bounds_neg u c hneg⟩

rare_step schemaArithRedModTotalSym :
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
    intro tm si _ _ vc hc
    have eC := patDenotes_imp_evalSimplePat? (by decide) hc
    bind_int2 si 0 u 1 v eC
    eval_pat_simp; rw [← eC]
    exact ⟨int_modTotal_eq_sub_mul_divTotal u v,
      int_divTotal_bounds_pos u v, int_divTotal_bounds_neg u v⟩

/-! ## 5. Bundled Rule Lists & Deterministic `"CPCR"` ROM Packaging -/

/-- All 60 verified arithmetic RARE rewrite rules (`VerifiedRewriteRule`). -/
def arithRewriteRules : List VerifiedRewriteRule :=
  [ ruleArithElimGtInt
  , ruleArithElimGtReal
  , ruleArithElimLtInt
  , ruleArithElimLtReal
  , ruleArithElimLeqInt
  , ruleArithElimLeqReal
  , ruleArithElimIntGt
  , ruleArithElimIntLt
  , ruleArithLeqNorm
  , ruleArithGeqTighten
  , ruleArithGeqNorm1Int
  , ruleArithGeqNorm1Real
  , ruleArithGeqNorm2Int
  , ruleArithGeqNorm2Real
  , ruleArithEqElimInt
  , ruleArithEqElimReal
  , ruleArithAbsEqInt
  , ruleArithAbsEqReal
  , ruleArithAbsIntGt
  , ruleArithAbsRealGt
  , ruleArithGeqIteLiftInt
  , ruleArithGeqIteLiftReal
  , ruleArithLeqIteLiftInt
  , ruleArithLeqIteLiftReal
  , ruleArithMaxGeq1Int
  , ruleArithMaxGeq1Real
  , ruleArithMaxGeq2Int
  , ruleArithMaxGeq2Real
  , ruleArithMinLt1Int
  , ruleArithMinLt1Real
  , ruleArithMinLt2Int
  , ruleArithMinLt2Real
  , ruleArithIntDivTotal
  , ruleArithIntDivTotalOne
  , ruleArithIntDivTotalZero
  , ruleArithDivTotalZeroInt
  , ruleArithIntDivTotalNeg
  , ruleArithIntModTotal
  , ruleArithIntModTotalOne
  , ruleArithIntModTotalZero
  , ruleArithIntModTotalNeg
  , ruleArithModOverMod1
  , ruleArithModOverMod
  , ruleArithModOverModMult
  , ruleArithDivisibleElim
  , ruleArithRealDivTotal
  , ruleArithDivTotalZeroReal
  , ruleArithRealDivTotalOne
  , ruleArithToIntElimToReal
  , ruleArithToIntElim
  , ruleArithToIntAddToReal
  , ruleArithIsIntToReal
  , ruleArithDivElimToReal1
  , ruleArithDivElimToReal2
  , ruleArithIntEqConflict
  , ruleArithIntEqConflictSymm
  , ruleArithIntGeqTighten
  , ruleArithToRealEq
  , ruleArithToRealLe
  , ruleArithToRealLt
  ]

/-- All 15 verified `arith_reduction` schemas (`VerifiedRule`). -/
def arithReductionSchemas : List VerifiedRule :=
  [ schemaArithRedIntAbs
  , schemaArithRedRealAbs
  , schemaArithRedIntDiv
  , schemaArithRedIntMod
  , schemaArithRedRealDiv
  , schemaArithRedIsInt
  , schemaArithRedToInt
  , schemaArithRedIntLog2
  , schemaArithRedDivTotalPos
  , schemaArithRedDivTotalNegOp
  , schemaArithRedDivTotalNegLit
  , schemaArithRedDivTotalSym
  , schemaArithRedModTotalPos
  , schemaArithRedModTotalNegOp
  , schemaArithRedModTotalSym
  ]

/-- Complete `Cpc.Rare.Lib.Arith` verified rule table (`75` rules: `60` rewrites + `15` schemas). -/
def arithVerifiedRules : List VerifiedRule :=
  [ toVerifiedRule ruleArithElimGtInt
  , toVerifiedRule ruleArithElimGtReal
  , toVerifiedRule ruleArithElimLtInt
  , toVerifiedRule ruleArithElimLtReal
  , toVerifiedRule ruleArithElimLeqInt
  , toVerifiedRule ruleArithElimLeqReal
  , toVerifiedRule ruleArithElimIntGt
  , toVerifiedRule ruleArithElimIntLt
  , toVerifiedRule ruleArithLeqNorm
  , toVerifiedRule ruleArithGeqTighten
  , toVerifiedRule ruleArithGeqNorm1Int
  , toVerifiedRule ruleArithGeqNorm1Real
  , toVerifiedRule ruleArithGeqNorm2Int
  , toVerifiedRule ruleArithGeqNorm2Real
  , toVerifiedRule ruleArithEqElimInt
  , toVerifiedRule ruleArithEqElimReal
  , toVerifiedRule ruleArithAbsEqInt
  , toVerifiedRule ruleArithAbsEqReal
  , toVerifiedRule ruleArithAbsIntGt
  , toVerifiedRule ruleArithAbsRealGt
  , toVerifiedRule ruleArithGeqIteLiftInt
  , toVerifiedRule ruleArithGeqIteLiftReal
  , toVerifiedRule ruleArithLeqIteLiftInt
  , toVerifiedRule ruleArithLeqIteLiftReal
  , toVerifiedRule ruleArithMaxGeq1Int
  , toVerifiedRule ruleArithMaxGeq1Real
  , toVerifiedRule ruleArithMaxGeq2Int
  , toVerifiedRule ruleArithMaxGeq2Real
  , toVerifiedRule ruleArithMinLt1Int
  , toVerifiedRule ruleArithMinLt1Real
  , toVerifiedRule ruleArithMinLt2Int
  , toVerifiedRule ruleArithMinLt2Real
  , toVerifiedRule ruleArithIntDivTotal
  , toVerifiedRule ruleArithIntDivTotalOne
  , toVerifiedRule ruleArithIntDivTotalZero
  , toVerifiedRule ruleArithDivTotalZeroInt
  , toVerifiedRule ruleArithIntDivTotalNeg
  , toVerifiedRule ruleArithIntModTotal
  , toVerifiedRule ruleArithIntModTotalOne
  , toVerifiedRule ruleArithIntModTotalZero
  , toVerifiedRule ruleArithIntModTotalNeg
  , toVerifiedRule ruleArithModOverMod1
  , toVerifiedRule ruleArithModOverMod
  , toVerifiedRule ruleArithModOverModMult
  , toVerifiedRule ruleArithDivisibleElim
  , toVerifiedRule ruleArithRealDivTotal
  , toVerifiedRule ruleArithDivTotalZeroReal
  , toVerifiedRule ruleArithRealDivTotalOne
  , toVerifiedRule ruleArithToIntElimToReal
  , toVerifiedRule ruleArithToIntElim
  , toVerifiedRule ruleArithToIntAddToReal
  , toVerifiedRule ruleArithIsIntToReal
  , toVerifiedRule ruleArithDivElimToReal1
  , toVerifiedRule ruleArithDivElimToReal2
  , toVerifiedRule ruleArithIntEqConflict
  , toVerifiedRule ruleArithIntEqConflictSymm
  , toVerifiedRule ruleArithIntGeqTighten
  , toVerifiedRule ruleArithToRealEq
  , toVerifiedRule ruleArithToRealLe
  , toVerifiedRule ruleArithToRealLt
  ] ++ arithReductionSchemas

/-- Deterministic `"CPCR"` binary ROM compiled from `arithVerifiedRules`. -/
def arithRomBytes : ByteArray :=
  (encodeVerifiedRom arithVerifiedRules).getD ByteArray.empty

end

public section

theorem arithRom_encode_isSome : (encodeVerifiedRom arithVerifiedRules).isSome = true :=
  encodeRom_isSome_of_bounded (by decide) (by decide)

/-- Semantic ROM soundness (`SemRomSound`) for `arithRomBytes` (`<= std3`). -/
theorem arithRom_sound : SemRomSound arithRomBytes := by
  have hs := arithRom_encode_isSome
  cases h : encodeVerifiedRom arithVerifiedRules with
  | none => simp [h] at hs
  | some rom =>
    have hEq : arithRomBytes = rom := by simp [arithRomBytes, h]
    rw [hEq]
    exact encodeVerifiedRom_sound h

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.Arith
