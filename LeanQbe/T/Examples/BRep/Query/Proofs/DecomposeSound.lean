/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Ref.Decompose
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge

/-!
# Soundness of Pure-Lean `PolySystem` Decomposition (`BRep/Query/Proofs/DecomposeSound.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean) exact real-solution-set preservation
proofs for `BRep/Query/Ref/Decompose.lean`:
1. Coordinate update `vecRSet` and `PolyExpr` combinator evaluation / `WellDefined` lemmas.
2. Exact substitution soundness:
   - `polySubst_eval`: `(polySubst p j rhs).eval xs = p.eval (vecRSet xs j (rhs.eval xs))`
   - `polySubst_wellDefined_iff`: exact `WellDefined` preservation for non-empty `rhs`.
3. Linear extraction & iterative elimination soundness:
   - `extractConstRat_sound`, `splitLinearInVar_sound`, `extractLinearVar_sound`
   - `elimLinearStep_holds_iff` & `elimLinear_holds_iff`.
4. Dulmage-Mendelsohn exact-partition soundness:
   - `finalizePartition_mem_iff`, `dmDecomposeEqs_mem_iff`.
5. Main theorems:
   - `decompose_sound`: `sys.holds xs ↔ (decomposeSystem sys).holds xs`
   - `decompose_reconstructSys_holds_iff`:
     `sys.holds xs ↔ (decomposeSystem sys).reconstructSys.holds xs`
   - `wp_theSolve_decompose_iff` & `wp_forEachSolve_decompose_iff`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit (list_getD_eq)

/-! ## 1. Tuple Update (`vecRSet`) & Plan Semantics (`LinearSubst.holds`, `DecompPlan.holds`) -/

@[expose] public section

/-- Functional coordinate update on `(gVecR k).denote`. -/
def vecRSet : {k : Nat} → (gVecR k).denote → Fin k → CReal → (gVecR k).denote
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, (_, rest), ⟨0, _⟩, v => (v, rest)
  | _ + 1, (x, rest), ⟨i + 1, hi⟩, v => (x, vecRSet rest ⟨i, Nat.lt_of_succ_lt_succ hi⟩ v)

/-- Exact satisfaction of a single recorded linear substitution `x_var = rhs` at `xs`. -/
def linearSubstHolds {k : Nat} (s : LinearSubst GTy.denote k)
    (xs : (gVecR k).denote) : Prop :=
  PolyExpr.WellDefined s.rhs ∧ vecRGet xs s.var = PolyExpr.eval s.rhs xs

/-- Exact satisfaction of a complete `DecompPlan` at `xs`:
every linear substitution holds, every equation in every ordered SCC block is well-defined
and vanishes at `xs`, and every substituted inequality holds at `xs`. -/
def decompPlanHolds {k : Nat} (plan : DecompPlan GTy.denote k)
    (xs : (gVecR k).denote) : Prop :=
  (∀ s ∈ plan.substs, linearSubstHolds s xs) ∧
  (∀ b ∈ plan.blocks, ∀ eq ∈ b.eqs,
    PolyExpr.WellDefined eq ∧ PolyExpr.eval eq xs = (0 : CReal)) ∧
  (∀ iq ∈ plan.remainingIneqs, iq.holds xs)

end

public theorem vecRGet_vecRSet_self {k : Nat} (xs : (gVecR k).denote) (j : Fin k) (v : CReal) :
    vecRGet (vecRSet xs j v) j = v := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rcases xs with ⟨x, rest⟩
    rcases j with ⟨idx, hidx⟩
    cases idx with
    | zero => rfl
    | succ idx' => exact ih rest ⟨idx', Nat.lt_of_succ_lt_succ hidx⟩

public theorem vecRGet_vecRSet_ne {k : Nat} (xs : (gVecR k).denote) {i j : Fin k}
    (hne : i ≠ j) (v : CReal) :
    vecRGet (vecRSet xs j v) i = vecRGet xs i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rcases xs with ⟨x, rest⟩
    rcases i with ⟨ii, hii⟩
    rcases j with ⟨jj, hjj⟩
    cases ii with
    | zero =>
      cases jj with
      | zero => exact absurd rfl hne
      | succ jj' => rfl
    | succ ii' =>
      cases jj with
      | zero => rfl
      | succ jj' =>
        apply ih rest
        intro heq
        apply hne
        exact Fin.ext (congrArg (· + 1) (congrArg Fin.val heq))

public theorem vecRSet_self {k : Nat} (xs : (gVecR k).denote) (j : Fin k) :
    vecRSet xs j (vecRGet xs j) = xs := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rcases xs with ⟨x, rest⟩
    rcases j with ⟨idx, hidx⟩
    cases idx with
    | zero => rfl
    | succ idx' =>
      simp only [vecRSet, vecRGet]
      rw [ih rest ⟨idx', Nat.lt_of_succ_lt_succ hidx⟩]

/-! ## 2. Monomial & `PolyExpr` Evaluation / `WellDefined` Lemmas -/

private theorem cRealPow_add_loc (x : CReal) (m n : Nat) :
    cRealPow x (m + n) = cRealPow x m * cRealPow x n := by
  induction m with
  | zero => simp [cRealPow, CReal.one_mul]
  | succ k ih => rw [Nat.succ_add, cRealPow, cRealPow, ih, CReal.mul_assoc]

private theorem monomialEval_insertExp {k : Nat} (i : Fin k) (e : Nat)
    (exps : List (Fin k × Nat)) (xs : (gVecR k).denote) :
    monomialEval (insertExp i e exps) xs = cRealPow (vecRGet xs i) e * monomialEval exps xs := by
  induction exps with
  | nil =>
    simp only [insertExp, monomialEval]
    by_cases he : e = 0
    · subst he; simp [monomialEval, cRealPow, CReal.one_mul]
    · have hbe : (e == 0) = false := beq_false_of_ne he
      simp [hbe, monomialEval, CReal.mul_one]
  | cons pair rest ih =>
    rcases pair with ⟨j, e'⟩
    simp only [insertExp]
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ite_true]
      by_cases hs : e + e' = 0
      · have he0 : e = 0 := by omega
        have he'0 : e' = 0 := by omega
        subst he0; subst he'0
        simp [monomialEval, cRealPow, CReal.one_mul]
      · have hbs : ((e + e') == 0) = false := beq_false_of_ne hs
        simp only [hbs, Bool.false_eq_true, ite_false, monomialEval]
        rw [cRealPow_add_loc, CReal.mul_assoc]
    · have hbij : (i == j) = false := beq_false_of_ne hij
      simp only [hbij, Bool.false_eq_true, ite_false, monomialEval, ih]
      grind

private theorem monomialEval_mulExps {k : Nat} (e1 e2 : List (Fin k × Nat))
    (xs : (gVecR k).denote) :
    monomialEval (mulExps e1 e2) xs = monomialEval e1 xs * monomialEval e2 xs := by
  unfold mulExps
  induction e2 generalizing e1 with
  | nil => simp [monomialEval, CReal.mul_one]
  | cons pair rest ih =>
    rcases pair with ⟨i, e⟩
    simp only [List.foldl_cons, monomialEval, ih, monomialEval_insertExp]
    grind

private theorem polyExpr_eval_append {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (p ++ q) xs = PolyExpr.eval p xs + PolyExpr.eval q xs := by
  induction p with
  | nil => simp [PolyExpr.eval, CReal.zero_add]
  | cons t ts ih => simp only [List.cons_append, PolyExpr.eval, ih]; grind

private theorem polyExpr_eval_polyRat {k : Nat} (q : Rat) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyRat (V := GTy.denote) (k := k) q) xs = CReal.ofRat q := by
  simp [polyRat, polyConst, PolyExpr.eval, PolyTerm.eval, RealExpr.eval, monomialEval,
    CReal.mul_one, CReal.add_zero]

private theorem polyExpr_eval_polyVar {k : Nat} (i : Fin k) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyVar (V := GTy.denote) i) xs = vecRGet xs i := by
  simp only [polyVar, PolyExpr.eval, PolyTerm.eval, RealExpr.eval, monomialEval, cRealPow]
  have h1 : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
  rw [h1]; grind

private theorem polyExpr_eval_polyNeg {k : Nat} (p : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polyNeg p) xs = -PolyExpr.eval p xs := by
  induction p with
  | nil => simp [polyNeg, PolyExpr.eval, CReal.neg_zero]
  | cons t ts ih =>
    simp only [polyNeg, List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval] at ih ⊢
    rw [ih]; grind

private theorem polyExpr_eval_polyScale {k : Nat} (c : RealExpr GTy.denote)
    (p : PolyExpr GTy.denote k) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyScale c p) xs = c.eval * PolyExpr.eval p xs := by
  induction p with
  | nil => simp [polyScale, PolyExpr.eval, CReal.mul_zero]
  | cons t ts ih =>
    simp only [polyScale, List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval] at ih ⊢
    rw [ih]; grind

private theorem polyExpr_eval_polySub {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polySub p q) xs = PolyExpr.eval p xs - PolyExpr.eval q xs := by
  rw [polySub, polyExpr_eval_append, polyExpr_eval_polyNeg, CReal.sub_eq_add_neg]

private theorem polyExpr_eval_polyMul {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polyMul p q) xs = PolyExpr.eval p xs * PolyExpr.eval q xs := by
  unfold polyMul
  induction p with
  | nil => simp [PolyExpr.eval, CReal.zero_mul]
  | cons t1 ts1 ih =>
    simp only [List.flatMap_cons, polyExpr_eval_append, PolyExpr.eval, ih]
    have hrow : PolyExpr.eval
        (q.map fun t2 => ⟨.mul t1.coeff t2.coeff, mulExps t1.exps t2.exps⟩) xs =
        t1.eval xs * PolyExpr.eval q xs := by
      clear ih
      induction q with
      | nil => simp [PolyExpr.eval, CReal.mul_zero]
      | cons t2 ts2 ihq =>
        simp only [List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval,
          monomialEval_mulExps] at ihq ⊢
        rw [ihq]; grind
    rw [hrow]; grind

private theorem polyExpr_eval_polyPow {k : Nat} (p : PolyExpr GTy.denote k) (n : Nat)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polyPow p n) xs = cRealPow (PolyExpr.eval p xs) n := by
  induction n with
  | zero => exact polyExpr_eval_polyRat 1 xs
  | succ m ih =>
    simp only [polyPow, cRealPow, polyExpr_eval_polyMul, ih]

private theorem polyPow_ne_nil {V : GTy → Type} {k : Nat} {p : PolyExpr V k}
    (hp : p ≠ []) (n : Nat) : polyPow p n ≠ [] := by
  induction n with
  | zero => simp [polyPow, polyRat, polyConst]
  | succ m ih =>
    simp only [polyPow, polyMul]
    cases hp_eq : p with
    | nil => exact absurd hp_eq hp
    | cons t ts =>
      cases hq_eq : polyPow (t :: ts) m with
      | nil => exact absurd (hp_eq ▸ hq_eq) ih
      | cons u us => simp

private theorem polyPow_wellDefined {k : Nat} {p : PolyExpr GTy.denote k}
    (hp : PolyExpr.WellDefined p) (n : Nat) : PolyExpr.WellDefined (polyPow p n) := by
  induction n with
  | zero =>
    intro t ht
    simp only [polyPow, polyRat, polyConst, List.mem_singleton] at ht
    subst ht; trivial
  | succ m ih =>
    intro t ht
    simp only [polyPow, polyMul, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨t1, ht1, t2, ht2, rfl⟩
    exact ⟨hp t1 ht1, ih t2 ht2⟩

/-! ## 3. Exact Substitution Soundness (`polySubst_eval` & `polySubst_wellDefined_iff`) -/

private theorem monomialEval_split_var {k : Nat} (j : Fin k) (exps : List (Fin k × Nat))
    (xs : (gVecR k).denote) :
    monomialEval exps xs =
      cRealPow (vecRGet xs j) (expInList j exps) * monomialEval (removeVarExps j exps) xs := by
  induction exps with
  | nil => simp [monomialEval, expInList, removeVarExps, cRealPow, CReal.one_mul]
  | cons pair rest ih =>
    rcases pair with ⟨i, e⟩
    simp only [monomialEval, expInList, removeVarExps]
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ite_true]
      rw [ih, cRealPow_add_loc, CReal.mul_assoc]
    · have hbij : (i == j) = false := beq_false_of_ne hij
      simp only [hbij, Bool.false_eq_true, ite_false, Nat.zero_add, monomialEval, ih]
      grind

private theorem monomialEval_removeVarExps_vecRSet {k : Nat} (j : Fin k)
    (exps : List (Fin k × Nat)) (xs : (gVecR k).denote) (v : CReal) :
    monomialEval (removeVarExps j exps) (vecRSet xs j v) =
      monomialEval (removeVarExps j exps) xs := by
  induction exps with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨i, e⟩
    simp only [removeVarExps]
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ite_true]
      exact ih
    · have hbij : (i == j) = false := beq_false_of_ne hij
      simp only [hbij, Bool.false_eq_true, ite_false, monomialEval, vecRGet_vecRSet_ne xs hij v, ih]

private theorem termSubst_eval {k : Nat} (t : PolyTerm GTy.denote k) (j : Fin k)
    (rhs : PolyExpr GTy.denote k) (xs : (gVecR k).denote) :
    PolyExpr.eval (termSubst t j rhs) xs =
      t.eval (vecRSet xs j (PolyExpr.eval rhs xs)) := by
  unfold termSubst
  dsimp only
  by_cases he : expInList j t.exps = 0
  · simp only [he, beq_self_eq_true, ite_true, PolyExpr.eval, PolyTerm.eval, CReal.add_zero]
    rw [monomialEval_split_var j t.exps (vecRSet xs j (PolyExpr.eval rhs xs)), he, cRealPow,
      CReal.one_mul, monomialEval_removeVarExps_vecRSet]
  · have hbe : (expInList j t.exps == 0) = false := beq_false_of_ne he
    simp only [hbe, Bool.false_eq_true, ite_false, polyExpr_eval_polyMul, polyExpr_eval_polyPow,
      PolyExpr.eval, PolyTerm.eval, CReal.add_zero]
    rw [monomialEval_split_var j t.exps (vecRSet xs j (PolyExpr.eval rhs xs)),
      vecRGet_vecRSet_self, monomialEval_removeVarExps_vecRSet]
    grind

/-- **Exact Polynomial Substitution Theorem**: evaluating `polySubst p j rhs` at `xs` equals
evaluating `p` at `vecRSet xs j (PolyExpr.eval rhs xs)`. -/
public theorem polySubst_eval {k : Nat} (p : PolyExpr GTy.denote k) (j : Fin k)
    (rhs : PolyExpr GTy.denote k) (xs : (gVecR k).denote) :
    PolyExpr.eval (polySubst p j rhs) xs =
      PolyExpr.eval p (vecRSet xs j (PolyExpr.eval rhs xs)) := by
  unfold polySubst
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, polyExpr_eval_append, PolyExpr.eval, termSubst_eval, ih]

/-- Substitution evaluation invariance when `xs` already satisfies `x_j = rhs(xs)`. -/
public theorem polySubst_eval_of_eq {k : Nat} (p : PolyExpr GTy.denote k) (j : Fin k)
    (rhs : PolyExpr GTy.denote k) {xs : (gVecR k).denote}
    (hx : vecRGet xs j = PolyExpr.eval rhs xs) :
    PolyExpr.eval (polySubst p j rhs) xs = PolyExpr.eval p xs := by
  rw [polySubst_eval, ← hx, vecRSet_self]

/-- **Exact `WellDefined` Preservation Under `polySubst`**: for any non-empty well-defined
`rhs`, `polySubst p j rhs` is well-defined iff `p` is well-defined. -/
public theorem polySubst_wellDefined_iff {k : Nat} (p : PolyExpr GTy.denote k) (j : Fin k)
    {rhs : PolyExpr GTy.denote k} (hne : rhs ≠ []) (hrhs : PolyExpr.WellDefined rhs) :
    PolyExpr.WellDefined (polySubst p j rhs) ↔ PolyExpr.WellDefined p := by
  constructor
  · intro hsub t ht
    have hterm : PolyExpr.WellDefined (termSubst t j rhs) := fun u hu =>
      hsub u (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
    unfold termSubst at hterm
    dsimp only at hterm
    by_cases he : expInList j t.exps = 0
    · simp only [he, beq_self_eq_true, ite_true] at hterm
      exact hterm ⟨t.coeff, removeVarExps j t.exps⟩ (by simp)
    · have hbe : (expInList j t.exps == 0) = false := beq_false_of_ne he
      simp only [hbe, Bool.false_eq_true, ite_false] at hterm
      have hpow_ne := polyPow_ne_nil hne (expInList j t.exps)
      cases hq : polyPow rhs (expInList j t.exps) with
      | nil => exact absurd hq hpow_ne
      | cons u us =>
        have hmem : (⟨.mul t.coeff u.coeff, mulExps (removeVarExps j t.exps) u.exps⟩ :
            PolyTerm GTy.denote k) ∈
            polyMul [⟨t.coeff, removeVarExps j t.exps⟩] (polyPow rhs (expInList j t.exps)) := by
          rw [hq]; simp [polyMul]
        exact (hterm _ hmem).1
  · intro hp u hu
    rcases List.mem_flatMap.mp hu with ⟨t, ht, hut⟩
    unfold termSubst at hut
    dsimp only at hut
    by_cases he : expInList j t.exps = 0
    · simp only [he, beq_self_eq_true, ite_true, List.mem_singleton] at hut
      subst hut; exact hp t ht
    · have hbe : (expInList j t.exps == 0) = false := beq_false_of_ne he
      simp only [hbe, Bool.false_eq_true, ite_false, polyMul, List.mem_flatMap, List.mem_singleton,
        List.mem_map] at hut
      rcases hut with ⟨t1, rfl, t2, ht2, rfl⟩
      exact ⟨hp t ht, polyPow_wellDefined hrhs (expInList j t.exps) t2 ht2⟩

/-- Exact inequality satisfaction preservation under `ineqSubst` when `x_j = rhs(xs)`. -/
public theorem ineqSubst_holds_iff {k : Nat} (iq : SemiAlgIneq GTy.denote k) (j : Fin k)
    {rhs : PolyExpr GTy.denote k} (hne : rhs ≠ []) (hrhs : PolyExpr.WellDefined rhs)
    {xs : (gVecR k).denote} (hx : vecRGet xs j = PolyExpr.eval rhs xs) :
    (ineqSubst iq j rhs).holds xs ↔ iq.holds xs := by
  simp only [ineqSubst, SemiAlgIneq.holds, SemiAlgIneq.WellDefined,
    polySubst_wellDefined_iff iq.poly j hne hrhs, polySubst_eval_of_eq iq.poly j rhs hx]

/-! ## 4. Linear Extraction & Iterative Linear Elimination Soundness -/

/-- Pure constant rational extraction is always well-defined and exact. -/
public theorem extractConstRat_sound (e : RealExpr GTy.denote) {q : Rat}
    (h : extractConstRat e = some q) :
    e.WellDefined ∧ e.eval = CReal.ofRat q := by
  induction e generalizing q with
  | rat r =>
    simp only [extractConstRat, Option.some.injEq] at h
    subst h; exact ⟨trivial, rfl⟩
  | neg a ih =>
    simp only [extractConstRat] at h
    cases ha : extractConstRat a with
    | none => rw [ha] at h; cases h
    | some qa =>
      rw [ha] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨hw, he⟩ := ih ha
      exact ⟨hw, by simp [RealExpr.eval, he, CReal.ofRat_neg]⟩
  | add a b iha ihb =>
    simp only [extractConstRat] at h
    cases ha : extractConstRat a with
    | none => rw [ha] at h; cases h
    | some qa =>
      cases hb : extractConstRat b with
      | none => rw [ha, hb] at h; cases h
      | some qb =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hwa, hea⟩ := iha ha
        obtain ⟨hwb, heb⟩ := ihb hb
        exact ⟨⟨hwa, hwb⟩, by simp [RealExpr.eval, hea, heb, CReal.ofRat_add]⟩
  | sub a b iha ihb =>
    simp only [extractConstRat] at h
    cases ha : extractConstRat a with
    | none => rw [ha] at h; cases h
    | some qa =>
      cases hb : extractConstRat b with
      | none => rw [ha, hb] at h; cases h
      | some qb =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hwa, hea⟩ := iha ha
        obtain ⟨hwb, heb⟩ := ihb hb
        exact ⟨⟨hwa, hwb⟩, by simp [RealExpr.eval, hea, heb, CReal.ofRat_sub]⟩
  | mul a b iha ihb =>
    simp only [extractConstRat] at h
    cases ha : extractConstRat a with
    | none => rw [ha] at h; cases h
    | some qa =>
      cases hb : extractConstRat b with
      | none => rw [ha, hb] at h; cases h
      | some qb =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hwa, hea⟩ := iha ha
        obtain ⟨hwb, heb⟩ := ihb hb
        exact ⟨⟨hwa, hwb⟩, by simp [RealExpr.eval, hea, heb, CReal.ofRat_mul]⟩
  | var _ => cases h
  | fst _ => cases h
  | snd _ => cases h
  | sqrt _ => cases h

private theorem monomialEval_eq_one_of_expsAllZero {k : Nat}
    {exps : List (Fin k × Nat)} (h : expsAllZero exps = true) (xs : (gVecR k).denote) :
    monomialEval exps xs = (1 : CReal) := by
  induction exps with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨i, e⟩
    simp only [expsAllZero, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨he, hrest⟩ := h
    subst he
    simp only [monomialEval, cRealPow, ih hrest, CReal.one_mul]

private theorem polyExpr_eval_reverse {k : Nat} (p : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval p.reverse xs = PolyExpr.eval p xs := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.reverse_cons, polyExpr_eval_append, PolyExpr.eval, ih, CReal.add_zero]
    exact CReal.add_comm _ _

private theorem polyExpr_wellDefined_reverse {k : Nat} (p : PolyExpr GTy.denote k) :
    PolyExpr.WellDefined p.reverse ↔ PolyExpr.WellDefined p := by
  constructor <;> intro h t ht <;> exact h t (by simpa using ht)

private theorem splitLinearInVarAux_sound {k : Nat} (j : Fin k)
    (p : PolyExpr GTy.denote k) (qAcc : Rat) (rAcc : PolyExpr GTy.denote k)
    {q : Rat} {r : PolyExpr GTy.denote k}
    (h : splitLinearInVarAux j p qAcc rAcc = some (q, r)) :
    ((PolyExpr.WellDefined p ∧ PolyExpr.WellDefined rAcc) ↔ PolyExpr.WellDefined r) ∧
    (∀ xs : (gVecR k).denote,
      CReal.ofRat qAcc * vecRGet xs j + PolyExpr.eval rAcc xs + PolyExpr.eval p xs =
        CReal.ofRat q * vecRGet xs j + PolyExpr.eval r xs) := by
  induction p generalizing qAcc rAcc with
  | nil =>
    simp only [splitLinearInVarAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, fun xs => ?_⟩
    · rw [polyExpr_wellDefined_reverse]
      exact ⟨fun h => h.2, fun h => ⟨fun _ ht => absurd ht List.not_mem_nil, h⟩⟩
    · rw [polyExpr_eval_reverse]; simp [PolyExpr.eval, CReal.add_zero]
  | cons t ts ih =>
    simp only [splitLinearInVarAux] at h
    by_cases he0 : expInList j t.exps = 0
    · simp only [he0, beq_self_eq_true, ite_true] at h
      obtain ⟨hwd, heval⟩ := ih qAcc (⟨t.coeff, removeVarExps j t.exps⟩ :: rAcc) h
      refine ⟨?_, fun xs => ?_⟩
      · rw [← hwd]
        constructor
        · rintro ⟨hpts, hracc⟩
          refine ⟨fun u hu => hpts u (List.mem_cons_of_mem t hu), fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact hpts t List.mem_cons_self
          · exact hracc u hmem
        · rintro ⟨hts, htr⟩
          refine ⟨fun u hu => ?_, fun u hu => htr u (List.mem_cons_of_mem _ hu)⟩
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact htr ⟨u.coeff, removeVarExps j u.exps⟩ List.mem_cons_self
          · exact hts u hmem
      · have heq := heval xs
        have ht_eval : t.eval xs =
            (⟨t.coeff, removeVarExps j t.exps⟩ : PolyTerm GTy.denote k).eval xs := by
          simp only [PolyTerm.eval]
          rw [monomialEval_split_var j t.exps xs, he0, cRealPow, CReal.one_mul]
        simp only [PolyExpr.eval] at heq ⊢
        rw [ht_eval]; grind
    · have hbe0 : (expInList j t.exps == 0) = false := beq_false_of_ne he0
      simp only [hbe0, Bool.false_eq_true, ite_false] at h
      by_cases hlin : (expInList j t.exps == 1 && expsAllZero (removeVarExps j t.exps)) = true
      · simp only [hlin, ite_true] at h
        cases hc : extractConstRat t.coeff with
        | none => rw [hc] at h; cases h
        | some c =>
          rw [hc] at h
          obtain ⟨hwd_c, heval_c⟩ := extractConstRat_sound t.coeff hc
          obtain ⟨hwd, heval⟩ := ih (qAcc + c) rAcc h
          simp only [Bool.and_eq_true, beq_iff_eq] at hlin
          obtain ⟨he1, hall0⟩ := hlin
          refine ⟨?_, fun xs => ?_⟩
          · rw [← hwd]
            constructor
            · rintro ⟨hpts, hracc⟩
              exact ⟨fun u hu => hpts u (List.mem_cons_of_mem t hu), hracc⟩
            · rintro ⟨hts, hracc⟩
              refine ⟨fun u hu => ?_, hracc⟩
              rcases List.mem_cons.mp hu with rfl | hmem
              · exact hwd_c
              · exact hts u hmem
          · have heq := heval xs
            have ht_eval : t.eval xs = CReal.ofRat c * vecRGet xs j := by
              simp only [PolyTerm.eval, heval_c]
              rw [monomialEval_split_var j t.exps xs, he1,
                monomialEval_eq_one_of_expsAllZero hall0 xs, cRealPow, cRealPow]
              grind
            simp only [PolyExpr.eval] at heq ⊢
            rw [CReal.ofRat_add] at heq
            rw [ht_eval]
            grind
      · simp only [hlin, Bool.false_eq_true, ite_false] at h; cases h

/-- Exact algebraic characterization of `splitLinearInVar`: when it returns `some (q, r)`,
`q ≠ 0`, `eq` and `r` have identical `WellDefined` guards, and `eq(xs) = q * x_j + r(xs)`. -/
public theorem splitLinearInVar_sound {k : Nat} (j : Fin k) (eq : PolyExpr GTy.denote k)
    {q : Rat} {r : PolyExpr GTy.denote k}
    (h : splitLinearInVar j eq = some (q, r)) :
    q ≠ 0 ∧
    (PolyExpr.WellDefined eq ↔ PolyExpr.WellDefined r) ∧
    (∀ xs : (gVecR k).denote,
      PolyExpr.eval eq xs = CReal.ofRat q * vecRGet xs j + PolyExpr.eval r xs) := by
  unfold splitLinearInVar at h
  cases haux : splitLinearInVarAux j eq 0 [] with
  | none => rw [haux] at h; cases h
  | some qr =>
    rcases qr with ⟨q', r'⟩
    rw [haux] at h
    by_cases hq0 : q' = 0
    · subst hq0; simp at h
    · have hbq : (q' == 0) = false := beq_false_of_ne hq0
      simp only [hbq, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hwd, heval⟩ := splitLinearInVarAux_sound j eq 0 [] haux
      refine ⟨hq0, ?_, fun xs => ?_⟩
      · rw [← hwd]
        exact ⟨fun he => ⟨he, fun _ ht => absurd ht List.not_mem_nil⟩, fun h => h.1⟩
      · have h1 := heval xs
        simp only [CReal.ofRat_zero, CReal.zero_mul, PolyExpr.eval, CReal.add_zero,
          CReal.zero_add] at h1
        exact h1

private theorem makeLinearRhs_sound {k : Nat} {q : Rat} (_hq : q ≠ 0)
    (r : PolyExpr GTy.denote k) :
    makeLinearRhs q r ≠ [] ∧
    (PolyExpr.WellDefined (makeLinearRhs q r) ↔ PolyExpr.WellDefined r) ∧
    (∀ xs : (gVecR k).denote,
      PolyExpr.eval (makeLinearRhs q r) xs =
        CReal.ofRat (-(1 : Rat) / q) * PolyExpr.eval r xs) := by
  unfold makeLinearRhs
  cases r with
  | nil =>
    refine ⟨by simp [polyRat, polyConst], ?_, fun xs => ?_⟩
    · constructor
      · intro _ _ ht; exact absurd ht List.not_mem_nil
      · intro _ t ht
        simp only [List.isEmpty_nil, ite_true, polyRat, polyConst, List.mem_singleton] at ht
        subst ht; trivial
    · simp only [List.isEmpty_nil, ite_true, polyExpr_eval_polyRat, PolyExpr.eval,
        CReal.mul_zero, CReal.ofRat_zero]
  | cons t ts =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    refine ⟨by simp [polyScale], ?_, fun xs => ?_⟩
    · constructor
      · intro h u hu
        have hmem : (⟨.mul (.rat (-(1 : Rat) / q)) u.coeff, u.exps⟩ : PolyTerm GTy.denote k) ∈
            polyScale (.rat (-(1 : Rat) / q)) (t :: ts) :=
          List.mem_map.mpr ⟨u, hu, rfl⟩
        exact (h _ hmem).2
      · intro h u hu
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        exact ⟨trivial, h v hv⟩
    · rw [polyExpr_eval_polyScale]; rfl

/-- **Exact Linear Variable Extraction Theorem**: whenever `extractLinearVar eq = some (j, rhs)`,
`rhs` is non-empty, `eq` and `rhs` have equivalent `WellDefined` guards, and
`eq(xs) = 0 ↔ x_j = rhs(xs)`. -/
public theorem extractLinearVar_sound {k : Nat} (eq : PolyExpr GTy.denote k)
    {j : Fin k} {rhs : PolyExpr GTy.denote k}
    (h : extractLinearVar eq = some (j, rhs)) :
    rhs ≠ [] ∧
    (PolyExpr.WellDefined eq ↔ PolyExpr.WellDefined rhs) ∧
    (∀ xs : (gVecR k).denote,
      PolyExpr.eval eq xs = (0 : CReal) ↔ vecRGet xs j = PolyExpr.eval rhs xs) := by
  unfold extractLinearVar at h
  suffices hgen : ∀ (js : List (Fin k)),
      extractLinearVarAux eq js = some (j, rhs) →
      rhs ≠ [] ∧
      (PolyExpr.WellDefined eq ↔ PolyExpr.WellDefined rhs) ∧
      (∀ xs : (gVecR k).denote,
        PolyExpr.eval eq xs = (0 : CReal) ↔ vecRGet xs j = PolyExpr.eval rhs xs) from
    hgen (allFins k) h
  intro js
  induction js with
  | nil => intro h; cases h
  | cons j0 rest ih =>
    intro haux
    simp only [extractLinearVarAux] at haux
    cases hsp : splitLinearInVar j0 eq with
    | none => rw [hsp] at haux; exact ih haux
    | some qr =>
      rcases qr with ⟨q, r⟩
      rw [hsp] at haux
      simp only [Option.some.injEq, Prod.mk.injEq] at haux
      obtain ⟨rfl, rfl⟩ := haux
      obtain ⟨hq, hwd_eq, heval_eq⟩ := splitLinearInVar_sound j0 eq hsp
      obtain ⟨hne, hwd_rhs, heval_rhs⟩ := makeLinearRhs_sound hq r
      refine ⟨hne, hwd_eq.trans hwd_rhs.symm, fun xs => ?_⟩
      rw [heval_eq xs, heval_rhs xs]
      have hqR : CReal.ofRat q ≠ (0 : CReal) := fun h0 => hq (CReal.ofRat_inj.mp h0)
      have hq_inv : CReal.ofRat (-(1 : Rat) / q) * CReal.ofRat q = (-1 : CReal) := by
        rw [← CReal.ofRat_mul, Rat.div_mul_cancel hq, CReal.ofRat_neg]; rfl
      have hq_inv' : CReal.ofRat q * CReal.ofRat (-(1 : Rat) / q) = (-1 : CReal) := by
        rw [CReal.mul_comm]; exact hq_inv
      constructor
      · intro h0
        have h1 := congrArg (CReal.ofRat (-(1 : Rat) / q) * ·) h0
        have h2 : CReal.ofRat (-(1 : Rat) / q) *
            (CReal.ofRat q * vecRGet xs j0 + PolyExpr.eval r xs) =
            -vecRGet xs j0 + CReal.ofRat (-(1 : Rat) / q) * PolyExpr.eval r xs := by
          rw [CReal.mul_add, ← CReal.mul_assoc, hq_inv]; grind
        rw [h2, CReal.mul_zero] at h1
        grind
      · intro hx
        rw [hx, ← CReal.mul_assoc, hq_inv']
        grind

private theorem findLinearEqAux_sound {k : Nat}
    (eqs seenRev : List (PolyExpr GTy.denote k))
    {sub : LinearSubst GTy.denote k} {restEqs : List (PolyExpr GTy.denote k)}
    (h : findLinearEqAux eqs seenRev = some (sub, restEqs)) :
    ∃ eq : PolyExpr GTy.denote k,
      extractLinearVar eq = some (sub.var, sub.rhs) ∧
      (∀ e : PolyExpr GTy.denote k,
        e ∈ seenRev.reverse ++ eqs ↔ (e = eq ∨ e ∈ restEqs)) := by
  induction eqs generalizing seenRev with
  | nil => cases h
  | cons eq rest ih =>
    simp only [findLinearEqAux] at h
    cases hex : extractLinearVar eq with
    | some jrhs =>
      rcases jrhs with ⟨j, rhs⟩
      rw [hex] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨eq, hex, fun e => ?_⟩
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h1 | rfl | h2)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h2)
      · rintro (rfl | h1 | h2)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
    | none =>
      rw [hex] at h
      obtain ⟨eq0, hex0, hmem⟩ := ih (eq :: seenRev) h
      refine ⟨eq0, hex0, fun e => ?_⟩
      have heq_list : (eq :: seenRev).reverse ++ rest = seenRev.reverse ++ eq :: rest := by
        simp [List.reverse_cons, List.append_assoc]
      rw [← heq_list]
      exact hmem e

/-- **Single Linear Elimination Step Soundness**: `elimLinearStep` preserves the EXACT real
solution set (including all `WellDefined` guards). -/
public theorem elimLinearStep_holds_iff {k : Nat}
    (eqs : List (PolyExpr GTy.denote k)) (ineqs : List (SemiAlgIneq GTy.denote k))
    {sub : LinearSubst GTy.denote k}
    {eqs' : List (PolyExpr GTy.denote k)} {ineqs' : List (SemiAlgIneq GTy.denote k)}
    (h : elimLinearStep eqs ineqs = some (sub, eqs', ineqs'))
    (xs : (gVecR k).denote) :
    (PolySystem.mk eqs ineqs).holds xs ↔
      (linearSubstHolds sub xs ∧ (PolySystem.mk eqs' ineqs').holds xs) := by
  unfold elimLinearStep at h
  cases hfind : findLinearEqAux eqs [] with
  | none => rw [hfind] at h; cases h
  | some pair =>
    rcases pair with ⟨sub0, restEqs⟩
    rw [hfind] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨eq0, hex0, hmem⟩ := findLinearEqAux_sound eqs [] hfind
    simp only [List.reverse_nil, List.nil_append] at hmem
    obtain ⟨hrhs_ne, hwd_eq0, heval_eq0⟩ := extractLinearVar_sound eq0 hex0
    constructor
    · rintro ⟨⟨hwd_eqs, hwd_ineqs⟩, hev_eqs, hiqs⟩
      have hwd0 : PolyExpr.WellDefined eq0 := hwd_eqs eq0 ((hmem eq0).mpr (Or.inl rfl))
      have hev0 : PolyExpr.eval eq0 xs = (0 : CReal) := hev_eqs eq0 ((hmem eq0).mpr (Or.inl rfl))
      have hrhs_wd : PolyExpr.WellDefined sub0.rhs := hwd_eq0.mp hwd0
      have hsub_eq : vecRGet xs sub0.var = PolyExpr.eval sub0.rhs xs := (heval_eq0 xs).mp hev0
      refine ⟨⟨hrhs_wd, hsub_eq⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro e' he'
        rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        exact (polySubst_wellDefined_iff e sub0.var hrhs_ne hrhs_wd).mpr
          (hwd_eqs e ((hmem e).mpr (Or.inr he)))
      · intro iq' hiq'
        rcases List.mem_map.mp hiq' with ⟨iq, hiq, rfl⟩
        exact (polySubst_wellDefined_iff iq.poly sub0.var hrhs_ne hrhs_wd).mpr (hwd_ineqs iq hiq)
      · intro e' he'
        rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        rw [polySubst_eval_of_eq e sub0.var sub0.rhs hsub_eq]
        exact hev_eqs e ((hmem e).mpr (Or.inr he))
      · intro iq' hiq'
        rcases List.mem_map.mp hiq' with ⟨iq, hiq, rfl⟩
        exact (ineqSubst_holds_iff iq sub0.var hrhs_ne hrhs_wd hsub_eq).mpr (hiqs iq hiq)
    · rintro ⟨⟨hrhs_wd, hsub_eq⟩, ⟨hwd_eqs', hwd_ineqs'⟩, hev_eqs', hiqs'⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro e he
        rcases (hmem e).mp he with rfl | hrest
        · exact hwd_eq0.mpr hrhs_wd
        · exact (polySubst_wellDefined_iff e sub0.var hrhs_ne hrhs_wd).mp
            (hwd_eqs' _ (List.mem_map.mpr ⟨e, hrest, rfl⟩))
      · intro iq hiq
        exact (polySubst_wellDefined_iff iq.poly sub0.var hrhs_ne hrhs_wd).mp
          (hwd_ineqs' _ (List.mem_map.mpr ⟨iq, hiq, rfl⟩))
      · intro e he
        rcases (hmem e).mp he with rfl | hrest
        · exact (heval_eq0 xs).mpr hsub_eq
        · rw [← polySubst_eval_of_eq e sub0.var sub0.rhs hsub_eq]
          exact hev_eqs' _ (List.mem_map.mpr ⟨e, hrest, rfl⟩)
      · intro iq hiq
        exact (ineqSubst_holds_iff iq sub0.var hrhs_ne hrhs_wd hsub_eq).mp
          (hiqs' _ (List.mem_map.mpr ⟨iq, hiq, rfl⟩))

private theorem elimLinearLoop_holds_iff {k : Nat} :
    ∀ (fuel : Nat) (accRev : List (LinearSubst GTy.denote k))
      (eqs : List (PolyExpr GTy.denote k)) (ineqs : List (SemiAlgIneq GTy.denote k))
      (xs : (gVecR k).denote),
      let (substs, remEqs, remIneqs) := elimLinearLoop fuel accRev eqs ineqs
      ((∀ s ∈ accRev, linearSubstHolds s xs) ∧ (PolySystem.mk eqs ineqs).holds xs) ↔
        ((∀ s ∈ substs, linearSubstHolds s xs) ∧ (PolySystem.mk remEqs remIneqs).holds xs)
  | 0, accRev, eqs, ineqs, xs => by
    simp only [elimLinearLoop, List.mem_reverse]
  | fuel + 1, accRev, eqs, ineqs, xs => by
    simp only [elimLinearLoop]
    cases hstep : elimLinearStep eqs ineqs with
    | none =>
      simp only [List.mem_reverse]
    | some res =>
      rcases res with ⟨sub, eqs', ineqs'⟩
      dsimp only
      have ih := elimLinearLoop_holds_iff fuel (sub :: accRev) eqs' ineqs' xs
      dsimp only at ih
      have h1 := elimLinearStep_holds_iff eqs ineqs hstep xs
      rw [← ih, h1]
      constructor
      · rintro ⟨hacc, hsub, hsys'⟩
        refine ⟨fun s hs => ?_, hsys'⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact hsub
        · exact hacc s hmem
      · rintro ⟨hacc, hsys'⟩
        exact ⟨fun s hs => hacc s (List.mem_cons_of_mem sub hs),
               hacc sub List.mem_cons_self, hsys'⟩

/-- **Full Iterative Linear Elimination Soundness**: `elimLinear` preserves the EXACT real
solution set of `sys`. -/
public theorem elimLinear_holds_iff {k : Nat} (sys : PolySystem GTy.denote k)
    (xs : (gVecR k).denote) :
    let (substs, remEqs, remIneqs) := elimLinear sys
    sys.holds xs ↔
      ((∀ s ∈ substs, linearSubstHolds s xs) ∧ (PolySystem.mk remEqs remIneqs).holds xs) := by
  unfold elimLinear
  have h := elimLinearLoop_holds_iff (min k sys.eqs.length) [] sys.eqs sys.ineqs xs
  dsimp only at h ⊢
  rw [← h]
  exact ⟨fun hs => ⟨fun _ ht => absurd ht List.not_mem_nil, hs⟩, fun h => h.2⟩

/-! ## 5. Exact-Partition Finalizer & Dulmage-Mendelsohn Block-Partition Soundness -/

private theorem natListContains_eq_true_iff (x : Nat) (xs : List Nat) :
    natListContains x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [natListContains]
  | cons y ys ih =>
    simp only [natListContains, List.mem_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp [hb, ih, hxy]

private theorem mem_natRangeAux_iff (start n idx : Nat) :
    idx ∈ natRangeAux start n ↔ start ≤ idx ∧ idx < start + n := by
  induction n generalizing start with
  | zero => simp [natRangeAux]
  | succ k ih =>
    simp only [natRangeAux, List.mem_cons, ih (start + 1)]
    omega

private theorem mem_natRange_iff (n idx : Nat) : idx ∈ natRange n ↔ idx < n := by
  unfold natRange
  rw [mem_natRangeAux_iff]
  omega

private theorem filterFreshIndices_spec (m : Nat) (idxs used : List Nat) :
    let (kept, used') := filterFreshIndices m idxs used
    (∀ i ∈ kept, i < m) ∧
    (∀ i, i ∈ used' ↔ i ∈ kept ∨ i ∈ used) := by
  induction idxs generalizing used with
  | nil =>
    simp [filterFreshIndices]
  | cons idx rest ih =>
    simp only [filterFreshIndices]
    by_cases hcond : (idx < m && !natListContains idx used) = true
    · simp only [hcond, ite_true]
      have hspec := ih (idx :: used)
      dsimp only at hspec ⊢
      obtain ⟨hkept, hused⟩ := hspec
      have hlt : idx < m := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1
      refine ⟨fun i hi => ?_, fun i => ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hm
        · exact hlt
        · exact hkept i hm
      · rw [hused i]
        simp only [List.mem_cons]
        constructor
        · rintro (h1 | rfl | h2)
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h2
        · rintro ((rfl | h1) | h2)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
    · have hbf : (decide (idx < m) && !natListContains idx used) = false := by
        cases hc : (decide (idx < m) && !natListContains idx used)
        · rfl
        · exact absurd hc hcond
      simp only [hbf, Bool.false_eq_true, ite_false]
      exact ih used

private theorem filterFreshBlocks_spec (m : Nat) (rawBlocks : List (List Nat)) (used : List Nat) :
    let (cleanBlocks, used') := filterFreshBlocks m rawBlocks used
    (∀ blk ∈ cleanBlocks, ∀ i ∈ blk, i < m) ∧
    (∀ i, i ∈ used' ↔ (∃ blk ∈ cleanBlocks, i ∈ blk) ∨ i ∈ used) := by
  induction rawBlocks generalizing used with
  | nil =>
    simp [filterFreshBlocks]
  | cons blk rest ih =>
    simp only [filterFreshBlocks]
    have h1 := filterFreshIndices_spec m blk used
    have h2 := ih (filterFreshIndices m blk used).2
    dsimp only at h1 h2 ⊢
    obtain ⟨hkept1, hused1⟩ := h1
    obtain ⟨hkept2, hused2⟩ := h2
    by_cases hempty : (filterFreshIndices m blk used).1.isEmpty = true
    · simp only [hempty, ite_true]
      have hnil : (filterFreshIndices m blk used).1 = [] := List.isEmpty_iff.mp hempty
      refine ⟨hkept2, fun i => ?_⟩
      rw [hused2 i, hused1 i, hnil]
      simp
    · have hbf : (filterFreshIndices m blk used).1.isEmpty = false := by
        cases hc : (filterFreshIndices m blk used).1.isEmpty
        · rfl
        · exact absurd hc hempty
      simp only [hbf, Bool.false_eq_true, ite_false]
      refine ⟨fun b hb i hi => ?_, fun i => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact hkept1 i hi
        · exact hkept2 b hb' i hi
      · rw [hused2 i, hused1 i]
        constructor
        · rintro (⟨b, hb, hi⟩ | hi | hu)
          · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, hi⟩
          · exact Or.inl ⟨_, List.mem_cons_self, hi⟩
          · exact Or.inr hu
        · rintro (⟨b, hb, hi⟩ | hu)
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inr (Or.inl hi)
            · exact Or.inl ⟨b, hb', hi⟩
          · exact Or.inr (Or.inr hu)

/-- **Exact Partition Guarantee of `finalizePartition`**: an equation index `idx` appears in
some block of `finalizePartition m rawBlocks` iff `idx < m`. -/
public theorem finalizePartition_mem_iff (m : Nat) (rawBlocks : List (List Nat)) (idx : Nat) :
    (∃ blk ∈ finalizePartition m rawBlocks, idx ∈ blk) ↔ idx < m := by
  unfold finalizePartition
  have hspec := filterFreshBlocks_spec m rawBlocks []
  dsimp only at hspec ⊢
  obtain ⟨hlt, hused⟩ := hspec
  have hused' : ∀ i, i ∈ (filterFreshBlocks m rawBlocks []).2 ↔
      ∃ blk ∈ (filterFreshBlocks m rawBlocks []).1, i ∈ blk := by
    intro i; simpa using hused i
  by_cases hm : (collectMissingIndices m (filterFreshBlocks m rawBlocks []).2).isEmpty = true
  · simp only [hm, ite_true]
    have hnil : collectMissingIndices m (filterFreshBlocks m rawBlocks []).2 = [] :=
      List.isEmpty_iff.mp hm
    constructor
    · rintro ⟨blk, hblk, hi⟩; exact hlt blk hblk idx hi
    · intro hidx
      apply Classical.byContradiction; intro hnot
      have hnotUsed : idx ∉ (filterFreshBlocks m rawBlocks []).2 := fun hu =>
        hnot ((hused' idx).mp hu)
      have hfalse : natListContains idx (filterFreshBlocks m rawBlocks []).2 = false := by
        cases hc : natListContains idx (filterFreshBlocks m rawBlocks []).2
        · rfl
        · exact absurd ((natListContains_eq_true_iff _ _).mp hc) hnotUsed
      have hmem : idx ∈ collectMissingIndices m (filterFreshBlocks m rawBlocks []).2 := by
        unfold collectMissingIndices
        rw [List.mem_filter]
        exact ⟨(mem_natRange_iff m idx).mpr hidx, by simp [hfalse]⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
  · have hbf : (collectMissingIndices m (filterFreshBlocks m rawBlocks []).2).isEmpty = false := by
      cases hc : (collectMissingIndices m (filterFreshBlocks m rawBlocks []).2).isEmpty
      · rfl
      · exact absurd hc hm
    simp only [hbf, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨blk, hblk, hi⟩
      rcases List.mem_append.mp hblk with h1 | h2
      · exact hlt blk h1 idx hi
      · simp only [List.mem_singleton] at h2
        subst h2
        unfold collectMissingIndices at hi
        rw [List.mem_filter] at hi
        exact (mem_natRange_iff m idx).mp hi.1
    · intro hidx
      by_cases hu : idx ∈ (filterFreshBlocks m rawBlocks []).2
      · obtain ⟨blk, hblk, hi⟩ := (hused' idx).mp hu
        exact ⟨blk, List.mem_append_left _ hblk, hi⟩
      · have hfalse : natListContains idx (filterFreshBlocks m rawBlocks []).2 = false := by
          cases hc : natListContains idx (filterFreshBlocks m rawBlocks []).2
          · rfl
          · exact absurd ((natListContains_eq_true_iff _ _).mp hc) hu
        refine ⟨collectMissingIndices m (filterFreshBlocks m rawBlocks []).2,
          List.mem_append_right _ List.mem_cons_self, ?_⟩
        unfold collectMissingIndices
        rw [List.mem_filter]
        exact ⟨(mem_natRange_iff m idx).mpr hidx, by simp [hfalse]⟩

/-- **Dulmage-Mendelsohn Exact Equation Partition Theorem**: `dmDecomposeEqs eqs` preserves
the EXACT set of equations (`∃ b ∈ dmDecomposeEqs eqs, eq ∈ b.eqs ↔ eq ∈ eqs`). -/
public theorem dmDecomposeEqs_mem_iff {V : GTy → Type} {k : Nat}
    (eqs : List (PolyExpr V k)) (eq : PolyExpr V k) :
    (∃ b ∈ dmDecomposeEqs eqs, eq ∈ b.eqs) ↔ eq ∈ eqs := by
  unfold dmDecomposeEqs
  by_cases hm : eqs.length = 0
  · have hnil : eqs = [] := List.eq_nil_of_length_eq_zero hm
    subst hnil
    simp
  · have hbm : (eqs.length == 0) = false := beq_false_of_ne hm
    simp only [hbm, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨b, hb, heq⟩
      rcases List.mem_map.mp hb with ⟨idxs, hidxs, rfl⟩
      simp only [buildBlockFromIndices] at heq
      rcases List.mem_map.mp heq with ⟨i, hi, rfl⟩
      have hilt : i < eqs.length := (finalizePartition_mem_iff eqs.length _ i).mp ⟨idxs, hidxs, hi⟩
      rw [list_getD_eq eqs polyZero hilt]
      exact List.getElem_mem hilt
    · intro heq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heq
      obtain ⟨idxs, hidxs, hmem⟩ := (finalizePartition_mem_iff eqs.length _ i).mpr hi
      refine ⟨buildBlockFromIndices eqs idxs, List.mem_map.mpr ⟨idxs, hidxs, rfl⟩, ?_⟩
      simp only [buildBlockFromIndices]
      refine List.mem_map.mpr ⟨i, hmem, ?_⟩
      exact list_getD_eq eqs polyZero hi

/-- `allBlockEqs` of `decomposeSystem sys` contains the exact same equations as `remainingEqs`. -/
public theorem allBlockEqs_mem_iff {V : GTy → Type} {k : Nat}
    (sys : PolySystem V k) (eq : PolyExpr V k) :
    eq ∈ (decomposeSystem sys).allBlockEqs ↔ eq ∈ (decomposeSystem sys).remainingEqs := by
  simp only [DecompPlan.allBlockEqs, List.mem_flatMap, decomposeSystem]
  exact dmDecomposeEqs_mem_iff (elimLinear sys).2.1 eq

/-! ## 6. Main Decomposition Soundness Theorems & `wp` Corollaries -/

/-- **Main Decomposition Soundness Theorem (`decompose_sound`)**:
the full pure-Lean linear elimination + Dulmage-Mendelsohn SCC block-triangular decomposition
preserves the EXACT real solution set of `sys` over `(gVecR k).denote`. -/
public theorem decompose_sound {k : Nat} (sys : PolySystem GTy.denote k)
    (xs : (gVecR k).denote) :
    sys.holds xs ↔ decompPlanHolds (decomposeSystem sys) xs := by
  have helim := elimLinear_holds_iff sys xs
  unfold decomposeSystem decompPlanHolds
  dsimp only at helim ⊢
  rw [helim]
  let remEqs := (elimLinear sys).2.1
  let remIneqs := (elimLinear sys).2.2
  have hpart := dmDecomposeEqs_mem_iff remEqs
  constructor
  · rintro ⟨hsubs, ⟨hwd_eqs, _⟩, hev_eqs, hiqs⟩
    refine ⟨hsubs, fun b hb eq heq => ?_, hiqs⟩
    have hmem : eq ∈ remEqs := (hpart eq).mp ⟨b, hb, heq⟩
    exact ⟨hwd_eqs eq hmem, hev_eqs eq hmem⟩
  · rintro ⟨hsubs, hblks, hiqs⟩
    refine ⟨hsubs, ⟨fun eq heq => ?_, fun iq hiq => (hiqs iq hiq).1⟩, fun eq heq => ?_, hiqs⟩
    · obtain ⟨b, hb, heqb⟩ := (hpart eq).mpr heq
      exact (hblks b hb eq heqb).1
    · obtain ⟨b, hb, heqb⟩ := (hpart eq).mpr heq
      exact (hblks b hb eq heqb).2

/-- **Reconstructed System Equivalence**: flattening `decomposeSystem sys` back to a
`PolySystem` via `reconstructSys` preserves the EXACT real solution set of `sys`. -/
public theorem decompose_reconstructSys_holds_iff {k : Nat} (sys : PolySystem GTy.denote k)
    (xs : (gVecR k).denote) :
    sys.holds xs ↔ (decomposeSystem sys).reconstructSys.holds xs := by
  rw [decompose_sound sys xs]
  let plan := decomposeSystem sys
  change decompPlanHolds plan xs ↔ plan.reconstructSys.holds xs
  have hsub_wd : ∀ s : LinearSubst GTy.denote k,
      PolyExpr.WellDefined (polySub (polyVar s.var) s.rhs) ↔ PolyExpr.WellDefined s.rhs := by
    intro s
    constructor
    · intro h t ht
      have hmem : (⟨.neg t.coeff, t.exps⟩ : PolyTerm GTy.denote k) ∈
          polySub (polyVar s.var) s.rhs := by
        simp only [polySub, List.mem_append, polyNeg, List.mem_map]
        exact Or.inr ⟨t, ht, rfl⟩
      exact h ⟨.neg t.coeff, t.exps⟩ hmem
    · intro h t ht
      simp only [polySub, polyVar, List.mem_append, List.mem_singleton, polyNeg,
        List.mem_map] at ht
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · trivial
      · exact h u hu
  have hsub_ev : ∀ s : LinearSubst GTy.denote k,
      PolyExpr.eval (polySub (polyVar s.var) s.rhs) xs = (0 : CReal) ↔
        vecRGet xs s.var = PolyExpr.eval s.rhs xs := by
    intro s
    rw [polyExpr_eval_polySub, polyExpr_eval_polyVar, CReal.sub_eq_zero_iff]
  constructor
  · rintro ⟨hsubs, hblks, hiqs⟩
    refine ⟨⟨?_, fun iq hiq => (hiqs iq hiq).1⟩, ?_, hiqs⟩
    · intro eq heq
      simp only [DecompPlan.reconstructSys, List.mem_append, List.mem_map,
        DecompPlan.allBlockEqs, List.mem_flatMap] at heq
      rcases heq with ⟨s, hs, rfl⟩ | ⟨b, hb, heqb⟩
      · exact (hsub_wd s).mpr (hsubs s hs).1
      · exact (hblks b hb eq heqb).1
    · intro eq heq
      simp only [DecompPlan.reconstructSys, List.mem_append, List.mem_map,
        DecompPlan.allBlockEqs, List.mem_flatMap] at heq
      rcases heq with ⟨s, hs, rfl⟩ | ⟨b, hb, heqb⟩
      · exact (hsub_ev s).mpr (hsubs s hs).2
      · exact (hblks b hb eq heqb).2
  · rintro ⟨⟨hwd_eqs, _⟩, hev_eqs, hiqs⟩
    refine ⟨fun s hs => ?_, fun b hb eq heqb => ?_, hiqs⟩
    · have hmem : polySub (polyVar s.var) s.rhs ∈ plan.reconstructSys.eqs := by
        simp only [DecompPlan.reconstructSys, List.mem_append, List.mem_map]
        exact Or.inl ⟨s, hs, rfl⟩
      exact ⟨(hsub_wd s).mp (hwd_eqs _ hmem), (hsub_ev s).mp (hev_eqs _ hmem)⟩
    · have hmem : eq ∈ plan.reconstructSys.eqs := by
        simp only [DecompPlan.reconstructSys, List.mem_append, DecompPlan.allBlockEqs,
          List.mem_flatMap]
        exact Or.inr ⟨b, hb, heqb⟩
      exact ⟨hwd_eqs eq hmem, hev_eqs eq hmem⟩

/-- **`wp (.theSolve ...)` Decomposition Congruence**: replacing `sys` by
`(decomposeSystem sys).reconstructSys` preserves weakest-precondition semantics identically. -/
public theorem wp_theSolve_decompose_iff {k : Nat} {b : GTy}
    (sys : PolySystem GTy.denote k)
    (kCont : (gVecR k).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    wp (.theSolve sys kCont) Q ↔
      wp (.theSolve (decomposeSystem sys).reconstructSys kCont) Q := by
  simp only [wp]
  constructor
  · rintro ⟨xs, hxs, huniq, hk⟩
    exact ⟨xs, (decompose_reconstructSys_holds_iff sys xs).mp hxs,
      fun ys hys => huniq ys ((decompose_reconstructSys_holds_iff sys ys).mpr hys), hk⟩
  · rintro ⟨xs, hxs, huniq, hk⟩
    exact ⟨xs, (decompose_reconstructSys_holds_iff sys xs).mpr hxs,
      fun ys hys => huniq ys ((decompose_reconstructSys_holds_iff sys ys).mp hys), hk⟩

/-- **`wp (.forEachSolve ...)` Decomposition Congruence**: replacing `sys` by
`(decomposeSystem sys).reconstructSys` preserves weakest-precondition semantics identically. -/
public theorem wp_forEachSolve_decompose_iff {k : Nat}
    (sys : PolySystem GTy.denote k)
    (body : (gVecR k).denote → GExpr GTy.denote .set) (Q : Set3 → Prop) :
    wp (.forEachSolve sys body) Q ↔
      wp (.forEachSolve (decomposeSystem sys).reconstructSys body) Q := by
  simp only [wp]
  constructor
  · rintro ⟨sols, hnd, hmem, hseq⟩
    exact ⟨sols, hnd, fun xs => (hmem xs).trans (decompose_reconstructSys_holds_iff sys xs), hseq⟩
  · rintro ⟨sols, hnd, hmem, hseq⟩
    exact ⟨sols, hnd,
      fun xs => (hmem xs).trans (decompose_reconstructSys_holds_iff sys xs).symm, hseq⟩

/-! ## 7. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 vecRGet_vecRSet_self
#assert_std3 vecRGet_vecRSet_ne
#assert_std3 vecRSet_self
#assert_std3 polySubst_eval
#assert_std3 polySubst_eval_of_eq
#assert_std3 polySubst_wellDefined_iff
#assert_std3 ineqSubst_holds_iff
#assert_std3 extractConstRat_sound
#assert_std3 splitLinearInVar_sound
#assert_std3 extractLinearVar_sound
#assert_std3 elimLinearStep_holds_iff
#assert_std3 elimLinear_holds_iff
#assert_std3 finalizePartition_mem_iff
#assert_std3 dmDecomposeEqs_mem_iff
#assert_std3 allBlockEqs_mem_iff
#assert_std3 decompose_sound
#assert_std3 decompose_reconstructSys_holds_iff
#assert_std3 wp_theSolve_decompose_iff
#assert_std3 wp_forEachSolve_decompose_iff

namespace DecomposeKit

open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit

public theorem cRealPow_add (x : CReal) (m n : Nat) :
    cRealPow x (m + n) = cRealPow x m * cRealPow x n := by
  induction m with
  | zero => simp [cRealPow, CReal.one_mul]
  | succ k ih => rw [Nat.succ_add, cRealPow, cRealPow, ih, CReal.mul_assoc]
public theorem polyExpr_eval_append {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (p ++ q) xs = PolyExpr.eval p xs + PolyExpr.eval q xs := by
  induction p with
  | nil => simp [PolyExpr.eval, CReal.zero_add]
  | cons t ts ih => simp only [List.cons_append, PolyExpr.eval, ih]; grind
public theorem polyExpr_eval_polyNeg {k : Nat} (p : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polyNeg p) xs = -PolyExpr.eval p xs := by
  induction p with
  | nil => simp [polyNeg, PolyExpr.eval, CReal.neg_zero]
  | cons t ts ih =>
    simp only [polyNeg, List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval] at ih ⊢
    rw [ih]; grind
public theorem polyExpr_eval_polyRat {k : Nat} (q : Rat) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyRat (V := GTy.denote) (k := k) q) xs = CReal.ofRat q := by
  simp [polyRat, polyConst, PolyExpr.eval, PolyTerm.eval, RealExpr.eval, monomialEval,
    CReal.mul_one, CReal.add_zero]
public theorem polyExpr_eval_polyScale {k : Nat} (c : RealExpr GTy.denote)
    (p : PolyExpr GTy.denote k) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyScale c p) xs = c.eval * PolyExpr.eval p xs := by
  induction p with
  | nil => simp [polyScale, PolyExpr.eval, CReal.mul_zero]
  | cons t ts ih =>
    simp only [polyScale, List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval] at ih ⊢
    rw [ih]; grind
public theorem polyExpr_eval_polyVar {k : Nat} (i : Fin k) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyVar (V := GTy.denote) i) xs = vecRGet xs i := by
  simp only [polyVar, PolyExpr.eval, PolyTerm.eval, RealExpr.eval, monomialEval, cRealPow]
  have h1 : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
  rw [h1]; grind
public theorem monomialEval_insertExp {k : Nat} (i : Fin k) (e : Nat)
    (exps : List (Fin k × Nat)) (xs : (gVecR k).denote) :
    monomialEval (insertExp i e exps) xs =
      cRealPow (vecRGet xs i) e * monomialEval exps xs := by
  induction exps with
  | nil =>
    unfold insertExp
    by_cases he : e = 0
    · subst he
      simp [monomialEval, cRealPow, CReal.one_mul]
    · have hbe : (e == 0) = false := beq_false_of_ne he
      simp [hbe, monomialEval, CReal.mul_one]
  | cons head rest ih =>
    rcases head with ⟨j, e'⟩
    unfold insertExp
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ite_true]
      by_cases hs : e + e' = 0
      · have he0 : e = 0 := Nat.eq_zero_of_add_eq_zero_right hs
        have he'0 : e' = 0 := Nat.eq_zero_of_add_eq_zero_left hs
        subst he0; subst he'0
        simp [monomialEval, cRealPow, CReal.one_mul]
      · have hbs : (e + e' == 0) = false := beq_false_of_ne hs
        simp only [hbs, Bool.false_eq_true, ite_false, monomialEval]
        rw [cRealPow_add, CReal.mul_assoc]
    · have hbij : (i == j) = false := beq_false_of_ne hij
      simp only [hbij, Bool.false_eq_true, ite_false, monomialEval, ih]
      grind
public theorem polyExpr_eval_polySub {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polySub p q) xs = PolyExpr.eval p xs - PolyExpr.eval q xs := by
  rw [polySub, polyExpr_eval_append, polyExpr_eval_polyNeg, CReal.sub_eq_add_neg]
public theorem monomialEval_mulExps {k : Nat} (e1 e2 : List (Fin k × Nat))
    (xs : (gVecR k).denote) :
    monomialEval (mulExps e1 e2) xs = monomialEval e1 xs * monomialEval e2 xs := by
  unfold mulExps
  induction e2 generalizing e1 with
  | nil => simp [monomialEval, CReal.mul_one]
  | cons pair rest ih =>
    rcases pair with ⟨i, e⟩
    simp only [List.foldl_cons, monomialEval, ih, monomialEval_insertExp]
    grind
public theorem polyExpr_eval_polyMul {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polyMul p q) xs = PolyExpr.eval p xs * PolyExpr.eval q xs := by
  unfold polyMul
  induction p with
  | nil => simp [PolyExpr.eval, CReal.zero_mul]
  | cons t1 ts1 ih =>
    simp only [List.flatMap_cons, polyExpr_eval_append, PolyExpr.eval, ih]
    have hrow : PolyExpr.eval
        (q.map fun t2 => ⟨.mul t1.coeff t2.coeff, mulExps t1.exps t2.exps⟩) xs =
        t1.eval xs * PolyExpr.eval q xs := by
      clear ih
      induction q with
      | nil => simp [PolyExpr.eval, CReal.mul_zero]
      | cons t2 ts2 ihq =>
        simp only [List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval,
          monomialEval_mulExps] at ihq ⊢
        rw [ihq]; grind
    rw [hrow]; grind

end DecomposeKit

end LeanQbe.T.Examples.BRep.Query.Proofs
