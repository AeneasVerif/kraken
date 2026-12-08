/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Sem
import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# Shared Width-Polymorphic BitVec Lemma Library (`Cpc.Rare.Lib.BvLemmas`)

Pure, tactic-free (`[M4]` compliant, `<= std3`) shared lemma library backing the
BitVec RARE rewrite libraries (`BvBasic`, `BvBitwise`, `BvArith`, `BvShift`, `BvExtract`):

1. **RARE Semantic & RPN Unpacking Lemmas**: `dynVal_bv_eq`, `dynVal_bv_eq_of_toNat`,
   stack-monotonic RPN `evalExpr` decomposition (`eAdd`, `eSub`, `eMul`, `eDiv`, `eMod`, `ePow2`),
   `evalBvx` (`pow2`, `negpow2`), and `evalPatPureOp?` characterizations for `bvnego`, `bvSize`,
   `bvsdiv`, `bvsrem`, `bvsmod`, `bvuaddo`, `bvsaddo`, `bvusubo`, `bvssubo`, `bvsdivo`, and
   3-ary `bvconcat`.
2. **Bitwise & 1-Bit ITE Lemmas**: width-polymorphic `bvnot`, `bvand`, `bvor`, `bvxor`,
   `bvnand`, `bvnor`, `bvxnor`, `bvcomp`, 1-bit `bvite` identities, variadic fold cancellation,
   and bitwise-over-concat pullup laws.
3. **Arithmetic, Division, Pow2 & Overflow Lemmas**: `bvneg`, `bvadd`, `bvsub`, `bvmul`,
   `bvudiv`, `bvurem`, `bvsdiv`, `bvsrem`, `bvsmod`, pow2 shift equivalences, and SMT-LIB 2.7
   overflow predicate characterizations (`bvnego`, `bvuaddo`, `bvsaddo`, `bvusubo`, `bvssubo`,
   `bvsdivo`).
4. **Comparison, Shift, Rotate, Extract, Extend & `ArithBvConv` Lemmas**: width-polymorphic
   order laws, constant shifts/rotations, nested/concat/sign-extend extractions, extend-vs-const
   equality & `bvult` laws, and `intToBv`/`ubvToInt` round-trips.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare

public section

/-! ## 1. `DynVal`, RPN `evalExpr`, `evalBvx`, and `evalPatPureOp?` Lemmas -/

theorem dynVal_bv_eq {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x : BitVec w1} {y : BitVec w2} (hw : w1 = w2)
    (h : ∀ i, i < w1 → x.getLsbD i = y.getLsbD i) :
    (⟨.bv w1, x⟩ : DynVal R U D) = ⟨.bv w2, y⟩ := by
  subst hw
  exact congrArg (Sigma.mk (SmtSort.bv w1)) (BitVec.eq_of_getLsbD_eq fun i hi => h i hi)

theorem dynVal_bv_eq_of_toNat {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x : BitVec w1} {y : BitVec w2} (hw : w1 = w2) (h : x.toNat = y.toNat) :
    (⟨.bv w1, x⟩ : DynVal R U D) = ⟨.bv w2, y⟩ := by
  subst hw
  exact congrArg (Sigma.mk (SmtSort.bv w1)) (BitVec.eq_of_toNat_eq h)

theorem dynVal_bv_cast_eq {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    (x : BitVec w1) (hw : w1 = w2) :
    (⟨.bv w2, x.cast hw⟩ : DynVal R U D) = ⟨.bv w1, x⟩ := by
  subst hw; rfl

theorem two_pow_eq_pred_mul_two {w : Nat} (hw : 0 < w) :
    2 ^ w = 2 ^ (w - 1) * 2 := by
  calc
    2 ^ w = 2 ^ (w - 1 + 1) := by rw [Nat.sub_add_cancel hw]
    _ = 2 ^ (w - 1) * 2 := Nat.pow_succ 2 (w - 1)

theorem bv_toNat_msb_iff {w : Nat} (_hw : 0 < w) (x : BitVec w) :
    x.msb = true ↔ 2 ^ (w - 1) ≤ x.toNat := by
  rw [BitVec.msb_eq_decide, decide_eq_true_eq]

theorem bvextract_getLsbD {w hi lo i : Nat} (x : BitVec w) (h : i < hi - lo + 1) :
    (Ops.Bv.bvextract hi lo x).getLsbD i = x.getLsbD (lo + i) := by
  have hle : i ≤ hi - lo := by omega
  simp [Ops.Bv.bvextract, hle]

theorem bv_toInt_eq_of_msb {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toInt = if x.msb then (x.toNat : Int) - (2 ^ w : Nat) else (x.toNat : Int) := by
  have hpow := two_pow_eq_pred_mul_two hw
  have hiff := bv_toNat_msb_iff hw x
  rw [BitVec.toInt_eq_toNat_cond]
  cases hm : x.msb with
  | false =>
    have hlt : x.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ x.toNat := fun h => by have := hiff.mpr h; rw [hm] at this; cases this
      omega
    have hcond : 2 * x.toNat < 2 ^ w := by omega
    simp [hcond]
  | true =>
    have hge : 2 ^ (w - 1) ≤ x.toNat := hiff.mp hm
    have hcond : ¬ (2 * x.toNat < 2 ^ w) := by omega
    simp [hcond]

theorem dynVal_eq_of_bv_eq {R : Type} {U D : Nat → Type} {w : Nat}
    {x y : BitVec w} (h : x = y) :
    (⟨.bv w, x⟩ : DynVal R U D) = ⟨.bv w, y⟩ :=
  congrArg (Sigma.mk (SmtSort.bv w)) h

theorem dynVal_eq_of_bool_iff {R : Type} {U D : Nat → Type} {P Q : Prop}
    (h : P ↔ Q) :
    (⟨.bool, P⟩ : DynVal R U D) = ⟨.bool, Q⟩ :=
  congrArg (Sigma.mk SmtSort.bool) (propext h)

theorem bitVec_ofNat_pow2_toNat {p w : Nat} (hp : p < w) :
    (BitVec.ofNat w (((2 : Int) ^ p).toNat)).toNat = 2 ^ p := by
  have hcast : ((2 : Int) ^ p).toNat = 2 ^ p := by
    have : (2 : Int) ^ p = Int.ofNat (2 ^ p) := by simp
    rw [this]; rfl
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (by decide) hp
  rw [hcast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem bitVec_ofNat_negPow2_toNat {p w : Nat} (hp : p < w) :
    (BitVec.ofNat w (((2 : Int) ^ w - (2 : Int) ^ p).toNat)).toNat = 2 ^ w - 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (by decide) hp
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hcast : ((2 : Int) ^ w - (2 : Int) ^ p).toNat = 2 ^ w - 2 ^ p := by
    have hw : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
    have hp' : (2 : Int) ^ p = ((2 ^ p : Nat) : Int) := by simp
    rw [hw, hp']; omega
  rw [hcast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem bitVec_ofNat_pow2_eq {p w : Nat} :
    BitVec.ofNat w (((2 : Int) ^ p).toNat) = BitVec.ofNat w (2 ^ p) := by
  have hcast : ((2 : Int) ^ p).toNat = 2 ^ p := by
    have : (2 : Int) ^ p = Int.ofNat (2 ^ p) := by simp
    rw [this]; rfl
  rw [hcast]

theorem bitVec_ofNat_negPow2_eq {p w : Nat} (hp : p < w) :
    BitVec.ofNat w (((2 : Int) ^ w - (2 : Int) ^ p).toNat) =
      Ops.Bv.bvneg (BitVec.ofNat w (2 ^ p)) := by
  apply BitVec.eq_of_toNat_eq
  rw [bitVec_ofNat_negPow2_toNat hp, Ops.Bv.bvneg, BitVec.toNat_neg]
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (by decide) hp
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

theorem bitVec_ofNat_one_toNat {w : Nat} (hw : 0 < w) :
    (BitVec.ofNat w 1).toNat = 1 := by
  have hlt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem evalBvx_pow2_iff (nums : Nat → Option Nat) (e1 e2 : List ExprOp)
    {w : Nat} {z : Int} :
    evalBvx nums .pow2 e1 e2 = some (w, z) ↔
      evalExpr nums e2 = some w ∧ 0 < w ∧
      ∃ p, evalExpr nums e1 = some p ∧ p < w ∧ z = (2 : Int) ^ p := by
  unfold evalBvx
  cases he2 : evalExpr nums e2 with
  | none => simp
  | some w2 =>
    by_cases hw : 0 < w2
    · simp only [hw, ↓reduceIte]
      cases he1 : evalExpr nums e1 with
      | none => simp
      | some p =>
        by_cases hp : p < w2
        · constructor
          · intro h
            simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, hw, p, rfl, hp, rfl⟩
          · rintro ⟨hwEq, _, p', he1', _, rfl⟩
            simp only [Option.some.injEq] at hwEq he1'
            subst hwEq; subst he1'
            simp only [hp, ↓reduceIte]
        · constructor
          · intro h; simp only [hp, ↓reduceIte, reduceCtorEq] at h
          · rintro ⟨hwEq, _, p', he1', hp', _⟩
            simp only [Option.some.injEq] at hwEq he1'
            subst hwEq; subst he1'; exact absurd hp' hp
    · constructor
      · intro h; simp [hw] at h
      · rintro ⟨hwEq, hwPos, _⟩
        simp only [Option.some.injEq] at hwEq
        subst hwEq; exact absurd hwPos hw

theorem evalBvx_negpow2_iff (nums : Nat → Option Nat) (e1 e2 : List ExprOp)
    {w : Nat} {z : Int} :
    evalBvx nums .negpow2 e1 e2 = some (w, z) ↔
      evalExpr nums e2 = some w ∧ 0 < w ∧
      ∃ p, evalExpr nums e1 = some p ∧ p < w ∧ z = (2 : Int) ^ w - (2 : Int) ^ p := by
  unfold evalBvx
  cases he2 : evalExpr nums e2 with
  | none => simp
  | some w2 =>
    by_cases hw : 0 < w2
    · simp only [hw, ↓reduceIte]
      cases he1 : evalExpr nums e1 with
      | none => simp
      | some p =>
        by_cases hp : p < w2
        · constructor
          · intro h
            simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, hw, p, rfl, hp, rfl⟩
          · rintro ⟨hwEq, _, p', he1', _, rfl⟩
            simp only [Option.some.injEq] at hwEq he1'
            subst hwEq; subst he1'
            simp only [hp, ↓reduceIte]
        · constructor
          · intro h; simp only [hp, ↓reduceIte, reduceCtorEq] at h
          · rintro ⟨hwEq, _, p', he1', hp', _⟩
            simp only [Option.some.injEq] at hwEq he1'
            subst hwEq; subst he1'; exact absurd hp' hp
    · constructor
      · intro h; simp [hw] at h
      · rintro ⟨hwEq, hwPos, _⟩
        simp only [Option.some.injEq] at hwEq
        subst hwEq; exact absurd hwPos hw

/-! ### Stack-Monotonic RPN `evalExpr` Decomposition -/

/-- Run a list of RPN tokens on a stack, returning the resulting stack. -/
def runExprStk (nums : Nat → Option Nat) : List ExprOp → List Nat → Option (List Nat)
  | [], stk => some stk
  | op :: ops, stk =>
    match evalExprStep nums op stk with
    | some stk' => runExprStk nums ops stk'
    | none => none

theorem evalExprGo_eq_runExprStk (nums : Nat → Option Nat) (ops : List ExprOp)
    (stk : List Nat) (v : Nat) :
    evalExprGo nums ops stk = some v ↔ runExprStk nums ops stk = some [v] := by
  induction ops generalizing stk with
  | nil =>
    cases stk with
    | nil => simp [evalExprGo, runExprStk]
    | cons a rest =>
      cases rest with
      | nil => simp [evalExprGo, runExprStk]
      | cons _ _ => simp [evalExprGo, runExprStk]
  | cons op ops ih =>
    simp only [evalExprGo, runExprStk]
    cases evalExprStep nums op stk with
    | none => simp
    | some stk' => exact ih stk'

theorem runExprStk_append (nums : Nat → Option Nat) (ops1 ops2 : List ExprOp)
    (stk out : List Nat) :
    runExprStk nums (ops1 ++ ops2) stk = some out ↔
      ∃ mid, runExprStk nums ops1 stk = some mid ∧ runExprStk nums ops2 mid = some out := by
  induction ops1 generalizing stk with
  | nil => simp [runExprStk]
  | cons op ops1 ih =>
    simp only [List.cons_append, runExprStk]
    cases evalExprStep nums op stk with
    | none => simp
    | some stk' => exact ih stk'

/-- Downward-closed stack-preservation property for a well-formed single-value RPN expression. -/
def ExprPreserves (e : List ExprOp) : Prop :=
  ∀ (nums : Nat → Option Nat) (tail out : List Nat),
    runExprStk nums e tail = some out →
    ∃ v, out = v :: tail ∧ ∀ tail2, tail2.length ≤ tail.length →
      runExprStk nums e tail2 = some (v :: tail2)

theorem runExprStk_singleton (nums : Nat → Option Nat) (op : ExprOp) (stk : List Nat) :
    runExprStk nums [op] stk = evalExprStep nums op stk := by
  simp only [runExprStk]
  cases evalExprStep nums op stk <;> rfl

theorem exprPreserves_pushi (imm : UInt64) : ExprPreserves [.pushi imm] := by
  intro nums tail out h
  rw [runExprStk_singleton] at h
  simp only [evalExprStep, maxRpnDepth] at h
  by_cases hlt : tail.length < 16
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
    refine ⟨imm.toNat, h.symm, fun tail2 hle => ?_⟩
    have hlt2 : tail2.length < 16 := by omega
    rw [runExprStk_singleton]
    simp [evalExprStep, maxRpnDepth, hlt2]
  · simp [hlt] at h

theorem exprPreserves_pushr (rn : Nat) : ExprPreserves [.pushr rn] := by
  intro nums tail out h
  rw [runExprStk_singleton] at h
  simp only [evalExprStep, maxRpnDepth] at h
  by_cases h1 : rn < maxNumRegs
  · by_cases h2 : tail.length < 16
    · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte] at h
      cases hnum : nums rn with
      | none => rw [hnum] at h; cases h
      | some v =>
        rw [hnum] at h
        by_cases hv : v < u64Limit
        · simp only [hv, ↓reduceIte, Option.some.injEq] at h
          refine ⟨v, h.symm, fun tail2 hle => ?_⟩
          have hlt2 : tail2.length < 16 := by omega
          rw [runExprStk_singleton]
          simp [evalExprStep, maxRpnDepth, h1, hlt2, hnum, hv]
        · simp [hv] at h
    · simp [h1, h2] at h
  · simp [h1] at h

theorem exprPreserves_bin {e1 e2 : List ExprOp} {op : ExprOp}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod) :
    ExprPreserves (e1 ++ e2 ++ [op]) := by
  intro nums tail out h
  rw [List.append_assoc, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums tail mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_append] at hm2
  rcases hm2 with ⟨mid2, hm2a, hm2b⟩
  rcases h2 nums (v1 :: tail) mid2 hm2a with ⟨v2, rfl, h2sh⟩
  rw [runExprStk_singleton] at hm2b
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [evalExprStep] at hm2b
      split at hm2b
      · rename_i hcond
        simp only [Option.some.injEq] at hm2b
        refine ⟨_, hm2b.symm, fun tail2 hle => ?_⟩
        rw [List.append_assoc, runExprStk_append]
        refine ⟨v1 :: tail2, h1sh tail2 hle, ?_⟩
        rw [runExprStk_append]
        refine ⟨v2 :: v1 :: tail2, h2sh (v1 :: tail2) (Nat.succ_le_succ hle), ?_⟩
        rw [runExprStk_singleton]
        simp [evalExprStep, hcond]
      · cases hm2b

theorem exprPreserves_pow2 {e1 : List ExprOp} (h1 : ExprPreserves e1) :
    ExprPreserves (e1 ++ [.pow2]) := by
  intro nums tail out h
  rw [runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums tail mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_singleton] at hm2
  simp only [evalExprStep] at hm2
  split at hm2
  · rename_i hcond
    simp only [Option.some.injEq] at hm2
    refine ⟨2 ^ v1, hm2.symm, fun tail2 hle => ?_⟩
    rw [runExprStk_append]
    refine ⟨v1 :: tail2, h1sh tail2 hle, ?_⟩
    rw [runExprStk_singleton]
    simp [evalExprStep, hcond]
  · cases hm2

theorem evalExpr_add_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.add]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      v1 + v2 < u64Limit ∧ v = v1 + v2 := by
  rw [evalExpr, evalExprGo_eq_runExprStk, List.append_assoc, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums [] mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_append] at hm2
  rcases hm2 with ⟨mid2, hm2a, hm2b⟩
  rcases h2 nums [v1] mid2 hm2a with ⟨v2, rfl, h2sh⟩
  rw [runExprStk_singleton] at hm2b
  simp only [evalExprStep] at hm2b
  split at hm2b
  · rename_i hlt
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hm2b
    exact ⟨v1, v2, (evalExprGo_eq_runExprStk ..).mpr (h1sh [] (Nat.le_refl 0)),
      (evalExprGo_eq_runExprStk ..).mpr (h2sh [] (Nat.zero_le 1)), hlt, hm2b.symm⟩
  · cases hm2b

theorem evalExpr_sub_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.sub]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      v2 ≤ v1 ∧ v = v1 - v2 := by
  rw [evalExpr, evalExprGo_eq_runExprStk, List.append_assoc, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums [] mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_append] at hm2
  rcases hm2 with ⟨mid2, hm2a, hm2b⟩
  rcases h2 nums [v1] mid2 hm2a with ⟨v2, rfl, h2sh⟩
  rw [runExprStk_singleton] at hm2b
  simp only [evalExprStep] at hm2b
  split at hm2b
  · rename_i hle
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hm2b
    exact ⟨v1, v2, (evalExprGo_eq_runExprStk ..).mpr (h1sh [] (Nat.le_refl 0)),
      (evalExprGo_eq_runExprStk ..).mpr (h2sh [] (Nat.zero_le 1)), hle, hm2b.symm⟩
  · cases hm2b

theorem evalExpr_mul_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.mul]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      v1 * v2 < u64Limit ∧ v = v1 * v2 := by
  rw [evalExpr, evalExprGo_eq_runExprStk, List.append_assoc, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums [] mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_append] at hm2
  rcases hm2 with ⟨mid2, hm2a, hm2b⟩
  rcases h2 nums [v1] mid2 hm2a with ⟨v2, rfl, h2sh⟩
  rw [runExprStk_singleton] at hm2b
  simp only [evalExprStep] at hm2b
  split at hm2b
  · rename_i hlt
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hm2b
    exact ⟨v1, v2, (evalExprGo_eq_runExprStk ..).mpr (h1sh [] (Nat.le_refl 0)),
      (evalExprGo_eq_runExprStk ..).mpr (h2sh [] (Nat.zero_le 1)), hlt, hm2b.symm⟩
  · cases hm2b

theorem evalExpr_div_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.div]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      0 < v2 ∧ v = v1 / v2 := by
  rw [evalExpr, evalExprGo_eq_runExprStk, List.append_assoc, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums [] mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_append] at hm2
  rcases hm2 with ⟨mid2, hm2a, hm2b⟩
  rcases h2 nums [v1] mid2 hm2a with ⟨v2, rfl, h2sh⟩
  rw [runExprStk_singleton] at hm2b
  simp only [evalExprStep] at hm2b
  split at hm2b
  · rename_i hpos
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hm2b
    exact ⟨v1, v2, (evalExprGo_eq_runExprStk ..).mpr (h1sh [] (Nat.le_refl 0)),
      (evalExprGo_eq_runExprStk ..).mpr (h2sh [] (Nat.zero_le 1)), hpos, hm2b.symm⟩
  · cases hm2b

theorem evalExpr_mod_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.mod]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      0 < v2 ∧ v = v1 % v2 := by
  rw [evalExpr, evalExprGo_eq_runExprStk, List.append_assoc, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums [] mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_append] at hm2
  rcases hm2 with ⟨mid2, hm2a, hm2b⟩
  rcases h2 nums [v1] mid2 hm2a with ⟨v2, rfl, h2sh⟩
  rw [runExprStk_singleton] at hm2b
  simp only [evalExprStep] at hm2b
  split at hm2b
  · rename_i hpos
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hm2b
    exact ⟨v1, v2, (evalExprGo_eq_runExprStk ..).mpr (h1sh [] (Nat.le_refl 0)),
      (evalExprGo_eq_runExprStk ..).mpr (h2sh [] (Nat.zero_le 1)), hpos, hm2b.symm⟩
  · cases hm2b

theorem evalExpr_pow2_mp {nums : Nat → Option Nat} {e1 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1)
    (h : evalExpr nums (e1 ++ [.pow2]) = some v) :
    ∃ v1, evalExpr nums e1 = some v1 ∧ v1 < 64 ∧ v = 2 ^ v1 := by
  rw [evalExpr, evalExprGo_eq_runExprStk, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums [] mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_singleton] at hm2
  simp only [evalExprStep] at hm2
  split at hm2
  · rename_i hlt
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hm2
    exact ⟨v1, (evalExprGo_eq_runExprStk ..).mpr (h1sh [] (Nat.le_refl 0)), hlt, hm2.symm⟩
  · cases hm2

/-! ### Additional `evalPatPureOp?` Characterizations for BV Operators -/

theorem evalPatPureOp?_bvnego_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvnego dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.bool, Ops.Bv.bvnego x⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; dsimp only
  constructor
  · intro h
    cases dvs with
    | nil => cases h
    | cons d rest =>
      cases rest with
      | cons _ _ =>
        rcases d with ⟨σ, x⟩; cases σ <;> simp at h
      | nil =>
        rcases d with ⟨σ, x⟩
        cases σ <;> try (cases h; done)
        simp only [Option.some.injEq] at h
        exact ⟨_, x, rfl, h.symm⟩
  · rintro ⟨w, x, rfl, rfl⟩; rfl

theorem evalPatPureOp?_bvSize_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvSize dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.int, Ops.Bv.bvsize x⟩ := by
  unfold evalPatPureOp? evalTheoryOp?; dsimp only
  constructor
  · intro h
    cases dvs with
    | nil => cases h
    | cons d rest =>
      cases rest with
      | cons _ _ =>
        rcases d with ⟨σ, x⟩; cases σ <;> simp at h
      | nil =>
        rcases d with ⟨σ, x⟩
        cases σ <;> try (cases h; done)
        simp only [Option.some.injEq] at h
        exact ⟨_, x, rfl, h.symm⟩
  · rintro ⟨w, x, rfl, rfl⟩; rfl

theorem evalPatPureOp?_bvsdiv_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsdiv dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvsdiv x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvsrem_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsrem dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvsrem x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvsmod_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsmod dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvsmod x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvuaddo_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvuaddo dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvuaddo x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvsaddo_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsaddo dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvsaddo x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvusubo_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvusubo dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvusubo x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvssubo_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvssubo dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvssubo x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvsdivo_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsdivo dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvsdivo x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

/-! ## 2. Width-Polymorphic Bitwise, 1-Bit ITE & Variadic Fold Lemmas -/

theorem bv1_cases (c : BitVec 1) : c = 0#1 ∨ c = 1#1 := by
  have hlt := c.isLt
  have h : c.toNat = 0 ∨ c.toNat = 1 := by omega
  rcases h with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h1))

theorem bvnot_zero_eq_allOnes (w : Nat) : Ops.Bv.bvnot (0#w) = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [Ops.Bv.bvnot, hi]

theorem bvnot_allOnes_eq_zero (w : Nat) : Ops.Bv.bvnot (BitVec.allOnes w) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [Ops.Bv.bvnot, hi]

theorem bvnot_ne_self {w : Nat} (hw : 0 < w) (x : BitVec w) : x ≠ Ops.Bv.bvnot x := by
  intro h
  have hb := congrArg (fun b : BitVec w => b.getLsbD 0) h
  simp [Ops.Bv.bvnot, hw] at hb

theorem bv_eq_not_iff {w : Nat} (x y : BitVec w) :
    (Ops.Bv.bvnot x = y) ↔ (x = Ops.Bv.bvnot y) := by
  constructor
  · intro h; rw [← h, Ops.Bv.bvnot_not]
  · intro h; rw [h, Ops.Bv.bvnot_not]

theorem bv_eq_xor_iff {w : Nat} (x y z : BitVec w) :
    (Ops.Bv.bvxor x y = z) ↔ (x = Ops.Bv.bvxor z y) := by
  constructor
  · intro h
    rw [← h]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvxor, hi]
  · intro h
    rw [h]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvxor, hi]

theorem bvnot_bvxor_left {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvnot (Ops.Bv.bvxor x y) = Ops.Bv.bvxor (Ops.Bv.bvnot x) y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [Ops.Bv.bvnot, Ops.Bv.bvxor, hi]

theorem bvxor_not_not {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvxor (Ops.Bv.bvnot x) (Ops.Bv.bvnot y) = Ops.Bv.bvxor x y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [Ops.Bv.bvnot, Ops.Bv.bvxor, hi]

theorem bvxor_allOnes_eq_not {w : Nat} (x : BitVec w) :
    Ops.Bv.bvxor x (BitVec.allOnes w) = Ops.Bv.bvnot x :=
  Ops.Bv.bvxor_allOnes x

theorem bvand_not_self_zero {w : Nat} (x : BitVec w) :
    Ops.Bv.bvand x (Ops.Bv.bvnot x) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [Ops.Bv.bvand, Ops.Bv.bvnot, hi]

theorem bvor_not_self_allOnes {w : Nat} (x : BitVec w) :
    Ops.Bv.bvor x (Ops.Bv.bvnot x) = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [Ops.Bv.bvor, Ops.Bv.bvnot, hi]

theorem bvand_concat_distrib {w1 w2 : Nat} (x z : BitVec w1) (y u : BitVec w2) :
    Ops.Bv.bvand (Ops.Bv.bvconcat x y) (Ops.Bv.bvconcat z u) =
      Ops.Bv.bvconcat (Ops.Bv.bvand x z) (Ops.Bv.bvand y u) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Ops.Bv.bvand, Ops.Bv.bvconcat, BitVec.getLsbD_and, BitVec.getLsbD_append]
  by_cases h : i < w2 <;> simp [h]

theorem bvor_concat_distrib {w1 w2 : Nat} (x z : BitVec w1) (y u : BitVec w2) :
    Ops.Bv.bvor (Ops.Bv.bvconcat x y) (Ops.Bv.bvconcat z u) =
      Ops.Bv.bvconcat (Ops.Bv.bvor x z) (Ops.Bv.bvor y u) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Ops.Bv.bvor, Ops.Bv.bvconcat, BitVec.getLsbD_or, BitVec.getLsbD_append]
  by_cases h : i < w2 <;> simp [h]

theorem bvxor_concat_distrib {w1 w2 : Nat} (x z : BitVec w1) (y u : BitVec w2) :
    Ops.Bv.bvxor (Ops.Bv.bvconcat x y) (Ops.Bv.bvconcat z u) =
      Ops.Bv.bvconcat (Ops.Bv.bvxor x z) (Ops.Bv.bvxor y u) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Ops.Bv.bvxor, Ops.Bv.bvconcat, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  by_cases h : i < w2 <;> simp [h]

/-! ## 3. Comparison & Order Lemmas -/

theorem bvule_zero_iff {w : Nat} (x : BitVec w) :
    Ops.Bv.bvule x (0#w) ↔ x = 0#w := by
  rw [Ops.Bv.bvule_iff]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simp at h ⊢; omega
  · intro h; subst h; simp

theorem bvult_one_iff {w : Nat} (hw : 0 < w) (x : BitVec w) :
    Ops.Bv.bvult x (BitVec.ofNat w 1) ↔ x = 0#w := by
  rw [Ops.Bv.bvult_iff, bitVec_ofNat_one_toNat hw]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simp; omega
  · intro h; subst h; simp

theorem bvult_zero_left_iff {w : Nat} (x : BitVec w) :
    Ops.Bv.bvult (0#w) x ↔ x ≠ 0#w := by
  rw [Ops.Bv.bvult_iff]
  constructor
  · intro h heq; subst heq; simp at h
  · intro h
    have hne : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
    simp; omega

theorem bvult_allOnes_iff {w : Nat} (x : BitVec w) :
    Ops.Bv.bvult x (BitVec.allOnes w) ↔ x ≠ BitVec.allOnes w := by
  rw [Ops.Bv.bvult_iff, BitVec.toNat_allOnes]
  have hlt := x.isLt
  constructor
  · intro h heq; subst heq; rw [BitVec.toNat_allOnes] at h; omega
  · intro h
    have hne : x.toNat ≠ 2 ^ w - 1 := fun h0 =>
      h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; exact h0))
    omega

theorem bvult_add_one_iff {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvult x (Ops.Bv.bvadd y (BitVec.ofNat w 1)) ↔
      (y ≠ BitVec.allOnes w ∧ Ops.Bv.bvule x y) := by
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvule_iff, Ops.Bv.bvadd, BitVec.toNat_add,
    bitVec_ofNat_one_toNat hw]
  have hy := y.isLt
  have hx := x.isLt
  by_cases hmax : y.toNat = 2 ^ w - 1
  · have hyEq : y = BitVec.allOnes w :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; exact hmax)
    have hwrap : (y.toNat + 1) % 2 ^ w = 0 := by
      have h1 : y.toNat + 1 = 2 ^ w := by omega
      rw [h1, Nat.mod_self]
    rw [hwrap]
    simp [hyEq]
  · have hne : y ≠ BitVec.allOnes w := fun h => hmax (by rw [h, BitVec.toNat_allOnes])
    have hlt : y.toNat + 1 < 2 ^ w := by omega
    rw [Nat.mod_eq_of_lt hlt]
    simp only [hne, ne_eq, not_false_eq_true, true_and]
    omega

theorem bvugt_bvurem_iff {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvugt (Ops.Bv.bvurem x y) y ↔ (y = 0#w ∧ Ops.Bv.bvugt x (0#w)) := by
  by_cases hy : y = 0#w
  · subst hy
    rw [Ops.Bv.bvurem_zero]
    simp
  · have hlt := Ops.Bv.bvurem_lt x hy
    rw [Ops.Bv.bvult_iff] at hlt
    rw [Ops.Bv.bvugt_iff]
    constructor
    · intro h; omega
    · rintro ⟨h0, _⟩; exact absurd h0 hy

/-! ## 4. Arithmetic, Pow2 & Overflow Predicate Lemmas -/

section DynHelpers

variable {R : Type} {U D : Nat → Type}

theorem bvneg_add_distrib {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvneg (Ops.Bv.bvadd x y) = Ops.Bv.bvadd (Ops.Bv.bvneg x) (Ops.Bv.bvneg y) := by
  simp only [Ops.Bv.bvneg, Ops.Bv.bvadd, BitVec.neg_add, BitVec.sub_eq_add_neg]

theorem bvmul_allOnes_eq_neg {w : Nat} (x : BitVec w) :
    Ops.Bv.bvmul x (BitVec.allOnes w) = Ops.Bv.bvneg x := by
  apply BitVec.eq_of_toNat_eq
  rw [Ops.Bv.bvmul, Ops.Bv.bvneg, BitVec.toNat_mul, BitVec.toNat_allOnes, BitVec.toNat_neg]
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hx := x.isLt
  by_cases hx0 : x.toNat = 0
  · simp [hx0]
  · have hmul : x.toNat * (2 ^ w - 1) = (x.toNat - 1) * 2 ^ w + (2 ^ w - x.toNat) := by
      have ha : x.toNat * (2 ^ w - 1) + x.toNat = x.toNat * 2 ^ w := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
      have hb : (x.toNat - 1) * 2 ^ w + 2 ^ w = x.toNat * 2 ^ w := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem bvudiv_pow2_toNat {w p : Nat} (hp : p < w) (x : BitVec w) :
    (Ops.Bv.bvudiv x (BitVec.ofNat w (2 ^ p))).toNat = x.toNat / 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (by decide) hp
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hne : BitVec.ofNat w (2 ^ p) ≠ 0#w := by
    intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_zero] at ht
    omega
  rw [Ops.Bv.bvudiv_of_ne_zero x hne, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem bvurem_pow2_toNat {w p : Nat} (hp : p < w) (x : BitVec w) :
    (Ops.Bv.bvurem x (BitVec.ofNat w (2 ^ p))).toNat = x.toNat % 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (by decide) hp
  change (x % BitVec.ofNat w (2 ^ p)).toNat = x.toNat % 2 ^ p
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem bvmul_pow2_eq_concat {w p u : Nat} (_hp : 0 < p) (hpw : p < w) (hu : u + p + 1 = w)
    (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvmul x (BitVec.ofNat w (2 ^ p))⟩ : DynVal R U D) =
      ⟨.bv ((u - 0 + 1) + p), Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 x) (0#p)⟩ := by
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (by decide) hpw
  apply dynVal_bv_eq_of_toNat (by omega)
  rw [Ops.Bv.bvmul, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [Ops.Bv.bvconcat, BitVec.toNat_append, BitVec.toNat_zero, Nat.shiftLeft_eq, Nat.or_zero]
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hu1 : u - 0 + 1 = w - p := by omega
  rw [hu1]
  have hpow : 2 ^ (w - p) * 2 ^ p = 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
  rw [← hpow, Nat.mul_mod_mul_right]

theorem bvmul_negPow2_eq_concat_neg {w p u : Nat} (hp : 0 < p) (hpw : p < w) (hu : u + p + 1 = w)
    (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvmul x (Ops.Bv.bvneg (BitVec.ofNat w (2 ^ p)))⟩ : DynVal R U D) =
      ⟨.bv ((u - 0 + 1) + p), Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 (Ops.Bv.bvneg x)) (0#p)⟩ := by
  have hneg : Ops.Bv.bvmul x (Ops.Bv.bvneg (BitVec.ofNat w (2 ^ p))) =
      Ops.Bv.bvmul (Ops.Bv.bvneg x) (BitVec.ofNat w (2 ^ p)) := by
    simp only [Ops.Bv.bvmul, Ops.Bv.bvneg, BitVec.mul_neg, BitVec.neg_mul]
  rw [hneg]
  exact bvmul_pow2_eq_concat hp hpw hu (Ops.Bv.bvneg x)

theorem bvmul_negPow2_eq_neg_concat {w p u : Nat} (hp : 0 < p) (hpw : p < w) (hu : u + p + 1 = w)
    (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvmul x (Ops.Bv.bvneg (BitVec.ofNat w (2 ^ p)))⟩ : DynVal R U D) =
      ⟨.bv ((u - 0 + 1) + p), Ops.Bv.bvneg (Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 x) (0#p))⟩ := by
  have h1 := bvmul_pow2_eq_concat (R := R) (U := U) (D := D) hp hpw hu x
  have hwEq : w = (u - 0 + 1) + p := by omega
  have hbv : Ops.Bv.bvmul x (BitVec.ofNat w (2 ^ p)) =
      (Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 x) (0#p)).cast hwEq.symm := by
    have h2 : (⟨.bv w, Ops.Bv.bvmul x (BitVec.ofNat w (2 ^ p))⟩ : DynVal R U D) =
        ⟨.bv w, (Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 x) (0#p)).cast hwEq.symm⟩ := by
      rw [h1, dynVal_bv_cast_eq]
    exact dynVal_bv_inj h2
  have hneg : Ops.Bv.bvmul x (Ops.Bv.bvneg (BitVec.ofNat w (2 ^ p))) =
      Ops.Bv.bvneg (Ops.Bv.bvmul x (BitVec.ofNat w (2 ^ p))) := by
    simp only [Ops.Bv.bvmul, Ops.Bv.bvneg, BitVec.mul_neg]
  rw [hneg, hbv]
  have hcastNeg :
      Ops.Bv.bvneg ((Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 x) (0#p)).cast hwEq.symm) =
        (Ops.Bv.bvneg (Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 x) (0#p))).cast hwEq.symm := by
    apply BitVec.eq_of_toNat_eq; simp [Ops.Bv.bvneg, hwEq]
  rw [hcastNeg, dynVal_bv_cast_eq]

theorem bvudiv_pow2_eq_concat {w p : Nat} (_hp : 0 < p) (hpw : p < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvudiv x (BitVec.ofNat w (2 ^ p))⟩ : DynVal R U D) =
      ⟨.bv (p + ((w - 1) - p + 1)), Ops.Bv.bvconcat (0#p) (Ops.Bv.bvextract (w - 1) p x)⟩ := by
  apply dynVal_bv_eq_of_toNat (by omega)
  rw [bvudiv_pow2_toNat hpw, Ops.Bv.bvconcat, BitVec.toNat_append, BitVec.toNat_zero,
    Nat.zero_shiftLeft, Nat.zero_or]
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have hlen : w - 1 - p + 1 = w - p := by omega
  rw [hlen]
  have hdivLt : x.toNat / 2 ^ p < 2 ^ (w - p) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)]
    have hpow : 2 ^ (w - p) * 2 ^ p = 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact x.isLt
  rw [Nat.mod_eq_of_lt hdivLt]

theorem bvurem_pow2_eq_concat {w nmp : Nat} (hnmp : 0 < nmp) (hlt : nmp < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvurem x (BitVec.ofNat w (2 ^ (w - nmp)))⟩ : DynVal R U D) =
      ⟨.bv (nmp + ((w - nmp - 1) - 0 + 1)),
        Ops.Bv.bvconcat (0#nmp) (Ops.Bv.bvextract (w - nmp - 1) 0 x)⟩ := by
  have hpLt : w - nmp < w := by omega
  apply dynVal_bv_eq_of_toNat (by omega)
  rw [bvurem_pow2_toNat hpLt, Ops.Bv.bvconcat, BitVec.toNat_append, BitVec.toNat_zero,
    Nat.zero_shiftLeft, Nat.zero_or]
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hlen : w - nmp - 1 - 0 + 1 = w - nmp := by omega
  rw [hlen]

theorem bvextract_msb_eq_one_iff {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (⟨.bv ((w - 1) - (w - 1) + 1), Ops.Bv.bvextract (w - 1) (w - 1) x⟩ : DynVal R U D) =
      ⟨.bv 1, 1#1⟩ ↔ x.msb = true := by
  have hw1 : (w - 1) - (w - 1) + 1 = 1 := by omega
  constructor
  · intro h
    have h' : (Ops.Bv.bvextract (w - 1) (w - 1) x).cast hw1 = 1#1 := by
      have : (⟨.bv 1, (Ops.Bv.bvextract (w - 1) (w - 1) x).cast hw1⟩ : DynVal R U D) =
          ⟨.bv 1, 1#1⟩ := by
        rw [dynVal_bv_cast_eq, h]
      exact dynVal_bv_inj this
    have hb := congrArg (fun b : BitVec 1 => b.getLsbD 0) h'
    simpa [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last] using hb
  · intro hmsb
    apply dynVal_bv_eq hw1
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last] at hmsb ⊢
    exact hmsb

theorem bvextract_msb_eq_bv1 {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (Ops.Bv.bvextract (w - 1) (w - 1) x).cast (by omega : (w - 1) - (w - 1) + 1 = 1) =
      BitVec.ofBool x.msb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last]

theorem bvextract_msb_eq_iff {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvextract (w - 1) (w - 1) x = Ops.Bv.bvextract (w - 1) (w - 1) y ↔
      x.msb = y.msb := by
  constructor
  · intro h
    have hget := congrArg (fun b => b.getLsbD 0) h
    simpa [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last] using hget
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last] using h

theorem bvnego_iff_eq_pow2 {w : Nat} (hw : 0 < w) (x : BitVec w) :
    Ops.Bv.bvnego x ↔ x = BitVec.ofNat w (2 ^ (w - 1)) := by
  have hmin : BitVec.intMin w = BitVec.ofNat w (2 ^ (w - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [BitVec.toNat_intMin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [Ops.Bv.bvnego, BitVec.negOverflow_eq, hmin]
  simp [hw]

theorem bvuaddo_iff_extract {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvuaddo x y ↔
      (⟨.bv (w - w + 1), Ops.Bv.bvextract w w
        (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y))⟩ : DynVal R U D) =
        ⟨.bv 1, 1#1⟩ := by
  have h1 : w - w + 1 = 1 := by omega
  have hsum : (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y)).toNat =
      x.toNat + y.toNat := by
    simp only [Ops.Bv.bvadd, Ops.Bv.bvconcat, BitVec.toNat_add, BitVec.toNat_append,
      BitVec.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or]
    have hx := x.isLt; have hy := y.isLt
    have hpow : 2 ^ (1 + w) = 2 ^ w + 2 ^ w := by rw [Nat.add_comm, Nat.pow_succ]; omega
    rw [Nat.mod_eq_of_lt (by omega)]
  have hbit : (Ops.Bv.bvextract w w
      (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y))).getLsbD 0 =
      decide (2 ^ w ≤ x.toNat + y.toNat) := by
    rw [bvextract_getLsbD _ (by omega), Nat.add_zero]
    change (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y)).toNat.testBit w =
      decide (2 ^ w ≤ x.toNat + y.toNat)
    rw [hsum, Nat.testBit_eq_decide_div_mod_eq]
    have hx := x.isLt; have hy := y.isLt
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    by_cases hge : 2 ^ w ≤ x.toNat + y.toNat
    · have hdivLt2 : (x.toNat + y.toNat) / 2 ^ w < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      have hdivGe1 : 1 ≤ (x.toNat + y.toNat) / 2 ^ w :=
        (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hdiv : (x.toNat + y.toNat) / 2 ^ w = 1 := by omega
      simp [hge, hdiv]
    · have hdiv : (x.toNat + y.toNat) / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hdiv]
  have huadd : Ops.Bv.bvuaddo x y ↔ 2 ^ w ≤ x.toNat + y.toNat := by
    unfold Ops.Bv.bvuaddo BitVec.uaddOverflow
    simp
  rw [huadd]
  constructor
  · intro h
    apply dynVal_bv_eq h1
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hbit]
    simpa [decide_eq_true_eq] using h
  · intro h
    have h' : (Ops.Bv.bvextract w w
        (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y))).cast h1 = 1#1 := by
      have : (⟨.bv 1, (Ops.Bv.bvextract w w
          (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y))).cast h1⟩ :
          DynVal R U D) = ⟨.bv 1, 1#1⟩ := by
        rw [dynVal_bv_cast_eq, h]
      exact dynVal_bv_inj this
    have hb := congrArg (fun b : BitVec 1 => b.getLsbD 0) h'
    simp only [BitVec.getLsbD_cast, hbit] at hb
    simpa [decide_eq_true_eq] using hb

theorem bvsaddo_iff_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvsaddo x y ↔ (x.msb = y.msb ∧ x.msb ≠ (Ops.Bv.bvadd x y).msb) := by
  unfold Ops.Bv.bvsaddo Ops.Bv.bvadd BitVec.saddOverflow
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  have hpow := two_pow_eq_pred_mul_two hw
  have h2i : ((2 : Int) ^ (w - 1)) = ((2 ^ (w - 1) : Nat) : Int) := by simp
  rw [h2i]
  have hxLt := x.isLt; have hyLt := y.isLt
  have hxI := bv_toInt_eq_of_msb hw x
  have hyI := bv_toInt_eq_of_msb hw y
  have hxM := bv_toNat_msb_iff hw x
  have hyM := bv_toNat_msb_iff hw y
  have hsM := bv_toNat_msb_iff hw (x + y)
  have haddNat : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w := BitVec.toNat_add x y
  cases hxm : x.msb <;> cases hym : y.msb <;>
    simp only [hxm, hym, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hxI hyI ⊢
  · have hxLo : x.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ x.toNat := fun h => by have := hxM.mpr h; rw [hxm] at this; cases this
      omega
    have hyLo : y.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ y.toNat := fun h => by have := hyM.mpr h; rw [hym] at this; cases this
      omega
    have hsum : (x + y).toNat = x.toNat + y.toNat := by rw [haddNat, Nat.mod_eq_of_lt (by omega)]
    rw [hxI, hyI]
    cases hsm : (x + y).msb
    · have hlo : (x + y).toNat < 2 ^ (w - 1) := by
        have : ¬ 2 ^ (w - 1) ≤ (x + y).toNat := fun h => by
          have := hsM.mpr h; rw [hsm] at this; cases this
        omega
      simp only [true_and, ne_eq, not_true_eq_false, iff_false]; omega
    · have hge : 2 ^ (w - 1) ≤ (x + y).toNat := hsM.mp hsm
      simp only [true_and, ne_eq, Bool.false_eq_true, not_false_eq_true, iff_true]; omega
  · have hxLo : x.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ x.toNat := fun h => by have := hxM.mpr h; rw [hxm] at this; cases this
      omega
    have hyHi : 2 ^ (w - 1) ≤ y.toNat := hyM.mp hym
    rw [hxI, hyI]
    simp only [false_and, iff_false]; omega
  · have hxHi : 2 ^ (w - 1) ≤ x.toNat := hxM.mp hxm
    have hyLo : y.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ y.toNat := fun h => by have := hyM.mpr h; rw [hym] at this; cases this
      omega
    rw [hxI, hyI]
    simp only [false_and, iff_false]; omega
  · have hxHi : 2 ^ (w - 1) ≤ x.toNat := hxM.mp hxm
    have hyHi : 2 ^ (w - 1) ≤ y.toNat := hyM.mp hym
    have hsum : (x + y).toNat = x.toNat + y.toNat - 2 ^ w := by
      have hdecomp : x.toNat + y.toNat = (x.toNat + y.toNat - 2 ^ w) + 2 ^ w := by omega
      calc
        (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w := haddNat
        _ = ((x.toNat + y.toNat - 2 ^ w) + 2 ^ w) % 2 ^ w := by rw [← hdecomp]
        _ = (x.toNat + y.toNat - 2 ^ w) % 2 ^ w := Nat.add_mod_right ..
        _ = x.toNat + y.toNat - 2 ^ w := Nat.mod_eq_of_lt (by omega)
    rw [hxI, hyI]
    cases hsm : (x + y).msb
    · have hlo : (x + y).toNat < 2 ^ (w - 1) := by
        have : ¬ 2 ^ (w - 1) ≤ (x + y).toNat := fun h => by
          have := hsM.mpr h; rw [hsm] at this; cases this
        omega
      simp only [true_and, ne_eq, Bool.true_eq_false, not_false_eq_true, iff_true]; omega
    · have hge : 2 ^ (w - 1) ≤ (x + y).toNat := hsM.mp hsm
      simp only [true_and, ne_eq, not_true_eq_false, iff_false]; omega

theorem bvusubo_iff_bvult {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvusubo x y ↔ Ops.Bv.bvult x y := by
  rw [Ops.Bv.bvusubo, Ops.Bv.bvult, BitVec.usubOverflow_eq, BitVec.ult]
  simp [BitVec.lt_def]

theorem bvssubo_iff_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvssubo x y ↔ (x.msb ≠ y.msb ∧ x.msb ≠ (Ops.Bv.bvsub x y).msb) := by
  unfold Ops.Bv.bvssubo Ops.Bv.bvsub BitVec.ssubOverflow
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  have hpow := two_pow_eq_pred_mul_two hw
  have h2i : ((2 : Int) ^ (w - 1)) = ((2 ^ (w - 1) : Nat) : Int) := by simp
  rw [h2i]
  have hxLt := x.isLt; have hyLt := y.isLt
  have hxI := bv_toInt_eq_of_msb hw x
  have hyI := bv_toInt_eq_of_msb hw y
  have hxM := bv_toNat_msb_iff hw x
  have hyM := bv_toNat_msb_iff hw y
  have hsM := bv_toNat_msb_iff hw (x - y)
  have hsubNat : (x - y).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w := BitVec.toNat_sub x y
  cases hxm : x.msb <;> cases hym : y.msb <;>
    simp only [hxm, hym, Bool.false_eq_true, ↓reduceIte] at hxI hyI ⊢
  · have hxLo : x.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ x.toNat := fun h => by have := hxM.mpr h; rw [hxm] at this; cases this
      omega
    have hyLo : y.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ y.toNat := fun h => by have := hyM.mpr h; rw [hym] at this; cases this
      omega
    rw [hxI, hyI]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]; omega
  · have hxLo : x.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ x.toNat := fun h => by have := hxM.mpr h; rw [hxm] at this; cases this
      omega
    have hyHi : 2 ^ (w - 1) ≤ y.toNat := hyM.mp hym
    have hdiff : (x - y).toNat = 2 ^ w - y.toNat + x.toNat := by
      rw [hsubNat, Nat.mod_eq_of_lt (by omega)]
    rw [hxI, hyI]
    cases hsm : (x - y).msb
    · have hlo : (x - y).toNat < 2 ^ (w - 1) := by
        have : ¬ 2 ^ (w - 1) ≤ (x - y).toNat := fun h => by
          have := hsM.mpr h; rw [hsm] at this; cases this
        omega
      simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, true_and, not_true_eq_false,
        iff_false]; omega
    · have hge : 2 ^ (w - 1) ≤ (x - y).toNat := hsM.mp hsm
      simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, and_self, iff_true]; omega
  · have hxHi : 2 ^ (w - 1) ≤ x.toNat := hxM.mp hxm
    have hyLo : y.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ y.toNat := fun h => by have := hyM.mpr h; rw [hym] at this; cases this
      omega
    have hdiff : (x - y).toNat = x.toNat - y.toNat := by
      rw [hsubNat]
      have hdecomp : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
      rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hxI, hyI]
    cases hsm : (x - y).msb
    · have hlo : (x - y).toNat < 2 ^ (w - 1) := by
        have : ¬ 2 ^ (w - 1) ≤ (x - y).toNat := fun h => by
          have := hsM.mpr h; rw [hsm] at this; cases this
        omega
      simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, and_self, iff_true]; omega
    · have hge : 2 ^ (w - 1) ≤ (x - y).toNat := hsM.mp hsm
      simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, true_and, not_true_eq_false,
        iff_false]; omega
  · have hxHi : 2 ^ (w - 1) ≤ x.toNat := hxM.mp hxm
    have hyHi : 2 ^ (w - 1) ≤ y.toNat := hyM.mp hym
    rw [hxI, hyI]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]; omega

theorem bvsdivo_iff_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvsdivo x y ↔ (x = BitVec.ofNat w (2 ^ (w - 1)) ∧ y = BitVec.allOnes w) := by
  have hmin : BitVec.intMin w = BitVec.ofNat w (2 ^ (w - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [BitVec.toNat_intMin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [Ops.Bv.bvsdivo, BitVec.sdivOverflow_eq, hmin]
  simp [hw]

theorem bvsdiv_eq_ite_bvudiv {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvsdiv x y =
      Ops.Core.smtIte (x.msb = false ∧ y.msb = false) (Ops.Bv.bvudiv x y)
        (Ops.Core.smtIte (x.msb = true ∧ y.msb = false)
          (Ops.Bv.bvneg (Ops.Bv.bvudiv (Ops.Bv.bvneg x) y))
          (Ops.Core.smtIte (x.msb = false ∧ y.msb = true)
            (Ops.Bv.bvneg (Ops.Bv.bvudiv x (Ops.Bv.bvneg y)))
            (Ops.Bv.bvudiv (Ops.Bv.bvneg x) (Ops.Bv.bvneg y)))) := by
  unfold Ops.Bv.bvsdiv BitVec.smtSDiv Ops.Bv.bvudiv Ops.Bv.bvneg
  cases x.msb <;> cases y.msb <;>
    simp [Ops.Core.smtIte]

theorem bvsrem_eq_ite_bvurem {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvsrem x y =
      Ops.Core.smtIte (x.msb = false ∧ y.msb = false) (Ops.Bv.bvurem x y)
        (Ops.Core.smtIte (x.msb = true ∧ y.msb = false)
          (Ops.Bv.bvneg (Ops.Bv.bvurem (Ops.Bv.bvneg x) y))
          (Ops.Core.smtIte (x.msb = false ∧ y.msb = true)
            (Ops.Bv.bvurem x (Ops.Bv.bvneg y))
            (Ops.Bv.bvneg (Ops.Bv.bvurem (Ops.Bv.bvneg x) (Ops.Bv.bvneg y))))) := by
  unfold Ops.Bv.bvsrem BitVec.srem Ops.Bv.bvurem Ops.Bv.bvneg
  cases x.msb <;> cases y.msb <;>
    simp [Ops.Core.smtIte]

theorem bvsmod_eq_ite_bvurem {w : Nat} (x y : BitVec w) :
    let absX := Ops.Core.smtIte (x.msb = true) (Ops.Bv.bvneg x) x
    let absY := Ops.Core.smtIte (y.msb = true) (Ops.Bv.bvneg y) y
    let u := Ops.Bv.bvurem absX absY
    Ops.Bv.bvsmod x y =
      Ops.Core.smtIte (u = 0#w) u
        (Ops.Core.smtIte (x.msb = false ∧ y.msb = false) u
          (Ops.Core.smtIte (x.msb = true ∧ y.msb = false)
            (Ops.Bv.bvadd (Ops.Bv.bvneg u) y)
            (Ops.Core.smtIte (x.msb = false ∧ y.msb = true)
              (Ops.Bv.bvadd u y)
              (Ops.Bv.bvneg u)))) := by
  dsimp only
  unfold Ops.Bv.bvsmod BitVec.smod Ops.Bv.bvurem Ops.Bv.bvneg Ops.Bv.bvadd
  cases hx : x.msb <;> cases hy : y.msb <;>
    · by_cases hu : BitVec.umod (if x.msb = true then -x else x)
          (if y.msb = true then -y else y) = 0#w <;>
        simp_all [Ops.Core.smtIte, BitVec.add_comm, BitVec.sub_eq_add_neg]

/-! ## 5. Shift & Rotation Lemmas -/

theorem bvshl_zero_left {w : Nat} (a : BitVec w) : Ops.Bv.bvshl (0#w) a = 0#w := by
  simp [Ops.Bv.bvshl]

theorem bvlshr_zero_left {w : Nat} (a : BitVec w) : Ops.Bv.bvlshr (0#w) a = 0#w := by
  simp [Ops.Bv.bvlshr]

theorem bvashr_zero_left {w : Nat} (a : BitVec w) : Ops.Bv.bvashr (0#w) a = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Ops.Bv.bvashr, hi]

theorem bvshl_const_ge {w amt : Nat} (hge : w ≤ amt) (hlt : amt < 2 ^ w) (x : BitVec w) :
    Ops.Bv.bvshl x (BitVec.ofNat w amt) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Ops.Bv.bvshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.getLsbD_shiftLeft]
  have hnot : ¬ amt ≤ i := by omega
  simp [hi, hnot]

theorem bvlshr_const_ge {w amt : Nat} (hge : w ≤ amt) (hlt : amt < 2 ^ w) (x : BitVec w) :
    Ops.Bv.bvlshr x (BitVec.ofNat w amt) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Ops.Bv.bvlshr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.getLsbD_ushiftRight]
  have hge' : w ≤ amt + i := by omega
  simp [BitVec.getLsbD_of_ge _ _ hge']

theorem bvshl_const_lt {w amt : Nat} (_hpos : 0 < amt) (hlt : amt < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvshl x (BitVec.ofNat w amt)⟩ : DynVal R U D) =
      ⟨.bv (((w - amt - 1) - 0 + 1) + amt),
        Ops.Bv.bvconcat (Ops.Bv.bvextract (w - amt - 1) 0 x) (0#amt)⟩ := by
  have h2 : amt < 2 ^ w := Nat.lt_trans hlt Nat.lt_two_pow_self
  apply dynVal_bv_eq (by omega)
  intro i hi
  rw [Ops.Bv.bvshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.getLsbD_shiftLeft]
  rw [Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases hia : i < amt
  · simp [hi, hia]
  · have hlt' : i - amt < w - amt - 1 - 0 + 1 := by omega
    simp [hi, hia, bvextract_getLsbD _ hlt']

theorem bvlshr_const_lt {w amt : Nat} (_hpos : 0 < amt) (hlt : amt < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvlshr x (BitVec.ofNat w amt)⟩ : DynVal R U D) =
      ⟨.bv (amt + ((w - 1) - amt + 1)),
        Ops.Bv.bvconcat (0#amt) (Ops.Bv.bvextract (w - 1) amt x)⟩ := by
  have h2 : amt < 2 ^ w := Nat.lt_trans hlt Nat.lt_two_pow_self
  apply dynVal_bv_eq (by omega)
  intro i hi
  rw [Ops.Bv.bvlshr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.getLsbD_ushiftRight]
  rw [Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases hia : i < (w - 1) - amt + 1
  · simp only [hia, ↓reduceIte]
    rw [bvextract_getLsbD _ hia]
  · have hge : w ≤ amt + i := by omega
    simp [hia, BitVec.getLsbD_of_ge _ _ hge]

theorem bvrepeat_bv1_getLsbD (k : Nat) (b : BitVec 1) (i : Nat) (hi : i < 1 * k) :
    (Ops.Bv.bvrepeat k b).getLsbD i = b.getLsbD 0 := by
  rw [Ops.Bv.bvrepeat, BitVec.getLsbD_replicate]
  simp only [Nat.one_mul] at hi
  simp [hi, Nat.mod_one]

theorem bvashr_const_lt {w amt : Nat} (_hpos : 0 < amt) (hlt : amt < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvashr x (BitVec.ofNat w amt)⟩ : DynVal R U D) =
      ⟨.bv (((w - 1) - (w - 1) + 1) * amt + ((w - 1) - amt + 1)),
        Ops.Bv.bvconcat (Ops.Bv.bvrepeat amt (Ops.Bv.bvextract (w - 1) (w - 1) x))
          (Ops.Bv.bvextract (w - 1) amt x)⟩ := by
  have h2 : amt < 2 ^ w := Nat.lt_trans hlt Nat.lt_two_pow_self
  have h1 : (w - 1) - (w - 1) + 1 = 1 := by omega
  apply dynVal_bv_eq (by rw [h1, Nat.one_mul]; omega)
  intro i hi
  have hnotW : ¬ w ≤ i := by omega
  rw [Ops.Bv.bvashr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.getLsbD_sshiftRight]
  rw [Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases hia : i < (w - 1) - amt + 1
  · have hsum : amt + i < w := by omega
    simp only [hnotW, decide_false, Bool.not_false, Bool.true_and, hia, hsum, ↓reduceIte]
    rw [bvextract_getLsbD _ hia]
  · have hge : ¬ (amt + i < w) := by omega
    have hsub : i - ((w - 1) - amt + 1) < amt := by omega
    simp only [hnotW, decide_false, Bool.not_false, Bool.true_and, hia, ↓reduceIte, hge,
      Ops.Bv.bvrepeat, BitVec.getLsbD_replicate, h1, Nat.one_mul, hsub, decide_true, Nat.mod_one]
    rw [bvextract_getLsbD _ (by omega), Nat.add_zero, BitVec.msb_eq_getLsbD_last]

theorem bvashr_const_ge {w amt : Nat} (hw : 0 < w) (hge : w ≤ amt) (hlt : amt < 2 ^ w)
    (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvashr x (BitVec.ofNat w amt)⟩ : DynVal R U D) =
      ⟨.bv (((w - 1) - (w - 1) + 1) * w),
        Ops.Bv.bvrepeat w (Ops.Bv.bvextract (w - 1) (w - 1) x)⟩ := by
  have h1 : (w - 1) - (w - 1) + 1 = 1 := by omega
  apply dynVal_bv_eq (by rw [h1, Nat.one_mul])
  intro i hi
  have hnotW : ¬ w ≤ i := by omega
  rw [Ops.Bv.bvashr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.getLsbD_sshiftRight]
  have hnot : ¬ (amt + i < w) := by omega
  simp only [hnotW, decide_false, Bool.not_false, Bool.true_and, hi, hnot, ↓reduceIte,
    Ops.Bv.bvrepeat, BitVec.getLsbD_replicate, h1, Nat.one_mul, decide_true, Nat.mod_one]
  rw [bvextract_getLsbD _ (by omega), Nat.add_zero, BitVec.msb_eq_getLsbD_last]

theorem bvrotateLeft_mod_zero {w amt : Nat} (_hw : 0 < w) (hmod : amt % w = 0) (x : BitVec w) :
    Ops.Bv.bvrotateLeft amt x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Ops.Bv.bvrotateLeft, BitVec.getLsbD_rotateLeft]
  simp [hi, hmod]

theorem bvrotateRight_mod_zero {w amt : Nat} (_hw : 0 < w) (hmod : amt % w = 0) (x : BitVec w) :
    Ops.Bv.bvrotateRight amt x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Ops.Bv.bvrotateRight, BitVec.getLsbD_rotateRight]
  simp [hi, hmod]

theorem bvrotateLeft_elim {w amt : Nat} (hw : 0 < w) (hne : amt % w ≠ 0) (x : BitVec w) :
    let m := amt % w
    (⟨.bv w, Ops.Bv.bvrotateLeft amt x⟩ : DynVal R U D) =
      ⟨.bv (((w - 1 - m) - 0 + 1) + ((w - 1) - (w - m) + 1)),
        Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1 - m) 0 x)
          (Ops.Bv.bvextract (w - 1) (w - m) x)⟩ := by
  dsimp only
  have hmLt : amt % w < w := Nat.mod_lt amt hw
  have hmPos : 0 < amt % w := Nat.pos_of_ne_zero hne
  apply dynVal_bv_eq (by omega)
  intro i hi
  rw [Ops.Bv.bvrotateLeft, BitVec.getLsbD_rotateLeft, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  have hlowLen : (w - 1) - (w - amt % w) + 1 = amt % w := by omega
  by_cases him : i < amt % w
  · have hlt : i < (w - 1) - (w - amt % w) + 1 := by omega
    simp only [him, hlt, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt]
  · have hnot : ¬ (i < (w - 1) - (w - amt % w) + 1) := by omega
    have hlt2 : i - ((w - 1) - (w - amt % w) + 1) < (w - 1 - amt % w) - 0 + 1 := by omega
    simp only [hi, decide_true, Bool.true_and, him, hnot, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt2, Nat.zero_add, hlowLen]

theorem bvrotateRight_elim {w amt : Nat} (hw : 0 < w) (hne : amt % w ≠ 0) (x : BitVec w) :
    let m := amt % w
    (⟨.bv w, Ops.Bv.bvrotateRight amt x⟩ : DynVal R U D) =
      ⟨.bv (((m - 1) - 0 + 1) + ((w - 1) - m + 1)),
        Ops.Bv.bvconcat (Ops.Bv.bvextract (m - 1) 0 x)
          (Ops.Bv.bvextract (w - 1) m x)⟩ := by
  dsimp only
  have hmLt : amt % w < w := Nat.mod_lt amt hw
  have hmPos : 0 < amt % w := Nat.pos_of_ne_zero hne
  apply dynVal_bv_eq (by omega)
  intro i hi
  rw [Ops.Bv.bvrotateRight, BitVec.getLsbD_rotateRight, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  have hlowLen : (w - 1) - amt % w + 1 = w - amt % w := by omega
  by_cases him : i < w - amt % w
  · have hlt : i < (w - 1) - amt % w + 1 := by omega
    simp only [him, hlt, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt, Nat.add_comm]
  · have hnot : ¬ (i < (w - 1) - amt % w + 1) := by omega
    have hlt2 : i - ((w - 1) - amt % w + 1) < (amt % w - 1) - 0 + 1 := by omega
    simp only [hi, decide_true, Bool.true_and, him, hnot, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt2, Nat.zero_add, hlowLen]

/-! ## 6. Extract, Concat, Extend & Extend-vs-Const Lemmas -/

theorem bvextract_whole_dyn {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 x⟩ : DynVal R U D) = ⟨.bv w, x⟩ := by
  apply dynVal_bv_eq (by omega)
  intro i hi
  rw [bvextract_getLsbD _ hi, Nat.zero_add]

theorem bvextract_extract_dyn {w i j k l : Nat} (hij : i ≤ j) (hkl : k ≤ l) (hbound : i + l ≤ j)
    (x : BitVec w) :
    (⟨.bv (l - k + 1), Ops.Bv.bvextract l k (Ops.Bv.bvextract j i x)⟩ : DynVal R U D) =
      ⟨.bv ((i + l) - (i + k) + 1), Ops.Bv.bvextract (i + l) (i + k) x⟩ := by
  apply dynVal_bv_eq (by omega)
  intro t ht
  have ht1 : k + t < j - i + 1 := by omega
  have ht2 : t < (i + l) - (i + k) + 1 := by omega
  rw [bvextract_getLsbD _ ht, bvextract_getLsbD _ ht1, bvextract_getLsbD _ ht2, Nat.add_assoc]

theorem bvextract_not_eq {w hi lo : Nat} (hlo : lo ≤ hi) (hhi : hi < w) (x : BitVec w) :
    Ops.Bv.bvextract hi lo (Ops.Bv.bvnot x) = Ops.Bv.bvnot (Ops.Bv.bvextract hi lo x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hlt : lo + t < w := by omega
  simp only [Ops.Bv.bvnot, BitVec.getLsbD_not, bvextract_getLsbD _ ht, ht, hlt, decide_true,
    Bool.true_and]

theorem bvextract_concat_low {wx wy hi lo : Nat} (hle : lo ≤ hi) (hhi : hi < wy)
    (x : BitVec wx) (y : BitVec wy) :
    Ops.Bv.bvextract hi lo (Ops.Bv.bvconcat x y) = Ops.Bv.bvextract hi lo y := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hlt : lo + t < wy := by omega
  rw [bvextract_getLsbD _ ht, bvextract_getLsbD _ ht, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  simp [hlt]

theorem bvextract_concat_high {wx wy hi lo : Nat} (hlo : wy ≤ lo) (hle : lo ≤ hi)
    (x : BitVec wx) (y : BitVec wy) :
    (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo (Ops.Bv.bvconcat x y)⟩ : DynVal R U D) =
      ⟨.bv ((hi - wy) - (lo - wy) + 1), Ops.Bv.bvextract (hi - wy) (lo - wy) x⟩ := by
  apply dynVal_bv_eq (by omega)
  intro t ht
  have hnot : ¬ (lo + t < wy) := by omega
  have hsub : lo + t - wy = (lo - wy) + t := by omega
  have ht2 : t < (hi - wy) - (lo - wy) + 1 := by omega
  rw [bvextract_getLsbD _ ht, bvextract_getLsbD _ ht2, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  simp [hnot, hsub]

theorem bvextract_concat_split {wx wy hi lo : Nat} (hlo : lo < wy) (hhi : wy ≤ hi)
    (x : BitVec wx) (y : BitVec wy) :
    (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo (Ops.Bv.bvconcat x y)⟩ : DynVal R U D) =
      ⟨.bv (((hi - wy) - 0 + 1) + ((wy - 1) - lo + 1)),
        Ops.Bv.bvconcat (Ops.Bv.bvextract (hi - wy) 0 x) (Ops.Bv.bvextract (wy - 1) lo y)⟩ := by
  apply dynVal_bv_eq (by omega)
  intro t ht
  simp only [bvextract_getLsbD _ ht, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases hty : t < (wy - 1) - lo + 1
  · have hlt : lo + t < wy := by omega
    simp only [hty, hlt, ↓reduceIte]
    rw [bvextract_getLsbD _ hty]
  · have hge : ¬ (lo + t < wy) := by omega
    have hlt2 : t - ((wy - 1) - lo + 1) < (hi - wy) - 0 + 1 := by omega
    have hsub : lo + t - wy = t - ((wy - 1) - lo + 1) := by omega
    simp only [hty, hge, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt2, Nat.zero_add, hsub]

theorem bvconcat_extract_merge_dyn {w hi1 lo1 hi2 lo2 : Nat}
    (hlo2 : lo2 ≤ hi2) (hadj : lo1 = hi2 + 1) (hlo1 : lo1 ≤ hi1) (x : BitVec w) :
    (⟨.bv ((hi1 - lo1 + 1) + (hi2 - lo2 + 1)),
      Ops.Bv.bvconcat (Ops.Bv.bvextract hi1 lo1 x) (Ops.Bv.bvextract hi2 lo2 x)⟩ : DynVal R U D) =
      ⟨.bv (hi1 - lo2 + 1), Ops.Bv.bvextract hi1 lo2 x⟩ := by
  apply dynVal_bv_eq (by omega)
  intro t ht
  have ht2 : t < hi1 - lo2 + 1 := by omega
  rw [Ops.Bv.bvconcat, BitVec.getLsbD_append, bvextract_getLsbD _ ht2]
  by_cases h1 : t < hi2 - lo2 + 1
  · simp only [h1, ↓reduceIte]
    rw [bvextract_getLsbD _ h1]
  · have h2 : t - (hi2 - lo2 + 1) < hi1 - lo1 + 1 := by omega
    have hidx : lo1 + (t - (hi2 - lo2 + 1)) = lo2 + t := by omega
    simp only [h1, ↓reduceIte]
    rw [bvextract_getLsbD _ h2, hidx]

theorem bv_eq_extract_split_mid {w hi lo : Nat} (hloPos : 0 < lo) (hle : lo ≤ hi)
    (hhiLt : hi + 1 < w) (x : BitVec w) (y : BitVec (hi - lo + 1)) :
    Ops.Bv.bvextract hi lo x = y ↔
      x = (Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1) (hi + 1) x)
            (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x))).cast (by omega) := by
  constructor
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    by_cases h1 : t < (hi - lo + 1) + ((lo - 1) - 0 + 1)
    · simp only [h1, ↓reduceIte, Ops.Bv.bvconcat, BitVec.getLsbD_append]
      by_cases h2 : t < (lo - 1) - 0 + 1
      · simp only [h2, ↓reduceIte]
        rw [bvextract_getLsbD _ h2, Nat.zero_add]
      · have h3 : t - ((lo - 1) - 0 + 1) < hi - lo + 1 := by omega
        have hidx : lo + (t - ((lo - 1) - 0 + 1)) = t := by omega
        simp only [h2, ↓reduceIte]
        rw [bvextract_getLsbD _ h3, hidx]
    · have h2 : t - ((hi - lo + 1) + ((lo - 1) - 0 + 1)) < (w - 1) - (hi + 1) + 1 := by omega
      have hidx : hi + 1 + (t - ((hi - lo + 1) + ((lo - 1) - 0 + 1))) = t := by omega
      simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h2, hidx]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [bvextract_getLsbD _ ht, h, BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    have h1 : lo + t < (hi - lo + 1) + ((lo - 1) - 0 + 1) := by omega
    have h2 : ¬ (lo + t < (lo - 1) - 0 + 1) := by omega
    have hsub : lo + t - ((lo - 1) - 0 + 1) = t := by omega
    simp only [h1, ↓reduceIte, Ops.Bv.bvconcat, BitVec.getLsbD_append, h2, hsub]

theorem bv_eq_extract_split_low {w hi : Nat} (hhiLt : hi + 1 < w)
    (x : BitVec w) (y : BitVec (hi - 0 + 1)) :
    Ops.Bv.bvextract hi 0 x = y ↔
      x = (Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1) (hi + 1) x) y).cast (by omega) := by
  constructor
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    by_cases h1 : t < hi - 0 + 1
    · simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h1, Nat.zero_add]
    · have h2 : t - (hi - 0 + 1) < (w - 1) - (hi + 1) + 1 := by omega
      have hidx : hi + 1 + (t - (hi - 0 + 1)) = t := by omega
      simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h2, hidx]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [bvextract_getLsbD _ ht, Nat.zero_add, h, BitVec.getLsbD_cast, Ops.Bv.bvconcat,
      BitVec.getLsbD_append]
    simp only [ht, ↓reduceIte]

theorem bv_eq_extract_split_high {w lo : Nat} (hloPos : 0 < lo) (hloLt : lo < w)
    (x : BitVec w) (y : BitVec ((w - 1) - lo + 1)) :
    Ops.Bv.bvextract (w - 1) lo x = y ↔
      x = (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x)).cast (by omega) := by
  constructor
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    by_cases h1 : t < (lo - 1) - 0 + 1
    · simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h1, Nat.zero_add]
    · have h2 : t - ((lo - 1) - 0 + 1) < (w - 1) - lo + 1 := by omega
      have hidx : lo + (t - ((lo - 1) - 0 + 1)) = t := by omega
      simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h2, hidx]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [bvextract_getLsbD _ ht, h, BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    have h1 : ¬ (lo + t < (lo - 1) - 0 + 1) := by omega
    have hsub : lo + t - ((lo - 1) - 0 + 1) = t := by omega
    simp only [h1, ↓reduceIte, hsub]

theorem bvzeroExtend_eq_concat_dyn {w k : Nat} (x : BitVec w) :
    (⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩ : DynVal R U D) =
      ⟨.bv (k + w), Ops.Bv.bvconcat (0#k) x⟩ := by
  apply dynVal_bv_eq (Nat.add_comm w k)
  intro i hi
  simp only [Ops.Bv.bvzeroExtend, BitVec.getLsbD_setWidth, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases h : i < w
  · simp [hi, h]
  · simp [hi, h, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

theorem bvsignExtend_zero_dyn {w : Nat} (x : BitVec w) :
    (⟨.bv (w + 0), Ops.Bv.bvsignExtend 0 x⟩ : DynVal R U D) = ⟨.bv w, x⟩ := by
  apply dynVal_bv_eq (Nat.add_zero w)
  intro i hi
  have hi' : i < w := by omega
  simp [Ops.Bv.bvsignExtend, hi']

theorem bvsignExtend_signExtend_dyn {w i j : Nat} (x : BitVec w) :
    (⟨.bv ((w + j) + i), Ops.Bv.bvsignExtend i (Ops.Bv.bvsignExtend j x)⟩ : DynVal R U D) =
      ⟨.bv (w + (i + j)), Ops.Bv.bvsignExtend (i + j) x⟩ := by
  apply dynVal_bv_eq (by omega)
  intro t ht
  have ht2 : t < w + (i + j) := by omega
  simp only [Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend, ht, ht2, decide_true, Bool.true_and]
  by_cases h1 : t < w + j
  · simp only [h1, ↓reduceIte, decide_true, Bool.true_and]
  · have h2 : ¬ (t < w) := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    by_cases hw : w = 0
    · subst hw
      have hx0 : x = 0#0 := Subsingleton.elim _ _
      subst hx0
      by_cases hj : j = 0
      · subst hj; simp
      · simp
    · by_cases hj : j = 0
      · subst hj
        have hlt2 : w - 1 < w := by omega
        simp [hlt2, BitVec.msb_eq_getLsbD_last]
      · have hlt : w + j - 1 < w + j := by omega
        have hnot : ¬ (w + j - 1 < w) := by omega
        simp [hlt, hnot]

theorem bvsignExtend_zeroExtend_dyn {w i j : Nat} (hj : 0 < j) (x : BitVec w) :
    (⟨.bv ((w + j) + i), Ops.Bv.bvsignExtend i (Ops.Bv.bvzeroExtend j x)⟩ : DynVal R U D) =
      ⟨.bv (w + (i + j)), Ops.Bv.bvzeroExtend (i + j) x⟩ := by
  apply dynVal_bv_eq (by omega)
  intro t ht
  have ht2 : t < w + (i + j) := by omega
  simp only [Ops.Bv.bvsignExtend, Ops.Bv.bvzeroExtend, BitVec.getLsbD_signExtend,
    BitVec.getLsbD_setWidth, ht, ht2, decide_true, Bool.true_and]
  by_cases h1 : t < w + j
  · simp [h1]
  · have h2 : w ≤ t := by omega
    have hmsb : (BitVec.setWidth (w + j) x).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      have hge : w ≤ w + j - 1 := by omega
      simp [BitVec.getLsbD_of_ge _ _ hge]
    simp [h1, hmsb, BitVec.getLsbD_of_ge _ _ h2]

theorem bvzeroExtend_zeroExtend_dyn {w i j : Nat} (x : BitVec w) :
    (⟨.bv ((w + j) + i), Ops.Bv.bvzeroExtend i (Ops.Bv.bvzeroExtend j x)⟩ : DynVal R U D) =
      ⟨.bv (w + (i + j)), Ops.Bv.bvzeroExtend (i + j) x⟩ := by
  apply dynVal_bv_eq (by omega)
  intro t ht
  have ht2 : t < w + (i + j) := by omega
  simp only [Ops.Bv.bvzeroExtend, BitVec.getLsbD_setWidth, ht, ht2, decide_true, Bool.true_and]
  by_cases h1 : t < w + j
  · simp [h1]
  · have h2 : w ≤ t := by omega
    simp [h1, BitVec.getLsbD_of_ge _ _ h2]

theorem bvextract_signExtend_low {w k hi lo : Nat} (hle : lo ≤ hi) (hhi : hi < w)
    (x : BitVec w) :
    Ops.Bv.bvextract hi lo (Ops.Bv.bvsignExtend k x) = Ops.Bv.bvextract hi lo x := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hlt1 : lo + t < w := by omega
  have hlt2 : lo + t < w + k := by omega
  rw [bvextract_getLsbD _ ht, bvextract_getLsbD _ ht, Ops.Bv.bvsignExtend,
    BitVec.getLsbD_signExtend]
  simp [hlt1, hlt2]

theorem bvextract_signExtend_split {w k hi lo : Nat} (hlo : lo < w) (hhi : w ≤ hi)
    (hhiLt : hi < w + k) (x : BitVec w) :
    (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo (Ops.Bv.bvsignExtend k x)⟩ : DynVal R U D) =
      ⟨.bv (((w - 1) - lo + 1) + (hi + 1 - w)),
        Ops.Bv.bvsignExtend (hi + 1 - w) (Ops.Bv.bvextract (w - 1) lo x)⟩ := by
  apply dynVal_bv_eq (by omega)
  intro t ht
  have ht2 : t < ((w - 1) - lo + 1) + (hi + 1 - w) := by omega
  have hsum : lo + t < w + k := by omega
  rw [bvextract_getLsbD _ ht, Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend,
    Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend]
  simp only [ht2, hsum, decide_true, Bool.true_and]
  by_cases h1 : t < (w - 1) - lo + 1
  · have h2 : lo + t < w := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [bvextract_getLsbD _ h1]
  · have h2 : ¬ (lo + t < w) := by omega
    have hmsb : (Ops.Bv.bvextract (w - 1) lo x).msb = x.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
        bvextract_getLsbD _ (by omega)]
      have hidx : lo + ((w - 1) - lo + 1 - 1) = w - 1 := by omega
      rw [hidx]
    simp [h1, h2, hmsb]

theorem bvextract_signExtend_high {w k hi lo : Nat} (hw : 0 < w) (hlo : w ≤ lo) (hle : lo ≤ hi)
    (hhiLt : hi < w + k) (x : BitVec w) :
    (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo (Ops.Bv.bvsignExtend k x)⟩ : DynVal R U D) =
      ⟨.bv (((w - 1) - (w - 1) + 1) * (hi - lo + 1)),
        Ops.Bv.bvrepeat (hi - lo + 1) (Ops.Bv.bvextract (w - 1) (w - 1) x)⟩ := by
  have h1 : (w - 1) - (w - 1) + 1 = 1 := by omega
  apply dynVal_bv_eq (by rw [h1, Nat.one_mul])
  intro t ht
  have hsum : lo + t < w + k := by omega
  have hnot : ¬ (lo + t < w) := by omega
  rw [bvextract_getLsbD _ ht, Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend]
  simp only [hsum, hnot, ↓reduceIte, decide_true, Bool.true_and, Ops.Bv.bvrepeat,
    BitVec.getLsbD_replicate, h1, Nat.one_mul, ht, Nat.mod_one]
  rw [bvextract_getLsbD _ (by omega), Nat.add_zero, BitVec.msb_eq_getLsbD_last]

/-! ### `zero_extend` / `sign_extend` Equality & `bvult` Against Constants -/

theorem bvzeroExtend_toNat {w m : Nat} (x : BitVec w) :
    (Ops.Bv.bvzeroExtend m x).toNat = x.toNat := by
  simp only [Ops.Bv.bvzeroExtend, BitVec.toNat_setWidth]
  have hlt : x.toNat < 2 ^ (w + m) :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m))
  exact Nat.mod_eq_of_lt hlt

theorem bvextract_low_toNat {w m : Nat} (hw : 0 < w) (c : BitVec (w + m)) :
    (Ops.Bv.bvextract (w - 1) 0 c).toNat = c.toNat % 2 ^ w := by
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hw1 : (w - 1) - 0 + 1 = w := by omega
  rw [hw1]

theorem bvzeroExtend_eq_of_lt {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ w) :
    Ops.Bv.bvzeroExtend m x = c ↔
      (⟨.bv w, x⟩ : DynVal R U D) = ⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 c⟩ := by
  have hw1 : (w - 1) - 0 + 1 = w := by omega
  constructor
  · intro h
    apply dynVal_bv_eq_of_toNat hw1.symm
    rw [bvextract_low_toNat hw, Nat.mod_eq_of_lt hc, ← h, bvzeroExtend_toNat]
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bvzeroExtend_toNat]
    have hnat : x.toNat = (Ops.Bv.bvextract (w - 1) 0 c).toNat := by
      have hcast : x = (Ops.Bv.bvextract (w - 1) 0 c).cast hw1 := by
        have : (⟨.bv w, x⟩ : DynVal R U D) =
            ⟨.bv w, (Ops.Bv.bvextract (w - 1) 0 c).cast hw1⟩ := by
          rw [h, dynVal_bv_cast_eq]
        exact dynVal_bv_inj this
      rw [hcast, BitVec.toNat_cast]
    rw [hnat, bvextract_low_toNat hw, Nat.mod_eq_of_lt hc]

theorem bvzeroExtend_ne_of_ge {w m : Nat} (x : BitVec w) (c : BitVec (w + m))
    (hc : 2 ^ w ≤ c.toNat) :
    Ops.Bv.bvzeroExtend m x ≠ c := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [bvzeroExtend_toNat] at ht
  have hx := x.isLt
  omega

theorem bvzeroExtend_ult_of_lt {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ w) :
    Ops.Bv.bvult (Ops.Bv.bvzeroExtend m x) c ↔
      Ops.Bv.bvult x ((Ops.Bv.bvextract (w - 1) 0 c).cast (by omega)) := by
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvult_iff, bvzeroExtend_toNat, BitVec.toNat_cast,
    bvextract_low_toNat hw, Nat.mod_eq_of_lt hc]

theorem bvult_zeroExtend_of_lt {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ w) :
    Ops.Bv.bvult c (Ops.Bv.bvzeroExtend m x) ↔
      Ops.Bv.bvult ((Ops.Bv.bvextract (w - 1) 0 c).cast (by omega)) x := by
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvult_iff, bvzeroExtend_toNat, BitVec.toNat_cast,
    bvextract_low_toNat hw, Nat.mod_eq_of_lt hc]

theorem bvsignExtend_toNat_cases {w m : Nat} (hw : 0 < w) (x : BitVec w) :
    (x.msb = false ∧ x.toNat < 2 ^ (w - 1) ∧ (Ops.Bv.bvsignExtend m x).toNat = x.toNat) ∨
    (x.msb = true ∧ 2 ^ (w - 1) ≤ x.toNat ∧
      (Ops.Bv.bvsignExtend m x).toNat = 2 ^ (w + m) - 2 ^ w + x.toNat) := by
  have hpowW := two_pow_eq_pred_mul_two hw
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m)
  have hxLt := x.isLt
  have hiff := bv_toNat_msb_iff hw x
  cases hmsb : x.msb with
  | false =>
    have hxHalf : x.toNat < 2 ^ (w - 1) := by
      have : ¬ 2 ^ (w - 1) ≤ x.toNat := fun h => by
        have := hiff.mpr h; rw [hmsb] at this; cases this
      omega
    left
    refine ⟨rfl, hxHalf, ?_⟩
    have hse : Ops.Bv.bvsignExtend m x = Ops.Bv.bvzeroExtend m x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend, Ops.Bv.bvzeroExtend,
        BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hlt : i < w
      · simp [hlt]
      · simp [hlt, hmsb, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hlt)]
    rw [hse, bvzeroExtend_toNat]
  | true =>
    have hxHalf : 2 ^ (w - 1) ≤ x.toNat := hiff.mp hmsb
    right
    refine ⟨rfl, hxHalf, ?_⟩
    have htoInt : (Ops.Bv.bvsignExtend m x).toInt = x.toInt := by
      rw [Ops.Bv.bvsignExtend, BitVec.toInt_signExtend_of_le (Nat.le_add_right w m)]
    have hneg : x.toInt < 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hxInt : x.toInt = (x.toNat : Int) - (2 ^ w : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    rw [BitVec.toInt_eq_toNat_cond] at htoInt
    split at htoInt
    · omega
    · omega

private theorem hi_mod_eq_sub {w m a : Nat} (haLo : 2 ^ (w + m) - 2 ^ w ≤ a)
    (haHi : a < 2 ^ (w + m)) :
    a % 2 ^ w = a - (2 ^ (w + m) - 2 ^ w) := by
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m)
  have hmul : (2 ^ m - 1) * 2 ^ w = 2 ^ (w + m) - 2 ^ w := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (w + m) = 2 ^ m * 2 ^ w := by rw [Nat.add_comm, Nat.pow_add]
    rw [Nat.sub_mul, Nat.one_mul, ← h2]
  have hdecomp : a = (a - (2 ^ (w + m) - 2 ^ w)) + (2 ^ m - 1) * 2 ^ w := by omega
  calc
    a % 2 ^ w = ((a - (2 ^ (w + m) - 2 ^ w)) + (2 ^ m - 1) * 2 ^ w) % 2 ^ w := by
      rw [← hdecomp]
    _ = (a - (2 ^ (w + m) - 2 ^ w)) % 2 ^ w := Nat.add_mul_mod_self_right ..
    _ = a - (2 ^ (w + m) - 2 ^ w) := Nat.mod_eq_of_lt (by omega)

theorem bvsignExtend_eq_of_valid {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ (w - 1) ∨ 2 ^ (w + m) - 2 ^ (w - 1) ≤ c.toNat) :
    Ops.Bv.bvsignExtend m x = c ↔
      (⟨.bv w, x⟩ : DynVal R U D) = ⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 c⟩ := by
  have hw1 : (w - 1) - 0 + 1 = w := by omega
  have hpowW := two_pow_eq_pred_mul_two hw
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m)
  have hpowPos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  have hcLt := c.isLt
  have hxLt := x.isLt
  constructor
  · intro h
    apply dynVal_bv_eq_of_toNat hw1.symm
    rw [bvextract_low_toNat hw, ← h]
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hlt, hse⟩ | ⟨_, hge, hse⟩
    · rw [hse, Nat.mod_eq_of_lt (by omega)]
    · rw [hse, hi_mod_eq_sub (w := w) (m := m) (a := 2 ^ (w + m) - 2 ^ w + x.toNat)
        (by omega) (by omega)]; omega
  · intro h
    have hnat : x.toNat = c.toNat % 2 ^ w := by
      have hcast : x = (Ops.Bv.bvextract (w - 1) 0 c).cast hw1 := by
        have : (⟨.bv w, x⟩ : DynVal R U D) =
            ⟨.bv w, (Ops.Bv.bvextract (w - 1) 0 c).cast hw1⟩ := by
          rw [h, dynVal_bv_cast_eq]
        exact dynVal_bv_inj this
      rw [hcast, BitVec.toNat_cast, bvextract_low_toNat hw]
    apply BitVec.eq_of_toNat_eq
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, hxge, hse⟩
    · rcases hc with hcl | hch
      · rw [hse, hnat, Nat.mod_eq_of_lt (by omega)]
      · have hmod := hi_mod_eq_sub (w := w) (m := m) (a := c.toNat) (by omega) hcLt
        rw [hmod] at hnat; omega
    · rcases hc with hcl | hch
      · rw [Nat.mod_eq_of_lt (by omega)] at hnat; omega
      · have hmod := hi_mod_eq_sub (w := w) (m := m) (a := c.toNat) (by omega) hcLt
        rw [hse, hnat, hmod]; omega

theorem bvsignExtend_ne_of_mid {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hlo : 2 ^ (w - 1) ≤ c.toNat) (hhi : c.toNat < 2 ^ (w + m) - 2 ^ (w - 1)) :
    Ops.Bv.bvsignExtend m x ≠ c := by
  intro h
  have ht := congrArg BitVec.toNat h
  have hpowW := two_pow_eq_pred_mul_two hw
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m)
  have hpowPos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, hxge, hse⟩ <;>
    · rw [hse] at ht; omega

theorem bvsignExtend_ult_const_1 {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat ≤ 2 ^ (w - 1) ∨ 2 ^ (w + m) - 2 ^ (w - 1) ≤ c.toNat) :
    Ops.Bv.bvult (Ops.Bv.bvsignExtend m x) c ↔
      Ops.Bv.bvult x ((Ops.Bv.bvextract (w - 1) 0 c).cast (by omega)) := by
  have hpowW := two_pow_eq_pred_mul_two hw
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m)
  have hpowPos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  have hcLt := c.isLt
  have hxLt := x.isLt
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvult_iff, BitVec.toNat_cast, bvextract_low_toNat hw]
  rcases hc with hcl | hch
  · have hmod : c.toNat % 2 ^ w = c.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, hxge, hse⟩
    · rw [hse]
    · rw [hse]; constructor <;> intro h <;> omega
  · have hmod := hi_mod_eq_sub (w := w) (m := m) (a := c.toNat) (by omega) hcLt
    rw [hmod]
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, hxge, hse⟩
    · rw [hse]; constructor <;> intro h <;> omega
    · rw [hse]; constructor <;> intro h <;> omega

theorem bvsignExtend_ult_const_2 {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hlo : 2 ^ (w - 1) ≤ c.toNat) (hhi : c.toNat ≤ 2 ^ (w + m) - 2 ^ (w - 1)) :
    Ops.Bv.bvult (Ops.Bv.bvsignExtend m x) c ↔ x.msb = false := by
  have hpowW := two_pow_eq_pred_mul_two hw
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m)
  rw [Ops.Bv.bvult_iff]
  rcases bvsignExtend_toNat_cases hw x with ⟨hm, hxlt, hse⟩ | ⟨hm, hxge, hse⟩
  · rw [hm, hse]; simp; omega
  · rw [hm, hse]; simp; omega

theorem bvsignExtend_ult_const_3 {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ (w - 1) ∨ 2 ^ (w + m) - 1 - 2 ^ (w - 1) ≤ c.toNat) :
    Ops.Bv.bvult c (Ops.Bv.bvsignExtend m x) ↔
      Ops.Bv.bvult ((Ops.Bv.bvextract (w - 1) 0 c).cast (by omega)) x := by
  have hpowW := two_pow_eq_pred_mul_two hw
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m)
  have hpowPos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  have hcLt := c.isLt
  have hxLt := x.isLt
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvult_iff, BitVec.toNat_cast, bvextract_low_toNat hw]
  rcases hc with hcl | hch
  · have hmod : c.toNat % 2 ^ w = c.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, hxge, hse⟩
    · rw [hse]
    · rw [hse]; constructor <;> intro h <;> omega
  · have hmod := hi_mod_eq_sub (w := w) (m := m) (a := c.toNat) (by omega) hcLt
    rw [hmod]
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, hxge, hse⟩
    · rw [hse]; constructor <;> intro h <;> omega
    · rw [hse]; constructor <;> intro h <;> omega

theorem bvsignExtend_ult_const_4 {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hlo : 2 ^ (w - 1) - 1 ≤ c.toNat) (hhi : c.toNat < 2 ^ (w + m) - 2 ^ (w - 1)) :
    Ops.Bv.bvult c (Ops.Bv.bvsignExtend m x) ↔ x.msb = true := by
  have hpowW := two_pow_eq_pred_mul_two hw
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w m)
  rw [Ops.Bv.bvult_iff]
  rcases bvsignExtend_toNat_cases hw x with ⟨hm, hxlt, hse⟩ | ⟨hm, hxge, hse⟩
  · rw [hm, hse]; simp; omega
  · rw [hm, hse]; simp; omega

/-! ## 7. `ArithBvConv` Lemmas -/

theorem intToBv_ubvToInt_extend_dyn {w wx : Nat} (hlt : wx < w) (x : BitVec wx) :
    (⟨.bv w, Ops.Bv.intToBv w (Ops.Bv.ubvToInt x)⟩ : DynVal R U D) =
      ⟨.bv ((w - wx) + wx), Ops.Bv.bvconcat (0#(w - wx)) x⟩ := by
  apply dynVal_bv_eq_of_toNat (by omega)
  rw [Ops.Bv.intToBv, Ops.Bv.ubvToInt, BitVec.toNat_ofInt]
  rw [← Int.natCast_emod, Int.toNat_natCast]
  have hxLt : x.toNat < 2 ^ w :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt hxLt, Ops.Bv.bvconcat, BitVec.toNat_append, BitVec.toNat_zero,
    Nat.zero_shiftLeft, Nat.zero_or]

theorem intToBv_ubvToInt_extract_dyn {w wx : Nat} (hw : 0 < w) (x : BitVec wx) :
    (⟨.bv w, Ops.Bv.intToBv w (Ops.Bv.ubvToInt x)⟩ : DynVal R U D) =
      ⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 x⟩ := by
  apply dynVal_bv_eq_of_toNat (by omega)
  rw [Ops.Bv.intToBv, Ops.Bv.ubvToInt, BitVec.toNat_ofInt]
  rw [← Int.natCast_emod, Int.toNat_natCast]
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hw1 : (w - 1) - 0 + 1 = w := by omega
  rw [hw1]

/-! ## 8. Bitwise-over-Concat Pullup Helpers -/

theorem bvand_concat_pullup2_dyn {wy wz : Nat} (hwy : 0 < wy) (hwz : 0 < wz)
    (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz) :
    (⟨.bv (wy + wz), Ops.Bv.bvand x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
      ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
        Ops.Bv.bvconcat
          (Ops.Bv.bvand (Ops.Bv.bvextract (wy + wz - 1) wz x) (y.cast (by omega)))
          (Ops.Bv.bvand (Ops.Bv.bvextract (wz - 1) 0 x) (z.cast (by omega)))⟩ := by
  apply dynVal_bv_eq (by omega)
  intro i hi
  simp only [Ops.Bv.bvand, Ops.Bv.bvconcat, BitVec.getLsbD_and, BitVec.getLsbD_append]
  by_cases h : i < (wz - 1) - 0 + 1
  · have h1 : i < wz := by omega
    simp only [h, h1, ↓reduceIte, BitVec.getLsbD_cast, bvextract_getLsbD _ h, Nat.zero_add]
  · have h1 : ¬ i < wz := by omega
    have h2 : i - ((wz - 1) - 0 + 1) < (wy + wz - 1) - wz + 1 := by omega
    have hidx : wz + (i - ((wz - 1) - 0 + 1)) = i := by omega
    have hsub : i - ((wz - 1) - 0 + 1) = i - wz := by omega
    simp only [h, h1, ↓reduceIte, BitVec.getLsbD_cast]
    rw [bvextract_getLsbD _ h2, hidx, hsub]

theorem bvor_concat_pullup2_dyn {wy wz : Nat} (hwy : 0 < wy) (hwz : 0 < wz)
    (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz) :
    (⟨.bv (wy + wz), Ops.Bv.bvor x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
      ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
        Ops.Bv.bvconcat
          (Ops.Bv.bvor (Ops.Bv.bvextract (wy + wz - 1) wz x) (y.cast (by omega)))
          (Ops.Bv.bvor (Ops.Bv.bvextract (wz - 1) 0 x) (z.cast (by omega)))⟩ := by
  apply dynVal_bv_eq (by omega)
  intro i hi
  simp only [Ops.Bv.bvor, Ops.Bv.bvconcat, BitVec.getLsbD_or, BitVec.getLsbD_append]
  by_cases h : i < (wz - 1) - 0 + 1
  · have h1 : i < wz := by omega
    simp only [h, h1, ↓reduceIte, BitVec.getLsbD_cast, bvextract_getLsbD _ h, Nat.zero_add]
  · have h1 : ¬ i < wz := by omega
    have h2 : i - ((wz - 1) - 0 + 1) < (wy + wz - 1) - wz + 1 := by omega
    have hidx : wz + (i - ((wz - 1) - 0 + 1)) = i := by omega
    have hsub : i - ((wz - 1) - 0 + 1) = i - wz := by omega
    simp only [h, h1, ↓reduceIte, BitVec.getLsbD_cast]
    rw [bvextract_getLsbD _ h2, hidx, hsub]

theorem bvxor_concat_pullup2_dyn {wy wz : Nat} (hwy : 0 < wy) (hwz : 0 < wz)
    (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz) :
    (⟨.bv (wy + wz), Ops.Bv.bvxor x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
      ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
        Ops.Bv.bvconcat
          (Ops.Bv.bvxor (Ops.Bv.bvextract (wy + wz - 1) wz x) (y.cast (by omega)))
          (Ops.Bv.bvxor (Ops.Bv.bvextract (wz - 1) 0 x) (z.cast (by omega)))⟩ := by
  apply dynVal_bv_eq (by omega)
  intro i hi
  simp only [Ops.Bv.bvxor, Ops.Bv.bvconcat, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  by_cases h : i < (wz - 1) - 0 + 1
  · have h1 : i < wz := by omega
    simp only [h, h1, ↓reduceIte, BitVec.getLsbD_cast, bvextract_getLsbD _ h, Nat.zero_add]
  · have h1 : ¬ i < wz := by omega
    have h2 : i - ((wz - 1) - 0 + 1) < (wy + wz - 1) - wz + 1 := by omega
    have hidx : wz + (i - ((wz - 1) - 0 + 1)) = i := by omega
    have hsub : i - ((wz - 1) - 0 + 1) = i - wz := by omega
    simp only [h, h1, ↓reduceIte, BitVec.getLsbD_cast]
    rw [bvextract_getLsbD _ h2, hidx, hsub]

end DynHelpers

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
