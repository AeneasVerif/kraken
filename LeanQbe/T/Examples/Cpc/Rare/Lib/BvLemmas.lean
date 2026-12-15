/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Sem
import Init.Data.BitVec.Lemmas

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

/-! ## 0. Pure `Nat`/`Int` Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem ite_some_eq_some {p : Prop} [Decidable p] {α : Type} {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ⟨hp, Option.some.inj h⟩
  · rw [ite_eq_right hp] at h; cases h
private theorem n_sub1_add1 {a b : Nat} (h : b < a) : (a - 1) - b + 1 = a - b := by
  rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem n_sub_self_add1 (a : Nat) : a - a + 1 = 1 := by rw [Nat.sub_self]
private theorem n_sub_lt_of_pos_le {a b : Nat} (hb : 0 < b) (hle : b ≤ a) : a - b < a :=
  Nat.sub_lt (Nat.lt_of_lt_of_le hb hle) hb
private theorem n_add_lt_of_lt_sub_add1 {lo hi t : Nat} (hle : lo ≤ hi) (ht : t < hi - lo + 1) :
    lo + t ≤ hi := by
  have h2 := Nat.add_le_add_left (Nat.le_of_lt_succ ht) lo
  rwa [Nat.add_comm lo (hi - lo), Nat.sub_add_cancel hle] at h2
private theorem n_sub_sub_cancel_add {a b c : Nat} (hcb : c ≤ b) (hba : b ≤ a) :
    (a - c) - (b - c) = a - b := by
  have h : a - b + (b - c) = a - c := by rw [← Nat.add_sub_assoc hcb, Nat.sub_add_cancel hba]
  rw [← h, Nat.add_sub_cancel]
private theorem n_add_sub_lt {a b c : Nat} (ha : a < c) (hb : b < c) (hge : c ≤ a + b) :
    a + b - c < c := Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add ha hb)
private theorem n_lt_of_msb_false {w : Nat} (_hw : 0 < w) {x : BitVec w} (h : x.msb = false) :
    x.toNat < 2 ^ (w - 1) := Nat.lt_of_not_ge fun hge => by
  have ht : x.msb = true := by rw [BitVec.msb_eq_decide, decide_eq_true_eq]; exact hge
  rw [h] at ht; exact Bool.noConfusion ht
private theorem n_half_mul2 {w : Nat} (hw : 0 < w) : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ (w - 1 + 1) := by rw [Nat.sub_add_cancel hw]
    _ = 2 ^ (w - 1) * 2 := Nat.pow_succ 2 (w - 1)
    _ = 2 ^ (w - 1) + 2 ^ (w - 1) := Nat.mul_two _
private theorem n_sub_half_ge {w m : Nat} : 2 ^ (w + m) - 2 ^ w ≤ 2 ^ (w + m) - 2 ^ (w - 1) :=
  Nat.sub_le_sub_left (Nat.pow_le_pow_right (d_true rfl) (Nat.sub_le w 1)) _
private theorem n_sub_half_add {w m : Nat} (hw : 0 < w) :
    2 ^ (w + m) - 2 ^ w + 2 ^ (w - 1) = 2 ^ (w + m) - 2 ^ (w - 1) := by
  have hle : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (d_true rfl) (Nat.le_add_right w m)
  have h2 := n_half_mul2 hw
  rw [h2, ← Nat.sub_sub, Nat.sub_add_cancel (Nat.le_sub_of_add_le (h2 ▸ hle))]
private theorem n_sub_half_sub1 {w m : Nat} (hw : 0 < w) :
    2 ^ (w + m) - 2 ^ w + (2 ^ (w - 1) - 1) = 2 ^ (w + m) - 1 - 2 ^ (w - 1) := by
  rw [← Nat.add_sub_assoc (Nat.two_pow_pos (w - 1)), n_sub_half_add hw, Nat.sub_right_comm]
private theorem i_neg_add_self (c : Int) : -c + c = 0 := by
  rw [Int.add_comm, ← Int.sub_eq_add_neg, Int.sub_self]
private theorem i_add_neg_self (c : Int) : c + -c = 0 := by rw [← Int.sub_eq_add_neg, Int.sub_self]
private theorem i_nat_sub_toNat {a b : Nat} (h : b ≤ a) :
    ((a : Int) - (b : Int)).toNat = a - b := by rw [← Int.ofNat_sub h]; rfl
private theorem i_not_lt_neg_of_nonneg {a b : Nat} : ¬((a : Int) < -((b : Nat) : Int)) :=
  Int.not_lt.mpr (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg b))
    (Int.natCast_nonneg a))
private theorem i_sub_lt_neg_iff {a b c : Nat} :
    (a : Int) - (b : Int) < -(c : Int) ↔ a + c < b := by
  constructor
  · intro h
    have h1 := Int.add_lt_add_right (Int.add_lt_add_right h (b : Int)) (c : Int)
    rw [Int.sub_add_cancel, Int.add_comm (-(c : Int)) (b : Int), Int.add_assoc,
      i_neg_add_self, Int.add_zero, ← Int.natCast_add] at h1
    exact Int.ofNat_lt.mp h1
  · intro h
    have h1 : (a : Int) + (c : Int) < (b : Int) := by
      rw [← Int.natCast_add]; exact Int.ofNat_lt.mpr h
    have h2 := Int.add_lt_add_right h1 (-(b : Int) - (c : Int))
    have hl : (a : Int) + (c : Int) + (-(b : Int) - (c : Int)) = (a : Int) - (b : Int) := by
      rw [Int.sub_eq_add_neg, Int.add_assoc (a : Int), Int.add_left_comm (c : Int) (-(b : Int)),
        i_add_neg_self, Int.add_zero, ← Int.sub_eq_add_neg]
    have hr : (b : Int) + (-(b : Int) - (c : Int)) = -(c : Int) := by
      rw [Int.sub_eq_add_neg, ← Int.add_assoc, i_add_neg_self, Int.zero_add]
    rwa [hl, hr] at h2
private theorem i_sub_ge_iff {a b c : Nat} : (a : Int) - (b : Int) ≥ (c : Int) ↔ c + b ≤ a := by
  constructor
  · intro h
    have h1 := Int.add_le_add_right h (b : Int)
    rw [Int.sub_add_cancel, ← Int.natCast_add] at h1; exact Int.ofNat_le.mp h1
  · intro h
    have h1 : (c : Int) + (b : Int) ≤ (a : Int) := by
      rw [← Int.natCast_add]; exact Int.ofNat_le.mpr h
    have h2 := Int.add_le_add_right h1 (-(b : Int))
    rwa [Int.add_assoc, i_add_neg_self, Int.add_zero, ← Int.sub_eq_add_neg] at h2
private theorem i_sub_sub_eq (a b c : Nat) :
    ((a : Int) - (b : Int)) + ((c : Int) - (b : Int)) =
      ((a + c : Nat) : Int) - ((b + b : Nat) : Int) := by
  rw [Int.natCast_add, Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc (a : Int),
    Int.add_left_comm (-(b : Int)) (c : Int), ← Int.add_assoc (a : Int)]
private theorem i_sub_add_eq (a b c : Nat) :
    (a : Int) + ((c : Int) - (b : Int)) = ((a + c : Nat) : Int) - (b : Int) := by
  rw [Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
private theorem i_sub_sub_right_eq (a b c : Nat) :
    (a : Int) - ((c : Int) - (b : Int)) = ((a + b : Nat) : Int) - (c : Int) := by
  rw [Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    Int.sub_eq_add_neg, Int.add_comm (-(c : Int)) (b : Int), Int.add_assoc]
private theorem i_sub_sub_left_eq (a b c : Nat) :
    ((a : Int) - (b : Int)) - (c : Int) = (a : Int) - ((b + c : Nat) : Int) := by
  rw [Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.neg_add, Int.add_assoc]
private theorem i_sub_sub_both_eq {a b c : Nat} :
    ((a : Int) - (b : Int)) - ((c : Int) - (b : Int)) = (a : Int) - (c : Int) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    Int.add_assoc (a : Int), Int.add_left_comm (-(b : Int)) (-(c : Int)),
    i_neg_add_self, Int.add_zero, ← Int.sub_eq_add_neg]

public section

/-! ## 1. `DynVal`, RPN `evalExpr`, `evalBvx`, and `evalPatPureOp?` Lemmas -/

theorem dynVal_bv_eq {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x : BitVec w1} {y : BitVec w2} (hw : w1 = w2)
    (h : ∀ i, i < w1 → x.getLsbD i = y.getLsbD i) :
    (⟨.bv w1, x⟩ : DynVal R U D) = ⟨.bv w2, y⟩ := by
  subst hw; exact congrArg (Sigma.mk (SmtSort.bv w1)) (BitVec.eq_of_getLsbD_eq h)
theorem dynVal_bv_eq_of_toNat {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x : BitVec w1} {y : BitVec w2} (hw : w1 = w2) (h : x.toNat = y.toNat) :
    (⟨.bv w1, x⟩ : DynVal R U D) = ⟨.bv w2, y⟩ := by
  subst hw; exact congrArg (Sigma.mk (SmtSort.bv w1)) (BitVec.eq_of_toNat_eq h)
theorem dynVal_bv_cast_eq {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    (x : BitVec w1) (hw : w1 = w2) :
    (⟨.bv w2, x.cast hw⟩ : DynVal R U D) = ⟨.bv w1, x⟩ := by subst hw; rfl
theorem two_pow_eq_pred_mul_two {w : Nat} (hw : 0 < w) : 2 ^ w = 2 ^ (w - 1) * 2 :=
  (congrArg (2 ^ ·) (Nat.sub_add_cancel hw).symm).trans (Nat.pow_succ 2 (w - 1))
theorem bv_toNat_msb_iff {w : Nat} (_hw : 0 < w) (x : BitVec w) :
    x.msb = true ↔ 2 ^ (w - 1) ≤ x.toNat := by rw [BitVec.msb_eq_decide, decide_eq_true_eq]
theorem bvextract_getLsbD {w hi lo i : Nat} (x : BitVec w) (h : i < hi - lo + 1) :
    (Ops.Bv.bvextract hi lo x).getLsbD i = x.getLsbD (lo + i) := by
  simp [Ops.Bv.bvextract, Nat.le_of_lt_succ h]
theorem bv_toInt_eq_of_msb {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toInt = if x.msb then (x.toNat : Int) - (2 ^ w : Nat) else (x.toNat : Int) := by
  have hpow := two_pow_eq_pred_mul_two hw; have hiff := bv_toNat_msb_iff hw x
  rw [BitVec.toInt_eq_toNat_cond]
  cases hm : x.msb with
  | false =>
    have hcond : 2 * x.toNat < 2 ^ w := by
      rw [hpow, Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_right (n_lt_of_msb_false hw hm) (d_true rfl)
    simp [hcond]
  | true =>
    have hcond : ¬ (2 * x.toNat < 2 ^ w) := by
      rw [hpow, Nat.mul_comm]; exact Nat.not_lt.mpr (Nat.mul_le_mul_right 2 (hiff.mp hm))
    simp [hcond]
theorem dynVal_eq_of_bv_eq {R : Type} {U D : Nat → Type} {w : Nat}
    {x y : BitVec w} (h : x = y) : (⟨.bv w, x⟩ : DynVal R U D) = ⟨.bv w, y⟩ :=
  congrArg (Sigma.mk (SmtSort.bv w)) h
theorem dynVal_eq_of_bool_iff {R : Type} {U D : Nat → Type} {P Q : Prop}
    (h : P ↔ Q) : (⟨.bool, P⟩ : DynVal R U D) = ⟨.bool, Q⟩ :=
  congrArg (Sigma.mk SmtSort.bool) (propext h)
theorem bitVec_ofNat_pow2_toNat {p w : Nat} (hp : p < w) :
    (BitVec.ofNat w (((2 : Int) ^ p).toNat)).toNat = 2 ^ p := by
  have hcast : ((2 : Int) ^ p).toNat = 2 ^ p := by
    rw [show (2 : Int) ^ p = Int.ofNat (2 ^ p) by simp]; rfl
  rw [hcast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (d_true rfl) hp)]
theorem bitVec_ofNat_negPow2_toNat {p w : Nat} (hp : p < w) :
    (BitVec.ofNat w (((2 : Int) ^ w - (2 : Int) ^ p).toNat)).toNat = 2 ^ w - 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (d_true rfl) hp
  have hcast : ((2 : Int) ^ w - (2 : Int) ^ p).toNat = 2 ^ w - 2 ^ p := by
    rw [show (2 : Int) ^ w = ((2 ^ w : Nat) : Int) by simp,
      show (2 : Int) ^ p = ((2 ^ p : Nat) : Int) by simp]
    exact i_nat_sub_toNat (Nat.le_of_lt hlt)
  rw [hcast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (n_sub_lt_of_pos_le (Nat.two_pow_pos p) (Nat.le_of_lt hlt))]
theorem bitVec_ofNat_pow2_eq {p w : Nat} :
    BitVec.ofNat w (((2 : Int) ^ p).toNat) = BitVec.ofNat w (2 ^ p) := by
  have h : ((2 : Int) ^ p).toNat = 2 ^ p := by
    rw [show (2 : Int) ^ p = Int.ofNat (2 ^ p) by simp]; rfl
  rw [h]
theorem bitVec_ofNat_negPow2_eq {p w : Nat} (hp : p < w) :
    BitVec.ofNat w (((2 : Int) ^ w - (2 : Int) ^ p).toNat) =
      Ops.Bv.bvneg (BitVec.ofNat w (2 ^ p)) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (d_true rfl) hp
  rw [bitVec_ofNat_negPow2_toNat hp, Ops.Bv.bvneg, BitVec.toNat_neg, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (n_sub_lt_of_pos_le (Nat.two_pow_pos p) (Nat.le_of_lt hlt))]
theorem bitVec_ofNat_one_toNat {w : Nat} (hw : 0 < w) : (BitVec.ofNat w 1).toNat = 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]

private theorem evalBvx_pow_iff (nums : Nat → Option Nat) (e1 e2 : List ExprOp)
    (f : Nat → Nat → Int) {w : Nat} {z : Int} :
    (match evalExpr nums e2 with
     | none => none
     | some w2 =>
       if 0 < w2 then
         match evalExpr nums e1 with
         | some p => if p < w2 then some (w2, f w2 p) else none
         | none => none
       else none) = some (w, z) ↔
      evalExpr nums e2 = some w ∧ 0 < w ∧
      ∃ p, evalExpr nums e1 = some p ∧ p < w ∧ z = f w p := by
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
          · intro h; simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, hw, p, rfl, hp, rfl⟩
          · rintro ⟨hwEq, _, p', he1', _, rfl⟩
            simp only [Option.some.injEq] at hwEq he1'; subst hwEq; subst he1'
            simp only [hp, ↓reduceIte]
        · constructor
          · intro h; simp only [hp, ↓reduceIte, reduceCtorEq] at h
          · rintro ⟨hwEq, _, p', he1', hp', _⟩
            simp only [Option.some.injEq] at hwEq he1'; subst hwEq; subst he1'; exact absurd hp' hp
    · constructor
      · intro h; simp [hw] at h
      · rintro ⟨hwEq, hwPos, _⟩
        simp only [Option.some.injEq] at hwEq; subst hwEq; exact absurd hwPos hw

theorem evalBvx_pow2_iff (nums : Nat → Option Nat) (e1 e2 : List ExprOp)
    {w : Nat} {z : Int} :
    evalBvx nums .pow2 e1 e2 = some (w, z) ↔
      evalExpr nums e2 = some w ∧ 0 < w ∧
      ∃ p, evalExpr nums e1 = some p ∧ p < w ∧ z = (2 : Int) ^ p := by
  unfold evalBvx; dsimp only; exact evalBvx_pow_iff nums e1 e2 (fun _ p => (2 : Int) ^ p)

theorem evalBvx_negpow2_iff (nums : Nat → Option Nat) (e1 e2 : List ExprOp)
    {w : Nat} {z : Int} :
    evalBvx nums .negpow2 e1 e2 = some (w, z) ↔
      evalExpr nums e2 = some w ∧ 0 < w ∧
      ∃ p, evalExpr nums e1 = some p ∧ p < w ∧ z = (2 : Int) ^ w - (2 : Int) ^ p := by
  unfold evalBvx; dsimp only
  exact evalBvx_pow_iff nums e1 e2 (fun w p => (2 : Int) ^ w - (2 : Int) ^ p)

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
    | nil =>
      dsimp only [evalExprGo, runExprStk]
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | cons a rest =>
      cases rest with
      | nil =>
        dsimp only [evalExprGo, runExprStk]
        exact ⟨fun h => congrArg (fun x => some [x]) (Option.some.inj h),
          fun h => congrArg some (List.cons.inj (Option.some.inj h)).1⟩
      | cons _ _ =>
        dsimp only [evalExprGo, runExprStk]
        exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons op ops ih =>
    dsimp only [evalExprGo, runExprStk]
    cases evalExprStep nums op stk with
    | none => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | some stk' => exact ih stk'

theorem runExprStk_append (nums : Nat → Option Nat) (ops1 ops2 : List ExprOp)
    (stk out : List Nat) :
    runExprStk nums (ops1 ++ ops2) stk = some out ↔
      ∃ mid, runExprStk nums ops1 stk = some mid ∧ runExprStk nums ops2 mid = some out := by
  induction ops1 generalizing stk with
  | nil =>
    dsimp only [List.nil_append, runExprStk]
    exact ⟨fun h => ⟨stk, rfl, h⟩, fun ⟨_, h1, h2⟩ => Option.some.inj h1 ▸ h2⟩
  | cons op ops1 ih =>
    dsimp only [List.cons_append, runExprStk]
    cases evalExprStep nums op stk with
    | none => exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by cases h)⟩
    | some stk' => exact ih stk'

/-- Downward-closed stack-preservation property for a well-formed single-value RPN expression. -/
def ExprPreserves (e : List ExprOp) : Prop :=
  ∀ (nums : Nat → Option Nat) (tail out : List Nat),
    runExprStk nums e tail = some out →
    ∃ v, out = v :: tail ∧ ∀ tail2, tail2.length ≤ tail.length →
      runExprStk nums e tail2 = some (v :: tail2)

theorem runExprStk_singleton (nums : Nat → Option Nat) (op : ExprOp) (stk : List Nat) :
    runExprStk nums [op] stk = evalExprStep nums op stk := by
  dsimp only [runExprStk]
  cases evalExprStep nums op stk <;> rfl

theorem exprPreserves_pushi (imm : UInt64) : ExprPreserves [.pushi imm] := by
  intro nums tail out h
  rw [runExprStk_singleton] at h
  dsimp only [evalExprStep] at h
  rcases ite_some_eq_some h with ⟨hlt, hout⟩
  refine ⟨imm.toNat, hout.symm, fun tail2 hle => ?_⟩
  rw [runExprStk_singleton]; dsimp only [evalExprStep]
  rw [ite_eq_left (Nat.lt_of_le_of_lt hle hlt)]

theorem exprPreserves_pushr (rn : Nat) : ExprPreserves [.pushr rn] := by
  intro nums tail out h
  rw [runExprStk_singleton] at h
  dsimp only [evalExprStep, maxRpnDepth] at h
  by_cases h1 : rn < maxNumRegs
  · by_cases h2 : tail.length < 16
    · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte] at h
      cases hnum : nums rn with
      | none => rw [hnum] at h; cases h
      | some v =>
        rw [hnum] at h
        rcases ite_some_eq_some h with ⟨hv, hout⟩
        refine ⟨v, hout.symm, fun tail2 hle => ?_⟩
        have hlt2 : tail2.length < 16 := Nat.lt_of_le_of_lt hle h2
        rw [runExprStk_singleton]; dsimp only [evalExprStep, maxRpnDepth]
        simp only [h1, hlt2, decide_true, Bool.and_self, ↓reduceIte, hnum, hv]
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
    · dsimp only [evalExprStep] at hm2b
      rcases ite_some_eq_some hm2b with ⟨hcond, hout⟩
      refine ⟨_, hout.symm, fun tail2 hle => ?_⟩
      rw [List.append_assoc, runExprStk_append]
      refine ⟨v1 :: tail2, h1sh tail2 hle, ?_⟩
      rw [runExprStk_append]
      refine ⟨v2 :: v1 :: tail2, h2sh (v1 :: tail2) (Nat.succ_le_succ hle), ?_⟩
      rw [runExprStk_singleton]; dsimp only [evalExprStep]; rw [ite_eq_left hcond]

theorem exprPreserves_pow2 {e1 : List ExprOp} (h1 : ExprPreserves e1) :
    ExprPreserves (e1 ++ [.pow2]) := by
  intro nums tail out h
  rw [runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums tail mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_singleton] at hm2
  dsimp only [evalExprStep] at hm2
  rcases ite_some_eq_some hm2 with ⟨hcond, hout⟩
  refine ⟨2 ^ v1, hout.symm, fun tail2 hle => ?_⟩
  rw [runExprStk_append]
  refine ⟨v1 :: tail2, h1sh tail2 hle, ?_⟩
  rw [runExprStk_singleton]; dsimp only [evalExprStep]; rw [ite_eq_left hcond]

private theorem evalExpr_bin_step {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {op : ExprOp}
    {v : Nat} (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [op]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      evalExprStep nums op [v2, v1] = some [v] := by
  rw [evalExpr, evalExprGo_eq_runExprStk, List.append_assoc, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩
  rcases h1 nums [] mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_append] at hm2
  rcases hm2 with ⟨mid2, hm2a, hm2b⟩
  rcases h2 nums [v1] mid2 hm2a with ⟨v2, rfl, h2sh⟩
  rw [runExprStk_singleton] at hm2b
  exact ⟨v1, v2, (evalExprGo_eq_runExprStk ..).mpr (h1sh [] (Nat.le_refl 0)),
    (evalExprGo_eq_runExprStk ..).mpr (h2sh [] (Nat.zero_le 1)), hm2b⟩

theorem evalExpr_add_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.add]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      v1 + v2 < u64Limit ∧ v = v1 + v2 := by
  rcases evalExpr_bin_step h1 h2 h with ⟨v1, v2, he1, he2, hst⟩; dsimp only [evalExprStep] at hst
  rcases ite_some_eq_some hst with ⟨h, hv⟩; exact ⟨v1, v2, he1, he2, h, (List.cons.inj hv).1.symm⟩
theorem evalExpr_sub_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.sub]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      v2 ≤ v1 ∧ v = v1 - v2 := by
  rcases evalExpr_bin_step h1 h2 h with ⟨v1, v2, he1, he2, hst⟩; dsimp only [evalExprStep] at hst
  rcases ite_some_eq_some hst with ⟨h, hv⟩; exact ⟨v1, v2, he1, he2, h, (List.cons.inj hv).1.symm⟩
theorem evalExpr_mul_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.mul]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      v1 * v2 < u64Limit ∧ v = v1 * v2 := by
  rcases evalExpr_bin_step h1 h2 h with ⟨v1, v2, he1, he2, hst⟩; dsimp only [evalExprStep] at hst
  rcases ite_some_eq_some hst with ⟨h, hv⟩; exact ⟨v1, v2, he1, he2, h, (List.cons.inj hv).1.symm⟩
theorem evalExpr_div_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.div]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      0 < v2 ∧ v = v1 / v2 := by
  rcases evalExpr_bin_step h1 h2 h with ⟨v1, v2, he1, he2, hst⟩; dsimp only [evalExprStep] at hst
  rcases ite_some_eq_some hst with ⟨hp, hv⟩; exact ⟨v1, v2, he1, he2, hp, (List.cons.inj hv).1.symm⟩
theorem evalExpr_mod_mp {nums : Nat → Option Nat} {e1 e2 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h2 : ExprPreserves e2)
    (h : evalExpr nums (e1 ++ e2 ++ [.mod]) = some v) :
    ∃ v1 v2, evalExpr nums e1 = some v1 ∧ evalExpr nums e2 = some v2 ∧
      0 < v2 ∧ v = v1 % v2 := by
  rcases evalExpr_bin_step h1 h2 h with ⟨v1, v2, he1, he2, hst⟩; dsimp only [evalExprStep] at hst
  rcases ite_some_eq_some hst with ⟨hp, hv⟩; exact ⟨v1, v2, he1, he2, hp, (List.cons.inj hv).1.symm⟩
theorem evalExpr_pow2_mp {nums : Nat → Option Nat} {e1 : List ExprOp} {v : Nat}
    (h1 : ExprPreserves e1) (h : evalExpr nums (e1 ++ [.pow2]) = some v) :
    ∃ v1, evalExpr nums e1 = some v1 ∧ v1 < 64 ∧ v = 2 ^ v1 := by
  rw [evalExpr, evalExprGo_eq_runExprStk, runExprStk_append] at h
  rcases h with ⟨mid1, hm1, hm2⟩; rcases h1 nums [] mid1 hm1 with ⟨v1, rfl, h1sh⟩
  rw [runExprStk_singleton] at hm2; dsimp only [evalExprStep] at hm2
  rcases ite_some_eq_some hm2 with ⟨hlt, hv⟩
  exact ⟨v1, (evalExprGo_eq_runExprStk ..).mpr (h1sh [] (Nat.le_refl 0)),
    hlt, (List.cons.inj hv).1.symm⟩

/-! ### Additional `evalPatPureOp?` Characterizations for BV Operators -/

private theorem evalPatPureOp?_bv_un_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D}
    (eval : List (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D))
    (f : ∀ {w}, BitVec w → DynVal tm.R tm.U tm.D)
    (hspec : ∀ (dvs' : List (DynVal tm.R tm.U tm.D)),
      eval dvs' = match dvs' with | [⟨.bv _, x⟩] => some (f x) | _ => none) :
    eval dvs = some v ↔ ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = f x := by
  rw [hspec]
  constructor
  · intro h
    cases dvs with
    | nil => cases h
    | cons d rest =>
      cases rest with
      | cons _ _ => rcases d with ⟨σ, x⟩; cases σ <;> simp at h
      | nil =>
        rcases d with ⟨σ, x⟩; cases σ <;> try (cases h; done)
        exact ⟨_, x, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨w, x, rfl, rfl⟩; rfl

theorem evalPatPureOp?_bvnego_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvnego dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.bool, Ops.Bv.bvnego x⟩ :=
  evalPatPureOp?_bv_un_iff (evalPatPureOp? tm .bvnego) (fun x => ⟨.bool, Ops.Bv.bvnego x⟩)
    fun _ => rfl

theorem evalPatPureOp?_bvSize_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvSize dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.int, Ops.Bv.bvsize x⟩ :=
  evalPatPureOp?_bv_un_iff (evalPatPureOp? tm .bvSize) (fun x => ⟨.int, Ops.Bv.bvsize x⟩)
    fun _ => rfl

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
  rcases Nat.eq_zero_or_pos c.toNat with h0 | hpos
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by
      simpa using Nat.le_antisymm (Nat.le_of_lt_succ c.isLt) hpos))

theorem bvnot_zero_eq_allOnes (w : Nat) : Ops.Bv.bvnot (0#w) = BitVec.allOnes w :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvnot, hi]
theorem bvnot_allOnes_eq_zero (w : Nat) : Ops.Bv.bvnot (BitVec.allOnes w) = 0#w :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvnot, hi]
theorem bvnot_ne_self {w : Nat} (hw : 0 < w) (x : BitVec w) : x ≠ Ops.Bv.bvnot x := fun h => by
  have hb := congrArg (fun b : BitVec w => b.getLsbD 0) h; simp [Ops.Bv.bvnot, hw] at hb
theorem bv_eq_not_iff {w : Nat} (x y : BitVec w) : (Ops.Bv.bvnot x = y) ↔ (x = Ops.Bv.bvnot y) :=
  ⟨fun h => by rw [← h, Ops.Bv.bvnot_not], fun h => by rw [h, Ops.Bv.bvnot_not]⟩
theorem bv_eq_xor_iff {w : Nat} (x y z : BitVec w) :
    (Ops.Bv.bvxor x y = z) ↔ (x = Ops.Bv.bvxor z y) :=
  ⟨fun h => by rw [← h]; exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvxor, hi],
   fun h => by rw [h]; exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvxor, hi]⟩
theorem bvnot_bvxor_left {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvnot (Ops.Bv.bvxor x y) = Ops.Bv.bvxor (Ops.Bv.bvnot x) y :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvnot, Ops.Bv.bvxor, hi]
theorem bvxor_not_not {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvxor (Ops.Bv.bvnot x) (Ops.Bv.bvnot y) = Ops.Bv.bvxor x y :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvnot, Ops.Bv.bvxor, hi]
theorem bvxor_allOnes_eq_not {w : Nat} (x : BitVec w) :
    Ops.Bv.bvxor x (BitVec.allOnes w) = Ops.Bv.bvnot x := Ops.Bv.bvxor_allOnes x
theorem bvand_not_self_zero {w : Nat} (x : BitVec w) : Ops.Bv.bvand x (Ops.Bv.bvnot x) = 0#w :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvand, Ops.Bv.bvnot, hi]
theorem bvor_not_self_allOnes {w : Nat} (x : BitVec w) :
    Ops.Bv.bvor x (Ops.Bv.bvnot x) = BitVec.allOnes w :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvor, Ops.Bv.bvnot, hi]
theorem bvand_concat_distrib {w1 w2 : Nat} (x z : BitVec w1) (y u : BitVec w2) :
    Ops.Bv.bvand (Ops.Bv.bvconcat x y) (Ops.Bv.bvconcat z u) =
      Ops.Bv.bvconcat (Ops.Bv.bvand x z) (Ops.Bv.bvand y u) :=
  BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [Ops.Bv.bvand, Ops.Bv.bvconcat, BitVec.getLsbD_and, BitVec.getLsbD_append]
    by_cases h : i < w2 <;> simp [h]
theorem bvor_concat_distrib {w1 w2 : Nat} (x z : BitVec w1) (y u : BitVec w2) :
    Ops.Bv.bvor (Ops.Bv.bvconcat x y) (Ops.Bv.bvconcat z u) =
      Ops.Bv.bvconcat (Ops.Bv.bvor x z) (Ops.Bv.bvor y u) :=
  BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [Ops.Bv.bvor, Ops.Bv.bvconcat, BitVec.getLsbD_or, BitVec.getLsbD_append]
    by_cases h : i < w2 <;> simp [h]
theorem bvxor_concat_distrib {w1 w2 : Nat} (x z : BitVec w1) (y u : BitVec w2) :
    Ops.Bv.bvxor (Ops.Bv.bvconcat x y) (Ops.Bv.bvconcat z u) =
      Ops.Bv.bvconcat (Ops.Bv.bvxor x z) (Ops.Bv.bvxor y u) :=
  BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [Ops.Bv.bvxor, Ops.Bv.bvconcat, BitVec.getLsbD_xor, BitVec.getLsbD_append]
    by_cases h : i < w2 <;> simp [h]

/-! ## 3. Comparison & Order Lemmas -/

theorem bvule_zero_iff {w : Nat} (x : BitVec w) : Ops.Bv.bvule x (0#w) ↔ x = 0#w := by
  rw [Ops.Bv.bvule_iff]
  exact ⟨fun h => BitVec.eq_of_toNat_eq (by simp at h ⊢; exact h), fun h => by subst h; simp⟩
theorem bvult_one_iff {w : Nat} (hw : 0 < w) (x : BitVec w) :
    Ops.Bv.bvult x (BitVec.ofNat w 1) ↔ x = 0#w := by
  rw [Ops.Bv.bvult_iff, bitVec_ofNat_one_toNat hw]
  exact ⟨fun h => BitVec.eq_of_toNat_eq (by simp; exact Nat.lt_one_iff.mp h),
    fun h => by subst h; simp⟩
theorem bvult_zero_left_iff {w : Nat} (x : BitVec w) : Ops.Bv.bvult (0#w) x ↔ x ≠ 0#w := by
  rw [Ops.Bv.bvult_iff]
  refine ⟨fun h heq => by subst heq; simp at h, fun h => ?_⟩
  simp; exact Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
theorem bvult_allOnes_iff {w : Nat} (x : BitVec w) :
    Ops.Bv.bvult x (BitVec.allOnes w) ↔ x ≠ BitVec.allOnes w := by
  rw [Ops.Bv.bvult_iff, BitVec.toNat_allOnes]
  refine ⟨fun h heq => by subst heq; rw [BitVec.toNat_allOnes] at h; exact Nat.lt_irrefl _ h,
    fun h => Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt x.isLt) fun h0 =>
      h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; exact h0))⟩
theorem bvult_add_one_iff {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvult x (Ops.Bv.bvadd y (BitVec.ofNat w 1)) ↔
      (y ≠ BitVec.allOnes w ∧ Ops.Bv.bvule x y) := by
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvule_iff, Ops.Bv.bvadd, BitVec.toNat_add, bitVec_ofNat_one_toNat hw]
  by_cases hmax : y.toNat = 2 ^ w - 1
  · have hyEq : y = BitVec.allOnes w :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; exact hmax)
    rw [hmax, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mod_self]; simp [hyEq]
  · have hne : y ≠ BitVec.allOnes w := fun h => hmax (by rw [h, BitVec.toNat_allOnes])
    have hlt : y.toNat + 1 < 2 ^ w :=
      Nat.lt_of_le_of_ne y.isLt (fun heq => hmax (by rw [← heq, Nat.add_sub_cancel]))
    rw [Nat.mod_eq_of_lt hlt]
    simp only [hne, ne_eq, not_false_eq_true, true_and]; exact Nat.lt_succ_iff
theorem bvugt_bvurem_iff {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvugt (Ops.Bv.bvurem x y) y ↔ (y = 0#w ∧ Ops.Bv.bvugt x (0#w)) := by
  by_cases hy : y = 0#w
  · subst hy; rw [Ops.Bv.bvurem_zero]; simp
  · have hlt := Ops.Bv.bvurem_lt x hy; rw [Ops.Bv.bvult_iff] at hlt; rw [Ops.Bv.bvugt_iff]
    exact ⟨fun h => absurd (Nat.lt_trans h hlt) (Nat.lt_irrefl _), fun ⟨h0, _⟩ => absurd h0 hy⟩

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
  · have hxPos : 0 < x.toNat := Nat.pos_of_ne_zero hx0
    have hmul : x.toNat * (2 ^ w - 1) = (x.toNat - 1) * 2 ^ w + (2 ^ w - x.toNat) := by
      have ha : x.toNat * (2 ^ w - 1) + x.toNat = x.toNat * 2 ^ w := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
      have hb : (x.toNat - 1) * 2 ^ w + (2 ^ w - x.toNat) + x.toNat = x.toNat * 2 ^ w := by
        rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hx),
          ← Nat.add_one_mul, Nat.sub_add_cancel hxPos]
      exact Nat.add_right_cancel (ha.trans hb.symm)
    rw [hmul, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (n_sub_lt_of_pos_le hxPos (Nat.le_of_lt hx))]

theorem bvudiv_pow2_toNat {w p : Nat} (hp : p < w) (x : BitVec w) :
    (Ops.Bv.bvudiv x (BitVec.ofNat w (2 ^ p))).toNat = x.toNat / 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (d_true rfl) hp
  have hne : BitVec.ofNat w (2 ^ p) ≠ 0#w := by
    intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_zero] at ht
    exact Nat.ne_of_gt (Nat.two_pow_pos p) ht
  rw [Ops.Bv.bvudiv_of_ne_zero x hne, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem bvurem_pow2_toNat {w p : Nat} (hp : p < w) (x : BitVec w) :
    (Ops.Bv.bvurem x (BitVec.ofNat w (2 ^ p))).toNat = x.toNat % 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (d_true rfl) hp
  change (x % BitVec.ofNat w (2 ^ p)).toNat = x.toNat % 2 ^ p
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem bvmul_pow2_eq_concat {w p u : Nat} (_hp : 0 < p) (hpw : p < w) (hu : u + p + 1 = w)
    (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvmul x (BitVec.ofNat w (2 ^ p))⟩ : DynVal R U D) =
      ⟨.bv ((u - 0 + 1) + p), Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 x) (0#p)⟩ := by
  have hlt : 2 ^ p < 2 ^ w := Nat.pow_lt_pow_right (d_true rfl) hpw
  have hwEq : w = (u - 0 + 1) + p := by
    rw [Nat.sub_zero, Nat.add_right_comm, hu]
  have hu1 : u - 0 + 1 = w - p := by rw [hwEq, Nat.add_sub_cancel]
  apply dynVal_bv_eq_of_toNat hwEq
  rw [Ops.Bv.bvmul, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [Ops.Bv.bvconcat, BitVec.toNat_append, BitVec.toNat_zero, Nat.shiftLeft_eq, Nat.or_zero]
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [hu1]
  have hpow : 2 ^ (w - p) * 2 ^ p = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hpw)]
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
  have hwEq : w = (u - 0 + 1) + p := by rw [Nat.sub_zero, Nat.add_right_comm, hu]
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
  have hlen : (w - 1) - p + 1 = w - p := n_sub1_add1 hpw
  have hwEq : w = p + ((w - 1) - p + 1) := by
    rw [hlen, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hpw)]
  apply dynVal_bv_eq_of_toNat hwEq
  rw [bvudiv_pow2_toNat hpw, Ops.Bv.bvconcat, BitVec.toNat_append, BitVec.toNat_zero,
    Nat.zero_shiftLeft, Nat.zero_or]
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  rw [hlen]
  have hdivLt : x.toNat / 2 ^ p < 2 ^ (w - p) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p), ← Nat.pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt hpw)]
    exact x.isLt
  rw [Nat.mod_eq_of_lt hdivLt]

theorem bvurem_pow2_eq_concat {w nmp : Nat} (hnmp : 0 < nmp) (hlt : nmp < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvurem x (BitVec.ofNat w (2 ^ (w - nmp)))⟩ : DynVal R U D) =
      ⟨.bv (nmp + ((w - nmp - 1) - 0 + 1)),
        Ops.Bv.bvconcat (0#nmp) (Ops.Bv.bvextract (w - nmp - 1) 0 x)⟩ := by
  have hpLt : w - nmp < w := n_sub_lt_of_pos_le hnmp (Nat.le_of_lt hlt)
  have hlen : (w - nmp - 1) - 0 + 1 = w - nmp := Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)
  have hwEq : w = nmp + ((w - nmp - 1) - 0 + 1) := by
    rw [hlen, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
  apply dynVal_bv_eq_of_toNat hwEq
  rw [bvurem_pow2_toNat hpLt, Ops.Bv.bvconcat, BitVec.toNat_append, BitVec.toNat_zero,
    Nat.zero_shiftLeft, Nat.zero_or]
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [hlen]

theorem bvextract_msb_eq_one_iff {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (⟨.bv ((w - 1) - (w - 1) + 1), Ops.Bv.bvextract (w - 1) (w - 1) x⟩ : DynVal R U D) =
      ⟨.bv 1, 1#1⟩ ↔ x.msb = true := by
  have _ := hw
  have hw1 : (w - 1) - (w - 1) + 1 = 1 := n_sub_self_add1 (w - 1)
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
    have hi0 : i = 0 := Nat.lt_one_iff.mp (hw1 ▸ hi)
    subst hi0
    simp [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last] at hmsb ⊢
    exact hmsb

theorem bvextract_msb_eq_bv1 {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (Ops.Bv.bvextract (w - 1) (w - 1) x).cast (Nat.sub_self (w - 1) ▸ rfl :
        (w - 1) - (w - 1) + 1 = 1) =
      BitVec.ofBool x.msb := by
  have _ := hw
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  simp [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last]

theorem bvextract_msb_eq_iff {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvextract (w - 1) (w - 1) x = Ops.Bv.bvextract (w - 1) (w - 1) y ↔
      x.msb = y.msb := by
  have _ := hw
  constructor
  · intro h
    have hget := congrArg (fun b => b.getLsbD 0) h
    simpa [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last] using hget
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp ((n_sub_self_add1 (w - 1)) ▸ hi)
    subst hi0
    simpa [Ops.Bv.bvextract, BitVec.msb_eq_getLsbD_last] using h

theorem bvnego_iff_eq_pow2 {w : Nat} (hw : 0 < w) (x : BitVec w) :
    Ops.Bv.bvnego x ↔ x = BitVec.ofNat w (2 ^ (w - 1)) := by
  have hmin : BitVec.intMin w = BitVec.ofNat w (2 ^ (w - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (d_true rfl) (Nat.sub_lt hw (d_true rfl))
    rw [BitVec.toNat_intMin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [Ops.Bv.bvnego, BitVec.negOverflow_eq, hmin]
  simp [hw]

theorem bvuaddo_iff_extract {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvuaddo x y ↔
      (⟨.bv (w - w + 1), Ops.Bv.bvextract w w
        (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y))⟩ : DynVal R U D) =
        ⟨.bv 1, 1#1⟩ := by
  have h1 : w - w + 1 = 1 := n_sub_self_add1 w
  have hsum : (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y)).toNat =
      x.toNat + y.toNat := by
    simp only [Ops.Bv.bvadd, Ops.Bv.bvconcat, BitVec.toNat_add, BitVec.toNat_append,
      BitVec.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or]
    have hpow : 2 ^ (1 + w) = 2 ^ w + 2 ^ w := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_two]
    rw [Nat.mod_eq_of_lt (hpow ▸ Nat.add_lt_add x.isLt y.isLt)]
  have hbit : (Ops.Bv.bvextract w w
      (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y))).getLsbD 0 =
      decide (2 ^ w ≤ x.toNat + y.toNat) := by
    rw [bvextract_getLsbD _ (h1.symm ▸ (d_true rfl : 0 < 1)), Nat.add_zero]
    change (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y)).toNat.testBit w =
      decide (2 ^ w ≤ x.toNat + y.toNat)
    rw [hsum, Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    by_cases hge : 2 ^ w ≤ x.toNat + y.toNat
    · have hdivLt2 : (x.toNat + y.toNat) / 2 ^ w < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.two_mul]; exact Nat.add_lt_add x.isLt y.isLt)
      have hdivGe1 : 1 ≤ (x.toNat + y.toNat) / 2 ^ w :=
        (Nat.le_div_iff_mul_le hpos).mpr (by rwa [Nat.one_mul])
      have hdiv : (x.toNat + y.toNat) / 2 ^ w = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ hdivLt2) hdivGe1
      simp [hge, hdiv]
    · have hdiv : (x.toNat + y.toNat) / 2 ^ w = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)
      simp [hge, hdiv]
  have huadd : Ops.Bv.bvuaddo x y ↔ 2 ^ w ≤ x.toNat + y.toNat := by
    unfold Ops.Bv.bvuaddo BitVec.uaddOverflow
    simp
  rw [huadd]
  constructor
  · intro h
    apply dynVal_bv_eq h1
    intro i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp (h1 ▸ hi)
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
  have hpow := n_half_mul2 hw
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
  · have hxLo := n_lt_of_msb_false hw hxm
    have hyLo := n_lt_of_msb_false hw hym
    have hsum : (x + y).toNat = x.toNat + y.toNat := by
      rw [haddNat, Nat.mod_eq_of_lt (hpow ▸ Nat.add_lt_add hxLo hyLo)]
    rw [hxI, hyI, ← Int.natCast_add]
    cases hsm : (x + y).msb
    · have hlo := hsum ▸ n_lt_of_msb_false hw hsm
      simp only [true_and, ne_eq, not_true_eq_false, iff_false]
      exact fun h => h.elim (fun hge => Nat.not_le.mpr hlo (Int.ofNat_le.mp hge))
        i_not_lt_neg_of_nonneg
    · have hge := hsum ▸ hsM.mp hsm
      simp only [true_and, ne_eq, Bool.false_eq_true, not_false_eq_true, iff_true]
      exact Or.inl (Int.ofNat_le.mpr hge)
  · have hxLo := n_lt_of_msb_false hw hxm; have hyHi := hyM.mp hym
    rw [hxI, hyI, i_sub_add_eq, i_sub_lt_neg_iff, i_sub_ge_iff]
    simp only [false_and, iff_false]
    exact fun h => h.elim (fun h2 => Nat.not_lt.mpr h2 (Nat.add_lt_add hxLo hyLt))
      (fun h1 => Nat.not_le.mpr h1 (hpow ▸ Nat.le_trans (Nat.add_le_add_right hyHi _)
        (Nat.add_le_add_right (Nat.le_add_left _ _) _)))
  · have hxHi := hxM.mp hxm; have hyLo := n_lt_of_msb_false hw hym
    rw [hxI, hyI, Int.add_comm ((x.toNat : Int) - _), i_sub_add_eq, i_sub_lt_neg_iff, i_sub_ge_iff]
    simp only [false_and, iff_false]
    exact fun h => h.elim (fun h2 => Nat.not_lt.mpr h2 (Nat.add_lt_add hyLo hxLt))
      (fun h1 => Nat.not_le.mpr h1 (hpow ▸ Nat.le_trans (Nat.add_le_add_right hxHi _)
        (Nat.add_le_add_right (Nat.le_add_left _ _) _)))
  · have hxHi := hxM.mp hxm; have hyHi := hyM.mp hym
    have hgeW : 2 ^ w ≤ x.toNat + y.toNat := hpow ▸ Nat.add_le_add hxHi hyHi
    have hsum : (x + y).toNat = x.toNat + y.toNat - 2 ^ w := by
      calc (x + y).toNat = ((x.toNat + y.toNat - 2 ^ w) + 2 ^ w) % 2 ^ w := by
            rw [Nat.sub_add_cancel hgeW]; exact haddNat
        _ = x.toNat + y.toNat - 2 ^ w := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (n_add_sub_lt hxLt hyLt hgeW)]
    rw [hxI, hyI, i_sub_sub_eq, i_sub_lt_neg_iff, i_sub_ge_iff]
    cases hsm : (x + y).msb
    · have hlo := hsum ▸ n_lt_of_msb_false hw hsm
      simp only [true_and, ne_eq, Bool.true_eq_false, not_false_eq_true, iff_true]; right
      have h1 := Nat.add_lt_add_right hlo (2 ^ w); rw [Nat.sub_add_cancel hgeW] at h1
      have h2 := Nat.add_lt_add_right h1 (2 ^ (w - 1))
      rwa [Nat.add_assoc (2 ^ (w - 1)), Nat.add_comm (2 ^ w), ← Nat.add_assoc, ← hpow] at h2
    · have hge := hsum ▸ hsM.mp hsm
      simp only [true_and, ne_eq, not_true_eq_false, iff_false]
      exact fun h => h.elim
        (fun h2 => Nat.not_lt.mpr h2 (Nat.lt_of_lt_of_le (Nat.add_lt_add hxLt hyLt)
          (Nat.le_add_left _ _)))
        (fun h1 => by
          have h2 := Nat.add_le_add_right hge (2 ^ w); rw [Nat.sub_add_cancel hgeW] at h2
          have h3 := Nat.add_le_add_right h2 (2 ^ (w - 1))
          rw [Nat.add_assoc (2 ^ (w - 1)), Nat.add_comm (2 ^ w), ← Nat.add_assoc, ← hpow] at h3
          exact Nat.not_le.mpr h1 h3)

theorem bvusubo_iff_bvult {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvusubo x y ↔ Ops.Bv.bvult x y := by
  rw [Ops.Bv.bvusubo, Ops.Bv.bvult, BitVec.usubOverflow_eq, BitVec.ult]
  simp [BitVec.lt_def]

theorem bvssubo_iff_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvssubo x y ↔ (x.msb ≠ y.msb ∧ x.msb ≠ (Ops.Bv.bvsub x y).msb) := by
  unfold Ops.Bv.bvssubo Ops.Bv.bvsub BitVec.ssubOverflow
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  have hpow := n_half_mul2 hw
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
  · have hxLo := n_lt_of_msb_false hw hxm
    have hyLo := n_lt_of_msb_false hw hym
    rw [hxI, hyI, i_sub_lt_neg_iff, i_sub_ge_iff]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    exact fun h => h.elim
      (fun h2 => Nat.not_lt.mpr h2 (Nat.lt_of_lt_of_le hxLo (Nat.le_add_right _ _)))
      (fun h1 => Nat.not_le.mpr h1 (Nat.le_trans (Nat.le_of_lt hyLo) (Nat.le_add_left _ _)))
  · have hxLo := n_lt_of_msb_false hw hxm; have hyHi := hyM.mp hym
    have hdiff : (x - y).toNat = 2 ^ w - y.toNat + x.toNat := by
      have hsubLt : 2 ^ w - y.toNat ≤ 2 ^ (w - 1) :=
        Nat.sub_le_of_le_add (hpow ▸ Nat.add_le_add_left hyHi _)
      rw [hsubNat, Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hsubLt hxLo) (Nat.le_of_eq hpow.symm))]
    rw [hxI, hyI, i_sub_sub_right_eq, i_sub_lt_neg_iff, i_sub_ge_iff]
    cases hsm : (x - y).msb
    · have hlo := hdiff ▸ n_lt_of_msb_false hw hsm
      simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, true_and, not_true_eq_false,
        iff_false]
      exact fun h => h.elim
        (fun h2 => by
          have h3 := Nat.add_lt_add_right hlo y.toNat
          rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_of_lt hyLt),
            Nat.add_comm (2 ^ w)] at h3
          exact Nat.not_lt.mpr h2 h3)
        (fun h1 => Nat.not_le.mpr h1 (Nat.le_trans (Nat.le_of_lt hyLt)
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))))
    · have hge := hdiff ▸ hsM.mp hsm
      simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, and_self, iff_true]; left
      have h3 := Nat.add_le_add_right hge y.toNat
      rwa [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_of_lt hyLt), Nat.add_comm (2 ^ w)] at h3
  · have hxHi := hxM.mp hxm; have hyLo := n_lt_of_msb_false hw hym
    have hyLeX : y.toNat ≤ x.toNat := Nat.le_trans (Nat.le_of_lt hyLo) hxHi
    have hdiff : (x - y).toNat = x.toNat - y.toNat := by
      have hdecomp : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by
        rw [Nat.add_comm, ← Nat.add_sub_assoc (Nat.le_of_lt hyLt), Nat.sub_add_comm hyLeX]
      rw [hsubNat, hdecomp, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hxLt)]
    rw [hxI, hyI, i_sub_sub_left_eq, i_sub_lt_neg_iff, i_sub_ge_iff]
    cases hsm : (x - y).msb
    · have hlo := hdiff ▸ n_lt_of_msb_false hw hsm
      simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, and_self, iff_true]; right
      have h1 := Nat.add_lt_add_right hlo y.toNat; rw [Nat.sub_add_cancel hyLeX] at h1
      have h2 := Nat.add_lt_add_right h1 (2 ^ (w - 1))
      rwa [Nat.add_right_comm (2 ^ (w - 1)), ← hpow] at h2
    · have hge := hdiff ▸ hsM.mp hsm
      simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, true_and, not_true_eq_false,
        iff_false]
      exact fun h => h.elim
        (fun h2 => Nat.not_lt.mpr h2 (Nat.lt_of_lt_of_le hxLt
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))))
        (fun h1 => by
          have h2 := Nat.add_le_add_right hge y.toNat; rw [Nat.sub_add_cancel hyLeX] at h2
          have h3 := Nat.add_le_add_right h2 (2 ^ (w - 1))
          rw [Nat.add_right_comm (2 ^ (w - 1)), ← hpow] at h3
          exact Nat.not_le.mpr h1 h3)
  · have hxHi := hxM.mp hxm
    have hyHi := hyM.mp hym
    rw [hxI, hyI, i_sub_sub_both_eq, i_sub_lt_neg_iff, i_sub_ge_iff]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    exact fun h => h.elim
      (fun h2 => Nat.not_lt.mpr h2 (Nat.lt_of_lt_of_le hxLt
        (hpow ▸ Nat.add_le_add_left hyHi _)))
      (fun h1 => Nat.not_le.mpr h1 (Nat.le_trans (Nat.le_of_lt hyLt)
        (hpow ▸ Nat.add_le_add_right hxHi _)))

theorem bvsdivo_iff_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Ops.Bv.bvsdivo x y ↔ (x = BitVec.ofNat w (2 ^ (w - 1)) ∧ y = BitVec.allOnes w) := by
  have hmin : BitVec.intMin w = BitVec.ofNat w (2 ^ (w - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (d_true rfl) (Nat.sub_lt hw (d_true rfl))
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
  unfold Ops.Bv.bvsmod BitVec.smod Ops.Bv.bvurem Ops.Bv.bvneg Ops.Bv.bvadd Ops.Core.smtIte
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and]
  · simp
  · simp
  · simp [BitVec.sub_eq_add_neg, BitVec.add_comm]
  · simp; intro h0; rw [h0]; exact BitVec.neg_zero w

/-! ## 5. Shift & Rotation Lemmas -/

theorem bvshl_zero_left {w : Nat} (a : BitVec w) : Ops.Bv.bvshl (0#w) a = 0#w := by
  simp [Ops.Bv.bvshl]
theorem bvlshr_zero_left {w : Nat} (a : BitVec w) : Ops.Bv.bvlshr (0#w) a = 0#w := by
  simp [Ops.Bv.bvlshr]
theorem bvashr_zero_left {w : Nat} (a : BitVec w) : Ops.Bv.bvashr (0#w) a = 0#w :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [Ops.Bv.bvashr, hi]
theorem bvshl_const_ge {w amt : Nat} (hge : w ≤ amt) (hlt : amt < 2 ^ w) (x : BitVec w) :
    Ops.Bv.bvshl x (BitVec.ofNat w amt) = 0#w :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [Ops.Bv.bvshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.getLsbD_shiftLeft]
    simp [hi, Nat.not_le.mpr (Nat.lt_of_lt_of_le hi hge)]
theorem bvlshr_const_ge {w amt : Nat} (hge : w ≤ amt) (hlt : amt < 2 ^ w) (x : BitVec w) :
    Ops.Bv.bvlshr x (BitVec.ofNat w amt) = 0#w :=
  BitVec.eq_of_getLsbD_eq fun i _ => by
    rw [Ops.Bv.bvlshr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.getLsbD_ushiftRight]
    simp [BitVec.getLsbD_of_ge _ _ (Nat.le_trans hge (Nat.le_add_right amt i))]
theorem bvshl_const_lt {w amt : Nat} (_hpos : 0 < amt) (hlt : amt < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvshl x (BitVec.ofNat w amt)⟩ : DynVal R U D) =
      ⟨.bv (((w - amt - 1) - 0 + 1) + amt),
        Ops.Bv.bvconcat (Ops.Bv.bvextract (w - amt - 1) 0 x) (0#amt)⟩ := by
  have h2 : amt < 2 ^ w := Nat.lt_trans hlt Nat.lt_two_pow_self
  have hlen : (w - amt - 1) - 0 + 1 = w - amt := Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)
  apply dynVal_bv_eq (by rw [hlen, Nat.sub_add_cancel (Nat.le_of_lt hlt)])
  intro i hi
  rw [Ops.Bv.bvshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.getLsbD_shiftLeft,
    Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases hia : i < amt
  · simp [hi, hia]
  · simp [hi, hia, bvextract_getLsbD _ (hlen.symm ▸ Nat.sub_lt_sub_right (Nat.le_of_not_lt hia) hi)]
theorem bvlshr_const_lt {w amt : Nat} (_hpos : 0 < amt) (hlt : amt < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvlshr x (BitVec.ofNat w amt)⟩ : DynVal R U D) =
      ⟨.bv (amt + ((w - 1) - amt + 1)),
        Ops.Bv.bvconcat (0#amt) (Ops.Bv.bvextract (w - 1) amt x)⟩ := by
  have h2 : amt < 2 ^ w := Nat.lt_trans hlt Nat.lt_two_pow_self
  have hlen : (w - 1) - amt + 1 = w - amt := n_sub1_add1 hlt
  apply dynVal_bv_eq (by rw [hlen, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hlt)])
  intro i _
  rw [Ops.Bv.bvlshr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.getLsbD_ushiftRight,
    Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases hia : i < (w - 1) - amt + 1
  · simp only [hia, ↓reduceIte]; rw [bvextract_getLsbD _ hia]
  · have hge : w ≤ amt + i := by
      have h1 := Nat.add_le_add_left (Nat.le_of_not_lt (hlen ▸ hia)) amt
      rwa [Nat.add_comm amt (w - amt), Nat.sub_add_cancel (Nat.le_of_lt hlt)] at h1
    simp [hia, BitVec.getLsbD_of_ge _ _ hge]
theorem bvrepeat_bv1_getLsbD (k : Nat) (b : BitVec 1) (i : Nat) (hi : i < 1 * k) :
    (Ops.Bv.bvrepeat k b).getLsbD i = b.getLsbD 0 := by
  rw [Ops.Bv.bvrepeat, BitVec.getLsbD_replicate]
  simp only [Nat.one_mul] at hi; simp [hi, Nat.mod_one]
theorem bvashr_const_lt {w amt : Nat} (_hpos : 0 < amt) (hlt : amt < w) (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvashr x (BitVec.ofNat w amt)⟩ : DynVal R U D) =
      ⟨.bv (((w - 1) - (w - 1) + 1) * amt + ((w - 1) - amt + 1)),
        Ops.Bv.bvconcat (Ops.Bv.bvrepeat amt (Ops.Bv.bvextract (w - 1) (w - 1) x))
          (Ops.Bv.bvextract (w - 1) amt x)⟩ := by
  have h2 : amt < 2 ^ w := Nat.lt_trans hlt Nat.lt_two_pow_self
  have h1 : (w - 1) - (w - 1) + 1 = 1 := n_sub_self_add1 (w - 1)
  have hlen : (w - 1) - amt + 1 = w - amt := n_sub1_add1 hlt
  apply dynVal_bv_eq
    (by rw [h1, Nat.one_mul, hlen, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hlt)])
  intro i hi
  have hnotW : ¬ w ≤ i := Nat.not_le.mpr hi
  rw [Ops.Bv.bvashr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.getLsbD_sshiftRight,
    Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases hia : i < (w - 1) - amt + 1
  · have hsum : amt + i < w := by
      have h := Nat.add_lt_add_left (hlen ▸ hia) amt
      rwa [Nat.add_comm amt (w - amt), Nat.sub_add_cancel (Nat.le_of_lt hlt)] at h
    simp only [hnotW, decide_false, Bool.not_false, Bool.true_and, hia, hsum, ↓reduceIte]
    rw [bvextract_getLsbD _ hia]
  · have hge : ¬ (amt + i < w) := Nat.not_lt.mpr (by
      have h := Nat.add_le_add_left (Nat.le_of_not_lt (hlen ▸ hia)) amt
      rwa [Nat.add_comm amt (w - amt), Nat.sub_add_cancel (Nat.le_of_lt hlt)] at h)
    have hsub : i - ((w - 1) - amt + 1) < amt := by
      rw [hlen]; exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (hlen ▸ hia))
        (by rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)]; exact hi)
    simp only [hnotW, decide_false, Bool.not_false, Bool.true_and, hia, ↓reduceIte, hge,
      Ops.Bv.bvrepeat, BitVec.getLsbD_replicate, h1, Nat.one_mul, hsub, decide_true, Nat.mod_one]
    rw [bvextract_getLsbD _ (h1.symm ▸ (d_true rfl : 0 < 1)), Nat.add_zero,
      BitVec.msb_eq_getLsbD_last]
theorem bvashr_const_ge {w amt : Nat} (hw : 0 < w) (hge : w ≤ amt) (hlt : amt < 2 ^ w)
    (x : BitVec w) :
    (⟨.bv w, Ops.Bv.bvashr x (BitVec.ofNat w amt)⟩ : DynVal R U D) =
      ⟨.bv (((w - 1) - (w - 1) + 1) * w),
        Ops.Bv.bvrepeat w (Ops.Bv.bvextract (w - 1) (w - 1) x)⟩ := by
  have _ := hw; have h1 : (w - 1) - (w - 1) + 1 = 1 := n_sub_self_add1 (w - 1)
  apply dynVal_bv_eq (by rw [h1, Nat.one_mul])
  intro i hi
  rw [Ops.Bv.bvashr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.getLsbD_sshiftRight]
  have hnot : ¬ (amt + i < w) := Nat.not_lt.mpr (Nat.le_trans hge (Nat.le_add_right amt i))
  simp only [Nat.not_le.mpr hi, decide_false, Bool.not_false, Bool.true_and, hi, hnot, ↓reduceIte,
    Ops.Bv.bvrepeat, BitVec.getLsbD_replicate, h1, Nat.one_mul, decide_true, Nat.mod_one]
  rw [bvextract_getLsbD _ (h1.symm ▸ (d_true rfl : 0 < 1)), Nat.add_zero,
    BitVec.msb_eq_getLsbD_last]
theorem bvrotateLeft_mod_zero {w amt : Nat} (_hw : 0 < w) (hmod : amt % w = 0) (x : BitVec w) :
    Ops.Bv.bvrotateLeft amt x = x := BitVec.eq_of_getLsbD_eq fun i hi => by
  rw [Ops.Bv.bvrotateLeft, BitVec.getLsbD_rotateLeft]; simp [hi, hmod]
theorem bvrotateRight_mod_zero {w amt : Nat} (_hw : 0 < w) (hmod : amt % w = 0) (x : BitVec w) :
    Ops.Bv.bvrotateRight amt x = x := BitVec.eq_of_getLsbD_eq fun i hi => by
  rw [Ops.Bv.bvrotateRight, BitVec.getLsbD_rotateRight]; simp [hi, hmod]

theorem bvrotateLeft_elim {w amt : Nat} (hw : 0 < w) (hne : amt % w ≠ 0) (x : BitVec w) :
    let m := amt % w
    (⟨.bv w, Ops.Bv.bvrotateLeft amt x⟩ : DynVal R U D) =
      ⟨.bv (((w - 1 - m) - 0 + 1) + ((w - 1) - (w - m) + 1)),
        Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1 - m) 0 x)
          (Ops.Bv.bvextract (w - 1) (w - m) x)⟩ := by
  dsimp only
  have hmLt : amt % w < w := Nat.mod_lt amt hw
  have hmPos : 0 < amt % w := Nat.pos_of_ne_zero hne
  have hhiLen : (w - 1 - amt % w) - 0 + 1 = w - amt % w := n_sub1_add1 hmLt
  have hlowLen : (w - 1) - (w - amt % w) + 1 = amt % w := by
    rw [n_sub1_add1 (n_sub_lt_of_pos_le hmPos (Nat.le_of_lt hmLt)),
      Nat.sub_sub_self (Nat.le_of_lt hmLt)]
  have hwEq : w = ((w - 1 - amt % w) - 0 + 1) + ((w - 1) - (w - amt % w) + 1) := by
    rw [hhiLen, hlowLen, Nat.sub_add_cancel (Nat.le_of_lt hmLt)]
  apply dynVal_bv_eq hwEq
  intro i hi
  rw [Ops.Bv.bvrotateLeft, BitVec.getLsbD_rotateLeft, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases him : i < amt % w
  · have hlt : i < (w - 1) - (w - amt % w) + 1 := hlowLen.symm ▸ him
    simp only [him, hlt, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt]
  · have hnot : ¬ (i < (w - 1) - (w - amt % w) + 1) := hlowLen.symm ▸ him
    have hlt2 : i - ((w - 1) - (w - amt % w) + 1) < (w - 1 - amt % w) - 0 + 1 := by
      rw [hlowLen, hhiLen]; exact Nat.sub_lt_sub_right (Nat.le_of_not_lt him) hi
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
  have hhiLen : (amt % w - 1) - 0 + 1 = amt % w := Nat.sub_add_cancel hmPos
  have hlowLen : (w - 1) - amt % w + 1 = w - amt % w := n_sub1_add1 hmLt
  have hwEq : w = ((amt % w - 1) - 0 + 1) + ((w - 1) - amt % w + 1) := by
    rw [hhiLen, hlowLen, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hmLt)]
  apply dynVal_bv_eq hwEq
  intro i hi
  rw [Ops.Bv.bvrotateRight, BitVec.getLsbD_rotateRight, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases him : i < w - amt % w
  · have hlt : i < (w - 1) - amt % w + 1 := hlowLen.symm ▸ him
    simp only [him, hlt, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt, Nat.add_comm]
  · have hnot : ¬ (i < (w - 1) - amt % w + 1) := hlowLen.symm ▸ him
    have hlt2 : i - ((w - 1) - amt % w + 1) < (amt % w - 1) - 0 + 1 := by
      rw [hlowLen, hhiLen]
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt him)
        (by rw [Nat.sub_add_cancel (Nat.le_of_lt hmLt)]; exact hi)
    simp only [hi, decide_true, Bool.true_and, him, hnot, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt2, Nat.zero_add, hlowLen]

/-! ## 6. Extract, Concat, Extend & Extend-vs-Const Lemmas -/

theorem bvextract_whole_dyn {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 x⟩ : DynVal R U D) = ⟨.bv w, x⟩ := by
  apply dynVal_bv_eq (by rw [Nat.sub_zero, Nat.sub_add_cancel hw])
  intro i hi
  rw [bvextract_getLsbD _ hi, Nat.zero_add]

theorem bvextract_extract_dyn {w i j k l : Nat} (hij : i ≤ j) (hkl : k ≤ l) (hbound : i + l ≤ j)
    (x : BitVec w) :
    (⟨.bv (l - k + 1), Ops.Bv.bvextract l k (Ops.Bv.bvextract j i x)⟩ : DynVal R U D) =
      ⟨.bv ((i + l) - (i + k) + 1), Ops.Bv.bvextract (i + l) (i + k) x⟩ := by
  have _ := hij
  have heq : l - k + 1 = (i + l) - (i + k) + 1 := by rw [Nat.add_sub_add_left]
  apply dynVal_bv_eq heq
  intro t ht
  have ht1 : k + t < j - i + 1 := by
    have h1 := n_add_lt_of_lt_sub_add1 hkl ht
    have h2 : l ≤ j - i := Nat.le_sub_of_add_le' hbound
    exact Nat.lt_succ_of_le (Nat.le_trans h1 h2)
  have ht2 : t < (i + l) - (i + k) + 1 := heq ▸ ht
  rw [bvextract_getLsbD _ ht, bvextract_getLsbD _ ht1, bvextract_getLsbD _ ht2, Nat.add_assoc]

theorem bvextract_not_eq {w hi lo : Nat} (hlo : lo ≤ hi) (hhi : hi < w) (x : BitVec w) :
    Ops.Bv.bvextract hi lo (Ops.Bv.bvnot x) = Ops.Bv.bvnot (Ops.Bv.bvextract hi lo x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hlt : lo + t < w := Nat.lt_of_le_of_lt (n_add_lt_of_lt_sub_add1 hlo ht) hhi
  simp only [Ops.Bv.bvnot, BitVec.getLsbD_not, bvextract_getLsbD _ ht, ht, hlt, decide_true,
    Bool.true_and]

theorem bvextract_concat_low {wx wy hi lo : Nat} (hle : lo ≤ hi) (hhi : hi < wy)
    (x : BitVec wx) (y : BitVec wy) :
    Ops.Bv.bvextract hi lo (Ops.Bv.bvconcat x y) = Ops.Bv.bvextract hi lo y := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hlt : lo + t < wy := Nat.lt_of_le_of_lt (n_add_lt_of_lt_sub_add1 hle ht) hhi
  rw [bvextract_getLsbD _ ht, bvextract_getLsbD _ ht, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  simp [hlt]

theorem bvextract_concat_high {wx wy hi lo : Nat} (hlo : wy ≤ lo) (hle : lo ≤ hi)
    (x : BitVec wx) (y : BitVec wy) :
    (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo (Ops.Bv.bvconcat x y)⟩ : DynVal R U D) =
      ⟨.bv ((hi - wy) - (lo - wy) + 1), Ops.Bv.bvextract (hi - wy) (lo - wy) x⟩ := by
  have heq : hi - lo + 1 = (hi - wy) - (lo - wy) + 1 := by
    rw [n_sub_sub_cancel_add hlo hle]
  apply dynVal_bv_eq heq
  intro t ht
  have hnot : ¬ (lo + t < wy) := Nat.not_lt.mpr (Nat.le_trans hlo (Nat.le_add_right lo t))
  have hsub : lo + t - wy = (lo - wy) + t := Nat.sub_add_comm hlo
  have ht2 : t < (hi - wy) - (lo - wy) + 1 := heq ▸ ht
  rw [bvextract_getLsbD _ ht, bvextract_getLsbD _ ht2, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  simp [hnot, hsub]

theorem bvextract_concat_split {wx wy hi lo : Nat} (hlo : lo < wy) (hhi : wy ≤ hi)
    (x : BitVec wx) (y : BitVec wy) :
    (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo (Ops.Bv.bvconcat x y)⟩ : DynVal R U D) =
      ⟨.bv (((hi - wy) - 0 + 1) + ((wy - 1) - lo + 1)),
        Ops.Bv.bvconcat (Ops.Bv.bvextract (hi - wy) 0 x) (Ops.Bv.bvextract (wy - 1) lo y)⟩ := by
  have hlowLen : (wy - 1) - lo + 1 = wy - lo := n_sub1_add1 hlo
  have htot : hi - lo + 1 = ((hi - wy) - 0 + 1) + ((wy - 1) - lo + 1) := by
    rw [hlowLen, Nat.sub_zero, Nat.add_right_comm, ← Nat.add_sub_assoc (Nat.le_of_lt hlo),
      Nat.sub_add_cancel hhi]
  apply dynVal_bv_eq htot
  intro t ht
  simp only [bvextract_getLsbD _ ht, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases hty : t < (wy - 1) - lo + 1
  · have hlt : lo + t < wy := by
      have h := Nat.add_lt_add_left (hlowLen ▸ hty) lo
      rwa [Nat.add_comm lo (wy - lo), Nat.sub_add_cancel (Nat.le_of_lt hlo)] at h
    simp only [hty, hlt, ↓reduceIte]
    rw [bvextract_getLsbD _ hty]
  · have hge_t : wy - lo ≤ t := Nat.le_of_not_lt (hlowLen ▸ hty)
    have hge : ¬ (lo + t < wy) := Nat.not_lt.mpr (by
      have h := Nat.add_le_add_left hge_t lo
      rwa [Nat.add_comm lo (wy - lo), Nat.sub_add_cancel (Nat.le_of_lt hlo)] at h)
    have hlt2 : t - ((wy - 1) - lo + 1) < (hi - wy) - 0 + 1 := by
      rw [hlowLen, Nat.sub_zero]
      exact Nat.sub_lt_left_of_lt_add hge_t (by
        rw [Nat.add_comm (wy - lo), ← hlowLen]; exact htot ▸ ht)
    have hsub : lo + t - wy = t - ((wy - 1) - lo + 1) := by
      have h1 : (lo + t - wy) + wy = lo + t := Nat.sub_add_cancel (Nat.not_lt.mp hge)
      have h2 : (t - (wy - lo)) + wy = lo + t := by
        conv => lhs; arg 2; rw [← Nat.sub_add_cancel (Nat.le_of_lt hlo)]
        rw [← Nat.add_assoc, Nat.sub_add_cancel hge_t, Nat.add_comm]
      rw [hlowLen]; exact Nat.add_right_cancel (h1.trans h2.symm)
    simp only [hty, hge, ↓reduceIte]
    rw [bvextract_getLsbD _ hlt2, Nat.zero_add, hsub]

theorem bvconcat_extract_merge_dyn {w hi1 lo1 hi2 lo2 : Nat}
    (hlo2 : lo2 ≤ hi2) (hadj : lo1 = hi2 + 1) (hlo1 : lo1 ≤ hi1) (x : BitVec w) :
    (⟨.bv ((hi1 - lo1 + 1) + (hi2 - lo2 + 1)),
      Ops.Bv.bvconcat (Ops.Bv.bvextract hi1 lo1 x) (Ops.Bv.bvextract hi2 lo2 x)⟩ : DynVal R U D) =
      ⟨.bv (hi1 - lo2 + 1), Ops.Bv.bvextract hi1 lo2 x⟩ := by
  have hlen2 : hi2 - lo2 + 1 = lo1 - lo2 := by
    rw [hadj, Nat.sub_add_comm hlo2]
  have hle12 : lo2 ≤ lo1 := Nat.le_trans hlo2 (hadj ▸ Nat.le_succ hi2)
  have htot : (hi1 - lo1 + 1) + (hi2 - lo2 + 1) = hi1 - lo2 + 1 := by
    rw [hlen2, Nat.add_right_comm, ← Nat.add_sub_assoc hle12, Nat.sub_add_cancel hlo1]
  apply dynVal_bv_eq htot
  intro t ht
  have ht2 : t < hi1 - lo2 + 1 := htot ▸ ht
  rw [Ops.Bv.bvconcat, BitVec.getLsbD_append, bvextract_getLsbD _ ht2]
  by_cases h1 : t < hi2 - lo2 + 1
  · simp only [h1, ↓reduceIte]
    rw [bvextract_getLsbD _ h1]
  · have hge_t : hi2 - lo2 + 1 ≤ t := Nat.le_of_not_lt h1
    have h2 : t - (hi2 - lo2 + 1) < hi1 - lo1 + 1 :=
      Nat.sub_lt_left_of_lt_add hge_t (Nat.add_comm _ _ ▸ ht)
    have hidx : lo1 + (t - (hi2 - lo2 + 1)) = lo2 + t := by
      have h3 : (lo2 + (lo1 - lo2)) + (t - (lo1 - lo2)) = lo2 + t := by
        rw [Nat.add_assoc, Nat.add_comm (lo1 - lo2), Nat.sub_add_cancel (hlen2 ▸ hge_t)]
      rw [Nat.add_comm lo2 (lo1 - lo2), Nat.sub_add_cancel hle12] at h3
      rwa [hlen2]
    simp only [h1, ↓reduceIte]
    rw [bvextract_getLsbD _ h2, hidx]

theorem bv_eq_extract_split_mid {w hi lo : Nat} (hloPos : 0 < lo) (hle : lo ≤ hi)
    (hhiLt : hi + 1 < w) (x : BitVec w) (y : BitVec (hi - lo + 1)) :
    Ops.Bv.bvextract hi lo x = y ↔
      x = (Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1) (hi + 1) x)
            (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x))).cast
            (by rw [Nat.sub_zero, Nat.sub_add_cancel hloPos, Nat.add_right_comm (hi - lo) 1 lo,
              Nat.sub_add_cancel hle, Nat.sub_right_comm,
              Nat.sub_add_cancel (Nat.sub_pos_of_lt hhiLt),
              Nat.sub_add_cancel (Nat.le_of_lt hhiLt)]) := by
  have hloLen : (lo - 1) - 0 + 1 = lo := Nat.sub_add_cancel hloPos
  have hmidLen : (hi - lo + 1) + ((lo - 1) - 0 + 1) = hi + 1 := by
    rw [hloLen, Nat.add_right_comm, Nat.sub_add_cancel hle]
  have hhiLen : (w - 1) - (hi + 1) + 1 = w - (hi + 1) := n_sub1_add1 hhiLt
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
      · have hge : lo ≤ t := Nat.le_of_not_lt (hloLen ▸ h2)
        have h3 : t - ((lo - 1) - 0 + 1) < hi - lo + 1 := by
          rw [hloLen] at h1 ⊢
          exact Nat.sub_lt_left_of_lt_add hge (Nat.add_comm (hi - lo + 1) lo ▸ h1)
        have hidx : lo + (t - ((lo - 1) - 0 + 1)) = t := by
          rw [hloLen, Nat.add_comm, Nat.sub_add_cancel hge]
        simp only [h2, ↓reduceIte]
        rw [bvextract_getLsbD _ h3, hidx]
    · have hge : hi + 1 ≤ t := Nat.le_of_not_lt (hmidLen ▸ h1)
      have h2 : t - ((hi - lo + 1) + ((lo - 1) - 0 + 1)) < (w - 1) - (hi + 1) + 1 := by
        rw [hmidLen, hhiLen]; exact Nat.sub_lt_sub_right hge ht
      have hidx : hi + 1 + (t - ((hi - lo + 1) + ((lo - 1) - 0 + 1))) = t := by
        rw [hmidLen, Nat.add_comm, Nat.sub_add_cancel hge]
      simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h2, hidx]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [bvextract_getLsbD _ ht, h, BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    have h1 : lo + t < (hi - lo + 1) + ((lo - 1) - 0 + 1) := by
      rw [hmidLen]; exact Nat.lt_succ_of_le (n_add_lt_of_lt_sub_add1 hle ht)
    have h2 : ¬ (lo + t < (lo - 1) - 0 + 1) := by
      rw [hloLen]; exact Nat.not_lt.mpr (Nat.le_add_right lo t)
    have hsub : lo + t - ((lo - 1) - 0 + 1) = t := by
      rw [hloLen, Nat.add_sub_cancel_left]
    simp only [h1, ↓reduceIte, Ops.Bv.bvconcat, BitVec.getLsbD_append, h2, hsub]

theorem bv_eq_extract_split_low {w hi : Nat} (hhiLt : hi + 1 < w)
    (x : BitVec w) (y : BitVec (hi - 0 + 1)) :
    Ops.Bv.bvextract hi 0 x = y ↔
      x = (Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1) (hi + 1) x) y).cast
            (by rw [Nat.sub_zero, Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hhiLt),
              Nat.sub_add_cancel (Nat.le_of_lt hhiLt)]) := by
  have hhiLen : (w - 1) - (hi + 1) + 1 = w - (hi + 1) := n_sub1_add1 hhiLt
  constructor
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    by_cases h1 : t < hi - 0 + 1
    · simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h1, Nat.zero_add]
    · have hge : hi + 1 ≤ t := Nat.le_of_not_lt h1
      have h2 : t - (hi - 0 + 1) < (w - 1) - (hi + 1) + 1 := by
        rw [hhiLen]; exact Nat.sub_lt_sub_right hge ht
      have hidx : hi + 1 + (t - (hi - 0 + 1)) = t := by
        rw [Nat.sub_zero, Nat.add_comm, Nat.sub_add_cancel hge]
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
      x = (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x)).cast
            (by rw [Nat.sub_zero, Nat.sub_add_cancel hloPos, Nat.sub_right_comm,
              Nat.sub_add_cancel (Nat.sub_pos_of_lt hloLt),
              Nat.sub_add_cancel (Nat.le_of_lt hloLt)]) := by
  have hloLen : (lo - 1) - 0 + 1 = lo := Nat.sub_add_cancel hloPos
  have hhiLen : (w - 1) - lo + 1 = w - lo := n_sub1_add1 hloLt
  constructor
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    by_cases h1 : t < (lo - 1) - 0 + 1
    · simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h1, Nat.zero_add]
    · have hge : lo ≤ t := Nat.le_of_not_lt (hloLen ▸ h1)
      have h2 : t - ((lo - 1) - 0 + 1) < (w - 1) - lo + 1 := by
        rw [hloLen, hhiLen]; exact Nat.sub_lt_sub_right hge ht
      have hidx : lo + (t - ((lo - 1) - 0 + 1)) = t := by
        rw [hloLen, Nat.add_comm, Nat.sub_add_cancel hge]
      simp only [h1, ↓reduceIte]
      rw [bvextract_getLsbD _ h2, hidx]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [bvextract_getLsbD _ ht, h, BitVec.getLsbD_cast, Ops.Bv.bvconcat, BitVec.getLsbD_append]
    have h1 : ¬ (lo + t < (lo - 1) - 0 + 1) := by
      rw [hloLen]; exact Nat.not_lt.mpr (Nat.le_add_right lo t)
    have hsub : lo + t - ((lo - 1) - 0 + 1) = t := by
      rw [hloLen, Nat.add_sub_cancel_left]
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
  have hi' : i < w := Nat.add_zero w ▸ hi
  simp [Ops.Bv.bvsignExtend, hi']

theorem bvsignExtend_signExtend_dyn {w i j : Nat} (x : BitVec w) :
    (⟨.bv ((w + j) + i), Ops.Bv.bvsignExtend i (Ops.Bv.bvsignExtend j x)⟩ : DynVal R U D) =
      ⟨.bv (w + (i + j)), Ops.Bv.bvsignExtend (i + j) x⟩ := by
  have hwEq : (w + j) + i = w + (i + j) := by rw [Nat.add_assoc, Nat.add_comm j i]
  apply dynVal_bv_eq hwEq
  intro t ht
  have ht2 : t < w + (i + j) := hwEq ▸ ht
  simp only [Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend, ht, ht2, decide_true, Bool.true_and]
  by_cases h1 : t < w + j
  · simp only [h1, ↓reduceIte, decide_true, Bool.true_and]
  · have h2 : ¬ (t < w) :=
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right w j) (Nat.le_of_not_lt h1))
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
        have hlt2 : w - 1 < w := Nat.sub_lt (Nat.pos_of_ne_zero hw) (d_true rfl)
        simp [hlt2, BitVec.msb_eq_getLsbD_last]
      · have hjPos : 0 < j := Nat.pos_of_ne_zero hj
        have hlt : w + j - 1 < w + j :=
          Nat.sub_lt (Nat.lt_of_lt_of_le hjPos (Nat.le_add_left j w)) (d_true rfl)
        have hnot : ¬ (w + j - 1 < w) := by
          rw [Nat.add_sub_assoc hjPos]; exact Nat.not_lt.mpr (Nat.le_add_right w (j - 1))
        simp [hlt, hnot]

theorem bvsignExtend_zeroExtend_dyn {w i j : Nat} (hj : 0 < j) (x : BitVec w) :
    (⟨.bv ((w + j) + i), Ops.Bv.bvsignExtend i (Ops.Bv.bvzeroExtend j x)⟩ : DynVal R U D) =
      ⟨.bv (w + (i + j)), Ops.Bv.bvzeroExtend (i + j) x⟩ := by
  have hwEq : (w + j) + i = w + (i + j) := by rw [Nat.add_assoc, Nat.add_comm j i]
  apply dynVal_bv_eq hwEq
  intro t ht
  have ht2 : t < w + (i + j) := hwEq ▸ ht
  simp only [Ops.Bv.bvsignExtend, Ops.Bv.bvzeroExtend, BitVec.getLsbD_signExtend,
    BitVec.getLsbD_setWidth, ht, ht2, decide_true, Bool.true_and]
  by_cases h1 : t < w + j
  · simp [h1]
  · have h2 : w ≤ t := Nat.le_trans (Nat.le_add_right w j) (Nat.le_of_not_lt h1)
    have hmsb : (BitVec.setWidth (w + j) x).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      have hge : w ≤ w + j - 1 := by rw [Nat.add_sub_assoc hj]; exact Nat.le_add_right w (j - 1)
      simp [BitVec.getLsbD_of_ge _ _ hge]
    simp [h1, hmsb, BitVec.getLsbD_of_ge _ _ h2]

theorem bvzeroExtend_zeroExtend_dyn {w i j : Nat} (x : BitVec w) :
    (⟨.bv ((w + j) + i), Ops.Bv.bvzeroExtend i (Ops.Bv.bvzeroExtend j x)⟩ : DynVal R U D) =
      ⟨.bv (w + (i + j)), Ops.Bv.bvzeroExtend (i + j) x⟩ := by
  have hwEq : (w + j) + i = w + (i + j) := by rw [Nat.add_assoc, Nat.add_comm j i]
  apply dynVal_bv_eq hwEq
  intro t ht
  have ht2 : t < w + (i + j) := hwEq ▸ ht
  simp only [Ops.Bv.bvzeroExtend, BitVec.getLsbD_setWidth, ht, ht2, decide_true, Bool.true_and]
  by_cases h1 : t < w + j
  · simp [h1]
  · have h2 : w ≤ t := Nat.le_trans (Nat.le_add_right w j) (Nat.le_of_not_lt h1)
    simp [h1, BitVec.getLsbD_of_ge _ _ h2]

theorem bvextract_signExtend_low {w k hi lo : Nat} (hle : lo ≤ hi) (hhi : hi < w)
    (x : BitVec w) :
    Ops.Bv.bvextract hi lo (Ops.Bv.bvsignExtend k x) = Ops.Bv.bvextract hi lo x :=
  BitVec.eq_of_getLsbD_eq fun t ht => by
    have hlt1 : lo + t < w := Nat.lt_of_le_of_lt (n_add_lt_of_lt_sub_add1 hle ht) hhi
    rw [bvextract_getLsbD _ ht, bvextract_getLsbD _ ht, Ops.Bv.bvsignExtend,
      BitVec.getLsbD_signExtend]
    simp [hlt1, Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right w k)]
theorem bvextract_signExtend_split {w k hi lo : Nat} (hlo : lo < w) (hhi : w ≤ hi)
    (hhiLt : hi < w + k) (x : BitVec w) :
    (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo (Ops.Bv.bvsignExtend k x)⟩ : DynVal R U D) =
      ⟨.bv (((w - 1) - lo + 1) + (hi + 1 - w)),
        Ops.Bv.bvsignExtend (hi + 1 - w) (Ops.Bv.bvextract (w - 1) lo x)⟩ := by
  have hlowLen : (w - 1) - lo + 1 = w - lo := n_sub1_add1 hlo
  have htot : hi - lo + 1 = ((w - 1) - lo + 1) + (hi + 1 - w) := by
    rw [hlowLen, Nat.add_comm (w - lo), Nat.sub_add_comm hhi,
      Nat.add_right_comm, ← Nat.add_sub_assoc (Nat.le_of_lt hlo), Nat.sub_add_cancel hhi]
  apply dynVal_bv_eq htot
  intro t ht
  have hsum : lo + t < w + k :=
    Nat.lt_of_le_of_lt (n_add_lt_of_lt_sub_add1 (Nat.le_trans (Nat.le_of_lt hlo) hhi) ht) hhiLt
  rw [bvextract_getLsbD _ ht, Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend,
    Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend]
  simp only [htot ▸ ht, hsum, decide_true, Bool.true_and]
  by_cases h1 : t < (w - 1) - lo + 1
  · have h2 : lo + t < w := by
      have h := Nat.add_lt_add_left (hlowLen ▸ h1) lo
      rwa [Nat.add_comm lo (w - lo), Nat.sub_add_cancel (Nat.le_of_lt hlo)] at h
    simp only [h1, h2, ↓reduceIte]; rw [bvextract_getLsbD _ h1]
  · have h2 : ¬ (lo + t < w) := Nat.not_lt.mpr (by
      have h := Nat.add_le_add_left (Nat.le_of_not_lt (hlowLen ▸ h1)) lo
      rwa [Nat.add_comm lo (w - lo), Nat.sub_add_cancel (Nat.le_of_lt hlo)] at h)
    have hmsb : (Ops.Bv.bvextract (w - 1) lo x).msb = x.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
        bvextract_getLsbD _ (Nat.sub_lt (Nat.succ_pos _) (d_true rfl)),
        Nat.add_sub_cancel, Nat.add_comm, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hlo)]
    simp [h1, h2, hmsb]
theorem bvextract_signExtend_high {w k hi lo : Nat} (hw : 0 < w) (hlo : w ≤ lo) (hle : lo ≤ hi)
    (hhiLt : hi < w + k) (x : BitVec w) :
    (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo (Ops.Bv.bvsignExtend k x)⟩ : DynVal R U D) =
      ⟨.bv (((w - 1) - (w - 1) + 1) * (hi - lo + 1)),
        Ops.Bv.bvrepeat (hi - lo + 1) (Ops.Bv.bvextract (w - 1) (w - 1) x)⟩ := by
  have _ := hw; have h1 : (w - 1) - (w - 1) + 1 = 1 := n_sub_self_add1 (w - 1)
  apply dynVal_bv_eq (by rw [h1, Nat.one_mul])
  intro t ht
  have hsum : lo + t < w + k := Nat.lt_of_le_of_lt (n_add_lt_of_lt_sub_add1 hle ht) hhiLt
  have hnot : ¬ (lo + t < w) := Nat.not_lt.mpr (Nat.le_trans hlo (Nat.le_add_right lo t))
  rw [bvextract_getLsbD _ ht, Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend]
  simp only [hsum, hnot, ↓reduceIte, decide_true, Bool.true_and, Ops.Bv.bvrepeat,
    BitVec.getLsbD_replicate, h1, Nat.one_mul, ht, Nat.mod_one]
  rw [bvextract_getLsbD _ (h1.symm ▸ (d_true rfl : 0 < 1)), Nat.add_zero,
    BitVec.msb_eq_getLsbD_last]

/-! ### `zero_extend` / `sign_extend` Equality & `bvult` Against Constants -/

theorem bvzeroExtend_toNat {w m : Nat} (x : BitVec w) :
    (Ops.Bv.bvzeroExtend m x).toNat = x.toNat := by
  simp only [Ops.Bv.bvzeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (d_true rfl) (Nat.le_add_right w m)))
theorem bvextract_low_toNat {w m : Nat} (hw : 0 < w) (c : BitVec (w + m)) :
    (Ops.Bv.bvextract (w - 1) 0 c).toNat = c.toNat % 2 ^ w := by
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [Nat.sub_zero, Nat.sub_add_cancel hw]
theorem bvzeroExtend_eq_of_lt {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ w) :
    Ops.Bv.bvzeroExtend m x = c ↔
      (⟨.bv w, x⟩ : DynVal R U D) = ⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 c⟩ := by
  have hw1 : (w - 1) - 0 + 1 = w := Nat.sub_add_cancel hw
  constructor
  · intro h; apply dynVal_bv_eq_of_toNat hw1.symm
    rw [bvextract_low_toNat hw, Nat.mod_eq_of_lt hc, ← h, bvzeroExtend_toNat]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [bvzeroExtend_toNat]
    have hcast : x = (Ops.Bv.bvextract (w - 1) 0 c).cast hw1 := dynVal_bv_inj (by
      change (⟨.bv w, x⟩ : DynVal R U D) = _; rw [h, dynVal_bv_cast_eq])
    rw [hcast, BitVec.toNat_cast, bvextract_low_toNat hw, Nat.mod_eq_of_lt hc]
theorem bvzeroExtend_ne_of_ge {w m : Nat} (x : BitVec w) (c : BitVec (w + m))
    (hc : 2 ^ w ≤ c.toNat) : Ops.Bv.bvzeroExtend m x ≠ c := fun h => by
  have ht := congrArg BitVec.toNat h; rw [bvzeroExtend_toNat] at ht
  exact Nat.not_le.mpr x.isLt (ht ▸ hc)
theorem bvzeroExtend_ult_of_lt {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ w) :
    Ops.Bv.bvult (Ops.Bv.bvzeroExtend m x) c ↔
      Ops.Bv.bvult x ((Ops.Bv.bvextract (w - 1) 0 c).cast (Nat.sub_add_cancel hw)) := by
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvult_iff, bvzeroExtend_toNat, BitVec.toNat_cast,
    bvextract_low_toNat hw, Nat.mod_eq_of_lt hc]
theorem bvult_zeroExtend_of_lt {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ w) :
    Ops.Bv.bvult c (Ops.Bv.bvzeroExtend m x) ↔
      Ops.Bv.bvult ((Ops.Bv.bvextract (w - 1) 0 c).cast (Nat.sub_add_cancel hw)) x := by
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvult_iff, bvzeroExtend_toNat, BitVec.toNat_cast,
    bvextract_low_toNat hw, Nat.mod_eq_of_lt hc]
theorem bvsignExtend_toNat_cases {w m : Nat} (hw : 0 < w) (x : BitVec w) :
    (x.msb = false ∧ x.toNat < 2 ^ (w - 1) ∧ (Ops.Bv.bvsignExtend m x).toNat = x.toNat) ∨
    (x.msb = true ∧ 2 ^ (w - 1) ≤ x.toNat ∧
      (Ops.Bv.bvsignExtend m x).toNat = 2 ^ (w + m) - 2 ^ w + x.toNat) := by
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (d_true rfl) (Nat.le_add_right w m)
  cases hmsb : x.msb with
  | false =>
    left; refine ⟨rfl, n_lt_of_msb_false hw hmsb, ?_⟩
    have hse : Ops.Bv.bvsignExtend m x = Ops.Bv.bvzeroExtend m x :=
      BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [Ops.Bv.bvsignExtend, BitVec.getLsbD_signExtend, Ops.Bv.bvzeroExtend,
        BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hlt : i < w
      · simp [hlt]
      · simp [hlt, hmsb, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hlt)]
    rw [hse, bvzeroExtend_toNat]
  | true =>
    right; refine ⟨rfl, (bv_toNat_msb_iff hw x).mp hmsb, ?_⟩
    have hwmPos : 0 < w + m := Nat.lt_of_lt_of_le hw (Nat.le_add_right w m)
    have htoInt : (Ops.Bv.bvsignExtend m x).toInt = x.toInt := by
      rw [Ops.Bv.bvsignExtend, BitVec.toInt_signExtend_of_le (Nat.le_add_right w m)]
    have hxInt : x.toInt = (x.toNat : Int) - (2 ^ w : Nat) := by
      rw [bv_toInt_eq_of_msb hw x, hmsb]; rfl
    have hseInt := bv_toInt_eq_of_msb hwmPos (Ops.Bv.bvsignExtend m x)
    have hseMsb : (Ops.Bv.bvsignExtend m x).msb = true := by
      cases hm : (Ops.Bv.bvsignExtend m x).msb with
      | true => rfl
      | false =>
        rw [hm] at hseInt
        have hEq : ((Ops.Bv.bvsignExtend m x).toNat : Int) = (x.toNat : Int) - (2 ^ w : Nat) :=
          hseInt.symm.trans (htoInt.trans hxInt)
        have hlt0 : (x.toNat : Int) - (2 ^ w : Nat) < 0 := by
          rw [← Int.neg_sub]; exact Int.neg_neg_of_pos (Int.sub_pos.mpr (Int.ofNat_lt.mpr x.isLt))
        exact absurd (hEq ▸ Int.natCast_nonneg _) (Int.not_le.mpr hlt0)
    simp only [hseMsb, ↓reduceIte] at hseInt
    have hEq2 := congrArg (· + ((2 ^ (w + m) : Nat) : Int))
      (hseInt.symm.trans (htoInt.trans hxInt))
    rw [Int.sub_add_cancel, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-(2 ^ w : Nat)),
      ← Int.sub_eq_add_neg, ← Int.ofNat_sub hpowLe, ← Int.natCast_add] at hEq2
    exact (Int.ofNat.inj hEq2).trans (Nat.add_comm _ _)
private theorem hi_mod_eq_sub {w m a : Nat} (haLo : 2 ^ (w + m) - 2 ^ w ≤ a)
    (haHi : a < 2 ^ (w + m)) : a % 2 ^ w = a - (2 ^ (w + m) - 2 ^ w) := by
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (d_true rfl) (Nat.le_add_right w m)
  have hmul : (2 ^ m - 1) * 2 ^ w = 2 ^ (w + m) - 2 ^ w := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm]
  have hsubLt : a - (2 ^ (w + m) - 2 ^ w) < 2 ^ w :=
    Nat.sub_lt_left_of_lt_add haLo (by rwa [Nat.sub_add_cancel hpowLe])
  calc a % 2 ^ w = ((a - (2 ^ (w + m) - 2 ^ w)) + (2 ^ m - 1) * 2 ^ w) % 2 ^ w := by
        rw [hmul, Nat.sub_add_cancel haLo]
    _ = a - (2 ^ (w + m) - 2 ^ w) := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsubLt]
theorem bvsignExtend_eq_of_valid {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ (w - 1) ∨ 2 ^ (w + m) - 2 ^ (w - 1) ≤ c.toNat) :
    Ops.Bv.bvsignExtend m x = c ↔
      (⟨.bv w, x⟩ : DynVal R U D) = ⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 c⟩ := by
  have hw1 : (w - 1) - 0 + 1 = w := Nat.sub_add_cancel hw
  have hpowW := n_half_mul2 hw
  have hpowLe : 2 ^ w ≤ 2 ^ (w + m) := Nat.pow_le_pow_right (d_true rfl) (Nat.le_add_right w m)
  constructor
  · intro h; apply dynVal_bv_eq_of_toNat hw1.symm; rw [bvextract_low_toNat hw, ← h]
    rcases bvsignExtend_toNat_cases hw x with ⟨_, _, hse⟩ | ⟨_, _, hse⟩
    · rw [hse, Nat.mod_eq_of_lt x.isLt]
    · have haHi : 2 ^ (w + m) - 2 ^ w + x.toNat < 2 ^ (w + m) := by
        have := Nat.add_lt_add_left x.isLt (2 ^ (w + m) - 2 ^ w)
        rwa [Nat.sub_add_cancel hpowLe] at this
      rw [hse, hi_mod_eq_sub (w := w) (m := m) (Nat.le_add_right _ _) haHi, Nat.add_sub_cancel_left]
  · intro h
    have hnat : x.toNat = c.toNat % 2 ^ w := by
      have hcast : x = (Ops.Bv.bvextract (w - 1) 0 c).cast hw1 := dynVal_bv_inj (by
        change (⟨.bv w, x⟩ : DynVal R U D) = _; rw [h, dynVal_bv_cast_eq])
      rw [hcast, BitVec.toNat_cast, bvextract_low_toNat hw]
    apply BitVec.eq_of_toNat_eq
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, hxge, hse⟩
    · rcases hc with hcl | hch
      · rw [hse, hnat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcl (hpowW ▸ Nat.le_add_right _ _))]
      · have hgeLo := Nat.le_trans n_sub_half_ge hch
        rw [hi_mod_eq_sub (w := w) (m := m) hgeLo c.isLt] at hnat
        exact absurd (hnat ▸ Nat.le_sub_of_add_le' (n_sub_half_add hw ▸ hch)) (Nat.not_le.mpr hxlt)
    · rcases hc with hcl | hch
      · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcl (hpowW ▸ Nat.le_add_right _ _))] at hnat
        exact absurd (hnat ▸ hxge) (Nat.not_le.mpr hcl)
      · have hgeLo := Nat.le_trans n_sub_half_ge hch
        rw [hse, hnat, hi_mod_eq_sub (w := w) (m := m) hgeLo c.isLt, Nat.add_comm,
          Nat.sub_add_cancel hgeLo]
theorem bvsignExtend_ne_of_mid {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hlo : 2 ^ (w - 1) ≤ c.toNat) (hhi : c.toNat < 2 ^ (w + m) - 2 ^ (w - 1)) :
    Ops.Bv.bvsignExtend m x ≠ c := fun h => by
  have ht := congrArg BitVec.toNat h
  rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, hxge, hse⟩
  · rw [hse] at ht; exact Nat.not_le.mpr hxlt (ht ▸ hlo)
  · rw [hse] at ht
    exact Nat.not_le.mpr hhi (ht ▸ (n_sub_half_add hw ▸ Nat.add_le_add_left hxge _))
theorem bvsignExtend_ult_const_1 {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat ≤ 2 ^ (w - 1) ∨ 2 ^ (w + m) - 2 ^ (w - 1) ≤ c.toNat) :
    Ops.Bv.bvult (Ops.Bv.bvsignExtend m x) c ↔
      Ops.Bv.bvult x ((Ops.Bv.bvextract (w - 1) 0 c).cast (Nat.sub_add_cancel hw)) := by
  have hpowW := n_half_mul2 hw
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvult_iff, BitVec.toNat_cast, bvextract_low_toNat hw]
  rcases hc with hcl | hch
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcl
      (hpowW ▸ Nat.lt_add_of_pos_right (Nat.two_pow_pos (w - 1))))]
    rcases bvsignExtend_toNat_cases hw x with ⟨_, _, hse⟩ | ⟨_, hxge, hse⟩
    · rw [hse]
    · rw [hse]
      exact ⟨fun h => absurd h (Nat.not_lt.mpr
          (Nat.le_trans hcl (Nat.le_trans hxge (Nat.le_add_left _ _)))),
        fun h => absurd h (Nat.not_lt.mpr (Nat.le_trans hcl hxge))⟩
  · have hgeLo := Nat.le_trans n_sub_half_ge hch
    rw [hi_mod_eq_sub (w := w) (m := m) hgeLo c.isLt]
    have hgeHalf : 2 ^ (w - 1) ≤ c.toNat - (2 ^ (w + m) - 2 ^ w) :=
      Nat.le_sub_of_add_le' (n_sub_half_add hw ▸ hch)
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, _, hse⟩
    · rw [hse]
      exact ⟨fun _ => Nat.lt_of_lt_of_le hxlt hgeHalf,
        fun _ => Nat.lt_of_lt_of_le hxlt (Nat.le_trans hgeHalf (Nat.sub_le _ _))⟩
    · rw [hse]; refine ⟨fun h => Nat.lt_sub_of_add_lt (Nat.add_comm _ _ ▸ h), fun h => ?_⟩
      have h1 := Nat.add_lt_add_left h (2 ^ (w + m) - 2 ^ w)
      rwa [Nat.add_comm (2 ^ (w + m) - 2 ^ w) (c.toNat - _), Nat.sub_add_cancel hgeLo] at h1
theorem bvsignExtend_ult_const_2 {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hlo : 2 ^ (w - 1) ≤ c.toNat) (hhi : c.toNat ≤ 2 ^ (w + m) - 2 ^ (w - 1)) :
    Ops.Bv.bvult (Ops.Bv.bvsignExtend m x) c ↔ x.msb = false := by
  rw [Ops.Bv.bvult_iff]
  rcases bvsignExtend_toNat_cases hw x with ⟨hm, hxlt, hse⟩ | ⟨hm, hxge, hse⟩
  · rw [hm, hse]; simp only [iff_true]; exact Nat.lt_of_lt_of_le hxlt hlo
  · rw [hm, hse]; simp only [Bool.true_eq_false, iff_false]
    exact Nat.not_lt.mpr (Nat.le_trans hhi (n_sub_half_add hw ▸ Nat.add_le_add_left hxge _))
theorem bvsignExtend_ult_const_3 {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hc : c.toNat < 2 ^ (w - 1) ∨ 2 ^ (w + m) - 1 - 2 ^ (w - 1) ≤ c.toNat) :
    Ops.Bv.bvult c (Ops.Bv.bvsignExtend m x) ↔
      Ops.Bv.bvult ((Ops.Bv.bvextract (w - 1) 0 c).cast (Nat.sub_add_cancel hw)) x := by
  have hpowW := n_half_mul2 hw
  rw [Ops.Bv.bvult_iff, Ops.Bv.bvult_iff, BitVec.toNat_cast, bvextract_low_toNat hw]
  rcases hc with hcl | hch
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcl (hpowW ▸ Nat.le_add_right _ _))]
    rcases bvsignExtend_toNat_cases hw x with ⟨_, _, hse⟩ | ⟨_, hxge, hse⟩
    · rw [hse]
    · rw [hse]; have h1 := Nat.lt_of_lt_of_le hcl hxge
      exact ⟨fun _ => h1, fun _ => Nat.lt_of_lt_of_le h1 (Nat.le_add_left _ _)⟩
  · have hgeLo : 2 ^ (w + m) - 2 ^ w ≤ c.toNat :=
      Nat.le_trans (Nat.le_add_right _ (2 ^ (w - 1) - 1)) (by rw [n_sub_half_sub1 hw]; exact hch)
    rw [hi_mod_eq_sub (w := w) (m := m) hgeLo c.isLt]
    have hgeHalf1 : 2 ^ (w - 1) - 1 ≤ c.toNat - (2 ^ (w + m) - 2 ^ w) :=
      Nat.le_sub_of_add_le' (by rw [n_sub_half_sub1 hw]; exact hch)
    rcases bvsignExtend_toNat_cases hw x with ⟨_, hxlt, hse⟩ | ⟨_, _, hse⟩
    · rw [hse]; have hle1 := Nat.le_sub_one_of_lt hxlt
      exact ⟨fun h => absurd h (Nat.not_lt.mpr
          (Nat.le_trans hle1 (Nat.le_trans hgeHalf1 (Nat.sub_le _ _)))),
        fun h => absurd h (Nat.not_lt.mpr (Nat.le_trans hle1 hgeHalf1))⟩
    · rw [hse]; refine ⟨fun h => Nat.sub_lt_left_of_lt_add hgeLo h, fun h => ?_⟩
      have h1 := Nat.add_lt_add_left h (2 ^ (w + m) - 2 ^ w)
      rwa [Nat.add_comm (2 ^ (w + m) - 2 ^ w) (c.toNat - _), Nat.sub_add_cancel hgeLo] at h1
theorem bvsignExtend_ult_const_4 {w m : Nat} (hw : 0 < w) (x : BitVec w) (c : BitVec (w + m))
    (hlo : 2 ^ (w - 1) - 1 ≤ c.toNat) (hhi : c.toNat < 2 ^ (w + m) - 2 ^ (w - 1)) :
    Ops.Bv.bvult c (Ops.Bv.bvsignExtend m x) ↔ x.msb = true := by
  rw [Ops.Bv.bvult_iff]
  rcases bvsignExtend_toNat_cases hw x with ⟨hm, hxlt, hse⟩ | ⟨hm, hxge, hse⟩
  · rw [hm, hse]; simp only [Bool.false_eq_true, iff_false]
    exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_sub_one_of_lt hxlt) hlo)
  · rw [hm, hse]; simp only [iff_true]
    exact Nat.lt_of_lt_of_le hhi (n_sub_half_add hw ▸ Nat.add_le_add_left hxge _)

/-! ## 7. `ArithBvConv` Lemmas -/

theorem intToBv_ubvToInt_extend_dyn {w wx : Nat} (hlt : wx < w) (x : BitVec wx) :
    (⟨.bv w, Ops.Bv.intToBv w (Ops.Bv.ubvToInt x)⟩ : DynVal R U D) =
      ⟨.bv ((w - wx) + wx), Ops.Bv.bvconcat (0#(w - wx)) x⟩ := by
  apply dynVal_bv_eq_of_toNat (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
  rw [Ops.Bv.intToBv, Ops.Bv.ubvToInt, BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast]
  have hxLt := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (d_true rfl) (Nat.le_of_lt hlt))
  rw [Nat.mod_eq_of_lt hxLt, Ops.Bv.bvconcat, BitVec.toNat_append, BitVec.toNat_zero,
    Nat.zero_shiftLeft, Nat.zero_or]
theorem intToBv_ubvToInt_extract_dyn {w wx : Nat} (hw : 0 < w) (x : BitVec wx) :
    (⟨.bv w, Ops.Bv.intToBv w (Ops.Bv.ubvToInt x)⟩ : DynVal R U D) =
      ⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 x⟩ := by
  have hw1 : (w - 1) - 0 + 1 = w := by rw [Nat.sub_zero, Nat.sub_add_cancel hw]
  apply dynVal_bv_eq_of_toNat hw1.symm
  rw [Ops.Bv.intToBv, Ops.Bv.ubvToInt, BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast]
  simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [hw1]

/-! ## 8. Bitwise-over-Concat Pullup Helpers -/

private theorem bvbin_concat_pullup2_dyn {wy wz : Nat} (hwy : 0 < wy) (hwz : 0 < wz)
    (op : ∀ {w}, BitVec w → BitVec w → BitVec w) (f : Bool → Bool → Bool)
    (hop : ∀ {w} (a b : BitVec w) i, (op a b).getLsbD i = f (a.getLsbD i) (b.getLsbD i))
    (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz) :
    (⟨.bv (wy + wz), op x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
      ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
        Ops.Bv.bvconcat
          (op (Ops.Bv.bvextract (wy + wz - 1) wz x)
            (y.cast (by rw [Nat.sub_right_comm, Nat.add_sub_cancel, Nat.sub_add_cancel hwy])))
          (op (Ops.Bv.bvextract (wz - 1) 0 x)
            (z.cast (Nat.sub_add_cancel hwz).symm))⟩ := by
  have hyLen : (wy + wz - 1) - wz + 1 = wy := by
    rw [Nat.sub_right_comm, Nat.add_sub_cancel, Nat.sub_add_cancel hwy]
  have hzLen : (wz - 1) - 0 + 1 = wz := Nat.sub_add_cancel hwz
  apply dynVal_bv_eq (by rw [hyLen, hzLen])
  intro i hi
  simp only [hop, Ops.Bv.bvconcat, BitVec.getLsbD_append]
  by_cases h : i < (wz - 1) - 0 + 1
  · have h1 : i < wz := hzLen ▸ h
    simp only [h, h1, ↓reduceIte, BitVec.getLsbD_cast, bvextract_getLsbD _ h, Nat.zero_add]
  · have h1 : ¬ i < wz := hzLen ▸ h
    have hge : wz ≤ i := Nat.le_of_not_lt h1
    have h2 : i - ((wz - 1) - 0 + 1) < (wy + wz - 1) - wz + 1 := by
      rw [hzLen, hyLen]; exact Nat.sub_lt_left_of_lt_add hge (Nat.add_comm wy wz ▸ hi)
    have hidx : wz + (i - ((wz - 1) - 0 + 1)) = i := by
      rw [hzLen, Nat.add_comm, Nat.sub_add_cancel hge]
    simp only [h, h1, ↓reduceIte, BitVec.getLsbD_cast]
    rw [bvextract_getLsbD _ h2, hidx, hzLen]

theorem bvand_concat_pullup2_dyn {wy wz : Nat} (hwy : 0 < wy) (hwz : 0 < wz)
    (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz) :
    (⟨.bv (wy + wz), Ops.Bv.bvand x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
      ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
        Ops.Bv.bvconcat
          (Ops.Bv.bvand (Ops.Bv.bvextract (wy + wz - 1) wz x)
            (y.cast (by rw [Nat.sub_right_comm, Nat.add_sub_cancel, Nat.sub_add_cancel hwy])))
          (Ops.Bv.bvand (Ops.Bv.bvextract (wz - 1) 0 x)
            (z.cast (Nat.sub_add_cancel hwz).symm))⟩ :=
  bvbin_concat_pullup2_dyn hwy hwz (fun a b => Ops.Bv.bvand a b) (· && ·)
    (fun _ _ _ => BitVec.getLsbD_and) x y z

theorem bvor_concat_pullup2_dyn {wy wz : Nat} (hwy : 0 < wy) (hwz : 0 < wz)
    (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz) :
    (⟨.bv (wy + wz), Ops.Bv.bvor x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
      ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
        Ops.Bv.bvconcat
          (Ops.Bv.bvor (Ops.Bv.bvextract (wy + wz - 1) wz x)
            (y.cast (by rw [Nat.sub_right_comm, Nat.add_sub_cancel, Nat.sub_add_cancel hwy])))
          (Ops.Bv.bvor (Ops.Bv.bvextract (wz - 1) 0 x)
            (z.cast (Nat.sub_add_cancel hwz).symm))⟩ :=
  bvbin_concat_pullup2_dyn hwy hwz (fun a b => Ops.Bv.bvor a b) (· || ·)
    (fun _ _ _ => BitVec.getLsbD_or) x y z

theorem bvxor_concat_pullup2_dyn {wy wz : Nat} (hwy : 0 < wy) (hwz : 0 < wz)
    (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz) :
    (⟨.bv (wy + wz), Ops.Bv.bvxor x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
      ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
        Ops.Bv.bvconcat
          (Ops.Bv.bvxor (Ops.Bv.bvextract (wy + wz - 1) wz x)
            (y.cast (by rw [Nat.sub_right_comm, Nat.add_sub_cancel, Nat.sub_add_cancel hwy])))
          (Ops.Bv.bvxor (Ops.Bv.bvextract (wz - 1) 0 x)
            (z.cast (Nat.sub_add_cancel hwz).symm))⟩ :=
  bvbin_concat_pullup2_dyn hwy hwz (fun a b => Ops.Bv.bvxor a b) (· ^^ ·)
    (fun _ _ _ => BitVec.getLsbD_xor) x y z

end DynHelpers

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
