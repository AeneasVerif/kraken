/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519FieldPrime
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafBase

/-!
# Pure-Algebraic Ed25519 / RFC 8032 Verification Finale Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyMath`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, Init-only algebraic finale connecting `curve25519-dalek` Straus verification
directly to `Boot0Ed25519Spec.{ed25519VerifyCore, ed25519phVerifySpec, ed25519phVerifyStrictSpec,
ed25519VerifyStrictSpec}` (building on `Boot0Ed25519FieldPrime.p25519_prime`):

1. **Complete Twisted-Edwards Group Law on `ExtPoint.Valid`:**
   Bernstein-Lange completeness (`edPointAdd_valid`, `edPointDouble_valid`), `Equiv` transitivity
   and congruence, associativity (`edPointAdd_assoc`), inverses (`edPointAdd_neg_right`,
   `edPointAdd_sub_iff`), and cofactor-8 homomorphism (`edPointMul8_add`).
2. **Scalar Multiplication, `edOddMul`, & Straus/NAF Step-Invariant Algebra:**
   `edNMul`, signed `edZMul`, `edScalarmult_equiv_edNMul`, `edOddMul_equiv_edNMul`,
   `edZMul_straus_step`, and `nafHorner_eq_nafSumPrefix`.
3. **Canonical Encoding Injectivity, Round-Trip, & RFC 8032 Finale Bridge:**
   `edPointEncode_inj`, `edPointDecode_edPointEncode` (so `verify_prehashed`'s `memcmp == 0`
   automatically witnesses `∃ R, edPointDecode (sig.take 32) = some R`),
   `ed25519_straus_implies_verifyCore`, `ed25519_straus_implies_verify_prehashed`,
   `ed25519_straus_implies_verify_prehashed_strict`, and `ed25519_straus_implies_verify_strict`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Affine Curve Algebra & Complete Twisted-Edwards Group Laws -/

private local instance : NeZero p25519 := ⟨by decide⟩

abbrev Fp := Fin p25519
private def toFp (n : Nat) : Fp := ⟨n % p25519, Nat.mod_lt n p25519_pos⟩
private def fpInv (x : Fp) : Fp := toFp (feInv x.val)

private theorem toFp_eq_iff {a b : Nat} : toFp a = toFp b ↔ a % p25519 = b % p25519 :=
  ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
private theorem toFp_add (a b : Nat) : toFp (a + b) = toFp a + toFp b := Fin.ext (Nat.add_mod _ _ _)
private theorem toFp_mul (a b : Nat) : toFp (a * b) = toFp a * toFp b := Fin.ext (Nat.mul_mod _ _ _)
private theorem toFp_feAdd (a b : Nat) : toFp (feAdd a b) = toFp a + toFp b :=
  (Fin.ext (Nat.mod_mod _ _)).trans (toFp_add a b)
private theorem toFp_feSub (a b : Nat) : toFp (feSub a b) = toFp a - toFp b := by
  apply Fin.ext
  change (a + p25519 - b % p25519) % p25519 % p25519 =
    (p25519 - b % p25519 + a % p25519) % p25519
  rw [Nat.mod_mod, Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt b p25519_pos)),
      Nat.add_comm a (p25519 - b % p25519), Nat.add_mod (p25519 - b % p25519) a,
      Nat.add_mod (p25519 - b % p25519) (a % p25519), Nat.mod_mod]
private theorem toFp_feMul (a b : Nat) : toFp (feMul a b) = toFp a * toFp b :=
  (Fin.ext (Nat.mod_mod _ _)).trans (toFp_mul a b)
private theorem toFp_feSqr (a : Nat) : toFp (feSqr a) = toFp a * toFp a := toFp_feMul a a
private theorem toFp_ed2D : toFp ed2D = (2 : Fp) * toFp edD := by
  apply Fin.ext; change (2 * edD) % p25519 % p25519 = (2 % p25519 * (edD % p25519)) % p25519
  rw [Nat.mod_mod, ← Nat.mul_mod]
private theorem toFp_zero : toFp 0 = (0 : Fp) := Fin.ext rfl
private theorem toFp_one : toFp 1 = (1 : Fp) := Fin.ext (by decide)

/-! ### Private `Fp` Commutative Ring Micro-Kit & Zero-Inductive Polynomial Normalizer -/

private theorem fp_add_comm (a b : Fp) : a + b = b + a :=
  Fin.ext (by simp only [Fin.val_add, Nat.add_comm])
private theorem fp_add_assoc (a b c : Fp) : a + b + c = a + (b + c) :=
  Fin.ext (by simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
private theorem fp_add_left_comm (a b c : Fp) : a + (b + c) = b + (a + c) := by
  rw [← fp_add_assoc, fp_add_comm a b, fp_add_assoc]
private theorem fp_add_lca (a b c : Fp) : b + (a + c) = a + b + c := by
  rw [fp_add_left_comm, fp_add_assoc]
private theorem fp_mul_left_comm (a b c : Fp) : a * (b * c) = b * (a * c) := by
  rw [← Fin.mul_assoc, Fin.mul_comm a b, Fin.mul_assoc]
private theorem fp_mul_right_comm (a b c : Fp) : a * b * c = a * c * b := by
  rw [Fin.mul_assoc, Fin.mul_comm b c, ← Fin.mul_assoc]
private theorem fp_mul_ac4 (a b c d : Fp) : a * b * (c * d) = a * c * (b * d) := by
  rw [Fin.mul_assoc, fp_mul_left_comm b c d, ← Fin.mul_assoc]
private theorem fp_mul_add (a b c : Fp) : a * (b + c) = a * b + a * c :=
  Fin.ext (by
    simp only [Fin.val_mul, Fin.val_add]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod])
private theorem fp_add_mul (a b c : Fp) : (a + b) * c = a * c + b * c := by
  rw [Fin.mul_comm, fp_mul_add, Fin.mul_comm c a, Fin.mul_comm c b]
private theorem fp_neg_zero : -(0 : Fp) = 0 :=
  Fin.ext (by simp only [Fin.val_neg, ↓reduceIte]; rfl)
private theorem fp_add_neg_cancel (a : Fp) : a + -a = 0 := by
  apply Fin.ext; rw [Fin.val_add, Fin.val_neg]
  by_cases h : a = 0
  · subst h; simp
  · simp only [h, ↓reduceIte, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]; rfl
private theorem fp_neg_add_cancel (a : Fp) : -a + a = 0 := by
  rw [fp_add_comm, fp_add_neg_cancel]
private theorem fp_sub_self (a : Fp) : a - a = 0 := by
  rw [Fin.sub_eq_add_neg, fp_add_neg_cancel]
private theorem fp_zero_sub (a : Fp) : 0 - a = -a := by
  rw [Fin.sub_eq_add_neg, Fin.zero_add]
private theorem fp_sub_zero (a : Fp) : a - 0 = a := by
  rw [Fin.sub_eq_add_neg, fp_neg_zero, Fin.add_zero]
private theorem fp_eq_of_sub_eq_zero {a b : Fp} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rw [Fin.sub_eq_add_neg, fp_add_assoc, fp_neg_add_cancel, Fin.add_zero, Fin.zero_add] at h1
  exact h1
private theorem fp_neg_unique {a b : Fp} (h : a + b = 0) : -a = b := by
  have h1 := congrArg (-a + ·) h
  rw [← fp_add_assoc, fp_neg_add_cancel, Fin.zero_add, Fin.add_zero] at h1
  exact h1.symm
private theorem fp_neg_neg (a : Fp) : -(-a) = a := fp_neg_unique (fp_neg_add_cancel a)
private theorem fp_neg_add (a b : Fp) : -(a + b) = -a + -b := by
  apply fp_neg_unique
  rw [fp_add_assoc, ← fp_add_assoc b (-a), fp_add_comm b (-a), fp_add_assoc (-a),
      fp_add_neg_cancel, Fin.add_zero, fp_add_neg_cancel]
private theorem fp_neg_mul (a b : Fp) : (-a) * b = -(a * b) := by
  symm; apply fp_neg_unique; rw [← fp_add_mul, fp_add_neg_cancel, Fin.zero_mul]
private theorem fp_mul_neg (a b : Fp) : a * (-b) = -(a * b) := by
  rw [Fin.mul_comm, fp_neg_mul, Fin.mul_comm]
private theorem fp_mul_sub (a b c : Fp) : a * (b - c) = a * b - a * c := by
  rw [Fin.sub_eq_add_neg, fp_mul_add, fp_mul_neg, ← Fin.sub_eq_add_neg]
private theorem fp_sub_mul (a b c : Fp) : (a - b) * c = a * c - b * c := by
  rw [Fin.sub_eq_add_neg, fp_add_mul, fp_neg_mul, ← Fin.sub_eq_add_neg]
private theorem fp_add_sub_cancel_right (a b : Fp) : a + b - b = a := by
  rw [Fin.sub_eq_add_neg, fp_add_assoc, fp_add_neg_cancel, Fin.add_zero]
private theorem fp_add_sub_cancel_left (a b : Fp) : a + b - a = b := by
  rw [fp_add_comm, fp_add_sub_cancel_right]
private theorem fp_eq_sub_of_add_eq {a b c : Fp} (h : a + b = c) : a = c - b := by
  rw [← h, fp_add_sub_cancel_right]
private theorem fp_diff_sq (a b : Fp) : (a - b) * (a + b) = a * a - b * b := by
  rw [fp_sub_mul, fp_mul_add, fp_mul_add, Fin.mul_comm b a, Fin.sub_eq_add_neg, fp_neg_add,
      fp_add_assoc, ← fp_add_assoc (a * b), fp_add_neg_cancel, Fin.zero_add, ← Fin.sub_eq_add_neg]
private theorem fp_sub_add_swap (a b c d : Fp) : (a + b) - (c + d) = (a - d) - (c - b) := by
  simp only [Fin.sub_eq_add_neg, fp_neg_add, fp_neg_neg]
  rw [fp_add_assoc a b, fp_add_left_comm b (-c) (-d), fp_add_assoc a (-d),
      fp_add_left_comm (-d) (-c) b, fp_add_comm b (-d)]

private theorem toFp_feNeg (a : Nat) : toFp (feNeg a) = -toFp a := by
  unfold feNeg; rw [toFp_feSub, toFp_zero, fp_zero_sub]

private noncomputable def fpOfInt : Int → Fp
  | Int.ofNat n => Fin.ofNat p25519 n
  | Int.negSucc n => -(Fin.ofNat p25519 (n + 1))

private theorem fpOfInt_zero : fpOfInt 0 = 0 := rfl
private theorem fpOfInt_one : fpOfInt 1 = 1 := rfl
private theorem fpOfInt_neg (a : Int) : fpOfInt (-a) = -fpOfInt a := by
  cases a with
  | ofNat n => cases n with | zero => exact fp_neg_zero.symm | succ _ => rfl
  | negSucc _ => exact (fp_neg_neg _).symm

private theorem fpOfInt_sub_nat (m n : Nat) :
    fpOfInt ((m : Int) - (n : Int)) = toFp m - toFp n := by
  by_cases h : n ≤ m
  · rw [(Int.ofNat_sub h).symm]; change toFp (m - n) = toFp m - toFp n
    exact fp_eq_sub_of_add_eq (by rw [← toFp_add, Nat.sub_add_cancel h])
  · have hlt : m < n := Nat.lt_of_not_ge h
    cases hk : n - m with
    | zero => exact absurd hk (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt))
    | succ k =>
      have hmn : m + (k + 1) = n := by rw [← hk, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have hEq : (m : Int) - (n : Int) = Int.negSucc k := by
        rw [← hmn, Int.natCast_add, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc,
            Int.add_right_neg, Int.zero_add]; rfl
      rw [hEq]; change -toFp (k + 1) = toFp m - toFp n
      exact fp_eq_sub_of_add_eq (by
        rw [← hmn, toFp_add m (k + 1), fp_add_comm (toFp m), ← fp_add_assoc, fp_neg_add_cancel,
            Fin.zero_add])

private theorem fpOfInt_add (a b : Int) : fpOfInt (a + b) = fpOfInt a + fpOfInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact toFp_add m n
    | negSucc n =>
      have hEq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.sub_eq_add_neg]; rfl
      rw [hEq, fpOfInt_sub_nat, Fin.sub_eq_add_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hEq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.add_comm, Int.ofNat_eq_natCast, Int.negSucc_eq, Int.sub_eq_add_neg]; rfl
      rw [hEq, fpOfInt_sub_nat, Fin.sub_eq_add_neg, fp_add_comm]; rfl
    | negSucc n =>
      change -toFp (m + n + 1 + 1) = -toFp (m + 1) + -toFp (n + 1)
      have hNat : m + n + 1 + 1 = (m + 1) + (n + 1) := by
        rw [Nat.add_assoc m n 1, Nat.add_comm n 1, ← Nat.add_assoc m 1 n, Nat.add_assoc,
            Nat.add_comm 1 n]
      rw [hNat, toFp_add, fp_neg_add]

private theorem fpOfInt_mul (a b : Int) : fpOfInt (a * b) = fpOfInt a * fpOfInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact toFp_mul m n
    | negSucc n =>
      change fpOfInt ((m : Int) * -((n + 1 : Nat) : Int)) = toFp m * -toFp (n + 1)
      rw [Int.mul_neg, fpOfInt_neg, fp_mul_neg]; exact congrArg (-·) (toFp_mul m (n + 1))
  | negSucc m =>
    cases b with
    | ofNat n =>
      change fpOfInt (-((m + 1 : Nat) : Int) * (n : Int)) = -toFp (m + 1) * toFp n
      rw [Int.neg_mul, fpOfInt_neg, fp_neg_mul]; exact congrArg (-·) (toFp_mul (m + 1) n)
    | negSucc n =>
      change fpOfInt (-((m + 1 : Nat) : Int) * -((n + 1 : Nat) : Int)) =
        -toFp (m + 1) * -toFp (n + 1)
      rw [Int.neg_mul_neg, fp_neg_mul, fp_mul_neg, fp_neg_neg]; exact toFp_mul (m + 1) (n + 1)

private abbrev FpPoly := List (Int × List Nat)

private noncomputable def monEval (env : Nat → Fp) : List Nat → Fp
  | [] => 1
  | x :: xs => env x * monEval env xs

private noncomputable def monInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: monInsert x ys

private theorem monEval_monInsert (env : Nat → Fp) (x : Nat) (ys : List Nat) :
    monEval env (monInsert x ys) = env x * monEval env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold monInsert; split
    · rfl
    · simp only [monEval, ih]; exact fp_mul_left_comm _ _ _

private noncomputable def monMul : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => monInsert x (monMul xs ys)

private theorem monEval_monMul (env : Nat → Fp) (a b : List Nat) :
    monEval env (monMul a b) = monEval env a * monEval env b := by
  induction a with
  | nil => simp only [monMul, monEval, Fin.one_mul]
  | cons x xs ih => simp only [monMul, monEval_monInsert, ih, monEval, Fin.mul_assoc]

private noncomputable def monCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => if x < y then .lt else if y < x then .gt else monCmp xs ys

private theorem monCmp_eq (a b : List Nat) (h : monCmp a b = .eq) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      unfold monCmp at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i h1 h2
          rw [Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1), ih ys h]

private noncomputable def polyEval (env : Nat → Fp) : FpPoly → Fp
  | [] => 0
  | (c, m) :: ps => fpOfInt c * monEval env m + polyEval env ps

private noncomputable def polyInsert (c : Int) (m : List Nat) : FpPoly → FpPoly
  | [] => if c == 0 then [] else [(c, m)]
  | (c', m') :: ps =>
    if c == 0 then (c', m') :: ps
    else match monCmp m m' with
      | .lt => (c, m) :: (c', m') :: ps
      | .eq => let s := c + c'; if s == 0 then ps else (s, m') :: ps
      | .gt => (c', m') :: polyInsert c m ps

private theorem polyEval_insert (env : Nat → Fp) (c : Int) (m : List Nat) (p : FpPoly) :
    polyEval env (polyInsert c m p) = fpOfInt c * monEval env m + polyEval env p := by
  induction p with
  | nil =>
    unfold polyInsert
    by_cases hc : c = 0
    · subst hc; simp only [beq_self_eq_true, ↓reduceIte, polyEval, fpOfInt_zero, Fin.zero_mul,
        Fin.add_zero]
    · simp only [beq_iff_eq, hc, ↓reduceIte, polyEval]
  | cons hd ps ih =>
    rcases hd with ⟨c', m'⟩; unfold polyInsert
    by_cases hc : c = 0
    · subst hc; simp only [beq_self_eq_true, ↓reduceIte, fpOfInt_zero, Fin.zero_mul, Fin.zero_add]
    · simp only [beq_iff_eq, hc, ↓reduceIte]
      cases hcmp : monCmp m m' with
      | lt => rfl
      | eq =>
        have hm := monCmp_eq m m' hcmp; subst hm; dsimp only
        by_cases hs : c + c' = 0
        · simp only [hs, ↓reduceIte]
          rw [polyEval, ← fp_add_assoc, ← fp_add_mul, ← fpOfInt_add, hs, fpOfInt_zero,
              Fin.zero_mul, Fin.zero_add]
        · simp only [hs, ↓reduceIte, polyEval, fpOfInt_add, fp_add_mul, fp_add_assoc]
      | gt => simp only [polyEval, ih]; exact fp_add_left_comm _ _ _

private noncomputable def polyAdd (p q : FpPoly) : FpPoly :=
  p.foldl (fun acc t => polyInsert t.1 t.2 acc) q

private theorem polyEval_add (env : Nat → Fp) (p q : FpPoly) :
    polyEval env (polyAdd p q) = polyEval env p + polyEval env q := by
  unfold polyAdd
  induction p generalizing q with
  | nil => simp only [List.foldl, polyEval, Fin.zero_add]
  | cons hd ps ih =>
    rcases hd with ⟨c, m⟩
    simp only [List.foldl, ih, polyEval_insert, polyEval]
    exact fp_add_lca _ _ _

private noncomputable def polyNeg (p : FpPoly) : FpPoly := p.map fun t => (-t.1, t.2)

private theorem polyEval_neg (env : Nat → Fp) (p : FpPoly) :
    polyEval env (polyNeg p) = -polyEval env p := by
  unfold polyNeg
  induction p with
  | nil => simp only [List.map, polyEval, fp_neg_zero]
  | cons hd ps ih =>
    rcases hd with ⟨c, m⟩
    simp only [List.map, polyEval, ih, fpOfInt_neg, fp_neg_mul, fp_neg_add]

private noncomputable def polySub (p q : FpPoly) : FpPoly := polyAdd p (polyNeg q)

private theorem polyEval_sub (env : Nat → Fp) (p q : FpPoly) :
    polyEval env (polySub p q) = polyEval env p - polyEval env q := by
  rw [polySub, polyEval_add, polyEval_neg, Fin.sub_eq_add_neg]

private noncomputable def polyMulTerm (c : Int) (m : List Nat) (q acc : FpPoly) : FpPoly :=
  q.foldl (fun a t => polyInsert (c * t.1) (monMul m t.2) a) acc

private theorem polyEval_mulTerm (env : Nat → Fp) (c : Int) (m : List Nat) (q acc : FpPoly) :
    polyEval env (polyMulTerm c m q acc) = fpOfInt c * monEval env m * polyEval env q +
      polyEval env acc := by
  unfold polyMulTerm
  induction q generalizing acc with
  | nil => simp only [List.foldl, polyEval, Fin.mul_zero, Fin.zero_add]
  | cons hd qs ih =>
    rcases hd with ⟨c', m'⟩
    simp only [List.foldl, ih, polyEval_insert, polyEval, fpOfInt_mul, monEval_monMul, fp_mul_add]
    rw [fp_mul_ac4 (fpOfInt c) (fpOfInt c') (monEval env m) (monEval env m')]
    exact fp_add_lca _ _ _

private noncomputable def polyMul (p q : FpPoly) : FpPoly :=
  p.foldl (fun acc t => polyMulTerm t.1 t.2 q acc) []

private theorem polyEval_mul (env : Nat → Fp) (p q : FpPoly) :
    polyEval env (polyMul p q) = polyEval env p * polyEval env q := by
  have hAux : ∀ acc, polyEval env (p.foldl (fun a t => polyMulTerm t.1 t.2 q a) acc) =
      polyEval env p * polyEval env q + polyEval env acc := by
    induction p with
    | nil => intro acc; simp only [List.foldl, polyEval, Fin.zero_mul, Fin.zero_add]
    | cons hd ps ih =>
      intro acc; rcases hd with ⟨c, m⟩
      simp only [List.foldl, ih, polyEval_mulTerm, polyEval, fp_add_mul]
      exact fp_add_lca _ _ _
  rw [polyMul, hAux, polyEval, Fin.add_zero]

private noncomputable def monSplit : List Nat → List Nat → Option (List Nat)
  | m, [] => some m
  | [], _ :: _ => none
  | x :: xs, y :: ys =>
    if x == y then monSplit xs ys
    else if x < y then (monSplit xs (y :: ys)).map (x :: ·)
    else none

private theorem monEval_monSplit (env : Nat → Fp) (m sub rem : List Nat)
    (h : monSplit m sub = some rem) : monEval env m = monEval env sub * monEval env rem := by
  induction m generalizing sub rem with
  | nil =>
    cases sub with
    | nil => unfold monSplit at h; cases h; simp only [monEval, Fin.one_mul]
    | cons _ _ => unfold monSplit at h; cases h
  | cons x xs ih =>
    cases sub with
    | nil => unfold monSplit at h; cases h; simp only [monEval, Fin.one_mul]
    | cons y ys =>
      unfold monSplit at h
      split at h
      · rename_i hxy; rw [beq_iff_eq] at hxy; subst hxy
        simp only [monEval, ih ys rem h, Fin.mul_assoc]
      · split at h
        · cases hsub : monSplit xs (y :: ys) with
          | none => rw [hsub] at h; cases h
          | some r =>
            rw [hsub] at h; cases h
            simp only [monEval, ih (y :: ys) r hsub]
            exact fp_mul_left_comm _ _ _
        · cases h

private noncomputable def polyApplyRules :
    List (List Nat × FpPoly) → Int → List Nat → FpPoly → FpPoly
  | [], c, m, acc => polyInsert c m acc
  | (lhs, rhs) :: rs, c, m, acc =>
    match monSplit m lhs with
    | some rem => polyMulTerm c rem rhs acc
    | none => polyApplyRules rs c m acc

private theorem polyEval_applyRules (env : Nat → Fp) (rules : List (List Nat × FpPoly))
    (hR : ∀ r ∈ rules, monEval env r.1 = polyEval env r.2) (c : Int) (m : List Nat) (acc : FpPoly) :
    polyEval env (polyApplyRules rules c m acc) = fpOfInt c * monEval env m + polyEval env acc := by
  induction rules with
  | nil => exact polyEval_insert env c m acc
  | cons hd rs ih =>
    rcases hd with ⟨lhs, rhs⟩; unfold polyApplyRules
    cases hs : monSplit m lhs with
    | none => exact ih (fun r hr => hR r (List.mem_cons_of_mem _ hr))
    | some rem =>
      rw [polyEval_mulTerm, ← hR (lhs, rhs) (List.mem_cons_self ..),
          monEval_monSplit env m lhs rem hs, Fin.mul_assoc, Fin.mul_comm (monEval env rem)]

private noncomputable def polyReduceN (rules : List (List Nat × FpPoly)) :
    Nat → FpPoly → FpPoly
  | 0, p => p
  | n + 1, p => polyReduceN rules n (p.foldl (fun acc t => polyApplyRules rules t.1 t.2 acc) [])

private theorem polyEval_reduceN (env : Nat → Fp) (rules : List (List Nat × FpPoly))
    (hR : ∀ r ∈ rules, monEval env r.1 = polyEval env r.2) (n : Nat) (p : FpPoly) :
    polyEval env (polyReduceN rules n p) = polyEval env p := by
  have hOnce : ∀ (q acc : FpPoly),
      polyEval env (q.foldl (fun a t => polyApplyRules rules t.1 t.2 a) acc) =
        polyEval env q + polyEval env acc := by
    intro q; induction q with
    | nil => intro acc; simp only [List.foldl, polyEval, Fin.zero_add]
    | cons hd qs ih =>
      intro acc; rcases hd with ⟨c, m⟩
      simp only [List.foldl, ih, polyEval_applyRules env rules hR, polyEval]
      exact fp_add_lca _ _ _
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [polyReduceN, ih, hOnce, polyEval, Fin.add_zero]

private noncomputable def polyMulMod (rules : List (List Nat × FpPoly)) (fuel : Nat)
    (a b : FpPoly) : FpPoly :=
  polyReduceN rules fuel (polyMul a b)

private theorem polyEval_mulMod (env : Nat → Fp) (rules : List (List Nat × FpPoly))
    (hR : ∀ r ∈ rules, monEval env r.1 = polyEval env r.2) (fuel : Nat) (a b : FpPoly) :
    polyEval env (polyMulMod rules fuel a b) = polyEval env a * polyEval env b := by
  rw [polyMulMod, polyEval_reduceN env rules hR, polyEval_mul]

private theorem polyEval_eq_zero_of_isEmpty (env : Nat → Fp) (p : FpPoly)
    (h : p.isEmpty = true) : polyEval env p = 0 := by
  cases p with | nil => rfl | cons _ _ => cases h

private noncomputable def fpEnv : List Fp → Nat → Fp
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => fpEnv xs n

private theorem fp_mul_zero_iff {a b : Fp} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  have h := feMul_eq_zero_iff (a := a.val) (b := b.val)
  constructor
  · intro hab
    rcases h.mp (congrArg Fin.val hab) with ha | hb
    · left; exact Fin.ext (by rw [Nat.mod_eq_of_lt a.isLt] at ha; exact ha)
    · right; exact Fin.ext (by rw [Nat.mod_eq_of_lt b.isLt] at hb; exact hb)
  · rintro (rfl | rfl)
    · exact Fin.zero_mul _
    · exact Fin.mul_zero _

private theorem fp_mul_cancel_left {a b c : Fp} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by rw [fp_mul_sub, h, fp_sub_self]
  rcases fp_mul_zero_iff.mp hsub with h1 | h2
  · exact absurd h1 ha
  · exact fp_eq_of_sub_eq_zero h2

private theorem fp_edD_nonsquare (s : Fp) : s * s ≠ toFp edD := fun h => by
  apply edD_nonsquare s.val
  have hv := congrArg Fin.val h
  change (s.val * s.val) % p25519 = edD % p25519 at hv
  rwa [Nat.mod_eq_of_lt (by decide : edD < p25519)] at hv

private theorem fp_sqrtM1_sq : toFp edSqrtM1 * toFp edSqrtM1 = -(1 : Fp) := by
  have h0 : toFp edSqrtM1 * toFp edSqrtM1 + 1 = 0 := Fin.ext (by
    change ((edSqrtM1 % p25519 * (edSqrtM1 % p25519)) % p25519 + 1 % p25519) % p25519 = 0
    rw [← Nat.mul_mod, ← Nat.add_mod]; exact edSqrtM1_sq)
  exact (fp_neg_unique (fp_add_comm _ _ ▸ h0)).symm

private theorem fp_inv_mul {z : Fp} (hz : z ≠ 0) : z * fpInv z = 1 := by
  apply Fin.ext
  have hzM : z.val % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt z.isLt]; exact fun h => hz (Fin.ext h)
  change (z.val * (feInv z.val % p25519)) % p25519 = 1 % p25519
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, feMul_feInv hzM]; decide

private theorem fp_div_sq_ne_edD {u v : Fp} (hv : v ≠ 0) :
    toFp edD * (v * v) ≠ u * u := fun hEq => by
  have hInv := fp_inv_mul hv
  exact fp_edD_nonsquare (u * fpInv v) (by
    rw [fp_mul_ac4 u (fpInv v) u (fpInv v), ← hEq, Fin.mul_assoc (toFp edD),
        fp_mul_ac4 v v (fpInv v) (fpInv v), hInv, Fin.mul_one, Fin.mul_one])

private theorem fp_div_neg_sq_ne_edD {u v : Fp} (hv : v ≠ 0) :
    toFp edD * (v * v) ≠ -(u * u) := fun hEq => by
  exact fp_div_sq_ne_edD (u := u * toFp edSqrtM1) hv (by
    rw [fp_mul_ac4 u (toFp edSqrtM1) u (toFp edSqrtM1), fp_sqrtM1_sq, fp_mul_neg, Fin.mul_one]
    exact hEq)

private def OnAff (p : Fp × Fp) : Prop :=
  p.2 * p.2 = p.1 * p.1 + 1 + toFp edD * ((p.1 * p.2) * (p.1 * p.2))

def aff (P : ExtPoint) : Fp × Fp :=
  (toFp P.X * toFp (feInv P.Z), toFp P.Y * toFp (feInv P.Z))

def affAdd (p q : Fp × Fp) : Fp × Fp :=
  let t := toFp edD * (p.1 * p.2 * q.1 * q.2)
  ((p.1 * q.2 + p.2 * q.1) * fpInv (1 + t), (p.2 * q.2 + p.1 * q.1) * fpInv (1 - t))

private def affNeg (p : Fp × Fp) : Fp × Fp := (-p.1, p.2)
private def affZero : Fp × Fp := (0, 1)

private theorem toFp_onCurve {P : ExtPoint} (h : P.OnCurve) :
    toFp P.Y * toFp P.Y = toFp P.X * toFp P.X + toFp P.Z * toFp P.Z +
      toFp edD * (toFp P.T * toFp P.T) ∧
    toFp P.X * toFp P.Y = toFp P.Z * toFp P.T := by
  rcases h with ⟨_, _, _, _, hc, ht⟩
  exact ⟨by rw [← toFp_mul, ← toFp_mul, ← toFp_mul, ← toFp_mul, ← toFp_mul,
                ← toFp_add, ← toFp_add]; exact toFp_eq_iff.mpr hc,
         by rw [← toFp_mul, ← toFp_mul]; exact toFp_eq_iff.mpr ht⟩

private theorem toFp_Z_ne_zero {P : ExtPoint} (h : P.Valid) : toFp P.Z ≠ 0 := fun h0 => by
  have hv := congrArg Fin.val h0; change P.Z % p25519 = 0 at hv
  rw [Nat.mod_eq_of_lt h.1.2.2.1] at hv; exact h.2 hv

private theorem aff_onCurve {P : ExtPoint} (h : P.Valid) :
    OnAff (aff P) ∧ toFp P.T * toFp (feInv P.Z) = (aff P).1 * (aff P).2 ∧
    toFp P.Z * toFp (feInv P.Z) = 1 := by
  have hZ0 := toFp_Z_ne_zero h
  have hZi : toFp P.Z * toFp (feInv P.Z) = 1 := by
    have h1 := fp_inv_mul hZ0
    unfold fpInv at h1; rw [show (toFp P.Z).val = P.Z from Nat.mod_eq_of_lt h.1.2.2.1] at h1
    exact h1
  obtain ⟨hc, ht⟩ := toFp_onCurve h.1
  have hT : toFp P.T * toFp (feInv P.Z) = (aff P).1 * (aff P).2 := by
    apply fp_mul_cancel_left hZ0; unfold aff; dsimp only
    rw [← Fin.mul_assoc, ← ht, fp_mul_ac4 (toFp P.X) (toFp (feInv P.Z)),
        fp_mul_left_comm (toFp P.Z), ← Fin.mul_assoc (toFp P.Z), hZi, Fin.one_mul]
  refine ⟨?_, hT, hZi⟩
  unfold OnAff aff; dsimp only at hT ⊢
  have hM := congrArg (· * (toFp (feInv P.Z) * toFp (feInv P.Z))) hc
  simp only [fp_add_mul] at hM
  rw [fp_mul_ac4 (toFp P.Y), fp_mul_ac4 (toFp P.X), fp_mul_ac4 (toFp P.Z),
      Fin.mul_assoc (toFp edD), fp_mul_ac4 (toFp P.T), hZi, Fin.mul_one, hT] at hM
  exact hM

private theorem edwards_complete_ring (d x1 y1 x2 y2 : Fp)
    (c1 : y1 * y1 = x1 * x1 + 1 + d * ((x1 * y1) * (x1 * y1)))
    (c2 : y2 * y2 = x2 * x2 + 1 + d * ((x2 * y2) * (x2 * y2))) :
    (d * (x1 * y1 * x2 * y2) = 1 → (x2 * y1 - x1 * y2) * (y1 * y2 + x1 * x2) = 0) ∧
    (d * (x1 * y1 * x2 * y2) = -1 → (x1 * x2 - y1 * y2) * (x2 * y1 + x1 * y2) = 0) := by
  have h1 : y1 * y1 - x1 * x1 = 1 + d * ((x1 * y1) * (x1 * y1)) := by
    rw [c1, fp_add_assoc, fp_add_sub_cancel_left]
  have h2 : y2 * y2 - x2 * x2 = 1 + d * ((x2 * y2) * (x2 * y2)) := by
    rw [c2, fp_add_assoc, fp_add_sub_cancel_left]
  have hM1 : x2 * y2 * (d * ((x1 * y1) * (x1 * y1))) = x1 * y1 * (d * (x1 * y1 * x2 * y2)) := by
    rw [fp_mul_left_comm (x2 * y2) d, Fin.mul_comm (x2 * y2), Fin.mul_assoc (x1 * y1),
        fp_mul_left_comm d (x1 * y1), ← Fin.mul_assoc (x1 * y1) x2 y2]
  have hM2 : x1 * y1 * (d * ((x2 * y2) * (x2 * y2))) = x2 * y2 * (d * (x1 * y1 * x2 * y2)) := by
    rw [fp_mul_left_comm (x1 * y1) d, ← Fin.mul_assoc (x1 * y1),
        Fin.mul_comm ((x1 * y1) * (x2 * y2)), fp_mul_left_comm d (x2 * y2),
        ← Fin.mul_assoc (x1 * y1) x2 y2]
  have t1 : x2 * y1 * (y1 * y2) = x2 * y2 * (y1 * y1) := by
    rw [Fin.mul_comm y1 y2, fp_mul_ac4]
  have t2 : x2 * y1 * (x1 * x2) = x1 * y1 * (x2 * x2) := by
    rw [Fin.mul_comm x1 x2, fp_mul_ac4, Fin.mul_comm y1 x1, Fin.mul_comm (x2 * x2)]
  have t3 : x1 * y2 * (y1 * y2) = x1 * y1 * (y2 * y2) := by rw [fp_mul_ac4]
  have t4 : x1 * y2 * (x1 * x2) = x2 * y2 * (x1 * x1) := by
    rw [fp_mul_ac4, Fin.mul_comm y2 x2, Fin.mul_comm (x1 * x1)]
  constructor
  · intro h
    rw [fp_sub_mul, fp_mul_add, fp_mul_add, t1, t2, t3, t4,
        fp_sub_add_swap, ← fp_mul_sub, ← fp_mul_sub, h1, h2,
        fp_mul_add, fp_mul_add, Fin.mul_one, Fin.mul_one, hM1, hM2, h,
        Fin.mul_one, Fin.mul_one, fp_add_comm (x2 * y2), fp_sub_self]
  · intro h
    have s1 : x1 * x2 * (x2 * y1) = x1 * y1 * (x2 * x2) := by
      rw [Fin.mul_comm x2 y1, fp_mul_ac4]
    have s2 : x1 * x2 * (x1 * y2) = x2 * y2 * (x1 * x1) := by
      rw [fp_mul_ac4, Fin.mul_comm (x1 * x1)]
    have s3 : y1 * y2 * (x2 * y1) = x2 * y2 * (y1 * y1) := by
      rw [Fin.mul_comm y1 y2, fp_mul_ac4, Fin.mul_comm y2 x2]
    have s4 : y1 * y2 * (x1 * y2) = x1 * y1 * (y2 * y2) := by
      rw [fp_mul_ac4, Fin.mul_comm y1 x1]
    have hId : (x1 * x2 - y1 * y2) * (x2 * y1 + x1 * y2) =
        -(x1 * y1 * (y2 * y2 - x2 * x2) + x2 * y2 * (y1 * y1 - x1 * x1)) := by
      rw [fp_sub_mul, fp_mul_add, fp_mul_add, s1, s2, s3, s4,
          fp_mul_sub, fp_mul_sub, Fin.sub_eq_add_neg, Fin.sub_eq_add_neg, Fin.sub_eq_add_neg,
          fp_neg_add, fp_neg_add, fp_neg_add, fp_neg_add, fp_neg_neg, fp_neg_neg]
      have h4 : ∀ a b c d : Fp, a + b + (-c + -d) = -d + a + (-c + b) := fun a b c d => by
        rw [fp_add_comm (-c) (-d), fp_add_assoc a b, fp_add_left_comm b (-d),
            ← fp_add_assoc a (-d), fp_add_comm a (-d), fp_add_comm b (-c)]
      exact h4 _ _ _ _
    rw [hId, h1, h2, fp_mul_add, fp_mul_add, Fin.mul_one, Fin.mul_one, hM2, hM1, h,
        fp_mul_neg, fp_mul_neg, Fin.mul_one, Fin.mul_one,
        fp_add_assoc (x1 * y1), fp_add_left_comm (-(x2 * y2)),
        ← fp_add_assoc (x2 * y2), fp_add_neg_cancel, Fin.zero_add, fp_add_neg_cancel, fp_neg_zero]

private theorem aff_denom_ne_zero {p q : Fp × Fp} (hp : OnAff p) (hq : OnAff q) :
    (1 + toFp edD * (p.1 * p.2 * q.1 * q.2) ≠ 0) ∧
    (1 - toFp edD * (p.1 * p.2 * q.1 * q.2) ≠ 0) := by
  obtain ⟨hPos, hNeg⟩ := edwards_complete_ring (toFp edD) p.1 p.2 q.1 q.2 hp hq
  have hCases : ∀ eps : Fp, (eps = 1 ∨ eps = -1) → toFp edD * (p.1 * p.2 * q.1 * q.2) ≠ eps := by
    intro eps heps hEq
    have hNe0 : p.1 * p.2 * q.1 * q.2 ≠ 0 := fun h0 => by
      rw [h0] at hEq; rcases heps with rfl | rfl <;> exact absurd hEq (by decide)
    have hx1 : p.1 ≠ 0 := fun h0 => hNe0 (by rw [h0, Fin.zero_mul, Fin.zero_mul, Fin.zero_mul])
    have hx2 : q.1 ≠ 0 := fun h0 => hNe0 (by rw [h0, Fin.mul_zero, Fin.zero_mul])
    have hy2 : q.2 ≠ 0 := fun h0 => hNe0 (by rw [h0, Fin.mul_zero])
    have hx1y2 : p.1 * q.2 ≠ 0 := fun h0 => by
      rcases fp_mul_zero_iff.mp h0 with h | h
      · exact hx1 h
      · exact hy2 h
    have hx1x2 : p.1 * q.1 ≠ 0 := fun h0 => by
      rcases fp_mul_zero_iff.mp h0 with h | h
      · exact hx1 h
      · exact hx2 h
    have hSwap1 : p.1 * p.2 * q.1 * q.2 = (p.1 * q.2) * (q.1 * p.2) := by
      rw [Fin.mul_assoc (p.1 * p.2), Fin.mul_comm q.1 q.2, fp_mul_ac4, Fin.mul_comm p.2 q.1]
    have hSwap2 : p.1 * p.2 * q.1 * q.2 = (p.1 * q.1) * (p.2 * q.2) := by
      rw [Fin.mul_assoc (p.1 * p.2), fp_mul_ac4]
    rcases heps with rfl | rfl
    · rcases fp_mul_zero_iff.mp (hPos hEq) with hA | hB
      · exact fp_div_sq_ne_edD (u := 1) hx1y2 (by
          rw [hSwap1, fp_eq_of_sub_eq_zero hA] at hEq; exact hEq.trans (Fin.mul_one 1).symm)
      · exact fp_div_neg_sq_ne_edD (u := 1) hx1x2 (by
          have hB' : p.2 * q.2 = -(p.1 * q.1) := (fp_neg_unique (fp_add_comm _ _ ▸ hB)).symm
          rw [hSwap2, hB', fp_mul_neg, fp_mul_neg] at hEq
          have hNeg' := congrArg (-·) hEq; rw [fp_neg_neg] at hNeg'
          exact hNeg'.trans (congrArg (-·) (Fin.mul_one 1).symm))
    · rcases fp_mul_zero_iff.mp (hNeg hEq) with hA | hB
      · exact fp_div_neg_sq_ne_edD (u := 1) hx1x2 (by
          rw [hSwap2, ← fp_eq_of_sub_eq_zero hA] at hEq
          exact hEq.trans (congrArg (-·) (Fin.mul_one 1).symm))
      · exact fp_div_sq_ne_edD (u := 1) hx1y2 (by
          have hB' : q.1 * p.2 = -(p.1 * q.2) := (fp_neg_unique (fp_add_comm _ _ ▸ hB)).symm
          rw [hSwap1, hB', fp_mul_neg, fp_mul_neg] at hEq
          have hNeg' := congrArg (-·) hEq; rw [fp_neg_neg, fp_neg_neg] at hNeg'
          exact hNeg'.trans (Fin.mul_one 1).symm)
  exact ⟨fun h => hCases (-1) (Or.inr rfl) (fp_neg_unique h).symm,
         fun h => hCases 1 (Or.inl rfl) (fp_eq_of_sub_eq_zero h).symm⟩

/-- **Bernstein-Lange Completeness:** For any two `Valid` points on Curve25519, unified extended
addition `edPointAdd P Q` never hits a zero denominator (`(edPointAdd P Q).Valid`). -/
theorem edPointAdd_valid {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointAdd P Q).Valid := by
  refine ⟨edPointAdd_onCurve hP.1 hQ.1, fun hZ0 => ?_⟩
  obtain ⟨hAP, hTP, hZP⟩ := aff_onCurve hP
  obtain ⟨hAQ, hTQ, hZQ⟩ := aff_onCurve hQ
  obtain ⟨hU, hV⟩ := aff_denom_ne_zero hAP hAQ
  have h4Ne : (4 : Fp) ≠ 0 := by decide
  have hZAdd : toFp (edPointAdd P Q).Z =
      4 * ((toFp P.Z * toFp Q.Z - toFp edD * toFp P.T * toFp Q.T) *
           (toFp P.Z * toFp Q.Z + toFp edD * toFp P.T * toFp Q.T)) := by
    have h2 : (2 : Fp) = 1 + 1 := by decide
    have h22 : (2 : Fp) * 2 = 4 := by decide
    have hR : ∀ (a b : Fp), (a + a - 2 * b) * (a + a + 2 * b) = 4 * ((a - b) * (a + b)) :=
      fun a b => by
        rw [show a + a = 2 * a from by rw [h2, fp_add_mul, Fin.one_mul],
            ← fp_mul_sub, ← fp_mul_add, fp_mul_ac4, h22]
    dsimp only [edPointAdd]
    simp only [toFp_feMul, toFp_feSub, toFp_feAdd, toFp_ed2D]
    rw [Fin.mul_assoc (2 : Fp), Fin.mul_assoc (2 : Fp)]
    exact hR (toFp P.Z * toFp Q.Z) (toFp edD * toFp P.T * toFp Q.T)
  have hF0 : toFp (edPointAdd P Q).Z = 0 := by rw [hZ0]; exact toFp_zero
  rw [hZAdd] at hF0
  rcases fp_mul_zero_iff.mp hF0 with h4 | hProd
  · exact h4Ne h4
  · rcases fp_mul_zero_iff.mp hProd with hSub | hAdd
    · apply hV
      have hM : (toFp P.Z * toFp Q.Z - toFp edD * toFp P.T * toFp Q.T) *
          (toFp (feInv P.Z) * toFp (feInv Q.Z)) = 0 := by rw [hSub, Fin.zero_mul]
      rw [fp_sub_mul, fp_mul_ac4 (toFp P.Z), Fin.mul_assoc (toFp edD) (toFp P.T),
          Fin.mul_assoc (toFp edD), fp_mul_ac4 (toFp P.T), hZP, hZQ, Fin.mul_one, hTP, hTQ] at hM
      rw [Fin.mul_assoc ((aff P).1 * (aff P).2)]; exact hM
    · apply hU
      have hM : (toFp P.Z * toFp Q.Z + toFp edD * toFp P.T * toFp Q.T) *
          (toFp (feInv P.Z) * toFp (feInv Q.Z)) = 0 := by rw [hAdd, Fin.zero_mul]
      rw [fp_add_mul, fp_mul_ac4 (toFp P.Z), Fin.mul_assoc (toFp edD) (toFp P.T),
          Fin.mul_assoc (toFp edD), fp_mul_ac4 (toFp P.T), hZP, hZQ, Fin.mul_one, hTP, hTQ] at hM
      rw [Fin.mul_assoc ((aff P).1 * (aff P).2)]; exact hM

theorem edPointDouble_valid {P : ExtPoint} (hP : P.Valid) : (edPointDouble P).Valid := by
  refine ⟨edPointDouble_onCurve hP.1, fun hZ0 => ?_⟩
  have hAddV := edPointAdd_valid hP hP
  obtain ⟨hc, _⟩ := toFp_onCurve hP.1
  have hRel : toFp (edPointAdd P P).Z = -4 * toFp (edPointDouble P).Z := by
    have h2 : (2 : Fp) = 1 + 1 := by decide
    have h22 : (2 : Fp) * 2 = 4 := by decide
    have hR : ∀ (a b : Fp),
        (a + a - 2 * b) * (a + a + 2 * b) = -4 * ((a + b - (a + a)) * (a + b)) := fun a b => by
      have h1 : a + b - (a + a) = -(a - b) := by
        rw [Fin.sub_eq_add_neg, Fin.sub_eq_add_neg, fp_neg_add, fp_neg_add, fp_neg_neg,
            ← fp_add_assoc, fp_add_assoc a b (-a), fp_add_comm b (-a), ← fp_add_assoc a (-a),
            fp_add_neg_cancel, Fin.zero_add, fp_add_comm]
      rw [h1]; simp only [fp_neg_mul, fp_mul_neg, fp_neg_neg]
      rw [show a + a = 2 * a from by rw [h2, fp_add_mul, Fin.one_mul],
          ← fp_mul_sub, ← fp_mul_add, fp_mul_ac4, h22]
    have hSub : toFp P.Y * toFp P.Y - toFp P.X * toFp P.X =
        toFp P.Z * toFp P.Z + toFp edD * (toFp P.T * toFp P.T) := by
      rw [hc, fp_add_assoc, fp_add_sub_cancel_left]
    dsimp only [edPointAdd, edPointDouble]
    simp only [toFp_feMul, toFp_feSub, toFp_feAdd, toFp_feSqr, toFp_ed2D]
    rw [hSub, Fin.mul_assoc (2 : Fp), Fin.mul_assoc (2 : Fp), Fin.mul_assoc (toFp edD)]
    exact hR (toFp P.Z * toFp P.Z) (toFp edD * (toFp P.T * toFp P.T))
  have hAZ0 : (edPointAdd P P).Z % p25519 = 0 := by
    have hF0 : toFp (edPointDouble P).Z = 0 := by rw [hZ0]; exact toFp_zero
    rw [hF0, Fin.mul_zero] at hRel
    exact congrArg Fin.val hRel
  rw [Nat.mod_eq_of_lt hAddV.1.2.2.1] at hAZ0; exact hAddV.2 hAZ0

theorem edPointNeg_valid {P : ExtPoint} (hP : P.Valid) : (edPointNeg P).Valid := by
  obtain ⟨hc, ht⟩ := toFp_onCurve hP.1
  have hY : toFp (P.Y % p25519) = toFp P.Y := Fin.ext (Nat.mod_mod _ _)
  have hZ : toFp (P.Z % p25519) = toFp P.Z := Fin.ext (Nat.mod_mod _ _)
  refine ⟨⟨feNeg_lt _, Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos, feNeg_lt _, ?_, ?_⟩, ?_⟩
  · apply toFp_eq_iff.mp; dsimp only [edPointNeg]
    rw [toFp_mul, toFp_add, toFp_add, toFp_mul, toFp_mul, toFp_mul, toFp_mul,
        toFp_feNeg, toFp_feNeg, hY, hZ]
    simp only [fp_neg_mul, fp_mul_neg, fp_neg_neg]
    exact hc
  · apply toFp_eq_iff.mp; dsimp only [edPointNeg]
    rw [toFp_mul, toFp_mul, toFp_feNeg, toFp_feNeg, hY, hZ, fp_neg_mul, fp_mul_neg]
    exact congrArg (-·) ht
  · dsimp only [edPointNeg]; rw [Nat.mod_eq_of_lt hP.1.2.2.1]; exact hP.2

theorem edPointSub_valid {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointSub P Q).Valid := edPointAdd_valid hP (edPointNeg_valid hQ)

theorem edPointMul8_valid {P : ExtPoint} (hP : P.Valid) : (edPointMul8 P).Valid :=
  edPointDouble_valid (edPointDouble_valid (edPointDouble_valid hP))

private theorem edScalarmultAux_valid {P : ExtPoint} (hP : P.Valid) :
    ∀ rem k Q, Q.Valid → (edScalarmultAux rem k P Q).Valid
  | 0, _, _, hQ => hQ
  | r + 1, k, Q, hQ => by
    unfold edScalarmultAux; apply edScalarmultAux_valid hP r k; split
    · exact edPointAdd_valid (edPointDouble_valid hQ) hP
    · exact edPointDouble_valid hQ

theorem edScalarmult_valid {P : ExtPoint} (hP : P.Valid) (k : Nat) :
    (edScalarmult k P).Valid :=
  edScalarmultAux_valid hP 256 k edPointNeutral edPointNeutral_valid

theorem edOddMul_valid {P : ExtPoint} (hP : P.Valid) : ∀ j, (edOddMul P j).Valid
  | 0 => hP
  | j + 1 => edPointAdd_valid (edPointDouble_valid hP) (edOddMul_valid hP j)

private theorem extPointEquiv_iff_fp {P Q : ExtPoint} :
    P.Equiv Q ↔ toFp P.X * toFp Q.Z = toFp Q.X * toFp P.Z ∧
                toFp P.Y * toFp Q.Z = toFp Q.Y * toFp P.Z := by
  unfold ExtPoint.Equiv; rw [← toFp_eq_iff, ← toFp_eq_iff, toFp_mul, toFp_mul, toFp_mul, toFp_mul]

theorem extPointEquiv_iff_aff {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    P.Equiv Q ↔ aff P = aff Q := by
  obtain ⟨_, _, hZP⟩ := aff_onCurve hP; obtain ⟨_, _, hZQ⟩ := aff_onCurve hQ
  rw [extPointEquiv_iff_fp, Prod.ext_iff]; unfold aff; dsimp only
  have hFwd : ∀ a b : Fp, a * toFp Q.Z = b * toFp P.Z →
      a * toFp (feInv P.Z) = b * toFp (feInv Q.Z) := fun a b h => by
    have hM := congrArg (· * (toFp (feInv P.Z) * toFp (feInv Q.Z))) h
    rw [fp_mul_ac4 a (toFp Q.Z), Fin.mul_comm (toFp (feInv P.Z)) (toFp (feInv Q.Z)),
        fp_mul_ac4 b (toFp P.Z), hZP, hZQ, Fin.mul_one, Fin.mul_one] at hM; exact hM
  have hBwd : ∀ a b : Fp, a * toFp (feInv P.Z) = b * toFp (feInv Q.Z) →
      a * toFp Q.Z = b * toFp P.Z := fun a b h => by
    have hM := congrArg (· * (toFp P.Z * toFp Q.Z)) h
    rw [fp_mul_ac4 b (toFp (feInv Q.Z)), Fin.mul_comm (toFp (feInv Q.Z)) (toFp Q.Z),
        Fin.mul_comm (toFp P.Z) (toFp Q.Z), fp_mul_ac4 a (toFp (feInv P.Z)),
        Fin.mul_comm (toFp (feInv P.Z)) (toFp P.Z), hZP, hZQ, Fin.mul_one, Fin.mul_one] at hM
    exact hM
  exact ⟨fun ⟨hx, hy⟩ => ⟨hFwd _ _ hx, hFwd _ _ hy⟩, fun ⟨hx, hy⟩ => ⟨hBwd _ _ hx, hBwd _ _ hy⟩⟩

private theorem aff_edPointNeutral : aff edPointNeutral = affZero := by
  unfold aff affZero edPointNeutral; rw [feInv_one, toFp_zero, toFp_one]
  exact Prod.ext (Fin.zero_mul _) (Fin.mul_one _)

private theorem aff_edPointNeg {P : ExtPoint} (hP : P.Valid) :
    aff (edPointNeg P) = affNeg (aff P) := by
  unfold aff affNeg edPointNeg; dsimp only
  rw [toFp_feNeg, show toFp (P.Y % p25519) = toFp P.Y from Fin.ext (Nat.mod_mod _ _),
      Nat.mod_eq_of_lt hP.1.2.2.1]
  exact Prod.ext (fp_neg_mul _ _) rfl

private theorem ring_aff_add_proj_x
    (d x1 y1 z1 t1 iz1 x2 y2 z2 t2 iz2 xr zr izr iu : Fp)
    (hTP : t1 * iz1 = (x1 * iz1) * (y1 * iz1)) (hZP : z1 * iz1 = 1)
    (hTQ : t2 * iz2 = (x2 * iz2) * (y2 * iz2)) (hZQ : z2 * iz2 = 1) (hZR : zr * izr = 1)
    (hX : xr * (z1 * z2 + d * t1 * t2) = zr * (x1 * y2 + y1 * x2))
    (hIU : (1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * iu = 1) :
    (1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * (xr * izr) =
    (1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) *
      (((x1 * iz1) * (y2 * iz2) + (y1 * iz1) * (x2 * iz2)) * iu) := by
  let a := 1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))
  let b := (x1 * iz1) * (y2 * iz2) + (y1 * iz1) * (x2 * iz2)
  have h1 : (xr * izr) * a = b := by
    have hM := congrArg (· * (iz1 * iz2 * izr)) hX
    have hB : (x1 * y2 + y1 * x2) * (iz1 * iz2) = b := by
      rw [fp_add_mul, fp_mul_ac4 x1 y2 iz1 iz2, fp_mul_ac4 y1 x2 iz1 iz2, Fin.mul_comm y1 iz1,
          Fin.mul_comm iz1 y1]
    rw [Fin.mul_comm (iz1 * iz2) izr, fp_mul_ac4 xr _ izr (iz1 * iz2),
        fp_mul_ac4 zr _ izr (iz1 * iz2), hZR, Fin.one_mul, hB, fp_add_mul,
        fp_mul_ac4 z1 z2 iz1 iz2, hZP, hZQ, Fin.mul_one,
        Fin.mul_assoc d t1 t2, Fin.mul_assoc d (t1 * t2), fp_mul_ac4 t1 t2 iz1 iz2, hTP, hTQ,
        ← Fin.mul_assoc ((x1 * iz1) * (y1 * iz1))] at hM
    exact hM
  change a * (xr * izr) = a * (b * iu)
  rw [fp_mul_left_comm a b iu, hIU, Fin.mul_one, Fin.mul_comm, h1]

private theorem ring_aff_add_proj_y
    (d x1 y1 z1 t1 iz1 x2 y2 z2 t2 iz2 yr zr izr iv : Fp)
    (hTP : t1 * iz1 = (x1 * iz1) * (y1 * iz1)) (hZP : z1 * iz1 = 1)
    (hTQ : t2 * iz2 = (x2 * iz2) * (y2 * iz2)) (hZQ : z2 * iz2 = 1) (hZR : zr * izr = 1)
    (hY : yr * z1 * z2 = zr * (y1 * y2 + x1 * x2) + d * t1 * t2 * yr)
    (hIV : (1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * iv = 1) :
    (1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * (yr * izr) =
    (1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) *
      (((y1 * iz1) * (y2 * iz2) + (x1 * iz1) * (x2 * iz2)) * iv) := by
  let a := 1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))
  let b := (y1 * iz1) * (y2 * iz2) + (x1 * iz1) * (x2 * iz2)
  have h1 : (yr * izr) * a = b := by
    have hM := congrArg (· * (iz1 * iz2 * izr)) hY
    rw [Fin.mul_comm (iz1 * iz2) izr, Fin.mul_assoc yr z1 z2,
        fp_mul_ac4 yr (z1 * z2) izr (iz1 * iz2), fp_mul_ac4 z1 z2 iz1 iz2, hZP, hZQ, Fin.mul_one,
        fp_add_mul, fp_mul_ac4 zr _ izr (iz1 * iz2), hZR, Fin.one_mul,
        fp_add_mul, fp_mul_ac4 y1 y2 iz1 iz2, fp_mul_ac4 x1 x2 iz1 iz2,
        Fin.mul_comm (d * t1 * t2) yr, fp_mul_ac4 yr (d * t1 * t2) izr (iz1 * iz2),
        Fin.mul_assoc d t1 t2, Fin.mul_assoc d (t1 * t2), fp_mul_ac4 t1 t2 iz1 iz2, hTP, hTQ,
        ← Fin.mul_assoc ((x1 * iz1) * (y1 * iz1))] at hM
    rw [fp_mul_sub, hM, fp_add_sub_cancel_right]
  change a * (yr * izr) = a * (b * iv)
  rw [fp_mul_left_comm a b iv, hIV, Fin.mul_one, Fin.mul_comm, h1]

theorem aff_edPointAdd {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    aff (edPointAdd P Q) = affAdd (aff P) (aff Q) := by
  obtain ⟨hAP, hTP, hZP⟩ := aff_onCurve hP
  obtain ⟨hAQ, hTQ, hZQ⟩ := aff_onCurve hQ
  obtain ⟨_, _, hZR⟩ := aff_onCurve (edPointAdd_valid hP hQ)
  obtain ⟨hU, hV⟩ := aff_denom_ne_zero hAP hAQ
  obtain ⟨hAffX, hAffY⟩ := edPointAdd_affine_eq P Q
  have hX := toFp_eq_iff.mpr hAffX; simp only [toFp_mul, toFp_add] at hX
  have hY := toFp_eq_iff.mpr hAffY; simp only [toFp_mul, toFp_add] at hY
  have hInvU := fp_inv_mul hU; have hInvV := fp_inv_mul hV
  unfold aff at hTP hTQ hU hV hInvU hInvV ⊢; unfold affAdd
  dsimp only at hTP hTQ hU hV hInvU hInvV ⊢
  exact Prod.ext
    (fp_mul_cancel_left hU (ring_aff_add_proj_x (toFp edD) (toFp P.X) (toFp P.Y) (toFp P.Z)
      (toFp P.T) (toFp (feInv P.Z)) (toFp Q.X) (toFp Q.Y) (toFp Q.Z) (toFp Q.T)
      (toFp (feInv Q.Z)) (toFp (edPointAdd P Q).X) (toFp (edPointAdd P Q).Z)
      (toFp (feInv (edPointAdd P Q).Z)) _ hTP hZP hTQ hZQ hZR hX hInvU))
    (fp_mul_cancel_left hV (ring_aff_add_proj_y (toFp edD) (toFp P.X) (toFp P.Y) (toFp P.Z)
      (toFp P.T) (toFp (feInv P.Z)) (toFp Q.X) (toFp Q.Y) (toFp Q.Z) (toFp Q.T)
      (toFp (feInv Q.Z)) (toFp (edPointAdd P Q).Y) (toFp (edPointAdd P Q).Z)
      (toFp (feInv (edPointAdd P Q).Z)) _ hTP hZP hTQ hZQ hZR hY hInvV))

theorem aff_edPointDouble {P : ExtPoint} (hP : P.Valid) :
    aff (edPointDouble P) = affAdd (aff P) (aff P) := by
  rw [← aff_edPointAdd hP hP]
  exact (extPointEquiv_iff_aff (edPointDouble_valid hP) (edPointAdd_valid hP hP)).mp
    (edPointDouble_eq_add_self hP.1)

private theorem aff_edPointSub {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    aff (edPointSub P Q) = affAdd (aff P) (affNeg (aff Q)) := by
  rw [edPointSub, aff_edPointAdd hP (edPointNeg_valid hQ), aff_edPointNeg hQ]
private theorem affAdd_comm (p q : Fp × Fp) : affAdd p q = affAdd q p := by
  unfold affAdd
  have ht : toFp edD * (p.1 * p.2 * q.1 * q.2) = toFp edD * (q.1 * q.2 * p.1 * p.2) := by
    rw [Fin.mul_assoc (p.1 * p.2), Fin.mul_comm (p.1 * p.2), ← Fin.mul_assoc (q.1 * q.2)]
  have hx : p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1 := by
    rw [fp_add_comm, Fin.mul_comm p.2 q.1, Fin.mul_comm p.1 q.2]
  have hy : p.2 * q.2 + p.1 * q.1 = q.2 * p.2 + q.1 * p.1 := by
    rw [Fin.mul_comm p.2 q.2, Fin.mul_comm p.1 q.1]
  rw [ht, hx, hy]
private theorem ring_zero_left_id (d x y i1 : Fp) (hi : 1 * i1 = 1) :
    d * (0 * 1 * x * y) = 0 ∧ (1 : Fp) + 0 = 1 ∧ (1 : Fp) - 0 = 1 ∧ i1 = 1 ∧
    (0 * y + 1 * x) * 1 = x ∧ (1 * y + 0 * x) * 1 = y :=
  ⟨by rw [Fin.zero_mul, Fin.zero_mul, Fin.zero_mul, Fin.mul_zero],
   Fin.add_zero 1, fp_sub_zero 1, by rwa [Fin.one_mul] at hi,
   by rw [Fin.zero_mul, Fin.one_mul, Fin.zero_add, Fin.mul_one],
   by rw [Fin.one_mul, Fin.zero_mul, Fin.add_zero, Fin.mul_one]⟩
private theorem affAdd_zero_left (p : Fp × Fp) : affAdd affZero p = p := by
  unfold affAdd affZero; dsimp only
  obtain ⟨ht, h10, h1m0, h1, hx, hy⟩ :=
    ring_zero_left_id (toFp edD) p.1 p.2 (fpInv (1 : Fp)) (fp_inv_mul (by decide : (1 : Fp) ≠ 0))
  rw [ht, h10, h1m0, h1, hx, hy]
private theorem affAdd_zero_right (p : Fp × Fp) : affAdd p affZero = p := by
  rw [affAdd_comm, affAdd_zero_left]

private theorem onAff_neg {p : Fp × Fp} (hp : OnAff p) : OnAff (affNeg p) := by
  unfold OnAff at hp ⊢; unfold affNeg; dsimp only
  simp only [fp_neg_mul, fp_mul_neg, fp_neg_neg]
  exact hp

private theorem affAdd_neg_right {p : Fp × Fp} (hp : OnAff p) : affAdd p (affNeg p) = affZero := by
  obtain ⟨hU, hV⟩ := aff_denom_ne_zero hp (onAff_neg hp)
  have hInvU := fp_inv_mul hU; have hInvV := fp_inv_mul hV
  unfold OnAff at hp; unfold affNeg at hU hV hInvU hInvV ⊢; unfold affAdd affZero
  dsimp only at hU hV hInvU hInvV ⊢
  have h1 : (1 + toFp edD * (p.1 * p.2 * -p.1 * p.2)) *
      ((p.1 * p.2 + p.2 * -p.1) * fpInv (1 + toFp edD * (p.1 * p.2 * -p.1 * p.2))) =
      (1 + toFp edD * (p.1 * p.2 * -p.1 * p.2)) * 0 := by
    rw [fp_mul_neg p.2 p.1, Fin.mul_comm p.2 p.1, fp_add_neg_cancel, Fin.zero_mul, Fin.mul_zero]
  have h2 : (1 - toFp edD * (p.1 * p.2 * -p.1 * p.2)) *
      ((p.2 * p.2 + p.1 * -p.1) * fpInv (1 - toFp edD * (p.1 * p.2 * -p.1 * p.2))) =
      (1 - toFp edD * (p.1 * p.2 * -p.1 * p.2)) * 1 := by
    rw [fp_mul_left_comm (1 - _), hInvV, Fin.mul_one, Fin.mul_one,
        fp_mul_neg, ← Fin.sub_eq_add_neg, hp, fp_add_assoc, fp_add_sub_cancel_left,
        fp_mul_neg (p.1 * p.2) p.1, fp_neg_mul, fp_mul_neg, Fin.sub_eq_add_neg, fp_neg_neg,
        Fin.mul_assoc (p.1 * p.2)]
  exact Prod.ext (fp_mul_cancel_left hU h1) (fp_mul_cancel_left hV h2)

private theorem affNeg_neg (p : Fp × Fp) : affNeg (affNeg p) = p := by
  unfold affNeg; exact Prod.ext (fp_neg_neg _) rfl

private theorem ring_curve_rew (d x y : Fp)
    (h : y * y = x * x + 1 + d * ((x * y) * (x * y))) :
    d * (x * y) * (x * y) = y * y - x * x - 1 := by
  rw [h, Fin.mul_assoc d, fp_add_assoc, fp_add_sub_cancel_left, fp_add_sub_cancel_left]

private theorem curve_rule_eval (d x y : Fp)
    (hc : d * (x * y) * (x * y) = y * y - x * x - 1) :
    d * (x * (x * (y * (y * 1)))) =
      fpOfInt 1 * (y * (y * 1)) + (fpOfInt (-1) * (x * (x * 1)) + (fpOfInt (-1) * 1 + 0)) := by
  change d * (x * (x * (y * (y * 1)))) =
    1 * (y * (y * 1)) + (-1 * (x * (x * 1)) + (-1 * 1 + 0))
  simp only [Fin.mul_one, Fin.one_mul, Fin.add_zero, fp_neg_mul]
  rw [← Fin.mul_assoc x y y, fp_mul_left_comm x (x * y) y, ← Fin.mul_assoc d, hc,
      Fin.sub_eq_add_neg, Fin.sub_eq_add_neg, fp_add_assoc]

private noncomputable def edRules2 : List (List Nat × FpPoly) :=
  [([0, 1, 1, 2, 2], [(1, [2, 2]), (-1, [1, 1]), (-1, [])]),
   ([0, 3, 3, 4, 4], [(1, [4, 4]), (-1, [3, 3]), (-1, [])])]

private noncomputable def edRulesOnAff : List (List Nat × FpPoly) :=
  ([2, 2, 3, 3, 4, 4],
   [(1, [1, 1, 2, 2, 4, 4]), (-1, [1, 1, 2, 2, 3, 3]), (-1, [1, 1, 2, 2]),
    (1, [1, 1, 3, 3, 4, 4]), (1, [3, 3, 4, 4])]) :: edRules2

private noncomputable def edRulesAssoc : List (List Nat × FpPoly) :=
  [([0, 1, 1, 2, 2], [(1, [2, 2]), (-1, [1, 1]), (-1, [])]),
   ([0, 3, 3, 4, 4], [(1, [4, 4]), (-1, [3, 3]), (-1, [])]),
   ([0, 5, 5, 6, 6], [(1, [6, 6]), (-1, [5, 5]), (-1, [])])]

private noncomputable def edOnAffDiff : FpPoly :=
  let pM := polyMulMod edRules2 2
  let d : FpPoly := [(1, [0])]; let x1 : FpPoly := [(1, [1])]; let y1 : FpPoly := [(1, [2])]
  let x2 : FpPoly := [(1, [3])]; let y2 : FpPoly := [(1, [4])]; let one : FpPoly := [(1, [])]
  let A := polyAdd (pM x1 y2) (pM y1 x2); let B := polyAdd (pM y1 y2) (pM x1 x2)
  let t := pM d (pM (pM (pM x1 y1) x2) y2); let U := polyAdd one t; let V := polySub one t
  let lhs := pM (pM B U) (pM B U)
  let rhs := polyAdd (polyAdd (pM (pM A V) (pM A V)) (pM (pM U V) (pM U V)))
    (pM d (pM (pM A B) (pM A B)))
  polyReduceN edRulesOnAff 2 (polySub lhs rhs)

private noncomputable def edAssocDiff (isY : Bool) : FpPoly :=
  let pM := polyMulMod edRulesAssoc 2
  let d : FpPoly := [(1, [0])]; let x1 : FpPoly := [(1, [1])]; let y1 : FpPoly := [(1, [2])]
  let x2 : FpPoly := [(1, [3])]; let y2 : FpPoly := [(1, [4])]; let x3 : FpPoly := [(1, [5])]
  let y3 : FpPoly := [(1, [6])]; let one : FpPoly := [(1, [])]
  let A12 := polyAdd (pM x1 y2) (pM y1 x2); let B12 := polyAdd (pM y1 y2) (pM x1 x2)
  let t12 := pM (pM (pM (pM d x1) y1) x2) y2; let U12 := polyAdd one t12; let V12 := polySub one t12
  let A23 := polyAdd (pM x2 y3) (pM y2 x3); let B23 := polyAdd (pM y2 y3) (pM x2 x3)
  let t23 := pM (pM (pM (pM d x2) y2) x3) y3; let U23 := polyAdd one t23; let V23 := polySub one t23
  if isY then
    let Y12 := polyAdd (pM (pM B12 U12) y3) (pM (pM A12 V12) x3)
    let ZY12 := polySub (pM U12 V12) (pM (pM (pM (pM d A12) B12) x3) y3)
    let Y23 := polyAdd (pM (pM B23 U23) y1) (pM (pM A23 V23) x1)
    let ZY23 := polySub (pM U23 V23) (pM (pM (pM (pM d A23) B23) x1) y1)
    polySub (pM Y12 ZY23) (pM Y23 ZY12)
  else
    let X12 := polyAdd (pM (pM A12 V12) y3) (pM (pM B12 U12) x3)
    let ZX12 := polyAdd (pM U12 V12) (pM (pM (pM (pM d A12) B12) x3) y3)
    let X23 := polyAdd (pM (pM A23 V23) y1) (pM (pM B23 U23) x1)
    let ZX23 := polyAdd (pM U23 V23) (pM (pM (pM (pM d A23) B23) x1) y1)
    polySub (pM X12 ZX23) (pM X23 ZX12)

private theorem edOnAffDiff_empty : edOnAffDiff.isEmpty = true := by decide +kernel
private theorem edAssocDiffX_empty : (edAssocDiff false).isEmpty = true := by decide +kernel
private theorem edAssocDiffY_empty : (edAssocDiff true).isEmpty = true := by decide +kernel

private theorem affAdd_onAff {p q : Fp × Fp} (hp : OnAff p) (hq : OnAff q) :
    OnAff (affAdd p q) := by
  have hRing : ∀ (d x1 y1 x2 y2 iu iv : Fp),
      y1 * y1 = x1 * x1 + 1 + d * ((x1 * y1) * (x1 * y1)) →
      y2 * y2 = x2 * x2 + 1 + d * ((x2 * y2) * (x2 * y2)) →
      let A := x1 * y2 + y1 * x2; let B := y1 * y2 + x1 * x2
      let U := 1 + d * (x1 * y1 * x2 * y2); let V := 1 - d * (x1 * y1 * x2 * y2)
      U * iu = 1 → V * iv = 1 →
      ((U * V) * (U * V)) * ((B * iv) * (B * iv)) =
      ((U * V) * (U * V)) * ((A * iu) * (A * iu) + 1 +
        d * (((A * iu) * (B * iv)) * ((A * iu) * (B * iv)))) := by
    intro d x1 y1 x2 y2 iu iv c1 c2 A B U V hiu hiv
    have hPoly : (B * U) * (B * U) =
        (A * V) * (A * V) + (U * V) * (U * V) + d * ((A * B) * (A * B)) := by
      let env := fpEnv [d, x1, y1, x2, y2]
      have rc1 := ring_curve_rew d x1 y1 c1
      have rc2 := ring_curve_rew d x2 y2 c2
      have hRules2 : ∀ r ∈ edRules2, monEval env r.1 = polyEval env r.2 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact curve_rule_eval d x1 y1 rc1
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact curve_rule_eval d x2 y2 rc2
          · cases hr
      have hS12 : monEval env [2, 2, 3, 3, 4, 4] =
          polyEval env [(1, [1, 1, 2, 2, 4, 4]), (-1, [1, 1, 2, 2, 3, 3]), (-1, [1, 1, 2, 2]),
            (1, [1, 1, 3, 3, 4, 4]), (1, [3, 3, 4, 4])] := by
        have hEq : (x2 * y2) * (x2 * y2) * (y1 * y1 - x1 * x1 - 1) =
            (x1 * y1) * (x1 * y1) * (y2 * y2 - x2 * x2 - 1) := by
          rw [← rc1, ← rc2, Fin.mul_assoc d, Fin.mul_assoc d,
              fp_mul_left_comm ((x2 * y2) * (x2 * y2)) d,
              fp_mul_left_comm ((x1 * y1) * (x1 * y1)) d,
              Fin.mul_comm ((x2 * y2) * (x2 * y2))]
        have hP : ∀ a b : Fp, a * (a * (b * b)) = (a * b) * (a * b) := fun a b => by
          rw [← Fin.mul_assoc a b b, fp_mul_left_comm a (a * b) b]
        have hP3 : ∀ a b c : Fp, a * (a * (b * (b * c))) = (a * b) * (a * b) * c := fun a b c => by
          rw [← Fin.mul_assoc b b c, ← Fin.mul_assoc a (b * b) c, ← Fin.mul_assoc a (a * (b * b)) c,
              hP a b]
        simp only [monEval, polyEval, env, fpEnv, Fin.mul_one, Fin.add_zero]
        change y1 * (y1 * (x2 * (x2 * (y2 * y2)))) =
          1 * (x1 * (x1 * (y1 * (y1 * (y2 * y2))))) +
          (-1 * (x1 * (x1 * (y1 * (y1 * (x2 * x2))))) +
          (-1 * (x1 * (x1 * (y1 * y1))) +
          (1 * (x1 * (x1 * (x2 * (x2 * (y2 * y2))))) +
          1 * (x2 * (x2 * (y2 * y2))))))
        simp only [Fin.one_mul, fp_neg_mul]
        have hL : y1 * (y1 * (x2 * (x2 * (y2 * y2)))) = (x2 * y2) * (x2 * y2) * (y1 * y1) := by
          rw [hP x2 y2, ← Fin.mul_assoc y1 y1, Fin.mul_comm (y1 * y1)]
        have h4 : x1 * (x1 * (x2 * (x2 * (y2 * y2)))) = (x2 * y2) * (x2 * y2) * (x1 * x1) := by
          rw [hP x2 y2, ← Fin.mul_assoc x1 x1, Fin.mul_comm (x1 * x1)]
        rw [hL, hP3 x1 y1 (y2 * y2), hP3 x1 y1 (x2 * x2), hP x1 y1, h4, hP x2 y2]
        rw [fp_mul_sub, fp_mul_sub, fp_mul_sub, fp_mul_sub, Fin.mul_one, Fin.mul_one] at hEq
        simp only [Fin.sub_eq_add_neg] at hEq
        have hM := congrArg (· + ((x2 * y2) * (x2 * y2) * (x1 * x1) + (x2 * y2) * (x2 * y2))) hEq
        rw [fp_add_assoc (_ + _), fp_add_left_comm (-((x2 * y2) * (x2 * y2))),
            fp_add_comm (-((x2 * y2) * (x2 * y2))), fp_add_neg_cancel, Fin.add_zero,
            fp_add_assoc, fp_neg_add_cancel, Fin.add_zero] at hM
        rw [hM, fp_add_assoc, fp_add_assoc]
      have hRulesOnAff : ∀ r ∈ edRulesOnAff, monEval env r.1 = polyEval env r.2 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hS12
        · exact hRules2 r hr
      have hZero := polyEval_eq_zero_of_isEmpty env edOnAffDiff edOnAffDiff_empty
      unfold edOnAffDiff at hZero
      rw [polyEval_reduceN env edRulesOnAff hRulesOnAff, polyEval_sub] at hZero
      simp only [polyEval_add, polyEval_sub, polyEval_mulMod env edRules2 hRules2, polyEval,
        monEval, env, fpEnv, fpOfInt_one, Fin.one_mul, Fin.mul_one, Fin.add_zero] at hZero
      exact fp_eq_of_sub_eq_zero hZero
    have hClr : ∀ a b u v iu' iv' : Fp, u * iu' = 1 → v * iv' = 1 →
        ((u * v) * (u * v)) * ((b * iv') * (b * iv')) = (b * u) * (b * u) ∧
        ((u * v) * (u * v)) * ((a * iu') * (a * iu') + 1 +
          d * (((a * iu') * (b * iv')) * ((a * iu') * (b * iv')))) =
        (a * v) * (a * v) + (u * v) * (u * v) + d * ((a * b) * (a * b)) := by
      intro a b u v iu' iv' hu hv
      have hu' : (u * v) * (a * iu') = a * v := by
        rw [fp_mul_ac4 u v a iu', Fin.mul_comm v iu', fp_mul_ac4 u a iu' v, hu, Fin.one_mul,
            Fin.mul_comm]
      have hv' : (u * v) * (b * iv') = b * u := by
        rw [fp_mul_ac4 u v b iv', hv, Fin.mul_one, Fin.mul_comm]
      have huv' : (u * v) * ((a * iu') * (b * iv')) = a * b := by
        rw [fp_mul_ac4 a iu' b iv', fp_mul_ac4 u v (a * b) (iu' * iv'),
            Fin.mul_comm u (a * b), Fin.mul_assoc (a * b), ← Fin.mul_assoc u v,
            fp_mul_ac4 u v iu' iv', hu, hv, Fin.mul_one, Fin.mul_one]
      constructor
      · rw [fp_mul_ac4 (u * v), hv']
      · rw [fp_mul_add, fp_mul_add, Fin.mul_one, fp_mul_ac4 (u * v), hu',
            fp_mul_left_comm ((u * v) * (u * v)) d, fp_mul_ac4 (u * v), huv']
    obtain ⟨hL, hR⟩ := hClr A B U V iu iv hiu hiv
    rw [hL, hR]; exact hPoly
  obtain ⟨hU, hV⟩ := aff_denom_ne_zero hp hq
  have hInvU := fp_inv_mul hU; have hInvV := fp_inv_mul hV
  have hUV2 : (1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * (p.1 * p.2 * q.1 * q.2)) ≠ 0 :=
    fun h0 => Or.elim (fp_mul_zero_iff.mp h0) hU hV
  have hUV4 : ((1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * (p.1 * p.2 * q.1 * q.2))) *
      ((1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * (p.1 * p.2 * q.1 * q.2))) ≠ 0 :=
    fun h0 => Or.elim (fp_mul_zero_iff.mp h0) hUV2 hUV2
  unfold OnAff affAdd; dsimp only
  exact fp_mul_cancel_left hUV4 (hRing (toFp edD) p.1 p.2 q.1 q.2 _ _ hp hq hInvU hInvV)

private theorem edwards_assoc_ring (d x1 y1 x2 y2 x3 y3 : Fp)
    (c1 : d * (x1 * y1) * (x1 * y1) = y1 * y1 - x1 * x1 - 1)
    (c2 : d * (x2 * y2) * (x2 * y2) = y2 * y2 - x2 * x2 - 1)
    (c3 : d * (x3 * y3) * (x3 * y3) = y3 * y3 - x3 * x3 - 1) :
    let A12 := x1 * y2 + y1 * x2; let B12 := y1 * y2 + x1 * x2
    let t12 := d * x1 * y1 * x2 * y2; let U12 := 1 + t12; let V12 := 1 - t12
    let X12 := A12 * V12 * y3 + B12 * U12 * x3
    let ZX12 := U12 * V12 + d * A12 * B12 * x3 * y3
    let Y12 := B12 * U12 * y3 + A12 * V12 * x3
    let ZY12 := U12 * V12 - d * A12 * B12 * x3 * y3
    let A23 := x2 * y3 + y2 * x3; let B23 := y2 * y3 + x2 * x3
    let t23 := d * x2 * y2 * x3 * y3; let U23 := 1 + t23; let V23 := 1 - t23
    let X23 := A23 * V23 * y1 + B23 * U23 * x1
    let ZX23 := U23 * V23 + d * A23 * B23 * x1 * y1
    let Y23 := B23 * U23 * y1 + A23 * V23 * x1
    let ZY23 := U23 * V23 - d * A23 * B23 * x1 * y1
    X12 * ZX23 = X23 * ZX12 ∧ Y12 * ZY23 = Y23 * ZY12 := by
  let env := fpEnv [d, x1, y1, x2, y2, x3, y3]
  have hRules : ∀ r ∈ edRulesAssoc, monEval env r.1 = polyEval env r.2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact curve_rule_eval d x1 y1 c1
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact curve_rule_eval d x2 y2 c2
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact curve_rule_eval d x3 y3 c3
        · cases hr
  have hX := polyEval_eq_zero_of_isEmpty env (edAssocDiff false) edAssocDiffX_empty
  have hY := polyEval_eq_zero_of_isEmpty env (edAssocDiff true) edAssocDiffY_empty
  unfold edAssocDiff at hX hY
  simp only [Bool.false_eq_true, ↓reduceIte, polyEval_sub, polyEval_add,
    polyEval_mulMod env edRulesAssoc hRules, polyEval, monEval, env, fpEnv, fpOfInt_one,
    Fin.one_mul, Fin.mul_one, Fin.add_zero] at hX hY
  exact ⟨fp_eq_of_sub_eq_zero hX, fp_eq_of_sub_eq_zero hY⟩

private theorem ring_clr_prod
    (u v iu iv a b d x y : Fp) (hu : u * iu = 1) (hv : v * iv = 1) :
    (u * v) * (1 + d * ((a * iu) * (b * iv) * x * y)) = u * v + d * a * b * x * y ∧
    (u * v) * (1 - d * ((a * iu) * (b * iv) * x * y)) = u * v - d * a * b * x * y ∧
    (u * v) * (1 + d * (x * y * (a * iu) * (b * iv))) = u * v + d * a * b * x * y ∧
    (u * v) * (1 - d * (x * y * (a * iu) * (b * iv))) = u * v - d * a * b * x * y := by
  have h1 : (u * v) * (d * ((a * iu) * (b * iv) * x * y)) = d * a * b * x * y := by
    rw [fp_mul_left_comm (u * v) d, Fin.mul_assoc ((a * iu) * (b * iv)),
        ← Fin.mul_assoc (u * v), fp_mul_ac4 a iu b iv, fp_mul_ac4 u v (a * b) (iu * iv),
        Fin.mul_comm u (a * b), Fin.mul_assoc (a * b), ← Fin.mul_assoc u v,
        fp_mul_ac4 u v iu iv, hu, hv, Fin.mul_one, Fin.mul_one, ← Fin.mul_assoc (a * b),
        ← Fin.mul_assoc d (a * b * x) y, ← Fin.mul_assoc d (a * b) x, ← Fin.mul_assoc d a b]
  have h2 : x * y * (a * iu) * (b * iv) = (a * iu) * (b * iv) * x * y := by
    rw [Fin.mul_assoc (x * y), Fin.mul_comm (x * y), ← Fin.mul_assoc ((a * iu) * (b * iv))]
  rw [h2, fp_mul_add, fp_mul_sub, Fin.mul_one, h1]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem ring_clr_lin
    (u v iu iv a b x y : Fp) (hu : u * iu = 1) (hv : v * iv = 1) :
    (u * v) * ((a * iu) * y + (b * iv) * x) = a * v * y + b * u * x ∧
    (u * v) * ((b * iv) * y + (a * iu) * x) = b * u * y + a * v * x ∧
    (u * v) * (x * (b * iv) + y * (a * iu)) = a * v * y + b * u * x ∧
    (u * v) * (y * (b * iv) + x * (a * iu)) = b * u * y + a * v * x := by
  have hU : ∀ w : Fp, (u * v) * ((a * iu) * w) = a * v * w := fun w => by
    rw [← Fin.mul_assoc (u * v), fp_mul_ac4 u v a iu, Fin.mul_comm v iu,
        fp_mul_ac4 u a iu v, hu, Fin.one_mul]
  have hV : ∀ w : Fp, (u * v) * ((b * iv) * w) = b * u * w := fun w => by
    rw [← Fin.mul_assoc (u * v), fp_mul_ac4 u v b iv, hv, Fin.mul_one, Fin.mul_comm u b]
  have h1 : (u * v) * ((a * iu) * y + (b * iv) * x) = a * v * y + b * u * x := by
    rw [fp_mul_add, hU, hV]
  have h2 : (u * v) * ((b * iv) * y + (a * iu) * x) = b * u * y + a * v * x := by
    rw [fp_mul_add, hV, hU]
  exact ⟨h1, h2,
         by rw [Fin.mul_comm x, Fin.mul_comm y, fp_add_comm]; exact h1,
         by rw [Fin.mul_comm y, Fin.mul_comm x]; exact h2⟩

private theorem ring_assoc_clear_step
    (d A12 B12 u12 v12 iu12 iv12 A23 B23 u23 v23 iu23 iv23 x1 y1 x3 y3 iuL ivL iuR ivR : Fp)
    (hu12 : u12 * iu12 = 1) (hv12 : v12 * iv12 = 1)
    (hu23 : u23 * iu23 = 1) (hv23 : v23 * iv23 = 1)
    (huL : (1 + d * ((A12 * iu12) * (B12 * iv12) * x3 * y3)) * iuL = 1)
    (hvL : (1 - d * ((A12 * iu12) * (B12 * iv12) * x3 * y3)) * ivL = 1)
    (huR : (1 + d * (x1 * y1 * (A23 * iu23) * (B23 * iv23))) * iuR = 1)
    (hvR : (1 - d * (x1 * y1 * (A23 * iu23) * (B23 * iv23))) * ivR = 1)
    (hPolyX : (A12 * v12 * y3 + B12 * u12 * x3) * (u23 * v23 + d * A23 * B23 * x1 * y1) =
              (A23 * v23 * y1 + B23 * u23 * x1) * (u12 * v12 + d * A12 * B12 * x3 * y3))
    (hPolyY : (B12 * u12 * y3 + A12 * v12 * x3) * (u23 * v23 - d * A23 * B23 * x1 * y1) =
              (B23 * u23 * y1 + A23 * v23 * x1) * (u12 * v12 - d * A12 * B12 * x3 * y3)) :
    let x12 := A12 * iu12; let y12 := B12 * iv12
    let x23 := A23 * iu23; let y23 := B23 * iv23
    let uL := 1 + d * (x12 * y12 * x3 * y3); let vL := 1 - d * (x12 * y12 * x3 * y3)
    let uR := 1 + d * (x1 * y1 * x23 * y23); let vR := 1 - d * (x1 * y1 * x23 * y23)
    ((u12 * v12 * uL) * (u23 * v23 * uR)) * ((x12 * y3 + y12 * x3) * iuL) =
      ((u12 * v12 * uL) * (u23 * v23 * uR)) * ((x1 * y23 + y1 * x23) * iuR) ∧
    ((u12 * v12 * vL) * (u23 * v23 * vR)) * ((y12 * y3 + x12 * x3) * ivL) =
      ((u12 * v12 * vL) * (u23 * v23 * vR)) * ((y1 * y23 + x1 * x23) * ivR) := by
  obtain ⟨hA1, hA2, _, _⟩ := ring_clr_prod u12 v12 iu12 iv12 A12 B12 d x3 y3 hu12 hv12
  obtain ⟨_, _, hB1, hB2⟩ := ring_clr_prod u23 v23 iu23 iv23 A23 B23 d x1 y1 hu23 hv23
  obtain ⟨hC1, hC2, _, _⟩ := ring_clr_lin u12 v12 iu12 iv12 A12 B12 x3 y3 hu12 hv12
  obtain ⟨_, _, hD1, hD2⟩ := ring_clr_lin u23 v23 iu23 iv23 A23 B23 x1 y1 hu23 hv23
  have hStep : ∀ (P1 P2 Q1 Q2 uL' iuL' uR' iuR' N1 N2 D1 D2 : Fp),
      uL' * iuL' = 1 → uR' * iuR' = 1 → P1 * uL' = D1 → P2 * uR' = D2 →
      P1 * Q1 = N1 → P2 * Q2 = N2 → N1 * D2 = N2 * D1 →
      ((P1 * uL') * (P2 * uR')) * (Q1 * iuL') = ((P1 * uL') * (P2 * uR')) * (Q2 * iuR') := by
    intro P1 P2 Q1 Q2 uL' iuL' uR' iuR' N1 N2 D1 D2 hL hR h1 h2 h3 h4 h5
    have hLHS : ((P1 * uL') * (P2 * uR')) * (Q1 * iuL') =
        (P1 * Q1) * (P2 * uR') * (uL' * iuL') := by
      rw [fp_mul_right_comm (P1 * uL') (P2 * uR'), fp_mul_ac4 P1 uL' Q1 iuL',
          fp_mul_right_comm (P1 * Q1) (uL' * iuL')]
    have hRHS : ((P1 * uL') * (P2 * uR')) * (Q2 * iuR') =
        (P2 * Q2) * (P1 * uL') * (uR' * iuR') := by
      rw [Fin.mul_comm (P1 * uL') (P2 * uR'), fp_mul_right_comm (P2 * uR') (P1 * uL'),
          fp_mul_ac4 P2 uR' Q2 iuR', fp_mul_right_comm (P2 * Q2) (uR' * iuR')]
    rw [hLHS, hRHS, hL, hR, h1, h2, h3, h4, h5]
  exact ⟨hStep (u12 * v12) (u23 * v23) _ _ _ iuL _ iuR _ _ _ _ huL huR hA1 hB1 hC1 hD1 hPolyX,
         hStep (u12 * v12) (u23 * v23) _ _ _ ivL _ ivR _ _ _ _ hvL hvR hA2 hB2 hC2 hD2 hPolyY⟩

private theorem ring_mul_assoc5 (d a b c e : Fp) :
    d * (a * b * c * e) = d * a * b * c * e := by
  rw [← Fin.mul_assoc d, ← Fin.mul_assoc d, ← Fin.mul_assoc d]

private theorem affAdd_assoc {p q r : Fp × Fp} (hp : OnAff p) (hq : OnAff q) (hr : OnAff r) :
    affAdd (affAdd p q) r = affAdd p (affAdd q r) := by
  have hpq := affAdd_onAff hp hq; have hqr := affAdd_onAff hq hr
  obtain ⟨hU12, hV12⟩ := aff_denom_ne_zero hp hq
  obtain ⟨hU23, hV23⟩ := aff_denom_ne_zero hq hr
  obtain ⟨hUL, hVL⟩ := aff_denom_ne_zero hpq hr
  obtain ⟨hUR, hVR⟩ := aff_denom_ne_zero hp hqr
  have hInvU12 := fp_inv_mul hU12; have hInvV12 := fp_inv_mul hV12
  have hInvU23 := fp_inv_mul hU23; have hInvV23 := fp_inv_mul hV23
  have hInvUL := fp_inv_mul hUL; have hInvVL := fp_inv_mul hVL
  have hInvUR := fp_inv_mul hUR; have hInvVR := fp_inv_mul hVR
  have hUV12 : (1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * (p.1 * p.2 * q.1 * q.2)) ≠ 0 :=
    fun h => Or.elim (fp_mul_zero_iff.mp h) hU12 hV12
  have hUV23 : (1 + toFp edD * (q.1 * q.2 * r.1 * r.2)) *
      (1 - toFp edD * (q.1 * q.2 * r.1 * r.2)) ≠ 0 :=
    fun h => Or.elim (fp_mul_zero_iff.mp h) hU23 hV23
  have hD1 : ((1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) * (1 - toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 + toFp edD * ((affAdd p q).1 * (affAdd p q).2 * r.1 * r.2))) *
      ((1 + toFp edD * (q.1 * q.2 * r.1 * r.2)) * (1 - toFp edD * (q.1 * q.2 * r.1 * r.2)) *
      (1 + toFp edD * (p.1 * p.2 * (affAdd q r).1 * (affAdd q r).2))) ≠ 0 :=
    fun h => Or.elim (fp_mul_zero_iff.mp h)
      (fun h => Or.elim (fp_mul_zero_iff.mp h) hUV12 hUL)
      (fun h => Or.elim (fp_mul_zero_iff.mp h) hUV23 hUR)
  have hD2 : ((1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) * (1 - toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * ((affAdd p q).1 * (affAdd p q).2 * r.1 * r.2))) *
      ((1 + toFp edD * (q.1 * q.2 * r.1 * r.2)) * (1 - toFp edD * (q.1 * q.2 * r.1 * r.2)) *
      (1 - toFp edD * (p.1 * p.2 * (affAdd q r).1 * (affAdd q r).2))) ≠ 0 :=
    fun h => Or.elim (fp_mul_zero_iff.mp h)
      (fun h => Or.elim (fp_mul_zero_iff.mp h) hUV12 hVL)
      (fun h => Or.elim (fp_mul_zero_iff.mp h) hUV23 hVR)
  obtain ⟨hPolyX, hPolyY⟩ := edwards_assoc_ring (toFp edD) p.1 p.2 q.1 q.2 r.1 r.2
    (ring_curve_rew _ _ _ hp) (ring_curve_rew _ _ _ hq) (ring_curve_rew _ _ _ hr)
  rw [← ring_mul_assoc5 (toFp edD) p.1 p.2 q.1 q.2,
      ← ring_mul_assoc5 (toFp edD) q.1 q.2 r.1 r.2] at hPolyX hPolyY
  unfold affAdd at hInvUL hInvVL hInvUR hInvVR hD1 hD2 ⊢
  dsimp only at hInvUL hInvVL hInvUR hInvVR hD1 hD2 ⊢
  obtain ⟨hEqX, hEqY⟩ := ring_assoc_clear_step (toFp edD)
    (p.1 * q.2 + p.2 * q.1) (p.2 * q.2 + p.1 * q.1)
    (1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) (1 - toFp edD * (p.1 * p.2 * q.1 * q.2))
    _ _
    (q.1 * r.2 + q.2 * r.1) (q.2 * r.2 + q.1 * r.1)
    (1 + toFp edD * (q.1 * q.2 * r.1 * r.2)) (1 - toFp edD * (q.1 * q.2 * r.1 * r.2))
    _ _ p.1 p.2 r.1 r.2 _ _ _ _
    hInvU12 hInvV12 hInvU23 hInvV23 hInvUL hInvVL hInvUR hInvVR hPolyX hPolyY
  exact Prod.ext (fp_mul_cancel_left hD1 hEqX) (fp_mul_cancel_left hD2 hEqY)

private theorem affAdd_neg_add {p q : Fp × Fp} (hp : OnAff p) (hq : OnAff q) :
    affNeg (affAdd p q) = affAdd (affNeg p) (affNeg q) := by
  have hnp := onAff_neg hp; have hnq := onAff_neg hq
  have hSum : affAdd (affAdd p q) (affAdd (affNeg p) (affNeg q)) = affZero := by
    rw [affAdd_assoc hp hq (affAdd_onAff hnp hnq), affAdd_comm (affNeg p),
        ← affAdd_assoc hq hnq hnp, affAdd_neg_right hq, affAdd_zero_left, affAdd_neg_right hp]
  have h1 := congrArg (affAdd (affNeg (affAdd p q))) hSum
  rw [← affAdd_assoc (onAff_neg (affAdd_onAff hp hq)) (affAdd_onAff hp hq) (affAdd_onAff hnp hnq),
      affAdd_comm (affNeg (affAdd p q)), affAdd_neg_right (affAdd_onAff hp hq),
      affAdd_zero_left, affAdd_zero_right] at h1
  exact h1.symm

/-! ### `ExtPoint` Group Theorems (Instant Corollaries of Affine Group Laws) -/

theorem extPointEquiv_refl (P : ExtPoint) : P.Equiv P := ⟨rfl, rfl⟩
theorem extPointEquiv_symm {P Q : ExtPoint} (h : P.Equiv Q) : Q.Equiv P := ⟨h.1.symm, h.2.symm⟩

theorem extPointEquiv_trans {P Q R : ExtPoint} (hQ : Q.Valid)
    (h1 : P.Equiv Q) (h2 : Q.Equiv R) : P.Equiv R := by
  rw [extPointEquiv_iff_fp] at h1 h2 ⊢
  have hStep : ∀ a b c : Fp,
      a * toFp Q.Z = b * toFp P.Z → b * toFp R.Z = c * toFp Q.Z →
      a * toFp R.Z = c * toFp P.Z := fun a b c hab hbc =>
    fp_mul_cancel_left (toFp_Z_ne_zero hQ) (by
      rw [← Fin.mul_assoc, Fin.mul_comm (toFp Q.Z) a, hab, fp_mul_right_comm, hbc,
          Fin.mul_comm c (toFp Q.Z), Fin.mul_assoc])
  exact ⟨hStep _ _ _ h1.1 h2.1, hStep _ _ _ h1.2 h2.2⟩

theorem edPointAdd_congr {P1 P2 Q1 Q2 : ExtPoint}
    (hP1 : P1.Valid) (hP2 : P2.Valid) (hQ1 : Q1.Valid) (hQ2 : Q2.Valid)
    (hP : P1.Equiv P2) (hQ : Q1.Equiv Q2) :
    (edPointAdd P1 Q1).Equiv (edPointAdd P2 Q2) := by
  rw [extPointEquiv_iff_aff (edPointAdd_valid hP1 hQ1) (edPointAdd_valid hP2 hQ2),
      aff_edPointAdd hP1 hQ1, aff_edPointAdd hP2 hQ2,
      (extPointEquiv_iff_aff hP1 hP2).mp hP, (extPointEquiv_iff_aff hQ1 hQ2).mp hQ]

private theorem edPointDouble_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    (edPointDouble P).Equiv (edPointDouble Q) := by
  rw [extPointEquiv_iff_aff (edPointDouble_valid hP) (edPointDouble_valid hQ),
      aff_edPointDouble hP, aff_edPointDouble hQ, (extPointEquiv_iff_aff hP hQ).mp h]

theorem edPointNeg_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    (edPointNeg P).Equiv (edPointNeg Q) := by
  rw [extPointEquiv_iff_aff (edPointNeg_valid hP) (edPointNeg_valid hQ),
      aff_edPointNeg hP, aff_edPointNeg hQ, (extPointEquiv_iff_aff hP hQ).mp h]

private theorem edPointSub_congr {P1 P2 Q1 Q2 : ExtPoint}
    (hP1 : P1.Valid) (hP2 : P2.Valid) (hQ1 : Q1.Valid) (hQ2 : Q2.Valid)
    (hP : P1.Equiv P2) (hQ : Q1.Equiv Q2) :
    (edPointSub P1 Q1).Equiv (edPointSub P2 Q2) :=
  edPointAdd_congr hP1 hP2 (edPointNeg_valid hQ1) (edPointNeg_valid hQ2) hP
    (edPointNeg_congr hQ1 hQ2 hQ)

theorem edPointMul8_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    (edPointMul8 P).Equiv (edPointMul8 Q) :=
  edPointDouble_congr (edPointDouble_valid (edPointDouble_valid hP))
    (edPointDouble_valid (edPointDouble_valid hQ))
    (edPointDouble_congr (edPointDouble_valid hP) (edPointDouble_valid hQ)
      (edPointDouble_congr hP hQ h))

private theorem edPointNeg_neg {P : ExtPoint} (hP : P.Valid) :
    (edPointNeg (edPointNeg P)).Equiv P := by
  rw [extPointEquiv_iff_aff (edPointNeg_valid (edPointNeg_valid hP)) hP,
      aff_edPointNeg (edPointNeg_valid hP), aff_edPointNeg hP, affNeg_neg]

private theorem edPointAdd_neg_right {P : ExtPoint} (hP : P.Valid) :
    (edPointAdd P (edPointNeg P)).Equiv edPointNeutral := by
  rw [extPointEquiv_iff_aff (edPointAdd_valid hP (edPointNeg_valid hP)) edPointNeutral_valid,
      aff_edPointAdd hP (edPointNeg_valid hP), aff_edPointNeg hP, aff_edPointNeutral]
  exact affAdd_neg_right (aff_onCurve hP).1

private theorem edPointAdd_neg_left {P : ExtPoint} (hP : P.Valid) :
    (edPointAdd (edPointNeg P) P).Equiv edPointNeutral := by
  rw [extPointEquiv_iff_aff (edPointAdd_valid (edPointNeg_valid hP) hP) edPointNeutral_valid,
      aff_edPointAdd (edPointNeg_valid hP) hP, aff_edPointNeg hP, aff_edPointNeutral, affAdd_comm]
  exact affAdd_neg_right (aff_onCurve hP).1

/-- **Associativity of Unified Twisted-Edwards Addition (`edPointAdd_assoc`, `<= std3`):**
For any three valid points `P, Q, R` on Curve25519, `((P + Q) + R).Equiv (P + (Q + R))`. -/
theorem edPointAdd_assoc {P Q R : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (hR : R.Valid) :
    (edPointAdd (edPointAdd P Q) R).Equiv (edPointAdd P (edPointAdd Q R)) := by
  rw [extPointEquiv_iff_aff (edPointAdd_valid (edPointAdd_valid hP hQ) hR)
        (edPointAdd_valid hP (edPointAdd_valid hQ hR)),
      aff_edPointAdd (edPointAdd_valid hP hQ) hR, aff_edPointAdd hP hQ,
      aff_edPointAdd hP (edPointAdd_valid hQ hR), aff_edPointAdd hQ hR]
  exact affAdd_assoc (aff_onCurve hP).1 (aff_onCurve hQ).1 (aff_onCurve hR).1

private theorem edPointAdd_sub_iff {P Q R : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (hR : R.Valid) :
    (edPointSub P Q).Equiv R ↔ P.Equiv (edPointAdd R Q) := by
  have hp := (aff_onCurve hP).1; have hq := (aff_onCurve hQ).1; have hr := (aff_onCurve hR).1
  have hnq := onAff_neg hq
  rw [extPointEquiv_iff_aff (edPointSub_valid hP hQ) hR,
      extPointEquiv_iff_aff hP (edPointAdd_valid hR hQ),
      aff_edPointSub hP hQ, aff_edPointAdd hR hQ]
  constructor
  · intro h; rw [← h, affAdd_assoc hp hnq hq, affAdd_comm (affNeg _), affAdd_neg_right hq,
      affAdd_zero_right]
  · intro h; rw [h, affAdd_assoc hr hq hnq, affAdd_neg_right hq, affAdd_zero_right]

private theorem edPointDouble_add {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointDouble (edPointAdd P Q)).Equiv (edPointAdd (edPointDouble P) (edPointDouble Q)) := by
  have hp := (aff_onCurve hP).1; have hq := (aff_onCurve hQ).1
  rw [extPointEquiv_iff_aff (edPointDouble_valid (edPointAdd_valid hP hQ))
        (edPointAdd_valid (edPointDouble_valid hP) (edPointDouble_valid hQ)),
      aff_edPointDouble (edPointAdd_valid hP hQ), aff_edPointAdd hP hQ,
      aff_edPointAdd (edPointDouble_valid hP) (edPointDouble_valid hQ),
      aff_edPointDouble hP, aff_edPointDouble hQ]
  rw [affAdd_assoc hp hq (affAdd_onAff hp hq), ← affAdd_assoc hq hp hq, affAdd_comm (aff Q) (aff P),
      affAdd_assoc hp hq hq, ← affAdd_assoc hp hp (affAdd_onAff hq hq)]

theorem edPointMul8_add {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointMul8 (edPointAdd P Q)).Equiv (edPointAdd (edPointMul8 P) (edPointMul8 Q)) := by
  have h2P := edPointDouble_valid hP; have h2Q := edPointDouble_valid hQ
  have h4P := edPointDouble_valid h2P; have h4Q := edPointDouble_valid h2Q
  have d1 := (extPointEquiv_iff_aff (edPointDouble_valid (edPointAdd_valid hP hQ))
    (edPointAdd_valid h2P h2Q)).mp (edPointDouble_add hP hQ)
  have d2 := (extPointEquiv_iff_aff (edPointDouble_valid (edPointAdd_valid h2P h2Q))
    (edPointAdd_valid h4P h4Q)).mp (edPointDouble_add h2P h2Q)
  have d3 := (extPointEquiv_iff_aff (edPointDouble_valid (edPointAdd_valid h4P h4Q))
    (edPointAdd_valid (edPointMul8_valid hP) (edPointMul8_valid hQ))).mp (edPointDouble_add h4P h4Q)
  rw [extPointEquiv_iff_aff (edPointMul8_valid (edPointAdd_valid hP hQ))
        (edPointAdd_valid (edPointMul8_valid hP) (edPointMul8_valid hQ))]
  unfold edPointMul8 at d3 ⊢
  rw [aff_edPointDouble (edPointDouble_valid (edPointDouble_valid (edPointAdd_valid hP hQ))),
      aff_edPointDouble (edPointDouble_valid (edPointAdd_valid hP hQ)), d1,
      ← aff_edPointDouble (edPointAdd_valid h2P h2Q), d2,
      ← aff_edPointDouble (edPointAdd_valid h4P h4Q), d3]

private theorem edPointNeg_add {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointNeg (edPointAdd P Q)).Equiv (edPointAdd (edPointNeg P) (edPointNeg Q)) := by
  rw [extPointEquiv_iff_aff (edPointNeg_valid (edPointAdd_valid hP hQ))
        (edPointAdd_valid (edPointNeg_valid hP) (edPointNeg_valid hQ)),
      aff_edPointNeg (edPointAdd_valid hP hQ), aff_edPointAdd hP hQ,
      aff_edPointAdd (edPointNeg_valid hP) (edPointNeg_valid hQ),
      aff_edPointNeg hP, aff_edPointNeg hQ]
  exact affAdd_neg_add (aff_onCurve hP).1 (aff_onCurve hQ).1

/-! ## 2. Scalar Multiplication, `edOddMul`, & Straus/NAF Step-Invariant Algebra -/

/-- Natural scalar multiplication `[n]P` by repeated addition (`[0]P = Id`, `[n+1]P = [n]P + P`). -/
@[expose] def edNMul : Nat → ExtPoint → ExtPoint
  | 0, _ => edPointNeutral
  | n + 1, P => edPointAdd (edNMul n P) P

/-- Signed integer scalar multiplication `[k]P` (`k : Int`). -/
@[expose] def edZMul : Int → ExtPoint → ExtPoint
  | Int.ofNat n, P => edNMul n P
  | Int.negSucc n, P => edPointNeg (edNMul (n + 1) P)

theorem edNMul_valid {P : ExtPoint} (hP : P.Valid) : ∀ n, (edNMul n P).Valid
  | 0 => edPointNeutral_valid
  | n + 1 => edPointAdd_valid (edNMul_valid hP n) hP

theorem edZMul_valid {P : ExtPoint} (hP : P.Valid) : ∀ k, (edZMul k P).Valid
  | Int.ofNat n => edNMul_valid hP n
  | Int.negSucc n => edPointNeg_valid (edNMul_valid hP (n + 1))

theorem aff_edNMul_add {P : ExtPoint} (hP : P.Valid) (m n : Nat) :
    aff (edNMul (m + n) P) = affAdd (aff (edNMul m P)) (aff (edNMul n P)) := by
  induction n with
  | zero => rw [Nat.add_zero, edNMul, aff_edPointNeutral, affAdd_zero_right]
  | succ n ih =>
    rw [Nat.add_succ, edNMul, edNMul, aff_edPointAdd (edNMul_valid hP (m + n)) hP,
        aff_edPointAdd (edNMul_valid hP n) hP, ih,
        affAdd_assoc (aff_onCurve (edNMul_valid hP m)).1 (aff_onCurve (edNMul_valid hP n)).1
          (aff_onCurve hP).1]

private theorem edNMul_add {P : ExtPoint} (hP : P.Valid) (m n : Nat) :
    (edNMul (m + n) P).Equiv (edPointAdd (edNMul m P) (edNMul n P)) := by
  rw [extPointEquiv_iff_aff (edNMul_valid hP (m + n))
        (edPointAdd_valid (edNMul_valid hP m) (edNMul_valid hP n)),
      aff_edPointAdd (edNMul_valid hP m) (edNMul_valid hP n), aff_edNMul_add hP m n]

private theorem edNMul_two_mul {P : ExtPoint} (hP : P.Valid) (n : Nat) :
    (edNMul (2 * n) P).Equiv (edPointDouble (edNMul n P)) := by
  rw [extPointEquiv_iff_aff (edNMul_valid hP (2 * n)) (edPointDouble_valid (edNMul_valid hP n)),
      Nat.two_mul, aff_edNMul_add hP n n, aff_edPointDouble (edNMul_valid hP n)]

private theorem edNMul_mul {P : ExtPoint} (hP : P.Valid) (m n : Nat) :
    (edNMul (m * n) P).Equiv (edNMul m (edNMul n P)) := by
  rw [extPointEquiv_iff_aff (edNMul_valid hP (m * n)) (edNMul_valid (edNMul_valid hP n) m)]
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [Nat.succ_mul, aff_edNMul_add hP (m * n) n, edNMul,
        aff_edPointAdd (edNMul_valid (edNMul_valid hP n) m) (edNMul_valid hP n), ih]

private theorem edNMul_neg {P : ExtPoint} (hP : P.Valid) (n : Nat) :
    (edNMul n (edPointNeg P)).Equiv (edPointNeg (edNMul n P)) := by
  rw [extPointEquiv_iff_aff (edNMul_valid (edPointNeg_valid hP) n)
        (edPointNeg_valid (edNMul_valid hP n))]
  induction n with
  | zero =>
    rw [edNMul, edNMul, aff_edPointNeg edPointNeutral_valid, aff_edPointNeutral]
    unfold affNeg affZero; exact Prod.ext fp_neg_zero rfl
  | succ n ih =>
    rw [edNMul, edNMul, aff_edPointAdd (edNMul_valid (edPointNeg_valid hP) n) (edPointNeg_valid hP),
        aff_edPointNeg (edPointAdd_valid (edNMul_valid hP n) hP),
        aff_edPointAdd (edNMul_valid hP n) hP,
        affAdd_neg_add (aff_onCurve (edNMul_valid hP n)).1 (aff_onCurve hP).1,
        ih, aff_edPointNeg (edNMul_valid hP n), aff_edPointNeg hP]

theorem edNMul_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    ∀ n, (edNMul n P).Equiv (edNMul n Q)
  | 0 => extPointEquiv_refl edPointNeutral
  | n + 1 => edPointAdd_congr (edNMul_valid hP n) (edNMul_valid hQ n) hP hQ
      (edNMul_congr hP hQ h n) h

private theorem aff_edNMul_add_point {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (n : Nat) :
    aff (edNMul n (edPointAdd P Q)) = affAdd (aff (edNMul n P)) (aff (edNMul n Q)) := by
  induction n with
  | zero => rw [edNMul, edNMul, edNMul, aff_edPointNeutral, affAdd_zero_left]
  | succ n ih =>
    have hPQ := edPointAdd_valid hP hQ
    have h1 := (aff_onCurve (edNMul_valid hP n)).1; have h2 := (aff_onCurve (edNMul_valid hQ n)).1
    have hp := (aff_onCurve hP).1; have hq := (aff_onCurve hQ).1
    rw [edNMul, edNMul, edNMul, aff_edPointAdd (edNMul_valid hPQ n) hPQ, ih, aff_edPointAdd hP hQ,
        aff_edPointAdd (edNMul_valid hP n) hP, aff_edPointAdd (edNMul_valid hQ n) hQ,
        affAdd_assoc h1 h2 (affAdd_onAff hp hq), ← affAdd_assoc h2 hp hq,
        affAdd_comm (aff (edNMul n Q)),
        affAdd_assoc hp h2 hq, ← affAdd_assoc h1 hp (affAdd_onAff h2 hq)]

private theorem aff_edNMul_one {P : ExtPoint} (hP : P.Valid) : aff (edNMul 1 P) = aff P := by
  rw [edNMul, edNMul, aff_edPointAdd edPointNeutral_valid hP, aff_edPointNeutral, affAdd_zero_left]

theorem aff_edNMul_two {P : ExtPoint} (hP : P.Valid) :
    aff (edNMul 2 P) = affAdd (aff P) (aff P) := by
  rw [edNMul, aff_edPointAdd (edNMul_valid hP 1) hP, aff_edNMul_one hP]

private theorem edScalarmultAux_equiv {P : ExtPoint} (hP : P.Valid) :
    ∀ rem k Q, Q.Valid →
      (edScalarmultAux rem k P Q).Equiv
        (edPointAdd (edNMul (2 ^ rem) Q) (edNMul (k % 2 ^ rem) P))
  | 0, k, Q, hQ => by
    rw [extPointEquiv_iff_aff (edScalarmultAux_valid hP 0 k Q hQ)
          (edPointAdd_valid (edNMul_valid hQ (2 ^ 0)) (edNMul_valid hP (k % 2 ^ 0)))]
    simp only [edScalarmultAux, Nat.pow_zero, Nat.mod_one]
    rw [aff_edPointAdd (edNMul_valid hQ 1) (edNMul_valid hP 0), aff_edNMul_one hQ, edNMul,
        aff_edPointNeutral, affAdd_zero_right]
  | r + 1, k, Q, hQ => by
    have h2Q := edPointDouble_valid hQ
    have hMod : k % 2 ^ (r + 1) = (k / 2 ^ r % 2) * 2 ^ r + k % 2 ^ r := by
      have h1 := Nat.mod_add_div (k % 2 ^ (r + 1)) (2 ^ r)
      have h2 : k % 2 ^ (r + 1) % 2 ^ r = k % 2 ^ r :=
        Nat.mod_mod_of_dvd k ⟨2, by rw [Nat.pow_succ]⟩
      have h3 : (k % 2 ^ (r + 1)) / 2 ^ r = (k / 2 ^ r) % 2 := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_left_div_self]
      rw [h2, h3, Nat.mul_comm (2 ^ r), Nat.add_comm] at h1; exact h1.symm
    have hDbl : aff (edNMul (2 ^ r) (edPointDouble Q)) = aff (edNMul (2 ^ (r + 1)) Q) := by
      have h2Eq : (edPointDouble Q).Equiv (edNMul 2 Q) := by
        rw [extPointEquiv_iff_aff h2Q (edNMul_valid hQ 2), aff_edPointDouble hQ, aff_edNMul_two hQ]
      have hc := (extPointEquiv_iff_aff (edNMul_valid h2Q (2 ^ r))
        (edNMul_valid (edNMul_valid hQ 2) (2 ^ r))).mp
        (edNMul_congr h2Q (edNMul_valid hQ 2) h2Eq (2 ^ r))
      have hm := (extPointEquiv_iff_aff (edNMul_valid hQ (2 ^ r * 2))
        (edNMul_valid (edNMul_valid hQ 2) (2 ^ r))).mp (edNMul_mul hQ (2 ^ r) 2)
      rw [hc, ← hm, ← Nat.pow_succ]
    rw [extPointEquiv_iff_aff (edScalarmultAux_valid hP (r + 1) k Q hQ)
          (edPointAdd_valid (edNMul_valid hQ (2 ^ (r + 1))) (edNMul_valid hP (k % 2 ^ (r + 1)))),
        aff_edPointAdd (edNMul_valid hQ (2 ^ (r + 1))) (edNMul_valid hP (k % 2 ^ (r + 1)))]
    unfold edScalarmultAux; dsimp only
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ r) with hb | hb
    · simp only [hb, Nat.zero_ne_one, ↓reduceIte]
      have hIH := (extPointEquiv_iff_aff (edScalarmultAux_valid hP r k (edPointDouble Q) h2Q)
        (edPointAdd_valid (edNMul_valid h2Q (2 ^ r)) (edNMul_valid hP (k % 2 ^ r)))).mp
        (edScalarmultAux_equiv hP r k (edPointDouble Q) h2Q)
      rw [hIH, aff_edPointAdd (edNMul_valid h2Q (2 ^ r)) (edNMul_valid hP (k % 2 ^ r)),
          hDbl, hMod, hb, Nat.zero_mul, Nat.zero_add]
    · simp only [hb, ↓reduceIte]
      have hQP := edPointAdd_valid h2Q hP
      have hIH := (extPointEquiv_iff_aff
        (edScalarmultAux_valid hP r k (edPointAdd (edPointDouble Q) P) hQP)
        (edPointAdd_valid (edNMul_valid hQP (2 ^ r)) (edNMul_valid hP (k % 2 ^ r)))).mp
        (edScalarmultAux_equiv hP r k (edPointAdd (edPointDouble Q) P) hQP)
      rw [hIH, aff_edPointAdd (edNMul_valid hQP (2 ^ r)) (edNMul_valid hP (k % 2 ^ r)),
          aff_edNMul_add_point h2Q hP (2 ^ r), hDbl, hMod, hb, Nat.one_mul,
          aff_edNMul_add hP (2 ^ r) (k % 2 ^ r),
          affAdd_assoc (aff_onCurve (edNMul_valid hQ (2 ^ (r + 1)))).1
            (aff_onCurve (edNMul_valid hP (2 ^ r))).1 (aff_onCurve (edNMul_valid hP (k % 2 ^ r))).1]

/-- Exact equivalence between 256-bit MSb-first `edScalarmult k P` and algebraic `edNMul k P`
for all `k < 2^256` and valid `P`. -/
theorem edScalarmult_equiv_edNMul {P : ExtPoint} (hP : P.Valid) {k : Nat} (hk : k < 2 ^ 256) :
    (edScalarmult k P).Equiv (edNMul k P) := by
  have hNeu : ∀ n, aff (edNMul n edPointNeutral) = affZero := by
    intro n; induction n with
    | zero => exact aff_edPointNeutral
    | succ n ih =>
      rw [edNMul, aff_edPointAdd (edNMul_valid edPointNeutral_valid n) edPointNeutral_valid,
          ih, aff_edPointNeutral, affAdd_zero_left]
  rw [extPointEquiv_iff_aff (edScalarmult_valid hP k) (edNMul_valid hP k)]
  have h1 := (extPointEquiv_iff_aff (edScalarmult_valid hP k)
    (edPointAdd_valid (edNMul_valid edPointNeutral_valid (2 ^ 256))
      (edNMul_valid hP (k % 2 ^ 256)))).mp
    (edScalarmultAux_equiv hP 256 k edPointNeutral edPointNeutral_valid)
  rw [h1, aff_edPointAdd (edNMul_valid edPointNeutral_valid (2 ^ 256))
        (edNMul_valid hP (k % 2 ^ 256)),
      hNeu, affAdd_zero_left, Nat.mod_eq_of_lt hk]

private theorem edScalarmult_neg {P : ExtPoint} (hP : P.Valid) {k : Nat} (hk : k < 2 ^ 256) :
    (edScalarmult k (edPointNeg P)).Equiv (edPointNeg (edScalarmult k P)) :=
  extPointEquiv_trans (edNMul_valid (edPointNeg_valid hP) k)
    (edScalarmult_equiv_edNMul (edPointNeg_valid hP) hk)
    (extPointEquiv_trans (edPointNeg_valid (edNMul_valid hP k)) (edNMul_neg hP k)
      (edPointNeg_congr (edNMul_valid hP k) (edScalarmult_valid hP k)
        (extPointEquiv_symm (edScalarmult_equiv_edNMul hP hk))))

/-- `edOddMul P j` (`NafLookupTable5` entry `j`) represents `[2*j + 1]P`. -/
theorem edOddMul_equiv_edNMul {P : ExtPoint} (hP : P.Valid) :
    ∀ j, (edOddMul P j).Equiv (edNMul (2 * j + 1) P)
  | 0 => extPointEquiv_symm (edPointAdd_neutral_left P)
  | j + 1 => by
    rw [extPointEquiv_iff_aff (edOddMul_valid hP (j + 1)) (edNMul_valid hP (2 * (j + 1) + 1)),
        edOddMul_succ, aff_edPointAdd (edPointDouble_valid hP) (edOddMul_valid hP j),
        aff_edPointDouble hP,
        (extPointEquiv_iff_aff (edOddMul_valid hP j) (edNMul_valid hP (2 * j + 1))).mp
          (edOddMul_equiv_edNMul hP j),
        show 2 * (j + 1) + 1 = 2 + (2 * j + 1) from by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 * j) 2, Nat.add_assoc],
        aff_edNMul_add hP 2 (2 * j + 1),
        aff_edNMul_two hP]

private theorem edZMul_neg {P : ExtPoint} (hP : P.Valid) (a : Int) :
    (edZMul (-a) P).Equiv (edPointNeg (edZMul a P)) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change edPointNeutral.Equiv (edPointNeg edPointNeutral)
      rw [extPointEquiv_iff_aff edPointNeutral_valid (edPointNeg_valid edPointNeutral_valid),
          aff_edPointNeg edPointNeutral_valid, aff_edPointNeutral]
      unfold affNeg affZero; exact Prod.ext fp_neg_zero.symm rfl
    | succ n => exact extPointEquiv_refl _
  | negSucc n => exact extPointEquiv_symm (edPointNeg_neg (edNMul_valid hP (n + 1)))

private theorem aff_edZMul_add {P : ExtPoint} (hP : P.Valid) (a b : Int) :
    aff (edZMul (a + b) P) = affAdd (aff (edZMul a P)) (aff (edZMul b P)) := by
  have hSubNat : ∀ m n : Nat,
      aff (edZMul ((m : Int) - (n : Int)) P) =
        affAdd (aff (edNMul m P)) (affNeg (aff (edNMul n P))) := by
    intro m n
    by_cases hle : n ≤ m
    · rw [(Int.ofNat_sub hle).symm]
      change aff (edNMul (m - n) P) = _
      have hm := aff_edNMul_add hP (m - n) n; rw [Nat.sub_add_cancel hle] at hm
      rw [hm, affAdd_assoc (aff_onCurve (edNMul_valid hP (m - n))).1
            (aff_onCurve (edNMul_valid hP n)).1 (onAff_neg (aff_onCurve (edNMul_valid hP n)).1),
          affAdd_neg_right (aff_onCurve (edNMul_valid hP n)).1, affAdd_zero_right]
    · have hlt : m < n := Nat.lt_of_not_ge hle
      have hPos : 0 < n - m := Nat.sub_pos_of_lt hlt
      let k := n - m - 1
      have hSub1 : k + 1 = n - m := Nat.sub_add_cancel hPos
      have hmn : m + (k + 1) = n := by rw [hSub1, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have hInt : (m : Int) - (n : Int) = Int.negSucc k := by
        rw [← hmn, Int.natCast_add, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc,
            Int.add_right_neg, Int.zero_add]; rfl
      rw [hInt]
      change aff (edPointNeg (edNMul (k + 1) P)) = _
      rw [hSub1, aff_edPointNeg (edNMul_valid hP (n - m))]
      have hn := aff_edNMul_add hP (n - m) m; rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)] at hn
      rw [hn, affAdd_neg_add (aff_onCurve (edNMul_valid hP (n - m))).1
            (aff_onCurve (edNMul_valid hP m)).1,
          affAdd_comm (affNeg (aff (edNMul (n - m) P))),
          ← affAdd_assoc (aff_onCurve (edNMul_valid hP m)).1
            (onAff_neg (aff_onCurve (edNMul_valid hP m)).1)
            (onAff_neg (aff_onCurve (edNMul_valid hP (n - m))).1),
          affAdd_neg_right (aff_onCurve (edNMul_valid hP m)).1, affAdd_zero_left]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact aff_edNMul_add hP m n
    | negSucc n =>
      rw [show Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) from by
            rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.sub_eq_add_neg]; rfl,
          hSubNat m (n + 1)]; dsimp only [edZMul]; rw [aff_edPointNeg (edNMul_valid hP (n + 1))]
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [show Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) from by
            rw [Int.add_comm, Int.ofNat_eq_natCast, Int.negSucc_eq, Int.sub_eq_add_neg]; rfl,
          hSubNat n (m + 1), affAdd_comm]; dsimp only [edZMul]
      rw [aff_edPointNeg (edNMul_valid hP (m + 1))]
    | negSucc n =>
      rw [show Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) from rfl]
      dsimp only [edZMul]
      rw [show m + n + 1 + 1 = (m + 1) + (n + 1) from by
            rw [Nat.add_assoc m n 1, Nat.add_comm n 1, ← Nat.add_assoc m 1 n, Nat.add_assoc,
                Nat.add_comm 1 n],
          aff_edPointNeg (edNMul_valid hP ((m + 1) + (n + 1))), aff_edNMul_add hP (m + 1) (n + 1),
          affAdd_neg_add (aff_onCurve (edNMul_valid hP (m + 1))).1
            (aff_onCurve (edNMul_valid hP (n + 1))).1,
          aff_edPointNeg (edNMul_valid hP (m + 1)), aff_edPointNeg (edNMul_valid hP (n + 1))]

private theorem edZMul_add {P : ExtPoint} (hP : P.Valid) (a b : Int) :
    (edZMul (a + b) P).Equiv (edPointAdd (edZMul a P) (edZMul b P)) := by
  rw [extPointEquiv_iff_aff (edZMul_valid hP (a + b))
        (edPointAdd_valid (edZMul_valid hP a) (edZMul_valid hP b)),
      aff_edPointAdd (edZMul_valid hP a) (edZMul_valid hP b), aff_edZMul_add hP a b]

private theorem edZMul_two_mul {P : ExtPoint} (hP : P.Valid) (a : Int) :
    (edZMul (2 * a) P).Equiv (edPointDouble (edZMul a P)) := by
  rw [extPointEquiv_iff_aff (edZMul_valid hP (2 * a)) (edPointDouble_valid (edZMul_valid hP a)),
      Int.two_mul, aff_edZMul_add hP a a, aff_edPointDouble (edZMul_valid hP a)]

/-- **Straus Double-Scalar-Multiplication Loop-Step Invariant (`<= std3`):**
For any `A.Valid`, `B.Valid`, accumulator `Q ≡ [u]A + [v]B`, and signed NAF digits `dA, dB : Int`,
doubling `Q` and adding `[dA]A` and `[dB]B` yields `[2*u + dA]A + [2*v + dB]B`. -/
theorem edZMul_straus_step {A B Q : ExtPoint} (hA : A.Valid) (hB : B.Valid) (hQ : Q.Valid)
    (u v dA dB : Int) (hInv : Q.Equiv (edPointAdd (edZMul u A) (edZMul v B))) :
    (edPointAdd (edPointAdd (edPointDouble Q) (edZMul dA A)) (edZMul dB B)).Equiv
      (edPointAdd (edZMul (2 * u + dA) A) (edZMul (2 * v + dB) B)) := by
  have hu := edZMul_valid hA u; have hv := edZMul_valid hB v
  have hdA := edZMul_valid hA dA; have hdB := edZMul_valid hB dB
  have h2u := edZMul_valid hA (2 * u); have h2v := edZMul_valid hB (2 * v)
  have hQEq := (extPointEquiv_iff_aff hQ (edPointAdd_valid hu hv)).mp hInv
  rw [aff_edPointAdd hu hv] at hQEq
  rw [extPointEquiv_iff_aff
        (edPointAdd_valid (edPointAdd_valid (edPointDouble_valid hQ) hdA) hdB)
        (edPointAdd_valid (edZMul_valid hA (2 * u + dA)) (edZMul_valid hB (2 * v + dB))),
      aff_edPointAdd (edPointAdd_valid (edPointDouble_valid hQ) hdA) hdB,
      aff_edPointAdd (edPointDouble_valid hQ) hdA, aff_edPointDouble hQ, hQEq,
      aff_edPointAdd (edZMul_valid hA (2 * u + dA)) (edZMul_valid hB (2 * v + dB)),
      aff_edZMul_add hA (2 * u) dA, aff_edZMul_add hB (2 * v) dB,
      Int.two_mul u, aff_edZMul_add hA u u,
      Int.two_mul v, aff_edZMul_add hB v v]
  have au := (aff_onCurve hu).1; have av := (aff_onCurve hv).1
  have adA := (aff_onCurve hdA).1; have adB := (aff_onCurve hdB).1
  have a2u := affAdd_onAff au au; have a2v := affAdd_onAff av av
  rw [affAdd_assoc au av (affAdd_onAff au av), ← affAdd_assoc av au av,
      affAdd_comm (aff (edZMul v B)),
      affAdd_assoc au av av, ← affAdd_assoc au au a2v,
      affAdd_assoc a2u a2v adA, affAdd_comm (affAdd (aff (edZMul v B)) _),
      ← affAdd_assoc a2u adA a2v, affAdd_assoc (affAdd_onAff a2u adA) a2v adB]

/-- Horner descending evaluation of a 256-digit NAF array equals `nafSum naf`. -/
private def nafHorner (naf : Nat → UInt8) : Nat → Int
  | 0 => 0
  | k + 1 => i8Val (naf 0) + 2 * nafHorner (fun i => naf (i + 1)) k

private theorem nafSumPrefix_shift (naf : Nat → UInt8) :
    ∀ n, nafSumPrefix naf (n + 1) = i8Val (naf 0) + 2 * nafSumPrefix (fun i => naf (i + 1)) n
  | 0 => by simp [nafSumPrefix]
  | n + 1 => by
    rw [nafSumPrefix, nafSumPrefix_shift naf n, nafSumPrefix, Int.mul_add, Int.add_assoc]
    congr 1; congr 1
    rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (2 : Int), Int.mul_assoc]

private theorem nafHorner_eq_nafSumPrefix (naf : Nat → UInt8) :
    ∀ n, nafHorner naf n = nafSumPrefix naf n
  | 0 => rfl
  | n + 1 => by rw [nafHorner, nafSumPrefix_shift, nafHorner_eq_nafSumPrefix]

/-! ## 3. `edPointEncode` Injectivity, Round-Trip, & RFC 8032 Finale Bridge -/

theorem edPointEncode_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    edPointEncode P = edPointEncode Q := by
  have hAff := (extPointEquiv_iff_aff hP hQ).mp h
  have hEx : feMul P.X (feInv P.Z) = feMul Q.X (feInv Q.Z) := by
    have hv := congrArg (fun p => p.1.val) hAff
    change (P.X % p25519 * (feInv P.Z % p25519)) % p25519 =
           (Q.X % p25519 * (feInv Q.Z % p25519)) % p25519 at hv
    rwa [← Nat.mul_mod, ← Nat.mul_mod] at hv
  have hEy : feMul P.Y (feInv P.Z) = feMul Q.Y (feInv Q.Z) := by
    have hv := congrArg (fun p => p.2.val) hAff
    change (P.Y % p25519 * (feInv P.Z % p25519)) % p25519 =
           (Q.Y % p25519 * (feInv Q.Z % p25519)) % p25519 at hv
    rwa [← Nat.mul_mod, ← Nat.mul_mod] at hv
  dsimp only [edPointEncode]; rw [hEx, hEy]

/-- **Injectivity of RFC 8032 Point Compression (`edPointEncode_inj`, `<= std3`):**
Two `Valid` extended points with equal 32-byte encodings are projectively equivalent (`P.Equiv Q`).
-/
theorem edPointEncode_inj {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    (hEnc : edPointEncode P = edPointEncode Q) : P.Equiv Q := by
  rw [extPointEquiv_iff_aff hP hQ]
  let xP := feMul P.X (feInv P.Z); let yP := feMul P.Y (feInv P.Z)
  let xQ := feMul Q.X (feInv Q.Z); let yQ := feMul Q.Y (feInv Q.Z)
  have hp255 : p25519 < 2 ^ 255 := by decide +kernel
  have hyP : yP < 2 ^ 255 := Nat.lt_trans (feMul_lt _ _) hp255
  have hyQ : yQ < 2 ^ 255 := Nat.lt_trans (feMul_lt _ _) hp255
  have hVal : yP + xP % 2 * 2 ^ 255 = yQ + xQ % 2 * 2 ^ 255 := by
    have hL := congrArg leBytesToNat hEnc; dsimp only [edPointEncode] at hL
    rw [leBytesToNat_natToLEBytes, leBytesToNat_natToLEBytes] at hL
    have hxP2 : xP % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hxQ2 : xQ % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h256 : 2 ^ (8 * 32) = 2 * 2 ^ 255 := by decide +kernel
    have hLtP : yP + xP % 2 * 2 ^ 255 < 2 ^ (8 * 32) := by
      rw [h256, Nat.two_mul]
      exact Nat.add_lt_add_of_lt_of_le hyP
        (Nat.le_trans (Nat.mul_le_mul_right _ hxP2) (Nat.le_of_eq (Nat.one_mul _)))
    have hLtQ : yQ + xQ % 2 * 2 ^ 255 < 2 ^ (8 * 32) := by
      rw [h256, Nat.two_mul]
      exact Nat.add_lt_add_of_lt_of_le hyQ
        (Nat.le_trans (Nat.mul_le_mul_right _ hxQ2) (Nat.le_of_eq (Nat.one_mul _)))
    change (yP + xP % 2 * 2 ^ 255) % 2 ^ (8 * 32) = (yQ + xQ % 2 * 2 ^ 255) % 2 ^ (8 * 32) at hL
    rwa [Nat.mod_eq_of_lt hLtP, Nat.mod_eq_of_lt hLtQ] at hL
  have hyEq : yP = yQ := by
    have hM := congrArg (· % 2 ^ 255) hVal
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
         Nat.mod_eq_of_lt hyP, Nat.mod_eq_of_lt hyQ] at hM
  have hPar : xP % 2 = xQ % 2 := by
    rw [hyEq] at hVal
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 255) (Nat.add_left_cancel hVal)
  have hFpXP : toFp xP = (aff P).1 := toFp_feMul _ _
  have hFpYP : toFp yP = (aff P).2 := toFp_feMul _ _
  have hFpXQ : toFp xQ = (aff Q).1 := toFp_feMul _ _
  have hFpYQ : toFp yQ = (aff Q).2 := toFp_feMul _ _
  have cP := (aff_onCurve hP).1; have cQ := (aff_onCurve hQ).1
  unfold OnAff at cP cQ; rw [← hFpXP, ← hFpYP] at cP; rw [← hFpXQ, ← hFpYQ] at cQ
  have hYfp : toFp yP = toFp yQ := congrArg toFp hyEq
  have hDenNe : 1 + toFp edD * (toFp yP * toFp yP) ≠ 0 := fun h0 => by
    by_cases hy0 : toFp yP = 0
    · rw [hy0] at h0; exact absurd h0 (by decide)
    · exact fp_div_neg_sq_ne_edD (u := 1) hy0
        ((fp_neg_unique h0).symm.trans (congrArg (-·) (Fin.mul_one 1).symm))
  have hSqEq : toFp xP * toFp xP = toFp xQ * toFp xQ := by
    apply fp_mul_cancel_left hDenNe
    rw [hYfp] at cP ⊢
    have hSub : ∀ x y : Fp, y * y = x * x + 1 + toFp edD * ((x * y) * (x * y)) →
        (1 + toFp edD * (y * y)) * (x * x) = y * y - 1 := fun x y hc => by
      rw [fp_add_mul, Fin.one_mul, Fin.mul_assoc (toFp edD), Fin.mul_comm (y * y),
          fp_mul_ac4 x x y y]
      exact (fp_add_sub_cancel_right _ 1).symm.trans (by
        rw [fp_add_assoc (x * x), fp_add_comm (toFp edD * _), ← fp_add_assoc (x * x), ← hc])
    exact (hSub _ _ cP).trans (hSub _ _ cQ).symm
  have hXfp : toFp xP = toFp xQ := by
    have hDiff : (toFp xP - toFp xQ) * (toFp xP + toFp xQ) = 0 := by
      rw [fp_diff_sq, hSqEq, fp_sub_self]
    rcases fp_mul_zero_iff.mp hDiff with hS | hN
    · exact fp_eq_of_sub_eq_zero hS
    · have hSum : (xP + xQ) % p25519 = 0 := by
        have hv := congrArg Fin.val hN
        change (xP % p25519 + xQ % p25519) % p25519 = 0 at hv; rwa [← Nat.add_mod] at hv
      have hLtP : xP < p25519 := feMul_lt P.X (feInv P.Z)
      have hLtQ : xQ < p25519 := feMul_lt Q.X (feInv Q.Z)
      by_cases h0 : xP + xQ = 0
      · rw [Nat.eq_zero_of_add_eq_zero_right h0, Nat.eq_zero_of_add_eq_zero_left h0]
      · rcases Nat.dvd_of_mod_eq_zero hSum with ⟨k, hk⟩
        have hEqP : xP + xQ = p25519 := by
          have hSumLt : xP + xQ < 2 * p25519 := by
            rw [Nat.two_mul]; exact Nat.add_lt_add hLtP hLtQ
          cases k with
          | zero => rw [Nat.mul_zero] at hk; exact absurd hk h0
          | succ k =>
            cases k with
            | zero => simpa using hk
            | succ k =>
              have hGe : 2 * p25519 ≤ p25519 * (k + 2) := by
                rw [Nat.mul_comm 2 p25519]
                exact Nat.mul_le_mul_left p25519 (Nat.le_add_left 2 k)
              rw [hk] at hSumLt
              exact absurd hSumLt (Nat.not_lt_of_ge hGe)
        have hpOdd : p25519 % 2 = 1 := by decide +kernel
        have hEven : (xP + xQ) % 2 = 0 := by
          rw [Nat.add_mod, hPar, ← Nat.two_mul, Nat.mul_mod_right]
        rw [hEqP, hpOdd] at hEven; exact absurd hEven (by decide)
  exact Prod.ext (by rw [← hFpXP, ← hFpXQ, hXfp]) (by rw [← hFpYP, ← hFpYQ, hYfp])

private theorem ring_sq_factor (z : Fp) (h : z * z = 1) :
    (z - 1) * (z + 1) = 0 := by
  rw [fp_diff_sq, h, Fin.mul_one, fp_sub_self]
private theorem ring_unit_mul (a z : Fp) :
    (z - 1 = 0 → a * z = a) ∧ (z + 1 = 0 → a * z = -a) :=
  ⟨fun h => by rw [fp_eq_of_sub_eq_zero h, Fin.mul_one],
   fun h => by rw [fp_add_comm z 1] at h; rw [(fp_neg_unique h).symm, fp_mul_neg, Fin.mul_one]⟩
private theorem ring_zero_facts (v a : Fp) :
    v * (0 * 0) = 0 ∧ (-a = 0 → a = 0) ∧ (a + 1 = 0 → a = -(1 * 1)) :=
  ⟨by rw [Fin.mul_zero, Fin.mul_zero],
   fun h => by have h1 := congrArg (-·) h; rwa [fp_neg_neg, fp_neg_zero] at h1,
   fun h => (fp_neg_unique (fp_add_comm a 1 ▸ h)).symm.trans (congrArg (-·) (Fin.mul_one 1).symm)⟩
private theorem ring_mul4_assoc (a b : Fp) :
    a * (b * b * b * b) = a * ((b * b) * (b * b)) := by
  rw [Fin.mul_assoc (b * b)]
private theorem nat_mul_sq_swap (a b : Nat) : a * b * (a * b) = (a * a) * (b * b) := by
  rw [Nat.mul_assoc a b (a * b), ← Nat.mul_assoc b a b, Nat.mul_comm b a,
      Nat.mul_assoc a b b, ← Nat.mul_assoc a a (b * b)]

private theorem ring_decode_identities (d x y u v : Fp)
    (hc : y * y = x * x + 1 + d * ((x * y) * (x * y)))
    (hu : u = y * y - 1) (hv : v = d * (y * y) + 1) :
    v * (x * x) = u ∧
    u * (((v * v) * v) * ((v * v) * (v * v))) = (x * (v * v * v * v)) * (x * (v * v * v * v)) ∧
    v * ((u * ((v * v) * v)) * (u * ((v * v) * v))) =
      u * (u * (((v * v) * v) * ((v * v) * (v * v)))) := by
  have h1 : v * (x * x) = u := by
    rw [hu, hv, fp_add_mul, Fin.one_mul, Fin.mul_assoc d, Fin.mul_comm (y * y), fp_mul_ac4 x x y y,
        fp_add_comm]
    exact (fp_add_sub_cancel_right _ 1).symm.trans (by
      rw [fp_add_assoc (x * x), fp_add_comm (d * _), ← fp_add_assoc (x * x), ← hc])
  refine ⟨h1, ?_, ?_⟩
  · rw [← h1, fp_mul_ac4 x (v * v * v * v) x (v * v * v * v),
        Fin.mul_comm (v * (x * x)), Fin.mul_comm (x * x), ← Fin.mul_assoc]
    congr 1
    simp only [Fin.mul_assoc]
  · rw [fp_mul_ac4 u ((v * v) * v) u ((v * v) * v), fp_mul_left_comm v (u * u),
        Fin.mul_assoc u u]
    congr 2
    simp only [Fin.mul_assoc]

private theorem edPointDecodeX_some {y signBit u v cand : Nat}
    (hVC : feMul v (feSqr cand) = u ∨ feMul v (feSqr cand) = feNeg u)
    (hNo1 : feMul v (feSqr cand) = u → cand = 0 → signBit = 1 → False)
    (hNo2 : feMul v (feSqr cand) = feNeg u → feMul cand edSqrtM1 = 0 → signBit = 1 → False) :
    ∃ R, edPointDecodeX y signBit u v cand = some R := by
  unfold edPointDecodeX; dsimp only
  by_cases h1 : feMul v (feSqr cand) = u
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; dsimp only
    by_cases h0 : cand = 0 ∧ signBit = 1
    · exact False.elim (hNo1 h1 h0.1 h0.2)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; exact ⟨_, rfl⟩
  · rcases hVC with h1' | h2
    · exact absurd h1' h1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_left_of_eq_true _ _ (eq_true h2)]; dsimp only
      by_cases h0 : feMul cand edSqrtM1 = 0 ∧ signBit = 1
      · exact False.elim (hNo2 h2 h0.1 h0.2)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; exact ⟨_, rfl⟩

/-- **Exact Round-Trip (`edPointDecode_edPointEncode`, `<= std3`):**
For EVERY valid point `P.Valid`, `edPointDecode (edPointEncode P)` succeeds and returns a valid
canonical affine point `R` (`P.Equiv R`). Consequently, `verify_prehashed`'s `memcmp == 0`
automatically establishes `∃ R, edPointDecode (sig.take 32) = some R ∧ R'.Equiv R`! -/
theorem edPointDecode_edPointEncode {P : ExtPoint} (hP : P.Valid) :
    ∃ R : ExtPoint, edPointDecode (edPointEncode P) = some R ∧ P.Equiv R := by
  let x := feMul P.X (feInv P.Z); let y := feMul P.Y (feInv P.Z)
  have hxLt : x < p25519 := feMul_lt _ _; have hyLt : y < p25519 := feMul_lt _ _
  have hy255 : y < 2 ^ 255 := Nat.lt_trans hyLt (by decide +kernel)
  have hBsLen : (edPointEncode P).length = 32 := natToLEBytes_length 32 _
  have hRaw : leBytesToNat (edPointEncode P) = y + x % 2 * 2 ^ 255 := by
    dsimp only [edPointEncode]; rw [leBytesToNat_natToLEBytes]
    have h256 : 2 ^ (8 * 32) = 2 * 2 ^ 255 := by decide +kernel
    have hx2 : x % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    exact Nat.mod_eq_of_lt (by
      rw [h256, Nat.two_mul]
      exact Nat.add_lt_add_of_lt_of_le hy255
        (Nat.le_trans (Nat.mul_le_mul_right _ hx2) (Nat.le_of_eq (Nat.one_mul _))))
  have hYDec : leBytesToNat (edPointEncode P) % 2 ^ 255 = y := by
    rw [hRaw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy255]
  have hSbDec : leBytesToNat (edPointEncode P) / 2 ^ 255 = x % 2 := by
    rw [hRaw, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 255), Nat.div_eq_of_lt hy255, Nat.zero_add]
  let u := feSub (feSqr y) 1; let v := feAdd (feMul edD (feSqr y)) 1
  let v2 := feSqr v; let v3 := feMul v2 v; let v4 := feSqr v2; let v7 := feMul v3 v4
  let uv3 := feMul u v3; let uv7 := feMul u v7
  let cand := feMul uv3 (fePow252m3 uv7)
  have hFpX : toFp x = (aff P).1 := toFp_feMul _ _
  have hFpY : toFp y = (aff P).2 := toFp_feMul _ _
  have cP := (aff_onCurve hP).1; unfold OnAff at cP; rw [← hFpX, ← hFpY] at cP
  have hFpU : toFp u = toFp y * toFp y - 1 := by
    dsimp only [u]; rw [toFp_feSub, toFp_feSqr, toFp_one]
  have hFpV : toFp v = toFp edD * (toFp y * toFp y) + 1 := by
    dsimp only [v]; rw [toFp_feAdd, toFp_feMul, toFp_feSqr, toFp_one]
  obtain ⟨hVxx, hUv7Id, hVuv3Id⟩ :=
    ring_decode_identities (toFp edD) (toFp x) (toFp y) (toFp u) (toFp v) cP hFpU hFpV
  have hVNe : toFp v ≠ 0 := fun h0 => by
    rw [hFpV] at h0
    by_cases hy0 : toFp y = 0
    · rw [hy0] at h0; exact absurd h0 (by decide)
    · exact fp_div_neg_sq_ne_edD (u := 1) hy0 ((ring_zero_facts (0 : Fp) _).2.2 h0)
  have hVCand : feMul v (feSqr cand) = u ∨ feMul v (feSqr cand) = feNeg u := by
    by_cases hx0 : x = 0
    · left
      have hu0 : u = 0 := by
        have hFp0 : toFp u = 0 := by rw [← hVxx, hx0, toFp_zero, (ring_zero_facts (toFp v) 0).1]
        have h := congrArg Fin.val hFp0
        change u % p25519 = 0 at h; rwa [Nat.mod_eq_of_lt (feSub_lt _ _)] at h
      have hcand0 : cand = 0 := by dsimp only [cand, uv3]; rw [hu0]; simp [feMul]
      rw [hcand0, hu0]; simp [feSqr, feMul]
    · have hXNe : toFp x ≠ 0 := fun h0 => by
        have hv := congrArg Fin.val h0; change x % p25519 = 0 at hv
        rw [Nat.mod_eq_of_lt hxLt] at hv; exact hx0 hv
      let w : Nat := (x * (v * v * v * v)) % p25519
      have hFpW : toFp w = toFp x * (toFp v * toFp v * toFp v * toFp v) := by
        dsimp only [w]
        rw [show toFp ((x * (v * v * v * v)) % p25519) = toFp (x * (v * v * v * v)) from
              Fin.ext (Nat.mod_mod _ _)]
        simp only [toFp_mul]
      have hwNe : w % p25519 ≠ 0 := fun h0 => by
        have hF : toFp x * ((toFp v * toFp v) * (toFp v * toFp v)) = 0 := by
          have hW0 : toFp w = 0 := Fin.ext h0
          rw [hFpW, ring_mul4_assoc] at hW0; exact hW0
        rcases fp_mul_zero_iff.mp hF with h | h
        · exact hXNe h
        · rcases fp_mul_zero_iff.mp h with h | h <;>
            rcases fp_mul_zero_iff.mp h with h | h <;> exact hVNe h
      have huv7Eq : uv7 % p25519 = (w * w) % p25519 := by
        apply toFp_eq_iff.mp; rw [toFp_mul, hFpW]
        dsimp only [uv7, v7, v4, v3, v2]
        simp only [toFp_feMul, toFp_feSqr]; exact hUv7Id
      have hVcandEq : feMul v (feSqr cand) = (u * w ^ ((p25519 - 1) / 2)) % p25519 := by
        have hPow : fePow252m3 uv7 = uv7 ^ ((p25519 - 5) / 8) % p25519 := by
          rw [fePow252m3_eq_pow, fePowMod_eq_pow]
        have hSqrC : feSqr cand = (uv3 * uv3 % p25519 *
            (uv7 ^ (2 * ((p25519 - 5) / 8)) % p25519)) % p25519 := by
          dsimp only [cand, feSqr, feMul]
          rw [hPow, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_sq_swap,
              Nat.mul_mod (uv3 * uv3), ← Nat.mul_mod (uv7 ^ _), ← Nat.pow_add,
              (Nat.two_mul _).symm]
        have hVuv3 : (v * (uv3 * uv3)) % p25519 = (u * uv7) % p25519 := by
          apply toFp_eq_iff.mp; simp only [toFp_mul]
          dsimp only [uv7, uv3, v7, v4, v3, v2]; simp only [toFp_feMul, toFp_feSqr]; exact hVuv3Id
        calc feMul v (feSqr cand)
            = (v * ((uv3 * uv3 % p25519) *
                (uv7 ^ (2 * ((p25519 - 5) / 8)) % p25519))) % p25519 := by
              rw [hSqrC]; dsimp only [feMul]; rw [Nat.mul_mod v, Nat.mod_mod, ← Nat.mul_mod]
          _ = (u * uv7 ^ (1 + 2 * ((p25519 - 5) / 8))) % p25519 := by
              rw [← Nat.mul_assoc, Nat.mul_mod (v * (uv3 * uv3 % p25519)),
                  Nat.mul_mod v (uv3 * uv3 % p25519), Nat.mod_mod, ← Nat.mul_mod v, hVuv3,
                  Nat.mod_mod, ← Nat.mul_mod (u * uv7), Nat.mul_assoc,
                  ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.add_comm _ 1]
          _ = (u * w ^ ((p25519 - 1) / 2)) % p25519 := by
              rw [Nat.mul_mod u, Nat.pow_mod uv7, huv7Eq, ← Nat.pow_mod, ← Nat.pow_two,
                  ← Nat.pow_mul,
                  show 2 * (1 + 2 * ((p25519 - 5) / 8)) = (p25519 - 1) / 2 by decide +kernel,
                  ← Nat.mul_mod]
      have hWsq : toFp (w ^ ((p25519 - 1) / 2)) * toFp (w ^ ((p25519 - 1) / 2)) = 1 := by
        rw [← toFp_mul, ← Nat.pow_add,
            show (p25519 - 1) / 2 + (p25519 - 1) / 2 = p25519 - 1 by decide +kernel]
        apply Fin.ext; change w ^ (p25519 - 1) % p25519 = 1 % p25519
        rw [fermat_little p25519_prime (fun hd => hwNe (Nat.mod_eq_zero_of_dvd hd))]; decide +kernel
      rcases fp_mul_zero_iff.mp (ring_sq_factor _ hWsq) with hP1 | hM1
      · left; rw [hVcandEq]
        have hv := toFp_eq_iff.mp
          (by rw [toFp_mul]; exact (ring_unit_mul (toFp u) _).1 hP1 :
            toFp (u * w ^ ((p25519 - 1) / 2)) = toFp u)
        rwa [Nat.mod_eq_of_lt (feSub_lt _ _)] at hv
      · right; rw [hVcandEq]
        have hv := toFp_eq_iff.mp
          (by rw [toFp_mul, toFp_feNeg]; exact (ring_unit_mul (toFp u) _).2 hM1 :
            toFp (u * w ^ ((p25519 - 1) / 2)) = toFp (feNeg u))
        rwa [Nat.mod_eq_of_lt (feNeg_lt _)] at hv
  have hNoZeroOdd : toFp u = 0 → x % 2 = 1 → False := fun hu0 hOdd => by
    rw [hu0] at hVxx
    rcases fp_mul_zero_iff.mp hVxx with h | h
    · exact hVNe h
    · rcases fp_mul_zero_iff.mp h with h | h <;> (
        have hv := congrArg Fin.val h; change x % p25519 = 0 at hv
        rw [Nat.mod_eq_of_lt hxLt] at hv; rw [hv] at hOdd; exact absurd hOdd (by decide))
  have hDecSome : ∃ R, edPointDecode (edPointEncode P) = some R := by
    unfold edPointDecode
    simp only [hBsLen, ne_eq, not_true_eq_false, ↓reduceIte, hYDec, hSbDec,
      Nat.not_le_of_gt hyLt]
    refine edPointDecodeX_some (u := u) (v := v) (cand := cand) hVCand
      (fun h1 hc0 hOdd => hNoZeroOdd ?_ hOdd)
      (fun h2 hcm0 hOdd => hNoZeroOdd ?_ hOdd)
    · have h0 : toFp (feMul v (feSqr cand)) = 0 := by rw [hc0]; simp [feSqr, feMul, toFp_zero]
      rwa [← h1]
    · have hc0 : toFp cand = 0 := by
        rcases fp_mul_zero_iff.mp (by rw [← toFp_feMul, hcm0, toFp_zero] :
          toFp cand * toFp edSqrtM1 = 0) with h | h
        · exact h
        · have hM := fp_sqrtM1_sq; rw [h] at hM; exact absurd hM (by decide)
      have hfe0 : toFp (feMul v (feSqr cand)) = 0 := by
        rw [toFp_feMul, toFp_feSqr, hc0, (ring_zero_facts (toFp v) 0).1]
      rw [h2, toFp_feNeg] at hfe0
      exact (ring_zero_facts (0 : Fp) _).2.1 hfe0
  rcases hDecSome with ⟨R, hDec⟩
  obtain ⟨hRV, _, hREnc⟩ := edPointDecode_valid hDec
  exact ⟨R, hDec, edPointEncode_inj hP hRV hREnc.symm⟩

private theorem edPointEncode_eq_implies_equiv_decode {P R : ExtPoint} {bs : List UInt8}
    (hP : P.Valid) (hEnc : edPointEncode P = bs) (hDec : edPointDecode bs = some R) :
    P.Equiv R := by
  obtain ⟨hRV, _, hREnc⟩ := edPointDecode_valid hDec
  exact edPointEncode_inj hP hRV (hEnc.trans hREnc.symm)

/-- **RFC 8032 Straus Finale Theorem (`ed25519_straus_implies_verifyCore`, `<= std3`):**
If `pkBytes` decodes to `A`, `S < edL`,
`h = sha512(domPrefix || R_bytes || pkBytes || payload) % edL`,
and Straus double-scalar multiplication yields `R' ≡ [S]B + [h](-A)` whose canonical 32-byte
encoding matches `sigBytes.take 32` (with non-small-order `A, R` when `strict = true`), then
`ed25519VerifyCore strict pkBytes sigBytes domPrefix payload` holds! -/
theorem ed25519_straus_implies_verifyCore
    (strict : Bool) (pkBytes sigBytes domPrefix payload : List UInt8) (A R' : ExtPoint)
    (hPkLen : pkBytes.length = 32) (hSigLen : sigBytes.length = 64)
    (hDecA : edPointDecode pkBytes = some A)
    (hSLt : leBytesToNat (sigBytes.drop 32) < edL)
    (hR'V : R'.Valid)
    (hStraus :
      let S := leBytesToNat (sigBytes.drop 32)
      let h := leBytesToNat (sha512 (domPrefix ++ sigBytes.take 32 ++ pkBytes ++ payload)) % edL
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))))
    (hEncEq : edPointEncode R' = sigBytes.take 32)
    (hStrict : strict = true →
      ¬ edIsSmallOrder A ∧ (∀ R, edPointDecode (sigBytes.take 32) = some R → ¬ edIsSmallOrder R)) :
    ed25519VerifyCore strict pkBytes sigBytes domPrefix payload := by
  obtain ⟨hAV, _, _⟩ := edPointDecode_valid hDecA
  obtain ⟨R, hDecR', hR'EquivR⟩ := edPointDecode_edPointEncode hR'V
  rw [hEncEq] at hDecR'
  obtain ⟨hRV, _, _⟩ := edPointDecode_valid hDecR'
  refine ⟨hPkLen, hSigLen, A, R, hDecA, hDecR',
    fun hs => ⟨(hStrict hs).1, (hStrict hs).2 R hDecR'⟩, hSLt, ?_⟩
  let S := leBytesToNat (sigBytes.drop 32)
  let h := leBytesToNat (sha512 (domPrefix ++ sigBytes.take 32 ++ pkBytes ++ payload)) % edL
  have hH256 : h < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ edL_pos) (by decide +kernel)
  have hSB := edScalarmult_valid edPointBase_valid S
  have hHA := edScalarmult_valid hAV h
  have hHNegA := edScalarmult_valid (edPointNeg_valid hAV) h
  have hSubEquivR : (edPointSub (edScalarmult S edPointBase) (edScalarmult h A)).Equiv R := by
    have hNeg := edPointAdd_congr hSB hSB (edPointNeg_valid hHA) hHNegA
      (extPointEquiv_refl _) (extPointEquiv_symm (edScalarmult_neg hAV hH256))
    exact extPointEquiv_trans (edPointAdd_valid hSB hHNegA) hNeg
      (extPointEquiv_trans hR'V (extPointEquiv_symm hStraus) hR'EquivR)
  have hMain := (edPointAdd_sub_iff hSB hHA hRV).mp hSubEquivR
  exact extPointEquiv_trans (edPointMul8_valid (edPointAdd_valid hRV hHA))
    (edPointMul8_congr hSB (edPointAdd_valid hRV hHA) hMain) (edPointMul8_add hRV hHA)

/-- Direct corollary for `VerifyingKey::verify_prehashed` (`ed25519phVerifySpec`). -/
theorem ed25519_straus_implies_verify_prehashed
    (pkBytes sigBytes ctx msg : List UInt8) (A R' : ExtPoint)
    (hCtx : ctx.length ≤ 255) (hPkLen : pkBytes.length = 32) (hSigLen : sigBytes.length = 64)
    (hDecA : edPointDecode pkBytes = some A)
    (hSLt : leBytesToNat (sigBytes.drop 32) < edL)
    (hR'V : R'.Valid)
    (hStraus :
      let S := leBytesToNat (sigBytes.drop 32)
      let h := leBytesToNat (sha512
        (ed25519phDom2 1 ctx ++ sigBytes.take 32 ++ pkBytes ++ sha512 msg)) % edL
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))))
    (hEncEq : edPointEncode R' = sigBytes.take 32) :
    ed25519phVerifySpec pkBytes sigBytes ctx msg :=
  ⟨hCtx, ed25519_straus_implies_verifyCore false pkBytes sigBytes (ed25519phDom2 1 ctx)
    (sha512 msg) A R' hPkLen hSigLen hDecA hSLt hR'V hStraus hEncEq
    (fun h => Bool.noConfusion h)⟩

/-- Direct corollary for strict prehashed verification (`ed25519phVerifyStrictSpec`). -/
theorem ed25519_straus_implies_verify_prehashed_strict
    (pkBytes sigBytes ctx msg : List UInt8) (A R R' : ExtPoint)
    (hCtx : ctx.length ≤ 255) (hPkLen : pkBytes.length = 32) (hSigLen : sigBytes.length = 64)
    (hDecA : edPointDecode pkBytes = some A)
    (hDecR : edPointDecode (sigBytes.take 32) = some R)
    (hNotSmallA : ¬ edIsSmallOrder A) (hNotSmallR : ¬ edIsSmallOrder R)
    (hSLt : leBytesToNat (sigBytes.drop 32) < edL)
    (hR'V : R'.Valid)
    (hStraus :
      let S := leBytesToNat (sigBytes.drop 32)
      let h := leBytesToNat (sha512
        (ed25519phDom2 1 ctx ++ sigBytes.take 32 ++ pkBytes ++ sha512 msg)) % edL
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))))
    (hEncEq : edPointEncode R' = sigBytes.take 32) :
    ed25519phVerifyStrictSpec pkBytes sigBytes ctx msg :=
  ⟨hCtx, ed25519_straus_implies_verifyCore true pkBytes sigBytes (ed25519phDom2 1 ctx)
    (sha512 msg) A R' hPkLen hSigLen hDecA hSLt hR'V hStraus hEncEq (fun _ =>
      ⟨hNotSmallA, fun R2 hD2 => by
        rw [hDecR] at hD2; injection hD2 with hEq; subst hEq; exact hNotSmallR⟩)⟩

/-- Direct corollary for `VerifyingKey::verify_strict` (`ed25519VerifyStrictSpec`). -/
theorem ed25519_straus_implies_verify_strict
    (pkBytes sigBytes msg : List UInt8) (A R R' : ExtPoint)
    (hPkLen : pkBytes.length = 32) (hSigLen : sigBytes.length = 64)
    (hDecA : edPointDecode pkBytes = some A)
    (hDecR : edPointDecode (sigBytes.take 32) = some R)
    (hNotSmallA : ¬ edIsSmallOrder A) (hNotSmallR : ¬ edIsSmallOrder R)
    (hSLt : leBytesToNat (sigBytes.drop 32) < edL)
    (hR'V : R'.Valid)
    (hStraus :
      let S := leBytesToNat (sigBytes.drop 32)
      let h := leBytesToNat (sha512 (sigBytes.take 32 ++ pkBytes ++ msg)) % edL
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))))
    (hEncEq : edPointEncode R' = sigBytes.take 32) :
    ed25519VerifyStrictSpec pkBytes sigBytes msg :=
  ed25519_straus_implies_verifyCore true pkBytes sigBytes [] msg A R'
    hPkLen hSigLen hDecA hSLt hR'V hStraus hEncEq (fun _ => ⟨hNotSmallA, fun R2 hD2 => by
      rw [hDecR] at hD2; injection hD2 with hEq; subst hEq; exact hNotSmallR⟩)

end

/-! ## 4. Axiom Purity Guards (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.edPointAdd_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edPointAdd_assoc

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.edPointEncode_inj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edPointEncode_inj

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.edPointDecode_edPointEncode'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edPointDecode_edPointEncode

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.ed25519_straus_implies_verifyCore'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_straus_implies_verifyCore

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.ed25519_straus_implies_verify_prehashed'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_straus_implies_verify_prehashed

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.ed25519_straus_implies_verify_strict'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_straus_implies_verify_strict

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
