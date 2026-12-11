/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Math for FLINT `fmpz_mpoly` & `fmpz_mpoly_q` (`Flint/Proofs/FmpzMpolyMath.lean`)

Zero-Mathlib, `<= std3`, `0`-`sorry` multivariate polynomial & rational function algebra backing
all `43` functions in `Flint/Src/FmpzMpoly.lean`:
1. Lexicographic exponent order (`mpolyExpCmp`), `mpolyExpAdd`/`Sub`/`Divides`, `mpolyLexRank`
   (`Nat` termination measure on `u32` exponent vectors), and coordinate shifts.
2. Coefficient-at-monomial (`mpolyCoeffAt`), canonical uniqueness (`mpolyIsCanonical_ext`),
   `mpolyCanon` idempotence, and merge-sort / combine canonicalization (`mpolyCombine_eq_canon`).
3. Full commutative ring laws for `Z[x_0, ..., x_{n-1}]` (`add`, `sub`, `neg`, `scale`, `mul`,
   `mulTerm`, `pow`, `compose`), integral domain (`mpolyMul_ne_zero`, cancellation), leading-term
   cancellation (`mpolySub_cancel_lead`), and exact evaluation homomorphism (`evalMpoly_*`).
4. Content, exact scalar division, primitive part, `mpolyDivremIdealSpec` loop step, and
   fraction-field `Q(x_0, ..., x_{n-1})` equivalence (`mpolyQEquiv` + `evalMpolyQ`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. Pure Definitions (`<= std3`) -/

@[expose] public section

/-- Base-`2^32` natural number rank of an exponent vector (strictly order-preserving for `u32`). -/
def mpolyLexRank : MpolyExp → Nat
  | [] => 0
  | e :: es => e * (2 ^ 32) ^ es.length + mpolyLexRank es

/-- All exponents in `e` fit in unsigned `u32`. -/
def mpolyExpU32 (e : MpolyExp) : Prop :=
  ∀ x ∈ e, x < 2 ^ 32

/-- Constant polynomial `c ∈ Z[x_0, ..., x_{nv-1}]`. -/
def mpolyConst (nv : Nat) (c : Int) : FmpzMpoly :=
  if c = 0 then ⟨nv, []⟩ else ⟨nv, [⟨c, List.replicate nv 0⟩]⟩

/-- Single-term polynomial `c * x^e` (canonicalized). -/
def mpolyMonomial (nv : Nat) (c : Int) (e : MpolyExp) : FmpzMpoly :=
  if c = 0 then ⟨nv, []⟩ else ⟨nv, [⟨c, e⟩]⟩

/-- Scalar multiplication `c * p` in `Z[x_0, ..., x_{n-1}]`. -/
def mpolyScale (c : Int) (p : FmpzMpoly) : FmpzMpoly :=
  mpolyCanon ⟨p.nvars, p.terms.map fun t => ⟨c * t.coeff, t.exp⟩⟩

/-- Multiply polynomial `p` by a single term `c * x^e`. -/
def mpolyMulTerm (p : FmpzMpoly) (c : Int) (e : MpolyExp) : FmpzMpoly :=
  mpolyCanon ⟨p.nvars, p.terms.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩⟩

/-- Exact polynomial power `p ^ k` in `Z[x_0, ..., x_{n-1}]`. -/
def mpolyPow (p : FmpzMpoly) : Nat → FmpzMpoly
  | 0 => mpolyOne p.nvars
  | k + 1 => mpolyMul p (mpolyPow p k)

/-- Evaluate a monomial `x^e` with polynomial substitutions `gs` (in `nvars'`). -/
def mpolyComposeMonomial (nv' : Nat) : MpolyExp → List FmpzMpoly → FmpzMpoly
  | [], _ => mpolyOne nv'
  | _, [] => mpolyOne nv'
  | e :: es, g :: gs => mpolyMul (mpolyPow g e) (mpolyComposeMonomial nv' es gs)

/-- Polynomial composition `p(g_0, ..., g_{n-1})`. -/
def mpolyCompose (nv' : Nat) (p : FmpzMpoly) (gs : List FmpzMpoly) : FmpzMpoly :=
  p.terms.foldl
    (fun acc t => mpolyAdd acc (mpolyScale t.coeff (mpolyComposeMonomial nv' t.exp gs)))
    (mpolyZero nv')

/-- Coefficient of monomial `e` in an arbitrary term list (sum of matching terms). -/
def mpolyTermsCoeffAt (terms : List MpolyTerm) (e : MpolyExp) : Int :=
  terms.foldl (fun acc t => if t.exp = e then acc + t.coeff else acc) 0

/-- Coefficient of monomial `e` in `p : FmpzMpoly`. -/
def mpolyCoeffAt (p : FmpzMpoly) (e : MpolyExp) : Int :=
  mpolyTermsCoeffAt p.terms e

/-- All terms in `p` have exponent length `p.nvars`. -/
def mpolyExpLenOk (p : FmpzMpoly) : Prop :=
  ∀ t ∈ p.terms, t.exp.length = p.nvars

/-- Non-increasing lex order (allowing duplicates) on a term list. -/
def mpolyTermsWeakSorted : List MpolyTerm → Prop
  | [] => True
  | [_] => True
  | t1 :: t2 :: rest =>
      (mpolyExpCmp t1.exp t2.exp = .gt ∨ mpolyExpCmp t1.exp t2.exp = .eq) ∧
      mpolyTermsWeakSorted (t2 :: rest)

/-- Non-negative integer content `gcd_i |c_i|` (`0` for zero polynomial). -/
def mpolyContent (p : FmpzMpoly) : Nat :=
  p.terms.foldl (fun g t => Nat.gcd g t.coeff.natAbs) 0

/-- Exact coefficientwise Euclidean division `p / c` (preserving exponents). -/
def mpolyScalarDiv (p : FmpzMpoly) (c : Int) : FmpzMpoly :=
  ⟨p.nvars, p.terms.map fun t => ⟨t.coeff.ediv c, t.exp⟩⟩

/-- Subtract `m` from coordinate `v` of an exponent vector. -/
def mpolyExpSubCoord (e : MpolyExp) (v m : Nat) : MpolyExp :=
  e.set v (e.getD v 0 - m)

/-- Subtract `m` from coordinate `v` of every term's exponent vector. -/
def mpolyShiftCoord (p : FmpzMpoly) (v m : Nat) : FmpzMpoly :=
  ⟨p.nvars, p.terms.map fun t => ⟨t.coeff, mpolyExpSubCoord t.exp v m⟩⟩

/-- Unit variable power `x_v^m` as a single-term polynomial in `nv` variables. -/
def mpolyVarPow (nv v m : Nat) : FmpzMpoly :=
  ⟨nv, [⟨1, (List.replicate nv 0).set v m⟩]⟩

/-- Leading monomial rank + 1 (or `0` for zero poly): `Nat` termination measure. -/
def mpolyLeadMeasure (p : FmpzMpoly) : Nat :=
  match p.terms with
  | [] => 0
  | t :: _ => mpolyLexRank t.exp + 1

/-- Check if all exponents in a list are `0`. -/
def mpolyExpIsZero : MpolyExp → Bool
  | [] => true
  | e :: es => decide (e = 0) && mpolyExpIsZero es

/-- Evaluation of a raw term list at `vals : List Rat`. -/
def evalMpolyTerms (terms : List MpolyTerm) (vals : List Rat) : Rat :=
  terms.foldl (fun acc t => acc + (t.coeff : Rat) * evalMonomial t.exp vals) 0

/-- Bilinear term-product coefficient sum (for proving `mpolyMul` ring laws cleanly). -/
def mpolyProdCoeffAt (as bs : List MpolyTerm) (e : MpolyExp) : Int :=
  mpolyTermsCoeffAt
    (as.flatMap fun ta => bs.map fun tb => ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩) e

end

/-! ## 2. Lexicographic Exponent Order & `mpolyLexRank` -/

public section

@[simp] theorem mpolyZero_nvars (nv : Nat) : (mpolyZero nv).nvars = nv := rfl
@[simp] theorem mpolyOne_nvars (nv : Nat) : (mpolyOne nv).nvars = nv := rfl
@[simp] theorem mpolyCanon_nvars (p : FmpzMpoly) : (mpolyCanon p).nvars = p.nvars := rfl
@[simp] theorem mpolyNeg_nvars (p : FmpzMpoly) : (mpolyNeg p).nvars = p.nvars := rfl
@[simp] theorem mpolyAdd_nvars (a b : FmpzMpoly) : (mpolyAdd a b).nvars = a.nvars := rfl
@[simp] theorem mpolySub_nvars (a b : FmpzMpoly) : (mpolySub a b).nvars = a.nvars := rfl
@[simp] theorem mpolyMul_nvars (a b : FmpzMpoly) : (mpolyMul a b).nvars = a.nvars := rfl
@[simp] theorem mpolyScale_nvars (c : Int) (p : FmpzMpoly) : (mpolyScale c p).nvars = p.nvars := rfl
@[simp] theorem mpolyMulTerm_nvars (p : FmpzMpoly) (c : Int) (e : MpolyExp) :
    (mpolyMulTerm p c e).nvars = p.nvars := rfl
@[simp] theorem mpolyShiftCoord_nvars (p : FmpzMpoly) (v m : Nat) :
    (mpolyShiftCoord p v m).nvars = p.nvars := rfl
@[simp] theorem mpolyVarPow_nvars (nv v m : Nat) : (mpolyVarPow nv v m).nvars = nv := rfl

@[simp] theorem mpolyConst_nvars (nv : Nat) (c : Int) : (mpolyConst nv c).nvars = nv := by
  unfold mpolyConst; split <;> rfl

@[simp] theorem mpolyMonomial_nvars (nv : Nat) (c : Int) (e : MpolyExp) :
    (mpolyMonomial nv c e).nvars = nv := by
  unfold mpolyMonomial; split <;> rfl

theorem mpolyExpCmp_refl (e : MpolyExp) : mpolyExpCmp e e = .eq := by
  induction e with
  | nil => rfl
  | cons a as ih => simp [mpolyExpCmp, ih]

theorem mpolyExpCmp_eq_iff : ∀ e1 e2 : MpolyExp, mpolyExpCmp e1 e2 = .eq ↔ e1 = e2
  | [], [] => by simp [mpolyExpCmp]
  | [], _ :: _ => by simp [mpolyExpCmp]
  | _ :: _, [] => by simp [mpolyExpCmp]
  | a :: as, b :: bs => by
    unfold mpolyExpCmp
    by_cases h1 : a < b
    · simp [h1]; omega
    · by_cases h2 : b < a
      · simp [h1, h2]; omega
      · have hab : a = b := by omega
        subst hab
        simp [mpolyExpCmp_eq_iff as bs]

theorem mpolyExpCmp_swap : ∀ e1 e2 : MpolyExp,
    mpolyExpCmp e2 e1 = (mpolyExpCmp e1 e2).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold mpolyExpCmp
    by_cases h1 : a < b
    · have h2 : ¬ b < a := by omega
      simp [h1, h2, Ordering.swap]
    · by_cases h2 : b < a
      · simp [h1, h2, Ordering.swap]
      · simp [h1, h2, mpolyExpCmp_swap as bs]

theorem mpolyExpCmp_lt_iff_gt (e1 e2 : MpolyExp) :
    mpolyExpCmp e1 e2 = .lt ↔ mpolyExpCmp e2 e1 = .gt := by
  rw [mpolyExpCmp_swap e1 e2]
  cases mpolyExpCmp e1 e2 <;> simp [Ordering.swap]

theorem mpolyExpCmp_gt_iff_lt (e1 e2 : MpolyExp) :
    mpolyExpCmp e1 e2 = .gt ↔ mpolyExpCmp e2 e1 = .lt := by
  rw [mpolyExpCmp_lt_iff_gt]

theorem mpolyExpCmp_lt_trans : ∀ {e1 e2 e3 : MpolyExp},
    mpolyExpCmp e1 e2 = .lt → mpolyExpCmp e2 e3 = .lt → mpolyExpCmp e1 e3 = .lt
  | [], [], _, h1, _ => by simp [mpolyExpCmp] at h1
  | [], _ :: _, [], _, h2 => by simp [mpolyExpCmp] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [mpolyExpCmp] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [mpolyExpCmp] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    unfold mpolyExpCmp at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have hac : a < c := by omega
        simp [hac]
      · by_cases hcb : c < b
        · simp [hbc, hcb] at h2
        · have hac : a < c := by omega
          simp [hac]
    · by_cases hba : b < a
      · simp [hab, hba] at h1
      · have heq1 : a = b := by omega
        subst heq1
        simp [hab] at h1
        by_cases hbc : a < c
        · simp [hbc]
        · by_cases hcb : c < a
          · simp [hbc, hcb] at h2
          · have heq2 : a = c := by omega
            subst heq2
            simp [hbc] at h2 ⊢
            exact mpolyExpCmp_lt_trans h1 h2

theorem mpolyExpCmp_gt_trans {e1 e2 e3 : MpolyExp}
    (h1 : mpolyExpCmp e1 e2 = .gt) (h2 : mpolyExpCmp e2 e3 = .gt) :
    mpolyExpCmp e1 e3 = .gt :=
  (mpolyExpCmp_lt_iff_gt e3 e1).mp
    (mpolyExpCmp_lt_trans ((mpolyExpCmp_lt_iff_gt e3 e2).mpr h2)
      ((mpolyExpCmp_lt_iff_gt e2 e1).mpr h1))

theorem mpolyExpCmp_ge_gt_trans {e1 e2 e3 : MpolyExp}
    (h1 : mpolyExpCmp e1 e2 = .gt ∨ mpolyExpCmp e1 e2 = .eq)
    (h2 : mpolyExpCmp e2 e3 = .gt) : mpolyExpCmp e1 e3 = .gt := by
  rcases h1 with h1 | h1
  · exact mpolyExpCmp_gt_trans h1 h2
  · rw [(mpolyExpCmp_eq_iff e1 e2).mp h1]; exact h2

theorem mpolyExpCmp_gt_ge_trans {e1 e2 e3 : MpolyExp}
    (h1 : mpolyExpCmp e1 e2 = .gt)
    (h2 : mpolyExpCmp e2 e3 = .gt ∨ mpolyExpCmp e2 e3 = .eq) :
    mpolyExpCmp e1 e3 = .gt := by
  rcases h2 with h2 | h2
  · exact mpolyExpCmp_gt_trans h1 h2
  · rw [← (mpolyExpCmp_eq_iff e2 e3).mp h2]; exact h1

theorem mpolyExpCmp_ge_trans {e1 e2 e3 : MpolyExp}
    (h1 : mpolyExpCmp e1 e2 = .gt ∨ mpolyExpCmp e1 e2 = .eq)
    (h2 : mpolyExpCmp e2 e3 = .gt ∨ mpolyExpCmp e2 e3 = .eq) :
    mpolyExpCmp e1 e3 = .gt ∨ mpolyExpCmp e1 e3 = .eq := by
  rcases h1 with h1 | h1
  · exact Or.inl (mpolyExpCmp_gt_ge_trans h1 h2)
  · rw [(mpolyExpCmp_eq_iff e1 e2).mp h1]; exact h2

theorem mpolyExpIsZero_iff : ∀ e : MpolyExp, mpolyExpIsZero e = true ↔ ∀ x ∈ e, x = 0
  | [] => by simp [mpolyExpIsZero]
  | a :: as => by
    simp [mpolyExpIsZero, mpolyExpIsZero_iff as]

theorem mpolyExpIsZero_iff_replicate (e : MpolyExp) :
    mpolyExpIsZero e = true ↔ e = List.replicate e.length 0 := by
  rw [mpolyExpIsZero_iff]
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [h _ (List.getElem_mem hi)]
  · intro h x hx
    rw [h] at hx
    exact List.eq_of_mem_replicate hx

theorem mpolyExpDivides_iff : ∀ e1 e2 : MpolyExp,
    mpolyExpDivides e1 e2 = true ↔
      e1.length = e2.length ∧ ∀ (i : Nat) (h1 : i < e1.length) (h2 : i < e2.length),
        e2[i]'h2 ≤ e1[i]'h1
  | [], [] => by simp [mpolyExpDivides]
  | [], _ :: _ => by simp [mpolyExpDivides]
  | _ :: _, [] => by simp [mpolyExpDivides]
  | a :: as, b :: bs => by
    simp only [mpolyExpDivides, Bool.and_eq_true, decide_eq_true_eq, mpolyExpDivides_iff as bs,
      List.length_cons, Nat.succ.injEq]
    constructor
    · rintro ⟨hba, hlen, hall⟩
      refine ⟨hlen, fun i h1 h2 => ?_⟩
      cases i with
      | zero => exact hba
      | succ j => exact hall j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
    · rintro ⟨hlen, hall⟩
      refine ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hlen, fun j h1 h2 =>
        hall (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

theorem mpolyExpAdd_length : ∀ e1 e2 : MpolyExp,
    e1.length = e2.length → (mpolyExpAdd e1 e2).length = e1.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [mpolyExpAdd, List.length_cons, mpolyExpAdd_length as bs (Nat.succ.inj h)]

theorem mpolyExpAdd_comm : ∀ e1 e2 : MpolyExp, mpolyExpAdd e1 e2 = mpolyExpAdd e2 e1
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [mpolyExpAdd, Nat.add_comm, mpolyExpAdd_comm as bs]

theorem mpolyExpAdd_assoc : ∀ e1 e2 e3 : MpolyExp,
    mpolyExpAdd (mpolyExpAdd e1 e2) e3 = mpolyExpAdd e1 (mpolyExpAdd e2 e3)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => by simp [mpolyExpAdd]
  | a :: as, b :: bs, c :: cs => by
    simp [mpolyExpAdd, Nat.add_assoc, mpolyExpAdd_assoc as bs cs]

theorem mpolyExpAdd_zero_right : ∀ e : MpolyExp,
    mpolyExpAdd e (List.replicate e.length 0) = e
  | [] => rfl
  | a :: as => by simp [mpolyExpAdd, List.replicate, mpolyExpAdd_zero_right as]

theorem mpolyExpAdd_zero_left (e : MpolyExp) :
    mpolyExpAdd (List.replicate e.length 0) e = e := by
  rw [mpolyExpAdd_comm, mpolyExpAdd_zero_right]

theorem mpolyExpSub_length : ∀ e1 e2 : MpolyExp,
    e1.length = e2.length → (mpolyExpSub e1 e2).length = e1.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [mpolyExpSub, List.length_cons, mpolyExpSub_length as bs (Nat.succ.inj h)]

theorem mpolyExpAdd_sub_cancel : ∀ {e1 e2 : MpolyExp},
    mpolyExpDivides e1 e2 = true → mpolyExpAdd (mpolyExpSub e1 e2) e2 = e1
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [mpolyExpDivides] at h
  | _ :: _, [], h => by simp [mpolyExpDivides] at h
  | a :: as, b :: bs, h => by
    simp only [mpolyExpDivides, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [mpolyExpSub, mpolyExpAdd, Nat.sub_add_cancel h.1, mpolyExpAdd_sub_cancel h.2]

theorem mpolyExpSub_u32 : ∀ {e1 e2 : MpolyExp},
    mpolyExpU32 e1 → mpolyExpU32 (mpolyExpSub e1 e2)
  | [], _, _ => fun _ hx => nomatch hx
  | _ :: _, [], _ => fun _ hx => nomatch hx
  | a :: as, b :: bs, h => by
    intro x hx
    simp only [mpolyExpSub, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have ha := h a (List.mem_cons_self ..); omega
    · exact mpolyExpSub_u32 (fun y hy => h y (List.mem_cons_of_mem a hy)) x hx

theorem mpolyExpCmp_add_right : ∀ {e1 e2 c : MpolyExp},
    e1.length = c.length → e2.length = c.length →
    mpolyExpCmp (mpolyExpAdd e1 c) (mpolyExpAdd e2 c) = mpolyExpCmp e1 e2
  | [], [], [], _, _ => rfl
  | [], _ :: _, [], _, h2 => by simp at h2
  | _ :: _, [], [], h1, _ => by simp at h1
  | _ :: _, _, [], h1, _ => by simp at h1
  | [], _, _ :: _, h1, _ => by simp at h1
  | _, [], _ :: _, _, h2 => by simp at h2
  | a :: as, b :: bs, x :: xs, h1, h2 => by
    simp only [mpolyExpAdd, mpolyExpCmp]
    by_cases hab : a < b
    · have h1' : a + x < b + x := by omega
      simp [hab, h1']
    · by_cases hba : b < a
      · have h2' : ¬ a + x < b + x := by omega
        have h3' : b + x < a + x := by omega
        simp [hab, hba, h2', h3']
      · have heq : a = b := by omega
        subst heq
        simp [mpolyExpCmp_add_right (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem mpolyExpCmp_add_left {c e1 e2 : MpolyExp}
    (h1 : e1.length = c.length) (h2 : e2.length = c.length) :
    mpolyExpCmp (mpolyExpAdd c e1) (mpolyExpAdd c e2) = mpolyExpCmp e1 e2 := by
  rw [mpolyExpAdd_comm c e1, mpolyExpAdd_comm c e2]
  exact mpolyExpCmp_add_right h1 h2

theorem mpolyExpCmp_sub_right : ∀ {e1 e2 c : MpolyExp},
    mpolyExpDivides e1 c = true → mpolyExpDivides e2 c = true →
    mpolyExpCmp (mpolyExpSub e1 c) (mpolyExpSub e2 c) = mpolyExpCmp e1 e2
  | [], [], [], _, _ => rfl
  | [], _ :: _, [], _, h2 => by simp [mpolyExpDivides] at h2
  | _ :: _, [], [], h1, _ => by simp [mpolyExpDivides] at h1
  | _ :: _, _, [], h1, _ => by simp [mpolyExpDivides] at h1
  | [], _, _ :: _, h1, _ => by simp [mpolyExpDivides] at h1
  | _, [], _ :: _, _, h2 => by simp [mpolyExpDivides] at h2
  | a :: as, b :: bs, x :: xs, h1, h2 => by
    simp only [mpolyExpDivides, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    simp only [mpolyExpSub, mpolyExpCmp]
    by_cases hab : a < b
    · have h1' : a - x < b - x := by omega
      simp [hab, h1']
    · by_cases hba : b < a
      · have h2' : ¬ a - x < b - x := by omega
        have h3' : b - x < a - x := by omega
        simp [hab, hba, h2', h3']
      · have heq : a = b := by omega
        subst heq
        simp [mpolyExpCmp_sub_right h1.2 h2.2]

theorem mpolyExpCmp_add_le {a1 a2 b1 b2 : MpolyExp}
    (hl1 : a1.length = b1.length) (hl2 : a2.length = b1.length) (hl3 : b2.length = b1.length)
    (ha : mpolyExpCmp a1 a2 = .gt ∨ mpolyExpCmp a1 a2 = .eq)
    (hb : mpolyExpCmp b1 b2 = .gt ∨ mpolyExpCmp b1 b2 = .eq) :
    mpolyExpCmp (mpolyExpAdd a1 b1) (mpolyExpAdd a2 b2) = .gt ∨
    mpolyExpCmp (mpolyExpAdd a1 b1) (mpolyExpAdd a2 b2) = .eq := by
  have h1 : mpolyExpCmp (mpolyExpAdd a1 b1) (mpolyExpAdd a2 b1) = mpolyExpCmp a1 a2 :=
    mpolyExpCmp_add_right hl1 hl2
  have h2 : mpolyExpCmp (mpolyExpAdd a2 b1) (mpolyExpAdd a2 b2) = mpolyExpCmp b1 b2 :=
    mpolyExpCmp_add_left hl2.symm (hl3.trans hl2.symm)
  exact mpolyExpCmp_ge_trans (h1 ▸ ha) (h2 ▸ hb)

theorem mpolyExpCmp_add_eq_iff {a1 a2 b1 b2 : MpolyExp}
    (hl1 : a1.length = b1.length) (hl2 : a2.length = b1.length) (hl3 : b2.length = b1.length)
    (ha : mpolyExpCmp a1 a2 = .gt ∨ mpolyExpCmp a1 a2 = .eq)
    (hb : mpolyExpCmp b1 b2 = .gt ∨ mpolyExpCmp b1 b2 = .eq) :
    mpolyExpAdd a1 b1 = mpolyExpAdd a2 b2 ↔ a1 = a2 ∧ b1 = b2 := by
  constructor
  · intro heq
    have h1 : mpolyExpCmp (mpolyExpAdd a1 b1) (mpolyExpAdd a2 b1) = mpolyExpCmp a1 a2 :=
      mpolyExpCmp_add_right hl1 hl2
    have h2 : mpolyExpCmp (mpolyExpAdd a2 b1) (mpolyExpAdd a2 b2) = mpolyExpCmp b1 b2 :=
      mpolyExpCmp_add_left hl2.symm (hl3.trans hl2.symm)
    rcases ha with hagt | haeq
    · have hgt : mpolyExpCmp (mpolyExpAdd a1 b1) (mpolyExpAdd a2 b2) = .gt :=
        mpolyExpCmp_gt_ge_trans (h1 ▸ hagt) (h2 ▸ hb)
      rw [heq, mpolyExpCmp_refl] at hgt; cases hgt
    · rcases hb with hbgt | hbeq
      · have hgt : mpolyExpCmp (mpolyExpAdd a1 b1) (mpolyExpAdd a2 b2) = .gt :=
          mpolyExpCmp_ge_gt_trans (Or.inr (h1 ▸ haeq)) (h2 ▸ hbgt)
        rw [heq, mpolyExpCmp_refl] at hgt; cases hgt
      · exact ⟨(mpolyExpCmp_eq_iff a1 a2).mp haeq, (mpolyExpCmp_eq_iff b1 b2).mp hbeq⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem mpolyLexRank_lt_pow : ∀ {e : MpolyExp}, mpolyExpU32 e →
    mpolyLexRank e < (2 ^ 32) ^ e.length
  | [], _ => by simp [mpolyLexRank]
  | a :: as, hu => by
    have ha : a < 2 ^ 32 := hu a (List.mem_cons_self ..)
    have hrest : mpolyLexRank as < (2 ^ 32) ^ as.length :=
      mpolyLexRank_lt_pow (fun x hx => hu x (List.mem_cons_of_mem a hx))
    have hpow : (2 ^ 32) ^ (a :: as).length = 2 ^ 32 * (2 ^ 32) ^ as.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    simp only [mpolyLexRank, hpow]
    have hle : a + 1 ≤ 2 ^ 32 := ha
    have hmul : (a + 1) * (2 ^ 32) ^ as.length ≤ 2 ^ 32 * (2 ^ 32) ^ as.length :=
      Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem mpolyExpCmp_lt_iff_lexRank : ∀ {e1 e2 : MpolyExp},
    e1.length = e2.length → mpolyExpU32 e1 → mpolyExpU32 e2 →
    (mpolyExpCmp e1 e2 = .lt ↔ mpolyLexRank e1 < mpolyLexRank e2)
  | [], [], _, _, _ => by simp [mpolyExpCmp, mpolyLexRank]
  | a :: as, b :: bs, hlen, hu1, hu2 => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    have hu1' : mpolyExpU32 as := fun x hx => hu1 x (List.mem_cons_of_mem a hx)
    have hu2' : mpolyExpU32 bs := fun x hx => hu2 x (List.mem_cons_of_mem b hx)
    have hr1 : mpolyLexRank as < (2 ^ 32) ^ as.length := mpolyLexRank_lt_pow hu1'
    have hr2 : mpolyLexRank bs < (2 ^ 32) ^ bs.length := mpolyLexRank_lt_pow hu2'
    simp only [mpolyExpCmp, mpolyLexRank, hlen']
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, true_iff]
      have hle : a + 1 ≤ b := hab
      have hmul : (a + 1) * (2 ^ 32) ^ bs.length ≤ b * (2 ^ 32) ^ bs.length :=
        Nat.mul_le_mul_right _ hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [hlen'] at hr1
      omega
    · by_cases hba : b < a
      · simp only [hab, hba, ↓reduceIte]
        have hle : b + 1 ≤ a := hba
        have hmul : (b + 1) * (2 ^ 32) ^ bs.length ≤ a * (2 ^ 32) ^ bs.length :=
          Nat.mul_le_mul_right _ hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        constructor
        · intro h; cases h
        · intro h; omega
      · have heq : a = b := by omega
        subst heq
        simp only [hab, ↓reduceIte, Nat.add_lt_add_iff_left]
        exact mpolyExpCmp_lt_iff_lexRank hlen' hu1' hu2'

theorem mpolyExpCmp_gt_iff_lexRank {e1 e2 : MpolyExp}
    (hlen : e1.length = e2.length) (hu1 : mpolyExpU32 e1) (hu2 : mpolyExpU32 e2) :
    mpolyExpCmp e1 e2 = .gt ↔ mpolyLexRank e2 < mpolyLexRank e1 := by
  rw [mpolyExpCmp_gt_iff_lt, mpolyExpCmp_lt_iff_lexRank hlen.symm hu2 hu1]

theorem mpolyExpCmp_subCoord : ∀ {e1 e2 : MpolyExp} {v m : Nat},
    e1.length = e2.length → m ≤ e1.getD v 0 → m ≤ e2.getD v 0 →
    mpolyExpCmp (mpolyExpSubCoord e1 v m) (mpolyExpSubCoord e2 v m) = mpolyExpCmp e1 e2
  | [], [], _, _, _, _, _ => rfl
  | a :: as, b :: bs, 0, m, _, hm1, hm2 => by
    simp only [mpolyExpSubCoord, List.getD_cons_zero, List.set_cons_zero, mpolyExpCmp] at hm1 hm2 ⊢
    by_cases hab : a < b
    · have h1 : a - m < b - m := by omega
      simp [hab, h1]
    · by_cases hba : b < a
      · have h2 : ¬ a - m < b - m := by omega
        have h3 : b - m < a - m := by omega
        simp [hab, hba, h2, h3]
      · have heq : a = b := by omega
        subst heq; simp
  | a :: as, b :: bs, v + 1, m, hlen, hm1, hm2 => by
    simp only [mpolyExpSubCoord, List.getD_cons_succ, List.set_cons_succ, mpolyExpCmp] at hm1 hm2 ⊢
    by_cases hab : a < b
    · simp [hab]
    · by_cases hba : b < a
      · simp [hab, hba]
      · simp [hab, hba]
        exact mpolyExpCmp_subCoord (Nat.succ.inj hlen) hm1 hm2

theorem mpolyExpAdd_subCoord_varPow : ∀ {e : MpolyExp} {v m : Nat},
    v < e.length → m ≤ e.getD v 0 →
    mpolyExpAdd (mpolyExpSubCoord e v m) ((List.replicate e.length 0).set v m) = e
  | [], _, _, hv, _ => by simp at hv
  | a :: as, 0, m, _, hm => by
    simp only [mpolyExpSubCoord, List.getD_cons_zero] at hm ⊢
    simp [List.replicate, mpolyExpAdd, Nat.sub_add_cancel hm, mpolyExpAdd_zero_right]
  | a :: as, v + 1, m, hv, hm => by
    simp only [mpolyExpSubCoord, List.getD_cons_succ] at hm ⊢
    simp only [List.length_cons, List.replicate_succ, List.set_cons_succ, mpolyExpAdd,
      Nat.add_zero]
    exact congrArg (a :: ·)
      (mpolyExpAdd_subCoord_varPow (Nat.lt_of_succ_lt_succ hv) hm)

/-! ## 3. Term Sorting, `mpolyCoeffAt`, & Canonical Uniqueness -/

theorem mpolyTermsSorted_tail {t : MpolyTerm} {ts : List MpolyTerm}
    (h : mpolyTermsSorted (t :: ts)) : mpolyTermsSorted ts := by
  cases ts with
  | nil => trivial
  | cons _ _ => exact h.2

theorem mpolyTermsSorted_head_gt : ∀ {t : MpolyTerm} {ts : List MpolyTerm},
    mpolyTermsSorted (t :: ts) → ∀ u ∈ ts, mpolyExpCmp t.exp u.exp = .gt
  | _, [], _, _, hu => nomatch hu
  | t, t2 :: rest, ⟨hgt, hrest⟩, u, hu => by
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hgt
    · exact mpolyExpCmp_gt_trans hgt (mpolyTermsSorted_head_gt hrest u hu)

theorem mpolyTermsWeakSorted_head_ge : ∀ {t : MpolyTerm} {ts : List MpolyTerm},
    mpolyTermsWeakSorted (t :: ts) →
    ∀ u ∈ ts, mpolyExpCmp t.exp u.exp = .gt ∨ mpolyExpCmp t.exp u.exp = .eq
  | _, [], _, _, hu => nomatch hu
  | t, t2 :: rest, ⟨hge, hrest⟩, u, hu => by
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hge
    · exact mpolyExpCmp_ge_trans hge (mpolyTermsWeakSorted_head_ge hrest u hu)

theorem mpolyTermsCoeffAt_foldl_shift (ts : List MpolyTerm) (e : MpolyExp) (init : Int) :
    ts.foldl (fun acc t => if t.exp = e then acc + t.coeff else acc) init =
      init + mpolyTermsCoeffAt ts e := by
  unfold mpolyTermsCoeffAt
  induction ts generalizing init with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons]
    by_cases h : t.exp = e
    · simp only [h, ↓reduceIte, Int.zero_add]
      rw [ih (init + t.coeff), ih t.coeff]; omega
    · simp only [h, ↓reduceIte]
      rw [ih init]

theorem mpolyTermsCoeffAt_nil (e : MpolyExp) : mpolyTermsCoeffAt [] e = 0 := rfl

theorem mpolyTermsCoeffAt_cons (t : MpolyTerm) (ts : List MpolyTerm) (e : MpolyExp) :
    mpolyTermsCoeffAt (t :: ts) e =
      (if t.exp = e then t.coeff else 0) + mpolyTermsCoeffAt ts e := by
  unfold mpolyTermsCoeffAt
  simp only [List.foldl_cons]
  by_cases h : t.exp = e
  · simp only [h, ↓reduceIte, Int.zero_add]
    exact mpolyTermsCoeffAt_foldl_shift ts e t.coeff
  · simp only [h, ↓reduceIte, Int.zero_add]

theorem mpolyTermsCoeffAt_append (ts1 ts2 : List MpolyTerm) (e : MpolyExp) :
    mpolyTermsCoeffAt (ts1 ++ ts2) e = mpolyTermsCoeffAt ts1 e + mpolyTermsCoeffAt ts2 e := by
  induction ts1 with
  | nil => simp [mpolyTermsCoeffAt_nil]
  | cons t ts ih =>
    simp only [List.cons_append, mpolyTermsCoeffAt_cons, ih]; omega

theorem mpolyTermsCoeffAt_eq_zero_of_forall_ne {ts : List MpolyTerm} {e : MpolyExp}
    (h : ∀ u ∈ ts, u.exp ≠ e) : mpolyTermsCoeffAt ts e = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [mpolyTermsCoeffAt_cons]
    have hne : t.exp ≠ e := h t (List.mem_cons_self ..)
    simp only [hne, ↓reduceIte, Int.zero_add]
    exact ih (fun u hu => h u (List.mem_cons_of_mem t hu))

theorem mpolyTermsCoeffAt_sorted_head {t : MpolyTerm} {ts : List MpolyTerm}
    (hs : mpolyTermsSorted (t :: ts)) :
    mpolyTermsCoeffAt (t :: ts) t.exp = t.coeff := by
  rw [mpolyTermsCoeffAt_cons]
  simp only [↓reduceIte]
  have hz : mpolyTermsCoeffAt ts t.exp = 0 := by
    apply mpolyTermsCoeffAt_eq_zero_of_forall_ne
    intro u hu heq
    have hgt := mpolyTermsSorted_head_gt hs u hu
    rw [heq, mpolyExpCmp_refl] at hgt; cases hgt
  rw [hz, Int.add_zero]

theorem mpolyTermsCoeffAt_sorted_gt_zero {t : MpolyTerm} {ts : List MpolyTerm} {e : MpolyExp}
    (hs : mpolyTermsSorted (t :: ts)) (hgt : mpolyExpCmp e t.exp = .gt) :
    mpolyTermsCoeffAt (t :: ts) e = 0 := by
  apply mpolyTermsCoeffAt_eq_zero_of_forall_ne
  intro u hu heq
  subst heq
  simp only [List.mem_cons] at hu
  rcases hu with rfl | hu
  · rw [mpolyExpCmp_refl] at hgt; cases hgt
  · have h2 := mpolyExpCmp_gt_trans hgt (mpolyTermsSorted_head_gt hs u hu)
    rw [mpolyExpCmp_refl] at h2; cases h2

theorem mpolyTermsSorted_ext : ∀ {ts1 ts2 : List MpolyTerm},
    mpolyTermsSorted ts1 → mpolyTermsSorted ts2 →
    (∀ t ∈ ts1, t.coeff ≠ 0) → (∀ t ∈ ts2, t.coeff ≠ 0) →
    (∀ e, mpolyTermsCoeffAt ts1 e = mpolyTermsCoeffAt ts2 e) →
    ts1 = ts2
  | [], [], _, _, _, _, _ => rfl
  | [], t2 :: r2, _, hs2, _, hnz2, heq => by
    have h := heq t2.exp
    rw [mpolyTermsCoeffAt_nil, mpolyTermsCoeffAt_sorted_head hs2] at h
    exact absurd h.symm (hnz2 t2 (List.mem_cons_self ..))
  | t1 :: r1, [], hs1, _, hnz1, _, heq => by
    have h := heq t1.exp
    rw [mpolyTermsCoeffAt_nil, mpolyTermsCoeffAt_sorted_head hs1] at h
    exact absurd h (hnz1 t1 (List.mem_cons_self ..))
  | t1 :: r1, t2 :: r2, hs1, hs2, hnz1, hnz2, heq => by
    cases hcmp : mpolyExpCmp t1.exp t2.exp with
    | gt =>
      have h := heq t1.exp
      rw [mpolyTermsCoeffAt_sorted_head hs1, mpolyTermsCoeffAt_sorted_gt_zero hs2 hcmp] at h
      exact absurd h (hnz1 t1 (List.mem_cons_self ..))
    | lt =>
      have hgt : mpolyExpCmp t2.exp t1.exp = .gt := (mpolyExpCmp_lt_iff_gt ..).mp hcmp
      have h := heq t2.exp
      rw [mpolyTermsCoeffAt_sorted_head hs2, mpolyTermsCoeffAt_sorted_gt_zero hs1 hgt] at h
      exact absurd h.symm (hnz2 t2 (List.mem_cons_self ..))
    | eq =>
      have hexp : t1.exp = t2.exp := (mpolyExpCmp_eq_iff ..).mp hcmp
      have hc : t1.coeff = t2.coeff := by
        have h := heq t1.exp
        rw [mpolyTermsCoeffAt_sorted_head hs1, hexp, mpolyTermsCoeffAt_sorted_head hs2] at h
        exact h
      have ht : t1 = t2 := by cases t1; cases t2; simp at hexp hc; subst hexp; subst hc; rfl
      subst ht
      have hrest : ∀ e, mpolyTermsCoeffAt r1 e = mpolyTermsCoeffAt r2 e := by
        intro e
        have h := heq e
        rw [mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons] at h
        omega
      exact congrArg (t1 :: ·) (mpolyTermsSorted_ext (mpolyTermsSorted_tail hs1)
        (mpolyTermsSorted_tail hs2)
        (fun u hu => hnz1 u (List.mem_cons_of_mem t1 hu))
        (fun u hu => hnz2 u (List.mem_cons_of_mem t1 hu))
        hrest)

/-- Two canonical `FmpzMpoly`s with equal `nvars` and identical coefficients at every monomial
are structurally equal. -/
theorem mpolyIsCanonical_ext {p q : FmpzMpoly}
    (hp : mpolyIsCanonical p) (hq : mpolyIsCanonical q)
    (hnv : p.nvars = q.nvars) (heq : ∀ e, mpolyCoeffAt p e = mpolyCoeffAt q e) :
    p = q := by
  cases p with
  | mk nvp tp =>
    cases q with
    | mk nvq tq =>
      simp only at hnv
      subst hnv
      exact congrArg (FmpzMpoly.mk nvp)
        (mpolyTermsSorted_ext hp.2 hq.2 (fun t ht => (hp.1 t ht).1)
          (fun t ht => (hq.1 t ht).1) heq)

theorem mpolyInsertTerm_coeffAt (t : MpolyTerm) : ∀ (ts : List MpolyTerm) (e : MpolyExp),
    mpolyTermsCoeffAt (mpolyInsertTerm t ts) e =
      (if t.exp = e then t.coeff else 0) + mpolyTermsCoeffAt ts e
  | [], e => by
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp [hc, mpolyTermsCoeffAt_nil]
    · simp [hc, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil]
  | h :: hs, e => by
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      cases hcmp : mpolyExpCmp t.exp h.exp with
      | gt =>
        simp [mpolyTermsCoeffAt_cons]
      | eq =>
        have hexp : t.exp = h.exp := (mpolyExpCmp_eq_iff ..).mp hcmp
        dsimp only
        by_cases hsum : t.coeff + h.coeff = 0
        · simp only [hsum, ↓reduceIte, mpolyTermsCoeffAt_cons, hexp]
          split <;> omega
        · simp only [hsum, ↓reduceIte, mpolyTermsCoeffAt_cons, hexp]
          split <;> omega
      | lt =>
        simp only [mpolyTermsCoeffAt_cons, mpolyInsertTerm_coeffAt t hs e]
        omega

theorem mpolyInsertTerm_nonzero (t : MpolyTerm) : ∀ {ts : List MpolyTerm},
    (∀ u ∈ ts, u.coeff ≠ 0) → ∀ u ∈ mpolyInsertTerm t ts, u.coeff ≠ 0
  | [], _ => by
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp [hc]
    · simp [hc]
  | h :: hs, hnz => by
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp only [hc, ↓reduceIte]; exact hnz
    · simp only [hc, ↓reduceIte]
      cases mpolyExpCmp t.exp h.exp with
      | gt =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hc
        · exact hnz u hu
      | eq =>
        dsimp only
        by_cases hsum : t.coeff + h.coeff = 0
        · simp only [hsum, ↓reduceIte]
          exact fun u hu => hnz u (List.mem_cons_of_mem h hu)
        · simp only [hsum, ↓reduceIte]
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hsum
          · exact hnz u (List.mem_cons_of_mem h hu)
      | lt =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hnz u (List.mem_cons_self ..)
        · exact mpolyInsertTerm_nonzero t (fun w hw => hnz w (List.mem_cons_of_mem h hw)) u hu

theorem mpolyInsertTerm_exp_mem (t : MpolyTerm) : ∀ {ts : List MpolyTerm} {u : MpolyTerm},
    u ∈ mpolyInsertTerm t ts → u.exp = t.exp ∨ ∃ w ∈ ts, u.exp = w.exp
  | [], u, hu => by
    unfold mpolyInsertTerm at hu
    by_cases hc : t.coeff = 0
    · simp [hc] at hu
    · simp only [hc, ↓reduceIte, List.mem_singleton] at hu
      exact Or.inl (congrArg MpolyTerm.exp hu)
  | h :: hs, u, hu => by
    unfold mpolyInsertTerm at hu
    by_cases hc : t.coeff = 0
    · simp only [hc, ↓reduceIte] at hu
      exact Or.inr ⟨u, hu, rfl⟩
    · simp only [hc, ↓reduceIte] at hu
      cases hcmp : mpolyExpCmp t.exp h.exp with
      | gt =>
        rw [hcmp] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hu, rfl⟩
      | eq =>
        rw [hcmp] at hu; dsimp only at hu
        by_cases hsum : t.coeff + h.coeff = 0
        · simp only [hsum, ↓reduceIte] at hu
          exact Or.inr ⟨u, List.mem_cons_of_mem h hu, rfl⟩
        · simp only [hsum, ↓reduceIte] at hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact Or.inr ⟨h, List.mem_cons_self .., rfl⟩
          · exact Or.inr ⟨u, List.mem_cons_of_mem h hu, rfl⟩
      | lt =>
        rw [hcmp] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Or.inr ⟨u, List.mem_cons_self .., rfl⟩
        · rcases mpolyInsertTerm_exp_mem t hu with h1 | ⟨w, hw, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨w, List.mem_cons_of_mem h hw, h2⟩

theorem mpolyInsertTerm_sorted (t : MpolyTerm) : ∀ {ts : List MpolyTerm},
    mpolyTermsSorted ts → mpolyTermsSorted (mpolyInsertTerm t ts)
  | [], _ => by
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0 <;> simp [hc, mpolyTermsSorted]
  | h :: hs, hsH => by
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp only [hc, ↓reduceIte]; exact hsH
    · simp only [hc, ↓reduceIte]
      cases hcmp : mpolyExpCmp t.exp h.exp with
      | gt => exact ⟨hcmp, hsH⟩
      | eq =>
        dsimp only
        by_cases hsum : t.coeff + h.coeff = 0
        · simp only [hsum, ↓reduceIte]; exact mpolyTermsSorted_tail hsH
        · simp only [hsum, ↓reduceIte]
          cases hs with
          | nil => trivial
          | cons h2 rest => exact ⟨hsH.1, hsH.2⟩
      | lt =>
        have hgt : mpolyExpCmp h.exp t.exp = .gt := (mpolyExpCmp_lt_iff_gt ..).mp hcmp
        have hrec := mpolyInsertTerm_sorted t (mpolyTermsSorted_tail hsH)
        cases hins : mpolyInsertTerm t hs with
        | nil => trivial
        | cons u us =>
          rw [hins] at hrec
          refine ⟨?_, hrec⟩
          have hmem : u ∈ mpolyInsertTerm t hs := by rw [hins]; exact List.mem_cons_self ..
          rcases mpolyInsertTerm_exp_mem t hmem with hexp | ⟨w, hw, hexp⟩
          · rw [hexp]; exact hgt
          · rw [hexp]; exact mpolyTermsSorted_head_gt hsH w hw

theorem mpolyCanon_coeffAt (p : FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (mpolyCanon p) e = mpolyCoeffAt p e := by
  unfold mpolyCoeffAt mpolyCanon
  dsimp only
  suffices h : ∀ (ts acc : List MpolyTerm),
      mpolyTermsCoeffAt (ts.foldl (fun a t => mpolyInsertTerm t a) acc) e =
        mpolyTermsCoeffAt acc e + mpolyTermsCoeffAt ts e by
    simpa [mpolyTermsCoeffAt_nil] using h p.terms []
  intro ts
  induction ts with
  | nil => intro acc; simp [mpolyTermsCoeffAt_nil]
  | cons t ts ih =>
    intro acc
    simp only [List.foldl_cons, ih, mpolyInsertTerm_coeffAt, mpolyTermsCoeffAt_cons]
    omega

theorem mpolyCanon_isCanonical {p : FmpzMpoly} (hlen : mpolyExpLenOk p) :
    mpolyIsCanonical (mpolyCanon p) := by
  unfold mpolyIsCanonical mpolyCanon
  dsimp only
  suffices h : ∀ (ts acc : List MpolyTerm),
      (∀ t ∈ ts, t.exp.length = p.nvars) →
      (∀ u ∈ acc, u.coeff ≠ 0 ∧ u.exp.length = p.nvars) →
      mpolyTermsSorted acc →
      (∀ u ∈ ts.foldl (fun a t => mpolyInsertTerm t a) acc,
        u.coeff ≠ 0 ∧ u.exp.length = p.nvars) ∧
      mpolyTermsSorted (ts.foldl (fun a t => mpolyInsertTerm t a) acc) by
    exact h p.terms [] hlen (fun _ hu => nomatch hu) trivial
  intro ts
  induction ts with
  | nil => intro acc _ hacc hs; exact ⟨hacc, hs⟩
  | cons t ts ih =>
    intro acc hts hacc hs
    simp only [List.foldl_cons]
    refine ih (mpolyInsertTerm t acc)
      (fun u hu => hts u (List.mem_cons_of_mem t hu))
      (fun u hu => ?_)
      (mpolyInsertTerm_sorted t hs)
    refine ⟨mpolyInsertTerm_nonzero t (fun w hw => (hacc w hw).1) u hu, ?_⟩
    rcases mpolyInsertTerm_exp_mem t hu with heq | ⟨w, hw, heq⟩
    · rw [heq]; exact hts t (List.mem_cons_self ..)
    · rw [heq]; exact (hacc w hw).2

theorem mpolyCanon_of_isCanonical {p : FmpzMpoly} (h : mpolyIsCanonical p) :
    mpolyCanon p = p :=
  mpolyIsCanonical_ext (mpolyCanon_isCanonical (fun t ht => (h.1 t ht).2)) h rfl
    (mpolyCanon_coeffAt p)

theorem mpolyCanon_idemp {p : FmpzMpoly} (hlen : mpolyExpLenOk p) :
    mpolyCanon (mpolyCanon p) = mpolyCanon p :=
  mpolyCanon_of_isCanonical (mpolyCanon_isCanonical hlen)

theorem mpolyZero_isCanonical (nv : Nat) : mpolyIsCanonical (mpolyZero nv) :=
  ⟨(fun _ h => nomatch h), trivial⟩

theorem mpolyOne_isCanonical (nv : Nat) : mpolyIsCanonical (mpolyOne nv) := by
  refine ⟨fun t ht => ?_, trivial⟩
  simp only [mpolyOne, List.mem_singleton] at ht
  subst ht
  exact ⟨show (1 : Int) ≠ 0 by decide, by simp [mpolyOne]⟩

theorem mpolyConst_isCanonical (nv : Nat) (c : Int) : mpolyIsCanonical (mpolyConst nv c) := by
  unfold mpolyConst
  by_cases hc : c = 0
  · simp [hc, mpolyIsCanonical, mpolyTermsSorted]
  · simp only [hc, ↓reduceIte]
    exact ⟨fun t ht => by simp at ht; subst ht; exact ⟨hc, by simp⟩, trivial⟩

theorem mpolyMonomial_isCanonical {nv : Nat} (c : Int) {e : MpolyExp} (he : e.length = nv) :
    mpolyIsCanonical (mpolyMonomial nv c e) := by
  unfold mpolyMonomial
  by_cases hc : c = 0
  · simp [hc, mpolyIsCanonical, mpolyTermsSorted]
  · simp only [hc, ↓reduceIte]
    exact ⟨fun t ht => by simp at ht; subst ht; exact ⟨hc, he⟩, trivial⟩

theorem mpolyNeg_isCanonical {p : FmpzMpoly} (h : mpolyExpLenOk p) :
    mpolyIsCanonical (mpolyNeg p) := by
  apply mpolyCanon_isCanonical
  intro t ht; simp only [List.mem_map] at ht
  rcases ht with ⟨u, hu, rfl⟩; exact h u hu

theorem mpolyAdd_isCanonical {a b : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) : mpolyIsCanonical (mpolyAdd a b) := by
  apply mpolyCanon_isCanonical
  intro t ht; simp only [List.mem_append] at ht
  rcases ht with ht | ht
  · exact ha t ht
  · rw [hnv]; exact hb t ht

theorem mpolySub_isCanonical {a b : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) : mpolyIsCanonical (mpolySub a b) :=
  mpolyAdd_isCanonical ha (fun t ht => ((mpolyNeg_isCanonical hb).1 t ht).2) hnv

theorem mpolyScale_isCanonical (c : Int) {p : FmpzMpoly} (h : mpolyExpLenOk p) :
    mpolyIsCanonical (mpolyScale c p) := by
  apply mpolyCanon_isCanonical
  intro t ht; simp only [List.mem_map] at ht
  rcases ht with ⟨u, hu, rfl⟩; exact h u hu

theorem mpolyMulTerm_isCanonical {p : FmpzMpoly} (c : Int) {e : MpolyExp}
    (hp : mpolyExpLenOk p) (he : e.length = p.nvars) :
    mpolyIsCanonical (mpolyMulTerm p c e) := by
  apply mpolyCanon_isCanonical
  intro t ht; simp only [List.mem_map] at ht
  rcases ht with ⟨u, hu, rfl⟩
  dsimp only
  rw [mpolyExpAdd_length u.exp e ((hp u hu).trans he.symm), hp u hu]

theorem mpolyMul_isCanonical {a b : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) : mpolyIsCanonical (mpolyMul a b) := by
  apply mpolyCanon_isCanonical
  intro t ht; simp only [List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨ta, hta, tb, htb, rfl⟩
  dsimp only
  have hlen : ta.exp.length = tb.exp.length := by rw [ha ta hta, hb tb htb, hnv]
  rw [mpolyExpAdd_length ta.exp tb.exp hlen, ha ta hta]

/-! ## 4. Coefficient Formulas & Full Commutative Ring Laws (`Z[x_0..x_{n-1}]`) -/

theorem mpolyCoeffAt_zero (nv : Nat) (e : MpolyExp) :
    mpolyCoeffAt (mpolyZero nv) e = 0 := rfl

theorem mpolyCoeffAt_one (nv : Nat) (e : MpolyExp) :
    mpolyCoeffAt (mpolyOne nv) e = if List.replicate nv 0 = e then 1 else 0 := by
  simp [mpolyCoeffAt, mpolyOne, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil]

theorem mpolyCoeffAt_const (nv : Nat) (c : Int) (e : MpolyExp) :
    mpolyCoeffAt (mpolyConst nv c) e = if List.replicate nv 0 = e then c else 0 := by
  unfold mpolyConst
  by_cases hc : c = 0
  · subst hc; simp [mpolyCoeffAt, mpolyTermsCoeffAt_nil]
  · simp [hc, mpolyCoeffAt, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil]

theorem mpolyTermsCoeffAt_map_neg (ts : List MpolyTerm) (e : MpolyExp) :
    mpolyTermsCoeffAt (ts.map fun t => ⟨-t.coeff, t.exp⟩) e = -mpolyTermsCoeffAt ts e := by
  induction ts with
  | nil => simp [mpolyTermsCoeffAt_nil]
  | cons t ts ih =>
    simp only [List.map_cons, mpolyTermsCoeffAt_cons, ih]
    split <;> omega

theorem mpolyTermsCoeffAt_map_scale (c : Int) (ts : List MpolyTerm) (e : MpolyExp) :
    mpolyTermsCoeffAt (ts.map fun t => ⟨c * t.coeff, t.exp⟩) e = c * mpolyTermsCoeffAt ts e := by
  induction ts with
  | nil => simp [mpolyTermsCoeffAt_nil]
  | cons t ts ih =>
    simp only [List.map_cons, mpolyTermsCoeffAt_cons, ih, Int.mul_add]
    split <;> simp

theorem mpolyCoeffAt_neg (p : FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (mpolyNeg p) e = -mpolyCoeffAt p e := by
  unfold mpolyNeg
  rw [mpolyCanon_coeffAt]
  exact mpolyTermsCoeffAt_map_neg p.terms e

theorem mpolyCoeffAt_add (a b : FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (mpolyAdd a b) e = mpolyCoeffAt a e + mpolyCoeffAt b e := by
  unfold mpolyAdd
  rw [mpolyCanon_coeffAt]
  exact mpolyTermsCoeffAt_append a.terms b.terms e

theorem mpolyCoeffAt_sub (a b : FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (mpolySub a b) e = mpolyCoeffAt a e - mpolyCoeffAt b e := by
  unfold mpolySub
  rw [mpolyCoeffAt_add, mpolyCoeffAt_neg]; omega

theorem mpolyCoeffAt_scale (c : Int) (p : FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (mpolyScale c p) e = c * mpolyCoeffAt p e := by
  unfold mpolyScale
  rw [mpolyCanon_coeffAt]
  exact mpolyTermsCoeffAt_map_scale c p.terms e

theorem mpolyAdd_comm {a b : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) : mpolyAdd a b = mpolyAdd b a :=
  mpolyIsCanonical_ext (mpolyAdd_isCanonical ha hb hnv) (mpolyAdd_isCanonical hb ha hnv.symm)
    hnv (fun e => by rw [mpolyCoeffAt_add, mpolyCoeffAt_add, Int.add_comm])

theorem mpolyAdd_assoc {a b c : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hc : mpolyExpLenOk c) (h1 : a.nvars = b.nvars) (h2 : b.nvars = c.nvars) :
    mpolyAdd (mpolyAdd a b) c = mpolyAdd a (mpolyAdd b c) :=
  mpolyIsCanonical_ext
    (mpolyAdd_isCanonical (fun t ht => ((mpolyAdd_isCanonical ha hb h1).1 t ht).2) hc (h1.trans h2))
    (mpolyAdd_isCanonical ha (fun t ht => ((mpolyAdd_isCanonical hb hc h2).1 t ht).2) h1)
    rfl (fun e => by simp only [mpolyCoeffAt_add]; omega)

theorem mpolyAdd_zero {a : FmpzMpoly} (ha : mpolyIsCanonical a) :
    mpolyAdd a (mpolyZero a.nvars) = a :=
  mpolyIsCanonical_ext
    (mpolyAdd_isCanonical (fun t ht => (ha.1 t ht).2) (fun _ h => nomatch h) rfl)
    ha rfl (fun e => by simp [mpolyCoeffAt_add, mpolyCoeffAt_zero])

theorem mpolyZero_add {a : FmpzMpoly} (ha : mpolyIsCanonical a) :
    mpolyAdd (mpolyZero a.nvars) a = a :=
  mpolyIsCanonical_ext
    (mpolyAdd_isCanonical (fun _ h => nomatch h) (fun t ht => (ha.1 t ht).2) rfl)
    ha rfl (fun e => by simp [mpolyCoeffAt_add, mpolyCoeffAt_zero])

theorem mpolySub_zero {a : FmpzMpoly} (ha : mpolyIsCanonical a) :
    mpolySub a (mpolyZero a.nvars) = a :=
  mpolyIsCanonical_ext
    (mpolySub_isCanonical (fun t ht => (ha.1 t ht).2) (fun _ h => nomatch h) rfl)
    ha rfl (fun e => by simp [mpolyCoeffAt_sub, mpolyCoeffAt_zero])

theorem mpolyZero_sub {a : FmpzMpoly} (ha : mpolyExpLenOk a) :
    mpolySub (mpolyZero a.nvars) a = mpolyNeg a :=
  mpolyIsCanonical_ext
    (mpolySub_isCanonical (fun _ h => nomatch h) ha rfl)
    (mpolyNeg_isCanonical ha) rfl (fun e => by simp [mpolyCoeffAt_sub, mpolyCoeffAt_zero,
      mpolyCoeffAt_neg])

theorem mpolySub_self {a : FmpzMpoly} (ha : mpolyExpLenOk a) :
    mpolySub a a = mpolyZero a.nvars :=
  mpolyIsCanonical_ext (mpolySub_isCanonical ha ha rfl) (mpolyZero_isCanonical a.nvars) rfl
    (fun e => by simp [mpolyCoeffAt_sub, mpolyCoeffAt_zero])

theorem mpolyAdd_sub_cancel {a b : FmpzMpoly} (ha : mpolyIsCanonical a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) : mpolyAdd (mpolySub a b) b = a :=
  mpolyIsCanonical_ext
    (mpolyAdd_isCanonical (fun t ht => ((mpolySub_isCanonical (fun u hu => (ha.1 u hu).2) hb
      hnv).1 t ht).2) hb hnv)
    ha rfl (fun e => by simp only [mpolyCoeffAt_add, mpolyCoeffAt_sub]; omega)

theorem mpolyNeg_neg {a : FmpzMpoly} (ha : mpolyIsCanonical a) :
    mpolyNeg (mpolyNeg a) = a :=
  mpolyIsCanonical_ext
    (mpolyNeg_isCanonical
      (fun t ht => ((mpolyNeg_isCanonical (fun u hu => (ha.1 u hu).2)).1 t ht).2))
    ha rfl (fun e => by simp [mpolyCoeffAt_neg])

theorem mpolyNeg_zero (nv : Nat) : mpolyNeg (mpolyZero nv) = mpolyZero nv := rfl

theorem mpolyNeg_direct {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    mpolyNeg p = ⟨p.nvars, p.terms.map fun t => ⟨-t.coeff, t.exp⟩⟩ := by
  rcases p with ⟨nv, ts⟩
  have hcan : mpolyIsCanonical ⟨nv, ts.map fun t => ⟨-t.coeff, t.exp⟩⟩ := by
    refine ⟨?_, ?_⟩
    · intro t ht; simp only [List.mem_map] at ht
      rcases ht with ⟨u, hu, rfl⟩
      have hu' := hp.1 u hu
      exact ⟨by have hnz := hu'.1; dsimp only; omega, hu'.2⟩
    · have hs := hp.2
      clear hp
      induction ts with
      | nil => trivial
      | cons t1 rest ih =>
        cases rest with
        | nil => trivial
        | cons t2 r2 => exact ⟨hs.1, ih hs.2⟩
  exact mpolyCanon_of_isCanonical hcan

theorem mpolyTermsCoeffAt_flatMap (as bs : List MpolyTerm) (e : MpolyExp) :
    mpolyTermsCoeffAt
      (as.flatMap fun ta => bs.map fun tb => ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩) e =
    as.foldl (fun acc ta =>
      acc + ta.coeff * mpolyTermsCoeffAt
        (bs.map fun tb => ⟨tb.coeff, mpolyExpAdd ta.exp tb.exp⟩) e) 0 := by
  suffices h : ∀ (xs : List MpolyTerm) (init : Int),
      init + mpolyTermsCoeffAt
        (xs.flatMap fun ta => bs.map fun tb => ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩) e =
      xs.foldl (fun acc ta =>
        acc + ta.coeff * mpolyTermsCoeffAt
          (bs.map fun tb => ⟨tb.coeff, mpolyExpAdd ta.exp tb.exp⟩) e) init by
    simpa using h as 0
  intro xs
  induction xs with
  | nil => intro init; simp [mpolyTermsCoeffAt_nil]
  | cons ta rest ih =>
    intro init
    simp only [List.flatMap_cons, List.foldl_cons, mpolyTermsCoeffAt_append]
    rw [← ih]
    have hstep : mpolyTermsCoeffAt
        (bs.map fun tb => MpolyTerm.mk (ta.coeff * tb.coeff) (mpolyExpAdd ta.exp tb.exp)) e =
        ta.coeff * mpolyTermsCoeffAt
          (bs.map fun tb => MpolyTerm.mk tb.coeff (mpolyExpAdd ta.exp tb.exp)) e := by
      have hmap :
          (bs.map fun tb => MpolyTerm.mk (ta.coeff * tb.coeff) (mpolyExpAdd ta.exp tb.exp)) =
          ((bs.map fun tb => MpolyTerm.mk tb.coeff (mpolyExpAdd ta.exp tb.exp)).map fun u =>
            MpolyTerm.mk (ta.coeff * u.coeff) u.exp) := by
        simp [List.map_map]
      rw [hmap, mpolyTermsCoeffAt_map_scale]
    rw [hstep]; omega

theorem mpolyCoeffAt_mul (a b : FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (mpolyMul a b) e = mpolyProdCoeffAt a.terms b.terms e := by
  unfold mpolyMul mpolyProdCoeffAt
  exact mpolyCanon_coeffAt _ e

theorem mpolyProdCoeffAt_nil_left (bs : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt [] bs e = 0 := rfl

theorem mpolyProdCoeffAt_nil_right (as : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt as [] e = 0 := by
  unfold mpolyProdCoeffAt
  induction as with
  | nil => rfl
  | cons _ _ ih => simpa [List.flatMap_cons] using ih

theorem mpolyProdCoeffAt_cons_left (ta : MpolyTerm) (as bs : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt (ta :: as) bs e =
      mpolyTermsCoeffAt (bs.map fun tb => ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩) e +
      mpolyProdCoeffAt as bs e := by
  unfold mpolyProdCoeffAt
  rw [List.flatMap_cons, mpolyTermsCoeffAt_append]

theorem mpolyProdCoeffAt_append_left (a1 a2 bs : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt (a1 ++ a2) bs e =
      mpolyProdCoeffAt a1 bs e + mpolyProdCoeffAt a2 bs e := by
  unfold mpolyProdCoeffAt
  rw [List.flatMap_append, mpolyTermsCoeffAt_append]

theorem mpolyProdCoeffAt_cons_right (as : List MpolyTerm) (tb : MpolyTerm) (bs : List MpolyTerm)
    (e : MpolyExp) :
    mpolyProdCoeffAt as (tb :: bs) e =
      mpolyTermsCoeffAt (as.map fun ta => ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩) e +
      mpolyProdCoeffAt as bs e := by
  induction as with
  | nil => simp [mpolyProdCoeffAt_nil_left, mpolyTermsCoeffAt_nil]
  | cons ta rest ih =>
    rw [mpolyProdCoeffAt_cons_left, List.map_cons, mpolyTermsCoeffAt_cons, ih,
      List.map_cons, mpolyTermsCoeffAt_cons, mpolyProdCoeffAt_cons_left]
    omega

theorem mpolyProdCoeffAt_append_right (as b1 b2 : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt as (b1 ++ b2) e =
      mpolyProdCoeffAt as b1 e + mpolyProdCoeffAt as b2 e := by
  induction b1 with
  | nil => simp [mpolyProdCoeffAt_nil_right]
  | cons tb rest ih =>
    simp only [List.cons_append, mpolyProdCoeffAt_cons_right, ih]; omega

theorem mpolyProdCoeffAt_comm (as bs : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt as bs e = mpolyProdCoeffAt bs as e := by
  induction as with
  | nil => rw [mpolyProdCoeffAt_nil_left, mpolyProdCoeffAt_nil_right]
  | cons ta rest ih =>
    rw [mpolyProdCoeffAt_cons_left, mpolyProdCoeffAt_cons_right, ih]
    congr 1
    have hmap : (bs.map fun tb => MpolyTerm.mk (ta.coeff * tb.coeff) (mpolyExpAdd ta.exp tb.exp)) =
        (bs.map fun tb => MpolyTerm.mk (tb.coeff * ta.coeff) (mpolyExpAdd tb.exp ta.exp)) := by
      apply List.map_congr_left
      intro tb _
      simp [Int.mul_comm, mpolyExpAdd_comm]
    rw [hmap]

theorem mpolyTermsCoeffAt_map_zero_coeff (ex : MpolyExp) (bs : List MpolyTerm) (e : MpolyExp) :
    mpolyTermsCoeffAt (bs.map fun tb => MpolyTerm.mk 0 (mpolyExpAdd ex tb.exp)) e = 0 := by
  induction bs with
  | nil => rfl
  | cons tb rest ih =>
    simp only [List.map_cons, mpolyTermsCoeffAt_cons, ih]
    split <;> omega

theorem mpolyProdCoeffAt_singleton_zero {t : MpolyTerm} (hc : t.coeff = 0)
    (bs : List MpolyTerm) (e : MpolyExp) : mpolyProdCoeffAt [t] bs e = 0 := by
  unfold mpolyProdCoeffAt
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hc, Int.zero_mul]
  exact mpolyTermsCoeffAt_map_zero_coeff t.exp bs e

theorem mpolyProdCoeffAt_insert_left (t : MpolyTerm) (as bs : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt (mpolyInsertTerm t as) bs e =
      mpolyProdCoeffAt [t] bs e + mpolyProdCoeffAt as bs e := by
  induction as with
  | nil =>
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp only [hc, ↓reduceIte, mpolyProdCoeffAt_nil_left, Int.add_zero]
      exact (mpolyProdCoeffAt_singleton_zero hc bs e).symm
    · simp [hc, mpolyProdCoeffAt_nil_left]
  | cons h hs ih =>
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp only [hc, ↓reduceIte, mpolyProdCoeffAt_singleton_zero hc bs e, Int.zero_add]
    · simp only [hc, ↓reduceIte]
      cases hcmp : mpolyExpCmp t.exp h.exp with
      | gt =>
        rw [mpolyProdCoeffAt_cons_left t (h :: hs) bs e,
          mpolyProdCoeffAt_cons_left t [] bs e, mpolyProdCoeffAt_nil_left, Int.add_zero]
      | eq =>
        have hexp : t.exp = h.exp := (mpolyExpCmp_eq_iff ..).mp hcmp
        dsimp only
        have hcomb : ∀ (bs' : List MpolyTerm),
            mpolyTermsCoeffAt
              (bs'.map fun tb => MpolyTerm.mk ((t.coeff + h.coeff) * tb.coeff)
                (mpolyExpAdd h.exp tb.exp)) e =
            mpolyTermsCoeffAt
              (bs'.map fun tb => MpolyTerm.mk (t.coeff * tb.coeff) (mpolyExpAdd t.exp tb.exp)) e +
            mpolyTermsCoeffAt
              (bs'.map fun tb => MpolyTerm.mk (h.coeff * tb.coeff)
                (mpolyExpAdd h.exp tb.exp)) e := by
          intro bs'
          induction bs' with
          | nil => simp [mpolyTermsCoeffAt_nil]
          | cons tb rest ihr =>
            rw [List.map_cons, List.map_cons, List.map_cons,
              mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons, ihr]
            dsimp only
            rw [hexp, Int.add_mul]
            split <;> omega
        by_cases hsum : t.coeff + h.coeff = 0
        · simp only [hsum, ↓reduceIte]
          have h0 := hcomb bs
          rw [hsum] at h0
          simp only [Int.zero_mul] at h0
          rw [mpolyTermsCoeffAt_map_zero_coeff h.exp bs e] at h0
          rw [mpolyProdCoeffAt_cons_left t [] bs e, mpolyProdCoeffAt_nil_left, Int.add_zero,
            mpolyProdCoeffAt_cons_left h hs bs e]
          omega
        · simp only [hsum, ↓reduceIte]
          rw [mpolyProdCoeffAt_cons_left _ hs bs e, mpolyProdCoeffAt_cons_left t [] bs e,
            mpolyProdCoeffAt_nil_left, Int.add_zero, mpolyProdCoeffAt_cons_left h hs bs e,
            hcomb bs]
          omega
      | lt =>
        rw [mpolyProdCoeffAt_cons_left h _ bs e, ih, mpolyProdCoeffAt_cons_left h hs bs e]
        omega

theorem mpolyProdCoeffAt_canon_left (a : FmpzMpoly) (bs : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt (mpolyCanon a).terms bs e = mpolyProdCoeffAt a.terms bs e := by
  unfold mpolyCanon
  dsimp only
  suffices h : ∀ (ts acc : List MpolyTerm),
      mpolyProdCoeffAt (ts.foldl (fun ac t => mpolyInsertTerm t ac) acc) bs e =
        mpolyProdCoeffAt acc bs e + mpolyProdCoeffAt ts bs e by
    simpa [mpolyProdCoeffAt_nil_left] using h a.terms []
  intro ts
  induction ts with
  | nil => intro acc; simp [mpolyProdCoeffAt_nil_left]
  | cons t ts ih =>
    intro acc
    simp only [List.foldl_cons, ih, mpolyProdCoeffAt_insert_left]
    rw [mpolyProdCoeffAt_cons_left t [] bs, mpolyProdCoeffAt_nil_left, Int.add_zero,
      mpolyProdCoeffAt_cons_left]
    omega

theorem mpolyProdCoeffAt_canon_right (as : List MpolyTerm) (b : FmpzMpoly) (e : MpolyExp) :
    mpolyProdCoeffAt as (mpolyCanon b).terms e = mpolyProdCoeffAt as b.terms e := by
  rw [mpolyProdCoeffAt_comm, mpolyProdCoeffAt_canon_left, mpolyProdCoeffAt_comm]

theorem mpolyProdCoeffAt_assoc (as bs cs : List MpolyTerm) (e : MpolyExp) :
    mpolyProdCoeffAt
      (as.flatMap fun ta => bs.map fun tb => ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩)
      cs e =
    mpolyProdCoeffAt as
      (bs.flatMap fun tb => cs.map fun tc => ⟨tb.coeff * tc.coeff, mpolyExpAdd tb.exp tc.exp⟩)
      e := by
  induction as with
  | nil => simp [mpolyProdCoeffAt_nil_left]
  | cons ta rest ih =>
    rw [List.flatMap_cons, mpolyProdCoeffAt_append_left, ih, mpolyProdCoeffAt_cons_left]
    congr 1
    clear ih
    induction bs with
    | nil => simp [mpolyProdCoeffAt_nil_left, mpolyTermsCoeffAt_nil]
    | cons tb brest ihb =>
      rw [List.map_cons, mpolyProdCoeffAt_cons_left, ihb,
        List.flatMap_cons, List.map_append, mpolyTermsCoeffAt_append]
      congr 1
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro tc _
      simp [Int.mul_assoc, mpolyExpAdd_assoc]

theorem mpolyMul_comm {a b : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) : mpolyMul a b = mpolyMul b a :=
  mpolyIsCanonical_ext (mpolyMul_isCanonical ha hb hnv) (mpolyMul_isCanonical hb ha hnv.symm)
    hnv (fun e => by rw [mpolyCoeffAt_mul, mpolyCoeffAt_mul, mpolyProdCoeffAt_comm])

theorem mpolyMul_assoc {a b c : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hc : mpolyExpLenOk c) (h1 : a.nvars = b.nvars) (h2 : b.nvars = c.nvars) :
    mpolyMul (mpolyMul a b) c = mpolyMul a (mpolyMul b c) := by
  refine mpolyIsCanonical_ext
    (mpolyMul_isCanonical (fun t ht => ((mpolyMul_isCanonical ha hb h1).1 t ht).2) hc (h1.trans h2))
    (mpolyMul_isCanonical ha (fun t ht => ((mpolyMul_isCanonical hb hc h2).1 t ht).2) h1)
    rfl (fun e => ?_)
  rw [mpolyCoeffAt_mul, mpolyCoeffAt_mul]
  unfold mpolyMul
  rw [mpolyProdCoeffAt_canon_left, mpolyProdCoeffAt_canon_right]
  exact mpolyProdCoeffAt_assoc a.terms b.terms c.terms e

theorem mpolyMul_add {a b c : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hc : mpolyExpLenOk c) (h1 : a.nvars = b.nvars) (h2 : b.nvars = c.nvars) :
    mpolyMul a (mpolyAdd b c) = mpolyAdd (mpolyMul a b) (mpolyMul a c) := by
  refine mpolyIsCanonical_ext
    (mpolyMul_isCanonical ha (fun t ht => ((mpolyAdd_isCanonical hb hc h2).1 t ht).2) h1)
    (mpolyAdd_isCanonical (fun t ht => ((mpolyMul_isCanonical ha hb h1).1 t ht).2)
      (fun t ht => ((mpolyMul_isCanonical ha hc (h1.trans h2)).1 t ht).2) rfl)
    rfl (fun e => ?_)
  rw [mpolyCoeffAt_mul, mpolyCoeffAt_add, mpolyCoeffAt_mul, mpolyCoeffAt_mul]
  unfold mpolyAdd
  rw [mpolyProdCoeffAt_canon_right, mpolyProdCoeffAt_append_right]

theorem mpolyAdd_mul {a b c : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hc : mpolyExpLenOk c) (h1 : a.nvars = b.nvars) (h2 : b.nvars = c.nvars) :
    mpolyMul (mpolyAdd a b) c = mpolyAdd (mpolyMul a c) (mpolyMul b c) := by
  rw [mpolyMul_comm (fun t ht => ((mpolyAdd_isCanonical ha hb h1).1 t ht).2) hc (h1.trans h2),
    mpolyMul_add hc ha hb (h1.trans h2).symm h1,
    mpolyMul_comm hc ha (h1.trans h2).symm, mpolyMul_comm hc hb h2.symm]

theorem mpolyMul_zero {a : FmpzMpoly} (ha : mpolyExpLenOk a) :
    mpolyMul a (mpolyZero a.nvars) = mpolyZero a.nvars :=
  mpolyIsCanonical_ext (mpolyMul_isCanonical ha (fun _ h => nomatch h) rfl)
    (mpolyZero_isCanonical a.nvars) rfl
    (fun e => by
      rw [mpolyCoeffAt_mul]; simp [mpolyZero, mpolyProdCoeffAt_nil_right, mpolyCoeffAt,
        mpolyTermsCoeffAt_nil])

theorem mpolyZero_mul {a : FmpzMpoly} (ha : mpolyExpLenOk a) :
    mpolyMul (mpolyZero a.nvars) a = mpolyZero a.nvars :=
  mpolyIsCanonical_ext (mpolyMul_isCanonical (fun _ h => nomatch h) ha rfl)
    (mpolyZero_isCanonical a.nvars) rfl
    (fun e => by
      rw [mpolyCoeffAt_mul]; simp [mpolyZero, mpolyProdCoeffAt_nil_left, mpolyCoeffAt,
        mpolyTermsCoeffAt_nil])

theorem mpolyMul_one {a : FmpzMpoly} (ha : mpolyIsCanonical a) :
    mpolyMul a (mpolyOne a.nvars) = a := by
  refine mpolyIsCanonical_ext
    (mpolyMul_isCanonical (fun t ht => (ha.1 t ht).2)
      (fun t ht => ((mpolyOne_isCanonical a.nvars).1 t ht).2) rfl)
    ha rfl (fun e => ?_)
  rw [mpolyCoeffAt_mul]
  unfold mpolyOne mpolyProdCoeffAt
  dsimp only
  have hflat : (a.terms.flatMap fun ta =>
      [MpolyTerm.mk 1 (List.replicate a.nvars 0)].map fun tb =>
        MpolyTerm.mk (ta.coeff * tb.coeff) (mpolyExpAdd ta.exp tb.exp)) = a.terms := by
    have hlen : ∀ t ∈ a.terms, t.exp.length = a.nvars := fun t ht => (ha.1 t ht).2
    clear ha
    rcases a with ⟨nv, ts⟩
    dsimp only at hlen ⊢
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, List.map_cons, List.map_nil, List.singleton_append]
      dsimp only
      have htlen : t.exp.length = nv := hlen t (List.mem_cons_self ..)
      have ht0 : mpolyExpAdd t.exp (List.replicate nv 0) = t.exp := by
        rw [← htlen]; exact mpolyExpAdd_zero_right t.exp
      rw [Int.mul_one, ht0]
      exact congrArg (t :: ·) (ih (fun u hu => hlen u (List.mem_cons_of_mem t hu)))
  rw [hflat]; rfl

theorem mpolyOne_mul {a : FmpzMpoly} (ha : mpolyIsCanonical a) :
    mpolyMul (mpolyOne a.nvars) a = a := by
  rw [mpolyMul_comm (fun t ht => ((mpolyOne_isCanonical a.nvars).1 t ht).2)
    (fun t ht => (ha.1 t ht).2) rfl, mpolyMul_one ha]

theorem mpolyMul_neg {a b : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) : mpolyMul a (mpolyNeg b) = mpolyNeg (mpolyMul a b) := by
  refine mpolyIsCanonical_ext
    (mpolyMul_isCanonical ha (fun t ht => ((mpolyNeg_isCanonical hb).1 t ht).2) hnv)
    (mpolyNeg_isCanonical (fun t ht => ((mpolyMul_isCanonical ha hb hnv).1 t ht).2))
    rfl (fun e => ?_)
  rw [mpolyCoeffAt_mul, mpolyCoeffAt_neg, mpolyCoeffAt_mul]
  unfold mpolyNeg
  rw [mpolyProdCoeffAt_canon_right]
  dsimp only
  induction a.terms with
  | nil => simp [mpolyProdCoeffAt_nil_left]
  | cons ta rest ih =>
    rw [mpolyProdCoeffAt_cons_left, mpolyProdCoeffAt_cons_left, ih]
    have hneg : mpolyTermsCoeffAt
        ((b.terms.map fun t => MpolyTerm.mk (-t.coeff) t.exp).map fun tb =>
          MpolyTerm.mk (ta.coeff * tb.coeff) (mpolyExpAdd ta.exp tb.exp)) e =
        -mpolyTermsCoeffAt
          (b.terms.map fun tb =>
            MpolyTerm.mk (ta.coeff * tb.coeff) (mpolyExpAdd ta.exp tb.exp)) e := by
      rw [← mpolyTermsCoeffAt_map_neg]
      congr 1
      simp only [List.map_map]
      apply List.map_congr_left
      intro tb _; simp [Int.mul_neg]
    rw [hneg]; omega

theorem mpolyNeg_mul {a b : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) : mpolyMul (mpolyNeg a) b = mpolyNeg (mpolyMul a b) := by
  rw [mpolyMul_comm (fun t ht => ((mpolyNeg_isCanonical ha).1 t ht).2) hb hnv,
    mpolyMul_neg hb ha hnv.symm, mpolyMul_comm hb ha hnv.symm]

theorem mpolyMul_sub {a b c : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hc : mpolyExpLenOk c) (h1 : a.nvars = b.nvars) (h2 : b.nvars = c.nvars) :
    mpolyMul a (mpolySub b c) = mpolySub (mpolyMul a b) (mpolyMul a c) := by
  unfold mpolySub
  rw [mpolyMul_add ha hb (fun t ht => ((mpolyNeg_isCanonical hc).1 t ht).2) h1 h2,
    mpolyMul_neg ha hc (h1.trans h2)]

theorem mpolySub_mul {a b c : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hc : mpolyExpLenOk c) (h1 : a.nvars = b.nvars) (h2 : b.nvars = c.nvars) :
    mpolyMul (mpolySub a b) c = mpolySub (mpolyMul a c) (mpolyMul b c) := by
  unfold mpolySub
  rw [mpolyAdd_mul ha (fun t ht => ((mpolyNeg_isCanonical hb).1 t ht).2) hc h1 h2,
    mpolyNeg_mul hb hc h2]

theorem mpolyScale_eq_mul_const (c : Int) {p : FmpzMpoly} (hp : mpolyExpLenOk p) :
    mpolyScale c p = mpolyMul (mpolyConst p.nvars c) p := by
  refine mpolyIsCanonical_ext (mpolyScale_isCanonical c hp)
    (mpolyMul_isCanonical (fun t ht => ((mpolyConst_isCanonical p.nvars c).1 t ht).2) hp
      (mpolyConst_nvars p.nvars c))
    (by simp) (fun e => ?_)
  rw [mpolyCoeffAt_scale, mpolyCoeffAt_mul]
  unfold mpolyConst
  by_cases hc : c = 0
  · subst hc; simp [mpolyProdCoeffAt_nil_left]
  · simp only [hc, ↓reduceIte]
    rw [mpolyProdCoeffAt_cons_left, mpolyProdCoeffAt_nil_left, Int.add_zero]
    have hmap : (p.terms.map fun tb => MpolyTerm.mk (c * tb.coeff)
          (mpolyExpAdd (List.replicate p.nvars 0) tb.exp)) =
        (p.terms.map fun tb => MpolyTerm.mk (c * tb.coeff) tb.exp) := by
      apply List.map_congr_left
      intro tb htb
      have hl : tb.exp.length = p.nvars := hp tb htb
      simp [← hl, mpolyExpAdd_zero_left]
    rw [hmap, mpolyTermsCoeffAt_map_scale]; rfl

theorem mpolyMulTerm_eq_mul {p : FmpzMpoly} (c : Int) {e : MpolyExp}
    (hp : mpolyExpLenOk p) (he : e.length = p.nvars) :
    mpolyMulTerm p c e = mpolyMul p (mpolyMonomial p.nvars c e) := by
  refine mpolyIsCanonical_ext (mpolyMulTerm_isCanonical c hp he)
    (mpolyMul_isCanonical hp (fun t ht => ((mpolyMonomial_isCanonical c he).1 t ht).2)
      (mpolyMonomial_nvars p.nvars c e).symm)
    rfl (fun x => ?_)
  unfold mpolyMulTerm mpolyMonomial
  rw [mpolyCanon_coeffAt, mpolyCoeffAt_mul]
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, mpolyProdCoeffAt_nil_right, mpolyCoeffAt]
    induction p.terms with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, mpolyTermsCoeffAt_cons, ih]
      dsimp only; rw [Int.mul_zero]; split <;> omega
  · simp only [hc, ↓reduceIte, mpolyCoeffAt]
    rw [mpolyProdCoeffAt_cons_right, mpolyProdCoeffAt_nil_right, Int.add_zero]

theorem mpolyMulTerm_direct {p : FmpzMpoly} {c : Int} {e : MpolyExp}
    (hp : mpolyIsCanonical p) (hc : c ≠ 0) (he : e.length = p.nvars) :
    mpolyMulTerm p c e = ⟨p.nvars, p.terms.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩⟩ := by
  rcases p with ⟨nv, ts⟩
  dsimp only at he ⊢
  have hcan : mpolyIsCanonical ⟨nv, ts.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩⟩ := by
    refine ⟨?_, ?_⟩
    · intro u hu; simp only [List.mem_map] at hu
      rcases hu with ⟨t, ht, rfl⟩
      have h1 := hp.1 t ht
      refine ⟨Int.mul_ne_zero h1.1 hc, ?_⟩
      rw [mpolyExpAdd_length t.exp e (h1.2.trans he.symm), h1.2]
    · have hall : ∀ t ∈ ts, t.exp.length = nv := fun t ht => (hp.1 t ht).2
      have hs := hp.2
      clear hp
      induction ts with
      | nil => trivial
      | cons t1 rest ih =>
        cases rest with
        | nil => trivial
        | cons t2 r2 =>
          refine ⟨?_, ih (fun u hu => hall u (List.mem_cons_of_mem t1 hu)) hs.2⟩
          dsimp only
          rw [mpolyExpCmp_add_right ((hall t1 (List.mem_cons_self ..)).trans he.symm)
            ((hall t2 (List.mem_cons_of_mem t1 (List.mem_cons_self ..))).trans he.symm)]
          exact hs.1
  exact mpolyCanon_of_isCanonical hcan

/-! ## 5. Integral Domain (`mpolyMul_ne_zero`), Cancellation, & Leading-Term Reduction -/

theorem mpolyMul_lead_coeff {a b : FmpzMpoly} {ta tb : MpolyTerm} {ra rb : List MpolyTerm}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hta : a.terms = ta :: ra) (htb : b.terms = tb :: rb) :
    mpolyCoeffAt (mpolyMul a b) (mpolyExpAdd ta.exp tb.exp) = ta.coeff * tb.coeff := by
  rw [mpolyCoeffAt_mul, hta, htb, mpolyProdCoeffAt_cons_left, List.map_cons,
    mpolyTermsCoeffAt_cons]
  simp only [↓reduceIte]
  have hla : ta.exp.length = tb.exp.length := by
    have h1 := (ha.1 ta (by rw [hta]; exact List.mem_cons_self ..)).2
    have h2 := (hb.1 tb (by rw [htb]; exact List.mem_cons_self ..)).2
    omega
  have hsa : mpolyTermsSorted (ta :: ra) := hta ▸ ha.2
  have hsb : mpolyTermsSorted (tb :: rb) := htb ▸ hb.2
  have h1 : mpolyTermsCoeffAt
      (rb.map fun ub => ⟨ta.coeff * ub.coeff, mpolyExpAdd ta.exp ub.exp⟩)
      (mpolyExpAdd ta.exp tb.exp) = 0 := by
    apply mpolyTermsCoeffAt_eq_zero_of_forall_ne
    intro u hu heq
    simp only [List.mem_map] at hu
    rcases hu with ⟨ub, hub, rfl⟩
    dsimp only at heq
    have hubLen : ub.exp.length = tb.exp.length := by
      have h1 := (hb.1 ub (by rw [htb]; exact List.mem_cons_of_mem tb hub)).2
      have h2 := (hb.1 tb (by rw [htb]; exact List.mem_cons_self ..)).2
      omega
    have hgt : mpolyExpCmp tb.exp ub.exp = .gt := mpolyTermsSorted_head_gt hsb ub hub
    have hcmp := mpolyExpCmp_add_left hla.symm (hubLen.trans hla.symm)
    rw [heq, mpolyExpCmp_refl] at hcmp
    rw [hgt] at hcmp; cases hcmp
  have h2 : mpolyProdCoeffAt ra (tb :: rb) (mpolyExpAdd ta.exp tb.exp) = 0 := by
    unfold mpolyProdCoeffAt
    apply mpolyTermsCoeffAt_eq_zero_of_forall_ne
    intro u hu heq
    simp only [List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨ua, hua, ub, hub, rfl⟩
    dsimp only at heq
    have huaLen : ua.exp.length = tb.exp.length := by
      have h1 := (ha.1 ua (by rw [hta]; exact List.mem_cons_of_mem ta hua)).2
      have h2 := (hb.1 tb (by rw [htb]; exact List.mem_cons_self ..)).2
      omega
    have hubLen : ub.exp.length = tb.exp.length := by
      have h1 := (hb.1 ub (by rw [htb]; exact hub)).2
      have h2 := (hb.1 tb (by rw [htb]; exact List.mem_cons_self ..)).2
      omega
    have hgta : mpolyExpCmp ta.exp ua.exp = .gt := mpolyTermsSorted_head_gt hsa ua hua
    have hgeb : mpolyExpCmp tb.exp ub.exp = .gt ∨ mpolyExpCmp tb.exp ub.exp = .eq := by
      simp only [List.mem_cons] at hub
      rcases hub with rfl | hub
      · exact Or.inr (mpolyExpCmp_refl _)
      · exact Or.inl (mpolyTermsSorted_head_gt hsb ub hub)
    have hcmp1 : mpolyExpCmp (mpolyExpAdd ta.exp tb.exp) (mpolyExpAdd ua.exp tb.exp) = .gt := by
      rw [mpolyExpCmp_add_right hla huaLen]; exact hgta
    have hcmp2 : mpolyExpCmp (mpolyExpAdd ua.exp tb.exp) (mpolyExpAdd ua.exp ub.exp) = .gt ∨
        mpolyExpCmp (mpolyExpAdd ua.exp tb.exp) (mpolyExpAdd ua.exp ub.exp) = .eq := by
      rw [mpolyExpCmp_add_left huaLen.symm (hubLen.trans huaLen.symm)]; exact hgeb
    have hgt := mpolyExpCmp_gt_ge_trans hcmp1 hcmp2
    rw [heq, mpolyExpCmp_refl] at hgt; cases hgt
  rw [h1, h2]; omega

/-- `Z[x_0, ..., x_{n-1}]` is an integral domain: product of canonical nonzero polynomials is
nonzero. -/
theorem mpolyMul_ne_zero {a b : FmpzMpoly}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hanz : a.terms ≠ []) (hbnz : b.terms ≠ []) : (mpolyMul a b).terms ≠ [] := by
  cases hta : a.terms with
  | nil => exact absurd hta hanz
  | cons ta ra =>
    cases htb : b.terms with
    | nil => exact absurd htb hbnz
    | cons tb rb =>
      intro hz
      have hc := mpolyMul_lead_coeff ha hb hnv hta htb
      have hca : ta.coeff ≠ 0 := (ha.1 ta (by rw [hta]; exact List.mem_cons_self ..)).1
      have hcb : tb.coeff ≠ 0 := (hb.1 tb (by rw [htb]; exact List.mem_cons_self ..)).1
      have h0 : mpolyCoeffAt (mpolyMul a b) (mpolyExpAdd ta.exp tb.exp) = 0 := by
        unfold mpolyCoeffAt; rw [hz]; rfl
      rw [h0] at hc
      exact Int.mul_ne_zero hca hcb hc.symm

theorem mpolyMul_right_cancel {a b c : FmpzMpoly}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hc : mpolyIsCanonical c)
    (h1 : a.nvars = b.nvars) (h2 : b.nvars = c.nvars) (hcnz : c.terms ≠ [])
    (heq : mpolyMul a c = mpolyMul b c) : a = b := by
  have hsub : mpolyMul (mpolySub a b) c = mpolyZero a.nvars := by
    rw [mpolySub_mul (fun t ht => (ha.1 t ht).2) (fun t ht => (hb.1 t ht).2)
      (fun t ht => (hc.1 t ht).2) h1 h2, heq, h1]
    exact mpolySub_self (fun t ht => ((mpolyMul_isCanonical (fun u hu => (hb.1 u hu).2)
      (fun u hu => (hc.1 u hu).2) h2).1 t ht).2)
  have hab : (mpolySub a b).terms = [] :=
    Classical.byContradiction fun hne => by
      have hnz := mpolyMul_ne_zero
        (mpolySub_isCanonical (fun t ht => (ha.1 t ht).2) (fun t ht => (hb.1 t ht).2) h1)
        hc (h1.trans h2) hne hcnz
      rw [hsub] at hnz; exact hnz rfl
  refine mpolyIsCanonical_ext ha hb h1 (fun e => ?_)
  have h0 : mpolyCoeffAt (mpolySub a b) e = 0 := by unfold mpolyCoeffAt; rw [hab]; rfl
  rw [mpolyCoeffAt_sub] at h0; omega

theorem mpolySub_cancel_lead {a b : FmpzMpoly} {t : MpolyTerm} {ra rb : List MpolyTerm}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hta : a.terms = t :: ra) (htb : b.terms = t :: rb) :
    ∀ u ∈ (mpolySub a b).terms, mpolyExpCmp u.exp t.exp = .lt := by
  have hsubCan := mpolySub_isCanonical (fun x hx => (ha.1 x hx).2) (fun x hx => (hb.1 x hx).2) hnv
  intro u hu
  have hunz : u.coeff ≠ 0 := (hsubCan.1 u hu).1
  have hcoeff : mpolyCoeffAt (mpolySub a b) u.exp ≠ 0 := by
    have hmem : ∀ {ts : List MpolyTerm}, mpolyTermsSorted ts → (∀ x ∈ ts, x.coeff ≠ 0) →
        ∀ x ∈ ts, mpolyTermsCoeffAt ts x.exp = x.coeff := by
      intro ts
      induction ts with
      | nil => intro _ _ _ h; exact nomatch h
      | cons hd tl ih =>
        intro hs hnz x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact mpolyTermsCoeffAt_sorted_head hs
        · rw [mpolyTermsCoeffAt_cons]
          have hgt : mpolyExpCmp hd.exp x.exp = .gt := mpolyTermsSorted_head_gt hs x hx
          have hne : hd.exp ≠ x.exp := fun h => by rw [h, mpolyExpCmp_refl] at hgt; cases hgt
          simp only [hne, ↓reduceIte, Int.zero_add]
          exact ih (mpolyTermsSorted_tail hs) (fun y hy => hnz y (List.mem_cons_of_mem hd hy)) x hx
    rw [mpolyCoeffAt, hmem hsubCan.2 (fun x hx => (hsubCan.1 x hx).1) u hu]
    exact hunz
  rw [mpolyCoeffAt_sub] at hcoeff
  cases hcmp : mpolyExpCmp u.exp t.exp with
  | lt => rfl
  | eq =>
    have heq : u.exp = t.exp := (mpolyExpCmp_eq_iff ..).mp hcmp
    rw [heq] at hcoeff
    unfold mpolyCoeffAt at hcoeff
    rw [hta, htb, mpolyTermsCoeffAt_sorted_head (hta ▸ ha.2),
      mpolyTermsCoeffAt_sorted_head (htb ▸ hb.2)] at hcoeff
    omega
  | gt =>
    unfold mpolyCoeffAt at hcoeff
    rw [hta, htb, mpolyTermsCoeffAt_sorted_gt_zero (hta ▸ ha.2) hcmp,
      mpolyTermsCoeffAt_sorted_gt_zero (htb ▸ hb.2) hcmp] at hcoeff
    omega

theorem mpolySub_cancel_lead_measure {a b : FmpzMpoly} {t : MpolyTerm} {ra rb : List MpolyTerm}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hua : ∀ x ∈ a.terms, mpolyExpU32 x.exp) (hub : ∀ x ∈ b.terms, mpolyExpU32 x.exp)
    (hta : a.terms = t :: ra) (htb : b.terms = t :: rb) :
    mpolyLeadMeasure (mpolySub a b) < mpolyLeadMeasure a := by
  unfold mpolyLeadMeasure
  rw [hta]
  cases hsub : (mpolySub a b).terms with
  | nil => dsimp only; omega
  | cons u us =>
    have hlt : mpolyExpCmp u.exp t.exp = .lt :=
      mpolySub_cancel_lead ha hb hnv hta htb u (by rw [hsub]; exact List.mem_cons_self ..)
    have hsubCan := mpolySub_isCanonical (fun x hx => (ha.1 x hx).2) (fun x hx => (hb.1 x hx).2) hnv
    have hlen : u.exp.length = t.exp.length := by
      have h1 := (hsubCan.1 u (by rw [hsub]; exact List.mem_cons_self ..)).2
      have h2 := (ha.1 t (by rw [hta]; exact List.mem_cons_self ..)).2
      exact h1.trans h2.symm
    have huU : mpolyExpU32 u.exp := by
      have hc : mpolyCoeffAt (mpolySub a b) u.exp ≠ 0 := by
        have hnz : u.coeff ≠ 0 := (hsubCan.1 u (by rw [hsub]; exact List.mem_cons_self ..)).1
        unfold mpolyCoeffAt
        rw [hsub, mpolyTermsCoeffAt_sorted_head (hsub ▸ hsubCan.2)]
        exact hnz
      rw [mpolyCoeffAt_sub] at hc
      by_cases ha0 : mpolyCoeffAt a u.exp = 0
      · have hbne : mpolyCoeffAt b u.exp ≠ 0 := by omega
        exact Classical.byContradiction fun hnot => by
          have hz : mpolyCoeffAt b u.exp = 0 := by
            apply mpolyTermsCoeffAt_eq_zero_of_forall_ne
            intro x hx heq; exact hnot (heq ▸ hub x hx)
          exact hbne hz
      · exact Classical.byContradiction fun hnot => by
          have hz : mpolyCoeffAt a u.exp = 0 := by
            apply mpolyTermsCoeffAt_eq_zero_of_forall_ne
            intro x hx heq; exact hnot (heq ▸ hua x hx)
          exact ha0 hz
    have htU : mpolyExpU32 t.exp := hua t (by rw [hta]; exact List.mem_cons_self ..)
    have hrank := (mpolyExpCmp_lt_iff_lexRank hlen huU htU).mp hlt
    dsimp only; omega

/-! ## 6. Exact Evaluation Homomorphism (`evalMpoly_*` & `evalMpolyQ`) -/

theorem evalMpolyTerms_foldl_shift (ts : List MpolyTerm) (vals : List Rat) (init : Rat) :
    ts.foldl (fun acc t => acc + (t.coeff : Rat) * evalMonomial t.exp vals) init =
      init + evalMpolyTerms ts vals := by
  unfold evalMpolyTerms
  induction ts generalizing init with
  | nil => simp [Rat.add_zero]
  | cons t ts ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + (t.coeff : Rat) * evalMonomial t.exp vals),
      ih ((t.coeff : Rat) * evalMonomial t.exp vals), Rat.add_assoc]

theorem evalMpolyTerms_nil (vals : List Rat) : evalMpolyTerms [] vals = 0 := rfl

theorem evalMpolyTerms_cons (t : MpolyTerm) (ts : List MpolyTerm) (vals : List Rat) :
    evalMpolyTerms (t :: ts) vals =
      (t.coeff : Rat) * evalMonomial t.exp vals + evalMpolyTerms ts vals := by
  unfold evalMpolyTerms
  simp only [List.foldl_cons, Rat.zero_add]
  exact evalMpolyTerms_foldl_shift ts vals ((t.coeff : Rat) * evalMonomial t.exp vals)

theorem evalMpolyTerms_append (ts1 ts2 : List MpolyTerm) (vals : List Rat) :
    evalMpolyTerms (ts1 ++ ts2) vals = evalMpolyTerms ts1 vals + evalMpolyTerms ts2 vals := by
  induction ts1 with
  | nil => simp [evalMpolyTerms_nil, Rat.zero_add]
  | cons t ts ih =>
    simp only [List.cons_append, evalMpolyTerms_cons, ih, Rat.add_assoc]

theorem evalMpoly_eq_terms (p : FmpzMpoly) (vals : List Rat) :
    evalMpoly p vals = evalMpolyTerms p.terms vals := rfl

theorem evalMpolyTerms_insertTerm (t : MpolyTerm) : ∀ (ts : List MpolyTerm) (vals : List Rat),
    evalMpolyTerms (mpolyInsertTerm t ts) vals =
      (t.coeff : Rat) * evalMonomial t.exp vals + evalMpolyTerms ts vals
  | [], vals => by
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp [hc, evalMpolyTerms_nil, Rat.zero_mul, Rat.add_zero]
    · simp [hc, evalMpolyTerms_cons, evalMpolyTerms_nil]
  | h :: hs, vals => by
    unfold mpolyInsertTerm
    by_cases hc : t.coeff = 0
    · simp [hc, Rat.zero_mul, Rat.zero_add]
    · simp only [hc, ↓reduceIte]
      cases hcmp : mpolyExpCmp t.exp h.exp with
      | gt => simp [evalMpolyTerms_cons]
      | eq =>
        have hexp : t.exp = h.exp := (mpolyExpCmp_eq_iff ..).mp hcmp
        dsimp only
        have hcast : ((t.coeff + h.coeff : Int) : Rat) = (t.coeff : Rat) + (h.coeff : Rat) := by
          simp
        by_cases hsum : t.coeff + h.coeff = 0
        · simp only [hsum, ↓reduceIte, evalMpolyTerms_cons, hexp]
          have h0 : (t.coeff : Rat) + (h.coeff : Rat) = 0 := by rw [← hcast, hsum]; rfl
          have hmul : (t.coeff : Rat) * evalMonomial h.exp vals +
              (h.coeff : Rat) * evalMonomial h.exp vals = 0 := by
            rw [← Rat.add_mul, h0, Rat.zero_mul]
          rw [← Rat.add_assoc, hmul, Rat.zero_add]
        · simp only [hsum, ↓reduceIte, evalMpolyTerms_cons, hexp, hcast, Rat.add_mul, Rat.add_assoc]
      | lt =>
        simp only [evalMpolyTerms_cons, evalMpolyTerms_insertTerm t hs vals]
        rw [← Rat.add_assoc,
          Rat.add_comm ((h.coeff : Rat) * evalMonomial h.exp vals), Rat.add_assoc]

theorem evalMpoly_canon (p : FmpzMpoly) (vals : List Rat) :
    evalMpoly (mpolyCanon p) vals = evalMpoly p vals := by
  simp only [evalMpoly_eq_terms, mpolyCanon]
  suffices h : ∀ (ts acc : List MpolyTerm),
      evalMpolyTerms (ts.foldl (fun a t => mpolyInsertTerm t a) acc) vals =
        evalMpolyTerms acc vals + evalMpolyTerms ts vals by
    simpa [evalMpolyTerms_nil, Rat.zero_add] using h p.terms []
  intro ts
  induction ts with
  | nil => intro acc; simp [evalMpolyTerms_nil, Rat.add_zero]
  | cons t ts ih =>
    intro acc
    simp only [List.foldl_cons, ih, evalMpolyTerms_insertTerm, evalMpolyTerms_cons]
    rw [Rat.add_comm ((t.coeff : Rat) * evalMonomial t.exp vals) (evalMpolyTerms acc vals),
      Rat.add_assoc]

theorem evalMonomial_zero : ∀ (n : Nat) (vals : List Rat),
    evalMonomial (List.replicate n 0) vals = 1
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => by
    simp [List.replicate_succ, evalMonomial, evalMonomial_zero n xs]

theorem rat_pow_add (x : Rat) (a : Nat) : ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by simp
  | b + 1 => by
    rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, rat_pow_add x a b, Rat.mul_assoc]

theorem evalMonomial_expAdd : ∀ {e1 e2 : MpolyExp} (vals : List Rat),
    e1.length = e2.length →
    evalMonomial (mpolyExpAdd e1 e2) vals = evalMonomial e1 vals * evalMonomial e2 vals
  | [], [], _, _ => by simp [mpolyExpAdd, evalMonomial]
  | _ :: _, _ :: _, [], _ => by simp [mpolyExpAdd, evalMonomial]
  | a :: as, b :: bs, x :: xs, hlen => by
    simp only [mpolyExpAdd, evalMonomial, rat_pow_add,
      evalMonomial_expAdd xs (Nat.succ.inj hlen)]
    grind

theorem evalMpoly_zero (nv : Nat) (vals : List Rat) :
    evalMpoly (mpolyZero nv) vals = 0 := rfl

theorem evalMpoly_one (nv : Nat) (vals : List Rat) :
    evalMpoly (mpolyOne nv) vals = 1 := by
  simp [evalMpoly_eq_terms, mpolyOne, evalMpolyTerms_cons, evalMpolyTerms_nil, evalMonomial_zero,
    Rat.add_zero]

theorem evalMpoly_const (nv : Nat) (c : Int) (vals : List Rat) :
    evalMpoly (mpolyConst nv c) vals = (c : Rat) := by
  unfold mpolyConst
  by_cases hc : c = 0
  · subst hc; rfl
  · simp [hc, evalMpoly_eq_terms, evalMpolyTerms_cons, evalMpolyTerms_nil, evalMonomial_zero,
      Rat.add_zero]

theorem evalMpoly_neg (p : FmpzMpoly) (vals : List Rat) :
    evalMpoly (mpolyNeg p) vals = -evalMpoly p vals := by
  unfold mpolyNeg
  rw [evalMpoly_canon, evalMpoly_eq_terms, evalMpoly_eq_terms]
  dsimp only
  induction p.terms with
  | nil => simp [evalMpolyTerms_nil]
  | cons t ts ih =>
    simp only [List.map_cons, evalMpolyTerms_cons, ih]
    grind

theorem evalMpoly_add (a b : FmpzMpoly) (vals : List Rat) :
    evalMpoly (mpolyAdd a b) vals = evalMpoly a vals + evalMpoly b vals := by
  unfold mpolyAdd
  rw [evalMpoly_canon, evalMpoly_eq_terms, evalMpoly_eq_terms, evalMpoly_eq_terms]
  exact evalMpolyTerms_append a.terms b.terms vals

theorem evalMpoly_sub (a b : FmpzMpoly) (vals : List Rat) :
    evalMpoly (mpolySub a b) vals = evalMpoly a vals - evalMpoly b vals := by
  unfold mpolySub
  rw [evalMpoly_add, evalMpoly_neg]; grind

theorem evalMpoly_scale (c : Int) (p : FmpzMpoly) (vals : List Rat) :
    evalMpoly (mpolyScale c p) vals = (c : Rat) * evalMpoly p vals := by
  unfold mpolyScale
  rw [evalMpoly_canon, evalMpoly_eq_terms, evalMpoly_eq_terms]
  dsimp only
  induction p.terms with
  | nil => simp [evalMpolyTerms_nil]
  | cons t ts ih =>
    simp only [List.map_cons, evalMpolyTerms_cons, ih]
    grind

theorem evalMpoly_mul {a b : FmpzMpoly} (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b)
    (hnv : a.nvars = b.nvars) (vals : List Rat) :
    evalMpoly (mpolyMul a b) vals = evalMpoly a vals * evalMpoly b vals := by
  rcases a with ⟨nva, tsa⟩
  rcases b with ⟨nvb, tsb⟩
  unfold mpolyMul
  rw [evalMpoly_canon, evalMpoly_eq_terms, evalMpoly_eq_terms, evalMpoly_eq_terms]
  dsimp only at ha hb hnv ⊢
  have hallA : ∀ ta ∈ tsa, ta.exp.length = nva := ha
  have hallB : ∀ tb ∈ tsb, tb.exp.length = nva := fun tb htb => (hb tb htb).trans hnv.symm
  clear ha hb hnv
  induction tsa with
  | nil => simp [evalMpolyTerms_nil]
  | cons ta rest ih =>
    rw [List.flatMap_cons, evalMpolyTerms_append,
      ih (fun u hu => hallA u (List.mem_cons_of_mem ta hu)), evalMpolyTerms_cons]
    have htaLen : ta.exp.length = nva := hallA ta (List.mem_cons_self ..)
    have hrow : evalMpolyTerms
        (tsb.map fun tb => MpolyTerm.mk (ta.coeff * tb.coeff) (mpolyExpAdd ta.exp tb.exp)) vals =
        (ta.coeff : Rat) * evalMonomial ta.exp vals * evalMpolyTerms tsb vals := by
      clear ih hallA
      induction tsb with
      | nil => simp [evalMpolyTerms_nil]
      | cons tb brest ihb =>
        have htbLen : tb.exp.length = nva := hallB tb (List.mem_cons_self ..)
        simp only [List.map_cons, evalMpolyTerms_cons,
          ihb (fun u hu => hallB u (List.mem_cons_of_mem tb hu)),
          evalMonomial_expAdd vals (htaLen.trans htbLen.symm)]
        grind
    rw [hrow]; grind

theorem evalMpoly_pow {p : FmpzMpoly} (hp : mpolyExpLenOk p) (vals : List Rat) :
    ∀ k : Nat, evalMpoly (mpolyPow p k) vals = (evalMpoly p vals) ^ k
  | 0 => by simp [mpolyPow, evalMpoly_one]
  | k + 1 => by
    have hlen : ∀ j, mpolyExpLenOk (mpolyPow p j) := by
      intro j
      induction j with
      | zero => exact fun t ht => ((mpolyOne_isCanonical p.nvars).1 t ht).2
      | succ j ihj =>
        have hnv : (mpolyPow p j).nvars = p.nvars := by
          cases j <;> rfl
        exact fun t ht => ((mpolyMul_isCanonical hp ihj hnv.symm).1 t ht).2
    have hnv : (mpolyPow p k).nvars = p.nvars := by cases k <;> rfl
    simp only [mpolyPow]
    rw [evalMpoly_mul hp (hlen k) hnv.symm, evalMpoly_pow hp vals k, Rat.pow_succ, Rat.mul_comm]

theorem evalMpoly_divexact {a b q : FmpzMpoly} (hq : mpolyExpLenOk q) (hb : mpolyExpLenOk b)
    (hnv : q.nvars = b.nvars) (hdiv : mpolyMul q b = a) (vals : List Rat) :
    evalMpoly q vals * evalMpoly b vals = evalMpoly a vals := by
  rw [← hdiv, evalMpoly_mul hq hb hnv]

theorem evalMpoly_composeMonomial {nv' : Nat} (vals : List Rat) :
    ∀ (e : MpolyExp) (gs : List FmpzMpoly),
      (∀ g ∈ gs, g.nvars = nv' ∧ mpolyExpLenOk g) →
      evalMpoly (mpolyComposeMonomial nv' e gs) vals =
        evalMonomial e (gs.map fun g => evalMpoly g vals)
  | [], _, _ => by simp [mpolyComposeMonomial, evalMpoly_one, evalMonomial]
  | _ :: _, [], _ => by simp [mpolyComposeMonomial, evalMpoly_one, evalMonomial]
  | e :: es, g :: gs, hgs => by
    have hg := hgs g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ gs, g'.nvars = nv' ∧ mpolyExpLenOk g' :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
    have hpowLen : (mpolyPow g e).nvars = nv' ∧ mpolyExpLenOk (mpolyPow g e) := by
      cases e with
      | zero => exact ⟨hg.1, fun t ht => ((mpolyOne_isCanonical g.nvars).1 t ht).2⟩
      | succ k =>
        have hlenPow : ∀ j, (mpolyPow g j).nvars = nv' ∧ mpolyExpLenOk (mpolyPow g j) := by
          intro j
          induction j with
          | zero => exact ⟨hg.1, fun t ht => ((mpolyOne_isCanonical g.nvars).1 t ht).2⟩
          | succ j ihj =>
            exact ⟨hg.1, fun t ht =>
              ((mpolyMul_isCanonical hg.2 ihj.2 (hg.1.trans ihj.1.symm)).1 t ht).2⟩
        exact hlenPow (k + 1)
    have hcmLen : ∀ (e' : MpolyExp) (gs' : List FmpzMpoly),
        (∀ g' ∈ gs', g'.nvars = nv' ∧ mpolyExpLenOk g') →
        (mpolyComposeMonomial nv' e' gs').nvars = nv' ∧
        mpolyExpLenOk (mpolyComposeMonomial nv' e' gs') := by
      intro e'
      induction e' with
      | nil => intro _ _; exact ⟨rfl, fun t ht => ((mpolyOne_isCanonical nv').1 t ht).2⟩
      | cons e0 es0 ihe =>
        intro gs' hgs'
        cases gs' with
        | nil => exact ⟨rfl, fun t ht => ((mpolyOne_isCanonical nv').1 t ht).2⟩
        | cons g0 gs0 =>
          have hg0 := hgs' g0 (List.mem_cons_self ..)
          have hpow0 : (mpolyPow g0 e0).nvars = nv' ∧ mpolyExpLenOk (mpolyPow g0 e0) := by
            induction e0 with
            | zero => exact ⟨hg0.1, fun t ht => ((mpolyOne_isCanonical g0.nvars).1 t ht).2⟩
            | succ j ihj =>
              exact ⟨hg0.1, fun t ht =>
                ((mpolyMul_isCanonical hg0.2 ihj.2 (hg0.1.trans ihj.1.symm)).1 t ht).2⟩
          have hr0 := ihe gs0 (fun x hx => hgs' x (List.mem_cons_of_mem g0 hx))
          exact ⟨hpow0.1, fun t ht =>
            ((mpolyMul_isCanonical hpow0.2 hr0.2 (hpow0.1.trans hr0.1.symm)).1 t ht).2⟩
    have hr := hcmLen es gs hrest
    simp only [mpolyComposeMonomial, List.map_cons, evalMonomial]
    rw [evalMpoly_mul hpowLen.2 hr.2 (hpowLen.1.trans hr.1.symm),
      evalMpoly_pow hg.2 vals e, evalMpoly_composeMonomial vals es gs hrest]

theorem evalMpoly_compose {nv' : Nat} (p : FmpzMpoly) (gs : List FmpzMpoly) (vals : List Rat)
    (hgs : ∀ g ∈ gs, g.nvars = nv' ∧ mpolyExpLenOk g) :
    evalMpoly (mpolyCompose nv' p gs) vals =
      evalMpoly p (gs.map fun g => evalMpoly g vals) := by
  unfold mpolyCompose
  suffices h : ∀ (ts : List MpolyTerm) (acc : FmpzMpoly),
      evalMpoly
        (ts.foldl
          (fun a t => mpolyAdd a (mpolyScale t.coeff (mpolyComposeMonomial nv' t.exp gs))) acc)
        vals =
      evalMpoly acc vals + evalMpolyTerms ts (gs.map fun g => evalMpoly g vals) by
    have h0 := h p.terms (mpolyZero nv')
    rw [evalMpoly_zero, Rat.zero_add] at h0
    exact h0
  intro ts
  induction ts with
  | nil => intro acc; simp [evalMpolyTerms_nil, Rat.add_zero]
  | cons t ts ih =>
    intro acc
    simp only [List.foldl_cons, ih, evalMpoly_add, evalMpoly_scale,
      evalMpoly_composeMonomial vals t.exp gs hgs, evalMpolyTerms_cons, Rat.add_assoc]

/-! ## 7. Merge-Sort / Combine, Content, Scalar Divexact, Monomial Shift, & `mpolyQEquiv` -/

theorem mpolyCombine_eq_canon {nv : Nat} {raw out : List MpolyTerm}
    (hout : mpolyIsCanonical ⟨nv, out⟩)
    (hraw : ∀ t ∈ raw, t.exp.length = nv)
    (hcoeff : ∀ e, mpolyTermsCoeffAt out e = mpolyTermsCoeffAt raw e) :
    ⟨nv, out⟩ = mpolyCanon ⟨nv, raw⟩ :=
  mpolyIsCanonical_ext hout (mpolyCanon_isCanonical hraw) rfl
    (fun e => by rw [mpolyCanon_coeffAt]; exact hcoeff e)

theorem mpolyContent_foldl_dvd : ∀ (ts : List MpolyTerm) (init : Nat),
    let g := ts.foldl (fun acc t => Nat.gcd acc t.coeff.natAbs) init
    g ∣ init ∧ ∀ t ∈ ts, g ∣ t.coeff.natAbs
  | [], init => ⟨Nat.dvd_refl init, fun _ h => nomatch h⟩
  | t :: ts, init => by
    simp only [List.foldl_cons]
    have ih := mpolyContent_foldl_dvd ts (Nat.gcd init t.coeff.natAbs)
    refine ⟨Nat.dvd_trans ih.1 (Nat.gcd_dvd_left _ _), fun u hu => ?_⟩
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact Nat.dvd_trans ih.1 (Nat.gcd_dvd_right _ _)
    · exact ih.2 u hu

theorem mpolyContent_dvd {p : FmpzMpoly} {t : MpolyTerm} (ht : t ∈ p.terms) :
    (mpolyContent p : Int) ∣ t.coeff := by
  have hdvd : mpolyContent p ∣ t.coeff.natAbs := (mpolyContent_foldl_dvd p.terms 0).2 t ht
  exact Int.ofNat_dvd_left.mpr hdvd

theorem mpolyContent_pos_of_ne_nil {p : FmpzMpoly} (hp : mpolyIsCanonical p) (hne : p.terms ≠ []) :
    0 < mpolyContent p := by
  cases h : p.terms with
  | nil => exact absurd h hne
  | cons t ts =>
    have hdvd : mpolyContent p ∣ t.coeff.natAbs :=
      (mpolyContent_foldl_dvd p.terms 0).2 t (by rw [h]; exact List.mem_cons_self ..)
    have hnz : t.coeff ≠ 0 := (hp.1 t (by rw [h]; exact List.mem_cons_self ..)).1
    have hpos : 0 < t.coeff.natAbs := Int.natAbs_pos.mpr hnz
    exact Nat.pos_of_dvd_of_pos hdvd hpos

theorem mpolyContent_eq_zero_iff {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    mpolyContent p = 0 ↔ p.terms = [] := by
  constructor
  · intro h0
    exact Classical.byContradiction fun hne => by
      have hpos := mpolyContent_pos_of_ne_nil hp hne
      omega
  · intro h; unfold mpolyContent; rw [h]; rfl

theorem mpolyScalarDiv_isCanonical {p : FmpzMpoly} {c : Int}
    (hp : mpolyIsCanonical p) (hc : c ≠ 0) (hdvd : ∀ t ∈ p.terms, c ∣ t.coeff) :
    mpolyIsCanonical (mpolyScalarDiv p c) := by
  rcases p with ⟨nv, ts⟩
  unfold mpolyScalarDiv
  dsimp only at hp hdvd ⊢
  refine ⟨?_, ?_⟩
  · intro u hu; simp only [List.mem_map] at hu
    rcases hu with ⟨t, ht, rfl⟩
    have h1 := hp.1 t ht
    have ⟨k, hk⟩ := hdvd t ht
    have hq : t.coeff.ediv c = k := by
      rw [hk]; change (c * k) / c = k; exact Int.mul_ediv_cancel_left k hc
    have hknz : k ≠ 0 := by intro hk0; subst hk0; simp at hk; exact h1.1 hk
    exact ⟨hq ▸ hknz, h1.2⟩
  · have hs := hp.2
    clear hp hdvd hc
    induction ts with
    | nil => trivial
    | cons t1 rest ih =>
      cases rest with
      | nil => trivial
      | cons t2 r2 => exact ⟨hs.1, ih hs.2⟩

theorem mpolyScale_scalarDiv_cancel {p : FmpzMpoly} {c : Int}
    (hp : mpolyIsCanonical p) (hc : c ≠ 0) (hdvd : ∀ t ∈ p.terms, c ∣ t.coeff) :
    mpolyScale c (mpolyScalarDiv p c) = p := by
  have hmap : ((mpolyScalarDiv p c).terms.map fun t => MpolyTerm.mk (c * t.coeff) t.exp) =
      p.terms := by
    have hsub : ∀ (ts : List MpolyTerm), (∀ t ∈ ts, c ∣ t.coeff) →
        ((ts.map fun t => MpolyTerm.mk (t.coeff.ediv c) t.exp).map
          fun t => MpolyTerm.mk (c * t.coeff) t.exp) = ts := by
      intro ts
      induction ts with
      | nil => intro _; rfl
      | cons t rest ih =>
        intro hd
        simp only [List.map_cons]
        have ⟨k, hk⟩ := hd t (List.mem_cons_self ..)
        have hq : c * t.coeff.ediv c = t.coeff := by
          rw [hk]; change c * ((c * k) / c) = c * k; rw [Int.mul_ediv_cancel_left k hc]
        have ht : MpolyTerm.mk (c * t.coeff.ediv c) t.exp = t := by
          cases t; simp at hq ⊢; exact hq
        rw [ht]
        exact congrArg (t :: ·) (ih (fun u hu => hd u (List.mem_cons_of_mem t hu)))
    exact hsub p.terms hdvd
  unfold mpolyScale
  rw [hmap]
  exact mpolyCanon_of_isCanonical hp

theorem mpolyShiftCoord_isCanonical {p : FmpzMpoly} {v m : Nat}
    (hp : mpolyIsCanonical p) (hm : ∀ t ∈ p.terms, m ≤ t.exp.getD v 0) :
    mpolyIsCanonical (mpolyShiftCoord p v m) := by
  rcases p with ⟨nv, ts⟩
  unfold mpolyShiftCoord
  dsimp only at hp hm ⊢
  refine ⟨?_, ?_⟩
  · intro u hu; simp only [List.mem_map] at hu
    rcases hu with ⟨t, ht, rfl⟩
    have h1 := hp.1 t ht
    exact ⟨h1.1, by simp [mpolyExpSubCoord, h1.2]⟩
  · have hall : ∀ t ∈ ts, t.exp.length = nv := fun t ht => (hp.1 t ht).2
    have hs := hp.2
    clear hp
    induction ts with
    | nil => trivial
    | cons t1 rest ih =>
      cases rest with
      | nil => trivial
      | cons t2 r2 =>
        refine ⟨?_, ih (fun u hu => hm u (List.mem_cons_of_mem t1 hu))
          (fun u hu => hall u (List.mem_cons_of_mem t1 hu)) hs.2⟩
        dsimp only
        rw [mpolyExpCmp_subCoord
          ((hall t1 (List.mem_cons_self ..)).trans
            (hall t2 (List.mem_cons_of_mem t1 (List.mem_cons_self ..))).symm)
          (hm t1 (List.mem_cons_self ..))
          (hm t2 (List.mem_cons_of_mem t1 (List.mem_cons_self ..)))]
        exact hs.1

theorem mpolyShiftCoord_mul_varPow {p : FmpzMpoly} {v m : Nat}
    (hp : mpolyIsCanonical p) (hv : v < p.nvars) (hm : ∀ t ∈ p.terms, m ≤ t.exp.getD v 0) :
    mpolyMul (mpolyShiftCoord p v m) (mpolyVarPow p.nvars v m) = p := by
  have hvar : mpolyIsCanonical (mpolyVarPow p.nvars v m) := by
    refine ⟨fun t ht => ?_, trivial⟩
    simp only [mpolyVarPow, List.mem_singleton] at ht; subst ht
    exact ⟨show (1 : Int) ≠ 0 by decide, by simp [mpolyVarPow]⟩
  have hsh := mpolyShiftCoord_isCanonical hp hm
  refine mpolyIsCanonical_ext
    (mpolyMul_isCanonical (fun t ht => (hsh.1 t ht).2) (fun t ht => (hvar.1 t ht).2) rfl)
    hp rfl (fun e => ?_)
  rw [mpolyCoeffAt_mul]
  unfold mpolyVarPow mpolyShiftCoord mpolyProdCoeffAt
  dsimp only
  have hflat : ((p.terms.map fun t => MpolyTerm.mk t.coeff (mpolyExpSubCoord t.exp v m)).flatMap
      fun ta => [MpolyTerm.mk 1 ((List.replicate p.nvars 0).set v m)].map fun tb =>
        MpolyTerm.mk (ta.coeff * tb.coeff) (mpolyExpAdd ta.exp tb.exp)) = p.terms := by
    have hall : ∀ t ∈ p.terms, t.exp.length = p.nvars := fun t ht => (hp.1 t ht).2
    rcases p with ⟨nv, ts⟩
    dsimp only at hv hm hall ⊢
    clear hp hsh hvar
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, List.flatMap_cons, List.map_cons, List.map_nil, List.singleton_append]
      dsimp only
      have htl : t.exp.length = nv := hall t (List.mem_cons_self ..)
      have hrec := mpolyExpAdd_subCoord_varPow (e := t.exp) (v := v) (m := m)
        (htl.symm ▸ hv) (hm t (List.mem_cons_self ..))
      rw [htl] at hrec
      rw [Int.mul_one, hrec]
      exact congrArg (t :: ·)
        (ih (fun u hu => hm u (List.mem_cons_of_mem t hu))
          (fun u hu => hall u (List.mem_cons_of_mem t hu)))
  rw [hflat]; rfl

/-! ## 8. Fraction Field `Q(x_0..x_{n-1})` Equivalence & Evaluation Laws -/

theorem mpolyQEquiv_refl (a : FmpzMpolyQ) : mpolyQEquiv a a :=
  ⟨rfl, rfl⟩

theorem mpolyQEquiv_symm {a b : FmpzMpolyQ} (h : mpolyQEquiv a b) : mpolyQEquiv b a :=
  ⟨h.1.symm, h.2.symm⟩

theorem mpolyQEquiv_trans {a b c : FmpzMpolyQ}
    (han : mpolyExpLenOk a.num) (had : mpolyExpLenOk a.den) (hanv : a.num.nvars = a.den.nvars)
    (hbn : mpolyExpLenOk b.num) (hbd : mpolyIsCanonical b.den) (hbnv : b.num.nvars = b.den.nvars)
    (hbdnz : b.den.terms ≠ [])
    (hcn : mpolyExpLenOk c.num) (hcd : mpolyExpLenOk c.den) (hcnv : c.num.nvars = c.den.nvars)
    (h1 : mpolyQEquiv a b) (h2 : mpolyQEquiv b c) : mpolyQEquiv a c := by
  have hab : a.num.nvars = b.num.nvars := h1.1
  have hbc : b.num.nvars = c.num.nvars := h2.1
  have hnv1 : a.num.nvars = c.den.nvars := by omega
  have hnv2 : c.num.nvars = a.den.nvars := by omega
  have hbdl : mpolyExpLenOk b.den := fun t ht => (hbd.1 t ht).2
  refine ⟨hab.trans hbc, ?_⟩
  refine mpolyMul_right_cancel
    (mpolyMul_isCanonical han hcd hnv1)
    (mpolyMul_isCanonical hcn had hnv2)
    hbd (hab.trans hbc) (by simp; omega) hbdnz ?_
  calc
    mpolyMul (mpolyMul a.num c.den) b.den
        = mpolyMul a.num (mpolyMul c.den b.den) :=
          mpolyMul_assoc han hcd hbdl hnv1 (by omega)
    _ = mpolyMul a.num (mpolyMul b.den c.den) := by
          rw [mpolyMul_comm hcd hbdl (by omega)]
    _ = mpolyMul (mpolyMul a.num b.den) c.den :=
          (mpolyMul_assoc han hbdl hcd (by omega) (by omega)).symm
    _ = mpolyMul (mpolyMul b.num a.den) c.den := by rw [h1.2]
    _ = mpolyMul b.num (mpolyMul a.den c.den) :=
          mpolyMul_assoc hbn had hcd (by omega) (by omega)
    _ = mpolyMul b.num (mpolyMul c.den a.den) := by
          rw [mpolyMul_comm had hcd (by omega)]
    _ = mpolyMul (mpolyMul b.num c.den) a.den :=
          (mpolyMul_assoc hbn hcd had (by omega) (by omega)).symm
    _ = mpolyMul (mpolyMul c.num b.den) a.den := by rw [h2.2]
    _ = mpolyMul c.num (mpolyMul b.den a.den) :=
          mpolyMul_assoc hcn hbdl had (by omega) (by omega)
    _ = mpolyMul c.num (mpolyMul a.den b.den) := by
          rw [mpolyMul_comm hbdl had (by omega)]
    _ = mpolyMul (mpolyMul c.num a.den) b.den :=
          (mpolyMul_assoc hcn had hbdl hnv2 (by omega)).symm

theorem mpolyQEquiv_neg_both {num den : FmpzMpoly}
    (hn : mpolyExpLenOk num) (hd : mpolyExpLenOk den) (hnv : num.nvars = den.nvars) :
    mpolyQEquiv ⟨mpolyNeg num, mpolyNeg den⟩ ⟨num, den⟩ := by
  refine ⟨rfl, ?_⟩
  rw [mpolyNeg_mul hn hd hnv, mpolyMul_neg hn hd hnv]

theorem mpolyQEquiv_cancel_factor {num den qn qd g : FmpzMpoly}
    (hqn : mpolyExpLenOk qn) (hqd : mpolyExpLenOk qd) (hg : mpolyExpLenOk g)
    (h1 : qn.nvars = g.nvars) (h2 : qd.nvars = g.nvars)
    (heqN : mpolyMul qn g = num) (heqD : mpolyMul qd g = den) :
    mpolyQEquiv ⟨qn, qd⟩ ⟨num, den⟩ := by
  have hnv : qn.nvars = num.nvars := by rw [← heqN]; rfl
  refine ⟨hnv, ?_⟩
  rw [← heqN, ← heqD]
  calc
    mpolyMul qn (mpolyMul qd g)
        = mpolyMul (mpolyMul qn qd) g := (mpolyMul_assoc hqn hqd hg (h1.trans h2.symm) h2).symm
    _ = mpolyMul (mpolyMul qd qn) g := by rw [mpolyMul_comm hqn hqd (h1.trans h2.symm)]
    _ = mpolyMul qd (mpolyMul qn g) := mpolyMul_assoc hqd hqn hg (h2.trans h1.symm) h1
    _ = mpolyMul (mpolyMul qn g) qd :=
          mpolyMul_comm hqd (fun t ht => ((mpolyMul_isCanonical hqn hg h1).1 t ht).2)
            (h2.trans h1.symm)

theorem mpolyQEquiv_scale_cancel {num den qn qd : FmpzMpoly} {c : Int}
    (hqn : mpolyIsCanonical qn) (hqd : mpolyIsCanonical qd)
    (h1 : qn.nvars = qd.nvars)
    (heqN : mpolyScale c qn = num) (heqD : mpolyScale c qd = den) :
    mpolyQEquiv ⟨qn, qd⟩ ⟨num, den⟩ := by
  have hqnL : mpolyExpLenOk qn := fun t ht => (hqn.1 t ht).2
  have hqdL : mpolyExpLenOk qd := fun t ht => (hqd.1 t ht).2
  have hcn : mpolyMul qn (mpolyConst qn.nvars c) = num := by
    rw [mpolyMul_comm hqnL (fun t ht => ((mpolyConst_isCanonical qn.nvars c).1 t ht).2)
      (mpolyConst_nvars qn.nvars c).symm, ← mpolyScale_eq_mul_const c hqnL, heqN]
  have hcd : mpolyMul qd (mpolyConst qn.nvars c) = den := by
    rw [mpolyMul_comm hqdL (fun t ht => ((mpolyConst_isCanonical qn.nvars c).1 t ht).2)
      (by simp [h1]), h1, ← mpolyScale_eq_mul_const c hqdL, heqD]
  exact mpolyQEquiv_cancel_factor hqnL hqdL
    (fun t ht => ((mpolyConst_isCanonical qn.nvars c).1 t ht).2)
    (mpolyConst_nvars qn.nvars c).symm (by simp [h1]) hcn hcd

theorem mpolyQEquiv_shiftCoord {num den : FmpzMpoly} {v m : Nat}
    (hn : mpolyIsCanonical num) (hd : mpolyIsCanonical den)
    (hnv : num.nvars = den.nvars) (hv : v < num.nvars)
    (hmn : ∀ t ∈ num.terms, m ≤ t.exp.getD v 0) (hmd : ∀ t ∈ den.terms, m ≤ t.exp.getD v 0) :
    mpolyQEquiv ⟨mpolyShiftCoord num v m, mpolyShiftCoord den v m⟩ ⟨num, den⟩ := by
  have hsn := mpolyShiftCoord_isCanonical hn hmn
  have hsd := mpolyShiftCoord_isCanonical hd hmd
  have hvp : mpolyExpLenOk (mpolyVarPow num.nvars v m) := fun t ht => by
    simp only [mpolyVarPow, List.mem_singleton] at ht; subst ht; simp
  exact mpolyQEquiv_cancel_factor (fun t ht => (hsn.1 t ht).2) (fun t ht => (hsd.1 t ht).2) hvp
    rfl hnv.symm
    (mpolyShiftCoord_mul_varPow hn hv hmn)
    (by rw [hnv]; exact mpolyShiftCoord_mul_varPow hd (hnv ▸ hv) hmd)

theorem evalMpolyQ_eq_of_equiv {a b : FmpzMpolyQ} (vals : List Rat)
    (han : mpolyExpLenOk a.num) (had : mpolyExpLenOk a.den) (hanv : a.num.nvars = a.den.nvars)
    (hbn : mpolyExpLenOk b.num) (hbd : mpolyExpLenOk b.den) (hbnv : b.num.nvars = b.den.nvars)
    (heq : mpolyQEquiv a b)
    (hda : evalMpoly a.den vals ≠ 0) (hdb : evalMpoly b.den vals ≠ 0) :
    evalMpolyQ a vals = evalMpolyQ b vals := by
  unfold evalMpolyQ
  have hmul : evalMpoly (mpolyMul a.num b.den) vals = evalMpoly (mpolyMul b.num a.den) vals :=
    congrArg (fun p => evalMpoly p vals) heq.2
  rw [evalMpoly_mul han hbd (heq.1.trans hbnv),
    evalMpoly_mul hbn had (heq.1.symm.trans hanv)] at hmul
  have h1 : evalMpoly a.num vals / evalMpoly a.den vals *
      (evalMpoly a.den vals * evalMpoly b.den vals) =
      evalMpoly b.num vals / evalMpoly b.den vals *
      (evalMpoly a.den vals * evalMpoly b.den vals) := by
    have ha' : evalMpoly a.num vals / evalMpoly a.den vals * evalMpoly a.den vals =
        evalMpoly a.num vals := Rat.div_mul_cancel hda
    have hb' : evalMpoly b.num vals / evalMpoly b.den vals * evalMpoly b.den vals =
        evalMpoly b.num vals := Rat.div_mul_cancel hdb
    calc
      evalMpoly a.num vals / evalMpoly a.den vals * (evalMpoly a.den vals * evalMpoly b.den vals)
          = (evalMpoly a.num vals / evalMpoly a.den vals * evalMpoly a.den vals) *
            evalMpoly b.den vals := (Rat.mul_assoc ..).symm
      _ = evalMpoly a.num vals * evalMpoly b.den vals := by rw [ha']
      _ = evalMpoly b.num vals * evalMpoly a.den vals := hmul
      _ = (evalMpoly b.num vals / evalMpoly b.den vals * evalMpoly b.den vals) *
          evalMpoly a.den vals := by rw [hb']
      _ = evalMpoly b.num vals / evalMpoly b.den vals *
          (evalMpoly a.den vals * evalMpoly b.den vals) := by
            rw [Rat.mul_assoc, Rat.mul_comm (evalMpoly b.den vals)]
  have hne : evalMpoly a.den vals * evalMpoly b.den vals ≠ 0 := by
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with h | h
    · exact hda h
    · exact hdb h
  let d := evalMpoly a.den vals * evalMpoly b.den vals
  calc
    evalMpoly a.num vals / evalMpoly a.den vals
        = evalMpoly a.num vals / evalMpoly a.den vals * (d * d⁻¹) := by
          rw [Rat.mul_inv_cancel d hne, Rat.mul_one]
    _ = (evalMpoly a.num vals / evalMpoly a.den vals * d) * d⁻¹ := (Rat.mul_assoc ..).symm
    _ = (evalMpoly b.num vals / evalMpoly b.den vals * d) * d⁻¹ := congrArg (· * d⁻¹) h1
    _ = evalMpoly b.num vals / evalMpoly b.den vals * (d * d⁻¹) := Rat.mul_assoc ..
    _ = evalMpoly b.num vals / evalMpoly b.den vals := by
          rw [Rat.mul_inv_cancel d hne, Rat.mul_one]

#assert_std3 mpolyIsCanonical_ext
#assert_std3 mpolyMul_assoc
#assert_std3 mpolyMul_ne_zero
#assert_std3 mpolySub_cancel_lead_measure
#assert_std3 evalMpoly_mul
#assert_std3 evalMpoly_compose
#assert_std3 mpolyQEquiv_trans
#assert_std3 evalMpolyQ_eq_of_equiv

end

end LeanQbe.T.Examples.Flint.Proofs
