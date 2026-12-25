/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMath
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# Verified Arbitrary-Degree `Flint` ↔ `VKernelAlg` Escalation Bridge
  (`BRep/Proofs/VKernelFlintBridge.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports, `100%`
`#assert_std3`) formal bridge lifting arbitrary-degree FLINT polynomials, GCD, Sylvester
resultants, and Sturm/bisection real-root isolation (`LeanQbe.T.Examples.Flint`) directly into
`BRep.Ref.VKernelAlg` semantics — eliminating `VKernelAlg`'s fixed degree-32 ceiling
(`vkAlgMaxDeg = 32`):
1. **`vkalg_flint_poly_eval_eq`** & **`vkalg_flint_fmpq_poly_root_iff`**: Exact equivalence
   between `vkAlgEvalPoly1Real` and FLINT's `evalZPolyC` / `evalQPolyC` / `evalZPoly` for ANY
   degree `d : Nat` (no `d ≤ 32` bound), plus exact coincidence of `vkAlgPoly1Norm`,
   `vkAlgPoly1Deriv`, and `vkAlgPoly1Content` with `zPolyNormalise`, `zPolyDeriv`, `zPolyContent`.
2. **`vkalg_flint_root_bridge_sound`**: Every certified real root bracket produced by FLINT's
   `RealRootCert` (`qqbar_roots_fmpq_poly_real_cert`) satisfies `VKernelAlg`'s exact
   `vkAlgIsoBracket`, strict root ordering, `vkAlgRealRootsAll`, and `vkAlgRealRootsIn`!
3. **`vkalg_flint_root_isolation_exists_total`** & **`vkalg_flint_root_bridge_total`**:
   Total-correctness mathematical existence of certified isolating brackets for ANY nonzero
   arbitrary-degree polynomial `p : List Int`, coupled directly to `flintQqbarRootsMod_ok`
   (`qqbar_roots_fmpq_poly_real_cert` in `flintQqbarRootsUnit`): on any non-OOM execution with
   `P.length - 1 ≤ cap`, FLINT returns the exact unique complete sorted real root set of `p`!
4. **`vkalg_flint_gcd_common_roots`**, **`vkalg_flint_gcd_to_vkalg_gcd`**, &
   **`vkalg_flint_resultant_common_root_zero`**: Arbitrary-degree FLINT `zPolyIsGcd` and
   `zPolyResultant` bridged directly to `VKernelAlg` common-root and `vkAlgPoly1IsGcdQ` semantics.
5. **`vkalg_flint_deg36_witness`**: Concrete degree-36 (`36 > vkAlgMaxDeg = 32`) non-vacuity
   witness `(x - 1)(x - 2)(x^34 + 1)` certifying `RealRootCert`, `vkAlgIsoBracket`, and
   `vkAlgRealRootsAll`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Exact `Rat` ↔ `VkAlgRat` Embedding & Private Local `CReal` Field -/

@[expose] public section

/-- Embed any exact `Rat` into `VKernelAlg`'s `VkAlgRat` with positive denominator `q.den > 0`. -/
def vkAlgRatOfRat (q : Rat) : VkAlgRat :=
  ⟨q.num, (q.den : Int)⟩

/-- Constructive degree-36 integer polynomial `(x - 1)(x - 2)(x^34 + 1)` (`deg = 36 > 32`)
having exact simple real roots `{1, 2}` and zero non-real roots on `ℝ`. -/
def vkAlgFlintDeg36Poly : FmpzPoly :=
  [2, -3, 1] ++ List.replicate 31 0 ++ [2, -3, 1]

end

private noncomputable def vfbPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vfbPowNC x n

private noncomputable def vfbZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vfbPowNC x n
  | .negSucc n => (vfbPowNC x (n + 1))⁻¹

private theorem vfb_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vfb_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vfb_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vfb_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vfb_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vfb_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vfb_zpow_neg (a : CReal) (n : Int) :
    vfbZPowNC a (-n) = (vfbZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vfb_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vfb_inv_inv (vfbPowNC a (j + 1))).symm

private theorem vfb_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vfb_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vfb_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vfbPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vfbZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vfbPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel; zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vfbPowNC a n)
  zpow_neg := vfb_zpow_neg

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
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vfb_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vfb_zero_lt_one
  mul_lt_mul_of_pos_left := vfb_mul_lt_left
  mul_lt_mul_of_pos_right := vfb_mul_lt_right

private theorem vfb_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  rcases CReal.le_total a⁻¹ (0 : CReal) with h | h
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left h ha.1
    rw [CReal.mul_inv_cancel ha.2.symm, CReal.mul_zero] at h1
    exact (vfb_lt_iff.mp vfb_zero_lt_one).2 h1
  · exact ⟨h, fun h0 => by
      have h1 := CReal.mul_inv_cancel ha.2.symm
      rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩

private theorem vfb_half_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a / (2 : CReal) :=
  by
  rw [CReal.div_eq_mul_inv]
  have h2 : (0 : CReal) < (2 : CReal) := (vfb_ofRat_lt_iff 0 2).mpr (by decide)
  have h := vfb_mul_lt_left (vfb_inv_pos h2) ha; rwa [CReal.mul_zero] at h

private theorem vfb_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl _, h⟩
  · exact ⟨b, hb, h, CReal.le_refl _⟩

private theorem vfb_exists_rat_between {x y : CReal} (hxy : x < y) :
    ∃ q : Rat, x < CReal.ofRat q ∧ CReal.ofRat q < y := by
  have hnotle : ¬ (y ≤ x) := (vfb_lt_iff.mp hxy).2
  have hex : ∃ n : Nat, ¬ (y ≤ x + CReal.ofRat ((4 : Rat) * twoPowInv n)) := by
    apply Classical.byContradiction; intro hall
    apply hnotle
    exact CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n =>
      Classical.byContradiction fun hn => hall ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hex
  have hlt4 : x + CReal.ofRat ((4 : Rat) * twoPowInv n) < y :=
    vfb_lt_iff.mpr ⟨(CReal.le_total _ _).resolve_left hn, fun h => hn h⟩
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  have htp_pos : (0 : Rat) < twoPowInv n := by
    unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))
  have huball : CReal.inBall x ⟨u.approx n, twoPowInv n, Rat.le_of_lt htp_pos⟩ := by
    rw [← hu]
    exact CReal.inBall_of_approx u ⟨u.approx n, twoPowInv n, Rat.le_of_lt htp_pos⟩ fun m => by
      rw [Rat.add_comm]; exact u.regular m n
  let q : Rat := u.approx n + (2 : Rat) * twoPowInv n
  refine ⟨q, ?_, ?_⟩
  · have h1 : x ≤ CReal.ofRat (u.approx n + twoPowInv n) := huball.2
    have h2 : CReal.ofRat (u.approx n + twoPowInv n) < CReal.ofRat q :=
      (vfb_ofRat_lt_iff _ _).mpr (by dsimp [q]; grind)
    grind
  · have h1 : CReal.ofRat (u.approx n - twoPowInv n) ≤ x := huball.1
    have h2 : q = (u.approx n - twoPowInv n) + (3 : Rat) * twoPowInv n := by dsimp [q]; grind
    have h3 : CReal.ofRat q ≤ x + CReal.ofRat ((3 : Rat) * twoPowInv n) := by
      rw [h2, CReal.ofRat_add]; exact CReal.add_le_add_right _ h1
    have h4 : CReal.ofRat ((3 : Rat) * twoPowInv n) < CReal.ofRat ((4 : Rat) * twoPowInv n) :=
      (vfb_ofRat_lt_iff _ _).mpr (by grind)
    grind

public section

theorem vkAlgRatOfRat_valid (q : Rat) : (vkAlgRatOfRat q).Valid :=
  Int.ofNat_lt.mpr q.den_pos

theorem vkAlgRatOfRat_toReal (q : Rat) : vkAlgRatToReal (vkAlgRatOfRat q) = CReal.ofRat q := by
  unfold vkAlgRatToReal vkAlgRatOfRat
  rw [← CReal.ofRat_div]; congr 1
  rw [Rat.intCast_natCast, ← Rat.mkRat_eq_div, Rat.mkRat_self]

/-! ## 1. Arbitrary-Degree Polynomial Evaluation & Operations Equivalence -/

/-- **Arbitrary-Degree Evaluation Equivalence (`vkalg_flint_poly_eval_eq`)**:
For ANY integer polynomial `p : FmpzPoly` (`= List Int`, arbitrary degree `d : Nat`, NO
`d ≤ 32` bound!) and ANY `x : CReal`, FLINT's `evalZPolyC p (x, 0)` equals
`(vkAlgEvalPoly1Real p x, 0)`. -/
theorem vkalg_flint_poly_eval_eq (p : FmpzPoly) (x : CReal) :
    evalZPolyC p (x, 0) = (vkAlgEvalPoly1Real p x, 0) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    unfold evalZPolyC vkAlgEvalPoly1Real
    rw [ih]; unfold CComplex.cMul CComplex.cAdd; dsimp only; grind

/-- Real-component projection of `vkalg_flint_poly_eval_eq`. -/
theorem vkalg_flint_poly_eval_fst_eq (p : FmpzPoly) (x : CReal) :
    vkAlgEvalPoly1Real p x = (evalZPolyC p (x, 0)).1 := by
  rw [vkalg_flint_poly_eval_eq]

/-- Exact rational-point evaluation equivalence between `vkAlgEvalPoly1Real` and FLINT's
`evalZPoly` for arbitrary degree. -/
theorem vkalg_flint_poly_eval_rat_eq (p : FmpzPoly) (q : Rat) :
    vkAlgEvalPoly1Real p (CReal.ofRat q) = CReal.ofRat (evalZPoly p q) := by
  exact congrArg Prod.fst ((vkalg_flint_poly_eval_eq p (CReal.ofRat q)).symm.trans
    (evalZPolyC_ofRat p q))

/-- Exact integer-point evaluation equivalence between `vkAlgEvalPoly1Int` and FLINT's
`evalZPolyInt` for arbitrary degree. -/
theorem vkalg_flint_poly_eval_int_eq (p : FmpzPoly) (z : Int) :
    vkAlgEvalPoly1Int p z = evalZPolyInt p z := by
  induction p with
  | nil => rfl
  | cons c cs ih => unfold vkAlgEvalPoly1Int evalZPolyInt; rw [ih]

/-- Exact root equivalence between `VKernelAlg`'s `vkAlgEvalPoly1Real` and FLINT's `FmpqPoly`
`evalQPolyC (qPolyOfZPoly p den)` for ANY degree `d : Nat` and ANY positive denominator `den > 0`.
  -/
theorem vkalg_flint_fmpq_poly_root_iff {p : FmpzPoly} {den : Nat} (hd : 0 < den) (x : CReal) :
    evalQPolyC (qPolyOfZPoly p den) (x, 0) = (0, 0) ↔ vkAlgEvalPoly1Real p x = (0 : CReal) := by
  rw [evalQPolyC_ofZPoly_iff hd, vkalg_flint_poly_eval_eq]
  exact ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]⟩

/-- Exact normalization equivalence `vkAlgPoly1Norm p = zPolyNormalise p` for ANY degree. -/
theorem vkalg_flint_poly_norm_eq (p : FmpzPoly) :
    vkAlgPoly1Norm p = zPolyNormalise p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    unfold vkAlgPoly1Norm at ih ⊢; unfold zPolyNormalise
    rw [← ih, List.reverse_cons]
    have hdw : ∀ (l : List Int), (l ++ [c]).dropWhile (· == 0) =
        match l.dropWhile (· == 0) with
        | [] => if c = 0 then [] else [c]
        | r => r ++ [c] := by
      intro l; induction l with
      | nil =>
        simp only [List.nil_append, List.dropWhile_nil, List.dropWhile_cons]
        by_cases hc : c = 0
        · subst hc; rfl
        · rw [beq_false_of_ne hc]; simp [hc]
      | cons a as iha =>
        simp only [List.cons_append, List.dropWhile_cons]
        cases h0 : (a == 0) <;> simp [iha]
    rw [hdw cs.reverse]
    cases hrev : cs.reverse.dropWhile (· == 0) with
    | nil =>
      simp only [List.reverse_nil]; by_cases hc : c = 0 <;> simp [hc]
    | cons a as =>
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      cases h : as.reverse ++ [a] with
      | nil => exact absurd h (by simp)
      | cons _ _ => rfl

private theorem vfb_derivAux_eq (idx : Nat) (cs : FmpzPoly) :
    vkAlgPoly1DerivAux idx cs = zPolyDerivAux idx cs := by
  induction cs generalizing idx with
  | nil => rfl
  | cons c rest ih => unfold vkAlgPoly1DerivAux zPolyDerivAux; rw [ih]

/-- Exact formal derivative equivalence `vkAlgPoly1Deriv p = zPolyDeriv p` for ANY degree. -/
theorem vkalg_flint_poly_deriv_eq (p : FmpzPoly) :
    vkAlgPoly1Deriv p = zPolyDeriv p := by
  cases p with
  | nil => rfl
  | cons _ cs =>
    change vkAlgPoly1Norm (vkAlgPoly1DerivAux 1 cs) = zPolyNormalise (zPolyDerivAux 1 cs)
    rw [vfb_derivAux_eq, vkalg_flint_poly_norm_eq]

/-- Exact integer content equivalence `vkAlgPoly1Content p = zPolyContent p` for ANY degree. -/
theorem vkalg_flint_poly_content_eq (p : FmpzPoly) :
    vkAlgPoly1Content p = zPolyContent p := rfl

/-! ## 2. Certified Real-Root Isolation Soundness Bridge (`vkalg_flint_root_bridge_sound`) -/

private theorem vfb_pairwise_of_lt_getElem {rs : List CReal}
    (h : ∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length), i < j → rs[i]'hi < rs[j]'hj) :
    List.Pairwise (· < ·) rs := by
  induction rs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    refine List.Pairwise.cons ?_ (ih fun i j hi hj hij =>
      h (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    exact h 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)

private theorem vfb_pairwise_filter {rs : List CReal} (hp : List.Pairwise (· < ·) rs)
    (pred : CReal → Bool) : List.Pairwise (· < ·) (rs.filter pred) := by
  induction rs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases hp with
    | cons hx hxs =>
      simp only [List.filter_cons]
      split
      · exact List.Pairwise.cons (fun y hy => hx y (List.mem_filter.mp hy).1) (ih hxs)
      · exact ih hxs

/-- **Soundness Bridge from FLINT `RealRootCert` to `VKernelAlg`
(`vkalg_flint_root_bridge_sound`)**:
For ANY arbitrary-degree integer polynomial `p : FmpzPoly` (`den > 0`, `P := qPolyOfZPoly p den`,
NO `deg ≤ 32` bound!), every `(ivals, roots)` certified by FLINT's `RealRootCert P ivals roots`
(the exact postcondition of `qqbar_roots_fmpq_poly_real_cert`) satisfies ALL `VKernelAlg`
real-root semantics simultaneously:
1. There exists a normalized squarefree `Psf : FmpzPoly` (`Psf.length ≤ P.length`) with exact same
   real roots as `p` such that EVERY bracket `(iv.1, iv.2)` satisfies
   `vkAlgIsoBracket Psf (vkAlgRatOfRat iv.1) (vkAlgRatOfRat iv.2) r` AND isolates `r` uniquely as
   a real root of `p` on `[iv.1, iv.2]`.
2. The extracted real root list `rs := roots.map (·.2.1)` is strictly increasing
   (`List.Pairwise (· < ·) rs`), has exact length `roots.length ≤ p.length - 1`, exhausts all real
   roots of `p`, and certifies `vkAlgRealRootsAll p roots.length`.
3. For ANY interval `(a, b]`, filtering `rs` to `(a, b]` certifies `vkAlgRealRootsIn p a b cnt`. -/
theorem vkalg_flint_root_bridge_sound {p : FmpzPoly} {den : Nat} (hd : 0 < den)
    {ivals : List (Rat × Rat)} {roots : List (FmpzPoly × CComplex)}
    (hCert : RealRootCert (qPolyOfZPoly p den) ivals roots) :
    let rs : List CReal := roots.map fun e => e.2.1
    (∃ Psf : FmpzPoly,
      Psf ≠ [] ∧ zPolyIsNormal Psf ∧ Psf.length ≤ (qPolyOfZPoly p den).length ∧
      ZPolySimpleRoots Psf ∧
      (∀ x : CReal, vkAlgEvalPoly1Real Psf x = (0 : CReal) ↔
        vkAlgEvalPoly1Real p x = (0 : CReal)) ∧
      ∀ (i : Nat) (hr : i < roots.length) (hi : i < ivals.length),
        let iv := ivals[i]'hi
        let r := (roots[i]'hr).2.1
        vkAlgIsoBracket Psf (vkAlgRatOfRat iv.1) (vkAlgRatOfRat iv.2) r ∧
        vkAlgEvalPoly1Real p r = (0 : CReal) ∧
        (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
          vkAlgEvalPoly1Real p r2 = (0 : CReal) → r2 = r)) ∧
    List.Pairwise (· < ·) rs ∧
    (∀ r : CReal, r ∈ rs ↔ vkAlgEvalPoly1Real p r = (0 : CReal)) ∧
    vkAlgRealRootsAll p roots.length ∧
    (∀ a b : CReal,
      letI := Classical.propDecidable
      vkAlgRealRootsIn p a b (rs.filter fun r => decide (a < r ∧ r ≤ b)).length) := by
  obtain ⟨Psf, hPsfNe, hPsfNorm, hPsfLen, hPsfSimp, hPsfRoots, hIvEq, hRLen, hEach, hAsc,
    _, hComp⟩ := hCert
  have hPsfReal : ∀ x : CReal,
      vkAlgEvalPoly1Real Psf x = (0 : CReal) ↔ vkAlgEvalPoly1Real p x = (0 : CReal) := by
    intro x
    have h1 := hPsfRoots (x, 0)
    rw [vkalg_flint_poly_eval_eq, vkalg_flint_fmpq_poly_root_iff hd x] at h1
    exact ⟨fun h => h1.mp (by rw [h]), fun h => congrArg Prod.fst (h1.mpr h)⟩
  have hPnormNe : zPolyNormalise p ≠ [] := by
    intro h0
    have hP0 : qPolyOfZPoly p den = [] := by
      unfold qPolyOfZPoly
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) qPolyIsNormal_nil
      intro z
      rw [← evalQPolyC_eq_evalQPolyComplex, evalQPolyComplex_nil]
      have hiff := evalQPolyC_ofZPoly_iff hd z (cs := p)
      rw [evalZPolyC_eq_evalZPolyComplex, ← evalZPolyComplex_normalise, h0] at hiff
      exact hiff.mpr rfl
    have hLen0 : Psf.length = 0 := by rw [hP0] at hPsfLen; exact Nat.eq_zero_of_le_zero hPsfLen
    exact hPsfNe (List.eq_nil_of_length_eq_zero hLen0)
  have hVkNormNe : vkAlgPoly1Norm p ≠ [] := by
    rw [vkalg_flint_poly_norm_eq]; exact hPnormNe
  let rs : List CReal := roots.map fun e => e.2.1
  have hPair : List.Pairwise (· < ·) rs := by
    refine vfb_pairwise_of_lt_getElem fun i j hi hj hij => ?_
    have hiR : i < roots.length := by simpa [rs] using hi
    have hjR : j < roots.length := by simpa [rs] using hj
    have hiI : i < ivals.length := by omega
    have hjI : j < ivals.length := by omega
    have hEi := hEach i hiR hiI
    have hEj := hEach j hjR hjI
    have hGap : CReal.ofRat (ivals[i]'hiI).2 < CReal.ofRat (ivals[j]'hjI).1 :=
      (vfb_ofRat_lt_iff _ _).mpr (hAsc i j hiI hjI hij)
    simp only [rs, List.getElem_map]
    grind
  have hMem : ∀ r : CReal, r ∈ rs ↔ vkAlgEvalPoly1Real p r = (0 : CReal) := by
    intro r; constructor
    · intro hmem
      obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hmem
      have hiR : i < roots.length := by simpa [rs] using hi
      have hEi := hEach i hiR (by omega)
      simp only [rs, List.getElem_map] at hri
      rw [← hri]
      have hz0 : (roots[i]'hiR).2 = ((roots[i]'hiR).2.1, 0) := Prod.ext rfl hEi.2.2.2.1
      rw [← vkalg_flint_fmpq_poly_root_iff hd, ← hz0]; exact hEi.2.2.1
    · intro hr
      obtain ⟨i, hiR, hEq⟩ := hComp r ((vkalg_flint_fmpq_poly_root_iff hd r).mpr hr)
      have hri : rs[i]'(by simpa [rs] using hiR) = r := by
        simp only [rs, List.getElem_map]; exact congrArg Prod.fst hEq
      rw [← hri]; exact List.getElem_mem _
  refine ⟨⟨Psf, hPsfNe, hPsfNorm, hPsfLen, hPsfSimp, hPsfReal, fun i hr hi => ?_⟩,
    hPair, hMem, ?_, ?_⟩
  · have hEi := hEach i hr hi
    let iv := ivals[i]'hi
    let r := (roots[i]'hr).2.1
    have hz0 : (roots[i]'hr).2 = (r, 0) := Prod.ext rfl hEi.2.2.2.1
    have hPr : vkAlgEvalPoly1Real p r = (0 : CReal) := by
      rw [← vkalg_flint_fmpq_poly_root_iff hd, ← hz0]; exact hEi.2.2.1
    have hUniq : ∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
        vkAlgEvalPoly1Real p r2 = (0 : CReal) → r2 = r := fun r2 h1 h2 hr2 =>
      hEi.2.2.2.2.2.2 r2 h1 h2 ((vkalg_flint_fmpq_poly_root_iff hd r2).mpr hr2)
    refine ⟨?_, hPr, hUniq⟩
    unfold vkAlgIsoBracket
    rw [vkAlgRatOfRat_toReal, vkAlgRatOfRat_toReal]
    refine ⟨vkAlgRatOfRat_valid iv.1, vkAlgRatOfRat_valid iv.2,
      hEi.2.2.2.2.1.1, hEi.2.2.2.2.2.1.1, (hPsfReal r).mpr hPr,
      fun r2 h1 h2 hr2 => hUniq r2 h1 h2 ((hPsfReal r2).mp hr2), Or.inr ?_⟩
    rw [vkalg_flint_poly_eval_rat_eq, vkalg_flint_poly_eval_rat_eq, ← CReal.ofRat_mul]
    exact (vfb_ofRat_lt_iff _ 0).mpr hEi.2.1
  · refine ⟨fun h0 => absurd h0 hVkNormNe, fun _ => ⟨rs, hPair, by simp [rs], hMem⟩⟩
  · intro a b
    letI := Classical.propDecidable
    refine ⟨fun h0 => absurd h0 hVkNormNe, fun _ => ?_⟩
    refine ⟨rs.filter fun r => decide (a < r ∧ r ≤ b), vfb_pairwise_filter hPair _, rfl, ?_⟩
    intro r
    simp only [List.mem_filter, decide_eq_true_eq, hMem]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩⟩

/-! ## 3. Arbitrary-Degree GCD & Sylvester Resultant Bridges -/

private theorem vfb_clear_qpoly_den (q : FmpqPoly) :
    ∃ (d : Nat) (z : FmpzPoly), 0 < d ∧
      qPolyNormalise q = qPolyOfZPoly z d := by
  induction q with
  | nil => exact ⟨1, [], Nat.zero_lt_one, rfl⟩
  | cons c cs ih =>
    obtain ⟨d, z, hdPos, hEq⟩ := ih
    let d' : Nat := c.den * d
    have hd'Pos : 0 < d' := Nat.mul_pos c.den_pos hdPos
    let z' : FmpzPoly := (c.num * (d : Int)) :: z.map (fun a => a * (c.den : Int))
    refine ⟨d', z', hd'Pos, ?_⟩
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
    intro w
    have hstep := congrArg (fun p => evalQPolyComplex p w) hEq
    rw [evalQPolyComplex_normalise] at hstep
    rw [evalQPolyComplex_normalise, show evalQPolyComplex (c :: cs) w =
      CComplex.cAdd (CComplex.ofRat c) (CComplex.cMul w (evalQPolyComplex cs w)) from rfl,
      hstep]
    change CComplex.cAdd _ (CComplex.cMul w (evalQPolyComplex (qPolyOfZPoly z d) w)) =
      evalQPolyComplex (qPolyOfZPoly z' d') w
    rw [evalQPolyComplex_ofZPoly, evalQPolyComplex_ofZPoly]
    dsimp only [z']
    rw [show evalZPolyComplex ((c.num * (d : Int)) :: z.map fun a => a * (c.den : Int)) w =
      CComplex.cAdd (CComplex.ofRat ((c.num * (d : Int) : Int) : Rat))
        (CComplex.cMul w (evalZPolyComplex (z.map fun a => a * (c.den : Int)) w)) from rfl]
    have hmap : evalZPolyComplex (z.map fun a => a * (c.den : Int)) w =
        CComplex.cMul (CComplex.ofRat ((c.den : Int) : Rat)) (evalZPolyComplex z w) := by
      have hcomm : (z.map fun a => a * (c.den : Int)) = (z.map fun a => (c.den : Int) * a) := by
        congr 1; funext a; exact Int.mul_comm a _
      rw [hcomm]; exact evalZPolyComplex_map_scale (c.den : Int) z w
    rw [hmap]
    change CComplex.cAdd _ _ = CComplex.cMul _ (CComplex.cAdd _ _)
    rw [CComplex.cMul_cAdd]
    have hdNe : ((d : Nat) : Rat) ≠ 0 := fun h0 => Nat.ne_of_gt hdPos (Rat.natCast_inj.mp h0)
    have hcNe : ((c.den : Nat) : Rat) ≠ 0 :=
      fun h0 => Nat.ne_of_gt c.den_pos (Rat.natCast_inj.mp h0)
    have h1d' : ((d' : Int) : Rat) = ((c.den : Nat) : Rat) * ((d : Nat) : Rat) := by
      dsimp only [d']; rw [Rat.intCast_natCast, Rat.natCast_mul]
    have hc_eq : CComplex.cMul (CComplex.ofRat (1 / ((d' : Int) : Rat)))
        (CComplex.ofRat ((c.num * (d : Int) : Int) : Rat)) = CComplex.ofRat c := by
      rw [← CComplex.ofRat_mul]; congr 1
      rw [h1d', Rat.intCast_mul, Rat.intCast_natCast, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
      have hcancel : ((d : Nat) : Rat)⁻¹ * ((c.den : Nat) : Rat)⁻¹ *
          ((c.num : Rat) * ((d : Nat) : Rat)) = (c.num : Rat) / ((c.den : Nat) : Rat) := by
        rw [Rat.div_def]
        calc ((d : Nat) : Rat)⁻¹ * ((c.den : Nat) : Rat)⁻¹ * ((c.num : Rat) * ((d : Nat) : Rat))
            = (((d : Nat) : Rat)⁻¹ * ((d : Nat) : Rat)) *
                ((c.num : Rat) * ((c.den : Nat) : Rat)⁻¹) := by grind
          _ = 1 * ((c.num : Rat) * ((c.den : Nat) : Rat)⁻¹) := by rw [Rat.inv_mul_cancel _ hdNe]
          _ = (c.num : Rat) * ((c.den : Nat) : Rat)⁻¹ := Rat.one_mul _
      rw [hcancel, ← Rat.mkRat_eq_div, Rat.mkRat_self]
    have htail : CComplex.cMul (CComplex.ofRat (1 / ((d' : Int) : Rat)))
        (CComplex.cMul w (CComplex.cMul (CComplex.ofRat ((c.den : Int) : Rat))
          (evalZPolyComplex z w))) =
        CComplex.cMul w (CComplex.cMul (CComplex.ofRat (1 / ((d : Int) : Rat)))
          (evalZPolyComplex z w)) := by
      have hscale : (1 / ((d' : Int) : Rat)) * ((c.den : Int) : Rat) = 1 / ((d : Int) : Rat) := by
        rw [h1d', Rat.intCast_natCast, Rat.intCast_natCast, Rat.div_def, Rat.div_def,
          Rat.one_mul, Rat.one_mul, Rat.inv_mul_rev, Rat.mul_assoc, Rat.inv_mul_cancel _ hcNe,
          Rat.mul_one]
      calc CComplex.cMul (CComplex.ofRat (1 / ((d' : Int) : Rat)))
            (CComplex.cMul w (CComplex.cMul (CComplex.ofRat ((c.den : Int) : Rat))
              (evalZPolyComplex z w)))
          = CComplex.cMul w (CComplex.cMul
              (CComplex.cMul (CComplex.ofRat (1 / ((d' : Int) : Rat)))
                (CComplex.ofRat ((c.den : Int) : Rat)))
              (evalZPolyComplex z w)) := by
                ext <;> simp only [CComplex.cMul] <;> grind
        _ = CComplex.cMul w (CComplex.cMul (CComplex.ofRat (1 / ((d : Int) : Rat)))
              (evalZPolyComplex z w)) := by rw [← CComplex.ofRat_mul, hscale]
    change CComplex.cAdd _ _ = CComplex.cAdd _ _
    rw [hc_eq, htail]; rfl

private theorem vfb_zPolyToQ_eq_ofZPoly1 (p : FmpzPoly) :
    qPolyNormalise (zPolyToQ p) = qPolyOfZPoly p 1 := by
  unfold zPolyToQ qPolyOfZPoly; congr 1
  apply List.map_congr_left; intro c _
  have h1 : ((1 : Nat) : Rat) = 1 := rfl
  rw [h1, Rat.div_def, show (1 : Rat)⁻¹ = 1 from by
    have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h, Rat.mul_one]

private theorem vfb_cc_zero_add (z : CComplex) : CComplex.cAdd (0, 0) z = z := by
  ext <;> simp only [CComplex.cAdd] <;> grind

private theorem vfb_cc_add_zero (z : CComplex) : CComplex.cAdd z (0, 0) = z := by
  ext <;> simp only [CComplex.cAdd] <;> grind

private theorem vfb_cc_mul_zero (z : CComplex) : CComplex.cMul z (0, 0) = (0, 0) := by
  ext <;> simp only [CComplex.cMul] <;> grind

private theorem vfb_cc_zero_mul (z : CComplex) : CComplex.cMul (0, 0) z = (0, 0) := by
  ext <;> simp only [CComplex.cMul] <;> grind

private theorem vfb_cc_mul_one (z : CComplex) : CComplex.cMul z (1, 0) = z := by
  ext <;> simp only [CComplex.cMul] <;> grind

private theorem vfb_cc_one_mul (z : CComplex) : CComplex.cMul (1, 0) z = z := by
  ext <;> simp only [CComplex.cMul] <;> grind

private theorem vfb_cSub_eq_zero_iff {a b : CComplex} : CComplex.cSub a b = (0, 0) ↔ a = b := by
  constructor
  · intro h; ext
    · exact CReal.sub_eq_zero_iff.mp (congrArg Prod.fst h)
    · exact CReal.sub_eq_zero_iff.mp (congrArg Prod.snd h)
  · intro h; subst h; ext <;> exact CReal.sub_self _

private theorem vfb_evalZPoly_const (c : Int) (z : CComplex) :
    evalZPolyComplex [c] z = CComplex.ofRat (c : Rat) := by
  change CComplex.cAdd (CComplex.ofRat (c : Rat)) (CComplex.cMul z (0, 0)) = _
  rw [vfb_cc_mul_zero, vfb_cc_add_zero]

private theorem vfb_zPolyToQ_isNormal {p : FmpzPoly} (hn : zPolyIsNormal p) :
    qPolyIsNormal (zPolyToQ p) := by
  unfold qPolyIsNormal; rw [zPolyToQ_normalise, ← hn]

private theorem vfb_evalZPoly_scale_eq (c : Int) (p : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (vkAlgPoly1Scale c p) z =
      CComplex.cMul (CComplex.ofRat (c : Rat)) (evalZPolyComplex p z) :=
  evalZPolyComplex_map_scale c p z

private theorem vfb_evalZPoly_add_eq (a b : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (vkAlgPoly1Add a b) z =
      CComplex.cAdd (evalZPolyComplex a z) (evalZPolyComplex b z) := by
  have h : vkAlgPoly1Add a b = zPolyAddRaw a b := by
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys => unfold vkAlgPoly1Add zPolyAddRaw; rw [ih ys]
  rw [h]; exact evalZPolyComplex_addRaw a b z

private theorem vfb_evalZPoly_mul_eq (a b : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (vkAlgPoly1Mul a b) z =
      CComplex.cMul (evalZPolyComplex a z) (evalZPolyComplex b z) := by
  induction a with
  | nil => exact (CComplex.zero_cMul _).symm
  | cons c cs ih =>
    unfold vkAlgPoly1Mul
    rw [vfb_evalZPoly_add_eq, vfb_evalZPoly_scale_eq,
      show evalZPolyComplex (0 :: vkAlgPoly1Mul cs b) z =
        CComplex.cAdd (CComplex.ofRat ((0 : Int) : Rat))
          (CComplex.cMul z (evalZPolyComplex (vkAlgPoly1Mul cs b) z)) from rfl,
      show evalZPolyComplex (c :: cs) z =
        CComplex.cAdd (CComplex.ofRat (c : Rat)) (CComplex.cMul z (evalZPolyComplex cs z)) from rfl,
      ih, CComplex.cAdd_cMul]
    have h0 : CComplex.ofRat ((0 : Int) : Rat) = (0, 0) := rfl
    rw [h0, vfb_cc_zero_add, CComplex.cMul_assoc]

private theorem vfb_qPoly_scale_mul_z {dg dq : Nat} (hdgPos : 0 < dg) (hdqPos : 0 < dq)
    {u Gz Qz : FmpzPoly} {Gq qu : FmpqPoly}
    (hGqEq : qPolyNormalise Gq = qPolyOfZPoly Gz dg)
    (hquEq : qPolyNormalise qu = qPolyOfZPoly Qz dq)
    (hdiv : qPolyNormalise (zPolyToQ u) = qPolyMul qu Gq) :
    zPolyScale ((dq * dg : Nat) : Int) u = zPolyMul Qz Gz := by
  apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_mul _ _); intro z
  have he := congrArg (fun p => evalQPolyComplex p z) hdiv
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul,
    ← evalQPolyComplex_normalise qu, hquEq, ← evalQPolyComplex_normalise Gq, hGqEq,
    evalQPolyComplex_ofZPoly, evalQPolyComplex_ofZPoly,
    ← evalZPolyComplex_eq_evalQPolyComplex] at he
  rw [evalZPolyComplex_scale, evalZPolyComplex_mul]
  change CComplex.cMul _ _ = CComplex.cMul _ _
  have hdqNe : ((dq : Int) : Rat) ≠ 0 := by
    rw [Rat.intCast_natCast]; exact fun h => Nat.ne_of_gt hdqPos (Rat.natCast_inj.mp h)
  have hdgNe : ((dg : Int) : Rat) ≠ 0 := by
    rw [Rat.intCast_natCast]; exact fun h => Nat.ne_of_gt hdgPos (Rat.natCast_inj.mp h)
  have hmul : CComplex.ofRat (((dq * dg : Nat) : Int) : Rat) =
      CComplex.cMul (CComplex.ofRat ((dq : Int) : Rat)) (CComplex.ofRat ((dg : Int) : Rat)) := by
    rw [← CComplex.ofRat_mul]; congr 1
    rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.intCast_natCast, Rat.intCast_natCast]
  have h1 : CComplex.cMul (CComplex.ofRat ((dq : Int) : Rat))
      (CComplex.ofRat (1 / ((dq : Int) : Rat))) = (1, 0) := by
    rw [← CComplex.ofRat_mul, Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ hdqNe]; rfl
  have h2 : CComplex.cMul (CComplex.ofRat ((dg : Int) : Rat))
      (CComplex.ofRat (1 / ((dg : Int) : Rat))) = (1, 0) := by
    rw [← CComplex.ofRat_mul, Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ hdgNe]; rfl
  rw [hmul, he]
  change CComplex.cMul (CComplex.cMul _ _) (CComplex.cMul (CComplex.cMul _ _) (CComplex.cMul _ _))
    = _
  have hre : CComplex.cMul (CComplex.cMul (CComplex.ofRat ((dq : Int) : Rat))
          (CComplex.ofRat ((dg : Int) : Rat)))
        (CComplex.cMul
          (CComplex.cMul (CComplex.ofRat (1 / ((dq : Int) : Rat))) (evalZPolyComplex Qz z))
          (CComplex.cMul (CComplex.ofRat (1 / ((dg : Int) : Rat))) (evalZPolyComplex Gz z))) =
      CComplex.cMul
        (CComplex.cMul
          (CComplex.cMul (CComplex.ofRat ((dq : Int) : Rat))
            (CComplex.ofRat (1 / ((dq : Int) : Rat))))
          (CComplex.cMul (CComplex.ofRat ((dg : Int) : Rat))
            (CComplex.ofRat (1 / ((dg : Int) : Rat)))))
        (CComplex.cMul (evalZPolyComplex Qz z) (evalZPolyComplex Gz z)) := by
    ext <;> simp only [CComplex.cMul] <;> grind
  rw [hre, h1, h2, vfb_cc_one_mul, vfb_cc_one_mul]

private theorem vfb_prim_divides_self (Gz : FmpzPoly) :
    zPolyDivides (zPolyPrimitivePart Gz) Gz := by
  let sgn : Int := if zPolyLead Gz < 0 then -(zPolyContent Gz : Int) else (zPolyContent Gz : Int)
  refine ⟨zPolyConst sgn, ?_⟩
  apply zPoly_eq_of_normal_evalC (zPolyIsNormal_normalise _) (zPolyIsNormal_mul _ _); intro z
  have h1 := congrArg (fun p => evalZPolyComplex p z) (zPolyScale_content_primitivePart Gz)
  rw [evalZPolyComplex_normalise, evalZPolyComplex_mul]
  rw [evalZPolyComplex_scale, evalZPolyComplex_normalise] at h1
  change evalZPolyComplex Gz z = CComplex.cMul _ _
  rw [← h1]; change CComplex.cMul (CComplex.ofRat (sgn : Rat)) _ = _
  unfold zPolyConst
  by_cases hs0 : sgn = 0
  · simp only [hs0, ↓reduceIte]; exact rfl
  · simp only [hs0, ↓reduceIte, vfb_evalZPoly_const]

private theorem vfb_prim_divides_of_qdiv {dg : Nat} (hdgPos : 0 < dg)
    {Gz u : FmpzPoly} {Gq : FmpqPoly}
    (hGzNe : zPolyNormalise Gz ≠ [])
    (hGqEq : qPolyNormalise Gq = qPolyOfZPoly Gz dg)
    (hdiv : qPolyDivides Gq (zPolyToQ u)) :
    zPolyDivides (zPolyPrimitivePart Gz) u := by
  obtain ⟨qu, hqu⟩ := hdiv
  obtain ⟨dq, Qz, hdqPos, hquEq⟩ := vfb_clear_qpoly_den qu
  have hsc := vfb_qPoly_scale_mul_z hdgPos hdqPos hGqEq hquEq hqu
  obtain ⟨q0, hq0⟩ := vfb_prim_divides_self Gz
  have hGpPrim : zPolyIsPrimitive (zPolyPrimitivePart Gz) := (zPolyPrimitivePart_props hGzNe).1
  refine zPolyDivides_of_scale_divides
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hdqPos hdgPos))) hGpPrim ?_
  rw [hsc]
  exact ⟨zPolyMul Qz q0, by
    rw [← zPolyIsNormal_mul Qz Gz, ← zPolyMul_normalise_right Qz Gz, hq0, zPolyMul_assoc]⟩

private theorem vfb_qPolyOfZPoly_len {dg : Nat} (hdgPos : 0 < dg) (l : FmpzPoly) :
    (qPolyOfZPoly l dg).length = (zPolyNormalise l).length := by
  unfold qPolyOfZPoly
  induction l with
  | nil => rfl
  | cons x xs ihx =>
    unfold qPolyNormalise zPolyNormalise; simp only [List.map_cons]
    cases hq : qPolyNormalise (xs.map fun c : Int => (c : Rat) / (dg : Rat)) with
    | nil =>
      have hzs : zPolyNormalise xs = [] := List.eq_nil_of_length_eq_zero (by rw [← ihx, hq]; rfl)
      rw [hzs]
      have hdiv0 : (x : Rat) / (dg : Rat) = 0 ↔ x = 0 := by
        have hdgNe : (dg : Rat) ≠ 0 := fun h => Nat.ne_of_gt hdgPos (Rat.natCast_inj.mp h)
        constructor
        · intro h0
          have hm := congrArg (· * (dg : Rat)) h0
          rw [Rat.div_mul_cancel hdgNe, Rat.zero_mul] at hm; exact Rat.intCast_inj.mp hm
        · intro h0; subst h0; rw [Rat.intCast_zero, Rat.div_def, Rat.zero_mul]
      by_cases hx : x = 0
      · subst hx
        have h0 : (0 : Rat) / (dg : Rat) = 0 := by rw [Rat.div_def, Rat.zero_mul]
        simp [h0]
      · have hne : (x : Rat) / (dg : Rat) ≠ 0 := fun h => hx (hdiv0.mp h)
        simp [hx, hne]
    | cons y ys =>
      have hzs : zPolyNormalise xs ≠ [] := fun h0 => by rw [h0, hq] at ihx; simp at ihx
      cases hz : zPolyNormalise xs with
      | nil => exact absurd hz hzs
      | cons z0 zs => rw [hz, hq] at ihx; simp at ihx ⊢; exact ihx

/-- **Arbitrary-Degree GCD Bridge (`vkalg_flint_gcd_to_vkalg_gcd`)**:
Any FLINT `fmpz_poly_gcd` output satisfying `zPolyIsGcd g a b` (for ANY degree `d : Nat`!)
satisfies `VKernelAlg`'s `vkAlgPoly1IsGcdQ a b g` (including the exact `ℤ[x]` Bézout identity
`c * g = u * a + v * b` with `c ≠ 0`). -/
theorem vkalg_flint_gcd_to_vkalg_gcd {g a b : FmpzPoly} (hg : zPolyIsGcd g a b) :
    vkAlgPoly1IsGcdQ a b g := by
  obtain ⟨hgn, _, ⟨qa, hqa⟩, ⟨qb, hqb⟩, hmax⟩ := hg
  have hDivOf : ∀ {u q : FmpzPoly}, zPolyNormalise u = zPolyMul q g → vkAlgPoly1DividesQ g u := by
    intro u q hqu
    refine ⟨1, q, by decide, ?_⟩
    unfold vkAlgPoly1Eq; rw [vkalg_flint_poly_norm_eq, vkalg_flint_poly_norm_eq]
    have h1 : vkAlgPoly1Scale 1 u = u := by
      unfold vkAlgPoly1Scale; exact List.map_id'' (fun x => Int.one_mul x) u
    rw [h1, hqu]; unfold zPolyMul
    apply zPoly_eq_of_normal_evalC (zPolyIsNormal_normalise _) (zPolyIsNormal_normalise _); intro z
    rw [evalZPolyComplex_normalise, evalZPolyComplex_normalise, vfb_evalZPoly_mul_eq,
      evalZPolyComplex_mulRaw]
    rfl
  refine ⟨hDivOf hqa, hDivOf hqb, ?_⟩
  by_cases h0 : zPolyNormalise a = [] ∧ zPolyNormalise b = []
  · have hg0 : g = [] := by
      obtain ⟨q, hq⟩ := hmax (List.replicate (g.length + 1) 0 ++ [1])
        ⟨[], by rw [h0.1]; rfl⟩ ⟨[], by rw [h0.2]; rfl⟩
      apply Classical.byContradiction; intro hgne
      have hqne : zPolyNormalise q ≠ [] := fun hqn => by
        rw [← zPolyMul_normalise_left, hqn, zPolyZero_mul, ← hgn] at hq; exact hgne hq
      have hdn : zPolyIsNormal (List.replicate (g.length + 1) 0 ++ [1]) := by
        refine zPolyIsNormal_of_last_ne_zero (Or.inr ?_)
        rw [List.getD_eq_getElem?_getD, List.length_append, List.length_replicate,
          List.length_singleton, Nat.add_sub_cancel,
          List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_refl _),
          List.length_replicate, Nat.sub_self]
        decide
      have hml := zPolyMul_lead_length (zPolyIsNormal_normalise q) hdn hqne (by simp)
      rw [zPolyMul_normalise_left, ← hq, ← hgn] at hml; simp at hml; omega
    subst hg0; exact ⟨1, [], [], by decide, rfl⟩
  · let qaP := zPolyToQ a; let qbP := zPolyToQ b
    let res := qPolyXgcdRef qaP qbP
    have hsp := qPolyXgcdRef_spec qaP qbP
    let Gq := res.1; let Sq := res.2.1; let Tq := res.2.2
    have hGqMonic : qPolyIsMonic Gq := by
      rcases hsp.1.2.1 with ⟨ha0, hb0, _⟩ | hmon
      · exfalso; apply h0
        have hnilOf : ∀ u : FmpzPoly, qPolyNormalise (zPolyToQ u) = [] → zPolyNormalise u = [] := by
          intro u hu; rw [vfb_zPolyToQ_eq_ofZPoly1] at hu
          apply zPoly_eq_of_normal_evalC (zPolyIsNormal_normalise u) (show zPolyIsNormal [] from
            rfl)
          intro z
          have h1 := evalQPolyC_ofZPoly_iff (cs := u) Nat.zero_lt_one z
          rw [hu] at h1
          rw [evalZPolyComplex_normalise, ← evalZPolyC_eq_evalZPolyComplex, h1.mp rfl]; rfl
        exact ⟨hnilOf a ha0, hnilOf b hb0⟩
      · exact hmon
    obtain ⟨dg, Gz, hdgPos, hGqEq⟩ := vfb_clear_qpoly_den Gq
    obtain ⟨ds, Sz, hdsPos, hSqEq⟩ := vfb_clear_qpoly_den Sq
    obtain ⟨dt, Tz, hdtPos, hTqEq⟩ := vfb_clear_qpoly_den Tq
    have hGzNe : zPolyNormalise Gz ≠ [] := by
      intro hnil; apply hGqMonic.2.1
      rw [hGqMonic.1, hGqEq]
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) qPolyIsNormal_nil
      intro z
      change evalQPolyComplex (qPolyOfZPoly Gz dg) z = _
      rw [evalQPolyComplex_ofZPoly, ← evalZPolyComplex_normalise, hnil]; exact CComplex.cMul_zero _
    let Gp := zPolyPrimitivePart Gz
    have hGpPrim : zPolyIsPrimitive Gp := (zPolyPrimitivePart_props hGzNe).1
    obtain ⟨qg, hqg⟩ := hmax Gp
      (vfb_prim_divides_of_qdiv hdgPos hGzNe hGqEq hsp.1.2.2.1)
      (vfb_prim_divides_of_qdiv hdgPos hGzNe hGqEq hsp.1.2.2.2.1)
    have hgnDivQ : qPolyDivides (zPolyToQ g) Gq := by
      have hgDivQ : ∀ u : FmpzPoly, zPolyDivides g u → qPolyDivides (zPolyToQ g) (zPolyToQ u) := by
        intro u ⟨qu, hqu⟩
        refine ⟨zPolyToQ qu, ?_⟩
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
        intro z
        have h1 := congrArg (fun p => evalZPolyComplex p z) hqu
        rw [evalZPolyComplex_normalise, evalZPolyComplex_mul] at h1
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul,
          ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex,
          ← evalZPolyComplex_eq_evalQPolyComplex, h1]; rfl
      exact hsp.1.2.2.2.2 (zPolyToQ g) (hgDivQ a ⟨qa, hqa⟩) (hgDivQ b ⟨qb, hqb⟩)
    have hGne : g ≠ [] := by
      intro hgnil; rw [hgnil] at hgnDivQ
      obtain ⟨q1, hq1⟩ := hgnDivQ
      rw [← hGqMonic.1] at hq1
      apply hGqMonic.2.1; rw [hq1]
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro z; rw [evalQPolyComplex_mul]; exact CComplex.cMul_zero _
    have hqgNe : zPolyNormalise qg ≠ [] := fun hqn => by
      rw [← zPolyMul_normalise_left, hqn, zPolyZero_mul, ← hgn] at hqg; exact hGne hqg
    have hqgLen1 : (zPolyNormalise qg).length = 1 := by
      have hml := zPolyMul_lead_length (zPolyIsNormal_normalise qg) hGpPrim.1 hqgNe hGpPrim.2.1
      rw [zPolyMul_normalise_left, ← hqg, ← hgn] at hml
      have hGpLen : Gp.length = Gq.length := by
        have h1 := zPolyPrimitivePart_length_eq (zPolyIsNormal_normalise Gz) hGzNe
        have heq : zPolyPrimitivePart (zPolyNormalise Gz) = Gp := by
          unfold Gp zPolyPrimitivePart; rw [zPolyNormalise_idemp]
        rw [heq] at h1
        rw [h1, hGqMonic.1, hGqEq, vfb_qPolyOfZPoly_len hdgPos Gz]
      have hleGQ :=
        qPolyDivides_length_le (vfb_zPolyToQ_isNormal hgn) hGqMonic.1 hGqMonic.2.1 hgnDivQ
      have hlenG : (zPolyToQ g).length = g.length := List.length_map _
      rw [hlenG] at hleGQ
      have hposQ : 0 < (zPolyNormalise qg).length := List.length_pos_iff.mpr hqgNe
      omega
    cases hqgc : zPolyNormalise qg with
    | nil => exact absurd hqgc hqgNe
    | cons c0 rest =>
      have hrest : rest = [] := by
        rw [hqgc] at hqgLen1; simp at hqgLen1; exact hqgLen1
      subst hrest
      let sgn : Int :=
        if zPolyLead Gz < 0 then -(zPolyContent Gz : Int) else (zPolyContent Gz : Int)
      have hsgnNe : sgn ≠ 0 := by have := zPolyContent_pos hGzNe; dsimp only [sgn]; split <;> omega
      let cBez : Int := sgn * ((ds * dt : Nat) : Int)
      let uBez : FmpzPoly := vkAlgPoly1Scale (c0 * ((dg * dt : Nat) : Int)) Sz
      let vBez : FmpzPoly := vkAlgPoly1Scale (c0 * ((dg * ds : Nat) : Int)) Tz
      refine ⟨cBez, uBez, vBez,
        Int.mul_ne_zero hsgnNe (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hdsPos hdtPos))),
          ?_⟩
      unfold vkAlgPoly1Eq; rw [vkalg_flint_poly_norm_eq, vkalg_flint_poly_norm_eq]
      apply zPolyNormalise_eq_of_eval_complex; intro z
      rw [vfb_evalZPoly_scale_eq, vfb_evalZPoly_add_eq, vfb_evalZPoly_mul_eq, vfb_evalZPoly_mul_eq,
        vfb_evalZPoly_scale_eq, vfb_evalZPoly_scale_eq]
      have hBezC := congrArg (fun p => evalQPolyComplex p z) hsp.2.2.2
      rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
        ← evalQPolyComplex_normalise Sq, hSqEq, ← evalQPolyComplex_normalise Tq, hTqEq,
        ← evalQPolyComplex_normalise Gq, hGqEq,
        evalQPolyComplex_ofZPoly, evalQPolyComplex_ofZPoly, evalQPolyComplex_ofZPoly,
        ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex] at hBezC
      have hgEqC : evalZPolyComplex g z =
          CComplex.cMul (CComplex.ofRat (c0 : Rat)) (evalZPolyComplex Gp z) := by
        have h1 := congrArg (fun p => evalZPolyComplex p z) hqg
        rw [← hgn, ← zPolyMul_normalise_left, hqgc, evalZPolyComplex_mul, vfb_evalZPoly_const] at h1
        exact h1
      have hGpEqC : CComplex.cMul (CComplex.ofRat (sgn : Rat)) (evalZPolyComplex Gp z) =
          evalZPolyComplex Gz z := by
        have h1 := congrArg (fun p => evalZPolyComplex p z) (zPolyScale_content_primitivePart Gz)
        rw [evalZPolyComplex_scale, evalZPolyComplex_normalise] at h1
        exact h1
      have hdsNe : ((ds : Nat) : Rat) ≠ 0 := fun h => Nat.ne_of_gt hdsPos (Rat.natCast_inj.mp h)
      have hdtNe : ((dt : Nat) : Rat) ≠ 0 := fun h => Nat.ne_of_gt hdtPos (Rat.natCast_inj.mp h)
      have hdgNe : ((dg : Nat) : Rat) ≠ 0 := fun h => Nat.ne_of_gt hdgPos (Rat.natCast_inj.mp h)
      have hScale := congrArg (CComplex.cMul
        (CComplex.ofRat ((c0 * ((dg * (ds * dt) : Nat) : Int) : Int) : Rat))) hBezC
      change CComplex.cMul _ (CComplex.cAdd (CComplex.cMul (CComplex.cMul _ _) _)
        (CComplex.cMul (CComplex.cMul _ _) _)) = CComplex.cMul _ (CComplex.cMul _ _) at hScale
      rw [CComplex.cMul_cAdd] at hScale
      have hLhs : CComplex.cMul (CComplex.ofRat (cBez : Rat)) (evalZPolyComplex g z) =
          CComplex.cMul (CComplex.ofRat ((c0 * ((dg * (ds * dt) : Nat) : Int) : Int) : Rat))
            (CComplex.cMul (CComplex.ofRat (1 / ((dg : Int) : Rat))) (evalZPolyComplex Gz z)) := by
        rw [hgEqC, ← CComplex.cMul_assoc, ← CComplex.ofRat_mul, ← CComplex.cMul_assoc,
          ← CComplex.ofRat_mul]
        have hcoef : ((c0 * ((dg * (ds * dt) : Nat) : Int) : Int) : Rat) *
            (1 / ((dg : Int) : Rat)) = (c0 : Rat) * (((ds * dt : Nat) : Int) : Rat) := by
          rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul, Rat.intCast_natCast,
            Rat.intCast_natCast, Rat.div_def, Rat.one_mul]
          calc (c0 : Rat) * (((dg : Nat) : Rat) * ((ds * dt : Nat) : Rat)) * ((dg : Nat) : Rat)⁻¹
              = (c0 : Rat) * ((ds * dt : Nat) : Rat) * (((dg : Nat) : Rat) * ((dg : Nat) : Rat)⁻¹)
                := by grind
            _ = (c0 : Rat) * ((ds * dt : Nat) : Rat) := by
              rw [Rat.mul_inv_cancel _ hdgNe, Rat.mul_one]
        rw [hcoef, ← hGpEqC, ← CComplex.cMul_assoc, ← CComplex.ofRat_mul]
        congr 1; congr 1; dsimp only [cBez]; rw [Rat.intCast_mul]; grind
      have hRhs1 : CComplex.cMul (CComplex.ofRat ((c0 * ((dg * (ds * dt) : Nat) : Int) : Int) :
        Rat))
          (CComplex.cMul
            (CComplex.cMul (CComplex.ofRat (1 / ((ds : Int) : Rat))) (evalZPolyComplex Sz z))
            (evalZPolyComplex a z)) =
          CComplex.cMul (CComplex.cMul (CComplex.ofRat ((c0 * ((dg * dt : Nat) : Int) : Int) : Rat))
            (evalZPolyComplex Sz z)) (evalZPolyComplex a z) := by
        rw [← CComplex.cMul_assoc, ← CComplex.cMul_assoc, ← CComplex.ofRat_mul]; congr 2; congr 1
        rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast,
          Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul,
          Rat.div_def, Rat.one_mul]
        calc (c0 : Rat) * (((dg : Nat) : Rat) * (((ds : Nat) : Rat) * ((dt : Nat) : Rat))) *
              ((ds : Nat) : Rat)⁻¹
            = (c0 : Rat) * (((dg : Nat) : Rat) * ((dt : Nat) : Rat)) *
                (((ds : Nat) : Rat) * ((ds : Nat) : Rat)⁻¹) := by grind
          _ = (c0 : Rat) * (((dg : Nat) : Rat) * ((dt : Nat) : Rat)) := by
                rw [Rat.mul_inv_cancel _ hdsNe, Rat.mul_one]
      have hRhs2 : CComplex.cMul (CComplex.ofRat ((c0 * ((dg * (ds * dt) : Nat) : Int) : Int) :
        Rat))
          (CComplex.cMul
            (CComplex.cMul (CComplex.ofRat (1 / ((dt : Int) : Rat))) (evalZPolyComplex Tz z))
            (evalZPolyComplex b z)) =
          CComplex.cMul (CComplex.cMul (CComplex.ofRat ((c0 * ((dg * ds : Nat) : Int) : Int) : Rat))
            (evalZPolyComplex Tz z)) (evalZPolyComplex b z) := by
        rw [← CComplex.cMul_assoc, ← CComplex.cMul_assoc, ← CComplex.ofRat_mul]; congr 2; congr 1
        rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast,
          Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul,
          Rat.div_def, Rat.one_mul]
        calc (c0 : Rat) * (((dg : Nat) : Rat) * (((ds : Nat) : Rat) * ((dt : Nat) : Rat))) *
              ((dt : Nat) : Rat)⁻¹
            = (c0 : Rat) * (((dg : Nat) : Rat) * ((ds : Nat) : Rat)) *
                (((dt : Nat) : Rat) * ((dt : Nat) : Rat)⁻¹) := by grind
          _ = (c0 : Rat) * (((dg : Nat) : Rat) * ((ds : Nat) : Rat)) := by
                rw [Rat.mul_inv_cancel _ hdtNe, Rat.mul_one]
      rw [hLhs, ← hScale, hRhs1, hRhs2]

/-- **Arbitrary-Degree GCD Common-Root Equivalence (`vkalg_flint_gcd_common_roots`)**:
For ANY arbitrary-degree polynomials `a, b : FmpzPoly` with `zPolyIsGcd g a b`,
`g(r) = 0 ↔ a(r) = 0 ∧ b(r) = 0` for every `r : CReal`. -/
theorem vkalg_flint_gcd_common_roots {g a b : FmpzPoly} (hg : zPolyIsGcd g a b) (r : CReal) :
    vkAlgEvalPoly1Real g r = (0 : CReal) ↔
      vkAlgEvalPoly1Real a r = (0 : CReal) ∧ vkAlgEvalPoly1Real b r = (0 : CReal) := by
  obtain ⟨⟨ca, qa, hca, hda⟩, ⟨cb, qb, hcb, hdb⟩, ⟨c, u, v, hc, hbez⟩⟩ :=
    vkalg_flint_gcd_to_vkalg_gcd hg
  have hEvalNorm : ∀ p : FmpzPoly,
      vkAlgEvalPoly1Real (vkAlgPoly1Norm p) r = vkAlgEvalPoly1Real p r := fun p => by
    rw [vkalg_flint_poly_norm_eq, vkalg_flint_poly_eval_fst_eq, vkalg_flint_poly_eval_fst_eq,
      evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_normalise]
  have hScaleR : ∀ (k : Int) (p : FmpzPoly),
      vkAlgEvalPoly1Real (vkAlgPoly1Scale k p) r = CReal.ofRat (k : Rat) * vkAlgEvalPoly1Real p r :=
        by
    intro k p; have h := vfb_evalZPoly_scale_eq k p (r, 0)
    rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex,
      vkalg_flint_poly_eval_eq, vkalg_flint_poly_eval_eq] at h
    have h1 := congrArg Prod.fst h; dsimp only [CComplex.cMul, CComplex.ofRat] at h1; grind
  have hMulR : ∀ p q : FmpzPoly,
      vkAlgEvalPoly1Real (vkAlgPoly1Mul p q) r =
        vkAlgEvalPoly1Real p r * vkAlgEvalPoly1Real q r := by
    intro p q; have h := vfb_evalZPoly_mul_eq p q (r, 0)
    rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex,
      ← evalZPolyC_eq_evalZPolyComplex, vkalg_flint_poly_eval_eq, vkalg_flint_poly_eval_eq,
      vkalg_flint_poly_eval_eq] at h
    have h1 := congrArg Prod.fst h; dsimp only [CComplex.cMul] at h1; grind
  have hAddR : ∀ p q : FmpzPoly,
      vkAlgEvalPoly1Real (vkAlgPoly1Add p q) r =
        vkAlgEvalPoly1Real p r + vkAlgEvalPoly1Real q r := by
    intro p q; have h := vfb_evalZPoly_add_eq p q (r, 0)
    rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex,
      ← evalZPolyC_eq_evalZPolyComplex, vkalg_flint_poly_eval_eq, vkalg_flint_poly_eval_eq,
      vkalg_flint_poly_eval_eq] at h
    exact congrArg Prod.fst h
  have hOfIntNe : ∀ k : Int, k ≠ 0 → CReal.ofRat (k : Rat) ≠ (0 : CReal) := fun k hk h0 =>
    hk (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h0))
  constructor
  · intro hgr; constructor
    · have h1 := congrArg (fun p => vkAlgEvalPoly1Real p r) hda
      rw [hEvalNorm, hEvalNorm, hScaleR, hMulR, hgr, CReal.mul_zero] at h1
      exact (CReal.mul_eq_zero_iff.mp h1).resolve_left (hOfIntNe ca hca)
    · have h1 := congrArg (fun p => vkAlgEvalPoly1Real p r) hdb
      rw [hEvalNorm, hEvalNorm, hScaleR, hMulR, hgr, CReal.mul_zero] at h1
      exact (CReal.mul_eq_zero_iff.mp h1).resolve_left (hOfIntNe cb hcb)
  · rintro ⟨har, hbr⟩
    have h1 := congrArg (fun p => vkAlgEvalPoly1Real p r) hbez
    rw [hEvalNorm, hEvalNorm, hScaleR, hAddR, hMulR, hMulR, har, hbr,
      CReal.mul_zero, CReal.mul_zero, CReal.add_zero] at h1
    exact (CReal.mul_eq_zero_iff.mp h1).resolve_left (hOfIntNe c hc)

private theorem vfb_qMatDetFn_eq_vkAlgDetReal (n : Nat) (M : Nat → Nat → Rat) :
    CReal.ofRat (qMatDetFn n M) = vkAlgDetReal n (fun r c => CReal.ofRat (M r c)) := by
  induction n generalizing M with
  | zero => rfl
  | succ k ih =>
    unfold qMatDetFn vkAlgDetReal
    suffices ∀ m : Nat,
        CReal.ofRat (polyRatSum (fun j =>
          (if j % 2 = 0 then (1 : Rat) else -1) * M 0 j * qMatDetFn k (qMatMinorFn M 0 j)) m) =
        vkAlgDetRealCols k (vkAlgDetReal k) (fun r c => CReal.ofRat (M r c)) m from this (k + 1)
    intro m; induction m with
    | zero => rfl
    | succ j ihj =>
      unfold polyRatSum vkAlgDetRealCols
      rw [CReal.ofRat_add, ihj, CReal.ofRat_mul, CReal.ofRat_mul, ih (qMatMinorFn M 0 j)]
      have hsign : CReal.ofRat (if j % 2 = 0 then (1 : Rat) else -1) =
          (if j % 2 = 0 then (1 : CReal) else (-1 : CReal)) := by
        split
        · rfl
        · exact CReal.ofRat_neg 1
      have hmin : (fun r c => CReal.ofRat (qMatMinorFn M 0 j r c)) =
          (fun r c => CReal.ofRat (M (r + 1) (if c < j then c else c + 1))) := by
        funext r c; unfold qMatMinorFn; simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [hsign, hmin]

/-- **Arbitrary-Degree Sylvester Resultant Bridge (`vkalg_flint_resultant_common_root_zero`)**:
For ANY arbitrary-degree integer polynomials `a, b : FmpzPoly` (`zPolyNormalise a ≠ []`,
`zPolyNormalise b ≠ []`, NO `deg ≤ 32` ceiling — e.g. degree 64–128 torus–torus resultants!),
if `a` and `b` share a common real root `r : CReal`, then FLINT's `zPolyResultant a b = 0`! -/
theorem vkalg_flint_resultant_common_root_zero {a b : FmpzPoly}
    (ha : zPolyNormalise a ≠ []) (hb : zPolyNormalise b ≠ [])
    {r : CReal} (har : vkAlgEvalPoly1Real a r = (0 : CReal))
    (hbr : vkAlgEvalPoly1Real b r = (0 : CReal)) :
    zPolyResultant a b = 0 := by
  let a' := zPolyNormalise a; let b' := zPolyNormalise b
  have har' : vkAlgEvalPoly1Real a' r = (0 : CReal) := by
    rw [vkalg_flint_poly_eval_fst_eq, evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_normalise,
      ← evalZPolyC_eq_evalZPolyComplex, ← vkalg_flint_poly_eval_fst_eq]; exact har
  have hbr' : vkAlgEvalPoly1Real b' r = (0 : CReal) := by
    rw [vkalg_flint_poly_eval_fst_eq, evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_normalise,
      ← evalZPolyC_eq_evalZPolyComplex, ← vkalg_flint_poly_eval_fst_eq]; exact hbr
  have hLenGe2 : ∀ {u : FmpzPoly}, zPolyIsNormal u → u ≠ [] → vkAlgEvalPoly1Real u r = (0 : CReal) →
      2 ≤ u.length := by
    intro u hun hune hur
    cases hu : u with
    | nil => exact absurd hu hune
    | cons c0 cs =>
      cases cs with
      | nil =>
        have hne0 : c0 ≠ 0 := by
          have hl := zPolyIsNormal_last_ne_zero hun hune; rw [hu] at hl; exact hl
        rw [hu] at hur; change CReal.ofRat (c0 : Rat) + r * (0 : CReal) = (0 : CReal) at hur
        rw [CReal.mul_zero, CReal.add_zero] at hur
        exact absurd (Rat.intCast_inj.mp (CReal.ofRat_inj.mp hur)) hne0
      | cons _ _ => simp
  have haLen : 2 ≤ a'.length := hLenGe2 (zPolyIsNormal_normalise a) ha har'
  have hbLen : 2 ≤ b'.length := hLenGe2 (zPolyIsNormal_normalise b) hb hbr'
  let fa : VkAlgPoly2 := a'.map fun c => [c]
  let fb : VkAlgPoly2 := b'.map fun c => [c]
  have hEval2 : ∀ (p : FmpzPoly) (v : CReal),
      vkAlgEvalPoly2Real (p.map fun c => [c]) (0 : CReal) v = vkAlgEvalPoly1Real p v := by
    intro p v; induction p with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, vkAlgEvalPoly2Real, vkAlgEvalPoly1Real, ih]
      rw [CReal.mul_zero, CReal.add_zero]
  have hRes0 : vkAlgResultantReal fa fb (a'.length - 1) (b'.length - 1) (0 : CReal) = (0 : CReal) :=
    vkAlg_resultant_vanishes_on_common_root (by omega)
      (by simp only [fa, List.length_map]; omega) (by simp only [fb, List.length_map]; omega)
      (by rw [hEval2]; exact har') (by rw [hEval2]; exact hbr')
  have hDetEq : CReal.ofRat (qMatDet (sylvesterMat a' b')) =
      vkAlgResultantReal fa fb (a'.length - 1) (b'.length - 1) (0 : CReal) := by
    unfold qMatDet vkAlgResultantReal
    have hRows : (sylvesterMat a' b').rows = (a'.length - 1) + (b'.length - 1) := by
      unfold sylvesterMat FmpqMat.ofFn; dsimp only; rw [zPolyNormalise_idemp, zPolyNormalise_idemp]
    rw [hRows, vfb_qMatDetFn_eq_vkAlgDetReal]
    refine vkAlg_detReal_congr ((a'.length - 1) + (b'.length - 1)) _ _ fun row col hrow hcol => ?_
    have hGet : (sylvesterMat a' b').get row col =
        if row < b'.length - 1 then
          if row ≤ col ∧ col ≤ row + (a'.length - 1) then
            (a'.getD ((a'.length - 1) - (col - row)) 0 : Rat)
          else 0
        else
          let k := row - (b'.length - 1)
          if k ≤ col ∧ col ≤ k + (b'.length - 1) then
            (b'.getD ((b'.length - 1) - (col - k)) 0 : Rat)
          else 0 := by
      unfold sylvesterMat; rw [zPolyNormalise_idemp, zPolyNormalise_idemp]
      exact qMatOfFn_get _ _ _ hrow hcol
    rw [hGet]; unfold vkAlgSylvesterEntry
    have hGetRow : ∀ (p : FmpzPoly) (idx : Nat),
        vkAlgEvalPoly1Real ((p.map fun c => [c]).getD idx []) (0 : CReal) =
          CReal.ofRat (p.getD idx 0 : Rat) := by
      intro p idx; by_cases hi : idx < p.length
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi]
        simp only [List.getElem_map, Option.getD_some, vkAlgEvalPoly1Real, CReal.mul_zero,
          CReal.add_zero]
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl
    by_cases hlt : row < b'.length - 1
    · simp only [hlt, ↓reduceIte]
      by_cases hband : row ≤ col ∧ col ≤ row + (a'.length - 1)
      · simp only [hband]
        have hIdx : row + (a'.length - 1) - col = (a'.length - 1) - (col - row) := by omega
        rw [hIdx]; exact (hGetRow a' ((a'.length - 1) - (col - row))).symm
      · simp only [hband]; rfl
    · simp only [hlt, ↓reduceIte]
      by_cases hband : row - (b'.length - 1) ≤ col ∧ col ≤ row - (b'.length - 1) + (b'.length - 1)
      · simp only [hband]
        have hIdx : row - (b'.length - 1) + (b'.length - 1) - col =
            (b'.length - 1) - (col - (row - (b'.length - 1))) := by omega
        rw [hIdx]; exact (hGetRow b' ((b'.length - 1) - (col - (row - (b'.length - 1))))).symm
      · simp only [hband]; rfl
  have hDet0 : qMatDet (sylvesterMat a' b') = 0 := CReal.ofRat_inj.mp (hDetEq.trans hRes0)
  unfold zPolyResultant; dsimp only
  cases ha' : zPolyNormalise a with
  | nil => exact absurd ha' ha
  | cons a0 as =>
    cases as with
    | nil => change 2 ≤ (zPolyNormalise a).length at haLen; rw [ha'] at haLen; simp at haLen
    | cons a1 as' =>
      cases hb' : zPolyNormalise b with
      | nil => exact absurd hb' hb
      | cons b0 bs =>
        cases bs with
        | nil => change 2 ≤ (zPolyNormalise b).length at hbLen; rw [hb'] at hbLen; simp at hbLen
        | cons b1 bs' =>
          have hEqM : sylvesterMat (a0 :: a1 :: as') (b0 :: b1 :: bs') = sylvesterMat a' b' := by
            dsimp only [a', b']; rw [ha', hb']
          rw [hEqM, hDet0]; rfl

/-- Contrapositive disjointness certification from FLINT's `fmpz_poly_resultant`:
if `zPolyResultant a b ≠ 0` (for ANY arbitrary degree `d : Nat`!), then `a` and `b` share ZERO
common real roots in `CReal`. -/
theorem vkalg_flint_resultant_nonzero_disjoint {a b : FmpzPoly}
    (ha : zPolyNormalise a ≠ []) (hb : zPolyNormalise b ≠ [])
    (hRes : zPolyResultant a b ≠ 0) :
    ∀ r : CReal, ¬ (vkAlgEvalPoly1Real a r = (0 : CReal) ∧ vkAlgEvalPoly1Real b r = (0 : CReal)) :=
  fun _ ⟨h1, h2⟩ => hRes (vkalg_flint_resultant_common_root_zero ha hb h1 h2)

/-! ## 4. Total-Correctness Real-Root Isolation Existence & FLINT Execution Bridge -/

private theorem vfb_insert_sorted {rs : List CReal} (hp : List.Pairwise (· < ·) rs)
    {x : CReal} (hnot : x ∉ rs) :
    ∃ rs' : List CReal, List.Pairwise (· < ·) rs' ∧ rs'.length = rs.length + 1 ∧
      ∀ r, r ∈ rs' ↔ r = x ∨ r ∈ rs := by
  induction rs with
  | nil =>
    exact ⟨[x], List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil,
      rfl, fun r => by simp⟩
  | cons y ys ih =>
    cases hp with
    | cons hy hys =>
      have hne : x ≠ y := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hnotYs : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
      rcases CReal.le_total x y with hxy | hyx
      · have hlt : x < y := ⟨hxy, hne⟩
        refine ⟨x :: y :: ys, List.Pairwise.cons ?_ (List.Pairwise.cons hy hys), rfl,
          fun r => by simp⟩
        intro z hz; rcases List.mem_cons.mp hz with rfl | hzs
        · exact hlt
        · have := hy z hzs; grind
      · have hlt : y < x := ⟨hyx, hne.symm⟩
        obtain ⟨ys', hp', hlen', hmem'⟩ := ih hys hnotYs
        refine ⟨y :: ys', List.Pairwise.cons ?_ hp', by simp [hlen'], fun r => ?_⟩
        · intro z hz; rcases (hmem' z).mp hz with rfl | hzs; exact hlt; exact hy z hzs
        · simp only [List.mem_cons, hmem']
          exact ⟨fun h => h.elim (fun hr => Or.inr (Or.inl hr))
            (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
            fun h => h.elim (fun hr => Or.inr (Or.inl hr))
              (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

private theorem vfb_nodup_map_real {rs : List CReal} (hp : List.Pairwise (· < ·) rs) :
    (rs.map fun r => (r, (0 : CReal))).Nodup := by
  induction rs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    cases hp with
    | cons hx hxs =>
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hxs⟩
      obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hmem
      have hxy : y = x := congrArg Prod.fst hEq
      exact (hx y hy).2 hxy.symm

private theorem vfb_exists_complete_roots {P : FmpzPoly} (hn : zPolyIsNormal P) (hne : P ≠ []) :
    ∃ rs : List CReal,
      List.Pairwise (· < ·) rs ∧ rs.length ≤ P.length - 1 ∧
      ∀ r : CReal, r ∈ rs ↔ vkAlgEvalPoly1Real P r = (0 : CReal) := by
  have hBound : ∀ acc : List CReal, List.Pairwise (· < ·) acc →
      (∀ r ∈ acc, vkAlgEvalPoly1Real P r = (0 : CReal)) → acc.length ≤ P.length - 1 := by
    intro acc hp hsub
    have hcard := evalZPolyC_root_count_le_deg hn hne (vfb_nodup_map_real hp) (fun z hz => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      rw [vkalg_flint_poly_eval_eq, hsub r hr])
    simpa using hcard
  suffices ∀ (k : Nat) (acc : List CReal),
      List.Pairwise (· < ·) acc →
      (∀ r ∈ acc, vkAlgEvalPoly1Real P r = (0 : CReal)) →
      acc.length + k = P.length →
      ∃ rs : List CReal, List.Pairwise (· < ·) rs ∧ rs.length ≤ P.length - 1 ∧
        ∀ r : CReal, r ∈ rs ↔ vkAlgEvalPoly1Real P r = (0 : CReal) from
    this P.length [] List.Pairwise.nil (fun _ h => absurd h List.not_mem_nil) (Nat.zero_add _)
  intro k; induction k with
  | zero =>
    intro acc hp hsub hlen; exfalso
    have hle := hBound acc hp hsub
    have hpos : 0 < P.length := List.length_pos_iff.mpr hne
    omega
  | succ m ih =>
    intro acc hp hsub hlen
    by_cases hAll : ∀ r : CReal, vkAlgEvalPoly1Real P r = (0 : CReal) → r ∈ acc
    · exact ⟨acc, hp, hBound acc hp hsub, fun r => ⟨hsub r, hAll r⟩⟩
    · have hEx : ∃ x : CReal, vkAlgEvalPoly1Real P x = (0 : CReal) ∧ x ∉ acc := by
        apply Classical.byContradiction; intro hno
        exact hAll fun r hr => Classical.byContradiction fun hna => hno ⟨r, hr, hna⟩
      obtain ⟨x, hx0, hxna⟩ := hEx
      obtain ⟨acc', hp', hlen', hmem'⟩ := vfb_insert_sorted hp hxna
      exact ih acc' hp' (fun r hr => (hmem' r).mp hr |>.elim (fun h => h ▸ hx0) (hsub r)) (by omega)

private theorem vfb_sorted_unique {rs1 rs2 : List CReal}
    (hp1 : List.Pairwise (· < ·) rs1) (hp2 : List.Pairwise (· < ·) rs2)
    (heq : ∀ r, r ∈ rs1 ↔ r ∈ rs2) : rs1 = rs2 := by
  induction rs1 generalizing rs2 with
  | nil =>
    cases rs2 with
    | nil => rfl
    | cons y _ => exact absurd ((heq y).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | cons x xs ih =>
    cases rs2 with
    | nil => exact absurd ((heq x).mp (List.mem_cons_self ..)) List.not_mem_nil
    | cons y ys =>
      cases hp1 with
      | cons hx hxs =>
        cases hp2 with
        | cons hy hys =>
          have hxy : x = y := by
            rcases List.mem_cons.mp ((heq x).mp (List.mem_cons_self ..)) with rfl | hxys
            · rfl
            · rcases List.mem_cons.mp ((heq y).mpr (List.mem_cons_self ..)) with rfl | hyxs
              · rfl
              · have := hx y hyxs; have := hy x hxys; grind
          subst hxy; congr 1
          exact ih hxs hys fun r => ⟨
            fun hr => (List.mem_cons.mp ((heq r).mp (List.mem_cons_of_mem x hr))).resolve_left
              (fun h => (hx r hr).2 h.symm),
            fun hr => (List.mem_cons.mp ((heq r).mpr (List.mem_cons_of_mem x hr))).resolve_left
              (fun h => (hy r hr).2 h.symm)⟩

private theorem vfb_zPolyScale_lead {c : Int} {u : FmpzPoly} (hc : c ≠ 0)
    (hun : zPolyIsNormal u) (hune : u ≠ []) :
    zPolyLead (zPolyScale c u) = c * zPolyLead u := by
  have h2 : zPolyScale c u = zPolyMul [c] u := by
    apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_mul _ _); intro z
    rw [evalZPolyComplex_scale, evalZPolyComplex_mul, vfb_evalZPoly_const]
  have hcn : zPolyIsNormal [c] := by
    change [c] = match ([] : FmpzPoly) with | [] => if c = 0 then [] else [c] | cs' => c :: cs'
    simp only [hc, ↓reduceIte]
  have hml := zPolyMul_lead_length hcn hun (List.cons_ne_nil c []) hune
  rw [← h2] at hml
  have hlc : zPolyLead [c] = c := by
    unfold zPolyLead; rw [← hcn]; rfl
  rw [hlc] at hml; exact hml.2

private theorem vfb_exists_sqfree_part {p : FmpzPoly} (hne : zPolyNormalise p ≠ []) :
    ∃ Psf : FmpzPoly,
      Psf ≠ [] ∧ zPolyIsNormal Psf ∧ Psf.length ≤ (qPolyOfZPoly p 1).length ∧
      ZPolySimpleRoots Psf ∧
      (∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC (qPolyOfZPoly p 1) z = (0, 0)) := by
  let p' := zPolyNormalise p
  have hp'n : zPolyIsNormal p' := zPolyIsNormal_normalise p
  let Pp := zPolyPrimitivePart p'
  have hPpPrim : zPolyIsPrimitive Pp :=
    (zPolyPrimitivePart_props (by rw [zPolyNormalise_idemp]; exact hne)).1
  -- Run `qPolyXgcdRef` directly on `(zPolyToQ Pp, zPolyToQ (zPolyDeriv Pp))`!
  let qp := zPolyToQ Pp; let qdp := zPolyToQ (zPolyDeriv Pp)
  have hsp := qPolyXgcdRef_spec qp qdp
  let Gq := (qPolyXgcdRef qp qdp).1
  obtain ⟨radQ, hradQ⟩ := hsp.1.2.2.1
  obtain ⟨dg, Gz, hdgPos, hGqEq⟩ := vfb_clear_qpoly_den Gq
  obtain ⟨dr, Rz, hdrPos, hRqEq⟩ := vfb_clear_qpoly_den radQ
  have hQpNorm : qPolyIsNormal qp := vfb_zPolyToQ_isNormal hPpPrim.1
  have hQpNe : qp ≠ [] := fun h0 => hPpPrim.2.1 (List.map_eq_nil_iff.mp h0)
  have hGqNe : Gq ≠ [] := by
    rcases hsp.1.2.1 with ⟨h0, _, _⟩ | hmon
    · rw [← hQpNorm] at h0; exact absurd h0 hQpNe
    · exact hmon.2.1
  have hGzNe : zPolyNormalise Gz ≠ [] := by
    intro h0; apply hGqNe
    have hgn : Gq = qPolyNormalise Gq := hsp.1.1
    rw [hgn, hGqEq]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) qPolyIsNormal_nil
    intro z
    change evalQPolyComplex (qPolyOfZPoly Gz dg) z = _
    rw [evalQPolyComplex_ofZPoly, ← evalZPolyComplex_normalise, h0]; exact CComplex.cMul_zero _
  have hRadQNe : qPolyNormalise radQ ≠ [] := by
    intro h0; apply hQpNe; rw [hQpNorm, hradQ]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
    intro z; rw [evalQPolyComplex_mul, ← evalQPolyComplex_normalise radQ, h0]
    exact CComplex.zero_cMul _
  have hRzNe : zPolyNormalise Rz ≠ [] := by
    intro h0; apply hRadQNe; rw [hRqEq]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) qPolyIsNormal_nil
    intro z
    change evalQPolyComplex (qPolyOfZPoly Rz dr) z = _
    rw [evalQPolyComplex_ofZPoly, ← evalZPolyComplex_normalise, h0]; exact CComplex.cMul_zero _
  let Psf := zPolyPrimitivePart Rz
  let Gp := zPolyPrimitivePart Gz
  have hPsfPrim : zPolyIsPrimitive Psf := (zPolyPrimitivePart_props hRzNe).1
  have hGpPrim : zPolyIsPrimitive Gp := (zPolyPrimitivePart_props hGzNe).1
  have hProdEq : zPolyMul Psf Gp = Pp := by
    have hMulPrim : zPolyIsPrimitive (zPolyMul Psf Gp) := by
      have hml := zPolyMul_lead_length hPsfPrim.1 hGpPrim.1 hPsfPrim.2.1 hGpPrim.2.1
      refine ⟨zPolyIsNormal_mul _ _, fun h0 => ?_, by rw [zPolyContent_mul, hPsfPrim.2.2.1,
        hGpPrim.2.2.1],
        by rw [hml.2]; exact Int.mul_pos hPsfPrim.2.2.2 hGpPrim.2.2.2⟩
      have := (zPolyMul_eq_zero_iff Psf Gp).mp h0
      rw [← hPsfPrim.1, ← hGpPrim.1] at this; exact this.elim hPsfPrim.2.1 hGpPrim.2.1
    have hProp := vfb_qPoly_scale_mul_z hdgPos hdrPos hGqEq hRqEq hradQ
    let sr : Int := if zPolyLead Rz < 0 then -(zPolyContent Rz : Int) else (zPolyContent Rz : Int)
    let sg : Int := if zPolyLead Gz < 0 then -(zPolyContent Gz : Int) else (zPolyContent Gz : Int)
    have hsrNe : sr ≠ 0 := by have := zPolyContent_pos hRzNe; dsimp only [sr]; split <;> omega
    have hsgNe : sg ≠ 0 := by have := zPolyContent_pos hGzNe; dsimp only [sg]; split <;> omega
    have hEqSc : zPolyScale ((dr * dg : Nat) : Int) Pp = zPolyScale (sr * sg) (zPolyMul Psf Gp) :=
      by
      apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_scale _ _); intro z
      rw [evalZPolyComplex_scale, evalZPolyComplex_scale, evalZPolyComplex_mul]
      have h1 := congrArg (fun q => evalZPolyComplex q z) hProp
      have h3 := congrArg (fun q => evalZPolyComplex q z) (zPolyScale_content_primitivePart Rz)
      have h4 := congrArg (fun q => evalZPolyComplex q z) (zPolyScale_content_primitivePart Gz)
      rw [evalZPolyComplex_scale, evalZPolyComplex_mul] at h1
      rw [evalZPolyComplex_scale, evalZPolyComplex_normalise] at h3 h4
      change CComplex.cMul _ _ = CComplex.cMul _ (CComplex.cMul _ _)
      change CComplex.cMul _ _ = CComplex.cMul _ _ at h1
      change CComplex.cMul _ _ = _ at h3 h4
      rw [h1, ← h3, ← h4, Rat.intCast_mul, CComplex.ofRat_mul]
      ext <;> simp only [CComplex.cMul] <;> grind
    have hContEq := congrArg zPolyContent hEqSc
    rw [zPolyContent_scale, zPolyContent_scale, hPpPrim.2.2.1, hMulPrim.2.2.1,
      Nat.mul_one, Nat.mul_one] at hContEq
    have hLeadEq := congrArg zPolyLead hEqSc
    have hddNe : ((dr * dg : Nat) : Int) ≠ 0 :=
      Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hdrPos hdgPos))
    rw [vfb_zPolyScale_lead hddNe hPpPrim.1 hPpPrim.2.1,
      vfb_zPolyScale_lead (Int.mul_ne_zero hsrNe hsgNe) hMulPrim.1 hMulPrim.2.1] at hLeadEq
    have hCoefEq : ((dr * dg : Nat) : Int) = sr * sg := by
      have hposL : 0 < ((dr * dg : Nat) : Int) * zPolyLead Pp :=
        Int.mul_pos (Int.ofNat_lt.mpr (Nat.mul_pos hdrPos hdgPos)) hPpPrim.2.2.2
      rw [hLeadEq] at hposL
      have hposR : 0 < sr * sg := by
        apply Classical.byContradiction; intro hle
        have hnp : sr * sg * zPolyLead (zPolyMul Psf Gp) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hle) (Int.le_of_lt hMulPrim.2.2.2)
        omega
      omega
    rw [hCoefEq] at hEqSc
    apply zPoly_eq_of_normal_evalC hMulPrim.1 hPpPrim.1; intro z
    have h1 := congrArg (fun q => evalZPolyComplex q z) hEqSc
    rw [evalZPolyComplex_scale, evalZPolyComplex_scale] at h1
    have hNz : CComplex.ofRat ((sr * sg : Int) : Rat) ≠ (0, 0) := fun h0 =>
      Int.mul_ne_zero hsrNe hsgNe (Rat.intCast_inj.mp (CReal.ofRat_inj.mp (congrArg Prod.fst h0)))
    have hdiff : CComplex.cMul (CComplex.ofRat ((sr * sg : Int) : Rat))
        (CComplex.cSub (evalZPolyComplex Pp z) (evalZPolyComplex (zPolyMul Psf Gp) z)) = (0, 0) :=
          by
      have h1' : CComplex.cMul (CComplex.ofRat ((sr * sg : Int) : Rat)) (evalZPolyComplex Pp z) =
          CComplex.cMul (CComplex.ofRat ((sr * sg : Int) : Rat))
            (evalZPolyComplex (zPolyMul Psf Gp) z) := h1
      rw [CComplex.cMul_cSub, h1']; exact vfb_cSub_eq_zero_iff.mpr rfl
    exact (vfb_cSub_eq_zero_iff.mp ((CComplex.cMul_eq_zero_iff.mp hdiff).resolve_left hNz)).symm
  have hGpIsGcd : zPolyIsGcd Gp Pp (zPolyDeriv Pp) := by
    refine ⟨hGpPrim.1, Or.inr hGpPrim.2.2.2, ⟨Psf, by rw [← hPpPrim.1, hProdEq]⟩,
      vfb_prim_divides_of_qdiv hdgPos hGzNe hGqEq hsp.1.2.2.2.1, fun d hdP hdD => ?_⟩
    have hdCont1 : zPolyContent d = 1 := by
      obtain ⟨q1, hq1⟩ := hdP
      have hc := congrArg zPolyContent hq1
      rw [zPolyContent_normalise, hPpPrim.2.2.1, zPolyContent_mul] at hc
      exact Nat.eq_one_of_dvd_one ⟨zPolyContent q1, by rw [Nat.mul_comm]; exact hc⟩
    have hdNe : zPolyNormalise d ≠ [] := fun h0 => by
      have := zPolyContent_normalise d; rw [h0, hdCont1] at this; simp [zPolyContent] at this
    have hdDivQ : qPolyDivides (zPolyToQ d) Gq := by
      have hLift : ∀ u : FmpzPoly, zPolyDivides d u → qPolyDivides (zPolyToQ d) (zPolyToQ u) := by
        intro u ⟨qu, hqu⟩; refine ⟨zPolyToQ qu, ?_⟩
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
        intro z
        have h1 := congrArg (fun q => evalZPolyComplex q z) hqu
        rw [evalZPolyComplex_normalise, evalZPolyComplex_mul] at h1
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul,
          ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex,
          ← evalZPolyComplex_eq_evalQPolyComplex, h1]; rfl
      exact hsp.1.2.2.2.2 (zPolyToQ d) (hLift Pp hdP) (hLift (zPolyDeriv Pp) hdD)
    obtain ⟨qg, hqg⟩ := hdDivQ
    obtain ⟨dqg, Qgz, hdqgPos, hqgEq⟩ := vfb_clear_qpoly_den qg
    have hsc : zPolyScale (dqg : Int) Gz = zPolyMul (zPolyScale (dg : Int) Qgz) d := by
      apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_mul _ _); intro z
      have he := congrArg (fun q => evalQPolyComplex q z) hqg
      have hGqn : qPolyNormalise Gq = qPolyOfZPoly Gz dg := hGqEq
      rw [hGqn, evalQPolyComplex_ofZPoly, evalQPolyComplex_mul,
        ← evalQPolyComplex_normalise qg, hqgEq, evalQPolyComplex_ofZPoly,
        ← evalZPolyComplex_eq_evalQPolyComplex] at he
      rw [evalZPolyComplex_scale, evalZPolyComplex_mul, evalZPolyComplex_scale]
      have hd1 : ((dqg : Nat) : Rat) ≠ 0 := fun h => Nat.ne_of_gt hdqgPos (Rat.natCast_inj.mp h)
      have hd2 : ((dg : Nat) : Rat) ≠ 0 := fun h => Nat.ne_of_gt hdgPos (Rat.natCast_inj.mp h)
      have hscale := congrArg (CComplex.cMul
        (CComplex.ofRat (((dqg * dg : Nat) : Int) : Rat))) he
      change CComplex.cMul _ (CComplex.cMul _ _) =
        CComplex.cMul _ (CComplex.cMul (CComplex.cMul _ _) _) at hscale
      have hL : CComplex.cMul (CComplex.ofRat (((dqg * dg : Nat) : Int) : Rat))
          (CComplex.cMul (CComplex.ofRat (1 / ((dg : Int) : Rat))) (evalZPolyComplex Gz z)) =
          CComplex.cMul (CComplex.ofRat ((dqg : Int) : Rat)) (evalZPolyComplex Gz z) := by
        rw [← CComplex.cMul_assoc, ← CComplex.ofRat_mul]; congr 1; congr 1
        rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.intCast_natCast, Rat.intCast_natCast,
          Rat.div_def, Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ hd2, Rat.mul_one]
      have hR : CComplex.cMul (CComplex.ofRat (((dqg * dg : Nat) : Int) : Rat))
          (CComplex.cMul
            (CComplex.cMul (CComplex.ofRat (1 / ((dqg : Int) : Rat))) (evalZPolyComplex Qgz z))
            (evalZPolyComplex d z)) =
          CComplex.cMul (CComplex.cMul (CComplex.ofRat ((dg : Int) : Rat)) (evalZPolyComplex Qgz z))
            (evalZPolyComplex d z) := by
        rw [← CComplex.cMul_assoc, ← CComplex.cMul_assoc, ← CComplex.ofRat_mul]; congr 2; congr 1
        rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.intCast_natCast, Rat.intCast_natCast,
          Rat.div_def, Rat.one_mul]
        calc ((dqg : Nat) : Rat) * ((dg : Nat) : Rat) * ((dqg : Nat) : Rat)⁻¹
            = ((dg : Nat) : Rat) * (((dqg : Nat) : Rat) * ((dqg : Nat) : Rat)⁻¹) := by grind
          _ = ((dg : Nat) : Rat) := by rw [Rat.mul_inv_cancel _ hd1, Rat.mul_one]
      change CComplex.cMul _ _ = CComplex.cMul (CComplex.cMul _ _) _
      rw [← hL, hscale, hR]
    have hdPrim : zPolyIsPrimitive (zPolyPrimitivePart d) := (zPolyPrimitivePart_props hdNe).1
    have hdDivGp : zPolyDivides (zPolyPrimitivePart d) Gp := by
      refine zPolyDivides_primitivePart hdPrim hGzNe (zPolyDivides_of_scale_divides
        (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hdqgPos)) hdPrim ?_)
      rw [hsc]
      let sd : Int := if zPolyLead d < 0 then -(zPolyContent d : Int) else (zPolyContent d : Int)
      refine ⟨zPolyScale sd (zPolyScale (dg : Int) Qgz), ?_⟩
      apply zPoly_eq_of_normal_evalC (zPolyIsNormal_normalise _) (zPolyIsNormal_mul _ _); intro z
      rw [evalZPolyComplex_normalise, evalZPolyComplex_mul, evalZPolyComplex_mul,
        evalZPolyComplex_scale, evalZPolyComplex_scale, evalZPolyComplex_scale]
      have h2 := congrArg (fun q => evalZPolyComplex q z) (zPolyScale_content_primitivePart d)
      rw [evalZPolyComplex_scale, evalZPolyComplex_normalise] at h2
      change CComplex.cMul (CComplex.cMul _ _) _ =
        CComplex.cMul (CComplex.cMul _ (CComplex.cMul _ _)) _
      change CComplex.cMul _ _ = _ at h2
      rw [← h2]; ext <;> simp only [CComplex.cMul] <;> grind
    obtain ⟨q3, hq3⟩ := hdDivGp
    let sd : Int := if zPolyLead d < 0 then -(1 : Int) else 1
    refine ⟨zPolyScale sd q3, ?_⟩
    apply zPoly_eq_of_normal_evalC (zPolyIsNormal_normalise _) (zPolyIsNormal_mul _ _); intro z
    rw [evalZPolyComplex_normalise, evalZPolyComplex_mul, evalZPolyComplex_scale]
    have h3 := congrArg (fun q => evalZPolyComplex q z) hq3
    rw [evalZPolyComplex_normalise, evalZPolyComplex_mul] at h3
    have h1 := congrArg (fun q => evalZPolyComplex q z) (zPolyScale_content_primitivePart d)
    rw [evalZPolyComplex_scale, evalZPolyComplex_normalise, hdCont1] at h1
    have hdp : evalZPolyComplex (zPolyPrimitivePart d) z =
        CComplex.cMul (CComplex.ofRat (sd : Rat)) (evalZPolyComplex d z) := by
      have h4 := congrArg (CComplex.cMul (CComplex.ofRat (sd : Rat))) h1
      change CComplex.cMul _ (CComplex.cMul _ _) = _ at h4
      rw [← CComplex.cMul_assoc, ← CComplex.ofRat_mul, ← Rat.intCast_mul] at h4
      have hsdEq : sd * (if zPolyLead d < 0 then -((1 : Nat) : Int) else ((1 : Nat) : Int)) = 1 :=
        by
        dsimp only [sd]; split <;> decide
      rw [hsdEq] at h4
      change CComplex.cMul (1, 0) _ = _ at h4
      rw [vfb_cc_one_mul] at h4; exact h4
    change evalZPolyComplex Gp z = CComplex.cMul (CComplex.cMul _ _) _
    rw [h3]; change CComplex.cMul _ _ = _; rw [hdp]; ext <;> simp only [CComplex.cMul] <;> grind
  have hSimp : ZPolySimpleRoots Psf :=
    zPoly_sqfree_simple_roots hPpPrim.1 hPpPrim.2.1 hGpIsGcd hPsfPrim.1 hProdEq
  have hLen : Psf.length ≤ (qPolyOfZPoly p 1).length := by
    have hml := zPolyMul_lead_length hPsfPrim.1 hGpPrim.1 hPsfPrim.2.1 hGpPrim.2.1
    rw [hProdEq] at hml
    have hPpLen : Pp.length = p'.length := zPolyPrimitivePart_length_eq hp'n hne
    have hQpLen : (qPolyOfZPoly p 1).length = p'.length := by
      rw [← vfb_zPolyToQ_eq_ofZPoly1, zPolyToQ_normalise]; exact List.length_map _
    have hGpPos : 0 < Gp.length := List.length_pos_iff.mpr hGpPrim.2.1
    omega
  have hSameRoots : ∀ z : CComplex,
      evalZPolyC Psf z = (0, 0) ↔ evalQPolyC (qPolyOfZPoly p 1) z = (0, 0) := by
    intro z
    rw [evalQPolyC_ofZPoly_one, evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex,
      ← evalZPolyComplex_normalise p]
    change evalZPolyComplex Psf z = (0, 0) ↔ evalZPolyComplex p' z = (0, 0)
    rw [← zPolyPrimitivePart_root_iff (P := p') z]
    exact zPoly_sqfree_rad_root_iff hPpPrim.1 hPpPrim.2.1 hGpIsGcd hProdEq z
  exact ⟨Psf, hPsfPrim.2.1, hPsfPrim.1, hLen, hSimp, hSameRoots⟩

private theorem vfb_deriv_cons (c : Int) (cs : FmpzPoly) (x : CReal) :
    vkAlgEvalPoly1Real (zPolyDeriv (c :: cs)) x =
      vkAlgEvalPoly1Real cs x + x * vkAlgEvalPoly1Real (zPolyDeriv cs) x := by
  have h1 : ∀ (idx : Nat) (l : FmpzPoly),
      vkAlgEvalPoly1Real (zPolyDerivAux (idx + 1) l) x =
        vkAlgEvalPoly1Real l x + vkAlgEvalPoly1Real (zPolyDerivAux idx l) x := by
    intro idx l; induction l generalizing idx with
    | nil => unfold zPolyDerivAux vkAlgEvalPoly1Real; grind
    | cons a as iha =>
      unfold zPolyDerivAux vkAlgEvalPoly1Real
      rw [iha (idx + 1)]
      have hcast : CReal.ofRat ((((idx + 1 : Nat) : Int) * a : Int) : Rat) =
          CReal.ofRat (a : Rat) + CReal.ofRat (((idx : Int) * a : Int) : Rat) := by
        rw [← CReal.ofRat_add]; congr 1
        rw [Rat.intCast_mul, Rat.intCast_mul, Int.natCast_add, Rat.intCast_add,
          Rat.intCast_natCast, Rat.intCast_natCast]
        grind
      rw [hcast]; grind
  have hnorm : vkAlgEvalPoly1Real (zPolyDeriv (c :: cs)) x =
      vkAlgEvalPoly1Real (zPolyDerivAux 1 cs) x := by
    change vkAlgEvalPoly1Real (zPolyNormalise (zPolyDerivAux 1 cs)) x = _
    rw [vkalg_flint_poly_eval_fst_eq, evalZPolyC_eq_evalZPolyComplex,
      evalZPolyComplex_normalise, ← evalZPolyC_eq_evalZPolyComplex, ← vkalg_flint_poly_eval_fst_eq]
  have h0 : vkAlgEvalPoly1Real (zPolyDerivAux 0 cs) x =
      x * vkAlgEvalPoly1Real (zPolyDeriv cs) x := by
    cases cs with
    | nil => unfold zPolyDerivAux zPolyDeriv vkAlgEvalPoly1Real; grind
    | cons b bs =>
      change CReal.ofRat ((((0 : Nat) : Int) * b : Int) : Rat) +
          x * vkAlgEvalPoly1Real (zPolyDerivAux 1 bs) x =
        x * vkAlgEvalPoly1Real (zPolyNormalise (zPolyDerivAux 1 bs)) x
      have h0b : ((0 : Nat) : Int) * b = 0 := Int.zero_mul b
      rw [h0b, show CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) from rfl, CReal.zero_add]
      congr 1
      rw [vkalg_flint_poly_eval_fst_eq, vkalg_flint_poly_eval_fst_eq,
        evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_normalise]
  rw [hnorm, h1 0 cs, h0]

private theorem vfb_abs_bounds (u : CReal) : -cRealAbs u ≤ u ∧ u ≤ cRealAbs u := by
  unfold cRealAbs; split <;> grind

private theorem vfb_abs_pos {u : CReal} (hu : u ≠ 0) : (0 : CReal) < cRealAbs u := by
  unfold cRealAbs; split <;> grind

private theorem vfb_taylor_quad (p : FmpzPoly) (x : CReal) :
    ∃ M : CReal, (0 : CReal) < M ∧ ∀ t : CReal,
      -(1 : CReal) ≤ t - x → t - x ≤ (1 : CReal) →
      -(M * ((t - x) * (t - x))) ≤
        vkAlgEvalPoly1Real p t - vkAlgEvalPoly1Real p x -
          (t - x) * vkAlgEvalPoly1Real (zPolyDeriv p) x ∧
      vkAlgEvalPoly1Real p t - vkAlgEvalPoly1Real p x -
        (t - x) * vkAlgEvalPoly1Real (zPolyDeriv p) x ≤
        M * ((t - x) * (t - x)) := by
  induction p with
  | nil =>
    refine ⟨(1 : CReal), vfb_zero_lt_one, fun t _ _ => ?_⟩
    have hsq := CReal.sq_nonneg (t - x)
    unfold zPolyDeriv vkAlgEvalPoly1Real; grind
  | cons c cs ih =>
    obtain ⟨M1, hM1Pos, hM1⟩ := ih
    let dCs := vkAlgEvalPoly1Real (zPolyDeriv cs) x
    let M : CReal := cRealAbs dCs + (cRealAbs x + (1 : CReal)) * M1 + (1 : CReal)
    have hMPos : (0 : CReal) < M := by
      have h1 := cRealAbs_nonneg dCs; have h2 := cRealAbs_nonneg x
      have h3 := CReal.mul_nonneg (by grind : (0 : CReal) ≤ cRealAbs x + (1 : CReal)) hM1Pos.1
      grind
    refine ⟨M, hMPos, fun t ht1 ht2 => ?_⟩
    let h := t - x
    let remCs := vkAlgEvalPoly1Real cs t - vkAlgEvalPoly1Real cs x - h * dCs
    have hRemEq : vkAlgEvalPoly1Real (c :: cs) t - vkAlgEvalPoly1Real (c :: cs) x -
        h * vkAlgEvalPoly1Real (zPolyDeriv (c :: cs)) x =
        (h * h) * dCs + t * remCs := by
      rw [vfb_deriv_cons]
      change (CReal.ofRat (c : Rat) + t * vkAlgEvalPoly1Real cs t) -
          (CReal.ofRat (c : Rat) + x * vkAlgEvalPoly1Real cs x) -
          (t - x) * (vkAlgEvalPoly1Real cs x + x * dCs) =
        ((t - x) * (t - x)) * dCs +
          t * (vkAlgEvalPoly1Real cs t - vkAlgEvalPoly1Real cs x - (t - x) * dCs)
      grind
    have hB1 := hM1 t ht1 ht2
    have hSqNn : (0 : CReal) ≤ h * h := CReal.sq_nonneg h
    have hbd := vfb_abs_bounds dCs; have hbx := vfb_abs_bounds x
    have hT1 : -(cRealAbs dCs * (h * h)) ≤ (h * h) * dCs ∧
        (h * h) * dCs ≤ cRealAbs dCs * (h * h) :=
      ⟨by have := CReal.mul_le_mul_of_nonneg_left hbd.1 hSqNn; grind,
       by have := CReal.mul_le_mul_of_nonneg_left hbd.2 hSqNn; grind⟩
    have hM1Sq : (0 : CReal) ≤ M1 * (h * h) := CReal.mul_nonneg hM1Pos.1 hSqNn
    have hT2 : -(((cRealAbs x + (1 : CReal)) * M1) * (h * h)) ≤ t * remCs ∧
        t * remCs ≤ ((cRealAbs x + (1 : CReal)) * M1) * (h * h) := by
      rcases CReal.le_total (0 : CReal) t with ht0 | ht0
      · have h1 := CReal.mul_le_mul_of_nonneg_left hB1.1 ht0
        have h2 := CReal.mul_le_mul_of_nonneg_left hB1.2 ht0
        have h3 := CReal.mul_le_mul_of_nonneg_right (by grind : t ≤ cRealAbs x + (1 : CReal)) hM1Sq
        grind
      · have hnt : (0 : CReal) ≤ -t := by grind
        have h1 := CReal.mul_le_mul_of_nonneg_left hB1.1 hnt
        have h2 := CReal.mul_le_mul_of_nonneg_left hB1.2 hnt
        have h3 := CReal.mul_le_mul_of_nonneg_right (by grind : -t ≤ cRealAbs x + (1 : CReal)) hM1Sq
        grind
    rw [hRemEq]; dsimp only [M]; grind

/-- Local strict sign crossing around a simple real root `r` of `Psf`. -/
private theorem vfb_simple_root_cross {Psf : FmpzPoly} (hSimp : ZPolySimpleRoots Psf)
    {r : CReal} (hr : vkAlgEvalPoly1Real Psf r = (0 : CReal)) :
    ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ lo hi : CReal, r - δ < lo → lo < r → r < hi → hi < r + δ →
        vkAlgEvalPoly1Real Psf lo * vkAlgEvalPoly1Real Psf hi < (0 : CReal) := by
  have hDerivNe : vkAlgEvalPoly1Real (zPolyDeriv Psf) r ≠ (0 : CReal) := fun h0 =>
    hSimp (r, 0) (by rw [vkalg_flint_poly_eval_eq, hr]) (by rw [vkalg_flint_poly_eval_eq, h0])
  obtain ⟨M, hMPos, hM⟩ := vfb_taylor_quad Psf r
  let d0 := vkAlgEvalPoly1Real (zPolyDeriv Psf) r
  have hAbsPos : (0 : CReal) < cRealAbs d0 := vfb_abs_pos hDerivNe
  let δ0 : CReal := (cRealAbs d0 / (2 : CReal)) * M⁻¹
  have hδ0Pos : (0 : CReal) < δ0 := by
    have h := vfb_mul_lt_left (vfb_inv_pos hMPos) (vfb_half_pos hAbsPos); rwa [CReal.mul_zero] at h
  obtain ⟨δ, hδPos, hδ1, hδ2⟩ := vfb_min_pos vfb_zero_lt_one hδ0Pos
  refine ⟨δ, hδPos, fun lo hi hlo1 hlo2 hhi1 hhi2 => ?_⟩
  have hSign : ∀ t : CReal, r - δ < t → t < r + δ → t ≠ r →
      (0 : CReal) < (t - r) * d0 * vkAlgEvalPoly1Real Psf t := by
    intro t ht1 ht2 htne
    let h := t - r
    have hB := hM t (by grind) (by grind)
    rw [hr, CReal.sub_zero] at hB
    have hAbsHlt : cRealAbs h < δ := by unfold cRealAbs; split <;> grind
    have hhAbsPos : (0 : CReal) < cRealAbs h := vfb_abs_pos (by grind)
    have hMHlt : M * cRealAbs h < cRealAbs d0 := by
      have h1 := vfb_mul_lt_left (by grind : cRealAbs h < δ0) hMPos
      have hcancel : M * δ0 = cRealAbs d0 / (2 : CReal) := by
        dsimp only [δ0]; rw [CReal.mul_comm M, CReal.mul_assoc, CReal.inv_mul_cancel hMPos.2.symm,
          CReal.mul_one]
      have h2ne : (2 : CReal) ≠ 0 := ((vfb_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
      have h2mul : (cRealAbs d0 / (2 : CReal)) * (2 : CReal) = cRealAbs d0 := by
        rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel h2ne, CReal.mul_one]
      grind
    have hSqH : h * h = cRealAbs h * cRealAbs h := by unfold cRealAbs; split <;> grind
    have hRemLt : M * (h * h) < cRealAbs h * cRealAbs d0 := by
      rw [hSqH, ← CReal.mul_assoc, CReal.mul_comm (M * cRealAbs h)]
      exact vfb_mul_lt_left hMHlt hhAbsPos
    have hProdEq : (h * d0) * vkAlgEvalPoly1Real Psf t =
        (h * d0) * (h * d0) + (h * d0) * (vkAlgEvalPoly1Real Psf t - h * d0) := by grind
    have hAbsD : cRealAbs d0 * cRealAbs d0 = d0 * d0 := by unfold cRealAbs; split <;> grind
    have hhdAbs : cRealAbs (h * d0) = cRealAbs h * cRealAbs d0 := by
      unfold cRealAbs
      rcases CReal.le_total (0 : CReal) h with hh | hh <;>
        rcases CReal.le_total (0 : CReal) d0 with hd | hd
      · simp only [hh, hd, CReal.mul_nonneg hh hd, ↓reduceIte]
      · have hm : h * d0 ≤ 0 := by
          have := CReal.mul_le_mul_of_nonneg_left hd hh; rwa [CReal.mul_zero] at this
        have hnd : ¬ (0 : CReal) ≤ d0 := fun h0 => hDerivNe (CReal.le_antisymm hd h0)
        simp only [hh, hnd, ↓reduceIte]; split <;> grind
      · have hm : h * d0 ≤ 0 := by
          have := CReal.mul_le_mul_of_nonneg_right hh hd; rwa [CReal.zero_mul] at this
        have hnh : ¬ (0 : CReal) ≤ h := fun h0 => htne (by grind)
        simp only [hnh, hd, ↓reduceIte]; split <;> grind
      · have hm : (0 : CReal) ≤ h * d0 := by
          have := CReal.mul_nonneg (by grind : (0 : CReal) ≤ -h) (by grind : (0 : CReal) ≤ -d0)
          grind
        have hnh : ¬ (0 : CReal) ≤ h := fun h0 => htne (by grind)
        have hnd : ¬ (0 : CReal) ≤ d0 := fun h0 => hDerivNe (CReal.le_antisymm hd h0)
        simp only [hnh, hnd, hm, ↓reduceIte]; grind
    have hRemBnd : -(cRealAbs (h * d0) * (M * (h * h))) ≤
        (h * d0) * (vkAlgEvalPoly1Real Psf t - h * d0) := by
      rcases CReal.le_total (0 : CReal) (h * d0) with hnn | hnp
      · rw [cRealAbs_eq_of_nonneg hnn]
        have := CReal.mul_le_mul_of_nonneg_left hB.1 hnn; grind
      · rw [cRealAbs_eq_of_nonpos hnp]
        have := CReal.mul_le_mul_of_nonneg_left hB.2 (by grind : (0 : CReal) ≤ -(h * d0)); grind
    have hhdPos : (0 : CReal) < cRealAbs (h * d0) :=
      vfb_abs_pos fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim (fun h1 => htne (by grind)) hDerivNe
    have hStr := vfb_mul_lt_left (hhdAbs ▸ hRemLt) hhdPos
    have hSqHD : (h * d0) * (h * d0) = cRealAbs (h * d0) * cRealAbs (h * d0) := by
      unfold cRealAbs; split <;> grind
    rw [hProdEq, hSqHD]; grind
  have hSlo := hSign lo hlo1 (by grind) hlo2.2
  have hShi := hSign hi (by grind) hhi2 hhi1.2.symm
  have hProd4 := vfb_mul_lt_left hShi hSlo; rw [CReal.mul_zero] at hProd4
  have hCoefNeg : ((lo - r) * (hi - r)) * (d0 * d0) < (0 : CReal) := by
    have h1 := vfb_mul_lt_right (by grind : lo - r < (0 : CReal)) (by grind : (0 : CReal) < hi - r)
    rw [CReal.zero_mul] at h1
    have hdSqPos : (0 : CReal) < d0 * d0 :=
      ⟨CReal.sq_nonneg d0, fun h0 => (CReal.mul_eq_zero_iff.mp h0.symm).elim hDerivNe hDerivNe⟩
    have h2 := vfb_mul_lt_right h1 hdSqPos; rwa [CReal.zero_mul] at h2
  have hRearr : ((lo - r) * d0 * vkAlgEvalPoly1Real Psf lo) * ((hi - r) * d0 * vkAlgEvalPoly1Real
    Psf hi) =
      (((lo - r) * (hi - r)) * (d0 * d0)) * (vkAlgEvalPoly1Real Psf lo * vkAlgEvalPoly1Real Psf hi)
        := by
    grind
  rw [hRearr] at hProd4
  rcases CReal.le_total (0 : CReal) (vkAlgEvalPoly1Real Psf lo * vkAlgEvalPoly1Real Psf hi) with
    hnn | hnp
  · exfalso
    have hle := CReal.mul_le_mul_of_nonneg_right hCoefNeg.1 hnn
    rw [CReal.zero_mul] at hle; grind
  · refine ⟨hnp, fun h0 => ?_⟩
    rw [h0, CReal.mul_zero] at hProd4; exact hProd4.2 rfl

/-- **Unconditional Mathematical Total-Correctness Existence
(`vkalg_flint_root_isolation_exists_total`)**:
For ANY nonzero arbitrary-degree integer polynomial `p : FmpzPoly` (`zPolyNormalise p ≠ []`,
NO `deg ≤ 32` limit!), there ALWAYS exist a normalized squarefree part `Psf`, strictly ascending
disjoint rational isolating intervals `ivals : List (Rat × Rat)`, and real algebraic roots
`roots : List (FmpzPoly × CComplex)` certifying BOTH FLINT's `RealRootCert (qPolyOfZPoly p 1) ivals
  roots`
AND `VKernelAlg`'s `vkAlgRealRootsAll p roots.length` + `vkAlgIsoBracket` for every root! -/
theorem vkalg_flint_root_isolation_exists_total {p : FmpzPoly} (hne : zPolyNormalise p ≠ []) :
    ∃ (Psf : FmpzPoly) (ivals : List (Rat × Rat)) (roots : List (FmpzPoly × CComplex)),
      RealRootCert (qPolyOfZPoly p 1) ivals roots ∧
      vkAlgRealRootsAll p roots.length ∧
      (∀ (i : Nat) (hr : i < roots.length) (hi : i < ivals.length),
        vkAlgIsoBracket Psf (vkAlgRatOfRat (ivals[i]'hi).1)
          (vkAlgRatOfRat (ivals[i]'hi).2) (roots[i]'hr).2.1) := by
  obtain ⟨Psf, hPsfNe, hPsfNorm, hPsfLen, hPsfSimp, hPsfRoots⟩ := vfb_exists_sqfree_part hne
  obtain ⟨rs, hPair, hRsLen, hRsMem⟩ := vfb_exists_complete_roots hPsfNorm hPsfNe
  have h2ne : (2 : CReal) ≠ 0 := ((vfb_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
  have hBuild : ∀ (i : Nat) (hi : i < rs.length),
      ∃ iv : Rat × Rat,
        iv.1 < iv.2 ∧
        evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
        CReal.ofRat iv.1 < rs[i]'hi ∧ rs[i]'hi < CReal.ofRat iv.2 ∧
        (∀ (hp : 0 < i),
          (rs[i - 1]'(by omega) + rs[i]'hi) / (2 : CReal) < CReal.ofRat iv.1) ∧
        (∀ (hn : i + 1 < rs.length),
          CReal.ofRat iv.2 < (rs[i]'hi + rs[i + 1]'hn) / (2 : CReal)) := by
    intro i hi; let r := rs[i]'hi
    obtain ⟨δ0, hδ0Pos, hCross⟩ :=
      vfb_simple_root_cross hPsfSimp ((hRsMem r).mp (List.getElem_mem hi))
    have hLeftBnd : ∃ δL : CReal, (0 : CReal) < δL ∧ δL ≤ δ0 ∧
        ∀ (hp : 0 < i), (rs[i - 1]'(by omega) + r) / (2 : CReal) < r - δL := by
      by_cases hp : 0 < i
      · have hlt : rs[i - 1]'(by omega) < r :=
          List.pairwise_iff_getElem.mp hPair (i - 1) i (by omega) hi (by omega)
        have hq := vfb_half_pos (vfb_half_pos (by grind : (0 : CReal) < r - rs[i - 1]'(by omega)))
        obtain ⟨δL, hδLPos, hδL1, hδL2⟩ := vfb_min_pos hδ0Pos hq
        refine ⟨δL, hδLPos, hδL1, fun _ => ?_⟩
        have h2i : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2ne
        rw [CReal.div_eq_mul_inv] at hδL2 ⊢; grind
      · exact ⟨δ0, hδ0Pos, CReal.le_refl _, fun h => absurd h hp⟩
    obtain ⟨δL, hδLPos, hδLLe, hL⟩ := hLeftBnd
    have hRightBnd : ∃ δ : CReal, (0 : CReal) < δ ∧ δ ≤ δL ∧
        ∀ (hn : i + 1 < rs.length), r + δ < (r + rs[i + 1]'hn) / (2 : CReal) := by
      by_cases hn : i + 1 < rs.length
      · have hlt : r < rs[i + 1]'hn :=
          List.pairwise_iff_getElem.mp hPair i (i + 1) hi hn (by omega)
        have hq := vfb_half_pos (vfb_half_pos (by grind : (0 : CReal) < rs[i + 1]'hn - r))
        obtain ⟨δ, hδPos, hδ1, hδ2⟩ := vfb_min_pos hδLPos hq
        refine ⟨δ, hδPos, hδ1, fun _ => ?_⟩
        have h2i : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2ne
        rw [CReal.div_eq_mul_inv] at hδ2 ⊢; grind
      · exact ⟨δL, hδLPos, CReal.le_refl _, fun h => absurd h hn⟩
    obtain ⟨δ, hδPos, hδLeL, hR⟩ := hRightBnd
    obtain ⟨lo, hLo1, hLo2⟩ := vfb_exists_rat_between (by grind : r - δ < r)
    obtain ⟨hiQ, hHi1, hHi2⟩ := vfb_exists_rat_between (by grind : r < r + δ)
    have hProdNeg : evalZPoly Psf lo * evalZPoly Psf hiQ < 0 := by
      rw [← vfb_ofRat_lt_iff, CReal.ofRat_mul, ← vkalg_flint_poly_eval_rat_eq,
        ← vkalg_flint_poly_eval_rat_eq]
      exact hCross (CReal.ofRat lo) (CReal.ofRat hiQ) (by grind) hLo2 hHi1 (by grind)
    exact ⟨(lo, hiQ), (vfb_ofRat_lt_iff lo hiQ).mp (by grind), hProdNeg, hLo2, hHi1,
      fun hp => by have := hL hp; grind, fun hn => by have := hR hn; grind⟩
  let ivFn (i : Nat) : Rat × Rat :=
    if hi : i < rs.length then Classical.choose (hBuild i hi) else (0, 1)
  let ivals : List (Rat × Rat) := (List.range rs.length).map ivFn
  let roots : List (FmpzPoly × CComplex) := rs.map fun r => (Psf, (r, 0))
  have hIvProp : ∀ (i : Nat) (hi : i < rs.length),
      let iv := ivFn i
      iv.1 < iv.2 ∧ evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
      CReal.ofRat iv.1 < rs[i]'hi ∧ rs[i]'hi < CReal.ofRat iv.2 ∧
      (∀ (hp : 0 < i), (rs[i - 1]'(by omega) + rs[i]'hi) / (2 : CReal) < CReal.ofRat iv.1) ∧
      (∀ (hn : i + 1 < rs.length), CReal.ofRat iv.2 < (rs[i]'hi + rs[i + 1]'hn) / (2 : CReal)) := by
    intro i hi; dsimp only [ivFn]; rw [dite_eq_left hi]; exact Classical.choose_spec (hBuild i hi)
  have hAsc : ∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
      i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1 := by
    intro i j hi hj hij
    have hiR : i < rs.length := by simpa [ivals] using hi
    have hjR : j < rs.length := by simpa [ivals] using hj
    rw [show ivals[i]'hi = ivFn i by simp [ivals], show ivals[j]'hj = ivFn j by simp [ivals],
      ← vfb_ofRat_lt_iff]
    have h1 := (hIvProp i hiR).2.2.2.2.2 (by omega)
    have h2 := (hIvProp j hjR).2.2.2.2.1 (by omega)
    have hA : rs[i]'hiR ≤ rs[j - 1]'(by omega) := by
      by_cases he : i = j - 1
      · subst he; exact CReal.le_refl _
      · exact (List.pairwise_iff_getElem.mp hPair i (j - 1) hiR (by omega) (by omega)).1
    have hB : rs[i + 1]'(by omega) ≤ rs[j]'hjR := by
      by_cases he : i + 1 = j
      · subst he; exact CReal.le_refl _
      · exact (List.pairwise_iff_getElem.mp hPair (i + 1) j (by omega) hjR (by omega)).1
    have h2Inv := (vfb_inv_pos ((vfb_ofRat_lt_iff 0 2).mpr (by decide))).1
    rw [CReal.div_eq_mul_inv] at h1 h2
    have hMid := CReal.mul_le_mul_of_nonneg_right (by grind :
      rs[i]'hiR + rs[i + 1]'(by omega) ≤ rs[j - 1]'(by omega) + rs[j]'hjR) h2Inv
    grind
  have hCert : RealRootCert (qPolyOfZPoly p 1) ivals roots := by
    refine ⟨Psf, hPsfNe, hPsfNorm, hPsfLen, hPsfSimp, hPsfRoots, by simp [ivals, roots],
      by simp [roots]; omega, fun i hr hi => ?_, hAsc, fun i j hi hj hneIJ => ?_, fun r hr => ?_⟩
    · have hiR : i < rs.length := by simpa [roots] using hr
      have hPi := hIvProp i hiR
      rw [show ivals[i]'hi = ivFn i by simp [ivals],
        show roots[i]'hr = (Psf, (rs[i]'hiR, 0)) by simp [roots]]
      have hPr : evalQPolyC (qPolyOfZPoly p 1) (rs[i]'hiR, 0) = (0, 0) :=
        (hPsfRoots (rs[i]'hiR, 0)).mp (by
          rw [vkalg_flint_poly_eval_eq, (hRsMem (rs[i]'hiR)).mp (List.getElem_mem hiR)])
      refine ⟨hPi.1, hPi.2.1, hPr, rfl, hPi.2.2.1, hPi.2.2.2.1, fun r2 h1 h2 hr2 => ?_⟩
      have hr2Mem : r2 ∈ rs := (hRsMem r2).mpr (by
        have h0 := (hPsfRoots (r2, 0)).mpr hr2
        rw [vkalg_flint_poly_eval_eq] at h0; exact congrArg Prod.fst h0)
      obtain ⟨j, hjR, rfl⟩ := List.mem_iff_getElem.mp hr2Mem
      by_cases hij : j = i
      · subst hij; rfl
      · exfalso
        have hPj := hIvProp j hjR
        rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
        · have hGap := (vfb_ofRat_lt_iff _ _).mpr (hAsc j i (by simp [ivals]; omega) hi hlt)
          rw [show ivals[j]'(by simp [ivals]; omega) = ivFn j by simp [ivals],
            show ivals[i]'hi = ivFn i by simp [ivals]] at hGap; grind
        · have hGap := (vfb_ofRat_lt_iff _ _).mpr (hAsc i j hi (by simp [ivals]; omega) hgt)
          rw [show ivals[j]'(by simp [ivals]; omega) = ivFn j by simp [ivals],
            show ivals[i]'hi = ivFn i by simp [ivals]] at hGap; grind
    · have hiR : i < rs.length := by simpa [roots] using hi
      have hjR : j < rs.length := by simpa [roots] using hj
      simp only [roots, List.getElem_map]; intro hEq
      have hFst := congrArg Prod.fst hEq
      rcases Nat.lt_or_gt_of_ne hneIJ with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hPair i j hiR hjR hlt).2 hFst
      · exact (List.pairwise_iff_getElem.mp hPair j i hjR hiR hgt).2 hFst.symm
    · have hPsf0 : vkAlgEvalPoly1Real Psf r = (0 : CReal) := by
        have h0 := (hPsfRoots (r, 0)).mpr hr
        rw [vkalg_flint_poly_eval_eq] at h0; exact congrArg Prod.fst h0
      obtain ⟨i, hiR, hEq⟩ := List.mem_iff_getElem.mp ((hRsMem r).mpr hPsf0)
      exact ⟨i, by simpa [roots] using hiR, by simp [roots, hEq]⟩
  have hBr := vkalg_flint_root_bridge_sound Nat.zero_lt_one hCert
  obtain ⟨Psf', _, _, _, _, _, hEach'⟩ := hBr.1
  exact ⟨Psf', ivals, roots, hCert, hBr.2.2.2.1, fun i hr hi => (hEach' i hr hi).1⟩

/-- **Execution-Level Total-Correctness Bridge (`vkalg_flint_root_bridge_total`)**:
Directly connects the verified `326`-function FLINT `qqbar_roots` module (`flintQqbarRootsMod_ok`,
entrypoint `qqbar_roots_fmpq_poly_real_cert`) to `VKernelAlg` for ANY nonzero arbitrary-degree
polynomial `p : FmpzPoly` (`zPolyNormalise p ≠ []`, `p.length < 2^54`, NO `deg ≤ 32` limit!).
When `qqbar_roots_fmpq_poly_real_cert` returns non-OOM (`rc ≠ -1`, i.e., sufficient caller-supplied
`FlintArena` / `BiPool` / output capacity so `qqbarRootsFmpqPolyRealCertSpec` takes its non-OOM
success branch; note `qqbar_roots_fmpq_poly_real_cert` takes `rc ≠ -1` as its capacity guard in
`Flint/Spec/QqbarRootsFull.lean`), it succeeds with exact root count `rc = roots.length` and
produces a complete, strictly ordered, unique `VKernelAlg` isolating-bracket partition of all real
roots of `p` in `CReal`. -/
theorem vkalg_flint_root_bridge_total
    {p : FmpzPoly} {den : Nat} (hne : zPolyNormalise p ≠ []) (hd : 0 < den)
    (hpLen : p.length < 2 ^ 54)
    {ctxPtr rootsPtr ivalsPtr pPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap cap : Nat} {st : PoolState} {ar : ArenaState}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hstWf : st.Wf) (harWf : ar.Wf)
    (hCapLo : (qPolyOfZPoly p den).length - 1 ≤ cap) (hCapHi : cap < 2 ^ 54)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt st pPtr (qPolyOfZPoly p den) ⋆ R) m) :
    ∃ rsCanon : List CReal,
      List.Pairwise (· < ·) rsCanon ∧
      (∀ r : CReal, r ∈ rsCanon ↔ vkAlgEvalPoly1Real p r = (0 : CReal)) ∧
      vkAlgRealRootsAll p rsCanon.length ∧
      Func.wp flintQqbarRootsModEnv qqbar_roots_fmpq_poly_real_cert.body
        (ctxPtr, rootsPtr, ivalsPtr, pPtr, ()) m
        (fun (cnt, ()) m' =>
          ∃ (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop),
            st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
            ar.Conserves ar' (optDom rootsPtr dRoots) (optDom rootsPtr dRoots') ∧
            (cnt ≠ qqbarErrCount →
              ∃ (Psf : FmpzPoly) (roots : List (FmpzPoly × CComplex)) (ivals : List (Rat × Rat)),
                roots.length = cnt.toNat ∧ ivals.length = cnt.toNat ∧ cnt.toNat ≤ cap ∧
                roots.map (fun e => e.2.1) = rsCanon ∧
                RealRootCert (qPolyOfZPoly p den) ivals roots ∧
                vkAlgRealRootsAll p cnt.toNat ∧
                (∀ (i : Nat) (hr : i < roots.length) (hi : i < ivals.length),
                  vkAlgIsoBracket Psf (vkAlgRatOfRat (ivals[i]'hi).1)
                    (vkAlgRatOfRat (ivals[i]'hi).2) (roots[i]'hr).2.1) ∧
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
                 OptQqbarIsoTailAt st' rootsPtr roots cap dRoots' ⋆
                 OptQqbarIsoIntervalTailAt st' ivalsPtr ivals cap ⋆
                 FmpqPolyAt st' pPtr (qPolyOfZPoly p den) ⋆ R) m') ∧
            (cnt = qqbarErrCount →
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
               OptQqbarAnySlotsAt rootsPtr cap dRoots' ⋆
               OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
               FmpqPolyAt st' pPtr (qPolyOfZPoly p den) ⋆ R) m'))
        (fun _ _ _ _ => False) := by
  obtain ⟨_, ivals0, roots0, hCert0, hAll0, _⟩ := vkalg_flint_root_isolation_exists_total hne
  have hBr0 := vkalg_flint_root_bridge_sound Nat.zero_lt_one hCert0
  let rsCanon : List CReal := roots0.map fun e => e.2.1
  have hPairC : List.Pairwise (· < ·) rsCanon := hBr0.2.1
  have hMemC : ∀ r : CReal, r ∈ rsCanon ↔ vkAlgEvalPoly1Real p r = (0 : CReal) := hBr0.2.2.1
  have hLenC : rsCanon.length = roots0.length := List.length_map _
  refine ⟨rsCanon, hPairC, hMemC, hLenC ▸ hAll0, ?_⟩
  have hPLen : (qPolyOfZPoly p den).length < 2 ^ 54 := by
    unfold qPolyOfZPoly
    have hle := qPolyNormalise_length_le (p.map fun (c : Int) => (c : Rat) / (den : Rat))
    simp only [List.length_map] at hle; omega
  have hFnOk : flintQqbarRootsModEnv.Has "qqbar_roots_fmpq_poly_real_cert"
      qqbarRootsFmpqPolyRealCertFullSpec := by
    have hnd : (flintQqbarRootsModSpecs.map SpecEntry.name).Nodup := by
      rw [names_eq_of_sigs_eq flintQqbarRootsMod_sigs]
      exact (List.nodup_append.mp flintQqbarRootsMod_ok.nodup).1
    have hmem : (⟨"qqbar_roots_fmpq_poly_real_cert", [i64, i64, i64, i64], [i64],
        qqbarRootsFmpqPolyRealCertFullSpec, false⟩ : SpecEntry) ∈ flintQqbarRootsModSpecs :=
      List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl)
    exact fun xs m Q X h => Env.ofTable_of_mem hmem hnd h
  have hSplit : ∃ pre post, flintQqbarRootsMod.fns =
      pre ++ qqbar_roots_fmpq_poly_real_cert :: post := by
    refine ⟨LeanQbe.T.Examples.Flint.Src.Qqbar.flintQqbarMod.fns ++
      LeanQbe.T.Examples.Flint.Src.FmpqPoly.flintFmpqPoly_fns ++
      [qqbar_cmp_root_order, qqbar_fmpq_poly_to_sqfree_z, qqbar_cauchy_bound_pow2,
       qqbar_eval_zpoly_sgn, qqbar_sturm_build, qqbar_sturm_var, qqbar_br_mid,
       qqbar_pull_endpoint, qqbar_bisect_refine_real, qqbar_sturm_push,
       qqbar_sturm_isolate_dfs],
      [qqbar_aberth_isolate_all, qqbar_swap_elem, qqbar_roots_fmpq_poly], ?_⟩
    simp only [flintQqbarRootsMod, flintQqbarRoots_fns, List.append_assoc, List.cons_append,
      List.nil_append]
  obtain ⟨pre, post, hsplit⟩ := hSplit
  have hImpl := (flintQqbarRootsMod_ok.fnsOk pre qqbar_roots_fmpq_poly_real_cert post hsplit).2.2
  refine hImpl (ctxPtr, rootsPtr, ivalsPtr, pPtr, ()) m _ _ (hFnOk _ _ _ _ ?_)
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, qPolyOfZPoly p den,
    cap, dRoots, R, hstWf, harWf, hPLen, hCapLo, hCapHi, hm, ?_⟩
  intro cnt st' ar' dRoots' m' hst' hExt har' harExt hCons
  constructor
  · intro hNe roots ivals _ hRLen hILen hCap hCert hm'
    have hBr := vkalg_flint_root_bridge_sound hd hCert
    obtain ⟨Psf, _, _, _, _, _, hEach⟩ := hBr.1
    have hEqRs : roots.map (fun e => e.2.1) = rsCanon :=
      vfb_sorted_unique hBr.2.1 hPairC (fun r => (hBr.2.2.1 r).trans (hMemC r).symm)
    exact ⟨st', ar', dRoots', hst', hExt, har', harExt, hCons,
      fun _ => ⟨Psf, roots, ivals, hRLen, hILen, hCap, hEqRs, hCert, hRLen ▸ hBr.2.2.2.1,
        fun i hr hi => (hEach i hr hi).1, hm'⟩,
      fun h => absurd h hNe⟩
  · intro _ hm'
    exact ⟨st', ar', dRoots', hst', hExt, har', harExt, hCons,
      fun h => absurd rfl h, fun _ => hm'⟩

/-! ## 5. Concrete High-Degree (`deg = 36 > 32`) Non-Vacuity Witness -/

private theorem vfb_cReal_pow_even_nonneg (x : CReal) : ∀ k : Nat,
  (0 : CReal) ≤ vkAlgRealPow x (2 * k)
  | 0 => vfb_zero_lt_one.1
  | k + 1 => by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    change (0 : CReal) ≤ x * (x * vkAlgRealPow x (2 * k))
    rw [← CReal.mul_assoc]
    exact CReal.mul_nonneg (CReal.sq_nonneg x) (vfb_cReal_pow_even_nonneg x k)

private theorem vfb_deg36_eval (x : CReal) :
    vkAlgEvalPoly1Real vkAlgFlintDeg36Poly x =
      (x - (1 : CReal)) * (x - (2 : CReal)) * (vkAlgRealPow x 34 + (1 : CReal)) := by
  have hTail : ∀ (n : Nat) (p : List Int),
      vkAlgEvalPoly1Real (List.replicate n 0 ++ p) x = vkAlgRealPow x n * vkAlgEvalPoly1Real p x :=
        by
    intro n p; induction n with
    | zero => simp [vkAlgRealPow, CReal.one_mul]
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, vkAlgEvalPoly1Real, ih, vkAlgRealPow]
      rw [show CReal.ofRat ((0 : Int) : Rat) =
        (0 : CReal) from rfl, CReal.zero_add, CReal.mul_assoc]
  have hQuad : vkAlgEvalPoly1Real [2, -3, 1] x = (x - (1 : CReal)) * (x - (2 : CReal)) := by
    simp only [vkAlgEvalPoly1Real]
    have h2 : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
    have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
    have h3 : CReal.ofRat ((-3 : Int) : Rat) = -(3 : CReal) := by
      change CReal.ofRat (-(3 : Rat)) = -CReal.ofRat 3; exact CReal.ofRat_neg 3
    rw [h2, h1, h3]; grind
  unfold vkAlgFlintDeg36Poly
  simp only [List.cons_append, List.nil_append, vkAlgEvalPoly1Real]
  rw [hTail 31 [2, -3, 1], hQuad]
  have h2 : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  have h3 : CReal.ofRat ((-3 : Int) : Rat) = -(3 : CReal) := by
    change CReal.ofRat (-(3 : Rat)) = -CReal.ofRat 3; exact CReal.ofRat_neg 3
  have hPow34 : x * (x * (x * vkAlgRealPow x 31)) = vkAlgRealPow x 34 := rfl
  rw [h2, h1, h3, ← hPow34]; grind

private theorem vfb_deg36_complex_eval (z : CComplex) :
    evalZPolyC vkAlgFlintDeg36Poly z =
      CComplex.cMul (CComplex.cMul (CComplex.cSub z 1) (CComplex.cSub z (2, 0)))
        (CComplex.cAdd (caComplexPow z 34) 1) := by
  have hTailC : ∀ (n : Nat) (p : FmpzPoly),
      evalZPolyC (List.replicate n 0 ++ p) z = CComplex.cMul (caComplexPow z n) (evalZPolyC p z) :=
        by
    intro n p; induction n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, caComplexPow]
      exact (vfb_cc_one_mul _).symm
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, evalZPolyC, ih, caComplexPow]
      rw [show (CReal.ofRat ((0 : Int) : Rat), (0 : CReal)) = (0, 0) from rfl,
        vfb_cc_zero_add, CComplex.cMul_comm (caComplexPow z k) z, CComplex.cMul_assoc]
  have hQuadC : evalZPolyC [2, -3, 1] z =
      CComplex.cMul (CComplex.cSub z (1, 0)) (CComplex.cSub z (2, 0)) := by
    simp only [evalZPolyC]
    have h2 : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
    have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
    have h3 : CReal.ofRat ((-3 : Int) : Rat) = -(3 : CReal) := by
      change CReal.ofRat (-(3 : Rat)) = -CReal.ofRat 3; exact CReal.ofRat_neg 3
    ext <;> simp only [CComplex.cAdd, CComplex.cMul, CComplex.cSub, h2, h1, h3] <;> grind
  unfold vkAlgFlintDeg36Poly
  simp only [List.cons_append, List.nil_append, evalZPolyC]
  rw [hTailC 31 [2, -3, 1], hQuadC]
  have hPow34 : caComplexPow z 34 =
      CComplex.cMul z (CComplex.cMul z (CComplex.cMul z (caComplexPow z 31))) := by
    change CComplex.cMul (CComplex.cMul (CComplex.cMul (caComplexPow z 31) z) z) z = _
    ext <;> simp only [CComplex.cMul] <;> grind
  rw [hPow34]
  have h2 : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  have h3 : CReal.ofRat ((-3 : Int) : Rat) = -(3 : CReal) := by
    change CReal.ofRat (-(3 : Rat)) = -CReal.ofRat 3; exact CReal.ofRat_neg 3
  change _ = CComplex.cMul (CComplex.cMul (CComplex.cSub z (1, 0)) (CComplex.cSub z (2, 0)))
      (CComplex.cAdd _ (1, 0))
  generalize caComplexPow z 31 = w
  ext <;> simp only [CComplex.cAdd, CComplex.cMul, CComplex.cSub, h2, h1, h3] <;> grind

private theorem vfb_deg36_simple_roots : ZPolySimpleRoots vkAlgFlintDeg36Poly := by
  have hDerivEq : ∀ z : CComplex,
      evalZPolyC (zPolyDeriv vkAlgFlintDeg36Poly) z =
        CComplex.cAdd
          (CComplex.cMul (CComplex.cSub (CComplex.cMul (2, 0) z) (3, 0))
            (CComplex.cAdd (caComplexPow z 34) 1))
          (CComplex.cMul (CComplex.cMul (CComplex.cSub z 1) (CComplex.cSub z (2, 0)))
            (CComplex.cMul (34, 0) (caComplexPow z 33))) := by
    intro z
    have hDz : zPolyDeriv vkAlgFlintDeg36Poly =
        [-3, 2] ++ List.replicate 31 0 ++ [68, -105, 36] := by decide
    have hTailC : ∀ (n : Nat) (p : FmpzPoly),
        evalZPolyC (List.replicate n 0 ++ p) z =
          CComplex.cMul (caComplexPow z n) (evalZPolyC p z) := by
      intro n p; induction n with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, caComplexPow]
        exact (vfb_cc_one_mul _).symm
      | succ k ih =>
        simp only [List.replicate_succ, List.cons_append, evalZPolyC, ih, caComplexPow]
        rw [show (CReal.ofRat ((0 : Int) : Rat), (0 : CReal)) = (0, 0) from rfl,
          vfb_cc_zero_add, CComplex.cMul_comm (caComplexPow z k) z, CComplex.cMul_assoc]
    rw [hDz]; simp only [List.cons_append, List.nil_append, evalZPolyC]
    rw [hTailC 31 [68, -105, 36]]
    have hPow33 : caComplexPow z 33 = CComplex.cMul z (CComplex.cMul z (caComplexPow z 31)) := by
      change CComplex.cMul (CComplex.cMul (caComplexPow z 31) z) z = _
      ext <;> simp only [CComplex.cMul] <;> grind
    have hPow34 : caComplexPow z 34 = CComplex.cMul z (caComplexPow z 33) := by
      change CComplex.cMul (caComplexPow z 33) z = _; exact CComplex.cMul_comm _ _
    rw [hPow34, hPow33]
    simp only [evalZPolyC]
    have hm3 : CReal.ofRat ((-3 : Int) : Rat) = -(3 : CReal) := by
      change CReal.ofRat (-(3 : Rat)) = -CReal.ofRat 3; exact CReal.ofRat_neg 3
    have hm105 : CReal.ofRat ((-105 : Int) : Rat) = -(105 : CReal) := by
      change CReal.ofRat (-(105 : Rat)) = -CReal.ofRat 105; exact CReal.ofRat_neg 105
    have h2 : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
    have h68 : CReal.ofRat ((68 : Int) : Rat) = (68 : CReal) := rfl
    have h36 : CReal.ofRat ((36 : Int) : Rat) = (36 : CReal) := rfl
    change _ = CComplex.cAdd
        (CComplex.cMul (CComplex.cSub (CComplex.cMul (2, 0) z) (3, 0))
          (CComplex.cAdd _ (1, 0)))
        (CComplex.cMul (CComplex.cMul (CComplex.cSub z (1, 0)) (CComplex.cSub z (2, 0)))
          (CComplex.cMul (34, 0) _))
    generalize caComplexPow z 31 = w
    ext <;> simp only [CComplex.cAdd, CComplex.cMul, CComplex.cSub, hm3, hm105, h2, h68,
      h36] <;> grind
  intro z hrz hdz
  rw [vfb_deg36_complex_eval] at hrz; rw [hDerivEq] at hdz
  have hPow1 : caComplexPow (1 : CComplex) 34 = 1 := by
    have h : ∀ n : Nat, caComplexPow (1 : CComplex) n = (1, 0) := fun n => by
      induction n with
      | zero => rfl
      | succ k ih => unfold caComplexPow; rw [ih]; exact vfb_cc_one_mul _
    exact h 34
  have hPow2 : caComplexPow ((2, 0) : CComplex) 34 = (CReal.ofRat ((2 ^ 34 : Nat) : Rat), 0) := by
    have h : ∀ n : Nat, caComplexPow ((2, 0) : CComplex) n =
      (CReal.ofRat ((2 ^ n : Nat) : Rat), 0) := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        unfold caComplexPow; rw [ih]; ext
        · simp only [CComplex.cMul, CReal.mul_zero, CReal.sub_zero]
          change CReal.ofRat ((2 ^ k : Nat) : Rat) * CReal.ofRat 2 = _
          rw [← CReal.ofRat_mul]; congr 1; rw [Nat.pow_succ, Rat.natCast_mul]; rfl
        · simp only [CComplex.cMul, CReal.mul_zero, CReal.zero_mul, CReal.add_zero]
    exact h 34
  rcases CComplex.cMul_eq_zero_iff.mp hrz with hq | hp34
  · rcases CComplex.cMul_eq_zero_iff.mp hq with hz1 | hz2
    · have hEq : z = 1 := vfb_cSub_eq_zero_iff.mp hz1; subst hEq
      rw [vfb_cSub_eq_zero_iff.mpr rfl, vfb_cc_zero_mul, vfb_cc_zero_mul, vfb_cc_add_zero,
        hPow1] at hdz
      have hfst := congrArg Prod.fst hdz
      simp only [CComplex.cMul, CComplex.cSub, CComplex.cAdd] at hfst
      change ((2 : CReal) * (1 : CReal) - (0 : CReal) * (0 : CReal) - (3 : CReal)) *
          ((1 : CReal) + (1 : CReal)) -
        ((2 : CReal) * (0 : CReal) + (0 : CReal) * (1 : CReal) - (0 : CReal)) *
          ((0 : CReal) + (0 : CReal)) = (0 : CReal) at hfst
      grind
    · have hEq : z = (2, 0) := vfb_cSub_eq_zero_iff.mp hz2; subst hEq
      rw [vfb_cSub_eq_zero_iff.mpr rfl, vfb_cc_mul_zero, vfb_cc_zero_mul, vfb_cc_add_zero,
        hPow2] at hdz
      have hfst := congrArg Prod.fst hdz
      simp only [CComplex.cMul, CComplex.cSub, CComplex.cAdd] at hfst
      have hpos : (0 : CReal) < CReal.ofRat ((2 ^ 34 : Nat) : Rat) :=
        (vfb_ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)))
      change ((2 : CReal) * (2 : CReal) - (0 : CReal) * (0 : CReal) - (3 : CReal)) *
          (CReal.ofRat ((2 ^ 34 : Nat) : Rat) + (1 : CReal)) -
        ((2 : CReal) * (0 : CReal) + (0 : CReal) * (2 : CReal) - (0 : CReal)) *
          ((0 : CReal) + (0 : CReal)) = (0 : CReal) at hfst
      grind
  · rw [hp34, vfb_cc_mul_zero, vfb_cc_zero_add] at hdz
    rcases CComplex.cMul_eq_zero_iff.mp hdz with hq | h34
    · rcases CComplex.cMul_eq_zero_iff.mp hq with hz1 | hz2
      · rw [vfb_cSub_eq_zero_iff.mp hz1, hPow1] at hp34
        have hfst := congrArg Prod.fst hp34; change (1 : CReal) + (1 : CReal) = (0 : CReal) at hfst
        grind
      · rw [vfb_cSub_eq_zero_iff.mp hz2, hPow2] at hp34
        have hfst := congrArg Prod.fst hp34
        change CReal.ofRat ((2 ^ 34 : Nat) : Rat) + (1 : CReal) = (0 : CReal) at hfst
        have hpos : (0 : CReal) < CReal.ofRat ((2 ^ 34 : Nat) : Rat) :=
          (vfb_ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)))
        grind
    · rcases CComplex.cMul_eq_zero_iff.mp h34 with h34_0 | hz33
      · have hfst := congrArg Prod.fst h34_0; change (34 : CReal) = (0 : CReal) at hfst; grind
      · have hz34 : caComplexPow z 34 = (0, 0) := by
          unfold caComplexPow; rw [hz33, vfb_cc_zero_mul]
        rw [hz34, vfb_cc_zero_add] at hp34
        exact CReal.one_ne_zero (congrArg Prod.fst hp34)

/-- **Concrete High-Degree (`deg = 36 > 32`) Non-Vacuity Witness (`vkalg_flint_deg36_witness`)**:
Proves that `vkAlgFlintDeg36Poly = (x - 1)(x - 2)(x^34 + 1)` has exact degree `36 > vkAlgMaxDeg =
  32`,
is certified by FLINT's `RealRootCert` with strictly disjoint isolating brackets
`[(1/2, 5/4), (7/4, 5/2)]`, and bridges cleanly via `vkalg_flint_root_bridge_sound` to
`vkAlgRealRootsAll vkAlgFlintDeg36Poly 2` and `vkAlgIsoBracket` for BOTH real roots `1` and `2`! -/
theorem vkalg_flint_deg36_witness :
    let q1 : Rat := mkRat 1 2
    let q2a : Rat := mkRat 5 4
    let q2b : Rat := mkRat 7 4
    let q3 : Rat := mkRat 5 2
    zPolyDeg vkAlgFlintDeg36Poly = 36 ∧
    vkAlgMaxDeg < zPolyDeg vkAlgFlintDeg36Poly ∧
    RealRootCert (qPolyOfZPoly vkAlgFlintDeg36Poly 1)
      [(q1, q2a), (q2b, q3)]
      [(vkAlgFlintDeg36Poly, (1, 0)), (vkAlgFlintDeg36Poly, (2, 0))] ∧
    vkAlgRealRootsAll vkAlgFlintDeg36Poly 2 ∧
    vkAlgIsoBracket vkAlgFlintDeg36Poly (vkAlgRatOfRat q1) (vkAlgRatOfRat q2a) (1 : CReal) ∧
    vkAlgIsoBracket vkAlgFlintDeg36Poly (vkAlgRatOfRat q2b) (vkAlgRatOfRat q3) (2 : CReal) := by
  let q1 : Rat := mkRat 1 2
  let q2a : Rat := mkRat 5 4
  let q2b : Rat := mkRat 7 4
  let q3 : Rat := mkRat 5 2
  have hDeg : zPolyDeg vkAlgFlintDeg36Poly = 36 := by decide
  have hGt : vkAlgMaxDeg < zPolyDeg vkAlgFlintDeg36Poly := by rw [hDeg]; decide
  have hNorm : zPolyIsNormal vkAlgFlintDeg36Poly := rfl
  have hNe : vkAlgFlintDeg36Poly ≠ [] := by decide
  have hQpLen : (qPolyOfZPoly vkAlgFlintDeg36Poly 1).length = 37 := by
    rw [vfb_qPolyOfZPoly_len Nat.zero_lt_one]; decide
  have hLen : vkAlgFlintDeg36Poly.length ≤ (qPolyOfZPoly vkAlgFlintDeg36Poly 1).length := by
    rw [hQpLen]; decide
  have hPowPos : ∀ x : CReal, (0 : CReal) < vkAlgRealPow x 34 + (1 : CReal) := fun x => by
    have := vfb_cReal_pow_even_nonneg x 17; grind
  have hRootIff : ∀ r : CReal,
      vkAlgEvalPoly1Real vkAlgFlintDeg36Poly r = (0 : CReal) ↔ r = (1 : CReal) ∨ r = (2 : CReal) :=
        by
    intro r; rw [vfb_deg36_eval]
    have hPos := hPowPos r
    constructor
    · intro h0
      rcases CReal.mul_eq_zero_iff.mp h0 with hq | hp
      · rcases CReal.mul_eq_zero_iff.mp hq with h1 | h2
        · exact Or.inl (CReal.sub_eq_zero_iff.mp h1)
        · exact Or.inr (CReal.sub_eq_zero_iff.mp h2)
      · exact absurd hp hPos.2.symm
    · rintro (rfl | rfl) <;> grind
  have hSignAt : ∀ q : Rat,
      (q < 1 → 0 < evalZPoly vkAlgFlintDeg36Poly q) ∧
      (1 < q → q < 2 → evalZPoly vkAlgFlintDeg36Poly q < 0) ∧
      (2 < q → 0 < evalZPoly vkAlgFlintDeg36Poly q) := by
    intro q
    have hE : CReal.ofRat (evalZPoly vkAlgFlintDeg36Poly q) =
        (CReal.ofRat q - (1 : CReal)) * (CReal.ofRat q - (2 : CReal)) *
          (vkAlgRealPow (CReal.ofRat q) 34 + (1 : CReal)) := by
      rw [← vkalg_flint_poly_eval_rat_eq, vfb_deg36_eval]
    have hP := hPowPos (CReal.ofRat q)
    refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h2 => ?_⟩
    · rw [← vfb_ofRat_lt_iff, hE]
      have hlt1 : CReal.ofRat q < (1 : CReal) := (vfb_ofRat_lt_iff q 1).mpr h1
      have h12 : (0 : CReal) < (CReal.ofRat q - (1 : CReal)) * (CReal.ofRat q - (2 : CReal)) := by
        have := CReal.mul_lt_mul_of_pos_left (by grind : (0 : CReal) < (2 : CReal) - CReal.ofRat q)
          (by grind : (0 : CReal) < (1 : CReal) - CReal.ofRat q); grind
      have := vfb_mul_lt_left hP h12; rwa [CReal.mul_zero] at this
    · rw [← vfb_ofRat_lt_iff, hE]
      have hgt1 : (1 : CReal) < CReal.ofRat q := (vfb_ofRat_lt_iff 1 q).mpr h1
      have hlt2 : CReal.ofRat q < (2 : CReal) := (vfb_ofRat_lt_iff q 2).mpr h2
      have h12 : (CReal.ofRat q - (1 : CReal)) * (CReal.ofRat q - (2 : CReal)) < (0 : CReal) := by
        have := vfb_mul_lt_left (by grind : CReal.ofRat q - (2 : CReal) < (0 : CReal))
          (by grind : (0 : CReal) < CReal.ofRat q - (1 : CReal)); rwa [CReal.mul_zero] at this
      have := vfb_mul_lt_right h12 hP; rwa [CReal.zero_mul] at this
    · rw [← vfb_ofRat_lt_iff, hE]
      have hgt2 : (2 : CReal) < CReal.ofRat q := (vfb_ofRat_lt_iff 2 q).mpr h2
      have h12 : (0 : CReal) < (CReal.ofRat q - (1 : CReal)) * (CReal.ofRat q - (2 : CReal)) := by
        have := vfb_mul_lt_left (by grind : (0 : CReal) < CReal.ofRat q - (2 : CReal))
          (by grind : (0 : CReal) < CReal.ofRat q - (1 : CReal)); rwa [CReal.mul_zero] at this
      have := vfb_mul_lt_left hP h12; rwa [CReal.mul_zero] at this
  have hq1_lt1 : q1 < 1 := by decide
  have h1_lt_q2a : 1 < q2a := by decide
  have hq2a_lt2 : q2a < 2 := by decide
  have h1_lt_q2b : 1 < q2b := by decide
  have hq2b_lt2 : q2b < 2 := by decide
  have h2_lt_q3 : 2 < q3 := by decide
  have hq1_lt_q2a : q1 < q2a := by decide
  have hq2a_lt_q2b : q2a < q2b := by decide
  have hq2b_lt_q3 : q2b < q3 := by decide
  have hNeg1 : evalZPoly vkAlgFlintDeg36Poly q1 * evalZPoly vkAlgFlintDeg36Poly q2a < 0 := by
    have ha := (hSignAt q1).1 hq1_lt1; have hb := (hSignAt q2a).2.1 h1_lt_q2a hq2a_lt2
    have hm := Rat.mul_pos ha (by grind : 0 < -evalZPoly vkAlgFlintDeg36Poly q2a)
    rw [Rat.mul_neg] at hm; grind
  have hNeg2 : evalZPoly vkAlgFlintDeg36Poly q2b * evalZPoly vkAlgFlintDeg36Poly q3 < 0 := by
    have ha := (hSignAt q2b).2.1 h1_lt_q2b hq2b_lt2; have hb := (hSignAt q3).2.2 h2_lt_q3
    have hm := Rat.mul_pos (by grind : 0 < -evalZPoly vkAlgFlintDeg36Poly q2b) hb
    rw [Rat.neg_mul] at hm; grind
  have hCert : RealRootCert (qPolyOfZPoly vkAlgFlintDeg36Poly 1)
      [(q1, q2a), (q2b, q3)]
      [(vkAlgFlintDeg36Poly, (1, 0)), (vkAlgFlintDeg36Poly, (2, 0))] := by
    refine ⟨vkAlgFlintDeg36Poly, hNe, hNorm, hLen, vfb_deg36_simple_roots,
      fun z => (evalQPolyC_ofZPoly_one vkAlgFlintDeg36Poly z).symm ▸ Iff.rfl,
      rfl, by rw [hQpLen]; decide, ?_, ?_, ?_, ?_⟩
    · intro i hr hi
      have hi2 : i = 0 ∨ i = 1 := by simp at hr; omega
      rcases hi2 with rfl | rfl
      · refine ⟨hq1_lt_q2a, hNeg1,
          (vkalg_flint_fmpq_poly_root_iff Nat.zero_lt_one (1 : CReal)).mpr ((hRootIff 1).mpr
            (Or.inl rfl)),
          rfl, (vfb_ofRat_lt_iff q1 1).mpr hq1_lt1, (vfb_ofRat_lt_iff 1 q2a).mpr h1_lt_q2a,
          fun r2 _ hle hr2 => ?_⟩
        rcases (hRootIff r2).mp ((vkalg_flint_fmpq_poly_root_iff Nat.zero_lt_one r2).mp hr2) with
          rfl | rfl
        · rfl
        · exact absurd ((CReal.ofRat_le_iff 2 q2a).mp hle) (by decide)
      · refine ⟨hq2b_lt_q3, hNeg2,
          (vkalg_flint_fmpq_poly_root_iff Nat.zero_lt_one (2 : CReal)).mpr ((hRootIff 2).mpr
            (Or.inr rfl)),
          rfl, (vfb_ofRat_lt_iff q2b 2).mpr hq2b_lt2, (vfb_ofRat_lt_iff 2 q3).mpr h2_lt_q3,
          fun r2 hge _ hr2 => ?_⟩
        rcases (hRootIff r2).mp ((vkalg_flint_fmpq_poly_root_iff Nat.zero_lt_one r2).mp hr2) with
          rfl | rfl
        · exact absurd ((CReal.ofRat_le_iff q2b 1).mp hge) (by decide)
        · rfl
    · intro i j hi hj hij
      have : i = 0 ∧ j = 1 := by simp at hi hj; omega
      rcases this with ⟨rfl, rfl⟩; exact hq2a_lt_q2b
    · intro i j hi hj hneIJ
      have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by simp at hi hj; omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (intro hEq; exact absurd (CReal.ofRat_inj.mp (congrArg Prod.fst hEq)) (by decide))
    · intro r hr
      rcases (hRootIff r).mp ((vkalg_flint_fmpq_poly_root_iff Nat.zero_lt_one r).mp hr) with rfl |
        rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  have hBr := vkalg_flint_root_bridge_sound Nat.zero_lt_one hCert
  have hIso1 : vkAlgIsoBracket vkAlgFlintDeg36Poly
      (vkAlgRatOfRat q1) (vkAlgRatOfRat q2a) (1 : CReal) := by
    unfold vkAlgIsoBracket; rw [vkAlgRatOfRat_toReal, vkAlgRatOfRat_toReal]
    refine ⟨vkAlgRatOfRat_valid q1, vkAlgRatOfRat_valid q2a,
      ((vfb_ofRat_lt_iff q1 1).mpr hq1_lt1).1, ((vfb_ofRat_lt_iff 1 q2a).mpr h1_lt_q2a).1,
      (hRootIff 1).mpr (Or.inl rfl), fun r2 _ hle hr2 => ?_, Or.inr ?_⟩
    · rcases (hRootIff r2).mp hr2 with rfl | rfl
      · rfl
      · exact absurd ((CReal.ofRat_le_iff 2 q2a).mp hle) (by decide)
    · rw [vkalg_flint_poly_eval_rat_eq, vkalg_flint_poly_eval_rat_eq, ← CReal.ofRat_mul]
      exact (vfb_ofRat_lt_iff _ 0).mpr hNeg1
  have hIso2 : vkAlgIsoBracket vkAlgFlintDeg36Poly
      (vkAlgRatOfRat q2b) (vkAlgRatOfRat q3) (2 : CReal) := by
    unfold vkAlgIsoBracket; rw [vkAlgRatOfRat_toReal, vkAlgRatOfRat_toReal]
    refine ⟨vkAlgRatOfRat_valid q2b, vkAlgRatOfRat_valid q3,
      ((vfb_ofRat_lt_iff q2b 2).mpr hq2b_lt2).1, ((vfb_ofRat_lt_iff 2 q3).mpr h2_lt_q3).1,
      (hRootIff 2).mpr (Or.inr rfl), fun r2 hge _ hr2 => ?_, Or.inr ?_⟩
    · rcases (hRootIff r2).mp hr2 with rfl | rfl
      · exact absurd ((CReal.ofRat_le_iff q2b 1).mp hge) (by decide)
      · rfl
    · rw [vkalg_flint_poly_eval_rat_eq, vkalg_flint_poly_eval_rat_eq, ← CReal.ofRat_mul]
      exact (vfb_ofRat_lt_iff _ 0).mpr hNeg2
  exact ⟨hDeg, hGt, hCert, hBr.2.2.2.1, hIso1, hIso2⟩

/-! ## 6. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 vkAlgRatOfRat_valid
#assert_std3 vkAlgRatOfRat_toReal
#assert_std3 vkalg_flint_poly_eval_eq
#assert_std3 vkalg_flint_poly_eval_fst_eq
#assert_std3 vkalg_flint_poly_eval_rat_eq
#assert_std3 vkalg_flint_poly_eval_int_eq
#assert_std3 vkalg_flint_fmpq_poly_root_iff
#assert_std3 vkalg_flint_poly_norm_eq
#assert_std3 vkalg_flint_poly_deriv_eq
#assert_std3 vkalg_flint_poly_content_eq
#assert_std3 vkalg_flint_root_bridge_sound
#assert_std3 vkalg_flint_gcd_to_vkalg_gcd
#assert_std3 vkalg_flint_gcd_common_roots
#assert_std3 vkalg_flint_resultant_common_root_zero
#assert_std3 vkalg_flint_resultant_nonzero_disjoint
#assert_std3 vkalg_flint_root_isolation_exists_total
#assert_std3 vkalg_flint_root_bridge_total
#assert_std3 vkalg_flint_deg36_witness

end

end LeanQbe.T.Examples.BRep.Proofs
