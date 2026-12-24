/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Sturm, Algebraic-Real, Sylvester Resultant, & Cyclotomic Soundness
  (`BRep/Proofs/VKernelAlgMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `admit`, `0` ISA imports, `0` `Flint.Proofs.RealGrind`,
`0` `BRep.Proofs.CRealBridge`, `100%` `#assert_std3`) core algebraic geometry theorems:
1. Sturm's theorem over `CReal` (`vkAlg_sturm_sign_variation_sound`) + isolating bracket
   soundness (`vkAlg_algreal_refine_preserves_unique_root`, `vkAlg_algreal_cmp_exact`).
2. Bivariate Sylvester resultant projection (`vkAlg_resultant_vanishes_on_common_root`),
   exact curve-in-halfspace containment (`vkAlg_cert_curve_in_halfspace_sound`), and
   exact algebraic curve disjointness (`vkAlg_alg_curves_disjoint_sound`).
3. Exact Chebyshev & cyclotomic `SO(2)` polar-rotation identities
   (`vkAlg_cyclotomic_chebyshev_exact`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup (`0` `RealGrind`) -/

private noncomputable def vkM2PowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkM2PowNC x n

private noncomputable def vkM2ZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkM2PowNC x n
  | .negSucc n => (vkM2PowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkM2PowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkM2ZPowNC⟩

private theorem vkM2_zpow_neg (a : CReal) (n : Int) :
    vkM2ZPowNC a (-n) = (vkM2ZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkM2PowNC a (j + 1))).symm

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
  pow_succ a n := CReal.mul_comm a (vkM2PowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkM2PowNC a n)
  zpow_neg := vkM2_zpow_neg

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

/-! ## 1. Sturm's Theorem & Exact Isolating Bracket Soundness over `CReal` -/

private theorem vk_signVarAux_opp_triple (last s1 sm s2 : Int) (xs : List Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = -s1) (hsm : sm = 1 ∨ sm = -1 ∨ sm = 0) :
    vkAlgSignVarAux last (s1 :: sm :: s2 :: xs) =
      (if last ≠ 0 ∧ last * s1 < 0 then 1 else 0) + 1 + vkAlgSignVarAux s2 xs := by
  rcases hs1 with rfl | rfl <;> subst hs2 <;> rcases hsm with rfl | rfl | rfl <;>
    simp [vkAlgSignVarAux] <;> omega

private theorem vk_signVarAux_dup_head (s : Int) (hs : s = 1 ∨ s = -1) (xs : List Int) :
    vkAlgSignVarAux s (s :: xs) = vkAlgSignVarAux s xs := by
  rcases hs with rfl | rfl <;> simp [vkAlgSignVarAux]

private theorem vk_signVar_interior_stable (xs ys : List Int) (last : Int)
    (hlen : xs.length = ys.length)
    (hspec : ∀ i, i < xs.length →
      xs.getD i 0 = ys.getD i 0 ∨
      (0 < i ∧ i + 1 < xs.length ∧
       (xs.getD (i - 1) 0 = 1 ∨ xs.getD (i - 1) 0 = -1) ∧
       ys.getD (i - 1) 0 = xs.getD (i - 1) 0 ∧
       xs.getD (i + 1) 0 = -(xs.getD (i - 1) 0) ∧
       ys.getD (i + 1) 0 = xs.getD (i + 1) 0 ∧
       (xs.getD i 0 = 1 ∨ xs.getD i 0 = -1 ∨ xs.getD i 0 = 0) ∧
       (ys.getD i 0 = 1 ∨ ys.getD i 0 = -1 ∨ ys.getD i 0 = 0))) :
    vkAlgSignVarAux last xs = vkAlgSignVarAux last ys := by
  suffices ∀ n, ∀ (xs ys : List Int) (last : Int), xs.length ≤ n → xs.length = ys.length →
      (∀ i, i < xs.length →
        xs.getD i 0 = ys.getD i 0 ∨
        (0 < i ∧ i + 1 < xs.length ∧
         (xs.getD (i - 1) 0 = 1 ∨ xs.getD (i - 1) 0 = -1) ∧
         ys.getD (i - 1) 0 = xs.getD (i - 1) 0 ∧
         xs.getD (i + 1) 0 = -(xs.getD (i - 1) 0) ∧
         ys.getD (i + 1) 0 = xs.getD (i + 1) 0 ∧
         (xs.getD i 0 = 1 ∨ xs.getD i 0 = -1 ∨ xs.getD i 0 = 0) ∧
         (ys.getD i 0 = 1 ∨ ys.getD i 0 = -1 ∨ ys.getD i 0 = 0))) →
      vkAlgSignVarAux last xs = vkAlgSignVarAux last ys from
    this xs.length xs ys last (Nat.le_refl _) hlen hspec
  intro n
  induction n with
  | zero =>
    intro xs ys last hn hlen _
    cases xs with
    | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
    | cons _ _ => simp at hn
  | succ m ih =>
    intro xs ys last hn hlen hsp
    cases xs with
    | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
    | cons x0 xt =>
      cases ys with
      | nil => simp at hlen
      | cons y0 yt =>
        have hx0y0 : x0 = y0 := by
          rcases hsp 0 (Nat.zero_lt_succ _) with h | h
          · simpa using h
          · omega
        subst hx0y0
        cases xt with
        | nil =>
          cases yt with
          | nil => rfl
          | cons _ _ => simp at hlen
        | cons x1 xt1 =>
          cases yt with
          | nil => simp at hlen
          | cons y1 yt1 =>
            rcases hsp 1 (by simp) with h1eq | h1mid
            · simp only [List.getD_cons_succ, List.getD_cons_zero] at h1eq
              subst h1eq
              have hsub : ∀ i, i < (x1 :: xt1).length →
                  (x1 :: xt1).getD i 0 = (x1 :: yt1).getD i 0 ∨
                  (0 < i ∧ i + 1 < (x1 :: xt1).length ∧
                   ((x1 :: xt1).getD (i - 1) 0 = 1 ∨ (x1 :: xt1).getD (i - 1) 0 = -1) ∧
                   (x1 :: yt1).getD (i - 1) 0 = (x1 :: xt1).getD (i - 1) 0 ∧
                   (x1 :: xt1).getD (i + 1) 0 = -((x1 :: xt1).getD (i - 1) 0) ∧
                   (x1 :: yt1).getD (i + 1) 0 = (x1 :: xt1).getD (i + 1) 0 ∧
                   ((x1 :: xt1).getD i 0 = 1 ∨ (x1 :: xt1).getD i 0 = -1 ∨
                    (x1 :: xt1).getD i 0 = 0) ∧
                   ((x1 :: yt1).getD i 0 = 1 ∨ (x1 :: yt1).getD i 0 = -1 ∨
                    (x1 :: yt1).getD i 0 = 0)) := by
                intro i hi
                cases i with
                | zero => exact Or.inl rfl
                | succ j =>
                  rcases hsp (j + 2) (by simp at hi ⊢; omega) with h | h
                  · exact Or.inl (by simpa using h)
                  · right
                    refine ⟨Nat.zero_lt_succ j, by have := h.2.1; simp at this ⊢; omega,
                      ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · simpa using h.2.2.1
                    · simpa using h.2.2.2.1
                    · simpa using h.2.2.2.2.1
                    · simpa using h.2.2.2.2.2.1
                    · simpa using h.2.2.2.2.2.2.1
                    · simpa using h.2.2.2.2.2.2.2
              unfold vkAlgSignVarAux
              split
              · exact ih (x1 :: xt1) (x1 :: yt1) last (by simp at hn ⊢; omega)
                  (by simp at hlen ⊢; omega) hsub
              · dsimp only; congr 1
                exact ih (x1 :: xt1) (x1 :: yt1) x0 (by simp at hn ⊢; omega)
                  (by simp at hlen ⊢; omega) hsub
            · cases xt1 with
              | nil => simp at h1mid
              | cons x2 xt2 =>
                cases yt1 with
                | nil => simp at hlen
                | cons y2 yt2 =>
                  simp only [List.getD_cons_zero, List.getD_cons_succ] at h1mid
                  obtain ⟨_, _, hx0pm, _, hx2neg, hy2eq, hx1v, hy1v⟩ := h1mid
                  have hy2sym : x2 = y2 := hy2eq.symm
                  subst hy2sym
                  rw [vk_signVarAux_opp_triple last x0 x1 x2 xt2 hx0pm hx2neg hx1v,
                    vk_signVarAux_opp_triple last x0 y1 x2 yt2 hx0pm hx2neg hy1v]
                  congr 1
                  have hx2pm : x2 = 1 ∨ x2 = -1 := by
                    rw [hx2neg]; rcases hx0pm with h | h <;> rw [h] <;> simp
                  rw [← vk_signVarAux_dup_head x2 hx2pm xt2, ← vk_signVarAux_dup_head x2 hx2pm yt2]
                  exact ih (x2 :: xt2) (x2 :: yt2) x2 (by simp at hn ⊢; omega)
                    (by simp at hlen ⊢; omega)
                    (fun i hi => by
                      cases i with
                      | zero => exact Or.inl rfl
                      | succ j =>
                        rcases hsp (j + 3) (by simp at hi ⊢; omega) with h | h
                        · exact Or.inl (by simpa using h)
                        · right
                          refine ⟨Nat.zero_lt_succ j, by have := h.2.1; simp at this ⊢; omega,
                            ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simpa using h.2.2.1
                          · simpa using h.2.2.2.1
                          · simpa using h.2.2.2.2.1
                          · simpa using h.2.2.2.2.2.1
                          · simpa using h.2.2.2.2.2.2.1
                          · simpa using h.2.2.2.2.2.2.2)

private theorem vk_exists_rat_between {x y : CReal} (hxy : x < y) :
    ∃ q : Rat, x < CReal.ofRat q ∧ CReal.ofRat q < y := by
  have hnotle : ¬ (y ≤ x) := (vkAlg_lt_iff x y).mp hxy |>.2
  have hex : ∃ n : Nat, ¬ (y ≤ x + CReal.ofRat ((4 : Rat) * twoPowInv n)) := by
    apply Classical.byContradiction; intro hall
    apply hnotle
    exact CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n =>
      Classical.byContradiction fun hn => hall ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hex
  have hlt4 : x + CReal.ofRat ((4 : Rat) * twoPowInv n) < y :=
    (vkAlg_lt_iff _ _).mpr ⟨(CReal.le_total _ _).resolve_left hn, fun h => hn h⟩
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
      (vkAlg_ofRat_lt_iff _ _).mpr (by dsimp [q]; grind)
    exact (vkAlg_lt_iff _ _).mpr ⟨CReal.le_trans h1 h2.1, fun h =>
      (vkAlg_lt_iff _ _).mp h2 |>.2 (CReal.le_trans h h1)⟩
  · have h1 : CReal.ofRat (u.approx n - twoPowInv n) ≤ x := huball.1
    have h2 : q = (u.approx n - twoPowInv n) + (3 : Rat) * twoPowInv n := by dsimp [q]; grind
    have h3 : CReal.ofRat q ≤ x + CReal.ofRat ((3 : Rat) * twoPowInv n) := by
      rw [h2, CReal.ofRat_add]; exact CReal.add_le_add_right _ h1
    have h4 : CReal.ofRat ((3 : Rat) * twoPowInv n) < CReal.ofRat ((4 : Rat) * twoPowInv n) :=
      (vkAlg_ofRat_lt_iff _ _).mpr (by grind)
    have h5 : x + CReal.ofRat ((3 : Rat) * twoPowInv n) <
        x + CReal.ofRat ((4 : Rat) * twoPowInv n) := by grind
    exact (vkAlg_lt_iff _ _).mpr ⟨CReal.le_trans h3 (CReal.le_trans h5.1 hlt4.1), fun h =>
      (vkAlg_lt_iff _ _).mp hlt4 |>.2 (CReal.le_trans h (CReal.le_trans h3 h5.1))⟩

private theorem vk_poly_ivt_creal (p : List Int) {x y : CReal} (hxy : x < y)
    (hsign : (vkAlgEvalPoly1Real p x < (0 : CReal) ∧ (0 : CReal) < vkAlgEvalPoly1Real p y) ∨
      ((0 : CReal) < vkAlgEvalPoly1Real p x ∧ vkAlgEvalPoly1Real p y < (0 : CReal))) :
    ∃ r : CReal, x < r ∧ r < y ∧ vkAlgEvalPoly1Real p r = (0 : CReal) := by
  haveI := Classical.propDecidable
  have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  have hmid : x < (x + y) / (2 : CReal) ∧ (x + y) / (2 : CReal) < y := by
    refine ⟨?_, ?_⟩
    · have h1 : x * (2 : CReal) < x + y := by grind
      have h2 := vkAlg_mul_lt_of_pos_right h1 (vkAlg_inv_pos vkAlg_zero_lt_two)
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    · have h1 : x + y < y * (2 : CReal) := by grind
      have h2 := vkAlg_mul_lt_of_pos_right h1 (vkAlg_inv_pos vkAlg_zero_lt_two)
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  rcases hsign with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
  · obtain ⟨δ1, hδ1p, hδ1⟩ := vkAlg_evalPoly1Real_cont p x (-vkAlgEvalPoly1Real p x) (by grind)
    obtain ⟨δ2, hδ2p, hδ2⟩ := vkAlg_evalPoly1Real_cont p y (vkAlgEvalPoly1Real p y) hpos
    let hi1 : CReal := if x + δ1 < (x + y) / (2 : CReal) then x + δ1 else (x + y) / (2 : CReal)
    have hxlt1 : x < hi1 := by dsimp [hi1]; split <;> grind
    obtain ⟨q1, hq1a, hq1b⟩ := vk_exists_rat_between hxlt1
    let lo2 : CReal := if (x + y) / (2 : CReal) < y - δ2 then y - δ2 else (x + y) / (2 : CReal)
    have hlt2y : lo2 < y := by dsimp [lo2]; split <;> grind
    obtain ⟨q2, hq2a, hq2b⟩ := vk_exists_rat_between hlt2y
    have hq1lt2 : q1 < q2 := (vkAlg_ofRat_lt_iff q1 q2).mp (by
      have h1 : hi1 ≤ (x + y) / (2 : CReal) := by dsimp [hi1]; split <;> grind
      have h2 : (x + y) / (2 : CReal) ≤ lo2 := by dsimp [lo2]; split <;> grind
      grind)
    have hfq1 : vkAlgEvalPoly1Real p (CReal.ofRat q1) ≤ (0 : CReal) := by
      have h1 : hi1 ≤ x + δ1 := by dsimp [hi1]; split <;> grind
      have hb := hδ1 (CReal.ofRat q1) (by grind) (by grind); grind
    have hfq2 : (0 : CReal) ≤ vkAlgEvalPoly1Real p (CReal.ofRat q2) := by
      have h2 : y - δ2 ≤ lo2 := by dsimp [lo2]; split <;> grind
      have hb := hδ2 (CReal.ofRat q2) (by grind) (by grind); grind
    obtain ⟨r, hr1, hr2, hr0⟩ := vkAlg_poly_ivt_rat p hq1lt2 hfq1 hfq2
    exact ⟨r, by grind, by grind, hr0⟩
  · obtain ⟨δ1, hδ1p, hδ1⟩ := vkAlg_evalPoly1Real_cont p x (vkAlgEvalPoly1Real p x) hpos
    obtain ⟨δ2, hδ2p, hδ2⟩ := vkAlg_evalPoly1Real_cont p y (-vkAlgEvalPoly1Real p y) (by grind)
    let hi1 : CReal := if x + δ1 < (x + y) / (2 : CReal) then x + δ1 else (x + y) / (2 : CReal)
    have hxlt1 : x < hi1 := by dsimp [hi1]; split <;> grind
    obtain ⟨q1, hq1a, hq1b⟩ := vk_exists_rat_between hxlt1
    let lo2 : CReal := if (x + y) / (2 : CReal) < y - δ2 then y - δ2 else (x + y) / (2 : CReal)
    have hlt2y : lo2 < y := by dsimp [lo2]; split <;> grind
    obtain ⟨q2, hq2a, hq2b⟩ := vk_exists_rat_between hlt2y
    have hq1lt2 : q1 < q2 := (vkAlg_ofRat_lt_iff q1 q2).mp (by
      have h1 : hi1 ≤ (x + y) / (2 : CReal) := by dsimp [hi1]; split <;> grind
      have h2 : (x + y) / (2 : CReal) ≤ lo2 := by dsimp [lo2]; split <;> grind
      grind)
    have hfq1 : vkAlgEvalPoly1Real (vkAlgPoly1Neg p) (CReal.ofRat q1) ≤ (0 : CReal) := by
      have h1 : hi1 ≤ x + δ1 := by dsimp [hi1]; split <;> grind
      have hb := hδ1 (CReal.ofRat q1) (by grind) (by grind)
      rw [vkAlgEvalPoly1Real_neg]; grind
    have hfq2 : (0 : CReal) ≤ vkAlgEvalPoly1Real (vkAlgPoly1Neg p) (CReal.ofRat q2) := by
      have h2 : y - δ2 ≤ lo2 := by dsimp [lo2]; split <;> grind
      have hb := hδ2 (CReal.ofRat q2) (by grind) (by grind)
      rw [vkAlgEvalPoly1Real_neg]; grind
    obtain ⟨r, hr1, hr2, hr0⟩ := vkAlg_poly_ivt_rat (vkAlgPoly1Neg p) hq1lt2 hfq1 hfq2
    rw [vkAlgEvalPoly1Real_neg] at hr0
    exact ⟨r, by grind, by grind, by grind⟩

public theorem vkAlg_poly_ivt_creal (p : List Int) {x y : CReal} (hxy : x < y)
    (hsign : (vkAlgEvalPoly1Real p x < (0 : CReal) ∧ (0 : CReal) < vkAlgEvalPoly1Real p y) ∨
      ((0 : CReal) < vkAlgEvalPoly1Real p x ∧ vkAlgEvalPoly1Real p y < (0 : CReal))) :
    ∃ r : CReal, x < r ∧ r < y ∧ vkAlgEvalPoly1Real p r = (0 : CReal) :=
  vk_poly_ivt_creal p hxy hsign

private theorem vk_poly_roots_finite (p : List Int) (hne : vkAlgPoly1Norm p ≠ []) (a b : CReal) :
    ∃ rs : List CReal, ∀ r : CReal, a < r → r < b → vkAlgEvalPoly1Real p r = 0 → r ∈ rs := by
  let p' := vkAlgPoly1Norm p
  have hp'ne : p' ≠ [] := hne
  have hlastNe : p'.getLast hp'ne ≠ 0 := by
    have haux : ∀ l : List Int, (h : (l.dropWhile (· == 0)).reverse ≠ []) →
        (l.dropWhile (· == 0)).reverse.getLast h ≠ 0 := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons c cs ih =>
        intro h
        by_cases hz : (c == 0) = true
        · simp only [List.dropWhile_cons, hz, ↓reduceIte] at h ⊢; exact ih h
        · have hne0 : c ≠ 0 := fun hc0 => hz (by rw [hc0]; decide)
          have hdw : List.dropWhile (fun x => x == 0) (c :: cs) = c :: cs := by simp [hz]
          have hrev : (List.dropWhile (fun x => x == 0) (c :: cs)).reverse = cs.reverse ++ [c] := by
            rw [hdw, List.reverse_cons]
          have hgl : (List.dropWhile (fun x => x == 0) (c :: cs)).reverse.getLast h = c := by
            rw [List.getLast_eq_getElem]
            have h1 : (List.dropWhile (fun x => x == 0) (c :: cs)).reverse.length =
                cs.reverse.length + 1 := by rw [hrev]; simp
            have h2 := congrArg (fun l => l.getD cs.reverse.length 0) hrev
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [h1]; omega : cs.reverse.length < _),
              Option.getD_some, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero] at h2
            simpa [h1] using h2
          rwa [hgl]
    exact haux p.reverse hp'ne
  let rp : List CReal := p'.map fun (c : Int) => CReal.ofRat (c : Rat)
  have hrpLen : rp.length = p'.length := List.length_map ..
  have hrpNotAll0 : ∃ c ∈ rp, c ≠ (0 : CReal) := by
    refine ⟨CReal.ofRat (p'.getLast hp'ne : Rat), ?_, vkAlg_ofInt_ne_zero hlastNe⟩
    exact List.mem_map.mpr ⟨p'.getLast hp'ne, List.getLast_mem hp'ne, rfl⟩
  have hmax : ∀ rs : List CReal, PairwiseNe rs →
      (∀ r ∈ rs, a < r ∧ r < b ∧ vkAlgEvalPoly1Real p r = 0) → rs.length ≤ p'.length := by
    intro rs hpw hmem
    apply Classical.byContradiction; intro hgt
    have hlenLe : rp.length ≤ rs.length := by omega
    have hall0 := vkEvalRealPoly_eq_zero_of_too_many_roots rp rs hpw hlenLe
      (fun r hr => by
        rw [← vkAlg_eval_eq_evalRealPoly, vkAlgEvalPoly1Real_norm]
        exact (hmem r hr).2.2)
    obtain ⟨c, hcm, hcne⟩ := hrpNotAll0
    exact hcne (hall0 c hcm)
  let P : Nat → Prop := fun k =>
    ∃ rs : List CReal, rs.length = k ∧ PairwiseNe rs ∧
      ∀ r ∈ rs, a < r ∧ r < b ∧ vkAlgEvalPoly1Real p r = 0
  have hmaxK : ∀ m, (∃ k ≤ m, P k) → ∃ k ≤ m, P k ∧ ∀ j, k < j → j ≤ m → ¬ P j := by
    intro m; induction m with
    | zero =>
      rintro ⟨k, hk, hPk⟩; exact ⟨0, Nat.le_refl 0, by rw [Nat.le_zero.mp hk] at hPk; exact hPk,
        fun j hj1 hj2 => by omega⟩
    | succ u ih =>
      intro hex
      by_cases hPu1 : P (u + 1)
      · exact ⟨u + 1, Nat.le_refl _, hPu1, fun j hj1 hj2 => by omega⟩
      · obtain ⟨k, hk, hPk⟩ := hex
        have hku : k ≤ u := by
          rcases Nat.lt_or_eq_of_le hk with hlt | rfl
          · exact Nat.le_of_lt_succ hlt
          · exact absurd hPk hPu1
        obtain ⟨k', hk', hPk', hmax'⟩ := ih ⟨k, hku, hPk⟩
        exact ⟨k', Nat.le_succ_of_le hk', hPk', fun j hj1 hj2 => by
          rcases Nat.lt_or_eq_of_le hj2 with hlt | rfl
          · exact hmax' j hj1 (Nat.le_of_lt_succ hlt)
          · exact hPu1⟩
  obtain ⟨k, _, ⟨rs, hrsLen, hpw, hmem⟩, hmaxP⟩ :=
    hmaxK p'.length ⟨0, Nat.zero_le _, [], rfl, trivial, fun _ h => by simp at h⟩
  refine ⟨rs, fun r hr1 hr2 hr0 => Classical.byContradiction fun hnotin => ?_⟩
  have hpw' : PairwiseNe (r :: rs) := ⟨fun y hy hry => hnotin (hry ▸ hy), hpw⟩
  have hmem' : ∀ z ∈ r :: rs, a < z ∧ z < b ∧ vkAlgEvalPoly1Real p z = 0 := by
    intro z hz; rcases List.mem_cons.mp hz with rfl | hzr
    · exact ⟨hr1, hr2, hr0⟩
    · exact hmem z hzr
  have hlen' : (r :: rs).length ≤ p'.length := hmax (r :: rs) hpw' hmem'
  exact hmaxP (k + 1) (Nat.lt_succ_self k) (by simp at hlen'; omega) ⟨r :: rs, by simp [hrsLen],
    hpw', hmem'⟩

private noncomputable def vkInsertSorted (x : CReal) : List CReal → List CReal
  | [] => [x]
  | y :: ys =>
    haveI := Classical.propDecidable
    if x < y then x :: y :: ys else if x = y then y :: ys else y :: vkInsertSorted x ys

private theorem vkInsertSorted_mem (x : CReal) (l : List CReal) (z : CReal) :
    z ∈ vkInsertSorted x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [vkInsertSorted]
  | cons y ys ih =>
    unfold vkInsertSorted
    split
    · simp [List.mem_cons]
    · split
      · rename_i hxy; subst hxy; simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl
          exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl
          exact Or.inr (Or.inr h)

private theorem vkInsertSorted_pw (x : CReal) (l : List CReal) (hpw : List.Pairwise (· < ·) l) :
    List.Pairwise (· < ·) (vkInsertSorted x l) := by
  induction hpw with
  | nil => simp [vkInsertSorted]
  | @cons y ys hy hys ih =>
    unfold vkInsertSorted
    split
    · rename_i hxy
      exact List.Pairwise.cons (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hxy
        · exact (vkAlg_lt_iff _ _).mpr ⟨CReal.le_trans hxy.1 (hy z hzs).1, fun h =>
            (vkAlg_lt_iff _ _).mp hxy |>.2 (CReal.le_trans (hy z hzs).1 h)⟩)
        (List.Pairwise.cons hy hys)
    · split
      · exact List.Pairwise.cons hy hys
      · rename_i hnlt hne
        have hyx : y < x := by
          rcases CReal.le_total x y with hxy | hyx
          · exact absurd ⟨hxy, hne⟩ hnlt
          · exact ⟨hyx, Ne.symm hne⟩
        exact List.Pairwise.cons (fun z hz => by
          rcases (vkInsertSorted_mem x ys z).mp hz with rfl | hzs
          · exact hyx
          · exact hy z hzs) ih

private theorem vk_chain_roots_sorted (chain : List (List Int)) (a b : CReal) :
    ∃ crit : List CReal,
      (∀ x ∈ crit, a < x ∧ x < b) ∧
      List.Pairwise (· < ·) crit ∧
      (∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r : CReal, a < r → r < b →
        vkAlgEvalPoly1Real p r = 0 → r ∈ crit) := by
  have hcollect : ∀ l : List (List Int),
      ∃ rs : List CReal, ∀ p ∈ l, vkAlgPoly1Norm p ≠ [] → ∀ r : CReal, a < r → r < b →
        vkAlgEvalPoly1Real p r = 0 → r ∈ rs := by
    intro l; induction l with
    | nil => exact ⟨[], fun _ h => by simp at h⟩
    | cons p ps ih =>
      obtain ⟨rs, hrs⟩ := ih
      by_cases hne : vkAlgPoly1Norm p ≠ []
      · obtain ⟨rp, hrp⟩ := vk_poly_roots_finite p hne a b
        refine ⟨rp ++ rs, fun q hq hqne r hr1 hr2 hr0 => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact List.mem_append_left _ (hrp r hr1 hr2 hr0)
        · exact List.mem_append_right _ (hrs q hqs hqne r hr1 hr2 hr0)
      · refine ⟨rs, fun q hq hqne r hr1 hr2 hr0 => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact absurd hqne hne
        · exact hrs q hqs hqne r hr1 hr2 hr0
  obtain ⟨raw, hraw⟩ := hcollect chain
  have hsort : ∀ l : List CReal,
      ∃ s : List CReal, (∀ z ∈ s, a < z ∧ z < b) ∧ List.Pairwise (· < ·) s ∧
        (∀ z ∈ l, a < z → z < b → z ∈ s) := by
    intro l; induction l with
    | nil => exact ⟨[], fun _ h => by simp at h, List.Pairwise.nil, fun _ h => by simp at h⟩
    | cons x xs ih =>
      obtain ⟨s, hsab, hspw, hsin⟩ := ih
      by_cases hx : a < x ∧ x < b
      · refine ⟨vkInsertSorted x s, fun z hz => ?_, vkInsertSorted_pw x s hspw,
          fun z hz hza hzb => ?_⟩
        · rcases (vkInsertSorted_mem x s z).mp hz with rfl | hzs
          · exact hx
          · exact hsab z hzs
        · rw [vkInsertSorted_mem]
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact Or.inl rfl
          · exact Or.inr (hsin z hzs hza hzb)
      · refine ⟨s, hsab, hspw, fun z hz hza hzb => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact absurd ⟨hza, hzb⟩ hx
        · exact hsin z hzs hza hzb
  obtain ⟨crit, hcab, hcpw, hcin⟩ := hsort raw
  exact ⟨crit, hcab, hcpw, fun p hp hpne r hr1 hr2 hr0 =>
    hcin r (hraw p hp hpne r hr1 hr2 hr0) hr1 hr2⟩

private theorem vk_realSign_eq_of_pos {x : CReal} (h : (0 : CReal) < x) : vkAlgRealSign x = 1 := by
  unfold vkAlgRealSign; simp [h]

private theorem vk_realSign_eq_of_neg {x : CReal} (h : x < (0 : CReal)) : vkAlgRealSign x = -1 := by
  have hnp : ¬ (0 : CReal) < x := fun hp => (vkAlg_lt_iff _ _).mp h |>.2 hp.1
  unfold vkAlgRealSign; simp [hnp, h]

private theorem vk_realSign_eq_zero {x : CReal} (h : x = (0 : CReal)) : vkAlgRealSign x = 0 := by
  subst h; unfold vkAlgRealSign
  have h0 : ¬ (0 : CReal) < (0 : CReal) := fun h => h.2 rfl
  simp [h0]

private theorem vk_realSign_trichotomy (x : CReal) :
    vkAlgRealSign x = 1 ∨ vkAlgRealSign x = -1 ∨ vkAlgRealSign x = 0 := by
  unfold vkAlgRealSign; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem vk_realSign_mul_neg {x y : CReal} (h : x * y < (0 : CReal)) :
    (vkAlgRealSign x = 1 ∨ vkAlgRealSign x = -1) ∧ vkAlgRealSign y = -vkAlgRealSign x := by
  have hxne : x ≠ 0 := fun h0 => by rw [h0, CReal.zero_mul] at h; exact h.2 rfl
  have hyne : y ≠ 0 := fun h0 => by rw [h0, CReal.mul_zero] at h; exact h.2 rfl
  rcases CReal.le_total 0 x with hx | hx
  · have hxp : (0 : CReal) < x := ⟨hx, hxne.symm⟩
    have hyn : y < (0 : CReal) := by
      rcases CReal.le_total 0 y with hy | hy
      · exfalso
        have := CReal.mul_le_mul_of_nonneg_left hy hx; rw [CReal.mul_zero] at this
        exact (vkAlg_lt_iff _ 0).mp h |>.2 this
      · exact ⟨hy, hyne⟩
    rw [vk_realSign_eq_of_pos hxp, vk_realSign_eq_of_neg hyn]; exact ⟨Or.inl rfl, rfl⟩
  · have hxn : x < (0 : CReal) := ⟨hx, hxne⟩
    have hyp : (0 : CReal) < y := by
      rcases CReal.le_total 0 y with hy | hy
      · exact ⟨hy, hyne.symm⟩
      · exfalso
        have h1 := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ -y)
          (by grind : (0 : CReal) ≤ -x)
        rw [CReal.mul_zero] at h1
        have heq : (-x) * (-y) = x * y := by grind
        rw [heq] at h1; exact (vkAlg_lt_iff _ 0).mp h |>.2 h1
    rw [vk_realSign_eq_of_neg hxn, vk_realSign_eq_of_pos hyp]; exact ⟨Or.inr rfl, rfl⟩

private theorem vk_realSign_mul_pos {x y : CReal} (h : (0 : CReal) < x * y) :
    (vkAlgRealSign x = 1 ∨ vkAlgRealSign x = -1) ∧ vkAlgRealSign y = vkAlgRealSign x := by
  have hneg : x * (-y) < (0 : CReal) := by rw [CReal.mul_neg]; grind
  have ⟨hx, hny⟩ := vk_realSign_mul_neg hneg
  refine ⟨hx, ?_⟩
  have hnegS : vkAlgRealSign (-y) = -vkAlgRealSign y := by
    rcases CReal.le_total 0 y with hy | hy
    · by_cases hy0 : y = 0
      · subst hy0; rw [CReal.neg_zero, vk_realSign_eq_zero rfl]; rfl
      · rw [vk_realSign_eq_of_pos ⟨hy, Ne.symm hy0⟩,
          vk_realSign_eq_of_neg (by grind : -y < (0 : CReal))]
    · by_cases hy0 : y = 0
      · subst hy0; rw [CReal.neg_zero, vk_realSign_eq_zero rfl]; rfl
      · rw [vk_realSign_eq_of_neg ⟨hy, hy0⟩,
          vk_realSign_eq_of_pos (by grind : (0 : CReal) < -y)]; rfl
  rw [hnegS] at hny; omega

private theorem vk_chain_nonzero_nbhd (chain : List (List Int)) (r : CReal) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ p ∈ chain, vkAlgEvalPoly1Real p r ≠ (0 : CReal) →
      ∀ t : CReal, r - δ < t → t < r + δ →
        vkAlgRealSign (vkAlgEvalPoly1Real p t) = vkAlgRealSign (vkAlgEvalPoly1Real p r) := by
  induction chain with
  | nil => exact ⟨(1 : CReal), vkAlg_zero_lt_one, fun _ h => by simp at h⟩
  | cons p ps ih =>
    obtain ⟨δ1, hδ1p, hδ1⟩ := ih
    by_cases hp0 : vkAlgEvalPoly1Real p r = (0 : CReal)
    · refine ⟨δ1, hδ1p, fun q hq hqne t ht1 ht2 => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqs
      · exact absurd hp0 hqne
      · exact hδ1 q hqs hqne t ht1 ht2
    · haveI := Classical.propDecidable
      let eps : CReal := if (0 : CReal) < vkAlgEvalPoly1Real p r
        then vkAlgEvalPoly1Real p r else -vkAlgEvalPoly1Real p r
      have hepsPos : (0 : CReal) < eps := by
        dsimp [eps]; split
        · assumption
        · rename_i hnp
          rcases CReal.le_total 0 (vkAlgEvalPoly1Real p r) with h | h
          · exact absurd ⟨h, Ne.symm hp0⟩ hnp
          · exact (vkAlg_lt_iff _ _).mpr ⟨by grind, fun h0 => hp0 (by grind)⟩
      obtain ⟨δ2, hδ2p, hδ2⟩ := vkAlg_evalPoly1Real_cont p r eps hepsPos
      let δ : CReal := if δ1 < δ2 then δ1 else δ2
      have hδp : (0 : CReal) < δ := by dsimp [δ]; split <;> assumption
      have hδle1 : δ ≤ δ1 := by dsimp [δ]; split <;> grind
      have hδle2 : δ ≤ δ2 := by dsimp [δ]; split <;> grind
      refine ⟨δ, hδp, fun q hq hqne t ht1 ht2 => ?_⟩
      rcases List.mem_cons.mp hq with hqp | hqs
      · subst hqp
        have hqt := hδ2 t (by grind) (by grind)
        rcases CReal.le_total 0 (vkAlgEvalPoly1Real q r) with h | h
        · have hpos : (0 : CReal) < vkAlgEvalPoly1Real q r := ⟨h, Ne.symm hp0⟩
          have heq : eps = vkAlgEvalPoly1Real q r := by dsimp [eps]; simp [hpos]
          rw [heq] at hqt
          rw [vk_realSign_eq_of_pos (by grind : (0 : CReal) < vkAlgEvalPoly1Real q t),
            vk_realSign_eq_of_pos hpos]
        · have hneg : vkAlgEvalPoly1Real q r < (0 : CReal) := ⟨h, hp0⟩
          have hnp : ¬ (0 : CReal) < vkAlgEvalPoly1Real q r :=
            fun h' => (vkAlg_lt_iff _ _).mp hneg |>.2 h'.1
          have heq : eps = -vkAlgEvalPoly1Real q r := by dsimp [eps]; simp [hnp]
          rw [heq] at hqt
          rw [vk_realSign_eq_of_neg (by grind : vkAlgEvalPoly1Real q t < (0 : CReal)),
            vk_realSign_eq_of_neg hneg]
      · exact hδ1 q hqs hqne t (by grind) (by grind)

private theorem vk_getLastD_eq {α : Type} (l : List α) (d : α) (h : 0 < l.length) :
    l.getLastD d = l[l.length - 1]'(by omega) := by
  induction l generalizing d with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      change (b :: tail).getLastD a = (a :: b :: tail)[(a :: b :: tail).length - 1]
      rw [ih a (Nat.zero_lt_succ _)]; rfl

private noncomputable def vkMinReal (a b : CReal) : CReal :=
  haveI := Classical.propDecidable
  if a < b then a else b

private theorem vkMinReal_props (a b : CReal) :
    vkMinReal a b ≤ a ∧ vkMinReal a b ≤ b ∧
    ((0 : CReal) < a → (0 : CReal) < b → (0 : CReal) < vkMinReal a b) := by
  unfold vkMinReal; split <;> exact ⟨by grind, by grind, fun ha hb => by assumption⟩

private theorem vk_chainVar_local (chain : List (List Int)) {a b r : CReal}
    (hvalid : vkAlgSturmChainValidOn chain a b) (hr1 : a ≤ r) (hr2 : r ≤ b) :
    ∃ δ : CReal, (0 : CReal) < δ ∧
      (∀ t : CReal, r < t → t < r + δ → vkAlgChainVarReal chain t = vkAlgChainVarReal chain r) ∧
      (∀ t : CReal, r - δ < t → t < r →
        vkAlgChainVarReal chain t = vkAlgChainVarReal chain r +
          (haveI := Classical.propDecidable
           if vkAlgEvalPoly1Real (chain.getD 0 []) r = (0 : CReal) then 1 else 0)) := by
  obtain ⟨hlen2, hlastNe, hinter, hhead0⟩ := hvalid
  obtain ⟨δ1, hδ1p, hδ1⟩ := vk_chain_nonzero_nbhd chain r
  by_cases hs0r : vkAlgEvalPoly1Real (chain.getD 0 []) r = (0 : CReal)
  · obtain ⟨hs1ne, δ2, hδ2p, hleft, hright⟩ := hhead0 r hr1 hr2 hs0r
    let δ : CReal := vkMinReal δ1 δ2
    have ⟨hδle1, hδle2, hδmp⟩ := vkMinReal_props δ1 δ2
    have hδp : (0 : CReal) < δ := hδmp hδ1p hδ2p
    cases hc : chain with
    | nil => simp [hc] at hlen2
    | cons s0 rest =>
      cases rest with
      | nil => simp [hc] at hlen2
      | cons s1 tail =>
        rw [hc] at hs0r hs1ne hleft hright hlen2 hlastNe hinter
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hs0r hs1ne hleft hright
        have htailEq : ∀ t, r - δ < t → t < r + δ → ∀ last,
            vkAlgSignVarAux last ((s1 :: tail).map fun p =>
              vkAlgRealSign (vkAlgEvalPoly1Real p t)) =
            vkAlgSignVarAux last ((s1 :: tail).map fun p =>
              vkAlgRealSign (vkAlgEvalPoly1Real p r)) := by
          intro t ht1 ht2 last
          apply vk_signVar_interior_stable
          · simp
          · intro i hi
            simp only [List.length_map] at hi
            have hgetM : ∀ (f : List Int → Int) (k : Nat) (hk : k < (s1 :: tail).length),
                ((s1 :: tail).map f).getD k 0 = f ((s1 :: tail)[k]'hk) := by
              intro f k hk
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_map]; exact hk),
                Option.getD_some, List.getElem_map]
            rw [hgetM _ i hi, hgetM _ i hi]
            let p := (s1 :: tail)[i]'hi
            have hpMem : p ∈ s0 :: s1 :: tail := List.mem_cons_of_mem s0 (List.getElem_mem hi)
            by_cases hpr : vkAlgEvalPoly1Real p r = (0 : CReal)
            · have hiPos : 0 < i := by
                cases i with
                | zero => exact absurd hpr hs1ne
                | succ _ => exact Nat.zero_lt_succ _
              have hiLast : i + 1 < (s1 :: tail).length := by
                apply Classical.byContradiction; intro hge
                have hidx : i = tail.length := by simp at hi hge ⊢; omega
                have hlastEq : (s0 :: s1 :: tail).getLastD [] = p := by
                  rw [vk_getLastD_eq (s0 :: s1 :: tail) [] (by simp)]
                  simp [p, hidx]
                exact hlastNe r hr1 hr2 (hlastEq.symm ▸ hpr)
              have hmulNeg := hinter i (by simp at hiLast ⊢; omega) r hr1 hr2 (by
                have hge1 : (s0 :: s1 :: tail).getD (i + 1) [] = p := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hi ⊢; omega),
                    Option.getD_some]; simp [p]
                rwa [hge1])
              have hprevEq : (s0 :: s1 :: tail).getD i [] = (s1 :: tail)[i - 1]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hi ⊢; omega),
                  Option.getD_some]
                cases i with | zero => omega | succ j => simp
              have hnextEq : (s0 :: s1 :: tail).getD (i + 2) [] = (s1 :: tail)[i + 1]'hiLast := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simp at hiLast ⊢; omega), Option.getD_some]; simp
              rw [hprevEq, hnextEq] at hmulNeg
              have hpm := vk_realSign_mul_neg hmulNeg
              have hprevNe : vkAlgEvalPoly1Real ((s1 :: tail)[i - 1]'(by omega)) r ≠ 0 :=
                fun h0 => by rw [h0, CReal.zero_mul] at hmulNeg; exact hmulNeg.2 rfl
              have hnextNe : vkAlgEvalPoly1Real ((s1 :: tail)[i + 1]'hiLast) r ≠ 0 :=
                fun h0 => by rw [h0, CReal.mul_zero] at hmulNeg; exact hmulNeg.2 rfl
              have hpm1 : (s1 :: tail)[i - 1]'(by omega) ∈ chain :=
                hc ▸ List.mem_cons_of_mem s0 (List.getElem_mem (by omega))
              have hpm2 : (s1 :: tail)[i + 1]'hiLast ∈ chain :=
                hc ▸ List.mem_cons_of_mem s0 (List.getElem_mem hiLast)
              have hprevSt := hδ1 _ hpm1 hprevNe t (by grind) (by grind)
              have hnextSt := hδ1 _ hpm2 hnextNe t (by grind) (by grind)
              right
              refine ⟨hiPos, by rw [List.length_map]; exact hiLast, ?_, ?_, ?_, ?_,
                vk_realSign_trichotomy _, vk_realSign_trichotomy _⟩
              · rw [hgetM _ (i - 1) (by omega), hprevSt]; exact hpm.1
              · rw [hgetM _ (i - 1) (by omega), hgetM _ (i - 1) (by omega), hprevSt]
              · rw [hgetM _ (i + 1) hiLast, hgetM _ (i - 1) (by omega), hprevSt, hnextSt]
                exact hpm.2
              · rw [hgetM _ (i + 1) hiLast, hgetM _ (i + 1) hiLast, hnextSt]
            · exact Or.inl (hδ1 p (hc ▸ hpMem) hpr t (by grind) (by grind))
        have hs1St : ∀ t, r - δ < t → t < r + δ →
            vkAlgRealSign (vkAlgEvalPoly1Real s1 t) = vkAlgRealSign (vkAlgEvalPoly1Real s1 r) :=
          fun t ht1 ht2 => hδ1 s1 (by rw [hc]; simp) hs1ne t (by grind) (by grind)
        refine ⟨δ, hδp, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
        · unfold vkAlgChainVarReal vkAlgSignVar
          have hpos := hright t ht1 (by grind)
          have ⟨hs0pm, hs1eq⟩ := vk_realSign_mul_pos hpos
          have hrRHS : vkAlgSignVarAux 0
              ((s0 :: s1 :: tail).map fun p => vkAlgRealSign (vkAlgEvalPoly1Real p r)) =
              vkAlgSignVarAux 0
                ((s1 :: tail).map fun p => vkAlgRealSign (vkAlgEvalPoly1Real p r)) := by
            simp only [List.map_cons, vk_realSign_eq_zero hs0r]; rfl
          rw [hrRHS, ← htailEq t (by grind) ht2 0]
          rw [List.map_cons, List.map_cons, hs1St t (by grind) ht2, hs1eq]
          rcases hs0pm with h | h <;> rw [h] <;> simp [vkAlgSignVarAux]
        · unfold vkAlgChainVarReal vkAlgSignVar
          simp only [List.getD_cons_zero, hs0r, ↓reduceIte]
          have hneg := hleft t (by grind) ht2
          have ⟨hs0pm, hs1neg⟩ := vk_realSign_mul_neg hneg
          have hrRHS : vkAlgSignVarAux 0
              ((s0 :: s1 :: tail).map fun p => vkAlgRealSign (vkAlgEvalPoly1Real p r)) =
              vkAlgSignVarAux 0
                ((s1 :: tail).map fun p => vkAlgRealSign (vkAlgEvalPoly1Real p r)) := by
            simp only [List.map_cons, vk_realSign_eq_zero hs0r]; rfl
          rw [hrRHS, ← htailEq t (by grind) (by grind) 0]
          rw [List.map_cons, List.map_cons, hs1St t (by grind) (by grind), hs1neg]
          rcases hs0pm with h | h <;> rw [h] <;> simp [vkAlgSignVarAux] <;> omega
  · have hconst : ∀ t, r - δ1 < t → t < r + δ1 →
        vkAlgChainVarReal chain t = vkAlgChainVarReal chain r := by
      intro t ht1 ht2
      unfold vkAlgChainVarReal vkAlgSignVar
      apply vk_signVar_interior_stable
      · simp
      · intro i hi
        simp only [List.length_map] at hi
        have hgetM : ∀ (f : List Int → Int) (k : Nat) (hk : k < chain.length),
            (chain.map f).getD k 0 = f (chain[k]'hk) := by
          intro f k hk
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]),
            Option.getD_some, List.getElem_map]
        rw [hgetM _ i hi, hgetM _ i hi]
        let p := chain[i]'hi
        have hpMem : p ∈ chain := List.getElem_mem hi
        by_cases hpr : vkAlgEvalPoly1Real p r = (0 : CReal)
        · have hiPos : 0 < i := by
            cases i with
            | zero =>
              exfalso; apply hs0r
              have : chain.getD 0 [] = p := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              rwa [this]
            | succ _ => exact Nat.zero_lt_succ _
          have hiLast : i + 1 < chain.length := by
            apply Classical.byContradiction; intro hge
            have hlastEq : chain.getLastD [] = p := by
              rw [vk_getLastD_eq _ _ (by omega)]
              have : chain.length - 1 = i := by omega
              simp [p, this]
            exact hlastNe r hr1 hr2 (hlastEq.symm ▸ hpr)
          have hmulNeg := hinter (i - 1) (by omega) r hr1 hr2 (by
            have : chain.getD (i - 1 + 1) [] = p := by
              rw [show i - 1 + 1 = i by omega, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hi, Option.getD_some]
            rwa [this])
          have hprevEq : chain.getD (i - 1) [] = chain[i - 1]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hnextEq : chain.getD (i - 1 + 2) [] = chain[i + 1]'hiLast := by
            rw [show i - 1 + 2 = i + 1 by omega, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hiLast, Option.getD_some]
          rw [hprevEq, hnextEq] at hmulNeg
          have hpm := vk_realSign_mul_neg hmulNeg
          have hprevNe : vkAlgEvalPoly1Real (chain[i - 1]'(by omega)) r ≠ 0 :=
            fun h0 => by rw [h0, CReal.zero_mul] at hmulNeg; exact hmulNeg.2 rfl
          have hnextNe : vkAlgEvalPoly1Real (chain[i + 1]'hiLast) r ≠ 0 :=
            fun h0 => by rw [h0, CReal.mul_zero] at hmulNeg; exact hmulNeg.2 rfl
          have hprevSt := hδ1 _ (List.getElem_mem (by omega)) hprevNe t ht1 ht2
          have hnextSt := hδ1 _ (List.getElem_mem hiLast) hnextNe t ht1 ht2
          right
          refine ⟨hiPos, by simp [hiLast], ?_, ?_, ?_, ?_,
            vk_realSign_trichotomy _, vk_realSign_trichotomy _⟩
          · rw [hgetM _ (i - 1) (by omega), hprevSt]; exact hpm.1
          · rw [hgetM _ (i - 1) (by omega), hgetM _ (i - 1) (by omega), hprevSt]
          · rw [hgetM _ (i + 1) hiLast, hgetM _ (i - 1) (by omega), hprevSt, hnextSt]; exact hpm.2
          · rw [hgetM _ (i + 1) hiLast, hgetM _ (i + 1) hiLast, hnextSt]
        · exact Or.inl (hδ1 p hpMem hpr t ht1 ht2)
    refine ⟨δ1, hδ1p, fun t ht1 ht2 => hconst t (by grind) ht2, fun t ht1 ht2 => ?_⟩
    haveI := Classical.propDecidable
    simp only [hs0r, ↓reduceIte, Nat.add_zero]
    exact hconst t ht1 (by grind)

private theorem vk_chainVar_const_on_rootfree (chain : List (List Int)) {u w : CReal}
    (hfree : ∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r : CReal, u < r → r < w →
      vkAlgEvalPoly1Real p r ≠ (0 : CReal)) :
    ∀ x y : CReal, u < x → x < y → y < w →
      vkAlgChainVarReal chain x = vkAlgChainVarReal chain y := by
  intro x y hux hxy hyw
  unfold vkAlgChainVarReal
  congr 1
  apply List.map_congr_left
  intro p hp
  by_cases hpne : vkAlgPoly1Norm p ≠ []
  · have hnoR : ∀ r, x < r → r < y → vkAlgEvalPoly1Real p r ≠ 0 :=
      fun r hr1 hr2 => hfree p hp hpne r (by grind) (by grind)
    have hxne : vkAlgEvalPoly1Real p x ≠ 0 := hfree p hp hpne x hux (by grind)
    have hyne : vkAlgEvalPoly1Real p y ≠ 0 := hfree p hp hpne y (by grind) hyw
    rcases CReal.le_total 0 (vkAlgEvalPoly1Real p x) with hx | hx <;>
    rcases CReal.le_total 0 (vkAlgEvalPoly1Real p y) with hy | hy
    · rw [vk_realSign_eq_of_pos ⟨hx, Ne.symm hxne⟩, vk_realSign_eq_of_pos ⟨hy, Ne.symm hyne⟩]
    · exfalso
      obtain ⟨r, hr1, hr2, hr0⟩ := vk_poly_ivt_creal p hxy (Or.inr ⟨⟨hx, Ne.symm hxne⟩, ⟨hy, hyne⟩⟩)
      exact hnoR r hr1 hr2 hr0
    · exfalso
      obtain ⟨r, hr1, hr2, hr0⟩ := vk_poly_ivt_creal p hxy (Or.inl ⟨⟨hx, hxne⟩, ⟨hy, Ne.symm hyne⟩⟩)
      exact hnoR r hr1 hr2 hr0
    · rw [vk_realSign_eq_of_neg ⟨hx, hxne⟩, vk_realSign_eq_of_neg ⟨hy, hyne⟩]
  · have hnorm0 : vkAlgPoly1Norm p = [] := Classical.byContradiction hpne
    rw [← vkAlgEvalPoly1Real_norm p x, ← vkAlgEvalPoly1Real_norm p y, hnorm0]; rfl

private theorem vk_chainVar_step (chain : List (List Int)) {a b u w : CReal}
    (hvalid : vkAlgSturmChainValidOn chain a b)
    (ha : a ≤ u) (huw : u < w) (hb : w ≤ b)
    (hfree : ∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r : CReal, u < r → r < w →
      vkAlgEvalPoly1Real p r ≠ (0 : CReal)) :
    vkAlgChainVarReal chain u = vkAlgChainVarReal chain w +
      (haveI := Classical.propDecidable
       if vkAlgEvalPoly1Real (chain.getD 0 []) w = (0 : CReal) then 1 else 0) := by
  obtain ⟨δu, hδup, huR, _⟩ := vk_chainVar_local chain hvalid ha (by grind)
  obtain ⟨δw, hδwp, _, hwL⟩ := vk_chainVar_local chain hvalid (by grind) hb
  haveI := Classical.propDecidable
  have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  let mid : CReal := (u + w) / (2 : CReal)
  have hmid : u < mid ∧ mid < w := by
    refine ⟨?_, ?_⟩
    · have := vkAlg_mul_lt_of_pos_right (by grind : u * (2 : CReal) < u + w)
        (vkAlg_inv_pos vkAlg_zero_lt_two)
      dsimp [mid]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    · have := vkAlg_mul_lt_of_pos_right (by grind : u + w < w * (2 : CReal))
        (vkAlg_inv_pos vkAlg_zero_lt_two)
      dsimp [mid]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  let hi := if u + δu < mid then u + δu else mid
  let lo := if mid < w - δw then w - δw else mid
  let tu : CReal := (u + hi) / (2 : CReal)
  let tw : CReal := (lo + w) / (2 : CReal)
  have htu : u < tu ∧ tu < u + δu ∧ tu < mid := by
    have huhi : u < hi := by dsimp [hi]; split <;> grind
    have h1 := vkAlg_mul_lt_of_pos_right (by grind : u * (2 : CReal) < u + hi)
      (vkAlg_inv_pos vkAlg_zero_lt_two)
    have h2 := vkAlg_mul_lt_of_pos_right (by grind : u + hi < hi * (2 : CReal))
      (vkAlg_inv_pos vkAlg_zero_lt_two)
    have htu1 : u < tu := by dsimp [tu]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    have htu2 : tu < hi := by dsimp [tu]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    have hhi1 : hi ≤ u + δu := by dsimp [hi]; split <;> grind
    have hhi2 : hi ≤ mid := by dsimp [hi]; split <;> grind
    exact ⟨htu1, by grind, by grind⟩
  have htw : mid < tw ∧ w - δw < tw ∧ tw < w := by
    have hlow : lo < w := by dsimp [lo]; split <;> grind
    have h1 := vkAlg_mul_lt_of_pos_right (by grind : lo * (2 : CReal) < lo + w)
      (vkAlg_inv_pos vkAlg_zero_lt_two)
    have h2 := vkAlg_mul_lt_of_pos_right (by grind : lo + w < w * (2 : CReal))
      (vkAlg_inv_pos vkAlg_zero_lt_two)
    have htw1 : lo < tw := by dsimp [tw]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    have htw2 : tw < w := by dsimp [tw]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    have hlo1 : mid ≤ lo := by dsimp [lo]; split <;> grind
    have hlo2 : w - δw ≤ lo := by dsimp [lo]; split <;> grind
    exact ⟨by grind, by grind, htw2⟩
  rw [← huR tu htu.1 htu.2.1,
    vk_chainVar_const_on_rootfree chain hfree tu tw htu.1 (by grind) htw.2.2,
    hwL tw htw.2.1 htw.2.2]

/-- **Sturm Sign-Variation Theorem over `CReal`**: on a valid Sturm chain on `[a, b]` (`a < b`),
1. `V(b) ≤ V(a)`;
2. **`V(a) = V(b)` implies `S_0` has ZERO real roots in `(a, b]`**! -/
public theorem vkAlg_sturm_sign_variation_sound {chain : List (List Int)} {a b : CReal}
    (hab : a < b) (hvalid : vkAlgSturmChainValidOn chain a b) :
    vkAlgChainVarReal chain b ≤ vkAlgChainVarReal chain a ∧
    (vkAlgChainVarReal chain a = vkAlgChainVarReal chain b →
      ∀ r : CReal, a < r → r ≤ b → vkAlgEvalPoly1Real (chain.getD 0 []) r ≠ (0 : CReal)) := by
  obtain ⟨crit, hcab, hcpw, hcin⟩ := vk_chain_roots_sorted chain a b
  have hs0ne : vkAlgPoly1Norm (chain.getD 0 []) ≠ [] := by
    intro h0
    have ha0 : vkAlgEvalPoly1Real (chain.getD 0 []) a = 0 := by
      rw [← vkAlgEvalPoly1Real_norm, h0]; rfl
    obtain ⟨_, δ, hδp, _, hright⟩ := hvalid.2.2.2 a (CReal.le_refl _) hab.1 ha0
    have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
    have hpos := hright (a + δ / (2 : CReal)) (by
      have := vkAlg_div_pos hδp vkAlg_zero_lt_two; grind) (by
      have := vkAlg_mul_lt_of_pos_left (by grind : (1 : CReal) < (2 : CReal))
        (vkAlg_div_pos hδp vkAlg_zero_lt_two)
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne])
    rw [← vkAlgEvalPoly1Real_norm, h0] at hpos
    simp only [vkAlgEvalPoly1Real, CReal.zero_mul] at hpos
    exact hpos.2 rfl
  have hs0Mem : chain.getD 0 [] ∈ chain := by
    cases hc : chain with
    | nil => have := hvalid.1; simp [hc] at this
    | cons s0 _ => simp
  have hwalk : ∀ (xs : List CReal) (u : CReal), a ≤ u → u < b →
      (∀ x ∈ xs, u < x ∧ x < b) → List.Pairwise (· < ·) xs →
      (∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r : CReal, u < r → r < b →
        vkAlgEvalPoly1Real p r = 0 → r ∈ xs) →
      vkAlgChainVarReal chain b ≤ vkAlgChainVarReal chain u ∧
      (vkAlgChainVarReal chain u = vkAlgChainVarReal chain b →
        ∀ r : CReal, u < r → r ≤ b → vkAlgEvalPoly1Real (chain.getD 0 []) r ≠ (0 : CReal)) := by
    intro xs
    induction xs with
    | nil =>
      intro u hau hub _ _ hcov
      have hfree : ∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r, u < r → r < b →
          vkAlgEvalPoly1Real p r ≠ 0 := fun p hp hpne r hr1 hr2 hr0 => by
        have := hcov p hp hpne r hr1 hr2 hr0; simp at this
      have hst := vk_chainVar_step chain hvalid hau hub (CReal.le_refl _) hfree
      refine ⟨by rw [hst]; exact Nat.le_add_right _ _, fun heq r hr1 hr2 hr0 => ?_⟩
      by_cases hrb : r = b
      · subst hrb
        have hst' : vkAlgChainVarReal chain u = vkAlgChainVarReal chain r + 1 := by
          split at hst
          · exact hst
          · rename_i hne; exact absurd hr0 hne
        exact Nat.ne_of_lt (Nat.lt_succ_self (vkAlgChainVarReal chain r)) (heq.symm.trans hst')
      · exact hfree _ hs0Mem hs0ne r hr1 ⟨hr2, hrb⟩ hr0
    | cons c cs ih =>
      intro u hau hub hmem hpw hcov
      have ⟨huc, hcb⟩ := hmem c (List.mem_cons_self ..)
      have ⟨hcLt, hcsPw⟩ := List.pairwise_cons.mp hpw
      have hfreeUC : ∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r, u < r → r < c →
          vkAlgEvalPoly1Real p r ≠ 0 := fun p hp hpne r hr1 hr2 hr0 => by
        have hm := hcov p hp hpne r hr1 (by grind) hr0
        rcases List.mem_cons.mp hm with rfl | hcs
        · exact hr2.2 rfl
        · exact (vkAlg_lt_iff _ _).mp hr2 |>.2 (hcLt r hcs).1
      have hst1 := vk_chainVar_step chain hvalid hau huc hcb.1 hfreeUC
      have ⟨hle2, hno2⟩ := ih c (by grind) hcb
        (fun x hx => ⟨hcLt x hx, (hmem x (List.mem_cons_of_mem c hx)).2⟩)
        hcsPw
        (fun p hp hpne r hr1 hr2 hr0 => by
          have hm := hcov p hp hpne r (by grind) hr2 hr0
          rcases List.mem_cons.mp hm with rfl | hcs
          · exact absurd rfl hr1.2
          · exact hcs)
      have hle1 : vkAlgChainVarReal chain c ≤ vkAlgChainVarReal chain u := by
        rw [hst1]; exact Nat.le_add_right _ _
      refine ⟨Nat.le_trans hle2 hle1, fun heq r hr1 hr2 hr0 => ?_⟩
      have heq1 : vkAlgChainVarReal chain c = vkAlgChainVarReal chain b :=
        Nat.le_antisymm (heq ▸ hle1) hle2
      have hscNe : vkAlgEvalPoly1Real (chain.getD 0 []) c ≠ 0 := by
        intro hc0
        have hst1' : vkAlgChainVarReal chain u = vkAlgChainVarReal chain c + 1 := by
          split at hst1
          · exact hst1
          · rename_i hne; exact absurd hc0 hne
        have heqc : vkAlgChainVarReal chain u = vkAlgChainVarReal chain c := heq.trans heq1.symm
        exact Nat.ne_of_lt (Nat.lt_succ_self (vkAlgChainVarReal chain c)) (heqc.symm.trans hst1')
      rcases CReal.le_total r c with hrc | hcr
      · by_cases heqc : r = c
        · exact hscNe (heqc ▸ hr0)
        · exact hfreeUC _ hs0Mem hs0ne r hr1 ⟨hrc, heqc⟩ hr0
      · by_cases heqc : r = c
        · exact hscNe (heqc ▸ hr0)
        · exact hno2 heq1 r ⟨hcr, Ne.symm heqc⟩ hr2 hr0
  exact hwalk crit a (CReal.le_refl _) hab hcab hcpw hcin

/-- **Exact Sturm Real-Root Counting Equality over `CReal`**:
on any valid Sturm chain on `[a, b]` (`a < b`), `V(b) ≤ V(a)` and `V(a) - V(b)` equals the
**EXACT** number of distinct real roots of `S_0` in half-open `(a, b]`! -/
public theorem vkAlg_sturm_exact_count {chain : List (List Int)} {a b : CReal}
    (hab : a < b) (hvalid : vkAlgSturmChainValidOn chain a b) :
    vkAlgChainVarReal chain b ≤ vkAlgChainVarReal chain a ∧
    vkAlgRealRootsIn (chain.getD 0 []) a b
      (vkAlgChainVarReal chain a - vkAlgChainVarReal chain b) := by
  obtain ⟨crit, hcab, hcpw, hcin⟩ := vk_chain_roots_sorted chain a b
  have hs0ne : vkAlgPoly1Norm (chain.getD 0 []) ≠ [] := by
    intro h0
    have ha0 : vkAlgEvalPoly1Real (chain.getD 0 []) a = 0 := by
      rw [← vkAlgEvalPoly1Real_norm, h0]; rfl
    obtain ⟨_, δ, hδp, _, hright⟩ := hvalid.2.2.2 a (CReal.le_refl _) hab.1 ha0
    have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
    have hpos := hright (a + δ / (2 : CReal)) (by
      have := vkAlg_div_pos hδp vkAlg_zero_lt_two; grind) (by
      have := vkAlg_mul_lt_of_pos_left (by grind : (1 : CReal) < (2 : CReal))
        (vkAlg_div_pos hδp vkAlg_zero_lt_two)
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne])
    rw [← vkAlgEvalPoly1Real_norm, h0] at hpos
    simp only [vkAlgEvalPoly1Real, CReal.zero_mul] at hpos
    exact hpos.2 rfl
  have hs0Mem : chain.getD 0 [] ∈ chain := by
    cases hc : chain with
    | nil => have := hvalid.1; simp [hc] at this
    | cons s0 _ => simp
  have hwalk : ∀ (xs : List CReal) (u : CReal), a ≤ u → u < b →
      (∀ x ∈ xs, u < x ∧ x < b) → List.Pairwise (· < ·) xs →
      (∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r : CReal, u < r → r < b →
        vkAlgEvalPoly1Real p r = 0 → r ∈ xs) →
      vkAlgChainVarReal chain b ≤ vkAlgChainVarReal chain u ∧
      ∃ rs : List CReal, List.Pairwise (· < ·) rs ∧
        rs.length = vkAlgChainVarReal chain u - vkAlgChainVarReal chain b ∧
        ∀ r : CReal, r ∈ rs ↔ u < r ∧ r ≤ b ∧ vkAlgEvalPoly1Real (chain.getD 0 []) r = 0 := by
    intro xs; induction xs with
    | nil =>
      intro u hau hub _ _ hcov
      have hfree : ∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r, u < r → r < b →
          vkAlgEvalPoly1Real p r ≠ 0 := fun p hp hpne r hr1 hr2 hr0 => by
        have := hcov p hp hpne r hr1 hr2 hr0; simp at this
      have hst := vk_chainVar_step chain hvalid hau hub (CReal.le_refl _) hfree
      haveI := Classical.propDecidable
      by_cases hb0 : vkAlgEvalPoly1Real (chain.getD 0 []) b = (0 : CReal)
      · have hst' : vkAlgChainVarReal chain u = vkAlgChainVarReal chain b + 1 := by
          split at hst
          · exact hst
          · rename_i hne; exact absurd hb0 hne
        refine ⟨by rw [hst']; exact Nat.le_add_right _ _,
          [b], List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil,
          by simp [hst'], fun r => ?_⟩
        constructor
        · intro hr; simp only [List.mem_singleton] at hr; subst hr
          exact ⟨hub, CReal.le_refl _, hb0⟩
        · rintro ⟨hr1, hr2, hr0⟩
          by_cases hrb : r = b
          · simp [hrb]
          · exact absurd hr0 (hfree _ hs0Mem hs0ne r hr1 ⟨hr2, hrb⟩)
      · have hst' : vkAlgChainVarReal chain u = vkAlgChainVarReal chain b := by
          split at hst
          · rename_i h0; exact absurd h0 hb0
          · simpa using hst
        refine ⟨by rw [hst']; exact Nat.le_refl _, [], List.Pairwise.nil, by simp [hst'],
          fun r => ?_⟩
        constructor
        · intro hr; simp at hr
        · rintro ⟨hr1, hr2, hr0⟩
          by_cases hrb : r = b
          · exact absurd (hrb ▸ hr0) hb0
          · exact absurd hr0 (hfree _ hs0Mem hs0ne r hr1 ⟨hr2, hrb⟩)
    | cons c cs ih =>
      intro u hau hub hmem hpw hcov
      have ⟨huc, hcb⟩ := hmem c (List.mem_cons_self ..)
      have ⟨hcLt, hcsPw⟩ := List.pairwise_cons.mp hpw
      have hfreeUC : ∀ p ∈ chain, vkAlgPoly1Norm p ≠ [] → ∀ r, u < r → r < c →
          vkAlgEvalPoly1Real p r ≠ 0 := fun p hp hpne r hr1 hr2 hr0 => by
        have hm := hcov p hp hpne r hr1 (by grind) hr0
        rcases List.mem_cons.mp hm with rfl | hcs
        · exact hr2.2 rfl
        · exact (vkAlg_lt_iff _ _).mp hr2 |>.2 (hcLt r hcs).1
      have hst1 := vk_chainVar_step chain hvalid hau huc hcb.1 hfreeUC
      obtain ⟨hle2, rs2, hrs2Pw, hrs2Len, hrs2Iff⟩ := ih c (by grind) hcb
        (fun x hx => ⟨hcLt x hx, (hmem x (List.mem_cons_of_mem c hx)).2⟩)
        hcsPw
        (fun p hp hpne r hr1 hr2 hr0 => by
          have hm := hcov p hp hpne r (by grind) hr2 hr0
          rcases List.mem_cons.mp hm with rfl | hcs
          · exact absurd rfl hr1.2
          · exact hcs)
      haveI := Classical.propDecidable
      by_cases hc0 : vkAlgEvalPoly1Real (chain.getD 0 []) c = (0 : CReal)
      · have hst1' : vkAlgChainVarReal chain u = vkAlgChainVarReal chain c + 1 := by
          split at hst1
          · exact hst1
          · rename_i hne; exact absurd hc0 hne
        refine ⟨Nat.le_trans hle2 (by rw [hst1']; exact Nat.le_add_right _ _), c :: rs2,
          List.Pairwise.cons (fun z hz => ((hrs2Iff z).mp hz).1) hrs2Pw,
          by simp [hrs2Len, hst1']; exact (Nat.sub_add_comm hle2).symm, fun r => ?_⟩
        constructor
        · intro hr; rcases List.mem_cons.mp hr with rfl | hzr
          · exact ⟨huc, hcb.1, hc0⟩
          · obtain ⟨h1, h2, h3⟩ := (hrs2Iff r).mp hzr; exact ⟨by grind, h2, h3⟩
        · rintro ⟨hr1, hr2, hr0⟩
          rcases CReal.le_total r c with hrc | hcr
          · by_cases heqc : r = c
            · subst heqc; exact List.mem_cons_self ..
            · exact absurd hr0 (hfreeUC _ hs0Mem hs0ne r hr1 ⟨hrc, heqc⟩)
          · by_cases heqc : r = c
            · subst heqc; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem c ((hrs2Iff r).mpr ⟨⟨hcr, Ne.symm heqc⟩, hr2, hr0⟩)
      · have hst1' : vkAlgChainVarReal chain u = vkAlgChainVarReal chain c := by
          split at hst1
          · rename_i h0; exact absurd h0 hc0
          · simpa using hst1
        refine ⟨hst1' ▸ hle2, rs2, hrs2Pw, by rw [hrs2Len, hst1'], fun r => ?_⟩
        constructor
        · intro hr; obtain ⟨h1, h2, h3⟩ := (hrs2Iff r).mp hr; exact ⟨by grind, h2, h3⟩
        · rintro ⟨hr1, hr2, hr0⟩
          rcases CReal.le_total r c with hrc | hcr
          · by_cases heqc : r = c
            · exact absurd (heqc ▸ hr0) hc0
            · exact absurd hr0 (hfreeUC _ hs0Mem hs0ne r hr1 ⟨hrc, heqc⟩)
          · by_cases heqc : r = c
            · exact absurd (heqc ▸ hr0) hc0
            · exact (hrs2Iff r).mpr ⟨⟨hcr, Ne.symm heqc⟩, hr2, hr0⟩
  obtain ⟨hle, rs, hpw, hlen, hiff⟩ := hwalk crit a (CReal.le_refl _) hab hcab hcpw hcin
  exact ⟨hle, fun h0 => absurd h0 hs0ne, fun _ => ⟨rs, hpw, hlen, hiff⟩⟩

/-- **Exact Isolating Bracket Refinement Soundness**: one bisection step preserves unique-root
isolation of `α` over `CReal`! -/
public theorem vkAlg_algreal_refine_preserves_unique_root {poly : List Int} {lo hi : VkAlgRat}
    {α : CReal} (hiso : vkAlgIsoBracket poly lo hi α) :
    let (lo', hi') := vkAlgRefineStep poly lo hi
    vkAlgIsoBracket poly lo' hi' α := by
  obtain ⟨hloV, hhiV, hloLe, hleHi, hroot, huniq, hbr⟩ := hiso
  unfold vkAlgRefineStep
  by_cases hcmp : vkAlgRatCmp lo hi = 0
  · simp only [hcmp, ↓reduceIte]
    exact ⟨hloV, hhiV, hloLe, hleHi, hroot, huniq, hbr⟩
  · simp only [hcmp, ↓reduceIte]
    have hne0 : vkAlgRatCmp lo hi ≠ 0 := hcmp
    have hloPos : 0 < lo.den := hloV
    have hhiPos : 0 < hi.den := hhiV
    let mid := vkAlgRatMid lo hi
    have hmidV : mid.Valid := by
      dsimp [mid, vkAlgRatMid, VkAlgRat.Valid]
      split
      · dsimp only; omega
      · dsimp only; exact Int.mul_pos (Int.mul_pos (by omega) hloPos) hhiPos
    have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
    have hmidEq : vkAlgRatToReal mid = (vkAlgRatToReal lo + vkAlgRatToReal hi) / (2 : CReal) := by
      dsimp [mid, vkAlgRatMid, vkAlgRatToReal]
      have hd1ne : CReal.ofRat (lo.den : Rat) ≠ 0 := vkAlg_ofInt_ne_zero (by omega)
      have hd2ne : CReal.ofRat (hi.den : Rat) ≠ 0 := vkAlg_ofInt_ne_zero (by omega)
      have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
      split
      · rename_i hdeq
        rw [hdeq, vkAlg_ofInt_add, vkAlg_ofInt_mul, h2c]
        grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hd2ne, CReal.mul_inv_cancel h2ne]
      · rw [vkAlg_ofInt_add, vkAlg_ofInt_mul, vkAlg_ofInt_mul, vkAlg_ofInt_mul, vkAlg_ofInt_mul,
          h2c]
        grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hd1ne, CReal.mul_inv_cancel hd2ne,
          CReal.mul_inv_cancel h2ne]
    have hloLeHi : vkAlgRatToReal lo ≤ vkAlgRatToReal hi := CReal.le_trans hloLe hleHi
    have hloLeMid : vkAlgRatToReal lo ≤ vkAlgRatToReal mid := by
      rw [hmidEq]
      have h1 : vkAlgRatToReal lo * (2 : CReal) ≤ vkAlgRatToReal lo + vkAlgRatToReal hi := by grind
      have h2 := CReal.mul_le_mul_of_nonneg_right h1 (vkAlg_inv_pos vkAlg_zero_lt_two).1
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    have hmidLeHi : vkAlgRatToReal mid ≤ vkAlgRatToReal hi := by
      rw [hmidEq]
      have h1 : vkAlgRatToReal lo + vkAlgRatToReal hi ≤ vkAlgRatToReal hi * (2 : CReal) := by grind
      have h2 := CReal.mul_le_mul_of_nonneg_right h1 (vkAlg_inv_pos vkAlg_zero_lt_two).1
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    have hloNeHi : vkAlgRatToReal lo ≠ vkAlgRatToReal hi := by
      intro heq
      unfold vkAlgRatToReal at heq
      have hd1ne : CReal.ofRat (lo.den : Rat) ≠ 0 := vkAlg_ofInt_ne_zero (by omega)
      have hd2ne : CReal.ofRat (hi.den : Rat) ≠ 0 := vkAlg_ofInt_ne_zero (by omega)
      have hcross : CReal.ofRat ((lo.num * hi.den - hi.num * lo.den : Int) : Rat) = (0 : CReal) :=
        by
        rw [vkAlg_ofInt_sub, vkAlg_ofInt_mul, vkAlg_ofInt_mul]
        grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hd1ne, CReal.mul_inv_cancel hd2ne]
      have hz : lo.num * hi.den - hi.num * lo.den = 0 :=
        Rat.intCast_inj.mp (CReal.ofRat_inj.mp hcross)
      apply hne0; unfold vkAlgRatCmp vkAlgIntSign; rw [hz]; rfl
    have hprodNeg : vkAlgEvalPoly1Real poly (vkAlgRatToReal lo) *
        vkAlgEvalPoly1Real poly (vkAlgRatToReal hi) < (0 : CReal) :=
      hbr.resolve_left hloNeHi
    have hsmSgn := vkAlg_poly1_eval_rat_sgn_exact poly mid hmidV
    have hsloSgn := vkAlg_poly1_eval_rat_sgn_exact poly lo hloV
    have hpolyIvt : ∀ (a b : VkAlgRat), a.Valid → b.Valid →
        vkAlgRatToReal a < vkAlgRatToReal b →
        vkAlgEvalPoly1Real poly (vkAlgRatToReal a) *
          vkAlgEvalPoly1Real poly (vkAlgRatToReal b) < (0 : CReal) →
        ∃ r : CReal, vkAlgRatToReal a ≤ r ∧ r ≤ vkAlgRatToReal b ∧
          vkAlgEvalPoly1Real poly r = (0 : CReal) := by
      intro a b haV hbV hab hpn
      have ⟨hsa, hsb⟩ := vk_realSign_mul_neg hpn
      rcases hsa with h1 | h1
      · have hposA : (0 : CReal) < vkAlgEvalPoly1Real poly (vkAlgRatToReal a) := by
          unfold vkAlgRealSign at h1; split at h1; assumption
          split at h1 <;> omega
        have hnegB : vkAlgEvalPoly1Real poly (vkAlgRatToReal b) < (0 : CReal) := by
          rw [h1] at hsb; unfold vkAlgRealSign at hsb; split at hsb; omega
          split at hsb; assumption; omega
        obtain ⟨r, hr1, hr2, hr0⟩ := vk_poly_ivt_creal poly hab (Or.inr ⟨hposA, hnegB⟩)
        exact ⟨r, hr1.1, hr2.1, hr0⟩
      · have hnegA : vkAlgEvalPoly1Real poly (vkAlgRatToReal a) < (0 : CReal) := by
          unfold vkAlgRealSign at h1; split at h1; omega; split at h1; assumption; omega
        have hposB : (0 : CReal) < vkAlgEvalPoly1Real poly (vkAlgRatToReal b) := by
          rw [h1] at hsb; unfold vkAlgRealSign at hsb; split at hsb; assumption
          split at hsb <;> omega
        obtain ⟨r, hr1, hr2, hr0⟩ := vk_poly_ivt_creal poly hab (Or.inl ⟨hnegA, hposB⟩)
        exact ⟨r, hr1.1, hr2.1, hr0⟩
    by_cases hsm0 : vkAlgIntSign (vkAlgEvalPoly1Hom poly mid.num mid.den) = 0
    · have hsm0' : vkAlgIntSign
          (vkAlgEvalPoly1Hom poly (vkAlgRatMid lo hi).num (vkAlgRatMid lo hi).den) = 0 := hsm0
      simp only [hsm0', ↓reduceIte]
      have hmidRoot : vkAlgEvalPoly1Real poly (vkAlgRatToReal mid) = 0 := by
        rcases hsmSgn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h0⟩
        · exact absurd (h1.symm.trans hsm0) (by decide)
        · exact absurd (h1.symm.trans hsm0) (by decide)
        · exact h0
      have hmidEqA : vkAlgRatToReal mid = α := huniq _ hloLeMid hmidLeHi hmidRoot
      exact ⟨hmidV, hmidV, hmidEqA ▸ CReal.le_refl _, hmidEqA ▸ CReal.le_refl _, hroot,
        fun r hr1 hr2 _ => by rw [← hmidEqA]; exact CReal.le_antisymm hr2 hr1, Or.inl rfl⟩
    · have hsm0' : vkAlgIntSign
          (vkAlgEvalPoly1Hom poly (vkAlgRatMid lo hi).num (vkAlgRatMid lo hi).den) ≠ 0 := hsm0
      simp only [hsm0', ↓reduceIte]
      have hsmNe0 : vkAlgIntSign (vkAlgEvalPoly1Hom poly mid.num mid.den) ≠ 0 := hsm0
      have hloLtMid : vkAlgRatToReal lo < vkAlgRatToReal mid := by
        refine ⟨hloLeMid, fun heq => hloNeHi ?_⟩
        rw [hmidEq] at heq; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
      have hmidLtHi : vkAlgRatToReal mid < vkAlgRatToReal hi := by
        refine ⟨hmidLeHi, fun heq => hloNeHi ?_⟩
        rw [hmidEq] at heq; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
      by_cases hsame : vkAlgIntSign (vkAlgEvalPoly1Hom poly mid.num mid.den) =
          vkAlgIntSign (vkAlgEvalPoly1Hom poly lo.num lo.den)
      · have hsame' : vkAlgIntSign
            (vkAlgEvalPoly1Hom poly (vkAlgRatMid lo hi).num (vkAlgRatMid lo hi).den) =
            vkAlgIntSign (vkAlgEvalPoly1Hom poly lo.num lo.den) := hsame
        simp only [hsame', ↓reduceIte]
        have hmidHiNeg : vkAlgEvalPoly1Real poly (vkAlgRatToReal mid) *
            vkAlgEvalPoly1Real poly (vkAlgRatToReal hi) < (0 : CReal) := by
          rcases hsmSgn with ⟨h1, hmp⟩ | ⟨h1, hmn⟩ | ⟨h1, _⟩
          · rcases hsloSgn with ⟨_, hlp⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
            · have hhiN : vkAlgEvalPoly1Real poly (vkAlgRatToReal hi) < (0 : CReal) := by
                rcases CReal.le_total 0 (vkAlgEvalPoly1Real poly (vkAlgRatToReal hi)) with h | h
                · exfalso
                  have := CReal.mul_le_mul_of_nonneg_left h hlp.1; rw [CReal.mul_zero] at this
                  exact (vkAlg_lt_iff _ 0).mp hprodNeg |>.2 this
                · exact ⟨h, fun hz => by rw [hz, CReal.mul_zero] at hprodNeg; exact hprodNeg.2 rfl⟩
              have := vkAlg_mul_lt_of_pos_left hhiN hmp; rwa [CReal.mul_zero] at this
            · exact absurd (h1.symm.trans (hsame.trans h2)) (by decide)
            · exact absurd (h1.symm.trans (hsame.trans h2)) (by decide)
          · rcases hsloSgn with ⟨h2, _⟩ | ⟨_, hln⟩ | ⟨h2, _⟩
            · exact absurd (h1.symm.trans (hsame.trans h2)) (by decide)
            · have hhiP : (0 : CReal) < vkAlgEvalPoly1Real poly (vkAlgRatToReal hi) := by
                rcases CReal.le_total 0 (vkAlgEvalPoly1Real poly (vkAlgRatToReal hi)) with h | h
                · exact ⟨h, fun hz => by
                    rw [← hz, CReal.mul_zero] at hprodNeg; exact hprodNeg.2 rfl⟩
                · exfalso
                  have h1 := CReal.mul_le_mul_of_nonneg_left
                    (by grind : (0 : CReal) ≤ -vkAlgEvalPoly1Real poly (vkAlgRatToReal hi))
                    (by grind : (0 : CReal) ≤ -vkAlgEvalPoly1Real poly (vkAlgRatToReal lo))
                  rw [CReal.mul_zero] at h1
                  have heq : (-vkAlgEvalPoly1Real poly (vkAlgRatToReal lo)) *
                      (-vkAlgEvalPoly1Real poly (vkAlgRatToReal hi)) =
                      vkAlgEvalPoly1Real poly (vkAlgRatToReal lo) *
                      vkAlgEvalPoly1Real poly (vkAlgRatToReal hi) := by grind
                  rw [heq] at h1; exact (vkAlg_lt_iff _ 0).mp hprodNeg |>.2 h1
              have := vkAlg_mul_lt_of_pos_right hmn hhiP; rwa [CReal.zero_mul] at this
            · exact absurd (h1.symm.trans (hsame.trans h2)) (by decide)
          · exact absurd h1 hsmNe0
        obtain ⟨r, hr1, hr2, hr0⟩ := hpolyIvt mid hi hmidV hhiV hmidLtHi hmidHiNeg
        have hrEq : r = α := huniq r (CReal.le_trans hloLeMid hr1) hr2 hr0
        subst hrEq
        exact ⟨hmidV, hhiV, hr1, hr2, hroot,
          fun r' h1 h2 h0 => huniq r' (CReal.le_trans hloLeMid h1) h2 h0, Or.inr hmidHiNeg⟩
      · have hsame' : vkAlgIntSign
            (vkAlgEvalPoly1Hom poly (vkAlgRatMid lo hi).num (vkAlgRatMid lo hi).den) ≠
            vkAlgIntSign (vkAlgEvalPoly1Hom poly lo.num lo.den) := hsame
        simp only [hsame', ↓reduceIte]
        have hloMidNeg : vkAlgEvalPoly1Real poly (vkAlgRatToReal lo) *
            vkAlgEvalPoly1Real poly (vkAlgRatToReal mid) < (0 : CReal) := by
          rcases hsmSgn with ⟨h1, hmp⟩ | ⟨h1, hmn⟩ | ⟨h1, _⟩
          · rcases hsloSgn with ⟨h2, _⟩ | ⟨_, hln⟩ | ⟨_, hlz⟩
            · exact absurd (h1.trans h2.symm) hsame
            · have := vkAlg_mul_lt_of_pos_right hln hmp; rwa [CReal.zero_mul] at this
            · rw [hlz, CReal.zero_mul] at hprodNeg; exact absurd rfl hprodNeg.2
          · rcases hsloSgn with ⟨_, hlp⟩ | ⟨h2, _⟩ | ⟨_, hlz⟩
            · have := vkAlg_mul_lt_of_pos_left hmn hlp; rwa [CReal.mul_zero] at this
            · exact absurd (h1.trans h2.symm) hsame
            · rw [hlz, CReal.zero_mul] at hprodNeg; exact absurd rfl hprodNeg.2
          · exact absurd h1 hsmNe0
        obtain ⟨r, hr1, hr2, hr0⟩ := hpolyIvt lo mid hloV hmidV hloLtMid hloMidNeg
        have hrEq : r = α := huniq r hr1 (CReal.le_trans hr2 hmidLeHi) hr0
        subst hrEq
        exact ⟨hloV, hmidV, hr1, hr2, hroot,
          fun r' h1 h2 h0 => huniq r' h1 (CReal.le_trans h2 hmidLeHi) h0, Or.inr hloMidNeg⟩

/-- **Exact `VkAlgReal` Comparison Soundness**: disjoint brackets decide `<`/`>`, and a root of
`G = gcd(P_a, P_b)` inside `[max loA loB, min hiA hiB]` holds iff `α = β`! -/
public theorem vkAlg_algreal_cmp_exact {pA pB g : List Int} {loA hiA loB hiB : VkAlgRat}
    {α β : CReal}
    (hA : vkAlgIsoBracket pA loA hiA α) (hB : vkAlgIsoBracket pB loB hiB β)
    (hgA : vkAlgPoly1DividesReal g pA) (hgB : vkAlgPoly1DividesReal g pB)
    (hgCov : ∀ r : CReal, vkAlgEvalPoly1Real pA r = 0 → vkAlgEvalPoly1Real pB r = 0 →
      vkAlgEvalPoly1Real g r = 0) :
    (vkAlgRatToReal hiA < vkAlgRatToReal loB → α < β) ∧
    (vkAlgRatToReal hiB < vkAlgRatToReal loA → β < α) ∧
    ((∃ r : CReal, vkAlgRatToReal loA ≤ r ∧ r ≤ vkAlgRatToReal hiA ∧
      vkAlgRatToReal loB ≤ r ∧ r ≤ vkAlgRatToReal hiB ∧
      vkAlgEvalPoly1Real g r = (0 : CReal)) ↔ α = β) := by
  refine ⟨fun h => by grind [hA.2.2.2.1, hB.2.2.1],
    fun h => by grind [hB.2.2.2.1, hA.2.2.1], ?_⟩
  constructor
  · rintro ⟨r, h1, h2, h3, h4, hg0⟩
    obtain ⟨ca, qa, hca, haeq⟩ := hgA
    obtain ⟨cb, qb, hcb, hbeq⟩ := hgB
    have hpa0 : vkAlgEvalPoly1Real pA r = 0 := by
      have h := haeq r; rw [hg0, CReal.mul_zero] at h
      exact (CReal.mul_eq_zero_iff.mp h).resolve_left (vkAlg_ofInt_ne_zero hca)
    have hpb0 : vkAlgEvalPoly1Real pB r = 0 := by
      have h := hbeq r; rw [hg0, CReal.mul_zero] at h
      exact (CReal.mul_eq_zero_iff.mp h).resolve_left (vkAlg_ofInt_ne_zero hcb)
    rw [← hA.2.2.2.2.2.1 r h1 h2 hpa0, ← hB.2.2.2.2.2.1 r h3 h4 hpb0]
  · intro heq; subst heq
    exact ⟨α, hA.2.2.1, hA.2.2.2.1, hB.2.2.1, hB.2.2.2.1, hgCov α hA.2.2.2.2.1 hB.2.2.2.2.1⟩

/-! ## 2. Bivariate Sylvester Resultant, Curve-in-Halfspace, & Disjointness -/

private theorem vk_detReal_congr (n : Nat) (M1 M2 : Nat → Nat → CReal)
    (h : ∀ r c, r < n → c < n → M1 r c = M2 r c) :
    vkAlgDetReal n M1 = vkAlgDetReal n M2 := by
  induction n generalizing M1 M2 with
  | zero => rfl
  | succ k ih =>
    simp only [vkAlgDetReal]
    suffices ∀ m, m ≤ k + 1 →
        vkAlgDetRealCols k (vkAlgDetReal k) M1 m = vkAlgDetRealCols k (vkAlgDetReal k) M2 m from
      this (k + 1) (Nat.le_refl _)
    intro m; induction m with
    | zero => intro _; rfl
    | succ j ihj =>
      intro hjm
      simp only [vkAlgDetRealCols]
      rw [ihj (by omega), h 0 j (Nat.zero_lt_succ _) (by omega)]
      congr 1; congr 1
      apply ih
      intro r c hr hc
      exact h (r + 1) (if c < j then c else c + 1) (by omega) (by split <;> omega)

private theorem vk_detReal_zero_col (n : Nat) (M : Nat → Nat → CReal) (c0 : Nat) (hc0 : c0 < n)
    (hz : ∀ r, r < n → M r c0 = (0 : CReal)) :
    vkAlgDetReal n M = (0 : CReal) := by
  induction n generalizing M c0 with
  | zero => omega
  | succ k ih =>
    simp only [vkAlgDetReal]
    suffices ∀ m, m ≤ k + 1 → vkAlgDetRealCols k (vkAlgDetReal k) M m = (0 : CReal) from
      this (k + 1) (Nat.le_refl _)
    intro m; induction m with
    | zero => intro _; rfl
    | succ j ihj =>
      intro hjm
      simp only [vkAlgDetRealCols]
      rw [ihj (by omega), CReal.zero_add]
      by_cases hjc : j = c0
      · subst hjc; rw [hz 0 (Nat.zero_lt_succ _), CReal.mul_zero, CReal.zero_mul]
      · have hsub0 : vkAlgDetReal k (fun r c => M (r + 1) (if c < j then c else c + 1)) = 0 := by
          by_cases hlt : c0 < j
          · exact ih _ c0 (by omega) fun r hr => by simp [hlt]; exact hz (r + 1) (by omega)
          · exact ih _ (c0 - 1) (by omega) fun r hr => by
              have hnl : ¬ (c0 - 1 < j) := by omega
              simp only [hnl, ↓reduceIte, show c0 - 1 + 1 = c0 by omega]
              exact hz (r + 1) (by omega)
        rw [hsub0, CReal.mul_zero]

private theorem vk_detReal_col_linear (n : Nat) (M1 M2 : Nat → Nat → CReal) (α : CReal)
    (c0 : Nat) (hc0 : c0 < n)
    (hsame : ∀ r c, r < n → c < n → c ≠ c0 → M1 r c = M2 r c) :
    vkAlgDetReal n (fun r c => if c = c0 then M1 r c0 + α * M2 r c0 else M1 r c) =
      vkAlgDetReal n M1 + α * vkAlgDetReal n M2 := by
  induction n generalizing M1 M2 c0 with
  | zero => omega
  | succ k ih =>
    simp only [vkAlgDetReal]
    let M3 : Nat → Nat → CReal := fun r c => if c = c0 then M1 r c0 + α * M2 r c0 else M1 r c
    suffices ∀ m, m ≤ k + 1 →
        vkAlgDetRealCols k (vkAlgDetReal k) M3 m =
          vkAlgDetRealCols k (vkAlgDetReal k) M1 m +
          α * vkAlgDetRealCols k (vkAlgDetReal k) M2 m from
      this (k + 1) (Nat.le_refl _)
    intro m; induction m with
    | zero => intro _; simp only [vkAlgDetRealCols, CReal.mul_zero, CReal.add_zero]
    | succ j ihj =>
      intro hjm
      simp only [vkAlgDetRealCols]
      rw [ihj (by omega)]
      by_cases hjc : j = c0
      · subst hjc
        have hM30 : M3 0 j = M1 0 j + α * M2 0 j := by simp [M3]
        have hsub1 : vkAlgDetReal k (fun r c => M3 (r + 1) (if c < j then c else c + 1)) =
            vkAlgDetReal k (fun r c => M1 (r + 1) (if c < j then c else c + 1)) := by
          apply vk_detReal_congr; intro r c hr hc
          have hne : (if c < j then c else c + 1) ≠ j := by split <;> omega
          simp [M3, hne]
        have hsub2 : vkAlgDetReal k (fun r c => M1 (r + 1) (if c < j then c else c + 1)) =
            vkAlgDetReal k (fun r c => M2 (r + 1) (if c < j then c else c + 1)) := by
          apply vk_detReal_congr; intro r c hr hc
          have hne : (if c < j then c else c + 1) ≠ j := by split <;> omega
          exact hsame (r + 1) _ (by omega) (by split <;> omega) hne
        rw [hM30, hsub1, ← hsub2]; grind
      · have hM30 : M3 0 j = M1 0 j := by simp [M3, hjc]
        have hM120 : M1 0 j = M2 0 j := hsame 0 j (Nat.zero_lt_succ _) (by omega) hjc
        let c0' : Nat := if c0 < j then c0 else c0 - 1
        have hc0' : c0' < k := by dsimp [c0']; split <;> omega
        have hsubEq : vkAlgDetReal k (fun r c => M3 (r + 1) (if c < j then c else c + 1)) =
            vkAlgDetReal k (fun r c => M1 (r + 1) (if c < j then c else c + 1)) +
            α * vkAlgDetReal k (fun r c => M2 (r + 1) (if c < j then c else c + 1)) := by
          have hcongr : vkAlgDetReal k (fun r c => M3 (r + 1) (if c < j then c else c + 1)) =
              vkAlgDetReal k (fun r c =>
                if c = c0' then M1 (r + 1) (if c0' < j then c0' else c0' + 1) +
                    α * M2 (r + 1) (if c0' < j then c0' else c0' + 1)
                else M1 (r + 1) (if c < j then c else c + 1)) := by
            apply vk_detReal_congr; intro r c hr hc
            dsimp only [M3, c0']
            by_cases hlt : c0 < j
            · simp only [hlt, ↓reduceIte]
              by_cases hcc : c = c0
              · subst hcc; simp [hlt]
              · have hne : (if c < j then c else c + 1) ≠ c0 := by split <;> omega
                simp [hcc, hne]
            · simp only [hlt, ↓reduceIte]
              by_cases hcc : c = c0 - 1
              · subst hcc
                have hnl : ¬ (c0 - 1 < j) := by omega
                simp [hnl, show c0 - 1 + 1 = c0 by omega]
              · have hne : (if c < j then c else c + 1) ≠ c0 := by split <;> omega
                simp [hcc, hne]
          rw [hcongr]
          exact ih (fun r c => M1 (r + 1) (if c < j then c else c + 1))
            (fun r c => M2 (r + 1) (if c < j then c else c + 1)) c0' hc0'
            fun r c hr hc hne => hsame (r + 1) _ (by omega) (by split <;> omega) (by
              dsimp [c0'] at hne; split at hne <;> (split <;> omega))
        rw [hM30, hsubEq, ← hM120]; grind

private def vkSwapCols (M : Nat → Nat → CReal) (j : Nat) : Nat → Nat → CReal :=
  fun r c => if c = j then M r (j + 1) else if c = j + 1 then M r j else M r c

private theorem vk_detReal_swap_adj_cols (n : Nat) (M : Nat → Nat → CReal) (j : Nat)
    (hj : j + 1 < n) :
    vkAlgDetReal n (vkSwapCols M j) = -vkAlgDetReal n M := by
  induction n generalizing M j with
  | zero => omega
  | succ k ih =>
    simp only [vkAlgDetReal]
    let M' := vkSwapCols M j
    have hterm : ∀ c, c < k + 1 → c ≠ j → c ≠ j + 1 →
        (if c % 2 = 0 then (1 : CReal) else -1) * M' 0 c *
          vkAlgDetReal k (fun r x => M' (r + 1) (if x < c then x else x + 1)) =
        -((if c % 2 = 0 then (1 : CReal) else -1) * M 0 c *
          vkAlgDetReal k (fun r x => M (r + 1) (if x < c then x else x + 1))) := by
      intro c hc hcj hcj1
      have h0 : M' 0 c = M 0 c := by simp [M', vkSwapCols, hcj, hcj1]
      have hsub : vkAlgDetReal k (fun r x => M' (r + 1) (if x < c then x else x + 1)) =
          -vkAlgDetReal k (fun r x => M (r + 1) (if x < c then x else x + 1)) := by
        by_cases hlt : c < j
        · have hcg : vkAlgDetReal k (fun r x => M' (r + 1) (if x < c then x else x + 1)) =
              vkAlgDetReal k (vkSwapCols (fun r x => M (r + 1) (if x < c then x else x + 1))
                (j - 1)) := by
            apply vk_detReal_congr; intro r x hr hx
            dsimp only [M', vkSwapCols]
            by_cases hx1 : x = j - 1
            · subst hx1
              have h1 : ¬ (j - 1 < c) := by omega
              have h2 : ¬ (j < c) := by omega
              have h3 : j - 1 + 1 = j := by omega
              simp [h1, h2, h3]
            · by_cases hx2 : x = j
              · rw [hx2]
                have h1 : ¬ (j < c) := by omega
                have h2 : ¬ (j - 1 < c) := by omega
                have h3 : j - 1 + 1 = j := by omega
                have hne : j ≠ j - 1 := by omega
                simp [h1, h2, h3, hne]
              · by_cases hxc : x < c
                · have hne1 : x ≠ j := by omega
                  have hne2 : x ≠ j + 1 := by omega
                  have hne3 : x ≠ j - 1 + 1 := by omega
                  simp [hxc, hne1, hne2, hne3, hx1]
                · have hne1 : x + 1 ≠ j := by omega
                  have hne2 : x + 1 ≠ j + 1 := by omega
                  have hne3 : x ≠ j - 1 + 1 := by omega
                  simp [hxc, hne1, hne3, hx1, hx2]
          rw [hcg]; exact ih _ (j - 1) (by omega)
        · have hgt : j + 1 < c := by omega
          have hcg : vkAlgDetReal k (fun r x => M' (r + 1) (if x < c then x else x + 1)) =
              vkAlgDetReal k (vkSwapCols (fun r x => M (r + 1) (if x < c then x else x + 1)) j) :=
            by
            apply vk_detReal_congr; intro r x hr hx
            dsimp only [M', vkSwapCols]
            by_cases hx1 : x = j
            · subst hx1; simp [show x < c by omega, show x + 1 < c by omega]
            · by_cases hx2 : x = j + 1
              · subst hx2; simp [show j < c by omega, show j + 1 < c by omega]
              · by_cases hxc : x < c
                · simp [hxc, hx1, hx2]
                · have hne1 : x + 1 ≠ j := by omega
                  have hne2 : x + 1 ≠ j + 1 := by omega
                  simp [hxc, hne1, hx1, hx2]
          rw [hcg]; exact ih _ j (by omega)
      rw [h0, hsub]; grind
    have hpair :
        (if j % 2 = 0 then (1 : CReal) else -1) * M' 0 j *
          vkAlgDetReal k (fun r x => M' (r + 1) (if x < j then x else x + 1)) +
        (if (j + 1) % 2 = 0 then (1 : CReal) else -1) * M' 0 (j + 1) *
          vkAlgDetReal k (fun r x => M' (r + 1) (if x < j + 1 then x else x + 1)) =
        -((if j % 2 = 0 then (1 : CReal) else -1) * M 0 j *
          vkAlgDetReal k (fun r x => M (r + 1) (if x < j then x else x + 1)) +
        (if (j + 1) % 2 = 0 then (1 : CReal) else -1) * M 0 (j + 1) *
          vkAlgDetReal k (fun r x => M (r + 1) (if x < j + 1 then x else x + 1))) := by
      have hm1 : M' 0 j = M 0 (j + 1) := by simp [M', vkSwapCols]
      have hm2 : M' 0 (j + 1) = M 0 j := by simp [M', vkSwapCols]
      have hd1 : vkAlgDetReal k (fun r x => M' (r + 1) (if x < j then x else x + 1)) =
          vkAlgDetReal k (fun r x => M (r + 1) (if x < j + 1 then x else x + 1)) := by
        apply vk_detReal_congr; intro r x hr hx
        dsimp only [M', vkSwapCols]
        by_cases hxj : x < j
        · simp [hxj, show x < j + 1 by omega, show x ≠ j by omega, show x ≠ j + 1 by omega]
        · by_cases hxeq : x = j
          · subst hxeq; simp
          · have h1 : ¬ (x < j + 1) := by omega
            simp [hxj, h1, hxeq, show x + 1 ≠ j by omega]
      have hd2 : vkAlgDetReal k (fun r x => M' (r + 1) (if x < j + 1 then x else x + 1)) =
          vkAlgDetReal k (fun r x => M (r + 1) (if x < j then x else x + 1)) := by
        apply vk_detReal_congr; intro r x hr hx
        dsimp only [M', vkSwapCols]
        by_cases hxj : x < j
        · simp [hxj, show x < j + 1 by omega, show x ≠ j by omega, show x ≠ j + 1 by omega]
        · by_cases hxeq : x = j
          · subst hxeq; simp
          · have h1 : ¬ (x < j + 1) := by omega
            simp [hxj, h1, hxeq, show x + 1 ≠ j by omega]
      rw [hm1, hm2, hd1, hd2]
      rcases Nat.mod_two_eq_zero_or_one j with hjm | hjm
      · have hjm1 : (j + 1) % 2 = 1 := by omega
        simp only [hjm, hjm1, ↓reduceIte, show (1 = 0) = False by decide]; grind
      · have hjm1 : (j + 1) % 2 = 0 := by omega
        simp only [hjm, hjm1, ↓reduceIte, show (1 = 0) = False by decide]; grind
    have hsum : ∀ m, m ≤ k + 1 →
        (m ≤ j → vkAlgDetRealCols k (vkAlgDetReal k) M' m =
          -vkAlgDetRealCols k (vkAlgDetReal k) M m) ∧
        (j + 2 ≤ m → vkAlgDetRealCols k (vkAlgDetReal k) M' m =
          -vkAlgDetRealCols k (vkAlgDetReal k) M m) := by
      intro m; induction m with
      | zero =>
        intro _; refine ⟨fun _ => CReal.neg_zero.symm, fun h => by omega⟩
      | succ u ihu =>
        intro hum
        refine ⟨fun hle => ?_, fun hge => ?_⟩
        · simp only [vkAlgDetRealCols]
          rw [(ihu (by omega)).1 (by omega), hterm u (by omega) (by omega) (by omega)]; grind
        · by_cases hu : u = j + 1
          · subst hu
            rw [vkAlgDetRealCols, vkAlgDetRealCols, vkAlgDetRealCols, vkAlgDetRealCols]
            have h0j : vkAlgDetRealCols k (vkAlgDetReal k) M' j =
                -vkAlgDetRealCols k (vkAlgDetReal k) M j := by
              have hbase : ∀ t, t ≤ j → vkAlgDetRealCols k (vkAlgDetReal k) M' t =
                  -vkAlgDetRealCols k (vkAlgDetReal k) M t := by
                intro t; induction t with
                | zero => intro _; exact CReal.neg_zero.symm
                | succ v ihv =>
                  intro hv; rw [vkAlgDetRealCols, vkAlgDetRealCols]; dsimp only
                  rw [ihv (by omega), hterm v (by omega) (by omega) (by omega)]; grind
              exact hbase j (Nat.le_refl _)
            dsimp only; rw [h0j]; grind
          · simp only [vkAlgDetRealCols]
            rw [(ihu (by omega)).2 (by omega), hterm u (by omega) (by omega) (by omega)]; grind
    exact (hsum (k + 1) (Nat.le_refl _)).2 (by omega)

private theorem vk_detReal_eq_zero_of_adj_eq_cols (n : Nat) (M : Nat → Nat → CReal) (j : Nat)
    (hj : j + 1 < n) (heq : ∀ r, r < n → M r j = M r (j + 1)) :
    vkAlgDetReal n M = (0 : CReal) := by
  have hswap : vkAlgDetReal n (vkSwapCols M j) = vkAlgDetReal n M := by
    apply vk_detReal_congr; intro r c hr hc
    dsimp only [vkSwapCols]
    by_cases h1 : c = j
    · subst h1; simp [(heq r hr).symm]
    · by_cases h2 : c = j + 1
      · subst h2; simp [heq r hr]
      · simp [h1, h2]
  have hneg := vk_detReal_swap_adj_cols n M j hj
  rw [hswap] at hneg
  have h2z : (2 : CReal) * vkAlgDetReal n M = (0 : CReal) := by grind
  exact (CReal.mul_eq_zero_iff.mp h2z).resolve_left vkAlg_zero_lt_two.2.symm

private theorem vk_detReal_eq_zero_of_two_eq_cols (n : Nat) (M : Nat → Nat → CReal)
    (c1 c2 : Nat) (hc1 : c1 < n) (hc2 : c2 < n) (hne : c1 ≠ c2)
    (heq : ∀ r, r < n → M r c1 = M r c2) :
    vkAlgDetReal n M = (0 : CReal) := by
  suffices ∀ d, ∀ (M : Nat → Nat → CReal) (a b : Nat), a < n → b < n → a < b → b - a = d →
      (∀ r, r < n → M r a = M r b) → vkAlgDetReal n M = (0 : CReal) by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact this (c2 - c1) M c1 c2 hc1 hc2 hlt rfl heq
    · exact this (c1 - c2) M c2 c1 hc2 hc1 hgt rfl fun r hr => (heq r hr).symm
  intro d; induction d with
  | zero => intro _ _ _ _ _ hab hsub _; omega
  | succ k ih =>
    intro M a b ha hb hab hsub hcol
    cases k with
    | zero =>
      have hb1 : b = a + 1 := by omega
      subst hb1; exact vk_detReal_eq_zero_of_adj_eq_cols n M a hb hcol
    | succ m =>
      have hsw := vk_detReal_swap_adj_cols n M (b - 1) (by omega)
      have h0 : vkAlgDetReal n (vkSwapCols M (b - 1)) = (0 : CReal) := by
        apply ih (vkSwapCols M (b - 1)) a (b - 1) ha (by omega) (by omega) (by omega)
        intro r hr; dsimp only [vkSwapCols]
        have hne1 : a ≠ b - 1 := by omega
        have hne2 : a ≠ b := by omega
        simp [hne1, hne2, show b - 1 + 1 = b by omega, hcol r hr]
      rw [h0] at hsw; grind

private theorem vk_detReal_add_col_mul (n : Nat) (M : Nat → Nat → CReal) (c0 ck : Nat)
    (α : CReal) (hc0 : c0 < n) (hck : ck < n) (hne : ck ≠ c0) :
    vkAlgDetReal n (fun r c => if c = c0 then M r c0 + α * M r ck else M r c) =
      vkAlgDetReal n M := by
  let M2 : Nat → Nat → CReal := fun r c => if c = c0 then M r ck else M r c
  have h1 : vkAlgDetReal n (fun r c => if c = c0 then M r c0 + α * M r ck else M r c) =
      vkAlgDetReal n (fun r c => if c = c0 then M r c0 + α * M2 r c0 else M r c) := by
    apply vk_detReal_congr; intro r c hr hc; simp [M2]
  rw [h1, vk_detReal_col_linear n M M2 α c0 hc0 (fun r c _ _ h => by simp [M2, h])]
  have hM20 : vkAlgDetReal n M2 = (0 : CReal) :=
    vk_detReal_eq_zero_of_two_eq_cols n M2 c0 ck hc0 hck (Ne.symm hne)
      (fun r _ => by simp [M2])
  rw [hM20, CReal.mul_zero, CReal.add_zero]

private noncomputable def vkRowVecSum (M : Nat → Nat → CReal) (w : Nat → CReal) (r : Nat) :
    Nat → CReal
  | 0 => (0 : CReal)
  | m + 1 => vkRowVecSum M w r m + M r m * w m

private noncomputable def vkPoly2PowSum (p : VkAlgPoly2) (u v : CReal) : Nat → CReal
  | 0 => (0 : CReal)
  | m + 1 => vkPoly2PowSum p u v m + vkAlgEvalPoly1Real (p.getD m []) u * vkAlgRealPow v m

private theorem vk_poly2PowSum_eq (p : VkAlgPoly2) (u v : CReal) (m : Nat) (hm : p.length ≤ m) :
    vkPoly2PowSum p u v m = vkAlgEvalPoly2Real p u v := by
  induction m generalizing p with
  | zero =>
    cases p with | nil => rfl | cons _ _ => simp at hm
  | succ k ih =>
    cases p with
    | nil =>
      have h0 : ∀ t, vkPoly2PowSum [] u v t = (0 : CReal) := by
        intro t; induction t with
        | zero => rfl
        | succ j ihj => simp only [vkPoly2PowSum, ihj, List.getD_nil, vkAlgEvalPoly1Real]; grind
      exact h0 (k + 1)
    | cons row rest =>
      have hshift : ∀ t, vkPoly2PowSum (row :: rest) u v (t + 1) =
          vkAlgEvalPoly1Real row u + v * vkPoly2PowSum rest u v t := by
        intro t; induction t with
        | zero =>
          simp only [vkPoly2PowSum, vkAlgRealPow, List.getD_cons_zero]
          rw [CReal.zero_add, CReal.mul_one, CReal.mul_zero, CReal.add_zero]
        | succ j ihj =>
          change vkPoly2PowSum (row :: rest) u v (j + 1) +
            vkAlgEvalPoly1Real ((row :: rest).getD (j + 1) []) u * vkAlgRealPow v (j + 1) =
            vkAlgEvalPoly1Real row u + v * (vkPoly2PowSum rest u v j +
              vkAlgEvalPoly1Real (rest.getD j []) u * vkAlgRealPow v j)
          rw [ihj, List.getD_cons_succ]; simp only [vkAlgRealPow]; grind
      rw [hshift k, ih rest (by simp at hm; omega)]; rfl

private theorem vk_realPow_add (x : CReal) (a b : Nat) :
    vkAlgRealPow x (a + b) = vkAlgRealPow x a * vkAlgRealPow x b := by
  induction a with
  | zero => rw [Nat.zero_add]; simp only [vkAlgRealPow, CReal.one_mul]
  | succ k ih =>
    rw [Nat.succ_add]; simp only [vkAlgRealPow, ih, CReal.mul_assoc]

private theorem vk_rowVecSum_sylv_top (f g : VkAlgPoly2) (dv1 dv2 : Nat) (u v : CReal)
    (r : Nat) (hr : r < dv2) :
    vkRowVecSum (vkAlgSylvesterEntry f g dv1 dv2 u)
      (fun c => vkAlgRealPow v (dv1 + dv2 - 1 - c)) r (dv1 + dv2) =
    vkAlgRealPow v (dv2 - 1 - r) * vkPoly2PowSum f u v (dv1 + 1) := by
  let S := vkAlgSylvesterEntry f g dv1 dv2 u
  let w := fun c => vkAlgRealPow v (dv1 + dv2 - 1 - c)
  have hzero_lo : ∀ m, m ≤ r → vkRowVecSum S w r m = (0 : CReal) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [vkRowVecSum, ih (by omega)]
      have hs0 : S r k = 0 := by simp [S, vkAlgSylvesterEntry, hr, show ¬ (r ≤ k) by omega]
      rw [hs0, CReal.zero_mul, CReal.add_zero]
  have hzero_hi : ∀ t, r + dv1 + 1 + t ≤ dv1 + dv2 →
      vkRowVecSum S w r (r + dv1 + 1 + t) = vkRowVecSum S w r (r + dv1 + 1) := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [show r + dv1 + 1 + (k + 1) = (r + dv1 + 1 + k) + 1 by omega]
      simp only [vkRowVecSum, ih (by omega)]
      have hs0 : S r (r + dv1 + 1 + k) = 0 := by
        simp [S, vkAlgSylvesterEntry, hr, show ¬ (r + dv1 + 1 + k ≤ r + dv1) by omega]
      rw [hs0, CReal.zero_mul, CReal.add_zero]
  have hmid : ∀ t, t ≤ dv1 + 1 →
      vkRowVecSum S w r (r + t) +
        vkAlgRealPow v (dv2 - 1 - r) * vkPoly2PowSum f u v (dv1 + 1 - t) =
      vkAlgRealPow v (dv2 - 1 - r) * vkPoly2PowSum f u v (dv1 + 1) := by
    intro t; induction t with
    | zero =>
      intro _; rw [Nat.add_zero, Nat.sub_zero, hzero_lo r (Nat.le_refl _), CReal.zero_add]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hsub : dv1 + 1 - k = (dv1 + 1 - (k + 1)) + 1 := by omega
      rw [hsub] at h1
      conv at h1 => lhs; arg 2; arg 2; unfold vkPoly2PowSum
      rw [show r + (k + 1) = (r + k) + 1 by omega]
      simp only [vkRowVecSum]
      have hS : S r (r + k) = vkAlgEvalPoly1Real (f.getD (dv1 + 1 - (k + 1)) []) u := by
        simp [S, vkAlgSylvesterEntry, hr, show r ≤ r + k by omega, show r + k ≤ r + dv1 by omega,
          show r + dv1 - (r + k) = dv1 + 1 - (k + 1) by omega]
      have hpow : w (r + k) =
          vkAlgRealPow v (dv2 - 1 - r) * vkAlgRealPow v (dv1 + 1 - (k + 1)) := by
        dsimp [w]
        rw [show dv1 + dv2 - 1 - (r + k) = (dv2 - 1 - r) + (dv1 + 1 - (k + 1)) by omega,
          vk_realPow_add]
      rw [hS, hpow, ← h1]; grind
  have ht := hzero_hi (dv2 - 1 - r) (by omega)
  rw [show r + dv1 + 1 + (dv2 - 1 - r) = dv1 + dv2 by omega] at ht
  rw [ht]
  have hm := hmid (dv1 + 1) (Nat.le_refl _)
  rw [Nat.sub_self] at hm; simp only [vkPoly2PowSum] at hm
  rw [CReal.mul_zero, CReal.add_zero, show r + (dv1 + 1) = r + dv1 + 1 by omega] at hm
  exact hm

private theorem vk_rowVecSum_sylv_bot (f g : VkAlgPoly2) (dv1 dv2 : Nat) (u v : CReal)
    (k : Nat) (hk : k < dv1) :
    vkRowVecSum (vkAlgSylvesterEntry f g dv1 dv2 u)
      (fun c => vkAlgRealPow v (dv1 + dv2 - 1 - c)) (dv2 + k) (dv1 + dv2) =
    vkAlgRealPow v (dv1 - 1 - k) * vkPoly2PowSum g u v (dv2 + 1) := by
  let S := vkAlgSylvesterEntry f g dv1 dv2 u
  let w := fun c => vkAlgRealPow v (dv1 + dv2 - 1 - c)
  have hge : ¬ (dv2 + k < dv2) := by omega
  have hsubk : dv2 + k - dv2 = k := by omega
  have hzero_lo : ∀ m, m ≤ k → vkRowVecSum S w (dv2 + k) m = (0 : CReal) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; simp only [vkRowVecSum, ih (by omega)]
      have hs0 : S (dv2 + k) j = 0 := by
        simp [S, vkAlgSylvesterEntry, hge, hsubk, show ¬ (k ≤ j) by omega]
      rw [hs0, CReal.zero_mul, CReal.add_zero]
  have hzero_hi : ∀ t, k + dv2 + 1 + t ≤ dv1 + dv2 →
      vkRowVecSum S w (dv2 + k) (k + dv2 + 1 + t) = vkRowVecSum S w (dv2 + k) (k + dv2 + 1) := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [show k + dv2 + 1 + (j + 1) = (k + dv2 + 1 + j) + 1 by omega]
      simp only [vkRowVecSum, ih (by omega)]
      have hs0 : S (dv2 + k) (k + dv2 + 1 + j) = 0 := by
        simp [S, vkAlgSylvesterEntry, hge, hsubk, show ¬ (k + dv2 + 1 + j ≤ k + dv2) by omega]
      rw [hs0, CReal.zero_mul, CReal.add_zero]
  have hmid : ∀ t, t ≤ dv2 + 1 →
      vkRowVecSum S w (dv2 + k) (k + t) +
        vkAlgRealPow v (dv1 - 1 - k) * vkPoly2PowSum g u v (dv2 + 1 - t) =
      vkAlgRealPow v (dv1 - 1 - k) * vkPoly2PowSum g u v (dv2 + 1) := by
    intro t; induction t with
    | zero =>
      intro _; rw [Nat.add_zero, Nat.sub_zero, hzero_lo k (Nat.le_refl _), CReal.zero_add]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hsub : dv2 + 1 - j = (dv2 + 1 - (j + 1)) + 1 := by omega
      rw [hsub] at h1
      conv at h1 => lhs; arg 2; arg 2; unfold vkPoly2PowSum
      rw [show k + (j + 1) = (k + j) + 1 by omega]
      simp only [vkRowVecSum]
      have hS : S (dv2 + k) (k + j) = vkAlgEvalPoly1Real (g.getD (dv2 + 1 - (j + 1)) []) u := by
        simp [S, vkAlgSylvesterEntry, hge, hsubk, show k ≤ k + j by omega,
          show k + j ≤ k + dv2 by omega, show k + dv2 - (k + j) = dv2 + 1 - (j + 1) by omega]
      have hpow : w (k + j) =
          vkAlgRealPow v (dv1 - 1 - k) * vkAlgRealPow v (dv2 + 1 - (j + 1)) := by
        dsimp [w]
        rw [show dv1 + dv2 - 1 - (k + j) = (dv1 - 1 - k) + (dv2 + 1 - (j + 1)) by omega,
          vk_realPow_add]
      rw [hS, hpow, ← h1]; grind
  have ht := hzero_hi (dv1 - 1 - k) (by omega)
  rw [show k + dv2 + 1 + (dv1 - 1 - k) = dv1 + dv2 by omega] at ht
  rw [ht]
  have hm := hmid (dv2 + 1) (Nat.le_refl _)
  rw [Nat.sub_self] at hm; simp only [vkPoly2PowSum] at hm
  rw [CReal.mul_zero, CReal.add_zero, show k + (dv2 + 1) = k + dv2 + 1 by omega] at hm
  exact hm

public theorem vkAlg_detReal_congr (n : Nat) (M1 M2 : Nat → Nat → CReal)
    (h : ∀ r c, r < n → c < n → M1 r c = M2 r c) :
    vkAlgDetReal n M1 = vkAlgDetReal n M2 :=
  vk_detReal_congr n M1 M2 h

public theorem vkAlg_detReal_zero_col (n : Nat) (M : Nat → Nat → CReal) (c0 : Nat) (hc0 : c0 < n)
    (hz : ∀ r, r < n → M r c0 = (0 : CReal)) :
    vkAlgDetReal n M = (0 : CReal) :=
  vk_detReal_zero_col n M c0 hc0 hz

public theorem vkAlg_detReal_one (M : Nat → Nat → CReal) :
    vkAlgDetReal 1 M = M 0 0 := by
  simp only [vkAlgDetReal, vkAlgDetRealCols, ↓reduceIte]; grind

public theorem vkAlg_detReal_col_scale (n : Nat) (M : Nat → Nat → CReal) (c0 : Nat) (α : CReal)
    (hc0 : c0 < n) :
    vkAlgDetReal n (fun r c => if c = c0 then α * M r c0 else M r c) = α * vkAlgDetReal n M := by
  let Z : Nat → Nat → CReal := fun r c => if c = c0 then (0 : CReal) else M r c
  have h1 : vkAlgDetReal n (fun r c => if c = c0 then α * M r c0 else M r c) =
      vkAlgDetReal n (fun r c => if c = c0 then Z r c0 + α * M r c0 else Z r c) := by
    apply vk_detReal_congr; intro r c _ _; dsimp only [Z]
    split; · simp [CReal.zero_add]
    · rfl
  rw [h1, vk_detReal_col_linear n Z M α c0 hc0 (fun r c _ _ hne => by simp [Z, hne]),
    vk_detReal_zero_col n Z c0 hc0 (fun r _ => by simp [Z]), CReal.zero_add]

public theorem vkAlg_detReal_scale_all (n : Nat) (M : Nat → Nat → CReal) (α : CReal) :
    vkAlgDetReal n (fun r c => α * M r c) = vkAlgRealPow α n * vkAlgDetReal n M := by
  suffices ∀ m, m ≤ n →
      vkAlgDetReal n (fun r c => if c < m then α * M r c else M r c) =
        vkAlgRealPow α m * vkAlgDetReal n M by
    rw [← this n (Nat.le_refl _)]
    apply vk_detReal_congr; intro r c _ hc; simp [hc]
  intro m; induction m with
  | zero =>
    intro _; simp only [vkAlgRealPow, CReal.one_mul]
    apply vk_detReal_congr; intro r c _ _; simp
  | succ k ih =>
    intro hk
    let Mk : Nat → Nat → CReal := fun r c => if c < k then α * M r c else M r c
    have hEq : vkAlgDetReal n (fun r c => if c < k + 1 then α * M r c else M r c) =
        vkAlgDetReal n (fun r c => if c = k then α * Mk r k else Mk r c) := by
      apply vk_detReal_congr; intro r c _ _
      dsimp only [Mk]
      by_cases hck : c = k
      · subst hck; simp
      · by_cases hlt : c < k
        · simp [hlt, show c < k + 1 by omega, hck]
        · simp [hlt, show ¬ (c < k + 1) by omega, hck]
    rw [hEq, vkAlg_detReal_col_scale n Mk k α (by omega), ih (by omega)]
    simp only [vkAlgRealPow]; grind

public theorem vkAlg_detReal_row0_unit (n : Nat) (M : Nat → Nat → CReal)
    (h0 : ∀ c, 0 < c → c < n + 1 → M 0 c = (0 : CReal)) :
    vkAlgDetReal (n + 1) M = M 0 0 * vkAlgDetReal n (fun r c => M (r + 1) (c + 1)) := by
  simp only [vkAlgDetReal]
  have htail : ∀ m, 1 ≤ m → m ≤ n + 1 →
      vkAlgDetRealCols n (vkAlgDetReal n) M m = vkAlgDetRealCols n (vkAlgDetReal n) M 1 := by
    intro m; induction m with
    | zero => intro h; omega
    | succ k ih =>
      intro h1 h2
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · change vkAlgDetRealCols n (vkAlgDetReal n) M k + _ = _
        rw [ih (by omega) (by omega), h0 k (by omega) (by omega)]; grind
  rw [htail (n + 1) (by omega) (Nat.le_refl _)]
  simp only [vkAlgDetRealCols, ↓reduceIte]
  have hsub : vkAlgDetReal n (fun r c => M (r + 1) (if c < 0 then c else c + 1)) =
      vkAlgDetReal n (fun r c => M (r + 1) (c + 1)) := by
    apply vk_detReal_congr; intro r c _ _; simp
  rw [hsub]; grind

private noncomputable def vkRowSum (f : Nat → CReal) : Nat → CReal
  | 0 => (0 : CReal)
  | m + 1 => vkRowSum f m + f m

private theorem vkRowSum_congr {f g : Nat → CReal} {m : Nat} (h : ∀ i, i < m → f i = g i) :
    vkRowSum f m = vkRowSum g m := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [vkRowSum, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self _)]

private theorem vkRowSum_add (f g : Nat → CReal) (m : Nat) :
    vkRowSum (fun i => f i + g i) m = vkRowSum f m + vkRowSum g m := by
  induction m with
  | zero => simp [vkRowSum]; grind
  | succ k ih => simp only [vkRowSum, ih]; grind

private theorem vkRowSum_neg (f : Nat → CReal) (m : Nat) :
    vkRowSum (fun i => -f i) m = -vkRowSum f m := by
  induction m with
  | zero => simp [vkRowSum]; exact CReal.neg_zero.symm
  | succ k ih => simp only [vkRowSum, ih]; grind

private theorem vkRowSum_mul_left (α : CReal) (f : Nat → CReal) (m : Nat) :
    vkRowSum (fun i => α * f i) m = α * vkRowSum f m := by
  induction m with
  | zero => simp [vkRowSum]; exact (CReal.mul_zero α).symm
  | succ k ih => simp only [vkRowSum, ih]; grind

private theorem vkRowSum_swap (f : Nat → Nat → CReal) (m1 m2 : Nat) :
    vkRowSum (fun i => vkRowSum (fun j => f i j) m2) m1 =
      vkRowSum (fun j => vkRowSum (fun i => f i j) m1) m2 := by
  induction m1 with
  | zero =>
    simp only [vkRowSum]
    induction m2 with
    | zero => rfl
    | succ k ih2 => simp only [vkRowSum, ← ih2, CReal.add_zero]
  | succ k ih =>
    simp only [vkRowSum, ih, ← vkRowSum_add]

private theorem vkRowSum_skip_zero (f : Nat → CReal) (m j : Nat) (hj : j < m + 1) (hz : f j = 0) :
    vkRowSum f (m + 1) = vkRowSum (fun c => f (if c < j then c else c + 1)) m := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simp [vkRowSum, hz, CReal.zero_add]
  | succ k ih =>
    by_cases hjk : j = k + 1
    · subst hjk
      change vkRowSum f (k + 1) + f (k + 1) =
        vkRowSum (fun c => f (if c < k + 1 then c else c + 1)) (k + 1)
      rw [hz, CReal.add_zero]
      apply vkRowSum_congr; intro i hi; simp [hi]
    · have hjk' : j < k + 1 := by omega
      change vkRowSum f (k + 1) + f (k + 1) =
        vkRowSum (fun c => f (if c < j then c else c + 1)) k + f (if k < j then k else k + 1)
      rw [ih j hjk' hz]
      have h1 : ¬ (k < j) := by omega
      simp only [h1, ↓reduceIte]

private theorem vk_detRealCols_eq_rowSum (n : Nat) (recDet : (Nat → Nat → CReal) → CReal)
    (M : Nat → Nat → CReal) (m : Nat) :
    vkAlgDetRealCols n recDet M m =
      vkRowSum (fun j => (if j % 2 = 0 then (1 : CReal) else -1) * M 0 j *
        recDet (fun r c => M (r + 1) (if c < j then c else c + 1))) m := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [vkAlgDetRealCols, vkRowSum, ih]

private def vkSwapRows (M : Nat → Nat → CReal) (r1 r2 : Nat) : Nat → Nat → CReal :=
  fun r c => if r = r1 then M r2 c else if r = r2 then M r1 c else M r c

private theorem vk_detReal_swap_row01 (k : Nat) (M : Nat → Nat → CReal) :
    vkAlgDetReal (k + 2) (vkSwapRows M 0 1) = -vkAlgDetReal (k + 2) M := by
  let skip2 : Nat → Nat → Nat → Nat := fun j c' x =>
    let y := if x < (if c' < j then c' else c' - 1) then x else x + 1
    if y < j then y else y + 1
  have hskip2_sym : ∀ j c' x, j ≠ c' → skip2 j c' x = skip2 c' j x := by
    intro j c' x hne; dsimp only [skip2]
    by_cases hlt : c' < j
    · have hnl : ¬ (j < c') := by omega
      simp only [hlt, hnl, ↓reduceIte]
      by_cases hx1 : x < c'
      · have hx2 : x < j - 1 := by omega
        simp [hx1, hx2, show x < j by omega]
      · by_cases hx2 : x < j - 1
        · simp [hx1, hx2, show x + 1 < j by omega]
        · have h1 : ¬ (x + 1 < j) := by omega
          have h2 : ¬ (x + 1 < c') := by omega
          simp [hx1, hx2, h1, h2]
    · have hgt : j < c' := by omega
      simp only [hlt, hgt, ↓reduceIte]
      by_cases hx1 : x < j
      · have hx2 : x < c' - 1 := by omega
        simp [hx1, hx2, show x < c' by omega]
      · by_cases hx2 : x < c' - 1
        · simp [hx1, hx2, show x + 1 < c' by omega]
        · have h1 : ¬ (x + 1 < c') := by omega
          have h2 : ¬ (x + 1 < j) := by omega
          simp [hx1, hx2, h1, h2]
  let term : (Nat → Nat → CReal) → Nat → Nat → CReal := fun A j c' =>
    if j = c' then (0 : CReal)
    else (if j % 2 = 0 then (1 : CReal) else -1) *
      (if (if c' < j then c' else c' - 1) % 2 = 0 then (1 : CReal) else -1) *
      A 0 j * A 1 c' * vkAlgDetReal k (fun r x => A (r + 2) (skip2 j c' x))
  have hexp : ∀ A : Nat → Nat → CReal,
      vkAlgDetReal (k + 2) A =
        vkRowSum (fun j => vkRowSum (fun c' => term A j c') (k + 2)) (k + 2) := by
    intro A; simp only [vkAlgDetReal, vk_detRealCols_eq_rowSum]
    apply vkRowSum_congr; intro j hj
    rw [vkRowSum_skip_zero (fun c' => term A j c') (k + 1) j hj (by simp [term]),
      ← vkRowSum_mul_left]
    apply vkRowSum_congr; intro c hc
    have hne : j ≠ (if c < j then c else c + 1) := by split <;> omega
    have hidx : (if (if c < j then c else c + 1) < j then
        (if c < j then c else c + 1) else (if c < j then c else c + 1) - 1) = c := by
      by_cases hcj : c < j
      · simp [hcj]
      · simp [hcj, show ¬ (c + 1 < j) by omega]
    dsimp only [term]; simp only [hne, ↓reduceIte, hidx]
    have hsub : vkAlgDetReal k (fun r x => A (r + 1 + 1)
        (if (if x < c then x else x + 1) < j then (if x < c then x else x + 1)
         else (if x < c then x else x + 1) + 1)) =
        vkAlgDetReal k (fun r x => A (r + 2) (skip2 j (if c < j then c else c + 1) x)) := by
      apply vk_detReal_congr; intro r x _ _; simp only [skip2, hidx]
    rw [hsub]; grind
  rw [hexp (vkSwapRows M 0 1), hexp M, vkRowSum_swap, ← vkRowSum_neg]
  apply vkRowSum_congr; intro c' hc'
  rw [← vkRowSum_neg]
  apply vkRowSum_congr; intro j hj
  dsimp only [term]
  by_cases heq : j = c'
  · subst heq; simp [CReal.neg_zero]
  · have heq' : c' ≠ j := Ne.symm heq
    simp only [heq, heq', ↓reduceIte, vkSwapRows, show (1 = 0) = False by decide]
    have hsub : vkAlgDetReal k (fun r x =>
        (if r + 2 = 0 then M 1 (skip2 j c' x)
         else if r + 2 = 1 then M 0 (skip2 j c' x) else M (r + 2) (skip2 j c' x))) =
        vkAlgDetReal k (fun r x => M (r + 2) (skip2 c' j x)) := by
      apply vk_detReal_congr; intro r x _ _
      simp [show r + 2 ≠ 1 by omega, hskip2_sym j c' x heq]
    rw [hsub]
    by_cases hlt : c' < j
    · have hnl : ¬ (j < c') := by omega
      simp only [hlt, hnl, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one j with hjm | hjm <;>
        rcases Nat.mod_two_eq_zero_or_one c' with hcm | hcm <;>
        (have hj1 : (j - 1) % 2 = (1 - j % 2) := by omega) <;>
        simp [hjm, hcm, hj1] <;> grind
    · have hgt : j < c' := by omega
      simp only [hlt, hgt, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one j with hjm | hjm <;>
        rcases Nat.mod_two_eq_zero_or_one c' with hcm | hcm <;>
        (have hc1 : (c' - 1) % 2 = (1 - c' % 2) := by omega) <;>
        simp [hjm, hcm, hc1] <;> grind

private theorem vk_detReal_swap_adj_rows (n : Nat) (M : Nat → Nat → CReal) (i : Nat)
    (hi : i + 1 < n) :
    vkAlgDetReal n (vkSwapRows M i (i + 1)) = -vkAlgDetReal n M := by
  induction n generalizing M i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      cases k with
      | zero => omega
      | succ m => exact vk_detReal_swap_row01 m M
    | succ j =>
      simp only [vkAlgDetReal, vk_detRealCols_eq_rowSum, ← vkRowSum_neg]
      apply vkRowSum_congr; intro c hc
      have h0 : vkSwapRows M (j + 1) (j + 2) 0 c = M 0 c := by simp [vkSwapRows]
      have hsub : vkAlgDetReal k (fun r x =>
          vkSwapRows M (j + 1) (j + 2) (r + 1) (if x < c then x else x + 1)) =
          -vkAlgDetReal k (fun r x => M (r + 1) (if x < c then x else x + 1)) := by
        rw [← ih (fun r x => M (r + 1) (if x < c then x else x + 1)) j (by omega)]
        apply vk_detReal_congr; intro r x _ _
        dsimp only [vkSwapRows]
        by_cases h1 : r = j
        · subst h1; simp
        · by_cases h2 : r = j + 1
          · subst h2; simp
          · simp [h1, h2]
      rw [h0, hsub]; grind

/-- Swapping any two distinct rows `r1 ≠ r2` in an `n × n` matrix negates `vkAlgDetReal`. -/
public theorem vkAlg_detReal_swap_rows (n : Nat) (M : Nat → Nat → CReal) (r1 r2 : Nat)
    (hr1 : r1 < n) (hr2 : r2 < n) (hne : r1 ≠ r2) :
    vkAlgDetReal n (fun r c => if r = r1 then M r2 c else if r = r2 then M r1 c else M r c) =
      -vkAlgDetReal n M := by
  suffices ∀ d, ∀ (M : Nat → Nat → CReal) (a b : Nat), a < n → b < n → a < b → b - a = d →
      vkAlgDetReal n (vkSwapRows M a b) = -vkAlgDetReal n M by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact this (r2 - r1) M r1 r2 hr1 hr2 hlt rfl
    · have hEq : vkAlgDetReal n (vkSwapRows M r1 r2) = vkAlgDetReal n (vkSwapRows M r2 r1) := by
        apply vk_detReal_congr; intro r c _ _; dsimp only [vkSwapRows]
        by_cases h1 : r = r1
        · subst h1; simp [hne]
        · by_cases h2 : r = r2
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [show (fun r c => if r = r1 then M r2 c else if r = r2 then M r1 c else M r c) =
          vkSwapRows M r1 r2 from rfl, hEq]
      exact this (r1 - r2) M r2 r1 hr2 hr1 hgt rfl
  intro d; induction d with
  | zero => intro _ _ _ _ _ hab hsub; omega
  | succ k ih =>
    intro M a b ha hb hab hsub
    cases k with
    | zero =>
      have hb1 : b = a + 1 := by omega
      subst hb1; exact vk_detReal_swap_adj_rows n M a hb
    | succ m =>
      let M1 := vkSwapRows M (b - 1) b
      let M2 := vkSwapRows M1 a (b - 1)
      let M3 := vkSwapRows M2 (b - 1) b
      have hEq : vkAlgDetReal n (vkSwapRows M a b) = vkAlgDetReal n M3 := by
        apply vk_detReal_congr; intro r c _ _
        dsimp only [M3, M2, M1, vkSwapRows]
        by_cases h1 : r = a
        · rw [h1]; simp [show a ≠ b - 1 by omega, show a ≠ b by omega]
        · by_cases h2 : r = b
          · rw [h2]
            simp [show b ≠ b - 1 by omega, show b ≠ a by omega, show b - 1 ≠ a by omega,
              show a ≠ b - 1 by omega, show a ≠ b by omega]
          · by_cases h3 : r = b - 1
            · rw [h3]
              simp [show b - 1 ≠ a by omega, show b - 1 ≠ b by omega, show b ≠ a by omega,
                show b ≠ b - 1 by omega]
            · simp [h1, h2, h3]
      have hM3Eq : M3 = vkSwapRows M2 (b - 1) ((b - 1) + 1) := by
        funext r c; simp [M3, show b - 1 + 1 = b by omega]
      have hM1Eq : M1 = vkSwapRows M (b - 1) ((b - 1) + 1) := by
        funext r c; simp [M1, show b - 1 + 1 = b by omega]
      rw [hEq, hM3Eq, vk_detReal_swap_adj_rows n M2 (b - 1) (by omega),
        ih M1 a (b - 1) ha (by omega) (by omega) (by omega),
        hM1Eq, vk_detReal_swap_adj_rows n M (b - 1) (by omega)]
      grind

/-- **Exact Bareiss Fraction-Free Elimination Step Theorem**:
for an `(m + 1) × (m + 1)` matrix `M` (`m ≥ 1`) with nonzero pivot `a = M 0 0 ≠ 0`, previous
pivot `p`, and updated `m × m` matrix `M'` satisfying
`p * M' i j = a * M (i+1) (j+1) - M (i+1) 0 * M 0 (j+1)`:
`a^(m - 1) * det(M) = p^m * det(M')`! -/
public theorem vkAlg_detReal_bareiss_step (m : Nat) (hm : 1 ≤ m) (M M' : Nat → Nat → CReal)
    (p : CReal) (ha : M 0 0 ≠ (0 : CReal))
    (hstep : ∀ i j, i < m → j < m →
      p * M' i j = M 0 0 * M (i + 1) (j + 1) - M (i + 1) 0 * M 0 (j + 1)) :
    vkAlgRealPow (M 0 0) (m - 1) * vkAlgDetReal (m + 1) M =
      vkAlgRealPow p m * vkAlgDetReal m M' := by
  let a := M 0 0
  let M1 : Nat → Nat → CReal := fun r c => if c = 0 then M r 0 else a * M r c
  have hM1 : vkAlgDetReal (m + 1) M1 = vkAlgRealPow a m * vkAlgDetReal (m + 1) M := by
    suffices ∀ t, t ≤ m →
        vkAlgDetReal (m + 1) (fun r c => if 0 < c ∧ c ≤ t then a * M r c else M r c) =
          vkAlgRealPow a t * vkAlgDetReal (m + 1) M by
      rw [← this m (Nat.le_refl _)]
      apply vk_detReal_congr; intro r c _ hc; dsimp only [M1]
      by_cases hc0 : c = 0
      · subst hc0; simp
      · simp [hc0, show 0 < c by omega, show c ≤ m by omega]
    intro t; induction t with
    | zero =>
      intro _; simp only [vkAlgRealPow, CReal.one_mul]
      apply vk_detReal_congr; intro r c _ _; simp; intro h1 h2; omega
    | succ k ih =>
      intro hk
      let Mt : Nat → Nat → CReal := fun r c => if 0 < c ∧ c ≤ k then a * M r c else M r c
      have hEq : vkAlgDetReal (m + 1) (fun r c => if 0 < c ∧ c ≤ k + 1 then a * M r c else M r c) =
          vkAlgDetReal (m + 1) (fun r c => if c = k + 1 then a * Mt r (k + 1) else Mt r c) := by
        apply vk_detReal_congr; intro r c _ _; dsimp only [Mt]
        by_cases hck : c = k + 1
        · subst hck; simp [show 0 < k + 1 by omega, show ¬ (k + 1 ≤ k) by omega]
        · by_cases hle : 0 < c ∧ c ≤ k
          · simp [hck, hle, show c ≤ k + 1 by omega]
          · have hnl : ¬ (0 < c ∧ c ≤ k + 1) := by omega
            simp [hck, hle, hnl]
      rw [hEq, vkAlg_detReal_col_scale (m + 1) Mt (k + 1) a (by omega), ih (by omega)]
      simp only [vkAlgRealPow]; grind
  let M2 : Nat → Nat → CReal := fun r c =>
    if c = 0 then M r 0 else a * M r c - M 0 c * M r 0
  have hM2 : vkAlgDetReal (m + 1) M2 = vkAlgDetReal (m + 1) M1 := by
    suffices ∀ t, t ≤ m →
        vkAlgDetReal (m + 1) (fun r c =>
          if 0 < c ∧ c ≤ t then a * M r c - M 0 c * M r 0 else M1 r c) =
        vkAlgDetReal (m + 1) M1 by
      rw [← this m (Nat.le_refl _)]
      apply vk_detReal_congr; intro r c _ hc; dsimp only [M2, M1]
      by_cases hc0 : c = 0
      · subst hc0; simp
      · simp [hc0, show 0 < c by omega, show c ≤ m by omega]
    intro t; induction t with
    | zero =>
      intro _; apply vk_detReal_congr; intro r c _ _; simp; intro h1 h2; omega
    | succ k ih =>
      intro hk
      let Mt : Nat → Nat → CReal := fun r c =>
        if 0 < c ∧ c ≤ k then a * M r c - M 0 c * M r 0 else M1 r c
      have hEq : vkAlgDetReal (m + 1) (fun r c =>
          if 0 < c ∧ c ≤ k + 1 then a * M r c - M 0 c * M r 0 else M1 r c) =
          vkAlgDetReal (m + 1) (fun r c =>
            if c = k + 1 then Mt r (k + 1) + (-M 0 (k + 1)) * Mt r 0 else Mt r c) := by
        apply vk_detReal_congr; intro r c _ _; dsimp only [Mt, M1]
        by_cases hck : c = k + 1
        · subst hck; simp [show 0 < k + 1 by omega, show ¬ (k + 1 ≤ k) by omega]; grind
        · by_cases hle : 0 < c ∧ c ≤ k
          · simp [hck, hle, show c ≤ k + 1 by omega]
          · have hnl : ¬ (0 < c ∧ c ≤ k + 1) := by omega
            simp [hck, hle, hnl]
      rw [hEq, vk_detReal_add_col_mul (m + 1) Mt (k + 1) 0 (-M 0 (k + 1))
        (by omega) (by omega) (by omega), ih (by omega)]
  have hM2_exp : vkAlgDetReal (m + 1) M2 = a * (vkAlgRealPow p m * vkAlgDetReal m M') := by
    rw [vkAlg_detReal_row0_unit m M2 (fun c hc _ => by
      dsimp only [M2]; simp [show c ≠ 0 by omega]; dsimp only [a]; grind)]
    have h00 : M2 0 0 = a := by simp [M2, a]
    have hsub : vkAlgDetReal m (fun r c => M2 (r + 1) (c + 1)) =
        vkAlgDetReal m (fun r c => p * M' r c) := by
      apply vk_detReal_congr; intro r c hr hc
      dsimp only [M2]; simp only [show c + 1 ≠ 0 by omega, ↓reduceIte]
      rw [hstep r c hr hc]; dsimp only [a]; grind
    rw [h00, hsub, vkAlg_detReal_scale_all]
  have hPow : vkAlgRealPow a m = a * vkAlgRealPow a (m - 1) := by
    rw [show m = (m - 1) + 1 by omega]; rfl
  have hTot : a * (vkAlgRealPow a (m - 1) * vkAlgDetReal (m + 1) M) =
      a * (vkAlgRealPow p m * vkAlgDetReal m M') := by
    rw [← CReal.mul_assoc, ← hPow, ← hM1, ← hM2, hM2_exp]
  have hDiff : a * (vkAlgRealPow a (m - 1) * vkAlgDetReal (m + 1) M -
      vkAlgRealPow p m * vkAlgDetReal m M') = (0 : CReal) := by
    grind
  rcases CReal.mul_eq_zero_iff.mp hDiff with ha0 | hz
  · exact absurd ha0 ha
  · grind

/-- **Exact Bivariate Sylvester Resultant Projection Theorem
(`vkAlg_resultant_vanishes_on_common_root`)**:
if `(u, v) ∈ CReal²` satisfies `F(u, v) = 0 ∧ G(u, v) = 0`, then **`Res_v(F, G)(u) = 0`**! -/
public theorem vkAlg_resultant_vanishes_on_common_root {f g : VkAlgPoly2} {dv1 dv2 : Nat}
    {u v : CReal} (hn : 0 < dv1 + dv2) (hfLen : f.length ≤ dv1 + 1) (hgLen : g.length ≤ dv2 + 1)
    (hf0 : vkAlgEvalPoly2Real f u v = (0 : CReal))
    (hg0 : vkAlgEvalPoly2Real g u v = (0 : CReal)) :
    vkAlgResultantReal f g dv1 dv2 u = (0 : CReal) := by
  let N := dv1 + dv2
  let S := vkAlgSylvesterEntry f g dv1 dv2 u
  let w : Nat → CReal := fun c => vkAlgRealPow v (N - 1 - c)
  have hrow0 : ∀ r, r < N → vkRowVecSum S w r N = (0 : CReal) := by
    intro r hr
    by_cases htop : r < dv2
    · rw [vk_rowVecSum_sylv_top f g dv1 dv2 u v r htop,
        vk_poly2PowSum_eq f u v (dv1 + 1) hfLen, hf0, CReal.mul_zero]
    · have hk : r - dv2 < dv1 := by omega
      have hrEq : dv2 + (r - dv2) = r := by omega
      rw [← hrEq, vk_rowVecSum_sylv_bot f g dv1 dv2 u v (r - dv2) hk,
        vk_poly2PowSum_eq g u v (dv2 + 1) hgLen, hg0, CReal.mul_zero]
  let Mk (m : Nat) : Nat → Nat → CReal := fun r c =>
    if c = N - 1 then S r (N - 1) + vkRowVecSum S w r m else S r c
  have hMkDet : ∀ m, m ≤ N - 1 → vkAlgDetReal N (Mk m) = vkAlgDetReal N S := by
    intro m; induction m with
    | zero =>
      intro _; apply vk_detReal_congr; intro r c _ _
      dsimp only [Mk, vkRowVecSum]
      split
      · rename_i hc; rw [hc]; exact CReal.add_zero _
      · rfl
    | succ k ih =>
      intro hk
      have hcongr : vkAlgDetReal N (Mk (k + 1)) =
          vkAlgDetReal N (fun r c =>
            if c = N - 1 then Mk k r (N - 1) + w k * Mk k r k else Mk k r c) := by
        apply vk_detReal_congr; intro r c _ _
        dsimp only [Mk, vkRowVecSum]
        have hkne : k ≠ N - 1 := by omega
        split
        · simp; grind
        · rfl
      rw [hcongr,
        vk_detReal_add_col_mul N (Mk k) (N - 1) k (w k) (by omega) (by omega) (by omega),
        ih (by omega)]
  unfold vkAlgResultantReal
  rw [← hMkDet (N - 1) (Nat.le_refl _)]
  apply vk_detReal_zero_col N (Mk (N - 1)) (N - 1) (by omega)
  intro r hr
  dsimp only [Mk]; simp only [↓reduceIte]
  have hN : N = (N - 1) + 1 := by omega
  have hsum := hrow0 r hr
  rw [hN] at hsum; unfold vkRowVecSum at hsum
  have hwLast : w (N - 1) = (1 : CReal) := by dsimp [w]; rw [Nat.sub_self]; rfl
  rw [hwLast, CReal.mul_one] at hsum
  rw [CReal.add_comm]; exact hsum

/-- **Exact Curve-in-Halfspace Containment Soundness (`vkAlg_cert_curve_in_halfspace_sound`)**:
if `v : [u0, u1] → CReal` is a continuous branch of `F(u, v) = 0`, `A*u_mid + B*v(u_mid) + C > 0`,
`Res_v(F, A*u + B*v + C)(u) ≠ 0` on `(u0, u1)`, and endpoints satisfy `≥ 0`, then
**`∀ u ∈ [u0, u1], A*u + B*v(u) + C ≥ 0`** (and strictly `> 0` on `(u0, u1)`)! -/
public theorem vkAlg_cert_curve_in_halfspace_sound {f : VkAlgPoly2} {a b c : Int}
    {dv : Nat} {u0 u1 uMid : CReal} {v : CReal → CReal}
    (hfLen : f.length ≤ dv + 1)
    (hbranch : ∀ u, u0 ≤ u → u ≤ u1 → vkAlgEvalPoly2Real f u (v u) = (0 : CReal))
    (hlinIvt : ∀ x y : CReal, u0 ≤ x → x < y → y ≤ u1 →
      let h : CReal → CReal := fun u =>
        CReal.ofRat (a : Rat) * u + CReal.ofRat (b : Rat) * v u + CReal.ofRat (c : Rat)
      (h x < (0 : CReal) ∧ (0 : CReal) < h y) ∨ ((0 : CReal) < h x ∧ h y < (0 : CReal)) →
      ∃ z : CReal, x < z ∧ z < y ∧ h z = (0 : CReal))
    (hmidIn : u0 < uMid ∧ uMid < u1)
    (hmidPos : (0 : CReal) < CReal.ofRat (a : Rat) * uMid +
      CReal.ofRat (b : Rat) * v uMid + CReal.ofRat (c : Rat))
    (hresNe : ∀ u : CReal, u0 < u → u < u1 →
      vkAlgResultantReal f (vkAlgLinPoly2 a b c) dv 1 u ≠ (0 : CReal))
    (hep0 : (0 : CReal) ≤ CReal.ofRat (a : Rat) * u0 +
      CReal.ofRat (b : Rat) * v u0 + CReal.ofRat (c : Rat))
    (hep1 : (0 : CReal) ≤ CReal.ofRat (a : Rat) * u1 +
      CReal.ofRat (b : Rat) * v u1 + CReal.ofRat (c : Rat)) :
    (∀ u : CReal, u0 < u → u < u1 →
      (0 : CReal) < CReal.ofRat (a : Rat) * u +
        CReal.ofRat (b : Rat) * v u + CReal.ofRat (c : Rat)) ∧
    (∀ u : CReal, u0 ≤ u → u ≤ u1 →
      (0 : CReal) ≤ CReal.ofRat (a : Rat) * u +
        CReal.ofRat (b : Rat) * v u + CReal.ofRat (c : Rat)) := by
  let h : CReal → CReal := fun u =>
    CReal.ofRat (a : Rat) * u + CReal.ofRat (b : Rat) * v u + CReal.ofRat (c : Rat)
  have hlinEval : ∀ u w : CReal, vkAlgEvalPoly2Real (vkAlgLinPoly2 a b c) u w =
      CReal.ofRat (a : Rat) * u + CReal.ofRat (b : Rat) * w + CReal.ofRat (c : Rat) := by
    intro u w
    simp only [vkAlgLinPoly2, vkAlgEvalPoly2Real, vkAlgEvalPoly1Real]; grind
  have hnoZero : ∀ z : CReal, u0 < z → z < u1 → h z ≠ (0 : CReal) := by
    intro z hz0 hz1 hzh
    have hL0 : vkAlgEvalPoly2Real (vkAlgLinPoly2 a b c) z (v z) = (0 : CReal) := by
      rw [hlinEval]; exact hzh
    have hR0 := vkAlg_resultant_vanishes_on_common_root (dv1 := dv) (dv2 := 1) (by omega)
      hfLen (by simp [vkAlgLinPoly2]) (hbranch z hz0.1 hz1.1) hL0
    exact hresNe z hz0 hz1 hR0
  have hopen : ∀ u : CReal, u0 < u → u < u1 → (0 : CReal) < h u := by
    intro u hu0 hu1
    rcases CReal.le_total (0 : CReal) (h u) with hge | hle
    · exact ⟨hge, fun h0 => hnoZero u hu0 hu1 h0.symm⟩
    · exfalso
      have hneg : h u < (0 : CReal) := ⟨hle, hnoZero u hu0 hu1⟩
      rcases CReal.le_total u uMid with hleM | hleM
      · have hltM : u < uMid := ⟨hleM, fun heq => by rw [heq] at hneg; grind⟩
        obtain ⟨z, hz1, hz2, hzh⟩ :=
          hlinIvt u uMid hu0.1 hltM hmidIn.2.1 (Or.inl ⟨hneg, hmidPos⟩)
        exact hnoZero z (by grind) (by grind) hzh
      · have hltM : uMid < u := ⟨hleM, fun heq => by rw [← heq] at hneg; grind⟩
        obtain ⟨z, hz1, hz2, hzh⟩ :=
          hlinIvt uMid u hmidIn.1.1 hltM hu1.1 (Or.inr ⟨hmidPos, hneg⟩)
        exact hnoZero z (by grind) (by grind) hzh
  refine ⟨hopen, fun u hu0 hu1 => ?_⟩
  by_cases h0 : u = u0
  · subst h0; exact hep0
  · by_cases h1 : u = u1
    · subst h1; exact hep1
    · exact (hopen u ⟨hu0, Ne.symm h0⟩ ⟨hu1, h1⟩).1

/-- **Exact Algebraic Curve Disjointness Soundness (`vkAlg_alg_curves_disjoint_sound`)**:
if `Res_v(F, G)(u) ≠ 0` across `(uL, uR)`, then `F(u, v) = 0` and `G(u, v) = 0` have ZERO common
real points `(u, v) ∈ (uL, uR) × CReal`! -/
public theorem vkAlg_alg_curves_disjoint_sound {f g : VkAlgPoly2} {dv1 dv2 : Nat}
    {uL uR : CReal} (hn : 0 < dv1 + dv2) (hfLen : f.length ≤ dv1 + 1) (hgLen : g.length ≤ dv2 + 1)
    (hresNe : ∀ u : CReal, uL < u → u < uR →
      vkAlgResultantReal f g dv1 dv2 u ≠ (0 : CReal)) :
    ∀ u v : CReal, uL < u → u < uR →
      ¬ (vkAlgEvalPoly2Real f u v = (0 : CReal) ∧ vkAlgEvalPoly2Real g u v = (0 : CReal)) := by
  intro u v huL huR ⟨hf0, hg0⟩
  exact hresNe u huL huR
    (vkAlg_resultant_vanishes_on_common_root hn hfLen hgLen hf0 hg0)

/-! ## 3. Exact Chebyshev & Cyclotomic Polar-Rotation Identities -/

/-- **Exact Chebyshev & Cyclotomic `SO(2)` Polar-Rotation Theorem
(`vkAlg_cyclotomic_chebyshev_exact`)**:
For any `(c, s) ∈ CReal²` on the unit circle (`c^2 + s^2 = 1`):
1. `T_k(c) = cos(k θ)` for all `k : Nat`;
2. `s * S_k(2 c) = sin((k + 1) θ)` for all `k : Nat`;
3. `det(R(c, s)) = 1` and `R(c, s)^T R(c, s) = I` (`SO(2)` exact orthogonality)! -/
public theorem vkAlg_cyclotomic_chebyshev_exact (c s : CReal) (hu : c * c + s * s = (1 : CReal)) :
    (∀ k : Nat, vkAlgEvalPoly1Real (vkAlgChebT k) c = (vkAlgRotStep c s k).1) ∧
    (∀ k : Nat, s * vkAlgEvalPoly1Real (vkAlgChebS k) ((2 : CReal) * c) =
      (vkAlgRotStep c s (k + 1)).2) ∧
    vkAlgRot2Det c s = (1 : CReal) ∧ vkAlgRot2Ortho c s := by
  have hT : ∀ k, vkAlgEvalPoly1Real (vkAlgChebTPair k).1 c = (vkAlgRotStep c s k).1 ∧
      vkAlgEvalPoly1Real (vkAlgChebTPair k).2 c = (vkAlgRotStep c s (k + 1)).1 := by
    intro k; induction k with
    | zero =>
      simp only [vkAlgChebTPair, vkAlgEvalPoly1Real, vkAlgRotStep]
      have h0c : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
      have h1c : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
      rw [h0c, h1c]; exact ⟨by grind, by grind⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      simp only [vkAlgChebTPair]
      rw [vkAlgEvalPoly1Real_sub, vkAlgEvalPoly1Real_scale]
      simp only [vkAlgEvalPoly1Real, ih.1, ih.2]
      have h0c : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
      have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
      rw [h0c, h2c]
      change CReal.ofRat (2 : Rat) * ((0 : CReal) + c * (vkAlgRotStep c s (m + 1)).1) -
          (vkAlgRotStep c s m).1 = (vkAlgRotStep c s (m + 2)).1
      simp only [vkAlgRotStep]
      grind
  have hS : ∀ k, s * vkAlgEvalPoly1Real (vkAlgChebSPair k).1 ((2 : CReal) * c) =
        (vkAlgRotStep c s (k + 1)).2 ∧
      s * vkAlgEvalPoly1Real (vkAlgChebSPair k).2 ((2 : CReal) * c) =
        (vkAlgRotStep c s (k + 2)).2 := by
    intro k; induction k with
    | zero =>
      simp only [vkAlgChebSPair, vkAlgEvalPoly1Real, vkAlgRotStep]
      have h0c : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
      have h1c : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
      rw [h0c, h1c]; exact ⟨by grind, by grind⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      simp only [vkAlgChebSPair]
      rw [vkAlgEvalPoly1Real_sub]
      simp only [vkAlgEvalPoly1Real]
      have h0c : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
      rw [h0c]
      have hmul : s * ((0 : CReal) +
          (2 : CReal) * c * vkAlgEvalPoly1Real (vkAlgChebSPair m).2 ((2 : CReal) * c) -
          vkAlgEvalPoly1Real (vkAlgChebSPair m).1 ((2 : CReal) * c)) =
          (2 : CReal) * c * (s * vkAlgEvalPoly1Real (vkAlgChebSPair m).2 ((2 : CReal) * c)) -
          s * vkAlgEvalPoly1Real (vkAlgChebSPair m).1 ((2 : CReal) * c) := by grind
      rw [hmul, ih.1, ih.2]
      simp only [vkAlgRotStep]; grind
  refine ⟨fun k => (hT k).1, fun k => (hS k).1, ?_, ?_⟩
  · unfold vkAlgRot2Det; grind
  · unfold vkAlgRot2Ortho; exact ⟨hu, by grind, by grind, by grind⟩

#assert_std3 vkAlg_poly_ivt_creal
#assert_std3 vkAlg_sturm_sign_variation_sound
#assert_std3 vkAlg_sturm_exact_count
#assert_std3 vkAlg_algreal_refine_preserves_unique_root
#assert_std3 vkAlg_algreal_cmp_exact
#assert_std3 vkAlg_detReal_congr
#assert_std3 vkAlg_detReal_zero_col
#assert_std3 vkAlg_detReal_one
#assert_std3 vkAlg_detReal_col_scale
#assert_std3 vkAlg_detReal_scale_all
#assert_std3 vkAlg_detReal_row0_unit
#assert_std3 vkAlg_detReal_swap_rows
#assert_std3 vkAlg_detReal_bareiss_step
#assert_std3 vkAlg_resultant_vanishes_on_common_root
#assert_std3 vkAlg_cert_curve_in_halfspace_sound
#assert_std3 vkAlg_alg_curves_disjoint_sound
#assert_std3 vkAlg_cyclotomic_chebyshev_exact

end LeanQbe.T.Examples.BRep.Proofs
