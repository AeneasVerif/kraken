/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0TopMPool
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0DepthPsd
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0PwqDuality
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanGrind
import Init.Grind
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0SupportRecoveryCore`: Abstract Top-`M` Support Identification & Quadratic Recovery

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, over `ℚ^p` and EVERY `[ArchimedeanField R]`)
foundation for certified **Unique-Support Identification**, **Top-`r` Support Containment**, and
**Sharp `2 * tol` Within-Support Primal Parameter & Residual Distance (`‖β̂ - β*‖₂`)** bounds:

1. **Abstract Model-Independent Top-`M` Rashomon Support Recovery**:
   - `TopMRashomonCertR` abstracting certified `tol`-optimal Top-`M` pools over any feasibility
     predicate `FeasR` and objective `objR`.
   - `topm_near_opt_unique_support_R`, `topm_unique_support_of_gap_R`,
     `topm_unique_support_of_wire_gap_R`, `topm_unique_support_of_singleton_pool_R`,
     `topm_unique_support_R`, and `topm_topr_support_containment_R` (plus `ℚ` corollaries).
   - Direct constructors from `L0TopMPoolInv` and `L0TopMMinEffectPoolInv`.
2. **Same-Support Ray Feasibility (`SameSuppRayFeas`)**:
   - Unconditional small-`t` same-support ray feasibility for `BoxFeasR ∧ CardFeasR ∧ CompDisjoint`
     without sign restrictions, and full-segment `(0, 1)` feasibility (including `MinEffectFeasR`)
     under same-sign coordinates or nonnegative boxes (`NonnegBox`).
3. **Quadratic `ℓ₀` (`UnifiedProb.l0ObjR`) Within-Support Growth & Sharp `2 * tol` Recovery**:
   - Convex-combination and midpoint growth inequalities, sharp `2 * tol` master energy bound
     `‖X(β - β*)‖₂² + ∑ ρ_j (β_j - β*_j)² ≤ 2 * tol`, and three sharp corollaries: active-support
     ridge (`ρ_S`), Restricted Strong Convexity (`μ_K`, even at `ρ = 0`), and Subspace Depth-PSD
     curvature directly consuming `L0DepthPsd.sdd_psd_split_quad_ge_R` (even at `ρ = 0`).
   - Combined global unique-support + primal-distance master theorems over `R` and `ℚ`.

Piecewise-quadratic `ℓ₀` (`pwqL0ObjR`) convexity, unclipped strong convexity, and global recovery
theorems live in `LeanQbe.T.Examples.NumOpt.Spec.L0.L0SupportRecovery` (which re-exports this
module).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField
open scoped ArchimedeanGrind

/-! ## 0. Ordered-Field Helpers & Generalized `t → 0+` Sharp `2 * tol` Extractor -/

section CoreKit

variable {R : Type u} [ArchimedeanField R]

private local instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem sr_half_two : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]
  exact congrArg ofRat (by grind)

private theorem sr_two_half : ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
  rw [mul_comm]; exact sr_half_two

private theorem sr_not_le {a b : R} (h : a < b) : ¬(b ≤ a) := (lt_iff_le_not_le.mp h).2

private theorem sr_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩

private theorem sr_le_of_not_lt {a b : R} (h : ¬(b < a)) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact False.elim (h (sr_lt_of_not_le hab))

private theorem sr_ne_of_gt {a b : R} (h : b < a) : a ≠ b :=
  fun heq => sr_not_le h (heq ▸ le_refl b)

private theorem sr_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  sr_lt_of_not_le fun h => sr_not_le h2 (le_trans h h1)

private theorem sr_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  sr_lt_of_not_le fun h => sr_not_le h1 (le_trans h2 h)

private theorem sr_lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  lt_iff_le_not_le.mpr ⟨hle, fun hba => hne (le_antisymm hle hba)⟩

private theorem sr_add_le {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

private theorem sr_sub_le {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  grind

private theorem sr_sub_nn {a b : R} (h : b ≤ a) : 0 ≤ a - b := by grind

private theorem sr_sub_pos {a b : R} (h : b < a) : 0 < a - b := by
  have h1 : b + (-b) < a + (-b) := by
    refine lt_iff_le_not_le.mpr ⟨add_le_add_right (le_of_lt h) (-b), fun hle => ?_⟩
    exact sr_not_le h (le_of_add_le_add_right hle)
  rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

private theorem sr_sub_le_swap {a b c : R} (h : a - b ≤ c) : a - c ≤ b := by grind

private theorem sr_le_convex_comb {a b t l : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1)
    (ha : l ≤ a) (hb : l ≤ b) : l ≤ (ofRat 1 - t) * a + t * b := by
  have h1 := mul_le_mul_of_nonneg_left ha (sr_sub_nn ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  have hs := sr_add_le h1 h2
  have hself : (ofRat 1 - t) * l + t * l = l := by grind
  rwa [hself] at hs

private theorem sr_convex_comb_le {a b t u : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1)
    (ha : a ≤ u) (hb : b ≤ u) : (ofRat 1 - t) * a + t * b ≤ u := by
  have h1 := mul_le_mul_of_nonneg_left ha (sr_sub_nn ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  have hs := sr_add_le h1 h2
  have hself : (ofRat 1 - t) * u + t * u = u := by grind
  rwa [hself] at hs

private theorem sr_asym_l1_convex {lp ln : Rat} (hlam : 0 ≤ lp + ln)
    {t a b : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) :
    let z := (ofRat 1 - t) * a + t * b
    ofRat lp * posPartR z + ofRat ln * negPartR z ≤
      (ofRat 1 - t) * (ofRat lp * posPartR a + ofRat ln * negPartR a) +
      t * (ofRat lp * posPartR b + ofRat ln * negPartR b) := by
  intro z; rw [asym_l1_decomp, asym_l1_decomp, asym_l1_decomp]
  have hcoeff_nn : (0 : R) ≤ (ofRat lp + ofRat ln) / ofRat 2 := by
    rw [← ofRat_add]; exact div_nonneg (ofRat_nonneg hlam) ofRat_two_pos
  have habs : absR z ≤ (ofRat 1 - t) * absR a + t * absR b := by
    dsimp only [z]; have ht := absR_triangle ((ofRat 1 - t) * a) (t * b)
    rwa [absR_mul, absR_mul, absR_of_nonneg (sr_sub_nn ht1), absR_of_nonneg ht0] at ht
  have hm := add_le_add_right (mul_le_mul_of_nonneg_left habs hcoeff_nn)
    (((ofRat lp - ofRat ln) / ofRat 2) * z)
  dsimp only [z] at hm ⊢
  grind

public section

/-- **Generalized `t → 0+` Sharp `2 * tol` Strong-Convexity Extractor on `(0, t0)` (`<= std3`):**
For any ray length `0 < t0 ≤ 1` and quadratic growth energy `Q : R`, if
`F_star ≤ (1 - t) F_star + t F_out - (1/2) t (1 - t) Q` for all `0 < t < t0`, then
`Q ≤ ofRat (2 * tol)` with ZERO factor loss. -/
public theorem strong_convexity_finish_ray_R {F_star F_out Q t0 : R} {tol : Rat}
    (ht0_pos : 0 < t0) (ht0_le1 : t0 ≤ ofRat 1) (hle_opt : F_star ≤ F_out)
    (hgap : F_out - F_star ≤ ofRat tol)
    (hstep : ∀ t : R, 0 < t → t < t0 →
      F_star ≤ (ofRat 1 - t) * F_star + t * F_out -
        ofRat (1 / 2) * t * (ofRat 1 - t) * Q) :
    Q ≤ ofRat (2 * tol) := by
  have htol_nn : (0 : R) ≤ ofRat tol := le_trans (sr_sub_nn hle_opt) hgap
  have h2tol_nn : (0 : R) ≤ ofRat (2 * tol) := by
    rw [ofRat_mul]; exact mul_nonneg (le_of_lt ofRat_two_pos) htol_nn
  let B : R := ofRat (2 * tol)
  have hbound : ∀ t : R, 0 < t → t < t0 → (ofRat 1 - t) * Q ≤ B := by
    intro t ht0 ht_lt
    have hs := hstep t ht0 ht_lt
    have hmul_gap := mul_le_mul_of_nonneg_left hgap (le_of_lt ht0)
    have hmul_t : t * (ofRat (1 / 2) * (ofRat 1 - t) * Q) ≤ t * ofRat tol := by
      have h1 : ofRat (1 / 2) * t * (ofRat 1 - t) * Q ≤ t * (F_out - F_star) := by grind
      exact le_trans (by grind) (le_trans h1 hmul_gap)
    have hcancel_t : ofRat (1 / 2) * (ofRat 1 - t) * Q ≤ ofRat tol := by
      by_cases hle : ofRat (1 / 2) * (ofRat 1 - t) * Q ≤ ofRat tol
      · exact hle
      · exact False.elim
          (sr_not_le (mul_lt_mul_of_pos_left (sr_lt_of_not_le hle) ht0) hmul_t)
    have hmul2 := mul_le_mul_of_nonneg_left hcancel_t (le_of_lt (ofRat_two_pos (R := R)))
    dsimp only [B]; rw [ofRat_mul]
    have hlhs : ofRat (R := R) 2 * (ofRat (1 / 2) * (ofRat 1 - t) * Q) =
        (ofRat 1 - t) * Q := by
      calc ofRat (R := R) 2 * (ofRat (1 / 2) * (ofRat 1 - t) * Q)
          = (ofRat 2 * ofRat (1 / 2)) * ((ofRat 1 - t) * Q) := by ac_rfl
        _ = ofRat 1 * ((ofRat 1 - t) * Q) := by rw [sr_two_half]
        _ = (ofRat 1 - t) * Q := one_mul _
    rwa [hlhs] at hmul2
  by_cases hle : Q ≤ B
  · exact hle
  · exfalso
    have hBQ : B < Q := sr_lt_of_not_le hle
    have hQpos : 0 < Q := sr_lt_of_le_of_lt h2tol_nn hBQ
    have hgapQB : 0 < Q - B := sr_sub_pos hBQ
    let t : R := minR (t0 / ofRat 2) ((Q - B) / (ofRat 2 * Q))
    have ht_pos : 0 < t :=
      lt_minR (div_pos ht0_pos ofRat_two_pos) (div_pos hgapQB (mul_pos ofRat_two_pos hQpos))
    have h2eq : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
      rw [← ofRat_add]; exact congrArg ofRat (by grind)
    have ht0_half_lt : t0 / ofRat 2 < t0 := by
      rw [div_lt_iff ofRat_two_pos, h2eq, left_distrib, mul_one]
      have h := add_le_add_left (le_of_lt ht0_pos) t0; rw [add_zero] at h
      exact sr_lt_of_le_of_ne h (fun heq => sr_ne_of_gt ht0_pos (by grind))
    have ht_lt : t < t0 := sr_lt_of_le_of_lt (minR_le_left _ _) ht0_half_lt
    have _ := ht0_le1
    have hts := hbound t ht_pos ht_lt
    have hmul := mul_le_mul_of_nonneg_right
      (minR_le_right _ _ : t ≤ (Q - B) / (ofRat 2 * Q)) (le_of_lt hQpos)
    have hcancel : (Q - B) / (ofRat 2 * Q) * Q = (Q - B) / ofRat 2 := by
      have h2ne : ofRat (R := R) 2 ≠ 0 := sr_ne_of_gt ofRat_two_pos
      apply mul_right_cancel h2ne
      rw [div_mul_cancel h2ne, show (Q - B) / (ofRat 2 * Q) * Q * ofRat 2 =
        (Q - B) / (ofRat 2 * Q) * (ofRat 2 * Q) by ac_rfl,
        div_mul_cancel (sr_ne_of_gt (mul_pos ofRat_two_pos hQpos))]
    rw [hcancel] at hmul
    have hhalf : (Q - B) / ofRat 2 < Q - B := by
      rw [div_lt_iff ofRat_two_pos, h2eq, left_distrib, mul_one]
      exact sr_lt_of_le_of_ne (by grind) (fun heq => sr_ne_of_gt hgapQB (by grind))
    have hQsub : Q - B ≤ t * Q := by grind
    exact sr_not_le (sr_lt_of_le_of_lt hmul hhalf) hQsub

end

private theorem sr_div_bound_of_mul_le {a : Rat} {x : R} {b : Rat} (ha : 0 < a)
    (h : ofRat (R := R) a * x ≤ ofRat b) : x ≤ ofRat (R := R) (b / a) := by
  rw [ofRat_div b a (Rat.ne_of_gt ha), le_div_iff (ofRat_pos ha), mul_comm]; exact h

private theorem sr_suppEqR_symm {p : Nat} {β₁ β₂ : Fin p → R} (h : suppEqR β₁ β₂) :
    suppEqR β₂ β₁ := fun j => (h j).symm

private theorem sr_suppEqR_refl {p : Nat} (β : Fin p → R) : suppEqR β β :=
  fun _ => Iff.rfl

end CoreKit

/-! ## 1. Abstract Model-Independent Top-`M` Rashomon Support-Recovery Theorems -/

/-- Certified `tol`-optimal Top-`M` Rashomon solution pool over any `[ArchimedeanField R]`,
feasibility predicate `FeasR`, and objective `objR`. Directly instantiated by `L0TopMPoolInv`,
`L0TopMMinEffectPoolInv`, `PwqTopMPoolInv`, and `PwqTopMMinEffectPoolInv`. -/
public structure TopMRashomonCertR {R : Type u} [ArchimedeanField R] {p : Nat}
    (FeasR : (Fin p → R) → Prop) (objR : (Fin p → R) → R)
    (M : Nat) (pool : TopMPool p) (tol : Rat) : Prop where
  len_le : pool.len ≤ M
  entry_feas : ∀ a : Nat, a < pool.len → FeasR (fun j => ofRat (pool.beta a j))
  entry_pHi : ∀ a : Nat, a < pool.len → objR (fun j => ofRat (pool.beta a j)) ≤ ofRat (pool.pHi a)
  distinct_supp : ∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b →
    ¬ suppEq (pool.beta a) (pool.beta b)
  sorted_pHi : ∀ a b : Nat, a ≤ b → b < pool.len → pool.pHi a ≤ pool.pHi b
  in_pool_opt : ∀ a : Nat, a < pool.len → ∀ β : Fin p → R, FeasR β →
    suppEqR β (fun j => ofRat (pool.beta a j)) →
    ofRat (pool.pHi a) - objR β ≤ ofRat tol
  out_pool_opt : ∀ β : Fin p → R, FeasR β →
    (∀ a : Nat, a < pool.len → ¬ suppEqR β (fun j => ofRat (pool.beta a j))) →
    pool.len = M ∧ 0 < M ∧ ofRat (pool.pHi (M - 1)) - objR β ≤ ofRat tol

section AbstractTopMRecovery

variable {R : Type u} [ArchimedeanField R]

public section

/-- Any non-empty certified Top-`M` pool automatically implies `0 ≤ tol`. -/
public theorem TopMRashomonCertR.tol_nonneg_of_pos {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol) (hpos : 0 < pool.len) : 0 ≤ tol := by
  have h1 := cert.in_pool_opt 0 hpos _ (cert.entry_feas 0 hpos) (sr_suppEqR_refl _)
  have h2 := cert.entry_pHi 0 hpos
  have h3 : (0 : R) ≤ ofRat tol := le_trans (sr_sub_nn h2) h1
  exact (ofRat_le_iff (R := R)).mp (by rwa [ofRat_zero])

/-- If a certified Top-`M` pool did not fill (`pool.len < M`), EVERY feasible vector shares the
exact support of one of the stored pool incumbents. -/
public theorem topm_all_feas_in_pool_of_lt_M_R {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol) (hlt : pool.len < M)
    {β' : Fin p → R} (hβ' : FeasR β') :
    ∃ a : Nat, a < pool.len ∧ suppEqR β' (fun j => ofRat (pool.beta a j)) := by
  by_cases hex : ∃ a : Nat, a < pool.len ∧ suppEqR β' (fun j => ofRat (pool.beta a j))
  · exact hex
  · exfalso
    have hnot : ∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j)) :=
      fun a ha hs => hex ⟨a, ha, hs⟩
    have ⟨hfull, _, _⟩ := cert.out_pool_opt β' hβ' hnot
    omega

/-- **Top-`r` Near-Optimal Support Containment (`[ArchimedeanField R]`, `<= std3`):**
For `1 ≤ r < pool.len`, EVERY feasible `β'` strictly below `pool.pHi r - tol` shares the exact
support of one of the first `r` pool slots (`a < r`). -/
public theorem topm_topr_support_containment_lt_R {p M r : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol)
    (hr_lt : r < pool.len) {β' : Fin p → R} (hβ' : FeasR β')
    (hlt : objR β' < ofRat (R := R) (pool.pHi r) - ofRat tol) :
    ∃ a : Nat, a < r ∧ suppEqR β' (fun j => ofRat (pool.beta a j)) := by
  by_cases hex : ∃ a : Nat, a < pool.len ∧ suppEqR β' (fun j => ofRat (pool.beta a j))
  · rcases hex with ⟨a, ha, hsupp⟩
    by_cases har : a < r
    · exact ⟨a, har, hsupp⟩
    · exfalso
      have hge : r ≤ a := Nat.le_of_not_lt har
      have hsort : ofRat (R := R) (pool.pHi r) ≤ ofRat (pool.pHi a) :=
        ofRat_le (cert.sorted_pHi r a hge ha)
      have hopt := cert.in_pool_opt a ha β' hβ' hsupp
      have hlb : ofRat (R := R) (pool.pHi r) - ofRat tol ≤ objR β' :=
        le_trans (sr_sub_le hsort (le_refl _)) (sr_sub_le_swap hopt)
      exact sr_not_le hlt hlb
  · exfalso
    have hnot : ∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j)) :=
      fun a ha hs => hex ⟨a, ha, hs⟩
    have ⟨hfull, hMpos, hout⟩ := cert.out_pool_opt β' hβ' hnot
    have hr_le : r ≤ M - 1 := by omega
    have hm_lt : M - 1 < pool.len := by omega
    have hsort : ofRat (R := R) (pool.pHi r) ≤ ofRat (pool.pHi (M - 1)) :=
      ofRat_le (cert.sorted_pHi r (M - 1) hr_le hm_lt)
    have hlb : ofRat (R := R) (pool.pHi r) - ofRat tol ≤ objR β' :=
      le_trans (sr_sub_le hsort (le_refl _)) (sr_sub_le_swap hout)
    exact sr_not_le hlt hlb

/-- **Top-`r` Support Containment Theorem (`[ArchimedeanField R]`, `<= std3`):**
For `1 ≤ r < pool.len`, if `ofRat (pool.pHi r) - ofRat tol > ofRat (pool.pHi (r - 1))`, then
EVERY feasible `β'` with `objR β' ≤ ofRat (pool.pHi (r - 1))` shares the exact support of one of
the first `r` pool slots (`∃ a < r, suppEqR β' (ofRat ∘ pool.beta a)`). -/
public theorem topm_topr_support_containment_R {p M r : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol)
    (_hr_pos : 1 ≤ r) (hr_lt : r < pool.len)
    (hgap : ofRat (R := R) (pool.pHi (r - 1)) < ofRat (pool.pHi r) - ofRat tol)
    {β' : Fin p → R} (hβ' : FeasR β') (hle : objR β' ≤ ofRat (pool.pHi (r - 1))) :
    ∃ a : Nat, a < r ∧ suppEqR β' (fun j => ofRat (pool.beta a j)) :=
  topm_topr_support_containment_lt_R cert hr_lt hβ' (sr_lt_of_le_of_lt hle hgap)

/-- **Near-Optimal Unique-Support Identification (`[ArchimedeanField R]`, `<= std3`):**
Whenever `2 ≤ pool.len`, ANY feasible `β'` with `objR β' < ofRat (pool.pHi 1) - ofRat tol` MUST
have the exact support of `pool.beta 0`. -/
public theorem topm_near_opt_unique_support_R {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol) (hlen : 2 ≤ pool.len)
    {β' : Fin p → R} (hβ' : FeasR β')
    (hlt : objR β' < ofRat (R := R) (pool.pHi 1) - ofRat tol) :
    suppEqR β' (fun j => ofRat (pool.beta 0 j)) := by
  rcases topm_topr_support_containment_lt_R (r := 1) cert (by omega) hβ' hlt with ⟨a, ha, hs⟩
  have ha0 : a = 0 := by omega
  rwa [ha0] at hs

/-- **Unique-Support Identification from Certified Gap (`[ArchimedeanField R]`, Case 1):**
If `2 ≤ pool.len` and `objR (ofRat ∘ pool.beta 0) < ofRat (pool.pHi 1) - ofRat tol`, then EVERY
feasible `β*` with `objR β* ≤ objR (ofRat ∘ pool.beta 0)` (in particular, every global minimizer)
satisfies `suppEqR β* (ofRat ∘ pool.beta 0)`. -/
public theorem topm_unique_support_of_gap_R {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol) (hlen : 2 ≤ pool.len)
    (hgap : objR (fun j => ofRat (pool.beta 0 j)) < ofRat (R := R) (pool.pHi 1) - ofRat tol)
    {βStar : Fin p → R} (hStar : FeasR βStar)
    (hle : objR βStar ≤ objR (fun j => ofRat (pool.beta 0 j))) :
    suppEqR βStar (fun j => ofRat (pool.beta 0 j)) :=
  topm_near_opt_unique_support_R cert hlen hStar (sr_lt_of_le_of_lt hle hgap)

/-- **Purely Wire-Checkable Unique-Support Identification (`[ArchimedeanField R]`, `<= std3`):**
If `2 ≤ pool.len` and the rational wire gap `tol < pool.pHi 1 - pool.pHi 0` holds, then EVERY
feasible `β*` with `objR β* ≤ objR (ofRat ∘ pool.beta 0)` (or `objR β* ≤ ofRat (pool.pHi 0)`)
satisfies `suppEqR β* (ofRat ∘ pool.beta 0)`. -/
public theorem topm_unique_support_of_wire_gap_R {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol) (hlen : 2 ≤ pool.len)
    (hwire : tol < pool.pHi 1 - pool.pHi 0)
    {βStar : Fin p → R} (hStar : FeasR βStar)
    (hle : objR βStar ≤ ofRat (pool.pHi 0)) :
    suppEqR βStar (fun j => ofRat (pool.beta 0 j)) := by
  have hgapR : ofRat (R := R) (pool.pHi 0) < ofRat (pool.pHi 1) - ofRat tol := by
    have hq : pool.pHi 0 < pool.pHi 1 - tol := by
      have h1 := Rat.add_lt_add_right (c := pool.pHi 0).mpr hwire
      have h2 := Rat.add_lt_add_right (c := -tol).mpr h1
      grind
    rw [← ofRat_sub]; exact ofRat_lt hq
  exact topm_near_opt_unique_support_R cert hlen hStar (sr_lt_of_le_of_lt hle hgapR)

/-- **Singleton-Pool Unique-Support Identification (`[ArchimedeanField R]`, Case 2, `<= std3`):**
When `pool.len = 1` and `2 ≤ M`, WITHOUT ANY gap or optimality check, EVERY feasible `β'` MUST
share the exact support of `pool.beta 0`. -/
public theorem topm_unique_support_of_singleton_pool_R {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol) (hlen : pool.len = 1) (hM : 2 ≤ M)
    {β' : Fin p → R} (hβ' : FeasR β') :
    suppEqR β' (fun j => ofRat (pool.beta 0 j)) := by
  rcases topm_all_feas_in_pool_of_lt_M_R cert (by omega) hβ' with ⟨a, ha, hs⟩
  have ha0 : a = 0 := by omega
  rwa [ha0] at hs

/-- **Combined Unique-Support Identification Hypothesis (Case 1 Gap OR Case 2 Singleton Pool):** -/
@[expose] public def TopMUniqueSuppHypR {R : Type u} [ArchimedeanField R] {p : Nat}
    (objR : (Fin p → R) → R) (M : Nat) (pool : TopMPool p) (tol : Rat) : Prop :=
  (2 ≤ pool.len ∧ objR (fun j => ofRat (pool.beta 0 j)) < ofRat (pool.pHi 1) - ofRat tol) ∨
  (pool.len = 1 ∧ 2 ≤ M)

/-- Wire-checkable gap `pool.pHi 1 - pool.pHi 0 > tol` implies `TopMUniqueSuppHypR`. -/
public theorem topm_unique_supp_hyp_of_wire_gap_R {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol) (hlen : 2 ≤ pool.len)
    (hwire : tol < pool.pHi 1 - pool.pHi 0) :
    TopMUniqueSuppHypR objR M pool tol := by
  refine Or.inl ⟨hlen, sr_lt_of_le_of_lt (cert.entry_pHi 0 (by omega)) ?_⟩
  rw [← ofRat_sub]
  exact ofRat_lt (by
    have h1 := Rat.add_lt_add_right (c := pool.pHi 0).mpr hwire
    have h2 := Rat.add_lt_add_right (c := -tol).mpr h1
    grind)

/-- **Unified Unique-Support Identification Theorem (`[ArchimedeanField R]`, Cases 1 & 2):**
Under `TopMUniqueSuppHypR`, `0 < pool.len` and EVERY feasible `β*` beating `pool.beta 0`
(in particular every global minimizer) has `suppEqR β* (ofRat ∘ pool.beta 0)` AND
`objR (ofRat ∘ pool.beta 0) - objR β* ≤ ofRat tol`. -/
public theorem topm_unique_support_R {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol)
    (huniq : TopMUniqueSuppHypR objR M pool tol)
    {βStar : Fin p → R} (hStar : FeasR βStar)
    (hle : objR βStar ≤ objR (fun j => ofRat (pool.beta 0 j))) :
    0 < pool.len ∧ suppEqR βStar (fun j => ofRat (pool.beta 0 j)) ∧
    objR (fun j => ofRat (pool.beta 0 j)) - objR βStar ≤ ofRat tol := by
  have hpos : 0 < pool.len := by rcases huniq with ⟨h2, _⟩ | ⟨h1, _⟩ <;> omega
  have hsupp : suppEqR βStar (fun j => ofRat (pool.beta 0 j)) := by
    rcases huniq with ⟨h2, hgap⟩ | ⟨h1, hM⟩
    · exact topm_unique_support_of_gap_R cert h2 hgap hStar hle
    · exact topm_unique_support_of_singleton_pool_R cert h1 hM hStar
  have hopt := cert.in_pool_opt 0 hpos βStar hStar hsupp
  have hgap0 : objR (fun j => ofRat (pool.beta 0 j)) - objR βStar ≤ ofRat tol :=
    le_trans (sr_sub_le (cert.entry_pHi 0 hpos) (le_refl _)) hopt
  exact ⟨hpos, hsupp, hgap0⟩

end
end AbstractTopMRecovery

section AbstractTopMRecoveryRat

public section

/-- `ℚ` specialization of `topm_near_opt_unique_support_R`. -/
public theorem topm_near_opt_unique_support {p M : Nat}
    {Feas : RVec p → Prop} {obj : RVec p → Rat} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas obj M pool tol) (hlen : 2 ≤ pool.len)
    {β' : RVec p} (hβ' : Feas β') (hlt : obj β' < pool.pHi 1 - tol) :
    suppEq β' (pool.beta 0) :=
  topm_near_opt_unique_support_R (R := Rat) cert hlen hβ' hlt

/-- `ℚ` specialization of `topm_unique_support_of_gap_R`. -/
public theorem topm_unique_support_of_gap {p M : Nat}
    {Feas : RVec p → Prop} {obj : RVec p → Rat} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas obj M pool tol) (hlen : 2 ≤ pool.len)
    (hgap : obj (pool.beta 0) < pool.pHi 1 - tol)
    {βStar : RVec p} (hStar : Feas βStar) (hle : obj βStar ≤ obj (pool.beta 0)) :
    suppEq βStar (pool.beta 0) :=
  topm_unique_support_of_gap_R (R := Rat) cert hlen hgap hStar hle

/-- `ℚ` specialization of `topm_unique_support_of_wire_gap_R`. -/
public theorem topm_unique_support_of_wire_gap {p M : Nat}
    {Feas : RVec p → Prop} {obj : RVec p → Rat} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas obj M pool tol) (hlen : 2 ≤ pool.len)
    (hwire : tol < pool.pHi 1 - pool.pHi 0)
    {βStar : RVec p} (hStar : Feas βStar) (hle : obj βStar ≤ pool.pHi 0) :
    suppEq βStar (pool.beta 0) :=
  topm_unique_support_of_wire_gap_R (R := Rat) cert hlen hwire hStar hle

/-- `ℚ` specialization of `topm_unique_support_of_singleton_pool_R`. -/
public theorem topm_unique_support_of_singleton_pool {p M : Nat}
    {Feas : RVec p → Prop} {obj : RVec p → Rat} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas obj M pool tol) (hlen : pool.len = 1) (hM : 2 ≤ M)
    {β' : RVec p} (hβ' : Feas β') :
    suppEq β' (pool.beta 0) :=
  topm_unique_support_of_singleton_pool_R (R := Rat) cert hlen hM hβ'

/-- `ℚ` specialization of `topm_topr_support_containment_R`. -/
public theorem topm_topr_support_containment {p M r : Nat}
    {Feas : RVec p → Prop} {obj : RVec p → Rat} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas obj M pool tol)
    (hr_pos : 1 ≤ r) (hr_lt : r < pool.len)
    (hgap : pool.pHi (r - 1) < pool.pHi r - tol)
    {β' : RVec p} (hβ' : Feas β') (hle : obj β' ≤ pool.pHi (r - 1)) :
    ∃ a : Nat, a < r ∧ suppEq β' (pool.beta a) :=
  topm_topr_support_containment_R (R := Rat) cert hr_pos hr_lt hgap hβ' hle

/-- Direct `TopMRashomonCertR` constructor from `L0TopMPoolInv` over ANY `[ArchimedeanField R]`. -/
public theorem l0_bwen_topm_rashomon_cert_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} {P : L0BwenProb m p} {mode : CardMode} {M : Nat} {pool : TopMPool p} {tol : Rat}
    (hinv : L0TopMPoolInv P mode M pool tol []) :
    TopMRashomonCertR (R := R) (fun β => P.toBwenProblem.BoxFeasR β ∧ CardFeasR mode β)
      P.objR M pool tol := by
  have hrash := l0_topm_stack_empty_rashomon_opt hinv
  have hlift := L0BwenProb.lift_topm_rashomon_to_archimedean (R := R) hinv
  exact {
    len_le := hrash.1.1
    entry_feas := fun a ha =>
      ⟨(P.toBwenProblem.boxFeasR_ofRat_iff _).mpr (hrash.1.2.1 a ha).1,
       (L0BwenProb.cardFeasR_ofRat_iff mode _).mpr (hrash.1.2.1 a ha).2.1⟩
    entry_pHi := fun a ha => by rw [P.objR_ofRat]; exact ofRat_le (hrash.1.2.1 a ha).2.2
    distinct_supp := hrash.1.2.2.1
    sorted_pHi := hrash.1.2.2.2
    in_pool_opt := fun a ha β hβ hs => (hlift.2 a ha β hβ.1 hβ.2 hs).1
    out_pool_opt := fun β hβ hnot =>
      let r := hlift.1 β hβ.1 hβ.2 hnot; ⟨r.1, r.2.1, r.2.2.1⟩ }

/-- Direct `TopMRashomonCertR` constructor from `L0TopMMinEffectPoolInv` over ANY
`[ArchimedeanField R]`. -/
public theorem l0_bwen_topm_min_effect_rashomon_cert_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} {P : L0BwenProb m p} {mode : CardMode} {δ_min : Rat} (hδ : 0 < δ_min)
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol []) :
    TopMRashomonCertR (R := R)
      (fun β => P.toBwenProblem.BoxFeasR β ∧ CardFeasR mode β ∧ MinEffectFeasR δ_min β)
      P.objR M pool tol := by
  have hrash := l0_topm_min_effect_rashomon_opt hδ hinv
  have hlift := L0BwenProb.lift_topm_min_effect_rashomon_to_archimedean (R := R) hδ hinv
  exact {
    len_le := hrash.1.1.1
    entry_feas := fun a ha =>
      ⟨(P.toBwenProblem.boxFeasR_ofRat_iff _).mpr (hrash.1.1.2.1 a ha).1,
       (L0BwenProb.cardFeasR_ofRat_iff mode _).mpr (hrash.1.1.2.1 a ha).2.1,
       (L0BwenProb.minEffectFeasR_ofRat_iff δ_min _).mpr (hrash.1.2 a ha)⟩
    entry_pHi := fun a ha => by rw [P.objR_ofRat]; exact ofRat_le (hrash.1.1.2.1 a ha).2.2
    distinct_supp := hrash.1.1.2.2.1
    sorted_pHi := hrash.1.1.2.2.2
    in_pool_opt := fun a ha β hβ hs => (hlift.2 a ha β hβ.1 hβ.2.1 hβ.2.2 hs).1
    out_pool_opt := fun β hβ hnot =>
      let r := hlift.1 β hβ.1 hβ.2.1 hβ.2.2 hnot; ⟨r.1, r.2.1, r.2.2.1⟩ }

end
end AbstractTopMRecoveryRat

/-! ## 2. Same-Support Segment & Ray Feasibility (`SameSuppRayFeas`) -/

/-- Small-`t` same-support ray feasibility: there exists `t0 ∈ (0, 1]` such that for every
`0 < t < t0`, the convex combination `βt = (1 - t) β* + t β` satisfies `FeasR βt` and
`suppEqR βt β*`. -/
@[expose] public def SameSuppRayFeas {R : Type u} [ArchimedeanField R] {p : Nat}
    (FeasR : (Fin p → R) → Prop) (β βStar : Fin p → R) : Prop :=
  ∃ t0 : R, 0 < t0 ∧ t0 ≤ ofRat 1 ∧
    ∀ t : R, 0 < t → t < t0 →
      let βt : Fin p → R := fun j => (ofRat 1 - t) * βStar j + t * β j
      FeasR βt ∧ suppEqR βt βStar

/-- Nonnegative box predicate on `UnifiedProb`: every coordinate has a finite lower bound `≥ 0`. -/
@[expose] public def NonnegBox (P : UnifiedProb) : Prop :=
  ∀ j : Fin P.p, ∃ l : Rat, P.lo j = some l ∧ 0 ≤ l

section SameSuppRaySection

variable {R : Type u} [ArchimedeanField R]

private theorem boxFeasR_convex_comb (P : UnifiedProb) {β βStar : Fin P.p → R}
    (hβ : P.BoxFeasR β) (hStar : P.BoxFeasR βStar) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) :
    P.BoxFeasR (fun j => (ofRat 1 - t) * βStar j + t * β j) := fun j => by
  constructor
  · have h1 := (hStar j).1; have h2 := (hβ j).1
    cases hlo : P.lo j with
    | none => trivial
    | some l => rw [hlo] at h1 h2; exact sr_le_convex_comb ht0 ht1 h1 h2
  · have h1 := (hStar j).2; have h2 := (hβ j).2
    cases hhi : P.hi j with
    | none => trivial
    | some u => rw [hhi] at h1 h2; exact sr_convex_comb_le ht0 ht1 h1 h2

private theorem cardFeasR_of_suppEqR {p : Nat} {mode : CardMode} {β₁ β₂ : Fin p → R}
    (hs : suppEqR β₁ β₂) (hc : CardFeasR mode β₂) : CardFeasR mode β₁ := by
  have heq := L0BwenProb.supportSizeR_eq_of_suppEq β₁ β₂ hs
  cases mode with
  | atMost K => unfold CardFeasR at hc ⊢; rwa [heq]
  | exact K => unfold CardFeasR at hc ⊢; rwa [heq]

private theorem compDisjointFeasR_of_suppEqR {p nComp : Nat} {compId : Fin p → Fin nComp}
    {β₁ β₂ : Fin p → R} (hs : suppEqR β₁ β₂) (hc : CompDisjointFeasR compId β₂) :
    CompDisjointFeasR compId β₁ := fun j₁ j₂ hne heq =>
  (hc j₁ j₂ hne heq).elim (fun h1 => Or.inl ((hs j₁).mpr h1)) (fun h2 => Or.inr ((hs j₂).mpr h2))

private theorem suppEq_ray_list {p : Nat} (β βStar : Fin p → R) (hsupp : suppEqR β βStar)
    (l : List (Fin p)) :
    ∃ t0 : R, 0 < t0 ∧ t0 ≤ ofRat 1 ∧
      ∀ j ∈ l, ∀ t : R, 0 < t → t < t0 →
        ((ofRat 1 - t) * βStar j + t * β j = 0 ↔ βStar j = 0) := by
  induction l with
  | nil => exact ⟨ofRat 1, zero_lt_one, le_refl _, fun _ h => by cases h⟩
  | cons j rest ih =>
    rcases ih with ⟨t1, ht1_pos, ht1_le1, hrest⟩
    have hj_ex : ∃ tj : R, 0 < tj ∧ tj ≤ ofRat 1 ∧
        ∀ t : R, 0 < t → t < tj →
          ((ofRat 1 - t) * βStar j + t * β j = 0 ↔ βStar j = 0) := by
      by_cases hz : βStar j = 0
      · refine ⟨ofRat 1, zero_lt_one, le_refl _, fun t _ _ => ?_⟩
        rw [hz, (hsupp j).mpr hz, mul_zero, mul_zero, add_zero]
      · by_cases heq : β j - βStar j = 0
        · refine ⟨ofRat 1, zero_lt_one, le_refl _, fun t _ _ => ?_⟩
          have hβeq : β j = βStar j := by grind
          rw [hβeq, show (ofRat 1 - t) * βStar j + t * βStar j = βStar j by grind]
        · have habsStar : 0 < absR (βStar j) :=
            sr_lt_of_le_of_ne (absR_nonneg _) (fun h0 => hz (by
              rcases le_total (0 : R) (βStar j) with hp | hn
              · rw [absR_of_nonneg hp] at h0; exact h0.symm
              · rw [absR_of_nonpos hn] at h0; grind))
          have habsDiff : 0 < absR (β j - βStar j) :=
            sr_lt_of_le_of_ne (absR_nonneg _) (fun h0 => heq (by
              rcases le_total (0 : R) (β j - βStar j) with hp | hn
              · rw [absR_of_nonneg hp] at h0; exact h0.symm
              · rw [absR_of_nonpos hn] at h0; grind))
          let tj : R := minR (ofRat 1) (absR (βStar j) / absR (β j - βStar j))
          refine ⟨tj, lt_minR zero_lt_one (div_pos habsStar habsDiff), minR_le_left _ _,
            fun t ht0 httj => ?_⟩
          have hlt_div : t < absR (βStar j) / absR (β j - βStar j) :=
            sr_lt_of_lt_of_le httj (minR_le_right _ _)
          have hmul_lt : t * absR (β j - βStar j) < absR (βStar j) :=
            (lt_div_iff habsDiff).mp hlt_div
          have hnz : (ofRat 1 - t) * βStar j + t * β j ≠ 0 := fun hcomb => by
            have hshift : βStar j = -(t * (β j - βStar j)) := by grind
            have habs_eq : absR (βStar j) = t * absR (β j - βStar j) := by
              calc absR (βStar j)
                  = absR (-(t * (β j - βStar j))) := congrArg absR hshift
                _ = t * absR (β j - βStar j) := by
                    rw [absR_neg, absR_mul, absR_of_nonneg (le_of_lt ht0)]
            exact sr_not_le hmul_lt (habs_eq ▸ le_refl _)
          exact ⟨fun h => absurd h hnz, fun h => absurd h hz⟩
    rcases hj_ex with ⟨tj, htj_pos, _, hj_ok⟩
    refine ⟨minR t1 tj, lt_minR ht1_pos htj_pos, le_trans (minR_le_left _ _) ht1_le1,
      fun k hk t ht0 htt => ?_⟩
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hmem
    · exact hj_ok t ht0 (sr_lt_of_lt_of_le htt (minR_le_right _ _))
    · exact hrest k hmem t ht0 (sr_lt_of_lt_of_le htt (minR_le_left _ _))

public section

/-- **Unconditional Small-`t` Support Preservation (`[ArchimedeanField R]`, `<= std3`):**
For ANY `β, βStar : Fin p → R` with `suppEqR β βStar` (NO sign assumptions!), there exists
`t0 ∈ (0, 1]` such that `(1 - t) βStar + t β` has exact same support as `βStar` for all
`0 < t < t0`. -/
public theorem sameSuppRayFeas_suppEq_exists_R {p : Nat} {β βStar : Fin p → R}
    (hsupp : suppEqR β βStar) :
    ∃ t0 : R, 0 < t0 ∧ t0 ≤ ofRat 1 ∧
      ∀ t : R, 0 < t → t < t0 →
        suppEqR (fun j => (ofRat 1 - t) * βStar j + t * β j) βStar := by
  rcases suppEq_ray_list β βStar hsupp (List.finRange p) with ⟨t0, ht0, h1, hall⟩
  exact ⟨t0, ht0, h1, fun t htp htt j => hall j (List.mem_finRange j) t htp htt⟩

/-- **Automatic `SameSuppRayFeas` for Box + Cardinality + `COMP_DISTINCT` (Arbitrary Signs):** -/
public theorem sameSuppRayFeas_box_card_comp_R (P : UnifiedProb) (mode : CardMode)
    {nComp : Nat} (compId : Fin P.p → Fin nComp) {β βStar : Fin P.p → R}
    (hsupp : suppEqR β βStar)
    (hβ : P.BoxFeasR β) (hStarBox : P.BoxFeasR βStar)
    (hStarCard : CardFeasR mode βStar) (hStarComp : CompDisjointFeasR compId βStar) :
    SameSuppRayFeas (fun z => P.BoxFeasR z ∧ CardFeasR mode z ∧ CompDisjointFeasR compId z)
      β βStar := by
  rcases sameSuppRayFeas_suppEq_exists_R hsupp with ⟨t0, ht0, ht0_le1, hs⟩
  refine ⟨t0, ht0, ht0_le1, fun t htp htt => ?_⟩
  have hst := hs t htp htt
  exact ⟨⟨boxFeasR_convex_comb P hβ hStarBox (le_of_lt htp) (le_trans (le_of_lt htt) ht0_le1),
    cardFeasR_of_suppEqR hst hStarCard, compDisjointFeasR_of_suppEqR hst hStarComp⟩, hst⟩

/-- **Automatic `SameSuppRayFeas` for Box + Cardinality (Arbitrary Signs):** -/
public theorem sameSuppRayFeas_box_card_R (P : UnifiedProb) (mode : CardMode)
    {β βStar : Fin P.p → R} (hsupp : suppEqR β βStar)
    (hβ : P.BoxFeasR β) (hStarBox : P.BoxFeasR βStar) (hStarCard : CardFeasR mode βStar) :
    SameSuppRayFeas (fun z => P.BoxFeasR z ∧ CardFeasR mode z) β βStar := by
  rcases sameSuppRayFeas_suppEq_exists_R hsupp with ⟨t0, ht0, ht0_le1, hs⟩
  refine ⟨t0, ht0, ht0_le1, fun t htp htt => ?_⟩
  have hst := hs t htp htt
  exact ⟨⟨boxFeasR_convex_comb P hβ hStarBox (le_of_lt htp) (le_trans (le_of_lt htt) ht0_le1),
    cardFeasR_of_suppEqR hst hStarCard⟩, hst⟩

/-- **Full-Segment Same-Sign Preservation (Including `MinEffectFeasR δ_min`!):**
When `suppEqR β βStar` and every coordinate shares sign (`0 ≤ β j * βStar j`), EVERY convex
combination `βt = (1 - t) βStar + t β` (`0 < t < 1`) preserves exact support, box bounds,
cardinality, `COMP_DISTINCT`, AND `MinEffectFeasR δ_min`! -/
public theorem sameSuppRayFeas_same_sign_min_effect_R (P : UnifiedProb) (mode : CardMode)
    {nComp : Nat} (compId : Fin P.p → Fin nComp) (δ_min : Rat) {β βStar : Fin P.p → R}
    (hsupp : suppEqR β βStar) (hsign : ∀ j : Fin P.p, 0 ≤ β j * βStar j)
    (hβBox : P.BoxFeasR β) (hβMe : MinEffectFeasR δ_min β)
    (hStarBox : P.BoxFeasR βStar) (hStarCard : CardFeasR mode βStar)
    (hStarComp : CompDisjointFeasR compId βStar) (hStarMe : MinEffectFeasR δ_min βStar) :
    SameSuppRayFeas (fun z => P.BoxFeasR z ∧ CardFeasR mode z ∧
        CompDisjointFeasR compId z ∧ MinEffectFeasR δ_min z) β βStar := by
  refine ⟨ofRat 1, zero_lt_one, le_refl _, fun t ht0 ht1 => ?_⟩
  have h1mt : 0 < ofRat 1 - t := sr_sub_pos ht1
  have hst : suppEqR (fun j => (ofRat 1 - t) * βStar j + t * β j) βStar := fun j => by
    dsimp only
    by_cases hz : βStar j = 0
    · rw [hz, (hsupp j).mpr hz, mul_zero, mul_zero, add_zero]
    · have hβnz : β j ≠ 0 := fun h => hz ((hsupp j).mp h)
      rcases le_total (0 : R) (βStar j) with hp | hn
      · have hs_pos : 0 < βStar j := sr_lt_of_le_of_ne hp (Ne.symm hz)
        have hβ_pos : 0 < β j := Classical.byContradiction fun hle => by
          have hneg : β j < 0 := sr_lt_of_le_of_ne (sr_le_of_not_lt hle) hβnz
          have hprod : β j * βStar j < 0 := by
            have h := mul_pos (show 0 < -β j by grind) hs_pos
            rw [neg_mul] at h; grind
          exact sr_not_le hprod (hsign j)
        have hpos : 0 < (ofRat 1 - t) * βStar j + t * β j := by
          have h1 := mul_pos h1mt hs_pos; have h2 := mul_pos ht0 hβ_pos
          exact sr_lt_of_lt_of_le h1 (by grind)
        exact ⟨fun h => absurd h (sr_ne_of_gt hpos), fun h => absurd h hz⟩
      · have hs_neg : βStar j < 0 := sr_lt_of_le_of_ne hn hz
        have hβ_neg : β j < 0 := Classical.byContradiction fun hle => by
          have hpos : 0 < β j := sr_lt_of_le_of_ne (sr_le_of_not_lt hle) (Ne.symm hβnz)
          have hprod : β j * βStar j < 0 := by
            have h := mul_pos hpos (show 0 < -βStar j by grind)
            rw [mul_neg] at h; grind
          exact sr_not_le hprod (hsign j)
        have hneg : (ofRat 1 - t) * βStar j + t * β j < 0 := by
          have h1 := mul_pos h1mt (show 0 < -βStar j by grind)
          have h2 := mul_pos ht0 (show 0 < -β j by grind)
          rw [mul_neg] at h1 h2; grind
        exact ⟨fun h => absurd h (sr_ne_of_gt hneg).symm, fun h => absurd h hz⟩
  have hme_t : MinEffectFeasR δ_min (fun j => (ofRat 1 - t) * βStar j + t * β j) := fun j => by
    dsimp only
    by_cases hz : βStar j = 0
    · exact Or.inl ((hst j).mpr hz)
    · have hβnz : β j ≠ 0 := fun h => hz ((hsupp j).mp h)
      have hgeStar : ofRat (R := R) δ_min ≤ absR (βStar j) := (hStarMe j).resolve_left hz
      have hgeβ : ofRat (R := R) δ_min ≤ absR (β j) := (hβMe j).resolve_left hβnz
      refine Or.inr ?_
      rcases le_total (0 : R) (βStar j) with hp | hn
      · have hs_pos : 0 < βStar j := sr_lt_of_le_of_ne hp (Ne.symm hz)
        have hβ_nn : 0 ≤ β j := Classical.byContradiction fun hlt => by
          have hprod : β j * βStar j < 0 := by
            have h := mul_pos (show 0 < -β j by have := sr_lt_of_not_le hlt; grind) hs_pos
            rw [neg_mul] at h; grind
          exact sr_not_le hprod (hsign j)
        rw [absR_of_nonneg hp] at hgeStar; rw [absR_of_nonneg hβ_nn] at hgeβ
        have hcomb_nn : 0 ≤ (ofRat 1 - t) * βStar j + t * β j := by
          have h1 := mul_nonneg (le_of_lt h1mt) hp; have h2 := mul_nonneg (le_of_lt ht0) hβ_nn
          grind
        rw [absR_of_nonneg hcomb_nn]
        exact sr_le_convex_comb (le_of_lt ht0) (le_of_lt ht1) hgeStar hgeβ
      · have hs_neg : βStar j < 0 := sr_lt_of_le_of_ne hn hz
        have hβ_np : β j ≤ 0 := Classical.byContradiction fun hlt => by
          have hprod : β j * βStar j < 0 := by
            have h := mul_pos (sr_lt_of_not_le hlt) (show 0 < -βStar j by grind)
            rw [mul_neg] at h; grind
          exact sr_not_le hprod (hsign j)
        rw [absR_of_nonpos hn] at hgeStar; rw [absR_of_nonpos hβ_np] at hgeβ
        have hcomb_np : (ofRat 1 - t) * βStar j + t * β j ≤ 0 := by
          have h1 := mul_nonneg (le_of_lt h1mt) (show 0 ≤ -βStar j by grind)
          have h2 := mul_nonneg (le_of_lt ht0) (show 0 ≤ -β j by grind)
          rw [mul_neg] at h1 h2; grind
        rw [absR_of_nonpos hcomb_np,
          show -((ofRat 1 - t) * βStar j + t * β j) =
            (ofRat 1 - t) * (-βStar j) + t * (-β j) by grind]
        exact sr_le_convex_comb (le_of_lt ht0) (le_of_lt ht1) hgeStar hgeβ
  exact ⟨⟨boxFeasR_convex_comb P hβBox hStarBox (le_of_lt ht0) (le_of_lt ht1),
    cardFeasR_of_suppEqR hst hStarCard, compDisjointFeasR_of_suppEqR hst hStarComp, hme_t⟩, hst⟩

/-- **Automatic `SameSuppRayFeas` on Nonnegative Boxes (with `MinEffectFeasR`, `EXACT_K`, and
`COMP_DISTINCT`):** ZERO sign hypothesis required! -/
public theorem sameSuppRayFeas_nonneg_box_min_effect_R (P : UnifiedProb) (mode : CardMode)
    {nComp : Nat} (compId : Fin P.p → Fin nComp) (δ_min : Rat)
    (hnn : NonnegBox P) {β βStar : Fin P.p → R} (hsupp : suppEqR β βStar)
    (hβBox : P.BoxFeasR β) (hβMe : MinEffectFeasR δ_min β)
    (hStarBox : P.BoxFeasR βStar) (hStarCard : CardFeasR mode βStar)
    (hStarComp : CompDisjointFeasR compId βStar) (hStarMe : MinEffectFeasR δ_min βStar) :
    SameSuppRayFeas (fun z => P.BoxFeasR z ∧ CardFeasR mode z ∧
        CompDisjointFeasR compId z ∧ MinEffectFeasR δ_min z) β βStar := by
  refine sameSuppRayFeas_same_sign_min_effect_R P mode compId δ_min hsupp (fun j => ?_)
    hβBox hβMe hStarBox hStarCard hStarComp hStarMe
  rcases hnn j with ⟨l, hl, hl0⟩
  have h1 := (hβBox j).1; have h2 := (hStarBox j).1
  rw [hl] at h1 h2
  exact mul_nonneg (le_trans (ofRat_nonneg hl0) h1) (le_trans (ofRat_nonneg hl0) h2)

/-- **Automatic `SameSuppRayFeas` on Nonnegative Boxes (Box + Card + `MinEffectFeasR`):**
Matches `pwq_topm_min_effect_rashomon_cert_R` directly with ZERO sign hypothesis required! -/
public theorem sameSuppRayFeas_nonneg_box_card_min_effect_R (P : UnifiedProb) (mode : CardMode)
    (δ_min : Rat) (hnn : NonnegBox P) {β βStar : Fin P.p → R} (hsupp : suppEqR β βStar)
    (hβBox : P.BoxFeasR β) (hβMe : MinEffectFeasR δ_min β)
    (hStarBox : P.BoxFeasR βStar) (hStarCard : CardFeasR mode βStar)
    (hStarMe : MinEffectFeasR δ_min βStar) :
    SameSuppRayFeas (fun z => P.BoxFeasR z ∧ CardFeasR mode z ∧ MinEffectFeasR δ_min z)
      β βStar := by
  rcases sameSuppRayFeas_nonneg_box_min_effect_R P mode id δ_min hnn hsupp hβBox hβMe
      hStarBox hStarCard (fun j₁ j₂ hne heq => absurd heq hne) hStarMe with ⟨t0, ht0, h1, hall⟩
  exact ⟨t0, ht0, h1, fun t htp htt =>
    let r := hall t htp htt; ⟨⟨r.1.1, r.1.2.1, r.1.2.2.2⟩, r.2⟩⟩

end
end SameSuppRaySection

/-! ## 3. Quadratic `ℓ₀` (`UnifiedProb.l0ObjR`) Growth, Sharp `2 * tol` Distance, & Recovery -/

/-- Restricted Strong Convexity directly on `UnifiedProb` over any `[ArchimedeanField R]`
(even when `∀ j, P.rho j = 0`): `0 < μK` and `μK * ‖v‖₂² ≤ ‖X v‖₂²` for all `|S| ≤ K`. -/
@[expose] public def UnifiedRscR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (K : Nat) (μK : Rat) : Prop :=
  0 < μK ∧ ∀ (S : Fin P.p → Bool), finCount S ≤ K →
    ∀ v : Fin P.p → R, SupportedOnR S v →
      ofRat (R := R) μK * normSqR v ≤ normSqR (P.matVecR v)

section QuadraticL0Recovery

variable {R : Type u} [ArchimedeanField R]

private local instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

public section

/-- Residual affine-combination identity on `UnifiedProb.resR`. -/
public theorem unified_resR_convex_comb (P : UnifiedProb) (β βStar : Fin P.p → R) (t : R)
    (i : Fin P.n) :
    P.resR (fun j => (ofRat 1 - t) * βStar j + t * β j) i =
      (ofRat 1 - t) * P.resR βStar i + t * P.resR β i := by
  unfold UnifiedProb.resR UnifiedProb.matVecR
  have hmv : finSumR (fun j => ofRat (P.X i j) * ((ofRat 1 - t) * βStar j + t * β j)) =
      (ofRat 1 - t) * finSumR (fun j => ofRat (P.X i j) * βStar j) +
      t * finSumR (fun j => ofRat (P.X i j) * β j) := by
    rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add]
    exact finSumR_congr fun j => by grind
  rw [hmv]; grind

/-- Residual difference identity: `r(β) - r(β*) = -X(β - β*)`. -/
public theorem unified_resR_diff (P : UnifiedProb) (β βStar : Fin P.p → R) (i : Fin P.n) :
    P.resR β i - P.resR βStar i = -P.matVecR (fun j => β j - βStar j) i := by
  unfold UnifiedProb.resR UnifiedProb.matVecR
  have hmv : finSumR (fun j => ofRat (P.X i j) * (β j - βStar j)) =
      finSumR (fun j => ofRat (P.X i j) * β j) -
      finSumR (fun j => ofRat (P.X i j) * βStar j) := by
    rw [← finSumR_sub]; exact finSumR_congr fun j => by grind
  rw [hmv]; grind

/-- Per-coordinate `penCoordR` strong convexity with exact ridge modulus `P.rho j`. -/
public theorem unified_penCoordR_convex_growth (P : UnifiedProb) (j : Fin P.p)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) (a b : R) :
    let z := (ofRat 1 - t) * a + t * b
    P.penCoordR j z ≤
      (ofRat 1 - t) * P.penCoordR j a + t * P.penCoordR j b -
      ofRat (1 / 2) * t * (ofRat 1 - t) * (ofRat (P.rho j) * sqR (b - a)) := by
  intro z
  have hl1 := sr_asym_l1_convex (R := R) (Rat.add_nonneg (P.hlamPos j) (P.hlamNeg j))
    ht0 ht1 (a := a) (b := b)
  have hρeq : ofRat (R := R) (P.rho j / 2) = ofRat (1 / 2) * ofRat (P.rho j) := by
    rw [← ofRat_mul]; exact congrArg ofRat (by
      rw [Rat.div_def (1 : Rat), Rat.one_mul, Rat.div_def (P.rho j), Rat.mul_comm])
  have hsq : ofRat (P.rho j / 2) * sqR z =
      (ofRat 1 - t) * (ofRat (P.rho j / 2) * sqR a) + t * (ofRat (P.rho j / 2) * sqR b) -
      ofRat (1 / 2) * t * (ofRat 1 - t) * (ofRat (P.rho j) * sqR (b - a)) := by
    dsimp only [z]; rw [sqR_convex_comb t a b, hρeq]; grind
  unfold UnifiedProb.penCoordR; rw [hsq]; dsimp only [z] at hl1 ⊢; grind

end

private theorem unified_subspace_matVec_sq_eq {m : Nat} (P : UnifiedProb)
    {cols : Fin m → Fin P.p} (hsort : SortedCols cols)
    {v : Fin P.p → R} (hsupp : SupportedOnColsR cols v) :
    normSqR (P.matVecR v) =
      finSumR (fun a : Fin m => finSumR (fun b : Fin m =>
        subGramR cols (fun i j => ofRat (P.X i j)) a b * subVecR cols v a * subVecR cols v b)) := by
  have hzl := subspace_res_normSq_zero_leakage_R hsort (fun i j => ofRat (R := R) (P.X i j))
    (fun _ => (0 : R)) hsupp
  have hlhs : normSqR (fun i => (0 : R) - finSumR (fun j => ofRat (P.X i j) * v j)) =
      normSqR (P.matVecR v) := by
    unfold normSqR UnifiedProb.matVecR sqR
    exact finSumR_congr fun i => by grind
  have h0norm : normSqR (fun (_ : Fin P.n) => (0 : R)) = 0 := by
    unfold normSqR sqR
    rw [finSumR_congr (g := fun _ => (0 : R)) (fun _ => mul_zero 0), finSumR_zero]
  have h0dot : dotR (subXtyR cols (fun i j => ofRat (R := R) (P.X i j)) (fun _ => (0 : R)))
      (subVecR cols v) = 0 := by
    unfold dotR subXtyR
    rw [finSumR_congr (g := fun _ => (0 : R)) (fun a => by
      rw [finSumR_congr (g := fun _ => (0 : R)) (fun _ => mul_zero _), finSumR_zero, zero_mul]),
      finSumR_zero]
  rw [hlhs, h0norm, h0dot] at hzl
  unfold subVecR; grind

public section

/-- **Within-Support Convex-Combination Quadratic Growth for `UnifiedProb.l0ObjR` (`<= std3`):**
For any `t ∈ [0, 1]` and same-support `β, βStar, βt` (`βt = (1 - t) βStar + t β`),
`P.l0ObjR lam0 βt ≤ (1 - t) P.l0ObjR lam0 βStar + t P.l0ObjR lam0 β - (1/2) t (1 - t) * Q`
where `Q = ‖X(β - βStar)‖₂² + ∑_j ρ_j (β_j - βStar_j)²`. -/
public theorem unified_l0_same_supp_convex_growth_R (P : UnifiedProb) (lam0 : RVec P.p)
    {β βStar : Fin P.p → R} {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1)
    (hsupp : suppEqR β βStar)
    (hsupp_t : suppEqR (fun j => (ofRat 1 - t) * βStar j + t * β j) βStar) :
    let βt : Fin P.p → R := fun j => (ofRat 1 - t) * βStar j + t * β j
    P.l0ObjR lam0 βt ≤
      (ofRat 1 - t) * P.l0ObjR lam0 βStar + t * P.l0ObjR lam0 β -
      ofRat (1 / 2) * t * (ofRat 1 - t) *
        (normSqR (P.matVecR (fun j => β j - βStar j)) +
          finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j))) := by
  intro βt
  have hfit : ofRat (1 / 2) * normSqR (P.resR βt) =
      (ofRat 1 - t) * (ofRat (1 / 2) * normSqR (P.resR βStar)) +
      t * (ofRat (1 / 2) * normSqR (P.resR β)) -
      ofRat (1 / 2) * t * (ofRat 1 - t) * normSqR (P.matVecR (fun j => β j - βStar j)) := by
    have hns : normSqR (P.resR βt) =
        (ofRat 1 - t) * normSqR (P.resR βStar) + t * normSqR (P.resR β) -
        t * (ofRat 1 - t) * normSqR (P.matVecR (fun j => β j - βStar j)) := by
      unfold normSqR
      rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add, ← finSumR_sub]
      refine finSumR_congr fun i => ?_
      rw [unified_resR_convex_comb P β βStar t i, sqR_convex_comb t (P.resR βStar i) (P.resR β i),
        unified_resR_diff P β βStar i]
      have hsqneg : sqR (-P.matVecR (fun j => β j - βStar j) i) =
          sqR (P.matVecR (fun j => β j - βStar j) i) := by unfold sqR; grind
      rw [hsqneg]
    rw [hns]; grind
  have hl0_eq : ∀ (γ : Fin P.p → R), suppEqR γ βStar →
      finSumR (fun j : Fin P.p => open Classical in if γ j = 0 then (0 : R) else ofRat (lam0 j)) =
      finSumR (fun j : Fin P.p => open Classical in if βStar j = 0 then (0 : R) else ofRat (lam0 j))
      := fun γ hs => finSumR_congr fun j => by
    classical by_cases hz : βStar j = 0
    · simp [hz, (hs j).mpr hz]
    · have hnz : γ j ≠ 0 := fun h => hz ((hs j).mp h)
      simp [hz, hnz]
  have hpen : finSumR (fun j => P.penCoordR j (βt j)) ≤
      (ofRat 1 - t) * finSumR (fun j => P.penCoordR j (βStar j)) +
      t * finSumR (fun j => P.penCoordR j (β j)) -
      ofRat (1 / 2) * t * (ofRat 1 - t) *
        finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j)) := by
    rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add, ← finSumR_sub]
    exact finSumR_le fun j => unified_penCoordR_convex_growth P j ht0 ht1 (βStar j) (β j)
  unfold UnifiedProb.l0ObjR
  rw [finSumR_add, finSumR_add, finSumR_add, hl0_eq βt hsupp_t, hl0_eq β hsupp, hfit]
  grind

/-- **Within-Support Midpoint Quadratic Growth (`t = 1/2`) for `UnifiedProb.l0ObjR`:** -/
public theorem unified_l0_same_supp_midpoint_growth_R (P : UnifiedProb) (lam0 : RVec P.p)
    {β βStar : Fin P.p → R} (hsupp : suppEqR β βStar)
    (hsupp_mid : suppEqR (fun j => ofRat (1 / 2) * βStar j + ofRat (1 / 2) * β j) βStar) :
    let m : Fin P.p → R := fun j => ofRat (1 / 2) * βStar j + ofRat (1 / 2) * β j
    P.l0ObjR lam0 m ≤
      ofRat (1 / 2) * P.l0ObjR lam0 βStar + ofRat (1 / 2) * P.l0ObjR lam0 β -
      ofRat (1 / 8) *
        (normSqR (P.matVecR (fun j => β j - βStar j)) +
          finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j))) := by
  have h1m : ofRat (R := R) 1 - ofRat (1 / 2) = ofRat (1 / 2) := by
    rw [← ofRat_sub]; exact congrArg ofRat (by grind)
  have h0 : (0 : R) ≤ ofRat (1 / 2) := le_of_lt ofRat_half_pos
  have h1 : ofRat (R := R) (1 / 2) ≤ ofRat 1 := ofRat_le (by grind)
  have h := unified_l0_same_supp_convex_growth_R P lam0 h0 h1 hsupp (by
    simpa [h1m] using hsupp_mid)
  have h18 : ofRat (R := R) (1 / 2) * ofRat (1 / 2) * ofRat (1 / 2) = ofRat (1 / 8) := by
    rw [← ofRat_mul, ← ofRat_mul]; exact congrArg ofRat (by grind)
  simpa [h1m, h18] using h

/-- **Sharp `2 * tol` Master Within-Support Energy Bound for `UnifiedProb.l0ObjR` (`<= std3`):**
Simultaneously bounds prediction error `‖X(β - β*)‖₂²` AND weighted ridge distance
`∑_j ρ_j (β_j - β*_j)²` by `ofRat (2 * tol)`. -/
public theorem unified_l0_same_supp_energy_le_R (P : UnifiedProb) (lam0 : RVec P.p)
    {FeasR : (Fin P.p → R) → Prop} {β βStar : Fin P.p → R} {tol : Rat}
    (hsupp : suppEqR β βStar) (hray : SameSuppRayFeas FeasR β βStar)
    (hle_opt : P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 β)
    (hgap : P.l0ObjR lam0 β - P.l0ObjR lam0 βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z) :
    normSqR (P.matVecR (fun j => β j - βStar j)) +
      finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j)) ≤
      ofRat (2 * tol) := by
  rcases hray with ⟨t0, ht0_pos, ht0_le1, hray_ok⟩
  refine strong_convexity_finish_ray_R ht0_pos ht0_le1 hle_opt hgap fun t htp htt => ?_
  have ⟨hfeas_t, hsupp_t⟩ := hray_ok t htp htt
  exact le_trans (hmin _ hfeas_t)
    (unified_l0_same_supp_convex_growth_R P lam0 (le_of_lt htp)
      (le_trans (le_of_lt htt) ht0_le1) hsupp hsupp_t)

/-- **Sharp `2 * tol` Within-Support Ridge + Residual Recovery (`UnifiedProb.l0ObjR`, `<= std3`):**
Requires `ρ_S ≤ P.rho j` ONLY on active support coordinates `βStar j ≠ 0`. -/
public theorem unified_l0_same_supp_ridge_dist_le_R (P : UnifiedProb) (lam0 : RVec P.p)
    {FeasR : (Fin P.p → R) → Prop} {β βStar : Fin P.p → R} {ρS tol : Rat}
    (hsupp : suppEqR β βStar) (hray : SameSuppRayFeas FeasR β βStar)
    (hρS : ∀ j : Fin P.p, βStar j ≠ 0 → ρS ≤ P.rho j)
    (hle_opt : P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 β)
    (hgap : P.l0ObjR lam0 β - P.l0ObjR lam0 βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z) :
    normSqR (P.matVecR (fun j => β j - βStar j)) +
      ofRat ρS * normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol) ∧
    (0 < ρS → normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol / ρS)) := by
  have hen := unified_l0_same_supp_energy_le_R P lam0 hsupp hray hle_opt hgap hmin
  have hridge : ofRat (R := R) ρS * normSqR (fun j => β j - βStar j) ≤
      finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j)) := by
    unfold normSqR; rw [← finSumR_mul_left]; refine finSumR_le fun j => ?_
    dsimp only
    by_cases hz : βStar j = 0
    · rw [hz, (hsupp j).mpr hz]; unfold sqR; grind
    · exact mul_le_mul_of_nonneg_right (ofRat_le (hρS j hz)) (sq_nonneg _)
  have hcomb : normSqR (P.matVecR (fun j => β j - βStar j)) +
      ofRat ρS * normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol) :=
    le_trans (add_le_add_left hridge _) hen
  refine ⟨hcomb, fun hpos => sr_div_bound_of_mul_le hpos ?_⟩
  exact le_trans (by
    have hnn := normSqR_nonneg (P.matVecR (fun j => β j - βStar j)); grind) hcomb

/-- **Sharp `2 * tol` Within-Support RSC Recovery (`ρ = 0` Pure BSS, `<= std3`):**
Even when `∀ j, P.rho j = 0`, under `UnifiedRscR P K μK` on `supportSizeR βStar ≤ K`,
`ofRat μK * ‖β - β*‖₂² ≤ ofRat (2 * tol)` and `‖β - β*‖₂² ≤ ofRat (2 * tol / μK)`. -/
public theorem unified_l0_same_supp_rsc_dist_le_R (P : UnifiedProb) (lam0 : RVec P.p)
    {FeasR : (Fin P.p → R) → Prop} {β βStar : Fin P.p → R} {K : Nat} {μK tol : Rat}
    (hrsc : UnifiedRscR (R := R) P K μK) (hcard : supportSizeR βStar ≤ K)
    (hsupp : suppEqR β βStar) (hray : SameSuppRayFeas FeasR β βStar)
    (hle_opt : P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 β)
    (hgap : P.l0ObjR lam0 β - P.l0ObjR lam0 βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z) :
    ofRat (R := R) μK * normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol) ∧
    normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol / μK) := by
  classical
  have hen := unified_l0_same_supp_energy_le_R P lam0 hsupp hray hle_opt hgap hmin
  let S : Fin P.p → Bool := fun j => if βStar j = 0 then false else true
  have hS_cnt : finCount S ≤ K := hcard
  have hS_supp : SupportedOnR S (fun j => β j - βStar j) := fun j hfalse => by
    dsimp only
    have hz : βStar j = 0 := by
      dsimp only [S] at hfalse; by_cases h0 : βStar j = 0
      · exact h0
      · simp [h0] at hfalse
    rw [hz, (hsupp j).mpr hz]; grind
  have hrsc_v := hrsc.2 S hS_cnt (fun j => β j - βStar j) hS_supp
  have hρ_nn : (0 : R) ≤ finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j)) :=
    finSumR_nonneg fun j => mul_nonneg (ofRat_nonneg (P.hrho j)) (sq_nonneg _)
  have hmul : ofRat (R := R) μK * normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol) :=
    le_trans hrsc_v (le_trans (by grind) hen)
  exact ⟨hmul, sr_div_bound_of_mul_le hrsc.1 hmul⟩

/-- **Sharp `2 * tol` Within-Support Certified Subspace Depth-PSD Curvature Lift (`<= std3`):**
Directly consumes `L0DepthPsd.sdd_psd_split_quad_ge_R` on any sorted subspace `cols` covering
`βStar` (even at `∀ j, P.rho j = 0`!), yielding:
`‖Lᵀ (β_S - β*_S)‖₂² + ofRat ρ'_min * ‖β - β*‖₂² ≤ ofRat (2 * tol)`. -/
public theorem unified_l0_same_supp_psd_dist_le_R {m : Nat} (P : UnifiedProb) (lam0 : RVec P.p)
    {FeasR : (Fin P.p → R) → Prop} {β βStar : Fin P.p → R}
    (cols : Fin m → Fin P.p) (hsort : SortedCols cols) (hcov : SupportedOnColsR cols βStar)
    (L e : Fin m → Fin m → R) (B_diag rho_eff : Fin m → R) {ρMinEff tol : Rat}
    (he : ∀ a b : Fin m,
      absR (subGramR cols (fun i j => ofRat (P.X i j)) a b -
        (if a = b then B_diag a else 0) - matMulTR L a b) ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ ofRat (P.rho (cols a)) + B_diag a - rowErrR e a)
    (hrhoMin : ∀ a : Fin m, ofRat (R := R) ρMinEff ≤ rho_eff a)
    (hsupp : suppEqR β βStar) (hray : SameSuppRayFeas FeasR β βStar)
    (hle_opt : P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 β)
    (hgap : P.l0ObjR lam0 β - P.l0ObjR lam0 βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z) :
    normSqR (matTVecR L (subVecR cols (fun j => β j - βStar j))) +
      ofRat ρMinEff * normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol) ∧
    (0 < ρMinEff → normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol / ρMinEff)) := by
  let v : Fin P.p → R := fun j => β j - βStar j
  have hv_supp : SupportedOnColsR cols v := fun j hj => by
    have hz := hcov j hj; dsimp only [v]; rw [hz, (hsupp j).mpr hz]; grind
  have hen := unified_l0_same_supp_energy_le_R P lam0 hsupp hray hle_opt hgap hmin
  have hpsd := sdd_psd_split_quad_ge_R cols
    (subGramR cols (fun i j => ofRat (P.X i j))) L e B_diag rho_eff
    (fun j => ofRat (P.rho j)) he heSym hrhoEff (subVecR cols v)
  have hmv_eq := unified_subspace_matVec_sq_eq P hsort hv_supp
  have hρ_eq : finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (v j)) =
      finSumR (fun a : Fin m => ofRat (P.rho (cols a)) * sqR (subVecR cols v a)) :=
    finSumR_eq_subSum_of_supp (sortedCols_injective hsort)
      (fun j => ofRat (P.rho j) * sqR (v j))
      (fun j hj => by rw [hv_supp j hj]; unfold sqR; grind)
  have hns_eq : normSqR v = normSqR (subVecR cols v) :=
    finSumR_eq_subSum_of_supp (sortedCols_injective hsort) (fun j => sqR (v j))
      (fun j hj => by rw [hv_supp j hj]; unfold sqR; grind)
  have heff_lb : ofRat (R := R) ρMinEff * normSqR v ≤
      finSumR (fun a : Fin m => rho_eff a * sqR (subVecR cols v a)) := by
    rw [hns_eq]; unfold normSqR; rw [← finSumR_mul_left]
    exact finSumR_le fun a => mul_le_mul_of_nonneg_right (hrhoMin a) (sq_nonneg _)
  have hcomb : normSqR (matTVecR L (subVecR cols v)) + ofRat ρMinEff * normSqR v ≤
      ofRat (2 * tol) := by
    rw [hmv_eq, hρ_eq] at hen
    exact le_trans (add_le_add_left heff_lb _) (le_trans hpsd hen)
  refine ⟨hcomb, fun hpos => sr_div_bound_of_mul_le hpos ?_⟩
  exact le_trans (by
    have hnn := normSqR_nonneg (matTVecR L (subVecR cols v)); grind) hcomb

/-- **Combined Global Unique-Support + Sharp `2 * tol` Ridge & Residual Recovery Master Theorem
(`UnifiedProb.l0ObjR`, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem unified_l0_topm_unique_opt_recovery_R (P : UnifiedProb) (lam0 : RVec P.p)
    {FeasR : (Fin P.p → R) → Prop} {M : Nat} {pool : TopMPool P.p} {tol ρS : Rat}
    (cert : TopMRashomonCertR FeasR (P.l0ObjR lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := R) (P.l0ObjR lam0) M pool tol)
    {βStar : Fin P.p → R} (hStar : FeasR βStar)
    (hmin : ∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z)
    (hray : SameSuppRayFeas FeasR (fun j => ofRat (pool.beta 0 j)) βStar)
    (hρS : ∀ j : Fin P.p, pool.beta 0 j ≠ 0 → ρS ≤ P.rho j) :
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    suppEqR βStar βHat ∧
    normSqR (P.matVecR (fun j => βHat j - βStar j)) +
      ofRat ρS * normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol) ∧
    (0 < ρS → normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol / ρS)) := by
  intro βHat
  have hpos0 : 0 < pool.len := by rcases huniq with ⟨h2, _⟩ | ⟨h1, _⟩ <;> omega
  have hle_opt : P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 βHat := hmin βHat (cert.entry_feas 0 hpos0)
  have ⟨_, hsupp, hgap⟩ := topm_unique_support_R cert huniq hStar hle_opt
  have hρStar : ∀ j : Fin P.p, βStar j ≠ 0 → ρS ≤ P.rho j := fun j hnz =>
    hρS j fun h0 => hnz ((hsupp j).mpr (by dsimp only [βHat]; rw [h0, ofRat_zero]))
  have hdist := unified_l0_same_supp_ridge_dist_le_R P lam0 (sr_suppEqR_symm hsupp) hray
    hρStar hle_opt hgap hmin
  exact ⟨hsupp, hdist.1, hdist.2⟩

/-- **Combined Global Unique-Support + Sharp `2 * tol` RSC Recovery Master Theorem
(`UnifiedProb.l0ObjR`, `ρ = 0` Pure BSS, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem unified_l0_topm_unique_opt_recovery_rsc_R (P : UnifiedProb) (lam0 : RVec P.p)
    {FeasR : (Fin P.p → R) → Prop} {M K : Nat} {pool : TopMPool P.p} {tol μK : Rat}
    (cert : TopMRashomonCertR FeasR (P.l0ObjR lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := R) (P.l0ObjR lam0) M pool tol)
    (hrsc : UnifiedRscR (R := R) P K μK) (hcard : supportCount (pool.beta 0) ≤ K)
    {βStar : Fin P.p → R} (hStar : FeasR βStar)
    (hmin : ∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z)
    (hray : SameSuppRayFeas FeasR (fun j => ofRat (pool.beta 0 j)) βStar) :
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    suppEqR βStar βHat ∧
    ofRat (R := R) μK * normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol) ∧
    normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol / μK) := by
  intro βHat
  have hpos0 : 0 < pool.len := by rcases huniq with ⟨h2, _⟩ | ⟨h1, _⟩ <;> omega
  have hle_opt : P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 βHat := hmin βHat (cert.entry_feas 0 hpos0)
  have ⟨_, hsupp, hgap⟩ := topm_unique_support_R cert huniq hStar hle_opt
  have hcardStar : supportSizeR βStar ≤ K := by
    rw [L0BwenProb.supportSizeR_eq_of_suppEq βStar βHat hsupp,
      L0BwenProb.supportSizeR_ofRat (R := R) (pool.beta 0)]
    exact hcard
  have hdist := unified_l0_same_supp_rsc_dist_le_R P lam0 hrsc hcardStar
    (sr_suppEqR_symm hsupp) hray hle_opt hgap hmin
  exact ⟨hsupp, hdist.1, hdist.2⟩

/-- **Combined Global Unique-Support + Sharp `2 * tol` Subspace Depth-PSD Recovery Master Theorem
(`UnifiedProb.l0ObjR`, consuming `L0DepthPsd.sdd_psd_split_quad_ge_R`, `<= std3`):** -/
public theorem unified_l0_topm_unique_opt_recovery_psd_R {m : Nat} (P : UnifiedProb)
    (lam0 : RVec P.p) {FeasR : (Fin P.p → R) → Prop} {M : Nat} {pool : TopMPool P.p}
    {tol ρMinEff : Rat}
    (cert : TopMRashomonCertR FeasR (P.l0ObjR lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := R) (P.l0ObjR lam0) M pool tol)
    (cols : Fin m → Fin P.p) (hsort : SortedCols cols) (hcov : SupportedOnCols cols (pool.beta 0))
    (L e : Fin m → Fin m → R) (B_diag rho_eff : Fin m → R)
    (he : ∀ a b : Fin m,
      absR (subGramR cols (fun i j => ofRat (P.X i j)) a b -
        (if a = b then B_diag a else 0) - matMulTR L a b) ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ ofRat (P.rho (cols a)) + B_diag a - rowErrR e a)
    (hrhoMin : ∀ a : Fin m, ofRat (R := R) ρMinEff ≤ rho_eff a)
    {βStar : Fin P.p → R} (hStar : FeasR βStar)
    (hmin : ∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z)
    (hray : SameSuppRayFeas FeasR (fun j => ofRat (pool.beta 0 j)) βStar) :
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    suppEqR βStar βHat ∧
    normSqR (matTVecR L (subVecR cols (fun j => βHat j - βStar j))) +
      ofRat ρMinEff * normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol) ∧
    (0 < ρMinEff → normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol / ρMinEff)) := by
  intro βHat
  have hpos0 : 0 < pool.len := by rcases huniq with ⟨h2, _⟩ | ⟨h1, _⟩ <;> omega
  have hle_opt : P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 βHat := hmin βHat (cert.entry_feas 0 hpos0)
  have ⟨_, hsupp, hgap⟩ := topm_unique_support_R cert huniq hStar hle_opt
  have hcovStar : SupportedOnColsR cols βStar := fun j hj =>
    (hsupp j).mpr (by dsimp only [βHat]; rw [hcov j hj, ofRat_zero])
  have hdist := unified_l0_same_supp_psd_dist_le_R P lam0 cols hsort hcovStar
    L e B_diag rho_eff he heSym hrhoEff hrhoMin (sr_suppEqR_symm hsupp) hray hle_opt hgap hmin
  exact ⟨hsupp, hdist.1, hdist.2⟩

end
end QuadraticL0Recovery

section QuadraticL0RecoveryRat

public section

/-- `ℚ` specialization of `unified_l0_topm_unique_opt_recovery_R`. -/
public theorem unified_l0_topm_unique_opt_recovery (P : UnifiedProb) (lam0 : RVec P.p)
    {Feas : RVec P.p → Prop} {M : Nat} {pool : TopMPool P.p} {tol ρS : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas (P.l0ObjR (R := Rat) lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := Rat) (P.l0ObjR (R := Rat) lam0) M pool tol)
    {βStar : RVec P.p} (hStar : Feas βStar)
    (hmin : ∀ z : RVec P.p, Feas z → P.l0ObjR (R := Rat) lam0 βStar ≤ P.l0ObjR (R := Rat) lam0 z)
    (hray : SameSuppRayFeas (R := Rat) Feas (pool.beta 0) βStar)
    (hρS : ∀ j : Fin P.p, pool.beta 0 j ≠ 0 → ρS ≤ P.rho j) :
    suppEq βStar (pool.beta 0) ∧
    normSq (P.matVec (vecSub (pool.beta 0) βStar)) +
      ρS * normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol ∧
    (0 < ρS → normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol / ρS) := by
  have h := unified_l0_topm_unique_opt_recovery_R (R := Rat) P lam0 cert huniq hStar hmin hray hρS
  rcases h with ⟨hsupp, h1, h2⟩
  dsimp only [ofRat, id] at h1 h2
  have hmv : P.matVecR (R := Rat) (fun j => pool.beta 0 j - βStar j) =
      P.matVec (vecSub (pool.beta 0) βStar) := funext fun i => by
    unfold UnifiedProb.matVecR UnifiedProb.matVec vecSub; exact (ofRat_finSum (R := Rat) _).symm
  have hns1 : normSqR (R := Rat) (P.matVecR (R := Rat) (fun j => pool.beta 0 j - βStar j)) =
      normSq (P.matVec (vecSub (pool.beta 0) βStar)) := by
    rw [hmv]; exact (ofRat_normSq (R := Rat) _).symm
  have hns2 : normSqR (R := Rat) (fun j => pool.beta 0 j - βStar j) =
      normSq (vecSub (pool.beta 0) βStar) := (ofRat_normSq (R := Rat) _).symm
  exact ⟨hsupp, by rwa [hns1, hns2] at h1, fun hp => by have h2' := h2 hp; rwa [hns2] at h2'⟩

/-- `ℚ` specialization of `unified_l0_topm_unique_opt_recovery_rsc_R`. -/
public theorem unified_l0_topm_unique_opt_recovery_rsc (P : UnifiedProb) (lam0 : RVec P.p)
    {Feas : RVec P.p → Prop} {M K : Nat} {pool : TopMPool P.p} {tol μK : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas (P.l0ObjR (R := Rat) lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := Rat) (P.l0ObjR (R := Rat) lam0) M pool tol)
    (hrsc : UnifiedRscR (R := Rat) P K μK) (hcard : supportCount (pool.beta 0) ≤ K)
    {βStar : RVec P.p} (hStar : Feas βStar)
    (hmin : ∀ z : RVec P.p, Feas z → P.l0ObjR (R := Rat) lam0 βStar ≤ P.l0ObjR (R := Rat) lam0 z)
    (hray : SameSuppRayFeas (R := Rat) Feas (pool.beta 0) βStar) :
    suppEq βStar (pool.beta 0) ∧
    μK * normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol ∧
    normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol / μK := by
  have h := unified_l0_topm_unique_opt_recovery_rsc_R (R := Rat) P lam0 cert huniq hrsc hcard
    hStar hmin hray
  rcases h with ⟨hsupp, h1, h2⟩
  dsimp only [ofRat, id] at h1 h2
  have hns : normSqR (R := Rat) (fun j => pool.beta 0 j - βStar j) =
      normSq (vecSub (pool.beta 0) βStar) := (ofRat_normSq (R := Rat) _).symm
  exact ⟨hsupp, by rwa [hns] at h1, by rwa [hns] at h2⟩

/-- `ℚ` specialization of `unified_l0_topm_unique_opt_recovery_psd_R`. -/
public theorem unified_l0_topm_unique_opt_recovery_psd {m : Nat} (P : UnifiedProb)
    (lam0 : RVec P.p) {Feas : RVec P.p → Prop} {M : Nat} {pool : TopMPool P.p} {tol ρMinEff : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas (P.l0ObjR (R := Rat) lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := Rat) (P.l0ObjR (R := Rat) lam0) M pool tol)
    (cols : Fin m → Fin P.p) (hsort : SortedCols cols) (hcov : SupportedOnCols cols (pool.beta 0))
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m)
    (he : ∀ a b : Fin m,
      (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ P.rho (cols a) + B_diag a - rowErr e a)
    (hrhoMin : ∀ a : Fin m, ρMinEff ≤ rho_eff a)
    {βStar : RVec P.p} (hStar : Feas βStar)
    (hmin : ∀ z : RVec P.p, Feas z → P.l0ObjR (R := Rat) lam0 βStar ≤ P.l0ObjR (R := Rat) lam0 z)
    (hray : SameSuppRayFeas (R := Rat) Feas (pool.beta 0) βStar) :
    suppEq βStar (pool.beta 0) ∧
    normSq (matTVec L (subVec cols (vecSub (pool.beta 0) βStar))) +
      ρMinEff * normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol ∧
    (0 < ρMinEff → normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol / ρMinEff) := by
  have hgram : ∀ a b, subGramR (R := Rat) cols (fun i j => ofRat (R := Rat) (P.X i j)) a b =
      subGram cols P.X a b := fun a b => by
    unfold subGramR subGram; exact (ofRat_finSum (R := Rat) _).symm
  have hmt : ∀ a b, matMulTR (R := Rat) L a b = matMulT L a b := fun a b => by
    unfold matMulTR matMulT; exact (ofRat_finSum (R := Rat) _).symm
  have hre : ∀ a, rowErrR (R := Rat) e a = rowErr e a := fun a => by
    unfold rowErrR rowErr; exact (ofRat_finSum (R := Rat) _).symm
  have habs : ∀ q : Rat, absR (R := Rat) q = q.abs := fun q => (ofRat_abs (R := Rat) q).symm
  have h := unified_l0_topm_unique_opt_recovery_psd_R (R := Rat) P lam0 cert huniq cols hsort hcov
    L e B_diag rho_eff
    (fun a b => by rw [hgram, hmt, habs]; exact he a b)
    heSym (fun a => by rw [hre]; exact hrhoEff a) hrhoMin hStar hmin hray
  rcases h with ⟨hsupp, h1, h2⟩
  dsimp only [ofRat, id] at h1 h2
  have hns : normSqR (R := Rat) (fun j => pool.beta 0 j - βStar j) =
      normSq (vecSub (pool.beta 0) βStar) := (ofRat_normSq (R := Rat) _).symm
  have htv : normSqR (R := Rat) (matTVecR (R := Rat) L
      (subVecR (R := Rat) cols (fun j => pool.beta 0 j - βStar j))) =
      normSq (matTVec L (subVec cols (vecSub (pool.beta 0) βStar))) := by
    have h1' : matTVecR (R := Rat) L (subVecR (R := Rat) cols (fun j => pool.beta 0 j - βStar j)) =
        matTVec L (subVec cols (vecSub (pool.beta 0) βStar)) := funext fun k => by
      unfold matTVecR matTVec subVecR subVec vecSub; exact (ofRat_finSum (R := Rat) _).symm
    rw [h1']; exact (ofRat_normSq (R := Rat) _).symm
  exact ⟨hsupp, by rwa [htv, hns] at h1, fun hp => by have h2' := h2 hp; rwa [hns] at h2'⟩

end
end QuadraticL0RecoveryRat

/-! ## 4. Strict `<= std3` Compile-Time Axiom Guards -/

#assert_std3 strong_convexity_finish_ray_R
#assert_std3 TopMRashomonCertR.tol_nonneg_of_pos
#assert_std3 topm_all_feas_in_pool_of_lt_M_R
#assert_std3 topm_topr_support_containment_lt_R
#assert_std3 topm_topr_support_containment_R
#assert_std3 topm_near_opt_unique_support_R
#assert_std3 topm_unique_support_of_gap_R
#assert_std3 topm_unique_support_of_wire_gap_R
#assert_std3 topm_unique_support_of_singleton_pool_R
#assert_std3 topm_unique_supp_hyp_of_wire_gap_R
#assert_std3 topm_unique_support_R
#assert_std3 topm_near_opt_unique_support
#assert_std3 topm_unique_support_of_gap
#assert_std3 topm_unique_support_of_wire_gap
#assert_std3 topm_unique_support_of_singleton_pool
#assert_std3 topm_topr_support_containment
#assert_std3 l0_bwen_topm_rashomon_cert_R
#assert_std3 l0_bwen_topm_min_effect_rashomon_cert_R
#assert_std3 sameSuppRayFeas_suppEq_exists_R
#assert_std3 sameSuppRayFeas_box_card_comp_R
#assert_std3 sameSuppRayFeas_box_card_R
#assert_std3 sameSuppRayFeas_same_sign_min_effect_R
#assert_std3 sameSuppRayFeas_nonneg_box_min_effect_R
#assert_std3 sameSuppRayFeas_nonneg_box_card_min_effect_R
#assert_std3 unified_resR_convex_comb
#assert_std3 unified_resR_diff
#assert_std3 unified_penCoordR_convex_growth
#assert_std3 unified_l0_same_supp_convex_growth_R
#assert_std3 unified_l0_same_supp_midpoint_growth_R
#assert_std3 unified_l0_same_supp_energy_le_R
#assert_std3 unified_l0_same_supp_ridge_dist_le_R
#assert_std3 unified_l0_same_supp_rsc_dist_le_R
#assert_std3 unified_l0_same_supp_psd_dist_le_R
#assert_std3 unified_l0_topm_unique_opt_recovery_R
#assert_std3 unified_l0_topm_unique_opt_recovery_rsc_R
#assert_std3 unified_l0_topm_unique_opt_recovery_psd_R
#assert_std3 unified_l0_topm_unique_opt_recovery
#assert_std3 unified_l0_topm_unique_opt_recovery_rsc
#assert_std3 unified_l0_topm_unique_opt_recovery_psd

end LeanQbe.T.Examples.NumOpt.Spec
