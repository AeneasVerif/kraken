/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
public import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# `NumOpt.Proofs.L0Card.MathHelpers`: Pure `UnifiedProb` `ℓ₀`-Card / Top-`M` / Path Lemmas

Pure (`<= std3`, zero C0 stepping) math, duality, simultaneous screening, Top-`M` pool invariant,
Rashomon optimality, cardinality path, and sizing lemmas shared across `Proofs/L0Card/*` and
`L0CardProc`:
1. `unifiedL0_penCoord_zero`, `unifiedL0_obj_of_unifiedObj`.
2. `unifiedL0_card_weak_duality`, `unifiedL0_card_screen_fix0_sound`,
   `unifiedL0_card_screen_fix1_sound` from `L0CardNodeDualCert`.
3. `UnifiedTopMPoolValid` & `UnifiedL0TopMPoolInv` transitions (init, warm-pool insert/update,
   infeasibility, zero-box conflict, collapse-0, exact collapse-1, prune, simultaneous screen,
   close-leaf, branch, and empty-stack Rashomon global optimality + completeness!).
4. `UnifiedL0CardOptAt` (`M = 1` specialization) & `UnifiedL0CardPathCertified` monotonicity.
5. `decodePool` indexing & `bwenL0CardWorkBytes` sizing lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs

/-! ## 0. Private Direct `Rat`/`Nat` Micro-Helpers -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩

private theorem m_r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem m_r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem m_r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem m_r_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  m_r_tr (m_r_ar h1) (m_r_al h2)
private theorem m_r_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact m_r_add h1 (Rat.neg_le_neg h2)
private theorem m_r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := m_r_sub h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem m_r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := m_r_ar (c := b) h; rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc,
    Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem m_r_le_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := m_r_ar (c := b) h
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at h1
  exact h1
private theorem m_r_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := m_r_ar (c := -b) h
  rwa [Rat.add_comm b c, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
    ← Rat.sub_eq_add_neg] at h1
private theorem m_r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := m_r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem m_r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem m_r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem m_r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem m_r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem m_r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem m_r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem m_r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1)
private theorem m_r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h1 (Rat.le_trans h2 hca)
private theorem m_r_not_lt {a b : Rat} (h : a ≤ b) : ¬(b < a) := Rat.not_lt.mpr h
private theorem m_nat_lt_of_le_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne hle hne
private theorem m_nat_le_pred_of_lt {a b : Nat} (h : a < b) : a ≤ b - 1 :=
  Nat.le_sub_of_add_le h
private theorem m_nat_pred_lt {b : Nat} (h : 0 < b) : b - 1 < b :=
  Nat.sub_lt h (Nat.zero_lt_one)
private theorem m_nat_lt_pred_of_lt_ne {a b : Nat} (h : a < b) (hne : a ≠ b - 1) : a < b - 1 :=
  Nat.lt_of_le_of_ne (Nat.le_sub_of_add_le h) hne
private theorem m_nat_sub_add_one {a : Nat} (h : 0 < a) : a - 1 + 1 = a :=
  Nat.sub_add_cancel h
private theorem m_nat_add_le_add4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Nat}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) :
    a₁ + a₂ + a₃ + a₄ ≤ b₁ + b₂ + b₃ + b₄ :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
private theorem m_nat_add_mod8 {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) : (a + b) % 8 = 0 := by
  rw [Nat.add_mod, ha, hb]

/-! ## 1. Basic `UnifiedProb` `ℓ₀` Objective & `μ`-Shifted Weak Duality + Screening -/

private theorem finSum_eq_one {k : Nat} (hk : k = 1) (f : Fin k → Rat) :
    finSum f = f ⟨0, hk ▸ Nat.zero_lt_one⟩ := by
  subst hk; unfold finSum
  change (0 : Rat) + f ⟨0, by decide⟩ = f ⟨0, by decide⟩
  exact Rat.zero_add _

public theorem unifiedL0_penCoord_zero (P : UnifiedProb) (j : Fin P.p) : P.penCoord j 0 = 0 := by
  unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
  simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]

public theorem unifiedL0_dot_matVec (P : UnifiedProb) (β : RVec P.p) (θ : RVec P.n) :
    dot (P.matVec β) θ = finSum (fun j : Fin P.p => β j * P.xtVec θ j) := by
  unfold dot UnifiedProb.matVec UnifiedProb.xtVec UnifiedProb.col
  have h1 : finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * β j) * θ i) =
      finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * β j * θ i)) := by
    refine finSum_congr fun i => ?_
    rw [Rat.mul_comm _ (θ i), ← finSum_mul_left]
    exact finSum_congr fun j => by rw [Rat.mul_comm (θ i)]
  rw [h1, finSum_swap]
  refine finSum_congr fun j => ?_
  unfold dot
  rw [← finSum_mul_left]
  exact finSum_congr fun i => by rw [Rat.mul_comm (P.X i j), Rat.mul_assoc]

public theorem unifiedL0_obj_of_unifiedObj {P : UnifiedProb} {lam0 : RVec P.p}
    (hval : L0CardValidProb P lam0) (β : RVec P.p) (s : Fin P.effNg → Rat) :
    unifiedL0Obj P lam0 β =
      P.unifiedObj β s + finSum (fun j : Fin P.p => if β j = 0 then 0 else lam0 j) := by
  rcases hval with ⟨hng, hkind, _, _⟩
  unfold unifiedL0Obj UnifiedProb.unifiedObj
  have heff : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hng]
  have h0eff : 0 < P.effNg := heff ▸ Nat.zero_lt_one
  have hblk : finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) =
      finSum (fun j : Fin P.p => P.penCoord j (β j)) := by
    rw [finSum_eq_one heff]
    unfold UnifiedProb.blockPen
    rw [hkind ⟨0, h0eff⟩]
    have hg0 : P.g0 ⟨0, h0eff⟩ = 0 := P.hgPtr0
    have hg1 : P.g1 ⟨0, h0eff⟩ = P.p := by
      unfold UnifiedProb.g1
      have hlast := P.hgPtrLast
      have heq : (⟨0, h0eff⟩ : Fin P.effNg).succ =
          ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := by
        apply Fin.ext; simp [hng]
      rw [heq]; exact hlast
    rw [hg0, hg1]
    unfold rangeSum
    exact finSum_congr fun j => by
      have hj : 0 ≤ j.val ∧ j.val < P.p := ⟨Nat.zero_le _, j.isLt⟩
      simp [hj]
  rw [hblk, finSum_add, Rat.add_comm (finSum fun j => if β j = 0 then 0 else lam0 j),
    ← Rat.add_assoc]

private theorem uCardSlack_nonneg {P : UnifiedProb} {lam0 : RVec P.p}
    {assign : Fin P.p → NodeState} {β : RVec P.p} {θ : RVec P.n} {μ : Rat} {C : Fin P.p → Rat}
    (hC : ∀ j : Fin P.p, assign j ≠ .fixed0 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + C j)
    (hβ : P.BoxFeas β) (hcons : Consistent assign β) (j : Fin P.p) :
    0 ≤ (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j) -
        (if assign j = .fixed1 then lam0 j else 0) +
        (match assign j with
         | .fixed0 => 0
         | .fixed1 => C j
         | .undec => max 0 (C j - lam0 j - μ)) +
        (if assign j = .undec ∧ β j ≠ 0 then μ else 0) -
        β j * P.xtVec θ j := by
  cases ha : assign j with
  | fixed0 =>
    have hz : β j = 0 := (hcons j).1 ha
    rw [hz, unifiedL0_penCoord_zero P j]
    simp only [↓reduceIte, reduceCtorEq, false_and, Rat.add_zero, Rat.zero_mul, m_r_sub_zero]
    exact Rat.le_refl
  | fixed1 =>
    have hnz : β j ≠ 0 := (hcons j).2 ha
    have hcj := hC j (by rw [ha]; intro h; cases h) (β j) (hβ j).1 (hβ j).2
    rw [Rat.mul_comm] at hcj
    simp only [hnz, ↓reduceIte, reduceCtorEq, false_and, Rat.add_zero]
    rw [Rat.add_comm (lam0 j) (P.penCoord j (β j)), m_r_add_sub_cancel]
    exact m_r_sub_nn hcj
  | undec =>
    by_cases hz : β j = 0
    · rw [hz, unifiedL0_penCoord_zero P j]
      simp only [↓reduceIte, reduceCtorEq, ne_eq, not_true_eq_false, and_false, Rat.add_zero,
        Rat.zero_add, Rat.zero_mul, m_r_sub_zero]
      exact L0BwenProb.rat_max_ge_left 0 (C j - lam0 j - μ)
    · have hcj := hC j (by rw [ha]; intro h; cases h) (β j) (hβ j).1 (hβ j).2
      rw [Rat.mul_comm] at hcj
      simp only [hz, ↓reduceIte, reduceCtorEq, ne_eq, not_false_eq_true, true_and, m_r_sub_zero]
      have hm := L0BwenProb.rat_max_ge_right 0 (C j - lam0 j - μ)
      have h1 : lam0 j + P.penCoord j (β j) + (C j - lam0 j - μ) + μ =
          P.penCoord j (β j) + C j := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          show lam0 j + P.penCoord j (β j) + (C j + -lam0 j + -μ) + μ =
            P.penCoord j (β j) + C j + (lam0 j + -lam0 j) + (-μ + μ) by ac_rfl,
          Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
      have h2 := m_r_ar (c := μ) (m_r_al (c := lam0 j + P.penCoord j (β j)) hm)
      rw [h1] at h2
      exact m_r_sub_nn (m_r_tr hcj h2)

private theorem unifiedL0_card_gap_ge {P : UnifiedProb} {lam0 : RVec P.p}
    {assign : Fin P.p → NodeState} {K : Nat} {θ : RVec P.n} {μ D_lo : Rat} {C : Fin P.p → Rat}
    (hcert : L0CardNodeDualCert P lam0 assign K θ μ D_lo C)
    {β : RVec P.p} (_hβ : P.BoxFeas β) (hcons : Consistent assign β) (hcard : supportCount β ≤ K) :
    finSum (fun j : Fin P.p =>
      (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j) -
      (if assign j = .fixed1 then lam0 j else 0) +
      (match assign j with
       | .fixed0 => 0
       | .fixed1 => C j
       | .undec => max 0 (C j - lam0 j - μ)) +
      (if assign j = .undec ∧ β j ≠ 0 then μ else 0) -
      β j * P.xtVec θ j) ≤ unifiedL0Obj P lam0 β - D_lo := by
  rcases hcert with ⟨hC, hμ, _, hD⟩
  unfold unifiedL0Obj
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot UnifiedProb.res vecSub
      rw [← finSum_sub]
      exact finSum_congr fun i => m_r_sub_mul _ _ _
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) := by
        refine finSum_congr fun i => ?_
        have h2eq : (-2 : Rat) * (P.res β i * θ i) = -(P.res β i * θ i) + -(P.res β i * θ i) := by
          have h2 : (2 : Rat) = 1 + 1 := by
            change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
            rw [← Rat.natCast_add]
          rw [show (-2 : Rat) = -(2 : Rat) from rfl, h2, Rat.neg_mul, Rat.add_mul, Rat.one_mul,
            Rat.neg_add]
        rw [m_r_sub_mul, m_r_mul_sub, m_r_mul_sub, h2eq, Rat.mul_comm (θ i) (P.res β i),
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        ac_rfl
      rw [h1, finSum_add, finSum_add, finSum_mul_left]
      rw [Rat.neg_mul, ← Rat.add_assoc, ← Rat.sub_eq_add_neg]
    have hhalf2 : (1 / 2 : Rat) * (2 * dot (P.res β) θ) = dot (P.res β) θ := by
      rw [← Rat.mul_assoc, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul]
    rw [hns, Rat.mul_add, m_r_mul_sub, hhalf2, hdot,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (1 / 2 : Rat) * normSq (P.res β) + (-dot P.y θ + dot (P.matVec β) θ) +
        1 / 2 * normSq θ + -dot (P.matVec β) θ =
        1 / 2 * normSq (P.res β) + (-dot P.y θ + 1 / 2 * normSq θ) +
        (dot (P.matVec β) θ + -dot (P.matVec β) θ) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [unifiedL0_dot_matVec P β θ] at hsq
  have hfit_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hmu_sum : finSum (fun j => if assign j = .undec ∧ β j ≠ 0 then μ else 0) =
      (undecActiveCount assign β : Rat) * μ := by
    unfold undecActiveCount
    rw [← finSum_ite_bool_const _ μ]
    refine finSum_congr fun j => ?_
    cases assign j <;> by_cases h0 : β j = 0 <;> simp [h0]
  have hcnt := consistent_supportCount_decomp hcons
  have hle_nat : undecActiveCount assign β ≤ K - nodeFixed1Count assign :=
    Nat.le_sub_of_add_le' (hcnt ▸ hcard)
  have hle_rat : (undecActiveCount assign β : Rat) ≤ ((K - nodeFixed1Count assign : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hle_nat
  have hmu_nn : 0 ≤ (((K - nodeFixed1Count assign : Nat) : Rat) -
      (undecActiveCount assign β : Rat)) * μ :=
    Rat.mul_nonneg (m_r_sub_nn hle_rat) hμ
  have hslack : finSum (fun j : Fin P.p =>
      (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j) -
      (if assign j = .fixed1 then lam0 j else 0) +
      (match assign j with
       | .fixed0 => 0
       | .fixed1 => C j
       | .undec => max 0 (C j - lam0 j - μ)) +
      (if assign j = .undec ∧ β j ≠ 0 then μ else 0) -
      β j * P.xtVec θ j) =
      finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) -
      finSum (fun j : Fin P.p => if assign j = .fixed1 then lam0 j else 0) +
      finSum (fun j : Fin P.p => match assign j with
        | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ)) +
      (undecActiveCount assign β : Rat) * μ -
      finSum (fun j : Fin P.p => β j * P.xtVec θ j) := by
    rw [← hmu_sum, ← finSum_sub, ← finSum_add, ← finSum_add, ← finSum_sub]
  rw [hslack]
  have hD' : D_lo ≤ (dot P.y θ - (1 / 2) * normSq θ) -
      ((K - nodeFixed1Count assign : Nat) : Rat) * μ +
      finSum (fun j : Fin P.p => if assign j = .fixed1 then lam0 j else 0) -
      finSum (fun j : Fin P.p => match assign j with
        | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ)) := hD
  clear hC _hβ hcons hcard hcnt hle_nat hle_rat hD hslack hmu_sum
  generalize finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) = s1
  generalize finSum (fun j : Fin P.p => if assign j = .fixed1 then lam0 j else 0) = s2 at hD' ⊢
  generalize finSum (fun j : Fin P.p => match assign j with
    | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j - μ)) = s3 at hD' ⊢
  generalize finSum (fun j : Fin P.p => β j * P.xtVec θ j) = s4 at hsq ⊢
  generalize ((K - nodeFixed1Count assign : Nat) : Rat) = kr at hD' hmu_nn
  generalize (undecActiveCount assign β : Rat) = ua at hmu_nn ⊢
  generalize (1 / 2 : Rat) * normSq (P.res β) = fitB at hsq ⊢
  generalize dot P.y θ - (1 / 2 : Rat) * normSq θ = fitT at hsq hD'
  generalize (1 / 2 : Rat) * normSq (vecSub (P.res β) θ) = fitD at hsq hfit_nn
  have hstep1 : fitB + s1 - (fitT - kr * μ + s2 - s3) ≤ fitB + s1 - D_lo :=
    m_r_sub Rat.le_refl hD'
  have hmu_le : ua * μ ≤ kr * μ := by
    rw [m_r_sub_mul] at hmu_nn; exact m_r_le_of_sub_nn hmu_nn
  have hsq_le : -s4 ≤ fitB - fitT := by
    have h1 := m_r_le_add_r (a := -s4) hfit_nn
    rw [Rat.add_comm, ← Rat.sub_eq_add_neg, ← hsq] at h1
    exact h1
  have hcomb : s1 - s2 + s3 + ua * μ - s4 ≤ (fitB - fitT) + kr * μ + s1 - s2 + s3 := by
    have h1 := m_r_add hsq_le hmu_le
    have h2 := m_r_al (c := s1 - s2 + s3) h1
    have hL : s1 - s2 + s3 + (-s4 + ua * μ) = s1 - s2 + s3 + ua * μ - s4 := by
      simp only [Rat.sub_eq_add_neg]; ac_rfl
    have hR : s1 - s2 + s3 + ((fitB - fitT) + kr * μ) = (fitB - fitT) + kr * μ + s1 - s2 + s3 := by
      simp only [Rat.sub_eq_add_neg]; ac_rfl
    rw [hL, hR] at h2; exact h2
  have hident : (fitB - fitT) + kr * μ + s1 - s2 + s3 = fitB + s1 - (fitT - kr * μ + s2 - s3) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    ac_rfl
  exact m_r_tr hcomb (hident ▸ hstep1)

/-- **`μ`-Shifted Cardinality Weak Duality on `UnifiedProb` (`<= std3`):**
For any box-feasible `β` consistent with `assign` and `‖β‖₀ ≤ K`, `D_lo ≤ unifiedL0Obj P lam0 β`. -/
public theorem unifiedL0_card_weak_duality {P : UnifiedProb} {lam0 : RVec P.p}
    {assign : Fin P.p → NodeState} {K : Nat} {θ : RVec P.n} {μ D_lo : Rat} {C : Fin P.p → Rat}
    (hcert : L0CardNodeDualCert P lam0 assign K θ μ D_lo C)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent assign β) (hcard : supportCount β ≤ K) :
    D_lo ≤ unifiedL0Obj P lam0 β := by
  have hge := unifiedL0_card_gap_ge hcert hβ hcons hcard
  have hnn := finSum_nonneg fun j => uCardSlack_nonneg (lam0 := lam0) (μ := μ) hcert.1 hβ hcons j
  exact m_r_le_of_sub_nn (m_r_tr hnn hge)

/-- **Strengthened `FIXED0` Screening on `UnifiedProb` (`<= std3`, works even at `lam0 = 0`!):**
If `assign j = .undec` and `C j + G < lam0 j + μ` with `U - D_lo ≤ G`, then `β j = 0`. -/
public theorem unifiedL0_card_screen_fix0_sound {P : UnifiedProb} {lam0 : RVec P.p}
    {assign : Fin P.p → NodeState} {K : Nat} {θ : RVec P.n} {μ D_lo U G : Rat} {C : Fin P.p → Rat}
    (hcert : L0CardNodeDualCert P lam0 assign K θ μ D_lo C)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent assign β) (hcard : supportCount β ≤ K)
    (hU : unifiedL0Obj P lam0 β ≤ U) (hG : U - D_lo ≤ G)
    (j : Fin P.p) (hundec : assign j = .undec)
    (hscr : C j + G < lam0 j + μ) : β j = 0 := by
  have hge := unifiedL0_card_gap_ge hcert hβ hcons hcard
  have hterm := finSum_le_of_nonneg_single
    (uCardSlack_nonneg (lam0 := lam0) (μ := μ) hcert.1 hβ hcons) j
  have hΔ : (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j) -
      (if assign j = .fixed1 then lam0 j else 0) +
      (match assign j with
       | .fixed0 => 0
       | .fixed1 => C j
       | .undec => max 0 (C j - lam0 j - μ)) +
      (if assign j = .undec ∧ β j ≠ 0 then μ else 0) -
      β j * P.xtVec θ j ≤ G :=
    m_r_tr hterm (m_r_tr hge (m_r_tr (m_r_sub hU Rat.le_refl) hG))
  by_cases h0 : β j = 0
  · exact h0
  · exfalso
    rw [hundec] at hΔ
    simp only [h0, ↓reduceIte, reduceCtorEq, ne_eq, not_false_eq_true, true_and, m_r_sub_zero] at hΔ
    have hcj := hcert.1 j (by rw [hundec]; intro h; cases h) (β j) (hβ j).1 (hβ j).2
    rw [Rat.mul_comm] at hcj
    have hmax := L0BwenProb.rat_max_ge_left 0 (C j - lam0 j - μ)
    have h1 : lam0 j + P.penCoord j (β j) + 0 + μ - β j * P.xtVec θ j ≤ G :=
      m_r_tr (m_r_sub (m_r_ar (m_r_al hmax)) Rat.le_refl) hΔ
    rw [Rat.add_zero] at h1
    have h2 : lam0 j + μ - C j ≤ lam0 j + P.penCoord j (β j) + μ - β j * P.xtVec θ j := by
      have h3 : -(C j) ≤ P.penCoord j (β j) - β j * P.xtVec θ j := by
        have h4 := m_r_ar (c := -(C j) + -(β j * P.xtVec θ j)) hcj
        rw [show β j * P.xtVec θ j + (-(C j) + -(β j * P.xtVec θ j)) =
            -(C j) + (β j * P.xtVec θ j + -(β j * P.xtVec θ j)) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero,
          show P.penCoord j (β j) + C j + (-(C j) + -(β j * P.xtVec θ j)) =
            P.penCoord j (β j) + -(β j * P.xtVec θ j) + (C j + -(C j)) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h4
        exact h4
      have h4 := m_r_al (c := lam0 j + μ) h3
      rw [← Rat.sub_eq_add_neg] at h4
      have h5 : lam0 j + μ + (P.penCoord j (β j) - β j * P.xtVec θ j) =
          lam0 j + P.penCoord j (β j) + μ - β j * P.xtVec θ j := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
      exact h5 ▸ h4
    exact m_r_not_lt (m_r_le_of_sub_le (m_r_tr h2 h1)) hscr

/-- **Strengthened `FIXED1` Screening on `UnifiedProb` (`<= std3`):**
Using the exact same `C` from `L0CardNodeDualCert`, if `assign j = .undec` and
`lam0 j + μ + G < C j` with `U - D_lo ≤ G`, then `β j ≠ 0`! -/
public theorem unifiedL0_card_screen_fix1_sound {P : UnifiedProb} {lam0 : RVec P.p}
    {assign : Fin P.p → NodeState} {K : Nat} {θ : RVec P.n} {μ D_lo U G : Rat} {C : Fin P.p → Rat}
    (hcert : L0CardNodeDualCert P lam0 assign K θ μ D_lo C)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent assign β) (hcard : supportCount β ≤ K)
    (hU : unifiedL0Obj P lam0 β ≤ U) (hG : U - D_lo ≤ G)
    (j : Fin P.p) (hundec : assign j = .undec)
    (hscr : lam0 j + μ + G < C j) : β j ≠ 0 := by
  have hge := unifiedL0_card_gap_ge hcert hβ hcons hcard
  have hterm := finSum_le_of_nonneg_single
    (uCardSlack_nonneg (lam0 := lam0) (μ := μ) hcert.1 hβ hcons) j
  have hΔ : (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j) -
      (if assign j = .fixed1 then lam0 j else 0) +
      (match assign j with
       | .fixed0 => 0
       | .fixed1 => C j
       | .undec => max 0 (C j - lam0 j - μ)) +
      (if assign j = .undec ∧ β j ≠ 0 then μ else 0) -
      β j * P.xtVec θ j ≤ G :=
    m_r_tr hterm (m_r_tr hge (m_r_tr (m_r_sub hU Rat.le_refl) hG))
  intro h0
  rw [hundec, h0, unifiedL0_penCoord_zero P j] at hΔ
  simp only [↓reduceIte, reduceCtorEq, ne_eq, not_true_eq_false, and_false, Rat.add_zero,
    Rat.zero_add, Rat.zero_mul, m_r_sub_zero] at hΔ
  have hmax := L0BwenProb.rat_max_ge_right 0 (C j - lam0 j - μ)
  have hle : C j - lam0 j - μ ≤ G := m_r_tr hmax hΔ
  have hle2 : C j ≤ lam0 j + μ + G := by
    have h1 := m_r_le_of_sub_le (m_r_le_of_sub_le hle)
    rwa [show lam0 j + (μ + G) = lam0 j + μ + G by ac_rfl] at h1
  exact m_r_not_lt hle2 hscr

/-! ## 2. `TopMPool` List Plumbing & `UnifiedL0TopMPoolInv` Transitions -/

private theorem getD_mem_of_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

private theorem exists_getD_of_mem {α : Type} (l : List α) (d : α) {x : α} (hx : x ∈ l) :
    ∃ i : Nat, i < l.length ∧ l.getD i d = x := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩

private theorem getD_take_of_lt {α : Type} (l : List α) (d : α) {n i : Nat} (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

public theorem pairwise_iff_getD {α : Type} (R : α → α → Prop) (l : List α) (d : α) :
    l.Pairwise R ↔ ∀ a b : Nat, a < b → b < l.length → R (l.getD a d) (l.getD b d) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons, ih]
    constructor
    · intro ⟨hx, hxs⟩ a b hab hb
      cases a with
      | zero =>
        cases b with
        | zero => exact absurd hab (Nat.lt_irrefl 0)
        | succ b' =>
          simp only [List.length_cons] at hb
          exact hx (xs.getD b' d) (getD_mem_of_lt xs d (Nat.lt_of_succ_lt_succ hb))
      | succ a' =>
        cases b with
        | zero => exact absurd hab (Nat.not_lt_zero _)
        | succ b' =>
          simp only [List.length_cons] at hb
          exact hxs a' b' (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb)
    · intro h
      refine ⟨fun y hy => ?_, fun a b hab hb =>
        h (a + 1) (b + 1) (Nat.succ_lt_succ hab)
          (by rw [List.length_cons]; exact Nat.succ_lt_succ hb)⟩
      rcases exists_getD_of_mem xs d hy with ⟨k, hk, rfl⟩
      exact h 0 (k + 1) (Nat.zero_lt_succ k) (by rw [List.length_cons]; exact Nat.succ_lt_succ hk)

private theorem pairwise_take {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (n : Nat) : (l.take n).Pairwise R := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hc := List.pairwise_cons.mp hp
      rw [List.take_succ_cons, List.pairwise_cons]
      exact ⟨fun y hy => hc.1 y (List.mem_of_mem_take hy), ih hc.2 n⟩

private theorem insertSorted_length {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p)) :
    (insertSorted e l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold insertSorted; split <;> simp [ih]

private theorem insertSorted_mem {p : Nat} (e x : TopMEntry p) (l : List (TopMEntry p)) :
    x ∈ insertSorted e l ↔ x = e ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted; split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
               (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
             fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
               (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

private theorem insertSorted_sorted {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hs : l.Pairwise (fun x y => x.pHi ≤ y.pHi)) :
    (insertSorted e l).Pairwise (fun x y => x.pHi ≤ y.pHi) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hc := List.pairwise_cons.mp hs
    unfold insertSorted
    by_cases hle : e.pHi ≤ y.pHi
    · simp only [hle, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, hc.1, hc.2⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hys
      · exact hle
      · exact Rat.le_trans hle (hc.1 z hys)
    · simp only [hle, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hc.2⟩
      rw [insertSorted_mem] at hz
      rcases hz with rfl | hys
      · exact Rat.le_of_lt (Rat.not_le.mp hle)
      · exact hc.1 z hys

private theorem insertSorted_distinct {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hd : l.Pairwise (fun x y => ¬ suppEq x.beta y.beta))
    (hne : ∀ x ∈ l, ¬ suppEq e.beta x.beta) :
    (insertSorted e l).Pairwise (fun x y => ¬ suppEq x.beta y.beta) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hc := List.pairwise_cons.mp hd
    unfold insertSorted; split
    · rw [List.pairwise_cons]; exact ⟨hne, hd⟩
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hc.2 (fun x hx => hne x (List.mem_cons_of_mem y hx))⟩
      rw [insertSorted_mem] at hz
      rcases hz with rfl | hys
      · intro h; exact hne y List.mem_cons_self (suppEq_symm h)
      · exact hc.1 z hys

private theorem insertSorted_take_exact {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hne : 0 < l.length)
    (hle_last : e.pHi ≤ (l.getD (l.length - 1) (defaultTopMEntry p)).pHi) :
    (insertSorted e l).take l.length = insertSorted e (l.take (l.length - 1)) := by
  induction l with
  | nil => simp at hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, List.take_zero]
        at hle_last ⊢
      have hle' : e.pHi ≤ x.pHi := hle_last
      unfold insertSorted; simp [hle']
    | cons y ys =>
      have hne_tail : 0 < (y :: ys).length := by simp
      have hle_tail :
          e.pHi ≤ ((y :: ys).getD ((y :: ys).length - 1) (defaultTopMEntry p)).pHi := by
        simpa using hle_last
      have iht := ih hne_tail hle_tail
      have hlen : (x :: y :: ys).length = (y :: ys).length + 1 := rfl
      have htake_sub : (x :: y :: ys).take ((x :: y :: ys).length - 1) =
          x :: (y :: ys).take ((y :: ys).length - 1) := by
        simp [List.take_succ_cons]
      rw [htake_sub]
      unfold insertSorted
      by_cases hle : e.pHi ≤ x.pHi
      · simp only [hle, ↓reduceIte, hlen, List.take_succ_cons]; rfl
      · simp only [hle, ↓reduceIte, hlen, List.take_succ_cons]; rw [iht]

private theorem removeAt_length {α : Type} (idx : Nat) (l : List α) (h : idx < l.length) :
    (removeAt idx l).length + 1 = l.length := by
  induction l generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => simp [removeAt]
    | succ k =>
      simp only [List.length_cons] at h
      have hk := ih k (Nat.lt_of_succ_lt_succ h)
      simp only [removeAt, List.length_cons]; rw [hk]

private theorem removeAt_mem_subset {α : Type} {idx : Nat} {l : List α} {x : α}
    (hx : x ∈ removeAt idx l) : x ∈ l := by
  induction l generalizing idx with
  | nil => simp [removeAt] at hx
  | cons a t ih =>
    cases idx with
    | zero => exact List.mem_cons_of_mem a hx
    | succ k =>
      simp only [removeAt, List.mem_cons] at hx ⊢
      rcases hx with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (ih ht)

private theorem removeAt_pairwise {α : Type} {R : α → α → Prop} (idx : Nat) {l : List α}
    (hp : l.Pairwise R) : (removeAt idx l).Pairwise R := by
  induction l generalizing idx with
  | nil => simp [removeAt]
  | cons a t ih =>
    have hc := List.pairwise_cons.mp hp
    cases idx with
    | zero => exact hc.2
    | succ k =>
      simp only [removeAt, List.pairwise_cons]
      exact ⟨fun y hy => hc.1 y (removeAt_mem_subset hy), ih k hc.2⟩

private theorem removeAt_mem_of_ne {α : Type} (l : List α) (d : α) {idx a : Nat}
    (ha : a < l.length) (hne : a ≠ idx) : l.getD a d ∈ removeAt idx l := by
  induction l generalizing idx a with
  | nil => simp at ha
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases a with
      | zero => exact absurd rfl hne
      | succ a' =>
        simp only [List.length_cons] at ha
        exact getD_mem_of_lt xs d (Nat.lt_of_succ_lt_succ ha)
    | succ k =>
      cases a with
      | zero => exact List.mem_cons_self
      | succ a' =>
        simp only [List.length_cons] at ha
        exact List.mem_cons_of_mem x (ih (Nat.lt_of_succ_lt_succ ha)
          fun h => hne (congrArg Nat.succ h))

private theorem removeAt_not_suppEq {p : Nat} (l : List (TopMEntry p))
    (hd : l.Pairwise (fun x y => ¬ suppEq x.beta y.beta))
    {idx : Nat} (hidx : idx < l.length) {β : RVec p}
    (hsame : suppEq β (l.getD idx (defaultTopMEntry p)).beta) :
    ∀ x ∈ removeAt idx l, ¬ suppEq β x.beta := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    have hc := List.pairwise_cons.mp hd
    cases idx with
    | zero =>
      intro x hx hEq
      exact hc.1 x hx (suppEq_trans (suppEq_symm hsame) hEq)
    | succ k =>
      intro x hx
      simp only [removeAt, List.mem_cons] at hx
      simp only [List.length_cons] at hidx
      rcases hx with rfl | ht
      · intro hEq
        have hmem := getD_mem_of_lt t (defaultTopMEntry p) (Nat.lt_of_succ_lt_succ hidx)
        exact hc.1 _ hmem (suppEq_trans (suppEq_symm hEq) hsame)
      · exact ih hc.2 (Nat.lt_of_succ_lt_succ hidx) hsame x ht

private theorem unifiedTopMPoolValid_iff_pairwise {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} :
    UnifiedTopMPoolValid P lam0 mode M pool ↔
      pool.len ≤ M ∧
      (∀ e ∈ pool.entries, P.BoxFeas e.beta ∧ CardFeas mode e.beta ∧
        unifiedL0Obj P lam0 e.beta ≤ e.pHi) ∧
      pool.entries.Pairwise (fun x y => ¬ suppEq x.beta y.beta) ∧
      pool.entries.Pairwise (fun x y => x.pHi ≤ y.pHi) := by
  unfold UnifiedTopMPoolValid TopMPool.len TopMPool.beta TopMPool.pHi
  rw [pairwise_iff_getD (fun x y : TopMEntry P.p => ¬ suppEq x.beta y.beta)
        pool.entries (defaultTopMEntry P.p),
      pairwise_iff_getD (fun x y : TopMEntry P.p => x.pHi ≤ y.pHi)
        pool.entries (defaultTopMEntry P.p)]
  constructor
  · intro ⟨hlen, hfeas, hdist, hsort⟩
    refine ⟨hlen, fun e he => ?_,
      fun a b hab hb => hdist a b (Nat.lt_trans hab hb) hb (Nat.ne_of_lt hab),
      fun a b hab hb => hsort a b (Nat.le_of_lt hab) hb⟩
    rcases exists_getD_of_mem pool.entries (defaultTopMEntry P.p) he with ⟨a, ha, rfl⟩
    exact hfeas a ha
  · intro ⟨hlen, hfeas, hdist, hsort⟩
    refine ⟨hlen, fun a ha => hfeas _ (getD_mem_of_lt pool.entries _ ha),
      fun a b ha hb hne => ?_, fun a b hab hb => ?_⟩
    · by_cases hlt : a < b
      · exact hdist a b hlt hb
      · intro heq
        exact hdist b a (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)) ha
          (suppEq_symm heq)
    · by_cases heq : a = b
      · subst heq; exact Rat.le_refl
      · exact hsort a b (Nat.lt_of_le_of_ne hab heq) hb

public theorem unifiedL0_topm_empty_valid (P : UnifiedProb) (lam0 : RVec P.p)
    (mode : CardMode) (M : Nat) :
    UnifiedTopMPoolValid P lam0 mode M TopMPool.empty := by
  rw [unifiedTopMPoolValid_iff_pairwise]
  exact ⟨Nat.zero_le M, fun _ h => (by cases h), List.Pairwise.nil, List.Pairwise.nil⟩

public theorem unifiedL0_topm_init_of_valid {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    (hv : UnifiedTopMPoolValid P lam0 mode M pool) :
    UnifiedL0TopMPoolInv P lam0 mode M pool tol [fun _ => .undec] :=
  ⟨hv, fun β _ _ => Or.inr (Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩)⟩

public theorem unifiedL0_topm_valid_of_insert_distinct {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p}
    (hv : UnifiedTopMPoolValid P lam0 mode M pool)
    (e : TopMEntry P.p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_obj : unifiedL0Obj P lam0 e.beta ≤ e.pHi)
    (hdist : ∀ a : Nat, a < pool.len → ¬ suppEq e.beta (pool.beta a)) :
    UnifiedTopMPoolValid P lam0 mode M (poolInsertDistinct M pool e) := by
  rw [unifiedTopMPoolValid_iff_pairwise] at hv ⊢
  rcases hv with ⟨_, hfeas_all, hpw_dist, hpw_sort⟩
  have hne_all : ∀ x ∈ pool.entries, ¬ suppEq e.beta x.beta := by
    intro x hx
    rcases exists_getD_of_mem pool.entries (defaultTopMEntry P.p) hx with ⟨a, ha, rfl⟩
    exact hdist a ha
  refine ⟨List.length_take_le M _, fun x hx => ?_,
    pairwise_take (insertSorted_distinct e pool.entries hpw_dist hne_all) M,
    pairwise_take (insertSorted_sorted e pool.entries hpw_sort) M⟩
  have hmem := List.mem_of_mem_take hx
  rw [insertSorted_mem] at hmem
  rcases hmem with rfl | hold
  · exact ⟨he_feas, he_card, he_obj⟩
  · exact hfeas_all x hold

public theorem unifiedL0_topm_valid_of_update_same_supp {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p}
    (hv : UnifiedTopMPoolValid P lam0 mode M pool)
    (idx : Nat) (hidx : idx < pool.len) (e : TopMEntry P.p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_obj : unifiedL0Obj P lam0 e.beta ≤ e.pHi)
    (hsame : suppEq e.beta (pool.beta idx)) :
    UnifiedTopMPoolValid P lam0 mode M (poolUpdateSameSupp pool idx e) := by
  rw [unifiedTopMPoolValid_iff_pairwise] at hv ⊢
  rcases hv with ⟨hlen, hfeas_all, hpw_dist, hpw_sort⟩
  have hlen_upd : (poolUpdateSameSupp pool idx e).len = pool.len := by
    unfold poolUpdateSameSupp TopMPool.len
    rw [insertSorted_length, removeAt_length idx pool.entries hidx]
  refine ⟨hlen_upd ▸ hlen, fun x hx => ?_,
    insertSorted_distinct e _ (removeAt_pairwise idx hpw_dist)
      (removeAt_not_suppEq pool.entries hpw_dist hidx hsame),
    insertSorted_sorted e _ (removeAt_pairwise idx hpw_sort)⟩
  unfold poolUpdateSameSupp at hx
  rw [insertSorted_mem] at hx
  rcases hx with rfl | hrem
  · exact ⟨he_feas, he_card, he_obj⟩
  · exact hfeas_all x (removeAt_mem_subset hrem)

public theorem unifiedL0_topm_insert_distinct {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    {stack : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol stack)
    (e : TopMEntry P.p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_obj : unifiedL0Obj P lam0 e.beta ≤ e.pHi)
    (hdist : ∀ a : Nat, a < pool.len → ¬ suppEq e.beta (pool.beta a))
    (hfit : pool.len < M ∨ (pool.len = M ∧ 0 < M ∧ e.pHi ≤ pool.pHi (M - 1))) :
    UnifiedL0TopMPoolInv P lam0 mode M (poolInsertDistinct M pool e) tol stack := by
  have hv_new := unifiedL0_topm_valid_of_insert_distinct hinv.1 e he_feas he_card he_obj hdist
  refine ⟨hv_new, fun β hβ hmode => ?_⟩
  rcases hfit with hlt | ⟨hfull, hMpos, hle_last⟩
  · have htake_eq : (insertSorted e pool.entries).take M = insertSorted e pool.entries := by
      apply List.take_of_length_le
      rw [insertSorted_length]; exact hlt
    rcases hinv.2 β hβ hmode with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨hfull', _, _⟩
    · have hmem :
          pool.entries.getD a (defaultTopMEntry P.p) ∈ (poolInsertDistinct M pool e).entries := by
        unfold poolInsertDistinct; rw [htake_eq, insertSorted_mem]
        exact Or.inr (getD_mem_of_lt pool.entries _ ha)
      rcases exists_getD_of_mem (poolInsertDistinct M pool e).entries (defaultTopMEntry P.p) hmem
        with ⟨a', ha', heq⟩
      refine Or.inl ⟨a', ha', ?_, ?_⟩
      · unfold TopMPool.beta; rw [heq]; exact hsupp
      · unfold TopMPool.pHi; rw [heq]; exact hgap
    · exact Or.inr (Or.inl hopen)
    · exact absurd hfull' (Nat.ne_of_lt hlt)
  · have hM_eq : pool.entries.length = M := hfull
    have hpos_len : 0 < pool.entries.length := hM_eq.symm ▸ hMpos
    have hle_last' : e.pHi ≤ (pool.entries.getD (pool.entries.length - 1)
        (defaultTopMEntry P.p)).pHi := by rw [hM_eq]; exact hle_last
    have hexact : (insertSorted e pool.entries).take M =
        insertSorted e (pool.entries.take (M - 1)) := by
      rw [← hM_eq]; exact insertSorted_take_exact e pool.entries hpos_len hle_last'
    have hnew_len : (poolInsertDistinct M pool e).len = M := by
      unfold poolInsertDistinct TopMPool.len
      rw [hexact, insertSorted_length, List.length_take, hM_eq,
        Nat.min_eq_left (Nat.sub_le M 1), m_nat_sub_add_one hMpos]
    have hM1lt : M - 1 < M := m_nat_pred_lt hMpos
    have hnew_last_le : (poolInsertDistinct M pool e).pHi (M - 1) ≤ pool.pHi (M - 1) := by
      let lastE := (poolInsertDistinct M pool e).entries.getD (M - 1) (defaultTopMEntry P.p)
      have hmem : lastE ∈ insertSorted e (pool.entries.take (M - 1)) := by
        have hm := getD_mem_of_lt (poolInsertDistinct M pool e).entries (defaultTopMEntry P.p)
          (i := M - 1) (by
            change M - 1 < (poolInsertDistinct M pool e).len; rw [hnew_len]; exact hM1lt)
        change lastE ∈ (insertSorted e pool.entries).take M at hm
        rwa [hexact] at hm
      rw [insertSorted_mem] at hmem
      change lastE.pHi ≤ pool.pHi (M - 1)
      rcases hmem with heq | htake
      · rw [heq]; exact hle_last
      · rcases exists_getD_of_mem (pool.entries.take (M - 1)) (defaultTopMEntry P.p) htake
          with ⟨k, hk, hkeq⟩
        rw [List.length_take, hM_eq, Nat.min_eq_left (Nat.sub_le M 1)] at hk
        rw [getD_take_of_lt pool.entries (defaultTopMEntry P.p) hk] at hkeq
        rw [← hkeq]
        exact hinv.1.2.2.2 k (M - 1) (Nat.le_of_lt hk) (hfull.symm ▸ hM1lt)
    rcases hinv.2 β hβ hmode with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨_, _, hcut⟩
    · by_cases hlast : a = M - 1
      · subst hlast
        exact Or.inr (Or.inr ⟨hnew_len, hMpos, m_r_tr (m_r_sub hnew_last_le Rat.le_refl) hgap⟩)
      · have halt : a < M - 1 := m_nat_lt_pred_of_lt_ne (hfull ▸ ha) hlast
        have hmem_take :
            pool.entries.getD a (defaultTopMEntry P.p) ∈ pool.entries.take (M - 1) := by
          rw [← getD_take_of_lt pool.entries (defaultTopMEntry P.p) halt]
          apply getD_mem_of_lt
          rw [List.length_take, hM_eq, Nat.min_eq_left (Nat.sub_le M 1)]; exact halt
        have hmem : pool.entries.getD a (defaultTopMEntry P.p) ∈
            (poolInsertDistinct M pool e).entries := by
          unfold poolInsertDistinct; rw [hexact, insertSorted_mem]; exact Or.inr hmem_take
        rcases exists_getD_of_mem (poolInsertDistinct M pool e).entries (defaultTopMEntry P.p) hmem
          with ⟨a', ha', heq⟩
        refine Or.inl ⟨a', ha', ?_, ?_⟩
        · unfold TopMPool.beta; rw [heq]; exact hsupp
        · unfold TopMPool.pHi; rw [heq]; exact hgap
    · exact Or.inr (Or.inl hopen)
    · exact Or.inr (Or.inr ⟨hnew_len, hMpos, m_r_tr (m_r_sub hnew_last_le Rat.le_refl) hcut⟩)

public theorem unifiedL0_topm_update_same_supp {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    {stack : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol stack)
    (idx : Nat) (hidx : idx < pool.len) (e : TopMEntry P.p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_obj : unifiedL0Obj P lam0 e.beta ≤ e.pHi)
    (hsame : suppEq e.beta (pool.beta idx))
    (hle : e.pHi ≤ pool.pHi idx) :
    UnifiedL0TopMPoolInv P lam0 mode M (poolUpdateSameSupp pool idx e) tol stack := by
  have hv_new :=
    unifiedL0_topm_valid_of_update_same_supp hinv.1 idx hidx e he_feas he_card he_obj hsame
  have hlen_upd : (poolUpdateSameSupp pool idx e).len = pool.len := by
    unfold poolUpdateSameSupp TopMPool.len
    rw [insertSorted_length, removeAt_length idx pool.entries hidx]
  refine ⟨hv_new, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨hfull, hMpos, hcut⟩
  · by_cases haeq : a = idx
    · subst haeq
      have he_mem : e ∈ (poolUpdateSameSupp pool a e).entries := by
        unfold poolUpdateSameSupp; rw [insertSorted_mem]; exact Or.inl rfl
      rcases exists_getD_of_mem (poolUpdateSameSupp pool a e).entries (defaultTopMEntry P.p) he_mem
        with ⟨a', ha', hget⟩
      refine Or.inl ⟨a', ha', ?_, ?_⟩
      · unfold TopMPool.beta; rw [hget]; exact suppEq_trans hsupp (suppEq_symm hsame)
      · unfold TopMPool.pHi; rw [hget]; exact m_r_tr (m_r_sub hle Rat.le_refl) hgap
    · have hmem : pool.entries.getD a (defaultTopMEntry P.p) ∈
          (poolUpdateSameSupp pool idx e).entries := by
        unfold poolUpdateSameSupp; rw [insertSorted_mem]
        exact Or.inr (removeAt_mem_of_ne pool.entries _ ha haeq)
      rcases exists_getD_of_mem (poolUpdateSameSupp pool idx e).entries (defaultTopMEntry P.p) hmem
        with ⟨a', ha', hget⟩
      refine Or.inl ⟨a', ha', ?_, ?_⟩
      · unfold TopMPool.beta; rw [hget]; exact hsupp
      · unfold TopMPool.pHi; rw [hget]; exact hgap
  · exact Or.inr (Or.inl hopen)
  · have hM1lt : M - 1 < M := m_nat_pred_lt hMpos
    have hlast_le : (poolUpdateSameSupp pool idx e).pHi (M - 1) ≤ pool.pHi (M - 1) := by
      let lastE := (poolUpdateSameSupp pool idx e).entries.getD (M - 1) (defaultTopMEntry P.p)
      have hmem : lastE ∈ insertSorted e (removeAt idx pool.entries) :=
        getD_mem_of_lt (poolUpdateSameSupp pool idx e).entries (defaultTopMEntry P.p)
          (i := M - 1) (by
            change M - 1 < (poolUpdateSameSupp pool idx e).len
            rw [hlen_upd, hfull]; exact hM1lt)
      rw [insertSorted_mem] at hmem
      change lastE.pHi ≤ pool.pHi (M - 1)
      have hlenM : pool.entries.length = M := hfull
      rcases hmem with heq | hrem
      · rw [heq]
        have hidx_le := hinv.1.2.2.2 idx (M - 1)
          (m_nat_le_pred_of_lt (hfull ▸ hidx)) (hfull.symm ▸ hM1lt)
        exact m_r_tr hle hidx_le
      · rcases exists_getD_of_mem pool.entries (defaultTopMEntry P.p) (removeAt_mem_subset hrem)
          with ⟨k, hk, hkeq⟩
        rw [← hkeq]
        exact hinv.1.2.2.2 k (M - 1) (m_nat_le_pred_of_lt (hlenM ▸ hk)) (hfull.symm ▸ hM1lt)
    exact Or.inr (Or.inr ⟨hlen_upd.trans hfull, hMpos,
      m_r_tr (m_r_sub hlast_le Rat.le_refl) hcut⟩)

public theorem unifiedL0_topm_prune {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol μ D_lo : Rat}
    {θ : RVec P.n} {C : Fin P.p → Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol (ν :: rest))
    (hMpos : 0 < M) (hfull : pool.len = M)
    (hcert : L0CardNodeDualCert P lam0 ν mode.cap θ μ D_lo C)
    (hprune : pool.pHi (M - 1) - D_lo ≤ tol) :
    UnifiedL0TopMPoolInv P lam0 mode M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hw := unifiedL0_card_weak_duality hcert hβ hcons (cardFeas_le_cap hmode)
      exact Or.inr (Or.inr ⟨hfull, hMpos, m_r_tr (m_r_sub Rat.le_refl hw) hprune⟩)
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

public theorem unifiedL0_topm_screen_partial {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol μ D_lo G : Rat}
    {θ : RVec P.n} {C : Fin P.p → Rat}
    {ν ν' : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol (ν :: rest))
    (hMpos : 0 < M) (hfull : pool.len = M) (htol : 0 ≤ tol)
    (hcert : L0CardNodeDualCert P lam0 ν mode.cap θ μ D_lo C)
    (hG : pool.pHi (M - 1) - D_lo ≤ G)
    (hstep : ∀ j : Fin P.p, ν' j = ν j ∨
      (ν j = .undec ∧ ν' j = .fixed0 ∧ C j + G < lam0 j + μ) ∨
      (ν j = .undec ∧ ν' j = .fixed1 ∧ lam0 j + μ + G < C j)) :
    UnifiedL0TopMPoolInv P lam0 mode M pool tol (ν' :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1)
      · refine Or.inr (Or.inl ⟨ν', by simp, fun j => ?_⟩)
        rcases hstep j with heq | ⟨hu, hf0, hscr⟩ | ⟨hu, hf1, hscr⟩
        · rw [heq]; exact hcons j
        · rw [hf0]
          exact ⟨fun _ => unifiedL0_card_screen_fix0_sound hcert hβ hcons
            (cardFeas_le_cap hmode) hU hG j hu hscr, fun hf => (by cases hf)⟩
        · rw [hf1]
          exact ⟨fun hf => (by cases hf),
            fun _ => unifiedL0_card_screen_fix1_sound hcert hβ hcons
              (cardFeas_le_cap hmode) hU hG j hu hscr⟩
      · have hle : pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ 0 :=
          m_r_sub_le_of_le_add (by rw [Rat.add_zero]; exact Rat.le_of_lt (Rat.not_le.mp hU))
        exact Or.inr (Or.inr ⟨hfull, hMpos, m_r_tr hle htol⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

public theorem unifiedL0_topm_branch {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol (ν :: rest)) (j : Fin P.p) :
    UnifiedL0TopMPoolInv P lam0 mode M pool tol
      (setAssign ν j .fixed0 :: setAssign ν j .fixed1 :: rest) ∧
    UnifiedL0TopMPoolInv P lam0 mode M pool tol
      (setAssign ν j .fixed1 :: setAssign ν j .fixed0 :: rest) := by
  have mk : ∀ (s1 s2 : NodeState),
      (∀ β : RVec P.p, Consistent ν β → Consistent (setAssign ν j s1) β ∨
        Consistent (setAssign ν j s2) β) →
      UnifiedL0TopMPoolInv P lam0 mode M pool tol
        (setAssign ν j s1 :: setAssign ν j s2 :: rest) := by
    intro s1 s2 hsp
    refine ⟨hinv.1, fun β hβ hmode => ?_⟩
    rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
    · exact Or.inl hpool
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hrest
      · rcases hsp β hcons with h1 | h2
        · exact Or.inr (Or.inl ⟨setAssign b j s1, by simp, h1⟩)
        · exact Or.inr (Or.inl ⟨setAssign b j s2, by simp, h2⟩)
      · exact Or.inr (Or.inl ⟨b, by simp [hrest], hcons⟩)
    · exact Or.inr (Or.inr hcut)
  refine ⟨mk .fixed0 .fixed1 fun β hc => ?_, mk .fixed1 .fixed0 fun β hc => ?_⟩
  · by_cases h0 : β j = 0
    · exact Or.inl (consistent_setAssign_fixed0 hc h0)
    · exact Or.inr (consistent_setAssign_fixed1 hc h0)
  · by_cases h0 : β j = 0
    · exact Or.inr (consistent_setAssign_fixed0 hc h0)
    · exact Or.inl (consistent_setAssign_fixed1 hc h0)

public theorem unifiedL0_topm_infeasible_gt {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol (ν :: rest))
    (hgt : mode.cap < nodeFixed1Count ν) :
    UnifiedL0TopMPoolInv P lam0 mode M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact False.elim (l0_card_infeasible_gt hgt β hcons (cardFeas_le_cap hmode))
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

public theorem unifiedL0_topm_exact_infeasible_lt {P : UnifiedProb} {lam0 : RVec P.p}
    {q M : Nat} {pool : TopMPool P.p} {tol : Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 (.exact q) M pool tol (ν :: rest))
    (hlt : nodeFixed1Count ν + nodeUndecCount ν < q) :
    UnifiedL0TopMPoolInv P lam0 (.exact q) M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact False.elim (l0_card_exact_infeasible_lt hlt β hcons hmode)
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

public theorem unifiedL0_topm_infeasible_zero_box {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol (ν :: rest))
    (j : Fin P.p) (hf1 : ν j = .fixed1) (hlo : P.lo j = some 0) (hhi : P.hi j = some 0) :
    UnifiedL0TopMPoolInv P lam0 mode M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hnz := (hcons j).2 hf1
      have ⟨h1, h2⟩ := hβ j
      rw [hlo] at h1; rw [hhi] at h2
      unfold loSat at h1; unfold hiSat at h2
      exact False.elim (hnz (Rat.le_antisymm h2 h1))
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

public theorem unifiedL0_topm_collapse {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol (ν :: rest))
    (heq : nodeFixed1Count ν = mode.cap) :
    UnifiedL0TopMPoolInv P lam0 mode M pool tol (collapseUndecTo0 ν :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact Or.inr (Or.inl ⟨collapseUndecTo0 b, by simp,
        (l0_card_collapse_eq heq hcons (cardFeas_le_cap hmode)).2⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

public theorem unifiedL0_topm_exact_collapse_to1 {P : UnifiedProb} {lam0 : RVec P.p}
    {q M : Nat} {pool : TopMPool P.p} {tol : Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 (.exact q) M pool tol (ν :: rest))
    (heq : nodeFixed1Count ν + nodeUndecCount ν = q) :
    UnifiedL0TopMPoolInv P lam0 (.exact q) M pool tol (collapseUndecTo1 ν :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact Or.inr (Or.inl ⟨collapseUndecTo1 b, by simp,
        (l0_card_exact_collapse_to1 heq hcons hmode).2⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

public theorem unifiedL0_topm_close_leaf {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol μ D_lo : Rat}
    {θ : RVec P.n} {C : Fin P.p → Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol (ν :: rest))
    (hleaf : ∀ j : Fin P.p, ν j ≠ .undec)
    (a : Nat) (ha : a < pool.len) (hcons_a : Consistent ν (pool.beta a))
    (hcert : L0CardNodeDualCert P lam0 ν mode.cap θ μ D_lo C)
    (hgap : pool.pHi a - D_lo ≤ tol) :
    UnifiedL0TopMPoolInv P lam0 mode M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hsupp := consistent_leaf_suppEq hleaf hcons hcons_a
      have hw := unifiedL0_card_weak_duality hcert hβ hcons (cardFeas_le_cap hmode)
      exact Or.inl ⟨a, ha, hsupp, m_r_tr (m_r_sub Rat.le_refl hw) hgap⟩
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-! ## 3. Global Top-`M` Rashomon Optimality, Completeness, `M = 1` & Path Monotonicity -/

private theorem fin_pigeonhole_lt {M k : Nat} (hlt : k < M) (g : Fin M → Fin k) :
    ∃ i j : Fin M, i ≠ j ∧ g i = g j := by
  induction k generalizing M with
  | zero => exact Fin.elim0 (g ⟨0, hlt⟩)
  | succ k ih =>
    by_cases hex : ∃ i : Fin M, (g i).val = k
    · rcases hex with ⟨i0, hi0⟩
      by_cases hex2 : ∃ j : Fin M, j ≠ i0 ∧ (g j).val = k
      · rcases hex2 with ⟨j0, hjne, hj0⟩
        exact ⟨i0, j0, fun h => hjne h.symm, Fin.ext (hi0.trans hj0.symm)⟩
      · have hMpos : 0 < M := Nat.lt_trans (Nat.zero_lt_succ k) hlt
        have hM2 : k < M - 1 :=
          Nat.lt_of_succ_lt_succ (m_nat_sub_add_one hMpos ▸ hlt)
        let skip : Fin (M - 1) → Fin M := fun t =>
          if ht : t.val < i0.val then
            ⟨t.val, Nat.lt_trans ht i0.isLt⟩
          else
            ⟨t.val + 1, Nat.lt_of_lt_of_eq (Nat.succ_lt_succ t.isLt) (m_nat_sub_add_one hMpos)⟩
        have hskip_ne : ∀ t : Fin (M - 1), skip t ≠ i0 := by
          intro t heq; dsimp only [skip] at heq
          by_cases ht : t.val < i0.val
          · simp only [ht, ↓reduceDIte] at heq
            exact Nat.ne_of_lt ht (congrArg Fin.val heq)
          · simp only [ht, ↓reduceDIte] at heq
            have hv : t.val + 1 = i0.val := congrArg Fin.val heq
            exact ht (hv ▸ Nat.lt_succ_self t.val)
        have hskip_inj : ∀ t₁ t₂ : Fin (M - 1), skip t₁ = skip t₂ → t₁ = t₂ := by
          intro t₁ t₂ heq; dsimp only [skip] at heq
          by_cases h1 : t₁.val < i0.val <;> by_cases h2 : t₂.val < i0.val <;>
            simp only [h1, h2, ↓reduceDIte] at heq
          · have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext hv
          · have hv := congrArg Fin.val heq; dsimp only at hv
            rw [hv] at h1; exact absurd (Nat.lt_trans (Nat.lt_succ_self t₂.val) h1) h2
          · have hv := congrArg Fin.val heq; dsimp only at hv
            rw [← hv] at h2; exact absurd (Nat.lt_trans (Nat.lt_succ_self t₁.val) h2) h1
          · have hv := congrArg Fin.val heq; dsimp only at hv
            exact Fin.ext (Nat.succ.inj hv)
        let g' : Fin (M - 1) → Fin k := fun t =>
          ⟨(g (skip t)).val,
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g (skip t)).isLt)
              (fun h => hex2 ⟨skip t, hskip_ne t, h⟩)⟩
        rcases ih hM2 g' with ⟨t₁, t₂, htne, hgeq⟩
        have hv := congrArg Fin.val hgeq; dsimp only [g'] at hv
        exact ⟨skip t₁, skip t₂, fun h => htne (hskip_inj t₁ t₂ h), Fin.ext hv⟩
    · let g' : Fin M → Fin k := fun i =>
        ⟨(g i).val,
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g i).isLt) (fun h => hex ⟨i, h⟩)⟩
      rcases ih (Nat.lt_of_succ_lt hlt) g' with ⟨i, j, hij, hgeq⟩
      have hv := congrArg Fin.val hgeq; dsimp only [g'] at hv
      exact ⟨i, j, hij, Fin.ext hv⟩

/-- **Global Top-`M` Rashomon Optimality + Completeness on `UnifiedProb` (`<= std3`):**
Direct `UnifiedProb` counterpart of `l0_topm_stack_empty_rashomon_opt`. -/
public theorem unifiedL0_topm_stack_empty_rashomon_opt {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool tol []) :
    UnifiedTopMPoolValid P lam0 mode M pool ∧
    (∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta (M - 1)) - unifiedL0Obj P lam0 β ≤ tol) ∧
    (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
      suppEq β (pool.beta a) →
      pool.pHi a - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ tol) ∧
    (∀ f : Fin M → RVec P.p,
      (∀ i : Fin M, P.BoxFeas (f i) ∧ CardFeas mode (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) →
      pool.len = M) := by
  refine ⟨hinv.1, ?_, ?_, ?_⟩
  · intro β hβ hmode hnot
    rcases hinv.2 β hβ hmode with ⟨a, ha, hs, _⟩ | ⟨_, hmem, _⟩ | ⟨hfull, hMpos, hcut⟩
    · exact False.elim (hnot a ha hs)
    · simp at hmem
    · have hobj := (hinv.1.2.1 (M - 1) (hfull.symm ▸ m_nat_pred_lt hMpos)).2.2
      exact ⟨hfull, hMpos, hcut, m_r_tr (m_r_sub hobj Rat.le_refl) hcut⟩
  · intro a ha β hβ hmode hsupp
    have hobj_a := (hinv.1.2.1 a ha).2.2
    rcases hinv.2 β hβ hmode with ⟨b, hb, hsb, hgap⟩ | ⟨_, hmem, _⟩ | ⟨hfull, hMpos, hcut⟩
    · have hab : a = b := by
        by_cases heq : a = b
        · exact heq
        · exfalso
          exact hinv.1.2.2.1 a b ha hb heq (suppEq_trans (suppEq_symm hsupp) hsb)
      subst hab; exact ⟨hgap, m_r_tr (m_r_sub hobj_a Rat.le_refl) hgap⟩
    · simp at hmem
    · have hsort := hinv.1.2.2.2 a (M - 1)
        (m_nat_le_pred_of_lt (hfull ▸ ha)) (hfull.symm ▸ m_nat_pred_lt hMpos)
      have hgap := m_r_tr (m_r_sub hsort Rat.le_refl) hcut
      exact ⟨hgap, m_r_tr (m_r_sub hobj_a Rat.le_refl) hgap⟩
  · intro f hf hdistinct
    have hle := hinv.1.1
    by_cases heq : pool.len = M
    · exact heq
    · exfalso
      have hlt : pool.len < M := m_nat_lt_of_le_ne hle heq
      have hmap : ∀ i : Fin M, ∃ a : Fin pool.len, suppEq (f i) (pool.beta a.val) := by
        intro i
        rcases hinv.2 (f i) (hf i).1 (hf i).2 with
          ⟨a, ha, hs, _⟩ | ⟨_, hmem, _⟩ | ⟨hfull, _, _⟩
        · exact ⟨⟨a, ha⟩, hs⟩
        · simp at hmem
        · exact absurd hfull heq
      let g : Fin M → Fin pool.len := fun i => Classical.choose (hmap i)
      have hg : ∀ i : Fin M, suppEq (f i) (pool.beta (g i).val) :=
        fun i => Classical.choose_spec (hmap i)
      rcases fin_pigeonhole_lt hlt g with ⟨i, j, hij, hgeq⟩
      have hfi := hg i; have hfj := hg j; rw [hgeq] at hfi
      exact hdistinct i j hij (suppEq_trans hfi (suppEq_symm hfj))

/-- `M = 1` specialization: whenever `UnifiedL0TopMPoolInv P lam0 (.atMost q) 1 pool tol []` holds
and `pool.len = 1`, `pool.beta 0` satisfies `UnifiedL0CardOptAt P lam0 q tol (pool.pHi 0)`. -/
public theorem unifiedL0_topm_m1_atMost_opt {P : UnifiedProb} {lam0 : RVec P.p}
    {q : Nat} {pool : TopMPool P.p} {tol : Rat}
    (hinv : UnifiedL0TopMPoolInv P lam0 (.atMost q) 1 pool tol [])
    (hlen : pool.len = 1) :
    UnifiedL0CardOptAt P lam0 q tol (pool.pHi 0) (pool.beta 0) := by
  have h0 := hinv.1.2.1 0 (hlen.symm ▸ Nat.zero_lt_one)
  refine ⟨h0.1, h0.2.1, h0.2.2, fun γ hγ hγc => ?_⟩
  rcases hinv.2 γ hγ hγc with ⟨a, ha, _, hgap⟩ | ⟨_, hmem, _⟩ | ⟨_, _, hcut⟩
  · have ha1 : a < 1 := hlen ▸ ha
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha1)
    subst ha0; exact ⟨hgap, m_r_tr (m_r_sub h0.2.2 Rat.le_refl) hgap⟩
  · simp at hmem
  · exact ⟨hcut, m_r_tr (m_r_sub h0.2.2 Rat.le_refl) hcut⟩

/-- General `M = 1` specialization (both `.atMost K` & `.exact K`): if `pool.len = 1`, `pool.beta 0`
is globally `tol`-optimal over ALL feasible `γ` (`P.BoxFeas γ ∧ CardFeas mode γ`). -/
public theorem unifiedL0_topm_m1_global_opt {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {pool : TopMPool P.p} {tol : Rat}
    (hinv : UnifiedL0TopMPoolInv P lam0 mode 1 pool tol [])
    (hlen : pool.len = 1) :
    P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
    unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
    ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
      pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ tol ∧
      unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ tol := by
  have h0 := hinv.1.2.1 0 (hlen.symm ▸ Nat.zero_lt_one)
  refine ⟨h0.1, h0.2.1, h0.2.2, fun γ hγ hγc => ?_⟩
  rcases hinv.2 γ hγ hγc with ⟨a, ha, _, hgap⟩ | ⟨_, hmem, _⟩ | ⟨_, _, hcut⟩
  · have ha1 : a < 1 := hlen ▸ ha
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha1)
    subst ha0; exact ⟨hgap, m_r_tr (m_r_sub h0.2.2 Rat.le_refl) hgap⟩
  · simp at hmem
  · exact ⟨hcut, m_r_tr (m_r_sub h0.2.2 Rat.le_refl) hcut⟩

/-- Pairwise `tol`-monotonicity of any certified cardinality path on `UnifiedProb`. -/
public theorem unifiedL0_card_path_monotone {P : UnifiedProb} {lam0 : RVec P.p} {Q : Nat}
    {tol : Rat} {pHi : Nat → Rat} {path : Nat → RVec P.p}
    (hcert : UnifiedL0CardPathCertified P lam0 Q tol pHi path)
    {q₁ q₂ : Nat} (hq1 : 1 ≤ q₁) (hq12 : q₁ ≤ q₂) (hq2 : q₂ ≤ Q) :
    unifiedL0Obj P lam0 (path q₂) ≤ unifiedL0Obj P lam0 (path q₁) + tol := by
  have h1 := hcert q₁ hq1 (Nat.le_trans hq12 hq2)
  have h2 := hcert q₂ (Nat.le_trans hq1 hq12) hq2
  have hopt := (h2.2.2.2 (path q₁) h1.1 (Nat.le_trans h1.2.1 hq12)).2
  exact m_r_le_of_sub_le hopt

/-! ## 4. `decodePool` Indexing & `bwenL0CardWorkBytes` Sizing Helpers -/

public theorem decodePool_len (p : Nat) (pHiWs betaWs : List (BitVec 64)) (len : Nat) :
    (decodePool p pHiWs betaWs len).len = len := by
  unfold decodePool TopMPool.len; simp

public theorem decodePool_getD {p : Nat} {pHiWs betaWs : List (BitVec 64)} {len a : Nat}
    (ha : a < len) :
    (decodePool p pHiWs betaWs len).entries.getD a (defaultTopMEntry p) =
      decodePoolEntry p pHiWs betaWs a := by
  unfold decodePool
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]
  rfl

public theorem decodePool_pHi {p : Nat} {pHiWs betaWs : List (BitVec 64)} {len a : Nat}
    (ha : a < len) :
    (decodePool p pHiWs betaWs len).pHi a = f64ValRat (pHiWs.getD a 0#64) := by
  unfold TopMPool.pHi; rw [decodePool_getD ha]; rfl

public theorem decodePool_beta {p : Nat} {pHiWs betaWs : List (BitVec 64)} {len a : Nat}
    (ha : a < len) :
    (decodePool p pHiWs betaWs len).beta a =
      fun j => f64ValRat (betaWs.getD (a * p + j.val) 0#64) := by
  unfold TopMPool.beta; rw [decodePool_getD ha]; rfl

public theorem decodePool_zero (p : Nat) (pHiWs betaWs : List (BitVec 64)) :
    decodePool p pHiWs betaWs 0 = TopMPool.empty := rfl

public theorem topMPool_ext {p : Nat} {p1 p2 : TopMPool p}
    (hlen : p1.len = p2.len)
    (helem : ∀ a : Nat, a < p1.len →
      p1.entries.getD a (defaultTopMEntry p) = p2.entries.getD a (defaultTopMEntry p)) :
    p1 = p2 := by
  cases p1 with | mk l1 =>
  cases p2 with | mk l2 =>
  congr 1
  unfold TopMPool.len at hlen helem
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h := helem i hi1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2, Option.getD_some] at h
  exact h

public theorem topMEntry_ext {p : Nat} {e1 e2 : TopMEntry p}
    (hb : ∀ j : Fin p, e1.beta j = e2.beta j) (hp : e1.pHi = e2.pHi) :
    e1 = e2 := by
  cases e1; cases e2; congr 1
  exact funext hb

/-- Helper characterizing `insertSorted` by index on a sorted list! -/
public theorem insertSorted_getD_eq {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hs : ∀ a b : Nat, a ≤ b → b < l.length →
      (l.getD a (defaultTopMEntry p)).pHi ≤ (l.getD b (defaultTopMEntry p)).pHi)
    (pos : Nat) (hpos : pos ≤ l.length)
    (hleft : ∀ k : Nat, k < pos → (l.getD k (defaultTopMEntry p)).pHi < e.pHi)
    (hright : ∀ k : Nat, pos ≤ k → k < l.length → e.pHi ≤ (l.getD k (defaultTopMEntry p)).pHi) :
    ∀ a : Nat, a < l.length + 1 →
      (insertSorted e l).getD a (defaultTopMEntry p) =
        if a < pos then l.getD a (defaultTopMEntry p)
        else if a = pos then e
        else l.getD (a - 1) (defaultTopMEntry p) := by
  induction l generalizing pos with
  | nil =>
    intro a ha
    have hp0 : pos = 0 := Nat.eq_zero_of_le_zero hpos
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)
    subst hp0 ha0; rfl
  | cons x xs ih =>
    intro a ha
    unfold insertSorted
    by_cases hle : e.pHi ≤ x.pHi
    · have hp0 : pos = 0 := by
        by_cases hz : pos = 0
        · exact hz
        · exfalso
          exact m_r_not_lt hle (hleft 0 (Nat.pos_of_ne_zero hz))
      subst hp0
      simp only [hle, ↓reduceIte]
      cases a with
      | zero => rfl
      | succ k => simp
    · have hppos : 0 < pos := by
        by_cases hz : pos = 0
        · exfalso
          exact hle (hright 0 (hz ▸ Nat.le_refl 0) (Nat.zero_lt_succ _))
        · exact Nat.pos_of_ne_zero hz
      simp only [hle, ↓reduceIte]
      cases a with
      | zero =>
        simp only [hppos, ↓reduceIte]; rfl
      | succ k =>
        have hxs : ∀ a b, a ≤ b → b < xs.length →
            (xs.getD a (defaultTopMEntry p)).pHi ≤ (xs.getD b (defaultTopMEntry p)).pHi :=
          fun a b hab hb => hs (a + 1) (b + 1) (Nat.add_le_add_right hab 1)
            (by rw [List.length_cons]; exact Nat.succ_lt_succ hb)
        have hl' : ∀ j, j < pos - 1 → (xs.getD j (defaultTopMEntry p)).pHi < e.pHi :=
          fun j hj => hleft (j + 1) (m_nat_sub_add_one hppos ▸ Nat.succ_lt_succ hj)
        have hr' : ∀ j, pos - 1 ≤ j → j < xs.length →
            e.pHi ≤ (xs.getD j (defaultTopMEntry p)).pHi :=
          fun j hj1 hj2 => hright (j + 1)
            (m_nat_sub_add_one hppos ▸ Nat.add_le_add_right hj1 1)
            (by rw [List.length_cons]; exact Nat.succ_lt_succ hj2)
        simp only [List.length_cons] at hpos ha
        have ihk := ih hxs (pos - 1) (Nat.sub_le_of_le_add hpos) hl' hr' k
          (Nat.lt_of_succ_lt_succ ha)
        change (insertSorted e xs).getD k (defaultTopMEntry p) = _
        rw [ihk]
        by_cases h1 : k < pos - 1
        · have h1' : k + 1 < pos := m_nat_sub_add_one hppos ▸ Nat.succ_lt_succ h1
          simp only [h1, h1', ↓reduceIte]; rfl
        · by_cases h2 : k = pos - 1
          · subst h2
            simp [m_nat_sub_add_one hppos]
          · have h1' : ¬(k + 1 < pos) := fun h => h1 (Nat.lt_of_succ_lt_succ
              (m_nat_sub_add_one hppos ▸ h))
            have h2' : ¬(k + 1 = pos) := fun h => h2 (Nat.succ.inj
              (h.trans (m_nat_sub_add_one hppos).symm))
            simp only [h1, h1', h2, h2', ↓reduceIte]
            cases k with
            | zero =>
              have h0lt : 0 < pos - 1 :=
                Nat.pos_of_ne_zero (fun h => h2 h.symm)
              exact absurd h0lt h1
            | succ k' => rfl

/-- Helper characterizing `removeAt` by index! -/
public theorem removeAt_getD_eq {α : Type} (l : List α) (d : α) {idx a : Nat}
    (hidx : idx < l.length) (ha : a < l.length - 1) :
    (removeAt idx l).getD a d = if a < idx then l.getD a d else l.getD (a + 1) d := by
  induction l generalizing idx a with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero => simp [removeAt]
    | succ k =>
      cases a with
      | zero => simp [removeAt]
      | succ a' =>
        simp only [List.length_cons] at hidx ha
        have hxsPos : 0 < xs.length :=
          Nat.lt_of_le_of_lt (Nat.zero_le k) (Nat.lt_of_succ_lt_succ hidx)
        have ha' : a' < xs.length - 1 :=
          Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq ha (m_nat_sub_add_one hxsPos).symm)
        change (removeAt k xs).getD a' d = _
        rw [ih (Nat.lt_of_succ_lt_succ hidx) ha']
        by_cases h : a' < k
        · have h' : a' + 1 < k + 1 := Nat.succ_lt_succ h
          simp only [h, h', ↓reduceIte]; rfl
        · have h' : ¬(a' + 1 < k + 1) := fun hlt => h (Nat.lt_of_succ_lt_succ hlt)
          simp only [h, h', ↓reduceIte]; rfl

/-- Helper characterizing `poolInsertDistinct` by index! -/
public theorem poolInsertDistinct_eq_of_shift {p M : Nat} (pool0 : TopMPool p)
    (e : TopMEntry p) (pool' : TopMPool p) (pos : Nat)
    (hM : 1 ≤ M) (hlen0 : pool0.len ≤ M)
    (hsort : ∀ a b : Nat, a ≤ b → b < pool0.len → pool0.pHi a ≤ pool0.pHi b)
    (hfit : pool0.len < M ∨ (pool0.len = M ∧ e.pHi ≤ pool0.pHi (M - 1)))
    (hnewLen : pool'.len = if pool0.len < M then pool0.len + 1 else M)
    (hpos : pos < pool'.len)
    (hleft : ∀ k : Nat, k < pos → pool0.pHi k < e.pHi)
    (hright : ∀ k : Nat, pos ≤ k → k < pool'.len - 1 → e.pHi ≤ pool0.pHi k)
    (hget : ∀ a : Nat, a < pool'.len →
      pool'.entries.getD a (defaultTopMEntry p) =
        if a < pos then pool0.entries.getD a (defaultTopMEntry p)
        else if a = pos then e
        else pool0.entries.getD (a - 1) (defaultTopMEntry p)) :
    pool' = poolInsertDistinct M pool0 e := by
  let _ := hM; let _ := hlen0
  have hRHS_len : (poolInsertDistinct M pool0 e).len = pool'.len := by
    unfold poolInsertDistinct TopMPool.len at *
    rw [List.length_take, insertSorted_length, hnewLen]
    by_cases hlt : pool0.entries.length < M
    · simp only [hlt, ↓reduceIte]; exact Nat.min_eq_right hlt
    · simp only [hlt, ↓reduceIte]
      exact Nat.min_eq_left (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_succ _))
  apply topMPool_ext hRHS_len.symm
  intro a ha
  rw [hget a ha]
  unfold poolInsertDistinct
  unfold TopMPool.len at *
  have haM : a < M := by
    rw [hnewLen] at ha
    by_cases hlt : pool0.entries.length < M
    · simp only [hlt, ↓reduceIte] at ha; exact Nat.lt_of_lt_of_le ha hlt
    · simp only [hlt, ↓reduceIte] at ha; exact ha
  rw [getD_take_of_lt _ _ haM]
  have hright_all : ∀ k : Nat, pos ≤ k → k < pool0.entries.length → e.pHi ≤ pool0.pHi k := by
    intro k hk1 hk2
    rcases hfit with hlt | ⟨hfull, hleM⟩
    · exact hright k hk1 (by
        rw [hnewLen]; simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]; exact hk2)
    · by_cases hlast : k = M - 1
      · subst hlast; exact hleM
      · have hltM : k < M - 1 := m_nat_lt_pred_of_lt_ne (hfull ▸ hk2) hlast
        exact hright k hk1 (by
          rw [hnewLen, hfull]; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hltM)
  have hposLe : pos ≤ pool0.entries.length := by
    rw [hnewLen] at hpos
    by_cases hlt : pool0.entries.length < M
    · simp only [hlt, ↓reduceIte] at hpos; exact Nat.le_of_lt_succ hpos
    · simp only [hlt, ↓reduceIte] at hpos
      exact Nat.le_trans (Nat.le_of_lt hpos) (Nat.le_of_not_lt hlt)
  have ha1 : a < pool0.entries.length + 1 := by
    rw [hnewLen] at ha
    by_cases hlt : pool0.entries.length < M
    · simp only [hlt, ↓reduceIte] at ha; exact ha
    · simp only [hlt, ↓reduceIte] at ha
      exact Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_succ _))
  have hins := insertSorted_getD_eq e pool0.entries hsort pos hposLe hleft hright_all a ha1
  exact hins.symm

/-- Helper characterizing `poolUpdateSameSupp` by index! -/
public theorem poolUpdateSameSupp_eq_of_shift {p : Nat} (pool0 : TopMPool p)
    (idx pos : Nat) (e : TopMEntry p) (pool' : TopMPool p)
    (hidx : idx < pool0.len)
    (hsort : ∀ a b : Nat, a ≤ b → b < pool0.len → pool0.pHi a ≤ pool0.pHi b)
    (hleIdx : e.pHi ≤ pool0.pHi idx)
    (hnewLen : pool'.len = pool0.len)
    (hpos : pos ≤ idx)
    (hleft : ∀ k : Nat, k < pos → pool0.pHi k < e.pHi)
    (hright : ∀ k : Nat, pos ≤ k → k < idx → e.pHi ≤ pool0.pHi k)
    (hget : ∀ a : Nat, a < pool'.len →
      pool'.entries.getD a (defaultTopMEntry p) =
        if a < pos then pool0.entries.getD a (defaultTopMEntry p)
        else if a = pos then e
        else if a ≤ idx then pool0.entries.getD (a - 1) (defaultTopMEntry p)
        else pool0.entries.getD a (defaultTopMEntry p)) :
    pool' = poolUpdateSameSupp pool0 idx e := by
  have hlenPos : 0 < pool0.entries.length := Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx
  have hremLen : (removeAt idx pool0.entries).length = pool0.entries.length - 1 :=
    Nat.eq_sub_of_add_eq (removeAt_length idx pool0.entries hidx)
  have hRHS_len : (poolUpdateSameSupp pool0 idx e).len = pool'.len := by
    unfold poolUpdateSameSupp TopMPool.len at *
    rw [insertSorted_length, removeAt_length idx pool0.entries hidx, hnewLen]
  apply topMPool_ext hRHS_len.symm
  intro a ha
  rw [hget a ha]
  unfold poolUpdateSameSupp
  unfold TopMPool.len at *
  have ha0 : a < pool0.entries.length := hnewLen ▸ ha
  have hremSort : ∀ a b : Nat, a ≤ b → b < (removeAt idx pool0.entries).length →
      ((removeAt idx pool0.entries).getD a (defaultTopMEntry p)).pHi ≤
        ((removeAt idx pool0.entries).getD b (defaultTopMEntry p)).pHi := by
    intro u v huv hv
    have hv' : v < pool0.entries.length - 1 := hremLen ▸ hv
    have hu' : u < pool0.entries.length - 1 := Nat.lt_of_le_of_lt huv hv'
    have hv1 : v + 1 < pool0.entries.length := m_nat_sub_add_one hlenPos ▸ Nat.succ_lt_succ hv'
    rw [removeAt_getD_eq _ _ hidx hu', removeAt_getD_eq _ _ hidx hv']
    by_cases hu : u < idx <;> by_cases hv_lt : v < idx <;> simp only [hu, hv_lt, ↓reduceIte]
    · exact hsort u v huv (Nat.lt_trans hv_lt hidx)
    · exact hsort u (v + 1) (Nat.le_trans huv (Nat.le_succ v)) hv1
    · exact absurd (Nat.lt_of_le_of_lt huv hv_lt) hu
    · exact hsort (u + 1) (v + 1) (Nat.add_le_add_right huv 1) hv1
  have hl' : ∀ k, k < pos →
      ((removeAt idx pool0.entries).getD k (defaultTopMEntry p)).pHi < e.pHi := by
    intro k hk
    have hki : k < idx := Nat.lt_of_lt_of_le hk hpos
    have hk' : k < pool0.entries.length - 1 := Nat.lt_of_lt_of_le hki (m_nat_le_pred_of_lt hidx)
    rw [removeAt_getD_eq _ _ hidx hk']
    simp only [hki, ↓reduceIte]
    exact hleft k hk
  have hr' : ∀ k, pos ≤ k → k < (removeAt idx pool0.entries).length →
      e.pHi ≤ ((removeAt idx pool0.entries).getD k (defaultTopMEntry p)).pHi := by
    intro k hk1 hk2
    have hk2' : k < pool0.entries.length - 1 := hremLen ▸ hk2
    rw [removeAt_getD_eq _ _ hidx hk2']
    by_cases hki : k < idx
    · simp only [hki, ↓reduceIte]; exact hright k hk1 hki
    · simp only [hki, ↓reduceIte]
      have hge := hsort idx (k + 1)
        (Nat.le_trans (Nat.le_of_not_lt hki) (Nat.le_succ k))
        (m_nat_sub_add_one hlenPos ▸ Nat.succ_lt_succ hk2')
      exact Rat.le_trans hleIdx hge
  have hposLe : pos ≤ (removeAt idx pool0.entries).length := by
    rw [hremLen]; exact Nat.le_trans hpos (m_nat_le_pred_of_lt hidx)
  have ha1 : a < (removeAt idx pool0.entries).length + 1 := by
    rw [removeAt_length idx pool0.entries hidx]; exact ha0
  have hins := insertSorted_getD_eq e (removeAt idx pool0.entries) hremSort pos hposLe hl' hr' a ha1
  rw [hins]
  by_cases h1 : a < pos
  · simp only [h1, ↓reduceIte]
    have hai : a < idx := Nat.lt_of_lt_of_le h1 hpos
    rw [removeAt_getD_eq _ _ hidx (Nat.lt_of_lt_of_le hai (m_nat_le_pred_of_lt hidx))]
    simp only [hai, ↓reduceIte]
  · by_cases h2 : a = pos
    · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      have hapos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le pos)
        (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2))
      have ha1lt : a - 1 < pool0.entries.length - 1 :=
        Nat.lt_of_succ_lt_succ (by
          rw [← Nat.add_one, m_nat_sub_add_one hapos]
          exact Nat.lt_of_lt_of_eq ha0 (m_nat_sub_add_one hlenPos).symm)
      rw [removeAt_getD_eq _ _ hidx ha1lt]
      by_cases h3 : a ≤ idx
      · have h3' : a - 1 < idx :=
          Nat.lt_of_lt_of_le (m_nat_pred_lt hapos) h3
        simp only [h3, h3', ↓reduceIte]
      · have h3' : ¬(a - 1 < idx) := fun h => h3 (m_nat_sub_add_one hapos ▸ h)
        simp only [h3, h3', ↓reduceIte, m_nat_sub_add_one hapos]

/-! ## 5. `bwenL0CardWorkBytes` Sizing Helpers -/

public theorem bwenL0CardWorkBytes_eq_zero_of_bad {n p slots flags : Nat}
    (h : n = 0 ∨ p = 0 ∨ slots = 0 ∨ n > bwenMaxDim ∨ p > l0CardMaxP ∨
      ((flags &&& 8) = 0 ∧ slots > l0CardMaxM) ∨
      ((flags &&& 8) ≠ 0 ∧ slots > p)) :
    bwenL0CardWorkBytes n p slots flags = 0 := by
  unfold bwenL0CardWorkBytes
  rcases h with rfl | rfl | rfl | hn | hp | ⟨hf0, hm⟩ | ⟨hf1, hq⟩
  · simp
  · simp
  · simp
  · have : (decide (n > bwenMaxDim)) = true := decide_eq_true hn; simp [this]
  · have : (decide (p > l0CardMaxP)) = true := decide_eq_true hp; simp [this]
  · split
    · rfl
    · split
      · rfl
      · rename_i hne; simp [hf0, hm] at hne
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i hne; simp [hf1, hq] at hne

public theorem bwenL0CardWorkBytes_eq_of_valid {n p slots flags : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0CardMaxP)
    (hs1 : 1 ≤ slots)
    (hsM : ((flags &&& 8) = 0 ∧ slots ≤ l0CardMaxM) ∨ ((flags &&& 8) ≠ 0 ∧ slots ≤ p)) :
    bwenL0CardWorkBytes n p slots flags =
      let stride := bwenAlign8 p
      bwenOutHdrBytes + slots * 8 + slots * p * 8 + bwenAlign8 104 + bwenAlign8 192 +
      2 * n * 8 + p * 8 + n * 8 + n * 8 + p * 8 + p * 8 + stride + (p + 2) * stride := by
  unfold bwenL0CardWorkBytes
  have h1 : (n == 0 || p == 0 || slots == 0 || n > bwenMaxDim || p > l0CardMaxP) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.ne_of_gt hs1⟩,
      Nat.not_lt.mpr hnM⟩, Nat.not_lt.mpr hpM⟩
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hsM with ⟨hf0, hm⟩ | ⟨hf1, hq⟩
  · have h2 : (((flags &&& 8) == 0) && (slots > l0CardMaxM)) = false := by
      simp only [hf0, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
      exact Nat.not_lt.mpr hm
    have h3 : (((flags &&& 8) != 0) && (slots > p)) = false := by simp [hf0]
    simp [h2, h3]
  · have h2 : (((flags &&& 8) == 0) && (slots > l0CardMaxM)) = false := by simp [hf1]
    have h3 : (((flags &&& 8) != 0) && (slots > p)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact Or.inr (Nat.not_lt.mpr hq)
    simp [h2, h3]

public theorem bwenL0CardWorkBytes_lt {n p slots flags : Nat}
    (hn : n ≤ bwenMaxDim) (hp : p ≤ l0CardMaxP) (hs : slots ≤ l0CardMaxP) :
    bwenL0CardWorkBytes n p slots flags < 2 ^ 32 := by
  unfold bwenL0CardWorkBytes bwenAlign8 bwenOutHdrBytes bwenMaxDim l0CardMaxP at *
  split
  · decide
  · split
    · decide
    · split
      · decide
      · dsimp only
        have hsp : slots * p * 8 ≤ 16384 * 16384 * 8 :=
          Nat.mul_le_mul_right 8 (Nat.mul_le_mul hs hp)
        have hst : (p + 7) / 8 * 8 ≤ 16384 := by
          have h1 : (p + 7) / 8 ≤ 2048 :=
            Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul
              (Nat.lt_of_le_of_lt (Nat.add_le_add_right hp 7) (by decide : 16384 + 7 < 8 * 2049)))
          exact Nat.mul_le_mul_right 8 h1
        have hst2 : (p + 2) * ((p + 7) / 8 * 8) ≤ 16386 * 16384 :=
          Nat.mul_le_mul (Nat.add_le_add_right hp 2) hst
        have h1 : 64 + slots * 8 + slots * p * 8 + 104 ≤
            64 + 16384 * 8 + 16384 * 16384 * 8 + 104 :=
          m_nat_add_le_add4 (Nat.le_refl _) (Nat.mul_le_mul_right 8 hs) hsp (Nat.le_refl _)
        have h2 : 192 + 2 * n * 8 + p * 8 + n * 8 ≤
            192 + 2 * 1048576 * 8 + 16384 * 8 + 1048576 * 8 :=
          m_nat_add_le_add4 (Nat.le_refl _)
            (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hn))
            (Nat.mul_le_mul_right 8 hp) (Nat.mul_le_mul_right 8 hn)
        have h3 : n * 8 + p * 8 + p * 8 + ((p + 7) / 8 * 8) ≤
            1048576 * 8 + 16384 * 8 + 16384 * 8 + 16384 :=
          m_nat_add_le_add4 (Nat.mul_le_mul_right 8 hn)
            (Nat.mul_le_mul_right 8 hp) (Nat.mul_le_mul_right 8 hp) hst
        have htot :
            64 + slots * 8 + slots * p * 8 + (104 + 7) / 8 * 8 + (192 + 7) / 8 * 8 +
              2 * n * 8 + p * 8 + n * 8 + n * 8 + p * 8 + p * 8 +
              (p + 7) / 8 * 8 + (p + 2) * ((p + 7) / 8 * 8) ≤
            (64 + 16384 * 8 + 16384 * 16384 * 8 + 104) +
              (192 + 2 * 1048576 * 8 + 16384 * 8 + 1048576 * 8) +
              (1048576 * 8 + 16384 * 8 + 16384 * 8 + 16384) + 16386 * 16384 := by
          simp only [show (104 + 7) / 8 * 8 = 104 by decide, show (192 + 7) / 8 * 8 = 192 by decide]
          have ha := m_nat_add_le_add4 h1 h2 h3 hst2
          simpa only [Nat.add_assoc] using ha
        exact Nat.lt_of_le_of_lt htot (by decide)

public theorem bwenL0CardWorkBytes_mod8 (n p slots flags : Nat) :
    bwenL0CardWorkBytes n p slots flags % 8 = 0 := by
  unfold bwenL0CardWorkBytes bwenOutHdrBytes bwenAlign8
  split
  · decide
  · split
    · decide
    · split
      · decide
      · dsimp only
        have hm := fun k : Nat => Nat.mul_mod_left k 8
        have hm1 : ((p + 2) * ((p + 7) / 8 * 8)) % 8 = 0 := by
          rw [← Nat.mul_assoc]; exact hm _
        exact m_nat_add_mod8 (m_nat_add_mod8 (m_nat_add_mod8 (m_nat_add_mod8
          (m_nat_add_mod8 (m_nat_add_mod8 (m_nat_add_mod8 (m_nat_add_mod8
          (m_nat_add_mod8 (m_nat_add_mod8 (m_nat_add_mod8 (m_nat_add_mod8
            (by decide) (hm _)) (hm _)) (hm _)) (hm _)) (hm _)) (hm _)) (hm _))
            (hm _)) (hm _)) (hm _)) (hm _)) hm1

#assert_std3 unifiedL0_card_weak_duality
#assert_std3 unifiedL0_card_screen_fix0_sound
#assert_std3 unifiedL0_card_screen_fix1_sound
#assert_std3 unifiedL0_topm_insert_distinct
#assert_std3 unifiedL0_topm_update_same_supp
#assert_std3 unifiedL0_topm_prune
#assert_std3 unifiedL0_topm_screen_partial
#assert_std3 unifiedL0_topm_branch
#assert_std3 unifiedL0_topm_close_leaf
#assert_std3 unifiedL0_topm_stack_empty_rashomon_opt
#assert_std3 unifiedL0_topm_m1_global_opt
#assert_std3 unifiedL0_card_path_monotone


namespace Kit

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Proofs
open Float.Model

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

public theorem bool_eq_of_bv32_toNat_eq (b1 b2 : Bool) :
    BitVec.ofNat 32 b1.toNat = BitVec.ofNat 32 b2.toNat ↔ b1 = b2 := by
  cases b1 <;> cases b2 <;> decide
public theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
public theorem bv64_toNat_maxM : ((64 : BitVec 64)).toNat = 64 := rfl
public theorem bv64_toNat_maxP : ((16384 : BitVec 64)).toNat = 16384 := rfl
public theorem bv8_zext32_eq_iff (b : BitVec 8) (k : Nat) (hk : k < 256) :
    b.zeroExtend 32 = BitVec.ofNat 32 k ↔ b = BitVec.ofNat 8 k := by
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk (by decide)
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt hk32] at h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    exact h1
  · intro h; subst h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk32]
public theorem bv_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
public theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (h1.symm ▸ h2))
public theorem exists_getD_of_mem {α : Type} (l : List α) (d : α) {x : α} (hx : x ∈ l) :
    ∃ i : Nat, i < l.length ∧ l.getD i d = x := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩
public theorem fcmpLeaf_eq_zero_iff {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .eq .d a 0#64 = true ↔ f64ValRat a = 0 := by
  rw [fcmpLeaf_eq_rat_eq ha f64IsFinite_zero, f64ValRat_zero]
public theorem getD_mem_of_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
public theorem insertSorted_length {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p)) :
    (insertSorted e l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons hd tl ih => unfold insertSorted; split <;> simp [ih]
public theorem insertSorted_mem {p : Nat} (e x : TopMEntry p) (l : List (TopMEntry p)) :
    x ∈ insertSorted e l ↔ x = e ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons hd tl ih =>
    unfold insertSorted; split
    · simp
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h' <;> simp [*],
             fun h => by rcases h with rfl | rfl | h' <;> simp [*]⟩
public theorem list_cons_of_len {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ x tl, xs = x :: tl ∧ tl.length = n := by
  cases xs with
  | nil => cases h
  | cons x tl => exact ⟨x, tl, rfl, Nat.succ.inj h⟩
public theorem list_set_getD_eq {α : Type} (l : List α) (d : α) (i j : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD j d = if j = i then v else l.getD j d := by
  by_cases hji : j = i
  · subst hji; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  · simp [hji, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]
public theorem nat_le_pow64_of_pow60 {a : Nat} (h : a < 2 ^ 60) : a ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))
public theorem nat_lt_pow64_of_pow60 {a : Nat} (h : a < 2 ^ 60) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
public theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl
public theorem pairwise_take {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (n : Nat) : (l.take n).Pairwise R := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hc := List.pairwise_cons.mp hp
      rw [List.take_succ_cons, List.pairwise_cons]
      exact ⟨fun y hy => hc.1 y (List.mem_of_mem_take hy), ih hc.2 n⟩
public theorem pu_col_split {pX : BitVec 64} {xWs : List (BitVec 64)} {n p : Nat}
    {jBV nBV : BitVec 64} (hlen : xWs.length = n * p) (hj : jBV.toNat < p)
    (hnEq : nBV.toNat = n) (hn : n ≤ bwenMaxDim) (hp : p ≤ l0CardMaxP) :
    array64 pX xWs =
      (array64 (pX + jBV * nBV * 8#64) ((xWs.drop (jBV.toNat * n)).take n) ⋆
        (array64 pX (xWs.take (jBV.toNat * n)) ⋆
          array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
            ((xWs.drop (jBV.toNat * n)).drop n))) := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen, Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have hjn_n_le : jBV.toNat * n + n ≤ xWs.length := by
    rw [hlen, show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm,
      Nat.mul_comm n p]
    exact Nat.mul_le_mul_right n hj
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold bwenMaxDim at hn; unfold l0CardMaxP at hp
    have hjn_leM : jBV.toNat * n ≤ 16384 * 1048576 :=
      Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hj) hp) hn
    have hjn64 : jBV.toNat * n < 2 ^ 64 := Nat.lt_of_le_of_lt hjn_leM (by decide)
    have h8jn64 : jBV.toNat * n * 8 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hjn_leM) (by decide)
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt hjn64, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt h8jn64, Nat.mul_comm 8, Nat.mod_eq_of_lt h8jn64]
  have hsplit : ∀ (a : BitVec 64) (ws : List (BitVec 64)) (k : Nat), k ≤ ws.length →
      array64 a ws =
        (array64 a (ws.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
    intro a ws k hk
    conv => lhs; rw [← List.take_append_drop k ws]
    rw [array64_append, List.length_take_of_le hk]
  have hdrop : n ≤ (xWs.drop (jBV.toNat * n)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hjn_n_le
  rw [hsplit pX xWs (jBV.toNat * n) hjn_le,
    hsplit (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xWs.drop (jBV.toNat * n)) n hdrop, haddr,
    ← sep_assoc, sep_comm (array64 pX _), sep_assoc]
public theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
public theorem r_abs_sub_le (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  rw [Rat.sub_eq_add_neg, ← rat_abs_neg b]; exact rat_abs_add_le a (-b)
public theorem r_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
public theorem r_add_sub_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
public theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
public theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
public theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
public theorem r_div2_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
public theorem r_e : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
public theorem r_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (a⁻¹ * ·) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1; exact hb h1
  have hm : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb, Rat.mul_one]
  have h2 := congrArg ((a * b)⁻¹ * ·) hm
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm
public theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
public theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
public theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
public theorem r_mul_a3 (a b c d : Rat) : a * (b * c * d) = b * a * c * d := by ac_rfl
public theorem r_mul_lcomm (a b c : Rat) : a * (b * c) = b * (a * c) := by ac_rfl
public theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
public theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
public theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
public theorem r_nat_s1 (c : Nat) (x : Rat) : ((c + 1 : Nat) : Rat) * x = (c : Rat) * x + x := by
  rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
public theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
public theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
public theorem r_nlt (a b : Nat) (h : Nat.ble (a + 1) b = true) :
    OfNat.ofNat (α := Rat) a < OfNat.ofNat b :=
  Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
public theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
public theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
public theorem r_p2_le1 {k : Int} (hk : decide (k ≤ 0) = true) : pow2Z k ≤ 1 := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le (of_decide_eq_true hk)
public theorem r_p2_nat_le (c k : Nat) (h : Nat.ble c (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) c ≤ pow2Z (k : Int) := by
  change (c : Rat) ≤ pow2Z (k : Int); rw [pow2Z_ofNat_eq k]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
public theorem r_p2_one_le {k : Int} (hk : decide (0 ≤ k) = true) : (1 : Rat) ≤ pow2Z k := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le (of_decide_eq_true hk)
public theorem r_qadd_q (a b d c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b / OfNat.ofNat d =
      OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (d : Rat) + (b : Rat) / (d : Rat) = (c : Rat) / (d : Rat)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, beq_iff_eq.mp h]
public theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
public theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
public theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
public theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
public theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
public theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 := Rat.add_lt_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
public theorem r_sub_sub (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
public theorem r_sub_tri (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
public theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
public theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
public theorem r_u : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
public theorem r_u128 : u64 ≤ 1 / 128 := by
  have h : (128 : Rat) * u64 ≤ 1 := by
    unfold u64
    rw [show (128 : Rat) = pow2Z ((7 : Nat) : Int) by rw [pow2Z_ofNat_eq 7]; decide,
      ← pow2Z_add, show (1 : Rat) = pow2Z 0 from rfl]
    exact pow2Z_le_of_le (by decide)
  rw [rat_le_div_iff (by decide : (0 : Rat) < 128), Rat.mul_comm]
  exact h
public theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
public theorem rat_max0_eq_zero_of_le {x : Rat} (hx : x ≤ 0) : max (0 : Rat) x = 0 := by
  change (if (0 : Rat) ≤ x then x else 0) = 0
  by_cases h : (0 : Rat) ≤ x
  · rw [ite_eq_left h]; exact Rat.le_antisymm hx h
  · rw [ite_eq_right h]
public theorem row_take_getD {ws : List (BitVec 64)} {a p j : Nat} (hj : j < p) :
    ((ws.drop (a * p)).take p).getD j 0#64 = ws.getD (a * p + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]
public theorem row_take_len {ws : List (BitVec 64)} {M p a : Nat}
    (hlen : ws.length = M * p) (ha : a < M) :
    ((ws.drop (a * p)).take p).length = p := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : a * p + p = (a + 1) * p := (Nat.succ_mul a p).symm
  have h2 : (a + 1) * p ≤ M * p := Nat.mul_le_mul_right p ha
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (h1.symm ▸ h2))
public theorem list_len8_elim {α : Type} (xs : List α) (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  obtain ⟨x0, t1, rfl, h1⟩ := list_cons_of_len h; obtain ⟨x1, t2, rfl, h2⟩ := list_cons_of_len h1
  obtain ⟨x2, t3, rfl, h3⟩ := list_cons_of_len h2; obtain ⟨x3, t4, rfl, h4⟩ := list_cons_of_len h3
  obtain ⟨x4, t5, rfl, h5⟩ := list_cons_of_len h4; obtain ⟨x5, t6, rfl, h6⟩ := list_cons_of_len h5
  obtain ⟨x6, t7, rfl, h7⟩ := list_cons_of_len h6; obtain ⟨x7, t8, rfl, h8⟩ := list_cons_of_len h7
  rw [List.eq_nil_of_length_eq_zero h8]
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
public theorem r_add3 {a1 b1 a2 b2 a3 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add (r_add h1 h2) h3
public theorem r_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add h1 (Rat.neg_le_neg h2)
public theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
public theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
public theorem r_1le_mul {a b : Rat} (ha : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
public theorem r_le1_mul {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
public theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
public theorem r_nsub_q (c a b e : Nat)
    (h : (Nat.ble 1 b && Nat.ble a (c * b) && (c * b - a == e)) = true) :
    OfNat.ofNat (α := Rat) c - OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h1
  have hadd : OfNat.ofNat (α := Rat) e / OfNat.ofNat b + OfNat.ofNat a / OfNat.ofNat b =
      OfNat.ofNat c := by
    have hs : e + a = c * b := by
      rw [← beq_iff_eq.mp heq, Nat.sub_add_cancel (Nat.le_of_ble_eq_true hle)]
    change (e : Rat) / (b : Rat) + (a : Rat) / (b : Rat) = (c : Rat)
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def, ← Rat.natCast_add, hs]
    exact r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)
  rw [← hadd, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
public theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
public theorem r_qeq_q (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  exact Rat.le_antisymm
    (r_qle a b c d (Bool.and_eq_true_iff.mpr
      ⟨h1, Nat.ble_eq.mpr (Nat.le_of_eq (beq_iff_eq.mp heq))⟩))
    (r_qle c d a b (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd, hb⟩,
      Nat.ble_eq.mpr (Nat.le_of_eq (beq_iff_eq.mp heq).symm)⟩))
public theorem r_p2_scale {x : Rat} (c k : Nat) (e r : Int) (hx : x ≤ pow2Z e)
    (h1 : Nat.ble c (2 ^ k) = true) (h2 : decide ((k : Int) + e ≤ r) = true) :
    OfNat.ofNat c * x ≤ pow2Z r := by
  have h1' : OfNat.ofNat c * x ≤ pow2Z (k : Int) * pow2Z e :=
    r_tr (r_ml hx (r_nle 0 c rfl)) (r_mr (r_p2_nat_le c k h1) (Rat.le_of_lt (pow2Z_pos e)))
  rw [← pow2Z_add] at h1'; exact r_tr h1' (pow2Z_le_of_le (of_decide_eq_true h2))
public theorem r_4u_nn : (0 : Rat) ≤ 4 * u64 := r_mn (r_nle 0 4 rfl) r_u
public theorem list_len24_elim {α : Type} (xs : List α) (h : xs.length = 24) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23,
      xs = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
            x18, x19, x20, x21, x22, x23] := by
  have h8 : 8 ≤ xs.length := h ▸ (by decide : 8 ≤ 24)
  have h16 : 8 ≤ (xs.drop 8).length := by rw [List.length_drop, h]; decide
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, ha⟩ :=
    list_len8_elim (xs.take 8) (List.length_take_of_le h8)
  obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, hb⟩ :=
    list_len8_elim ((xs.drop 8).take 8) (List.length_take_of_le h16)
  obtain ⟨x16, x17, x18, x19, x20, x21, x22, x23, hc⟩ :=
    list_len8_elim (xs.drop 16) (by rw [List.length_drop, h])
  have heq : xs = xs.take 8 ++ (xs.drop 8).take 8 ++ xs.drop 16 := by
    rw [List.append_assoc, show xs.drop 16 = (xs.drop 8).drop 8 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  rw [ha, hb, hc] at heq
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
    x18, x19, x20, x21, x22, x23, heq⟩
public theorem r_abs_band {x e M d : Rat} (he : e.abs ≤ M) (hlo : e - d ≤ x) (hhi : x ≤ e + d) :
    x.abs ≤ M + d := by
  have ⟨h1, h2⟩ := rat_abs_le_iff.mp he; refine rat_abs_le_iff.mpr ⟨?_, r_tr hhi (r_ar h2)⟩
  rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_tr (r_sub h1 Rat.le_refl) hlo
public theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
public theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
public theorem r_hu4 : 4 * u64 ≤ 1 / 8 := by
  have h := r_ml r_u128 (by decide : (0 : Rat) ≤ 4)
  rw [show (4 : Rat) * (1 / 128) = 4 / 128 by rw [Rat.div_def, Rat.div_def, Rat.one_mul]] at h
  exact r_tr h (r_qle 4 128 1 8 rfl)
public theorem r_p2_sum3 {x y z : Rat} {k c : Int} (hx : x ≤ pow2Z k) (hy : y ≤ pow2Z k)
    (hz : z ≤ pow2Z k) (hkc : decide (2 + k ≤ c) = true) : x + y + z ≤ pow2Z c := by
  have h3 : x + y + z ≤ 3 * pow2Z k := by
    rw [← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    exact r_add3 hx hy hz
  exact r_tr h3 (r_p2_scale 3 2 k c Rat.le_refl rfl hkc)
public theorem r_4u_le1 : 4 * u64 ≤ 1 := r_tr r_hu4 (r_qle_n 1 8 1 rfl)

end Kit

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
