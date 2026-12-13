/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mathlib Buchberger's Criterion (`Flint/Proofs/GroebnerBuchbergerMath.lean`)

Zero-Mathlib, `<= std3`, `0`-`sorry` proof of Buchberger's Criterion and supporting leading-monomial
calculus over `ℚ[x_0, ..., x_{n-1}]`:
1. Leading-monomial upper bounds (`mpolyLeadLe`, `mpolyLeadLt`), coefficient characterizations, and
   exact leading term of `mpolyMul`.
2. Well-foundedness of lexicographic order on fixed-length `MpolyExp` (`mpolyExpLt_wf`) and
   `gbLinearComb` algebraic identities (`gbUnitVec`, scaling, term mul, zipWith add).
3. `PairStrictStdRep`, Buchberger's First Criterion (`pairStrictStdRep_of_disjoint`), S-polynomial
   division bridges (`divrem_zero_pairStrictStdRep`, `divrem_append_pairStrictStdRep`), and
   monotonicity under appending generators (`pairStrictStdRep_append`).
4. Full **Buchberger's Criterion** (`buchberger_criterion`): pairwise `PairStrictStdRep` implies
   `IsGroebnerBasis G nv`, proved via well-founded lex induction on `δ = max lm(q_k * g_k)`
   with secondary strong induction on the multiplicity hitting `δ`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

public section

private theorem bmCanonLenOk {p : FmpzMpoly} (h : mpolyIsCanonical p) : mpolyExpLenOk p :=
  fun t ht => (h.1 t ht).2

private theorem bmConst_nvars (nv : Nat) (c : Int) : (mpolyConst nv c).nvars = nv := by
  unfold mpolyConst; split <;> rfl

private theorem bmMonomial_nvars (nv : Nat) (c : Int) (e : MpolyExp) :
    (mpolyMonomial nv c e).nvars = nv := by
  unfold mpolyMonomial; split <;> rfl

private theorem bmEqZero_of_terms_nil {p : FmpzMpoly} {nv : Nat}
    (hnv : p.nvars = nv) (ht : p.terms = []) : p = mpolyZero nv := by
  cases p with
  | mk n ts => simp only at hnv ht; subst hnv; subst ht; rfl

private theorem bmAddZero {nv : Nat} {p : FmpzMpoly}
    (hnv : p.nvars = nv) (hp : mpolyIsCanonical p) :
    mpolyAdd p (mpolyZero nv) = p := by
  have hz : mpolyZero nv = mpolyZero p.nvars := by rw [hnv]
  rw [hz]; exact mpolyAdd_zero hp

private theorem bmZeroAdd {nv : Nat} {p : FmpzMpoly}
    (hnv : p.nvars = nv) (hp : mpolyIsCanonical p) :
    mpolyAdd (mpolyZero nv) p = p := by
  have hz : mpolyZero nv = mpolyZero p.nvars := by rw [hnv]
  rw [hz]; exact mpolyZero_add hp

theorem gbScale_one_pub {p : FmpzMpoly} (hp : mpolyIsCanonical p) : gbScale 1 p = p := by
  rw [gbScale_eq_mpolyScale, mpolyScale_eq_mul_const 1 (bmCanonLenOk hp)]
  have h1 : mpolyConst p.nvars 1 = mpolyOne p.nvars := rfl
  rw [h1]; exact mpolyOne_mul hp

theorem gbScale_mul_assoc_pub (d1 d2 : Int) {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    gbScale d1 (gbScale d2 p) = gbScale (d1 * d2) p := by
  apply mpolyIsCanonical_ext
    (gbScale_isCanonical d1 _ (gbScale_isCanonical d2 p hp))
    (gbScale_isCanonical (d1 * d2) p hp) rfl
  intro e
  rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
    mpolyCoeffAt_scale, mpolyCoeffAt_scale, mpolyCoeffAt_scale, Int.mul_assoc]

theorem mul_gbScale_left_pub (s : Int) {q g : FmpzMpoly}
    (hq : mpolyIsCanonical q) (hg : mpolyIsCanonical g) (hnv : q.nvars = g.nvars) :
    mpolyMul (gbScale s q) g = gbScale s (mpolyMul q g) := by
  have hmulC : mpolyIsCanonical (mpolyMul q g) :=
    mpolyMul_isCanonical (bmCanonLenOk hq) (bmCanonLenOk hg) hnv
  rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
    mpolyScale_eq_mul_const s (bmCanonLenOk hq),
    mpolyScale_eq_mul_const s (bmCanonLenOk hmulC),
    show (mpolyMul q g).nvars = q.nvars from rfl]
  exact mpolyMul_assoc (bmCanonLenOk (mpolyConst_isCanonical q.nvars s))
    (bmCanonLenOk hq) (bmCanonLenOk hg) (bmConst_nvars q.nvars s) hnv

private theorem bmScale_one {p : FmpzMpoly} (hp : mpolyIsCanonical p) : gbScale 1 p = p :=
  gbScale_one_pub hp

private theorem bmScale_mul_assoc (d1 d2 : Int) {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    gbScale d1 (gbScale d2 p) = gbScale (d1 * d2) p :=
  gbScale_mul_assoc_pub d1 d2 hp

/-! ## 1. Leading-Monomial Bounds (`mpolyLeadLe`, `mpolyLeadLt`) & `mpolyMul` Leading Term -/

/-- Strict upper bound `lm(p) < bound` (vacuously true when `p = 0`). -/
@[expose] def mpolyLeadLt (bound : MpolyExp) (p : FmpzMpoly) : Prop :=
  match p.terms with
  | [] => True
  | lt :: _ => mpolyExpCmp lt.exp bound = .lt

theorem mpolyLeadLe_iff_coeffAt_zero {bound : MpolyExp} {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    mpolyLeadLe bound p ↔ ∀ e, mpolyExpCmp e bound = .gt → mpolyCoeffAt p e = 0 := by
  cases ht : p.terms with
  | nil =>
    simp only [mpolyLeadLe, ht, true_iff]
    intro e _; unfold mpolyCoeffAt; rw [ht]; rfl
  | cons lt rest =>
    simp only [mpolyLeadLe, ht]
    constructor
    · intro hle e heGt
      have hge : mpolyExpCmp bound lt.exp = .gt ∨ mpolyExpCmp bound lt.exp = .eq := by
        cases hc : mpolyExpCmp lt.exp bound with
        | lt => exact Or.inl ((mpolyExpCmp_gt_iff_lt _ _).mpr hc)
        | eq => rw [(mpolyExpCmp_eq_iff _ _).mp hc, mpolyExpCmp_refl]; exact Or.inr rfl
        | gt => exact absurd hc hle
      have hGtLt : mpolyExpCmp e lt.exp = .gt := mpolyExpCmp_gt_ge_trans heGt hge
      unfold mpolyCoeffAt; rw [ht]
      exact mpolyTermsCoeffAt_sorted_gt_zero (ht ▸ hp.2) hGtLt
    · intro hall hgt
      have h0 : mpolyCoeffAt p lt.exp = 0 := hall lt.exp hgt
      unfold mpolyCoeffAt at h0
      rw [ht, mpolyTermsCoeffAt_sorted_head (ht ▸ hp.2)] at h0
      exact (hp.1 lt (by rw [ht]; exact List.Mem.head _)).1 h0

theorem mpolyLeadLt_iff_coeffAt_zero {bound : MpolyExp} {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    mpolyLeadLt bound p ↔ ∀ e, mpolyExpCmp e bound ≠ .lt → mpolyCoeffAt p e = 0 := by
  cases ht : p.terms with
  | nil =>
    simp only [mpolyLeadLt, ht, true_iff]
    intro e _; unfold mpolyCoeffAt; rw [ht]; rfl
  | cons lt rest =>
    simp only [mpolyLeadLt, ht]
    constructor
    · intro hlt e heGe
      have hge : mpolyExpCmp e bound = .gt ∨ mpolyExpCmp e bound = .eq := by
        cases hc : mpolyExpCmp e bound with
        | lt => exact absurd hc heGe
        | eq => exact Or.inr rfl
        | gt => exact Or.inl rfl
      have hGtLt : mpolyExpCmp e lt.exp = .gt :=
        mpolyExpCmp_ge_gt_trans hge ((mpolyExpCmp_gt_iff_lt _ _).mpr hlt)
      unfold mpolyCoeffAt; rw [ht]
      exact mpolyTermsCoeffAt_sorted_gt_zero (ht ▸ hp.2) hGtLt
    · intro hall
      refine Classical.byContradiction fun hne => ?_
      have h0 : mpolyCoeffAt p lt.exp = 0 := hall lt.exp hne
      unfold mpolyCoeffAt at h0
      rw [ht, mpolyTermsCoeffAt_sorted_head (ht ▸ hp.2)] at h0
      exact (hp.1 lt (by rw [ht]; exact List.Mem.head _)).1 h0

theorem mpolyLeadLe_of_leadLt {bound : MpolyExp} {p : FmpzMpoly} (h : mpolyLeadLt bound p) :
    mpolyLeadLe bound p := by
  cases ht : p.terms with
  | nil => simp only [mpolyLeadLe, ht]
  | cons lt _ =>
    simp only [mpolyLeadLt, ht] at h
    simp only [mpolyLeadLe, ht, h]; decide

theorem mpolyLeadLe_trans {b1 b2 : MpolyExp} {p : FmpzMpoly}
    (h1 : mpolyLeadLe b1 p) (h12 : mpolyExpCmp b1 b2 ≠ .gt) : mpolyLeadLe b2 p := by
  cases ht : p.terms with
  | nil => simp only [mpolyLeadLe, ht]
  | cons lt _ =>
    simp only [mpolyLeadLe, ht] at h1 ⊢
    intro hgt
    have hge1 : mpolyExpCmp b1 lt.exp = .gt ∨ mpolyExpCmp b1 lt.exp = .eq := by
      cases hc : mpolyExpCmp lt.exp b1 with
      | lt => exact Or.inl ((mpolyExpCmp_gt_iff_lt _ _).mpr hc)
      | eq => rw [(mpolyExpCmp_eq_iff _ _).mp hc, mpolyExpCmp_refl]; exact Or.inr rfl
      | gt => exact absurd hc h1
    have hge2 : mpolyExpCmp b2 b1 = .gt ∨ mpolyExpCmp b2 b1 = .eq := by
      cases hc : mpolyExpCmp b1 b2 with
      | lt => exact Or.inl ((mpolyExpCmp_gt_iff_lt _ _).mpr hc)
      | eq => rw [(mpolyExpCmp_eq_iff _ _).mp hc, mpolyExpCmp_refl]; exact Or.inr rfl
      | gt => exact absurd hc h12
    have hge3 := mpolyExpCmp_ge_trans hge2 hge1
    have hlt : mpolyExpCmp b2 lt.exp = .lt := (mpolyExpCmp_lt_iff_gt _ _).mpr hgt
    rcases hge3 with h | h <;> rw [hlt] at h <;> cases h

theorem mpolyLeadLt_of_leadLe_lt {b1 b2 : MpolyExp} {p : FmpzMpoly}
    (h1 : mpolyLeadLe b1 p) (h12 : mpolyExpCmp b1 b2 = .lt) : mpolyLeadLt b2 p := by
  cases ht : p.terms with
  | nil => simp only [mpolyLeadLt, ht]
  | cons lt _ =>
    simp only [mpolyLeadLe, ht] at h1
    simp only [mpolyLeadLt, ht]
    cases hc : mpolyExpCmp lt.exp b1 with
    | lt => exact mpolyExpCmp_lt_trans hc h12
    | eq => rw [(mpolyExpCmp_eq_iff _ _).mp hc]; exact h12
    | gt => exact absurd hc h1

theorem mpolyLeadLe_zero (bound : MpolyExp) (nv : Nat) : mpolyLeadLe bound (mpolyZero nv) :=
  trivial

theorem mpolyLeadLt_zero (bound : MpolyExp) (nv : Nat) : mpolyLeadLt bound (mpolyZero nv) :=
  trivial

theorem mpolyLeadLe_self {p : FmpzMpoly} {lt : MpolyTerm} (h : p.terms.head? = some lt) :
    mpolyLeadLe lt.exp p := by
  cases ht : p.terms with
  | nil => rw [ht] at h; cases h
  | cons lt' _ =>
    rw [ht] at h; cases h
    simp only [mpolyLeadLe, ht, mpolyExpCmp_refl]; decide

theorem mpolyLeadLe_scale {bound : MpolyExp} (c : Int) {p : FmpzMpoly}
    (hp : mpolyIsCanonical p) (h : mpolyLeadLe bound p) :
    mpolyLeadLe bound (gbScale c p) := by
  rw [mpolyLeadLe_iff_coeffAt_zero (gbScale_isCanonical c p hp)]
  intro e he
  rw [gbScale_eq_mpolyScale, mpolyCoeffAt_scale, (mpolyLeadLe_iff_coeffAt_zero hp).mp h e he]
  exact Int.mul_zero c

theorem mpolyLeadLt_scale {bound : MpolyExp} (c : Int) {p : FmpzMpoly}
    (hp : mpolyIsCanonical p) (h : mpolyLeadLt bound p) :
    mpolyLeadLt bound (gbScale c p) := by
  rw [mpolyLeadLt_iff_coeffAt_zero (gbScale_isCanonical c p hp)]
  intro e he
  rw [gbScale_eq_mpolyScale, mpolyCoeffAt_scale, (mpolyLeadLt_iff_coeffAt_zero hp).mp h e he]
  exact Int.mul_zero c

theorem mpolyLeadLe_neg {bound : MpolyExp} {p : FmpzMpoly}
    (hp : mpolyIsCanonical p) (h : mpolyLeadLe bound p) :
    mpolyLeadLe bound (mpolyNeg p) := by
  rw [mpolyLeadLe_iff_coeffAt_zero (mpolyNeg_isCanonical (bmCanonLenOk hp))]
  intro e he
  rw [mpolyCoeffAt_neg, (mpolyLeadLe_iff_coeffAt_zero hp).mp h e he]; rfl

theorem mpolyLeadLt_neg {bound : MpolyExp} {p : FmpzMpoly}
    (hp : mpolyIsCanonical p) (h : mpolyLeadLt bound p) :
    mpolyLeadLt bound (mpolyNeg p) := by
  rw [mpolyLeadLt_iff_coeffAt_zero (mpolyNeg_isCanonical (bmCanonLenOk hp))]
  intro e he
  rw [mpolyCoeffAt_neg, (mpolyLeadLt_iff_coeffAt_zero hp).mp h e he]; rfl

theorem mpolyLeadLe_add {bound : MpolyExp} {a b : FmpzMpoly}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hla : mpolyLeadLe bound a) (hlb : mpolyLeadLe bound b) :
    mpolyLeadLe bound (mpolyAdd a b) := by
  rw [mpolyLeadLe_iff_coeffAt_zero (mpolyAdd_isCanonical (bmCanonLenOk ha) (bmCanonLenOk hb) hnv)]
  intro e he
  rw [mpolyCoeffAt_add, (mpolyLeadLe_iff_coeffAt_zero ha).mp hla e he,
    (mpolyLeadLe_iff_coeffAt_zero hb).mp hlb e he]; rfl

theorem mpolyLeadLt_add {bound : MpolyExp} {a b : FmpzMpoly}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hla : mpolyLeadLt bound a) (hlb : mpolyLeadLt bound b) :
    mpolyLeadLt bound (mpolyAdd a b) := by
  rw [mpolyLeadLt_iff_coeffAt_zero (mpolyAdd_isCanonical (bmCanonLenOk ha) (bmCanonLenOk hb) hnv)]
  intro e he
  rw [mpolyCoeffAt_add, (mpolyLeadLt_iff_coeffAt_zero ha).mp hla e he,
    (mpolyLeadLt_iff_coeffAt_zero hb).mp hlb e he]; rfl

theorem mpolyLeadLe_sub {bound : MpolyExp} {a b : FmpzMpoly}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hla : mpolyLeadLe bound a) (hlb : mpolyLeadLe bound b) :
    mpolyLeadLe bound (mpolySub a b) :=
  mpolyLeadLe_add ha (mpolyNeg_isCanonical (bmCanonLenOk hb)) hnv hla (mpolyLeadLe_neg hb hlb)

theorem mpolyLeadLt_sub {bound : MpolyExp} {a b : FmpzMpoly}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hla : mpolyLeadLt bound a) (hlb : mpolyLeadLt bound b) :
    mpolyLeadLt bound (mpolySub a b) :=
  mpolyLeadLt_add ha (mpolyNeg_isCanonical (bmCanonLenOk hb)) hnv hla (mpolyLeadLt_neg hb hlb)

theorem mpolyMul_lead_term {a b : FmpzMpoly} {ta tb : MpolyTerm} {ra rb : List MpolyTerm}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars)
    (hta : a.terms = ta :: ra) (htb : b.terms = tb :: rb) :
    ∃ r : List MpolyTerm,
      (mpolyMul a b).terms = ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩ :: r := by
  have hcan := mpolyMul_isCanonical (bmCanonLenOk ha) (bmCanonLenOk hb) hnv
  have htaLen : ta.exp.length = a.nvars := (ha.1 ta (by rw [hta]; exact List.Mem.head _)).2
  have htbLen : tb.exp.length = a.nvars :=
    (hb.1 tb (by rw [htb]; exact List.Mem.head _)).2.trans hnv.symm
  have hle : mpolyLeadLe (mpolyExpAdd ta.exp tb.exp) (mpolyMul a b) := by
    rw [mpolyLeadLe_iff_coeffAt_zero hcan]
    intro e heGt
    rw [mpolyCoeffAt_mul]
    unfold mpolyProdCoeffAt
    apply mpolyTermsCoeffAt_eq_zero_of_forall_ne
    intro u hu heq
    simp only [List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨ua, hua, ub, hub, rfl⟩
    dsimp only at heq
    have huaLen : ua.exp.length = a.nvars := (ha.1 ua hua).2
    have hubLen : ub.exp.length = a.nvars := (hb.1 ub hub).2.trans hnv.symm
    have hgeA : mpolyExpCmp ta.exp ua.exp = .gt ∨ mpolyExpCmp ta.exp ua.exp = .eq := by
      rw [hta, List.mem_cons] at hua
      rcases hua with rfl | hua
      · exact Or.inr (mpolyExpCmp_refl _)
      · exact Or.inl (mpolyTermsSorted_head_gt (hta ▸ ha.2) ua hua)
    have hgeB : mpolyExpCmp tb.exp ub.exp = .gt ∨ mpolyExpCmp tb.exp ub.exp = .eq := by
      rw [htb, List.mem_cons] at hub
      rcases hub with rfl | hub
      · exact Or.inr (mpolyExpCmp_refl _)
      · exact Or.inl (mpolyTermsSorted_head_gt (htb ▸ hb.2) ub hub)
    have hgeSum := mpolyExpCmp_add_le (htaLen.trans htbLen.symm)
      (huaLen.trans htbLen.symm) (hubLen.trans htbLen.symm) hgeA hgeB
    have hgt := mpolyExpCmp_gt_ge_trans heGt hgeSum
    rw [heq, mpolyExpCmp_refl] at hgt; cases hgt
  have hlc := mpolyMul_lead_coeff ha hb hnv hta htb
  have hca : ta.coeff ≠ 0 := (ha.1 ta (by rw [hta]; exact List.Mem.head _)).1
  have hcb : tb.coeff ≠ 0 := (hb.1 tb (by rw [htb]; exact List.Mem.head _)).1
  have hnz : ta.coeff * tb.coeff ≠ 0 := Int.mul_ne_zero hca hcb
  cases hm : (mpolyMul a b).terms with
  | nil =>
    have h0 : mpolyCoeffAt (mpolyMul a b) (mpolyExpAdd ta.exp tb.exp) = 0 := by
      unfold mpolyCoeffAt; rw [hm]; rfl
    rw [h0] at hlc; exact absurd hlc.symm hnz
  | cons lt r =>
    simp only [mpolyLeadLe, hm] at hle
    have hexp : lt.exp = mpolyExpAdd ta.exp tb.exp := by
      cases hc : mpolyExpCmp lt.exp (mpolyExpAdd ta.exp tb.exp) with
      | eq => exact (mpolyExpCmp_eq_iff _ _).mp hc
      | gt => exact absurd hc hle
      | lt =>
        have hgt : mpolyExpCmp (mpolyExpAdd ta.exp tb.exp) lt.exp = .gt :=
          (mpolyExpCmp_gt_iff_lt _ _).mpr hc
        have h0 : mpolyCoeffAt (mpolyMul a b) (mpolyExpAdd ta.exp tb.exp) = 0 := by
          unfold mpolyCoeffAt; rw [hm]
          exact mpolyTermsCoeffAt_sorted_gt_zero (hm ▸ hcan.2) hgt
        rw [h0] at hlc; exact absurd hlc.symm hnz
    have hcoeff : lt.coeff = ta.coeff * tb.coeff := by
      have hhead : mpolyCoeffAt (mpolyMul a b) lt.exp = lt.coeff := by
        unfold mpolyCoeffAt; rw [hm]; exact mpolyTermsCoeffAt_sorted_head (hm ▸ hcan.2)
      rw [← hhead, hexp, hlc]
    refine ⟨r, ?_⟩
    cases lt with | mk c e => simp only at hexp hcoeff; subst hexp; subst hcoeff; rfl

theorem mpolyLeadLt_gbMulTerm {bound μ : MpolyExp} (c : Int) {p : FmpzMpoly}
    (hp : mpolyIsCanonical p) (hμ : μ.length = p.nvars) (hb : bound.length = p.nvars)
    (hlt : mpolyLeadLt bound p) :
    mpolyLeadLt (mpolyExpAdd μ bound) (gbMulTerm c μ p) := by
  by_cases hc : c = 0
  · subst hc
    have hzero : gbMulTerm 0 μ p = mpolyZero p.nvars := by
      apply mpolyIsCanonical_ext (gbMulTerm_isCanonical 0 μ p hμ hp)
        (mpolyZero_isCanonical p.nvars) rfl
      intro e
      rw [gbMulTerm_eq_mpolyMulTerm, mpolyMulTerm_eq_mul 0 (bmCanonLenOk hp) hμ]
      have hm0 : mpolyMonomial p.nvars 0 μ = mpolyZero p.nvars := rfl
      rw [hm0, mpolyMul_zero (bmCanonLenOk hp)]
    rw [hzero]; trivial
  · rw [gbMulTerm_eq_mpolyMulTerm, mpolyMulTerm_direct hp hc hμ]
    cases hpT : p.terms with
    | nil => simp [mpolyLeadLt]
    | cons lt _ =>
      simp only [mpolyLeadLt, hpT] at hlt
      simp only [mpolyLeadLt, List.map_cons]
      have hltLen : lt.exp.length = p.nvars := (hp.1 lt (by rw [hpT]; exact List.Mem.head _)).2
      rw [mpolyExpAdd_comm lt.exp μ, mpolyExpCmp_add_left (hltLen.trans hμ.symm) (hb.trans hμ.symm)]
      exact hlt

/-! ## 2. Lexicographic Well-Foundedness & Exponent / `gbLinearComb` Algebra -/

/-- Lexicographic order on fixed-length exponent vectors `MpolyExp` is well-founded (`<= std3`). -/
theorem mpolyExpLt_wf (nv : Nat) :
    WellFounded (fun a b : { e : MpolyExp // e.length = nv } => mpolyExpCmp a.1 b.1 = .lt) := by
  induction nv with
  | zero =>
    refine ⟨fun ⟨e, he⟩ => Acc.intro _ fun ⟨e', he'⟩ hlt => ?_⟩
    cases e <;> cases e' <;> simp [mpolyExpCmp] at he he' hlt
  | succ k ih =>
    have hAcc : ∀ x : Nat, ∀ xs : { e : MpolyExp // e.length = k },
        Acc (fun a b : { e : MpolyExp // e.length = k + 1 } => mpolyExpCmp a.1 b.1 = .lt)
          ⟨x :: xs.1, by simp [xs.2]⟩ := by
      intro x
      refine Nat.strongRecOn x fun x ihX => ?_
      intro xs
      induction xs using ih.induction with
      | _ xs ihXs =>
        refine Acc.intro _ fun ⟨b, hb⟩ hlt => ?_
        cases b with
        | nil => simp at hb
        | cons y ys =>
          have hysLen : ys.length = k := Nat.succ.inj hb
          simp only [mpolyExpCmp] at hlt
          split at hlt
          · exact ihX y ‹y < x› ⟨ys, hysLen⟩
          · split at hlt
            · cases hlt
            · have hyx : y = x := by omega
              subst hyx
              exact ihXs ⟨ys, hysLen⟩ hlt
    refine ⟨fun ⟨e, he⟩ => ?_⟩
    cases e with
    | nil => simp at he
    | cons x xs => exact hAcc x ⟨xs, Nat.succ.inj he⟩

theorem mpolyExpDivides_of_add_left : ∀ {a b : MpolyExp},
    a.length = b.length → mpolyExpDivides (mpolyExpAdd a b) b = true
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [mpolyExpAdd, mpolyExpDivides, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.le_add_left _ _, mpolyExpDivides_of_add_left (Nat.succ.inj h)⟩

theorem mpolyExpDivides_of_add_right {a b : MpolyExp} (h : a.length = b.length) :
    mpolyExpDivides (mpolyExpAdd a b) a = true := by
  rw [mpolyExpAdd_comm]; exact mpolyExpDivides_of_add_left h.symm

theorem mpolyExpSub_add_cancel_right : ∀ {a b : MpolyExp},
    a.length = b.length → mpolyExpSub (mpolyExpAdd a b) b = a
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [mpolyExpAdd, mpolyExpSub, Nat.add_sub_cancel,
      mpolyExpSub_add_cancel_right (Nat.succ.inj h)]

theorem mpolyExpSub_add_cancel_left {a b : MpolyExp} (h : a.length = b.length) :
    mpolyExpSub (mpolyExpAdd a b) a = b := by
  rw [mpolyExpAdd_comm]; exact mpolyExpSub_add_cancel_right h.symm

theorem mpolyExpAdd_sub_sub_cancel {α β γ δ : MpolyExp}
    (hlen : α.length = β.length)
    (hadd : mpolyExpAdd α β = δ) (hdγ : mpolyExpDivides δ γ = true)
    (hγβ : mpolyExpDivides γ β = true) :
    mpolyExpAdd (mpolyExpSub δ γ) (mpolyExpSub γ β) = α := by
  induction α generalizing β γ δ with
  | nil =>
    cases β with
    | nil =>
      cases δ with
      | nil => cases γ with | nil => rfl | cons _ _ => simp [mpolyExpDivides] at hdγ
      | cons _ _ => simp [mpolyExpAdd] at hadd
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases β with
    | nil => simp at hlen
    | cons b bs =>
      cases δ with
      | nil => simp [mpolyExpAdd] at hadd
      | cons d ds =>
        cases γ with
        | nil => simp [mpolyExpDivides] at hdγ
        | cons c cs =>
          simp only [mpolyExpAdd, List.cons.injEq] at hadd
          simp only [mpolyExpDivides, Bool.and_eq_true, decide_eq_true_eq] at hdγ hγβ
          simp only [mpolyExpSub, mpolyExpAdd, List.cons.injEq]
          exact ⟨by omega, ih (Nat.succ.inj hlen) hadd.2 hdγ.2 hγβ.2⟩

private theorem gbLinearComb_foldl_coeffAt (e : MpolyExp) :
    ∀ (ps : List (FmpzMpoly × FmpzMpoly)) (acc : FmpzMpoly),
      mpolyCoeffAt (ps.foldl (fun a p => mpolyAdd a (mpolyMul p.1 p.2)) acc) e =
      ps.foldl (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) e) (mpolyCoeffAt acc e)
  | [], _ => rfl
  | hd :: tl, acc => by
    simp only [List.foldl_cons]
    rw [gbLinearComb_foldl_coeffAt e tl (mpolyAdd acc (mpolyMul hd.1 hd.2)), mpolyCoeffAt_add]

theorem gbLinearComb_coeffAt (nv : Nat) (qs gs : List FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (gbLinearComb nv qs gs) e =
    (qs.zip gs).foldl (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 := by
  unfold gbLinearComb
  rw [gbLinearComb_foldl_coeffAt, mpolyCoeffAt_zero]

private theorem foldl_int_shift {α : Type} (f : α → Int) :
    ∀ (l : List α) (a : Int),
      l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_shift f xs (a + f x), foldl_int_shift f xs (f x)]; omega

private theorem foldl_int_zero_of_forall {α : Type} (f : α → Int) :
    ∀ (l : List α), (∀ x ∈ l, f x = 0) → l.foldl (fun acc x => acc + f x) 0 = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldl_cons, h x (List.Mem.head _), Int.zero_add]
    exact foldl_int_zero_of_forall f xs (fun y hy => h y (List.Mem.tail _ hy))

theorem gbLinearComb_replicate_zero_eq (nv : Nat) (gs : List FmpzMpoly)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbLinearComb nv (List.replicate gs.length (mpolyZero nv)) gs = mpolyZero nv := by
  have hqs : ∀ q ∈ List.replicate gs.length (mpolyZero nv), q.nvars = nv ∧ mpolyIsCanonical q := by
    intro q hq; rw [List.eq_of_mem_replicate hq]; exact ⟨rfl, mpolyZero_isCanonical nv⟩
  have hlc := gbLinearComb_isCanonical nv _ gs hqs hgs
  apply mpolyIsCanonical_ext hlc.2 (mpolyZero_isCanonical nv) hlc.1
  intro e
  rw [gbLinearComb_coeffAt, mpolyCoeffAt_zero]
  apply foldl_int_zero_of_forall
  intro p hp
  have h1 := List.eq_of_mem_replicate (List.of_mem_zip hp).1
  have h2 := hgs p.2 (List.of_mem_zip hp).2
  rw [h1, ← h2.1, mpolyZero_mul (bmCanonLenOk h2.2), mpolyCoeffAt_zero]

theorem gbLinearComb_append_one_eq (nv : Nat) (qs gs : List FmpzMpoly) (q g : FmpzMpoly)
    (hlen : qs.length = gs.length) :
    gbLinearComb nv (qs ++ [q]) (gs ++ [g]) = mpolyAdd (gbLinearComb nv qs gs) (mpolyMul q g) := by
  unfold gbLinearComb
  rw [List.zip_append hlen, List.foldl_append]; rfl

theorem gbLinearComb_append_zeros (nv : Nat) (qs gs1 gs2 : List FmpzMpoly)
    (hlen : qs.length = gs1.length)
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hg1 : ∀ g ∈ gs1, g.nvars = nv ∧ mpolyIsCanonical g)
    (hg2 : ∀ g ∈ gs2, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbLinearComb nv (qs ++ List.replicate gs2.length (mpolyZero nv)) (gs1 ++ gs2) =
    gbLinearComb nv qs gs1 := by
  have hqAll : ∀ q ∈ qs ++ List.replicate gs2.length (mpolyZero nv),
      q.nvars = nv ∧ mpolyIsCanonical q := by
    intro q hq; rcases List.mem_append.mp hq with hq | hq
    · exact hqs q hq
    · rw [List.eq_of_mem_replicate hq]; exact ⟨rfl, mpolyZero_isCanonical nv⟩
  have hgAll : ∀ g ∈ gs1 ++ gs2, g.nvars = nv ∧ mpolyIsCanonical g := by
    intro g hg; rcases List.mem_append.mp hg with hg | hg
    · exact hg1 g hg
    · exact hg2 g hg
  have hlc1 := gbLinearComb_isCanonical nv _ _ hqAll hgAll
  have hlc2 := gbLinearComb_isCanonical nv qs gs1 hqs hg1
  apply mpolyIsCanonical_ext hlc1.2 hlc2.2 (hlc1.1.trans hlc2.1.symm)
  intro e
  rw [gbLinearComb_coeffAt, gbLinearComb_coeffAt, List.zip_append hlen, List.foldl_append,
    foldl_int_shift]
  have h0 : ((List.replicate gs2.length (mpolyZero nv)).zip gs2).foldl
      (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 = 0 := by
    rw [← gbLinearComb_coeffAt nv, gbLinearComb_replicate_zero_eq nv gs2 hg2, mpolyCoeffAt_zero]
  rw [h0, Int.add_zero]

theorem gbLinearComb_leadLe {bound : MpolyExp} (nv : Nat) (qs gs : List FmpzMpoly)
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g)
    (hle : ∀ p ∈ qs.zip gs, mpolyLeadLe bound (mpolyMul p.1 p.2)) :
    mpolyLeadLe bound (gbLinearComb nv qs gs) := by
  have hlc := gbLinearComb_isCanonical nv qs gs hqs hgs
  rw [mpolyLeadLe_iff_coeffAt_zero hlc.2]
  intro e he
  rw [gbLinearComb_coeffAt]
  apply foldl_int_zero_of_forall
  intro p hp
  have hq := hqs p.1 (List.of_mem_zip hp).1
  have hg := hgs p.2 (List.of_mem_zip hp).2
  have hcan := mpolyMul_isCanonical (bmCanonLenOk hq.2) (bmCanonLenOk hg.2) (hq.1.trans hg.1.symm)
  exact (mpolyLeadLe_iff_coeffAt_zero hcan).mp (hle p hp) e he

/-- Unit vector `[0, ..., val, ..., 0]` of length `len` with `val` at index `idx`. -/
@[expose] def gbUnitVec (nv len idx : Nat) (val : FmpzMpoly) : List FmpzMpoly :=
  (List.replicate len (mpolyZero nv)).set idx val

theorem gbUnitVec_length (nv len idx : Nat) (val : FmpzMpoly) :
    (gbUnitVec nv len idx val).length = len := by
  simp [gbUnitVec]

theorem gbUnitVec_getElem_self {nv len idx : Nat} {val : FmpzMpoly} (h : idx < len) :
    (gbUnitVec nv len idx val)[idx]'(by simp [gbUnitVec, h]) = val := by
  simp [gbUnitVec, List.getElem_set_self]

theorem gbUnitVec_getElem_ne {nv len idx k : Nat} {val : FmpzMpoly}
    (hk : k < len) (hne : idx ≠ k) :
    (gbUnitVec nv len idx val)[k]'(by simp [gbUnitVec, hk]) = mpolyZero nv := by
  simp [gbUnitVec, List.getElem_set_ne hne]

theorem gbUnitVec_canon (nv len idx : Nat) {val : FmpzMpoly}
    (hval : val.nvars = nv ∧ mpolyIsCanonical val) :
    ∀ q ∈ gbUnitVec nv len idx val, q.nvars = nv ∧ mpolyIsCanonical q := by
  intro q hq
  rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
  rw [gbUnitVec_length] at hk
  by_cases heq : idx = k
  · subst heq; rw [gbUnitVec_getElem_self hk]; exact hval
  · rw [gbUnitVec_getElem_ne hk heq]; exact ⟨rfl, mpolyZero_isCanonical nv⟩

theorem gbLinearComb_unitVec {nv idx : Nat} {val : FmpzMpoly} {gs : List FmpzMpoly}
    (hidx : idx < gs.length)
    (hval : val.nvars = nv ∧ mpolyIsCanonical val)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbLinearComb nv (gbUnitVec nv gs.length idx val) gs = mpolyMul val (gs[idx]'hidx) := by
  have hgI := hgs (gs[idx]'hidx) (List.getElem_mem hidx)
  have hlc := gbLinearComb_isCanonical nv (gbUnitVec nv gs.length idx val) gs
    (gbUnitVec_canon nv gs.length idx hval) hgs
  have hmCan := mpolyMul_isCanonical (bmCanonLenOk hval.2) (bmCanonLenOk hgI.2)
    (hval.1.trans hgI.1.symm)
  apply mpolyIsCanonical_ext hlc.2 hmCan (hlc.1.trans hval.1.symm)
  intro e
  rw [gbLinearComb_coeffAt]
  have haux : ∀ (l : List FmpzMpoly) (j : Nat) (hj : j < l.length),
      (∀ g ∈ l, g.nvars = nv ∧ mpolyIsCanonical g) →
      ((gbUnitVec nv l.length j val).zip l).foldl
        (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 =
      mpolyCoeffAt (mpolyMul val (l[j]'hj)) e := by
    intro l
    induction l with
    | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | cons g gt ih =>
      intro j hj hl
      have hg0 := hl g (List.Mem.head _)
      have hgt := fun x hx => hl x (List.Mem.tail _ hx)
      cases j with
      | zero =>
        simp only [gbUnitVec, List.length_cons, List.replicate_succ, List.set_cons_zero,
          List.zip_cons_cons, List.foldl_cons, Int.zero_add, List.getElem_cons_zero]
        rw [foldl_int_shift]
        have h0 : ((List.replicate gt.length (mpolyZero nv)).zip gt).foldl
            (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 = 0 := by
          rw [← gbLinearComb_coeffAt nv, gbLinearComb_replicate_zero_eq nv gt hgt,
            mpolyCoeffAt_zero]
        rw [h0, Int.add_zero]
      | succ j' =>
        simp only [gbUnitVec, List.length_cons, List.replicate_succ, List.set_cons_succ,
          List.zip_cons_cons, List.foldl_cons, Int.zero_add, List.getElem_cons_succ]
        have hzm : mpolyMul (mpolyZero nv) g = mpolyZero nv := by
          rw [← hg0.1]; exact mpolyZero_mul (bmCanonLenOk hg0.2)
        rw [hzm, mpolyCoeffAt_zero]
        exact ih j' (Nat.lt_of_succ_lt_succ hj) hgt
  exact haux gs idx hidx hgs

theorem gbLinearComb_map_mulTerm {nv : Nat} (c : Int) {μ : MpolyExp} {qs gs : List FmpzMpoly}
    (hμ : μ.length = nv)
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbMulTerm c μ (gbLinearComb nv qs gs) = gbLinearComb nv (qs.map (gbMulTerm c μ)) gs := by
  have hqm : ∀ q ∈ qs.map (gbMulTerm c μ), q.nvars = nv ∧ mpolyIsCanonical q := by
    intro q hq; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    have h0 := hqs q0 hq0
    exact ⟨h0.1, gbMulTerm_isCanonical c μ q0 (hμ.trans h0.1.symm) h0.2⟩
  have hlc1 := gbLinearComb_isCanonical nv qs gs hqs hgs
  have hlc2 := gbLinearComb_isCanonical nv _ gs hqm hgs
  have hmCan := mpolyMonomial_isCanonical c hμ
  have hmNv := bmMonomial_nvars nv c μ
  have hStep : ∀ (p : FmpzMpoly), p.nvars = nv → mpolyIsCanonical p →
      gbMulTerm c μ p = mpolyMul (mpolyMonomial nv c μ) p := by
    intro p hpnv hpcan
    rw [gbMulTerm_eq_mpolyMulTerm,
      mpolyMulTerm_eq_mul c (bmCanonLenOk hpcan) (hμ.trans hpnv.symm), hpnv]
    exact mpolyMul_comm (bmCanonLenOk hpcan) (bmCanonLenOk hmCan) (hpnv.trans hmNv.symm)
  have hMulZ : mpolyMul (mpolyMonomial nv c μ) (mpolyZero nv) = mpolyZero nv := by
    have hz : mpolyZero nv = mpolyZero (mpolyMonomial nv c μ).nvars := by rw [hmNv]
    rw [hz, mpolyMul_zero (bmCanonLenOk hmCan), hmNv]
  rw [hStep _ hlc1.1 hlc1.2]
  apply mpolyIsCanonical_ext
    (mpolyMul_isCanonical (bmCanonLenOk hmCan) (bmCanonLenOk hlc1.2) (hmNv.trans hlc1.1.symm))
    hlc2.2 (hmNv.trans hlc2.1.symm)
  intro e
  clear hlc1 hlc2
  induction qs generalizing gs with
  | nil => cases gs <;> simp [gbLinearComb, hMulZ]
  | cons q qt ih =>
    cases gs with
    | nil => simp [gbLinearComb, hMulZ]
    | cons g gt =>
      have hq0 := hqs q (List.Mem.head _)
      have hg0 := hgs g (List.Mem.head _)
      have hqt := fun x hx => hqs x (List.Mem.tail _ hx)
      have hgt := fun x hx => hgs x (List.Mem.tail _ hx)
      have hqm0 : (gbMulTerm c μ q).nvars = nv ∧ mpolyIsCanonical (gbMulTerm c μ q) :=
        ⟨hq0.1, gbMulTerm_isCanonical c μ q (hμ.trans hq0.1.symm) hq0.2⟩
      have hqmt : ∀ x ∈ qt.map (gbMulTerm c μ), x.nvars = nv ∧ mpolyIsCanonical x :=
        fun x hx => hqm x (List.Mem.tail _ hx)
      have hqgCan := mpolyMul_isCanonical (bmCanonLenOk hq0.2) (bmCanonLenOk hg0.2)
        (hq0.1.trans hg0.1.symm)
      have hlcT := gbLinearComb_isCanonical nv qt gt hqt hgt
      rw [gbLinearComb_cons nv q g qt gt hq0 hg0 hqt hgt, List.map_cons,
        gbLinearComb_cons nv (gbMulTerm c μ q) g _ gt hqm0 hg0 hqmt hgt,
        mpolyMul_add (bmCanonLenOk hmCan) (bmCanonLenOk hqgCan) (bmCanonLenOk hlcT.2)
          (hmNv.trans hq0.1.symm) (hq0.1.trans hlcT.1.symm),
        mpolyCoeffAt_add, mpolyCoeffAt_add, ih hqt hgt hqmt]
      congr 1
      rw [hStep q hq0.1 hq0.2,
        mpolyMul_assoc (bmCanonLenOk hmCan) (bmCanonLenOk hq0.2) (bmCanonLenOk hg0.2)
          (hmNv.trans hq0.1.symm) (hq0.1.trans hg0.1.symm)]

theorem gbLinearComb_map_scale {nv : Nat} (c : Int) {qs gs : List FmpzMpoly}
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbScale c (gbLinearComb nv qs gs) = gbLinearComb nv (qs.map (gbScale c)) gs := by
  have h0 : ∀ p : FmpzMpoly, p.nvars = nv → mpolyIsCanonical p →
      gbScale c p = gbMulTerm c (List.replicate nv 0) p := by
    intro p hpnv hpcan
    apply mpolyIsCanonical_ext (gbScale_isCanonical c p hpcan)
      (gbMulTerm_isCanonical c (List.replicate nv 0) p (by simp [hpnv]) hpcan) rfl
    intro e
    rw [gbScale_eq_mpolyScale, gbMulTerm_eq_mpolyMulTerm,
      mpolyScale_eq_mul_const c (bmCanonLenOk hpcan),
      mpolyMulTerm_eq_mul c (bmCanonLenOk hpcan) (by simp [hpnv])]
    have hmc : mpolyMonomial p.nvars c (List.replicate nv 0) = mpolyConst p.nvars c := by
      rw [hpnv]; rfl
    rw [hmc, mpolyMul_comm (bmCanonLenOk hpcan) (bmCanonLenOk (mpolyConst_isCanonical p.nvars c))
      (bmConst_nvars p.nvars c).symm]
  have hlc := gbLinearComb_isCanonical nv qs gs hqs hgs
  rw [h0 _ hlc.1 hlc.2, gbLinearComb_map_mulTerm c (by simp) hqs hgs]
  congr 1
  apply List.map_congr_left
  intro q hq; exact (h0 q (hqs q hq).1 (hqs q hq).2).symm

theorem gbLinearComb_zipWith_add_eq (nv : Nat) (q1 q2 gs : List FmpzMpoly)
    (h1 : q1.length = gs.length) (h2 : q2.length = gs.length)
    (hq1 : ∀ q ∈ q1, q.nvars = nv ∧ mpolyIsCanonical q)
    (hq2 : ∀ q ∈ q2, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbLinearComb nv (List.zipWith mpolyAdd q1 q2) gs =
    mpolyAdd (gbLinearComb nv q1 gs) (gbLinearComb nv q2 gs) := by
  have hzw : ∀ q ∈ List.zipWith mpolyAdd q1 q2, q.nvars = nv ∧ mpolyIsCanonical q := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
    rw [List.length_zipWith, h1, h2, Nat.min_self] at hk
    rw [List.getElem_zipWith]
    have hx := hq1 (q1[k]'(by omega)) (List.getElem_mem _)
    have hy := hq2 (q2[k]'(by omega)) (List.getElem_mem _)
    exact ⟨hx.1, mpolyAdd_isCanonical (bmCanonLenOk hx.2) (bmCanonLenOk hy.2)
      (hx.1.trans hy.1.symm)⟩
  have hlc := gbLinearComb_isCanonical nv _ gs hzw hgs
  have hlc1 := gbLinearComb_isCanonical nv q1 gs hq1 hgs
  have hlc2 := gbLinearComb_isCanonical nv q2 gs hq2 hgs
  apply mpolyIsCanonical_ext hlc.2
    (mpolyAdd_isCanonical (bmCanonLenOk hlc1.2) (bmCanonLenOk hlc2.2) (hlc1.1.trans hlc2.1.symm))
    (hlc.1.trans hlc1.1.symm)
  intro e
  rw [mpolyCoeffAt_add, gbLinearComb_coeffAt, gbLinearComb_coeffAt, gbLinearComb_coeffAt]
  clear hlc hlc1 hlc2 hzw
  induction gs generalizing q1 q2 with
  | nil =>
    cases q1 with
    | nil => cases q2 with | nil => rfl | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | cons g gt ih =>
    cases q1 with
    | nil => simp at h1
    | cons a as =>
      cases q2 with
      | nil => simp at h2
      | cons b bs =>
        have ha := hq1 a (List.Mem.head _)
        have hb := hq2 b (List.Mem.head _)
        have hg := hgs g (List.Mem.head _)
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.foldl_cons, Int.zero_add]
        have hs0 := foldl_int_shift (fun p : FmpzMpoly × FmpzMpoly =>
          mpolyCoeffAt (mpolyMul p.1 p.2) e)
        rw [hs0 ((List.zipWith mpolyAdd as bs).zip gt), hs0 (as.zip gt), hs0 (bs.zip gt),
          mpolyAdd_mul (bmCanonLenOk ha.2) (bmCanonLenOk hb.2) (bmCanonLenOk hg.2)
            (ha.1.trans hb.1.symm) (hb.1.trans hg.1.symm),
          mpolyCoeffAt_add, ih as bs (Nat.succ.inj h1) (Nat.succ.inj h2)
            (fun x hx => hq1 x (List.Mem.tail _ hx))
            (fun x hx => hq2 x (List.Mem.tail _ hx))
            (fun x hx => hgs x (List.Mem.tail _ hx))]
        omega

/-! ## 3. `PairStrictStdRep`, Buchberger's First Criterion, & Division Bridges -/

/-- Pairwise strict standard representation predicate for critical pair `(G[i], G[j])`:
`S(g_i, g_j)` admits an exact `SPolyCert` strictly below `γ = lcm(lm(g_i), lm(g_j))`. -/
@[expose] def PairStrictStdRep (G : List FmpzMpoly) (nv i j : Nat) : Prop :=
  ∃ (d : Int) (qs : List FmpzMpoly), SPolyCert.Valid G nv ⟨i, j, d, qs⟩

theorem mpolySPoly_nvars {g h : FmpzMpoly} : (mpolySPoly g h).nvars = g.nvars := by
  unfold mpolySPoly
  cases g.terms with
  | nil => rfl
  | cons _ _ => cases h.terms <;> rfl

theorem mpolySPoly_isCanonical {g h : FmpzMpoly}
    (hg : mpolyIsCanonical g) (hh : mpolyIsCanonical h) (hnv : g.nvars = h.nvars) :
    mpolyIsCanonical (mpolySPoly g h) := by
  unfold mpolySPoly
  cases hgt : g.terms with
  | nil => exact mpolyZero_isCanonical g.nvars
  | cons ltg rg =>
    cases hht : h.terms with
    | nil => exact mpolyZero_isCanonical g.nvars
    | cons lth rh =>
      have hgL : ltg.exp.length = g.nvars := (hg.1 ltg (by rw [hgt]; exact List.Mem.head _)).2
      have hhL : lth.exp.length = g.nvars :=
        (hh.1 lth (by rw [hht]; exact List.Mem.head _)).2.trans hnv.symm
      have hγL : (mpolyExpLcm ltg.exp lth.exp).length = g.nvars := by
        rw [mpolyExpLcm_length _ _ (hgL.trans hhL.symm), hgL]
      let γ := mpolyExpLcm ltg.exp lth.exp
      have ht1 := gbMulTerm_isCanonical lth.coeff (mpolyExpSub γ ltg.exp)
        g (by rw [mpolyExpSub_length _ _ (hγL.trans hgL.symm), hγL]) hg
      have ht2 := gbMulTerm_isCanonical ltg.coeff (mpolyExpSub γ lth.exp)
        h (by rw [mpolyExpSub_length _ _ (hγL.trans hhL.symm), hγL, hnv]) hh
      exact mpolySub_isCanonical (bmCanonLenOk ht1) (bmCanonLenOk ht2) hnv

theorem mpolySPoly_leadLt {g h : FmpzMpoly} {ltg lth : MpolyTerm} {rg rh : List MpolyTerm}
    (hg : mpolyIsCanonical g) (hh : mpolyIsCanonical h) (hnv : g.nvars = h.nvars)
    (hgt : g.terms = ltg :: rg) (hht : h.terms = lth :: rh) :
    mpolyLeadLt (mpolyExpLcm ltg.exp lth.exp) (mpolySPoly g h) := by
  have hcg : ltg.coeff ≠ 0 := (hg.1 ltg (by rw [hgt]; exact List.Mem.head _)).1
  have hch : lth.coeff ≠ 0 := (hh.1 lth (by rw [hht]; exact List.Mem.head _)).1
  have hgL : ltg.exp.length = g.nvars := (hg.1 ltg (by rw [hgt]; exact List.Mem.head _)).2
  have hhL : lth.exp.length = g.nvars :=
    (hh.1 lth (by rw [hht]; exact List.Mem.head _)).2.trans hnv.symm
  let γ := mpolyExpLcm ltg.exp lth.exp
  have hγL : γ.length = g.nvars := by
    rw [mpolyExpLcm_length _ _ (hgL.trans hhL.symm), hgL]
  have he1L : (mpolyExpSub γ ltg.exp).length = g.nvars := by
    rw [mpolyExpSub_length _ _ (hγL.trans hgL.symm), hγL]
  have he2L : (mpolyExpSub γ lth.exp).length = h.nvars := by
    rw [mpolyExpSub_length _ _ (hγL.trans hhL.symm), hγL, hnv]
  have ht1Dir : gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) g =
      ⟨g.nvars, g.terms.map fun t =>
        ⟨t.coeff * lth.coeff, mpolyExpAdd t.exp (mpolyExpSub γ ltg.exp)⟩⟩ := by
    rw [gbMulTerm_eq_mpolyMulTerm]; exact mpolyMulTerm_direct hg hch he1L
  have ht2Dir : gbMulTerm ltg.coeff (mpolyExpSub γ lth.exp) h =
      ⟨h.nvars, h.terms.map fun t =>
        ⟨t.coeff * ltg.coeff, mpolyExpAdd t.exp (mpolyExpSub γ lth.exp)⟩⟩ := by
    rw [gbMulTerm_eq_mpolyMulTerm]; exact mpolyMulTerm_direct hh hcg he2L
  have ha1 : mpolyExpAdd ltg.exp (mpolyExpSub γ ltg.exp) = γ := by
    rw [mpolyExpAdd_comm]; exact mpolyExpAdd_sub_lcm_left ltg.exp lth.exp (hgL.trans hhL.symm)
  have ha2 : mpolyExpAdd lth.exp (mpolyExpSub γ lth.exp) = γ := by
    rw [mpolyExpAdd_comm]; exact mpolyExpAdd_sub_lcm_right ltg.exp lth.exp (hgL.trans hhL.symm)
  have ht1Lead : (gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) g).terms =
      ⟨ltg.coeff * lth.coeff, γ⟩ ::
        (rg.map fun t => ⟨t.coeff * lth.coeff, mpolyExpAdd t.exp (mpolyExpSub γ ltg.exp)⟩) := by
    rw [ht1Dir, hgt]; simp only [List.map_cons, ha1]
  have ht2Lead : (gbMulTerm ltg.coeff (mpolyExpSub γ lth.exp) h).terms =
      ⟨ltg.coeff * lth.coeff, γ⟩ ::
        (rh.map fun t => ⟨t.coeff * ltg.coeff, mpolyExpAdd t.exp (mpolyExpSub γ lth.exp)⟩) := by
    rw [ht2Dir, hht]; simp only [List.map_cons, Int.mul_comm lth.coeff ltg.coeff, ha2]
  have hsub := mpolySub_cancel_lead
    (gbMulTerm_isCanonical lth.coeff _ g he1L hg)
    (gbMulTerm_isCanonical ltg.coeff _ h he2L hh) hnv ht1Lead ht2Lead
  unfold mpolySPoly mpolyLeadLt
  rw [hgt, hht]
  cases hs : (mpolySub (gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) g)
      (gbMulTerm ltg.coeff (mpolyExpSub γ lth.exp) h)).terms with
  | nil => trivial
  | cons lt _ => exact hsub lt (by rw [hs]; exact List.Mem.head _)

private theorem disjoint_spoly_eq {nv : Nat} {gi gj : FmpzMpoly}
    {lti ltj : MpolyTerm} {ri rj : List MpolyTerm}
    (hgi : gi.nvars = nv ∧ mpolyIsCanonical gi) (hgj : gj.nvars = nv ∧ mpolyIsCanonical gj)
    (hgiT : gi.terms = lti :: ri) (hgjT : gj.terms = ltj :: rj)
    (hdisj : mpolyExpDisjoint lti.exp ltj.exp = true) :
    let ti : FmpzMpoly := ⟨nv, ri⟩
    let tj : FmpzMpoly := ⟨nv, rj⟩
    mpolySPoly gi gj = mpolyAdd (mpolyMul (mpolyNeg tj) gi) (mpolyMul ti gj) := by
  intro ti tj
  have hltiLen : lti.exp.length = nv :=
    (hgi.2.1 lti (by rw [hgiT]; exact List.Mem.head _)).2.trans hgi.1
  have hltjLen : ltj.exp.length = nv :=
    (hgj.2.1 ltj (by rw [hgjT]; exact List.Mem.head _)).2.trans hgj.1
  have hγEq : mpolyExpLcm lti.exp ltj.exp = mpolyExpAdd lti.exp ltj.exp :=
    mpolyExpDisjoint_lcm_eq_add _ _ hdisj
  have hsubI : mpolyExpSub (mpolyExpLcm lti.exp ltj.exp) lti.exp = ltj.exp := by
    rw [hγEq]; exact mpolyExpSub_add_cancel_left (hltiLen.trans hltjLen.symm)
  have hsubJ : mpolyExpSub (mpolyExpLcm lti.exp ltj.exp) ltj.exp = lti.exp := by
    rw [hγEq]; exact mpolyExpSub_add_cancel_right (hltiLen.trans hltjLen.symm)
  have htiCan : mpolyIsCanonical ti :=
    ⟨fun t ht => let h := hgi.2.1 t (by rw [hgiT]; exact List.Mem.tail _ ht);
      ⟨h.1, h.2.trans hgi.1⟩, mpolyTermsSorted_tail (hgiT ▸ hgi.2.2)⟩
  have htjCan : mpolyIsCanonical tj :=
    ⟨fun t ht => let h := hgj.2.1 t (by rw [hgjT]; exact List.Mem.tail _ ht);
      ⟨h.1, h.2.trans hgj.1⟩, mpolyTermsSorted_tail (hgjT ▸ hgj.2.2)⟩
  have hntjCan := mpolyNeg_isCanonical (bmCanonLenOk htjCan)
  have hmi := mpolyMonomial_isCanonical lti.coeff hltiLen
  have hmj := mpolyMonomial_isCanonical ltj.coeff hltjLen
  have hgiSplit : gi = mpolyAdd (mpolyMonomial nv lti.coeff lti.exp) ti := by
    apply mpolyIsCanonical_ext hgi.2
      (mpolyAdd_isCanonical (bmCanonLenOk hmi) (bmCanonLenOk htiCan) (bmMonomial_nvars ..))
      (hgi.1.trans (bmMonomial_nvars ..).symm)
    intro e
    have hci : lti.coeff ≠ 0 := (hgi.2.1 lti (by rw [hgiT]; exact List.Mem.head _)).1
    rw [mpolyCoeffAt_add]; unfold mpolyCoeffAt mpolyMonomial
    simp only [hci, ↓reduceIte, hgiT, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil, Int.add_zero]
    rfl
  have hgjSplit : gj = mpolyAdd (mpolyMonomial nv ltj.coeff ltj.exp) tj := by
    apply mpolyIsCanonical_ext hgj.2
      (mpolyAdd_isCanonical (bmCanonLenOk hmj) (bmCanonLenOk htjCan) (bmMonomial_nvars ..))
      (hgj.1.trans (bmMonomial_nvars ..).symm)
    intro e
    have hcj : ltj.coeff ≠ 0 := (hgj.2.1 ltj (by rw [hgjT]; exact List.Mem.head _)).1
    rw [mpolyCoeffAt_add]; unfold mpolyCoeffAt mpolyMonomial
    simp only [hcj, ↓reduceIte, hgjT, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil, Int.add_zero]
    rfl
  have hspEq : mpolySPoly gi gj =
      mpolySub (mpolyMul (mpolyMonomial nv ltj.coeff ltj.exp) gi)
        (mpolyMul (mpolyMonomial nv lti.coeff lti.exp) gj) := by
    unfold mpolySPoly; rw [hgiT, hgjT]; dsimp only
    rw [hsubI, hsubJ, gbMulTerm_eq_mpolyMulTerm, gbMulTerm_eq_mpolyMulTerm,
      mpolyMulTerm_eq_mul ltj.coeff (bmCanonLenOk hgi.2) (hltjLen.trans hgi.1.symm),
      mpolyMulTerm_eq_mul lti.coeff (bmCanonLenOk hgj.2) (hltiLen.trans hgj.1.symm),
      hgi.1, hgj.1,
      mpolyMul_comm (bmCanonLenOk hgi.2) (bmCanonLenOk hmj)
        (hgi.1.trans (bmMonomial_nvars ..).symm),
      mpolyMul_comm (bmCanonLenOk hgj.2) (bmCanonLenOk hmi)
        (hgj.1.trans (bmMonomial_nvars ..).symm)]
  have hLHS := mpolySub_isCanonical
    (bmCanonLenOk (mpolyMul_isCanonical (bmCanonLenOk hmj) (bmCanonLenOk hgi.2)
      ((bmMonomial_nvars ..).trans hgi.1.symm)))
    (bmCanonLenOk (mpolyMul_isCanonical (bmCanonLenOk hmi) (bmCanonLenOk hgj.2)
      ((bmMonomial_nvars ..).trans hgj.1.symm)))
    ((bmMonomial_nvars ..).trans (bmMonomial_nvars ..).symm)
  have hRHS := mpolyAdd_isCanonical
    (bmCanonLenOk (mpolyMul_isCanonical (bmCanonLenOk hntjCan) (bmCanonLenOk hgi.2) hgi.1.symm))
    (bmCanonLenOk (mpolyMul_isCanonical (bmCanonLenOk htiCan) (bmCanonLenOk hgj.2) hgj.1.symm))
    rfl
  rw [hspEq]
  apply mpolyIsCanonical_ext hLHS hRHS (bmMonomial_nvars ..)
  intro e
  have h1m : mpolyMul gj gi =
      mpolyAdd (mpolyMul (mpolyMonomial nv ltj.coeff ltj.exp) gi) (mpolyMul tj gi) := by
    rw [hgjSplit]
    exact mpolyAdd_mul (bmCanonLenOk hmj) (bmCanonLenOk htjCan)
      (bmCanonLenOk hgi.2) (bmMonomial_nvars ..) hgi.1.symm
  have h2m : mpolyMul gi gj =
      mpolyAdd (mpolyMul (mpolyMonomial nv lti.coeff lti.exp) gj) (mpolyMul ti gj) := by
    rw [hgiSplit]
    exact mpolyAdd_mul (bmCanonLenOk hmi) (bmCanonLenOk htiCan)
      (bmCanonLenOk hgj.2) (bmMonomial_nvars ..) hgj.1.symm
  have h1 := congrArg (fun p => mpolyCoeffAt p e) h1m
  have h2 := congrArg (fun p => mpolyCoeffAt p e) h2m
  rw [mpolyCoeffAt_add] at h1 h2
  have hcm := congrArg (fun p => mpolyCoeffAt p e)
    (mpolyMul_comm (bmCanonLenOk hgj.2) (bmCanonLenOk hgi.2) (hgj.1.trans hgi.1.symm))
  rw [mpolyNeg_mul (bmCanonLenOk htjCan) (bmCanonLenOk hgi.2) hgi.1.symm,
    mpolyCoeffAt_sub, mpolyCoeffAt_add, mpolyCoeffAt_neg]; omega

/-- **Buchberger's First Criterion (Coprime Leading Monomials):**
If `lm(G[i])` and `lm(G[j])` (`i ≠ j`) are disjoint, then `S(G[i], G[j]) = (-tail(G[j]))·G[i] +
tail(G[i])·G[j]` yields `PairStrictStdRep G nv i j`. -/
theorem pairStrictStdRep_of_disjoint (G : List FmpzMpoly) (nv i j : Nat)
    (hi : i < G.length) (hj : j < G.length) (hne : i ≠ j)
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g)
    {lti ltj : MpolyTerm}
    (hti : (G[i]'hi).terms.head? = some lti)
    (htj : (G[j]'hj).terms.head? = some ltj)
    (hdisj : mpolyExpDisjoint lti.exp ltj.exp = true) :
    PairStrictStdRep G nv i j := by
  let gi := G[i]'hi; let gj := G[j]'hj
  have hgi := hG gi (List.getElem_mem hi)
  have hgj := hG gj (List.getElem_mem hj)
  cases hgiT : gi.terms with
  | nil => rw [hgiT] at hti; cases hti
  | cons lti' ri =>
    cases hgjT : gj.terms with
    | nil => rw [hgjT] at htj; cases htj
    | cons ltj' rj =>
      rw [hgiT] at hti; cases hti; rw [hgjT] at htj; cases htj
      have hltiLen : lti.exp.length = nv :=
        (hgi.2.1 lti (by rw [hgiT]; exact List.Mem.head _)).2.trans hgi.1
      have hltjLen : ltj.exp.length = nv :=
        (hgj.2.1 ltj (by rw [hgjT]; exact List.Mem.head _)).2.trans hgj.1
      have hγEq : mpolyExpLcm lti.exp ltj.exp = mpolyExpAdd lti.exp ltj.exp :=
        mpolyExpDisjoint_lcm_eq_add _ _ hdisj
      let ti : FmpzMpoly := ⟨nv, ri⟩; let tj : FmpzMpoly := ⟨nv, rj⟩
      have htiCan : mpolyIsCanonical ti :=
        ⟨fun t ht => let h := hgi.2.1 t (by rw [hgiT]; exact List.Mem.tail _ ht);
          ⟨h.1, h.2.trans hgi.1⟩, mpolyTermsSorted_tail (hgiT ▸ hgi.2.2)⟩
      have htjCan : mpolyIsCanonical tj :=
        ⟨fun t ht => let h := hgj.2.1 t (by rw [hgjT]; exact List.Mem.tail _ ht);
          ⟨h.1, h.2.trans hgj.1⟩, mpolyTermsSorted_tail (hgjT ▸ hgj.2.2)⟩
      have hntjCan := mpolyNeg_isCanonical (bmCanonLenOk htjCan)
      have hntjNv : (mpolyNeg tj).nvars = nv := rfl
      let qs := List.zipWith mpolyAdd (gbUnitVec nv G.length i (mpolyNeg tj))
        (gbUnitVec nv G.length j ti)
      have hq1C := gbUnitVec_canon nv G.length i (val := mpolyNeg tj) ⟨hntjNv, hntjCan⟩
      have hq2C := gbUnitVec_canon nv G.length j (val := ti) ⟨rfl, htiCan⟩
      have hqsLen : qs.length = G.length := by simp [qs, gbUnitVec_length]
      have hqsCan : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q := by
        intro q hq
        rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
        rw [hqsLen] at hk; rw [List.getElem_zipWith]
        have hx := hq1C _ (List.getElem_mem (n := k) (by rw [gbUnitVec_length]; exact hk))
        have hy := hq2C _ (List.getElem_mem (n := k) (by rw [gbUnitVec_length]; exact hk))
        exact ⟨hx.1, mpolyAdd_isCanonical (bmCanonLenOk hx.2) (bmCanonLenOk hy.2)
          (hx.1.trans hy.1.symm)⟩
      refine ⟨1, qs, ?_⟩
      simp only [SPolyCert.Valid, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      change match gi.terms, gj.terms with | _ :: _, _ :: _ => _ | _, _ => _
      rw [hgiT, hgjT]
      refine ⟨by decide, hqsLen, hqsCan, ?_, ?_⟩
      · have hspCan := mpolySPoly_isCanonical hgi.2 hgj.2 (hgi.1.trans hgj.1.symm)
        rw [bmScale_one hspCan,
          gbLinearComb_zipWith_add_eq nv _ _ G (gbUnitVec_length ..) (gbUnitVec_length ..)
            hq1C hq2C hG,
          gbLinearComb_unitVec hi ⟨hntjNv, hntjCan⟩ hG,
          gbLinearComb_unitVec hj ⟨rfl, htiCan⟩ hG]
        exact disjoint_spoly_eq hgi hgj hgiT hgjT hdisj
      · intro p hp
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.length_zip, hqsLen, Nat.min_self] at hk
        simp only [List.getElem_zip]; dsimp only [qs]; rw [List.getElem_zipWith]
        by_cases hki : i = k
        · subst hki
          rw [gbUnitVec_getElem_self hk, gbUnitVec_getElem_ne hk hne.symm, bmAddZero hntjNv hntjCan]
          change mpolyLeadLt (mpolyExpLcm lti.exp ltj.exp) (mpolyMul (mpolyNeg tj) gi)
          rw [mpolyNeg_mul (bmCanonLenOk htjCan) (bmCanonLenOk hgi.2) hgi.1.symm]
          apply mpolyLeadLt_neg
            (mpolyMul_isCanonical (bmCanonLenOk htjCan) (bmCanonLenOk hgi.2) hgi.1.symm)
          cases hrj : rj with
          | nil =>
            have h0 : tj = mpolyZero nv := bmEqZero_of_terms_nil rfl (by simp [tj, hrj])
            rw [h0, ← hgi.1, mpolyZero_mul (bmCanonLenOk hgi.2)]; trivial
          | cons t1 r1 =>
            have htjT : tj.terms = t1 :: r1 := by simp [tj, hrj]
            obtain ⟨r', hr'⟩ := mpolyMul_lead_term htjCan hgi.2 hgi.1.symm htjT hgiT
            simp only [mpolyLeadLt, hr', hγEq]
            have hlt1 : mpolyExpCmp t1.exp ltj.exp = .lt :=
              (mpolyExpCmp_gt_iff_lt _ _).mp
                (mpolyTermsSorted_head_gt (hgjT ▸ hgj.2.2) t1 (by rw [hrj]; exact List.Mem.head _))
            have ht1Len : t1.exp.length = nv :=
              (htjCan.1 t1 (by rw [htjT]; exact List.Mem.head _)).2
            rw [mpolyExpAdd_comm lti.exp ltj.exp,
              mpolyExpCmp_add_right (ht1Len.trans hltiLen.symm) (hltjLen.trans hltiLen.symm)]
            exact hlt1
        · by_cases hkj : j = k
          · subst hkj
            rw [gbUnitVec_getElem_ne hk hki, gbUnitVec_getElem_self hk, bmZeroAdd rfl htiCan]
            change mpolyLeadLt (mpolyExpLcm lti.exp ltj.exp) (mpolyMul ti gj)
            cases hri : ri with
            | nil =>
              have h0 : ti = mpolyZero nv := bmEqZero_of_terms_nil rfl (by simp [ti, hri])
              rw [h0, ← hgj.1, mpolyZero_mul (bmCanonLenOk hgj.2)]; trivial
            | cons t1 r1 =>
              have htiT : ti.terms = t1 :: r1 := by simp [ti, hri]
              obtain ⟨r', hr'⟩ := mpolyMul_lead_term htiCan hgj.2 hgj.1.symm htiT hgjT
              simp only [mpolyLeadLt, hr', hγEq]
              have hlt1 : mpolyExpCmp t1.exp lti.exp = .lt :=
                (mpolyExpCmp_gt_iff_lt _ _).mp
                  (mpolyTermsSorted_head_gt (hgiT ▸ hgi.2.2) t1
                    (by rw [hri]; exact List.Mem.head _))
              have ht1Len : t1.exp.length = nv :=
                (htiCan.1 t1 (by rw [htiT]; exact List.Mem.head _)).2
              rw [mpolyExpCmp_add_right (ht1Len.trans hltjLen.symm) (hltiLen.trans hltjLen.symm)]
              exact hlt1
          · rw [gbUnitVec_getElem_ne hk hki, gbUnitVec_getElem_ne hk hkj,
              bmAddZero (nv := nv) (p := mpolyZero nv) rfl (mpolyZero_isCanonical nv)]
            have hgK := hG (G[k]'hk) (List.getElem_mem hk)
            rw [← hgK.1, mpolyZero_mul (bmCanonLenOk hgK.2)]; trivial

/-- If `mpolySPoly G[i] G[j]` is zero, then `PairStrictStdRep G nv i j` holds trivially. -/
theorem pairStrictStdRep_of_spoly_zero (G : List FmpzMpoly) (nv i j : Nat)
    (hi : i < G.length) (hj : j < G.length)
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g)
    (hSpZ : (mpolySPoly (G[i]'hi) (G[j]'hj)).terms = []) :
    PairStrictStdRep G nv i j := by
  refine ⟨1, List.replicate G.length (mpolyZero nv), ?_⟩
  simp only [SPolyCert.Valid, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  cases hgi : (G[i]'hi).terms with
  | nil => trivial
  | cons lti _ =>
    cases hgj : (G[j]'hj).terms with
    | nil => trivial
    | cons ltj _ =>
      have hgiNv := (hG _ (List.getElem_mem hi)).1
      have hspEq : mpolySPoly (G[i]'hi) (G[j]'hj) = mpolyZero nv :=
        bmEqZero_of_terms_nil (mpolySPoly_nvars.trans hgiNv) hSpZ
      refine ⟨by decide, by simp, fun q hq => by
        rw [List.eq_of_mem_replicate hq]; exact ⟨rfl, mpolyZero_isCanonical nv⟩, ?_, ?_⟩
      · rw [hspEq, gbLinearComb_replicate_zero_eq nv G hG]; rfl
      · intro p hp
        have h1 := List.eq_of_mem_replicate (List.of_mem_zip hp).1
        have h2 := hG p.2 (List.of_mem_zip hp).2
        rw [h1, ← h2.1, mpolyZero_mul (bmCanonLenOk h2.2)]; trivial

/-- If `fmpzMpolyDivremIdealQSpec` returns remainder `0` on `S(G[i], G[j])` modulo a prefix
`G.take k`, then `PairStrictStdRep G nv i j` holds. -/
theorem divrem_zero_pairStrictStdRep (G : List FmpzMpoly) (nv i j k : Nat)
    (hi : i < G.length) (hj : j < G.length) (hk : k ≤ G.length)
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g)
    {d : Int} {Qs : List FmpzMpoly}
    (hDiv : mpolyDivremIdealQSpec d Qs (mpolyZero nv) (mpolySPoly (G[i]'hi) (G[j]'hj)) (G.take k))
    (hLead : ∀ lts, (mpolySPoly (G[i]'hi) (G[j]'hj)).terms.head? = some lts →
      ∀ p ∈ Qs.zip (G.take k), mpolyLeadLe lts.exp (mpolyMul p.1 p.2)) :
    PairStrictStdRep G nv i j := by
  cases hspT : (mpolySPoly (G[i]'hi) (G[j]'hj)).terms with
  | nil => exact pairStrictStdRep_of_spoly_zero G nv i j hi hj hG hspT
  | cons lts rts =>
    obtain ⟨hd, hQsLen, _, _, hQsCan, _, hEq⟩ := hDiv
    have hgi := hG (G[i]'hi) (List.getElem_mem hi)
    have hgj := hG (G[j]'hj) (List.getElem_mem hj)
    have hSpNv : (mpolySPoly (G[i]'hi) (G[j]'hj)).nvars = nv := mpolySPoly_nvars.trans hgi.1
    have hQsCan' : ∀ q ∈ Qs, q.nvars = nv ∧ mpolyIsCanonical q := by
      intro q hq; have h := hQsCan q hq; exact ⟨h.1.trans hSpNv, h.2⟩
    have hTkCan : ∀ g ∈ G.take k, g.nvars = nv ∧ mpolyIsCanonical g :=
      fun g hg => hG g (List.mem_of_mem_take hg)
    have hDrCan : ∀ g ∈ G.drop k, g.nvars = nv ∧ mpolyIsCanonical g :=
      fun g hg => hG g (List.mem_of_mem_drop hg)
    let qs' := Qs ++ List.replicate (G.drop k).length (mpolyZero nv)
    have hqs'Len : qs'.length = G.length := by
      simp [qs', hQsLen, List.length_take, List.length_drop]; omega
    have hqs'Can : ∀ q ∈ qs', q.nvars = nv ∧ mpolyIsCanonical q := by
      intro q hq; rcases List.mem_append.mp hq with hq | hq
      · exact hQsCan' q hq
      · rw [List.eq_of_mem_replicate hq]; exact ⟨rfl, mpolyZero_isCanonical nv⟩
    refine ⟨d, qs', ?_⟩
    simp only [SPolyCert.Valid, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    cases hgiT : (G[i]'hi).terms with
    | nil => trivial
    | cons lti ri =>
      cases hgjT : (G[j]'hj).terms with
      | nil => trivial
      | cons ltj rj =>
        refine ⟨hd, hqs'Len, hqs'Can, ?_, ?_⟩
        · have hlc := gbLinearComb_isCanonical nv Qs (G.take k) hQsCan' hTkCan
          have hEq' : gbScale d (mpolySPoly (G[i]'hi) (G[j]'hj)) =
              gbLinearComb nv Qs (G.take k) := by
            rw [hSpNv, bmAddZero hlc.1 hlc.2] at hEq; exact hEq
          have hApp := gbLinearComb_append_zeros nv Qs (G.take k) (G.drop k) hQsLen hQsCan'
            hTkCan hDrCan
          rw [List.take_append_drop k G] at hApp
          exact hEq'.trans hApp.symm
        · have hSpLt := mpolySPoly_leadLt hgi.2 hgj.2 (hgi.1.trans hgj.1.symm) hgiT hgjT
          have hltsLt : mpolyExpCmp lts.exp (mpolyExpLcm lti.exp ltj.exp) = .lt := by
            simp only [mpolyLeadLt, hspT] at hSpLt; exact hSpLt
          have hLeadS := hLead lts (by rw [hspT]; rfl)
          intro p hp
          have hp' : p ∈ qs'.zip (G.take k ++ G.drop k) := by rwa [List.take_append_drop k G]
          rw [List.zip_append hQsLen] at hp'
          rcases List.mem_append.mp hp' with hp1 | hp2
          · exact mpolyLeadLt_of_leadLe_lt (hLeadS p hp1) hltsLt
          · have h1 := List.eq_of_mem_replicate (List.of_mem_zip hp2).1
            have h2 := hDrCan p.2 (List.of_mem_zip hp2).2
            rw [h1, ← h2.1, mpolyZero_mul (bmCanonLenOk h2.2)]; trivial

/-- If dividing `S(G[i], G[j])` by `G` yields remainder `Rem = gbScale kp P'`, then appending `P'`
to `G` satisfies `PairStrictStdRep (G ++ [P']) nv i j`. -/
theorem divrem_append_pairStrictStdRep (G : List FmpzMpoly) (nv i j : Nat)
    (hi : i < G.length) (hj : j < G.length)
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g)
    {d kp : Int} {Qs : List FmpzMpoly} {Rem P' : FmpzMpoly}
    (hP'Nv : P'.nvars = nv) (hP'Can : mpolyIsCanonical P')
    (hkpEq : gbScale kp P' = Rem)
    (hDiv : mpolyDivremIdealQSpec d Qs Rem (mpolySPoly (G[i]'hi) (G[j]'hj)) G)
    (hLead : ∀ lts, (mpolySPoly (G[i]'hi) (G[j]'hj)).terms.head? = some lts →
      ∀ p ∈ Qs.zip G, mpolyLeadLe lts.exp (mpolyMul p.1 p.2)) :
    PairStrictStdRep (G ++ [P']) nv i j := by
  have hi' : i < (G ++ [P']).length := by simp; omega
  have hj' : j < (G ++ [P']).length := by simp; omega
  have hG' : ∀ g ∈ G ++ [P'], g.nvars = nv ∧ mpolyIsCanonical g := by
    intro g hg; rcases List.mem_append.mp hg with hg | hg
    · exact hG g hg
    · rw [List.mem_singleton.mp hg]; exact ⟨hP'Nv, hP'Can⟩
  cases hspT : (mpolySPoly (G[i]'hi) (G[j]'hj)).terms with
  | nil =>
    have hspZ' : (mpolySPoly ((G ++ [P'])[i]'hi') ((G ++ [P'])[j]'hj')).terms = [] := by
      simp [List.getElem_append_left hi, List.getElem_append_left hj, hspT]
    exact pairStrictStdRep_of_spoly_zero (G ++ [P']) nv i j hi' hj' hG' hspZ'
  | cons lts rts =>
    obtain ⟨hd, hQsLen, hRemNv, hRemCan, hQsCan, _, hEq⟩ := hDiv
    have hgi := hG (G[i]'hi) (List.getElem_mem hi)
    have hgj := hG (G[j]'hj) (List.getElem_mem hj)
    have hSpNv : (mpolySPoly (G[i]'hi) (G[j]'hj)).nvars = nv := mpolySPoly_nvars.trans hgi.1
    have hSpCan := mpolySPoly_isCanonical hgi.2 hgj.2 (hgi.1.trans hgj.1.symm)
    have hQsCan' : ∀ q ∈ Qs, q.nvars = nv ∧ mpolyIsCanonical q := by
      intro q hq; have h := hQsCan q hq; exact ⟨h.1.trans hSpNv, h.2⟩
    have hlc := gbLinearComb_isCanonical nv Qs G hQsCan' hG
    have hMulC : mpolyMul (mpolyConst nv kp) P' = Rem := by
      rw [← hkpEq, gbScale_eq_mpolyScale, mpolyScale_eq_mul_const kp (bmCanonLenOk hP'Can), hP'Nv]
    have hRemLe : mpolyLeadLe lts.exp Rem := by
      have hRemEq : Rem = mpolySub (gbScale d (mpolySPoly (G[i]'hi) (G[j]'hj)))
          (gbLinearComb nv Qs G) := by
        apply mpolyIsCanonical_ext hRemCan
          (mpolySub_isCanonical (bmCanonLenOk (gbScale_isCanonical d _ hSpCan))
            (bmCanonLenOk hlc.2) (hSpNv.trans hlc.1.symm)) hRemNv
        intro e
        have he := congrArg (fun p => mpolyCoeffAt p e) hEq
        rw [hSpNv, mpolyCoeffAt_add] at he; rw [mpolyCoeffAt_sub]; omega
      rw [hRemEq]
      exact mpolyLeadLe_sub (gbScale_isCanonical d _ hSpCan) hlc.2 (hSpNv.trans hlc.1.symm)
        (mpolyLeadLe_scale d hSpCan (mpolyLeadLe_self (by rw [hspT]; rfl)))
        (gbLinearComb_leadLe nv Qs G hQsCan' hG (hLead lts (by rw [hspT]; rfl)))
    let qs' := Qs ++ [mpolyConst nv kp]
    have hqs'Len : qs'.length = (G ++ [P']).length := by simp [qs', hQsLen]
    have hqs'Can : ∀ q ∈ qs', q.nvars = nv ∧ mpolyIsCanonical q := by
      intro q hq; rcases List.mem_append.mp hq with hq | hq
      · exact hQsCan' q hq
      · rw [List.mem_singleton.mp hq]; exact ⟨bmConst_nvars nv kp, mpolyConst_isCanonical nv kp⟩
    refine ⟨d, qs', ?_⟩
    simp only [SPolyCert.Valid, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
      List.getElem_append_left hi, List.getElem_append_left hj]
    cases hgiT : (G[i]'hi).terms with
    | nil => trivial
    | cons lti ri =>
      cases hgjT : (G[j]'hj).terms with
      | nil => trivial
      | cons ltj rj =>
        refine ⟨hd, hqs'Len, hqs'Can, ?_, ?_⟩
        · rw [gbLinearComb_append_one_eq nv Qs G (mpolyConst nv kp) P' hQsLen, hMulC,
            ← hSpNv, ← hEq]
        · have hSpLt := mpolySPoly_leadLt hgi.2 hgj.2 (hgi.1.trans hgj.1.symm) hgiT hgjT
          have hltsLt : mpolyExpCmp lts.exp (mpolyExpLcm lti.exp ltj.exp) = .lt := by
            simp only [mpolyLeadLt, hspT] at hSpLt; exact hSpLt
          have hLeadS := hLead lts (by rw [hspT]; rfl)
          intro p hp
          rw [List.zip_append hQsLen] at hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact mpolyLeadLt_of_leadLe_lt (hLeadS p hp1) hltsLt
          · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp2
            subst hp2; dsimp only; rw [hMulC]
            exact mpolyLeadLt_of_leadLe_lt hRemLe hltsLt

/-- Monotonicity of `PairStrictStdRep` under appending a canonical generator `h`. -/
theorem pairStrictStdRep_append (G : List FmpzMpoly) (nv i j : Nat) (h : FmpzMpoly)
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g)
    (hh : h.nvars = nv ∧ mpolyIsCanonical h)
    (hPair : PairStrictStdRep G nv i j) :
    PairStrictStdRep (G ++ [h]) nv i j := by
  obtain ⟨d, qs, hVal⟩ := hPair
  unfold SPolyCert.Valid at hVal
  cases hgi : G[i]? with
  | none => rw [hgi] at hVal; exact False.elim hVal
  | some gi =>
    cases hgj : G[j]? with
    | none => rw [hgi, hgj] at hVal; exact False.elim hVal
    | some gj =>
      have hi : i < G.length := Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgi; cases hgi
      have hj : j < G.length := Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgj; cases hgj
      have hgi' : (G ++ [h])[i]? = some gi := by rw [List.getElem?_append_left hi, hgi]
      have hgj' : (G ++ [h])[j]? = some gj := by rw [List.getElem?_append_left hj, hgj]
      simp only [hgi, hgj] at hVal
      cases hgiT : gi.terms with
      | nil => exact ⟨1, [], by simp only [SPolyCert.Valid, hgi', hgj', hgiT]⟩
      | cons lti ri =>
        cases hgjT : gj.terms with
        | nil => exact ⟨1, [], by simp only [SPolyCert.Valid, hgi', hgj', hgiT, hgjT]⟩
        | cons ltj rj =>
          simp only [hgiT, hgjT] at hVal
          obtain ⟨hd, hlen, hqsCan, hEq, hLt⟩ := hVal
          refine ⟨d, qs ++ [mpolyZero nv], ?_⟩
          simp only [SPolyCert.Valid, hgi', hgj', hgiT, hgjT]
          refine ⟨hd, by simp [hlen], ?_, ?_, ?_⟩
          · intro q hq; rcases List.mem_append.mp hq with hq | hq
            · exact hqsCan q hq
            · rw [List.mem_singleton.mp hq]; exact ⟨rfl, mpolyZero_isCanonical nv⟩
          · have hlc := gbLinearComb_isCanonical nv qs G hqsCan hG
            rw [gbLinearComb_append_one_eq nv qs G (mpolyZero nv) h hlen]
            have hzm : mpolyMul (mpolyZero nv) h = mpolyZero nv := by
              rw [← hh.1]; exact mpolyZero_mul (bmCanonLenOk hh.2)
            rw [hzm, bmAddZero hlc.1 hlc.2, hEq]
          · intro p hp
            rw [List.zip_append hlen] at hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hLt p hp1
            · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp2
              subst hp2; dsimp only
              have hzm : mpolyMul (mpolyZero nv) h = mpolyZero nv := by
                rw [← hh.1]; exact mpolyZero_mul (bmCanonLenOk hh.2)
              rw [hzm]; trivial

/-! ## 4. Buchberger's Criterion (`buchberger_criterion`) -/

private def mpolyHitsExp (e : MpolyExp) (p : FmpzMpoly) : Bool :=
  match p.terms with
  | [] => false
  | lt :: _ => decide (lt.exp = e)

private def countHits (e : MpolyExp) (qs gs : List FmpzMpoly) : Nat :=
  (qs.zip gs).countP (fun p => mpolyHitsExp e (mpolyMul p.1 p.2))

private theorem coeffAt_eq_zero_of_leadLe_not_hit {δ : MpolyExp} {p : FmpzMpoly}
    (hp : mpolyIsCanonical p) (hle : mpolyLeadLe δ p) (hno : mpolyHitsExp δ p = false) :
    mpolyCoeffAt p δ = 0 := by
  cases ht : p.terms with
  | nil => unfold mpolyCoeffAt; rw [ht]; rfl
  | cons lt rest =>
    simp only [mpolyLeadLe, ht] at hle
    simp only [mpolyHitsExp, ht, decide_eq_false_iff_not] at hno
    have hlt : mpolyExpCmp lt.exp δ = .lt := by
      cases hc : mpolyExpCmp lt.exp δ with
      | lt => rfl
      | eq => exact absurd ((mpolyExpCmp_eq_iff _ _).mp hc) hno
      | gt => exact absurd hc hle
    unfold mpolyCoeffAt; rw [ht]
    exact mpolyTermsCoeffAt_sorted_gt_zero (ht ▸ hp.2) ((mpolyExpCmp_gt_iff_lt _ _).mpr hlt)

private theorem exists_max_lead_below {nv : Nat} {δ : MpolyExp} {qs gs : List FmpzMpoly}
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g)
    (hlt : ∀ p ∈ qs.zip gs, mpolyLeadLt δ (mpolyMul p.1 p.2))
    (hne : ∃ p ∈ qs.zip gs, (mpolyMul p.1 p.2).terms ≠ []) :
    ∃ δ' : { e : MpolyExp // e.length = nv },
      mpolyExpCmp δ'.1 δ = .lt ∧
      ∀ p ∈ qs.zip gs, mpolyLeadLe δ'.1 (mpolyMul p.1 p.2) := by
  have haux : ∀ (l : List (FmpzMpoly × FmpzMpoly)),
      (∀ p ∈ l, p.1.nvars = nv ∧ mpolyIsCanonical p.1 ∧ p.2.nvars = nv ∧ mpolyIsCanonical p.2) →
      (∀ p ∈ l, mpolyLeadLt δ (mpolyMul p.1 p.2)) →
      (∃ p ∈ l, (mpolyMul p.1 p.2).terms ≠ []) →
      ∃ δ' : { e : MpolyExp // e.length = nv },
        mpolyExpCmp δ'.1 δ = .lt ∧ ∀ p ∈ l, mpolyLeadLe δ'.1 (mpolyMul p.1 p.2) := by
    intro l
    induction l with
    | nil => rintro _ _ ⟨_, h, _⟩; cases h
    | cons hd tl ih =>
      intro hok hltL hneL
      have hhd := hok hd (List.Mem.head _)
      have htl := fun p hp => hok p (List.Mem.tail _ hp)
      have hltT := fun p hp => hltL p (List.Mem.tail _ hp)
      have hcanHd := mpolyMul_isCanonical (bmCanonLenOk hhd.2.1) (bmCanonLenOk hhd.2.2.2)
        (hhd.1.trans hhd.2.2.1.symm)
      by_cases htlNe : ∃ p ∈ tl, (mpolyMul p.1 p.2).terms ≠ []
      · obtain ⟨δt, hδtLt, hδtLe⟩ := ih htl hltT htlNe
        cases hhdT : (mpolyMul hd.1 hd.2).terms with
        | nil =>
          refine ⟨δt, hδtLt, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp [mpolyLeadLe, hhdT]
          · exact hδtLe p hp'
        | cons lth _ =>
          have hltH : mpolyExpCmp lth.exp δ = .lt := by
            have h := hltL hd (List.Mem.head _); simp only [mpolyLeadLt, hhdT] at h; exact h
          have hlthLen : lth.exp.length = nv :=
            (hcanHd.1 lth (by rw [hhdT]; exact List.Mem.head _)).2.trans hhd.1
          cases hcmp : mpolyExpCmp lth.exp δt.1 with
          | gt =>
            refine ⟨⟨lth.exp, hlthLen⟩, hltH, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp [mpolyLeadLe, hhdT, mpolyExpCmp_refl]
            · exact mpolyLeadLe_trans (hδtLe p hp') (by
                rw [(mpolyExpCmp_lt_iff_gt _ _).mpr hcmp]; decide)
          | _ =>
            refine ⟨δt, hδtLt, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp [mpolyLeadLe, hhdT, hcmp]
            · exact hδtLe p hp'
      · obtain ⟨p0, hp0, hp0Ne⟩ := hneL
        rcases List.mem_cons.mp hp0 with hp0Eq | hp0T
        · have hhdNe : (mpolyMul hd.1 hd.2).terms ≠ [] := hp0Eq ▸ hp0Ne
          cases hhdT : (mpolyMul hd.1 hd.2).terms with
          | nil => exact absurd hhdT hhdNe
          | cons lth _ =>
            have hltH : mpolyExpCmp lth.exp δ = .lt := by
              have h := hltL hd (List.Mem.head _); simp only [mpolyLeadLt, hhdT] at h; exact h
            have hlthLen : lth.exp.length = nv :=
              (hcanHd.1 lth (by rw [hhdT]; exact List.Mem.head _)).2.trans hhd.1
            refine ⟨⟨lth.exp, hlthLen⟩, hltH, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp [mpolyLeadLe, hhdT, mpolyExpCmp_refl]
            · have hz : (mpolyMul p.1 p.2).terms = [] :=
                Classical.byContradiction fun hne' => htlNe ⟨p, hp', hne'⟩
              simp [mpolyLeadLe, hz]
        · exact absurd ⟨p0, hp0T, hp0Ne⟩ htlNe
  refine haux (qs.zip gs) (fun p hp => ?_) hlt hne
  have h1 := hqs p.1 (List.of_mem_zip hp).1
  have h2 := hgs p.2 (List.of_mem_zip hp).2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private theorem countHits_ne_one_of_coeffAt_zero {nv : Nat} {δ : MpolyExp}
    {qs gs : List FmpzMpoly}
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g)
    (hle : ∀ p ∈ qs.zip gs, mpolyLeadLe δ (mpolyMul p.1 p.2))
    (hz : mpolyCoeffAt (gbLinearComb nv qs gs) δ = 0) :
    countHits δ qs gs ≠ 1 := by
  intro h1
  rw [gbLinearComb_coeffAt] at hz
  have haux : ∀ (l : List (FmpzMpoly × FmpzMpoly)),
      (∀ p ∈ l, mpolyIsCanonical (mpolyMul p.1 p.2) ∧ mpolyLeadLe δ (mpolyMul p.1 p.2)) →
      l.countP (fun p => mpolyHitsExp δ (mpolyMul p.1 p.2)) = 1 →
      l.foldl (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) δ) 0 ≠ 0 := by
    intro l
    induction l with
    | nil => intro _ hc; simp at hc
    | cons hd tl ih =>
      intro hok hc
      have hhd := hok hd (List.Mem.head _)
      have htl := fun p hp => hok p (List.Mem.tail _ hp)
      simp only [List.countP_cons, List.foldl_cons, Int.zero_add] at hc ⊢
      rw [foldl_int_shift]
      cases hhit : mpolyHitsExp δ (mpolyMul hd.1 hd.2) with
      | false =>
        simp only [hhit] at hc
        rw [coeffAt_eq_zero_of_leadLe_not_hit hhd.1 hhd.2 hhit, Int.zero_add]
        exact ih htl hc
      | true =>
        simp only [hhit, ↓reduceIte] at hc
        have htlZero : tl.countP (fun p => mpolyHitsExp δ (mpolyMul p.1 p.2)) = 0 := by omega
        have htlSum : tl.foldl (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) δ) 0 = 0 := by
          apply foldl_int_zero_of_forall
          intro x hx
          have hno : mpolyHitsExp δ (mpolyMul x.1 x.2) = false := by
            have h := List.countP_eq_zero.mp htlZero x hx
            cases hm : mpolyHitsExp δ (mpolyMul x.1 x.2) <;> simp [hm] at h ⊢
          exact coeffAt_eq_zero_of_leadLe_not_hit (htl x hx).1 (htl x hx).2 hno
        rw [htlSum, Int.add_zero]
        cases hT : (mpolyMul hd.1 hd.2).terms with
        | nil => simp [mpolyHitsExp, hT] at hhit
        | cons lt _ =>
          simp only [mpolyHitsExp, hT, decide_eq_true_eq] at hhit
          rw [← hhit]
          unfold mpolyCoeffAt
          rw [hT, mpolyTermsCoeffAt_sorted_head (hT ▸ hhd.1.2)]
          exact (hhd.1.1 lt (by rw [hT]; exact List.Mem.head _)).1
  exact haux (qs.zip gs) (fun p hp =>
    let h1 := hqs p.1 (List.of_mem_zip hp).1
    let h2 := hgs p.2 (List.of_mem_zip hp).2
    ⟨mpolyMul_isCanonical (bmCanonLenOk h1.2) (bmCanonLenOk h2.2) (h1.1.trans h2.1.symm), hle p hp⟩)
    h1 hz

private theorem exists_two_hits_of_ge_two {δ : MpolyExp} {qs gs : List FmpzMpoly}
    (hlen : qs.length = gs.length) (hge : 2 ≤ countHits δ qs gs) :
    ∃ (i j : Nat) (hij : i < j) (hj : j < gs.length),
      mpolyHitsExp δ (mpolyMul (qs[i]'(by omega)) (gs[i]'(by omega))) = true ∧
      mpolyHitsExp δ (mpolyMul (qs[j]'(by omega)) (gs[j]'hj)) = true := by
  have haux : ∀ {α : Type} (P : α → Bool) (l : List α), 2 ≤ l.countP P →
      ∃ (i j : Nat) (hij : i < j) (hj : j < l.length),
        P (l[i]'(Nat.lt_trans hij hj)) = true ∧ P (l[j]'hj) = true := by
    intro α P l
    induction l with
    | nil => intro h; simp at h
    | cons x xs ih =>
      intro hc
      simp only [List.countP_cons] at hc
      cases hPx : P x with
      | false =>
        simp only [hPx] at hc
        obtain ⟨i, j, hij, hj, hiP, hjP⟩ := ih hc
        exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj, hiP, hjP⟩
      | true =>
        simp only [hPx, ↓reduceIte] at hc
        have hpos : 0 < xs.countP P := by omega
        obtain ⟨y, hyMem, hyP⟩ := List.countP_pos_iff.mp hpos
        obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hyMem
        exact ⟨0, j' + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj', hPx, hyP⟩
  obtain ⟨i, j, hij, hjZ, hiP, hjP⟩ := haux (fun p : FmpzMpoly × FmpzMpoly =>
    mpolyHitsExp δ (mpolyMul p.1 p.2)) (qs.zip gs) hge
  have hj : j < gs.length := by rw [List.length_zip, hlen, Nat.min_self] at hjZ; exact hjZ
  simp only [List.getElem_zip] at hiP hjP
  exact ⟨i, j, hij, hj, hiP, hjP⟩

private theorem countP_le_of_pointwise {α : Type} (P Q : α → Bool) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      (∀ (k : Nat) (h1 : k < l1.length) (h2 : k < l2.length),
        P (l1[k]'h1) = true → Q (l2[k]'h2) = true) →
      l1.countP P ≤ l2.countP Q
  | [], [], _, _ => Nat.le_refl 0
  | x :: xs, y :: ys, hlen, hm => by
    have hrest := countP_le_of_pointwise P Q xs ys (Nat.succ.inj hlen) (fun k hk1 hk2 =>
      hm (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
    cases hPx : P x <;> cases hQy : Q y
    · simp only [List.countP_cons, hPx, hQy]; exact hrest
    · simp [hPx, hQy]; omega
    · have h0 := hm 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hPx
      simp only [List.getElem_cons_zero, hQy] at h0; cases h0
    · simp [hPx, hQy]; omega
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

private theorem countP_lt_of_pointwise {α : Type} (P Q : α → Bool) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      (∀ (k : Nat) (h1 : k < l1.length) (h2 : k < l2.length),
        P (l1[k]'h1) = true → Q (l2[k]'h2) = true) →
      (∃ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length),
        P (l1[i]'h1) = false ∧ Q (l2[i]'h2) = true) →
      l1.countP P < l2.countP Q
  | [], [], _, _, ⟨_, h1, _, _, _⟩ => absurd h1 (Nat.not_lt_zero _)
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, b :: bs, hlen, hmono, ⟨i, h1, h2, hPi, hQi⟩ => by
    have hmTail := fun k hk1 hk2 => hmono (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hPi hQi
      have hrest := countP_le_of_pointwise P Q as bs (Nat.succ.inj hlen) hmTail
      simp [hPi, hQi]; omega
    | succ i' =>
      simp only [List.getElem_cons_succ] at hPi hQi
      have hltTail := countP_lt_of_pointwise P Q as bs (Nat.succ.inj hlen) hmTail
        ⟨i', Nat.lt_of_succ_lt_succ h1, Nat.lt_of_succ_lt_succ h2, hPi, hQi⟩
      cases hPa : P a <;> cases hQb : Q b
      · simp only [List.countP_cons, hPa, hQb]; exact hltTail
      · simp [hPa, hQb]; omega
      · have h0 := hmono 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hPa
        simp only [List.getElem_cons_zero, hQb] at h0; cases h0
      · simp [hPa, hQb]; omega

private theorem syzygy_mulTerm_scale_mulTerm {nv : Nat} (ds c1 c2 : Int)
    {e1 e2 : MpolyExp} {g : FmpzMpoly}
    (hgnv : g.nvars = nv) (hgcan : mpolyIsCanonical g)
    (he1 : e1.length = nv) (he2 : e2.length = nv) :
    gbMulTerm c1 e1 (gbScale ds (gbMulTerm c2 e2 g)) =
    mpolyMul (mpolyMonomial nv (ds * c1 * c2) (mpolyExpAdd e1 e2)) g := by
  have hg2 := gbMulTerm_isCanonical c2 e2 g (he2.trans hgnv.symm) hgcan
  have hgs2 := gbScale_isCanonical ds _ hg2
  have h12L : (mpolyExpAdd e1 e2).length = nv := by
    rw [mpolyExpAdd_length _ _ (he1.trans he2.symm), he1]
  have hm1C := mpolyMonomial_isCanonical c1 he1
  have hm2C := mpolyMonomial_isCanonical c2 he2
  have hcdC := mpolyConst_isCanonical nv ds
  have hm1 : mpolyMul (mpolyMonomial nv c1 e1) (mpolyConst nv ds) =
      mpolyMonomial nv (ds * c1) e1 := by
    apply mpolyIsCanonical_ext
      (mpolyMul_isCanonical (bmCanonLenOk hm1C) (bmCanonLenOk hcdC)
        ((bmMonomial_nvars ..).trans (bmConst_nvars ..).symm))
      (mpolyMonomial_isCanonical (ds * c1) he1)
      ((bmMonomial_nvars ..).trans (bmMonomial_nvars ..).symm)
    intro x
    have hsc := mpolyScale_eq_mul_const ds (bmCanonLenOk hm1C)
    rw [bmMonomial_nvars] at hsc
    rw [mpolyMul_comm (bmCanonLenOk hm1C) (bmCanonLenOk hcdC)
      ((bmMonomial_nvars ..).trans (bmConst_nvars ..).symm),
      ← hsc, mpolyCoeffAt_scale]
    by_cases hc1 : c1 = 0
    · subst hc1; simp [mpolyMonomial, mpolyCoeffAt, mpolyTermsCoeffAt_nil]
    · by_cases hds0 : ds * c1 = 0
      · rw [hds0]; simp [mpolyMonomial, mpolyCoeffAt, mpolyTermsCoeffAt_nil]
        have : ds = 0 := by
          rcases Int.mul_eq_zero.mp hds0 with h | h; exact h; exact absurd h hc1
        subst this; simp
      · simp only [mpolyMonomial, hc1, hds0, ↓reduceIte, mpolyCoeffAt,
          mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil, Int.add_zero]
        split <;> simp
  have hm2 : mpolyMul (mpolyMonomial nv (ds * c1) e1) (mpolyMonomial nv c2 e2) =
      mpolyMonomial nv (ds * c1 * c2) (mpolyExpAdd e1 e2) := by
    apply mpolyIsCanonical_ext
      (mpolyMul_isCanonical (bmCanonLenOk (mpolyMonomial_isCanonical _ he1))
        (bmCanonLenOk hm2C) ((bmMonomial_nvars ..).trans (bmMonomial_nvars ..).symm))
      (mpolyMonomial_isCanonical _ h12L)
      ((bmMonomial_nvars ..).trans (bmMonomial_nvars ..).symm)
    intro x
    rw [mpolyCoeffAt_mul]
    by_cases h1 : ds * c1 = 0
    · rw [h1, Int.zero_mul]; simp [mpolyMonomial, mpolyProdCoeffAt, mpolyCoeffAt]
    · by_cases h2 : c2 = 0
      · subst h2; simp [mpolyMonomial, h1, mpolyProdCoeffAt, mpolyCoeffAt, mpolyTermsCoeffAt_nil]
      · have h12 : ds * c1 * c2 ≠ 0 := Int.mul_ne_zero h1 h2
        simp [mpolyMonomial, h1, h2, h12, mpolyProdCoeffAt, mpolyCoeffAt,
          mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil]
  rw [gbMulTerm_eq_mpolyMulTerm, mpolyMulTerm_eq_mul c1 (bmCanonLenOk hgs2) (he1.trans hgnv.symm),
    show (gbScale ds (gbMulTerm c2 e2 g)).nvars = nv from hgnv,
    mpolyMul_comm (bmCanonLenOk hgs2) (bmCanonLenOk hm1C) (hgnv.trans (bmMonomial_nvars ..).symm),
    gbScale_eq_mpolyScale, mpolyScale_eq_mul_const ds (bmCanonLenOk hg2),
    show (gbMulTerm c2 e2 g).nvars = nv from hgnv,
    gbMulTerm_eq_mpolyMulTerm, mpolyMulTerm_eq_mul c2 (bmCanonLenOk hgcan) (he2.trans hgnv.symm),
    hgnv, mpolyMul_comm (bmCanonLenOk hgcan) (bmCanonLenOk hm2C)
      (hgnv.trans (bmMonomial_nvars ..).symm),
    ← mpolyMul_assoc (bmCanonLenOk hm1C) (bmCanonLenOk hcdC)
      (bmCanonLenOk (mpolyMul_isCanonical (bmCanonLenOk hm2C) (bmCanonLenOk hgcan)
        ((bmMonomial_nvars ..).trans hgnv.symm)))
      ((bmMonomial_nvars ..).trans (bmConst_nvars ..).symm)
      ((bmConst_nvars ..).trans (bmMonomial_nvars ..).symm),
    ← mpolyMul_assoc (bmCanonLenOk (mpolyMul_isCanonical (bmCanonLenOk hm1C) (bmCanonLenOk hcdC)
      ((bmMonomial_nvars ..).trans (bmConst_nvars ..).symm)))
      (bmCanonLenOk hm2C) (bmCanonLenOk hgcan)
      ((bmMonomial_nvars ..).trans (bmMonomial_nvars ..).symm)
      ((bmMonomial_nvars ..).trans hgnv.symm),
    hm1, hm2]

private theorem syzygy_spoly_mul_cancel {nv : Nat} {gi gj : FmpzMpoly}
    {ltgi ltgj : MpolyTerm} {rgi rgj : List MpolyTerm} {μ αi αj : MpolyExp} (ds c1 : Int)
    (hgi : gi.nvars = nv ∧ mpolyIsCanonical gi) (hgj : gj.nvars = nv ∧ mpolyIsCanonical gj)
    (hgiT : gi.terms = ltgi :: rgi) (hgjT : gj.terms = ltgj :: rgj)
    (hμLen : μ.length = nv)
    (hμαI : mpolyExpAdd μ (mpolyExpSub (mpolyExpLcm ltgi.exp ltgj.exp) ltgi.exp) = αi)
    (hμαJ : mpolyExpAdd μ (mpolyExpSub (mpolyExpLcm ltgi.exp ltgj.exp) ltgj.exp) = αj) :
    gbMulTerm c1 μ (gbScale ds (mpolySPoly gi gj)) =
    mpolySub (mpolyMul (mpolyMonomial nv (ds * c1 * ltgj.coeff) αi) gi)
      (mpolyMul (mpolyMonomial nv (ds * c1 * ltgi.coeff) αj) gj) := by
  have hltgiLen : ltgi.exp.length = nv :=
    (hgi.2.1 ltgi (by rw [hgiT]; exact List.Mem.head _)).2.trans hgi.1
  have hltgjLen : ltgj.exp.length = nv :=
    (hgj.2.1 ltgj (by rw [hgjT]; exact List.Mem.head _)).2.trans hgj.1
  let γ := mpolyExpLcm ltgi.exp ltgj.exp
  have hγLen : γ.length = nv := by
    rw [mpolyExpLcm_length _ _ (hltgiLen.trans hltgjLen.symm), hltgiLen]
  have he1L : (mpolyExpSub γ ltgi.exp).length = nv := by
    rw [mpolyExpSub_length _ _ (hγLen.trans hltgiLen.symm), hγLen]
  have he2L : (mpolyExpSub γ ltgj.exp).length = nv := by
    rw [mpolyExpSub_length _ _ (hγLen.trans hltgjLen.symm), hγLen]
  have ht1C := gbMulTerm_isCanonical ltgj.coeff _ gi (he1L.trans hgi.1.symm) hgi.2
  have ht2C := gbMulTerm_isCanonical ltgi.coeff _ gj (he2L.trans hgj.1.symm) hgj.2
  have hspDef : mpolySPoly gi gj =
      mpolySub (gbMulTerm ltgj.coeff (mpolyExpSub γ ltgi.exp) gi)
        (gbMulTerm ltgi.coeff (mpolyExpSub γ ltgj.exp) gj) := by
    unfold mpolySPoly; rw [hgiT, hgjT]
  have hscSub : gbScale ds (mpolySub (gbMulTerm ltgj.coeff (mpolyExpSub γ ltgi.exp) gi)
      (gbMulTerm ltgi.coeff (mpolyExpSub γ ltgj.exp) gj)) =
      mpolySub (gbScale ds (gbMulTerm ltgj.coeff (mpolyExpSub γ ltgi.exp) gi))
        (gbScale ds (gbMulTerm ltgi.coeff (mpolyExpSub γ ltgj.exp) gj)) := by
    apply mpolyIsCanonical_ext
      (gbScale_isCanonical ds _ (mpolySub_isCanonical (bmCanonLenOk ht1C) (bmCanonLenOk ht2C)
        (hgi.1.trans hgj.1.symm)))
      (mpolySub_isCanonical (bmCanonLenOk (gbScale_isCanonical ds _ ht1C))
        (bmCanonLenOk (gbScale_isCanonical ds _ ht2C)) (hgi.1.trans hgj.1.symm)) rfl
    intro e
    rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
      mpolyCoeffAt_scale, mpolyCoeffAt_sub, mpolyCoeffAt_sub, mpolyCoeffAt_scale,
      mpolyCoeffAt_scale, Int.mul_sub]
  have hmtSub : ∀ (a b : FmpzMpoly), a.nvars = nv → b.nvars = nv →
      mpolyIsCanonical a → mpolyIsCanonical b →
      gbMulTerm c1 μ (mpolySub a b) = mpolySub (gbMulTerm c1 μ a) (gbMulTerm c1 μ b) := by
    intro a b hanv hbnv haC hbC
    have hmC := mpolyMonomial_isCanonical c1 hμLen
    have hsC := mpolySub_isCanonical (bmCanonLenOk haC) (bmCanonLenOk hbC) (hanv.trans hbnv.symm)
    rw [gbMulTerm_eq_mpolyMulTerm, gbMulTerm_eq_mpolyMulTerm, gbMulTerm_eq_mpolyMulTerm,
      mpolyMulTerm_eq_mul c1 (bmCanonLenOk hsC) (hμLen.trans hanv.symm),
      mpolyMulTerm_eq_mul c1 (bmCanonLenOk haC) (hμLen.trans hanv.symm),
      mpolyMulTerm_eq_mul c1 (bmCanonLenOk hbC) (hμLen.trans hbnv.symm),
      show (mpolySub a b).nvars = nv from hanv, hanv, hbnv]
    exact mpolySub_mul (bmCanonLenOk haC) (bmCanonLenOk hbC) (bmCanonLenOk hmC)
      (hanv.trans hbnv.symm) (hbnv.trans (bmMonomial_nvars ..).symm)
  rw [hspDef, hscSub,
    hmtSub (gbScale ds (gbMulTerm ltgj.coeff (mpolyExpSub γ ltgi.exp) gi))
      (gbScale ds (gbMulTerm ltgi.coeff (mpolyExpSub γ ltgj.exp) gj))
      hgi.1 hgj.1 (gbScale_isCanonical ds _ ht1C) (gbScale_isCanonical ds _ ht2C),
    syzygy_mulTerm_scale_mulTerm ds c1 ltgj.coeff hgi.1 hgi.2 hμLen he1L,
    syzygy_mulTerm_scale_mulTerm ds c1 ltgi.coeff hgj.1 hgj.2 hμLen he2L, hμαI, hμαJ]

private theorem syzygy_pointwise_i {nv : Nat} {qi gi rk : FmpzMpoly}
    {ltqi ltgi : MpolyTerm} {rqi rgi rmi : List MpolyTerm} {δ : MpolyExp} {K : Int}
    (hqi : qi.nvars = nv ∧ mpolyIsCanonical qi) (hgi : gi.nvars = nv ∧ mpolyIsCanonical gi)
    (hrk : rk.nvars = nv ∧ mpolyIsCanonical rk) (hKPos : 0 < K)
    (hqiT : qi.terms = ltqi :: rqi) (hgiT : gi.terms = ltgi :: rgi)
    (hmiT : (mpolyMul qi gi).terms =
      ⟨ltqi.coeff * ltgi.coeff, mpolyExpAdd ltqi.exp ltgi.exp⟩ :: rmi)
    (hSumI : mpolyExpAdd ltqi.exp ltgi.exp = δ)
    (hleQI : mpolyLeadLe δ (mpolyMul qi gi)) (hRkLt : mpolyLeadLt δ (mpolyMul rk gi)) :
    let q' := mpolyAdd (mpolyAdd (mpolyAdd (gbScale K qi)
      (mpolyMonomial nv (-(K * ltqi.coeff)) ltqi.exp)) (mpolyZero nv)) rk
    mpolyLeadLe δ (mpolyMul q' gi) ∧ mpolyHitsExp δ (mpolyMul q' gi) = false := by
  intro q'
  let cI : Int := -(K * ltqi.coeff)
  have hltqiLen : ltqi.exp.length = nv :=
    (hqi.2.1 ltqi (by rw [hqiT]; exact List.Mem.head _)).2.trans hqi.1
  have hMc := mpolyMonomial_isCanonical cI hltqiLen
  have hMulQI := mpolyMul_isCanonical (bmCanonLenOk hqi.2) (bmCanonLenOk hgi.2)
    (hqi.1.trans hgi.1.symm)
  have hScC := gbScale_isCanonical K _ hMulQI
  have hMC := mpolyMul_isCanonical (bmCanonLenOk hMc) (bmCanonLenOk hgi.2)
    ((bmMonomial_nvars ..).trans hgi.1.symm)
  have hRkC := mpolyMul_isCanonical (bmCanonLenOk hrk.2) (bmCanonLenOk hgi.2)
    (hrk.1.trans hgi.1.symm)
  have hA1C := mpolyAdd_isCanonical (bmCanonLenOk hScC) (bmCanonLenOk hMC)
    (hqi.1.trans (bmMonomial_nvars ..).symm)
  have hq'Mul : mpolyMul q' gi =
      mpolyAdd (mpolyAdd (gbScale K (mpolyMul qi gi))
        (mpolyMul (mpolyMonomial nv cI ltqi.exp) gi)) (mpolyMul rk gi) := by
    have hScQ := gbScale_isCanonical K qi hqi.2
    have hA1Q := mpolyAdd_isCanonical (bmCanonLenOk hScQ) (bmCanonLenOk hMc)
      (hqi.1.trans (bmMonomial_nvars ..).symm)
    have hq'Simp : q' = mpolyAdd (mpolyAdd (gbScale K qi) (mpolyMonomial nv cI ltqi.exp)) rk := by
      dsimp only [q']
      rw [bmAddZero (show (mpolyAdd (gbScale K qi) (mpolyMonomial nv cI ltqi.exp)).nvars = nv from
        hqi.1) hA1Q]
    have hSkMul : mpolyMul (gbScale K qi) gi = gbScale K (mpolyMul qi gi) := by
      rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
        mpolyScale_eq_mul_const K (bmCanonLenOk hqi.2),
        mpolyScale_eq_mul_const K (bmCanonLenOk hMulQI),
        show (mpolyMul qi gi).nvars = qi.nvars from rfl]
      exact mpolyMul_assoc (bmCanonLenOk (mpolyConst_isCanonical _ K))
        (bmCanonLenOk hqi.2) (bmCanonLenOk hgi.2) (bmConst_nvars _ K) (hqi.1.trans hgi.1.symm)
    rw [hq'Simp,
      mpolyAdd_mul (bmCanonLenOk hA1Q) (bmCanonLenOk hrk.2) (bmCanonLenOk hgi.2)
        (hqi.1.trans hrk.1.symm) (hrk.1.trans hgi.1.symm),
      mpolyAdd_mul (bmCanonLenOk hScQ) (bmCanonLenOk hMc) (bmCanonLenOk hgi.2)
        (hqi.1.trans (bmMonomial_nvars ..).symm) ((bmMonomial_nvars ..).trans hgi.1.symm),
      hSkMul]
  have hLeadCancel : mpolyLeadLt δ
      (mpolyAdd (gbScale K (mpolyMul qi gi)) (mpolyMul (mpolyMonomial nv cI ltqi.exp) gi)) := by
    rw [mpolyLeadLt_iff_coeffAt_zero hA1C]
    intro e heGe
    have hciNz : cI ≠ 0 := by
      have h1 := (hqi.2.1 ltqi (by rw [hqiT]; exact List.Mem.head _)).1
      have h2 := Int.mul_ne_zero (by omega : K ≠ 0) h1
      dsimp only [cI]; omega
    obtain ⟨rmc, hmcT⟩ := mpolyMul_lead_term hMc hgi.2 ((bmMonomial_nvars ..).trans hgi.1.symm)
      (by simp [mpolyMonomial, hciNz] : (mpolyMonomial nv cI ltqi.exp).terms = ⟨cI, ltqi.exp⟩ :: [])
      hgiT
    cases hcmp : mpolyExpCmp e δ with
    | lt => exact absurd hcmp heGe
    | gt =>
      rw [mpolyCoeffAt_add,
        (mpolyLeadLe_iff_coeffAt_zero hScC).mp (mpolyLeadLe_scale K hMulQI hleQI) e hcmp,
        (mpolyLeadLe_iff_coeffAt_zero hMC).mp (by
          simp only [mpolyLeadLe, hmcT, hSumI, mpolyExpCmp_refl]; decide) e hcmp]; rfl
    | eq =>
      have heq : e = δ := (mpolyExpCmp_eq_iff _ _).mp hcmp
      rw [heq, mpolyCoeffAt_add, gbScale_eq_mpolyScale, mpolyCoeffAt_scale]
      have h1 : mpolyCoeffAt (mpolyMul qi gi) δ = ltqi.coeff * ltgi.coeff := by
        unfold mpolyCoeffAt; rw [← hSumI, hmiT]
        exact mpolyTermsCoeffAt_sorted_head (hmiT ▸ hMulQI.2)
      have h2 : mpolyCoeffAt (mpolyMul (mpolyMonomial nv cI ltqi.exp) gi) δ = cI * ltgi.coeff := by
        unfold mpolyCoeffAt; rw [← hSumI, hmcT]
        exact mpolyTermsCoeffAt_sorted_head (hmcT ▸ hMC.2)
      rw [h1, h2]; dsimp only [cI]; rw [Int.neg_mul, ← Int.mul_assoc]; omega
  have hLtI : mpolyLeadLt δ (mpolyMul q' gi) := by
    rw [hq'Mul]
    exact mpolyLeadLt_add hA1C hRkC (hqi.1.trans hrk.1.symm) hLeadCancel hRkLt
  refine ⟨mpolyLeadLe_of_leadLt hLtI, ?_⟩
  cases ht : (mpolyMul q' gi).terms with
  | nil => unfold mpolyHitsExp; rw [ht]
  | cons lt _ =>
    simp only [mpolyLeadLt, ht] at hLtI
    simp only [mpolyHitsExp, ht, decide_eq_false_iff_not]
    intro heq; rw [heq, mpolyExpCmp_refl] at hLtI; cases hLtI

private theorem syzygy_pointwise_other {nv : Nat} {qk gk rk : FmpzMpoly}
    {δ : MpolyExp} {K : Int}
    (hqk : qk.nvars = nv ∧ mpolyIsCanonical qk) (hgk : gk.nvars = nv ∧ mpolyIsCanonical gk)
    (hrk : rk.nvars = nv ∧ mpolyIsCanonical rk)
    (hqkLe : mpolyLeadLe δ (mpolyMul qk gk)) (hRkLt : mpolyLeadLt δ (mpolyMul rk gk)) :
    let q' := mpolyAdd (mpolyAdd (mpolyAdd (gbScale K qk) (mpolyZero nv)) (mpolyZero nv)) rk
    mpolyLeadLe δ (mpolyMul q' gk) ∧
    (mpolyHitsExp δ (mpolyMul q' gk) = true → mpolyHitsExp δ (mpolyMul qk gk) = true) := by
  intro q'
  have hMulK := mpolyMul_isCanonical (bmCanonLenOk hqk.2) (bmCanonLenOk hgk.2)
    (hqk.1.trans hgk.1.symm)
  have hScQ := gbScale_isCanonical K qk hqk.2
  have hScC := gbScale_isCanonical K _ hMulK
  have hRkC := mpolyMul_isCanonical (bmCanonLenOk hrk.2) (bmCanonLenOk hgk.2)
    (hrk.1.trans hgk.1.symm)
  have hq'Simp : q' = mpolyAdd (gbScale K qk) rk := by
    dsimp only [q']
    have hScNv : (gbScale K qk).nvars = nv := hqk.1
    rw [bmAddZero hScNv hScQ, bmAddZero hScNv hScQ]
  have hSkMul : mpolyMul (gbScale K qk) gk = gbScale K (mpolyMul qk gk) := by
    rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
      mpolyScale_eq_mul_const K (bmCanonLenOk hqk.2),
      mpolyScale_eq_mul_const K (bmCanonLenOk hMulK),
      show (mpolyMul qk gk).nvars = qk.nvars from rfl]
    exact mpolyMul_assoc (bmCanonLenOk (mpolyConst_isCanonical _ K))
      (bmCanonLenOk hqk.2) (bmCanonLenOk hgk.2) (bmConst_nvars _ K) (hqk.1.trans hgk.1.symm)
  have hEqK : mpolyMul q' gk = mpolyAdd (gbScale K (mpolyMul qk gk)) (mpolyMul rk gk) := by
    rw [hq'Simp,
      mpolyAdd_mul (bmCanonLenOk hScQ) (bmCanonLenOk hrk.2) (bmCanonLenOk hgk.2)
        (hqk.1.trans hrk.1.symm) (hrk.1.trans hgk.1.symm), hSkMul]
  have hMul'Can := mpolyAdd_isCanonical (bmCanonLenOk hScC) (bmCanonLenOk hRkC)
    (hqk.1.trans hrk.1.symm)
  refine ⟨?_, fun hHit' => ?_⟩
  · rw [hEqK]
    exact mpolyLeadLe_add hScC hRkC (hqk.1.trans hrk.1.symm)
      (mpolyLeadLe_scale K hMulK hqkLe) (mpolyLeadLe_of_leadLt hRkLt)
  cases hOld : mpolyHitsExp δ (mpolyMul qk gk) with
  | true => rfl
  | false =>
    have h0Old := coeffAt_eq_zero_of_leadLe_not_hit hMulK hqkLe hOld
    have h0R := (mpolyLeadLt_iff_coeffAt_zero hRkC).mp hRkLt δ (by rw [mpolyExpCmp_refl]; decide)
    have h0New : mpolyCoeffAt (mpolyAdd (gbScale K (mpolyMul qk gk)) (mpolyMul rk gk)) δ = 0 := by
      rw [mpolyCoeffAt_add, gbScale_eq_mpolyScale, mpolyCoeffAt_scale, h0Old, h0R]; simp
    rw [hEqK] at hHit'
    cases ht : (mpolyAdd (gbScale K (mpolyMul qk gk)) (mpolyMul rk gk)).terms with
    | nil => simp [mpolyHitsExp, ht] at hHit'
    | cons lt _ =>
      simp only [mpolyHitsExp, ht, decide_eq_true_eq] at hHit'
      rw [← hHit'] at h0New
      unfold mpolyCoeffAt at h0New
      rw [ht, mpolyTermsCoeffAt_sorted_head (ht ▸ hMul'Can.2)] at h0New
      exact absurd h0New (hMul'Can.1 lt (by rw [ht]; exact List.Mem.head _)).1

private theorem syzygy_reduce_step {G : List FmpzMpoly} {nv : Nat} {f : FmpzMpoly}
    {δ : MpolyExp} {d : Int} {qs : List FmpzMpoly} {i j : Nat}
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g ∧ g.terms ≠ [])
    (hfnv : f.nvars = nv) (hfCan : mpolyIsCanonical f) (hδLen : δ.length = nv)
    (hd : 0 < d) (hQsLen : qs.length = G.length)
    (hQsCan : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hEq : gbScale d f = gbLinearComb nv qs G)
    (hLe : ∀ p ∈ qs.zip G, mpolyLeadLe δ (mpolyMul p.1 p.2))
    (hij : i < j) (hj : j < G.length)
    (hHitI : mpolyHitsExp δ (mpolyMul (qs[i]'(by omega)) (G[i]'(by omega))) = true)
    (hHitJ : mpolyHitsExp δ (mpolyMul (qs[j]'(by omega)) (G[j]'hj)) = true)
    (hPair : PairStrictStdRep G nv i j) :
    ∃ (d' : Int) (qs' : List FmpzMpoly),
      0 < d' ∧ qs'.length = G.length ∧
      (∀ q ∈ qs', q.nvars = nv ∧ mpolyIsCanonical q) ∧
      gbScale d' f = gbLinearComb nv qs' G ∧
      (∀ p ∈ qs'.zip G, mpolyLeadLe δ (mpolyMul p.1 p.2)) ∧
      countHits δ qs' G < countHits δ qs G := by
  have hi : i < G.length := Nat.lt_trans hij hj
  have hGCan : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g :=
    fun g hg => ⟨(hG g hg).1, (hG g hg).2.1⟩
  let gi := G[i]'hi; let gj := G[j]'hj
  let qi := qs[i]'(by omega); let qj := qs[j]'(by omega)
  have hgi := hG gi (List.getElem_mem hi); have hgj := hG gj (List.getElem_mem hj)
  have hqi := hQsCan qi (List.getElem_mem _); have hqj := hQsCan qj (List.getElem_mem _)
  obtain ⟨ltgi, rgi, hgiT⟩ := List.exists_cons_of_ne_nil hgi.2.2
  obtain ⟨ltgj, rgj, hgjT⟩ := List.exists_cons_of_ne_nil hgj.2.2
  have hqiNz : qi.terms ≠ [] := fun hz => by
    have hm0 : mpolyMul qi gi = mpolyZero nv := by
      rw [bmEqZero_of_terms_nil hqi.1 hz, ← hgi.1]; exact mpolyZero_mul (bmCanonLenOk hgi.2.1)
    change mpolyHitsExp δ (mpolyMul qi gi) = true at hHitI; rw [hm0] at hHitI; cases hHitI
  have hqjNz : qj.terms ≠ [] := fun hz => by
    have hm0 : mpolyMul qj gj = mpolyZero nv := by
      rw [bmEqZero_of_terms_nil hqj.1 hz, ← hgj.1]; exact mpolyZero_mul (bmCanonLenOk hgj.2.1)
    change mpolyHitsExp δ (mpolyMul qj gj) = true at hHitJ; rw [hm0] at hHitJ; cases hHitJ
  obtain ⟨ltqi, rqi, hqiT⟩ := List.exists_cons_of_ne_nil hqiNz
  obtain ⟨ltqj, rqj, hqjT⟩ := List.exists_cons_of_ne_nil hqjNz
  obtain ⟨rmi, hmiT⟩ := mpolyMul_lead_term hqi.2 hgi.2.1 (hqi.1.trans hgi.1.symm) hqiT hgiT
  obtain ⟨rmj, hmjT⟩ := mpolyMul_lead_term hqj.2 hgj.2.1 (hqj.1.trans hgj.1.symm) hqjT hgjT
  have hSumI : mpolyExpAdd ltqi.exp ltgi.exp = δ := by
    change mpolyHitsExp δ (mpolyMul qi gi) = true at hHitI
    simp only [mpolyHitsExp, hmiT, decide_eq_true_eq] at hHitI; exact hHitI
  have hSumJ : mpolyExpAdd ltqj.exp ltgj.exp = δ := by
    change mpolyHitsExp δ (mpolyMul qj gj) = true at hHitJ
    simp only [mpolyHitsExp, hmjT, decide_eq_true_eq] at hHitJ; exact hHitJ
  have hltgiLen : ltgi.exp.length = nv :=
    (hgi.2.1.1 ltgi (by rw [hgiT]; exact List.Mem.head _)).2.trans hgi.1
  have hltgjLen : ltgj.exp.length = nv :=
    (hgj.2.1.1 ltgj (by rw [hgjT]; exact List.Mem.head _)).2.trans hgj.1
  have hltqiLen : ltqi.exp.length = nv :=
    (hqi.2.1 ltqi (by rw [hqiT]; exact List.Mem.head _)).2.trans hqi.1
  have hltqjLen : ltqj.exp.length = nv :=
    (hqj.2.1 ltqj (by rw [hqjT]; exact List.Mem.head _)).2.trans hqj.1
  have hcjNz : ltgj.coeff ≠ 0 := (hgj.2.1.1 ltgj (by rw [hgjT]; exact List.Mem.head _)).1
  let γ := mpolyExpLcm ltgi.exp ltgj.exp
  have hγLen : γ.length = nv := by
    rw [mpolyExpLcm_length _ _ (hltgiLen.trans hltgjLen.symm), hltgiLen]
  have hDivγ : mpolyExpDivides δ γ = true := mpolyExpLcm_minimal ltgi.exp ltgj.exp δ
    (by rw [← hSumI]; exact mpolyExpDivides_of_add_left (hltqiLen.trans hltgiLen.symm))
    (by rw [← hSumJ]; exact mpolyExpDivides_of_add_left (hltqjLen.trans hltgjLen.symm))
  let μ := mpolyExpSub δ γ
  have hμLen : μ.length = nv := by rw [mpolyExpSub_length _ _ (hδLen.trans hγLen.symm), hδLen]
  have hμγ : mpolyExpAdd μ γ = δ := mpolyExpAdd_sub_cancel hDivγ
  have hμαI := mpolyExpAdd_sub_sub_cancel (hltqiLen.trans hltgiLen.symm) hSumI hDivγ
    (mpolyExpLcm_divides_left _ _ (hltgiLen.trans hltgjLen.symm))
  have hμαJ := mpolyExpAdd_sub_sub_cancel (hltqjLen.trans hltgjLen.symm) hSumJ hDivγ
    (mpolyExpLcm_divides_right _ _ (hltgiLen.trans hltgjLen.symm))
  obtain ⟨ds, rs, hVal⟩ := hPair
  simp only [SPolyCert.Valid, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hVal
  change match gi.terms, gj.terms with | _ :: _, _ :: _ => _ | _, _ => _ at hVal
  rw [hgiT, hgjT] at hVal
  obtain ⟨hdsPos, hrsLen, hrsCan, hSpEq, hRsLt⟩ := hVal
  let sj : Int := if 0 < ltgj.coeff then 1 else -1
  let cjPos : Int := sj * ltgj.coeff
  have hcjPos : 0 < cjPos := by dsimp only [cjPos, sj]; split <;> omega
  let K : Int := ds * cjPos
  have hKPos : 0 < K := Int.mul_pos hdsPos hcjPos
  have hKAi : ds * (sj * ltqi.coeff) * ltgj.coeff = K * ltqi.coeff := by
    dsimp only [K, cjPos]
    rw [← Int.mul_assoc ds sj ltqi.coeff, Int.mul_assoc (ds * sj) ltqi.coeff ltgj.coeff,
      Int.mul_comm ltqi.coeff ltgj.coeff, ← Int.mul_assoc (ds * sj) ltgj.coeff ltqi.coeff,
      Int.mul_assoc ds sj ltgj.coeff]
  let cI : Int := -(K * ltqi.coeff)
  let cJ : Int := ds * (sj * ltqi.coeff) * ltgi.coeff
  let qsScaled := qs.map (gbScale K)
  let qsFixI := gbUnitVec nv G.length i (mpolyMonomial nv cI ltqi.exp)
  let qsFixJ := gbUnitVec nv G.length j (mpolyMonomial nv cJ ltqj.exp)
  let qsR := rs.map (gbMulTerm (sj * ltqi.coeff) μ)
  let qs1 := List.zipWith mpolyAdd qsScaled qsFixI
  let qs2 := List.zipWith mpolyAdd qs1 qsFixJ
  let qs' := List.zipWith mpolyAdd qs2 qsR
  have hqsScaledCan : ∀ q ∈ qsScaled, q.nvars = nv ∧ mpolyIsCanonical q := by
    intro q hq; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    have h0 := hQsCan q0 hq0; exact ⟨h0.1, gbScale_isCanonical K q0 h0.2⟩
  have hFixICan := gbUnitVec_canon nv G.length i
    ⟨bmMonomial_nvars nv cI ltqi.exp, mpolyMonomial_isCanonical cI hltqiLen⟩
  have hFixJCan := gbUnitVec_canon nv G.length j
    ⟨bmMonomial_nvars nv cJ ltqj.exp, mpolyMonomial_isCanonical cJ hltqjLen⟩
  have hqsRCan : ∀ q ∈ qsR, q.nvars = nv ∧ mpolyIsCanonical q := by
    intro q hq; rcases List.mem_map.mp hq with ⟨r0, hr0, rfl⟩
    have h0 := hrsCan r0 hr0
    exact ⟨h0.1, gbMulTerm_isCanonical _ μ r0 (hμLen.trans h0.1.symm) h0.2⟩
  have hZipCan : ∀ l1 l2,
      (∀ q ∈ l1, q.nvars = nv ∧ mpolyIsCanonical q) →
      (∀ q ∈ l2, q.nvars = nv ∧ mpolyIsCanonical q) →
      ∀ q ∈ List.zipWith mpolyAdd l1 l2, q.nvars = nv ∧ mpolyIsCanonical q := by
    intro l1 l2 hl1 hl2 q hq
    rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
    rw [List.length_zipWith] at hk; rw [List.getElem_zipWith]
    have hx := hl1 _ (List.getElem_mem (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)))
    have hy := hl2 _ (List.getElem_mem (Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)))
    exact ⟨hx.1, mpolyAdd_isCanonical (bmCanonLenOk hx.2) (bmCanonLenOk hy.2)
      (hx.1.trans hy.1.symm)⟩
  have hqs1Can := hZipCan qsScaled qsFixI hqsScaledCan hFixICan
  have hqs2Can := hZipCan qs1 qsFixJ hqs1Can hFixJCan
  have hqs'Can := hZipCan qs2 qsR hqs2Can hqsRCan
  have hLenS : qsScaled.length = G.length := by simp [qsScaled, hQsLen]
  have hLenFI : qsFixI.length = G.length := gbUnitVec_length ..
  have hLenFJ : qsFixJ.length = G.length := gbUnitVec_length ..
  have hLenR : qsR.length = G.length := by simp [qsR, hrsLen]
  have hLen1 : qs1.length = G.length := by simp [qs1, hLenS, hLenFI]
  have hLen2 : qs2.length = G.length := by simp [qs2, hLen1, hLenFJ]
  have hLen' : qs'.length = G.length := by simp [qs', hLen2, hLenR]
  have hRkLt : ∀ (k : Nat) (hk : k < G.length),
      mpolyLeadLt δ (mpolyMul (qsR[k]'(by omega)) (G[k]'hk)) := by
    intro k hk
    have hrk := hrsCan (rs[k]'(by omega)) (List.getElem_mem _)
    have hgk := hGCan (G[k]'hk) (List.getElem_mem hk)
    have hrgCan := mpolyMul_isCanonical (bmCanonLenOk hrk.2) (bmCanonLenOk hgk.2)
      (hrk.1.trans hgk.1.symm)
    have hmulEq : mpolyMul (qsR[k]'(by omega)) (G[k]'hk) =
        gbMulTerm (sj * ltqi.coeff) μ (mpolyMul (rs[k]'(by omega)) (G[k]'hk)) := by
      simp only [qsR, List.getElem_map]
      have hmCan := mpolyMonomial_isCanonical (sj * ltqi.coeff) hμLen
      have hmNv := bmMonomial_nvars nv (sj * ltqi.coeff) μ
      rw [gbMulTerm_eq_mpolyMulTerm, gbMulTerm_eq_mpolyMulTerm,
        mpolyMulTerm_eq_mul _ (bmCanonLenOk hrk.2) (hμLen.trans hrk.1.symm),
        mpolyMulTerm_eq_mul _ (bmCanonLenOk hrgCan) (hμLen.trans hrk.1.symm),
        hrk.1, show (mpolyMul (rs[k]'(by omega)) (G[k]'hk)).nvars = nv from hrk.1,
        mpolyMul_comm (bmCanonLenOk hrk.2) (bmCanonLenOk hmCan) (hrk.1.trans hmNv.symm),
        mpolyMul_comm (bmCanonLenOk hrgCan) (bmCanonLenOk hmCan) (hrk.1.trans hmNv.symm),
        mpolyMul_assoc (bmCanonLenOk hmCan) (bmCanonLenOk hrk.2) (bmCanonLenOk hgk.2)
          (hmNv.trans hrk.1.symm) (hrk.1.trans hgk.1.symm)]
    have hltγ : mpolyLeadLt γ (mpolyMul (rs[k]'(by omega)) (G[k]'hk)) := by
      have hmem : (rs[k]'(by omega), G[k]'hk) ∈ rs.zip G := by
        have h := List.getElem_mem (l := rs.zip G) (n := k) (by simp [hrsLen, hk])
        simpa [List.getElem_zip] using h
      exact hRsLt _ hmem
    have hLtAdd := mpolyLeadLt_gbMulTerm (sj * ltqi.coeff) hrgCan
      (hμLen.trans hrk.1.symm) (hγLen.trans hrk.1.symm) hltγ
    rw [hmulEq]; rwa [hμγ] at hLtAdd
  have hNewEq : gbScale (K * d) f = gbLinearComb nv qs' G := by
    rw [gbLinearComb_zipWith_add_eq nv qs2 qsR G hLen2 hLenR hqs2Can hqsRCan hGCan,
      gbLinearComb_zipWith_add_eq nv qs1 qsFixJ G hLen1 hLenFJ hqs1Can hFixJCan hGCan,
      gbLinearComb_zipWith_add_eq nv qsScaled qsFixI G hLenS hLenFI hqsScaledCan hFixICan hGCan,
      ← gbLinearComb_map_scale K hQsCan hGCan, ← hEq, bmScale_mul_assoc K d hfCan,
      gbLinearComb_unitVec hi ⟨bmMonomial_nvars nv cI ltqi.exp,
        mpolyMonomial_isCanonical cI hltqiLen⟩ hGCan,
      gbLinearComb_unitVec hj ⟨bmMonomial_nvars nv cJ ltqj.exp,
        mpolyMonomial_isCanonical cJ hltqjLen⟩ hGCan,
      ← gbLinearComb_map_mulTerm (sj * ltqi.coeff) hμLen hrsCan hGCan, ← hSpEq,
      syzygy_spoly_mul_cancel ds (sj * ltqi.coeff) ⟨hgi.1, hgi.2.1⟩ ⟨hgj.1, hgj.2.1⟩
        hgiT hgjT hμLen hμαI hμαJ, hKAi]
    have hLhsC := gbScale_isCanonical (K * d) f hfCan
    have hFiC := mpolyMul_isCanonical (bmCanonLenOk (mpolyMonomial_isCanonical cI hltqiLen))
      (bmCanonLenOk hgi.2.1) ((bmMonomial_nvars ..).trans hgi.1.symm)
    have hFjC := mpolyMul_isCanonical (bmCanonLenOk (mpolyMonomial_isCanonical cJ hltqjLen))
      (bmCanonLenOk hgj.2.1) ((bmMonomial_nvars ..).trans hgj.1.symm)
    have hPosIC := mpolyMul_isCanonical
      (bmCanonLenOk (mpolyMonomial_isCanonical (K * ltqi.coeff) hltqiLen))
      (bmCanonLenOk hgi.2.1) ((bmMonomial_nvars ..).trans hgi.1.symm)
    have hR1 := mpolyAdd_isCanonical (bmCanonLenOk hLhsC) (bmCanonLenOk hFiC)
      (hfnv.trans (bmMonomial_nvars ..).symm)
    have hR2 := mpolyAdd_isCanonical (bmCanonLenOk hR1) (bmCanonLenOk hFjC)
      (hfnv.trans (bmMonomial_nvars ..).symm)
    have hR3 := mpolyAdd_isCanonical (bmCanonLenOk hR2)
      (bmCanonLenOk (mpolySub_isCanonical (bmCanonLenOk hPosIC) (bmCanonLenOk hFjC)
        ((bmMonomial_nvars ..).trans (bmMonomial_nvars ..).symm)))
      (hfnv.trans (bmMonomial_nvars ..).symm)
    have hNegI : mpolyMonomial nv cI ltqi.exp =
        mpolyNeg (mpolyMonomial nv (K * ltqi.coeff) ltqi.exp) := by
      apply mpolyIsCanonical_ext (mpolyMonomial_isCanonical cI hltqiLen)
        (mpolyNeg_isCanonical (bmCanonLenOk (mpolyMonomial_isCanonical _ hltqiLen)))
        ((bmMonomial_nvars ..).trans (bmMonomial_nvars ..).symm)
      intro e; rw [mpolyCoeffAt_neg]
      have hnz : K * ltqi.coeff ≠ 0 :=
        Int.mul_ne_zero (by omega) (hqi.2.1 ltqi (by rw [hqiT]; exact List.Mem.head _)).1
      have hnz' : cI ≠ 0 := by dsimp only [cI]; omega
      simp only [mpolyMonomial, hnz, hnz', ↓reduceIte, mpolyCoeffAt,
        mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil, Int.add_zero]
      by_cases he : ltqi.exp = e <;> simp [he, cI]
    apply mpolyIsCanonical_ext hLhsC hR3 rfl
    intro e
    rw [hNegI, mpolyNeg_mul (bmCanonLenOk (mpolyMonomial_isCanonical _ hltqiLen))
      (bmCanonLenOk hgi.2.1) ((bmMonomial_nvars ..).trans hgi.1.symm),
      mpolyCoeffAt_add, mpolyCoeffAt_add, mpolyCoeffAt_add, mpolyCoeffAt_neg, mpolyCoeffAt_sub]
    omega
  have hPointwise : ∀ (k : Nat) (hk : k < G.length),
      mpolyLeadLe δ (mpolyMul (qs'[k]'(by omega)) (G[k]'hk)) ∧
      (k = i → mpolyHitsExp δ (mpolyMul (qs'[k]'(by omega)) (G[k]'hk)) = false) ∧
      (mpolyHitsExp δ (mpolyMul (qs'[k]'(by omega)) (G[k]'hk)) = true →
        mpolyHitsExp δ (mpolyMul (qs[k]'(by omega)) (G[k]'hk)) = true) := by
    intro k hk
    have hqk := hQsCan (qs[k]'(by omega)) (List.getElem_mem _)
    have hgk := hGCan (G[k]'hk) (List.getElem_mem hk)
    have hrk := hqsRCan (qsR[k]'(by omega)) (List.getElem_mem _)
    have hqkLe : mpolyLeadLe δ (mpolyMul (qs[k]'(by omega)) (G[k]'hk)) := by
      have hmem : (qs[k]'(by omega), G[k]'hk) ∈ qs.zip G := by
        have h := List.getElem_mem (l := qs.zip G) (n := k) (by simp [hQsLen, hk])
        simpa [List.getElem_zip] using h
      exact hLe _ hmem
    have hq'kEq : qs'[k]'(by omega) =
        mpolyAdd (mpolyAdd (mpolyAdd (gbScale K (qs[k]'(by omega)))
          (qsFixI[k]'(by omega))) (qsFixJ[k]'(by omega))) (qsR[k]'(by omega)) := by
      simp [qs', qs2, qs1, qsScaled, List.getElem_zipWith]
    by_cases hki : i = k
    · subst hki
      rw [hq'kEq, gbUnitVec_getElem_self hk, gbUnitVec_getElem_ne hk (by omega : j ≠ i)]
      have hRes := syzygy_pointwise_i hqi ⟨hgi.1, hgi.2.1⟩ hrk hKPos hqiT hgiT hmiT hSumI
        hqkLe (hRkLt i hk)
      exact ⟨hRes.1, fun _ => hRes.2, fun h => by rw [hRes.2] at h; cases h⟩
    · by_cases hkj : j = k
      · subst hkj
        rw [hq'kEq, gbUnitVec_getElem_ne hk hki, gbUnitVec_getElem_self hk]
        have hScQ := gbScale_isCanonical K qj hqj.2
        have hMc := mpolyMonomial_isCanonical cJ hltqjLen
        have hMulQJ := mpolyMul_isCanonical (bmCanonLenOk hqj.2) (bmCanonLenOk hgj.2.1)
          (hqj.1.trans hgj.1.symm)
        have hScC := gbScale_isCanonical K _ hMulQJ
        have hMC := mpolyMul_isCanonical (bmCanonLenOk hMc) (bmCanonLenOk hgj.2.1)
          ((bmMonomial_nvars ..).trans hgj.1.symm)
        have hRkC := mpolyMul_isCanonical (bmCanonLenOk hrk.2) (bmCanonLenOk hgj.2.1)
          (hrk.1.trans hgj.1.symm)
        have hSkMul : mpolyMul (gbScale K qj) gj = gbScale K (mpolyMul qj gj) := by
          rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
            mpolyScale_eq_mul_const K (bmCanonLenOk hqj.2),
            mpolyScale_eq_mul_const K (bmCanonLenOk hMulQJ),
            show (mpolyMul qj gj).nvars = qj.nvars from rfl]
          exact mpolyMul_assoc (bmCanonLenOk (mpolyConst_isCanonical _ K))
            (bmCanonLenOk hqj.2) (bmCanonLenOk hgj.2.1) (bmConst_nvars _ K)
            (hqj.1.trans hgj.1.symm)
        have hFjLe : mpolyLeadLe δ (mpolyMul (mpolyMonomial nv cJ ltqj.exp) gj) := by
          by_cases hcj0 : cJ = 0
          · have h0 : mpolyMonomial nv cJ ltqj.exp = mpolyZero nv := by
              simp [mpolyMonomial, hcj0, mpolyZero]
            rw [h0, ← hgj.1, mpolyZero_mul (bmCanonLenOk hgj.2.1)]; trivial
          · obtain ⟨rmc, hmcT⟩ := mpolyMul_lead_term hMc hgj.2.1
              ((bmMonomial_nvars ..).trans hgj.1.symm)
              (by simp [mpolyMonomial, hcj0] :
                (mpolyMonomial nv cJ ltqj.exp).terms = ⟨cJ, ltqj.exp⟩ :: []) hgjT
            simp only [mpolyLeadLe, hmcT, hSumJ, mpolyExpCmp_refl]; decide
        have hLeJ : mpolyLeadLe δ (mpolyMul (mpolyAdd (mpolyAdd (mpolyAdd (gbScale K qj)
            (mpolyZero nv)) (mpolyMonomial nv cJ ltqj.exp)) (qsR[j]'(by omega))) gj) := by
          rw [bmAddZero (show (gbScale K qj).nvars = nv from hqj.1) hScQ,
            mpolyAdd_mul (bmCanonLenOk (mpolyAdd_isCanonical (bmCanonLenOk hScQ) (bmCanonLenOk hMc)
              (hqj.1.trans (bmMonomial_nvars ..).symm))) (bmCanonLenOk hrk.2) (bmCanonLenOk hgj.2.1)
              (hqj.1.trans hrk.1.symm) (hrk.1.trans hgj.1.symm),
            mpolyAdd_mul (bmCanonLenOk hScQ) (bmCanonLenOk hMc) (bmCanonLenOk hgj.2.1)
              (hqj.1.trans (bmMonomial_nvars ..).symm) ((bmMonomial_nvars ..).trans hgj.1.symm),
            hSkMul]
          exact mpolyLeadLe_add
            (mpolyAdd_isCanonical (bmCanonLenOk hScC) (bmCanonLenOk hMC)
              (hqj.1.trans (bmMonomial_nvars ..).symm))
            hRkC (hqj.1.trans hrk.1.symm)
            (mpolyLeadLe_add hScC hMC (hqj.1.trans (bmMonomial_nvars ..).symm)
              (mpolyLeadLe_scale K hMulQJ hqkLe) hFjLe)
            (mpolyLeadLe_of_leadLt (hRkLt j hk))
        exact ⟨hLeJ, fun h => absurd h.symm hki, fun _ => hHitJ⟩
      · rw [hq'kEq, gbUnitVec_getElem_ne hk hki, gbUnitVec_getElem_ne hk hkj]
        have hRes := syzygy_pointwise_other (K := K) hqk hgk hrk hqkLe (hRkLt k hk)
        exact ⟨hRes.1, fun h => absurd h.symm hki, hRes.2⟩
  refine ⟨K * d, qs', Int.mul_pos hKPos hd, hLen', hqs'Can, hNewEq, ?_, ?_⟩
  · intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    rw [List.length_zip, hLen', Nat.min_self] at hk
    simp only [List.getElem_zip]; exact (hPointwise k hk).1
  · unfold countHits
    refine countP_lt_of_pointwise _ _ (qs'.zip G) (qs.zip G)
      (by simp [List.length_zip, hLen', hQsLen])
      (fun k h1 h2 => by
        rw [List.length_zip, hLen', Nat.min_self] at h1
        simp only [List.getElem_zip]; exact (hPointwise k h1).2.2)
      ⟨i, by simp [List.length_zip, hLen', hi], by simp [List.length_zip, hQsLen, hi], ?_, ?_⟩
    · simp only [List.getElem_zip]; exact (hPointwise i hi).2.1 rfl
    · simp only [List.getElem_zip]; exact hHitI

/-- **Buchberger's Criterion (`<= std3`):**
If every generator `g ∈ G` is canonical and nonzero in `nv` variables, and every critical pair
`(i, j)` (`i < j < G.length`) satisfies `PairStrictStdRep G nv i j`, then `G` is a Gröbner basis
(`IsGroebnerBasis G nv`). -/
theorem buchberger_criterion (G : List FmpzMpoly) (nv : Nat)
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g ∧ g.terms ≠ [])
    (hPairs : ∀ i j, i < j → j < G.length → PairStrictStdRep G nv i j) :
    IsGroebnerBasis G nv := by
  have hGCan : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g :=
    fun g hg => ⟨(hG g hg).1, (hG g hg).2.1⟩
  refine ⟨hGCan, fun f hfnv hfCan hfMem ltf hHead => ?_⟩
  cases hfT : f.terms with
  | nil => rw [hfT] at hHead; cases hHead
  | cons ltf' fRest =>
    rw [hfT] at hHead; cases hHead
    have hltfNz : ltf.coeff ≠ 0 := (hfCan.1 ltf (by rw [hfT]; exact List.Mem.head _)).1
    have hltfLen : ltf.exp.length = nv :=
      (hfCan.1 ltf (by rw [hfT]; exact List.Mem.head _)).2.trans hfnv
    have hInd : ∀ (δ : { e : MpolyExp // e.length = nv }) (cnt : Nat)
        (d : Int) (qs : List FmpzMpoly),
        0 < d → qs.length = G.length →
        (∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q) →
        gbScale d f = gbLinearComb nv qs G →
        (∀ p ∈ qs.zip G, mpolyLeadLe δ.1 (mpolyMul p.1 p.2)) →
        countHits δ.1 qs G = cnt →
        ∃ g ∈ G, ∃ ltg : MpolyTerm,
          g.terms.head? = some ltg ∧ mpolyExpDivides ltf.exp ltg.exp = true := by
      intro δ
      induction δ using (mpolyExpLt_wf nv).induction with
      | _ δ ihδ =>
        intro cnt
        refine Nat.strongRecOn cnt fun cnt ihCnt => ?_
        intro d qs hd hQsLen hQsCan hEq hLe hCnt
        have hScCoeff : mpolyCoeffAt (gbScale d f) ltf.exp = d * ltf.coeff := by
          rw [gbScale_eq_mpolyScale, mpolyCoeffAt_scale]
          unfold mpolyCoeffAt; rw [hfT, mpolyTermsCoeffAt_sorted_head (hfT ▸ hfCan.2)]
        have hScNz : mpolyCoeffAt (gbScale d f) ltf.exp ≠ 0 := by
          rw [hScCoeff]; exact Int.mul_ne_zero (by omega) hltfNz
        cases hCmp : mpolyExpCmp ltf.exp δ.1 with
        | gt =>
          have hlcLe := gbLinearComb_leadLe nv qs G hQsCan hGCan hLe
          have hlcCan := (gbLinearComb_isCanonical nv qs G hQsCan hGCan).2
          have h0 := (mpolyLeadLe_iff_coeffAt_zero hlcCan).mp hlcLe ltf.exp hCmp
          rw [← hEq] at h0; exact absurd h0 hScNz
        | eq =>
          have hδEq : ltf.exp = δ.1 := (mpolyExpCmp_eq_iff _ _).mp hCmp
          have hExNz : ∃ p ∈ qs.zip G, mpolyCoeffAt (mpolyMul p.1 p.2) δ.1 ≠ 0 :=
            Classical.byContradiction fun hall => by
              have h0 : mpolyCoeffAt (gbLinearComb nv qs G) δ.1 = 0 := by
                rw [gbLinearComb_coeffAt]
                exact foldl_int_zero_of_forall _ _ fun p hp =>
                  Classical.byContradiction fun hne => hall ⟨p, hp, hne⟩
              rw [← hEq, ← hδEq] at h0; exact hScNz h0
          obtain ⟨⟨q, g⟩, hmem, hnz⟩ := hExNz
          have hqOk := hQsCan q (List.of_mem_zip hmem).1
          have hgOk := hG g (List.of_mem_zip hmem).2
          have hqNz : q.terms ≠ [] := fun hnil => by
            dsimp only at hnz
            have hzm : mpolyMul (mpolyZero nv) g = mpolyZero nv := by
              rw [← hgOk.1]; exact mpolyZero_mul (bmCanonLenOk hgOk.2.1)
            rw [bmEqZero_of_terms_nil hqOk.1 hnil, hzm, mpolyCoeffAt_zero] at hnz
            exact hnz rfl
          obtain ⟨ltq, rq, hqT⟩ := List.exists_cons_of_ne_nil hqNz
          obtain ⟨ltg, rg, hgT⟩ := List.exists_cons_of_ne_nil hgOk.2.2
          obtain ⟨rm, hmT⟩ := mpolyMul_lead_term hqOk.2 hgOk.2.1 (hqOk.1.trans hgOk.1.symm) hqT hgT
          have hMulCan := mpolyMul_isCanonical (bmCanonLenOk hqOk.2) (bmCanonLenOk hgOk.2.1)
            (hqOk.1.trans hgOk.1.symm)
          have hSumEq : mpolyExpAdd ltq.exp ltg.exp = δ.1 := by
            have hleQG := hLe (q, g) hmem
            simp only [mpolyLeadLe, hmT] at hleQG
            cases hc : mpolyExpCmp (mpolyExpAdd ltq.exp ltg.exp) δ.1 with
            | eq => exact (mpolyExpCmp_eq_iff _ _).mp hc
            | gt => exact absurd hc hleQG
            | lt =>
              have h0 : mpolyCoeffAt (mpolyMul q g) δ.1 = 0 := by
                unfold mpolyCoeffAt; rw [hmT]
                exact mpolyTermsCoeffAt_sorted_gt_zero (hmT ▸ hMulCan.2)
                  ((mpolyExpCmp_gt_iff_lt _ _).mpr hc)
              exact absurd h0 hnz
          have hltqLen : ltq.exp.length = nv :=
            (hqOk.2.1 ltq (by rw [hqT]; exact List.Mem.head _)).2.trans hqOk.1
          have hltgLen : ltg.exp.length = nv :=
            (hgOk.2.1.1 ltg (by rw [hgT]; exact List.Mem.head _)).2.trans hgOk.1
          refine ⟨g, (List.of_mem_zip hmem).2, ltg, by rw [hgT]; rfl, ?_⟩
          rw [hδEq, ← hSumEq]
          exact mpolyExpDivides_of_add_left (hltqLen.trans hltgLen.symm)
        | lt =>
          have hδZero : mpolyCoeffAt (gbLinearComb nv qs G) δ.1 = 0 := by
            rw [← hEq, gbScale_eq_mpolyScale, mpolyCoeffAt_scale]
            have h0 : mpolyCoeffAt f δ.1 = 0 := by
              unfold mpolyCoeffAt; rw [hfT]
              exact mpolyTermsCoeffAt_sorted_gt_zero (hfT ▸ hfCan.2)
                ((mpolyExpCmp_gt_iff_lt _ _).mpr hCmp)
            rw [h0]; exact Int.mul_zero d
          match cnt with
          | 0 =>
            have hAllLt : ∀ p ∈ qs.zip G, mpolyLeadLt δ.1 (mpolyMul p.1 p.2) := by
              intro p hp
              have hno : mpolyHitsExp δ.1 (mpolyMul p.1 p.2) = false := by
                have h := List.countP_eq_zero.mp hCnt p hp
                cases hm : mpolyHitsExp δ.1 (mpolyMul p.1 p.2) <;> simp [hm] at h ⊢
              have hleP := hLe p hp
              cases ht : (mpolyMul p.1 p.2).terms with
              | nil => simp only [mpolyLeadLt, ht]
              | cons lt _ =>
                simp only [mpolyLeadLe, ht] at hleP
                simp only [mpolyHitsExp, ht, decide_eq_false_iff_not] at hno
                simp only [mpolyLeadLt, ht]
                cases hc : mpolyExpCmp lt.exp δ.1 with
                | lt => rfl
                | eq => exact absurd ((mpolyExpCmp_eq_iff _ _).mp hc) hno
                | gt => exact absurd hc hleP
            have hSomeNe : ∃ p ∈ qs.zip G, (mpolyMul p.1 p.2).terms ≠ [] :=
              Classical.byContradiction fun hAllZ => by
                have h0 : mpolyCoeffAt (gbLinearComb nv qs G) ltf.exp = 0 := by
                  rw [gbLinearComb_coeffAt]
                  exact foldl_int_zero_of_forall _ _ fun p hp => by
                    have hnil : (mpolyMul p.1 p.2).terms = [] :=
                      Classical.byContradiction fun hne => hAllZ ⟨p, hp, hne⟩
                    unfold mpolyCoeffAt; rw [hnil]; rfl
                rw [← hEq] at h0; exact hScNz h0
            obtain ⟨δ', hδ'Lt, hδ'Le⟩ := exists_max_lead_below hQsCan hGCan hAllLt hSomeNe
            exact ihδ δ' hδ'Lt (countHits δ'.1 qs G) d qs hd hQsLen hQsCan hEq hδ'Le rfl
          | 1 =>
            exact absurd hCnt (countHits_ne_one_of_coeffAt_zero hQsCan hGCan hLe hδZero)
          | m + 2 =>
            obtain ⟨i, j, hij, hj, hHitI, hHitJ⟩ :=
              exists_two_hits_of_ge_two hQsLen (by omega : 2 ≤ countHits δ.1 qs G)
            obtain ⟨d', qs', hd', hLen', hCan', hEq', hLe', hCntLt⟩ :=
              syzygy_reduce_step hG hfnv hfCan δ.2 hd hQsLen hQsCan hEq hLe hij hj
                hHitI hHitJ (hPairs i j hij hj)
            rw [hCnt] at hCntLt
            exact ihCnt (countHits δ.1 qs' G) hCntLt d' qs' hd' hLen' hCan' hEq' hLe' rfl
    obtain ⟨d, qs, hd, hQsLen, hQsCan0, hEq0⟩ := hfMem
    have hQsCan : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q := by
      intro q hq; have h := hQsCan0 q hq; exact ⟨h.1.trans hfnv, h.2⟩
    have hEq : gbScale d f = gbLinearComb nv qs G := by rwa [hfnv] at hEq0
    have hBound : ∃ δ0 : { e : MpolyExp // e.length = nv },
        ∀ p ∈ qs.zip G, mpolyLeadLe δ0.1 (mpolyMul p.1 p.2) := by
      have haux : ∀ (l : List (FmpzMpoly × FmpzMpoly)),
          (∀ p ∈ l, p.1.nvars = nv ∧ mpolyIsCanonical p.1 ∧ p.2.nvars = nv ∧ mpolyIsCanonical p.2) →
          ∃ δ0 : { e : MpolyExp // e.length = nv },
            ∀ p ∈ l, mpolyLeadLe δ0.1 (mpolyMul p.1 p.2) := by
        intro l
        induction l with
        | nil => intro _; exact ⟨⟨ltf.exp, hltfLen⟩, fun _ h => nomatch h⟩
        | cons hd tl ih =>
          intro hok
          have hhd := hok hd (List.Mem.head _)
          obtain ⟨δt, hδt⟩ := ih (fun p hp => hok p (List.Mem.tail _ hp))
          have hcanHd := mpolyMul_isCanonical (bmCanonLenOk hhd.2.1) (bmCanonLenOk hhd.2.2.2)
            (hhd.1.trans hhd.2.2.1.symm)
          cases ht : (mpolyMul hd.1 hd.2).terms with
          | nil =>
            refine ⟨δt, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp [mpolyLeadLe, ht]
            · exact hδt p hp'
          | cons lth _ =>
            have hlthLen : lth.exp.length = nv :=
              (hcanHd.1 lth (by rw [ht]; exact List.Mem.head _)).2.trans hhd.1
            cases hcmp : mpolyExpCmp lth.exp δt.1 with
            | gt =>
              refine ⟨⟨lth.exp, hlthLen⟩, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp'
              · simp [mpolyLeadLe, ht, mpolyExpCmp_refl]
              · exact mpolyLeadLe_trans (hδt p hp') (by
                  rw [(mpolyExpCmp_lt_iff_gt _ _).mpr hcmp]; decide)
            | _ =>
              refine ⟨δt, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp'
              · simp [mpolyLeadLe, ht, hcmp]
              · exact hδt p hp'
      exact haux (qs.zip G) (fun p hp =>
        let h1 := hQsCan p.1 (List.of_mem_zip hp).1
        let h2 := hGCan p.2 (List.of_mem_zip hp).2
        ⟨h1.1, h1.2, h2.1, h2.2⟩)
    obtain ⟨δ0, hδ0⟩ := hBound
    exact hInd δ0 (countHits δ0.1 qs G) d qs hd hQsLen hQsCan hEq hδ0 rfl

/-! ## 5. Leading-Monomial Preservation Helpers for `divrem_ideal_q` -/

theorem divremQ_init_leadLe {F : FmpzMpoly} {Gs : List FmpzMpoly}
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g) :
    (∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp F) ∧
    (∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ (List.replicate Gs.length (mpolyZero F.nvars)).zip Gs,
        mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) := by
  refine ⟨fun _ hF => mpolyLeadLe_self hF, fun _ _ p hp => ?_⟩
  have h1 := List.eq_of_mem_replicate (List.of_mem_zip hp).1
  have h2 := hcanGs p.2 (List.of_mem_zip hp).2
  rw [h1, ← h2.1, mpolyZero_mul (bmCanonLenOk h2.2)]; trivial

theorem divremQ_miss_leadLe {F P : FmpzMpoly} {p0 : MpolyTerm} {pRest : List MpolyTerm}
    (hcanP : mpolyIsCanonical P) (hP : P.terms = p0 :: pRest)
    (hLeadP : ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P) :
    ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp ⟨F.nvars, pRest⟩ := by
  intro ltf hF
  have hleP := hLeadP ltf hF
  simp only [mpolyLeadLe, hP] at hleP
  cases hpR : pRest with
  | nil => simp only [mpolyLeadLe]
  | cons p1 _ =>
    have hlt : mpolyExpCmp p1.exp p0.exp = .lt :=
      (mpolyExpCmp_gt_iff_lt _ _).mp
        (mpolyTermsSorted_head_gt (hP ▸ hcanP.2) p1 (by rw [hpR]; exact List.Mem.head _))
    exact mpolyLeadLe_trans (by simp only [mpolyLeadLe, hlt]; decide) hleP

theorem divremQ_hit_leadLe {F P P' Prod Qhit' : FmpzMpoly} {Qs Gs : List FmpzMpoly}
    {s : Int} {hit : Nat} {p0 : MpolyTerm} {pRest prodRest : List MpolyTerm}
    (hQsLen : Qs.length = Gs.length) (hhit : hit < Gs.length)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hProdCan : mpolyIsCanonical Prod) (hProdNv : Prod.nvars = F.nvars)
    (hP : P.terms = p0 :: pRest)
    (hSubLt : ∀ r ∈ P'.terms, mpolyExpCmp r.exp p0.exp = .lt)
    (hProdLead : Prod.terms = ⟨s * p0.coeff, p0.exp⟩ :: prodRest)
    (hmulAdd : mpolyMul Qhit' (Gs[hit]'hhit) =
      mpolyAdd (mpolyMul (gbScale s (Qs[hit]'(by omega))) (Gs[hit]'hhit)) Prod)
    (hLeadP : ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P)
    (hLeadQs : ∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) :
    (∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P') ∧
    (∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ ((Qs.map (gbScale s)).set hit Qhit').zip Gs,
        mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) := by
  refine ⟨fun ltf hF => ?_, fun ltf hF p hp => ?_⟩
  · have hleP := hLeadP ltf hF
    simp only [mpolyLeadLe, hP] at hleP
    cases hP' : P'.terms with
    | nil => simp only [mpolyLeadLe, hP']
    | cons r0 _ =>
      have hlt := hSubLt r0 (by rw [hP']; exact List.Mem.head _)
      exact mpolyLeadLe_trans (by simp only [mpolyLeadLe, hP', hlt]; decide) hleP
  · have hleP := hLeadP ltf hF
    simp only [mpolyLeadLe, hP] at hleP
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    rw [List.length_zip, List.length_set, List.length_map, hQsLen, Nat.min_self] at hk
    simp only [List.getElem_zip]
    have hqk := hcanQs (Qs[k]'(by omega)) (List.getElem_mem _)
    have hgk := hcanGs (Gs[k]'hk) (List.getElem_mem hk)
    have hOldMem : (Qs[k]'(by omega), Gs[k]'hk) ∈ Qs.zip Gs := by
      have h := List.getElem_mem (l := Qs.zip Gs) (n := k) (by simp [hQsLen, hk])
      simpa [List.getElem_zip] using h
    have hOldLe := hLeadQs ltf hF _ hOldMem
    have hMulKCan := mpolyMul_isCanonical (bmCanonLenOk hqk.2) (bmCanonLenOk hgk.2)
      (hqk.1.trans hgk.1.symm)
    by_cases hkh : hit = k
    · subst hkh
      rw [List.getElem_set_self, hmulAdd,
        mul_gbScale_left_pub s hqk.2 hgk.2 (hqk.1.trans hgk.1.symm)]
      have hProdLe : mpolyLeadLe ltf.exp Prod := by
        simp only [mpolyLeadLe, hProdLead]; exact hleP
      exact mpolyLeadLe_add (gbScale_isCanonical s _ hMulKCan) hProdCan
        (hqk.1.trans hProdNv.symm) (mpolyLeadLe_scale s hMulKCan hOldLe) hProdLe
    · rw [List.getElem_set_ne hkh, List.getElem_map,
        mul_gbScale_left_pub s hqk.2 hgk.2 (hqk.1.trans hgk.1.symm)]
      exact mpolyLeadLe_scale s hMulKCan hOldLe

#assert_std3 mpolyExpLt_wf
#assert_std3 mpolyMul_lead_term
#assert_std3 pairStrictStdRep_of_disjoint
#assert_std3 pairStrictStdRep_of_spoly_zero
#assert_std3 divrem_zero_pairStrictStdRep
#assert_std3 divrem_append_pairStrictStdRep
#assert_std3 pairStrictStdRep_append
#assert_std3 buchberger_criterion
#assert_std3 divremQ_hit_leadLe

end

end LeanQbe.T.Examples.Flint.Proofs
