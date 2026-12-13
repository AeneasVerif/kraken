/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
import LeanQbe.T.Examples.Flint.Proofs.GroebnerCert
import LeanQbe.T.Examples.Flint.Proofs.GroebnerScale
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `fmpz_mpoly_divrem_ideal_q` (`Flint/Proofs/GroebnerDivremQ.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for:
* `fmpz_mpoly_divrem_ideal_q_wp`: proves `fmpz_mpoly_divrem_ideal_q` satisfies
  `fmpzMpolyDivremIdealQSpec` (non-monic multivariate pseudo-division over `ℚ[x_0, ..., x_{n-1}]`
  producing positive integer scale `d > 0` and reduced remainder `r` certifying
  `∃ Qs, mpolyDivremIdealQSpec d Qs r f Gs`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Non-Monic Pseudo-Division Algebra Helpers -/

private theorem divremQ_termsSorted_map_scale (s : Int) :
    ∀ ts : List MpolyTerm, mpolyTermsSorted ts →
      mpolyTermsSorted (ts.map fun t => ⟨s * t.coeff, t.exp⟩)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨h.1, divremQ_termsSorted_map_scale s (b :: rest) h.2⟩

private theorem divremQ_gbScale_direct {s : Int} {P : FmpzMpoly}
    (hcan : mpolyIsCanonical P) (hs : s ≠ 0) :
    gbScale s P = ⟨P.nvars, P.terms.map fun t => ⟨s * t.coeff, t.exp⟩⟩ := by
  let Q : FmpzMpoly := ⟨P.nvars, P.terms.map fun t => ⟨s * t.coeff, t.exp⟩⟩
  have hcanQ : mpolyIsCanonical Q := by
    refine ⟨fun t ht => ?_, divremQ_termsSorted_map_scale s P.terms hcan.2⟩
    rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
    have h0 := hcan.1 t0 ht0
    exact ⟨Int.mul_ne_zero hs h0.1, h0.2⟩
  exact mpolyCanon_of_isCanonical hcanQ

private theorem divremQ_gbScale_one {P : FmpzMpoly} (hcan : mpolyIsCanonical P) :
    gbScale 1 P = P := by
  rw [divremQ_gbScale_direct hcan (by decide)]
  cases P with | mk nv ts => congr 1; induction ts with | nil => rfl | cons _ _ _ => simp

private theorem divremQ_gbScale_mul_assoc (d s : Int) (F : FmpzMpoly) (hcanF : mpolyIsCanonical F) :
    gbScale s (gbScale d F) = gbScale (d * s) F := by
  apply mpolyIsCanonical_ext (gbScale_isCanonical s _ (gbScale_isCanonical d F hcanF))
    (gbScale_isCanonical (d * s) F hcanF) rfl
  intro e
  rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
    mpolyCoeffAt_scale, mpolyCoeffAt_scale, mpolyCoeffAt_scale, ← Int.mul_assoc, Int.mul_comm s d]

private theorem divremQ_mul_gbScale_left (s : Int) {q g : FmpzMpoly}
    (hq : mpolyIsCanonical q) (hg : mpolyIsCanonical g) (hnv : q.nvars = g.nvars) :
    mpolyMul (gbScale s q) g = gbScale s (mpolyMul q g) := by
  have hmulC := mpolyMul_isCanonical (fun t ht => (hq.1 t ht).2) (fun t ht => (hg.1 t ht).2) hnv
  rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
    mpolyScale_eq_mul_const s (fun t ht => (hq.1 t ht).2),
    mpolyScale_eq_mul_const s (fun t ht => (hmulC.1 t ht).2),
    show (mpolyMul q g).nvars = q.nvars from rfl]
  exact mpolyMul_assoc (fun t ht => ((mpolyConst_isCanonical q.nvars s).1 t ht).2)
    (fun t ht => (hq.1 t ht).2) (fun t ht => (hg.1 t ht).2) (mpolyConst_nvars q.nvars s) hnv

private theorem divremQ_foldl_scale_coeffAt (s : Int) (e : MpolyExp) :
    ∀ (qs gs : List FmpzMpoly), (∀ q ∈ qs, mpolyIsCanonical q) → (∀ g ∈ gs, mpolyIsCanonical g) →
      (∀ p ∈ qs.zip gs, p.1.nvars = p.2.nvars) →
      ((qs.map (gbScale s)).zip gs).foldl (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 =
      s * (qs.zip gs).foldl (fun a p => a + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | q :: qs, g :: gs, hqs, hgs, hnv => by
    have hs : ∀ (l : List (FmpzMpoly × FmpzMpoly)) (a : Int),
        l.foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) a =
          a + l.foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 := by
      intro l; induction l with
      | nil => intro a; simp
      | cons hd tl ih =>
        intro a; simp only [List.foldl_cons, Int.zero_add]
        rw [ih, ih (mpolyCoeffAt _ e)]; omega
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, Int.zero_add]
    rw [hs ((qs.map (gbScale s)).zip gs), hs (qs.zip gs),
      divremQ_mul_gbScale_left s (hqs q (List.mem_cons_self ..)) (hgs g (List.mem_cons_self ..))
        (hnv (q, g) (List.mem_cons_self ..)), gbScale_eq_mpolyScale, mpolyCoeffAt_scale,
      divremQ_foldl_scale_coeffAt s e qs gs (fun x hx => hqs x (List.mem_cons_of_mem q hx))
        (fun x hx => hgs x (List.mem_cons_of_mem g hx))
        (fun p hp => hnv p (List.mem_cons_of_mem (q, g) hp)), Int.mul_add]

private theorem dqLeadLe_iff {b : MpolyExp} {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    mpolyLeadLe b p ↔ ∀ e, mpolyExpCmp e b = .gt → mpolyCoeffAt p e = 0 := by
  cases ht : p.terms with
  | nil => simp only [mpolyLeadLe, ht, true_iff]; intro e _; unfold mpolyCoeffAt; rw [ht]; rfl
  | cons lt _ =>
    simp only [mpolyLeadLe, ht]; constructor
    · intro hle e hgt
      have hge : mpolyExpCmp b lt.exp = .gt ∨ mpolyExpCmp b lt.exp = .eq := by
        cases hc : mpolyExpCmp lt.exp b with
        | lt => exact Or.inl ((mpolyExpCmp_gt_iff_lt _ _).mpr hc)
        | eq => rw [(mpolyExpCmp_eq_iff _ _).mp hc, mpolyExpCmp_refl]; exact Or.inr rfl
        | gt => exact absurd hc hle
      unfold mpolyCoeffAt; rw [ht]
      exact mpolyTermsCoeffAt_sorted_gt_zero (ht ▸ hp.2) (mpolyExpCmp_gt_ge_trans hgt hge)
    · intro hall hgt
      have h0 := hall lt.exp hgt; unfold mpolyCoeffAt at h0
      rw [ht, mpolyTermsCoeffAt_sorted_head (ht ▸ hp.2)] at h0
      exact (hp.1 lt (by rw [ht]; exact List.Mem.head _)).1 h0

private theorem dqLeadLe_lt_le {b1 b2 : MpolyExp} {e : MpolyExp}
    (h1 : mpolyExpCmp e b1 = .lt) (h2 : mpolyExpCmp b1 b2 ≠ .gt) : mpolyExpCmp e b2 ≠ .gt := by
  have hge2 : mpolyExpCmp b2 b1 = .gt ∨ mpolyExpCmp b2 b1 = .eq := by
    cases hc : mpolyExpCmp b1 b2 with
    | lt => exact Or.inl ((mpolyExpCmp_gt_iff_lt _ _).mpr hc)
    | eq => rw [(mpolyExpCmp_eq_iff _ _).mp hc, mpolyExpCmp_refl]; exact Or.inr rfl
    | gt => exact absurd hc h2
  have hgt := mpolyExpCmp_ge_gt_trans hge2 ((mpolyExpCmp_gt_iff_lt _ _).mpr h1)
  rw [(mpolyExpCmp_lt_iff_gt _ _).mpr hgt]; decide

private theorem dqLeadLe_scale {b : MpolyExp} (s : Int) {p : FmpzMpoly}
    (hp : mpolyIsCanonical p) (h : mpolyLeadLe b p) : mpolyLeadLe b (gbScale s p) := by
  rw [dqLeadLe_iff (gbScale_isCanonical s p hp)]; intro e he
  rw [gbScale_eq_mpolyScale, mpolyCoeffAt_scale, (dqLeadLe_iff hp).mp h e he, Int.mul_zero]

private theorem dqLeadLe_add {b : MpolyExp} {a c : FmpzMpoly}
    (ha : mpolyIsCanonical a) (hc : mpolyIsCanonical c) (hnv : a.nvars = c.nvars)
    (hla : mpolyLeadLe b a) (hlc : mpolyLeadLe b c) : mpolyLeadLe b (mpolyAdd a c) := by
  rw [dqLeadLe_iff (mpolyAdd_isCanonical (fun t ht => (ha.1 t ht).2)
    (fun t ht => (hc.1 t ht).2) hnv)]
  intro e he
  rw [mpolyCoeffAt_add, (dqLeadLe_iff ha).mp hla e he, (dqLeadLe_iff hc).mp hlc e he]; rfl

private theorem divremQ_mpolyIdealSum_eq_add_gbLinearComb (nv : Nat)
    (Qs Gs : List FmpzMpoly) (X : FmpzMpoly)
    (hXnv : X.nvars = nv) (hXcan : mpolyIsCanonical X)
    (hQs : ∀ q ∈ Qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hGs : ∀ g ∈ Gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    mpolyIdealSum Qs Gs X = mpolyAdd (gbLinearComb nv Qs Gs) X := by
  have hlc := gbLinearComb_isCanonical nv Qs Gs hQs hGs
  have hL : mpolyIsCanonical (mpolyIdealSum Qs Gs X) :=
    mpolyIdealSum_isCanonical Qs Gs X hXcan
      (fun q hq => let h := hQs q hq; ⟨fun t ht => (h.2.1 t ht).2, h.1.trans hXnv.symm⟩)
      (fun g hg => let h := hGs g hg; ⟨fun t ht => (h.2.1 t ht).2, h.1.trans hXnv.symm⟩)
  have hR : mpolyIsCanonical (mpolyAdd (gbLinearComb nv Qs Gs) X) :=
    mpolyAdd_isCanonical (fun t ht => (hlc.2.1 t ht).2)
      (fun t ht => (hXcan.1 t ht).2) (hlc.1.trans hXnv.symm)
  apply mpolyIsCanonical_ext hL hR (by rw [mpolyIdealSum_nvars, hXnv]; exact hlc.1.symm)
  intro e; rw [mpolyIdealSum_coeffAt, mpolyCoeffAt_add]
  change mpolyCoeffAt X e + _ = mpolyCoeffAt (mpolyIdealSum Qs Gs (mpolyZero nv)) e + _
  rw [mpolyIdealSum_coeffAt, mpolyCoeffAt_zero]; omega

private theorem divremQ_hit_step {F P Rem : FmpzMpoly} {Qs Gs : List FmpzMpoly}
    {d s qc : Int} {hit : Nat} {p0 g0 : MpolyTerm} {pRest gRest : List MpolyTerm}
    {qexp : MpolyExp}
    (hdPos : 0 < d) (hsPos : 0 < s) (hqcEq : qc * g0.coeff = s * p0.coeff)
    (hQsLen : Qs.length = Gs.length) (hhit : hit < Gs.length)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars)
    (hcanF : mpolyIsCanonical F) (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hu32P : mpolyExpsU32 P.terms)
    (hP : P.terms = p0 :: pRest) (hG : (Gs[hit]'hhit).terms = g0 :: gRest)
    (hdiv : mpolyExpDivides p0.exp g0.exp = true)
    (hqexp : qexp = mpolyExpSub p0.exp g0.exp)
    (hRed : mpolyIsReduced Gs Rem)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt)
    (hLeadP : ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P)
    (hLeadQs : ∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) :
    let P1 := gbScale s P
    let Rem1 := gbScale s Rem
    let Prod := mpolyMulTermSpec (Gs[hit]'hhit) qc qexp
    let P' := mpolySub P1 Prod
    let Qs1 := Qs.map (gbScale s)
    let Qhit' := mpolyAdd (Qs1[hit]'(by simp [Qs1, hQsLen, hhit]))
      (mpolyMonomial F.nvars qc qexp)
    let Qs' := Qs1.set hit Qhit'
    0 < d * s ∧
    P'.nvars = F.nvars ∧ Rem1.nvars = F.nvars ∧
    Qs'.length = Gs.length ∧
    (∀ q ∈ Qs', q.nvars = F.nvars ∧ mpolyIsCanonical q) ∧
    mpolyIsReduced Gs Rem1 ∧
    mpolyIdealSum Qs' Gs (mpolyAdd Rem1 P') = gbScale (d * s) F ∧
    (∀ t ∈ Rem1.terms, ∀ r ∈ P'.terms, mpolyExpCmp t.exp r.exp = .gt) ∧
    (∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P') ∧
    (∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs'.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) ∧
    (mpolyExpsU32 Prod.terms → mpolyLeadMeasure P' < mpolyLeadMeasure P) := by
  have hsNe : s ≠ 0 := by omega
  have hp0Mem : p0 ∈ P.terms := by rw [hP]; exact List.mem_cons_self ..
  have hp0Nz : p0.coeff ≠ 0 := (hcanP.1 p0 hp0Mem).1
  have hp0Len : p0.exp.length = F.nvars := (hcanP.1 p0 hp0Mem).2.trans hPNv
  obtain ⟨hGnv, hcanG⟩ := hcanGs (Gs[hit]'hhit) (List.getElem_mem hhit)
  have hg0Len : g0.exp.length = F.nvars :=
    (hcanG.1 g0 (by rw [hG]; exact List.mem_cons_self ..)).2.trans hGnv
  have hqcNz : qc ≠ 0 := fun h0 => by
    rw [h0, Int.zero_mul] at hqcEq; exact Int.mul_ne_zero hsNe hp0Nz hqcEq.symm
  have hqeLen : qexp.length = F.nvars := by rw [hqexp, mpolyExpSub_length _ _ (by omega), hp0Len]
  have haddCancel' : mpolyExpAdd g0.exp qexp = p0.exp := by
    rw [mpolyExpAdd_comm, hqexp]; exact mpolyExpAdd_sub_cancel hdiv
  let P1 := gbScale s P; let Rem1 := gbScale s Rem
  let Prod := mpolyMulTermSpec (Gs[hit]'hhit) qc qexp; let P' := mpolySub P1 Prod
  let Qs1 := Qs.map (gbScale s); let Qhit := Qs1[hit]'(by simp [Qs1, hQsLen, hhit])
  let M := mpolyMonomial F.nvars qc qexp; let Qhit' := mpolyAdd Qhit M; let Qs' := Qs1.set hit Qhit'
  have hP1Dir : P1 = ⟨P.nvars, P.terms.map fun t => ⟨s * t.coeff, t.exp⟩⟩ :=
    divremQ_gbScale_direct hcanP hsNe
  have hRem1Dir : Rem1 = ⟨Rem.nvars, Rem.terms.map fun t => ⟨s * t.coeff, t.exp⟩⟩ :=
    divremQ_gbScale_direct hcanRem hsNe
  have hP1Can : mpolyIsCanonical P1 := gbScale_isCanonical s P hcanP
  have hRem1Can : mpolyIsCanonical Rem1 := gbScale_isCanonical s Rem hcanRem
  have hP1Lead : P1.terms = ⟨s * p0.coeff, p0.exp⟩ ::
      (pRest.map fun t => ⟨s * t.coeff, t.exp⟩) := by rw [hP1Dir, hP]; rfl
  have hP1U32 : mpolyExpsU32 P1.terms := fun t ht => by
    rw [hP1Dir] at ht; rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩; exact hu32P t0 ht0
  have hP1Meas : mpolyLeadMeasure P1 = mpolyLeadMeasure P := by
    unfold mpolyLeadMeasure; rw [hP1Lead, hP]
  have hProdCan : mpolyIsCanonical Prod :=
    mpolyMulTerm_isCanonical qc (fun t ht => (hcanG.1 t ht).2) (by omega)
  have hProdLead : Prod.terms = ⟨s * p0.coeff, p0.exp⟩ ::
      (gRest.map fun t => ⟨t.coeff * qc, mpolyExpAdd t.exp qexp⟩) := by
    have h := mpolyMulTerm_direct hcanG hqcNz (by omega : qexp.length = (Gs[hit]'hhit).nvars)
    change (mpolyMulTerm (Gs[hit]'hhit) qc qexp).terms = _
    rw [h, hG]; simp only [List.map_cons, Int.mul_comm g0.coeff qc, hqcEq, haddCancel']
  have hSubLt : ∀ r ∈ P'.terms, mpolyExpCmp r.exp p0.exp = .lt := by
    have h0 := mpolySub_cancel_lead hP1Can hProdCan
      (by dsimp [P1, Prod, gbScale, mpolyMulTermSpec, mpolyCanon]; omega) hP1Lead hProdLead
    exact fun r hr => h0 r hr
  have hcanQs1 : ∀ q ∈ Qs1, q.nvars = F.nvars ∧ mpolyIsCanonical q := fun q hq => by
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩; have h := hcanQs q0 hq0
    exact ⟨h.1, gbScale_isCanonical s q0 h.2⟩
  have hQhitOk : Qhit.nvars = F.nvars ∧ mpolyIsCanonical Qhit := hcanQs1 Qhit (List.getElem_mem _)
  have hMCan : mpolyIsCanonical M := mpolyMonomial_isCanonical qc hqeLen
  have hMNv : M.nvars = F.nvars := by simp [M, mpolyMonomial, hqcNz]
  have hQhit'Can : mpolyIsCanonical Qhit' :=
    mpolyAdd_isCanonical (fun t ht => (hQhitOk.2.1 t ht).2)
      (fun t ht => (hMCan.1 t ht).2) (hQhitOk.1.trans hMNv.symm)
  have hcanQs' : ∀ q ∈ Qs', q.nvars = F.nvars ∧ mpolyIsCanonical q := fun q hq => by
    rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
    by_cases hjeq : j = hit
    · subst hjeq; simp only [Qs', List.getElem_set_self]; exact ⟨hQhitOk.1, hQhit'Can⟩
    · simp only [Qs', List.getElem_set_ne (Ne.symm hjeq)]; exact hcanQs1 _ (List.getElem_mem _)
  have hRed1 : mpolyIsReduced Gs Rem1 := fun t ht g hg => by
    rw [hRem1Dir] at ht; rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩; exact hRed t0 ht0 g hg
  have hProdEq : Prod = mpolyMul M (Gs[hit]'hhit) := by
    have hlenG : mpolyExpLenOk (Gs[hit]'hhit) := fun t ht => (hcanG.1 t ht).2
    have hlenM : mpolyExpLenOk (mpolyMonomial (Gs[hit]'hhit).nvars qc qexp) := fun t ht =>
      ((mpolyMonomial_isCanonical qc (by omega : qexp.length = (Gs[hit]'hhit).nvars)).1 t ht).2
    have h1 := mpolyMulTerm_eq_mul (p := Gs[hit]'hhit) qc (e := qexp) hlenG (by omega)
    have h2 := mpolyMul_comm hlenG hlenM (by simp [mpolyMonomial, hqcNz])
    change mpolyMulTerm (Gs[hit]'hhit) qc qexp = _; rw [h1, h2, hGnv]
  have hmulAdd : mpolyMul Qhit' (Gs[hit]'hhit) =
      mpolyAdd (mpolyMul Qhit (Gs[hit]'hhit)) Prod := by
    rw [mpolyAdd_mul (fun t ht => (hQhitOk.2.1 t ht).2)
      (fun t ht => (hMCan.1 t ht).2) (fun t ht => (hcanG.1 t ht).2)
      (hQhitOk.1.trans hMNv.symm) (hMNv.trans hGnv.symm), ← hProdEq]
  have hInvEq' : mpolyIdealSum Qs' Gs (mpolyAdd Rem1 P') = gbScale (d * s) F := by
    have hP'Can : mpolyIsCanonical P' :=
      mpolySub_isCanonical (fun t ht => (hP1Can.1 t ht).2)
        (fun t ht => (hProdCan.1 t ht).2)
        (by dsimp [P1, Prod, gbScale, mpolyMulTermSpec, mpolyCanon]; omega)
    have hAddCan : mpolyIsCanonical (mpolyAdd Rem1 P') :=
      mpolyAdd_isCanonical (fun t ht => (hRem1Can.1 t ht).2)
        (fun t ht => (hP'Can.1 t ht).2)
        (by dsimp [Rem1, P', P1, gbScale, mpolySub, mpolyCanon]; omega)
    have hSumCan : mpolyIsCanonical (mpolyIdealSum Qs' Gs (mpolyAdd Rem1 P')) :=
      mpolyIdealSum_isCanonical Qs' Gs _ hAddCan
        (fun q hq => let h := hcanQs' q hq;
          ⟨fun t ht => (h.2.1 t ht).2, by dsimp [Rem1, gbScale, mpolyAdd, mpolyCanon]; omega⟩)
        (fun g hg => let h := hcanGs g hg;
          ⟨fun t ht => (h.2.1 t ht).2, by dsimp [Rem1, gbScale, mpolyAdd, mpolyCanon]; omega⟩)
    apply mpolyIsCanonical_ext hSumCan (gbScale_isCanonical (d * s) F hcanF)
      (by rw [mpolyIdealSum_nvars]; dsimp [Rem1, gbScale, mpolyAdd, mpolyCanon]; exact hRemNv)
    intro e
    have hzipNv : ∀ p ∈ Qs.zip Gs, p.1.nvars = p.2.nvars := fun p hp =>
      (hcanQs p.1 (List.of_mem_zip hp).1).1.trans (hcanGs p.2 (List.of_mem_zip hp).2).1.symm
    have hsc := congrArg (fun p => mpolyCoeffAt p e)
      ((divremQ_gbScale_mul_assoc d s F hcanF).symm.trans (congrArg (gbScale s) hInvEq.symm))
    rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, mpolyCoeffAt_scale, mpolyCoeffAt_scale,
      mpolyIdealSum_coeffAt, mpolyCoeffAt_add, Int.mul_add, Int.mul_add] at hsc
    dsimp only [P', Rem1, P1, Qs1]
    rw [mpolyIdealSum_coeffAt, mpolyIdealSum_set_coeffAt (Qs.map (gbScale s)) Gs hit Qhit'
        (by simp [hQsLen, hhit]) (by simp [hQsLen]) e,
      hmulAdd, mpolyCoeffAt_add, mpolyCoeffAt_add, mpolyCoeffAt_sub,
      gbScale_eq_mpolyScale, mpolyCoeffAt_scale, gbScale_eq_mpolyScale, mpolyCoeffAt_scale,
      gbScale_eq_mpolyScale, mpolyCoeffAt_scale,
      divremQ_foldl_scale_coeffAt s e Qs Gs (fun q hq => (hcanQs q hq).2)
        (fun g hg => (hcanGs g hg).2) hzipNv, hsc]
    dsimp only [Qhit, Qs1]; omega
  refine ⟨Int.mul_pos hdPos hsPos,
    by dsimp [P', P1, gbScale, mpolySub, mpolyCanon]; exact hPNv,
    by dsimp [Rem1, gbScale, mpolyCanon]; exact hRemNv,
    by simp [hQsLen], hcanQs', hRed1, hInvEq', ?_, ?_, ?_, fun hu32Prod => ?_⟩
  · intro t ht r hr; change t ∈ Rem1.terms at ht; rw [hRem1Dir] at ht
    rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
    exact mpolyExpCmp_gt_trans (hOrderR t0 ht0 p0 hp0Mem)
      ((mpolyExpCmp_gt_iff_lt _ _).mpr (hSubLt r hr))
  · intro ltf hF; have hleP := hLeadP ltf hF; simp only [mpolyLeadLe, hP] at hleP
    change mpolyLeadLe ltf.exp P'
    cases hP' : P'.terms with
    | nil => simp only [mpolyLeadLe, hP']
    | cons r0 _ =>
      simp only [mpolyLeadLe, hP']
      exact dqLeadLe_lt_le (hSubLt r0 (by rw [hP']; exact List.Mem.head _)) hleP
  · intro ltf hF p hp; have hleP := hLeadP ltf hF; simp only [mpolyLeadLe, hP] at hleP
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    rw [List.length_zip, List.length_set, List.length_map, hQsLen, Nat.min_self] at hk
    simp only [List.getElem_zip]
    have hqk := hcanQs (Qs[k]'(by omega)) (List.getElem_mem _)
    have hgk := hcanGs (Gs[k]'hk) (List.getElem_mem hk)
    have hOldLe := hLeadQs ltf hF _ (by
      have h := List.getElem_mem (l := Qs.zip Gs) (n := k) (by simp [hQsLen, hk])
      simpa [List.getElem_zip] using h)
    have hMulK := mpolyMul_isCanonical (fun t ht => (hqk.2.1 t ht).2)
      (fun t ht => (hgk.2.1 t ht).2) (hqk.1.trans hgk.1.symm)
    by_cases hkh : hit = k
    · subst hkh; simp only [List.getElem_set_self]
      rw [hmulAdd]; dsimp only [Qhit, Qs1]; rw [List.getElem_map,
        divremQ_mul_gbScale_left s hqk.2 hgk.2 (hqk.1.trans hgk.1.symm)]
      exact dqLeadLe_add (gbScale_isCanonical s _ hMulK) hProdCan (hqk.1.trans hGnv.symm)
        (dqLeadLe_scale s hMulK hOldLe) (by simp only [mpolyLeadLe, hProdLead]; exact hleP)
    · simp only [List.getElem_set_ne hkh, List.getElem_map]
      rw [divremQ_mul_gbScale_left s hqk.2 hgk.2 (hqk.1.trans hgk.1.symm)]
      exact dqLeadLe_scale s hMulK hOldLe
  · rw [← hP1Meas]
    exact mpolySub_cancel_lead_measure hP1Can hProdCan
      (by dsimp [P1, Prod, gbScale, mpolyMulTermSpec, mpolyCanon]; omega)
      hP1U32 hu32Prod hP1Lead hProdLead

private theorem divremQ_miss_step {F P Rem : FmpzMpoly} {Qs Gs : List FmpzMpoly}
    {d : Int} {p0 : MpolyTerm} {pRest : List MpolyTerm}
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars)
    (hcanF : mpolyIsCanonical F) (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hu32P : mpolyExpsU32 P.terms) (hP : P.terms = p0 :: pRest)
    (hIndivP0 : ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides p0.exp lt.exp = false | [] => True)
    (hRed : mpolyIsReduced Gs Rem)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt)
    (hLeadP : ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P) :
    let Rem' : FmpzMpoly := ⟨F.nvars, Rem.terms ++ [p0]⟩
    let P' : FmpzMpoly := ⟨F.nvars, pRest⟩
    mpolyIsCanonical Rem' ∧ mpolyIsCanonical P' ∧
    mpolyIsReduced Gs Rem' ∧
    mpolyIdealSum Qs Gs (mpolyAdd Rem' P') = gbScale d F ∧
    (∀ t ∈ Rem'.terms, ∀ r ∈ P'.terms, mpolyExpCmp t.exp r.exp = .gt) ∧
    (∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P') ∧
    mpolyLeadMeasure P' < mpolyLeadMeasure P := by
  have hp0Mem : p0 ∈ P.terms := by rw [hP]; exact List.mem_cons_self ..
  let Rem' : FmpzMpoly := ⟨F.nvars, Rem.terms ++ [p0]⟩; let P' : FmpzMpoly := ⟨F.nvars, pRest⟩
  have hcanRem' : mpolyIsCanonical Rem' := by
    have hEq : Rem = ⟨F.nvars, Rem.terms⟩ := by cases Rem; simp at hRemNv; subst hRemNv; rfl
    refine mpolyIsCanonical_append_term (hEq ▸ hcanRem) (hcanP.1 p0 hp0Mem).1
      ((hcanP.1 p0 hp0Mem).2.trans hPNv) (fun hne =>
        hOrderR _ (List.getElem_mem (n := Rem.terms.length - 1)
          (by have := list_length_pos_of_ne_nil hne; omega)) p0 hp0Mem)
  have hcanP' : mpolyIsCanonical P' :=
    ⟨fun r hr => let h := hcanP.1 r (by rw [hP]; exact List.mem_cons_of_mem p0 hr);
      ⟨h.1, h.2.trans hPNv⟩, mpolyTermsSorted_tail (hP ▸ hcanP.2)⟩
  have hRed' : mpolyIsReduced Gs Rem' := fun t ht g hg => by
    simp only [Rem', List.mem_append, List.mem_singleton] at ht
    rcases ht with hOld | rfl; exact hRed t hOld g hg; exact hIndivP0 g hg
  have hInvEq' : mpolyIdealSum Qs Gs (mpolyAdd Rem' P') = gbScale d F := by
    have hSumCan := mpolyIdealSum_isCanonical Qs Gs _
      (mpolyAdd_isCanonical (fun t ht => (hcanRem'.1 t ht).2) (fun t ht => (hcanP'.1 t ht).2) rfl)
      (fun q hq => let h := hcanQs q hq; ⟨fun t ht => (h.2.1 t ht).2, h.1⟩)
      (fun g hg => let h := hcanGs g hg; ⟨fun t ht => (h.2.1 t ht).2, h.1⟩)
    apply mpolyIsCanonical_ext hSumCan (gbScale_isCanonical d F hcanF)
      (by rw [mpolyIdealSum_nvars]; rfl)
    intro e
    rw [mpolyIdealSum_coeffAt, ← hInvEq, mpolyIdealSum_coeffAt, mpolyCoeffAt_add, mpolyCoeffAt_add,
      mpolyCoeffAt, mpolyCoeffAt, mpolyCoeffAt, mpolyCoeffAt, mpolyTermsCoeffAt_append_singleton,
      hP, mpolyTermsCoeffAt_cons]; dsimp only [Rem', P']; omega
  have hOrderR' : ∀ t ∈ Rem'.terms, ∀ r ∈ P'.terms, mpolyExpCmp t.exp r.exp = .gt := by
    intro t ht r hr; simp only [Rem', List.mem_append, List.mem_singleton] at ht
    rcases ht with hOld | rfl
    · exact hOrderR t hOld r (by rw [hP]; exact List.mem_cons_of_mem p0 hr)
    · exact mpolyTermsSorted_head_gt (hP ▸ hcanP.2) r hr
  have hMeasDec : mpolyLeadMeasure P' < mpolyLeadMeasure P := by
    unfold mpolyLeadMeasure; rw [hP]
    cases hpR : pRest with
    | nil => dsimp only [P']; rw [hpR]; dsimp only; omega
    | cons p1 ps =>
      dsimp only [P']; rw [hpR]; dsimp only
      have hp1Mem : p1 ∈ P.terms := by
        rw [hP, hpR]; exact List.mem_cons_of_mem p0 (List.mem_cons_self ..)
      have hlen : p1.exp.length = p0.exp.length := by
        have h1 := (hcanP.1 p1 hp1Mem).2; have h2 := (hcanP.1 p0 hp0Mem).2; omega
      have hlt : mpolyExpCmp p1.exp p0.exp = .lt := (mpolyExpCmp_gt_iff_lt _ _).mp
        (mpolyTermsSorted_head_gt (hP ▸ hcanP.2) p1 (by rw [hpR]; exact List.mem_cons_self ..))
      have h := (mpolyExpCmp_lt_iff_lexRank hlen (hu32P p1 hp1Mem) (hu32P p0 hp0Mem)).mp hlt; omega
  refine ⟨hcanRem', hcanP', hRed', hInvEq', hOrderR', fun ltf hF => ?_, hMeasDec⟩
  have hleP := hLeadP ltf hF; simp only [mpolyLeadLe, hP] at hleP
  cases hpR : pRest with
  | nil => simp only [mpolyLeadLe]
  | cons p1 _ =>
    simp only [mpolyLeadLe]
    exact dqLeadLe_lt_le ((mpolyExpCmp_gt_iff_lt _ _).mp
      (mpolyTermsSorted_head_gt (hP ▸ hcanP.2) p1 (by rw [hpR]; exact List.Mem.head _))) hleP

private theorem divremQ_zero_f_spec {F : FmpzMpoly} {Gs : List FmpzMpoly}
    (hcanF : mpolyIsCanonical F) (hFterms : F.terms = [])
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g) :
    ∃ Qs : List FmpzMpoly, mpolyDivremIdealQSpec 1 Qs (mpolyZero F.nvars) F Gs ∧
      (∀ ltf, F.terms.head? = some ltf →
        ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) := by
  refine ⟨List.replicate Gs.length (mpolyZero F.nvars), ⟨by decide, by simp, rfl,
    mpolyZero_isCanonical F.nvars,
    fun q hq => by
      have h := List.eq_of_mem_replicate hq; subst h
      exact ⟨rfl, mpolyZero_isCanonical F.nvars⟩,
    (fun _ ht => by cases ht), ?_⟩, fun _ hF => by rw [hFterms] at hF; cases hF⟩
  have hFzero : F = mpolyZero F.nvars := by cases F; simp at hFterms; subst hFterms; rfl
  have hlc : gbLinearComb F.nvars (List.replicate Gs.length (mpolyZero F.nvars)) Gs =
      mpolyZero F.nvars :=
    mpolyIdealSum_zeros F.nvars Gs (mpolyZero F.nvars) (mpolyZero_isCanonical F.nvars) rfl
      (fun g hg => let h := hcanGs g hg; ⟨fun t ht => (h.2.1 t ht).2, h.1⟩)
  rw [divremQ_gbScale_one hcanF, hlc, hFzero]
  exact (mpolyAdd_zero (mpolyZero_isCanonical F.nvars)).symm

private theorem divremQ_finish_spec {F P Rem : FmpzMpoly} {Qs Gs : List FmpzMpoly} {d : Int}
    (hdPos : 0 < d) (hQsLen : Qs.length = Gs.length)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hPterms : P.terms = [])
    (hcanRem : mpolyIsCanonical Rem)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hRed : mpolyIsReduced Gs Rem)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F)
    (hLeadQs : ∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) :
    ∃ Qs' : List FmpzMpoly, mpolyDivremIdealQSpec d Qs' Rem F Gs ∧
      (∀ ltf, F.terms.head? = some ltf →
        ∀ p ∈ Qs'.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) := by
  have hPzero : P = mpolyZero F.nvars := by
    cases P; simp at hPterms hPNv; subst hPterms; subst hPNv; rfl
  refine ⟨Qs, ⟨hdPos, hQsLen, hRemNv, hcanRem, hcanQs, hRed, ?_⟩, hLeadQs⟩
  have hAddZ : mpolyAdd Rem P = Rem := by
    rw [hPzero, ← hRemNv, mpolyAdd_zero hcanRem]
  rw [← hInvEq, hAddZ]
  exact divremQ_mpolyIdealSum_eq_add_gbLinearComb F.nvars Qs Gs Rem hRemNv hcanRem hcanQs hcanGs

/-! ## 2. Separation-Logic, Optional-Region, & Retirement Helpers -/

private def dqOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p n

private theorem dqOptRegion_zero (n : Nat) : dqOptRegion 0#64 n = emp := rfl

private theorem dqOptRegion_ne {p : BitVec 64} {n : Nat} (h : p ≠ 0#64) :
    dqOptRegion p n = region p n := by
  simp only [dqOptRegion, h, ↓reduceIte]

private theorem dq_alloc_optRegion {arenaPtr sz : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (har : ar.Wf) (hm : (FlintArenaAt arenaPtr ar ⋆ R) m)
    (hCont : ∀ (ptr : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (FlintArenaAt arenaPtr ar' ⋆
        dqOptRegion ptr (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8 * 8) ⋆ R) m' →
      Q (ptr, ()) m') :
    fmpzPolyArenaAllocSpec (arenaPtr, sz, ()) m Q X := by
  refine ⟨ar, R, har, hm, fun ptr m' hRes => ?_⟩
  rcases hRes with ⟨rfl, hm'⟩ | ⟨_, hne, _, har', hExt', hm'⟩
  · refine hCont 0#64 ar m' har (ArenaState.Extends.refl ar) ?_
    simp only [dqOptRegion, ↓reduceIte]; framecalc using hm'
  · refine hCont ptr _ m' har' hExt' ?_
    simp only [dqOptRegion, hne, ↓reduceIte]; framecalc using hm'

private theorem dq_retire_optRegion {arenaPtr p : BitVec 64} {n : Nat}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (har : ar.Wf) (hm : (FlintArenaAt arenaPtr ar ⋆ dqOptRegion p n ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ R) m := by
  unfold dqOptRegion at hm
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm
    exact ⟨ar, har, ArenaState.Extends.refl ar, by framecalc using hm⟩
  · simp only [hp, ↓reduceIte] at hm
    have h1 := arena_absorb_region (a := p) (n := n) hn (by framecalc using hm :
      (FlintArenaAt arenaPtr ar ⋆ region p n ⋆ R) m)
    exact ⟨ar.retire (inRange p n), ArenaState.Wf.retire har,
      ArenaState.Extends.retire ar _, h1⟩

private theorem dq_retire_all4 {ctxPtr poolPtr arenaPtr qexp : BitVec 64}
    {st : PoolState} {ar : ArenaState} {nv : Nat}
    {Pp Prem Pprod R : Mem 64 → Prop} {dP dRem dProd Dpad : BitVec 64 → Prop}
    {qexpWs : List (BitVec 32)} {m : Mem 64}
    (har : ar.Wf) (hqeLen : qexpWs.length = nv)
    (hRetQexp : ∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
      es'.length = nv → (optExpArrayAt qexp nv es' ⋆ MemDom Dpad ⋆ R') m' →
      ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m')
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom Pp dP ⋆ WithDom Prem dRem ⋆ WithDom Pprod dProd ⋆
      optExpArrayAt qexp nv qexpWs ⋆ MemDom Dpad ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintPolyCtxAt ctxPtr st ar' ⋆ R) m := by
  have h1 := gb_retire_withDom
    (by framecalc using hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ WithDom Pp dP ⋆ _) m)
  have h2 := gb_retire_withDom
    (by framecalc using h1 : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st _ ⋆ WithDom Prem dRem ⋆ _) m)
  have h3 := gb_retire_withDom (by framecalc using h2 :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st _ ⋆ WithDom Pprod dProd ⋆ _) m)
  obtain ⟨Dfull, h4⟩ := hRetQexp qexpWs _ m hqeLen (by framecalc using h3)
  have h5 := mpolyCtxPtrs_unpack
    (by framecalc using h4 : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st _ ⋆ _) m)
  have h6 := arena_absorb_memDom
    (by framecalc using h5 : (FlintArenaAt arenaPtr _ ⋆ MemDom Dfull ⋆ _) m)
  exact ⟨(((ar.retire dP).retire dRem).retire dProd).retire Dfull,
    ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire har))),
    ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
        (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _))),
    flintPolyCtx_pack_mem (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr) (m := m)
      (by framecalc using h6)⟩

private theorem dq_at_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : (FmpzMpolyAt st p P ⋆ R) m) : (FmpzMpolyAt st' p P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyAt.mono hExt h1, h2⟩

private theorem dq_atCap_withDom_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {al : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : (WithDom (FmpzMpolyAtCap st p P al) d ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st' p P al) d ⋆ R) m :=
  withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha) h

private theorem dq_store_optScaleOut {st : PoolState} {scPtr wSc scH : BitVec 64} {d : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hDen : BigInt.Denotes st scH d)
    (hm : (Spec.optCell64 scPtr wSc ⋆ R) m) :
    (scPtr = 0#64 → (optScaleOutAt st scPtr d ⋆ R) m) ∧
    (scPtr ≠ 0#64 →
      storeOk m i64 scPtr ∧
      (optScaleOutAt st scPtr d ⋆ R) (storeMem m i64 scPtr scH)) := by
  constructor
  · intro h0; subst h0
    simp only [Spec.optCell64, optScaleOutAt, ↓reduceIte] at hm ⊢; exact hm
  · intro hne
    simp only [Spec.optCell64, hne, ↓reduceIte] at hm
    obtain ⟨hst, hm'⟩ := store_cell64 (m := m) scH hm
    refine ⟨hst, ?_⟩
    simp only [optScaleOutAt, hne, ↓reduceIte]
    exact sep_mono (fun _ hc => ⟨scH, hDen, hc⟩) hm'

private theorem dq_biOne_denotes (st : PoolState) : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; omega, rfl⟩

private theorem dq_mono_cap_f_gs {st st' : PoolState} {p fPtr gensPtr : BitVec 64}
    {P F : FmpzMpoly} {Gs : List FmpzMpoly} {al : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (WithDom (FmpzMpolyAtCap st p P al) d ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st' p P al) d ⋆ FmpzMpolyAt st' fPtr F ⋆
      FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m := by
  have h1 := dq_atCap_withDom_mono hExt (by framecalc using hm :
    (WithDom (FmpzMpolyAtCap st p P al) d ⋆ _) m)
  have h2 := dq_at_mono_sep hExt (by framecalc using h1 : (FmpzMpolyAt st fPtr F ⋆ _) m)
  have h3 := fmpzMpolyArrayAt_mono_sep hExt (by framecalc using h2 :
    (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m)
  framecalc using h3

private theorem dq_mono_cap2_f {st st' : PoolState} {p1 p2 fPtr : BitVec 64}
    {P1 P2 F : FmpzMpoly} {al1 al2 : Nat} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (WithDom (FmpzMpolyAtCap st p1 P1 al1) d1 ⋆
      WithDom (FmpzMpolyAtCap st p2 P2 al2) d2 ⋆ FmpzMpolyAt st fPtr F ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st' p1 P1 al1) d1 ⋆
      WithDom (FmpzMpolyAtCap st' p2 P2 al2) d2 ⋆ FmpzMpolyAt st' fPtr F ⋆ R) m := by
  have h1 := dq_atCap_withDom_mono hExt (by framecalc using hm :
    (WithDom (FmpzMpolyAtCap st p1 P1 al1) d1 ⋆ _) m)
  have h2 := dq_atCap_withDom_mono hExt (by framecalc using h1 :
    (WithDom (FmpzMpolyAtCap st p2 P2 al2) d2 ⋆ _) m)
  have h3 := dq_at_mono_sep hExt (by framecalc using h2 : (FmpzMpolyAt st fPtr F ⋆ _) m)
  framecalc using h3

private theorem dq_unary_self_pre {ctxPtr poolPtr arenaPtr ptr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P : FmpzMpoly} {al : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzMpolyAtCap st ptr P al) d ⋆ R) m) :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      FmpzMpolyUnaryCapPre st ptr ptr P P.nvars al al d d ⋆ R) m := by
  simp only [FmpzMpolyUnaryCapPre, ↓reduceIte]
  have h0 : ((MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzMpolyAtCap st ptr P al) d) ⋆ R) m := by framecalc using hm
  refine sep_mono (fun _ h1 => ?_) h0
  rcases sep_iff.mp h1 with ⟨ma, mb, hu, hd, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hu, hd, hma, ⟨trivial, hmb⟩⟩

private abbrev dqS5 (m : Mem 64) (p : BitVec 64) (nv : Nat) : Mem 64 :=
  storeMem (storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
    i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64) i64 (p + 32#64) (BitVec.ofNat 64 nv)

private abbrev dqS5Ok (m : Mem 64) (p : BitVec 64) : Prop :=
  storeOk m i64 p ∧ storeOk (storeMem m i64 p 0#64) i64 (p + 8#64) ∧
  storeOk (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) ∧
  storeOk (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64)
    i64 (p + 24#64) ∧
  storeOk (storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
    i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64) i64 (p + 32#64)

private theorem dq_init_three_hdrs {st : PoolState} {p1 p2 p3 : BitVec 64} {nv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hnv : nv < 2 ^ 64)
    (hm : (region p1 40 ⋆ region p2 40 ⋆ region p3 40 ⋆ R) m) :
    let m1 := dqS5 m p1 nv; let m2 := dqS5 m1 p2 nv; let m3 := dqS5 m2 p3 nv
    dqS5Ok m p1 ∧ dqS5Ok m1 p2 ∧ dqS5Ok m2 p3 ∧
    (WithDom (FmpzMpolySlotCapNv p1 nv 0) (inRange p1 40) ⋆
     WithDom (FmpzMpolyAtCap st p2 (mpolyZero nv) 0) (inRange p2 40) ⋆
     WithDom (FmpzMpolySlotCap p3 0) (inRange p3 40) ⋆ R) m3 := by
  intro m1 m2 m3
  obtain ⟨ha0, ha1, ha2, ha3, ha4, hpk1⟩ := region40_init_empty_mpoly (m := m) (p := p1) (nv := nv)
    hnv (by framecalc using hm : (region p1 40 ⋆ (region p2 40 ⋆ region p3 40 ⋆ R)) m)
  have hm1 : (WithDom (FmpzMpolyAtCap st p1 (mpolyZero nv) 0) (inRange p1 40) ⋆
      (region p2 40 ⋆ region p3 40 ⋆ R)) m1 := hpk1 st
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hpk2⟩ := region40_init_empty_mpoly (m := m1) (p := p2) (nv := nv)
    hnv (by framecalc using hm1 :
      (region p2 40 ⋆ (WithDom (FmpzMpolyAtCap st p1 (mpolyZero nv) 0) (inRange p1 40) ⋆
        region p3 40 ⋆ R)) m1)
  have hm2 : (WithDom (FmpzMpolyAtCap st p2 (mpolyZero nv) 0) (inRange p2 40) ⋆
      (WithDom (FmpzMpolyAtCap st p1 (mpolyZero nv) 0) (inRange p1 40) ⋆
        region p3 40 ⋆ R)) m2 := hpk2 st
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hpk3⟩ := region40_init_empty_mpoly (m := m2) (p := p3) (nv := nv)
    hnv (by framecalc using hm2 :
      (region p3 40 ⋆ (WithDom (FmpzMpolyAtCap st p1 (mpolyZero nv) 0) (inRange p1 40) ⋆
        WithDom (FmpzMpolyAtCap st p2 (mpolyZero nv) 0) (inRange p2 40) ⋆ R)) m2)
  refine ⟨⟨ha0, ha1, ha2, ha3, ha4⟩, ⟨hb0, hb1, hb2, hb3, hb4⟩, ⟨hc0, hc1, hc2, hc3, hc4⟩, ?_⟩
  have h3 : (WithDom (FmpzMpolyAtCap st p3 (mpolyZero nv) 0) (inRange p3 40) ⋆
      (WithDom (FmpzMpolyAtCap st p1 (mpolyZero nv) 0) (inRange p1 40) ⋆
        WithDom (FmpzMpolyAtCap st p2 (mpolyZero nv) 0) (inRange p2 40) ⋆ R)) m3 := hpk3 st
  have h1 := withDom_mono_pred (P' := FmpzMpolySlotCapNv p1 nv 0)
    (fun _ h => fmpzMpolyAtCap_to_slotCapNv h)
    (by framecalc using h3 :
      (WithDom (FmpzMpolyAtCap st p1 (mpolyZero nv) 0) (inRange p1 40) ⋆ _) m3)
  have h2 := withDom_mono_pred (P' := FmpzMpolySlotCap p3 0)
    (fun _ h => fmpzMpolyAtCap_to_slotCap h)
    (by framecalc using h1 :
      (WithDom (FmpzMpolyAtCap st p3 (mpolyZero nv) 0) (inRange p3 40) ⋆ _) m3)
  framecalc using h2

/-! ## 3. `Expr` Projection Combinators & Outer-Loop Invariant -/

private noncomputable abbrev dqELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ()) | _ => .hlt
private noncomputable abbrev dqELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v | _ => .hlt
private noncomputable abbrev dqEStore : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .store _ _ k => k | _ => .hlt
private noncomputable abbrev dqECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ()) | _ => .hlt
private noncomputable abbrev dqEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .hlt
private noncomputable abbrev dqEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e | _ => .hlt
private noncomputable abbrev dqEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here () | _ => .hlt
private noncomputable abbrev dqEGrp0Entry (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ()) | _ => .hlt
private noncomputable abbrev dqEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ()) | _ => .hlt
private noncomputable abbrev dqEGrp2Body (J : Cont [i64, i64]) (a b : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, b, ())
  | _ => .hlt
private noncomputable abbrev dqEGrp3Body (J : Cont [i64, i64, i64]) (a b c : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) bodies _ =>
      (bodies (J, ())).get .here (a, b, c, ()) | _ => .hlt
private noncomputable abbrev dqEGrp3Entry (J : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) _ k => k (J, ()) | _ => .hlt
private noncomputable abbrev dqStore5 (e : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  e |> dqEStore |> dqELet0 |> dqEStore |> dqELet0 |> dqEStore |> dqELet0 |> dqEStore |>
    dqELet0 |> dqEStore

private noncomputable abbrev dqAfterVal
    (ctxPtr scPtr rPtr fPtr gensPtr ngens nv pool arena kVal : Val i64) :
    Expr Val Cont [i64] :=
  fmpz_mpoly_divrem_ideal_q.body Val Cont (ctxPtr, scPtr, rPtr, fPtr, gensPtr, ngens, ())
    |> dqELet0 |> dqELoad64 nv |> dqELoad64 pool |> dqELet0 |> dqELoad64 arena
    |> dqEGrp1Body (fun _ _ => True) kVal
    |> dqELet0 |> dqEElse

private noncomputable abbrev dqZeroFExpr (scPtr rPtr nv : Val i64) : Expr Val Cont [i64] :=
  dqAfterVal 0#64 scPtr rPtr 0#64 0#64 0#64 nv 0#64 0#64 0#64
    |> dqELet0 |> dqELoad64 0#64 |> dqELet0 |> dqEThen

private noncomputable abbrev dqOuterLoopExpr
    (ctxPtr scPtr rPtr fPtr gensPtr ngens nv pool arena kVal pPtr remPtr prodPtr qexp : Val i64) :
    Expr Val Cont [i64] :=
  dqAfterVal ctxPtr scPtr rPtr fPtr gensPtr ngens nv pool arena kVal
    |> dqELet0 |> dqELoad64 0#64 |> dqELet0 |> dqEElse
    |> dqECall64 pPtr |> dqECall64 remPtr |> dqECall64 prodPtr
    |> dqEGrp1Body (fun _ _ => True) qexp
    |> dqELet0 |> dqEElse |> dqELet0 |> dqEElse |> dqELet0 |> dqEElse
    |> dqEGrp0Body (fun _ _ => True)
    |> dqStore5 |> dqStore5 |> dqStore5
    |> dqECall64 1#64 |> dqELet0 |> dqEElse

private noncomputable abbrev dqExitExpr (scPtr rPtr arena remPtr scOut : Val i64) :
    Expr Val Cont [i64] :=
  dqOuterLoopExpr 0#64 scPtr rPtr 0#64 0#64 0#64 0#64 0#64 arena 0#64 0#64 remPtr 0#64 0#64
    |> dqEGrp2Body (fun _ _ => True) 0#64 scOut
    |> dqELet0 |> dqELoad64 0#64 |> dqELet0 |> dqEElse

private noncomputable abbrev dqHitBodyExpr
    (ctxPtr gensPtr ngens nv pool pPtr remPtr prodPtr qexp kIn scIn : Val i64)
    (Jstep : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  dqOuterLoopExpr ctxPtr 0#64 0#64 0#64 gensPtr ngens nv pool 0#64 0#64 pPtr remPtr prodPtr qexp
    |> dqEGrp2Body (fun _ _ => True) 0#64 0#64
    |> dqELet0 |> dqELoad64 0#64 |> dqELet0 |> dqEThen
    |> dqEGrp3Body (fun _ _ => True) kIn scIn 0#64
    |> dqELet0 |> dqEThen
    |> dqEGrp3Entry Jstep
    |> dqEGrp0Entry (fun _ _ => True)
    |> dqELet0 |> dqELet0 |> dqELet0 |> dqELoad64 0#64 |> dqELet0 |> dqEThen
    |> dqELet0 |> dqELoad64 0#64 |> dqELet0 |> dqELet0 |> dqELet0 |> dqELoad64 0#64
    |> dqECall64 1#64 |> dqELet0 |> dqEThen

private noncomputable abbrev dqHitScaleExpr
    (ctxPtr gensPtr ngens pool pPtr remPtr prodPtr qexp kIn scIn absCg qcoeff : Val i64)
    (Jstep : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  dqHitBodyExpr ctxPtr gensPtr ngens 0#64 pool pPtr remPtr prodPtr qexp kIn scIn Jstep
    |> dqELet0 |> dqELet0 |> dqELoad64 0#64 |> dqELet0 |> dqELet0 |> dqELoad64 0#64
    |> dqELoad64 0#64 |> dqELet0 |> dqELet0 |> dqELoad64 0#64
    |> dqEGrp2Body (fun _ _ => True) absCg qcoeff
    |> dqEGrp0Body (fun _ _ => True)

private noncomputable abbrev dqHitMulSubExpr
    (ctxPtr gensPtr ngens pPtr prodPtr qexp kIn qcoeff sc2 : Val i64)
    (Jstep : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  dqHitScaleExpr ctxPtr gensPtr ngens 0#64 pPtr 0#64 prodPtr qexp kIn 0#64 0#64 qcoeff Jstep
    |> dqEGrp1Body (fun _ _ => True) sc2

private noncomputable abbrev dqMissBodyExpr (nv arena pPtr remPtr : Val i64) (JafterDiv : Cont []) :
    Expr Val Cont [i64] :=
  dqOuterLoopExpr 0#64 0#64 0#64 0#64 0#64 0#64 nv 0#64 arena 0#64 pPtr remPtr 0#64 0#64
    |> dqEGrp2Body (fun _ _ => True) 0#64 0#64
    |> dqELet0 |> dqELoad64 0#64 |> dqELet0 |> dqEThen
    |> dqEGrp3Body (fun _ _ => True) 0#64 0#64 0#64
    |> dqELet0 |> dqEElse
    |> dqEGrp0Entry JafterDiv
    |> dqELet0 |> dqEThen

/-- Outer-loop state invariant at `while (p->length > 0ULL)`. -/
private def dqOuterInv
    (ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp wSc : BitVec 64)
    (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs : List FmpzMpoly)
    (dRem Dpad : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (meas : Nat) (xs : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let scH := xs.2.1
  ∃ (stL : PoolState) (arL : ArenaState) (d : Int) (P Rem : FmpzMpoly) (Qs : List FmpzMpoly)
    (alP alRem alProd : Nat) (dP dRemL dProd : BitVec 64 → Prop) (qexpWs : List (BitVec 32)),
    mpolyLeadMeasure P = meas ∧
    stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧ ar.Extends arL ∧
    0 < d ∧ BigInt.Denotes stL scH d ∧
    P.nvars = F.nvars ∧ Rem.nvars = F.nvars ∧
    Qs.length = Gs.length ∧ qexpWs.length = F.nvars ∧
    (∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q) ∧
    mpolyIsReduced Gs Rem ∧
    mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F ∧
    (∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt) ∧
    (∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P) ∧
    (∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2)) ∧
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
     Spec.optCell64 scPtr wSc ⋆
     WithDom (FmpzMpolySlot rPtr) dRem ⋆
     FmpzMpolyAt stL fPtr F ⋆
     FmpzMpolyArrayAt stL gensPtr Gs ⋆
     WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆
     WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆
     WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
     optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) ml

/-! ## 4. Fast-Path (`f->length == 0`) & Loop-Exit (`p->length == 0`) WP Sub-Lemmas -/

private theorem divremQ_zero_f_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr wSc : BitVec 64}
    {st : PoolState} {ar : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {dRem : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hnv64 : F.nvars < 2 ^ 64)
    (hcanF : mpolyIsCanonical F) (hFterms : F.terms = [])
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ Spec.optCell64 scPtr wSc ⋆
      WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m)
    (hQ1 : ∀ (ar' : ArenaState) (dRem' : BitVec 64 → Prop) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (∃ Qs : List FmpzMpoly, mpolyDivremIdealQSpec 1 Qs (mpolyZero F.nvars) F Gs ∧
        (∀ ltf, F.terms.head? = some ltf →
          ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))) →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ optScaleOutAt st scPtr 1 ⋆
       WithDom (FmpzMpolyAt st rPtr (mpolyZero F.nvars)) dRem' ⋆
       FmpzMpolyAt st fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (dqZeroFExpr scPtr rPtr (BitVec.ofNat 64 F.nvars)) m := by
  dsimp only [dqZeroFExpr, dqAfterVal, dqEThen, dqEElse, dqEGrp1Body, dqELoad64, dqELet0,
    fmpz_mpoly_divrem_ideal_q, fmpz_mpoly_divrem_ideal_q_body, Blocks.get]
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  obtain ⟨alR, hmCap⟩ := fmpzMpolySlot_withDom_to_cap
    (by framecalc using hmUnp : (WithDom (FmpzMpolySlot rPtr) dRem ⋆ _) m)
  obtain ⟨nvR, hmNv⟩ := fmpzMpolySlotCap_withDom_to_nv hmCap
  obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_zero_reset
    (m := m) (arena := arenaPtr) (p := rPtr) (nvOld := nvR) (nvNew := F.nvars) har hnv64
    (by framecalc using hmNv)
  have hnvRNat : (BitVec.ofNat 64 nvR).toNat = nvR := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
  have hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]
  refine wp_join0 (fun mR =>
      ∃ (arR : ArenaState) (alR' : Nat) (dR' : BitVec 64 → Prop),
        arR.Wf ∧ ar.Extends arR ∧ storeOk mR i64 (rPtr + 16#64) ∧
        (FlintArenaAt arenaPtr arR ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
         BiPool.At poolPtr st ⋆ Spec.optCell64 scPtr wSc ⋆
         WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
         FmpzMpolyAt st fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R)
          (storeMem mR i64 (rPtr + 16#64) 0#64))
    (fun _ mR ⟨arR, alR', dR', harR, hExtR, hstL, hmR⟩ => ?_) (fun Jr hJr => ?_)
  · wp_unfold; refine ⟨hstL, ?_⟩
    refine wp_join0 (fun mEnd =>
        (FlintPolyCtxAt ctxPtr st arR ⋆ optScaleOutAt st scPtr 1 ⋆
         WithDom (FmpzMpolyAt st rPtr (mpolyZero F.nvars)) dR' ⋆
         FmpzMpolyAt st fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R) mEnd)
      (fun _ mEnd hmEnd => by
        wp_unfold
        exact hQ1 arR dR' mEnd harR hExtR (divremQ_zero_f_spec hcanF hFterms hcanGs) hmEnd)
      (fun Jsc hJsc => ?_)
    have hmAt := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_at h)
      (by framecalc using hmR :
        (WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆ _)
          (storeMem mR i64 (rPtr + 16#64) 0#64))
    have hmCtx := flintPolyCtx_pack_mem (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr)
      (m := storeMem mR i64 (rPtr + 16#64) 0#64) (by framecalc using hmAt)
    obtain ⟨hSc0, hScNz⟩ := dq_store_optScaleOut (wSc := wSc) (scH := 3#64)
      (dq_biOne_denotes st) (by framecalc using hmCtx :
        (Spec.optCell64 scPtr wSc ⋆ _) (storeMem mR i64 (rPtr + 16#64) 0#64))
    fbranch hNz hZ
    · obtain ⟨hstSc, hmSc⟩ := hScNz hNz
      refine ⟨hstSc, ?_⟩; dsimp only [Arg.val]
      exact hJsc _ (by framecalc using hmSc)
    · exact hJsc _ (by have h := hSc0 hZ; framecalc using h)
  · refine ⟨BitVec.ofNat 64 nvR, hldNvR, ?_⟩
    fbranch hnvNe hnvEq
    · have hne : nvR ≠ F.nvars := fun h => hnvNe (by rw [h])
      obtain ⟨hs0, hs1, hs2, arR, dR', harR, hExtR, _, hmR⟩ := hDiffR hne
      have hstR := hmR st
      refine ⟨hs0, hs1, ?_⟩; wp_unfold
      exact hJr _ ⟨arR, 0, dR', harR, hExtR, hs2, by framecalc using hstR⟩
    · have heq : nvR = F.nvars := by
        have h := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hFNvNat] at h; exact h
      obtain ⟨hstL, hmR⟩ := hSameR heq
      have hstR := hmR st
      exact hJr m ⟨ar, alR, dRem, har, ArenaState.Extends.refl ar, hstL, by framecalc using hstR⟩

private theorem divremQ_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    {ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp wSc scH : BitVec 64}
    {st stL : PoolState} {ar arL : ArenaState} {d : Int} {F P Rem : FmpzMpoly}
    {Gs Qs : List FmpzMpoly} {alP alRem alProd : Nat}
    {dRem dP dRemL dProd Dpad : BitVec 64 → Prop} {qexpWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hstL : stL.Wf) (hExtStL : st.Extends stL) (harL : arL.Wf) (hExtArL : ar.Extends arL)
    (hdPos : 0 < d) (hScDen : BigInt.Denotes stL scH d)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hPterms : P.terms = [])
    (hQsLen : Qs.length = Gs.length) (hqeLen : qexpWs.length = F.nvars)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hRed : mpolyIsReduced Gs Rem)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F)
    (hLeadQs : ∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))
    (hRetQexp : ∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
      es'.length = F.nvars → (optExpArrayAt qexp F.nvars es' ⋆ MemDom Dpad ⋆ R') m' →
      ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m')
    (hml : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
      Spec.optCell64 scPtr wSc ⋆ WithDom (FmpzMpolySlot rPtr) dRem ⋆
      FmpzMpolyAt stL fPtr F ⋆ FmpzMpolyArrayAt stL gensPtr Gs ⋆
      WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆
      WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) ml)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (d' : Int) (Rem' : FmpzMpoly)
      (dRem' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (∃ Qs' : List FmpzMpoly, mpolyDivremIdealQSpec d' Qs' Rem' F Gs ∧
        (∀ ltf, F.terms.head? = some ltf →
          ∀ p ∈ Qs'.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))) →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ optScaleOutAt st' scPtr d' ⋆
         WithDom (FmpzMpolyAt st' rPtr Rem') dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ Spec.optCell64 scPtr wSc ⋆
         WithDom (FmpzMpolySlot rPtr) dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (dqExitExpr scPtr rPtr arenaPtr remPtr scH) ml := by
  dsimp only [dqExitExpr, dqOuterLoopExpr, dqAfterVal, dqStore5, dqEThen, dqEElse,
    dqEGrp0Body, dqEGrp1Body, dqEGrp2Body, dqECall64, dqELoad64, dqEStore, dqELet0,
    fmpz_mpoly_divrem_ideal_q, fmpz_mpoly_divrem_ideal_q_body, Blocks.get]
  have hcanRem : mpolyIsCanonical Rem := by
    rcases sep_iff.mp (by framecalc using hml :
      (WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆ _) ml)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨alR, hmCap⟩ := fmpzMpolySlot_withDom_to_cap
    (by framecalc using hml : (WithDom (FmpzMpolySlot rPtr) dRem ⋆ _) ml)
  obtain ⟨nvR, hmNv⟩ := fmpzMpolySlotCap_withDom_to_nv hmCap
  have hNeRR : rPtr ≠ remPtr := fmpzMpolySlotCapNv_atCap_ne (m := ml) (by framecalc using hmNv)
  have hmPre := fmpzMpolyUnaryCapPre_disj_pub hNeRR
    (by framecalc using hmNv :
      (WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dRem ⋆
       WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆ _) ml)
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hmPre :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ _) ml)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, arL, Rem, nvR, alR, alRem, dRem, dRemL, _, hstL, harL,
    by framecalc using hmUnp, ?_⟩
  dsimp only; intro rcS arS alR' dRem' mS _ harS hExtLS _ _
  have hExt0S := ArenaState.Extends.trans hExtArL hExtLS
  refine ⟨fun h1 hmS => ?_, fun h0 hmS => ?_⟩
  · subst h1
    fbranch hEq0 hNe0
    · exact absurd hEq0 (by decide)
    have hmPost := fmpzMpolyUnaryCapPost_disj_pub hNeRR
      (by framecalc using hmS :
        (FmpzMpolyUnaryCapPost stL rPtr remPtr Rem Rem alR' alRem dRem' dRemL ⋆ _) mS)
    have hmCtx := mpolyCtxPtrs_pack (by framecalc using hmPost :
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
       FlintArenaAt arenaPtr arS ⋆ _) mS)
    obtain ⟨arF, harF, hExtSF, hmRet⟩ := dq_retire_all4 (m := mS)
      (dP := dP) (dRem := dRemL) (dProd := dProd) harS hqeLen hRetQexp
      (by framecalc using hmCtx :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arS ⋆
         WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆
         WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆
         WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
         optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ _) mS)
    have hmAt := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_at h)
      (by framecalc using hmRet : (WithDom (FmpzMpolyAtCap stL rPtr Rem alR') dRem' ⋆ _) mS)
    have hExt0F := ArenaState.Extends.trans hExt0S hExtSF
    have hSpec := divremQ_finish_spec hdPos hQsLen hPNv hRemNv hPterms hcanRem hcanQs hcanGs
      hRed hInvEq hLeadQs
    refine wp_join0 (fun mEnd =>
        (FlintPolyCtxAt ctxPtr stL arF ⋆ optScaleOutAt stL scPtr d ⋆
         WithDom (FmpzMpolyAt stL rPtr Rem) dRem' ⋆ FmpzMpolyAt stL fPtr F ⋆
         FmpzMpolyArrayAt stL gensPtr Gs ⋆ R) mEnd)
      (fun _ mEnd hmEnd => by
        wp_unfold
        exact (hQ 1#64 stL arF d Rem dRem' mEnd (Or.inr rfl) hstL hExtStL harF hExt0F).1
          rfl hSpec hmEnd)
      (fun Jsc hJsc => ?_)
    obtain ⟨hSc0, hScNz⟩ := dq_store_optScaleOut (wSc := wSc) (scH := scH) hScDen
      (by framecalc using hmAt : (Spec.optCell64 scPtr wSc ⋆ _) mS)
    fbranch hNz hZ
    · obtain ⟨hstSc, hmSc⟩ := hScNz hNz
      refine ⟨hstSc, ?_⟩; dsimp only [Arg.val]
      exact hJsc _ (by framecalc using hmSc)
    · exact hJsc _ (by have h := hSc0 hZ; framecalc using h)
  · subst h0
    fbranch hEq0 hNe0
    · have hmFail := fmpzMpolyUnaryCapFail_disj_pub hNeRR
        (by framecalc using hmS :
          (FmpzMpolyUnaryCapFail stL rPtr remPtr Rem alR' alRem dRem' dRemL ⋆ _) mS)
      have hmCtx := mpolyCtxPtrs_pack (by framecalc using hmFail :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
         FlintArenaAt arenaPtr arS ⋆ _) mS)
      obtain ⟨arF, harF, hExtSF, hmRet⟩ := dq_retire_all4 (m := mS)
        (dP := dP) (dRem := dRemL) (dProd := dProd) harS hqeLen hRetQexp
        (by framecalc using hmCtx :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arS ⋆
           WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆
           WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆
           WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
           optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ _) mS)
      have hmSl := withDom_mono_pred (P' := FmpzMpolySlot rPtr) (fun _ h => ⟨alR', h⟩)
        (by framecalc using hmRet : (WithDom (FmpzMpolySlotCap rPtr alR') dRem' ⋆ _) mS)
      exact (hQ 0#64 stL arF d Rem dRem' mS (Or.inl rfl) hstL hExtStL harF
        (ArenaState.Extends.trans hExt0S hExtSF)).2 rfl (by framecalc using hmSl)
    · exact absurd rfl hNe0

/-! ## 5. Inner-Loop Hit & Miss Branch WP Sub-Lemmas -/

private theorem divremQ_hit_mulsub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    {ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp wSc
      kIn qcoeff sc2 : BitVec 64}
    {Jstep : Cont [i64, i64, i64]}
    {st st2 : PoolState} {ar ar2 : ArenaState} {d s qc : Int} {F P Rem : FmpzMpoly}
    {Gs Qs : List FmpzMpoly} {p0 g0 : MpolyTerm} {pRest gRest : List MpolyTerm}
    {alP2 alRem2 alProd meas : Nat}
    {dRem dP2 dRem2 dProd Dpad : BitVec 64 → Prop} {qexpWs1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hnv64 : F.nvars < 2 ^ 64) (hMeas : mpolyLeadMeasure P = meas)
    (hst2 : st2.Wf) (hExtSt2 : st.Extends st2) (har2 : ar2.Wf) (hExtAr2 : ar.Extends ar2)
    (hdPos : 0 < d) (hsPos : 0 < s) (hqcEq : qc * g0.coeff = s * p0.coeff)
    (hSc2Den : BigInt.Denotes st2 sc2 (d * s)) (hQcDen : BigInt.Denotes st2 qcoeff qc)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hQsLen : Qs.length = Gs.length)
    (hcanF : mpolyIsCanonical F) (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hu32P : mpolyExpsU32 P.terms)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hPHead : P.terms = p0 :: pRest) (hkLtN : kIn.toNat < Gs.length)
    (hGHead : (Gs[kIn.toNat]'hkLtN).terms = g0 :: gRest)
    (hdiv : mpolyExpDivides p0.exp g0.exp = true)
    (hqe1Len : qexpWs1.length = F.nvars)
    (hqe1Map : qexpWs1.map BitVec.toNat = mpolyExpSub p0.exp g0.exp)
    (hRed : mpolyIsReduced Gs Rem)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt)
    (hLeadP : ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P)
    (hLeadQs : ∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))
    (hm2 : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆ Spec.optCell64 scPtr wSc ⋆
      WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st2 fPtr F ⋆
      FmpzMpolyArrayAt st2 gensPtr Gs ⋆
      WithDom (FmpzMpolyAtCap st2 pPtr (gbScale s P) alP2) dP2 ⋆
      WithDom (FmpzMpolyAtCap st2 remPtr (gbScale s Rem) alRem2) dRem2 ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs1 ⋆ MemDom Dpad ⋆ R) m2)
    (hJstep : ∀ (sc' : BitVec 64) (m' : Mem 64),
      (∃ meas' : Nat, meas' < meas ∧
        dqOuterInv ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp wSc
          st ar F Gs dRem Dpad R meas' (ngens, sc', ()) m') →
      Jstep (ngens, sc', 1#64, ()) m')
    (hRet0 : ∀ (stF : PoolState) (arF : ArenaState) (Pp Prem Pprod : Mem 64 → Prop)
      (dPF dRemF dProdF : BitVec 64 → Prop) (qexpWsF : List (BitVec 32)) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → qexpWsF.length = F.nvars →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF arF ⋆ Spec.optCell64 scPtr wSc ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stF fPtr F ⋆
       FmpzMpolyArrayAt stF gensPtr Gs ⋆
       WithDom Pp dPF ⋆ WithDom Prem dRemF ⋆ WithDom Pprod dProdF ⋆
       optExpArrayAt qexp F.nvars qexpWsF ⋆ MemDom Dpad ⋆ R) mF →
      Q (0#64, ()) mF) :
    wp Γ Q X (dqHitMulSubExpr ctxPtr gensPtr ngens pPtr prodPtr qexp kIn qcoeff sc2 Jstep) m2 := by
  dsimp only [dqHitMulSubExpr, dqHitScaleExpr, dqHitBodyExpr, dqOuterLoopExpr, dqAfterVal,
    dqStore5, dqEThen, dqEElse, dqEGrp0Body, dqEGrp0Entry, dqEGrp1Body, dqEGrp2Body,
    dqEGrp3Body, dqEGrp3Entry, dqECall64, dqELoad64, dqEStore, dqELet0,
    fmpz_mpoly_divrem_ideal_q, fmpz_mpoly_divrem_ideal_q_body, Blocks.get]
  have hGkOk := hcanGs (Gs[kIn.toNat]'hkLtN) (List.getElem_mem hkLtN)
  obtain ⟨Rg, hAtG, hRepG⟩ := fmpzMpolyArrayAt_focus_k_sep hkLtN
    (by framecalc using hm2 : (FmpzMpolyArrayAt st2 gensPtr Gs ⋆ _) m2)
  obtain ⟨alG, dG, hCapG⟩ := fmpzMpolyAt_to_cap_withDom (by rw [hGkOk.1]; exact hnv64)
    (by framecalc using hAtG :
      (FmpzMpolyAt st2 (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN) ⋆ _) m2)
  refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val, lift2]
  refine ⟨poolPtr, arenaPtr, st2, ar2, Gs[kIn.toNat]'hkLtN, qc, alProd, alG, qexpWs1, dProd, dG,
    _, hst2, har2, hQcDen, by rw [hGkOk.1]; exact hqe1Len,
    by rw [hGkOk.1]; framecalc using hCapG, ?_⟩
  dsimp only; intro rcM stM arM alProdM dProdM mM _ hstM hExt2M harM hExtAr2M _
  have hExtSt0M := PoolState.Extends.trans hExtSt2 hExt2M
  have hExtAr0M := ArenaState.Extends.trans hExtAr2 hExtAr2M
  let Prod := mpolyMulTermSpec (Gs[kIn.toNat]'hkLtN) qc (qexpWs1.map BitVec.toNat)
  refine ⟨fun h1M hmM => ?_, fun h0M hmM => ?_⟩
  · subst h1M
    fbranch hEq0 hNe0
    · exact absurd hEq0 (by decide)
    have hAtGM := sep_mono (P' := FmpzMpolyAt stM (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN))
      (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
      (by framecalc using hmM :
        (WithDom (FmpzMpolyAtCap stM (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN) alG) dG ⋆ _) mM)
    have hmGsM := hRepG stM mM hExt2M (by framecalc using hAtGM)
    have hmFM := dq_mono_cap2_f hExt2M (by framecalc using hmGsM :
      (WithDom (FmpzMpolyAtCap st2 pPtr (gbScale s P) alP2) dP2 ⋆
       WithDom (FmpzMpolyAtCap st2 remPtr (gbScale s Rem) alRem2) dRem2 ⋆
       FmpzMpolyAt st2 fPtr F ⋆ _) mM)
    have hu32Prod : mpolyExpsU32 Prod.terms := by
      rcases sep_iff.mp (by framecalc using hmFM :
        (WithDom (FmpzMpolyAtCap stM prodPtr Prod alProdM) dProdM ⋆ _) mM)
        with ⟨_, _, _, _, ⟨⟨_, _, _, _, _, _, _, hu32, _⟩, _⟩, _⟩; exact hu32
    have hNePP : pPtr ≠ prodPtr := fmpzMpolyAtCap_withDom_disj_ne (m := mM)
      (by framecalc using hmFM :
        (WithDom (FmpzMpolyAtCap stM pPtr (gbScale s P) alP2) dP2 ⋆
         WithDom (FmpzMpolyAtCap stM prodPtr Prod alProdM) dProdM ⋆ _) mM)
    have hmSubPre := fmpzMpolyBinCapPre_self_left hNePP
      (by framecalc using hmFM :
        (WithDom (FmpzMpolyAtCap stM pPtr (gbScale s P) alP2) dP2 ⋆
         WithDom (FmpzMpolyAtCap stM prodPtr Prod alProdM) dProdM ⋆ _) mM)
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, stM, arM, gbScale s P, Prod, alP2, alP2, alProdM,
      dP2, dP2, dProdM, _, hstM, harM,
      by dsimp [Prod, gbScale, mpolyMulTermSpec, mpolyCanon]; rw [hPNv, hGkOk.1],
      by framecalc using hmSubPre, ?_⟩
    dsimp only; intro rcS stS arS alPS dPS mS _ hstS hExtMS harS hExtArMS _
    have hExtSt0S := PoolState.Extends.trans hExtSt0M hExtMS
    have hExtAr0S := ArenaState.Extends.trans hExtAr0M hExtArMS
    refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
    · subst h1S
      fbranch hSEq0 hSNe0
      · exact absurd hSEq0 (by decide)
      simp only [FmpzMpolyBinCapPost, FmpzMpolyBinCapRest, hNePP, ↓reduceIte] at hmS
      have hmProdSl := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_slotCap h)
        (by framecalc using hmS :
          (WithDom (FmpzMpolyAtCap stS prodPtr Prod alProdM) dProdM ⋆ _) mS)
      have hmGsS := dq_mono_cap_f_gs hExtMS (by framecalc using hmProdSl :
        (WithDom (FmpzMpolyAtCap stM remPtr (gbScale s Rem) alRem2) dRem2 ⋆
         FmpzMpolyAt stM fPtr F ⋆ FmpzMpolyArrayAt stM gensPtr Gs ⋆ _) mS)
      have hSc2S := BigInt.Denotes.mono (PoolState.Extends.trans hExt2M hExtMS) hSc2Den
      have hProdEq : Prod = mpolyMulTermSpec (Gs[kIn.toNat]'hkLtN) qc (mpolyExpSub p0.exp g0.exp) :=
        by dsimp [Prod]; rw [hqe1Map]
      obtain ⟨hdsPos, hP'Nv, hRem1Nv, hQs'Len, hcanQs', hRed1, hInvEq', hOrderR',
          hLeadP', hLeadQs', hMeasStep⟩ :=
        divremQ_hit_step hdPos hsPos hqcEq hQsLen hkLtN hPNv hRemNv hcanF hcanP hcanRem hcanQs
          hcanGs hu32P hPHead hGHead hdiv rfl hRed hInvEq hOrderR hLeadP hLeadQs
      have hMeasDec : mpolyLeadMeasure (mpolySub (gbScale s P) Prod) < meas := by
        rw [← hMeas, hProdEq]; exact hMeasStep (hProdEq ▸ hu32Prod)
      exact hJstep sc2 mS ⟨mpolyLeadMeasure (mpolySub (gbScale s P) Prod), hMeasDec,
        stS, arS, d * s, mpolySub (gbScale s P) Prod, gbScale s Rem, _, alPS, alRem2, alProdM,
        dPS, dRem2, dProdM, qexpWs1, rfl, hstS, hExtSt0S, harS, hExtAr0S, hdsPos, hSc2S,
        hP'Nv, hRem1Nv, hQs'Len, hqe1Len, hcanQs', hRed1, by rw [hProdEq]; exact hInvEq',
        by rw [hProdEq]; exact hOrderR', by rw [hProdEq]; exact hLeadP', hLeadQs',
        by rw [hGkOk.1] at hmGsS; framecalc using hmGsS⟩
    · subst h0S
      fbranch hSEq0 hSNe0
      · simp only [FmpzMpolyBinCapFail, FmpzMpolyBinCapRest, hNePP, ↓reduceIte] at hmS
        have hmGsS := dq_mono_cap_f_gs hExtMS (by framecalc using hmS :
          (WithDom (FmpzMpolyAtCap stM remPtr (gbScale s Rem) alRem2) dRem2 ⋆
           FmpzMpolyAt stM fPtr F ⋆ FmpzMpolyArrayAt stM gensPtr Gs ⋆ _) mS)
        exact hRet0 stS arS (FmpzMpolySlotCap pPtr alPS)
          (FmpzMpolyAtCap stS remPtr (gbScale s Rem) alRem2)
          (FmpzMpolyAtCap stS prodPtr Prod alProdM) dPS dRem2 dProdM qexpWs1 mS
          hstS hExtSt0S harS hExtAr0S hqe1Len (by rw [hGkOk.1] at hmGsS; framecalc using hmGsS)
      · exact absurd rfl hSNe0
  · subst h0M
    fbranch hEq0 hNe0
    · have hAtGM := sep_mono (P' := FmpzMpolyAt stM (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN))
        (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
        (by framecalc using hmM :
          (WithDom (FmpzMpolyAtCap stM (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN) alG) dG ⋆ _)
            mM)
      have hmGsM := hRepG stM mM hExt2M (by framecalc using hAtGM)
      have hmFM := dq_mono_cap2_f hExt2M (by framecalc using hmGsM :
        (WithDom (FmpzMpolyAtCap st2 pPtr (gbScale s P) alP2) dP2 ⋆
         WithDom (FmpzMpolyAtCap st2 remPtr (gbScale s Rem) alRem2) dRem2 ⋆
         FmpzMpolyAt st2 fPtr F ⋆ _) mM)
      exact hRet0 stM arM (FmpzMpolyAtCap stM pPtr (gbScale s P) alP2)
        (FmpzMpolyAtCap stM remPtr (gbScale s Rem) alRem2)
        (FmpzMpolySlotCap prodPtr alProdM) dP2 dRem2 dProdM qexpWs1 mM
        hstM hExtSt0M harM hExtAr0M hqe1Len (by rw [hGkOk.1] at hmFM; framecalc using hmFM)
    · exact absurd rfl hNe0

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private theorem divremQ_hit_scale_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    (hScale : Γ.Has "fmpz_mpoly_scalar_mul_fmpz" fmpzMpolyScalarMulSpec)
    {ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp wSc
      kIn scIn absCg qcoeff : BitVec 64}
    {Jstep : Cont [i64, i64, i64]}
    {st st1 : PoolState} {ar ar1 : ArenaState} {d s qc : Int} {F P Rem : FmpzMpoly}
    {Gs Qs : List FmpzMpoly} {p0 g0 : MpolyTerm} {pRest gRest : List MpolyTerm}
    {alP alRem alProd meas : Nat}
    {dRem dP dRemL dProd Dpad : BitVec 64 → Prop} {qexpWs1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hnv56 : F.nvars < 2 ^ 56) (hMeas : mpolyLeadMeasure P = meas)
    (hst1 : st1.Wf) (hExtSt1 : st.Extends st1) (har1 : ar1.Wf) (hExtAr1 : ar.Extends ar1)
    (hdPos : 0 < d) (hsPos : 0 < s) (hqcEq : qc * g0.coeff = s * p0.coeff)
    (hScDen : BigInt.Denotes st1 scIn d) (hAbsDen : BigInt.Denotes st1 absCg s)
    (hQcDen : BigInt.Denotes st1 qcoeff qc)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hQsLen : Qs.length = Gs.length)
    (hcanF : mpolyIsCanonical F) (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hu32P : mpolyExpsU32 P.terms)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hPHead : P.terms = p0 :: pRest) (hkLtN : kIn.toNat < Gs.length)
    (hGHead : (Gs[kIn.toNat]'hkLtN).terms = g0 :: gRest)
    (hdiv : mpolyExpDivides p0.exp g0.exp = true)
    (hqe1Len : qexpWs1.length = F.nvars)
    (hqe1Map : qexpWs1.map BitVec.toNat = mpolyExpSub p0.exp g0.exp)
    (hRed : mpolyIsReduced Gs Rem)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt)
    (hLeadP : ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P)
    (hLeadQs : ∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))
    (hm1 : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ Spec.optCell64 scPtr wSc ⋆
      WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st1 fPtr F ⋆
      FmpzMpolyArrayAt st1 gensPtr Gs ⋆
      WithDom (FmpzMpolyAtCap st1 pPtr P alP) dP ⋆
      WithDom (FmpzMpolyAtCap st1 remPtr Rem alRem) dRemL ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs1 ⋆ MemDom Dpad ⋆ R) m1)
    (hJstep : ∀ (sc' : BitVec 64) (m' : Mem 64),
      (∃ meas' : Nat, meas' < meas ∧
        dqOuterInv ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp wSc
          st ar F Gs dRem Dpad R meas' (ngens, sc', ()) m') →
      Jstep (ngens, sc', 1#64, ()) m')
    (hRet0 : ∀ (stF : PoolState) (arF : ArenaState) (Pp Prem Pprod : Mem 64 → Prop)
      (dPF dRemF dProdF : BitVec 64 → Prop) (qexpWsF : List (BitVec 32)) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → qexpWsF.length = F.nvars →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF arF ⋆ Spec.optCell64 scPtr wSc ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stF fPtr F ⋆
       FmpzMpolyArrayAt stF gensPtr Gs ⋆
       WithDom Pp dPF ⋆ WithDom Prem dRemF ⋆ WithDom Pprod dProdF ⋆
       optExpArrayAt qexp F.nvars qexpWsF ⋆ MemDom Dpad ⋆ R) mF →
      Q (0#64, ()) mF) :
    wp Γ Q X (dqHitScaleExpr ctxPtr gensPtr ngens poolPtr pPtr remPtr prodPtr qexp
      kIn scIn absCg qcoeff Jstep) m1 := by
  have hnv64 : F.nvars < 2 ^ 64 := by omega
  dsimp only [dqHitScaleExpr, dqHitBodyExpr, dqOuterLoopExpr, dqAfterVal, dqStore5,
    dqEThen, dqEElse, dqEGrp0Body, dqEGrp0Entry, dqEGrp1Body, dqEGrp2Body, dqEGrp3Body,
    dqEGrp3Entry, dqECall64, dqELoad64, dqEStore, dqELet0,
    fmpz_mpoly_divrem_ideal_q, fmpz_mpoly_divrem_ideal_q_body, Blocks.get]
  fjoin_vars (inv := fun sc2 m2 =>
    ∃ (st2 : PoolState) (ar2 : ArenaState) (alP2 alRem2 : Nat) (dP2 dRem2 : BitVec 64 → Prop),
      st2.Wf ∧ st.Extends st2 ∧ ar2.Wf ∧ ar.Extends ar2 ∧
      BigInt.Denotes st2 sc2 (d * s) ∧ BigInt.Denotes st2 qcoeff qc ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆ Spec.optCell64 scPtr wSc ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st2 fPtr F ⋆
       FmpzMpolyArrayAt st2 gensPtr Gs ⋆
       WithDom (FmpzMpolyAtCap st2 pPtr (gbScale s P) alP2) dP2 ⋆
       WithDom (FmpzMpolyAtCap st2 remPtr (gbScale s Rem) alRem2) dRem2 ⋆
       WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
       optExpArrayAt qexp F.nvars qexpWs1 ⋆ MemDom Dpad ⋆ R) m2)
  · rintro ⟨st2, ar2, alP2, alRem2, dP2, dRem2, hst2, hExtSt2, har2, hExtAr2, hSc2Den, hQc2Den, hm2⟩
    exact divremQ_hit_mulsub_wp hMulTerm hSub hnv64 hMeas hst2 hExtSt2 har2 hExtAr2
      hdPos hsPos hqcEq hSc2Den hQc2Den hPNv hRemNv hQsLen hcanF hcanP hcanRem hu32P hcanQs
      hcanGs hPHead hkLtN hGHead hdiv hqe1Len hqe1Map hRed hInvEq hOrderR hLeadP hLeadQs
      hm2 hJstep hRet0
  · have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hm1 :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ _) m1)
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, s, 1, _, hst1, hAbsDen, dq_biOne_denotes st1, by framecalc using hmUnp, ?_⟩
    dsimp only; fbranch hCmpNe hCmpEq
    · -- `abs_cg != 1`: multiply `scale`, `p`, `rem` by `abs_cg`
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, d, s, _, hst1, hScDen, hAbsDen, by framecalc using hmUnp, ?_⟩
      dsimp only; intro newSc stM mM hstM hExt1M hMulRes hmM
      have hExtSt0M := PoolState.Extends.trans hExtSt1 hExt1M
      have hmCtxM := mpolyCtxPtrs_pack (by framecalc using hmM :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
         FlintArenaAt arenaPtr ar1 ⋆ _) mM)
      have hmFM := dq_mono_cap2_f hExt1M (by framecalc using hmCtxM :
        (WithDom (FmpzMpolyAtCap st1 pPtr P alP) dP ⋆
         WithDom (FmpzMpolyAtCap st1 remPtr Rem alRem) dRemL ⋆
         FmpzMpolyAt st1 fPtr F ⋆ _) mM)
      have hmGsM := fmpzMpolyArrayAt_mono_sep hExt1M (by framecalc using hmFM :
        (FmpzMpolyArrayAt st1 gensPtr Gs ⋆ _) mM)
      fbranch hOom hOk
      · exact hRet0 stM ar1 (FmpzMpolyAtCap stM pPtr P alP)
          (FmpzMpolyAtCap stM remPtr Rem alRem) (FmpzMpolySlotCap prodPtr alProd)
          dP dRemL dProd qexpWs1 mM hstM hExtSt0M har1 hExtAr1 hqe1Len (by framecalc using hmGsM)
      · have hNewScDen : BigInt.Denotes stM newSc (d * s) :=
          hMulRes.resolve_left hOk
        have hAbsM := BigInt.Denotes.mono hExt1M hAbsDen
        have hQcM := BigInt.Denotes.mono hExt1M hQcDen
        have hPreP := dq_unary_self_pre (m := mM) (by framecalc using hmGsM :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM ar1 ⋆
           WithDom (FmpzMpolyAtCap stM pPtr P alP) dP ⋆ _) mM)
        refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, stM, ar1, P, s, P.nvars, alP, alP, dP, dP, _,
          hstM, har1, by rw [hPNv]; exact hnv56, hAbsM, hPreP, ?_⟩
        dsimp only; intro rcP stP arP alP2 dP2 mP _ hstP hExtMP harP hExtAr1P
        have hExtSt0P := PoolState.Extends.trans hExtSt0M hExtMP
        have hExtAr0P := ArenaState.Extends.trans hExtAr1 hExtAr1P
        refine ⟨fun h1P hmP => ?_, fun h0P hmP => ?_⟩
        · subst h1P
          fbranch hPEq0 hPNe0
          · exact absurd hPEq0 (by decide)
          simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, ↓reduceIte, sep_emp] at hmP
          have hmGsP := dq_mono_cap_f_gs hExtMP (by framecalc using hmP :
            (WithDom (FmpzMpolyAtCap stM remPtr Rem alRem) dRemL ⋆
             FmpzMpolyAt stM fPtr F ⋆ FmpzMpolyArrayAt stM gensPtr Gs ⋆ _) mP)
          have hAbsP := BigInt.Denotes.mono hExtMP hAbsM
          have hQcP := BigInt.Denotes.mono hExtMP hQcM
          have hNewScP := BigInt.Denotes.mono hExtMP hNewScDen
          have hPreRem := dq_unary_self_pre (m := mP) (by framecalc using hmGsP :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stP arP ⋆
             WithDom (FmpzMpolyAtCap stP remPtr Rem alRem) dRemL ⋆ _) mP)
          refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, arenaPtr, stP, arP, Rem, s, Rem.nvars, alRem, alRem, dRemL, dRemL, _,
            hstP, harP, by rw [hRemNv]; exact hnv56, hAbsP, hPreRem, ?_⟩
          dsimp only; intro rcR stR arR alRem2 dRem2 mR _ hstR hExtPR harR hExtArPR
          have hExtSt0R := PoolState.Extends.trans hExtSt0P hExtPR
          have hExtAr0R := ArenaState.Extends.trans hExtAr0P hExtArPR
          refine ⟨fun h1R hmR => ?_, fun h0R hmR => ?_⟩
          · subst h1R
            fbranch hREq0 hRNe0
            · exact absurd hREq0 (by decide)
            simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, ↓reduceIte, sep_emp] at hmR
            have hmGsR := dq_mono_cap_f_gs hExtPR (by framecalc using hmR :
              (WithDom (FmpzMpolyAtCap stP pPtr (gbScale s P) alP2) dP2 ⋆
               FmpzMpolyAt stP fPtr F ⋆ FmpzMpolyArrayAt stP gensPtr Gs ⋆ _) mR)
            exact hJ newSc mR ⟨stR, arR, alP2, alRem2, dP2, dRem2, hstR, hExtSt0R, harR, hExtAr0R,
              BigInt.Denotes.mono hExtPR hNewScP, BigInt.Denotes.mono hExtPR hQcP,
              by framecalc using hmGsR⟩
          · subst h0R
            fbranch hREq0 hRNe0
            · simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, ↓reduceIte, sep_emp] at hmR
              have hmGsR := dq_mono_cap_f_gs hExtPR (by framecalc using hmR :
                (WithDom (FmpzMpolyAtCap stP pPtr (gbScale s P) alP2) dP2 ⋆
                 FmpzMpolyAt stP fPtr F ⋆ FmpzMpolyArrayAt stP gensPtr Gs ⋆ _) mR)
              exact hRet0 stR arR (FmpzMpolyAtCap stR pPtr (gbScale s P) alP2)
                (FmpzMpolySlotCap remPtr alRem2) (FmpzMpolySlotCap prodPtr alProd)
                dP2 dRem2 dProd qexpWs1 mR hstR hExtSt0R harR hExtAr0R hqe1Len
                (by framecalc using hmGsR)
            · exact absurd rfl hRNe0
        · subst h0P
          fbranch hPEq0 hPNe0
          · simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, ↓reduceIte, sep_emp] at hmP
            have hmGsP := dq_mono_cap_f_gs hExtMP (by framecalc using hmP :
              (WithDom (FmpzMpolyAtCap stM remPtr Rem alRem) dRemL ⋆
               FmpzMpolyAt stM fPtr F ⋆ FmpzMpolyArrayAt stM gensPtr Gs ⋆ _) mP)
            exact hRet0 stP arP (FmpzMpolySlotCap pPtr alP2)
              (FmpzMpolyAtCap stP remPtr Rem alRem) (FmpzMpolySlotCap prodPtr alProd)
              dP2 dRemL dProd qexpWs1 mP hstP hExtSt0P harP hExtAr0P hqe1Len
              (by framecalc using hmGsP)
          · exact absurd rfl hPNe0
    · -- `abs_cg == 1`: `s = 1`, no scaling needed
      have hs1 : s = 1 := by
        have h0 : cmpInt64 s 1 = 0#64 := by simpa using hCmpEq
        unfold cmpInt64 at h0
        by_cases hlt : s < 1
        · simp [hlt] at h0
        · by_cases hgt : 1 < s
          · simp [hlt, hgt] at h0
          · omega
      exact hJ scIn m1 ⟨st1, ar1, alP, alRem, dP, dRemL, hst1, hExtSt1, har1, hExtAr1,
        by rw [hs1, Int.mul_one]; exact hScDen, hQcDen,
        by rw [hs1, divremQ_gbScale_one hcanP, divremQ_gbScale_one hcanRem]; exact hm1⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private theorem divremQ_hit_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    (hScale : Γ.Has "fmpz_mpoly_scalar_mul_fmpz" fmpzMpolyScalarMulSpec)
    {ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp wSc
      kIn scIn : BitVec 64}
    {Jstep : Cont [i64, i64, i64]}
    {st stL : PoolState} {ar arL : ArenaState} {d : Int} {F P Rem : FmpzMpoly}
    {Gs Qs : List FmpzMpoly} {p0 g0 : MpolyTerm} {pRest gRest : List MpolyTerm}
    {alP alRem alProd meas : Nat}
    {dRem dP dRemL dProd Dpad : BitVec 64 → Prop} {qexpWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hnv56 : F.nvars < 2 ^ 56) (hMeas : mpolyLeadMeasure P = meas)
    (hstL : stL.Wf) (hExtStL : st.Extends stL) (harL : arL.Wf) (hExtArL : ar.Extends arL)
    (hdPos : 0 < d) (hScDen : BigInt.Denotes stL scIn d)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hQsLen : Qs.length = Gs.length)
    (hcanF : mpolyIsCanonical F) (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hu32P : mpolyExpsU32 P.terms)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hPHead : P.terms = p0 :: pRest) (hkLtN : kIn.toNat < Gs.length)
    (hGHead : (Gs[kIn.toNat]'hkLtN).terms = g0 :: gRest)
    (hdiv : mpolyExpDivides p0.exp g0.exp = true) (hqeLen : qexpWs.length = F.nvars)
    (hRed : mpolyIsReduced Gs Rem)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt)
    (hLeadP : ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P)
    (hLeadQs : ∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))
    (hml : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ Spec.optCell64 scPtr wSc ⋆
      WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stL fPtr F ⋆
      FmpzMpolyArrayAt stL gensPtr Gs ⋆
      WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆
      WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) ml)
    (hJstep : ∀ (sc' : BitVec 64) (m' : Mem 64),
      (∃ meas' : Nat, meas' < meas ∧
        dqOuterInv ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp wSc
          st ar F Gs dRem Dpad R meas' (ngens, sc', ()) m') →
      Jstep (ngens, sc', 1#64, ()) m')
    (hRet0 : ∀ (stF : PoolState) (arF : ArenaState) (Pp Prem Pprod : Mem 64 → Prop)
      (dPF dRemF dProdF : BitVec 64 → Prop) (qexpWsF : List (BitVec 32)) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → qexpWsF.length = F.nvars →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF arF ⋆ Spec.optCell64 scPtr wSc ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stF fPtr F ⋆
       FmpzMpolyArrayAt stF gensPtr Gs ⋆
       WithDom Pp dPF ⋆ WithDom Prem dRemF ⋆ WithDom Pprod dProdF ⋆
       optExpArrayAt qexp F.nvars qexpWsF ⋆ MemDom Dpad ⋆ R) mF →
      Q (0#64, ()) mF) :
    wp Γ Q X (dqHitBodyExpr ctxPtr gensPtr ngens (BitVec.ofNat 64 F.nvars) poolPtr
      pPtr remPtr prodPtr qexp kIn scIn Jstep) ml := by
  have hnv64 : F.nvars < 2 ^ 64 := by omega
  have hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]
  have hGkOk := hcanGs (Gs[kIn.toNat]'hkLtN) (List.getElem_mem hkLtN)
  have hg0Nz : g0.coeff ≠ 0 := (hGkOk.2.1 g0 (by rw [hGHead]; exact List.mem_cons_self ..)).1
  -- Load `cg = gens[k].coeffs[0]` and `cp = p->coeffs[0]`
  obtain ⟨cP, _, hsP, cTailP, _, _, _, _, hlenP, _, _, _, _, hdenP, _, hflP⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hml : (WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆ _) ml))
  have hldCP : loadVal ml i64 pPtr = some cP := loadVal_cell64 (by framecalc using hflP)
  have hldCp0 : loadVal ml i64 (cP + 0#64 * 8#64) =
      some (hsP[0]'(by rw [hlenP, hPHead]; simp)) := by
    have h := array64_load_idx_mp (m := ml) (a := cP) (xs := hsP ++ cTailP) (i := 0#64)
      (by rw [List.length_append, hlenP, hPHead]; simp; omega) (by framecalc using hflP)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod,
      List.getElem_append_left (by rw [hlenP, hPHead]; simp : 0 < hsP.length)] at h; exact h
  have hCpDen : BigInt.Denotes stL (hsP[0]'(by rw [hlenP, hPHead]; simp)) p0.coeff := by
    have h := BigIntListDenotes.getElem hdenP 0 (by rw [hlenP, hPHead]; simp) (by simp [hPHead])
    simpa [hPHead, List.getElem_map] using h
  obtain ⟨_, hAtG, _⟩ := fmpzMpolyArrayAt_focus_k_sep hkLtN
    (by framecalc using hml : (FmpzMpolyArrayAt stL gensPtr Gs ⋆ _) ml)
  obtain ⟨alG, dG, hCapG⟩ := fmpzMpolyAt_to_cap_withDom (by rw [hGkOk.1]; exact hnv64)
    (by framecalc using hAtG :
      (FmpzMpolyAt stL (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN) ⋆ _) ml)
  obtain ⟨cG, _, hsG, cTailG, _, _, _, _, hlenG, _, _, _, _, hdenG, _, hflG⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapG)
  have hldCG : loadVal ml i64 (gensPtr + kIn * 40#64) = some cG :=
    loadVal_cell64 (by framecalc using hflG)
  have hldCg0 : loadVal ml i64 (cG + 0#64 * 8#64) =
      some (hsG[0]'(by rw [hlenG, hGHead]; simp)) := by
    have h := array64_load_idx_mp (m := ml) (a := cG) (xs := hsG ++ cTailG) (i := 0#64)
      (by rw [List.length_append, hlenG, hGHead]; simp; omega) (by framecalc using hflG)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod,
      List.getElem_append_left (by rw [hlenG, hGHead]; simp : 0 < hsG.length)] at h; exact h
  have hCgDen : BigInt.Denotes stL (hsG[0]'(by rw [hlenG, hGHead]; simp)) g0.coeff := by
    have h := BigIntListDenotes.getElem hdenG 0 (by rw [hlenG, hGHead]; simp) (by simp [hGHead])
    simpa [hGHead, List.getElem_map] using h
  let cgH := hsG[0]'(by rw [hlenG, hGHead]; simp)
  let cpH := hsP[0]'(by rw [hlenP, hPHead]; simp)
  dsimp only [dqHitBodyExpr, dqOuterLoopExpr, dqAfterVal, dqStore5, dqEThen, dqEElse,
    dqEGrp0Body, dqEGrp0Entry, dqEGrp1Body, dqEGrp2Body, dqEGrp3Body, dqEGrp3Entry,
    dqECall64, dqELoad64, dqEStore, dqELet0,
    fmpz_mpoly_divrem_ideal_q, fmpz_mpoly_divrem_ideal_q_body, Blocks.get]
  wp_unfold; refine ⟨cG, hldCG, cgH, hldCg0, cP, hldCP, cpH, hldCp0, ?_⟩
  -- Join 1: after `if (bi_is_neg(pool, cg) != 0) { abs_cg = bi_neg(...); qcoeff = bi_neg(...); }`
  fjoin_vars (inv := fun absCg qcoeff mN =>
    ∃ (stN : PoolState) (s qc : Int),
      stN.Wf ∧ st.Extends stN ∧ 0 < s ∧ qc * g0.coeff = s * p0.coeff ∧
      BigInt.Denotes stN scIn d ∧ BigInt.Denotes stN absCg s ∧ BigInt.Denotes stN qcoeff qc ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stN arL ⋆ Spec.optCell64 scPtr wSc ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stN fPtr F ⋆
       FmpzMpolyArrayAt stN gensPtr Gs ⋆
       WithDom (FmpzMpolyAtCap stN pPtr P alP) dP ⋆
       WithDom (FmpzMpolyAtCap stN remPtr Rem alRem) dRemL ⋆
       WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
       optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) mN)
  · rintro ⟨stN, s, qc, hstN, hExtStN, hsPos, hqcEq, hScN, hAbsN, hQcN, hmN⟩
    -- Join 2: after `if (nv > 0) mpoly_exp_sub(qexp, p->exps, gens[k].exps, nv)`
    refine wp_join0 (fun mE =>
        ∃ qexpWs1 : List (BitVec 32), qexpWs1.length = F.nvars ∧
          qexpWs1.map BitVec.toNat = mpolyExpSub p0.exp g0.exp ∧
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stN arL ⋆ Spec.optCell64 scPtr wSc ⋆
           WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stN fPtr F ⋆
           FmpzMpolyArrayAt stN gensPtr Gs ⋆
           WithDom (FmpzMpolyAtCap stN pPtr P alP) dP ⋆
           WithDom (FmpzMpolyAtCap stN remPtr Rem alRem) dRemL ⋆
           WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
           optExpArrayAt qexp F.nvars qexpWs1 ⋆ MemDom Dpad ⋆ R) mE)
      (fun _ mE ⟨qexpWs1, hqe1Len, hqe1Map, hmE⟩ =>
        divremQ_hit_scale_wp hCmp hMul hMulTerm hSub hScale hnv56 hMeas hstN hExtStN harL hExtArL
          hdPos hsPos hqcEq hScN hAbsN hQcN hPNv hRemNv hQsLen hcanF hcanP hcanRem hu32P hcanQs
          hcanGs hPHead hkLtN hGHead hdiv hqe1Len hqe1Map hRed hInvEq hOrderR hLeadP hLeadQs
          hmE hJstep hRet0)
      (fun Je hJe => ?_)
    fbranch hnvPos hnvZ
    · have hnvGt0 : 0 < F.nvars := by rw [← hFNvNat]; exact hnvPos
      have hnvNe0 : F.nvars ≠ 0 := by omega
      obtain ⟨cPN, ePN, hsPN, cTailPN, eTailPN, _, hu32PN, hnvPN, hlenPN, halPN, hltPN, hetPN, _,
          hdenPN, hDPN, hflPN⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hmN : (WithDom (FmpzMpolyAtCap stN pPtr P alP) dP ⋆ _) mN))
      have hldEP : loadVal mN i64 (pPtr + 8#64) = some ePN :=
        loadVal_cell64 (by framecalc using hflPN)
      obtain ⟨_, hspP, hlenRP, hdecRP⟩ :=
        array32_lead_row_focus (ePtr := ePN) (eTail := eTailPN) hcanP hu32PN hPHead
      have hflPN' := hflPN
      unfold optExpArrayAt at hflPN'; simp only [hnvNe0, ↓reduceIte] at hflPN'
      rw [hspP] at hflPN'
      obtain ⟨RgN, hAtGN, hRepGN⟩ := fmpzMpolyArrayAt_focus_k_sep hkLtN
        (by framecalc using hflPN' : (FmpzMpolyArrayAt stN gensPtr Gs ⋆ _) mN)
      obtain ⟨alGN, dGN, hCapGN⟩ := fmpzMpolyAt_to_cap_withDom (by rw [hGkOk.1]; exact hnv64)
        (by framecalc using hAtGN :
          (FmpzMpolyAt stN (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN) ⋆ _) mN)
      obtain ⟨cGN, eGN, hsGN, cTailGN, eTailGN, _, hu32GN, hnvGN, hlenGN, halGN, hltGN, hetGN, _,
          hdenGN, hDGN, hflGN⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapGN)
      have hldEG : loadVal mN i64 (gensPtr + kIn * 40#64 + 8#64) = some eGN :=
        loadVal_cell64 (by framecalc using hflGN)
      obtain ⟨_, hspG, hlenRG, hdecRG⟩ :=
        array32_lead_row_focus (ePtr := eGN) (eTail := eTailGN) hGkOk.2 hu32GN hGHead
      have hmBoth := hflGN; rw [hspG] at hmBoth
      refine ⟨ePN, hldEP, eGN, hldEG, ?_⟩
      refine wp_call_spec hExpSub ?_; dsimp only [vals, Arg.val]
      refine ⟨qexpWs, p0.exp.map (BitVec.ofNat 32), g0.exp.map (BitVec.ofNat 32), _,
        by rw [hqeLen, hFNvNat], by rw [hlenRP, hPNv, hFNvNat], by rw [hlenRG, hGkOk.1, hFNvNat],
        by rw [hdecRP, hdecRG]; exact hdiv, by framecalc using hmBoth, ?_⟩
      dsimp only; intro ds' mE hdsLen hdsMap hmE
      rw [hdecRP, hdecRG] at hdsMap
      have hmEG := sep_mono
        (P' := array (t := i32) eGN (mpolyEncodeExps (Gs[kIn.toNat]'hkLtN).terms ++ eTailGN))
        (fun _ h => by rw [hspG]; exact h)
        (by framecalc using hmE :
          ((array (t := i32) eGN (g0.exp.map (BitVec.ofNat 32)) ⋆
            array (t := i32) (eGN + BitVec.ofNat 64 (4 * (Gs[kIn.toNat]'hkLtN).nvars))
              ((mpolyEncodeExps (Gs[kIn.toNat]'hkLtN).terms ++ eTailGN).drop
                (Gs[kIn.toNat]'hkLtN).nvars)) ⋆ _) mE)
      have hpackG := fmpzMpolyAtCap_withDom_pack (m := mE) (p := gensPtr + kIn * 40#64)
        (cPtr := cGN) (ePtr := eGN) (hs := hsGN) (cTail := cTailGN) (eTail := eTailGN) (D := dGN)
        hGkOk.2 hu32GN hnvGN hlenGN halGN hltGN hetGN hdenGN hDGN (by framecalc using hmEG)
      have hAtG1 := sep_mono (P' := FmpzMpolyAt stN (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN))
        (fun _ hw => fmpzMpolyAtCap_to_at hw.1) hpackG
      have hRepG1 := hRepGN stN mE (PoolState.Extends.refl stN) (by framecalc using hAtG1)
      have hmEP := sep_mono (P' := array (t := i32) ePN (mpolyEncodeExps P.terms ++ eTailPN))
        (fun _ h => by rw [hspP]; exact h)
        (by framecalc using hRepG1 :
          ((array (t := i32) ePN (p0.exp.map (BitVec.ofNat 32)) ⋆
            array (t := i32) (ePN + BitVec.ofNat 64 (4 * P.nvars))
              ((mpolyEncodeExps P.terms ++ eTailPN).drop P.nvars)) ⋆ _) mE)
      have hpackP := fmpzMpolyAtCap_withDom_pack (m := mE) (p := pPtr) (cPtr := cPN) (ePtr := ePN)
        (hs := hsPN) (cTail := cTailPN) (eTail := eTailPN) (D := dP)
        hcanP hu32PN hnvPN hlenPN halPN hltPN hetPN hdenPN hDPN (by framecalc using hmEP)
      have hOpt1 := sep_mono (P' := optExpArrayAt qexp F.nvars ds')
        (fun _ ha => by unfold optExpArrayAt; simp only [hnvNe0, ↓reduceIte]; exact ha)
        (by framecalc using hpackP : (array (t := i32) qexp ds' ⋆ _) mE)
      exact hJe mE ⟨ds', by rw [hdsLen, hFNvNat], hdsMap, by framecalc using hOpt1⟩
    · have hnv0 : F.nvars = 0 := by
        have h : (BitVec.ofNat 64 F.nvars).toNat ≤ 0 := by simpa using hnvZ
        rw [hFNvNat] at h; omega
      have hqe0 : qexpWs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hp0E : p0.exp = [] := List.eq_nil_of_length_eq_zero
        ((hcanP.1 p0 (by rw [hPHead]; exact List.mem_cons_self ..)).2.trans (hPNv.trans hnv0))
      have hg0E : g0.exp = [] := List.eq_nil_of_length_eq_zero
        ((hGkOk.2.1 g0 (by rw [hGHead]; exact List.mem_cons_self ..)).2.trans (hGkOk.1.trans hnv0))
      exact hJe mN ⟨qexpWs, hqeLen, by rw [hqe0, hp0E, hg0E]; rfl, hmN⟩
  · -- Entry of Join 1: `bi_is_neg(pool, cg)`
    have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hml :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ _) ml)
    refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨stL, g0.coeff, _, hstL, hCgDen, by framecalc using hmUnp, ?_⟩
    dsimp only; fbranch hNegBr hPosBr
    · have hgNeg : g0.coeff < 0 := by
        by_cases h : g0.coeff < 0
        · exact h
        · simp [h] at hNegBr
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, g0.coeff, _, hstL, hCgDen, by framecalc using hmUnp, ?_⟩
      dsimp only; intro abs1 stA mA hstA hExtLA hAbs1Res hmA
      have hCpA := BigInt.Denotes.mono hExtLA hCpDen
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨stA, p0.coeff, _, hstA, hCpA, by framecalc using hmA, ?_⟩
      dsimp only; intro qc1 stB mB hstB hExtAB hQc1Res hmB
      have hExtLB := PoolState.Extends.trans hExtLA hExtAB
      have hExtSt0B := PoolState.Extends.trans hExtStL hExtLB
      have hmCtxB := mpolyCtxPtrs_pack (by framecalc using hmB :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stB ⋆
         FlintArenaAt arenaPtr arL ⋆ _) mB)
      have hmFB := dq_mono_cap2_f hExtLB (by framecalc using hmCtxB :
        (WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆
         WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆
         FmpzMpolyAt stL fPtr F ⋆ _) mB)
      have hmGsB := fmpzMpolyArrayAt_mono_sep hExtLB (by framecalc using hmFB :
        (FmpzMpolyArrayAt stL gensPtr Gs ⋆ _) mB)
      fbranch hAbsOom hAbsOk
      · exact hRet0 stB arL (FmpzMpolyAtCap stB pPtr P alP)
          (FmpzMpolyAtCap stB remPtr Rem alRem) (FmpzMpolySlotCap prodPtr alProd)
          dP dRemL dProd qexpWs mB hstB hExtSt0B harL hExtArL hqeLen (by framecalc using hmGsB)
      · fbranch hQcOom hQcOk
        · exact hRet0 stB arL (FmpzMpolyAtCap stB pPtr P alP)
            (FmpzMpolyAtCap stB remPtr Rem alRem) (FmpzMpolySlotCap prodPtr alProd)
            dP dRemL dProd qexpWs mB hstB hExtSt0B harL hExtArL hqeLen (by framecalc using hmGsB)
        · have hAbsB := BigInt.Denotes.mono hExtAB (hAbs1Res.resolve_left hAbsOk)
          have hQcB := hQc1Res.resolve_left hQcOk
          have hScB := BigInt.Denotes.mono hExtLB hScDen
          exact hJ abs1 qc1 mB ⟨stB, -g0.coeff, -p0.coeff, hstB, hExtSt0B, by omega,
            by rw [Int.neg_mul, Int.neg_mul, Int.mul_comm p0.coeff g0.coeff],
            hScB, hAbsB, hQcB, by framecalc using hmGsB⟩
    · have hgPos : 0 < g0.coeff := by
        by_cases h : g0.coeff < 0
        · simp [h] at hPosBr
        · omega
      exact hJ cgH cpH ml ⟨stL, g0.coeff, p0.coeff, hstL, hExtStL, hgPos,
        Int.mul_comm p0.coeff g0.coeff, hScDen, hCgDen, hCpDen, hml⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem divremQ_miss_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp wSc scH : BitVec 64}
    {JafterDiv : Cont []}
    {st stL : PoolState} {ar arL : ArenaState} {d : Int} {F P Rem : FmpzMpoly}
    {Gs Qs : List FmpzMpoly} {p0 : MpolyTerm} {pRest : List MpolyTerm}
    {alP alRem alProd meas : Nat}
    {dRem dP dRemL dProd Dpad : BitVec 64 → Prop} {qexpWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hnv64 : F.nvars < 2 ^ 64) (hMeas : mpolyLeadMeasure P = meas)
    (hstL : stL.Wf) (hExtStL : st.Extends stL) (harL : arL.Wf) (hExtArL : ar.Extends arL)
    (hdPos : 0 < d) (hScDen : BigInt.Denotes stL scH d)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hQsLen : Qs.length = Gs.length)
    (hcanF : mpolyIsCanonical F) (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hPHead : P.terms = p0 :: pRest) (hqeLen : qexpWs.length = F.nvars)
    (hIndivP0 : ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides p0.exp lt.exp = false | [] => True)
    (hRed : mpolyIsReduced Gs Rem)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = gbScale d F)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt)
    (hLeadP : ∀ ltf, F.terms.head? = some ltf → mpolyLeadLe ltf.exp P)
    (hLeadQs : ∀ ltf, F.terms.head? = some ltf →
      ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))
    (hml : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ Spec.optCell64 scPtr wSc ⋆
      WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stL fPtr F ⋆
      FmpzMpolyArrayAt stL gensPtr Gs ⋆
      WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆
      WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) ml)
    (hJafter : ∀ m' : Mem 64,
      (∃ meas' : Nat, meas' < meas ∧
        dqOuterInv ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp wSc
          st ar F Gs dRem Dpad R meas' (BitVec.ofNat 64 Gs.length, scH, ()) m') →
      JafterDiv () m')
    (hRet0 : ∀ (stF : PoolState) (arF : ArenaState) (Pp Prem Pprod : Mem 64 → Prop)
      (dPF dRemF dProdF : BitVec 64 → Prop) (qexpWsF : List (BitVec 32)) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → qexpWsF.length = F.nvars →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF arF ⋆ Spec.optCell64 scPtr wSc ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stF fPtr F ⋆
       FmpzMpolyArrayAt stF gensPtr Gs ⋆
       WithDom Pp dPF ⋆ WithDom Prem dRemF ⋆ WithDom Pprod dProdF ⋆
       optExpArrayAt qexp F.nvars qexpWsF ⋆ MemDom Dpad ⋆ R) mF →
      Q (0#64, ()) mF) :
    wp Γ Q X (dqMissBodyExpr (BitVec.ofNat 64 F.nvars) arenaPtr pPtr remPtr JafterDiv) ml := by
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec :=
    hExpCopy.of_le Spec.le_or_left
  have hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]
  obtain ⟨cP, eP, hsP, cTailP, eTailP, hlenEP, hu32P, hnvPLt, hlenP, halP, hltP, hetP, hbytesP,
      hdenP, hDP, hflP⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hml : (WithDom (FmpzMpolyAtCap stL pPtr P alP) dP ⋆ _) ml))
  have hPLenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hcanRem', hcanP', hRed', hInvEq', hOrderR', hLeadP', hMeasDec⟩ :=
    divremQ_miss_step hPNv hRemNv hcanF hcanP hcanRem hcanQs hcanGs hu32P hPHead
      hIndivP0 hRed hInvEq hOrderR hLeadP
  have hldCP : loadVal ml i64 pPtr = some cP := loadVal_cell64 (by framecalc using hflP)
  have hldC0 : loadVal ml i64 (cP + 0#64 * 8#64) =
      some (hsP[0]'(by rw [hlenP, hPHead]; simp)) := by
    have h := array64_load_idx_mp (m := ml) (a := cP) (xs := hsP ++ cTailP) (i := 0#64)
      (by rw [List.length_append, hlenP, hPHead]; simp; omega) (by framecalc using hflP)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod,
      List.getElem_append_left (by rw [hlenP, hPHead]; simp : 0 < hsP.length)] at h; exact h
  have hdC0 : BigInt.Denotes stL (hsP[0]'(by rw [hlenP, hPHead]; simp)) p0.coeff := by
    have h := BigIntListDenotes.getElem hdenP 0 (by rw [hlenP, hPHead]; simp) (by simp [hPHead])
    simpa [hPHead, List.getElem_map] using h
  have hldEP : loadVal ml i64 (pPtr + 8#64) = some eP := loadVal_cell64 (by framecalc using hflP)
  obtain ⟨_, hspP, hlenRP, hdecRP⟩ :=
    array32_lead_row_focus (ePtr := eP) (eTail := eTailP) hcanP hu32P hPHead
  have hUnpCtx := mpolyCtxPtrs_unpack (by framecalc using hflP :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ _) ml)
  have hRawRem := withDom_mono_pred (fun _ ha => ha.2)
    (by framecalc using hUnpCtx : (WithDom (FmpzMpolyAtCap stL remPtr Rem alRem) dRemL ⋆ _) ml)
  have hoptEPDef : optExpArrayAt eP Rem.nvars (p0.exp.map (BitVec.ofNat 32)) =
      if F.nvars = 0 then emp else array (t := i32) eP (p0.exp.map (BitVec.ofNat 32)) := by
    unfold optExpArrayAt; rw [hRemNv]
  have hFocEP : (optExpArrayAt eP Rem.nvars (p0.exp.map (BitVec.ofNat 32)) ⋆
      (if F.nvars = 0 then array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP)
       else array (t := i32) (eP + BitVec.ofNat 64 (4 * P.nvars))
         ((mpolyEncodeExps P.terms ++ eTailP).drop P.nvars)) ⋆
      WithDom (FmpzMpolyRawAtCap stL remPtr Rem alRem) dRemL ⋆
      FlintArenaAt arenaPtr arL ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr stL ⋆ Spec.optCell64 scPtr wSc ⋆ WithDom (FmpzMpolySlot rPtr) dRem ⋆
      FmpzMpolyAt stL fPtr F ⋆ FmpzMpolyArrayAt stL gensPtr Gs ⋆
      cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 alP) ⋆
      cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cP (hsP ++ cTailP) ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) ml := by
    rw [hoptEPDef]
    by_cases h0 : F.nvars = 0
    · simp only [h0, ↓reduceIte, emp_sep]; framecalc using hRawRem
    · simp only [h0, ↓reduceIte]; have h1 := hRawRem; rw [hspP] at h1; framecalc using h1
  have hUnfocEP : ∀ (X' : Mem 64 → Prop) (m' : Mem 64),
      (optExpArrayAt eP Rem.nvars (p0.exp.map (BitVec.ofNat 32)) ⋆
       (if F.nvars = 0 then array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP)
        else array (t := i32) (eP + BitVec.ofNat 64 (4 * P.nvars))
          ((mpolyEncodeExps P.terms ++ eTailP).drop P.nvars)) ⋆ X') m' →
      (array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP) ⋆ X') m' := by
    intro X' m' hm'; unfold optExpArrayAt at hm'; rw [hRemNv] at hm'
    by_cases h0 : F.nvars = 0
    · simp only [h0, ↓reduceIte, emp_sep] at hm'; exact hm'
    · simp only [h0, ↓reduceIte] at hm'; rw [hspP]; framecalc using hm'
  dsimp only [dqMissBodyExpr, dqOuterLoopExpr, dqAfterVal, dqStore5, dqEThen, dqEElse,
    dqEGrp0Body, dqEGrp0Entry, dqEGrp1Body, dqEGrp2Body, dqEGrp3Body, dqECall64, dqELoad64,
    dqEStore, dqELet0, fmpz_mpoly_divrem_ideal_q, fmpz_mpoly_divrem_ideal_q_body, Blocks.get]
  wp_unfold; refine ⟨cP, hldCP, hsP[0]'(by rw [hlenP, hPHead]; simp), hldC0, eP, hldEP, ?_⟩
  refine wp_call_spec hPush ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, arL, Rem, p0.coeff, alRem, p0.exp.map (BitVec.ofNat 32), dRemL, _,
    hstL, harL, hdC0, by rw [hlenRP, hPNv, hRemNv], by framecalc using hFocEP, ?_⟩
  dsimp only; intro rcP ar2 alRem2 dRem2 m2 _ har2 hExtL2 _
  have hExt02 := ArenaState.Extends.trans hExtArL hExtL2
  refine ⟨fun h1 hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
  · subst h1
    fbranch hEq0 hNe0
    · exact absurd hEq0 (by decide)
    have hm2a := hUnfocEP _ m2 (by framecalc using hm2)
    let Rem' : FmpzMpoly := ⟨F.nvars, Rem.terms ++ [p0]⟩
    have hRemEq : (⟨Rem.nvars, Rem.terms ++
        [⟨p0.coeff, (p0.exp.map (BitVec.ofNat 32)).map BitVec.toNat⟩]⟩ : FmpzMpoly) = Rem' := by
      dsimp only [Rem']; rw [hRemNv, hdecRP]
    rw [hRemEq] at hm2a
    have hAtRem2 := withDom_mono_pred (P' := FmpzMpolyAtCap stL remPtr Rem' alRem2)
      (fun _ hr => ⟨hcanRem', hr⟩)
      (by framecalc using hm2a : (WithDom (FmpzMpolyRawAtCap stL remPtr Rem' alRem2) dRem2 ⋆ _) m2)
    have hldLenP : loadVal m2 i64 (pPtr + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
      loadVal_cell64 (by framecalc using hAtRem2)
    have hpRestLen : pRest.length = P.terms.length - 1 := by rw [hPHead]; simp
    have hlenM1 : BitVec.ofNat 64 P.terms.length - 1 = BitVec.ofNat 64 pRest.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le
          (by rw [BitVec.le_def, hPLenNat]; change 1 ≤ P.terms.length; rw [hPHead]; simp),
        hPLenNat, show (1 : BitVec 64).toNat = 1 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hNewLenNat : (BitVec.ofNat 64 P.terms.length - 1).toNat = pRest.length := by
      rw [hlenM1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨BitVec.ofNat 64 P.terms.length, hldLenP, ?_⟩
    wp_unfold
    -- Shift loop `while (i < new_len)` (`i = 0 .. pRest.length`)
    fwhile_vars (μ := fun i => pRest.length - i.toNat)
      (inv := fun i mSh =>
        ∃ (cArr : List (BitVec 64)) (eArr : List (BitVec 32)),
          i.toNat ≤ pRest.length ∧ cArr.length = alP ∧ eArr.length = alP * P.nvars ∧
          cArr.take i.toNat = (hsP.drop 1).take i.toNat ∧
          cArr.drop (i.toNat + 1) = (hsP ++ cTailP).drop (i.toNat + 1) ∧
          eArr.take (i.toNat * P.nvars) = (mpolyEncodeExps pRest).take (i.toNat * P.nvars) ∧
          eArr.drop ((i.toNat + 1) * P.nvars) =
            (mpolyEncodeExps P.terms ++ eTailP).drop ((i.toNat + 1) * P.nvars) ∧
          (FlintArenaAt arenaPtr ar2 ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
           BiPool.At poolPtr stL ⋆ Spec.optCell64 scPtr wSc ⋆ WithDom (FmpzMpolySlot rPtr) dRem ⋆
           FmpzMpolyAt stL fPtr F ⋆ FmpzMpolyArrayAt stL gensPtr Gs ⋆
           cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
           cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (pPtr + 24#64) (BitVec.ofNat 64 alP) ⋆
           cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
           array64 cP cArr ⋆ array (t := i32) eP eArr ⋆
           WithDom (FmpzMpolyAtCap stL remPtr Rem' alRem2) dRem2 ⋆
           WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
           optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) mSh)
    · rintro ⟨cArr, eArr, hiLe, hcLen, heLen, hcPref, hcDrop, hePref, heDrop, hmSh⟩
      fbranch hiLt hiGeEnd
      · rw [hNewLenNat] at hiLt
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hldCPs : loadVal mSh i64 pPtr = some cP := loadVal_cell64 (by framecalc using hmSh)
        have hci1Eq : cArr[i.toNat + 1]'(by omega) = hsP[i.toNat + 1]'(by omega) := by
          have h1 := congrArg (·[0]?) hcDrop
          simp only [List.getElem?_drop, Nat.add_zero] at h1
          rw [List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by rw [List.length_append]; omega)] at h1
          injection h1 with h2
          rwa [List.getElem_append_left (by omega)] at h2
        have hldCi1 : loadVal mSh i64 (cP + (i + 1#64) * 8#64) =
            some (hsP[i.toNat + 1]'(by omega)) := by
          have h := array64_load_idx_mp (m := mSh) (a := cP) (xs := cArr) (i := i + 1#64)
            (by rw [hi1]; omega) (by framecalc using hmSh)
          simp only [hi1, hci1Eq] at h; exact h
        obtain ⟨hstC, hmSh1⟩ := array64_store_idx_mp (i := i)
          (v := hsP[i.toNat + 1]'(by omega)) (by omega)
          (by framecalc using hmSh : (array64 cP cArr ⋆ _) mSh)
        refine ⟨cP, hldCPs, cP, hldCPs, hsP[i.toNat + 1]'(by omega), hldCi1, hstC, ?_⟩
        let cArr' := cArr.set i.toNat (hsP[i.toNat + 1]'(by omega))
        have hcPref' : cArr'.take (i.toNat + 1) = (hsP.drop 1).take (i.toNat + 1) := by
          rw [List.take_succ_eq_append_getElem (by simp [cArr', hcLen]; omega),
            List.take_succ_eq_append_getElem (by simp [hlenP]; omega)]
          simp only [cArr', List.getElem_set_self, list_take_set_of_le (Nat.le_refl _),
            List.getElem_drop, hcPref, Nat.add_comm 1 i.toNat]
        have hcDrop' : cArr'.drop (i.toNat + 2) = (hsP ++ cTailP).drop (i.toNat + 2) := by
          have h1 : cArr'.drop (i.toNat + 2) = cArr.drop (i.toNat + 2) := by
            apply List.ext_getElem (by simp [cArr'])
            intro j _ _
            simp [cArr', List.getElem_set_ne (by omega : i.toNat ≠ i.toNat + 2 + j)]
          rw [h1]
          have h2 := congrArg (List.drop 1) hcDrop
          simp only [List.drop_drop] at h2; exact h2
        refine wp_join0 (fun mSh2 =>
            ∃ eArr' : List (BitVec 32), eArr'.length = alP * P.nvars ∧
              eArr'.take ((i.toNat + 1) * P.nvars) =
                (mpolyEncodeExps pRest).take ((i.toNat + 1) * P.nvars) ∧
              eArr'.drop ((i.toNat + 2) * P.nvars) =
                (mpolyEncodeExps P.terms ++ eTailP).drop ((i.toNat + 2) * P.nvars) ∧
              (FlintArenaAt arenaPtr ar2 ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
               BiPool.At poolPtr stL ⋆ Spec.optCell64 scPtr wSc ⋆
               WithDom (FmpzMpolySlot rPtr) dRem ⋆
               FmpzMpolyAt stL fPtr F ⋆ FmpzMpolyArrayAt stL gensPtr Gs ⋆
               cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
               cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
               cell64 (pPtr + 24#64) (BitVec.ofNat 64 alP) ⋆
               cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
               array64 cP cArr' ⋆ array (t := i32) eP eArr' ⋆
               WithDom (FmpzMpolyAtCap stL remPtr Rem' alRem2) dRem2 ⋆
               WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
               optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) mSh2)
          (fun _ mSh2 ⟨eArr', heLen', hePref', heDrop', hmSh2⟩ => by
            wp_unfold
            exact hBack (i + 1#64) mSh2 (by omega) ⟨cArr', eArr', by omega,
              by simp [cArr', hcLen], heLen',
              by rw [hi1]; exact hcPref', by rw [hi1]; exact hcDrop',
              by rw [hi1]; exact hePref', by rw [hi1]; exact heDrop', hmSh2⟩)
          (fun Jsh hJsh => ?_)
        fbranch hnvPos hnvZ
        · have hnvGt0 : 0 < P.nvars := by rw [hPNv, ← hFNvNat]; exact hnvPos
          have hldEPs : loadVal (storeMem mSh i64 (cP + i * 8#64)
              (hsP[i.toNat + 1]'(by omega))) i64 (pPtr + 8#64) = some eP :=
            loadVal_cell64 (by framecalc using hmSh1)
          have hsum1 : i.toNat * P.nvars + P.nvars = (i.toNat + 1) * P.nvars := by
            rw [Nat.add_mul, Nat.one_mul]
          have hsum2 : (i.toNat + 1) * P.nvars + P.nvars = (i.toNat + 2) * P.nvars := by
            rw [← Nat.succ_mul]
          have hb2 : (i.toNat + 2) * P.nvars ≤ alP * P.nvars :=
            Nat.mul_le_mul_right P.nvars (by omega)
          have hptr1 : eP + i * BitVec.ofNat 64 F.nvars * 4 =
              eP + BitVec.ofNat 64 (4 * (i.toNat * P.nvars)) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_mul, hFNvNat, ← hPNv,
              show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i.toNat * P.nvars < 2 ^ 64), Nat.mul_comm]
          have hptr2 : eP + (i + 1) * BitVec.ofNat 64 F.nvars * 4 =
              eP + BitVec.ofNat 64 (4 * ((i.toNat + 1) * P.nvars)) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_mul,
              show (i + 1).toNat = i.toNat + 1 from hi1, hFNvNat, ← hPNv,
              show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : (i.toNat + 1) * P.nvars < 2 ^ 64), Nat.mul_comm]
          have hFoc2 := array32_slice_focus2 (a := eP) (xs := eArr)
            (off1 := i.toNat * P.nvars) (off2 := (i.toNat + 1) * P.nvars) (len := P.nvars)
            (by omega) (by rw [heLen]; omega)
          have hmF := hmSh1; rw [hFoc2] at hmF
          refine ⟨eP, hldEPs, eP, hldEPs, ?_⟩
          refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val, lift2]
          rw [hptr1, hptr2]
          refine ⟨(eArr.drop (i.toNat * P.nvars)).take P.nvars,
            (eArr.drop ((i.toNat + 1) * P.nvars)).take P.nvars, _,
            by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hFNvNat, hPNv],
            by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hFNvNat, hPNv],
            by framecalc using hmF, ?_⟩
          intro mSh2 hmSh2
          obtain ⟨eArr', heLen', hePref', heDrop', hmArr'⟩ :=
            fmpzMpoly_shift_exp_repack (m := mSh2) (ePtr := eP) (eArr := eArr)
              (i := i.toNat + 1) (n := P.terms.length) (p0 := p0) (pRest := pRest) (eTail := eTailP)
              hnvGt0 (by omega) (by omega) (by omega) heLen (by rw [hPHead]; simp)
              (by rw [← hPHead]; exact hlenEP) (by simpa using hePref)
              (by rw [← hPHead]; exact heDrop) (by framecalc using hmSh2)
          rw [← hPHead] at heDrop'
          exact hJsh mSh2 ⟨eArr', heLen', hePref', heDrop', by framecalc using hmArr'⟩
        · have hnv0 : P.nvars = 0 := by
            have : (BitVec.ofNat 64 F.nvars).toNat = 0 := by
              have h : BitVec.ofNat 64 F.nvars = 0#64 :=
                BitVec.eq_of_toNat_eq (by simpa using hnvZ)
              rw [h]; rfl
            rw [hFNvNat] at this; omega
          have he0 : eArr = [] := List.eq_nil_of_length_eq_zero (by rw [heLen, hnv0, Nat.mul_zero])
          have hEnc0 : mpolyEncodeExps P.terms ++ eTailP = [] :=
            List.eq_nil_of_length_eq_zero (by
              rw [List.length_append, mpolyEncodeExps_length hlenEP, hetP, hnv0]; simp)
          dsimp only [Arg.val, lift2]
          exact hJsh _ ⟨eArr, heLen, by simp [hnv0, he0], by simp [hnv0, he0, hEnc0],
            by framecalc using hmSh1⟩
      · rw [hNewLenNat] at hiGeEnd
        have hiEq : i.toNat = pRest.length := by omega
        obtain ⟨hstLen, hmShEnd⟩ := store_cell64 (m := mSh) (BitVec.ofNat 64 pRest.length)
          (by framecalc using hmSh : (cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
            _) mSh)
        refine ⟨hstLen, ?_⟩
        dsimp only [Arg.val, lift2]; rw [hlenM1]
        have hcPrefFull : cArr.take pRest.length = hsP.drop 1 := by
          rw [← hiEq, hcPref, List.take_of_length_le (by simp [hlenP, hiEq, hpRestLen])]
        have hePrefFull : eArr.take (pRest.length * P.nvars) = mpolyEncodeExps pRest := by
          have hlR : (mpolyEncodeExps pRest).length = pRest.length * P.nvars :=
            mpolyEncodeExps_length (fun t ht =>
              hlenEP t (by rw [hPHead]; exact List.mem_cons_of_mem p0 ht))
          rw [← hiEq, hePref, List.take_of_length_le (by rw [hlR, hiEq]; exact Nat.le_refl _)]
        have hpackP' := fmpzMpoly_shift_tail_repack
          (m := storeMem mSh i64 (pPtr + 16#64) (BitVec.ofNat 64 pRest.length))
          hcanP hu32P hnvPLt hPHead hlenP halP hltP hdenP hcLen heLen hcPrefFull hePrefFull hDP
          (by framecalc using hmShEnd)
        rw [hPNv] at hpackP'
        have hmCtxEnd := mpolyCtxPtrs_pack (by framecalc using hpackP' :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
           FlintArenaAt arenaPtr ar2 ⋆ _)
            (storeMem mSh i64 (pPtr + 16#64) (BitVec.ofNat 64 pRest.length)))
        exact hJafter _ ⟨mpolyLeadMeasure ⟨F.nvars, pRest⟩, by rw [← hMeas]; exact hMeasDec,
          stL, ar2, d, ⟨F.nvars, pRest⟩, Rem', Qs, alP, alRem2, alProd, dP, dRem2, dProd, qexpWs,
          rfl, hstL, hExtStL, har2, hExt02, hdPos, hScDen, rfl, rfl, hQsLen, hqeLen, hcanQs,
          hRed', hInvEq', hOrderR', hLeadP', hLeadQs, by framecalc using hmCtxEnd⟩
    · wp_unfold
      exact hJ 0#64 m2 ⟨hsP ++ cTailP, mpolyEncodeExps P.terms ++ eTailP,
        Nat.zero_le _, by rw [List.length_append, halP],
        by rw [List.length_append, mpolyEncodeExps_length hlenEP, hetP, ← Nat.add_mul, ← hlenP,
          halP],
        by simp, by simp, by simp, by simp, by framecalc using hAtRem2⟩
  · subst h0; subst dRem2
    fbranch hEq0 hNe0
    · have hm2a := hUnfocEP _ m2 (by framecalc using hm2)
      have hAtRem := withDom_mono_pred (P' := FmpzMpolyAtCap stL remPtr Rem alRem)
        (fun _ hr => ⟨hcanRem, hr⟩)
        (by framecalc using hm2a : (WithDom (FmpzMpolyRawAtCap stL remPtr Rem alRem) dRemL ⋆ _) m2)
      have hpackP := fmpzMpolyAtCap_withDom_pack (m := m2) (p := pPtr) (cPtr := cP) (ePtr := eP)
        (hs := hsP) (cTail := cTailP) (eTail := eTailP) (D := dP)
        hcanP hu32P hnvPLt hlenP halP hltP hetP hdenP hDP (by framecalc using hAtRem)
      have hmCtx2 := mpolyCtxPtrs_pack (by framecalc using hpackP :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
         FlintArenaAt arenaPtr ar2 ⋆ _) m2)
      exact hRet0 stL ar2 (FmpzMpolyAtCap stL pPtr P alP) (FmpzMpolyAtCap stL remPtr Rem alRem)
        (FmpzMpolySlotCap prodPtr alProd) dP dRemL dProd qexpWs m2
        hstL hExtStL har2 hExt02 hqeLen (by framecalc using hmCtx2)
    · exact absurd rfl hNe0

/-! ## 6. Outer `while (p->length > 0)` Loop & Main `fmpz_mpoly_divrem_ideal_q_wp` -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem divremQ_outer_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    (hScale : Γ.Has "fmpz_mpoly_scalar_mul_fmpz" fmpzMpolyScalarMulSpec)
    {ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr ngens kVal pPtr remPtr prodPtr qexp
      wSc : BitVec 64}
    {st : PoolState} {ar arInit : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {alP alRem alProd : Nat}
    {dRem dP dRemL dProd Dpad : BitVec 64 → Prop} {qexpWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {mInit : Mem 64}
    (hst : st.Wf) (harInit : arInit.Wf) (hExtArInit : ar.Extends arInit)
    (hnv56 : F.nvars < 2 ^ 56) (hGsLen : Gs.length = ngens.toNat)
    (hcanF : mpolyIsCanonical F)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g)
    (hqeLen : qexpWs.length = F.nvars)
    (hRetQexp : ∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
      es'.length = F.nvars → (optExpArrayAt qexp F.nvars es' ⋆ MemDom Dpad ⋆ R') m' →
      ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m')
    (hmInit : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arInit ⋆ Spec.optCell64 scPtr wSc ⋆
      WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆
      WithDom (FmpzMpolyAtCap st pPtr F alP) dP ⋆
      WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRemL ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ R) mInit)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (d' : Int) (Rem' : FmpzMpoly)
      (dRem' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (∃ Qs' : List FmpzMpoly, mpolyDivremIdealQSpec d' Qs' Rem' F Gs ∧
        (∀ ltf, F.terms.head? = some ltf →
          ∀ p ∈ Qs'.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))) →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ optScaleOutAt st' scPtr d' ⋆
         WithDom (FmpzMpolyAt st' rPtr Rem') dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ Spec.optCell64 scPtr wSc ⋆
         WithDom (FmpzMpolySlot rPtr) dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (dqOuterLoopExpr ctxPtr scPtr rPtr fPtr gensPtr ngens (BitVec.ofNat 64 F.nvars)
      poolPtr arenaPtr kVal pPtr remPtr prodPtr qexp) mInit := by
  have hnv64 : F.nvars < 2 ^ 64 := by omega
  have hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]
  have hRet0 : ∀ (stF : PoolState) (arF : ArenaState) (Pp Prem Pprod : Mem 64 → Prop)
      (dPF dRemF dProdF : BitVec 64 → Prop) (qexpWsF : List (BitVec 32)) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → qexpWsF.length = F.nvars →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF arF ⋆ Spec.optCell64 scPtr wSc ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt stF fPtr F ⋆
       FmpzMpolyArrayAt stF gensPtr Gs ⋆
       WithDom Pp dPF ⋆ WithDom Prem dRemF ⋆ WithDom Pprod dProdF ⋆
       optExpArrayAt qexp F.nvars qexpWsF ⋆ MemDom Dpad ⋆ R) mF →
      Q (0#64, ()) mF := by
    intro stF arF Pp Prem Pprod dPF dRemF dProdF qexpWsF mF hstF hExtStF harF hExtArF hlenF hmF
    obtain ⟨arE, harE, hExtFE, hmRet⟩ := dq_retire_all4 (m := mF)
      (dP := dPF) (dRem := dRemF) (dProd := dProdF) harF hlenF hRetQexp
      (by framecalc using hmF :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF arF ⋆
         WithDom Pp dPF ⋆ WithDom Prem dRemF ⋆ WithDom Pprod dProdF ⋆
         optExpArrayAt qexp F.nvars qexpWsF ⋆ MemDom Dpad ⋆ _) mF)
    exact (hQ 0#64 stF arE 1 F dRem mF (Or.inl rfl) hstF hExtStF harE
      (ArenaState.Extends.trans hExtArF hExtFE)).2 rfl (by framecalc using hmRet)
  dsimp only [dqOuterLoopExpr, dqAfterVal, dqStore5, dqEThen, dqEElse,
    dqEGrp0Body, dqEGrp1Body, dqECall64, dqELoad64, dqEStore, dqELet0,
    fmpz_mpoly_divrem_ideal_q, fmpz_mpoly_divrem_ideal_q_body, Blocks.get]
  refine wp_loop_group
    (dqOuterInv ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp wSc
      st ar F Gs dRem Dpad R)
    (fun Jout meas ⟨kOut, scOut, ⟨⟩⟩ ml hBackOut hInvOut => ?_)
    (fun Jout hJout => ?_)
  · wp_unfold
    rcases hInvOut with ⟨stL, arL, d, P, Rem, Qs, alPL, alRemL, alProdL, dPL, dRemL, dProdL,
      qexpWsL, hMeas, hstL, hExtStL, harL, hExtArL, hdPos, hScDen, hPNv, hRemNv, hQsLen, hqeLenL,
      hcanQs, hRed, hInvEq, hOrderR, hLeadP, hLeadQs, hml⟩
    have hcanP : mpolyIsCanonical P := by
      rcases sep_iff.mp (by framecalc using hml :
        (WithDom (FmpzMpolyAtCap stL pPtr P alPL) dPL ⋆ _) ml)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have hcanRem : mpolyIsCanonical Rem := by
      rcases sep_iff.mp (by framecalc using hml :
        (WithDom (FmpzMpolyAtCap stL remPtr Rem alRemL) dRemL ⋆ _) ml)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨_, eP, _, _, eTailP, _, hu32P, _, hlenP, halP, hltP, _, _, _, _, hflP⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
        (by framecalc using hml : (WithDom (FmpzMpolyAtCap stL pPtr P alPL) dPL ⋆ _) ml))
    have hPLenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hldLenP : loadVal ml i64 (pPtr + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
      loadVal_cell64 (by framecalc using hflP)
    refine ⟨BitVec.ofNat 64 P.terms.length, hldLenP, ?_⟩
    fbranch hpPos hpZero
    · -- `p->length > 0`: inner `while (k < ngens)` loop
      have hPne : P.terms ≠ [] := fun h => by rw [hPLenNat, h] at hpPos; simp at hpPos
      rcases hPHead : P.terms with _ | ⟨p0, pRest⟩
      · exact absurd hPHead hPne
      let InnerInv := fun (rem_ : Nat) (xs : Tup Val [i64, i64, i64]) (mIn : Mem 64) =>
        let kIn := xs.1
        let scIn := xs.2.1
        let divIn := xs.2.2.1
        Gs.length - kIn.toNat = rem_ ∧
        ((divIn = 0#64 ∧ scIn = scOut ∧ mIn = ml ∧
          ∃ hkLe : kIn.toNat ≤ Gs.length,
            ∀ j (hj : j < kIn.toNat),
              match (Gs[j]'(Nat.lt_of_lt_of_le hj hkLe)).terms with
              | g0 :: _ => mpolyExpDivides p0.exp g0.exp = false
              | [] => True) ∨
         (divIn = 1#64 ∧ kIn = ngens ∧
          ∃ meas' : Nat, meas' < meas ∧
            dqOuterInv ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp
              wSc st ar F Gs dRem Dpad R meas' (kIn, scIn, ()) mIn))
      refine wp_loop_group InnerInv
        (fun Jin rem_ ⟨kIn, scIn, divIn, ⟨⟩⟩ mIn hBackIn hInvIn => ?_)
        (fun Jin hJin => ?_)
      · wp_unfold
        dsimp only [InnerInv] at hInvIn
        rcases hInvIn with ⟨hremEq, hCase⟩
        fbranch hkLt hkGe
        · -- `kIn < ngens`: must be `divIn = 0#64`
          have hkLtN : kIn.toNat < Gs.length := by omega
          rcases hCase with ⟨hdivZ, hscEq, hmEq, hkLe, hallPrev⟩ | ⟨_, rfl, _⟩
          · subst hdivZ; subst scIn; subst mIn
            -- Join `Jstep` (L483) and `Jelse` (L501)
            fjoin_vars (inv := fun k' sc' div' m' =>
              ∃ rem' : Nat, rem' < rem_ ∧ InnerInv rem' (k', sc', div', ()) m')
            · rintro ⟨rem', hlt', hInv'⟩
              wp_unfold; exact hBackIn rem' _ _ hlt' hInv'
            · have hStepHit : ∀ (sc' : BitVec 64) (m' : Mem 64),
                  (∃ meas' : Nat, meas' < meas ∧
                    dqOuterInv ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr
                      qexp wSc st ar F Gs dRem Dpad R meas' (ngens, sc', ()) m') →
                  J (ngens, sc', 1#64, ()) m' :=
                fun sc' m' h => hJ ngens sc' 1#64 m'
                  ⟨0, by omega, by simp [hGsLen], Or.inr ⟨rfl, rfl, h⟩⟩
              refine wp_join0 (fun mE =>
                  mE = ml ∧
                  match (Gs[kIn.toNat]'hkLtN).terms with
                  | g0 :: _ => mpolyExpDivides p0.exp g0.exp = false
                  | [] => True)
                (fun _ mE ⟨hmEq, hNotDivK⟩ => by
                  subst mE; wp_unfold
                  have hk1 : (kIn + 1#64).toNat = kIn.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  exact hJ (kIn + 1#64) scOut 0#64 ml
                    ⟨Gs.length - (kIn.toNat + 1), by omega, by rw [hk1],
                     Or.inl ⟨rfl, rfl, rfl, by rw [hk1]; omega, fun j hj => by
                       rw [hk1] at hj
                       by_cases hjeq : j = kIn.toNat
                       · subst hjeq; exact hNotDivK
                       · exact hallPrev j (by omega)⟩⟩)
                (fun Jelse hJelse => ?_)
              have hGkOk := hcanGs (Gs[kIn.toNat]'hkLtN) (List.getElem_mem hkLtN)
              obtain ⟨_, hAtG, _⟩ := fmpzMpolyArrayAt_focus_k_sep hkLtN
                (by framecalc using hflP : (FmpzMpolyArrayAt stL gensPtr Gs ⋆ _) ml)
              obtain ⟨alG, dG, hCapG⟩ := fmpzMpolyAt_to_cap_withDom (by rw [hGkOk.1]; exact hnv64)
                (by framecalc using hAtG :
                  (FmpzMpolyAt stL (gensPtr + kIn * 40#64) (Gs[kIn.toNat]'hkLtN) ⋆ _) ml)
              obtain ⟨_, eG, _, _, eTailG, _, hu32G, _, hlenG, halG, hltG, _, _, _, _, hflG⟩ :=
                fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapG)
              have hGLenNat : (BitVec.ofNat 64 (Gs[kIn.toNat]'hkLtN).terms.length).toNat =
                  (Gs[kIn.toNat]'hkLtN).terms.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hldLenG : loadVal ml i64 (gensPtr + kIn * 40#64 + 16#64) =
                  some (BitVec.ofNat 64 (Gs[kIn.toNat]'hkLtN).terms.length) :=
                loadVal_cell64 (by framecalc using hflG)
              refine ⟨BitVec.ofNat 64 (Gs[kIn.toNat]'hkLtN).terms.length, hldLenG, ?_⟩
              fbranch hgPos hgZero
              · rcases hGHead : (Gs[kIn.toNat]'hkLtN).terms with _ | ⟨g0, gRest⟩
                · rw [hGLenNat, hGHead] at hgPos; simp at hgPos
                have hldEP : loadVal ml i64 (pPtr + 8#64) = some eP :=
                  loadVal_cell64 (by framecalc using hflP)
                have hldEG : loadVal ml i64 (gensPtr + kIn * 40#64 + 8#64) = some eG :=
                  loadVal_cell64 (by framecalc using hflG)
                obtain ⟨_, hspP, hlenRP, hdecRP⟩ :=
                  array32_lead_row_focus (ePtr := eP) (eTail := eTailP) hcanP hu32P hPHead
                obtain ⟨_, hspG, hlenRG, hdecRG⟩ :=
                  array32_lead_row_focus (ePtr := eG) (eTail := eTailG) hGkOk.2 hu32G hGHead
                have hmDiv := hflG; rw [hspP, hspG] at hmDiv
                refine ⟨eP, hldEP, eG, hldEG, ?_⟩
                refine wp_call_spec hExpDiv ?_; dsimp only [vals, Arg.val]
                refine ⟨p0.exp.map (BitVec.ofNat 32), g0.exp.map (BitVec.ofNat 32), _,
                  by rw [hlenRP, hPNv, hFNvNat], by rw [hlenRG, hGkOk.1, hFNvNat],
                  by framecalc using hmDiv, ?_⟩
                rw [hdecRP, hdecRG]
                cases hdv : mpolyExpDivides p0.exp g0.exp
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  wp_unfold; fbranch hdvNz hdvZ
                  · exact absurd rfl hdvNz
                  · exact hJelse ml ⟨rfl, by rw [hGHead]; exact hdv⟩
                · simp only [↓reduceIte]
                  wp_unfold; fbranch hdvNz hdvZ
                  · exact divremQ_hit_body_wp hIsNeg hCmp hNeg hMul hExpSub hMulTerm hSub hScale
                      hnv56 hMeas hstL hExtStL harL hExtArL hdPos hScDen hPNv hRemNv hQsLen hcanF
                      hcanP hcanRem hu32P hcanQs hcanGs hPHead hkLtN hGHead hdv hqeLenL hRed hInvEq
                      hOrderR hLeadP hLeadQs hml hStepHit hRet0
                  · exact absurd hdvZ (by decide)
              · have hgNil : (Gs[kIn.toNat]'hkLtN).terms = [] := by
                  rw [hGLenNat] at hgZero
                  exact List.eq_nil_of_length_eq_zero (by
                    have : (Gs[kIn.toNat]'hkLtN).terms.length ≤ 0 := by simpa using hgZero
                    omega)
                exact hJelse ml ⟨rfl, by rw [hgNil]; trivial⟩
          · exact absurd hkLt (by omega)
        · -- `kIn >= ngens`: join `JafterDiv` (L1398)
          refine wp_join0 (fun mNext =>
              ∃ meas' : Nat, meas' < meas ∧
                dqOuterInv ctxPtr poolPtr arenaPtr scPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp
                  wSc st ar F Gs dRem Dpad R meas' (kIn, scIn, ()) mNext)
            (fun _ mNext ⟨meas', hlt', hInv'⟩ => by
              wp_unfold; exact hBackOut meas' (kIn, scIn, ()) mNext hlt' hInv')
            (fun JafterDiv hJafterDiv => ?_)
          fbranch hDiv0 hDivNz
          · rcases hCase with ⟨_, rfl, rfl, hkLe, hallPrev⟩ | ⟨h1, _⟩
            · have hkEq : kIn = BitVec.ofNat 64 Gs.length := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              have hIndivP0 : ∀ g ∈ Gs, match g.terms with
                  | lt :: _ => mpolyExpDivides p0.exp lt.exp = false | [] => True := by
                intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
                exact hallPrev j (by omega)
              exact divremQ_miss_body_wp hPush hExpCopy hnv64 hMeas hstL hExtStL harL hExtArL
                hdPos hScDen hPNv hRemNv hQsLen hcanF hcanP hcanRem hcanQs hcanGs hPHead hqeLenL
                hIndivP0 hRed hInvEq hOrderR hLeadP hLeadQs hml
                (fun m' h => by rw [← hkEq] at h; exact hJafterDiv m' h) hRet0
            · exact absurd (h1.symm.trans hDiv0) (by decide)
          · rcases hCase with ⟨h0, _⟩ | ⟨_, _, hNext⟩
            · exact absurd h0 hDivNz
            · exact hJafterDiv mIn hNext
      · wp_unfold
        exact hJin Gs.length (0#64, scOut, 0#64, ()) ml
          ⟨by simp, Or.inl ⟨rfl, rfl, rfl, Nat.zero_le _, fun _ hj => by simp at hj⟩⟩
    · -- `p->length == 0`: exit loop
      have hPterms : P.terms = [] := List.eq_nil_of_length_eq_zero (by
        rw [hPLenNat] at hpZero
        have : P.terms.length ≤ 0 := by simpa using hpZero
        omega)
      exact divremQ_exit_wp hSet hstL hExtStL harL hExtArL hdPos hScDen hPNv hRemNv hPterms
        hQsLen hqeLenL hcanQs hcanGs hRed hInvEq hLeadQs hRetQexp hml hQ
  · wp_unfold
    exact hJout (mpolyLeadMeasure F) (kVal, 3#64, ()) mInit
      ⟨st, arInit, 1, F, mpolyZero F.nvars, List.replicate Gs.length (mpolyZero F.nvars),
       alP, alRem, alProd, dP, dRemL, dProd, qexpWs, rfl, hst, PoolState.Extends.refl st,
       harInit, hExtArInit, by decide, dq_biOne_denotes st, rfl, rfl, by simp, hqeLen,
       fun q hq => by
         have h := List.eq_of_mem_replicate hq; subst h
         exact ⟨rfl, mpolyZero_isCanonical F.nvars⟩,
       (fun _ ht => by cases ht),
       by rw [divremQ_gbScale_one hcanF, mpolyZero_add hcanF]
          exact mpolyIdealSum_zeros F.nvars Gs F hcanF rfl
            (fun g hg => let h := hcanGs g hg; ⟨fun t ht => (h.2.1 t ht).2, h.1⟩),
       (fun _ ht => by cases ht),
       fun ltf hF => by
         cases ht : F.terms with
         | nil => rw [ht] at hF; cases hF
         | cons _ _ => rw [ht] at hF; cases hF; simp [mpolyLeadLe, ht, mpolyExpCmp_refl],
       fun _ _ p hp => by
         have h1 := List.eq_of_mem_replicate (List.of_mem_zip hp).1
         have h2 := hcanGs p.2 (List.of_mem_zip hp).2
         rw [h1, ← h2.1, mpolyZero_mul (fun t ht => (h2.2.1 t ht).2)]; trivial,
       hmInit⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
/-- **WP Soundness of `fmpz_mpoly_divrem_ideal_q` (`<= std3`):**
`fmpz_mpoly_divrem_ideal_q(ctx, scale_out, r, f, gens, ngens)` computes a positive integer scale
`d > 0` and reduced remainder `Rem` certifying `∃ Qs, mpolyDivremIdealQSpec d Qs Rem F Gs`. -/
theorem fmpz_mpoly_divrem_ideal_q_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    (hScale : Γ.Has "fmpz_mpoly_scalar_mul_fmpz" fmpzMpolyScalarMulSpec) :
    ∀ xs m Q X, fmpzMpolyDivremIdealQSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_divrem_ideal_q.body xs m Q X := by
  rintro ⟨ctxPtr, scPtr, rPtr, fPtr, gensPtr, ngens, ⟨⟩⟩ m Q X
    ⟨st, ar, F, Gs, wSc, dRem, R, hst, har, hnv56, hGsLen, hGsNv, hm, hQ⟩
  have hnv64 : F.nvars < 2 ^ 64 := by omega
  have hGsAllCan : ∀ g ∈ Gs, mpolyIsCanonical g :=
    fmpzMpolyArrayAt_all_canonical
      (by framecalc using hm : (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m)
  have hGsCanon : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g :=
    fun g hg => ⟨hGsNv g hg, hGsAllCan g hg⟩
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := mpolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  obtain ⟨alF, dF, hmCapF⟩ := fmpzMpolyAt_to_cap_withDom hnv64
    (by framecalc using hmCtx : (FmpzMpolyAt st fPtr F ⋆ _) m)
  have hcanF : mpolyIsCanonical F := by
    rcases sep_iff.mp hmCapF with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨_, _, _, _, _, _, _, _, hlenF, halF, hltF, _, _, _, _, hflF⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hmCapF)
  have hFLenNat : (BitVec.ofNat 64 F.terms.length).toNat = F.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldFNv : loadVal m i64 (fPtr + 32#64) = some (BitVec.ofNat 64 F.nvars) :=
    loadVal_cell64 (by framecalc using hflF)
  have hldFLen : loadVal m i64 (fPtr + 16#64) = some (BitVec.ofNat 64 F.terms.length) :=
    loadVal_cell64 (by framecalc using hflF)
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hmCtx :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have hldPool : loadVal m i64 ctxPtr = some poolPtr := loadVal_cell64 (by framecalc using hmUnp)
  have hldArena : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hmUnp)
  dsimp only [Func.wp, fmpz_mpoly_divrem_ideal_q, fmpz_mpoly_divrem_ideal_q_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 F.nvars, hldFNv, poolPtr, hldPool, arenaPtr, hldArena, ?_⟩
  -- Validation loop `while (k < ngens) { if (gens[k].nvars != nv) return 0; k++; }`
  fwhile_vars (μ := fun k => Gs.length - k.toNat) (inv := fun k mv => mv = m ∧ k.toNat ≤ Gs.length)
  · rintro ⟨hmv, hkLe⟩; subst mv
    fbranch hkLt hkGe
    · have hkLtN : k.toNat < Gs.length := by omega
      obtain ⟨_, hAtG, _⟩ := fmpzMpolyArrayAt_focus_k_sep hkLtN
        (by framecalc using hmCtx : (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m)
      obtain ⟨alG, dG, hCapG⟩ := fmpzMpolyAt_to_cap_withDom
        (by rw [hGsNv _ (List.getElem_mem hkLtN)]; exact hnv64)
        (by framecalc using hAtG :
          (FmpzMpolyAt st (gensPtr + k * 40#64) (Gs[k.toNat]'hkLtN) ⋆ _) m)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflG⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapG)
      have hldGNv : loadVal m i64 (gensPtr + k * 40#64 + 32#64) =
          some (BitVec.ofNat 64 F.nvars) := by
        rw [← hGsNv _ (List.getElem_mem hkLtN)]; exact loadVal_cell64 (by framecalc using hflG)
      refine ⟨BitVec.ofNat 64 F.nvars, hldGNv, ?_⟩
      fbranch hNvNe hNvEq
      · exact absurd rfl hNvNe
      · have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact hBack (k + 1#64) m (by omega) ⟨rfl, by omega⟩
    · -- After validation loop: `if (f->length == 0ULL)`
      refine ⟨BitVec.ofNat 64 F.terms.length, hldFLen, ?_⟩
      fbranch hfZero hfPos
      · have hFterms : F.terms = [] := List.eq_nil_of_length_eq_zero (by
          have h1 := congrArg BitVec.toNat hfZero; rw [hFLenNat] at h1; exact h1)
        exact divremQ_zero_f_wp har hnv64 hcanF hFterms hGsCanon (by framecalc using hmCtx)
          (fun ar' dR' m' har' hExt' hSpec hm' =>
            (hQ 1#64 st ar' 1 (mpolyZero F.nvars) dR' m' (Or.inr rfl) hst
              (PoolState.Extends.refl st) har' hExt').1 rfl hSpec hm')
      · -- Allocate `p`, `rem`, `prod` (40B each) and `qexp` (nv > 0 ? nv * 4 : 0)
        have hal40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
            else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine dq_alloc_optRegion har (by framecalc using hmUnp)
          fun pPtr ar1 m1 har1 hExt1 hm1 => ?_
        rw [hal40] at hm1
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine dq_alloc_optRegion har1 (by framecalc using hm1)
          fun remPtr ar2 m2 har2 hExt2 hm2 => ?_
        rw [hal40] at hm2
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine dq_alloc_optRegion har2 (by framecalc using hm2)
          fun prodPtr ar3 m3 har3 hExt3 hm3 => ?_
        rw [hal40] at hm3
        have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
        let qSz : Nat := (4 * F.nvars + 7) / 8 * 8
        have hqSzLe : qSz ≤ 2 ^ 64 := by dsimp [qSz]; omega
        -- Join for `qexp = (nv > 0) ? alloc(nv * 4) : 0`
        fjoin_vars (inv := fun qexp m4 =>
          ∃ ar4 : ArenaState, ar4.Wf ∧ ar.Extends ar4 ∧
            (F.nvars = 0 → qexp = 0#64) ∧
            (FlintArenaAt arenaPtr ar4 ⋆ dqOptRegion pPtr 40 ⋆ dqOptRegion remPtr 40 ⋆
             dqOptRegion prodPtr 40 ⋆ dqOptRegion qexp qSz ⋆
             cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
             Spec.optCell64 scPtr wSc ⋆ WithDom (FmpzMpolySlot rPtr) dRem ⋆
             FmpzMpolyAt st fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m4)
        · rintro ⟨ar4, har4, hExt04, hq0, hm4⟩
          have hRetOpt : Q (0#64, ()) m4 := by
            obtain ⟨arA, harA, hExt4A, hmA⟩ := dq_retire_optRegion (by decide) har4
              (by framecalc using hm4 : (FlintArenaAt arenaPtr ar4 ⋆ dqOptRegion pPtr 40 ⋆ _) m4)
            obtain ⟨arB, harB, hExtAB, hmB⟩ := dq_retire_optRegion (by decide) harA
              (by framecalc using hmA : (FlintArenaAt arenaPtr arA ⋆ dqOptRegion remPtr 40 ⋆ _) m4)
            obtain ⟨arC, harC, hExtBC, hmC⟩ := dq_retire_optRegion (by decide) harB
              (by framecalc using hmB : (FlintArenaAt arenaPtr arB ⋆ dqOptRegion prodPtr 40 ⋆ _) m4)
            obtain ⟨arD, harD, hExtCD, hmD⟩ := dq_retire_optRegion hqSzLe harC
              (by framecalc using hmC : (FlintArenaAt arenaPtr arC ⋆ dqOptRegion qexp qSz ⋆ _) m4)
            have hmCtxD := flintPolyCtx_pack_mem (ctx := ctxPtr) (pool := poolPtr)
              (arena := arenaPtr) (m := m4) (by framecalc using hmD)
            exact (hQ 0#64 st arD 1 F dRem m4 (Or.inl rfl) hst (PoolState.Extends.refl st) harD
              (ArenaState.Extends.trans hExt04
                (ArenaState.Extends.trans hExt4A
                  (ArenaState.Extends.trans hExtAB
                    (ArenaState.Extends.trans hExtBC hExtCD))))).2 rfl (by framecalc using hmCtxD)
          fbranch hp0 hpNz
          · exact hRetOpt
          fbranch hr0 hrNz
          · exact hRetOpt
          fbranch hpr0 hprNz
          · exact hRetOpt
          refine wp_join0 (fun m5 => m5 = m4 ∧ (F.nvars > 0 → qexp ≠ 0#64))
            (fun _ m5 ⟨hm5Eq, hqNe⟩ => ?_) (fun Jnc hJnc => ?_)
          · subst m5; wp_unfold
            rw [dqOptRegion_ne hpNz, dqOptRegion_ne hrNz, dqOptRegion_ne hprNz] at hm4
            obtain ⟨qexpWs, Dpad, hqeLen, hmQexp, hRetQexp⟩ :
                ∃ (es : List (BitVec 32)) (Dpad : BitVec 64 → Prop), es.length = F.nvars ∧
                  (optExpArrayAt qexp F.nvars es ⋆ MemDom Dpad ⋆
                   FlintArenaAt arenaPtr ar4 ⋆ region pPtr 40 ⋆ region remPtr 40 ⋆
                   region prodPtr 40 ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                   BiPool.At poolPtr st ⋆ Spec.optCell64 scPtr wSc ⋆
                   WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st fPtr F ⋆
                   FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m4 ∧
                  (∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
                    es'.length = F.nvars → (optExpArrayAt qexp F.nvars es' ⋆ MemDom Dpad ⋆ R') m' →
                    ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m') := by
              by_cases hnv0 : F.nvars = 0
              · have hqeZ := hq0 hnv0; subst hqeZ
                rw [dqOptRegion_zero] at hm4
                refine ⟨[], fun _ => False, by simp [hnv0], ?_, fun _ R' m' _ hm' =>
                  ⟨fun _ => False, by
                    simp only [optExpArrayAt, hnv0, ↓reduceIte, emp_sep] at hm'; exact hm'⟩⟩
                simp only [optExpArrayAt, hnv0, ↓reduceIte, memDom_empty, emp_sep]
                framecalc using hm4
              · have hnvPos : 0 < F.nvars := Nat.pos_of_ne_zero hnv0
                have hqNz := hqNe hnvPos
                rw [dqOptRegion_ne hqNz] at hm4
                obtain ⟨es, Dpad, hlen, hmArr, hRet⟩ := region_to_optExpArrayAt hnvPos hnv56
                  (by framecalc using hm4 : (region qexp qSz ⋆ _) m4)
                exact ⟨es, Dpad, hlen, by framecalc using hmArr, hRet⟩
            obtain ⟨⟨hs0, hs1, hs2, hs3, hs4⟩, ⟨hs5, hs6, hs7, hs8, hs9⟩,
              ⟨hs10, hs11, hs12, hs13, hs14⟩, hmHdrs⟩ :=
              dq_init_three_hdrs (st := st) (p1 := pPtr) (p2 := remPtr) (p3 := prodPtr)
                (nv := F.nvars) hnv64 (by framecalc using hmQexp :
                  (region pPtr 40 ⋆ region remPtr 40 ⋆ region prodPtr 40 ⋆ _) m4)
            refine ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13,
              hs14, ?_⟩
            change wp _ _ _ _ (dqS5 (dqS5 (dqS5 m4 pPtr F.nvars) remPtr F.nvars) prodPtr F.nvars)
            generalize hmInitEq : dqS5 (dqS5 (dqS5 m4 pPtr F.nvars) remPtr F.nvars) prodPtr
              F.nvars = mH at hmHdrs ⊢
            obtain ⟨alF', dF', hmFH⟩ := fmpzMpolyAt_to_cap_withDom hnv64
              (by framecalc using hmHdrs : (FmpzMpolyAt st fPtr F ⋆ _) mH)
            have hNePF : pPtr ≠ fPtr :=
              fmpzMpolySlotCapNv_atCap_ne (m := mH) (by framecalc using hmFH)
            have hmSetPre := fmpzMpolyUnaryCapPre_disj_pub hNePF (by framecalc using hmFH :
              (WithDom (FmpzMpolySlotCapNv pPtr F.nvars 0) (inRange pPtr 40) ⋆
               WithDom (FmpzMpolyAtCap st fPtr F alF') dF' ⋆ _) mH)
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            refine ⟨st, ar4, F, F.nvars, 0, alF', inRange pPtr 40, dF', _, hst, har4,
              by framecalc using hmSetPre, ?_⟩
            dsimp only; intro rcS arS alPS dPS mS _ harS hExt4S _ _
            have hExt0S := ArenaState.Extends.trans hExt04 hExt4S
            refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
            · subst h1S
              fbranch hSEq0 hSNe0
              · exact absurd hSEq0 (by decide)
              have hmPost := fmpzMpolyUnaryCapPost_disj_pub hNePF
                (by framecalc using hmS :
                  (FmpzMpolyUnaryCapPost st pPtr fPtr F F alPS alF' dPS dF' ⋆ _) mS)
              have hmFAt := fmpzMpolyAtCap_to_at_sep (withDom_elim
                (by framecalc using hmPost : (WithDom (FmpzMpolyAtCap st fPtr F alF') dF' ⋆ _) mS))
              have hmCtxS := mpolyCtxPtrs_pack (by framecalc using hmFAt :
                (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                 FlintArenaAt arenaPtr arS ⋆ _) mS)
              exact divremQ_outer_loop_wp (X := X) (kVal := k) (mInit := mS) hIsNeg hCmp hNeg hMul
                hExpCopy hExpDiv hExpSub hPush hSet hMulTerm hSub hScale hst harS hExt0S hnv56
                hGsLen hcanF hGsCanon hqeLen hRetQexp (by framecalc using hmCtxS) hQ
            · subst h0S
              fbranch hSEq0 hSNe0
              · have hmFail := fmpzMpolyUnaryCapFail_disj_pub hNePF
                  (by framecalc using hmS :
                    (FmpzMpolyUnaryCapFail st pPtr fPtr F alPS alF' dPS dF' ⋆ _) mS)
                have hmFAt := fmpzMpolyAtCap_to_at_sep (withDom_elim
                  (by framecalc using hmFail :
                    (WithDom (FmpzMpolyAtCap st fPtr F alF') dF' ⋆ _) mS))
                have hmCtxS := mpolyCtxPtrs_pack (by framecalc using hmFAt :
                  (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                   FlintArenaAt arenaPtr arS ⋆ _) mS)
                obtain ⟨arE, harE, hExtSE, hmRet⟩ := dq_retire_all4 (m := mS)
                  (dP := dPS) (dRem := inRange remPtr 40) (dProd := inRange prodPtr 40)
                  harS hqeLen hRetQexp (by framecalc using hmCtxS :
                    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arS ⋆
                     WithDom (FmpzMpolySlotCap pPtr alPS) dPS ⋆
                     WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) 0) (inRange remPtr 40) ⋆
                     WithDom (FmpzMpolySlotCap prodPtr 0) (inRange prodPtr 40) ⋆
                     optExpArrayAt qexp F.nvars qexpWs ⋆ MemDom Dpad ⋆ _) mS)
                exact (hQ 0#64 st arE 1 F dRem mS (Or.inl rfl) hst (PoolState.Extends.refl st)
                  harE (ArenaState.Extends.trans hExt0S hExtSE)).2 rfl (by framecalc using hmRet)
              · exact absurd rfl hSNe0
          · fbranch hnvPos hnvZ
            · fbranch hqZ hqNz
              · exact hRetOpt
              · exact hJnc m4 ⟨rfl, fun _ => hqNz⟩
            · have hnv0 : F.nvars = 0 := by
                have h : (BitVec.ofNat 64 F.nvars).toNat ≤ 0 := by simpa using hnvZ
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at h; omega
              exact hJnc m4 ⟨rfl, fun h => by omega⟩
        · -- Entry of `qexp` ternary
          fbranch hnvPos hnvZ
          · have hnvGt0 : 0 < F.nvars := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hnvPos; exact hnvPos
            have h4nv : (BitVec.ofNat 64 F.nvars * 4).toNat = 4 * F.nvars := by
              simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hSzEq : ((if BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2)
                (fun x1 x2 => x1 && x2) i64 (BitVec.ofNat 64 F.nvars) 4) = 0 then 8
                else BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2)
                (fun x1 x2 => x1 && x2) i64 (BitVec.ofNat 64 F.nvars) 4)) + 7) / 8 * 8 = qSz := by
              dsimp only [lift2, qSz]; simp only [h4nv, show 4 * F.nvars ≠ 0 by omega, ↓reduceIte]
            refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
            refine dq_alloc_optRegion har3 (by framecalc using hm3)
              fun qexp ar4 m4 har4 hExt34 hm4 => ?_
            rw [hSzEq] at hm4
            exact hJ qexp m4 ⟨ar4, har4, ArenaState.Extends.trans hExt03 hExt34,
              fun h => by omega, by framecalc using hm4⟩
          · have hnv0 : F.nvars = 0 := by
              have h : (BitVec.ofNat 64 F.nvars).toNat ≤ 0 := by simpa using hnvZ
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at h; omega
            refine hJ 0#64 m3 ⟨ar3, har3, hExt03, fun _ => rfl, ?_⟩
            rw [dqOptRegion_zero]; framecalc using hm3
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩

#assert_std3 fmpz_mpoly_divrem_ideal_q_wp

end

end LeanQbe.T.Examples.Flint.Proofs
