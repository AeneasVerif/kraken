/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `NumOpt.Proofs.Checker.GroupConjHi`: FrameCalc WP Proof for `bwen_group_conj_hi` (`<= std3`)

Verifies `bwen_group_conj_hi` against `bwenGroupConjHiSpec` across all 5 Tier-1/Tier-2 cases:
1. `BWEN` or `gw = 0`: sums `bwen_coord_conj_hi_p` via `UnifiedProb.blockConj_bwen`.
2. Pure (or `beta = NULL`) `ELITIST`: `m_hi^2 / (2 * gw)` via `elitist_pure_blockConj`.
3. General `ELITIST`: infimal convolution via `UnifiedProb.blockConj_elitist`.
4. Pure (or `beta = NULL`) `GROUP_SGL`: `sqrt(∑ s_j^2) ≤ gw` via
   `UnifiedProb.blockConj_groupSgl_pure`.
5. General `GROUP_SGL`: beta-direction & zero-beta infimal convolution via
   `UnifiedProb.blockConj_groupSgl_infconv`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Mathematical & Group-Accessor Helpers -/

private theorem valid_ng_zero {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (h0 : ps.nGroups = 0#64) : P.ng = 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  rw [h0] at hPng; exact hPng.symm

private theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hneN : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
  omega

private theorem valid_grp_g0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → P.g0 ⟨g.toNat, hg⟩ = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  constructor
  · intro h0
    have hP0 := valid_ng_zero hVal h0
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg; simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g0
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by simp [hg0])
    rw [hfin]; exact P.hgPtr0
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc⟩

private theorem valid_grp_g1 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → P.g1 ⟨g.toNat, hg⟩ = ps.p.toNat) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp : ps.p.toNat = P.p := hVal.2.1
  constructor
  · intro h0
    have hP0 := valid_ng_zero hVal h0
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg; simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g1
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg; simp [hP0, hg0]
    rw [hfin, P.hgPtrLast, hPp]
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).succ⟩

private theorem valid_grp_kind_w {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 →
      P.gKind ⟨g.toNat, hg⟩ = .bwen ∧ P.gWeight ⟨g.toNat, hg⟩ = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
      decodeBlockKind (pb.gKindWs.getD g.toNat 0#32).toNat = some (P.gKind ⟨g.toNat, hg⟩) ∧
      f64IsFinite (pb.gWws.getD g.toNat 0#64) = true ∧
      f64ValRat (pb.gWws.getD g.toNat 0#64) = P.gWeight ⟨g.toNat, hg⟩) := by
  constructor
  · intro h0
    exact (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (valid_ng_zero hVal h0)).2.2
      ⟨g.toNat, hg⟩
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hLens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    have hgk := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2 ⟨g.toNat, hg⟩
    exact ⟨by omega, by omega, hgk.1, hgk.2.1, hgk.2.2⟩

private theorem blockConjBound_mono {P : UnifiedProb} {g : Fin P.effNg} {v : RVec P.p}
    {C1 C2 : Rat} (h : P.BlockConjBound g v C1) (hle : C1 ≤ C2) :
    P.BlockConjBound g v C2 := by
  intro β s_g hβ hs0 hsbd
  have hb := h β s_g hβ hs0 hsbd
  grind

private theorem rangeSum_update {p g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < p)
    (f : Fin p → Rat) (val : Rat) :
    rangeSum g0 (j + 1) (fun k : Fin p => if k.val = j then val else f k) =
      rangeSum g0 j f + val := by
  rw [rangeSum_step hg0 hj]
  have hhead : rangeSum g0 j (fun k : Fin p => if k.val = j then val else f k) =
      rangeSum g0 j f :=
    rangeSum_congr fun k _ hk2 => by simp [show k.val ≠ j by omega]
  rw [hhead]; simp

private theorem elitist_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) {mHi twoGwLo res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g)
    (hmNN : 0 ≤ mHi)
    (hmBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v j - P.lamPos j ≤ mHi ∧ -v j - P.lamNeg j ≤ mHi)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hres : ratSq mHi / twoGwLo ≤ res) :
    P.BlockConjBound g v res := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hbase := P.blockConj_elitist g v u (fun _ => 0) hkind hgw hmNN
    (fun j h1 h2 => by
      have ⟨hp, hn⟩ := hmBd j h1 h2
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      dsimp only [u]; unfold ratSoftAsym
      by_cases hgt : P.lamPos j < v j
      · simp only [hgt, ↓reduceIte, rat_abs_eq]; split <;> grind
      · by_cases hlt : v j < -P.lamNeg j
        · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]; split <;> grind
        · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]; split <;> grind)
    (fun j _ _ z _ _ => by
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg z)
      have hvu : -P.lamNeg j ≤ v j - u j ∧ v j - u j ≤ P.lamPos j := by
        dsimp only [u]; unfold ratSoftAsym
        by_cases hgt : P.lamPos j < v j
        · simp [hgt]; grind
        · by_cases hlt : v j < -P.lamNeg j
          · simp [hgt, hlt]; grind
          · simp [hgt, hlt]; grind
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      by_cases hz : 0 ≤ z
      · by_cases hz0 : z ≤ 0
        · have : z = 0 := by grind
          subst this; simp [ratSq]; grind
        · simp only [hz, hz0, ↓reduceIte]
          have := Rat.mul_le_mul_of_nonneg_right hvu.2 hz; grind
      · have hz' : z ≤ 0 := by grind
        simp only [hz, hz', ↓reduceIte]
        have := Rat.mul_le_mul_of_nonneg_right (by grind : -(v j - u j) ≤ P.lamNeg j)
          (by grind : 0 ≤ -z); grind)
  rw [h0sum] at hbase
  have hdivLe : ratSq mHi / (2 * P.gWeight g) ≤ ratSq mHi / twoGwLo := by
    have h1 := rat_one_div_le_one_div htwo htwoLe
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (ratSq_nonneg mHi)
    grind
  exact blockConjBound_mono hbase (by grind)

private theorem elitist_general_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax twoGwLo h1 h2 res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g)
    (huMaxNN : 0 ≤ uMax)
    (huBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        (v j - u j) * z ≤ P.penCoord j z + c j)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hh1 : ratSq uMax / twoGwLo ≤ h1)
    (hh2 : rangeSum (P.g0 g) (P.g1 g) c ≤ h2)
    (hres : h1 + h2 ≤ res) :
    P.BlockConjBound g v res := by
  have hbase := P.blockConj_elitist g v u c hkind hgw huMaxNN huBd hcBd
  have hdivLe : ratSq uMax / (2 * P.gWeight g) ≤ ratSq uMax / twoGwLo := by
    have h1' := rat_one_div_le_one_div htwo htwoLe
    have h2' := Rat.mul_le_mul_of_nonneg_left h1' (ratSq_nonneg uMax)
    grind
  exact blockConjBound_mono hbase (by grind)

private theorem groupSgl_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v s : RVec P.p) {sqHi normHi : Rat}
    (hkind : P.gKind g = .groupSgl)
    (hsBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      0 ≤ s j ∧ v j - P.lamPos j ≤ s j ∧ -v j - P.lamNeg j ≤ s j)
    (hsq : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) ≤ sqHi)
    (hnormNN : 0 ≤ normHi) (hsqLe : sqHi ≤ ratSq normHi) (hnormLe : normHi ≤ P.gWeight g) :
    P.BlockConjBound g v (f64ValRat 0#64) := by
  rw [f64ValRat_zero]
  have hsqGw : ratSq normHi ≤ ratSq (P.gWeight g) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hnormLe hnormNN
    have h2 := Rat.mul_le_mul_of_nonneg_left hnormLe (P.hgWeight g)
    unfold ratSq; grind
  exact P.blockConj_groupSgl_pure g v s hkind hsBd (by grind)

private theorem groupSgl_infconv_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {res : Rat}
    (hkind : P.gKind g = .groupSgl)
    (hu : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) ≤ ratSq (P.gWeight g))
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        (v j - u j) * z ≤ P.penCoord j z + c j)
    (hres : rangeSum (P.g0 g) (P.g1 g) c ≤ res) :
    P.BlockConjBound g v res :=
  blockConjBound_mono (P.blockConj_groupSgl_infconv g v u c hkind hu hcBd) hres

private theorem f64ValRat_fmul_zero_left {b : BitVec 64} (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Mul 0#64 b) = true) :
    f64ValRat (f64Mul 0#64 b) = 0 := by
  have hnear := fmul_isNearestF64 f64IsFinite_zero hb hfin
  have h := hnear.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero] at h
  have h0mul : (0 : Rat) * f64ValRat b = 0 := by grind
  have h00 : ((0 : Rat) - 0).abs = 0 := by
    rw [show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]; decide
  have hsub : f64ValRat (f64Mul 0#64 b) - 0 = f64ValRat (f64Mul 0#64 b) := by grind
  rw [h0mul, h00, hsub, rat_abs_le_iff] at h; grind

private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
private theorem f64ValRat_two' : f64ValRat (4611686018427387904 : BitVec 64) = 2 := f64ValRat_two

private def IvMaxSpec (a b mx : BitVec 64) : Prop :=
  f64IsFinite mx = true ∧ f64ValRat a ≤ f64ValRat mx ∧ f64ValRat b ≤ f64ValRat mx

private def IvMaxCondAbs (a u mx : BitVec 64) : Prop :=
  f64IsFinite u = true →
    f64IsFinite mx = true ∧ f64ValRat a ≤ f64ValRat mx ∧ (f64ValRat u).abs ≤ f64ValRat mx

private theorem not_abs_gt_expMask_of_finite {a : BitVec 64} (ha : f64IsFinite a = true) :
    ¬(0x7FF0000000000000#64 < (a &&& 0x7FFFFFFFFFFFFFFF#64)) := by
  intro hlt
  have hnan := (f64IsNaN_iff a).mpr hlt
  have hnot := isFloatNaN_of_f64IsFinite_true ha
  rw [hnan] at hnot; cases hnot

private theorem f64_le_of_not_gt {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hng : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  by_cases hle : f64ValRat a ≤ f64ValRat b
  · exact hle
  · exfalso
    have hgt := (fcmpLeaf_eq_rat_gt ha hb).mpr (by grind)
    rw [hgt] at hng; cases hng

private theorem ratSq_le_of_le_nonneg {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) :
    ratSq a ≤ ratSq b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hab ha
  have h2 := Rat.mul_le_mul_of_nonneg_left hab (by grind : 0 ≤ b)
  unfold ratSq; grind

private theorem rat_sub_bracket_lo {wLo vLo v u : Rat}
    (hw : wLo ≤ vLo - u) (hv : vLo ≤ v) : wLo ≤ v - u := by grind

private theorem rat_sub_bracket_hi {wHi vHi v u : Rat}
    (hw : vHi - u ≤ wHi) (hv : v ≤ vHi) : v - u ≤ wHi := by grind

private theorem coord_sum_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {sumHi cj sumHi' : BitVec 64}
    (hPrev : f64IsFinite sumHi = true →
      ∃ c : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → v k * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat sumHi)
    (hCj : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      v ⟨j, hj⟩ * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAdd : f64IsFinite sumHi' = true →
      f64IsFinite sumHi = true ∧ f64IsFinite cj = true ∧
      f64ValRat sumHi + f64ValRat cj ≤ f64ValRat sumHi') :
    f64IsFinite sumHi' = true →
      ∃ c' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → v k * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat sumHi' := by
  intro hf'
  obtain ⟨hfS, _, hle⟩ := hAdd hf'
  obtain ⟨c, hc, hsum⟩ := hPrev hfS
  refine ⟨fun k => if k.val = j then f64ValRat cj else c k, ?_, ?_⟩
  · intro k hk1 hk2 z hlo hhi
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]; exact hc k hk1 (by omega) z hlo hhi
  · rw [rangeSum_update hg0 hj c (f64ValRat cj)]; grind

private theorem elitist_gen_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {uMax uMax' uj h2Hi cj h2Hi' : BitVec 64}
    (huLe : f64ValRat uMax ≤ f64ValRat uMax')
    (hujBd : (f64ValRat uj).abs ≤ f64ValRat uMax')
    (hPrev : f64IsFinite h2Hi = true →
      ∃ u c : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j → (u k).abs ≤ f64ValRat uMax) ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2Hi)
    (hCj : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAdd : f64IsFinite h2Hi' = true →
      f64IsFinite h2Hi = true ∧ f64IsFinite cj = true ∧
      f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2Hi') :
    f64IsFinite h2Hi' = true →
      ∃ u' c' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 → (u' k).abs ≤ f64ValRat uMax') ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat h2Hi' := by
  intro hf'
  obtain ⟨hfH, _, hle⟩ := hAdd hf'
  obtain ⟨u, c, hu, hc, hsum⟩ := hPrev hfH
  refine ⟨fun k => if k.val = j then f64ValRat uj else u k,
    fun k => if k.val = j then f64ValRat cj else c k, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact hujBd
    · simp only [hkj, ↓reduceIte]; exact Rat.le_trans (hu k hk1 (by omega)) huLe
  · intro k hk1 hk2 z hlo hhi
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]; exact hc k hk1 (by omega) z hlo hhi
  · rw [rangeSum_update hg0 hj c (f64ValRat cj)]; grind

private theorem sq_sum_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {sqHi sj sqj sqHi' : BitVec 64}
    (hPrev : f64IsFinite sqHi = true →
      ∃ s : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          0 ≤ s k ∧ v k - P.lamPos k ≤ s k ∧ -v k - P.lamNeg k ≤ s k) ∧
        rangeSum g0 j (fun k => ratSq (s k)) ≤ f64ValRat sqHi)
    (hsj : 0 ≤ f64ValRat sj ∧ v ⟨j, hj⟩ - P.lamPos ⟨j, hj⟩ ≤ f64ValRat sj ∧
      -v ⟨j, hj⟩ - P.lamNeg ⟨j, hj⟩ ≤ f64ValRat sj)
    (hMul : f64IsFinite sqj = true →
      f64IsFinite sj = true ∧ f64IsFinite sj = true ∧
      f64ValRat sj * f64ValRat sj ≤ f64ValRat sqj)
    (hAdd : f64IsFinite sqHi' = true →
      f64IsFinite sqHi = true ∧ f64IsFinite sqj = true ∧
      f64ValRat sqHi + f64ValRat sqj ≤ f64ValRat sqHi') :
    f64IsFinite sqHi' = true →
      ∃ s' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          0 ≤ s' k ∧ v k - P.lamPos k ≤ s' k ∧ -v k - P.lamNeg k ≤ s' k) ∧
        rangeSum g0 (j + 1) (fun k => ratSq (s' k)) ≤ f64ValRat sqHi' := by
  intro hf'
  obtain ⟨hfS, hfq, haddLe⟩ := hAdd hf'
  obtain ⟨_, _, hmulLe⟩ := hMul hfq
  obtain ⟨s, hs, hsum⟩ := hPrev hfS
  let s' : RVec P.p := fun k => if k.val = j then f64ValRat sj else s k
  refine ⟨s', ?_, ?_⟩
  · intro k hk1 hk2
    dsimp only [s']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hsj
    · simp only [hkj, ↓reduceIte]; exact hs k hk1 (by omega)
  · have hEq : (fun k : Fin P.p => ratSq (s' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat sj) else ratSq (s k) := by
      funext k; dsimp only [s']; split <;> rfl
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (s k)) (ratSq (f64ValRat sj))]
    change ratSq (f64ValRat sj) ≤ f64ValRat sqj at hmulLe
    grind

private theorem fused_sgl_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {usq uj usqj usq' h2 cj h2' : BitVec 64}
    (hPrev : f64IsFinite usq = true → f64IsFinite h2 = true →
      ∃ u c : RVec P.p,
        rangeSum g0 j (fun k => ratSq (u k)) ≤ f64ValRat usq ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2)
    (hMul : f64IsFinite usqj = true →
      f64IsFinite uj = true ∧ f64IsFinite uj = true ∧
      f64ValRat uj * f64ValRat uj ≤ f64ValRat usqj)
    (hAddU : f64IsFinite usq' = true →
      f64IsFinite usq = true ∧ f64IsFinite usqj = true ∧
      f64ValRat usq + f64ValRat usqj ≤ f64ValRat usq')
    (hCj : f64IsFinite cj = true →
      ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
        (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAddH : f64IsFinite h2' = true →
      f64IsFinite h2 = true ∧ f64IsFinite cj = true ∧
      f64ValRat h2 + f64ValRat cj ≤ f64ValRat h2') :
    f64IsFinite usq' = true → f64IsFinite h2' = true →
      ∃ u' c' : RVec P.p,
        rangeSum g0 (j + 1) (fun k => ratSq (u' k)) ≤ f64ValRat usq' ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat h2' := by
  intro hfu' hfh'
  obtain ⟨hfu, hfq, haddU⟩ := hAddU hfu'
  obtain ⟨_, _, hmulU⟩ := hMul hfq
  obtain ⟨hfh, hfcj, haddH⟩ := hAddH hfh'
  obtain ⟨u, c, husq, hc, hsum⟩ := hPrev hfu hfh
  let u' : RVec P.p := fun k => if k.val = j then f64ValRat uj else u k
  let c' : RVec P.p := fun k => if k.val = j then f64ValRat cj else c k
  refine ⟨u', c', ?_, ?_, ?_⟩
  · have hEq : (fun k : Fin P.p => ratSq (u' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat uj) else ratSq (u k) := by
      funext k; dsimp only [u']; split <;> rfl
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (u k)) (ratSq (f64ValRat uj))]
    change ratSq (f64ValRat uj) ≤ f64ValRat usqj at hmulU
    grind
  · intro k hk1 hk2 z hlo hhi
    dsimp only [u', c']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj hfcj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]; exact hc k hk1 (by omega) z hlo hhi
  · dsimp only [c']; rw [rangeSum_update hg0 hj c (f64ValRat cj)]; grind

private theorem beta_dir_usq_step {p g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < p)
    {scale : BitVec 64} {betaWs : List (BitVec 64)} {usq uj usqj usq' : BitVec 64}
    (hPrev : f64IsFinite usq = true →
      rangeSum g0 j (fun k : Fin p =>
        ratSq (f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)))) ≤ f64ValRat usq)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d scale) (unpackFloat .d (betaWs.getD j 0#64))) uj)
    (hMul : f64IsFinite usqj = true →
      f64IsFinite uj = true ∧ f64IsFinite uj = true ∧
      f64ValRat uj * f64ValRat uj ≤ f64ValRat usqj)
    (hAdd : f64IsFinite usq' = true →
      f64IsFinite usq = true ∧ f64IsFinite usqj = true ∧
      f64ValRat usq + f64ValRat usqj ≤ f64ValRat usq') :
    f64IsFinite usq' = true →
      rangeSum g0 (j + 1) (fun k : Fin p =>
        ratSq (f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)))) ≤ f64ValRat usq' := by
  intro hf'
  obtain ⟨hfu, hfq, hadd⟩ := hAdd hf'
  obtain ⟨hujF, _, hmul⟩ := hMul hfq
  have hujEq : uj = f64Mul scale (betaWs.getD j 0#64) :=
    (floatResultRel_eq_pack_of_finite hRel hujF).2
  have hprev := hPrev hfu
  rw [rangeSum_step hg0 hj]
  rw [hujEq] at hmul
  change ratSq (f64ValRat (f64Mul scale (betaWs.getD j 0#64))) ≤ f64ValRat usqj at hmul
  grind

private theorem dot_col_eq_xtVec {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} (hVal : ValidatedProb ps pb P)
    (j : Nat) (hj : j < P.p) :
    let aVec : RVec ps.n.toNat := fun i =>
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD i.val 0#64)
    let bVec : RVec ps.n.toNat := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    dot aVec bVec = P.xtVec θ ⟨j, hj⟩ := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfit : j * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  dsimp only
  rw [dot, UnifiedProb.xtVec, dot,
    finSum_eq_foldl_range _ (fun k =>
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD k 0#64) *
      f64ValRat (thetaWs.getD k 0#64)) (fun _ => rfl),
    finSum_eq_foldl_range _ (fun k =>
      if hk : k < P.n then P.X ⟨k, hk⟩ ⟨j, hj⟩ * f64ValRat (thetaWs.getD k 0#64) else 0)
      (fun i => by simp [UnifiedProb.col, i.isLt])]
  rw [hPn]
  have aux : ∀ m, m ≤ P.n →
      (List.range m).foldl (fun acc k =>
        acc + f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD k 0#64) *
          f64ValRat (thetaWs.getD k 0#64)) 0 =
      (List.range m).foldl (fun acc k =>
        acc + if hk : k < P.n then P.X ⟨k, hk⟩ ⟨j, hj⟩ *
          f64ValRat (thetaWs.getD k 0#64) else 0) 0 := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, show m < P.n by omega, ↓reduceDIte]
      have hget : ((pb.xWs.drop (j * P.n)).take P.n).getD m 0#64 =
          pb.xWs.getD (j * P.n + m) 0#64 := by
        rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
          getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
      rw [hget, (hX ⟨m, by omega⟩ ⟨j, hj⟩).2]
  exact aux P.n (Nat.le_refl _)

/-! ## 2. Spatial Framing & Callee Wrappers -/

private def OutPres (out0 outL : BwenCertOutStruct) : Prop :=
  outL.D_lo = out0.D_lo ∧ outL.P_hi = out0.P_hi ∧ outL.gap_hi = out0.gap_hi ∧
  outL.rad_hi = out0.rad_hi ∧ outL.certified = out0.certified ∧
  outL.screenedCount = out0.screenedCount ∧ outL.errCode = out0.errCode

private def BwenCertOutRest (outPtr : BitVec 64) (s : BwenCertOutStruct) : Mem 64 → Prop :=
  array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
  array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode]

private theorem bwenCertOutMem_split_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem outPtr s =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
        BwenCertOutRest outPtr s) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords BwenCertOutRest
  have h1 := array64_split_at outPtr
    [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
     s.certified, s.screenedCount, s.errCode] 4 (by simp)
  have h2 := array64_split_add outPtr
    [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode] 4 2 (by simp)
  rw [h1]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode]) = _
  rw [h2]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    (array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] ⋆
     array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair]; ac_rfl

private theorem bwenCertOutMem_join_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      BwenCertOutRest outPtr s) =
      BwenCertOutMem outPtr { s with tmp_lo := lo', tmp_hi := hi' } :=
  (bwenCertOutMem_split_tmp outPtr { s with tmp_lo := lo', tmp_hi := hi' }).symm

private def GrpRest (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  array64 thetaPtr thetaWs ⋆ R

private def GrpFlat (probPtr betaPtr thetaPtr outPtr : BitVec 64) (ps : BwenProbStruct)
    (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64)) (outL : BwenCertOutStruct)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
    outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
  GrpRest ps pb thetaPtr thetaWs R

private theorem grpFlat_of_mem {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m) :
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
  unfold GrpFlat GrpRest
  exact sep_cast hm (by ac_rfl)

private theorem mem_of_grpFlat {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m := by
  unfold GrpFlat GrpRest at hf
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
  exact sep_cast hf (by ac_rfl)

private def GrpPosRest (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
  array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ R

private theorem grpFlat_split_grp_pos {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      GrpPosRest ps pb ((if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  have hm := mem_of_grpFlat hf
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold GrpPosRest
  simp only [hne, ↓reduceIte] at hm
  exact sep_cast hm (by ac_rfl)

private theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have haddr : ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hjnLt : j.toNat * P.n < 2 ^ 41 := by
      have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]
  rw [haddr]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by ac_rfl)⟩

private theorem iv_dot_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    {probPtr betaPtr thetaPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      (ok = true →
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
        f64ValRat out'.tmp_lo ≤ P.xtVec θ ⟨j.toNat, hj⟩ ∧
        P.xtVec θ ⟨j.toNat, hj⟩ ≤ f64ValRat out'.tmp_hi) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_f64" args k) m := by
  have hm := mem_of_grpFlat hf
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have hmDot : (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m := by
    rw [bwenCertOutMem_split_tmp] at hm
    exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    outL.tmp_lo, outL.tmp_hi,
    ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R,
    hmDot, ?_, ?_, ?_, ?_, ?_⟩
  · intro mR hmR
    exact ⟨probMem_col_slice (R := (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)
        (sep_cast hmR (by ac_rfl)) hVal hj,
      ⟨ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutRest outPtr outL ⋆ R, sep_cast hmR (by ac_rfl)⟩⟩
  · simp [List.length_take, List.length_drop, hPn]; omega
  · omega
  · unfold bwenMaxDim at hnM; omega
  · intro ok lo' hi' m' hm' hok
    let out' : BwenCertOutStruct := { outL with tmp_lo := lo', tmp_hi := hi' }
    have hmRe : (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out' ⋆ R) m' := by
      rw [← bwenCertOutMem_join_tmp outPtr outL lo' hi']
      exact sep_cast hm' (by ac_rfl)
    refine hk ok out' m' hPres (grpFlat_of_mem hmRe) fun hokT => ?_
    obtain ⟨hloF, hhiF, _, hloLe, hhiGe⟩ := hok hokT
    have hdotEq := dot_col_eq_xtVec (thetaWs := thetaWs) hVal j.toNat hj
    dsimp only at hdotEq
    rw [hdotEq] at hloLe hhiGe
    exact ⟨hloF, hhiF, hloLe, hhiGe⟩

private theorem iv_dot_and_norm_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    {probPtr betaPtr thetaPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      (ok = true →
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        let a : RVec P.n := fun i => P.X i ⟨j.toNat, hj⟩
        f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
        0 ≤ f64ValRat out'.tmp_hi ∧
        (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat out'.tmp_lo - dot a θ).abs ≤
            (ratPow (1 + u64) d - 1) * finSum (fun i => (a i * θ i).abs) + c_eta * eta64) ∧
        (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat out'.tmp_hi - normSq a).abs ≤
            (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_and_norm_f64" args k) m := by
  have hm := mem_of_grpFlat hf; have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have hmDot : (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m := by
    rw [bwenCertOutMem_split_tmp] at hm; exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs (hDotNorm _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    outL.tmp_lo, outL.tmp_hi, _, hmDot, ?_, by simp [List.length_take, List.length_drop, hPn]; omega,
    by omega, by unfold bwenMaxDim at hnM; omega, fun ok s' a2' m' hm' hok => ?_⟩)
  · intro mR hmR
    exact ⟨probMem_col_slice (R := (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)
        (sep_cast hmR (by ac_rfl)) hVal hj,
      ⟨ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutRest outPtr outL ⋆ R, sep_cast hmR (by ac_rfl)⟩⟩
  · let out' : BwenCertOutStruct := { outL with tmp_lo := s', tmp_hi := a2' }
    have hmRe : (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out' ⋆ R) m' := by
      rw [← bwenCertOutMem_join_tmp outPtr outL s' a2']; exact sep_cast hm' (by ac_rfl)
    refine hk ok out' m' hPres (grpFlat_of_mem hmRe) fun hokT => ?_
    obtain ⟨hsF, ha2F, ha2NN, _, hS, hX⟩ := hok hokT
    have hxEq : ∀ i : Fin ps.n.toNat,
        f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) =
        P.X ⟨i.val, by omega⟩ ⟨j.toNat, hj⟩ := fun i => by
      have hXval := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, by omega⟩ ⟨j.toNat, hj⟩).2
      have h1 : ((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64 =
          pb.xWs.getD (j.toNat * P.n + i.val) 0#64 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
          show i.val < P.n by omega, ↓reduceIte, List.getElem?_drop]
      rw [h1, hXval]
    have hdotE := dot_col_eq_xtVec (thetaWs := thetaWs) hVal j.toNat hj
    have habsE := finSum_abs_col_eq hPn (thetaWs := thetaWs) (xCol := fun i => P.X i ⟨j.toNat, hj⟩) hxEq
    have hnsqE := normSq_col_eq hPn (xCol := fun i => P.X i ⟨j.toNat, hj⟩) hxEq
    dsimp only at hS hX; rw [hdotE, habsE, hPn] at hS; rw [hnsqE, hPn] at hX
    exact ⟨hsF, ha2F, ha2NN, hS, hX⟩

private theorem iv_norm_enclose_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hEnc : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    {probPtr betaPtr thetaPtr outPtr inv1mcHi ctHi etaN : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {j : Nat} (hj : j < P.p)
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [f64, f64, f64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (inv1mcHi, ctHi, etaN, outPtr + 32#64, outPtr + 40#64, ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hctx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hS : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat outL.tmp_lo -
          dot (fun i => P.X i ⟨j, hj⟩) (fun i => f64ValRat (thetaWs.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) *
          finSum (fun i => (P.X i ⟨j, hj⟩ * f64ValRat (thetaWs.getD i.val 0#64)).abs) +
        c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat outL.tmp_hi - normSq (fun i => P.X i ⟨j, hj⟩)).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i => P.X i ⟨j, hj⟩) + c_eta * eta64)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      (ok = true →
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
        f64ValRat out'.tmp_lo ≤ P.xtVec θ ⟨j, hj⟩ ∧
        P.xtVec θ ⟨j, hj⟩ ≤ f64ValRat out'.tmp_hi) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_norm_enclose_pair" args k) m := by
  have hm := mem_of_grpFlat hf
  have hmEnc : (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m := by
    rw [bwenCertOutMem_split_tmp] at hm; exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs ?_
  refine hEnc _ m _ X ⟨outL.tmp_lo, outL.tmp_hi, _, hmEnc, fun ok lo' hi' m' hm' hok => ?_⟩
  let out' : BwenCertOutStruct := { outL with tmp_lo := lo', tmp_hi := hi' }
  have hmRe : (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 thetaPtr thetaWs ⋆
      BwenCertOutMem outPtr out' ⋆ R) m' := by
    rw [← bwenCertOutMem_join_tmp outPtr outL lo' hi']; exact sep_cast hm' (by ac_rfl)
  refine hk ok out' m' hPres (grpFlat_of_mem hmRe) fun hokT => ?_
  obtain ⟨hloF, hhiF, hBd⟩ := hok hokT
  obtain ⟨errHi, ca, _, hcaF, hcaNN, hcaSq, herrLe, hloLe0, hhiGe0⟩ :=
    hBd hctx.hinv1mcNN hctx.hctNN
  have hEncBd := norm_dot_enclosure_of_ctx hctx hS hX ⟨ca, hcaF, hcaNN, hcaSq, herrLe⟩
    hloLe0 hhiGe0
  exact ⟨hloF, hhiF, hEncBd.1, hEncBd.2⟩

private theorem coord_conj_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    {probPtr betaPtr thetaPtr outPtr j vLo vHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, j, vLo, vHi, ()))
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p)
    (hk : ∀ (cj : BitVec 64),
      (f64IsFinite cj = true →
        f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
        ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
          loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
          v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj) →
      wp Γ Q X (k (cj, ())) m) :
    wp Γ Q X (Expr.call "bwen_coord_conj_hi_p" args k) m := by
  have hm := mem_of_grpFlat hf
  refine head_wp_call hargs ?_
  exact hCoord _ m _ X ⟨ps, pb, P,
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
    sep_cast hm (by ac_rfl), hVal, hj, hk⟩

private theorem grp_is_pure_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    {probPtr betaPtr thetaPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, g0, g1, ()))
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hk : ∀ (ok : Bool), wp Γ Q X (k (ok, ())) m) :
    wp Γ Q X (Expr.call "bwen_group_is_pure" args k) m := by
  have hm := mem_of_grpFlat hf
  refine head_wp_call hargs ?_
  exact hPure _ m _ X ⟨ps, pb, P,
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
    sep_cast hm (by ac_rfl), hVal, hg01, hg1p, fun ok _ => hk ok⟩

private def Case5JoinInv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop)
    (useBetaDir : Bool) (scale : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (outJ : BwenCertOutStruct) (u : RVec P.p),
    OutPres out0 outJ ∧
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outJ R mJ ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) ≤ ratSq (P.gWeight gF) ∧
    (useBetaDir = false → ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → u k = 0) ∧
    (useBetaDir = true → ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      ∀ uj : BitVec 64,
        floatResultRel .d (UnpackedFloat.mul .binary64
          (unpackFloat .d scale) (unpackFloat .d (betaWs.getD k.val 0#64))) uj →
        f64IsFinite uj = true → f64ValRat uj = u k)

private theorem case5_join_zero {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (useBetaDir : Bool)
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R
      useBetaDir 0#64 m := by
  refine ⟨outL, fun _ => 0, hPres, hf, ?_, fun _ _ _ _ => rfl, fun _ k _ _ uj hRel hujF => ?_⟩
  · have h0 : rangeSum (p := P.p) (P.g0 gF) (P.g1 gF) (fun _ => ratSq 0) = 0 := by
      unfold rangeSum ratSq
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> grind), finSum_zero]
    rw [h0]; exact ratSq_nonneg _
  · have hujEq : uj = f64Mul 0#64 (betaWs.getD k.val 0#64) :=
      (floatResultRel_eq_pack_of_finite hRel hujF).2
    have hbF : f64IsFinite (betaWs.getD k.val 0#64) = true :=
      (f64IsFinite_operands_of_fmul (hujEq ▸ hujF)).2
    rw [hujEq]; exact f64ValRat_fmul_zero_left hbF (hujEq ▸ hujF)

private theorem case5_join_beta_ok {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {scale usqChk unormChk : BitVec 64}
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hUsq : f64IsFinite usqChk = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun k : Fin P.p =>
        ratSq (f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)))) ≤ f64ValRat usqChk)
    (hSqrt : f64IsFinite unormChk = true →
      f64IsFinite usqChk = true ∧ 0 ≤ f64ValRat usqChk ∧ 0 ≤ f64ValRat unormChk ∧
      f64ValRat usqChk ≤ ratSq (f64ValRat unormChk))
    (hunF : f64IsFinite unormChk = true) (hunLe : f64ValRat unormChk ≤ P.gWeight gF) :
    Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R
      true scale m := by
  obtain ⟨husqF, _, hunNN, husqLe⟩ := hSqrt hunF
  have hsqGw := ratSq_le_of_le_nonneg hunNN hunLe
  refine ⟨outL, fun k => f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)), hPres, hf,
    Rat.le_trans (hUsq husqF) (Rat.le_trans husqLe hsqGw), (fun h => nomatch h),
    fun _ k _ _ uj hRel hujF => ?_⟩
  rw [(floatResultRel_eq_pack_of_finite hRel hujF).2]

/-! ## 3. FrameCalc WP Proof for `bwen_group_conj_hi` -/

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2000 in
/-- `bwen_group_conj_hi` satisfies `bwenGroupConjHiSpec` across all 5 Tier-1/Tier-2 cases. -/
public theorem bwen_group_conj_hi_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec) :
    ∀ xs m Q X, bwenGroupConjHiSpec xs m Q X → Func.wp Γ bwen_group_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, thetaWs, out0, R, hm, hVal, hbetaL, hthetaL, _hthetaFin,
      hTauF, hTauNN, hTauSq, hg, hQ⟩
  unfold Func.wp bwen_group_conj_hi_body
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hngP : P.ng ≤ P.p := P.hng
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg0E := valid_grp_g0 hVal hg
  have hg1E := valid_grp_g1 hVal hg
  have hgkE := valid_grp_kind_w hVal hg
  have hQflat : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      (f64IsFinite r = true → P.BlockConjBound gF (P.xtVec θ) (f64ValRat r)) →
      Q (r, ()) ml := fun r outL ml hPr hf hB =>
    hQ r outL ml ⟨hPr.1, hPr.2.1, hPr.2.2.1, hPr.2.2.2.1, hPr.2.2.2.2.1,
      hPr.2.2.2.2.2.1, hPr.2.2.2.2.2.2, mem_of_grpFlat hf⟩ hB
  have hPinf : ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      Q (ivPInfBits, ()) ml := fun outL ml hPr hf =>
    hQflat ivPInfBits outL ml hPr hf fun hfin => by rw [f64IsFinite_pinf] at hfin; cases hfin
  have hPres0 : OutPres out0 out0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem :=
    grpFlat_of_mem hm
  have hFlatUnf0 := hf0; unfold GrpFlat at hFlatUnf0
  clear hm
  -- Step past header (`n, g0, g1, kd, gw`) with 4 read-only joins
  sym =>
    fsteps_nogrp
    fjoin_same (fun (g0 : BitVec 64) => g0.toNat = P.g0 gF)
    · fsteps_nogrp
      fjoin_same (fun (g1 : BitVec 64) => g1.toNat = P.g1 gF)
      · fsteps_nogrp
        fjoin_same (fun (kd : BitVec 32) => decodeBlockKind kd.toNat = some (P.gKind gF))
        · fsteps_nogrp
          fjoin_same (fun (gw : BitVec 64) =>
            f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
          · fsteps_nogrp
            fcall hMulHi; rename_i nuHi hNuHi
            fsteps_nogrp
            fcall hSubLo; rename_i denomLo hDenomLo
            fsteps_nogrp
            fjoin0_same
            · fsteps_nogrp; tactic => exact hPinf out0 mem hPres0 hf0
            fsteps_nogrp
            fcall hDivHi; rename_i coeffHi hCoeffHi
            fsteps_nogrp
            fcall hMulHi; rename_i nEtaHi hNEtaHi
            fsteps_nogrp
            fcall hDivHi; rename_i etaN hEtaN
            fsteps_nogrp
            fcall hSubLo; rename_i oneMcLo hOneMcLo
            fsteps_nogrp
            fjoin0_same
            · fsteps_nogrp; tactic => exact hPinf out0 mem hPres0 hf0
            fsteps_nogrp
            fcall hDivHi; rename_i inv1mcHi hInv1mcHi
            fsteps_nogrp
            fcall hMulHi; rename_i ctHi hCtHi
            fsteps_nogrp
            fjoin0_same
            · fsteps_nogrp; tactic => exact hPinf out0 mem hPres0 hf0
            fsteps_nogrp
            ftactic =>
              have hdenF : f64IsFinite denomLo = true :=
                (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
              have hdenPos : 0 < f64ValRat denomLo :=
                (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
              have homcF : f64IsFinite oneMcLo = true :=
                (f64IsFinite_iff_expMask oneMcLo).mpr (by assumption)
              have homcPos : 0 < f64ValRat oneMcLo :=
                (fcmpLeaf_gt_zero_iff homcF).mp (by assumption)
              have hinvF : f64IsFinite inv1mcHi = true :=
                (f64IsFinite_iff_expMask inv1mcHi).mpr (by assumption)
              have hetaNF : f64IsFinite etaN = true :=
                (f64IsFinite_iff_expMask etaN).mpr (by assumption)
              have hctF : f64IsFinite ctHi = true :=
                (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
              have hOne : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
              have hUVal : f64ValRat (4368491638549381120 : BitVec 64) = u64 := f64ValRat_u64
              have hEtaVal : f64ValRat (1 : BitVec 64) = 2 * eta64 := f64ValRat_ivEta
              obtain ⟨_, hnuF, hdenLe⟩ := hDenomLo hdenF
              rw [hOne] at hdenLe
              obtain ⟨hcoeffF, _, hctLe⟩ := hCtHi hctF
              obtain ⟨_, _, _, hinvLe⟩ := hInv1mcHi hinvF
              rw [hOne] at hinvLe
              obtain ⟨_, _, homcLe⟩ := hOneMcLo homcF
              rw [hOne] at homcLe
              obtain ⟨_, _, _, hcoeffLe⟩ := hCoeffHi hcoeffF
              obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hEtaN hetaNF
              obtain ⟨hnfF, _, hnuLe⟩ := hNuHi hnuF
              obtain ⟨_, _, hnEtaLe⟩ := hNEtaHi hnEtaF
              have hnf := uitofp64_exact_lt_2_53 ps.n.toNat
                (by unfold bwenMaxDim at hnM; omega)
              have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by
                rw [hnf.2, hPn]
              have hnuBd : (P.n : Rat) * u64 ≤ f64ValRat nuHi := by
                rw [← hnfV, ← hUVal]; exact hnuLe
              have hnEtaBd : (P.n : Rat) * eta64 ≤ f64ValRat nEtaHi := by
                rw [hnfV, hEtaVal] at hnEtaLe
                have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
                grind
              have hetaNBd : ((P.n : Rat) * eta64) / f64ValRat denomLo ≤
                  f64ValRat etaN := by
                have hdiv := Rat.mul_le_mul_of_nonneg_right hnEtaBd
                  (rat_div_nonneg (a := (1 : Rat)) (by decide) hdenPos)
                have he1 : ((P.n : Rat) * eta64) * (1 / f64ValRat denomLo) =
                    ((P.n : Rat) * eta64) / f64ValRat denomLo := by grind
                have he2 : f64ValRat nEtaHi * (1 / f64ValRat denomLo) =
                    f64ValRat nEtaHi / f64ValRat denomLo := by grind
                grind
              have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
                Rat.le_trans (rat_div_nonneg (a := (1 : Rat)) (by decide) homcPos) hinvLe
              have hcoeffNN : 0 ≤ f64ValRat coeffHi := by
                have h1 : 0 ≤ f64ValRat nuHi :=
                  Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg
                    (Rat.le_of_lt u64_pos)) hnuBd
                exact Rat.le_trans (rat_div_nonneg h1 hdenPos) hcoeffLe
              have hctNN : 0 ≤ f64ValRat ctHi :=
                Rat.le_trans (Rat.mul_nonneg hcoeffNN hTauNN) hctLe
              have hNormCtx : NormDotCtx P.n θ inv1mcHi ctHi etaN :=
                ⟨nuHi, denomLo, coeffHi, oneMcLo, tauHi, hnuBd, hdenLe, hdenPos,
                  hcoeffLe, hetaNBd, homcLe, homcPos, hinvLe, hinvNN, hTauNN, hTauSq,
                  hctLe, hctNN⟩
              have hg0Eq : g0.toNat = P.g0 gF := by assumption
              have hg1Eq : g1.toNat = P.g1 gF := by assumption
              have hkdDec : decodeBlockKind kd.toNat = some (P.gKind gF) := by assumption
              have hgwF : f64IsFinite gw = true := by assumption
              have hgwV : f64ValRat gw = P.gWeight gF := by assumption
              have hg01 : g0.toNat ≤ g1.toNat := by omega
              have hg1p : g1.toNat ≤ P.p := by omega
              -- === Case 1: `kd == BWEN_KIND_BWEN || gw == 0.0` ===
              fjoin0_same (P.gKind gF = .bwen ∨ P.gWeight gF = 0)
              · rename_i hBwenOrZero
                refine wp_loop_inv (ts := [f64, i64])
                  (fun (sumHi, j, ()) ml =>
                    g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
                    ∃ outL, OutPres out0 outL ∧
                      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
                      (f64IsFinite sumHi = true →
                        ∃ c : RVec P.p,
                          (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                            ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                              P.xtVec θ k * z ≤ P.penCoord k z + c k) ∧
                          rangeSum g0.toNat j.toNat c ≤ f64ValRat sumHi))
                  (fun (_, j, ()) _ => g1.toNat - j.toNat)
                  (fun J1 hJ1 => ?_) (fun J1 (sumHi, j, ()) ml hinv1 ih1 => ?_)
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      refine ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
                        ⟨fun _ => 0, fun _ h1 h2 => by omega, ?_⟩⟩
                      rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
                rcases hinv1 with ⟨hjGe, hjLe, outL, hPresL, hfL, hSumInv⟩
                have hU := hfL; unfold GrpFlat at hU
                clear hf0 hFlatUnf0
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjLt : j.toNat < g1.toNat := by assumption
                      have hjp : j.toNat < P.p := by omega
                      -- Join after fast path (`cj` finite or `+Inf`)
                      refine wp_join_group
                        (fun (xs : Tup Val [f64]) mA =>
                          ∃ outA, OutPres out0 outA ∧
                            GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outA R mA ∧
                            (f64IsFinite xs.1 = true →
                              ∀ z, loSat (P.lo ⟨j.toNat, hjp⟩) z → hiSat (P.hi ⟨j.toNat, hjp⟩) z →
                                P.xtVec θ ⟨j.toNat, hjp⟩ * z ≤
                                  P.penCoord ⟨j.toNat, hjp⟩ z + f64ValRat xs.1))
                        (fun _ ⟨cjF, ⟨⟩⟩ mA hCjA => ?_)
                        (fun Jf hJf => ?_)
                      · -- Join body: `if (!iv_is_finite(cj) || cj != 0.0)` fallback + `sum_hi = f64_add_hi(sum_hi, cj)`
                        rcases hCjA with ⟨outA, hPresA, hfA, hcjA⟩
                        have hUA := hfA; unfold GrpFlat at hUA
                        clear hfL hU
                        refine wp_join_group
                          (fun (xs : Tup Val [f64]) mB =>
                            ∃ outB, OutPres out0 outB ∧
                              GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                                outB R mB ∧
                              f64IsFinite xs.1 = true ∧
                              (∀ z, loSat (P.lo ⟨j.toNat, hjp⟩) z →
                                hiSat (P.hi ⟨j.toNat, hjp⟩) z →
                                P.xtVec θ ⟨j.toNat, hjp⟩ * z ≤
                                  P.penCoord ⟨j.toNat, hjp⟩ z + f64ValRat xs.1))
                          (fun _ ⟨cjB, ⟨⟩⟩ mB hCjB => ?_)
                          (fun Jb hJb => ?_)
                        · rcases hCjB with ⟨outB, hPresB, hfB, _, hcjB⟩
                          clear hfA hUA
                          sym =>
                            fsteps_nogrp
                            fcall hAddHi; rename_i sumHi' hAdd
                            fsteps_nogrp
                            · tactic =>
                                have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                rw [hj1]; omega
                            · tactic =>
                                have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                                  outB, hPresB, hfB, ?_⟩
                                rw [hj1]
                                exact coord_sum_step hjGe hjp hSumInv hcjB hAdd
                        · sym =>
                            fsteps_nogrp
                            fstep
                            ftactic =>
                              have hJfb : J () mA := by
                                apply hJ () mA
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine iv_dot_grp_wp hDot rfl hPresA hfA hVal hjp hthetaL
                                      fun ok2 out2 m2 hPres2 hf2 hok2 => ?_
                                    have hU2 := hf2; unfold GrpFlat at hU2
                                    clear hfA hUA
                                    cases ok2
                                    · sym => fsteps_nogrp; tactic => exact hPinf out2 m2 hPres2 hf2
                                    obtain ⟨_, _, hloLe, hhiGe⟩ := hok2 rfl
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine coord_conj_grp_wp hCoord rfl hf2 hVal hjp
                                          fun cj2 hcj2 => ?_
                                        sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              have hcj2F : f64IsFinite cj2 = true :=
                                                (f64IsFinite_iff_expMask cj2).mpr (by assumption)
                                              exact ⟨out2, hPres2, hf2, hcj2F,
                                                fun z hlo hhi =>
                                                  (hcj2 hcj2F).2.2 (P.xtVec θ ⟨j.toNat, hjp⟩)
                                                    z hloLe hhiGe hlo hhi⟩
                                          · tactic => exact hPinf out2 m2 hPres2 hf2
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  have hcjFF : f64IsFinite cjF = true :=
                                    (f64IsFinite_iff_expMask cjF).mpr (by assumption)
                                  exact ⟨outA, hPresA, hfA, hcjFF, hcjA hcjFF⟩
                      · -- Fast path entry jumping to `Jf`
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp hthetaL
                              fun ok1 out1 m1 hPres1 hf1 hok1 => ?_
                            have hU1 := hf1; unfold GrpFlat at hU1
                            clear hfL hU
                            cases ok1
                            · sym =>
                                fsteps_nogrp
                                tactic =>
                                  exact ⟨out1, hPres1, hf1,
                                    fun h => by
                                      change f64IsFinite ivPInfBits = true at h
                                      rw [f64IsFinite_pinf] at h; cases h⟩
                            obtain ⟨_, _, _, hS, hX⟩ := hok1 rfl
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres1 hf1 hNormCtx
                                  hS hX fun okE outE mE hPresE hfE hokE => ?_
                                have hUE := hfE; unfold GrpFlat at hUE
                                clear hf1 hU1
                                cases okE
                                · sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      exact ⟨outE, hPresE, hfE,
                                        fun h => by
                                          change f64IsFinite ivPInfBits = true at h
                                          rw [f64IsFinite_pinf] at h; cases h⟩
                                obtain ⟨_, _, hloLe, hhiGe⟩ := hokE rfl
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine coord_conj_grp_wp hCoord rfl hfE hVal hjp fun cj1 hcj1 => ?_
                                    sym =>
                                      fsteps_nogrp
                                      tactic =>
                                        exact ⟨outE, hPresE, hfE,
                                          fun hF z hlo hhi =>
                                            (hcj1 hF).2.2 (P.xtVec θ ⟨j.toNat, hjp⟩)
                                              z hloLe hhiGe hlo hhi⟩
                  · tactic =>
                      have hjEq : j.toNat = g1.toNat := by omega
                      refine hQflat sumHi outL _ hPresL hfL fun hfS => ?_
                      obtain ⟨c, hc, hsum⟩ := hSumInv hfS
                      rw [hg0Eq, hjEq, hg1Eq] at hsum
                      exact blockConjBound_mono
                        (P.blockConj_bwen gF (P.xtVec θ) c hBwenOrZero
                          (fun k hk1 hk2 => hc k (by omega) (by omega))) hsum
              -- Case 1 entry -> else call `bwen_group_is_pure`
              sym =>
                fsteps_nogrp
                · tactic =>
                    left
                    have hkd0 : kd = 0#32 := by assumption
                    rw [hkd0] at hkdDec; unfold decodeBlockKind at hkdDec
                    injection hkdDec with h; exact h.symm
                · tactic =>
                    right
                    rw [← hgwV]; exact (fcmpLeaf_eq_zero_iff hgwF).mp (by assumption)
                ftactic =>
                  have hkdNe0 : kd ≠ 0#32 := by assumption
                  have hgwNe0 : f64ValRat gw ≠ 0 := by
                    intro h0
                    have := (fcmpLeaf_eq_zero_iff hgwF).mpr h0
                    have hcf : fcmpLeaf .eq .d gw 0#64 = false := by assumption
                    rw [this] at hcf; cases hcf
                  have hgwPos : 0 < P.gWeight gF := by
                    have := P.hgWeight gF; rw [← hgwV] at this ⊢; grind
                  refine grp_is_pure_wp hPure rfl hf0 hVal hg01 hg1p fun isPure => ?_
                  sym =>
                    fsteps_nogrp
                    · -- === `kd == BWEN_KIND_ELITIST` (Cases 2 & 3) ===
                      ftactic =>
                        have hKindEl : P.gKind gF = .elitist := by
                          have hkd1 : kd = 1#32 := by assumption
                          rw [hkd1] at hkdDec; unfold decodeBlockKind at hkdDec
                          injection hkdDec with h; exact h.symm
                        fjoin0_same
                        · -- === Case 2: Pure Elitist ===
                          refine wp_loop_inv (ts := [f64, i64])
                            (fun (mHi, j, ()) ml =>
                              g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
                              f64IsFinite mHi = true ∧ 0 ≤ f64ValRat mHi ∧
                              ∃ outL, OutPres out0 outL ∧
                                GrpFlat probPtr betaPtr thetaPtr outPtr
                                  ps pb betaWs thetaWs outL R ml ∧
                                (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                                  P.xtVec θ k - P.lamPos k ≤ f64ValRat mHi ∧
                                  -P.xtVec θ k - P.lamNeg k ≤ f64ValRat mHi))
                            (fun (_, j, ()) _ => g1.toNat - j.toNat)
                            (fun J2 hJ2 => ?_) (fun J2 (mHi, j, ()) ml hinv2 ih2 => ?_)
                          · sym =>
                              fsteps_nogrp
                              tactic =>
                                exact ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
                                  by rw [f64ValRat_zero']; decide,
                                  out0, hPres0, hf0, fun _ h1 h2 => by omega⟩
                          rcases hinv2 with ⟨hjGe, hjLe, hmF, hmNN, outL, hPresL, hfL, hmBd⟩
                          have hU := hfL; unfold GrpFlat at hU
                          clear hf0 hFlatUnf0
                          sym =>
                            fsteps_nogrp
                            · fstep; fsteps_nogrp
                              ftactic =>
                                have hJpinf : ∀ outP mP, OutPres out0 outP →
                                    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                                      outP R mP → J () mP := fun outP mP hP hfP => by
                                  apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
                                clear hJ
                                have hjLt : j.toNat < g1.toNat := by assumption
                                have hjp : j.toNat < P.p := by omega
                                refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp
                                  hthetaL fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
                                cases ok0
                                · sym => fsteps_nogrp; tactic => exact hJpinf out0' m0' hPres0' hf0'
                                obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
                                sym =>
                                  fsteps_nogrp
                                  ftactic => {
                                refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0'
                                  hNormCtx hS hX fun ok out1 m1 hPres1 hf1 hok => ?_
                                have hU1 := hf1; unfold GrpFlat at hU1
                                clear hfL hU
                                cases ok
                                · sym => fsteps_nogrp; tactic => exact hJpinf out1 m1 hPres1 hf1
                                obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
                                sym =>
                                  fsteps_nogrp
                                  fcall hSubHi; rename_i sp hsp
                                  fsteps_nogrp
                                  fcall hSubHi; rename_i sn hsn
                                  fsteps_nogrp
                                  fjoin0_same
                                  · fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
                                  fsteps_nogrp
                                  ftactic =>
                                    have hspF : f64IsFinite sp = true :=
                                      (f64IsFinite_iff_expMask sp).mpr (by assumption)
                                    have hsnF : f64IsFinite sn = true :=
                                      (f64IsFinite_iff_expMask sn).mpr (by assumption)
                                    fjoin_same (fun (mx1 : BitVec 64) => IvMaxSpec sp sn mx1)
                                    rotate_left
                                    · sym =>
                                        fsteps
                                        · tactic =>
                                            exact absurd (by assumption)
                                              (not_abs_gt_expMask_of_finite hspF)
                                        · tactic =>
                                            exact absurd (by assumption)
                                              (not_abs_gt_expMask_of_finite hsnF)
                                        · tactic =>
                                            exact ⟨hspF, Rat.le_refl, Rat.le_of_lt
                                              ((fcmpLeaf_eq_rat_gt hspF hsnF).mp (by assumption))⟩
                                        · tactic =>
                                            exact ⟨hsnF, f64_le_of_not_gt hspF hsnF (by assumption),
                                              Rat.le_refl⟩
                                    rename_i hmx1
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        fjoin_same (fun (sj : BitVec 64) => IvMaxSpec 0#64 mx1 sj)
                                        rotate_left
                                        · sym =>
                                            fsteps
                                            · tactic =>
                                                exact absurd (by assumption)
                                                  (not_abs_gt_expMask_of_finite hmx1.1)
                                            · tactic =>
                                                exact ⟨f64IsFinite_zero, Rat.le_refl, Rat.le_of_lt
                                                  ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp
                                                    (by assumption))⟩
                                            · tactic =>
                                                exact ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero
                                                  hmx1.1 (by assumption), Rat.le_refl⟩
                                        rename_i hsj
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            fjoin_same (fun (mHi' : BitVec 64) =>
                                              IvMaxSpec mHi sj mHi')
                                            rotate_left
                                            · sym =>
                                                fsteps
                                                · tactic =>
                                                    exact absurd (by assumption)
                                                      (not_abs_gt_expMask_of_finite hmF)
                                                · tactic =>
                                                    exact absurd (by assumption)
                                                      (not_abs_gt_expMask_of_finite hsj.1)
                                                · tactic =>
                                                    exact ⟨hmF, Rat.le_refl, Rat.le_of_lt
                                                      ((fcmpLeaf_eq_rat_gt hmF hsj.1).mp
                                                        (by assumption))⟩
                                                · tactic =>
                                                    exact ⟨hsj.1, f64_le_of_not_gt hmF hsj.1
                                                      (by assumption), Rat.le_refl⟩
                                            rename_i hmHi'
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  have hj1 := bv64_add1_toNat j
                                                    (by unfold bwenMaxDim at hpM; omega)
                                                  rw [hj1]; omega
                                              · tactic =>
                                                  have hj1 := bv64_add1_toNat j
                                                    (by unfold bwenMaxDim at hpM; omega)
                                                  have hCj :=
                                                    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                      ⟨j.toNat, hjp⟩
                                                  have hspLe := (hsp hspF).2.2
                                                  have hsnLe := (hsn hsnF).2.2
                                                  have h0Le : (0 : Rat) ≤ f64ValRat sj := by
                                                    have := hsj.2.1; rwa [f64ValRat_zero] at this
                                                  have hmHiGe : f64ValRat sj ≤ f64ValRat mHi' :=
                                                    hmHi'.2.2
                                                  rw [getElem_eq_getD pb.lpWs 0#64 (by omega) rfl,
                                                    hCj.2.1] at hspLe
                                                  rw [getElem_eq_getD pb.lnWs 0#64 (by omega) rfl,
                                                    hCj.2.2.2.1, f64ValRat_neg] at hsnLe
                                                  dsimp only [θ] at hloLe hhiGe ⊢
                                                  refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                                                    hmHi'.1, by grind, out1, hPres1, hf1,
                                                    fun k hk1 hk2 => ?_⟩
                                                  rw [hj1] at hk2
                                                  by_cases hkj : k.val = j.toNat
                                                  · have hkeq : k = ⟨j.toNat, hjp⟩ := Fin.ext hkj
                                                    have := hmx1.2.1; have := hmx1.2.2
                                                    have := hsj.2.2
                                                    rw [hkeq]; grind
                                                  · have hprev := hmBd k hk1 (by omega)
                                                    have := hmHi'.2.1
                                                    dsimp only [θ] at hprev; grind
                                  }
                            · -- Loop 2 exit (`j = g1`)
                              fsteps_nogrp
                              fcall hMulLo; rename_i twoGwLo hTwoGw
                              fsteps_nogrp
                              fjoin0_same
                              · fsteps_nogrp; tactic => exact hPinf outL _ hPresL hfL
                              fsteps_nogrp
                              fcall hMulHi; rename_i sqHi hSq
                              fsteps_nogrp
                              fcall hDivHi; rename_i res hRes
                              fsteps_nogrp
                              tactic =>
                                have hjEq : j.toNat = g1.toNat := by omega
                                refine hQflat res outL _ hPresL hfL fun hresF => ?_
                                have h2F : f64IsFinite twoGwLo = true :=
                                  (f64IsFinite_iff_expMask _).mpr (by assumption)
                                have h2Pos : 0 < f64ValRat twoGwLo :=
                                  (fcmpLeaf_gt_zero_iff h2F).mp (by assumption)
                                have h2Le := (hTwoGw h2F).2.2
                                rw [f64ValRat_two', hgwV] at h2Le
                                obtain ⟨hsqF, _, _, hdivLe⟩ := hRes hresF
                                have hsqLe := (hSq hsqF).2.2
                                have hdiv1 : ratSq (f64ValRat mHi) / f64ValRat twoGwLo ≤
                                    f64ValRat sqHi / f64ValRat twoGwLo :=
                                  rat_div_le_div_of_nonneg_right
                                    (by unfold ratSq; exact hsqLe) h2Pos
                                exact elitist_pure_blockConj P gF (P.xtVec θ) hKindEl hgwPos hmNN
                                  (fun k hk1 hk2 => hmBd k (by omega) (by omega))
                                  h2Pos h2Le (by grind)
                        -- === Case 3: General Elitist (`betaPtr ≠ 0#64`) ===
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hbetaNe : betaPtr ≠ 0#64 := by assumption
                            have hbetaLen : betaWs.length = P.p := hbetaL hbetaNe
                            -- Loop 3a: heuristic `sg += |beta[j]|`
                            refine wp_loop_inv_same (ts := [f64, i64])
                              (fun (_, j, ()) => j.toNat ≤ g1.toNat)
                              (fun (_, j, ()) => g1.toNat - j.toNat)
                              (fun J3a hJ3a => ?_) (fun J3a (sg, j, ()) hj3aLe ih3a => ?_)
                            · sym => fsteps_nogrp; tactic => exact hg01
                            have hU3a := hf0; unfold GrpFlat at hU3a
                            simp only [hbetaNe, ↓reduceIte] at hU3a
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                  rw [hj1]; omega
                              · tactic =>
                                  have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                  rw [hj1]; omega
                              fsteps_nogrp
                              · -- `cap` finite -> Loop 3b (`j, u_max, h2_hi` or `u_max, h2_hi, j`)
                                ftactic =>
                                  refine wp_loop_inv (ts := [i64, f64, f64])
                                    (fun (j, uMax, h2Hi, ()) ml =>
                                      g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
                                      f64IsFinite uMax = true ∧ 0 ≤ f64ValRat uMax ∧
                                      ∃ outL, OutPres out0 outL ∧
                                        GrpFlat probPtr betaPtr thetaPtr outPtr
                                          ps pb betaWs thetaWs outL R ml ∧
                                        (f64IsFinite h2Hi = true →
                                          ∃ u c : RVec P.p,
                                            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                                              (u k).abs ≤ f64ValRat uMax) ∧
                                            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                                              ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                                                (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
                                            rangeSum g0.toNat j.toNat c ≤ f64ValRat h2Hi))
                                    (fun (j, _, _, ()) _ => g1.toNat - j.toNat)
                                    (fun J3b hJ3b => ?_)
                                    (fun J3b (j, uMax, h2Hi, ()) ml hinv3b ih3b => ?_)
                                  · sym =>
                                      fsteps_nogrp
                                      tactic =>
                                        refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
                                          by rw [f64ValRat_zero']; decide, out0, hPres0, hf0,
                                          fun _ => ⟨fun _ => 0, fun _ => 0,
                                            fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, ?_⟩⟩
                                        rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
                                  rcases hinv3b with
                                    ⟨hjGe, hjLe, huF, huNN, outL, hPresL, hfL, hInv3⟩
                                  have hU := hfL; unfold GrpFlat at hU
                                  simp only [hbetaNe, ↓reduceIte] at hU
                                  clear hf0 hFlatUnf0 hU3a
                                  sym =>
                                    fsteps_nogrp
                                    · fstep; fsteps_nogrp
                                      ftactic =>
                                        have hJpinf : ∀ outP mP, OutPres out0 outP →
                                            GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs
                                              thetaWs outP R mP → J () mP := fun outP mP hP hfP => by
                                          apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
                                        clear hJ
                                        have hjLt : j.toNat < g1.toNat := by assumption
                                        have hjp : j.toNat < P.p := by omega
                                        refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL
                                          hVal hjp hthetaL fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
                                        cases ok0
                                        · sym =>
                                            fsteps_nogrp
                                            tactic => exact hJpinf out0' m0' hPres0' hf0'
                                        obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => {
                                        refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0'
                                          hf0' hNormCtx hS hX fun ok out1 m1 hPres1 hf1 hok => ?_
                                        have hU1 := hf1; unfold GrpFlat at hU1
                                        simp only [hbetaNe, ↓reduceIte] at hU1
                                        clear hfL hU
                                        cases ok
                                        · sym =>
                                            fsteps_nogrp
                                            tactic => exact hJpinf out1 m1 hPres1 hf1
                                        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            -- Join for `uj` (`if beta[j] > 0 ... else iv_clamp`)
                                            fjoin_same
                                            rotate_left
                                            · sym => fsteps
                                            rename_i uj
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                -- Join for `u_max = iv_max(u_max, iv_abs(uj))`
                                                fjoin_same (fun (uMax' : BitVec 64) =>
                                                  IvMaxCondAbs uMax uj uMax')
                                                rotate_left
                                                · sym =>
                                                    fsteps
                                                    · tactic =>
                                                        exact absurd (by assumption)
                                                          (not_abs_gt_expMask_of_finite huF)
                                                    · tactic =>
                                                        intro hujF
                                                        have habsF : f64IsFinite
                                                            (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true :=
                                                          by rwa [f64IsFinite_fabs]
                                                        exact absurd (by assumption)
                                                          (not_abs_gt_expMask_of_finite habsF)
                                                    · tactic =>
                                                        intro hujF
                                                        have habsF : f64IsFinite
                                                            (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true :=
                                                          by rwa [f64IsFinite_fabs]
                                                        have hgt := (fcmpLeaf_eq_rat_gt huF
                                                          habsF).mp (by assumption)
                                                        rw [f64ValRat_fabs] at hgt
                                                        exact ⟨huF, Rat.le_refl, Rat.le_of_lt hgt⟩
                                                    · tactic =>
                                                        intro hujF
                                                        have habsF : f64IsFinite
                                                            (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true :=
                                                          by rwa [f64IsFinite_fabs]
                                                        have hle := f64_le_of_not_gt huF habsF
                                                          (by assumption)
                                                        rw [f64ValRat_fabs] at hle ⊢
                                                        exact ⟨habsF, hle, Rat.le_refl⟩
                                                rename_i huMax'
                                                sym =>
                                                  fsteps_nogrp
                                                  fcall hSubLo; rename_i wLo hwLo
                                                  fsteps_nogrp
                                                  fcall hSubHi; rename_i wHi hwHi
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine coord_conj_grp_wp hCoord rfl hf1 hVal
                                                      hjp fun cj hcj => ?_
                                                    sym =>
                                                      fsteps_nogrp
                                                      · fcall hAddHi; rename_i h2Hi' hAdd
                                                        fsteps_nogrp
                                                        · tactic =>
                                                            have hj1 := bv64_add1_toNat j
                                                              (by unfold bwenMaxDim at hpM; omega)
                                                            rw [hj1]; omega
                                                        · tactic =>
                                                            have hj1 := bv64_add1_toNat j
                                                              (by unfold bwenMaxDim at hpM; omega)
                                                            have hcjF : f64IsFinite cj = true :=
                                                              (f64IsFinite_iff_expMask _).mpr
                                                                (by assumption)
                                                            obtain ⟨hwLoF, hwHiF, hcjBd⟩ :=
                                                              hcj hcjF
                                                            obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
                                                            obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                                                            obtain ⟨huF', huLe, hujBd⟩ :=
                                                              huMax' hujF
                                                            refine ⟨by rw [hj1]; omega,
                                                              by rw [hj1]; omega, huF', by grind,
                                                              out1, hPres1, hf1, ?_⟩
                                                            rw [hj1]
                                                            exact elitist_gen_step hjGe hjp huLe
                                                              hujBd hInv3 (fun z hlo hhi =>
                                                                hcjBd (P.xtVec θ ⟨j.toNat, hjp⟩ -
                                                                  f64ValRat uj) z
                                                                  (rat_sub_bracket_lo hwLoLe hloLe)
                                                                  (rat_sub_bracket_hi hwHiGe hhiGe)
                                                                  hlo hhi) hAdd
                                                      · tactic => exact hPinf out1 m1 hPres1 hf1
                                          }
                                    · -- Loop 3b exit (`j = g1`)
                                      fsteps_nogrp
                                      fcall hMulLo; rename_i twoGwLo hTwoGw
                                      fsteps_nogrp
                                      fjoin0_same
                                      · fsteps_nogrp; tactic => exact hPinf outL _ hPresL hfL
                                      fsteps_nogrp
                                      fcall hMulHi; rename_i sqHi hSq
                                      fsteps_nogrp
                                      fcall hDivHi; rename_i h1Hi hH1
                                      fsteps_nogrp
                                      fcall hAddHi; rename_i res hRes
                                      fsteps_nogrp
                                      tactic =>
                                        have hjEq : j.toNat = g1.toNat := by omega
                                        refine hQflat res outL _ hPresL hfL fun hresF => ?_
                                        have h2F : f64IsFinite twoGwLo = true :=
                                          (f64IsFinite_iff_expMask _).mpr (by assumption)
                                        have h2Pos : 0 < f64ValRat twoGwLo :=
                                          (fcmpLeaf_gt_zero_iff h2F).mp (by assumption)
                                        have h2Le := (hTwoGw h2F).2.2
                                        rw [f64ValRat_two', hgwV] at h2Le
                                        obtain ⟨hh1F, hh2F, hresLe⟩ := hRes hresF
                                        obtain ⟨hsqF, _, _, hdivLe⟩ := hH1 hh1F
                                        have hsqLe := (hSq hsqF).2.2
                                        obtain ⟨u, c, hu, hc, hsum⟩ := hInv3 hh2F
                                        rw [hg0Eq, hjEq, hg1Eq] at hsum
                                        have hdiv1 : ratSq (f64ValRat uMax) / f64ValRat twoGwLo ≤
                                            f64ValRat sqHi / f64ValRat twoGwLo :=
                                          rat_div_le_div_of_nonneg_right
                                            (by unfold ratSq; exact hsqLe) h2Pos
                                        exact elitist_general_blockConj P gF (P.xtVec θ) u c
                                          hKindEl hgwPos huNN
                                          (fun k hk1 hk2 => hu k (by omega) (by omega))
                                          (fun k hk1 hk2 => hc k (by omega) (by omega))
                                          h2Pos h2Le (by grind) hsum hresLe
                              · tactic => exact hPinf out0 mem hPres0 hf0
                    -- === `kd == BWEN_KIND_GROUP_SGL` (Cases 4 & 5) ===
                    ftactic =>
                      have hKindSgl : P.gKind gF = .groupSgl := by
                        have hkdNe1 : kd ≠ 1#32 := by assumption
                        have hkd0 : kd.toNat ≠ 0 := fun h => hkdNe0 (BitVec.eq_of_toNat_eq h)
                        have hkd1 : kd.toNat ≠ 1 := fun h => hkdNe1 (BitVec.eq_of_toNat_eq h)
                        unfold decodeBlockKind at hkdDec
                        cases hk : kd.toNat with
                        | zero => omega
                        | succ n =>
                          cases n with
                          | zero => omega
                          | succ m =>
                            cases m with
                            | zero => rw [hk] at hkdDec; injection hkdDec with h; exact h.symm
                            | succ _ => rw [hk] at hkdDec; cases hkdDec
                      fjoin0_same
                      · -- === Case 4: Pure Group/SGL ===
                        refine wp_loop_inv (ts := [f64, i64])
                          (fun (sqHi, j, ()) ml =>
                            g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
                            ∃ outL, OutPres out0 outL ∧
                              GrpFlat probPtr betaPtr thetaPtr outPtr
                                ps pb betaWs thetaWs outL R ml ∧
                              (f64IsFinite sqHi = true →
                                ∃ s : RVec P.p,
                                  (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                                    0 ≤ s k ∧ P.xtVec θ k - P.lamPos k ≤ s k ∧
                                    -P.xtVec θ k - P.lamNeg k ≤ s k) ∧
                                  rangeSum g0.toNat j.toNat (fun k => ratSq (s k)) ≤
                                    f64ValRat sqHi))
                          (fun (_, j, ()) _ => g1.toNat - j.toNat)
                          (fun J4 hJ4 => ?_) (fun J4 (sqHi, j, ()) ml hinv4 ih4 => ?_)
                        · sym =>
                            fsteps_nogrp
                            tactic =>
                              refine ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
                                ⟨fun _ => 0, fun _ h1 h2 => by omega, ?_⟩⟩
                              rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
                        rcases hinv4 with ⟨hjGe, hjLe, outL, hPresL, hfL, hSqInv⟩
                        have hU := hfL; unfold GrpFlat at hU
                        clear hf0 hFlatUnf0
                        sym =>
                          fsteps_nogrp
                          · fstep; fsteps_nogrp
                            ftactic =>
                              have hJpinf : ∀ outP mP, OutPres out0 outP →
                                  GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                                    outP R mP → J () mP := fun outP mP hP hfP => by
                                apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
                              clear hJ
                              have hjLt : j.toNat < g1.toNat := by assumption
                              have hjp : j.toNat < P.p := by omega
                              refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp
                                hthetaL fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
                              cases ok0
                              · sym => fsteps_nogrp; tactic => exact hJpinf out0' m0' hPres0' hf0'
                              obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
                              sym =>
                                fsteps_nogrp
                                ftactic => {
                              refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0'
                                hNormCtx hS hX fun ok out1 m1 hPres1 hf1 hok => ?_
                              have hU1 := hf1; unfold GrpFlat at hU1
                              clear hfL hU
                              cases ok
                              · sym => fsteps_nogrp; tactic => exact hJpinf out1 m1 hPres1 hf1
                              obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
                              sym =>
                                fsteps_nogrp
                                fcall hSubHi; rename_i sp hsp
                                fsteps_nogrp
                                fcall hSubHi; rename_i sn hsn
                                fsteps_nogrp
                                fjoin0_same
                                · fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
                                fsteps_nogrp
                                ftactic =>
                                  have hspF : f64IsFinite sp = true :=
                                    (f64IsFinite_iff_expMask sp).mpr (by assumption)
                                  have hsnF : f64IsFinite sn = true :=
                                    (f64IsFinite_iff_expMask sn).mpr (by assumption)
                                  fjoin_same (fun (mx1 : BitVec 64) => IvMaxSpec sp sn mx1)
                                  rotate_left
                                  · sym =>
                                      fsteps
                                      · tactic =>
                                          exact absurd (by assumption)
                                            (not_abs_gt_expMask_of_finite hspF)
                                      · tactic =>
                                          exact absurd (by assumption)
                                            (not_abs_gt_expMask_of_finite hsnF)
                                      · tactic =>
                                          exact ⟨hspF, Rat.le_refl, Rat.le_of_lt
                                            ((fcmpLeaf_eq_rat_gt hspF hsnF).mp (by assumption))⟩
                                      · tactic =>
                                          exact ⟨hsnF, f64_le_of_not_gt hspF hsnF (by assumption),
                                            Rat.le_refl⟩
                                  rename_i hmx1
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      fjoin_same (fun (sj : BitVec 64) => IvMaxSpec 0#64 mx1 sj)
                                      rotate_left
                                      · sym =>
                                          fsteps
                                          · tactic =>
                                              exact absurd (by assumption)
                                                (not_abs_gt_expMask_of_finite hmx1.1)
                                          · tactic =>
                                              exact ⟨f64IsFinite_zero, Rat.le_refl, Rat.le_of_lt
                                                ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp
                                                  (by assumption))⟩
                                          · tactic =>
                                              exact ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero
                                                hmx1.1 (by assumption), Rat.le_refl⟩
                                      rename_i hsj
                                      sym =>
                                        fsteps_nogrp
                                        fcall hMulHi; rename_i sqj hSqj
                                        fsteps_nogrp
                                        fcall hAddHi; rename_i sqHi' hAdd
                                        fsteps_nogrp
                                        · tactic =>
                                            have hj1 := bv64_add1_toNat j
                                              (by unfold bwenMaxDim at hpM; omega)
                                            rw [hj1]; omega
                                        · tactic =>
                                            have hj1 := bv64_add1_toNat j
                                              (by unfold bwenMaxDim at hpM; omega)
                                            have hCj :=
                                              hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                ⟨j.toNat, hjp⟩
                                            have hspLe := (hsp hspF).2.2
                                            have hsnLe := (hsn hsnF).2.2
                                            have h0Le : (0 : Rat) ≤ f64ValRat sj := by
                                              have := hsj.2.1; rwa [f64ValRat_zero] at this
                                            rw [getElem_eq_getD pb.lpWs 0#64 (by omega) rfl,
                                              hCj.2.1] at hspLe
                                            rw [getElem_eq_getD pb.lnWs 0#64 (by omega) rfl,
                                              hCj.2.2.2.1, f64ValRat_neg] at hsnLe
                                            refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                                              out1, hPres1, hf1, ?_⟩
                                            rw [hj1]
                                            have := hmx1.2.1; have := hmx1.2.2; have := hsj.2.2
                                            dsimp only [θ] at hloLe hhiGe ⊢
                                            exact sq_sum_step hjGe hjp hSqInv
                                              ⟨h0Le, by grind, by grind⟩ hSqj hAdd
                                }
                          · -- Loop 4 exit (`j = g1`)
                            fsteps_nogrp
                            fcall hSqrtHi; rename_i normHi hNorm
                            fsteps_nogrp
                            fjoin0_same
                            · fsteps_nogrp; tactic => exact hPinf outL _ hPresL hfL
                            fsteps_nogrp
                            tactic =>
                              have hjEq : j.toNat = g1.toNat := by omega
                              refine hQflat 0#64 outL _ hPresL hfL fun _ => ?_
                              have hnF : f64IsFinite normHi = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hnLe : f64ValRat normHi ≤ f64ValRat gw :=
                                (fcmpLeaf_eq_rat_le hnF hgwF).mp (by assumption)
                              obtain ⟨hsqF, _, hnNN, hsqLe⟩ := hNorm hnF
                              obtain ⟨s, hs, hsum⟩ := hSqInv hsqF
                              rw [hg0Eq, hjEq, hg1Eq] at hsum
                              rw [hgwV] at hnLe
                              exact groupSgl_pure_blockConj P gF (P.xtVec θ) s hKindSgl
                                (fun k hk1 hk2 => hs k (by omega) (by omega)) hsum hnNN hsqLe hnLe
                      -- === Case 5: General Group/SGL (`betaPtr ≠ 0#64`) ===
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hbetaNe : betaPtr ≠ 0#64 := by assumption
                          have hbetaLen : betaWs.length = P.p := hbetaL hbetaNe
                          -- Loop 5.0: heuristic `bnorm2 += beta[j] * beta[j]`
                          refine wp_loop_inv_same (ts := [f64, i64])
                            (fun (_, j, ()) => j.toNat ≤ g1.toNat)
                            (fun (_, j, ()) => g1.toNat - j.toNat)
                            (fun J50 hJ50 => ?_) (fun J50 (bnorm2, j, ()) hj50Le ih50 => ?_)
                          · sym => fsteps_nogrp; tactic => exact hg01
                          have hU50 := hf0; unfold GrpFlat at hU50
                          simp only [hbetaNe, ↓reduceIte] at hU50
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                rw [hj1]; omega
                            · tactic =>
                                have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                rw [hj1]; omega
                            -- Exit Loop 5.0: `use_beta_dir = (bnorm2 > 0.0)`, join before Loop 12
                            ftactic =>
                              fjoin (fun (jJ, scaleJ, _) mJ =>
                                Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
                                  betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) scaleJ mJ)
                              · -- Body of Case 5 join: Final Loop 12 (`h2_hi`)
                                rename_i mJ hJ5
                                rcases hJ5 with ⟨outJ, u, hPresJ, hfJ, huNorm, huFalse, huTrue⟩
                                clear hf0 hFlatUnf0 hU50
                                refine wp_loop_inv (ts := [i64, f64])
                                  (fun (jF, h2Hi, ()) ml =>
                                    g0.toNat ≤ jF.toNat ∧ jF.toNat ≤ g1.toNat ∧
                                    ∃ outL, OutPres out0 outL ∧
                                      GrpFlat probPtr betaPtr thetaPtr outPtr
                                        ps pb betaWs thetaWs outL R ml ∧
                                      (f64IsFinite h2Hi = true →
                                        ∃ c : RVec P.p,
                                          (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jF.toNat →
                                            ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                                              (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
                                          rangeSum g0.toNat jF.toNat c ≤ f64ValRat h2Hi))
                                  (fun (jF, _, ()) _ => g1.toNat - jF.toNat)
                                  (fun J12 hJ12 => ?_)
                                  (fun J12 (jF, h2Hi, ()) ml hinv12 ih12 => ?_)
                                · sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      refine ⟨Nat.le_refl _, hg01, outJ, hPresJ, hfJ, fun _ =>
                                        ⟨fun _ => 0, fun _ h1 h2 => by omega, ?_⟩⟩
                                      rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
                                rcases hinv12 with ⟨hjGe, hjLe, outL, hPresL, hfL, hH2Inv⟩
                                have hU := hfL; unfold GrpFlat at hU
                                simp only [hbetaNe, ↓reduceIte] at hU
                                clear hfJ
                                sym =>
                                  fsteps_nogrp
                                  · fstep; fsteps_nogrp
                                    ftactic =>
                                      have hJpinf : ∀ outP mP, OutPres out0 outP →
                                          GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs
                                            thetaWs outP R mP → J () mP := fun outP mP hP hfP => by
                                        apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
                                      clear hJ
                                      have hjLt : jF.toNat < g1.toNat := by assumption
                                      have hjp : jF.toNat < P.p := by omega
                                      refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal
                                        hjp hthetaL fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
                                      cases ok0
                                      · sym =>
                                          fsteps_nogrp; tactic => exact hJpinf out0' m0' hPres0' hf0'
                                      obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => {
                                      refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0'
                                        hNormCtx hS hX fun ok out1 m1 hPres1 hf1 hok => ?_
                                      have hU1 := hf1; unfold GrpFlat at hU1
                                      simp only [hbetaNe, ↓reduceIte] at hU1
                                      clear hfL hU
                                      cases ok
                                      · sym =>
                                          fsteps_nogrp
                                          tactic => exact hJpinf out1 m1 hPres1 hf1
                                      obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          fjoin_same (fun (uj : BitVec 64) =>
                                            f64IsFinite uj = true →
                                              f64ValRat uj = u ⟨jF.toNat, hjp⟩)
                                          rotate_left
                                          · sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  intro hujF
                                                  have hRel : floatResultRel .d
                                                      (UnpackedFloat.mul .binary64
                                                        (unpackFloat .d scaleJ)
                                                        (unpackFloat .d
                                                          (betaWs[jF.toNat]'(by omega))))
                                                      r := by assumption
                                                  rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]
                                                    at hRel
                                                  exact huTrue (by assumption) ⟨jF.toNat, hjp⟩
                                                    (by dsimp only; omega) (by dsimp only; omega)
                                                    r hRel hujF
                                              · tactic =>
                                                  intro _
                                                  rw [f64ValRat_zero',
                                                    huFalse (by assumption) ⟨jF.toNat, hjp⟩
                                                      (by dsimp only; omega)
                                                      (by dsimp only; omega)]
                                          rename_i hujEq
                                          sym =>
                                            fsteps_nogrp
                                            fcall hSubLo; rename_i wLo hwLo
                                            fsteps_nogrp
                                            fcall hSubHi; rename_i wHi hwHi
                                            fsteps_nogrp
                                            ftactic =>
                                              refine coord_conj_grp_wp hCoord rfl hf1 hVal hjp
                                                fun cj hcj => ?_
                                              sym =>
                                                fsteps_nogrp
                                                · fcall hAddHi; rename_i h2Hi' hAdd
                                                  fsteps_nogrp
                                                  · tactic =>
                                                      have hj1 := bv64_add1_toNat jF
                                                        (by unfold bwenMaxDim at hpM; omega)
                                                      rw [hj1]; omega
                                                  · tactic =>
                                                      have hj1 := bv64_add1_toNat jF
                                                        (by unfold bwenMaxDim at hpM; omega)
                                                      have hcjF : f64IsFinite cj = true :=
                                                        (f64IsFinite_iff_expMask _).mpr
                                                          (by assumption)
                                                      obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
                                                      obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
                                                      obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                                                      have huE := hujEq hujF
                                                      refine ⟨by rw [hj1]; omega,
                                                        by rw [hj1]; omega, out1, hPres1, hf1, ?_⟩
                                                      rw [hj1]
                                                      exact coord_sum_step (v := fun k =>
                                                          P.xtVec θ k - u k)
                                                        hjGe hjp hH2Inv (fun z hlo hhi =>
                                                          hcjBd (P.xtVec θ ⟨jF.toNat, hjp⟩ -
                                                            u ⟨jF.toNat, hjp⟩) z
                                                            (huE ▸ rat_sub_bracket_lo hwLoLe hloLe)
                                                            (huE ▸ rat_sub_bracket_hi hwHiGe hhiGe)
                                                            hlo hhi)
                                                        hAdd
                                                · tactic => exact hPinf out1 m1 hPres1 hf1
                                        }
                                  · tactic =>
                                      have hjEq : jF.toNat = g1.toNat := by omega
                                      refine hQflat h2Hi outL _ hPresL hfL fun hfH => ?_
                                      obtain ⟨c, hc, hsum⟩ := hH2Inv hfH
                                      rw [hg0Eq, hjEq, hg1Eq] at hsum
                                      exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c
                                        hKindSgl huNorm
                                        (fun k hk1 hk2 => hc k (by omega) (by omega)) hsum
                              · -- Entry of Case 5 join: `if (use_beta_dir) ... else ...`
                                sym =>
                                  fsteps_nogrp
                                  · -- === Case 5a: `use_beta_dir = true` ===
                                    fjoin_same
                                    · -- After `scale = (bnorm > 0) ? (gw / bnorm) : 0.0`
                                      fsteps_nogrp
                                      -- Break join for `while (tries < 6u)`
                                      fjoin_same
                                      · -- After `while (tries < 6u)`: Loop 5a.3 (`usq_chk`)
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i jB scaleB triesB
                                          refine wp_loop_inv_same (ts := [i64, f64])
                                            (fun (jC, usqChk, ()) =>
                                              g0.toNat ≤ jC.toNat ∧ jC.toNat ≤ g1.toNat ∧
                                              (f64IsFinite usqChk = true →
                                                rangeSum g0.toNat jC.toNat (fun k : Fin P.p =>
                                                  ratSq (f64ValRat
                                                    (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤
                                                  f64ValRat usqChk))
                                            (fun (jC, _, ()) => g1.toNat - jC.toNat)
                                            (fun Jc hJc => ?_)
                                            (fun Jc (jC, usqChk, ()) hinvC ihC => ?_)
                                          · sym =>
                                              fsteps_nogrp
                                              tactic =>
                                                refine ⟨Nat.le_refl _, hg01, fun _ => ?_⟩
                                                rw [rangeSum_empty, f64ValRat_zero']
                                                exact Rat.le_refl
                                          rcases hinvC with ⟨hjGe, hjLe, hUsqInv⟩
                                          sym =>
                                            fsteps_nogrp
                                            · fcall hMulHi; rename_i usqj hMul
                                              fsteps_nogrp
                                              fcall hAddHi; rename_i usqChk' hAdd
                                              fsteps_nogrp
                                              · tactic =>
                                                  have hj1 := bv64_add1_toNat jC
                                                    (by unfold bwenMaxDim at hpM; omega)
                                                  rw [hj1]; omega
                                              · tactic =>
                                                  have hjLt : jC.toNat < g1.toNat := by assumption
                                                  have hjp : jC.toNat < P.p := by omega
                                                  have hj1 := bv64_add1_toNat jC
                                                    (by unfold bwenMaxDim at hpM; omega)
                                                  have hRel : floatResultRel .d
                                                      (UnpackedFloat.mul .binary64
                                                        (unpackFloat .d scaleB)
                                                        (unpackFloat .d
                                                          (betaWs[jC.toNat]'(by omega))))
                                                      r := by assumption
                                                  rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]
                                                    at hRel
                                                  refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                                                    ?_⟩
                                                  rw [hj1]
                                                  exact beta_dir_usq_step hjGe hjp hUsqInv hRel
                                                    hMul hAdd
                                            · -- Exit Loop 5a.3 (`jC = g1`): `unorm_chk`
                                              fcall hSqrtHi; rename_i unormChk hSqrt
                                              fsteps_nogrp
                                              fjoin_same (fun (scaleOut : BitVec 64) =>
                                                Case5JoinInv probPtr betaPtr thetaPtr outPtr
                                                  ps pb P gF betaWs thetaWs out0 R true scaleOut
                                                  mem)
                                              · fsteps_nogrp
                                                tactic =>
                                                  have hT : fcmpLeaf .gt .d bnorm2 0#64 = true :=
                                                    by assumption
                                                  rw [hT]; exact by assumption
                                              · fsteps
                                                · tactic =>
                                                    have hjEq : jC.toNat = g1.toNat := by omega
                                                    have hunF : f64IsFinite unormChk = true :=
                                                      (f64IsFinite_iff_expMask _).mpr
                                                        (by assumption)
                                                    have hunLe :
                                                        f64ValRat unormChk ≤ P.gWeight gF := by
                                                      rw [← hgwV]
                                                      exact (fcmpLeaf_eq_rat_le hunF hgwF).mp
                                                        (by assumption)
                                                    rw [hg0Eq, hjEq, hg1Eq] at hUsqInv
                                                    exact case5_join_beta_ok hPres0 hf0 hUsqInv
                                                      hSqrt hunF hunLe
                                                · tactic => exact case5_join_zero true hPres0 hf0
                                                · tactic => exact case5_join_zero true hPres0 hf0
                                      · -- `while (tries < 6u)` heuristic refinement loop
                                        ftactic =>
                                          refine wp_loop_inv_same (ts := [i64, f64, i32])
                                            (fun (_, _, tries, ()) => tries.toNat ≤ 6)
                                            (fun (_, _, tries, ()) => 6 - tries.toNat)
                                            (fun Jtr hJtr => ?_)
                                            (fun Jtr (jT, scaleT, tries, ()) htrLe ihtr => ?_)
                                          · sym => fsteps_nogrp; tactic => decide
                                          sym =>
                                            fsteps_nogrp
                                            · -- `tries < 6u`: inner `while (j < g1)` (`usq_hi`)
                                              ftactic =>
                                                refine wp_loop_inv_same (ts := [i64, f64])
                                                  (fun (jI, _, ()) => jI.toNat ≤ g1.toNat)
                                                  (fun (jI, _, ()) => g1.toNat - jI.toNat)
                                                  (fun Ji hJi => ?_)
                                                  (fun Ji (jI, usqI, ()) hjILe ihI => ?_)
                                                · sym => fsteps_nogrp; tactic => exact hg01
                                                sym =>
                                                  fsteps_nogrp
                                                  · fcall hMulHi
                                                    fsteps_nogrp
                                                    fcall hAddHi
                                                    fsteps_nogrp
                                                    · tactic =>
                                                        have hj1 := bv64_add1_toNat jI
                                                          (by unfold bwenMaxDim at hpM; omega)
                                                        rw [hj1]; omega
                                                    · tactic =>
                                                        have hj1 := bv64_add1_toNat jI
                                                          (by unfold bwenMaxDim at hpM; omega)
                                                        rw [hj1]; omega
                                                  · fcall hSqrtHi
                                                    fsteps_nogrp
                                                    fjoin0_same
                                                    · fsteps_nogrp
                                                      fcall hDivLo
                                                      fsteps_nogrp
                                                      fcall hMulLo
                                                      fsteps_nogrp
                                                      fcall hDn
                                                      fsteps_nogrp
                                                      · tactic =>
                                                          have htLt : tries.toNat < 6 := by
                                                            assumption
                                                          have ht1 : (tries + 1).toNat =
                                                              tries.toNat + 1 := by bv_omega
                                                          rw [ht1]; omega
                                                      · tactic =>
                                                          have htLt : tries.toNat < 6 := by
                                                            assumption
                                                          have ht1 : (tries + 1).toNat =
                                                              tries.toNat + 1 := by bv_omega
                                                          rw [ht1]; omega
                                                    · fsteps_nogrp
                                    · fsteps
                                  · -- === Case 5b: `use_beta_dir = false` ===
                                    ftactic =>
                                      have hF : fcmpLeaf .gt .d bnorm2 0#64 = false := by assumption
                                      -- Loop 5b.1: heuristic `sm_sq`
                                      refine wp_loop_inv (ts := [i64, f64])
                                        (fun (jS, _, ()) ml => jS.toNat ≤ g1.toNat ∧
                                          ∃ outL, OutPres out0 outL ∧
                                            GrpFlat probPtr betaPtr thetaPtr outPtr
                                              ps pb betaWs thetaWs outL R ml)
                                        (fun (jS, _, ()) _ => g1.toNat - jS.toNat)
                                        (fun Js hJs => ?_)
                                        (fun Js (jS, smSq, ()) ml hinvS ihS => ?_)
                                      · sym =>
                                          fsteps_nogrp
                                          tactic => exact ⟨hg01, out0, hPres0, hf0⟩
                                      rcases hinvS with ⟨hjSLe, outL, hPresL, hfL⟩
                                      have hU := hfL; unfold GrpFlat at hU
                                      simp only [hbetaNe, ↓reduceIte] at hU
                                      clear hf0 hFlatUnf0 hU50
                                      sym =>
                                        fsteps_nogrp
                                        · fstep; fsteps_nogrp
                                          ftactic =>
                                            have hJpinf : ∀ outP mP, OutPres out0 outP →
                                                GrpFlat probPtr betaPtr thetaPtr outPtr ps pb
                                                  betaWs thetaWs outP R mP → J () mP :=
                                              fun outP mP hP hfP => by
                                                apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
                                            clear hJ
                                            have hjLt : jS.toNat < g1.toNat := by assumption
                                            have hjp : jS.toNat < P.p := by omega
                                            refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL
                                              hVal hjp hthetaL fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
                                            cases ok0
                                            · sym =>
                                                fsteps_nogrp
                                                tactic => exact hJpinf out0' m0' hPres0' hf0'
                                            obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => {
                                            refine iv_norm_enclose_grp_wp hEncPair hjp rfl
                                              hPres0' hf0' hNormCtx hS hX
                                              fun ok out1 m1 hPres1 hf1 _ => ?_
                                            have hU1 := hf1; unfold GrpFlat at hU1
                                            simp only [hbetaNe, ↓reduceIte] at hU1
                                            clear hfL hU
                                            cases ok
                                            · sym =>
                                                fsteps_nogrp
                                                tactic => exact hJpinf out1 m1 hPres1 hf1
                                            sym =>
                                              fsteps_nogrp
                                              fjoin_same
                                              · fsteps_nogrp
                                                fcall hMulHi
                                                fsteps_nogrp
                                                fcall hAddHi
                                                fsteps_nogrp
                                                · tactic =>
                                                    have hj1 := bv64_add1_toNat jS
                                                      (by unfold bwenMaxDim at hpM; omega)
                                                    rw [hj1]; omega
                                                · tactic =>
                                                    have hj1 := bv64_add1_toNat jS
                                                      (by unfold bwenMaxDim at hpM; omega)
                                                    exact ⟨by rw [hj1]; omega, out1, hPres1, hf1⟩
                                              · fsteps
                                              }
                                        · -- Exit Loop 5b.1: `sm_norm = f64_sqrt_hi(sm_sq)`
                                          fcall hSqrtHi
                                          fsteps_nogrp
                                          -- Join after `if (iv_is_finite(sm_norm) && sm_norm > 0)`
                                          fjoin (fun (_, scaleOut, _) mOut =>
                                            Case5JoinInv probPtr betaPtr thetaPtr outPtr
                                              ps pb P gF betaWs thetaWs out0 R false scaleOut mOut)
                                          · fsteps_nogrp
                                            tactic => rw [hF]; exact by assumption
                                          · fsteps_nogrp
                                            · -- `iv_is_finite(sm_norm) && sm_norm > 0.0`
                                              fjoin_same
                                              · -- After `scale = ...`: Fused Loop 5b.2
                                                fsteps_nogrp
                                                ftactic =>
                                                  rename_i scaleS
                                                  refine wp_loop_inv (ts := [i64, f64, f64])
                                                    (fun (jT, usqT, h2T, ()) ml2 =>
                                                      g0.toNat ≤ jT.toNat ∧ jT.toNat ≤ g1.toNat ∧
                                                      ∃ out2, OutPres out0 out2 ∧
                                                        GrpFlat probPtr betaPtr thetaPtr outPtr
                                                          ps pb betaWs thetaWs out2 R ml2 ∧
                                                        (f64IsFinite usqT = true →
                                                          f64IsFinite h2T = true →
                                                          ∃ u c : RVec P.p,
                                                            rangeSum g0.toNat jT.toNat
                                                              (fun k => ratSq (u k)) ≤
                                                              f64ValRat usqT ∧
                                                            (∀ k : Fin P.p,
                                                              g0.toNat ≤ k.val → k.val < jT.toNat →
                                                              ∀ z, loSat (P.lo k) z →
                                                                hiSat (P.hi k) z →
                                                                (P.xtVec θ k - u k) * z ≤
                                                                  P.penCoord k z + c k) ∧
                                                            rangeSum g0.toNat jT.toNat c ≤
                                                              f64ValRat h2T))
                                                    (fun (jT, _, _, ()) _ => g1.toNat - jT.toNat)
                                                    (fun Jt hJt => ?_)
                                                    (fun Jt (jT, usqT, h2T, ()) ml2 hinvT ihT => ?_)
                                                  · sym =>
                                                      fsteps_nogrp
                                                      tactic =>
                                                        refine ⟨Nat.le_refl _, hg01, outL, hPresL,
                                                          hfL, fun _ _ =>
                                                            ⟨fun _ => 0, fun _ => 0, ?_,
                                                              fun _ h1 h2 => by omega, ?_⟩⟩
                                                        · rw [rangeSum_empty, f64ValRat_zero']
                                                          exact Rat.le_refl
                                                        · rw [rangeSum_empty, f64ValRat_zero']
                                                          exact Rat.le_refl
                                                  rcases hinvT with
                                                    ⟨hjGe, hjLe, out2, hPres2, hf2, hFusedInv⟩
                                                  have hU2 := hf2; unfold GrpFlat at hU2
                                                  simp only [hbetaNe, ↓reduceIte] at hU2
                                                  clear hfL hU
                                                  sym =>
                                                    fsteps_nogrp
                                                    · fstep; fsteps_nogrp
                                                      ftactic =>
                                                        have hJpinf : ∀ outP mP, OutPres out0 outP →
                                                            GrpFlat probPtr betaPtr thetaPtr outPtr
                                                              ps pb betaWs thetaWs outP R mP →
                                                            J () mP := fun outP mP hP hfP => by
                                                          apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
                                                        clear hJ
                                                        have hjLt : jT.toNat < g1.toNat := by
                                                          assumption
                                                        have hjp : jT.toNat < P.p := by omega
                                                        refine iv_dot_and_norm_grp_wp hDotNorm rfl
                                                          hPres2 hf2 hVal hjp hthetaL
                                                          fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
                                                        cases ok0
                                                        · sym =>
                                                            fsteps_nogrp
                                                            tactic => exact hJpinf out0' m0' hPres0' hf0'
                                                        obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic => {
                                                        refine iv_norm_enclose_grp_wp hEncPair
                                                          hjp rfl hPres0' hf0' hNormCtx hS hX
                                                          fun ok out3 m3 hPres3 hf3 hok => ?_
                                                        have hU3 := hf3; unfold GrpFlat at hU3
                                                        simp only [hbetaNe, ↓reduceIte] at hU3
                                                        clear hf2 hU2
                                                        cases ok
                                                        · sym =>
                                                            fsteps_nogrp
                                                            tactic =>
                                                              exact hJpinf out3 m3 hPres3 hf3
                                                        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
                                                        sym =>
                                                          fsteps_nogrp
                                                          fjoin_same
                                                          · fsteps_nogrp
                                                            fcall hMulHi; rename_i usqj hMulU
                                                            fsteps_nogrp
                                                            fcall hAddHi; rename_i usqT' hAddU
                                                            fsteps_nogrp
                                                            fcall hSubLo; rename_i wLo hwLo
                                                            fsteps_nogrp
                                                            fcall hSubHi; rename_i wHi hwHi
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              refine coord_conj_grp_wp hCoord rfl
                                                                hf3 hVal hjp fun cj hcj => ?_
                                                              sym =>
                                                                fsteps_nogrp
                                                                fcall hAddHi; rename_i h2T' hAddH
                                                                fsteps_nogrp
                                                                · tactic =>
                                                                    have hj1 := bv64_add1_toNat jT
                                                                      (by unfold bwenMaxDim at hpM;
                                                                          omega)
                                                                    rw [hj1]; omega
                                                                · tactic =>
                                                                    have hj1 := bv64_add1_toNat jT
                                                                      (by unfold bwenMaxDim at hpM;
                                                                          omega)
                                                                    refine ⟨by rw [hj1]; omega,
                                                                      by rw [hj1]; omega,
                                                                      out3, hPres3, hf3, ?_⟩
                                                                    rw [hj1]
                                                                    exact fused_sgl_step hjGe hjp
                                                                      hFusedInv hMulU hAddU
                                                                      (fun hcjF z hlo hhi => by
                                                                        obtain ⟨hwLoF, hwHiF,
                                                                            hcjBd⟩ := hcj hcjF
                                                                        obtain ⟨_, _, hwLoLe⟩ :=
                                                                          hwLo hwLoF
                                                                        obtain ⟨_, _, hwHiGe⟩ :=
                                                                          hwHi hwHiF
                                                                        exact hcjBd _ z
                                                                          (rat_sub_bracket_lo
                                                                            hwLoLe hloLe)
                                                                          (rat_sub_bracket_hi
                                                                            hwHiGe hhiGe)
                                                                          hlo hhi) hAddH
                                                          · fsteps
                                                          }
                                                    · -- Exit Loop 5b.2 (`jT = g1`): `unorm_chk`
                                                      fcall hSqrtHi; rename_i unormChk hSqrt
                                                      fsteps_nogrp
                                                      · -- `iv_is_finite(unorm_chk) && <= gw`
                                                        fsteps
                                                        · tactic =>
                                                            have hjEq : jT.toNat = g1.toNat := by
                                                              omega
                                                            refine hQflat h2T out2 _ hPres2 hf2
                                                              fun hh2F => ?_
                                                            have hunF :
                                                                f64IsFinite unormChk = true :=
                                                              (f64IsFinite_iff_expMask _).mpr
                                                                (by assumption)
                                                            have hunLe :
                                                                f64ValRat unormChk ≤ P.gWeight gF :=
                                                              by
                                                                rw [← hgwV]
                                                                exact (fcmpLeaf_eq_rat_le hunF
                                                                  hgwF).mp (by assumption)
                                                            obtain ⟨husqF, _, hunNN, husqLe⟩ :=
                                                              hSqrt hunF
                                                            obtain ⟨u, c, husq, hc, hsum⟩ :=
                                                              hFusedInv husqF hh2F
                                                            rw [hg0Eq, hjEq, hg1Eq] at husq hsum
                                                            have hsqGw :=
                                                              ratSq_le_of_le_nonneg hunNN hunLe
                                                            exact groupSgl_infconv_blockConj P gF
                                                              (P.xtVec θ) u c hKindSgl
                                                              (Rat.le_trans husq
                                                                (Rat.le_trans husqLe hsqGw))
                                                              (fun k hk1 hk2 =>
                                                                hc k (by omega) (by omega)) hsum
                                                        · tactic => exact hPinf out2 _ hPres2 hf2
                                                      · tactic =>
                                                          exact case5_join_zero false hPres2 hf2
                                                      · tactic =>
                                                          exact case5_join_zero false hPres2 hf2
                                              · fsteps_nogrp
                                                fcall hDivLo
                                                fsteps_nogrp
                                                fcall hDn
                                                fsteps
                                            · tactic => exact case5_join_zero false hPresL hfL
                                            · tactic => exact case5_join_zero false hPresL hfL
          · -- Entry for `gw`
            fsteps_nogrp
            · tactic =>
                have h0 : ps.nGroups = 0#64 := by assumption
                exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero', (hgkE.1 h0).2]⟩
            · ftactic =>
                have hne : ps.nGroups ≠ 0#64 := by assumption
                have hPos := grpFlat_split_grp_pos hf0 hne
                have ⟨_, hgwL, _, hgwF, hgwV⟩ := hgkE.2 hne
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hge := getElem_eq_getD pb.gWws 0#64 (by omega) rfl
                    rw [hge]; exact ⟨hgwF, hgwV⟩
        · -- Entry for `kd`
          fsteps_nogrp
          · tactic =>
              have h0 : ps.nGroups = 0#64 := by assumption
              rw [(hgkE.1 h0).1]; rfl
          · ftactic =>
              have hne : ps.nGroups ≠ 0#64 := by assumption
              have hPos := grpFlat_split_grp_pos hf0 hne
              have ⟨hgkL, _, hgkD, _, _⟩ := hgkE.2 hne
              sym =>
                fsteps_nogrp
                tactic =>
                  have hge := getElem_eq_getD pb.gKindWs 0#32 (by omega) rfl
                  rw [hge]; exact hgkD
      · -- Entry for `g1`
        fsteps_nogrp
        · tactic =>
            have h0 : ps.nGroups = 0#64 := by assumption
            exact (hg1E.1 h0).symm
        · ftactic =>
            have hne : ps.nGroups ≠ 0#64 := by assumption
            have hPos := grpFlat_split_grp_pos hf0 hne
            have ⟨hgpL, hgpV⟩ := hg1E.2 hne
            have hPpos := valid_ng_pos hVal hne
            have hgl := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
            have hg1N : (g + 1#64).toNat = g.toNat + 1 :=
              bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
            sym =>
              fsteps_nogrp
              tactic =>
                rw [setWidth64_toNat_32]
                have hge := getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                rw [hge]; exact hgpV
    · -- Entry for `g0`
      fsteps_nogrp
      · tactic =>
          have h0 : ps.nGroups = 0#64 := by assumption
          exact (hg0E.1 h0).symm
      · ftactic =>
          have hne : ps.nGroups ≠ 0#64 := by assumption
          have hPos := grpFlat_split_grp_pos hf0 hne
          have ⟨hgpL, hgpV⟩ := hg0E.2 hne
          sym =>
            fsteps_nogrp
            tactic =>
              rw [setWidth64_toNat_32]
              have hge := getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
              rw [hge]; exact hgpV

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
