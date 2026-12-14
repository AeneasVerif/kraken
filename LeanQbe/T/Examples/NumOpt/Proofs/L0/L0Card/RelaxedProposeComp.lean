/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeTailComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafNudgeMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedProposeComp`: Support-`K` & `ρ = 0` Leaf-CCD Propose WP (`<= std3`)

Proves `bwen_l0_card_node_propose_k_comp_wp` against `bwenL0CardNodeProposeKCompSpec` for BOTH:
1. **Regime 1 (`ρ > 0` Support-`K`):** `l0LeafECycK`,
  `bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)`,
   `l0CardStopGapK`, ZERO ambient `p` for `.atMost K`!
2. **Regime 2 (`ρ = 0` Pure BSS under `RestrictedStrongConvex P K μK`):** `l0CardRscECyc`,
   `rscCycleFactorQ K μK (l0CardRscLMax n M_X)`, `l0CardRscStopSubopt`, ZERO `1 / ρMin`,
   ZERO `βstar` existence!

Reuses `propC_leaf_ref_wp`, `propC_coord_gen_wp`, and `propC_tail_k_wp` verbatim (zero duplication,
`<= std3`, zero `sorry`, zero `maxHeartbeats`, zero legacy tactics).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedProposeComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeTailComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedPolyKMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedRscMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: Drift, Support Count, & Generic Geometric Step (`<= std3`) -/

private theorem l0CardDriftK_zero (K : Nat) (M_y M_X M_β : Rat) :
    l0CardDriftK K 0 M_y M_X M_β = l0LeafDeltaR0K K M_y M_X M_β := by
  unfold l0CardDriftK; rw [ratPow_zero]; grind

private theorem l0CardDriftK_mono (K t : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) :
    l0CardDriftK K t M_y M_X M_β ≤ l0CardDriftK K (t + 1) M_y M_X M_β := by
  unfold l0CardDriftK; rw [ratPow_succ, Rat.natCast_add]
  have hpNN : 0 ≤ ratPow (1 + u64) t := ratPow_nonneg (by have := u64_pos; grind) t
  have h1u : (1 : Rat) ≤ 1 + u64 := by have := u64_pos; grind
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hd0 := l0LeafDeltaR0K_nonneg K hMy hMX hMβ
  have hstepNN : 0 ≤ 8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hmr
    have := eta64_pos; grind
  have hinnerNN : 0 ≤ l0LeafDeltaR0K K M_y M_X M_β + (t : Rat) * (8 * u64 *
    l0LeafMrK K M_y M_X M_β + 2 * eta64) := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := t)) hstepNN; grind
  have h1 := Rat.mul_le_mul_of_nonneg_left (by grind :
    l0LeafDeltaR0K K M_y M_X M_β + (t : Rat) * (8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64) ≤
    l0LeafDeltaR0K K M_y M_X M_β + ((t : Rat) + 1) * (8 * u64 * l0LeafMrK K M_y M_X M_β + 2 *
      eta64)) hpNN
  have h2 := Rat.mul_le_mul_of_nonneg_right h1u (Rat.mul_nonneg hpNN (by grind :
    0 ≤ l0LeafDeltaR0K K M_y M_X M_β + ((t : Rat) + 1) * (8 * u64 * l0LeafMrK K M_y M_X M_β + 2 *
      eta64)))
  grind

private theorem leafBoxFeas_supportCount_le {n p K : Nat} (P : L0BwenProb n p)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β : RVec p} (hβ : (leafBwenProb P a).BoxFeas β) :
    supportCount β ≤ K := by
  have hS := leafBoxFeas_supportedOn P a hleaf hβ
  refine Nat.le_trans (finCount_le fun j hj => ?_) hcard
  cases ha : a j with
  | fixed1 => rfl
  | undec => exact absurd ha (hleaf j)
  | fixed0 =>
    have h0 := hS j (by unfold leafSupportMask; rw [ha]; rfl); simp [h0] at hj

private theorem geom_step_gen {q H0 eCyc d0 d1 : Rat} {sw : Nat}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h0 : d0 ≤ ratPow q sw * H0 + eCyc / (1 - q))
    (h1 : d1 ≤ q * d0 + eCyc) :
    d1 ≤ ratPow q (sw + 1) * H0 + eCyc / (1 - q) := by
  have hm := Rat.mul_le_mul_of_nonneg_left h0 hq0
  have hne : 1 - q ≠ 0 := by grind
  have heq : q * (eCyc / (1 - q)) + eCyc = eCyc / (1 - q) := by grind
  rw [ratPow_succ]; grind

private theorem l0LeafECycK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ ρMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hρPos : 0 < ρMin) :
    0 ≤ l0LeafECycK n K M_X M_y M_β M_lam M_ρ ρMin := by
  unfold l0LeafECycK
  have hεc := l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := M_lam) hMX hMy hMβ hMρ hρPos
  have hεc2 := ratSq_nonneg (l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin)
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hcMax : 0 ≤ l0LeafCMax n M_X M_ρ := by
    unfold l0LeafCMax
    exact Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg M_X)) hMρ
  have hG1 : 0 ≤ (n : Rat) * M_X * l0LeafMrK K M_y M_X M_β + M_lam + M_ρ * M_β :=
    Rat.add_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hMX) hmr) hMlam)
      (Rat.mul_nonneg hMρ hMβ)
  have heStep : 0 ≤ (l0LeafCMax n M_X M_ρ / 2) *
      ratSq (l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin) +
      ((n : Rat) * M_X * l0LeafMrK K M_y M_X M_β + M_lam + M_ρ * M_β) *
        l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin :=
    Rat.add_nonneg
      (Rat.mul_nonneg (rat_div_nonneg hcMax (by decide : (0 : Rat) < 2)) hεc2)
      (Rat.mul_nonneg hG1 hεc)
  have hePath : 0 ≤ (K : Rat) * ((4 / ρMin) *
      ((l0LeafCMax n M_X M_ρ / 2) * ratSq (l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin) +
        ((n : Rat) * M_X * l0LeafMrK K M_y M_X M_β + M_lam + M_ρ * M_β) *
          l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin) +
      2 * ratSq (l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin)) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos) heStep)
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hεc2))
  have hkn : 0 ≤ (K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2 :=
    rat_div_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg M_X))
      hMρ)) (by decide : (0 : Rat) < 2)
  have h1c : 0 < 1 + bwenCycleRatioC K ρMin (l0LeafLipK n K M_X) := by
    have hsq := ratSq_nonneg (l0LeafLipK n K M_X)
    have hden : 0 < ratSq ρMin := by unfold ratSq; exact rat_mul_pos hρPos hρPos
    unfold bwenCycleRatioC
    have := rat_div_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := K))) hsq) hden
    grind
  refine rat_div_nonneg ?_ h1c
  exact Rat.add_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg hkn hεc2)
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hG1) hεc))
    (Rat.mul_nonneg
      (rat_div_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg (l0LeafLipK n K M_X))) hρPos)
      (Rat.add_nonneg hePath
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) Rat.natCast_nonneg) hεc2)))

private theorem l0CardRscECyc_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ μK : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hμPos : 0 < μK) :
    0 ≤ l0CardRscECyc n K M_X M_y M_β M_lam M_ρ μK := by
  unfold l0CardRscECyc
  have hεc := l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := M_lam) hMX hMy hMβ hMρ hμPos
  have hεc2 := ratSq_nonneg (l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK)
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hcMax : 0 ≤ l0LeafCMax n M_X M_ρ := by
    unfold l0LeafCMax
    exact Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg M_X)) hMρ
  have hG1 : 0 ≤ (n : Rat) * M_X * l0LeafMrK K M_y M_X M_β + M_lam + M_ρ * M_β :=
    Rat.add_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hMX) hmr) hMlam)
      (Rat.mul_nonneg hMρ hMβ)
  have heStep : 0 ≤ (l0LeafCMax n M_X M_ρ / 2) *
      ratSq (l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK) +
      ((n : Rat) * M_X * l0LeafMrK K M_y M_X M_β + M_lam + M_ρ * M_β) *
        l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK :=
    Rat.add_nonneg
      (Rat.mul_nonneg (rat_div_nonneg hcMax (by decide : (0 : Rat) < 2)) hεc2)
      (Rat.mul_nonneg hG1 hεc)
  have hePath : 0 ≤ (K : Rat) * ((4 / μK) *
      ((l0LeafCMax n M_X M_ρ / 2) * ratSq (l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK) +
        ((n : Rat) * M_X * l0LeafMrK K M_y M_X M_β + M_lam + M_ρ * M_β) *
          l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK) +
      2 * ratSq (l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK)) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hμPos) heStep)
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hεc2))
  have hkn : 0 ≤ (K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2 :=
    rat_div_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg M_X))
      hMρ)) (by decide : (0 : Rat) < 2)
  have h1c : 0 < 1 + rscCycleRatioC K μK (l0CardRscLMax n M_X) := by
    have hsq := ratSq_nonneg (l0CardRscLMax n M_X)
    have hden : 0 < ratSq μK := by unfold ratSq; exact rat_mul_pos hμPos hμPos
    unfold rscCycleRatioC
    have := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := K)))
      (Rat.natCast_nonneg (a := K))) hsq) hden
    grind
  refine rat_div_nonneg ?_ h1c
  exact Rat.add_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg hkn hεc2)
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hG1) hεc))
    (Rat.mul_nonneg
      (rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
        (ratSq_nonneg (l0CardRscLMax n M_X))) hμPos)
      (Rat.add_nonneg hePath
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) Rat.natCast_nonneg) hεc2)))

private theorem propC_k_act_iff (b : BitVec 8) :
    BitVec.ofNat 32 (b.setWidth 32 != (1 : BitVec 32)).toNat ≠ 0#32 ↔ b ≠ 1#8 := by
  have h1z : b.setWidth 32 = 1#32 ↔ b = 1#8 :=
    LeafProposeTailComp.bv8_zext32_eq_iff b 1 (by decide)
  constructor <;> intro h
  · intro h1; apply h; rw [h1z.mpr h1]; decide
  · intro h0; apply h; refine h1z.mp ?_
    by_cases he : b.setWidth 32 = 1#32
    · exact he
    · exfalso
      have hb : (b.setWidth 32 != (1 : BitVec 32)) = true := bne_iff_ne.mpr he
      rw [hb] at h0; exact absurd h0 (by decide)

private theorem propC_k_move_le_stopDeltaEff {val md : Rat}
    (h1 : (1 - u64) * val ≤ md) (hlt13 : md < f64ValRat 0x3D3C25C268497682#64) :
    val ≤ l0CardStopDeltaEff := by
  have h2 := f64ValRat_1e13_le
  have h1uPos : (0 : Rat) < 1 - u64 := by have := u64_le_half; grind
  exact Classical.byContradiction fun hgt => by
    have := rat_mul_pos h1uPos (by grind : 0 < val - l0CardStopDeltaEff)
    grind

private theorem propC_k_fixed0_facts {n p : Nat} (Pl0 : L0BwenProb n p) (a : Fin p → NodeState)
    (jF : Fin p) {β : RVec p} (hf0 : a jF = .fixed0) (hBox : (leafBwenProb Pl0 a).BoxFeas β) :
    β jF = 0 ∧ setCoord β jF 0 = β ∧ (leafBwenProb Pl0 a).coordTarget β jF = 0 ∧
    (leafBwenProb Pl0 a).lo jF ≤ 0 ∧ (0 : Rat) ≤ (leafBwenProb Pl0 a).hi jF := by
  have hcur0 : β jF = 0 := by
    have hb := hBox jF; dsimp only [leafBwenProb] at hb; simp only [hf0, ↓reduceIte] at hb; grind
  have hset0 : setCoord β jF 0 = β := funext fun q => by
    unfold setCoord; by_cases hqj : q = jF; subst hqj; simp [hcur0]; simp [hqj]
  exact ⟨hcur0, hset0, leaf_ccd_fixed0_target Pl0 a jF hf0 β,
    by dsimp only [leafBwenProb]; simp [hf0], by dsimp only [leafBwenProb]; simp [hf0]⟩

private theorem propC_k_active_fixed1 {p : Nat} {curBs : List (BitVec 8)} {j : Nat}
    (hjLt : j < p) (hjC : j < curBs.length)
    (hnu : decodeAssign p curBs ⟨j, hjLt⟩ ≠ .undec) (hne1 : curBs[j]'hjC ≠ 1#8) :
    decodeAssign p curBs ⟨j, hjLt⟩ = .fixed1 ∧ curBs[j]'hjC = 2#8 := by
  have hne0 : decodeAssign p curBs ⟨j, hjLt⟩ ≠ .fixed0 := by
    unfold decodeAssign; rw [← getElem_eq_getD curBs 0#8 hjC rfl]
    unfold decodeNodeState; simp [hne1]; split <;> decide
  have hf1 : decodeAssign p curBs ⟨j, hjLt⟩ = .fixed1 := by
    cases ha : decodeAssign p curBs ⟨j, hjLt⟩
    · exact absurd ha hnu
    · exact absurd ha hne0
    · rfl
  refine ⟨hf1, ?_⟩
  unfold decodeAssign at hf1; rw [← getElem_eq_getD curBs 0#8 hjC rfl] at hf1
  unfold decodeNodeState at hf1; simp only [hne1, ↓reduceIte] at hf1
  split at hf1; assumption; cases hf1

/-! ## 2. Unified `cMin` & `SweepInv` Complete-Leaf Sweep Loop (`propC_phase_k_wp`) -/

private theorem propC_phase_k_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr uBV nBV pBV kBV x1 x2 maxSw0BV nPhasesBV tolBV : BitVec 64}
    {exactCard : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} (K : Nat) {cMin : Rat}
    (SweepInv : Nat → RVec P.p → Prop)
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hu0 : uBV = 0#64) (hM1 : st0.poolM = 1#64)
    (hNp1 : nPhasesBV = 1#64) (hMaxSw0 : maxSw0BV.toNat ≤ l0CardMaxLeafIt)
    (htolF : f64IsFinite tolBV = true)
    (htolMin : exactCard = true → l0CardNudgeMinTol Rg < f64ValRat tolBV)
    (hVal : ValidatedProb ps pb P) (hKp : K ≤ P.p)
    (hcPos : 0 < cMin) (hc200 : pow2Z (-200) ≤ cMin)
    (hassLen : P.p ≤ curBs.length)
    (hleaf : ∀ j : Fin P.p, decodeAssign P.p curBs j ≠ .undec)
    (hcard : nodeFixed1Count (decodeAssign P.p curBs) ≤ K)
    (hcurvLo : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 →
      cMin ≤ (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).curv j)
    (hnotZ : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 → ¬(loVal j = 0 ∧ hiVal j = 0))
    (hbL : bW.length = P.p) (htL : tW.length = P.n) (hrL : rW.length = P.n)
    (hbZero : ∀ q : Fin P.p, bW.getD q.val 0#64 = 0#64)
    (_hrY : ∀ k : Fin P.n, rW.getD k.val 0#64 = pb.yWs.getD k.val 0#64)
    (hSwInit : SweepInv 0 (fun _ => 0))
    (hSwStep : ∀ (sw : Nat) (βSw0 : RVec P.p) (steps : List (ApproxStep P.p)),
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      sw < maxSw0BV.toNat → B_a.BoxFeas βSw0 → SweepInv sw βSw0 →
      steps.map ApproxStep.coord = List.finRange P.p →
      (∀ st ∈ steps, st.accepted = true) →
      (∀ st ∈ steps, B_a.lo st.coord ≤ st.value ∧ st.value ≤ B_a.hi st.coord) →
      (∀ pre st suf, steps = pre ++ st :: suf →
        (st.value - B_a.coordTarget (approxCycle pre βSw0) st.coord).abs ≤
          l0CardEpsCoordK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ cMin) →
      SweepInv (sw + 1) (approxCycle steps βSw0))
    (hSwStop : ∀ (sw : Nat) (βSw0 : RVec P.p) (steps : List (ApproxStep P.p)),
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      sw < maxSw0BV.toNat → B_a.BoxFeas βSw0 → SweepInv sw βSw0 →
      steps.map ApproxStep.coord = List.finRange P.p →
      (∀ st ∈ steps, st.accepted = true) →
      (∀ st ∈ steps, B_a.lo st.coord ≤ st.value ∧ st.value ≤ B_a.hi st.coord) →
      (∀ pre st suf, steps = pre ++ st :: suf →
        (st.value - B_a.coordTarget (approxCycle pre βSw0) st.coord).abs ≤
          l0CardEpsCoordK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ cMin) →
      (∀ pre st suf, steps = pre ++ st :: suf →
        (st.value - approxCycle pre βSw0 st.coord).abs ≤ l0CardStopDeltaEff) →
      SweepInv maxSw0BV.toNat (approxCycle steps βSw0))
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hQ : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β' : RVec P.p := fun j => f64ValRat (b'.getD j.val 0#64)
      let θ' : RVec P.n := fun i => f64ValRat (t'.getD i.val 0#64)
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      (∀ j : Fin P.p, f64IsFinite (b'.getD j.val 0#64) = true) →
      (∀ i : Fin P.n, f64IsFinite (t'.getD i.val 0#64) = true) →
      B_a.BoxFeas β' →
      (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) →
      (∃ β_ccd : RVec P.p, B_a.BoxFeas β_ccd ∧
        (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤
          l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β) ∧
        SweepInv maxSw0BV.toNat β_ccd ∧
        B_a.obj β' - B_a.obj β_ccd ≤
          (if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0)) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m') :
    wp Γ Q X (propCPhaseSub probPtr lam0Ptr stPtr uBV tolBV nBV pBV kBV exactCard x1 x2 maxSw0BV
      nPhasesBV) m0 := by
  subst hnBV hpBV hu0 hNp1
  let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  let epsC := l0CardEpsCoordK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ cMin
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hCoordAll := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0Eq : (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) = fun _ => 0 := by
    funext q; rw [hbZero q, f64ValRat_zero]
  have hb0Fin : ∀ q : Fin P.p, f64IsFinite (bW.getD q.val 0#64) = true :=
    fun q => by rw [hbZero q]; exact f64IsFinite_zero
  have hb0Box : B_a.BoxFeas (fun q => f64ValRat (bW.getD q.val 0#64)) := by
    rw [hb0Eq]; intro q; dsimp only [B_a, leafBwenProb]; split
    · exact ⟨Rat.le_refl, Rat.le_refl⟩
    · exact Pl0.hzero q
  have hcntLeK : ∀ jN, finCount (fun q : Fin P.p => decide (q.val < jN) && (a q == .fixed1)) ≤ K :=
    fun jN => Nat.le_trans
      (finCount_le fun q hq => by simp only [Bool.and_eq_true] at hq; exact hq.2) hcard
  unfold propCPhaseSub
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (_, _, phaseBV, ()) mP =>
      (phaseBV = 0#64 ∧ PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R mP) ∨
      (phaseBV = 1#64 ∧ ∃ (bP rP : List (BitVec 64)), bP.length = P.p ∧ rP.length = P.n ∧
        (∀ q : Fin P.p, f64IsFinite (bP.getD q.val 0#64) = true) ∧
        B_a.BoxFeas (fun q => f64ValRat (bP.getD q.val 0#64)) ∧
        SweepInv maxSw0BV.toNat (fun q => f64ValRat (bP.getD q.val 0#64)) ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bP tW rP R mP))
    (fun (_, _, phaseBV, ()) _ => 1 - phaseBV.toNat)
    (fun Jph hJph => ?_) (fun Jph (_jPh, _iPh, phaseBV, ()) mP hinvP ihP => ?_)
  · sym => fsteps; tactic => exact Or.inl ⟨rfl, hm0⟩
  · rcases hinvP with ⟨rfl, hmP⟩ | ⟨rfl, bP, rP, hbPL, hrPL, hbPF, hbPBox, hbPInv, hmP⟩
    · sym =>
        fsteps_nogrp; fstep
        ftactic =>
          have hAfterMaxSw : ∀ (maxSwBV : BitVec 64), maxSwBV = maxSw0BV → J (maxSwBV, ()) mP := by
            intro maxSwBV hmeq; rw [hmeq]; refine hJ (maxSw0BV, ()) mP ?_; clear hJ
            dsimp only [Blocks.get]
            refine wp_loop_inv (ts := [i64, i64, i64])
              (fun (_, _, swBV, ()) mSw =>
                swBV.toNat ≤ maxSw0BV.toNat ∧
                ∃ (bS rS : List (BitVec 64)),
                  bS.length = P.p ∧ rS.length = P.n ∧
                  (∀ q : Fin P.p, f64IsFinite (bS.getD q.val 0#64) = true) ∧
                  B_a.BoxFeas (fun q => f64ValRat (bS.getD q.val 0#64)) ∧
                  SweepInv swBV.toNat (fun q => f64ValRat (bS.getD q.val 0#64)) ∧
                  PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
              (fun (_, _, swBV, ()) _ => maxSw0BV.toNat - swBV.toNat)
              (fun Jsw hJsw => ?_) (fun Jsw (jSw, iSw, swBV, ()) mSw hinvSw ihSw => ?_)
            · sym =>
                fsteps
                tactic =>
                  exact ⟨Nat.zero_le _, bW, rW, hbL, hrL, hb0Fin, hb0Box,
                    by rw [hb0Eq]; exact hSwInit, hmP⟩
            · rcases hinvSw with ⟨hswLe, bS, rS, hbSL, hrSL, hbSF, hbSBox, hbSInv, hmSw⟩
              sym =>
                fsteps_nogrp
                · fstep
                  ftactic =>
                    have hswLt : swBV.toNat < maxSw0BV.toNat := by omega
                    have hsw1 := bv64_add1_toNat swBV (by unfold l0CardMaxLeafIt at hMaxSw0; omega)
                    let βSw0 : RVec P.p := fun q => f64ValRat (bS.getD q.val 0#64)
                    have hSw0Card : supportCount βSw0 ≤ K :=
                      leafBoxFeas_supportCount_le Pl0 a hleaf hcard hbSBox
                    have hAfterRef : ∀ (jR iR : BitVec 64) (rRef : List (BitVec 64)) (mRef : Mem
                      64),
                        rRef.length = P.n →
                        (∀ k : Fin P.n, f64IsFinite (rRef.getD k.val 0#64) = true ∧
                          (f64ValRat (rRef.getD k.val 0#64) - B_a.res βSw0 k).abs ≤
                            l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β) →
                        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rRef R mRef →
                        J (jR, iR, ()) mRef := by
                      intro jR iR rRef mRef hrRefL hrRefOk hmRef
                      refine hJ (jR, iR, ()) mRef ?_; clear hJ
                      let cntF1 : Nat → Nat := fun jN =>
                        finCount (fun q : Fin P.p => decide (q.val < jN) && (a q == .fixed1))
                      refine wp_loop_inv (ts := [i64, i64, f64])
                        (fun (jBV, _, maxDBV, ()) mJ =>
                          jBV.toNat ≤ P.p ∧ f64IsFinite maxDBV = true ∧ 0 ≤ f64ValRat maxDBV ∧
                          ∃ (bJ rJ : List (BitVec 64)) (steps : List (ApproxStep P.p)),
                            bJ.length = P.p ∧ rJ.length = P.n ∧
                            steps.map ApproxStep.coord = (List.finRange P.p).take jBV.toNat ∧
                            (∀ st ∈ steps, st.accepted = true) ∧
                            (∀ st ∈ steps, B_a.lo st.coord ≤ st.value ∧ st.value ≤
                              B_a.hi st.coord) ∧
                            (∀ pre st suf, steps = pre ++ st :: suf →
                              (st.value - B_a.coordTarget (approxCycle pre βSw0) st.coord).abs ≤
                                epsC ∧
                              (1 - u64) * (st.value - approxCycle pre βSw0 st.coord).abs ≤
                                f64ValRat maxDBV) ∧
                            (∀ q : Fin P.p, f64IsFinite (bJ.getD q.val 0#64) = true) ∧
                            (fun q : Fin P.p => f64ValRat (bJ.getD q.val 0#64)) =
                              approxCycle steps βSw0 ∧
                            (∀ k : Fin P.n, f64IsFinite (rJ.getD k.val 0#64) = true ∧
                              (f64ValRat (rJ.getD k.val 0#64) -
                                B_a.res (approxCycle steps βSw0) k).abs ≤
                                l0CardDriftK K (cntF1 jBV.toNat) Rg.M_y Rg.M_X Rg.M_β) ∧
                            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
                        (fun (jBV, _, _, ()) _ => P.p - jBV.toNat)
                        (fun Jj hJj => ?_) (fun Jj (jBV, iJ, maxDBV, ()) mJ hinvJ ihJ => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                            have hcnt0 : cntF1 0 = 0 := finCount_range_zero _
                            refine ⟨Nat.zero_le _, f64IsFinite_zero,
                              by rw [hz0]; exact Rat.le_refl,
                              bS, rRef, [], hbSL, hrRefL, rfl, (fun _ h => by cases h),
                              (fun _ h => by cases h), (fun _ _ _ h => by simp at h), hbSF, rfl,
                              fun k => ⟨(hrRefOk k).1, by
                                rw [show (0 : BitVec 64).toNat = 0 from rfl, hcnt0,
                                  l0CardDriftK_zero]
                                exact (hrRefOk k).2⟩, hmRef⟩
                      · rcases hinvJ with ⟨hjLe, hmdF, hmdNN, bJ, rJ, steps, hbJL, hrJL, hCoords,
                          hAcc, hSBox, hSErr, hbJF, hβEq, hrJOk, hmJ⟩
                        have hbJBox : B_a.BoxFeas (fun q => f64ValRat (bJ.getD q.val 0#64)) := by
                          rw [hβEq]
                          exact leaf_approxCycle_boxFeas steps hbSBox (fun s hs _ => hSBox s hs)
                        have hbJCard : supportCount (fun q : Fin P.p => f64ValRat (bJ.getD q.val
                          0#64)) ≤ K :=
                          leafBoxFeas_supportCount_le Pl0 a hleaf hcard hbJBox
                        unfold PropMem at hmJ
                        sym =>
                          fsteps_nogrp
                          · fstep
                            ftactic =>
                              have hjLt : jBV.toNat < P.p := by omega
                              have hj1 :=
                                bv64_add1_toNat jBV (by unfold l0CardMaxP at hPpMax; omega)
                              let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
                              have hAfterActive : ∀ (act : BitVec 32),
                                  (act ≠ 0#32 ↔ curBs[jBV.toNat]'(by omega) ≠ 1#8) →
                                  True ∧ J (act, ()) mJ := by
                                intro act hact; refine ⟨trivial, hJ (act, ()) mJ ?_⟩; clear hJ
                                sym =>
                                  fsteps_nogrp; fstep
                                  ftactic =>
                                    have hJiter : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64))
                                        (vNew : Rat) (mU : Mem 64),
                                        bU.length = P.p → rU.length = P.n →
                                        (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
                                        (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) =
                                          setCoord (approxCycle steps βSw0) jF vNew →
                                        B_a.lo jF ≤ vNew → vNew ≤ B_a.hi jF →
                                        (vNew - B_a.coordTarget (approxCycle steps βSw0) jF).abs ≤
                                          epsC →
                                        f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
                                        (1 - u64) * (vNew - approxCycle steps βSw0 jF).abs ≤
                                          f64ValRat mdN →
                                        (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
                                          (f64ValRat (rU.getD k.val 0#64) -
                                            B_a.res (setCoord (approxCycle steps βSw0) jF vNew)
                                              k).abs ≤
                                            l0CardDriftK K (cntF1 (jBV.toNat +
                                              1)) Rg.M_y Rg.M_X Rg.M_β) →
                                        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW
                                          rU
                                          R mU →
                                        J (iN, mdN, ()) mU := by
                                      intro iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                                      intro hmU
                                      refine hJ (iN, mdN, ()) mU ?_; clear hJ
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hj1]; omega
                                        · tactic =>
                                            rw [hj1]
                                            refine ⟨by omega, h8, Rat.le_trans hmdNN h9,
                                              bU, rU, steps ++ [⟨jF, vNew, true⟩], h1, h2, ?_, ?_,
                                                ?_,
                                              ?_, h3, ?_, ?_, hmU⟩
                                            · rw [List.map_append, hCoords,
                                                leaf_finRange_take_succ hjLt]; rfl
                                            · intro st hst
                                              rcases List.mem_append.mp hst with hs1 | hs2
                                              · exact hAcc st hs1
                                              · simp at hs2; subst hs2; rfl
                                            · intro st hst
                                              rcases List.mem_append.mp hst with hs1 | hs2
                                              · exact hSBox st hs1
                                              · simp at hs2; subst hs2; exact ⟨h5, h6⟩
                                            · intro pre st suf hsp
                                              rcases leaf_list_split_of_snoc hsp with
                                                ⟨rfl, rfl, rfl⟩ | ⟨suf', _, hsuf⟩
                                              · exact ⟨h7, h10⟩
                                              · have ⟨he1, he2⟩ := hSErr pre st suf' hsuf
                                                exact ⟨he1, Rat.le_trans he2 h9⟩
                                            · rw [leaf_approxCycle_snoc_accepted]; exact h4
                                            · intro k; rw [leaf_approxCycle_snoc_accepted]
                                              exact h11 k
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          have hne1 : curBs[jBV.toNat]'(by omega) ≠ 1#8 :=
                                            hact.mp (by assumption)
                                          have ⟨hf1, hs2⟩ := propC_k_active_fixed1 hjLt (by omega)
                                            (hleaf jF) hne1
                                          have hcntInc : cntF1 (jBV.toNat + 1) = cntF1 jBV.toNat +
                                            1 := by
                                            dsimp only [cntF1, a]
                                            rw [finCount_range_step _ hjLt, hf1]; rfl
                                          have hcntLt : cntF1 jBV.toNat < K := by
                                            have := hcntLeK (jBV.toNat + 1)
                                            change cntF1 (jBV.toNat + 1) ≤ K at this; omega
                                          have hDrMax : l0CardDriftK K (cntF1 jBV.toNat) Rg.M_y
                                            Rg.M_X Rg.M_β ≤
                                              l0CardDeltaRMax Rg :=
                                            Rat.le_trans
                                              (l0CardDriftK_le_max Rg.hMy Rg.hMX Rg.hMβ (by omega)
                                                (by omega))
                                              (l0LeafDeltaRMaxK_le_card Rg hKp)
                                          have hDrMono :=
                                            l0CardDriftK_mono K (cntF1 jBV.toNat) Rg.hMy Rg.hMX
                                              Rg.hMβ
                                          have hCoordJ := hCoordAll jF
                                          exact propC_coord_gen_wp (hl0 := hl0) (hlo := hlo) (hhi
                                            := hhi)
                                            (hcurv := hcurv) (Rg := Rg) rfl rfl hVal hjLt hDrMax
                                              hDrMono
                                            hs2 hf1 hbJL hrJL hbJF hbJBox (fun k => (hrJOk k).1)
                                            (fun k => by rw [hβEq]; exact (hrJOk k).2) hmdF hmdNN
                                            (fun {x2 xr curv boldW lpW lnW loW hiW x2bW gW} hx2F
                                              hx2NN hx2E hxrF hxrE hcurvR
                                              hbF hbV hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV
                                                hx2bR hgR => by
                                              have h :=
                                                l0_card_k_coord_curv_g_prox (K := K) (t := cntF1
                                                  jBV.toNat) R_a hPpMax hKp
                                                hcPos hc200 (by omega) jF hbJBox hbJCard (hcurvLo
                                                  jF hf1)
                                                (fun k => by rw [hβEq]; exact (hrJOk k).2)
                                                hx2F hx2NN hx2E hxrF hxrE hCoordJ.2.2.2.2.1
                                                  hCoordJ.2.2.2.2.2.1
                                                hbF hbV hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV
                                                  hcurvR hx2bR hgR
                                              exact ⟨⟨h.1.1, h.1.2.2.1⟩, h.2.1.2,
                                                fun xuncW bnewW h1 h2 h3 h4 =>
                                                let r := h.2.2 xuncW bnewW h1 h2 h3 h4
                                                ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
                                                  r.2.2.2.2.2⟩⟩)
                                            (fun iFin {bnewW deltaW xW rW prodW rNewW} hbnewF
                                              hbnewLo hbnewHi hdel hdelF
                                              hxF hxV hrF hrDr hpR hrR => by
                                              have hSupp' : supportCount (setCoord (fun q =>
                                                f64ValRat (bJ.getD q.val 0#64))
                                                  jF (f64ValRat bnewW)) ≤ K :=
                                                leafBoxFeas_supportCount_le Pl0 a hleaf hcard
                                                  (B_a.setCoord_boxFeas hbJBox jF ⟨hbnewLo,
                                                    hbnewHi⟩)
                                              exact l0_card_k_res_add_step (K := K) R_a hPpMax hKp
                                                hcntLt jF iFin
                                                hbJBox hbJCard (hbJF jF) rfl hbnewF ⟨hbnewLo,
                                                  hbnewHi⟩ hSupp'
                                                hdel hdelF hxF hxV hrF hrDr hpR hrR)
                                            hmJ
                                            (fun iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9
                                              h10 h11 hmU => by
                                              rw [hβEq] at h4 h7 h10 h11
                                              exact hJiter iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6
                                                h7 h8 h9 h10
                                                (fun k => by rw [hcntInc]; exact h11 k) hmU)
                                      · tactic =>
                                          have hs1 : curBs[jBV.toNat]'(by omega) = 1#8 :=
                                            Classical.byContradiction fun hc =>
                                              (by assumption : act = 0#32) |> fun h0 =>
                                                hact.mpr hc h0
                                          have hf0 : a jF = .fixed0 := by
                                            dsimp only [a, decodeAssign, jF]
                                            rw [← getElem_eq_getD curBs 0#8 (by omega) rfl, hs1]
                                            rfl
                                          have ⟨hcur0, hset0, htarg0, hlo0, hhi0⟩ :=
                                            propC_k_fixed0_facts Pl0 a jF hf0 (hβEq ▸ hbJBox)
                                          have hcntEq : cntF1 (jBV.toNat + 1) = cntF1 jBV.toNat :=
                                            by
                                            dsimp only [cntF1]
                                            rw [finCount_range_step _ hjLt, hf0]; rfl
                                          exact hJiter iJ maxDBV bJ rJ 0 mJ hbJL hrJL hbJF
                                            (by rw [hset0]; exact hβEq) hlo0 hhi0
                                            (by rw [htarg0, show (0 : Rat) - 0 = 0 by grind,
                                              show (0 : Rat).abs = 0 by decide]
                                                exact l0CardEpsCoordK_nonneg (M_lam := Rg.M_lam)
                                                  Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hcPos)
                                            hmdF Rat.le_refl
                                            (by rw [hcur0, show (0 : Rat) - 0 = 0 by grind,
                                              show (0 : Rat).abs = 0 by decide]; grind)
                                            (fun k => ⟨(hrJOk k).1, by
                                                rw [hset0, hcntEq]; exact (hrJOk k).2⟩)
                                            hmJ
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  exact (hAfterActive _ (propC_k_act_iff _)).2
                          · fstep
                            ftactic =>
                              have hjEq : jBV.toNat = P.p := by omega
                              rw [hjEq, List.take_of_length_le (by simp)] at hCoords
                              have hSwNext : ∀ swN : BitVec 64, swN.toNat ≤ maxSw0BV.toNat →
                                  maxSw0BV.toNat - swN.toNat < maxSw0BV.toNat - swBV.toNat →
                                  SweepInv swN.toNat (fun q => f64ValRat (bJ.getD q.val 0#64)) →
                                  True ∧ J (swN, ()) mJ := by
                                intro swN hle hlt hG
                                refine ⟨trivial, hJ (swN, ()) mJ ?_⟩; clear hJ
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact hlt
                                  · tactic => exact ⟨hle, bJ, rJ, hbJL, hrJL, hbJF, hbJBox, hG, hmJ⟩
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hlt13 := (fcmpLeaf_eq_rat_lt hmdF f64IsFinite_1e13).mp
                                      (by assumption)
                                    have hStop := hSwStop swBV.toNat βSw0 steps hswLt hbSBox hbSInv
                                      hCoords hAcc hSBox
                                      (fun pre st suf hsp => (hSErr pre st suf hsp).1)
                                      (fun pre st suf hsp =>
                                        propC_k_move_le_stopDeltaEff (hSErr pre st suf hsp).2 hlt13)
                                    exact (hSwNext maxSw0BV (Nat.le_refl _) (by omega)
                                      (by rw [hβEq]; exact hStop)).2
                                · tactic =>
                                    have hStep := hSwStep swBV.toNat βSw0 steps hswLt hbSBox hbSInv
                                      hCoords hAcc hSBox (fun pre st suf hsp => (hSErr pre st suf
                                        hsp).1)
                                    exact (hSwNext (swBV + 1) (by rw [hsw1]; omega)
                                      (by rw [hsw1]; omega)
                                      (by rw [hsw1, hβEq]; exact hStep)).2
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        exact propC_leaf_ref_wp Rg K rfl rfl hVal hKp hbSL hrSL hbSF hbSBox
                          hSw0Card hmSw
                          fun jR iR rRef mRef hrRefL hrRefOk hmRef =>
                            hAfterRef jR iR rRef mRef hrRefL (fun k => ⟨(hrRefOk k).1,
                              (hrRefOk k).2.1⟩)
                              hmRef
                · ftactic =>
                    have hswEq : swBV.toNat = maxSw0BV.toNat := by omega
                    rw [hswEq] at hbSInv
                    sym =>
                      fstep
                      ftactic =>
                        have hEndP : True ∧ J (jSw, iSw, ()) mSw := by
                          refine ⟨trivial, hJ (jSw, iSw, ()) mSw ?_⟩; clear hJ
                          sym =>
                            fsteps_nogrp
                            · tactic => decide
                            · tactic =>
                                exact Or.inr ⟨rfl, bS, rS, hbSL, hrSL, hbSF, hbSBox, hbSInv, hmSw⟩
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          tactic => exact hEndP.2
          clear hJ
          sym =>
            fsteps_nogrp
            tactic => rfl
    · sym =>
        fsteps_nogrp
        tactic =>
          have hPCard : supportCount (fun q : Fin P.p => f64ValRat (bP.getD q.val 0#64)) ≤ K :=
            leafBoxFeas_supportCount_le Pl0 a hleaf hcard hbPBox
          exact propC_tail_k_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
            K rfl rfl rfl hM1 htolF htolMin hVal hKp hassLen hnotZ hbPL htL hrPL hbPF hbPBox
            hPCard hmP
            fun b' t' r' m' h1 h2 h3 h4 h5 h6 h7 h8 _ h9 hm' =>
              hQ b' t' r' m' h1 h2 h3 h4 h5 h6 h7
                ⟨fun q => f64ValRat (bP.getD q.val 0#64), hbPBox, h8, hbPInv, h9⟩ hm'

/-! ## 3. Two-Regime Dispatch & Master Support-`K` / `ρ = 0` Node-Propose WP (`<= std3`) -/

private theorem propC_phase_k_dispatch_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr tolBV nBV pBV kBV x1 x2 swBV : BitVec 64}
    {exactCard : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K : Nat}
    {lam0Ws b1 tW r2 : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hM1 : st0.poolM = 1#64)
    (hSwMax : swBV.toNat ≤ l0CardMaxLeafIt)
    (htolF : f64IsFinite tolBV = true)
    (htolMin : exactCard = true → l0CardNudgeMinTol Rg < f64ValRat tolBV)
    (hVal : ValidatedProb ps pb P) (hKp : K ≤ P.p)
    (hOk : L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 K exactCard
      (f64ValRat tolBV) swBV.toNat)
    (hassLen : P.p ≤ curBs.length)
    (hleaf : ∀ j : Fin P.p, decodeAssign P.p curBs j ≠ .undec)
    (hcard : nodeFixed1Count (decodeAssign P.p curBs) ≤ K)
    (hnotZ : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 → ¬(loVal j = 0 ∧ hiVal j = 0))
    (hb1L : b1.length = P.p) (htL : tW.length = P.n) (hr2L : r2.length = P.n)
    (hbAll0 : ∀ q : Fin P.p, b1.getD q.val 0#64 = 0#64)
    (hrAllY : ∀ k : Fin P.n, r2.getD k.val 0#64 = pb.yWs.getD k.val 0#64)
    (hm2 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 tW r2 R m2)
    (hQ : ∀ (betaCandWs' thetaCandWs' rCandWs' : List (BitVec 64)) (m' : Mem 64),
      betaCandWs'.length = P.p → thetaCandWs'.length = P.n → rCandWs'.length = P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pBetaCand betaCandWs' ⋆
        array64 st0.pThetaCand thetaCandWs' ⋆
        array64 st0.pRCand rCandWs' ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
      let a := decodeAssign P.p curBs
      let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
      let B_a := leafBwenProb Pl0 a
      let β' : RVec P.p := fun j => f64ValRat (betaCandWs'.getD j.val 0#64)
      let θ' : RVec P.n := fun i => f64ValRat (thetaCandWs'.getD i.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaCandWs'.getD j.val 0#64) = true) →
      (∀ i : Fin P.n, f64IsFinite (thetaCandWs'.getD i.val 0#64) = true) →
      B_a.BoxFeas β' →
      (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) →
      (∃ β_ccd : RVec P.p,
        B_a.BoxFeas β_ccd ∧
        (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤
          l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β) ∧
        L0CardRelaxedCcdPost (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
          Rg M_lam0 K exactCard (f64ValRat tolBV) swBV.toNat a β_ccd ∧
        B_a.obj β' - B_a.obj β_ccd ≤
          if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0) →
      Q () m') :
    wp Γ Q X (propCPhaseSub probPtr lam0Ptr stPtr 0#64 tolBV nBV pBV kBV exactCard x1 x2 swBV
      1#64) m2 := by
  let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  have hZeroObj : ∀ γ : RVec P.p, B_a.BoxFeas γ →
      B_a.obj (fun _ => 0) - B_a.obj γ ≤ l0LeafH0K P.n Rg.M_y := fun γ _ => by
    have h1 : B_a.obj (fun _ => 0) = (1 / 2) * normSq B_a.y := by
      unfold BwenProblem.obj BwenProblem.res vecSub BwenProblem.matVec
      have hmv : (fun i : Fin P.n => B_a.y i - finSum (fun j : Fin P.p => B_a.X i j * 0)) = B_a.y :=
        funext fun i => by
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => Rat.mul_zero _), finSum_zero]
          grind
      have hpen : finSum (fun j : Fin P.p => B_a.penCoord j 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
          unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq; grind), finSum_zero]
      rw [hmv, hpen]; grind
    have hns : normSq B_a.y ≤ (P.n : Rat) * ratSq Rg.M_y := by
      unfold normSq; rw [← finSum_const (n := P.n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := B_a.y i) (b := Rg.M_y)
        (by rw [rat_abs_eq Rg.M_y]; simp only [Rg.hMy, ↓reduceIte]; exact Rg.hy i)
    have h2 : 0 ≤ B_a.obj γ := by
      unfold BwenProblem.obj
      have hfit := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 2) (normSq_nonneg (B_a.res γ))
      have hpen : 0 ≤ finSum (fun j : Fin P.p => B_a.penCoord j (γ j)) := finSum_nonneg fun j => by
        unfold BwenProblem.penCoord
        have hlnn := (leafRegimeOf Pl0 Rg a).hlamNN j
        have := Rat.mul_nonneg hlnn.1 (rat_posPart_nonneg (γ j))
        have := Rat.mul_nonneg hlnn.2 (rat_negPart_nonneg (γ j))
        have := Rat.mul_nonneg (rat_div_nonneg (B_a.hrho j) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg (γ j))
        grind
      grind
    unfold l0LeafH0K; grind
  rcases hOk.2.2.2 with ⟨hρPos, hcmin, hFl, hSw⟩ | ⟨μK, hρ0, hμ200, hrsc, hTolOk, hSw⟩
  · -- Regime 1 (`ρ > 0` support-`K`):
    let L_K := l0LeafLipK P.n K Rg.M_X
    let qK := bwenCycleFactorQ K Rg.ρMin L_K
    let eCycK := l0LeafECycK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin
    let Inv : Nat → RVec P.p → Prop := fun sw β =>
      (∀ γ : RVec P.p, B_a.BoxFeas γ →
        B_a.obj β - B_a.obj γ ≤ ratPow qK sw * l0LeafH0K P.n Rg.M_y +
          eCycK / (1 - qK)) ∨
      (sw = swBV.toNat ∧ B_a.obj β - B_a.dualObj (B_a.res β) ≤
        l0CardStopGapK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin)
    have h1cPos : 0 < 1 + bwenCycleRatioC K Rg.ρMin L_K := by
      have hsqL : 0 ≤ ratSq L_K := ratSq_nonneg L_K
      have hden : 0 < ratSq Rg.ρMin := by unfold ratSq; exact rat_mul_pos hρPos hρPos
      unfold bwenCycleRatioC
      have := rat_div_nonneg (Rat.mul_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := K))) hsqL) hden
      grind
    have hq0 : 0 ≤ qK := by
      have hsqL : 0 ≤ ratSq L_K := ratSq_nonneg L_K
      have hden : 0 < ratSq Rg.ρMin := by unfold ratSq; exact rat_mul_pos hρPos hρPos
      dsimp only [qK]; unfold bwenCycleFactorQ bwenCycleRatioC
      exact rat_div_nonneg (rat_div_nonneg (Rat.mul_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤
          4) (Rat.natCast_nonneg (a := K))) hsqL) hden) h1cPos
    have hq1 : qK < 1 := by
      dsimp only [qK]; unfold bwenCycleFactorQ
      have hne : 1 + bwenCycleRatioC K Rg.ρMin L_K ≠ 0 := by grind
      have h1 : 1 - bwenCycleRatioC K Rg.ρMin L_K / (1 + bwenCycleRatioC K Rg.ρMin L_K) =
          1 / (1 + bwenCycleRatioC K Rg.ρMin L_K) := by grind
      have := rat_div_pos (by decide : (0 : Rat) < 1) h1cPos; grind
    have heCycNN : 0 ≤ eCycK / (1 - qK) :=
      rat_div_nonneg (l0LeafECycK_nonneg P.n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hρPos)
        (by grind)
    exact propC_phase_k_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
      K (cMin := Rg.ρMin) Inv hnBV hpBV rfl hM1 rfl hSwMax htolF htolMin hVal hKp hρPos
      (hcmin ▸ Rg.hNoOverflow.2.2.2.2.2.1) hassLen hleaf hcard
      (fun j _ => Rat.le_trans (Rg.hrhoLo j) (by
        change (P.toBwenProblem loVal hiVal hlo hhi hcurv).rho j ≤ B_a.curv j
        unfold BwenProblem.curv BwenProblem.colSq
        have hre : B_a.rho j = (P.toBwenProblem loVal hiVal hlo hhi hcurv).rho j := rfl
        have := normSq_nonneg (B_a.col j); rw [hre]; grind))
      hnotZ hb1L htL hr2L hbAll0 hrAllY
      (Or.inl fun γ hγ => by rw [ratPow_zero]; have := hZeroObj γ hγ; grind)
      (fun sw β0 steps hswLt hβ0 hInv hco hac hsb hse => by
        rcases hInv with hgeo | ⟨heq, _⟩
        · left; intro γ hγ
          have hcyc := (l0_card_polyK_cycle_contraction (P := Pl0) Rg hρPos
            a hleaf hcard hco hac hβ0 hsb hse).2 γ hγ
          exact geom_step_gen hq0 hq1 (hgeo γ hγ) hcyc
        · exact absurd heq (by omega))
      (fun sw β0 steps _ hβ0 _ hco hac hsb hse hmv =>
        Or.inr ⟨rfl, l0_card_polyK_early_stop_dual_gap (P := Pl0) Rg hρPos
          a hleaf hcard hco hac hβ0 hsb hse hmv⟩)
      hm2
      (fun b' t' r' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' => by
        rcases h8 with ⟨βc, hβcB, hθE, hInv, hNud⟩
        exact hQ b' t' r' m' h1 h2 h3 ((propMem_iff_spec b' t' r' m').mpr hm') h4 h5 h6 h7
          ⟨βc, hβcB, hθE, Or.inl ⟨hρPos, hcmin, hFl, hSw, hInv.imp id (fun h => h.2)⟩, hNud⟩)
  · -- Regime 2 (`ρ = 0` Pure BSS RSC `μK > 0`):
    have hμPos : 0 < μK := hrsc.1
    let L_m := l0CardRscLMax P.n Rg.M_X
    let qR := rscCycleFactorQ K μK L_m
    let eCycR := l0CardRscECyc P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
    let Inv : Nat → RVec P.p → Prop := fun sw β =>
      (∀ γ : RVec P.p, B_a.BoxFeas γ →
        B_a.obj β - B_a.obj γ ≤ ratPow qR sw * l0LeafH0K P.n Rg.M_y +
          eCycR / (1 - qR)) ∨
      (sw = swBV.toNat ∧ ∀ γ : RVec P.p, B_a.BoxFeas γ →
        B_a.obj β - B_a.obj γ ≤
          l0CardRscStopSubopt P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK)
    have h1cPos : 0 < 1 + rscCycleRatioC K μK L_m := by
      have hsqL : 0 ≤ ratSq L_m := ratSq_nonneg L_m
      have hden : 0 < ratSq μK := by unfold ratSq; exact rat_mul_pos hμPos hμPos
      unfold rscCycleRatioC
      have := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := K)))
        (Rat.natCast_nonneg (a := K))) hsqL) hden
      grind
    have hq0 : 0 ≤ qR := by
      have hsqL : 0 ≤ ratSq L_m := ratSq_nonneg L_m
      have hden : 0 < ratSq μK := by unfold ratSq; exact rat_mul_pos hμPos hμPos
      dsimp only [qR]; unfold rscCycleFactorQ rscCycleRatioC
      exact rat_div_nonneg (rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := K)))
        (Rat.natCast_nonneg (a := K))) hsqL) hden) h1cPos
    have hq1 : qR < 1 := by
      dsimp only [qR]; unfold rscCycleFactorQ
      have hne : 1 + rscCycleRatioC K μK L_m ≠ 0 := by grind
      have h1 : 1 - rscCycleRatioC K μK L_m / (1 + rscCycleRatioC K μK L_m) =
          1 / (1 + rscCycleRatioC K μK L_m) := by grind
      have := rat_div_pos (by decide : (0 : Rat) < 1) h1cPos; grind
    have heCycNN : 0 ≤ eCycR / (1 - qR) :=
      rat_div_nonneg (l0CardRscECyc_nonneg P.n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hμPos)
        (by grind)
    exact propC_phase_k_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
      K (cMin := μK) Inv hnBV hpBV rfl hM1 rfl hSwMax htolF htolMin hVal hKp hμPos hμ200
      hassLen hleaf hcard
      (fun j hj => (rsc_colSq_ge_mu hrsc (S := leafSupportMask a) hcard
        (by unfold leafSupportMask; dsimp only [a]; rw [hj]; rfl)).2)
      hnotZ hb1L htL hr2L hbAll0 hrAllY
      (Or.inl fun γ hγ => by rw [ratPow_zero]; have := hZeroObj γ hγ; grind)
      (fun sw β0 steps hswLt hβ0 hInv hco hac hsb hse => by
        rcases hInv with hgeo | ⟨heq, _⟩
        · left; intro γ hγ
          have hcyc := (l0_card_rsc_cycle_contraction (P := Pl0) Rg hrsc
            a hleaf hcard hco hac hβ0 hsb hse).2 γ hγ
          exact geom_step_gen hq0 hq1 (hgeo γ hγ) hcyc
        · exact absurd heq (by omega))
      (fun sw β0 steps _ hβ0 _ hco hac hsb hse hmv =>
        Or.inr ⟨rfl, l0_card_rsc_early_stop_subopt (P := Pl0) Rg hrsc
          a hleaf hcard hco hac hβ0 hsb hse hmv⟩)
      hm2
      (fun b' t' r' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' => by
        rcases h8 with ⟨βc, hβcB, hθE, hInv, hNud⟩
        exact hQ b' t' r' m' h1 h2 h3 ((propMem_iff_spec b' t' r' m').mpr hm') h4 h5 h6 h7
          ⟨βc, hβcB, hθE, Or.inr ⟨μK, hρ0, hμ200, hrsc, hTolOk, hSw, hInv.imp id (fun h => h.2)⟩,
            hNud⟩)

set_option maxRecDepth 2000 in
public theorem bwen_l0_card_node_propose_k_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardNodeProposeKCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_node_propose_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, uBV, sweepsBV, tolBV, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, K,
      lam0Ws, betaCandWs, thetaCandWs, rCandWs, curBs, st0, R,
      hm, hVal, hKp, hu0, hM1, hSw1, hSwMax, htolF, hOk,
      hlamLen, hbLen, htLen, hrLen, hassLen, _hassLt, hleaf, hcard, hnotZ, hQ⟩
  subst hu0
  unfold Func.wp bwen_l0_card_node_propose_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htolMin : ((sweepsBV &&& l0CardSweepExact) != 0#64) = true →
      l0CardNudgeMinTol Rg < f64ValRat tolBV :=
    l0CardRelaxedLeafOk_nudgeMinTol hOk
  have hmP0 := (propMem_iff_spec betaCandWs thetaCandWs rCandWs mem).mp hm
  clear hm; unfold PropMem at hmP0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) m1 =>
          j.toNat ≤ P.p ∧ ∃ b1 : List (BitVec 64), b1.length = P.p ∧
            (∀ q : Fin P.p, q.val < j.toNat → b1.getD q.val 0#64 = 0#64) ∧
            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs rCandWs R m1)
        (fun (j, ()) _ => P.p - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨Nat.zero_le _, betaCandWs, hbLen, fun _ h => by simp at h, hmP0⟩
      · rcases hinv1 with ⟨hjLe, b1, hb1L, hb1Z, hm1⟩
        unfold PropMem at hm1
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              rw [hj1]; omega
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              refine ⟨by rw [hj1]; omega, b1.set j.toNat 0#64, by simp [hb1L], fun q hq => ?_,
                by unfold PropMem; framecalc⟩
              rw [hj1] at hq
              by_cases hqj : q.val = j.toNat
              · rw [hqj, getD_set_self b1 j.toNat 0#64 0#64 (by omega)]
              · rw [getD_set_ne b1 j.toNat q.val 0#64 0#64 hqj]; exact hb1Z q (by omega)
          · ftactic =>
              have hbAll0 : ∀ q : Fin P.p, b1.getD q.val 0#64 = 0#64 := fun q => hb1Z q (by omega)
              refine wp_loop_inv (ts := [i64])
                (fun (i, ()) m2 =>
                  i.toNat ≤ P.n ∧ ∃ r2 : List (BitVec 64), r2.length = P.n ∧
                    (∀ k : Fin P.n, k.val < i.toNat → r2.getD k.val 0#64 = pb.yWs.getD k.val 0#64) ∧
                    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs r2 R m2)
                (fun (i, ()) _ => P.n - i.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨Nat.zero_le _, rCandWs, hrLen, fun _ h => by simp at h, hm1⟩
              · rcases hinv2 with ⟨hiLe, r2, hr2L, hr2Y, hm2⟩
                unfold PropMem at hm2
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      rw [hi1]; omega
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      refine ⟨by rw [hi1]; omega, r2.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                        by simp [hr2L], fun k hk => ?_, by unfold PropMem; framecalc⟩
                      rw [hi1] at hk
                      by_cases hki : k.val = i.toNat
                      · rw [hki, getD_set_self r2 i.toNat _ 0#64 (by omega),
                          getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
                      · rw [getD_set_ne r2 i.toNat k.val _ 0#64 hki]
                        exact hr2Y k (by omega)
                  · fstep
                    ftactic =>
                      have hrAllY : ∀ k : Fin P.n, r2.getD k.val 0#64 = pb.yWs.getD k.val 0#64 :=
                        fun k => hr2Y k (by omega)
                      let swBV := sweepsBV &&& l0CardSweepMask
                      have hSwNe0 : swBV ≠ 0#64 := fun h => by
                        have h0 : swBV.toNat = 0 := by rw [h]; rfl
                        dsimp only [swBV] at h0; omega
                      have hSwLe : ¬((4294967296 : BitVec 64).toNat < swBV.toNat) := by
                        have h4g : (4294967296 : BitVec 64).toNat = 4294967296 := rfl
                        unfold l0CardMaxLeafIt at hSwMax; dsimp only [swBV]; omega
                      have hSw0 : ∀ sw0 : BitVec 64, sw0 = swBV → J (sw0, ()) m2 := by
                        intro sw0 h0; subst h0; refine hJ (swBV, ()) m2 ?_; clear hJ
                        sym =>
                          fstep
                          ftactic =>
                            have hSw1 : ∀ sw1 : BitVec 64, sw1 = swBV → J (sw1, ()) m2 := by
                              intro sw1 h1; subst h1; refine hJ (swBV, ()) m2 ?_; clear hJ
                              sym =>
                                fstep
                                ftactic =>
                                  have hSw2 : ∀ sw2 : BitVec 64, sw2 = swBV → J (sw2, ()) m2 := by
                                    intro sw2 h2; subst h2; refine hJ (swBV, ()) m2 ?_; clear hJ
                                    sym =>
                                      fstep
                                      ftactic =>
                                        have hNp : ∀ np : BitVec 64, np = 1#64 → J (np, ()) m2 := by
                                          intro np hnp; subst hnp
                                          exact hJ (1#64, ()) m2 (propC_phase_k_dispatch_wp
                                            (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
                                            (Rg := Rg) (M_lam0 := M_lam0) (K := K) rfl rfl hM1
                                            hSwMax htolF htolMin hVal hKp hOk hassLen hleaf hcard
                                            hnotZ hb1L htLen hr2L hbAll0 hrAllY hm2 hQ)
                                        clear hJ
                                        sym => fsteps_nogrp; tactic => rfl
                                  clear hJ
                                  sym => fsteps_nogrp; tactic => rfl
                            clear hJ
                            sym => fsteps_nogrp; tactic => rfl
                      clear hJ
                      sym => fsteps_nogrp; tactic => rfl

#assert_std3 bwen_l0_card_node_propose_k_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedProposeComp
