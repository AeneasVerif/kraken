/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlockCycleAndPins
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2BlockRate`: Tier-2 Block-Cycle & Safeguarded-Start WP (`<= std3`)

Verifies:
1. `bwen_vsolv_monotone_block_cycle_tier2_wp`: composes heterogeneous Tier-2 block updates
   (`bwen_vsolv_update_group_sgl` and `bwen_vsolv_update_group_elitist`) via
   `perturbed_tier2_block_cycle_contraction`, delivering `Tier2CycleProgress` for `P.ng > 0`
   while preserving `Tier1CycleProgress` for `P.ng = 0`.
2. `bwen_vsolv_safeguarded_start_tier2_wp`: refines `bwen_vsolv_safeguarded_start` to deliver
   `Tier2StartOk` (box-feasible finite `β0` with `∃ sβ, P.unifiedObj β0 sβ ≤ P.unifiedObj
   (optZeroClamp P) s0` for all `P.NormBounds (optZeroClamp P) s0`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Disjoint-Block Sweep Composition (`Tier2CycleProgress`) -/

/-- **One-Cycle Tier-2 Disjoint-Block Contraction Progress (`<= std3`):**
Under `Tier2BlockRegime P` and `Tier2Headroom R P.p P.effNg β0 s0`, a single sweep of
`bwen_vsolv_monotone_block_cycle` (`P.ng > 0`) preserves finiteness and box-feasibility and
contracts the unified objective gap `P.unifiedObj βFinal sFinal - P.unifiedObj β* s*` by factor
`R.q_blk < 1` up to the constant per-cycle floor `R.E_cyc`. -/
@[expose] public def Tier2CycleProgress (P : UnifiedProb)
    (cn2Ws gfrobWs betaWs betaWs' : List (BitVec 64)) : Prop :=
  ∀ (R : Tier2BlockRegime P) (s0 : Fin P.effNg → Rat),
    ColNorm2Tier2Ok P cn2Ws →
    GrpFrobOk P R.M_X gfrobWs →
    let β0 : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let βFinal : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
    (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) →
    Tier2Headroom R P.p P.effNg β0 s0 →
    (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) ∧
    P.BoxFeas βFinal ∧
    ∃ sFinal : Fin P.effNg → Rat,
      P.NormBounds βFinal sFinal ∧
      ∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar ≤
          R.q_blk * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) + R.E_cyc

private theorem effNg_le_p (P : UnifiedProb) : P.effNg ≤ P.p := by
  unfold UnifiedProb.effNg
  have hp1 := P.hp.1; have hng := P.hng
  split <;> omega

private theorem gPtr_le_of_le (P : UnifiedProb)
    (a b : Fin (P.effNg + 1)) (hab : a.val ≤ b.val) : P.gPtr a ≤ P.gPtr b := by
  have aux : ∀ d i : Nat, (hi : i + d < P.effNg + 1) →
      P.gPtr ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ ≤ P.gPtr ⟨i + d, hi⟩ := by
    intro d; induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      have hprev : i + d < P.effNg + 1 := Nat.lt_of_succ_lt hi
      have hlt : i + d < P.effNg := Nat.lt_of_succ_lt_succ hi
      exact Nat.le_trans (ih i hprev) (Nat.le_of_lt (P.hgPtrMono ⟨i + d, hlt⟩))
  have hb := b.isLt
  have h1 : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have h := aux (b.val - a.val) a.val (h1.symm ▸ hb)
  have heq : (⟨a.val + (b.val - a.val), h1.symm ▸ hb⟩ : Fin (P.effNg + 1)) = b := Fin.ext h1
  rwa [heq] at h

private theorem gPtr_le_p (P : UnifiedProb) (k : Fin (P.effNg + 1)) : P.gPtr k ≤ P.p := by
  have h := gPtr_le_of_le P k ⟨P.effNg, Nat.lt_succ_self _⟩ (Nat.le_of_lt_succ k.isLt)
  rwa [P.hgPtrLast] at h

private theorem exists_block_of_coord (P : UnifiedProb) (c : Fin P.p) :
    ∃ g : Fin P.effNg, P.g0 g ≤ c.val ∧ c.val < P.g1 g := by
  have aux : ∀ k : Nat, (hk : k ≤ P.effNg) → c.val < P.gPtr ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ g : Fin P.effNg, g.val < k ∧ P.g0 g ≤ c.val ∧ c.val < P.g1 g := by
    intro k; induction k with
    | zero => intro _ hlt; rw [P.hgPtr0] at hlt; omega
    | succ k ih =>
      intro hk hlt
      by_cases hprev : c.val < P.gPtr ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      · obtain ⟨g, hgk, h0, h1⟩ := ih (Nat.le_of_succ_le hk) hprev
        exact ⟨g, Nat.lt_succ_of_lt hgk, h0, h1⟩
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self _, Nat.le_of_not_lt hprev, hlt⟩
  obtain ⟨g, _, h0, h1⟩ := aux P.effNg (Nat.le_refl _) (by rw [P.hgPtrLast]; exact c.isLt)
  exact ⟨g, h0, h1⟩

private theorem rat_sub_le_sub_left {a b c : Rat} (h : b ≤ c) : a - c ≤ a - b := by grind

private theorem ecyc_mono {c ρ ew ev ep a b : Rat}
    (hc : 0 ≤ c) (hρ : 0 < ρ) (hab : a ≤ b) :
    (ew + ev + (c / (2 * ρ)) * (ep + 2 * a)) / (1 + tier2CycleRatioC c ρ) ≤
    (ew + ev + (c / (2 * ρ)) * (ep + 2 * b)) / (1 + tier2CycleRatioC c ρ) := by
  have h1cPos : 0 < 1 + tier2CycleRatioC c ρ := by
    unfold tier2CycleRatioC
    have := rat_div_nonneg (by grind : 0 ≤ 2 * c) (show 0 < ratSq ρ from rat_mul_pos hρ hρ)
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_left (show ep + 2 * a ≤ ep + 2 * b by grind)
    (rat_div_nonneg hc (by grind : 0 < 2 * ρ))
  exact rat_div_le_div_of_nonneg_right (Rat.add_le_add_left.mpr hmul) h1cPos

private theorem finSum_succ_first {m : Nat} (f : Fin (m + 1) → Rat) :
    finSum f = f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun k : Fin m => f k.succ) := by
  have h1 : finSum f = finSum (fun i : Fin (m + 1) =>
      (if i = ⟨0, Nat.zero_lt_succ _⟩ then f ⟨0, Nat.zero_lt_succ _⟩ else 0) +
      (if i = ⟨0, Nat.zero_lt_succ _⟩ then 0 else f i)) :=
    finSum_congr fun i => by by_cases h : i = ⟨0, Nat.zero_lt_succ _⟩ <;> simp [h] <;> grind
  rw [h1, finSum_add, finSum_ite_eq]; congr 1
  unfold finSum; rw [List.finRange_succ, List.foldl_cons]
  have h0 : (0 : Rat) + (fun i : Fin (m + 1) => if i = ⟨0, Nat.zero_lt_succ _⟩ then (0 : Rat)
      else f i) 0 = 0 := by
    have h0eq : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := rfl
    dsimp only; rw [h0eq, ite_eq_left rfl]; grind
  rw [h0, List.foldl_map]
  exact congrArg (fun fn => (List.finRange m).foldl fn 0) (funext fun acc => funext fun k => by
    have hne : k.succ ≠ ⟨0, Nat.zero_lt_succ _⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    dsimp only; rw [ite_eq_right hne])

private theorem finSum_telescope {m : Nat} (f : Fin (m + 1) → Rat) :
    finSum (fun k : Fin m => f k.castSucc - f k.succ) =
      f ⟨0, Nat.zero_lt_succ _⟩ - f ⟨m, Nat.lt_succ_self _⟩ := by
  induction m with
  | zero =>
    have h0 : finSum (fun k : Fin 0 => f k.castSucc - f k.succ) = 0 := rfl
    rw [h0]; grind
  | succ m ih =>
    rw [finSum_succ_first]
    have h1 := ih (fun k : Fin (m + 1) => f k.succ)
    have hcs : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 1)).castSucc =
        (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) := rfl
    have hsc : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 1)).succ =
        (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 1)).succ := rfl
    have heq : finSum (fun k : Fin m => f k.succ.castSucc - f k.succ.succ) =
        finSum (fun k : Fin m => f k.castSucc.succ - f k.succ.succ) :=
      finSum_congr fun _ => rfl
    rw [heq, h1, hcs]; dsimp only [Fin.succ]; grind

/-- Inductive invariant across the `g = 0 .. effNg` block-update loop. -/
private def Tier2SweepInv (P : UnifiedProb) (cn2Ws gfrobWs betaWs0 : List (BitVec 64))
    (k : Nat) (hk : k ≤ P.effNg) (betaWsL rWsL : List (BitVec 64)) : Prop :=
  ∀ (R : Tier2BlockRegime P) (s0 : Fin P.effNg → Rat),
    ColNorm2Tier2Ok P cn2Ws →
    GrpFrobOk P R.M_X gfrobWs →
    (∀ c : Fin P.p, f64IsFinite (betaWs0.getD c.val 0#64) = true) →
    Tier2Headroom R P.p P.effNg (fun c => f64ValRat (betaWs0.getD c.val 0#64)) s0 →
    (∀ c : Fin P.p, f64IsFinite (betaWsL.getD c.val 0#64) = true) ∧
    (∀ i : Fin P.n, f64IsFinite (rWsL.getD i.val 0#64) = true) ∧
    (∀ i : Fin P.n, (f64ValRat (rWsL.getD i.val 0#64) -
      P.res (fun c => f64ValRat (betaWsL.getD c.val 0#64)) i).abs ≤
      tier2DriftBound R (P.gPtr ⟨k, Nat.lt_succ_of_le hk⟩)) ∧
    ∃ (βSeq : Fin (P.effNg + 1) → RVec P.p)
      (sSeq : Fin (P.effNg + 1) → (Fin P.effNg → Rat))
      (w : RVec P.p) (sw : Fin P.effNg → Rat),
      βSeq ⟨0, Nat.zero_lt_succ _⟩ = (fun c => f64ValRat (betaWs0.getD c.val 0#64)) ∧
      sSeq ⟨0, Nat.zero_lt_succ _⟩ = s0 ∧
      βSeq ⟨k, Nat.lt_succ_of_le hk⟩ = (fun c => f64ValRat (betaWsL.getD c.val 0#64)) ∧
      Tier2Headroom R (P.p - P.gPtr ⟨k, Nat.lt_succ_of_le hk⟩) (P.effNg - k)
        (βSeq ⟨k, Nat.lt_succ_of_le hk⟩) (sSeq ⟨k, Nat.lt_succ_of_le hk⟩) ∧
      (∀ c : Fin P.p, P.gPtr ⟨k, Nat.lt_succ_of_le hk⟩ ≤ c.val →
        βSeq ⟨k, Nat.lt_succ_of_le hk⟩ c = βSeq ⟨0, Nat.zero_lt_succ _⟩ c) ∧
      (∀ (g : Fin P.effNg), g.val < k →
        (∀ c : Fin P.p, ¬(P.g0 g ≤ c.val ∧ c.val < P.g1 g) →
          βSeq g.succ c = βSeq g.castSucc c) ∧
        (∀ g' : Fin P.effNg, g' ≠ g → sSeq g.succ g' = sSeq g.castSucc g') ∧
        (∀ c : Fin P.p, P.g0 g ≤ c.val → c.val < P.g1 g →
          βSeq ⟨k, Nat.lt_succ_of_le hk⟩ c = βSeq g.succ c ∧
          (w c).abs ≤ R.M_β ∧ loSat (P.lo c) (w c) ∧ hiSat (P.hi c) (w c) ∧
          (βSeq g.succ c - w c).abs ≤ R.ε_blk) ∧
        (P.gKind g = .groupSgl →
          sSeq g.succ g - sw g ≤ rangeSum (P.g0 g) (P.g1 g) (fun j => (βSeq g.succ j - w j).abs)) ∧
        P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc)) ≤
          (4 / R.ρMin) *
            (P.unifiedObj (βSeq g.castSucc) (sSeq g.castSucc) -
             P.unifiedObj (βSeq g.succ) (sSeq g.succ)) +
          ((P.g1 g - P.g0 g : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
          (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
        ∀ (βFinal wAll : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
          (∀ c : Fin P.p, c.val < P.g0 g → βSeq g.castSucc c = βFinal c) →
          (∀ c : Fin P.p, P.g0 g ≤ c.val → βSeq g.castSucc c = βSeq ⟨0, Nat.zero_lt_succ _⟩ c) →
          (∀ c : Fin P.p, P.g0 g ≤ c.val → c.val < P.g1 g →
            βFinal c = βSeq g.succ c ∧ wAll c = w c) →
          P.BoxFeas βstar → P.NormBounds βstar sStar →
          let D_cyc := normSq (vecSub βFinal (βSeq ⟨0, Nat.zero_lt_succ _⟩))
          let Δ2 := normSq (vecSub βFinal wAll)
          let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
          P.blockPen g βstar (sStar g) - P.blockPen g wAll (sw g) -
            rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr wAll j * (βstar j - wAll j)) ≥
            -(1 / (2 * R.ρMin)) *
              (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
               4 * ratSq R.L_max *
                 (P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc)) +
                  2 * P.blockNormSq g (vecSub βFinal wAll))) -
              2 * R.M_w * (R.T0_sgl / pow2Nat 100))

private theorem tier2_sweep_init_pure {P : UnifiedProb}
    {cn2Ws gfrobWs betaWs0 rWs1 : List (BitVec 64)}
    (hRefr : ∀ (R : Tier2BlockRegime P),
      (∀ c : Fin P.p, f64IsFinite (betaWs0.getD c.val 0#64) = true) →
      (∀ c : Fin P.p, (f64ValRat (betaWs0.getD c.val 0#64)).abs ≤ R.M_β) →
      (∀ i : Fin P.n, f64IsFinite (rWs1.getD i.val 0#64) = true ∧
        (f64ValRat (rWs1.getD i.val 0#64) -
          P.res (fun c => f64ValRat (betaWs0.getD c.val 0#64)) i).abs ≤ tier2DriftBound R 0)) :
    Tier2SweepInv P cn2Ws gfrobWs betaWs0 0 (Nat.zero_le _) betaWs0 rWs1 := by
  intro R s0 _ _ hβ0Fin hHead0
  have hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs0.getD c.val 0#64)).abs ≤ R.M_β :=
    fun c => tier2Headroom_abs_le hHead0 c
  have hr1 := hRefr R hβ0Fin hβBd
  refine ⟨hβ0Fin, fun i => (hr1 i).1, fun i => by rw [P.hgPtr0]; exact (hr1 i).2,
    fun _ => (fun c => f64ValRat (betaWs0.getD c.val 0#64)), fun _ => s0,
    fun c => f64ValRat (betaWs0.getD c.val 0#64), s0, rfl, rfl, rfl, ?_, fun _ _ => rfl,
    fun g hg => by omega⟩
  rw [P.hgPtr0, Nat.sub_zero, Nat.sub_zero]; exact hHead0

private theorem tier2_sweep_step_pure {P : UnifiedProb}
    {cn2Ws gfrobWs betaWs0 betaWsL rWsL betaWs' rWs' : List (BitVec 64)}
    {k : Nat} (hk : k < P.effNg)
    (hInv : Tier2SweepInv P cn2Ws gfrobWs betaWs0 k (Nat.le_of_lt hk) betaWsL rWsL)
    (hStep : Tier2GroupStepOk P ⟨k, hk⟩ cn2Ws gfrobWs betaWsL rWsL betaWs' rWs') :
    Tier2SweepInv P cn2Ws gfrobWs betaWs0 (k + 1) hk betaWs' rWs' := by
  intro R s0 hcn2 hgfrob hβ0Fin hHead0
  obtain ⟨hβLFin, hrLFin, hrLDrift, βSeq, sSeq, w, sw,
    hβ0Eq, hs0Eq, hβkEq, hHeadK, hRem0, hPrev⟩ := hInv R s0 hcn2 hgfrob hβ0Fin hHead0
  let gF : Fin P.effNg := ⟨k, hk⟩
  have hg0Eq : P.g0 gF = P.gPtr ⟨k, Nat.lt_succ_of_lt hk⟩ := rfl
  have hg1Eq : P.g1 gF = P.gPtr ⟨k + 1, Nat.succ_lt_succ hk⟩ := rfl
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hHeadG : Tier2Headroom R (P.g1 gF - P.g0 gF) 1
      (fun c => f64ValRat (betaWsL.getD c.val 0#64)) (sSeq ⟨k, Nat.lt_succ_of_lt hk⟩) := by
    rw [← hβkEq]
    exact tier2Headroom_weaken (by rw [← hg0Eq]; omega) (by omega) hHeadK
  obtain ⟨hβ'Fin, hBox', hr'Fin, hr'Drift, s', wBlk, sw_g,
    hnb', hs'Eq, hsw, hwP, hsD, hObj', hDesc', hOpt'⟩ :=
    hStep.2 R (sSeq ⟨k, Nat.lt_succ_of_lt hk⟩) hcn2 (fun _ _ => hgfrob) hβLFin hrLFin
      (hg0Eq.symm ▸ hrLDrift) hHeadG
  let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
  let βSeq' : Fin (P.effNg + 1) → RVec P.p := fun t => if t.val = k + 1 then β' else βSeq t
  let sSeq' : Fin (P.effNg + 1) → (Fin P.effNg → Rat) :=
    fun t => if t.val = k + 1 then s' else sSeq t
  let w' : RVec P.p := fun c => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then wBlk c else w c
  let sw' : Fin P.effNg → Rat := fun g => if g = gF then sw_g else sw g
  have hHeadNext : Tier2Headroom R (P.p - P.gPtr ⟨k + 1, Nat.succ_lt_succ hk⟩) (P.effNg - (k + 1))
      β' s' := by
    refine ⟨hBox', hnb', ?_⟩
    have hc1 : ((P.p - P.gPtr ⟨k, Nat.lt_succ_of_lt hk⟩ : Nat) : Rat) =
        ((P.p - P.gPtr ⟨k + 1, Nat.succ_lt_succ hk⟩ : Nat) : Rat) +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) := by
      have : P.p - P.gPtr ⟨k, Nat.lt_succ_of_lt hk⟩ =
          (P.p - P.gPtr ⟨k + 1, Nat.succ_lt_succ hk⟩) + (P.g1 gF - P.g0 gF) := by
        rw [← hg0Eq, ← hg1Eq]; omega
      rw [this, Rat.natCast_add]
    have hc2 : ((P.effNg - k : Nat) : Rat) = ((P.effNg - (k + 1) : Nat) : Rat) + 1 := by
      have : P.effNg - k = (P.effNg - (k + 1)) + 1 := by omega
      rw [this, Rat.natCast_add]; rfl
    have hH := hHeadK.2.2; rw [hβkEq, hc1, hc2] at hH; grind
  have hLocV : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
      β' c = βSeq ⟨k, Nat.lt_succ_of_lt hk⟩ c := fun c hc => by
    rw [hβkEq]; exact congrArg f64ValRat (hStep.1 c hc)
  refine ⟨hβ'Fin, hr'Fin, hg1Eq ▸ hr'Drift, βSeq', sSeq', w', sw', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [βSeq']; rw [ite_eq_right (by omega), hβ0Eq]
  · dsimp only [sSeq']; rw [ite_eq_right (by omega), hs0Eq]
  · dsimp only [βSeq']; simp [β']
  · dsimp only [βSeq', sSeq']; simp only [↓reduceIte]; exact hHeadNext
  · intro c hc
    dsimp only [βSeq']; simp only [↓reduceIte, show (0 : Nat) ≠ k + 1 by omega]
    have hnot : ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) := by rw [hg1Eq]; omega
    rw [hLocV c hnot]
    exact hRem0 c (by rw [← hg0Eq]; omega)
  · intro g hgLt
    by_cases hgk : g = gF
    · subst hgk
      have hcs : gF.castSucc.val = k := rfl
      have hsc : gF.succ.val = k + 1 := rfl
      have hβcs : βSeq' gF.castSucc = βSeq ⟨k, Nat.lt_succ_of_lt hk⟩ := by
        dsimp only [βSeq']; rw [ite_eq_right (by omega)]; rfl
      have hscs : sSeq' gF.castSucc = sSeq ⟨k, Nat.lt_succ_of_lt hk⟩ := by
        dsimp only [sSeq']; rw [ite_eq_right (by omega)]; rfl
      have hβsc : βSeq' gF.succ = β' := by dsimp only [βSeq']; rw [ite_eq_left hsc]
      have hssc : sSeq' gF.succ = s' := by dsimp only [sSeq']; rw [ite_eq_left hsc]
      rw [hβcs, hscs, hβsc, hssc]
      refine ⟨fun c hc => hLocV c hc, hs'Eq, fun c hc0 hc1 => ?_, ?_, ?_, ?_⟩
      · dsimp only [βSeq', w', β']
        simp only [↓reduceIte, hc0, hc1, and_self]
        exact ⟨trivial, hwP c hc0 hc1⟩
      · intro hkS
        have hswE : sw' gF = sw_g := by dsimp only [sw']; simp
        rw [hswE]
        have h1 := hsD hkS
        have hc : rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β' j - w' j).abs) =
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β' j - wBlk j).abs) :=
          rangeSum_congr fun j h0 h1 => by dsimp only [w']; simp [h0, h1]
        rw [hc]; exact h1
      · rw [hβkEq]; exact hDesc'
      · intro βFinal wAll βstar sStar hLt hGe hEq hst hsst
        have hswE : sw' gF = sw_g := by dsimp only [sw']; simp
        rw [hswE]
        have hβ0' : βSeq' ⟨0, Nat.zero_lt_succ _⟩ = βSeq ⟨0, Nat.zero_lt_succ _⟩ := by
          dsimp only [βSeq']; rw [ite_eq_right (by omega)]
        rw [hβ0'] at hGe ⊢
        have hEq' : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
            βFinal c = β' c ∧ wAll c = wBlk c := fun c h0 h1 => by
          have ⟨a, b⟩ := hEq c h0 h1
          dsimp only [w'] at b; simp only [h0, h1, and_self, ↓reduceIte] at b
          exact ⟨a, b⟩
        rw [hβkEq] at hLt hGe ⊢
        exact hOpt' (βSeq ⟨0, Nat.zero_lt_succ _⟩) βFinal wAll βstar sStar
          hLt hGe hEq' hst hsst
    · have hgltK : g.val < k := by
        have hne : g.val ≠ k := fun h => hgk (Fin.ext h); omega
      have hcs : βSeq' g.castSucc = βSeq g.castSucc := by
        dsimp only [βSeq']; rw [Fin.val_castSucc, ite_eq_right (show g.val ≠ k + 1 by omega)]
      have hsc : βSeq' g.succ = βSeq g.succ := by
        dsimp only [βSeq']; rw [Fin.val_succ, ite_eq_right (show g.val + 1 ≠ k + 1 by omega)]
      have hscs : sSeq' g.castSucc = sSeq g.castSucc := by
        dsimp only [sSeq']; rw [Fin.val_castSucc, ite_eq_right (show g.val ≠ k + 1 by omega)]
      have hssc : sSeq' g.succ = sSeq g.succ := by
        dsimp only [sSeq']; rw [Fin.val_succ, ite_eq_right (show g.val + 1 ≠ k + 1 by omega)]
      have hg1Le : P.g1 g ≤ P.g0 gF :=
        gPtr_le_of_le P g.succ gF.castSucc (Nat.succ_le_of_lt hgltK)
      have hPrevG := hPrev g hgltK
      have hswE : sw' g = sw g := by dsimp only [sw']; rw [ite_eq_right hgk]
      have hwEq : ∀ c : Fin P.p, P.g0 g ≤ c.val → c.val < P.g1 g → w' c = w c := fun c _ h1 => by
        dsimp only [w']; rw [ite_eq_right (by omega)]
      rw [hcs, hsc, hscs, hssc, hswE]
      refine ⟨hPrevG.1, hPrevG.2.1, fun c hc0 hc1 => ?_, ?_, hPrevG.2.2.2.2.1, ?_⟩
      · rw [hwEq c hc0 hc1]
        have hnot : ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) := by omega
        have hcur : βSeq' ⟨k + 1, Nat.succ_lt_succ hk⟩ c = βSeq ⟨k, Nat.lt_succ_of_lt hk⟩ c := by
          dsimp only [βSeq']; simp only [↓reduceIte]; exact hLocV c hnot
        rw [hcur]; exact hPrevG.2.2.1 c hc0 hc1
      · intro hkS
        have hc : rangeSum (P.g0 g) (P.g1 g) (fun j => (βSeq g.succ j - w' j).abs) =
            rangeSum (P.g0 g) (P.g1 g) (fun j => (βSeq g.succ j - w j).abs) :=
          rangeSum_congr fun j h0 h1 => by rw [hwEq j h0 h1]
        rw [hc]; exact hPrevG.2.2.2.1 hkS
      · intro βFinal wAll βstar sStar hLt hGe hEq hst hsst
        have hβ0' : βSeq' ⟨0, Nat.zero_lt_succ _⟩ = βSeq ⟨0, Nat.zero_lt_succ _⟩ := by
          dsimp only [βSeq']; rw [ite_eq_right (by omega)]
        rw [hβ0'] at hGe ⊢
        have hEq' : ∀ c : Fin P.p, P.g0 g ≤ c.val → c.val < P.g1 g →
            βFinal c = βSeq g.succ c ∧ wAll c = w c := fun c h0 h1 => by
          have ⟨a, b⟩ := hEq c h0 h1; rw [hwEq c h0 h1] at b; exact ⟨a, b⟩
        exact hPrevG.2.2.2.2.2 βFinal wAll βstar sStar hLt hGe hEq' hst hsst

private theorem tier2_sweep_finish_pure {P : UnifiedProb}
    {cn2Ws gfrobWs betaWs0 betaWsEnd rWsEnd : List (BitVec 64)}
    (hInv : Tier2SweepInv P cn2Ws gfrobWs betaWs0 P.effNg (Nat.le_refl _) betaWsEnd rWsEnd) :
    Tier2CycleProgress P cn2Ws gfrobWs betaWs0 betaWsEnd := by
  intro R s0 hcn2 hgfrob β0_ βFinal_ hβ0Fin hHead0
  obtain ⟨hβEndFin, _, _, βSeq, sSeq, w, sw, hβ0Eq, hs0Eq, hβEndEq, hHeadEnd, _, hAll⟩ :=
    hInv R s0 hcn2 hgfrob hβ0Fin hHead0
  let β0 := βSeq ⟨0, Nat.zero_lt_succ _⟩
  let βFinal := βSeq ⟨P.effNg, Nat.lt_succ_self _⟩
  let sFinal := sSeq ⟨P.effNg, Nat.lt_succ_self _⟩
  have hLocAll : ∀ (g : Fin P.effNg) (c : Fin P.p),
      ¬(P.g0 g ≤ c.val ∧ c.val < P.g1 g) → βSeq g.succ c = βSeq g.castSucc c :=
    fun g c hc => (hAll g g.isLt).1 c hc
  have hAgreeLt : ∀ (g : Fin P.effNg) (c : Fin P.p),
      c.val < P.g0 g → βSeq g.castSucc c = βFinal c := by
    intro g c hlt
    have aux : ∀ d : Nat, (hd : g.val + d ≤ P.effNg) →
        βSeq ⟨g.val + d, by omega⟩ c = βSeq g.castSucc c := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hstep := hLocAll ⟨g.val + d, by omega⟩ c (by
          have hge : P.g0 g ≤ P.g0 ⟨g.val + d, by omega⟩ :=
            gPtr_le_of_le P g.castSucc (⟨g.val + d, by omega⟩ : Fin P.effNg).castSucc
              (by dsimp; omega)
          omega)
        exact hstep.trans (ih (by omega))
    have h := aux (P.effNg - g.val) (by omega)
    have heq : (⟨g.val + (P.effNg - g.val), by omega⟩ : Fin (P.effNg + 1)) =
        ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at h; exact h.symm
  have hAgreeGe : ∀ (g : Fin P.effNg) (c : Fin P.p), P.g0 g ≤ c.val → βSeq g.castSucc c = β0 c := by
    intro g c hge
    have aux : ∀ k : Nat, (hk : k ≤ g.val) → βSeq ⟨k, by omega⟩ c = β0 c := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hstep := hLocAll ⟨k, by omega⟩ c (by
          have hle : P.g1 ⟨k, by omega⟩ ≤ P.g0 g :=
            gPtr_le_of_le P (⟨k, by omega⟩ : Fin P.effNg).succ g.castSucc (by dsimp; omega)
          omega)
        exact hstep.trans (ih (by omega))
    exact aux g.val (Nat.le_refl _)
  have hsFinalEq : ∀ g : Fin P.effNg, sFinal g = sSeq g.succ g := by
    intro g
    have aux : ∀ d : Nat, (hd : g.val + 1 + d ≤ P.effNg) →
        sSeq ⟨g.val + 1 + d, by omega⟩ g = sSeq g.succ g := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hne : g ≠ ⟨g.val + 1 + d, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hstep := (hAll ⟨g.val + 1 + d, by omega⟩ (by omega)).2.1 g hne
        exact hstep.trans (ih (by omega))
    have h := aux (P.effNg - (g.val + 1)) (by omega)
    have heq : (⟨g.val + 1 + (P.effNg - (g.val + 1)), by omega⟩ : Fin (P.effNg + 1)) =
        ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at h; exact h
  have hwAll : ∀ c : Fin P.p, (w c).abs ≤ R.M_β ∧ (βFinal c - w c).abs ≤ R.ε_blk := by
    intro c
    obtain ⟨g, h0, h1⟩ := exists_block_of_coord P c
    have hc := (hAll g g.isLt).2.2.1 c h0 h1
    exact ⟨hc.2.1, by dsimp only [βFinal]; rw [hc.1]; exact hc.2.2.2.2⟩
  have hEw : P.unifiedObj βFinal sFinal - P.unifiedObj w sw ≤ R.E_w := by
    refine P.unifiedObj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.hMw
      R.ε_blk_nonneg R.hX R.hy R.hlam R.hrhoHi R.hgwHi
      (fun c => (hwAll c).1) (fun c => (hwAll c).2) fun g hkS => ?_
    rw [hsFinalEq g]
    have h1 := (hAll g g.isLt).2.2.2.1 hkS
    have hcongr : rangeSum (P.g0 g) (P.g1 g) (fun j => (βSeq g.succ j - w j).abs) =
        P.blockL1 g (vecSub βFinal w) :=
      rangeSum_congr fun j h0 h1 => by rw [← ((hAll g g.isLt).2.2.1 j h0 h1).1]; rfl
    rwa [hcongr] at h1
  have hEffLeP : (P.effNg : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (effNg_le_p P)
  have hVirtTermNN : 0 ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) R.hMw)
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
  have hSumVirt :
      finSum (fun _ : Fin P.effNg => 2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ≤ R.E_virt := by
    rw [finSum_const]; unfold Tier2BlockRegime.E_virt
    exact Rat.mul_le_mul_of_nonneg_right hEffLeP hVirtTermNN
  have hDesc : finSum (fun g : Fin P.effNg =>
        P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) ≤
      (4 / R.ρMin) * (P.unifiedObj β0 s0 - P.unifiedObj βFinal sFinal) + R.E_path := by
    have hsum := finSum_le fun g : Fin P.effNg => (hAll g g.isLt).2.2.2.2.1
    rw [finSum_add, finSum_add, finSum_mul_left,
      finSum_telescope (fun k => P.unifiedObj (βSeq k) (sSeq k)), hs0Eq] at hsum
    have hmulR : finSum (fun g : Fin P.effNg =>
          ((P.g1 g - P.g0 g : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk)) =
        (P.p : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) := by
      have hc : finSum (fun g : Fin P.effNg =>
            ((P.g1 g - P.g0 g : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk)) =
          finSum (fun g : Fin P.effNg =>
            ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) * ((P.g1 g - P.g0 g : Nat) : Rat)) :=
        finSum_congr fun _ => by grind
      rw [hc, finSum_mul_left, P.finSum_blockSize_eq_p]; grind
    rw [hmulR, finSum_mul_left] at hsum
    have hm := Rat.mul_le_mul_of_nonneg_left hSumVirt
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
    unfold Tier2BlockRegime.E_path; grind
  have hΔ2Le : normSq (vecSub βFinal w) ≤ R.Δ2_bd := by
    unfold normSq vecSub Tier2BlockRegime.Δ2_bd
    rw [← finSum_const (n := P.p)]
    refine finSum_le fun c => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn R.ε_blk_nonneg]; exact (hwAll c).2
  refine ⟨hβEndFin, by dsimp only [βFinal_]; rw [← hβEndEq]; exact hHeadEnd.1,
    sFinal, by dsimp only [βFinal_]; rw [← hβEndEq]; exact hHeadEnd.2.1,
    fun βstar sStar hstar hsStar => ?_⟩
  have hOpt :
      let D_cyc := normSq (vecSub βFinal β0)
      let Δ2 := normSq (vecSub βFinal w)
      finSum (fun g : Fin P.effNg =>
        P.blockPen g βstar (sStar g) - P.blockPen g w (sw g) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j))) ≥
        -(1 / (2 * R.ρMin)) *
          (R.C_glob * (D_cyc + 2 * Δ2) +
           R.C_loc * (finSum (fun g : Fin P.effNg =>
              P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) +
            2 * finSum (fun g : Fin P.effNg => P.blockNormSq g (vecSub βFinal w)))) -
          R.E_virt := by
    dsimp only
    have hsum := finSum_le fun g : Fin P.effNg =>
      (hAll g g.isLt).2.2.2.2.2 βFinal w βstar sStar (hAgreeLt g) (hAgreeGe g)
        (fun c h0 h1 => ⟨((hAll g g.isLt).2.2.1 c h0 h1).1, rfl⟩) hstar hsStar
    have hsplit : finSum (fun g : Fin P.effNg =>
          -(1 / (2 * R.ρMin)) *
            (4 * ((P.g1 g - P.g0 g : Nat) : Rat) * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) *
              (normSq (vecSub βFinal β0) + 2 * normSq (vecSub βFinal w)) +
             4 * ratSq R.L_max *
               (P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc)) +
                2 * P.blockNormSq g (vecSub βFinal w))) -
            2 * R.M_w * (R.T0_sgl / pow2Nat 100)) =
        -(1 / (2 * R.ρMin)) *
          (R.C_glob * (normSq (vecSub βFinal β0) + 2 * normSq (vecSub βFinal w)) +
           R.C_loc * (finSum (fun g : Fin P.effNg =>
              P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) +
            2 * finSum (fun g : Fin P.effNg => P.blockNormSq g (vecSub βFinal w)))) -
          finSum (fun _ : Fin P.effNg => 2 * R.M_w * (R.T0_sgl / pow2Nat 100)) := by
      rw [finSum_sub, finSum_mul_left, finSum_add]
      have h1 : finSum (fun g : Fin P.effNg =>
            4 * ((P.g1 g - P.g0 g : Nat) : Rat) * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) *
              (normSq (vecSub βFinal β0) + 2 * normSq (vecSub βFinal w))) =
          R.C_glob * (normSq (vecSub βFinal β0) + 2 * normSq (vecSub βFinal w)) := by
        have hc : finSum (fun g : Fin P.effNg =>
              4 * ((P.g1 g - P.g0 g : Nat) : Rat) * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) *
                (normSq (vecSub βFinal β0) + 2 * normSq (vecSub βFinal w))) =
            finSum (fun g : Fin P.effNg =>
              (4 * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) *
                (normSq (vecSub βFinal β0) + 2 * normSq (vecSub βFinal w))) *
                ((P.g1 g - P.g0 g : Nat) : Rat)) :=
          finSum_congr fun _ => by grind
        rw [hc, finSum_mul_left, P.finSum_blockSize_eq_p]; unfold Tier2BlockRegime.C_glob; grind
      have h2 : finSum (fun g : Fin P.effNg =>
            4 * ratSq R.L_max *
              (P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc)) +
               2 * P.blockNormSq g (vecSub βFinal w))) =
          R.C_loc * (finSum (fun g : Fin P.effNg =>
              P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) +
            2 * finSum (fun g : Fin P.effNg => P.blockNormSq g (vecSub βFinal w))) := by
        rw [finSum_mul_left, finSum_add, finSum_mul_left]; unfold Tier2BlockRegime.C_loc; rfl
      rw [h1, h2]
    rw [hsplit] at hsum
    exact Rat.le_trans (rat_sub_le_sub_left hSumVirt) hsum
  have hCglobNN : 0 ≤ R.C_glob := by
    unfold Tier2BlockRegime.C_glob
    have hinner : 0 ≤ ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w :=
      Rat.add_nonneg (ratSq_nonneg R.L_corr)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (ratSq_nonneg R.M_w))
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.natCast_nonneg (a := P.p))) hinner
  have hClocNN : 0 ≤ R.C_loc :=
    Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg R.L_max)
  have hMain := P.perturbed_tier2_block_cycle_contraction R.hρMinPos hCglobNN hClocNN
    βSeq sSeq w sw hstar hsStar hLocAll hEw hOpt (hs0Eq ▸ hDesc)
  have hEcycLe :
      (R.E_w + R.E_virt + ((R.C_glob + R.C_loc) / (2 * R.ρMin)) *
          (R.E_path + 2 * normSq (vecSub βFinal w))) /
        (1 + tier2CycleRatioC (R.C_glob + R.C_loc) R.ρMin) ≤ R.E_cyc := by
    have hCeq : R.C_glob + R.C_loc = R.C_blk := rfl
    rw [hCeq]; unfold Tier2BlockRegime.E_cyc
    exact ecyc_mono R.C_blk_nonneg R.hρMinPos hΔ2Le
  dsimp only [β0_, βFinal_]
  have hMain' : P.unifiedObj (fun c => f64ValRat (betaWsEnd.getD c.val 0#64)) sFinal -
        P.unifiedObj βstar sStar ≤
      R.q_blk * (P.unifiedObj (fun c => f64ValRat (betaWs0.getD c.val 0#64)) s0 -
        P.unifiedObj βstar sStar) +
      (R.E_w + R.E_virt + ((R.C_glob + R.C_loc) / (2 * R.ρMin)) *
          (R.E_path + 2 * normSq (vecSub βFinal w))) /
        (1 + tier2CycleRatioC (R.C_glob + R.C_loc) R.ρMin) := by
    dsimp only [βFinal, sFinal]
    change P.unifiedObj (fun c => f64ValRat (betaWsEnd.getD c.val 0#64))
        (sSeq ⟨P.effNg, Nat.lt_succ_self _⟩) - P.unifiedObj βstar sStar ≤
      tier2CycleFactorQ (R.C_glob + R.C_loc) R.ρMin *
        (P.unifiedObj (fun c => f64ValRat (betaWs0.getD c.val 0#64)) s0 -
          P.unifiedObj βstar sStar) + _
    rw [← hβEndEq, ← hβ0Eq, ← hs0Eq]; exact hMain
  exact Rat.le_trans hMain' (Rat.add_le_add_left.mpr hEcycLe)

/-! ## 2. Rate-Refined WP Proof for `bwen_vsolv_monotone_block_cycle` (`<= std3`) -/

/-- Rate-refined contract for `bwen_vsolv_monotone_block_cycle` delivering BOTH
`Tier1CycleProgress` (`P.ng = 0`) AND `Tier2CycleProgress` (`P.ng > 0`). -/
@[expose] public def bwenVsolvMonotoneBlockCycleTier2Spec : Spec [i64, i64] [f64] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        (P.ng = 0 → Tier1CycleProgress P sb.cn2Ws sb.betaWs sb'.betaWs) →
        (P.ng > 0 → Tier2CycleProgress P sb.cn2Ws sb.gfrobWs sb.betaWs sb'.betaWs) →
        Q (md, ()) m'

public theorem bwenVsolvMonotoneBlockCycleTier2Spec_implies {xs m Q X}
    (h : bwenVsolvMonotoneBlockCycleSpec xs m Q X) :
    bwenVsolvMonotoneBlockCycleTier2Spec xs m Q X := by
  rcases xs with ⟨probPtr, stPtr, ⟨⟩⟩
  rcases h with ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hQ⟩
  exact ⟨ps, pb, P, st, sb, R, hm, hVal, hWf,
    fun md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hm' hT1 _ =>
      hQ md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hm' hT1⟩

private def BlockPreserved (sb sbL : VsolvBufs) : Prop :=
  sbL.thetaWs = sb.thetaWs ∧ sbL.scrBs = sb.scrBs ∧ sbL.cn2Ws = sb.cn2Ws ∧
  sbL.cnhWs = sb.cnhWs ∧ sbL.gfrobWs = sb.gfrobWs ∧ sbL.w2nWs = sb.w2nWs ∧
  sbL.betaPrevWs = sb.betaPrevWs ∧ sbL.rTmpWs = sb.rTmpWs

private theorem blockPreserved_refl (sb : VsolvBufs) : BlockPreserved sb sb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vsolv_view_hdrs {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
        st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
        st.cert.errCode, st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem BwenVsolvStateMem
    BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords at hm
  simp only [List.cons_append, List.nil_append] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem vsolv_view_grp_kind {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array64 ps.pGroupW pb.gWws ⋆
        VsolvStateMem stPtr st sb ⋆ R)) m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  simp only [hne, ↓reduceIte] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem vsolv_ccd_split {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m) :
    (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR sb.rWs ⋆
      array64 st.pColNorm2 sb.cn2Ws ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNormHi sb.cnhWs ⋆
        array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold VsolvStateMem at hm; exact sep_cast hm (by ac_rfl)

private theorem vsolv_ccd_join {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs' rWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 st.pBeta betaWs' ⋆ array64 st.pR rWs' ⋆
      array64 st.pColNorm2 sb.cn2Ws ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNormHi sb.cnhWs ⋆
        array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) m) :
    (ProbMem probPtr ps pb ⋆
      VsolvStateMem stPtr st { sb with betaWs := betaWs', rWs := rWs' } ⋆ R) m := by
  unfold VsolvStateMem; exact sep_cast hm (by ac_rfl)

private theorem vsolv_refr_split {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m) :
    (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR sb.rWs ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold VsolvStateMem at hm; exact sep_cast hm (by ac_rfl)

private theorem vsolv_refr_join {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {rWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR rWs' ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m) :
    (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st { sb with rWs := rWs' } ⋆ R) m := by
  unfold VsolvStateMem; exact sep_cast hm (by ac_rfl)

private theorem decodeBlockKind_cases {k : BitVec 32} {bk : BlockKind}
    (h : decodeBlockKind k.toNat = some bk) :
    (k = 2#32 → bk = .groupSgl) ∧ (k ≠ 2#32 → bk = .bwen ∨ bk = .elitist) := by
  unfold decodeBlockKind at h
  constructor
  · intro h2; rw [h2] at h; simp at h; exact h.symm
  · intro hne
    have hne2 : k.toNat ≠ 2 := fun h2 => hne (BitVec.eq_of_toNat_eq h2)
    cases hk : k.toNat with
    | zero => rw [hk] at h; simp at h; exact Or.inl h.symm
    | succ m =>
      cases m with
      | zero => rw [hk] at h; simp at h; exact Or.inr h.symm
      | succ m2 =>
        cases m2 with
        | zero => exact absurd hk hne2
        | succ _ => rw [hk] at h; simp at h

/-- `bwen_vsolv_monotone_block_cycle` satisfies `bwenVsolvMonotoneBlockCycleTier2Spec` (`<= std3`),
delivering `Tier2CycleProgress` across heterogeneous Tier-2 blocks (`P.ng > 0`). -/
public theorem bwen_vsolv_monotone_block_cycle_tier2_wp (Γ : Env)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hCcd : Γ.Has "bwen_vsolv_monotone_ccd_cycle" bwenVsolvMonotoneCcdCycleSpec)
    (hElit : Γ.Has "bwen_vsolv_update_group_elitist" bwenVsolvUpdateGroupElitistRateSpec)
    (hSgl : Γ.Has "bwen_vsolv_update_group_sgl" bwenVsolvUpdateGroupSglRateSpec) :
    ∀ xs m Q X, bwenVsolvMonotoneBlockCycleTier2Spec xs m Q X →
      Func.wp Γ bwen_vsolv_monotone_block_cycle_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hQ⟩
  unfold Func.wp bwen_vsolv_monotone_block_cycle_body
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hPngLe : P.ng ≤ P.p := P.hng
  have hEffNgLe : P.effNg ≤ bwenMaxDim := by
    unfold UnifiedProb.effNg; have := P.hp.1; split <;> omega
  have hmHdr := vsolv_view_hdrs hm
  sym =>
    fsteps_nogrp
    · -- Branch 1: `prob->n_groups == 0ULL` -> `bwen_vsolv_monotone_ccd_cycle`
      ftactic =>
        have hNg0 : ps.nGroups = 0#64 := by assumption
        have hP0 : P.ng = 0 := by rw [← hPng, hNg0]; rfl
        refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, st.pColNorm2, ())) rfl
          (hCcd (probPtr, st.pBeta, st.pR, st.pColNorm2, ()) mem _ X
            ⟨ps, pb, P, sb.betaWs, sb.rWs, sb.cn2Ws, _, vsolv_ccd_split hm, hVal,
              hWf.1, hWf.2.2.2.2.2.2.1, hWf.2.2.2.1,
              fun md betaWs' rWs' m' hbL hrL hm' hProg => ?_⟩)
        let sb' : VsolvBufs := { sb with betaWs := betaWs', rWs := rWs' }
        have hWf' : VsolvBufsWf P.n P.p P.ng st sb' := by
          rcases hWf with ⟨_, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
          exact ⟨hbL, h2, h3, h4, h5, h6, hrL, h8, h9, h10, h11⟩
        sym =>
          fsteps_nogrp
          tactic =>
            exact hQ md sb' m' rfl rfl rfl rfl rfl rfl rfl rfl hWf'
              (vsolv_ccd_join hm') (fun _ => hProg) (fun hpos => by omega)
    · -- Branch 2: `prob->n_groups != 0ULL` -> refresh residual + heterogeneous block sweep!
      ftactic =>
        have hNgNe : ps.nGroups ≠ 0#64 := by assumption
        have hPpos : P.ng > 0 := by
          cases h : P.ng with
          | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hNgNe
          | succ _ => exact Nat.succ_pos _
        have hPngNe : P.ng ≠ 0 := by omega
        have hEffEq : ps.nGroups.toNat = P.effNg := by
          unfold UnifiedProb.effNg; simp [beq_false_of_ne hPngNe, hPng]
        have hKindLen : pb.gKindWs.length = P.ng :=
          (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2.1
        refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, ())) rfl
          (hRefr (probPtr, st.pBeta, st.pR, ()) mem _ X
            ⟨ps, pb, P, sb.betaWs, sb.rWs, _, vsolv_refr_split hm, hVal,
              hWf.1, hWf.2.2.2.2.2.2.1,
              fun rWs1 m1 hrL1 hm1 hRefrAcc => ?_⟩)
        let sb1 : VsolvBufs := { sb with rWs := rWs1 }
        have hWf1 : VsolvBufsWf P.n P.p P.ng st sb1 := by
          rcases hWf with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
          exact ⟨h1, h2, h3, h4, h5, h6, hrL1, h8, h9, h10, h11⟩
        have hm1Pack : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb1 ⋆ R) m1 :=
          vsolv_refr_join hm1
        have hm1Hdr := vsolv_view_hdrs hm1Pack
        have hInitSweep : Tier2SweepInv P sb.cn2Ws sb.gfrobWs sb.betaWs 0 (Nat.zero_le _)
            sb1.betaWs sb1.rWs :=
          tier2_sweep_init_pure fun Reg hβ0Fin hβBd => by
            have htr := tier2_refresh_residual_drift Reg hβBd
            exact htr.2.2.2 rWs1 (hRefrAcc Reg.M_r htr.1 hβ0Fin htr.2.1 htr.2.2.1)
        clear hm hmHdr hm1 hRefrAcc
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJng : ∀ (ng : BitVec 64), ng.toNat = P.effNg → J (ng, ()) m1 := by
              intro ng hngEq
              apply hJ (ng, ()) m1
              refine wp_loop_inv (ts := [f64, i64])
                (fun (_, g, ()) ml => ∃ hgLe : g.toNat ≤ P.effNg,
                  ∃ sbL : VsolvBufs,
                    BlockPreserved sb sbL ∧
                    VsolvBufsWf P.n P.p P.ng st sbL ∧
                    (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sbL ⋆ R) ml ∧
                    Tier2SweepInv P sb.cn2Ws sb.gfrobWs sb.betaWs g.toNat hgLe sbL.betaWs sbL.rWs)
                (fun (_, g, ()) _ => P.effNg - g.toNat)
                (fun Jg hJg => ?_)
                (fun Jg (maxDiff, g, ()) ml hinvG ihG => ?_)
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨Nat.zero_le _, sb1, blockPreserved_refl sb, hWf1, hm1Pack, hInitSweep⟩
              · rcases hinvG with ⟨hgLe, sbL, hPres, hWfL, hml, hSweep⟩
                sym =>
                  fsteps_nogrp
                  · -- Loop body (`g < ng`)
                    fstep
                    ftactic =>
                      have hgLt : g.toNat < P.effNg := by
                        dsimp only [UnifiedProb.effNg] at hngEq ⊢; omega
                      have hg1 := bv64_add1_toNat g (by unfold bwenMaxDim at hEffNgLe; omega)
                      have hJk : ∀ kd : BitVec 32,
                          decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩) →
                          J (kd, ()) ml := by
                        intro kd hkd
                        apply hJ (kd, ()) ml
                        sym =>
                          fstep
                          ftactic =>
                            have hJd : ∀ (d : BitVec 64) (sbL' : VsolvBufs) (ml' : Mem 64),
                                BlockPreserved sb sbL' →
                                VsolvBufsWf P.n P.p P.ng st sbL' →
                                (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sbL' ⋆ R) ml' →
                                Tier2GroupStepOk P ⟨g.toNat, hgLt⟩ sb.cn2Ws sb.gfrobWs
                                  sbL.betaWs sbL.rWs sbL'.betaWs sbL'.rWs →
                                J (d, ()) ml' := by
                              intro d sbL' ml' hPres' hWfL' hml' hStep
                              apply hJ (d, ()) ml'
                              have hStepInv : ∃ hgLe' : (g + 1).toNat ≤ P.effNg,
                                  ∃ sbN, BlockPreserved sb sbN ∧
                                    VsolvBufsWf P.n P.p P.ng st sbN ∧
                                    (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sbN ⋆ R) ml' ∧
                                    Tier2SweepInv P sb.cn2Ws sb.gfrobWs sb.betaWs
                                      (g + 1).toNat hgLe' sbN.betaWs sbN.rWs :=
                                ⟨by rw [hg1]; exact hgLt, sbL', hPres', hWfL', hml', by
                                  have hNext := tier2_sweep_step_pure hgLt hSweep hStep
                                  simpa only [hg1] using hNext⟩
                              sym =>
                                fsteps
                                · tactic => rw [hg1]; omega
                                · tactic => exact hStepInv
                                · tactic => rw [hg1]; omega
                                · tactic => exact hStepInv
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · -- `kd == BWEN_KIND_GROUP_SGL`
                                ftactic =>
                                  have hkd2 : kd = 2#32 := by assumption
                                  have hkindS : P.gKind ⟨g.toNat, hgLt⟩ = .groupSgl :=
                                    (decodeBlockKind_cases hkd).1 hkd2
                                  refine head_wp_call (vs := (probPtr, stPtr, g, ())) rfl
                                    (hSgl (probPtr, stPtr, g, ()) ml _ X
                                      ⟨ps, pb, P, st, sbL, R, hml, hVal, hWfL, hgLt,
                                        fun d sbL' ml' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hml' hSt => ?_⟩)
                                  have hPres' : BlockPreserved sb sbL' :=
                                    ⟨h1.trans hPres.1, h2.trans hPres.2.1,
                                     h3.trans hPres.2.2.1, h4.trans hPres.2.2.2.1,
                                     h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1,
                                     h7.trans hPres.2.2.2.2.2.2.1,
                                     h8.trans hPres.2.2.2.2.2.2.2⟩
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      exact hJd d sbL' ml' hPres' hWf' hml'
                                        (hPres.2.2.1 ▸ hPres.2.2.2.2.1 ▸ hSt hkindS)
                              · -- `kd != BWEN_KIND_GROUP_SGL`
                                ftactic =>
                                  have hkdNe2 : kd ≠ 2#32 := by assumption
                                  have hkindE := (decodeBlockKind_cases hkd).2 hkdNe2
                                  refine head_wp_call (vs := (probPtr, stPtr, g, ())) rfl
                                    (hElit (probPtr, stPtr, g, ()) ml _ X
                                      ⟨ps, pb, P, st, sbL, R, hml, hVal, hWfL, hgLt,
                                        fun d sbL' ml' h1 h2 h3 h4 h5 h6 h7 _ h8 hWf'
                                            hml' hSt => ?_⟩)
                                  have hPres' : BlockPreserved sb sbL' :=
                                    ⟨h1.trans hPres.1, h2.trans hPres.2.1,
                                     h3.trans hPres.2.2.1, h4.trans hPres.2.2.2.1,
                                     h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1,
                                     h7.trans hPres.2.2.2.2.2.2.1,
                                     h8.trans hPres.2.2.2.2.2.2.2⟩
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      exact hJd d sbL' ml' hPres' hWf' hml'
                                        (hPres.2.2.1 ▸ hPres.2.2.2.2.1 ▸
                                          hSt (hkindE.elim Or.inl (fun h => Or.inr (Or.inl h))))
                      clear hJ
                      have hmlKind := vsolv_view_grp_kind hml hNgNe
                      have hgLtK : g.toNat < pb.gKindWs.length := by
                        rw [hKindLen, ← hPng, hEffEq]; exact hgLt
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          rw [getElem_eq_getD pb.gKindWs 0#32 hgLtK rfl]
                          exact ((valid_grp_all hVal hgLt).2 hNgNe).2.2.2.2.2.2.2.2.1
                  · -- Loop exit (`g = effNg`)
                    tactic =>
                      have hgNotLt : ¬(g.toNat < ng.toNat) := by assumption
                      have hgEq : g.toNat = P.effNg :=
                        Nat.le_antisymm hgLe (by
                          unfold UnifiedProb.effNg; rw [← hngEq]; exact Nat.not_lt.mp hgNotLt)
                      have hCast : ∀ {k1 k2 : Nat} (hk1 : k1 ≤ P.effNg) (hk2 : k2 ≤ P.effNg),
                          k1 = k2 →
                          Tier2SweepInv P sb.cn2Ws sb.gfrobWs sb.betaWs k1 hk1 sbL.betaWs sbL.rWs →
                          Tier2SweepInv P sb.cn2Ws sb.gfrobWs sb.betaWs k2 hk2 sbL.betaWs sbL.rWs :=
                        fun _ _ heq h => by subst heq; exact h
                      have hSweepEnd := hCast hgLe (Nat.le_refl _) hgEq hSweep
                      exact hQ maxDiff sbL ml hPres.1 hPres.2.1 hPres.2.2.1 hPres.2.2.2.1
                        hPres.2.2.2.2.1 hPres.2.2.2.2.2.1 hPres.2.2.2.2.2.2.1
                        hPres.2.2.2.2.2.2.2 hWfL hml (fun h0 => absurd h0 hPngNe)
                        (fun _ => tier2_sweep_finish_pure hSweepEnd)
            clear hJ
            sym =>
              fsteps_nogrp
              tactic => exact hEffEq

/-! ## 3. Tier-2 Safeguarded-Start Contract & WP (`bwen_vsolv_safeguarded_start_tier2_wp`) -/

/-- Unified Tier-2 safeguarded-start predicate (`<= std3`): box-feasible finite start `β0` whose
unified objective is no worse than the zero-clamped baseline `optZeroClamp P` for every
`P.NormBounds (optZeroClamp P) s0`. -/
@[expose] public def Tier2StartOk (P : UnifiedProb) (betaWs : List (BitVec 64)) : Prop :=
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
  P.BoxFeas β ∧
  ∀ s0 : Fin P.effNg → Rat, P.NormBounds (optZeroClamp P) s0 →
    ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧
      P.unifiedObj β sβ ≤ P.unifiedObj (optZeroClamp P) s0

public theorem tier2StartOk_of_zeroClamp {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs : List (BitVec 64)} (hVal : ValidatedProb ps pb P)
    (hEq : ∀ k : Fin P.p, betaWs.getD k.val 0#64 =
      ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) :
    Tier2StartOk P betaWs := by
  have hβEq : (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) = optZeroClamp P := by
    funext j
    rw [hEq j, (ivClamp0_valRat_eq_unifiedZeroClamp hVal j).2, ← optClamp_eq_unifiedZeroClamp]
    rfl
  refine ⟨fun j => by rw [hEq j]; exact (ivClamp0_valRat_eq_unifiedZeroClamp hVal j).1, ?_, ?_⟩
  · rw [hβEq]; exact fun j => optClamp_sat (P.hbox j) 0
  · intro s0 hs0; rw [hβEq]; exact ⟨s0, hs0, Rat.le_refl⟩

public theorem tier2StartOk_of_primal_gate {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {prevWs betaWs : List (BitVec 64)} {pLo pHi : BitVec 64}
    (hVal : ValidatedProb ps pb P)
    (hPrev : ∀ k : Fin P.p, prevWs.getD k.val 0#64 =
      ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64))
    (hPloF : f64IsFinite pLo = true)
    (hPloBd : ∀ s0 : Fin P.effNg → Rat,
      P.NormBounds (fun j => f64ValRat (prevWs.getD j.val 0#64)) s0 →
      f64ValRat pLo ≤ P.unifiedObj (fun j => f64ValRat (prevWs.getD j.val 0#64)) s0)
    (hPhiF : f64IsFinite pHi = true)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true)
    (hBox : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hPhiEx : ∃ sβ : Fin P.effNg → Rat,
      P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
      P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi)
    (hle : fcmpLeaf .le .d pHi pLo = true) :
    Tier2StartOk P betaWs := by
  have hprevEq : (fun j : Fin P.p => f64ValRat (prevWs.getD j.val 0#64)) = optZeroClamp P := by
    funext j
    rw [hPrev j, (ivClamp0_valRat_eq_unifiedZeroClamp hVal j).2, ← optClamp_eq_unifiedZeroClamp]
    rfl
  have hleR : f64ValRat pHi ≤ f64ValRat pLo := (fcmpLeaf_eq_rat_le hPhiF hPloF).mp hle
  obtain ⟨sβ, hsβ, hobj⟩ := hPhiEx
  refine ⟨hBetaFin, hBox, fun s0 hs0 => ⟨sβ, hsβ, ?_⟩⟩
  have hlo := hPloBd s0 (hprevEq.symm ▸ hs0)
  rw [hprevEq] at hlo; exact Rat.le_trans hobj (Rat.le_trans hleR hlo)

/-- Strengthened contract for `bwen_vsolv_safeguarded_start` adding `Tier2StartOk`. -/
@[expose] public def bwenVsolvSafeguardedStartTier2Spec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp → st'.iters = st.iters →
        sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws → sb'.cnhWs = sb.cnhWs →
        sb'.gfrobWs = sb.gfrobWs → sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆
          VsolvStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
          (f64IsFinite st'.cert.rad_hi = true →
            0 ≤ f64ValRat st'.cert.rad_hi ∧
            2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
          (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
          (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
           ∃ C : Fin P.effNg → Rat,
             f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
             ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
          UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) →
        (ok = false → Tier1StartOk P sb'.betaWs ∧ Tier2StartOk P sb'.betaWs) →
        Q (ok, ()) m'

#assert_std3 bwen_vsolv_monotone_block_cycle_tier2_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
