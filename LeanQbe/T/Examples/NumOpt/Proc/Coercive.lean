/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proc.Convex
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.CoerciveSublevel
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.CoerciveProc`: Unbounded-Box & Coercive Sublevel Convergence Corollaries (`<= std3`)

Lifts `Proc.bwen_vsolv_code_convergence_sound`, `Proc.bwen_vsolv_rho0_convergence_sound`, and
`Proc.bwen_vsolv_duality_sound` to unconstrained / coercive-box `Elastic Net` (`ρ_min > 0`) and
`LASSO` (`ρ = 0, λ_min > 0`) problems on `bwenVerifiedSolverProc`:

1. **Unconditional Code Convergence (`obs.rc = 0#64 ∨ 1#64`) on Finite Coercive/Wide Boxes:**
   Requires finite wire boxes (`P.lo j = some (loVal j)`, `P.hi j = some (hiVal j)` with
   `|loVal j|, |hiVal j| ≤ M_box ≤ 2^200`, matching `bwenVerifiedSolver` finite-box wire bounds):
   - `bwen_vsolv_coercive_enet_convergence_sound`: automatically constructs `BwenBoxRegime` and
     discharges `hcurv`, `BoxFeas β*` (for ANY unconstrained global minimizer `β*`!), and `H0` from
     simple scalar bounds on `‖X‖`, `‖y‖`, `λ`, and `ρ`, proving global unconstrained
     `tol`-optimality over ALL `γ : RVec P.p` AND automatic L2 sublevel-ball membership of `βOut`.
   - `bwen_vsolv_coercive_lasso_convergence_sound`: same automatic discharge for pure LASSO
     (`ρ = 0, λ_min > 0`), discharging `0 < D_box2`, `0 < L`, `0 < H0`, and `BoxFeas β*`, proving
     global unconstrained `tol`-optimality AND automatic L1 sublevel-box membership of `βOut`.
2. **Literal `±∞` (`P.lo j = none, P.hi j = none`) Certified Exit Corollaries (`obs.rc = 1#64`):**
   - `bwen_vsolv_unbounded_cert_enet_sound` and `bwen_vsolv_unbounded_cert_lasso_sound`:
     directly handle literal IEEE-754 `[-∞, +∞]^p` wire inputs on certified exit (`obs.rc = 1#64`),
     proving global unconstrained `tol`-optimality over ALL `γ : RVec P.p` and coercive sublevel
     membership!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Internal `bwenVerifiedSolverPost` Bridges (Shared by `Proc` and `X64`) -/

public section

theorem bwen_vsolv_coercive_enet_of_post
    {outLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam M_ρ rhoMin : Rat}
    (hpost : bwenVerifiedSolverPost outLen ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsub : 0 ≤ M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ) (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j) (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hSubSq : normSq P.y ≤ rhoMin * ratSq M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hFloor :
      (coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv).E_cyc /
        (1 - bwenCycleFactorQ P.p rhoMin ((P.n : Rat) * (P.p : Rat) * ratSq M_X)) <
        f64ValRat (vsolvEffTolBits aws))
    (hBudget :
      let R := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
      bwenCodeIterBound P.p rhoMin R.L R.E_cyc ((1 / 2) * normSq P.y)
        (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      normSq βOut ≤ (normSq P.y + 2 * tol) / rhoMin ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) := by
  obtain ⟨_, outBs, wb', houts, houtEq, _, hConv⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have hcw := hConv ⟨ows, htakeHdr ▸ hows, hne0⟩ hi pws aws P hpBytes hdecP haBytes
  obtain ⟨betaWs, hbl, hbb, htier⟩ := hcw
  let hcurv := hcurv_of_rhoMin P hrhoPos hrhoLo
  let R := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
    hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  have hstarAbs : ∀ j : Fin P.p, (βstar j).abs ≤ M_sub :=
    l2_coercive_opt_in_box P.X P.y P.lamPos P.lamNeg P.rho hrhoPos
      (fun j => ⟨P.hlamPos j, P.hlamNeg j⟩) hrhoLo hMsub hSubSq hMin
  have hstarBox : B.BoxFeas βstar := boxFeas_of_abs_le_wide B hWideLo hWideHi hstarAbs
  have hZeroMem : ∀ j : Fin P.p, B.lo j ≤ 0 ∧ 0 ≤ B.hi j := fun j =>
    ⟨Rat.le_trans (hWideLo j) (by grind), Rat.le_trans hMsub (hWideHi j)⟩
  have hbzc : bwenZeroClamp B = fun _ => 0 := ratClampZero_eq_zero_of_zero_mem B hZeroMem
  have hObjStarNN : 0 ≤ B.obj βstar := by
    rw [bwenProblem_obj_eq_unconstrained]
    exact bwenUnconstrainedObj_nonneg _ _ _ _ _ (fun j => ⟨P.hlamPos j, P.hlamNeg j⟩) P.hrho βstar
  have hH0 : B.obj (bwenZeroClamp B) - B.obj βstar ≤ (1 / 2) * normSq P.y := by
    rw [hbzc, bwenProblem_obj_eq_unconstrained]
    change bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho (fun _ => 0) - B.obj βstar ≤
      (1 / 2) * normSq P.y
    rw [bwenUnconstrainedObj_zero]
    grind
  have hH0nn : 0 ≤ (1 / 2) * normSq P.y :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hres := htier hng0 htolFin htolNN hMaxLt loVal hiVal hlo hhi hcurv R βstar
    ((1 / 2) * normSq P.y) hstarBox hH0 hH0nn (Or.inl ⟨hrhoPos, Rat.le_refl, hFloor, hBudget⟩)
  obtain ⟨hfin, hbox, hgap⟩ := hres
  have hbwen := decodeProbWords_ng0_bwen hdecP hng0
  let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hUncGap : ∀ γ : RVec P.p,
      P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤
        f64ValRat (vsolvEffTolBits aws) := by
    intro γ
    rw [unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g))]
    exact coercive_box_opt_implies_unconstrained B hMin hgap γ
  have hSubOut : bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βOut ≤
      (1 / 2) * normSq P.y + f64ValRat (vsolvEffTolBits aws) := by
    have h0 := hUncGap (fun _ => 0)
    rw [unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      bwenUnconstrainedObj_zero] at h0
    grind
  have hNormSqOut : normSq βOut ≤
      (normSq P.y + 2 * f64ValRat (vsolvEffTolBits aws)) / rhoMin :=
    l2_coercive_sublevel_normSq_le P.X P.y P.lamPos P.lamNeg P.rho hrhoPos
      (fun j => ⟨P.hlamPos j, P.hlamNeg j⟩) hrhoLo hSubOut
  exact ⟨outBs, betaWs, houts, hbl, htakeBeta ▸ hbb, hfin, hbox, hNormSqOut, hUncGap⟩

theorem bwen_vsolv_coercive_lasso_of_post
    {outLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam lamMin cMin : Rat}
    (hpost : bwenVerifiedSolverPost outLen ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolPos : 0 < f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsubPos : 0 < M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hlamPos : 0 < lamMin) (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    (hlamHi : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho0 : ∀ j, P.rho j = 0)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hSubL1 : normSq P.y / (2 * lamMin) ≤ M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ cMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hEwBudget :
      4 * (coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩).E_w ≤
        f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      bwenCodeIterBoundRho0 R ((1 / 2) * normSq P.y + 1) (f64ValRat (vsolvEffTolBits aws)) ≤
        vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      l1Norm βOut ≤ ((1 / 2) * normSq P.y + tol) / lamMin ∧
      (∀ j : Fin P.p, (βOut j).abs ≤ ((1 / 2) * normSq P.y + tol) / lamMin) ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) := by
  obtain ⟨_, outBs, wb', houts, houtEq, _, hConv⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have hcw := hConv ⟨ows, htakeHdr ▸ hows, hne0⟩ hi pws aws P hpBytes hdecP haBytes
  obtain ⟨betaWs, hbl, hbb, htier⟩ := hcw
  let hcurv := hcurv_of_cMin P hcMinPos hcurvLo
  let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
    hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
    ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200), hEnv.2.2.2.2⟩
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  have hstarAbs : ∀ j : Fin P.p, (βstar j).abs ≤ M_sub := fun j =>
    Rat.le_trans (l1_coercive_opt_in_box P.X P.y P.lamPos P.lamNeg P.rho hlamPos hlamLo
      P.hrho hMin j) hSubL1
  have hstarBox : B.BoxFeas βstar := boxFeas_of_abs_le_wide B hWideLo hWideHi hstarAbs
  have hZeroMem : ∀ j : Fin P.p, B.lo j ≤ 0 ∧ 0 ≤ B.hi j := fun j =>
    ⟨Rat.le_trans (hWideLo j) (by grind), Rat.le_trans (Rat.le_of_lt hMsubPos) (hWideHi j)⟩
  have hbzc : bwenZeroClamp B = fun _ => 0 := ratClampZero_eq_zero_of_zero_mem B hZeroMem
  have hObjStarNN : 0 ≤ B.obj βstar := by
    rw [bwenProblem_obj_eq_unconstrained]
    exact bwenUnconstrainedObj_nonneg _ _ _ _ _ (fun j => ⟨P.hlamPos j, P.hlamNeg j⟩) P.hrho βstar
  let H0 : Rat := (1 / 2) * normSq P.y + 1
  have hH0pos : 0 < H0 := by
    have hnn := Rat.mul_nonneg
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      (normSq_nonneg P.y)
    dsimp only [H0]; grind
  have hH0 : B.obj (bwenZeroClamp B) - B.obj βstar ≤ H0 := by
    rw [hbzc, bwenProblem_obj_eq_unconstrained]
    change bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho (fun _ => 0) - B.obj βstar ≤ H0
    rw [bwenUnconstrainedObj_zero]
    dsimp only [H0]; grind
  have hDboxPos : 0 < finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)) :=
    dbox_pos_of_sublevel_box P hMsubPos hWideLo hWideHi
  have hLpos : 0 < R.L :=
    lipschitz_pos_of_mX_pos P (mX_pos_of_cMin_rho0 P hMX hcMinPos hX hrho0 hcurvLo)
  have hres := htier hng0 htolFin (Rat.le_of_lt htolPos) hMaxLt loVal hiVal hlo hhi hcurv R
    βstar H0 hstarBox hH0 (Rat.le_of_lt hH0pos)
    (Or.inr ⟨hDboxPos, hLpos, hH0pos, htolPos, hEwBudget, hFloorBudget, hBudget⟩)
  obtain ⟨hfin, hbox, hgap⟩ := hres
  have hbwen := decodeProbWords_ng0_bwen hdecP hng0
  let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hUncGap : ∀ γ : RVec P.p,
      P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤
        f64ValRat (vsolvEffTolBits aws) := by
    intro γ
    rw [unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g))]
    exact coercive_box_opt_implies_unconstrained B hMin hgap γ
  have hSubOut : bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βOut ≤
      (1 / 2) * normSq P.y + f64ValRat (vsolvEffTolBits aws) := by
    have h0 := hUncGap (fun _ => 0)
    rw [unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      bwenUnconstrainedObj_zero] at h0
    grind
  have hL1Out : l1Norm βOut ≤ ((1 / 2) * normSq P.y + f64ValRat (vsolvEffTolBits aws)) / lamMin :=
    l1_coercive_sublevel_l1Norm_le P.X P.y P.lamPos P.lamNeg P.rho hlamPos hlamLo P.hrho hSubOut
  have hLinfOut : ∀ j : Fin P.p,
      (βOut j).abs ≤ ((1 / 2) * normSq P.y + f64ValRat (vsolvEffTolBits aws)) / lamMin :=
    l1_coercive_sublevel_linf_le P.X P.y P.lamPos P.lamNeg P.rho hlamPos hlamLo P.hrho hSubOut
  exact ⟨outBs, betaWs, houts, hbl, htakeBeta ▸ hbb, hfin, hbox, hL1Out, hLinfOut, hUncGap⟩

/-! ## 2. Top-Level `NativeProc.Returns` Coercive Convergence Theorems (`<= std3`) -/

/-- **Unconditional Finite-Wide-Box Coercive Elastic Net (`obs.rc = 0#64 ∨ 1#64`, `<= std3`):**
For ANY Elastic Net problem (`∀ j, ρ_min ≤ ρ_j` with `ρ_min > 0`) on ANY finite wire box
(`[loVal, hiVal]`, `|loVal|, |hiVal| ≤ M_box ≤ 2^200`) containing the automatic coercive sublevel
box `[-M_sub, M_sub]^p` (`‖y‖₂² ≤ ρ_min M_sub²`), discharges `BwenBoxRegime`, `hcurv`, `BoxFeas β*`
for ANY unconstrained global minimizer `β*`, and `H0`, proving (under `hRun`: `work[48] = P.n ≠ 0`,
witnessing 8-byte pointer alignment and `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧
workLen % 8 = 0`) global unconstrained `tol`-optimality over ALL `γ : RVec P.p` AND automatic L2
sublevel membership of `βOut`. (Literal `±∞` wire boxes require certified exit `obs.rc = 1#64`;
see `bwen_vsolv_unbounded_cert_enet_sound`.) -/
public theorem bwen_vsolv_coercive_enet_convergence_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam M_ρ rhoMin : Rat}
    (hret : (bwenVerifiedSolverProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsub : 0 ≤ M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ) (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j) (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hSubSq : normSq P.y ≤ rhoMin * ratSq M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hFloor :
      (coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv).E_cyc /
        (1 - bwenCycleFactorQ P.p rhoMin ((P.n : Rat) * (P.p : Rat) * ratSq M_X)) <
        f64ValRat (vsolvEffTolBits aws))
    (hBudget :
      let R := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
      bwenCodeIterBound P.p rhoMin R.L R.E_cyc ((1 / 2) * normSq P.y)
        (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      normSq βOut ≤ (normSq P.y + 2 * tol) / rhoMin ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  bwen_vsolv_coercive_enet_of_post (NativeProc.post_of_returns hret) hi hpBytes hdecP haBytes
    houtFit hRun hng0 htolFin htolNN hMaxLt hlo hhi hMX hMy hMsub hMbox hMlam hMρ hrhoPos hX hy
    hlam hrhoLo hrhoHi hSubSq hWideLo hWideHi hBoxBd hEnv hMin hFloor hBudget

/-- **Unconditional Finite-Wide-Box Coercive LASSO (`obs.rc = 0#64 ∨ 1#64`, `ρ = 0`, `<= std3`):**
For ANY LASSO problem (`∀ j, λ_min ≤ λ⁺_j ∧ λ_min ≤ λ⁻_j` with `λ_min > 0` and `ρ = 0`) on ANY
finite wire box (`[loVal, hiVal]`, `|loVal|, |hiVal| ≤ M_box ≤ 2^200`) containing the automatic L1
coercive sublevel box `[-M_sub, M_sub]^p` (`‖y‖₂² / (2 λ_min) ≤ M_sub`, `0 < M_sub`),
automatically discharges `BwenBoxRegime`, `hcurv`, `0 < D_box2`, `0 < L`, `BoxFeas β*` for ANY
unconstrained global minimizer `β*`, and `0 < H0`, proving (under `hRun`: `work[48] = P.n ≠ 0`,
witnessing 8-byte pointer alignment and `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧
workLen % 8 = 0`) global unconstrained `tol`-optimality over ALL `γ : RVec P.p` AND automatic L1
sublevel bounds `‖βOut‖₁, ‖βOut‖_∞ ≤ (½‖y‖₂² + tol) / λ_min`. (Literal `±∞` wire boxes require
certified exit `obs.rc = 1#64`; see `bwen_vsolv_unbounded_cert_lasso_sound`.) -/
public theorem bwen_vsolv_coercive_lasso_convergence_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam lamMin cMin : Rat}
    (hret : (bwenVerifiedSolverProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolPos : 0 < f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsubPos : 0 < M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hlamPos : 0 < lamMin) (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    (hlamHi : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho0 : ∀ j, P.rho j = 0)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hSubL1 : normSq P.y / (2 * lamMin) ≤ M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ cMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hEwBudget :
      4 * (coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩).E_w ≤
        f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      bwenCodeIterBoundRho0 R ((1 / 2) * normSq P.y + 1) (f64ValRat (vsolvEffTolBits aws)) ≤
        vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      l1Norm βOut ≤ ((1 / 2) * normSq P.y + tol) / lamMin ∧
      (∀ j : Fin P.p, (βOut j).abs ≤ ((1 / 2) * normSq P.y + tol) / lamMin) ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  bwen_vsolv_coercive_lasso_of_post (NativeProc.post_of_returns hret) hi hpBytes hdecP haBytes
    houtFit hRun hng0 htolFin htolPos hMaxLt hlo hhi hMX hMy hMsubPos hMbox hMlam hlamPos hcMinPos
    hX hy hlamLo hlamHi hrho0 hcurvLo hSubL1 hWideLo hWideHi hBoxBd hEnv hMin hEwBudget
    hFloorBudget hBudget

/-! ## 3. Literal `±∞` (`P.lo = none, P.hi = none`) Certified Unconstrained Corollaries -/

private theorem mk_normBounds (P : UnifiedProb) (γ : RVec P.p) :
    ∃ s : Fin P.effNg → Rat, P.NormBounds γ s := by
  refine ⟨fun g => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (γ j)) + 1, fun g => ?_⟩
  have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
    (f := fun j => ratSq (γ j)) (fun j _ _ => ratSq_nonneg (γ j))
  refine ⟨by grind, ?_⟩
  let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (γ j))
  have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
  change a ≤ ratSq (a + 1)
  unfold ratSq; grind

/-- **Literal `±∞` Unbounded Elastic Net Certified Global Optimality (`<= std3`):**
For `P.lo j = none` (`-∞`), `P.hi j = none` (`+∞`), and `∀ j, ρ_min ≤ ρ_j` (`ρ_min > 0`),
whenever `bwenVerifiedSolverProc` certifies `obs.rc = 1#64`, the returned `βOut` is globally
`tol`-optimal over ALL `γ : RVec P.p` AND lies in the automatic L2 coercive sublevel ball! -/
public theorem bwen_vsolv_unbounded_cert_enet_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb} {rhoMin : Rat}
    (hret : (bwenVerifiedSolverProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hng0 : P.ng = 0)
    (hloInf : ∀ j, P.lo j = none) (hhiInf : ∀ j, P.hi j = none)
    (hrhoPos : 0 < rhoMin) (hrhoLo : ∀ j, rhoMin ≤ P.rho j) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      normSq βOut ≤ (normSq P.y + 2 * tol) / rhoMin ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) := by
  obtain ⟨outBs, ows, betaWs, hdr, houts, _, _, hbl, hbetaB, hfin, htolLe, ⟨sβ, _, _, hgap⟩, _⟩ :=
    bwen_vsolv_duality_sound hret hrc hi hpBytes hdecP haBytes houtFit
  have hbwen := decodeProbWords_ng0_bwen hdecP hng0
  let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hboxAll : ∀ γ : RVec P.p, P.BoxFeas γ := fun γ j => by
    unfold loSat hiSat; rw [hloInf j, hhiInf j]; exact ⟨trivial, trivial⟩
  have hUncGap : ∀ γ : RVec P.p,
      P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤
        f64ValRat (vsolvEffTolBits aws) := by
    intro γ
    obtain ⟨sγ, hsγ⟩ := mk_normBounds P γ
    have hg := hgap γ sγ (hboxAll γ) hsγ
    have h1 := unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)) βOut sβ
    have h2 := unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)) βOut
      (fun _ => 0)
    have h3 := unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)) γ sγ
    have h4 := unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)) γ
      (fun _ => 0)
    change P.unifiedObj βOut sβ - P.unifiedObj γ sγ ≤ f64ValRat hdr.gap_hi at hg
    grind
  have hSubOut : bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βOut ≤
      (1 / 2) * normSq P.y + f64ValRat (vsolvEffTolBits aws) := by
    have h0 := hUncGap (fun _ => 0)
    rw [unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      bwenUnconstrainedObj_zero] at h0
    grind
  have hNormSqOut : normSq βOut ≤
      (normSq P.y + 2 * f64ValRat (vsolvEffTolBits aws)) / rhoMin :=
    l2_coercive_sublevel_normSq_le P.X P.y P.lamPos P.lamNeg P.rho hrhoPos
      (fun j => ⟨P.hlamPos j, P.hlamNeg j⟩) hrhoLo hSubOut
  exact ⟨outBs, betaWs, houts, hbl, hbetaB, hfin, hNormSqOut, hUncGap⟩

/-- **Literal `±∞` Unbounded LASSO Certified Global Optimality (`<= std3`):**
For `P.lo j = none` (`-∞`), `P.hi j = none` (`+∞`), and `∀ j, λ_min ≤ λ⁺_j ∧ λ_min ≤ λ⁻_j`
(`λ_min > 0`), whenever `bwenVerifiedSolverProc` certifies `obs.rc = 1#64`, the returned `βOut` is
globally `tol`-optimal over ALL `γ : RVec P.p` AND lies in the automatic L1 coercive sublevel
box! -/
public theorem bwen_vsolv_unbounded_cert_lasso_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb} {lamMin : Rat}
    (hret : (bwenVerifiedSolverProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hng0 : P.ng = 0)
    (hloInf : ∀ j, P.lo j = none) (hhiInf : ∀ j, P.hi j = none)
    (hlamPos : 0 < lamMin) (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      l1Norm βOut ≤ ((1 / 2) * normSq P.y + tol) / lamMin ∧
      (∀ j : Fin P.p, (βOut j).abs ≤ ((1 / 2) * normSq P.y + tol) / lamMin) ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) := by
  obtain ⟨outBs, ows, betaWs, hdr, houts, _, _, hbl, hbetaB, hfin, htolLe, ⟨sβ, _, _, hgap⟩, _⟩ :=
    bwen_vsolv_duality_sound hret hrc hi hpBytes hdecP haBytes houtFit
  have hbwen := decodeProbWords_ng0_bwen hdecP hng0
  let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hboxAll : ∀ γ : RVec P.p, P.BoxFeas γ := fun γ j => by
    unfold loSat hiSat; rw [hloInf j, hhiInf j]; exact ⟨trivial, trivial⟩
  have hUncGap : ∀ γ : RVec P.p,
      P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤
        f64ValRat (vsolvEffTolBits aws) := by
    intro γ
    obtain ⟨sγ, hsγ⟩ := mk_normBounds P γ
    have hg := hgap γ sγ (hboxAll γ) hsγ
    have h1 := unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)) βOut sβ
    have h2 := unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)) βOut
      (fun _ => 0)
    have h3 := unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)) γ sγ
    have h4 := unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)) γ
      (fun _ => 0)
    change P.unifiedObj βOut sβ - P.unifiedObj γ sγ ≤ f64ValRat hdr.gap_hi at hg
    grind
  have hSubOut : bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βOut ≤
      (1 / 2) * normSq P.y + f64ValRat (vsolvEffTolBits aws) := by
    have h0 := hUncGap (fun _ => 0)
    rw [unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      unifiedObj_eq_unconstrained_of_hbwen P (fun g => Or.inl (hbwen g)),
      bwenUnconstrainedObj_zero] at h0
    grind
  have hL1Out : l1Norm βOut ≤ ((1 / 2) * normSq P.y + f64ValRat (vsolvEffTolBits aws)) / lamMin :=
    l1_coercive_sublevel_l1Norm_le P.X P.y P.lamPos P.lamNeg P.rho hlamPos hlamLo P.hrho hSubOut
  have hLinfOut : ∀ j : Fin P.p,
      (βOut j).abs ≤ ((1 / 2) * normSq P.y + f64ValRat (vsolvEffTolBits aws)) / lamMin :=
    l1_coercive_sublevel_linf_le P.X P.y P.lamPos P.lamNeg P.rho hlamPos hlamLo P.hrho hSubOut
  exact ⟨outBs, betaWs, houts, hbl, hbetaB, hfin, hL1Out, hLinfOut, hUncGap⟩

/-- **`hRun`-Free Arena Coercive Elastic Net Convergence (`<= std3`):** -/
public theorem bwen_vsolv_coercive_enet_convergence_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam M_ρ rhoMin : Rat}
    (hret : (bwenVerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsub : 0 ≤ M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ) (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j) (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hSubSq : normSq P.y ≤ rhoMin * ratSq M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hFloor :
      (coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv).E_cyc /
        (1 - bwenCycleFactorQ P.p rhoMin ((P.n : Rat) * (P.p : Rat) * ratSq M_X)) <
        f64ValRat (vsolvEffTolBits aws))
    (hBudget :
      let R := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
      bwenCodeIterBound P.p rhoMin R.L R.E_cyc ((1 / 2) * normSq P.y)
        (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      normSq βOut ≤ (normSq P.y + 2 * tol) / rhoMin ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  let ⟨hpost, hRun⟩ :=
    (NativeProc.post_of_returns hret).to_post_and_hRun hi hpBytes hdecP haBytes
      (by omega) hWorkFit
  bwen_vsolv_coercive_enet_of_post hpost hi hpBytes hdecP haBytes houtFit hRun hng0 htolFin
    htolNN hMaxLt hlo hhi hMX hMy hMsub hMbox hMlam hMρ hrhoPos hX hy hlam hrhoLo hrhoHi
    hSubSq hWideLo hWideHi hBoxBd hEnv hMin hFloor hBudget

/-- **`hRun`-Free Arena Coercive Pure LASSO Convergence (`<= std3`):** -/
public theorem bwen_vsolv_coercive_lasso_convergence_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam lamMin cMin : Rat}
    (hret : (bwenVerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolPos : 0 < f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsubPos : 0 < M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hlamPos : 0 < lamMin) (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    (hlamHi : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho0 : ∀ j, P.rho j = 0)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hSubL1 : normSq P.y / (2 * lamMin) ≤ M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ cMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hEwBudget :
      4 * (coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩).E_w ≤
        f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      bwenCodeIterBoundRho0 R ((1 / 2) * normSq P.y + 1) (f64ValRat (vsolvEffTolBits aws)) ≤
        vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let tol := f64ValRat (vsolvEffTolBits aws)
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      (∀ j : Fin P.p, loVal j ≤ βOut j ∧ βOut j ≤ hiVal j) ∧
      l1Norm βOut ≤ ((1 / 2) * normSq P.y + tol) / lamMin ∧
      (∀ j : Fin P.p, (βOut j).abs ≤ ((1 / 2) * normSq P.y + tol) / lamMin) ∧
      (∀ γ : RVec P.p,
        P.unifiedObj βOut (fun _ => 0) - P.unifiedObj γ (fun _ => 0) ≤ tol) :=
  let ⟨hpost, hRun⟩ :=
    (NativeProc.post_of_returns hret).to_post_and_hRun hi hpBytes hdecP haBytes
      (by omega) hWorkFit
  bwen_vsolv_coercive_lasso_of_post hpost hi hpBytes hdecP haBytes houtFit hRun hng0 htolFin
    htolPos hMaxLt hlo hhi hMX hMy hMsubPos hMbox hMlam hlamPos hcMinPos hX hy hlamLo hlamHi
    hrho0 hcurvLo hSubL1 hWideLo hWideHi hBoxBd hEnv hMin hEwBudget hFloorBudget hBudget

end

/-! ## 4. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 bwen_vsolv_coercive_enet_of_post
#assert_std3 bwen_vsolv_coercive_lasso_of_post
#assert_std3 bwen_vsolv_coercive_enet_convergence_sound
#assert_std3 bwen_vsolv_coercive_lasso_convergence_sound
#assert_std3 bwen_vsolv_coercive_enet_convergence_arena
#assert_std3 bwen_vsolv_coercive_lasso_convergence_arena
#assert_std3 bwen_vsolv_unbounded_cert_enet_sound
#assert_std3 bwen_vsolv_unbounded_cert_lasso_sound

end LeanQbe.T.Examples.NumOpt
