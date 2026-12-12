/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_solve
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_randomize_phases
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_solve` (`Proofs.Sweep.kissat_sweep_solve`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-- FrameCalc WP soundness proof for `kissat_sweep_solve`. -/
public theorem kissat_sweep_solve_wp (Γ : Env)
    (hRand : Γ.Has "kissat_sweep_randomize_phases" sweepRandPhasesSpec)
    (hSolve : Γ.Has "kitten_solve" sweepKittenSolveSpec) :
    ∀ args m Q X, sweepSolveSpec args m Q X →
      Func.wp Γ kissat_sweep_solve_body args m Q X := by
  rintro ⟨hp, nv, tick_lim, ⟨⟩⟩ m Q X
    ⟨h, gu, scr, P, R, hcap, hgu_len, hscr_len, hK0, hnv0, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hmaxV_pos : 0 < kittenMaxVars h.scratch_cap.toNat := by
    have := hK0.heff
    change 256 ≤ _ ∧ _ ≤ kittenMaxVars h.scratch_cap.toNat ∧ _ at this
    omega
  have hmin_scr : kittenMinScr ≤ h.scratch_cap.toNat :=
    (kittenMaxVars_pos_bounds hmaxV_pos).1
  unfold Func.wp kissat_sweep_solve_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRand
      refine ⟨h, gu, scr, P, R, hcap, hgu_len, hscr_len, hK0, hnv0, hm, ?_⟩
      intro gu1 scr1 m1; dsimp only
      intro hgu1 hscr1 hgu_other hpre1 hK1 hnv1 htl1 hna1 hass1 hnq1 hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSolve
          refine ⟨P, h, scr1, array (t := i32) h.glue_used gu1 ⋆ R,
            ⟨hmin_scr, hcap, hscr1, hK1⟩, sep_cast hm1 (by ac_rfl), ?_⟩
          intro r fuel2 scr2 m2 hpost hm2
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ r fuel2 gu1 scr2 m2 hgu1 hpost.scr_len hpost.fuel_le hgu_other
                (fun i hi => (hpost.prefix_eq i hi).trans (hpre1 i hi))
                hpost.inv hpost.sync (hpost.nv_eq.trans hnv1)
                (kittenTailEq_trans htl1 hpost.tail_eq)
                (hpost.nassump_eq.trans hna1)
                (hpost.assump_eq.trans hass1)
                (hpost.neq_eq.trans hnq1)
                hpost.res_dom hpost.unsat_ok (sep_cast hm2 (by ac_rfl))

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
