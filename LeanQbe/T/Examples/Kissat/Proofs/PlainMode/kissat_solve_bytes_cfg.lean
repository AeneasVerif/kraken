/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.PlainMode
public import LeanQbe.T.Examples.Kissat.Spec.PlainMode.kissat_solve_bytes_cfg
public import LeanQbe.T.Examples.Kissat.Proofs.PlainMode.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_solve_bytes_cfg` (`Proofs.PlainMode.kissat_solve_bytes_cfg`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PlainMode

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Spec.PlainMode
open LeanQbe.T.Examples.Kissat.Src.PlainMode

/-- FrameCalc WP soundness proof of `kissat_solve_bytes_cfg_body` against
`solveBytesCfgDualSpec`, dispatching `cfgIdDefault` (`0#64`) to `kissat_solve_bytes` and
`cfgIdPlain` (`1#64`) to `kissat_solve_bytes_plain` (certifying `PlainOptions13Ok cfgPlain`). -/
public theorem kissat_solve_bytes_cfg_wp (Γ : Env)
    (hDef : Γ.Has "kissat_solve_bytes" solveBytesDualSpec)
    (hPlain : Γ.Has "kissat_solve_bytes_plain" solveBytesDualSpec) :
    ∀ xs m Q X, solveBytesCfgDualSpec xs m Q X →
      Func.wp Γ kissat_solve_bytes_cfg_body xs m Q X := by
  rintro ⟨cnf_ptr, cnf_len, work_ptr, work_len, fuel, cfg_id, ⟨⟩⟩ m Q X hs
  unfold solveBytesCfgDualSpec Spec.Lib.FnContract.toSpec at hs
  obtain ⟨⟨cnfBytes, wlen⟩, R, hpre, hm, hQ⟩ := hs
  unfold Func.wp kissat_solve_bytes_cfg_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcid : cfg_id = 0#64 := by assumption
        subst hcid
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        apply hDef
        unfold solveBytesDualSpec Spec.Lib.FnContract.toSpec
        refine ⟨(cnfBytes, wlen), R, hpre, hm, fun ⟨r, ()⟩ () m' hpost hm' => ?_⟩
        dsimp only
        rw [wp_ret]
        refine hQ (r, ()) () m' ⟨fun _ => hpost, fun h1 => absurd h1 (by decide),
          fun h0 _ => absurd rfl h0⟩ hm'
    · ftactic =>
        have hcid : cfg_id = 1#64 := by assumption
        subst hcid
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        apply hPlain
        unfold solveBytesDualSpec Spec.Lib.FnContract.toSpec
        refine ⟨(cnfBytes, wlen), R, hpre, hm, fun ⟨r, ()⟩ () m' hpost hm' => ?_⟩
        dsimp only
        rw [wp_ret]
        refine hQ (r, ()) () m' ⟨fun _ => hpost,
          fun _ => ⟨cfgPlain, cfgOfId_plain, plainOptions13Ok_cfgPlain, hpost⟩,
          fun _ h1 => absurd rfl h1⟩ hm'
    · ftactic =>
        have hne0 : cfg_id ≠ 0#64 := by assumption
        have hne1 : cfg_id ≠ 1#64 := by assumption
        refine hQ (0#64, ()) () m ⟨fun h => ?_, fun h => absurd h hne1, fun _ _ => rfl⟩ hm
        rcases h with h0 | h1
        · exact absurd h0 hne0
        · exact absurd h1 hne1

end LeanQbe.T.Examples.Kissat.Proofs.PlainMode
