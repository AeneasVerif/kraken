/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.NumOpt.Proofs.Common
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `NumOpt.Proofs.Tactics`: Shared Proof Automation Kit (`<= std3`, Private-Imported Only)

Lightweight tactic macros and `FrameCalc` spatial-head protection for NumOpt C0 proofs:
- Registers `Shield`, `ProbMem`, `BwenCertOutMem`, and `VsolvStateMem` as protected spatial heads
  so `framecalc` never eagerly explodes them into 10–30 raw array atoms.
- `f64_fin h : x`: finite bit-mask discharge via `f64IsFinite_iff_expMask`.
- `bv_inc1 j as h`: bounded `u64` loop-counter increment via `bv64_add1_toNat`.
- `fjoin_skip hSkip : P`: guarded skip-join pyramid flattener.
- `has_spec h : "name", spec from hSat in tbl`: concise `Env.Sat.has` lookup.

**Firewall Rule (M3/M4):** Never `public meta import`; only import privately in `Proofs/` leaves.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Tactics

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.NumOpt.Spec LeanQbe.T.Examples.NumOpt.Proofs

meta section

initialize FC.registerProtectedSpatialHead fun n =>
  n == `LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers.Shield ||
  n == `LeanQbe.T.Examples.NumOpt.Proofs.ProbMem ||
  n == `LeanQbe.T.Examples.NumOpt.Proofs.BwenCertOutMem ||
  n == `LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs.VsolvStateMem

end

public section

/-- Discharge `f64IsFinite x = true` from an ambient exponent-mask hypothesis. -/
macro "f64_fin " h:ident " : " x:term : tactic =>
  `(tactic|
    have $h : f64IsFinite $x = true := (f64IsFinite_iff_expMask $x).mpr (by assumption))

/-- Prove `(j + 1).toNat = j.toNat + 1` under ambient `bwenMaxDim` bounds. -/
macro "bv_inc1 " j:ident " as " h:ident : tactic =>
  `(tactic|
    have $h : ($j + 1).toNat = ($j).toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by try unfold bwenMaxDim at *; omega)])

/-- Flatten a guarded skip-join (`wp_join_same`) where both branches jump via `hSkip`. -/
macro "fjoin_skip " hSkip:ident " : " P:term : tactic =>
  `(tactic| (
      refine wp_join_same $P (fun _ _ => ?_) (fun _ hJt => ?_)
      rotate_left
      · sym =>
          fsteps_nogrp
          tactic => exact $hSkip
          tactic => exact $hSkip))

/-- Extract `Γ.Has name spec` from an `Env.Sat` hypothesis `hSat` over spec table `tbl`. -/
macro "has_spec " h:ident " : " name:str "," spec:term " from " hSat:ident " in " tbl:ident :
    tactic =>
  `(tactic|
    have $h :=
      Env.Sat.has (e := ⟨$name, _, _, $spec, true⟩) $hSat (by simp [$tbl:ident]) (by xfree))

end

end LeanQbe.T.Examples.NumOpt.Proofs.Tactics
