/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes_seeded
public import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `kissat_solve_bytes` (`Proofs.Search.kissat_solve_bytes`)

Verifies `kissat_solve_bytes_body` against `Spec.Search.solveBytesSpec` (`Solver.solveBytesSpec`)
by delegating to `Spec.Search.solveBytesSeededSpec` with `seed = 0#64`
(`set_option framecalc.check true`, zero `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Src.Search

/-- WP soundness proof for `kissat_solve_bytes` against `Spec.Search.solveBytesSpec`. -/
public theorem kissat_solve_bytes_wp (Γ : Env)
    (hSeeded : Γ.Has "kissat_solve_bytes_seeded" solveBytesSeededSpec) :
    ∀ xs m Q X, solveBytesSpec xs m Q X → Func.wp Γ kissat_solve_bytes_body xs m Q X := by
  intro xs m Q X hs
  rcases xs with ⟨p0, p1, p2, p3, p4, ⟨⟩⟩
  unfold solveBytesSpec Solver.solveBytesSpec FnContract.toSpec at hs
  obtain ⟨⟨cnfBytes, wlen⟩, R, hpre, hm, hk⟩ := hs
  unfold Func.wp kissat_solve_bytes_body
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hSeeded
  unfold solveBytesSeededSpec FnContract.toSpec
  refine ⟨(cnfBytes, wlen), R, hpre, hm, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' hpost hm'
  sym =>
    fsteps_nogrp
    ftactic => exact hk (r, ()) () m' hpost hm'

/-- Dual SAT+UNSAT WP soundness proof for `kissat_solve_bytes` against
`Spec.Solver.solveBytesDualSpec` (`seed = 0#64`). -/
public theorem kissat_solve_bytes_dual_wp (Γ : Env)
    (hSeeded : Γ.Has "kissat_solve_bytes_seeded" Solver.solveBytesSeededDualSpec) :
    ∀ xs m Q X, Solver.solveBytesDualSpec xs m Q X →
      Func.wp Γ kissat_solve_bytes_body xs m Q X := by
  intro xs m Q X hs
  rcases xs with ⟨p0, p1, p2, p3, p4, ⟨⟩⟩
  unfold Solver.solveBytesDualSpec FnContract.toSpec at hs
  obtain ⟨⟨cnfBytes, wlen⟩, R, hpre, hm, hk⟩ := hs
  unfold Func.wp kissat_solve_bytes_body
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hSeeded
  unfold Solver.solveBytesSeededDualSpec FnContract.toSpec
  refine ⟨(cnfBytes, wlen), R, hpre, hm, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨hpost, hsat⟩ hm'
  sym =>
    fsteps_nogrp
    ftactic => exact hk (r, ()) () m' ⟨hpost, fun h10 => hsat rfl h10⟩ hm'

end LeanQbe.T.Examples.Kissat.Proofs.Search
