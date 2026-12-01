/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Cert
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefine
public import LeanQbe.T.Examples.Kissat.Proof.Full

/-!
# Refinement Bridge: `Kissat.Proof.Kitten` -> `Kissat.Spec.Kitten` (`Proof.Kitten.SpecBridge`)

Thin `Proof.Full` wrapper re-exporting `Proof.Kitten.SpecRefine` (and `Proof.Kitten.Cert`) and
attaching `Proof.Full.fullEnv` capability projections (`fullEnv_sat_proofKitten`,
`fullEnv_sat_kittenSpecs`, `fullEnv_has_kitten_*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec

/-- `Proof.Full.fullEnv` satisfies the full `14`-function `Proof.Kitten.Spec.specs` table. -/
public theorem fullEnv_sat_proofKitten : Proof.Full.fullEnv.Sat Spec.specs := by
  refine Env.Sat.ofTable Proof.Full.fullSpecs_nodup (fun e he => ?_)
  unfold Proof.Full.fullSpecs
  iterate 10 apply List.mem_append_left
  exact List.mem_append_right _ he

/-- `Proof.Full.fullEnv` satisfies the `4`-function `FullMem`-free `Spec.Kitten.specs` table. -/
public theorem fullEnv_sat_kittenSpecs : Proof.Full.fullEnv.Sat Spec.Kitten.specs :=
  sat_kittenSpecs_of_sat_proof fullEnv_sat_proofKitten

/-- `Proof.Full.fullEnv` satisfies `Spec.Kitten.kittenMaxVarsSpec`. -/
public theorem fullEnv_has_kitten_max_vars :
    Proof.Full.fullEnv.Has "kitten_max_vars" Spec.Kitten.kittenMaxVarsSpec :=
  has_kitten_max_vars fullEnv_sat_proofKitten

/-- `Proof.Full.fullEnv` satisfies `Spec.Kitten.kittenInitSpec`. -/
public theorem fullEnv_has_kitten_init :
    Proof.Full.fullEnv.Has "kitten_init" Spec.Kitten.kittenInitSpec :=
  has_kitten_init fullEnv_sat_proofKitten

/-- `Proof.Full.fullEnv` satisfies `Spec.Kitten.kittenAddClauseSpec`. -/
public theorem fullEnv_has_kitten_add_clause :
    Proof.Full.fullEnv.Has "kitten_add_clause" Spec.Kitten.kittenAddClauseSpec :=
  has_kitten_add_clause fullEnv_sat_proofKitten

/-- `Proof.Full.fullEnv` satisfies `Spec.Kitten.kittenSolveSpec`. -/
public theorem fullEnv_has_kitten_solve :
    Proof.Full.fullEnv.Has "kitten_solve" Spec.Kitten.kittenSolveSpec :=
  has_kitten_solve fullEnv_sat_proofKitten

end LeanQbe.T.Examples.Kissat.Proof.Kitten
