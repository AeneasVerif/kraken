/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Internal.SpecBridgeCore
public import LeanQbe.T.Examples.Kissat.Proof.Full

/-!
# Refinement Bridge for `Spec.Internal.kissat_init_workspace` (`Proof.Internal.SpecBridge`)

Thin `Proof.Full` wrapper re-exporting `Proof.Internal.SpecBridgeCore` and attaching
`fullEnv_has_kissat_init_workspace` (`<= std3`, `0 unsafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

/-- `Proof.Full.fullEnv` satisfies `Spec.Internal.kissatInitWorkspaceSpec`. -/
public theorem fullEnv_has_kissat_init_workspace :
    Proof.Full.fullEnv.Has "kissat_init_workspace" Spec.Internal.kissatInitWorkspaceSpec := by
  have hSat : Proof.Full.fullEnv.Sat Spec.specs := by
    refine Env.Sat.ofTable Proof.Full.fullSpecs_nodup (fun e he => ?_)
    unfold Proof.Full.fullSpecs
    iterate 30 apply List.mem_append_left
    exact List.mem_append_right _ he
  exact has_kissat_init_workspace hSat

end LeanQbe.T.Examples.Kissat.Proof.Internal
