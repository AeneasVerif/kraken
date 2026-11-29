/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification for `kissat_config_has_id` (`Spec.Config.kissat_config_has_id`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T

public section

/-- Pure contract for `kissat_config_has_id`: checks `cfgId ≤ cfgIdUnsat`. -/
@[expose] def hasIdSpec : Spec [i64] [.bool] :=
  fun (cfgId, ()) m Q _ => Q (decide (cfgId ≤ cfgIdUnsat), ()) m

theorem hasIdSpec_xfree : Spec.XFree hasIdSpec := by xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config
