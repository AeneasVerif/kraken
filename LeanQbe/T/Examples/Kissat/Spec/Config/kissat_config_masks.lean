/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Pure Preset Mask Specifications (`Spec.Config.kissat_config_masks`)

Specifications for the `5` zero-memory preset bitmask accessors (`kissat_config_mask_*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T

public section

/-- Pure contract returning a fixed `BitVec 64` preset bitmask (`kissat_config_mask_*`). -/
@[expose] def maskSpec (v : BitVec 64) : Spec [] [i64] :=
  fun () m Q _ => Q (v, ()) m

theorem maskSpec_xfree (v : BitVec 64) : Spec.XFree (maskSpec v) := by xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config
