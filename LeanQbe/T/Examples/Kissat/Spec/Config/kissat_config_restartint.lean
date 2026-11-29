/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification for `kissat_config_restartint` (`Spec.Config.kissat_config_restartint`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T
open Std.ExtHashMap

public section

/-- Small-footprint contract for `kissat_config_restartint(h)`: returns
`cfgRestartintVal (cfgWordOfExt ext)` (`1` or `50`) while ensuring `M6ExtInitOk ext'`. -/
@[expose] def configRestartintSpec : Spec [i64] [i64] :=
  fun (h, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext) →
        (wmMem init h sw ext' ⋆ R) m' →
        Q (cfgRestartintVal (cfgWordOfExt ext), ()) m'

theorem configRestartintSpec_xfree : Spec.XFree configRestartintSpec := by xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config
