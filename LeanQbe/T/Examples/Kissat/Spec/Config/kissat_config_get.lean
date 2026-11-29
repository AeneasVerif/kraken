/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification for `kissat_config_get` (`Spec.Config.kissat_config_get`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T
open Std.ExtHashMap

public section

/-- Small-footprint contract for `kissat_config_get(h)`: returns `cfgWordOfExt ext`
(with `cfgFlagInit` guaranteed set) while ensuring `M6ExtInitOk ext'`. -/
@[expose] def configGetSpec : Spec [i64] [i64] :=
  fun (h, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext) →
        (wmMem init h sw ext' ⋆ R) m' →
        Q (cfgWordOfExt ext, ()) m'

theorem configGetSpec_xfree : Spec.XFree configGetSpec := by xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config
