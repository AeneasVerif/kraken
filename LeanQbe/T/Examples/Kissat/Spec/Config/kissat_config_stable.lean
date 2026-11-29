/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification for `kissat_config_stable` (`Spec.Config.kissat_config_stable`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T
open Std.ExtHashMap

public section

/-- Small-footprint contract for `kissat_config_stable(h)`: returns
`cfgStableVal (cfgWordOfExt ext)` (`0`, `1`, or `2`) while ensuring `M6ExtInitOk ext'`. -/
@[expose] def configStableSpec : Spec [i64] [i64] :=
  fun (h, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext) →
        (wmMem init h sw ext' ⋆ R) m' →
        Q (cfgStableVal (cfgWordOfExt ext), ()) m'

theorem configStableSpec_xfree : Spec.XFree configStableSpec := by xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config
