/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification for `kissat_set_configuration` (`Spec.Config.kissat_set_configuration`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T
open Std.ExtHashMap

public section

/-- Small-footprint contract for `kissat_set_configuration(h, cfg_id)`: installs preset
`cfgOfId? cfg_id` when `cfg_id ≤ cfgIdUnsat` (returning `true`), and leaves memory untouched
when invalid (returning `false`). -/
@[expose] def setConfigurationSpec : Spec [i64, i64] [.bool] :=
  fun (h, cfgId, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      match cfgOfId? cfgId with
      | none => Q (false, ()) m
      | some preset =>
        ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
          M6ExtInitOk ext' →
          (M6ExtInitOk ext →
            ext' = ext.set m6WmCfgIdx (cfgEncodeWm4 (ext[m6WmCfgIdx]?.getD 0#64) preset)) →
          ext'[m6WmCfgIdx]? = some (cfgEncodeWm4 (cfgRawWm4 ext) preset) →
          (M6ExtInitOk ext → ∀ j, j ≠ m6WmCfgIdx → ext'[j]? = ext[j]?) →
          cfgWordOfExt ext' = preset →
          (wmMem init h sw ext' ⋆ R) m' →
          Q (true, ()) m'

theorem setConfigurationSpec_xfree : Spec.XFree setConfigurationSpec := by xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config
