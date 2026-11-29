/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Preset Writer Specification (`Spec.Config.kissat_config_presets`)

Co-specified contract for `kissat_config_{default,plain,basic,sat,unsat}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T
open Std.ExtHashMap

public section

/-- Small-footprint contract for preset writers `kissat_config_{default,plain,basic,sat,unsat}`:
packs `preset` into `watermarks[4]` bits `18..63` while preserving bits `0..17` and all other
`M6HdrExt` words (when initialized). -/
@[expose] def configPresetSetSpec (preset : BitVec 64) : Spec [i64] [] :=
  fun (h, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext →
          ext' = ext.set m6WmCfgIdx (cfgEncodeWm4 (ext[m6WmCfgIdx]?.getD 0#64) preset)) →
        ext'[m6WmCfgIdx]? = some (cfgEncodeWm4 (cfgRawWm4 ext) preset) →
        (M6ExtInitOk ext → ∀ j, j ≠ m6WmCfgIdx → ext'[j]? = ext[j]?) →
        (CfgPresetOk preset → cfgWordOfExt ext' = preset) →
        (wmMem init h sw ext' ⋆ R) m' →
        Q () m'

theorem configPresetSetSpec_xfree (preset : BitVec 64) :
    Spec.XFree (configPresetSetSpec preset) := by xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config
