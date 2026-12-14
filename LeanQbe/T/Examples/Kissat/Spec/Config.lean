/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Config` (`Spec.Config`)

Coalesced specification module defining `Config` contracts and `specs` matching
`Src.Config.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T
open Std.ExtHashMap

/-- Pure contract returning a fixed `BitVec 64` preset bitmask (`kissat_config_mask_*`). -/
@[expose] def maskSpec (v : BitVec 64) : Spec [] [i64] :=
  fun () m Q _ => Q (v, ()) m

/-- Pure contract for `kissat_config_has_id`: checks `cfgId ≤ cfgIdUnsat`. -/
@[expose] def hasIdSpec : Spec [i64] [.bool] :=
  fun (cfgId, ()) m Q _ => Q (decide (cfgId ≤ cfgIdUnsat), ()) m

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

/-- Small-footprint contract for `kissat_config_flag(h, mask)`: queries `(cfgWordOfExt ext &&& mask)
!= 0#64` while ensuring `M6ExtInitOk ext'`. -/
@[expose] def configFlagSpec : Spec [i64, i64] [.bool] :=
  fun (h, mask, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext) →
        (wmMem init h sw ext' ⋆ R) m' →
        Q (((cfgWordOfExt ext &&& mask) != 0#64), ()) m'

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

/-- Small-footprint contract for `kissat_config_target(h)`: returns
`cfgTargetVal (cfgWordOfExt ext)` (`1` or `2`) while ensuring `M6ExtInitOk ext'`. -/
@[expose] def configTargetSpec : Spec [i64] [i64] :=
  fun (h, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext) →
        (wmMem init h sw ext' ⋆ R) m' →
        Q (cfgTargetVal (cfgWordOfExt ext), ()) m'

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

/-- Canonical `17`-row small-footprint specification table for `Kissat.Src.Config`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_config_mask_default", [],         [i64],   maskSpec cfgDefault,          true⟩
  , ⟨"kissat_config_mask_plain",   [],         [i64],   maskSpec cfgPlain,            true⟩
  , ⟨"kissat_config_mask_basic",   [],         [i64],   maskSpec cfgBasic,            true⟩
  , ⟨"kissat_config_mask_sat",     [],         [i64],   maskSpec cfgSat,              true⟩
  , ⟨"kissat_config_mask_unsat",   [],         [i64],   maskSpec cfgUnsat,            true⟩
  , ⟨"kissat_config_get",          [i64],      [i64],   configGetSpec,                true⟩
  , ⟨"kissat_config_flag",         [i64, i64], [.bool], configFlagSpec,               true⟩
  , ⟨"kissat_config_stable",       [i64],      [i64],   configStableSpec,             true⟩
  , ⟨"kissat_config_target",       [i64],      [i64],   configTargetSpec,             true⟩
  , ⟨"kissat_config_restartint",   [i64],      [i64],   configRestartintSpec,         true⟩
  , ⟨"kissat_config_default",      [i64],      [],      configPresetSetSpec cfgDefault, true⟩
  , ⟨"kissat_config_plain",        [i64],      [],      configPresetSetSpec cfgPlain,   true⟩
  , ⟨"kissat_config_basic",        [i64],      [],      configPresetSetSpec cfgBasic,   true⟩
  , ⟨"kissat_config_sat",          [i64],      [],      configPresetSetSpec cfgSat,     true⟩
  , ⟨"kissat_config_unsat",        [i64],      [],      configPresetSetSpec cfgUnsat,   true⟩
  , ⟨"kissat_config_has_id",       [i64],      [.bool], hasIdSpec,                    true⟩
  , ⟨"kissat_set_configuration",   [i64, i64], [.bool], setConfigurationSpec,         true⟩
  ]

end LeanQbe.T.Examples.Kissat.Spec.Config
