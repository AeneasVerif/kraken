/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_masks
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_has_id
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_get
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_flag
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_stable
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_target
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_restartint
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_presets
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_set_configuration
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Small-Footprint Specification Hub (`Spec.Config`)

Upward-only specification hub re-exporting `Spec.Config.*` (`0` `Src.*` imports) and defining
the canonical `17`-row `specs : List SpecEntry` table plus `mem_*` / `has_*` projections.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T

public section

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

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

/-! ## `List.Mem` and `Env.Sat specs` Projections -/

theorem mem_kissat_config_mask_default :
    ⟨"kissat_config_mask_default", [], [i64], maskSpec cfgDefault, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_mask_plain :
    ⟨"kissat_config_mask_plain", [], [i64], maskSpec cfgPlain, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_mask_basic :
    ⟨"kissat_config_mask_basic", [], [i64], maskSpec cfgBasic, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_mask_sat :
    ⟨"kissat_config_mask_sat", [], [i64], maskSpec cfgSat, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_mask_unsat :
    ⟨"kissat_config_mask_unsat", [], [i64], maskSpec cfgUnsat, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_get :
    ⟨"kissat_config_get", [i64], [i64], configGetSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_flag :
    ⟨"kissat_config_flag", [i64, i64], [.bool], configFlagSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_stable :
    ⟨"kissat_config_stable", [i64], [i64], configStableSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_target :
    ⟨"kissat_config_target", [i64], [i64], configTargetSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_restartint :
    ⟨"kissat_config_restartint", [i64], [i64], configRestartintSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_default :
    ⟨"kissat_config_default", [i64], [], configPresetSetSpec cfgDefault, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_plain :
    ⟨"kissat_config_plain", [i64], [], configPresetSetSpec cfgPlain, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_basic :
    ⟨"kissat_config_basic", [i64], [], configPresetSetSpec cfgBasic, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_sat :
    ⟨"kissat_config_sat", [i64], [], configPresetSetSpec cfgSat, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_unsat :
    ⟨"kissat_config_unsat", [i64], [], configPresetSetSpec cfgUnsat, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_config_has_id :
    ⟨"kissat_config_has_id", [i64], [.bool], hasIdSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem mem_kissat_set_configuration :
    ⟨"kissat_set_configuration", [i64, i64], [.bool], setConfigurationSpec, true⟩ ∈ specs :=
  by simp [specs]

theorem has_kissat_config_mask_default {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_mask_default" (maskSpec cfgDefault) :=
  Env.Sat.has h mem_kissat_config_mask_default (maskSpec_xfree cfgDefault)

theorem has_kissat_config_mask_plain {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_mask_plain" (maskSpec cfgPlain) :=
  Env.Sat.has h mem_kissat_config_mask_plain (maskSpec_xfree cfgPlain)

theorem has_kissat_config_mask_basic {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_mask_basic" (maskSpec cfgBasic) :=
  Env.Sat.has h mem_kissat_config_mask_basic (maskSpec_xfree cfgBasic)

theorem has_kissat_config_mask_sat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_mask_sat" (maskSpec cfgSat) :=
  Env.Sat.has h mem_kissat_config_mask_sat (maskSpec_xfree cfgSat)

theorem has_kissat_config_mask_unsat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_mask_unsat" (maskSpec cfgUnsat) :=
  Env.Sat.has h mem_kissat_config_mask_unsat (maskSpec_xfree cfgUnsat)

theorem has_kissat_config_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_get" configGetSpec :=
  Env.Sat.has h mem_kissat_config_get configGetSpec_xfree

theorem has_kissat_config_flag {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_flag" configFlagSpec :=
  Env.Sat.has h mem_kissat_config_flag configFlagSpec_xfree

theorem has_kissat_config_stable {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_stable" configStableSpec :=
  Env.Sat.has h mem_kissat_config_stable configStableSpec_xfree

theorem has_kissat_config_target {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_target" configTargetSpec :=
  Env.Sat.has h mem_kissat_config_target configTargetSpec_xfree

theorem has_kissat_config_restartint {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_restartint" configRestartintSpec :=
  Env.Sat.has h mem_kissat_config_restartint configRestartintSpec_xfree

theorem has_kissat_config_default {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_default" (configPresetSetSpec cfgDefault) :=
  Env.Sat.has h mem_kissat_config_default (configPresetSetSpec_xfree cfgDefault)

theorem has_kissat_config_plain {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_plain" (configPresetSetSpec cfgPlain) :=
  Env.Sat.has h mem_kissat_config_plain (configPresetSetSpec_xfree cfgPlain)

theorem has_kissat_config_basic {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_basic" (configPresetSetSpec cfgBasic) :=
  Env.Sat.has h mem_kissat_config_basic (configPresetSetSpec_xfree cfgBasic)

theorem has_kissat_config_sat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_sat" (configPresetSetSpec cfgSat) :=
  Env.Sat.has h mem_kissat_config_sat (configPresetSetSpec_xfree cfgSat)

theorem has_kissat_config_unsat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_unsat" (configPresetSetSpec cfgUnsat) :=
  Env.Sat.has h mem_kissat_config_unsat (configPresetSetSpec_xfree cfgUnsat)

theorem has_kissat_config_has_id {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_config_has_id" hasIdSpec :=
  Env.Sat.has h mem_kissat_config_has_id hasIdSpec_xfree

theorem has_kissat_set_configuration {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_set_configuration" setConfigurationSpec :=
  Env.Sat.has h mem_kissat_set_configuration setConfigurationSpec_xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config
