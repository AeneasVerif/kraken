/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_config_masks
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_config_has_id
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_config_get
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_config_flag
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_config_stable
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_config_target
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_config_restartint
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_config_presets
import LeanQbe.T.Examples.Kissat.Proofs.Config.kissat_set_configuration

/-!
# Canonical Segment Certificate Hub (`Proofs.Config`)

Upward-only verification hub for `Kissat.Src.Config` (`17` C0 functions). Exports `deps`,
`specs_sigs`, `specs_nodup`, `specs_noExit`, `subsysCert`, and `cert : SegCert deps Src.Config.fns
Spec.Config.specs` while keeping all leaf WP proofs private.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-- Upstream watermark dependencies for `Kissat.Src.Config.fns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_get_watermark", [i64, i64],      [i64], wmGetSpec, true⟩
  , ⟨"kissat_set_watermark", [i64, i64, i64], [],    wmSetSpec, true⟩
  ]

public theorem specs_sigs :
    Spec.Config.specs.map SpecEntry.sig = Src.Config.fns.map Fn.sig := rfl

public theorem specs_nodup :
    (Spec.Config.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit :
    Spec.Config.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Config.fns Spec.Config.specs := by
  intro Γ hdeps hrows
  have hWmGet : Γ.Has "kissat_get_watermark" wmGetSpec :=
    SpecTable.has_at hdeps 0 rfl wmGetSpec_xfree
  have hWmSet : Γ.Has "kissat_set_watermark" wmSetSpec :=
    SpecTable.has_at hdeps 1 rfl wmSetSpec_xfree
  have hGet : Γ.Has "kissat_config_get" configGetSpec :=
    SpecTable.has_at hrows 5 rfl (by xfree)
  have hDef : Γ.Has "kissat_config_default" (configPresetSetSpec cfgDefault) :=
    SpecTable.has_at hrows 10 rfl (by xfree)
  have hPlain : Γ.Has "kissat_config_plain" (configPresetSetSpec cfgPlain) :=
    SpecTable.has_at hrows 11 rfl (by xfree)
  have hBasic : Γ.Has "kissat_config_basic" (configPresetSetSpec cfgBasic) :=
    SpecTable.has_at hrows 12 rfl (by xfree)
  have hSat : Γ.Has "kissat_config_sat" (configPresetSetSpec cfgSat) :=
    SpecTable.has_at hrows 13 rfl (by xfree)
  have hUnsat : Γ.Has "kissat_config_unsat" (configPresetSetSpec cfgUnsat) :=
    SpecTable.has_at hrows 14 rfl (by xfree)
  exact
    ⟨ SpecEntry.Impl.of (kissat_config_mask_default_wp Γ)
    , SpecEntry.Impl.of (kissat_config_mask_plain_wp Γ)
    , SpecEntry.Impl.of (kissat_config_mask_basic_wp Γ)
    , SpecEntry.Impl.of (kissat_config_mask_sat_wp Γ)
    , SpecEntry.Impl.of (kissat_config_mask_unsat_wp Γ)
    , SpecEntry.Impl.of (kissat_config_get_wp Γ hWmGet)
    , SpecEntry.Impl.of (kissat_config_flag_wp Γ hGet)
    , SpecEntry.Impl.of (kissat_config_stable_wp Γ hGet)
    , SpecEntry.Impl.of (kissat_config_target_wp Γ hGet)
    , SpecEntry.Impl.of (kissat_config_restartint_wp Γ hGet)
    , SpecEntry.Impl.of (kissat_config_default_wp Γ hWmGet hWmSet)
    , SpecEntry.Impl.of (kissat_config_plain_wp Γ hWmGet hWmSet)
    , SpecEntry.Impl.of (kissat_config_basic_wp Γ hWmGet hWmSet)
    , SpecEntry.Impl.of (kissat_config_sat_wp Γ hWmGet hWmSet)
    , SpecEntry.Impl.of (kissat_config_unsat_wp Γ hWmGet hWmSet)
    , SpecEntry.Impl.of (kissat_config_has_id_wp Γ)
    , SpecEntry.Impl.of (kissat_set_configuration_wp Γ hDef hPlain hBasic hSat hUnsat)
    , trivial
    ⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Config.fns, Spec.Config.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Config
