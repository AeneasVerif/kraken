/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_set_configuration
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_presets
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Config.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Proof for `kissat_set_configuration` (`Proofs.Config.kissat_set_configuration`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open scoped LeanQbe.T.FC

local macro "cfg_set_branch" hFn:ident cfgId:ident cid:ident hOfId:ident presetOk:ident
    init:ident ext:ident sw:ident R:ident hExt:ident hInitOf:ident hQ:ident : tactic =>
  `(tactic| (
    have hid : $cfgId = $cid := by assumption
    subst hid
    have hOf : cfgOfId? $cid = some _ := $hOfId
    rw [hOf] at $hQ:ident
    dsimp only at $hQ:ident
    c0_hcall $hFn
    refine ⟨$init, $ext, $sw, $R, $hExt, $hInitOf, ?_, ?_⟩
    · framecalc
    · intro ext' m' hInit' hEq' hWm' hNe' hWord' hm'
      sym =>
      fsteps
      ftactic =>
        exact $hQ ext' m' hInit' hEq' hWm' hNe' (hWord' $presetOk) (by framecalc)))

public section

theorem kissat_set_configuration_wp (Γ : Env)
    (hDef : Γ.Has "kissat_config_default" (configPresetSetSpec cfgDefault))
    (hPlain : Γ.Has "kissat_config_plain" (configPresetSetSpec cfgPlain))
    (hBasic : Γ.Has "kissat_config_basic" (configPresetSetSpec cfgBasic))
    (hSat : Γ.Has "kissat_config_sat" (configPresetSetSpec cfgSat))
    (hUnsat : Γ.Has "kissat_config_unsat" (configPresetSetSpec cfgUnsat)) :
    ∀ a m Q X, setConfigurationSpec a m Q X →
      Func.wp Γ Src.Config.kissat_set_configuration_body a m Q X := by
  rintro ⟨h, cfgId, ⟨⟩⟩ m Q X ⟨init, ext, sw, R, hExt, hInitOf, hm, hQ⟩
  unfold Func.wp Src.Config.kissat_set_configuration_body
  sym =>
  fsteps
  · ftactic =>
      cfg_set_branch hDef cfgId cfgIdDefault cfgOfId?_default cfgPresetOk_default
        init ext sw R hExt hInitOf hQ
  · ftactic =>
      cfg_set_branch hPlain cfgId cfgIdPlain cfgOfId?_plain cfgPresetOk_plain
        init ext sw R hExt hInitOf hQ
  · ftactic =>
      cfg_set_branch hBasic cfgId cfgIdBasic cfgOfId?_basic cfgPresetOk_basic
        init ext sw R hExt hInitOf hQ
  · ftactic =>
      cfg_set_branch hSat cfgId cfgIdSat cfgOfId?_sat cfgPresetOk_sat
        init ext sw R hExt hInitOf hQ
  · ftactic =>
      cfg_set_branch hUnsat cfgId cfgIdUnsat cfgOfId?_unsat cfgPresetOk_unsat
        init ext sw R hExt hInitOf hQ
  · ftactic =>
      have h0 : cfgId ≠ cfgIdDefault := by assumption
      have h1 : cfgId ≠ cfgIdPlain := by assumption
      have h2 : cfgId ≠ cfgIdBasic := by assumption
      have h3 : cfgId ≠ cfgIdSat := by assumption
      have h4 : cfgId ≠ cfgIdUnsat := by assumption
      rw [cfgOfId?_none h0 h1 h2 h3 h4] at hQ
      exact hQ

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
