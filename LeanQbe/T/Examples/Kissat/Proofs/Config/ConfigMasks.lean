/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: kissat_config_mask_default kissat_config_mask_plain kissat_config_mask_basic
-- c0-scc: kissat_config_mask_sat kissat_config_mask_unsat

public import LeanQbe.T.Examples.Kissat.Spec.Config
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Proofs for Preset Mask Accessors (`Proofs.Config.ConfigMasks`)

Proves `kissat_config_mask_{default,plain,basic,sat,unsat}_wp` against `maskSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open scoped LeanQbe.T.FC

local macro "cfg_mask_wp" body:ident : tactic =>
  `(tactic| (
    rintro ⟨⟩ m Q X hQ
    unfold Func.wp $body
    sym =>
    fsteps
    ftactic =>
      refine Eq.mpr ?_ hQ
      congr 2))

public theorem kissat_config_mask_default_wp (Γ : Env) :
    ∀ a m Q X, maskSpec cfgDefault a m Q X →
      Func.wp Γ Src.Config.kissat_config_mask_default_body a m Q X := by
  cfg_mask_wp Src.Config.kissat_config_mask_default_body

public theorem kissat_config_mask_plain_wp (Γ : Env) :
    ∀ a m Q X, maskSpec cfgPlain a m Q X →
      Func.wp Γ Src.Config.kissat_config_mask_plain_body a m Q X := by
  cfg_mask_wp Src.Config.kissat_config_mask_plain_body

public theorem kissat_config_mask_basic_wp (Γ : Env) :
    ∀ a m Q X, maskSpec cfgBasic a m Q X →
      Func.wp Γ Src.Config.kissat_config_mask_basic_body a m Q X := by
  cfg_mask_wp Src.Config.kissat_config_mask_basic_body

public theorem kissat_config_mask_sat_wp (Γ : Env) :
    ∀ a m Q X, maskSpec cfgSat a m Q X →
      Func.wp Γ Src.Config.kissat_config_mask_sat_body a m Q X := by
  cfg_mask_wp Src.Config.kissat_config_mask_sat_body

public theorem kissat_config_mask_unsat_wp (Γ : Env) :
    ∀ a m Q X, maskSpec cfgUnsat a m Q X →
      Func.wp Γ Src.Config.kissat_config_mask_unsat_body a m Q X := by
  cfg_mask_wp Src.Config.kissat_config_mask_unsat_body

end LeanQbe.T.Examples.Kissat.Proofs.Config
