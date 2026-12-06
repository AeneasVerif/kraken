/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_flag
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_get
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Proof for `kissat_config_flag` (`Proofs.Config.kissat_config_flag`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

public section

theorem kissat_config_flag_wp (Γ : Env)
    (hGet : Γ.Has "kissat_config_get" configGetSpec) :
    ∀ a m Q X, configFlagSpec a m Q X →
      Func.wp Γ Src.Config.kissat_config_flag_body a m Q X := by
  rintro ⟨h, mask, ⟨⟩⟩ m Q X ⟨init, ext, sw, R, hExt, hInitOf, hm, hQ⟩
  unfold Func.wp Src.Config.kissat_config_flag_body
  sym =>
    fsteps
    fcall hGet
    fsteps
    tactic => simpa using hQ _ _ (by assumption) (by assumption) hm

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
