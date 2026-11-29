/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_has_id
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Proof for `kissat_config_has_id` (`Proofs.Config.kissat_config_has_id`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open scoped LeanQbe.T.FC

public section

theorem kissat_config_has_id_wp (Γ : Env) :
    ∀ a m Q X, hasIdSpec a m Q X →
      Func.wp Γ Src.Config.kissat_config_has_id_body a m Q X := by
  rintro ⟨cfgId, ⟨⟩⟩ m Q X hQ
  unfold Func.wp Src.Config.kissat_config_has_id_body
  sym =>
  fsteps
  ftactic =>
    refine Eq.mpr ?_ hQ
    congr 2

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
