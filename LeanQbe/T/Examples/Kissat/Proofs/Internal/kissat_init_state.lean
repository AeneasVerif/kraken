/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_state
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_init_state` (`Proofs.Internal.kissat_init_state`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

/-- Generic WP soundness proof for `kissat_init_state` over any forwarded state spec `S`. -/
public theorem kissat_init_state_wp_gen (Γ : Env)
    (S : Spec [i64, i64, i64, i64, i64] [.bool])
    (hImpl : Γ.Has "kissat_init_state_impl" S) :
    ∀ a m Q X, S a m Q X → Func.wp Γ kissat_init_state_body a m Q X := by
  rintro ⟨cnf_ptr, cend, hdr_addr, avail, fuel, ⟨⟩⟩ m Q X hsp
  unfold Func.wp kissat_init_state_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hImpl
      exact hsp

/-- WP soundness proof for `kissat_init_state`. -/
public theorem kissat_init_state_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_init_state_impl" kissatInitStateImplSpec) :
    ∀ a m Q X, kissatInitStateSpec a m Q X → Func.wp Γ kissat_init_state_body a m Q X :=
  kissat_init_state_wp_gen Γ kissatInitStateImplSpec hImpl

end LeanQbe.T.Examples.Kissat.Proofs.Internal
