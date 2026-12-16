/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `rec_buffers_alias` (`Proofs.Ssl.SslAeadCtx.rec_buffers_alias`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

/-- Functional WP proof for `rec_buffers_alias(a, a_len, b, b_len)` against
`recBuffersAliasSpec`: pure overflow-safe unsigned interval overlap check without touching
memory. -/
public theorem rec_buffers_alias_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, recBuffersAliasSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ rec_buffers_alias_body xs m Q X := by
  rintro ⟨a, aLen, b, bLen, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wpRoInd, rec_buffers_alias_body, recBuffersAliasSpec, recBuffersAlias] at hQ ⊢
  by_cases h1 : aLen = 0#64
  · subst h1; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hQ
    sym => fsteps_nogrp
  · have h1b : (aLen == 0#64) = false := beq_false_of_ne h1
    by_cases h2 : bLen = 0#64
    · subst h2; simp only [h1b, beq_self_eq_true, Bool.or_true, ↓reduceIte] at hQ
      sym => fsteps_nogrp
    · have h2b : (bLen == 0#64) = false := beq_false_of_ne h2
      simp only [h1b, h2b, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hQ
      by_cases h3 : a = b
      · subst h3; simp only [beq_self_eq_true, ↓reduceIte] at hQ
        sym => fsteps_nogrp
      · have h3b : (a == b) = false := beq_false_of_ne h3
        simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hQ
        by_cases h4 : a.ult b
        · simp only [h4, ↓reduceIte] at hQ
          by_cases h5 : (b - a).ult aLen
          · simp only [h5, ↓reduceIte] at hQ; sym => fsteps_nogrp
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps_nogrp
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hQ
          by_cases h5 : (a - b).ult bLen
          · simp only [h5, ↓reduceIte] at hQ; sym => fsteps_nogrp
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps_nogrp

#assert_std3 rec_buffers_alias_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
