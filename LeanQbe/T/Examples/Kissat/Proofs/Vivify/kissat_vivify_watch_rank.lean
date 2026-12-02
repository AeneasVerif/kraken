/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_watch_rank
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_vivify_watch_rank`
(`Proofs.Vivify.kissat_vivify_watch_rank`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

/-- FrameCalc WP soundness proof for `kissat_vivify_watch_rank`. -/
public theorem kissat_vivify_watch_rank_wp (Γ : Env) :
    ∀ a m Q X, vivWatchRankSpec a m Q X →
      Func.wp Γ kissat_vivify_watch_rank_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hcv, hlit, hlen, hm, hQ⟩
  unfold dimacsBound at hmv
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hvl : lit.toNat < vs.values.length := by omega
  have hll : (lit >>> 1#32).toNat < vs.level.length := by grind
  simp only [vivWatchRankArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
  unfold Func.wp kissat_vivify_watch_rank_body
  sym =>
    fsteps_nogrp
    all_goals ftactic => exact hQ _

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
