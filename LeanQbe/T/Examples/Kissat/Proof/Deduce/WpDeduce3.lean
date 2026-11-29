/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Deduce.Spec
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpDeduce3a
import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpDeduceTop

/-!
# Kissat 1-UIP Deduce Top-Level WP (`Proof.Deduce.WpDeduce3`)

Composes `WpDeduceTop.kissat_deduce_first_uip_clause_loop_wp` with
`WpDeduce3a.deduce_loop_rsn_wp` to prove `kissat_deduce_first_uip_clause_wp`
against `Proof.Deduce.Spec.fullDeduce1uipM6HdrSpec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Deduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proof.Deduce.Spec

/-- Canonical `Func.wp` proof for `kissat_deduce_first_uip_clause` (`Spec.fullDeduce1uipM6HdrSpec`).
-/
theorem kissat_deduce_first_uip_clause_wp (Γ : Env)
    (hLit : Γ.Has "kissat_analyze_literal" fullAnalyzeLitSpec)
    (hRsn : Γ.Has "kissat_analyze_reason" s13AnalyzeRsnHdrSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" fullClearAnaSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" step13OtfsLargeSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" fullOtfsBinSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" fullOtfsSubsumeSpec) :
    ∀ a m Q X, fullDeduce1uipM6HdrSpec a m Q X →
      Func.wp Γ kissat_deduce_first_uip_clause_body a m Q X :=
  kissat_deduce_first_uip_clause_loop_wp Γ hLit hRsn hClr
    (@deduce_loop_rsn_wp Γ hRsn hClr hBin hLarge hSub)

end LeanQbe.T.Examples.Kissat.Proof.Deduce
