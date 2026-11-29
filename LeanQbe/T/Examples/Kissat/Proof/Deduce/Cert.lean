/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Deduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpAnalyzeLitClear
import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpAnalyzeRsn
import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpDeduce3
import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpOtfsBin
import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpOtfsLarge2b

/-!
# Canonical Segment Certificate for `Kissat.Src.Deduce` (`Kissat.Proof.Deduce.Cert`)

Proves `cert : SegCert Spec.deps Src.Deduce.fns Spec.specs` over the `Arena`, `Tiers`,
and `Watch` dependency contracts.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Deduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Proof.Deduce.Spec

theorem cert : SegCert Spec.deps Deduce.fns Spec.specs := by
  intro Γ hdeps hrows
  obtain ⟨hAT, hWatch⟩ := Env.Sat.append_iff.mp hdeps
  obtain ⟨hArena, hTiers⟩ := Env.Sat.append_iff.mp hAT
  have hNext := Arena.Spec.has_kissat_arena_next hArena
  have hRec := Tiers.Spec.has_kissat_record_glue_used hTiers
  have hDefrag := Watch.Spec.has_kissat_defrag_vectors hWatch
  have hUnw := Watch.Spec.has_kissat_unwatch_large hWatch
  have hPush := Watch.Spec.has_kissat_push_watch hWatch
  have hLit := has_kissat_analyze_literal hrows
  have hRsn := has_kissat_analyze_reason hrows
  have hClr := has_kissat_reset_analyzed hrows
  have hLarge := has_kissat_large_on_the_fly_strengthen hrows
  have hBin := has_kissat_binary_on_the_fly_strengthen hrows
  have hSub := has_kissat_on_the_fly_subsume hrows
  exact
    ⟨ SpecEntry.Impl.of (kissat_analyze_literal_wp Γ)
    , SpecEntry.Impl.of (kissat_analyze_reason_wp Γ hLit hRec)
    , SpecEntry.Impl.of (kissat_reset_analyzed_wp Γ)
    , SpecEntry.Impl.of (kissat_large_on_the_fly_strengthen_wp Γ hDefrag hUnw hPush)
    , SpecEntry.Impl.of (kissat_binary_on_the_fly_strengthen_wp Γ hNext hDefrag hUnw hPush)
    , SpecEntry.Impl.of (kissat_on_the_fly_subsume_wp Γ)
    , SpecEntry.Impl.of (kissat_deduce_first_uip_clause_wp Γ hLit hRsn hClr hLarge hBin hSub)
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Deduce
