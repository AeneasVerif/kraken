/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_tiers_init
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_tiers_ensure_init
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_sync_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_compute_tier_limits_mode
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_compute_and_set_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_update_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_record_glue_used
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_tier1_limit
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_tier2_limit
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_delaying
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_bump_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_reduce_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_update
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_allow

/-!
# Canonical Upward-Only Specification Hub for `Tiers` (`Spec.Tiers`)

Re-exports all `18` per-function `Tiers` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T

/-- Canonical `18`-row `SpecEntry` table aligned 1-to-1 with `Src.Tiers.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_tiers_init", [i64], [], tiersInitSpec, true⟩
  , ⟨"kissat_tiers_ensure_init", [i64], [], tiersEnsureInitSpec, true⟩
  , ⟨"kissat_add_ticks", [i64, i64], [], addTicksSpec, true⟩
  , ⟨"kissat_sync_tier_limits", [i64], [], syncTierLimitsSpec, true⟩
  , ⟨"kissat_compute_tier_limits_mode", [i64, i64], [], computeTierLimitsModeSpec, true⟩
  , ⟨"kissat_compute_and_set_tier_limits", [i64], [], computeAndSetTierLimitsSpec, true⟩
  , ⟨"kissat_update_tier_limits", [i64], [], updateTierLimitsSpec, true⟩
  , ⟨"kissat_record_glue_used", [i64, i64], [], recordGlueUsedSpec, true⟩
  , ⟨"kissat_get_tier1_limit", [i64, .bool], [i64], getTier1LimitSpec, true⟩
  , ⟨"kissat_get_tier2_limit", [i64, .bool], [i64], getTier2LimitSpec, true⟩
  , ⟨"kissat_delaying", [i64, i64], [.bool], delayingSpec, true⟩
  , ⟨"kissat_bump_delay", [i64, i64], [], bumpDelaySpec, true⟩
  , ⟨"kissat_reduce_delay", [i64, i64], [], reduceDelaySpec, true⟩
  , ⟨"kissat_get_watermark", [i64, i64], [i64], getWatermarkSpec, true⟩
  , ⟨"kissat_set_watermark", [i64, i64, i64], [], setWatermarkSpec, true⟩
  , ⟨"kissat_decision_rate_init", [i64], [], decisionRateInitSpec, true⟩
  , ⟨"kissat_decision_rate_update", [i64], [], decisionRateUpdateSpec, true⟩
  , ⟨"kissat_decision_rate_allow", [i64], [.bool], decisionRateAllowSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, e.spec.XFree := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tiersInitSpec_xfree
  · exact tiersEnsureInitSpec_xfree
  · exact addTicksSpec_xfree
  · exact syncTierLimitsSpec_xfree
  · exact computeTierLimitsModeSpec_xfree
  · exact computeAndSetTierLimitsSpec_xfree
  · exact updateTierLimitsSpec_xfree
  · exact recordGlueUsedSpec_xfree
  · exact getTier1LimitSpec_xfree
  · exact getTier2LimitSpec_xfree
  · exact delayingSpec_xfree
  · exact bumpDelaySpec_xfree
  · exact reduceDelaySpec_xfree
  · exact getWatermarkSpec_xfree
  · exact setWatermarkSpec_xfree
  · exact decisionRateInitSpec_xfree
  · exact decisionRateUpdateSpec_xfree
  · exact decisionRateAllowSpec_xfree

theorem mem_kissat_tiers_init :
    ⟨"kissat_tiers_init", [i64], [], tiersInitSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_tiers_ensure_init :
    ⟨"kissat_tiers_ensure_init", [i64], [], tiersEnsureInitSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_add_ticks :
    ⟨"kissat_add_ticks", [i64, i64], [], addTicksSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_sync_tier_limits :
    ⟨"kissat_sync_tier_limits", [i64], [], syncTierLimitsSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_compute_tier_limits_mode :
    ⟨"kissat_compute_tier_limits_mode", [i64, i64], [],
      computeTierLimitsModeSpec, true⟩ ∈ specs := by
  simp [specs]

theorem mem_kissat_compute_and_set_tier_limits :
    ⟨"kissat_compute_and_set_tier_limits", [i64], [],
      computeAndSetTierLimitsSpec, true⟩ ∈ specs := by
  simp [specs]

theorem mem_kissat_update_tier_limits :
    ⟨"kissat_update_tier_limits", [i64], [], updateTierLimitsSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_record_glue_used :
    ⟨"kissat_record_glue_used", [i64, i64], [], recordGlueUsedSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_get_tier1_limit :
    ⟨"kissat_get_tier1_limit", [i64, .bool], [i64], getTier1LimitSpec, true⟩ ∈ specs := by
  simp [specs]

theorem mem_kissat_get_tier2_limit :
    ⟨"kissat_get_tier2_limit", [i64, .bool], [i64], getTier2LimitSpec, true⟩ ∈ specs := by
  simp [specs]

theorem mem_kissat_delaying :
    ⟨"kissat_delaying", [i64, i64], [.bool], delayingSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_bump_delay :
    ⟨"kissat_bump_delay", [i64, i64], [], bumpDelaySpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_reduce_delay :
    ⟨"kissat_reduce_delay", [i64, i64], [], reduceDelaySpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_get_watermark :
    ⟨"kissat_get_watermark", [i64, i64], [i64], getWatermarkSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_set_watermark :
    ⟨"kissat_set_watermark", [i64, i64, i64], [], setWatermarkSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_decision_rate_init :
    ⟨"kissat_decision_rate_init", [i64], [], decisionRateInitSpec, true⟩ ∈ specs := by simp [specs]

theorem mem_kissat_decision_rate_update :
    ⟨"kissat_decision_rate_update", [i64], [], decisionRateUpdateSpec, true⟩ ∈ specs := by
  simp [specs]

theorem mem_kissat_decision_rate_allow :
    ⟨"kissat_decision_rate_allow", [i64], [.bool], decisionRateAllowSpec, true⟩ ∈ specs := by
  simp [specs]

theorem has_kissat_tiers_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_tiers_init" tiersInitSpec :=
  Env.Sat.has h mem_kissat_tiers_init tiersInitSpec_xfree

theorem has_kissat_tiers_ensure_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec :=
  Env.Sat.has h mem_kissat_tiers_ensure_init tiersEnsureInitSpec_xfree

theorem has_kissat_add_ticks {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_add_ticks" addTicksSpec :=
  Env.Sat.has h mem_kissat_add_ticks addTicksSpec_xfree

theorem has_kissat_sync_tier_limits {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec :=
  Env.Sat.has h mem_kissat_sync_tier_limits syncTierLimitsSpec_xfree

theorem has_kissat_compute_tier_limits_mode {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compute_tier_limits_mode" computeTierLimitsModeSpec :=
  Env.Sat.has h mem_kissat_compute_tier_limits_mode computeTierLimitsModeSpec_xfree

theorem has_kissat_compute_and_set_tier_limits {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compute_and_set_tier_limits" computeAndSetTierLimitsSpec :=
  Env.Sat.has h mem_kissat_compute_and_set_tier_limits computeAndSetTierLimitsSpec_xfree

theorem has_kissat_update_tier_limits {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_update_tier_limits" updateTierLimitsSpec :=
  Env.Sat.has h mem_kissat_update_tier_limits updateTierLimitsSpec_xfree

theorem has_kissat_record_glue_used {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_record_glue_used" recordGlueUsedSpec :=
  Env.Sat.has h mem_kissat_record_glue_used recordGlueUsedSpec_xfree

theorem has_kissat_get_tier1_limit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_get_tier1_limit" getTier1LimitSpec :=
  Env.Sat.has h mem_kissat_get_tier1_limit getTier1LimitSpec_xfree

theorem has_kissat_get_tier2_limit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_get_tier2_limit" getTier2LimitSpec :=
  Env.Sat.has h mem_kissat_get_tier2_limit getTier2LimitSpec_xfree

theorem has_kissat_delaying {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_delaying" delayingSpec :=
  Env.Sat.has h mem_kissat_delaying delayingSpec_xfree

theorem has_kissat_bump_delay {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bump_delay" bumpDelaySpec :=
  Env.Sat.has h mem_kissat_bump_delay bumpDelaySpec_xfree

theorem has_kissat_reduce_delay {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_reduce_delay" reduceDelaySpec :=
  Env.Sat.has h mem_kissat_reduce_delay reduceDelaySpec_xfree

theorem has_kissat_get_watermark {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_get_watermark" getWatermarkSpec :=
  Env.Sat.has h mem_kissat_get_watermark getWatermarkSpec_xfree

theorem has_kissat_set_watermark {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_set_watermark" setWatermarkSpec :=
  Env.Sat.has h mem_kissat_set_watermark setWatermarkSpec_xfree

theorem has_kissat_decision_rate_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_decision_rate_init" decisionRateInitSpec :=
  Env.Sat.has h mem_kissat_decision_rate_init decisionRateInitSpec_xfree

theorem has_kissat_decision_rate_update {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_decision_rate_update" decisionRateUpdateSpec :=
  Env.Sat.has h mem_kissat_decision_rate_update decisionRateUpdateSpec_xfree

theorem has_kissat_decision_rate_allow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_decision_rate_allow" decisionRateAllowSpec :=
  Env.Sat.has h mem_kissat_decision_rate_allow decisionRateAllowSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
