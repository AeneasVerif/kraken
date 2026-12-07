/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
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
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_update
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_allow
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `M6ArrContract` Definitions for `Kissat.Spec.Tiers` (`Proofs.Tiers.Contracts`)

Provides `M6ArrContract` representations, canonical `toSpec.Le` bridges, and widened
`onFootprint` theorems for all `14` `FullHdr` + `M6HdrExt` tier/delay/decision-rate contracts
(`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers

private theorem addTicksHdr_cfg (h : FullHdr) (ticks : BitVec 64) :
    h.CfgEq (addTicksHdr h ticks) := by
  unfold addTicksHdr
  split <;> rfl

/-! ## 1. Ticks, Tier Limits & Glue-Used `M6` Contracts -/

/-- Canonical `M6ArrContract` for `kissat_add_ticks(h, ticks)` (`0` arrays + `M6`). -/
@[expose] public def addTicksC : M6ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  post := fun (_, ticks, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = addTicksHdr h ticks ∧
    ext' = addTicksExt h.switched h.probing h.stable ext ticks

public theorem addTicksC_le : addTicksC.toSpec.Le addTicksSpec := by
  rintro ⟨hp, ticks, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [addTicksC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro m' hm'
  refine hPost () (addTicksHdr h ticks) (addTicksExt h.switched h.probing h.stable ext ticks)
    vs m' ⟨addTicksHdr_cfg h ticks, rfl, rfl⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! addTicksC for addTicksSpec

/-- Canonical `M6ArrContract` for `kissat_sync_tier_limits(h)` (`0` arrays + `M6`). -/
@[expose] public def syncTierLimitsC : M6ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := []
  pre  := fun (hp, ()) _ _ ext _ => M6Geom hp ext
  post := fun _ _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = syncTierHdr h.switched h ext ∧
    ext' = m6Ensure h.switched ext

public theorem syncTierLimitsC_le : syncTierLimitsC.toSpec.Le syncTierLimitsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [syncTierLimitsC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro m' hm'
  have hcfg : h.CfgEq (syncTierHdr h.switched h ext) := rfl
  refine hPost () (syncTierHdr h.switched h ext) (m6Ensure h.switched ext) vs m'
    ⟨hcfg, rfl, rfl⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! syncTierLimitsC for syncTierLimitsSpec

/-- Canonical `M6ArrContract` for `kissat_compute_tier_limits_mode(h, st)` (`0` arrays + `M6`). -/
@[expose] public def computeTierLimitsModeC : M6ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, _, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    M6Geom hp ext' ∧
    M6ExtInitOk ext' ∧
    (M6ExtInitOk ext → M6ExtW2bPres ext ext') ∧
    ∃ t1' t2', h' = (h.set_tier1 t1').set_tier2 t2'

public theorem computeTierLimitsModeC_le :
    computeTierLimitsModeC.toSpec.Le computeTierLimitsModeSpec := by
  rintro ⟨hp, st, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [computeTierLimitsModeC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro t1' t2' ext' m' hm6' hinit' hpres hm'
  let h' := (h.set_tier1 t1').set_tier2 t2'
  have hcfg : h.CfgEq h' := rfl
  refine hPost () h' ext' vs m' ⟨hcfg, hm6', hinit', hpres, t1', t2', rfl⟩ ?_
  exact sep_cast hm' (by simp only [h', sep_emp])

m6_arr_contract_bundle0! computeTierLimitsModeC for computeTierLimitsModeSpec

/-- Canonical `M6ArrContract` for `kissat_compute_and_set_tier_limits(h)` (`0` arrays + `M6`). -/
@[expose] public def computeAndSetTierLimitsC : M6ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := []
  pre  := fun (hp, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    M6Geom hp ext' ∧
    M6ExtInitOk ext' ∧
    (M6ExtInitOk ext → M6ExtW2bPres ext ext') ∧
    ∃ t1' t2', h' = (h.set_tier1 t1').set_tier2 t2'

public theorem computeAndSetTierLimitsC_le :
    computeAndSetTierLimitsC.toSpec.Le computeAndSetTierLimitsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [computeAndSetTierLimitsC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro t1' t2' ext' m' hm6' hinit' hpres hm'
  let h' := (h.set_tier1 t1').set_tier2 t2'
  have hcfg : h.CfgEq h' := rfl
  refine hPost () h' ext' vs m' ⟨hcfg, hm6', hinit', hpres, t1', t2', rfl⟩ ?_
  exact sep_cast hm' (by simp only [h', sep_emp])

m6_arr_contract_bundle0! computeAndSetTierLimitsC for computeAndSetTierLimitsSpec

/-- Canonical `M6ArrContract` for `kissat_update_tier_limits(h)` (`0` arrays + `M6`). -/
@[expose] public def updateTierLimitsC : M6ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := []
  pre  := fun (hp, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    M6Geom hp ext' ∧
    M6ExtInitOk ext' ∧
    (M6ExtInitOk ext → M6ExtW2bPres ext ext') ∧
    ∃ t1' t2', h' = (h.set_tier1 t1').set_tier2 t2'

public theorem updateTierLimitsC_le :
    updateTierLimitsC.toSpec.Le updateTierLimitsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [updateTierLimitsC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro t1' t2' ext' m' hm6' hinit' hpres hm'
  let h' := (h.set_tier1 t1').set_tier2 t2'
  have hcfg : h.CfgEq h' := rfl
  refine hPost () h' ext' vs m' ⟨hcfg, hm6', hinit', hpres, t1', t2', rfl⟩ ?_
  exact sep_cast hm' (by simp only [h', sep_emp])

m6_arr_contract_bundle0! updateTierLimitsC for updateTierLimitsSpec

/-- Canonical `M6ArrContract` for `kissat_record_glue_used(h, glue)` (`0` arrays + `M6`). -/
@[expose] public def recordGlueUsedC : M6ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, _, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    M6Geom hp ext' ∧
    M6ExtInitOk ext' ∧
    (M6ExtInitOk ext → M6ExtW2bPres ext ext')

public theorem recordGlueUsedC_le : recordGlueUsedC.toSpec.Le recordGlueUsedSpec := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [recordGlueUsedC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro ext' m' hm6' hinit' hpres hm'
  refine hPost () h ext' vs m' ⟨rfl, rfl, hm6', hinit', hpres⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! recordGlueUsedC for recordGlueUsedSpec

/-- Canonical `M6ArrContract` for `kissat_get_tier1_limit(h, vivify_mode)` (`0` arrays + `M6`).
-/
@[expose] public def getTier1LimitC : M6ArrContract [i64, .bool] [i64] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  post := fun (_, vivify_mode, ()) _ h ext _ (r, ()) h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    ext' = m6Ensure h.switched ext ∧
    r = getTier1Val h.switched h.stable ext vivify_mode

public theorem getTier1LimitC_le : getTier1LimitC.toSpec.Le getTier1LimitSpec := by
  rintro ⟨hp, vivify_mode, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [getTier1LimitC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro m' hm'
  refine hPost (getTier1Val h.switched h.stable ext vivify_mode, ()) h (m6Ensure h.switched ext)
    vs m' ⟨rfl, rfl, rfl, rfl⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! getTier1LimitC for getTier1LimitSpec

/-- Canonical `M6ArrContract` for `kissat_get_tier2_limit(h, vivify_mode)` (`0` arrays + `M6`).
-/
@[expose] public def getTier2LimitC : M6ArrContract [i64, .bool] [i64] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  post := fun (_, vivify_mode, ()) _ h ext _ (r, ()) h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    ext' = m6Ensure h.switched ext ∧
    r = getTier2Val h.switched ext vivify_mode

public theorem getTier2LimitC_le : getTier2LimitC.toSpec.Le getTier2LimitSpec := by
  rintro ⟨hp, vivify_mode, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [getTier2LimitC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro m' hm'
  refine hPost (getTier2Val h.switched ext vivify_mode, ()) h (m6Ensure h.switched ext)
    vs m' ⟨rfl, rfl, rfl, rfl⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! getTier2LimitC for getTier2LimitSpec

/-! ## 2. Delay & Decision-Rate `M6` Contracts -/

/-- Canonical `M6ArrContract` for `kissat_delaying(h, id)` (`0` arrays + `M6`). -/
@[expose] public def delayingC : M6ArrContract [i64, i64] [.bool] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, _, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    M6Geom hp ext' ∧
    (M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext')

public theorem delayingC_le : delayingC.toSpec.Le delayingSpec := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [delayingC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro r ext' m' hm6' hpres hm'
  refine hPost (r, ()) h ext' vs m' ⟨rfl, rfl, hm6', hpres⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! delayingC for delayingSpec

/-- Canonical `M6ArrContract` for `kissat_bump_delay(h, id)` (`0` arrays + `M6`). -/
@[expose] public def bumpDelayC : M6ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, _, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    M6Geom hp ext' ∧
    (M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext')

public theorem bumpDelayC_le : bumpDelayC.toSpec.Le bumpDelaySpec := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [bumpDelayC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro ext' m' hm6' hpres hm'
  refine hPost () h ext' vs m' ⟨rfl, rfl, hm6', hpres⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! bumpDelayC for bumpDelaySpec

/-- Canonical `M6ArrContract` for `kissat_reduce_delay(h, id)` (`0` arrays + `M6`). -/
@[expose] public def reduceDelayC : M6ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, _, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    M6Geom hp ext' ∧
    (M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext')

public theorem reduceDelayC_le : reduceDelayC.toSpec.Le reduceDelaySpec := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [reduceDelayC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro ext' m' hm6' hpres hm'
  refine hPost () h ext' vs m' ⟨rfl, rfl, hm6', hpres⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! reduceDelayC for reduceDelaySpec

/-- Canonical `M6ArrContract` for `kissat_decision_rate_init(h)` (`0` arrays + `M6`). -/
@[expose] public def decisionRateInitC : M6ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := []
  pre  := fun (hp, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    M6Geom hp ext' ∧
    M6ExtInitOk ext' ∧
    (M6ExtInitOk ext → M6ExtW2aPres ext ext')

public theorem decisionRateInitC_le :
    decisionRateInitC.toSpec.Le decisionRateInitSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [decisionRateInitC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro ext' m' hm6' hinit' hpres hm'
  refine hPost () h ext' vs m' ⟨rfl, rfl, hm6', hinit', hpres⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! decisionRateInitC for decisionRateInitSpec

/-- Canonical `M6ArrContract` for `kissat_decision_rate_update(h)` (`0` arrays + `M6`). -/
@[expose] public def decisionRateUpdateC : M6ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := []
  pre  := fun (hp, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    M6Geom hp ext' ∧
    M6ExtInitOk ext' ∧
    (M6ExtInitOk ext → M6ExtW2aPres ext ext')

public theorem decisionRateUpdateC_le :
    decisionRateUpdateC.toSpec.Le decisionRateUpdateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [decisionRateUpdateC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro ext' m' hm6' hinit' hpres hm'
  refine hPost () h ext' vs m' ⟨rfl, rfl, hm6', hinit', hpres⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! decisionRateUpdateC for decisionRateUpdateSpec

/-- Canonical `M6ArrContract` for `kissat_decision_rate_allow(h)` (`0` arrays + `M6`). -/
@[expose] public def decisionRateAllowC : M6ArrContract [i64] [.bool] Unit where
  hp   := fun (hp, ()) => hp
  arrs := []
  pre  := fun (hp, ()) _ _ ext _ => M6Geom hp ext
  post := fun (hp, ()) _ h ext _ _ h' ext' _ =>
    h.CfgEq h' ∧
    h' = h ∧
    M6Geom hp ext' ∧
    M6ExtInitOk ext' ∧
    (M6ExtInitOk ext → ext' = ext)

public theorem decisionRateAllowC_le :
    decisionRateAllowC.toSpec.Le decisionRateAllowSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, _, hPost⟩
  dsimp [decisionRateAllowC] at hm hPost
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro r ext' m' hm6' hinit' hpres hm'
  refine hPost (r, ()) h ext' vs m' ⟨rfl, rfl, hm6', hinit', hpres⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

m6_arr_contract_bundle0! decisionRateAllowC for decisionRateAllowSpec

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
