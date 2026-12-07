/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_tick_reluctant
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_scale_delta_probe
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_update_smooth
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_scale_delta
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_elim_delta_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_lcg_next
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mode_state_init
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_swap_averages
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Limits` (`Proofs.Limits.Contracts`)

Provides `ArrContract` / `M6ArrContract` representations, canonical `toSpec.Le` bridges, and
widened `onFootprint` theorems for all `12` `FullHdr`-taking limits contracts (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Limits

/-! ## 1. Canonical Array Footprint Lists & `ArrSet` Bridges -/

/-- Exact `1`-array footprint of `glue_used` slot / EMA helpers. -/
@[expose] public def guArrs : List ArrayFieldTag := [.glue_used]

/-- Exact `2`-array footprint of `kissat_mark_added_literal`. -/
@[expose] public def markAddedArrs : List ArrayFieldTag := [.flags, .glue_used]

public theorem guArrs_nodup : guArrs.Nodup := by decide
public theorem markAddedArrs_nodup : markAddedArrs.Nodup := by decide

private theorem guArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h guArrs vs = array (t := i32) h.glue_used vs.glue_used := by
  simp only [guArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp]

private theorem markAddedArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h markAddedArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used) := by
  simp only [markAddedArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp]

private theorem decClauseCountHdr_cfg (h : FullHdr) (hdr : BitVec 32) :
    h.CfgEq (decClauseCountHdr h hdr) := by
  unfold decClauseCountHdr
  split
  · rfl
  · split <;> split <;> rfl

private theorem tickReluctantHdr_cfg (h : FullHdr) :
    h.CfgEq (tickReluctantHdr h) := by
  unfold tickReluctantHdr
  split
  · rfl
  · dsimp only
    by_cases hw : 0#64 < if 0#64 < h.rel_wait then h.rel_wait - 1#64 else h.rel_wait
    · simp only [hw, ↓reduceIte]; rfl
    · simp only [hw, ↓reduceIte]; rfl

/-! ## 2. Zero-Array Header-Only & `M6` Limits Contracts -/

/-- Canonical `ArrContract` for `kissat_dec_clause_count(h, hdr)` (`0` arrays). -/
@[expose] public def decClauseCountC : ArrContract [i64, i32] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun _ _ _ _ => True
  post := fun (_, hdr, ()) _ h _ _ h' _ => h.CfgEq h' ∧ h' = decClauseCountHdr h hdr

public theorem decClauseCountC_le : decClauseCountC.toSpec.Le decClauseCountSpec := by
  rintro ⟨hp, hdr, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, _, hm, _, hPost⟩
  dsimp [decClauseCountC] at hm hPost
  refine ⟨h, R, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro m' hm'
  refine hPost () (decClauseCountHdr h hdr) vs m' ⟨decClauseCountHdr_cfg h hdr, rfl⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

public theorem decClauseCountC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (decClauseCountC.onFootprint big F W).Le decClauseCountSpec := by
  arr_widen decClauseCountC using decClauseCountC_le

/-- Canonical `ArrContract` for `kissat_tick_reluctant(h)` (`0` arrays). -/
@[expose] public def tickReluctantC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := []
  pre  := fun _ _ _ _ => True
  post := fun _ _ h _ _ h' _ => h.CfgEq h' ∧ h' = tickReluctantHdr h

public theorem tickReluctantC_le : tickReluctantC.toSpec.Le tickReluctantSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, _, hm, _, hPost⟩
  dsimp [tickReluctantC] at hm hPost
  refine ⟨h, R, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro m' hm'
  refine hPost () (tickReluctantHdr h) vs m' ⟨tickReluctantHdr_cfg h, rfl⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

public theorem tickReluctantC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (tickReluctantC.onFootprint big F W).Le tickReluctantSpec := by
  arr_widen tickReluctantC using tickReluctantC_le

/-- Canonical `ArrContract` for `kissat_update_smooth(h, glue)` (`0` arrays). -/
@[expose] public def updateSmoothC : ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun _ _ _ _ => True
  noop := fun _ _ h _ _ => h.stable ≠ 0#64
  post := fun _ _ h _ _ h' _ =>
    h.CfgEq h' ∧
    h.stable = 0#64 ∧
    ∃ fb fe sb se : BitVec 64,
      h' = (((h.set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased
        sb).set_ema_slow_exp se

public theorem updateSmoothC_le : updateSmoothC.toSpec.Le updateSmoothSpec := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, _, hm, hNoop, hPost⟩
  dsimp [updateSmoothC] at hm hNoop hPost
  refine ⟨h, R, sep_cast hm (by simp only [sep_emp]), ?_⟩
  by_cases hst : h.stable = 0#64
  · simp only [hst, ne_eq, not_true_eq_false, ↓reduceIte]
    intro fb fe sb se m' hm'
    refine hPost ()
      ((((h.set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased
        sb).set_ema_slow_exp se)
      vs m' ⟨rfl, hst, fb, fe, sb, se, rfl⟩ ?_
    exact sep_cast hm' (by simp only [sep_emp])
  · simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte]
    exact hNoop () hst

public theorem updateSmoothC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (updateSmoothC.onFootprint big F W).Le updateSmoothSpec := by
  arr_widen updateSmoothC using updateSmoothC_le

/-- Canonical `ArrContract` for `kissat_scale_delta(h, delta)` (`0` arrays, read-only). -/
@[expose] public def scaleDeltaC : ArrContract [i64, i64] [i64] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun _ _ _ _ => True
  noop := fun _ _ _ _ _ => True
  post := fun _ _ h _ _ h' _ => h.CfgEq h' ∧ False

public theorem scaleDeltaC_le : scaleDeltaC.toSpec.Le scaleDeltaSpec := by
  rintro ⟨hp, delta, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, _, hm, hNoop, _⟩
  dsimp [scaleDeltaC] at hm hNoop
  refine ⟨h, R, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro r
  exact hNoop (r, ()) trivial

public theorem scaleDeltaC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (scaleDeltaC.onFootprint big F W).Le scaleDeltaSpec := by
  arr_widen scaleDeltaC using scaleDeltaC_le

/-- Canonical `ArrContract` for `kissat_scale_delta_probe(h, delta)` (`0` arrays, read-only). -/
@[expose] public def scaleDeltaProbeC : ArrContract [i64, i64] [i64] Unit := scaleDeltaC

public theorem scaleDeltaProbeC_le : scaleDeltaProbeC.toSpec.Le scaleDeltaProbeSpec :=
  scaleDeltaC_le

public theorem scaleDeltaProbeC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (scaleDeltaProbeC.onFootprint big F W).Le scaleDeltaProbeSpec :=
  scaleDeltaC_widen hnd hF

/-- Canonical `ArrContract` for `kissat_lcg_next(h)` (`0` arrays). -/
@[expose] public def lcgNextC : ArrContract [i64] [i64] Unit where
  hp   := fun (hp, ()) => hp
  arrs := []
  pre  := fun _ _ _ _ => True
  post := fun _ _ h _ (r, ()) h' _ =>
    let rng' := lcgNextVal h.rng_state
    h.CfgEq h' ∧ h' = h.set_rng_state rng' ∧ r = rng' >>> 32

public theorem lcgNextC_le : lcgNextC.toSpec.Le lcgNextSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, _, hm, _, hPost⟩
  dsimp [lcgNextC] at hm hPost
  refine ⟨h, R, sep_cast hm (by simp only [sep_emp]), ?_⟩
  intro m'
  dsimp only
  intro hm'
  have hcfg : ∀ x : BitVec 64, h.CfgEq (h.set_rng_state x) := fun _ => rfl
  refine hPost (lcgNextVal h.rng_state >>> 32, ()) (h.set_rng_state (lcgNextVal h.rng_state))
    vs m' ⟨hcfg _, rfl, rfl⟩ ?_
  exact sep_cast hm' (by simp only [sep_emp])

public theorem lcgNextC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (lcgNextC.onFootprint big F W).Le lcgNextSpec := by
  arr_widen lcgNextC using lcgNextC_le

/-- Canonical `M6ArrContract` for `kissat_elim_delta_ticks(h, initial)` (`0` arrays + `M6`). -/
@[expose] public def elimDeltaTicksC : M6ArrContract [i64, .bool] [i64] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := []
  pre  := fun (hp, _, ()) _ _ ext _ => M6Geom hp ext
  noop := fun (_, initial, ()) _ h ext _ (r, ()) =>
    r = elimDeltaTicksVal h ext initial
  post := fun _ _ h _ _ _ h' _ _ => h.CfgEq h' ∧ False

public theorem elimDeltaTicksC_le : elimDeltaTicksC.toSpec.Le elimDeltaTicksSpec := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hm6, hm, hNoop, _⟩
  dsimp [elimDeltaTicksC] at hm hNoop
  refine ⟨h, ext, R, hm6, sep_cast hm (by simp only [sep_emp]), ?_⟩
  exact hNoop (elimDeltaTicksVal h ext initial, ()) rfl

public theorem elimDeltaTicksC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → List (BitVec 64) → ArrVals → Prop}
    (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (elimDeltaTicksC.onFootprint big F W).Le elimDeltaTicksSpec := by
  m6_arr_widen elimDeltaTicksC using elimDeltaTicksC_le

/-! ## 3. `glue_used` & `flags` Limits Contracts -/

/-- Canonical `ArrContract` for `kissat_ext_get64(h, idx)` (`1` array, read-only). -/
@[expose] public def extGet64C : ArrContract [i64, i64] [i64] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := guArrs
  pre  := fun _ _ _ vs => vs.glue_used.length = 64
  noop := fun (_, idx, ()) _ _ vs (r, ()) =>
    r = if idx.toNat < 63 then extGet64Val vs.glue_used idx.toNat else 0#64
  post := fun _ _ h _ _ h' _ => h.CfgEq h' ∧ False

public theorem extGet64C_le : extGet64C.toSpec.Le extGet64Spec := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hgu, hm, hNoop, _⟩
  dsimp [extGet64C] at hm hNoop
  rw [guArrSet_eq] at hm
  exact ⟨h, vs.glue_used, R, hgu, sep_cast hm (by ac_rfl), hNoop _ rfl⟩

public theorem extGet64C_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : guArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (extGet64C.onFootprint big F W).Le extGet64Spec := by
  arr_widen extGet64C using extGet64C_le

/-- Canonical `ArrContract` for `kissat_ext_set64(h, idx, val)` (`1` array). -/
@[expose] public def extSet64C : ArrContract [i64, i64, i64] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := guArrs
  pre  := fun _ _ _ vs => vs.glue_used.length = 64
  post := fun (_, idx, val, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    h' = h ∧
    vs'.glue_used = (if idx.toNat < 63 then extSet64List vs.glue_used idx.toNat val else
      vs.glue_used)

public theorem extSet64C_le : extSet64C.toSpec.Le extSet64Spec := by
  rintro ⟨hp, idx, val, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hgu, hm, _, hPost⟩
  dsimp [extSet64C] at hm hPost
  rw [guArrSet_eq] at hm
  refine ⟨h, vs.glue_used, R, hgu, sep_cast hm (by ac_rfl), ?_⟩
  intro m' gu' hm'
  refine hPost () h (vs.set .glue_used gu') m' ⟨rfl, rfl, rfl⟩ ?_
  rw [guArrSet_eq]
  exact sep_cast hm' (by ac_rfl)

public theorem extSet64C_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : guArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (extSet64C.onFootprint big F W).Le extSet64Spec := by
  arr_widen extSet64C using extSet64C_le

/-- Canonical `ArrContract` for `kissat_mode_state_init(h)` (`1` array). -/
@[expose] public def modeStateInitC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := guArrs
  pre  := fun _ _ _ vs => vs.glue_used.length = 64
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧ h' = h ∧ GuPrefixPres vs.glue_used vs'.glue_used ∧ ModeStateInitOk vs'.glue_used

public theorem modeStateInitC_le : modeStateInitC.toSpec.Le modeStateInitSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hgu, hm, _, hPost⟩
  dsimp [modeStateInitC] at hm hPost
  rw [guArrSet_eq] at hm
  refine ⟨h, vs.glue_used, R, hgu, sep_cast hm (by ac_rfl), ?_⟩
  intro gu' m' hpre hok hm'
  refine hPost () h (vs.set .glue_used gu') m' ⟨rfl, rfl, hpre, hok⟩ ?_
  rw [guArrSet_eq]
  exact sep_cast hm' (by ac_rfl)

public theorem modeStateInitC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : guArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (modeStateInitC.onFootprint big F W).Le modeStateInitSpec := by
  arr_widen modeStateInitC using modeStateInitC_le

/-- Canonical `ArrContract` for `kissat_swap_averages(h, old_m, new_m)` (`1` array). -/
@[expose] public def swapAveragesC : ArrContract [i64, i64, i64] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := guArrs
  pre  := fun _ _ _ vs => vs.glue_used.length = 64
  post := fun (_, _, new_m, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ fb fe sb se : BitVec 64,
      let st' := if new_m ≠ 0#64 then 1#64 else 0#64
      h' = ((((h.set_stable st').set_ema_fast_biased fb).set_ema_fast_exp
        fe).set_ema_slow_biased sb).set_ema_slow_exp se) ∧
    GuPrefixPres vs.glue_used vs'.glue_used ∧
    ModeStateInitOk vs'.glue_used

public theorem swapAveragesC_le : swapAveragesC.toSpec.Le swapAveragesSpec := by
  rintro ⟨hp, old_m, new_m, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hgu, hm, _, hPost⟩
  dsimp [swapAveragesC] at hm hPost
  rw [guArrSet_eq] at hm
  refine ⟨h, vs.glue_used, R, hgu, sep_cast hm (by ac_rfl), ?_⟩
  intro fb fe sb se gu' m' st' h' hpre hok hm'
  refine hPost () h' (vs.set .glue_used gu') m'
    ⟨rfl, ⟨fb, fe, sb, se, rfl⟩, hpre, hok⟩ ?_
  rw [guArrSet_eq]
  exact sep_cast hm' (by ac_rfl)

public theorem swapAveragesC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : guArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (swapAveragesC.onFootprint big F W).Le swapAveragesSpec := by
  arr_widen swapAveragesC using swapAveragesC_le

/-- Canonical `ArrContract` for `kissat_mark_added_literal(h, lit)` (`2` arrays). -/
@[expose] public def markAddedLiteralC : ArrContract [i64, i32] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := markAddedArrs
  pre  := fun _ _ h vs =>
    h.cur_vars.toNat < 2 ^ 32 ∧
    h.cur_vars.toNat ≤ vs.flags.length ∧
    vs.glue_used.length = 64
  noop := fun (_, lit, ()) _ h _ _ => h.cur_vars.toNat ≤ lit.toNat / 2
  post := fun (_, lit, ()) _ h vs _ h' vs' =>
    let v := lit.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    h.CfgEq h' ∧
    ¬ (h.cur_vars.toNat ≤ lit.toNat / 2) ∧
    h' = h ∧
    vs'.flags = vs.flags.set v (fv ||| 8#32 ||| fbit) ∧
    vs'.glue_used = (if (fv &&& fbit) = 0#32 then
      extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64) else vs.glue_used)

public theorem markAddedLiteralC_le : markAddedLiteralC.toSpec.Le markAddedLiteralSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hcv, hfl, hgu⟩, hm, hNoop, hPost⟩
  dsimp [markAddedLiteralC] at hm hNoop hPost
  rw [markAddedArrSet_eq] at hm
  refine ⟨h, vs.flags, vs.glue_used, R, hcv, hfl, hgu, sep_cast hm (by ac_rfl), ?_⟩
  by_cases hle : h.cur_vars.toNat ≤ lit.toNat / 2
  · simp only [hle, ↓reduceIte]
    exact hNoop () hle
  · simp only [hle, ↓reduceIte]
    intro m' hm'
    let v := lit.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32 then
      extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64) else vs.glue_used
    refine hPost () h ((vs.set .flags fl').set .glue_used gu') m'
      ⟨rfl, hle, rfl, rfl, rfl⟩ ?_
    rw [markAddedArrSet_eq]
    exact sep_cast hm' (by simp only [v, fv, fbit, fl', gu']; ac_rfl)

public theorem markAddedLiteralC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : markAddedArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (markAddedLiteralC.onFootprint big F W).Le markAddedLiteralSpec := by
  arr_widen markAddedLiteralC using markAddedLiteralC_le

end LeanQbe.T.Examples.Kissat.Proofs.Limits
