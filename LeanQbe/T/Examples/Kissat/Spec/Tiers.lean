/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Tiers` (`Spec.Tiers`)

Coalesced specification module defining `Tiers` contracts and `specs` matching `Src.Tiers.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config

/-- Minimal-footprint specification of `kissat_tiers_init(h)`:
owns `M6HdrExt` (`array64 (hp - 2304#64) ext`) and `h->switched` (`cell64 (hp + 560#64) sw`),
leaves `sw` untouched, and initializes `ext` to `m6InitExt sw`. -/
@[expose] def tiersInitSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (wmMem false hp sw ext ⋆ R) m ∧
      ∀ m', (wmMem false hp sw (m6InitExt sw) ⋆ R) m' → Q () m'

/-- Small-footprint specification of `kissat_add_ticks(h, ticks)`:
owns only `FullHdr` and `M6HdrExt`, updating them to `addTicksHdr h ticks` and
`addTicksExt h.switched h.probing h.stable ext ticks`. -/
@[expose] def addTicksSpec : Spec [i64, i64] [] :=
  fun (hp, ticks, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m',
        (Eq ((addTicksHdr h ticks).At hp) ⋆
          array64 (hp - 2304#64) (addTicksExt h.switched h.probing h.stable ext ticks) ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_record_glue_used(h, glue)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim and updating only `ext` (≥ word 14). -/
@[expose] def recordGlueUsedSpec : Spec [i64, i64] [] :=
  fun (hp, _glue, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → M6ExtW2bPres ext ext') →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_delaying(h, id)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim and updating only delay count
words `16..19` (when `id < 4`) after `ensure_init`. -/
@[expose] def delayingSpec : Spec [i64, i64] [.bool] :=
  fun (hp, _id, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (r : Bool) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → (M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext') →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint specification of `kissat_bump_delay(h, id)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim and updating only delay words
`16..23` (when `id < 4`) after `ensure_init`. -/
@[expose] def bumpDelaySpec : Spec [i64, i64] [] :=
  fun (hp, _id, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → (M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext') →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_reduce_delay(h, id)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim and updating only delay words
`16..23` (when `id < 4`) after `ensure_init`. -/
@[expose] def reduceDelaySpec : Spec [i64, i64] [] :=
  fun (hp, _id, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → (M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext') →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Minimal-footprint contract for `kissat_get_watermark(h, kind)` (`kind < 8`) using `wmMem`. -/
@[expose] def wmGetSpec : Spec [i64, i64] [i64] :=
  fun (h, kind, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      kind.toNat < 8 ∧ M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext) →
        (¬ M6ExtInitOk ext → ∀ j, 26 ≤ j → j < 32 → ext'[j]? = some 0#64) →
        r = ext'[m6WWmBase + kind.toNat]?.getD 0#64 →
        (wmMem init h sw ext' ⋆ R) m' →
        Q (r, ()) m'

/-- Total small-footprint contract for `kissat_get_watermark(h, kind)` covering all `kind`. -/
@[expose] def getWatermarkSpec : Spec [i64, i64] [i64] :=
  fun (h, kind, ()) m Q X =>
    if kind.toNat < 8 then wmGetSpec (h, kind, ()) m Q X else Q (0#64, ()) m

/-- Minimal-footprint contract for `kissat_set_watermark(h, kind, val)` (`kind < 8`). -/
@[expose] def wmSetSpec : Spec [i64, i64, i64] [] :=
  fun (h, kind, val, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      kind.toNat < 8 ∧ M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext.set (m6WWmBase + kind.toNat) val) →
        (¬ M6ExtInitOk ext →
          ext'[m6WWmBase + kind.toNat]? = some val ∧
          ∀ j, 26 ≤ j → j < 32 → j ≠ m6WWmBase + kind.toNat → ext'[j]? = some 0#64) →
        (wmMem init h sw ext' ⋆ R) m' →
        Q () m'

/-- Total small-footprint contract for `kissat_set_watermark(h, kind, val)` covering all `kind`. -/
@[expose] def setWatermarkSpec : Spec [i64, i64, i64] [] :=
  fun (h, kind, val, ()) m Q X =>
    if kind.toNat < 8 then wmSetSpec (h, kind, val, ()) m Q X else Q () m

/-- Minimal-footprint specification of `kissat_tiers_ensure_init(h)`:
parameterized over `init` (`init = true` needs only `array64 (hp - 2304#64) ext`; `init = false`
also includes `cell64 (hp + 560#64) sw` for cold initialization) and updates `ext` to
`m6Ensure sw ext`. -/
@[expose] def tiersEnsureInitSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (init : Bool) (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init hp sw ext ⋆ R) m ∧
      ∀ m', (wmMem init hp sw (m6Ensure sw ext) ⋆ R) m' → Q () m'

/-- Small-footprint specification of `kissat_sync_tier_limits(h)`:
owns only `FullHdr` and `M6HdrExt`, ensuring initialization and syncing `tier1`/`tier2`. -/
@[expose] def syncTierLimitsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m',
        (Eq ((syncTierHdr h.switched h ext).At hp) ⋆
          array64 (hp - 2304#64) (m6Ensure h.switched ext) ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_compute_tier_limits_mode(h, st)`:
owns only `FullHdr` and `M6HdrExt`, updating only `h.tier1`, `h.tier2`, and `ext` (ensuring
`M6ExtInitOk ext'` and `M6ExtW2bPres` on `1..7` if already initialized). -/
@[expose] def computeTierLimitsModeSpec : Spec [i64, i64] [] :=
  fun (hp, _st, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (t1' t2' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → M6ExtW2bPres ext ext') →
        (Eq (((h.set_tier1 t1').set_tier2 t2').At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_compute_and_set_tier_limits(h)`:
owns only `FullHdr` and `M6HdrExt`, updating only `h.tier1`, `h.tier2`, and `ext`. -/
@[expose] def computeAndSetTierLimitsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (t1' t2' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → M6ExtW2bPres ext ext') →
        (Eq (((h.set_tier1 t1').set_tier2 t2').At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_update_tier_limits(h)`:
owns only `FullHdr` and `M6HdrExt`, updating at most `h.tier1`, `h.tier2`, and `ext` (≥ word 8). -/
@[expose] def updateTierLimitsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (t1' t2' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → M6ExtW2bPres ext ext') →
        (Eq (((h.set_tier1 t1').set_tier2 t2').At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_get_tier1_limit(h, vivify_mode)`:
owns only `FullHdr` and `M6HdrExt`, ensuring initialization and returning `getTier1Val`. -/
@[expose] def getTier1LimitSpec : Spec [i64, .bool] [i64] :=
  fun (hp, vivify_mode, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) (m6Ensure h.switched ext) ⋆ R) m' →
        Q (getTier1Val h.switched h.stable ext vivify_mode, ()) m'

/-- Small-footprint specification of `kissat_get_tier2_limit(h, vivify_mode)`:
owns only `FullHdr` and `M6HdrExt`, ensuring initialization and returning `getTier2Val`. -/
@[expose] def getTier2LimitSpec : Spec [i64, .bool] [i64] :=
  fun (hp, vivify_mode, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) (m6Ensure h.switched ext) ⋆ R) m' →
        Q (getTier2Val h.switched ext vivify_mode, ()) m'

/-- Small-footprint specification of `kissat_decision_rate_init(h)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim, ensuring `M6ExtInitOk ext'`,
and preserving `m6Magic` + words `8..287` (`M6ExtW2aPres`) once initialized. -/
@[expose] def decisionRateInitSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → M6ExtW2aPres ext ext') →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_decision_rate_update(h)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim, ensuring `M6ExtInitOk ext'`,
and preserving `m6Magic` + words `8..287` (`M6ExtW2aPres`) once initialized. -/
@[expose] def decisionRateUpdateSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → M6ExtW2aPres ext ext') →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_decision_rate_allow(h)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim, ensuring `M6ExtInitOk ext'`,
and leaving `ext' = ext` untouched when already initialized. -/
@[expose] def decisionRateAllowSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (r : Bool) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → ext' = ext) →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q (r, ()) m'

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

end LeanQbe.T.Examples.Kissat.Spec.Tiers
