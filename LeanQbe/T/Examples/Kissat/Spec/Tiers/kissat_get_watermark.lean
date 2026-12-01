/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_get_watermark` (`Spec.Tiers.kissat_get_watermark`)

Houses both the `Config`-facing `wmGetSpec` (`kind < 8`) relocated from `Spec.Config.Base`
and the total `getWatermarkSpec` covering all `kind : BitVec 64`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Config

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

theorem wmGetSpec_xfree : Spec.XFree wmGetSpec := by xfree

/-- Total small-footprint contract for `kissat_get_watermark(h, kind)` covering all `kind`. -/
@[expose] def getWatermarkSpec : Spec [i64, i64] [i64] :=
  fun (h, kind, ()) m Q X =>
    if kind.toNat < 8 then wmGetSpec (h, kind, ()) m Q X else Q (0#64, ()) m

theorem getWatermarkSpec_xfree : Spec.XFree getWatermarkSpec := by
  intro xs m Q X X' h
  rcases xs with ⟨h0, kind, ⟨⟩⟩
  dsimp only [getWatermarkSpec] at h ⊢
  split at h
  · split
    · exact wmGetSpec_xfree _ m Q X X' h
    · contradiction
  · split
    · contradiction
    · exact h

end LeanQbe.T.Examples.Kissat.Spec.Tiers
