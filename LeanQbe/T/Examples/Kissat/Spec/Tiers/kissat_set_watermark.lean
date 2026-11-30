/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_set_watermark` (`Spec.Tiers.kissat_set_watermark`)

Houses both the `Config`/`Reduce`-facing `wmSetSpec` (`kind < 8`) relocated from
`Spec.Config.Base` and the total `setWatermarkSpec` covering all `kind : BitVec 64`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Config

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

theorem wmSetSpec_xfree : Spec.XFree wmSetSpec := by xfree

/-- Total small-footprint contract for `kissat_set_watermark(h, kind, val)` covering all `kind`. -/
@[expose] def setWatermarkSpec : Spec [i64, i64, i64] [] :=
  fun (h, kind, val, ()) m Q X =>
    if kind.toNat < 8 then wmSetSpec (h, kind, val, ()) m Q X else Q () m

theorem setWatermarkSpec_xfree : Spec.XFree setWatermarkSpec := by
  intro xs m Q X X' h
  rcases xs with ⟨h0, kind, val, ⟨⟩⟩
  dsimp only [setWatermarkSpec] at h ⊢
  split at h
  · split
    · exact wmSetSpec_xfree _ m Q X X' h
    · contradiction
  · split
    · contradiction
    · exact h

end LeanQbe.T.Examples.Kissat.Spec.Tiers
