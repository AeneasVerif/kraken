/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy-to-FrameCalc Refinement Adapters for `Float64` (`Proof.Float64.Shim`)

Refines `Proof.Float64.Spec.m6Wm4GetSpec` and `Proof.Spec.m6HdrW2aSpec [i64] []`
to `Spec.Float64.getWatermark4Spec` and `Spec.Float64.setWatermark4Spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Float64.Shim

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

public section

theorem getWatermark4_legacy_le : m6Wm4GetSpec.Le getWatermark4Spec := by
  rintro ⟨hp, ⟨⟩⟩ m Q _ ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  unfold FullM6HdrMem m6ExtMem at hm
  rw [m6ExtAddr_eq_bv] at hm
  refine ⟨ext, FullMem c s ⋆ R, m6Geom_of_legacy hcfg hext, by framecalc, fun r _ hm' => ?_⟩
  apply hQ r
  unfold FullM6HdrMem m6ExtMem
  rw [m6ExtAddr_eq_bv]
  framecalc using hm'

theorem setWatermark4_legacy_le : (m6HdrW2aSpec [i64] []).Le setWatermark4Spec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q _ hW
  obtain ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩ := m6HdrW2aSpec_elim hW
  unfold FullM6HdrMem m6ExtMem at hm
  rw [m6ExtAddr_eq_bv] at hm
  refine ⟨ext, FullMem c s ⋆ R, m6Geom_of_legacy hcfg hext, by framecalc, ?_⟩
  intro ext' m' hext' hm'
  have hm'_legacy : (FullM6HdrMem c ext' s ⋆ R) m' := by
    unfold FullM6HdrMem m6ExtMem
    rw [m6ExtAddr_eq_bv]
    framecalc using hm'
  by_cases hmag : ext[0]? = some m6Magic
  · have heq : ext' = ext.set wm4Word v := by simpa [wm4Write, hmag] using hext'
    have hext'_ok : M6HdrExtOk ext' :=
      M6HdrExtOk.of_len (by rw [heq]; simp [hext.len])
    refine hQ () ext' s m' rfl hlen (M6HdrScratchPres.refl s) hext'_ok ?_ hm'_legacy
    intro hi
    rw [heq]
    exact ⟨hi.set_pos v (by decide), M6ExtW2bPres.set_ge8 v (by decide)⟩
  · have heq : ext' = ext := by simpa [wm4Write, hmag] using hext'
    rw [heq] at hm'_legacy
    exact hQ () ext s m' rfl hlen (M6HdrScratchPres.refl s) hext
      (fun hi => ⟨hi, M6ExtW2bPres.refl ext⟩) (by simpa [heq] using hm'_legacy)

end

end LeanQbe.T.Examples.Kissat.Proof.Float64.Shim
