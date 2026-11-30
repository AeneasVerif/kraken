/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_get_watermark4` (`Proofs.Float64.kissat_get_watermark4`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

public theorem kissat_get_watermark4_wp (Γ : Env) :
    ∀ a m Q X, getWatermark4Spec a m Q X → Func.wp Γ kissat_get_watermark4_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨ext, R, hgeom, hm, hQ⟩
  have hlen : ext.length = 288 := hgeom.len
  unfold Func.wp kissat_get_watermark4_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        unfold wm4Read
        have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
        simp [h0, show ext[0] ≠ m6Magic from by assumption]
    · ftactic => exact hm
    · ftactic =>
        unfold wm4Read wm4Word
        have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
        have h28 : ext[28]? = some ext[28] := List.getElem?_eq_getElem (by omega)
        simp [h0, h28, show ext[0] = m6Magic from by assumption]
    · ftactic => exact hm

end LeanQbe.T.Examples.Kissat.Proofs.Float64
