/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_set_watermark4
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_set_watermark4` (`Proofs.Float64.kissat_set_watermark4`)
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

public theorem kissat_set_watermark4_wp (Γ : Env) :
    ∀ a m Q X, setWatermark4Spec a m Q X → Func.wp Γ kissat_set_watermark4_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨ext, R, hgeom, hm, hQ⟩
  have hlen : ext.length = 288 := hgeom.len
  unfold Func.wp kissat_set_watermark4_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine hQ ext m ?_ (by framecalc)
        unfold wm4Write
        have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
        simp [h0, show ext[0] ≠ m6Magic from by assumption]
    · ftactic =>
        refine hQ _ _ ?_ (by framecalc)
        unfold wm4Write wm4Word
        have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
        have h25 : ext[25]? = some ext[25] := List.getElem?_eq_getElem (by omega)
        simp [h0, h25, show ext[0] = m6Magic from by assumption]
        congr 1

end LeanQbe.T.Examples.Kissat.Proofs.Float64
