/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_set_watermark4` (`Spec.Float64.kissat_set_watermark4`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Small-footprint specification of `kissat_set_watermark4(h, v)`: owns only `M6HdrExt`
(`array64 (hp - 2304#64) ext`) and updates `ext` to `wm4Write ext v`. -/
@[expose] def setWatermark4Spec : Spec [i64, i64] [] :=
  fun (hp, v, ()) m Q _ =>
    ∃ (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ ext' m',
        ext' = wm4Write ext v →
        (array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m'

theorem setWatermark4Spec_xfree : Spec.XFree setWatermark4Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Float64
