/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_get_watermark4` (`Spec.Float64.kissat_get_watermark4`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Small-footprint specification of `kissat_get_watermark4(h)`: owns only `M6HdrExt`
(`array64 (hp - 2304#64) ext`) and returns `wm4Read ext` without mutating memory. -/
@[expose] def getWatermark4Spec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ r : BitVec 64, r = wm4Read ext → (array64 (hp - 2304#64) ext ⋆ R) m → Q (r, ()) m

theorem getWatermark4Spec_xfree : Spec.XFree getWatermark4Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Float64
