/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base

/-!
# Specification of `kissat_bump_analyzed` (`Spec.Bump.kissat_bump_analyzed`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`17` arrays + `M6HdrExt`) specification of
`kissat_bump_analyzed(h, allow_reasons)`: bumps analyzed variables (plus reason-side variables when
`allow_reasons = true` and delay/decision-rate gates allow), preserving `BumpHdrFrame`, M6 W2b
extension words, and `BumpMarksCov`. -/
@[expose] def bumpAnalyzedSpec : Spec [i64, .bool] [] :=
  fun (hp, allow_reasons, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (arrs : BumpArrs) (R : Mem 64 → Prop),
      BumpAnalyzedPre allow_reasons hp h ext arrs ∧
      (BumpMem hp h ext arrs ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs) (m' : Mem 64),
        BumpAnalyzedPost allow_reasons hp h h' ext ext' arrs arrs' →
        (BumpMem hp h' ext' arrs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Bump
