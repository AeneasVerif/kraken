/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base

/-!
# Specification of `kissat_bump_score_increment` (`Spec.Bump.kissat_bump_score_increment`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_bump_score_increment(h)`: owns only `FullHdr` and
`score` (`i64[]`), updating `h.scinc` and `score` while preserving `score.length` and all other
header fields. -/
@[expose] def bumpScoreIncrementSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      ScoreOk h sc ∧
      (Eq (h.At hp) ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (sc' : List (BitVec 64)) (m' : Mem 64),
        sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array64 h.score sc' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Bump
