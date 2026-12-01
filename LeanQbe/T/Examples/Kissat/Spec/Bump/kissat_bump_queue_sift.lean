/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base

/-!
# Specification of `kissat_bump_queue_sift` (`Spec.Bump.kissat_bump_queue_sift`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_bump_queue_sift(qs, ana, cv, start, n)`: raw 2-array
heap sift-down preserving permutation, suffix `[n ..)`, and `< cv` bounds on `ana[0 ..< n)`. -/
@[expose] def bumpQueueSiftSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (qsPtr, anaPtr, cv, start, n, ()) m Q _ =>
    ∃ (qs ana : List (BitVec 32)) (R : Mem 64 → Prop),
      BumpQueueSiftPre qs ana cv start n ∧
      (array (t := i32) qsPtr qs ⋆ array (t := i32) anaPtr ana ⋆ R) m ∧
      ∀ (ana' : List (BitVec 32)) (m' : Mem 64),
        BumpQueueSiftPost ana ana' cv n →
        (array (t := i32) qsPtr qs ⋆ array (t := i32) anaPtr ana' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Bump
