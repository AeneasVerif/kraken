/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base

/-!
# Specification of `kissat_sort_bump_queue` (`Spec.Bump.kissat_sort_bump_queue`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_sort_bump_queue(h, n)`: owns `FullHdr`, read-only
`q_stamp`, `work_stk1`, `repr`, `wsort`, and `scratch_buf`, permuting `work_stk1[0 ..< n)` while
preserving `FullHdr`, suffix `[n ..)`, array lengths, and `< h.cur_vars` element bounds. -/
@[expose] def sortBumpQueueSpec : Spec [i64, i64] [] :=
  fun (hp, n, ()) m Q _ =>
    ∃ (h : FullHdr) (qs ana rp ws sb : List (BitVec 32)) (R : Mem 64 → Prop),
      SortBumpQueuePre h qs ana rp ws sb n ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
        array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
        array (t := i32) h.scratch_buf sb ⋆ R) m ∧
      ∀ (ana' rp' ws' sb' : List (BitVec 32)) (m' : Mem 64),
        SortBumpQueuePost h ana rp ws sb ana' rp' ws' sb' n →
        (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana' ⋆
          array (t := i32) h.repr rp' ⋆ array (t := i32) h.wsort ws' ⋆
          array (t := i32) h.scratch_buf sb' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Bump
