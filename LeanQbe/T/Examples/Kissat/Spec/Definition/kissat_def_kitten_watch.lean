/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_watch`
(`Spec.Definition.kissat_def_kitten_watch`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_def_kitten_watch`. -/
@[expose] def defKittenWatchSpec : Spec [i64, i32, i32, i32, i32] [] :=
  fun (hp, cid, l0, l1, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4224 + 11 * mv ∨
            (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
            4224 + 47 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6WatchPost scr cid l0 l1 sz scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
