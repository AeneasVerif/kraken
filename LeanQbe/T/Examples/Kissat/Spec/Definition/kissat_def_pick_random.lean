/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_pick_random`
(`Spec.Definition.kissat_def_pick_random`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_def_pick_random(h, r)`: advances the 64-bit K6 PRNG
state stored at `scratch_buf[fkhGenLo ..= fkhGenHi]` and returns `0#32` when `r = 0#32`, or a
bounded index `< r` when `0 < r.toNat`. -/
@[expose] def defPickRandomSpec : Spec [i64, i32] [i32] :=
  fun (hp, r, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      fidK6Base ≤ scr.length ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ret : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?) →
        (r = 0#32 → ret = 0#32) →
        (0 < r.toNat → ret.toNat < r.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ret, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition