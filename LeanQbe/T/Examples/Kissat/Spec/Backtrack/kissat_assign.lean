/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base

/-!
# Canonical Small-Footprint Spec for `kissat_assign`

(`Spec/Backtrack/kissat_assign.lean`, `0` `Src.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification for `kissat_assign(h, lit, rsn)`. -/
@[expose] def assignSpec : Spec [i64, i32, i32] [] :=
  fun (p, lit, rsn, ()) m Q _ =>
    ∃ (h : FullHdr) (vals ph : List (BitVec 8))
      (fl lvl rsns trl tpos : List (BitVec 32)) (R : Mem 64 → Prop),
      AssignOk h vals ph fl lvl rsns trl tpos ∧
      (AssignMem p h vals ph fl lvl rsns trl tpos ⋆ R) m ∧
      let alvl := BitVec.ofNat 32 h.cur_level.toNat
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vals[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        ∀ m', assignPostMem p h vals ph fl lvl rsns trl tpos lit rsn alvl R m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Backtrack
