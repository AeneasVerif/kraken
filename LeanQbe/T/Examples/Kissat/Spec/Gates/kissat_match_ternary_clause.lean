/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_match_ternary_clause`
(`Spec.Gates.kissat_match_ternary_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_match_ternary_clause(h, opp_lit, x, y, opp_off, opp_n)`.
Reads `arena`/`values` and writes at most the step counter `scratch_buf[4132]`. -/
@[expose] def matchTernaryClauseSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun (hp, _opp_lit, _x, _y, opp_off, opp_n, ()) m Q _ =>
    ∃ (h : FullHdr) (ar scr : List (BitVec 32)) (vals : List (BitVec 8))
      (nv : Nat) (R : Mem 64 → Prop),
      2 * nv ≤ vals.length ∧ gatesM8.capMin ≤ scr.length ∧
      opp_off.toNat + opp_n.toNat ≤ gatesM8.winLo ∧ opp_n.toNat ≤ gatesM8.half ∧
      (∀ j < opp_n.toNat, GateEntryOk ar nv (scr[opp_off.toNat + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr scr' 4132 4133 →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates
