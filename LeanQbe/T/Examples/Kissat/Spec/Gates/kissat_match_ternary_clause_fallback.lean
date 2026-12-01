/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_match_ternary_clause_fallback`
(`Spec.Gates.kissat_match_ternary_clause_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for
`kissat_match_ternary_clause_fallback(h, opp_lit, x, y, opp_off, opp_n)`.
Reads `arena`/`values`, updates only `scratch_buf[1058]`, and returns either `0xFFFFFFFF`
or a matched index `r` with `(r & 0x7FFFFFFF) < opp_n`. -/
@[expose] def matchTernaryClauseFallbackSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun (hp, _opp_lit, _x, _y, opp_off, opp_n, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8))
      (scr : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      2 * nv ≤ vals.length ∧ 1059 ≤ scr.length ∧
      opp_off.toNat + opp_n.toNat ≤ 1024 ∧ opp_n.toNat ≤ 512 ∧
      (∀ j < opp_n.toNat, GateEntryOk ar nv (scr[opp_off.toNat + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr scr' 1058 1059 →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates
