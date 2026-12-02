/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_generate_resolvent_pair`
(`Spec.Eliminate.kissat_generate_resolvent_pair`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward

/-- Small-footprint `4`-array specification of `kissat_generate_resolvent_pair(h, v, pc, nc)`:
resolves positive occurrence `pc` and negative occurrence `nc` on pivot `v`, deduplicating via
`lit_mark` (restored clear) into `tmp_lits[0 ..< tmp_len)` and returning `true` iff non-tautological
with an entailed, variable-distinct resolvent clause. -/
@[expose] def generateResolventPairSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, v, pc, nc, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals lm : List (BitVec 8))
      (tmp ar : List (BitVec 32)) (R : Mem 64 → Prop),
      BveResolvePairOk h vals lm tmp ar ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      Level0ValsSound F_cur h.cur_vars.toNat vals ∧
      LitMarksClear h.max_vars.toNat lm ∧
      v.toNat < h.cur_vars.toNat ∧
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat ar (2 * v.toNat) pc ∧
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat ar (2 * v.toNat + 1) nc ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆ R) m ∧
      ∀ (ok : Bool) (tl' : BitVec 64) (lm' : List (BitVec 8)) (tmp' : List (BitVec 32))
        (m' : Mem 64),
        tl'.toNat ≤ h.cur_vars.toNat →
        lm'.length = 2 * h.max_vars.toNat →
        LitMarksClear h.max_vars.toNat lm' →
        tmp'.length = h.max_vars.toNat →
        (ok = true →
          (∀ k < tl'.toNat, (tmp'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          ((tmp'.take tl'.toNat).map fun x => x.toNat / 2).Nodup ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((tmp'.take tl'.toNat).map BitVec.toNat))) →
        (Eq ((h.set_tmp_len tl').At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.tmp_lits tmp' ⋆
          array (t := i32) h.arena ar ⋆ R) m' →
        Q (ok, ()) m'

theorem generateResolventPairSpec_xfree : Spec.XFree generateResolventPairSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
