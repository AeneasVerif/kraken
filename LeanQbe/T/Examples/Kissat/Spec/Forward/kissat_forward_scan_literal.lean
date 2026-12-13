/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base

/-!
# Specification of `kissat_forward_scan_literal` (`Spec.Forward.kissat_forward_scan_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `7`-array specification of `kissat_forward_scan_literal`: scans dense watch
occurrences of `scan_lit` against the marked candidate clause `cref` using the `O(1)` `work_stk2`
`occ_cnt` cache, eagerly marking satisfied non-`cref` clauses `PH_GARB`, compacting `watch_stk`
in-place, and charging `ant_sz`, modifying only `arena_garbage`, `wusable`, `ant_sz`, and
`(flags, arena, watch_vec, watch_stk, work_stk2)` (`values` and `lit_mark` read-only). -/
@[expose] def forwardScanLiteralSpec : Spec [i64, i32, i32, i32, .bool] [i32] :=
  fun (hp, cref, sz, scan_lit, check_bins, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals lm : List (BitVec 8))
      (fl ar wvec wstk occ : List (BitVec 32)) (R : Mem 64 → Prop),
      ScanLitOk h vals lm fl ar wvec wstk occ ∧
      Level0ValsSound F_cur h.cur_vars.toNat vals ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      arenaClauseGarb ar cref.toNat = false ∧
      sz.toNat = arenaClauseSize ar cref.toNat ∧
      scan_lit.toNat < 2 * h.cur_vars.toNat ∧
      (check_bins = true → scan_lit.toNat ∈ arenaClauseLits ar cref.toNat) ∧
      (∀ x < 2 * h.cur_vars.toNat,
        lm[x]?.getD 0#8 ≠ 0#8 → x ∈ arenaClauseLits ar cref.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.work_stk2 occ ⋆ R) m ∧
      ∀ (r : BitVec 32) (ag' wusable' ant_sz' ni' nr' : BitVec 64)
        (fl' ar' wvec' wstk' occ' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((((h.set_arena_garbage ag').set_wusable wusable').set_ant_sz
          ant_sz').set_num_irred ni').set_num_redundant nr'
        ScanLitOk h' vals lm fl' ar' wvec' wstk' occ' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec' wstk' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        arenaHdr ar' cref.toNat = arenaHdr ar cref.toNat →
        arenaClauseGarb ar' cref.toNat = false →
        arenaClauseSize ar' cref.toNat = arenaClauseSize ar cref.toNat →
        arenaClauseLits ar' cref.toNat = arenaClauseLits ar cref.toNat →
        (r = 0xFFFFFFFF#32 ∨ r = 0xFFFFFFFE#32 ∨
          (r.toNat ∈ arenaClauseLits ar cref.toNat ∧
            lm[r.toNat]?.getD 0#8 ≠ 0#8 ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((arenaClauseLits ar cref.toNat).filter (· != r.toNat))))) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
          array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.work_stk2 occ' ⋆ R) m' →
        Q (r, ()) m'

theorem forwardScanLiteralSpec_xfree : Spec.XFree forwardScanLiteralSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
