/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base

/-!
# Specification of `kissat_analyze_reason` (`Spec.Deduce.kissat_analyze_reason`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Deduce

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-- Small-footprint `7`-array + `M6HdrExt` specification of
`kissat_analyze_reason(h, rsn, skip_var)`. -/
@[expose] def analyzeReasonSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, rsn, skip_var, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ AnalyzeRsnOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
      AnaMarksCov h vs.mark vs.work_stk1 ∧
      h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64 ∧
      (rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
        rsn.toNat ∈ arenaClauseRefs h vs.arena) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeRsnArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8)) (tmp' mclr' arena' ws1' : List (BitVec 32))
        (tc' tl' mcl' ant' res' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        let h' := anaLitHdr h mcl' tc' tl' ant' res'
        let vs' := { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                              arena := arena', work_stk1 := ws1' }
        M6Geom hp ext' → (M6ExtInitOk ext → M6ExtW2bPres ext ext') →
        AnalyzeRsnOk h' vs' → DeduceCutCoreInvW F0 F_cur cut h' vs' →
        AnaMarksCov h' mrk' ws1' →
        h.tmp_len.toNat ≤ tl'.toNat → tl'.toNat ≤ h.cur_vars.toNat →
        h.tmp_cnt.toNat ≤ tc'.toNat →
        arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
        (∀ r ∈ arenaClauseRefs h vs.arena,
          arenaClauseSize arena' r = arenaClauseSize vs.arena r ∧
          arenaClauseGarb arena' r = arenaClauseGarb vs.arena r ∧
          arenaClauseLits arena' r = arenaClauseLits vs.arena r) →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
          mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) →
        (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
          ∃ l ∈ rsnLits vs.arena rsn,
            l / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
            0 < (vs.level[v]?.getD 0#32).toNat ∧
            (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) →
        (∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
          let l := (tmp'[j]?.getD 0#32).toNat
          l ∈ rsnLits vs.arena rsn ∧ l < 2 * h.cur_vars.toNat ∧
          l / 2 ≠ skip_var.toNat ∧ vs.mark[l / 2]?.getD 0#8 = 0#8 ∧
          0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
          (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
          mrk'[l / 2]?.getD 0#8 ≠ 0#8) →
        (∀ j1 j2, h.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < tl'.toNat →
          (tmp'[j1]?.getD 0#32).toNat / 2 ≠ (tmp'[j2]?.getD 0#32).toNat / 2) →
        (tc'.toNat - h.tmp_cnt.toNat = ((List.range h.cur_vars.toNat).filter fun w =>
          decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
          decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length) →
        (res' = h.res_sz + BitVec.ofNat 64 ((List.range h.cur_vars.toNat).filter fun w =>
          decide (vs.mark[w]?.getD 0#8 = 0#8) &&
            decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length) →
        (ok = true → rsn ≠ 0xFFFFFFFF#32 ∧
          ant' = h.ant_sz + BitVec.ofNat 64 ((rsnLits vs.arena rsn).countP fun l =>
            decide (l / 2 < h.cur_vars.toNat ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
              (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)) ∧
          ∀ l ∈ rsnLits vs.arena rsn, l / 2 < h.cur_vars.toNat ∧
            (l / 2 ≠ skip_var.toNat →
              (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
              (vs.mark[l / 2]?.getD 0#8 = 0#8 →
                (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
                (0 < (vs.level[l / 2]?.getD 0#32).toNat →
                  (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
                  ∃ j, h.tmp_len.toNat ≤ j ∧ j < tl'.toNat ∧
                    (tmp'[j]?.getD 0#32).toNat / 2 = l / 2)))) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' analyzeRsnArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem analyzeReasonSpec_xfree : Spec.XFree analyzeReasonSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Deduce
