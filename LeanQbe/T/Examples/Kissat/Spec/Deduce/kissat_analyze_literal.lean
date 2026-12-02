/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base

/-!
# Specification of `kissat_analyze_literal` (`Spec.Deduce.kissat_analyze_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Deduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `4`-array specification of `kissat_analyze_literal(h, l, skip_var)`. -/
@[expose] def analyzeLiteralSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, lit, skip_var, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      AnaLitOk h vs ∧ AnaMarksCov h vs.mark vs.work_stk1 ∧
      h.tmp_cnt.toNat + 1 < 2 ^ 64 ∧
      (Eq (h.At hp) ⋆ ArrSet h anaLitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8)) (tmp' ws1' : List (BitVec 32))
        (tc' tl' mcl' ant' res' : BitVec 64) (m' : Mem 64),
        let h' := anaLitHdr h mcl' tc' tl' ant' res'
        let vs' := { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' }
        AnaLitOk h' vs' → AnaMarksCov h' mrk' ws1' →
        h.tmp_len.toNat ≤ tl'.toNat → tl'.toNat ≤ h.tmp_len.toNat + 1 →
        tl'.toNat ≤ h.cur_vars.toNat → h.tmp_cnt.toNat ≤ tc'.toNat →
        ant' = h.ant_sz +
          (if lit.toNat / 2 < h.cur_vars.toNat ∧
              0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
           then 1#64 else 0#64) →
        res' = h.res_sz +
          (if lit.toNat / 2 < h.cur_vars.toNat ∧
              vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
              mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8
           then 1#64 else 0#64) →
        tc' = h.tmp_cnt +
          (if lit.toNat / 2 < h.cur_vars.toNat ∧
              vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
              mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
           then 1#64 else 0#64) →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
          mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) →
        (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
          lit.toNat / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
          0 < (vs.level[v]?.getD 0#32).toNat ∧
          (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) →
        (∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
          (tmp'[j]?.getD 0#32).toNat = lit.toNat ∧ lit.toNat / 2 < h.cur_vars.toNat ∧
          lit.toNat / 2 ≠ skip_var.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) →
        (ok = true → lit.toNat / 2 < h.cur_vars.toNat ∧
          (lit.toNat / 2 ≠ skip_var.toNat →
            (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
              mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
            (vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 →
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
              (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
                (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
                tc' = h.tmp_cnt + 1#64) ∧
              (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
                (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat →
                tl' = h.tmp_len + 1#64 ∧ tmp'[h.tmp_len.toNat]? = some lit)))) →
        (Eq (h'.At hp) ⋆ ArrSet h' anaLitArrs vs' ⋆ R) m' → Q (ok, ()) m'

theorem analyzeLiteralSpec_xfree : Spec.XFree analyzeLiteralSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Deduce
