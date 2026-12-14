/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_deduce` (`Spec.Vivify.kissat_vivify_deduce`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`13` arrays) specification of
`kissat_vivify_deduce(h, cref, sz, implied)`: backward unit/reason BFS with binary/large
subsumption (`VivSubRefOk` in `ant_sz`), glue promotion, `mark`/`lit_mark` restoration, and
entailed `work_stk2[0 ..< olen)` (`ant_sz = -1`) or subsuming witness (`ant_sz ≠ -1`). -/
@[expose] def vivDeduceSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (hp, cref, sz, implied, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h vivDeduceArrs vs ∧
      VivDeduceCoreOk F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (implied = 0xFFFFFFFF#32 →
        VivConflictOk F_cur h vs ∨
        h.confl_type = 0#64 ∧
          ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (implied ≠ 0xFFFFFFFF#32 →
        implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivDeduceArrs vs ⋆ R) m ∧
      ∀ (olen : BitVec 32) (ar' mclr' ws1' ws2' : List (BitVec 32))
        (mrk' lm' : List (BitVec 8)) (asz' rsz' : BitVec 64) (m' : Mem 64),
        let h' := (h.set_ant_sz asz').set_res_sz rsz'
        let vs' : ArrVals :=
          { vs with
            arena := ar', min_clr := mclr', mark := mrk', lit_mark := lm',
            work_stk1 := ws1', work_stk2 := ws2' }
        ArrLensOk h' vivDeduceArrs vs' →
        VivDeduceCoreOk F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat ar' →
        VivLitMarksClear h.max_vars.toNat lm' →
        VivMrkZero h.max_vars.toNat mrk' →
        VivSubRefOk h' vs' asz' →
        (asz' ≠ 0xFFFFFFFFFFFFFFFF#64 → asz' ≠ 0xFFFFFFFFFFFFFFFE#64 →
          asz'.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat ∧
          arenaClauseGarb ar' asz'.toNat = false) →
        VivArenaGluePres h.arena_len.toNat vs.arena ar' →
        (asz' = 0xFFFFFFFFFFFFFFFF#64 → olen ≠ 0xFFFFFFFF#32 →
          olen.toNat ≤ h.cur_vars.toNat ∧
          (∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          ((ws2'.take olen.toNat).map fun x => x.toNat / 2).Nodup ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((ws2'.take olen.toNat).map BitVec.toNat))) →
        (asz' ≠ 0xFFFFFFFFFFFFFFFF#64 → olen ≠ 0xFFFFFFFF#32 →
          olen.toNat ≤ h.cur_vars.toNat ∧
          (∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          VivDeduceSubWitness F_cur h vs sz.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivDeduceArrs vs' ⋆ R) m' →
        Q (olen, ()) m'

theorem vivDeduceSpec_xfree : Spec.XFree vivDeduceSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
