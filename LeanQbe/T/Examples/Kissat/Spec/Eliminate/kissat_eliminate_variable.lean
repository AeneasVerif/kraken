/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_eliminate_variable`
(`Spec.Eliminate.kissat_eliminate_variable`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Small-footprint `ArrSet` (`28` arrays) specification of `kissat_eliminate_variable(h, v)`:
performs dense-mode BVE (pure-literal, gate-restricted resolution, weakening, commitment, and BVE
heap updates) on variable `v < h.cur_vars`, returning `1#64`, `2#64` (OOM), or `20#64`
(`F0.Unsat`) while framing `work_stk2`, `min_clr`, `red_refs`, `last_learned`, and `delayed`. -/
@[expose] def eliminateVariableSpec : Spec [i64, i32] [i64] :=
  fun (hp, v, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ElimCapBounds h ∧ ArrLensOk h elimVarArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      v.toNat < h.cur_vars.toNat ∧
      vs.values[2 * v.toNat]?.getD 0#8 = 0#8 ∧
      (2048 ≤ h.scratch_cap.toNat →
        (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ElimVarFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' elimVarArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        (2048 ≤ h'.scratch_cap.toNat →
          (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
        (∀ cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem eliminateVariableSpec_xfree : Spec.XFree eliminateVariableSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
