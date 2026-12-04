/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_finish` (`Spec.Vivify.kissat_vivify_finish`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-- Small-footprint `ArrSet` (`29` arrays + `M6HdrExt`) specification of
`kissat_vivify_finish(h, cref, sz, confl, implied, all_done)`: post-loop deduction, subsumption
promotion/glue-lowering, commit, deletion, instantiation, and 2WL re-establishment. -/
@[expose] def vivFinishSpec : Spec [i64, i32, i32, .bool, i32, .bool] [i64] :=
  fun (hp, cref, sz, confl, implied, all_done, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivFullArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      DenseWatchLargeOk h vs ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      h.dense_mode = 0#64 ∧
      h.oom = 0#64 ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      arenaClauseSize vs.arena cref.toNat = sz.toNat ∧
      ((vs.tmp_lits.take sz.toNat).map BitVec.toNat).Perm
        (arenaClauseLits vs.arena cref.toNat) ∧
      (confl = true → VivConflictOk F_cur h vs) ∧
      (confl = false → implied ≠ 0xFFFFFFFF#32 →
        implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8) ∧
      (confl = false → implied = 0xFFFFFFFF#32 → all_done = true →
        h.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' →
        M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext') →
        DenseHdrBounds h' →
        ArrLensOk h' vivFullArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        VivMrkZero h'.max_vars.toNat vs'.mark →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        vs'.red_refs = vs.red_refs →
        (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem vivFinishSpec_xfree : Spec.XFree vivFinishSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
