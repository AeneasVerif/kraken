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

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-- Small-footprint `ArrSet` (`32` arrays + `M6HdrExt`) specification of
`kissat_vivify_finish(h, cref, nsz, confl, implied, all_done)`: post-loop deduction, subsumption
promotion/glue-lowering, commit, deletion, instantiation, and 2WL re-establishment. -/
@[expose] def vivFinishSpec : Spec [i64, i32, i32, .bool, i32, .bool] [i64] :=
  fun (hp, cref, nsz, confl, implied, all_done, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivFullArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      VivFrameDecOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      DenseWatchLargeOk h vs ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      h.dense_mode = 0#64 ∧
      h.oom = 0#64 ∧
      nsz.toNat ≤ h.max_vars.toNat ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      nsz.toNat ≤ arenaClauseSize vs.arena cref.toNat ∧
      ((vs.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
      (∀ l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat,
        l ∈ arenaClauseLits vs.arena cref.toNat) ∧
      (∀ l ∈ arenaClauseLits vs.arena cref.toNat,
        l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
        (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0)) ∧
      (implied = 0xFFFFFFFF#32 → h.cur_level.toNat = nsz.toNat →
        ∀ i < h.trail_end.toNat,
          let p := (vs.trail[i]?.getD 0#32).toNat
          0 < (vs.level[p / 2]?.getD 0#32).toNat →
          (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat →
          vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
          p ^^^ 1 ∈ arenaClauseLits vs.arena cref.toNat) ∧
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
        VivFrameDecOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        VivMrkZero h'.max_vars.toNat vs'.mark →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        vs'.red_refs = vs.red_refs →
        (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem vivFinishSpec_xfree : Spec.XFree vivFinishSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
