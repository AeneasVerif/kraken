/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Base
public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Part1
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_sort_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_prioritize_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_collect_lit_rank
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_scale_delta_probe
public import LeanQbe.T.Examples.Kissat.Spec.Probe.Base
public import LeanQbe.T.Examples.Kissat.Spec.Probe.kissat_probe
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Restart.Base
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_restarting
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_restart
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_switch_search_mode
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_rephase
public import LeanQbe.T.Examples.Kissat.Spec.Reorder.Base
public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder
public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_decide
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Examples.Kissat.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shard 3 `Spec.Le` Callee-Weakening Adapters — Part 2 (`Proofs.Full.Adapters3Part2`)

Provides canonical `localDepSpec.Le Spec.<Callee>.<fn>Spec` adapters for `Vivify`, `Backbone`,
`Transitive`, `Substitute`, and `Dense` directly via `Proofs.{Clause,Watch,Collect}.Contracts`
and `ArrContractLemmas` (`0` `FrameCalc`, `0` 41-way `cases`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Lib

private theorem denseHdrBounds_of_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    (hb : Spec.Dense.DenseHdrBounds h)
    (hok : Spec.Clause.AssignUnitOk F0 F_cur
      (Spec.Clause.assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
        qf' ql') vs') :
    Spec.Dense.DenseHdrBounds
      (Spec.Clause.assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
        qf' ql') :=
  { max_vars_lt := hok.max_vars_lt, arena_cap_lt := hb.arena_cap_lt, wcap_lt := hb.wcap_lt
    cur_vars_le := hok.cur_vars_le, arena_len_le := hb.arena_len_le, wlen_le := hb.wlen_le
    trail_end_le := hok.trail_end_le, propagated_le := hok.propagated_le }

private theorem assignUnit_core_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Clause.assignUnitArrs ⊆ as)
    {hp : Val i64} {lit : Val i32} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hb : Spec.Dense.DenseHdrBounds h) (hlen : Spec.Dense.ArrLensOk h as vs)
    (hcw : Spec.Dense.CoreWitnessInv F0 F_cur h vs)
    (hent : lit.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hQ : ∀ (ok : Bool) (te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
        qf' ql' : BitVec 64)
      (vs' : ArrVals) (m' : Mem 64),
      let h' := Spec.Clause.assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
        qf' ql'
      Spec.Dense.DenseHdrBounds h' → Spec.Dense.ArrLensOk h' as vs' →
      Spec.Dense.CoreWitnessInv F0 F_cur h' vs' → h'.cur_level = 0#64 →
      (∀ a, a ∉ Spec.Clause.assignUnitArrs → vs' a = vs a) →
      (lit.toNat < 2 * h.cur_vars.toNat → ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' → Q (ok, ()) m') :
    Spec.Clause.assignUnitSpec (hp, lit, ()) m Q X := by
  refine ArrContract.widen_bare
    (Proofs.Clause.assignUnitC_widen hsub hnd frameCfgStable_emp)
    (F0, F_cur) h vs R
    ⟨{ max_vars_lt := hb.max_vars_lt, cur_vars_le := hb.cur_vars_le
       trail_end_le := hb.trail_end_le, propagated_le := hb.propagated_le
       cur_level_lt := BitVec.isLt _, arr_lens := ArrLensOk.subset hsub hlen
       trail_ok := Proofs.Clause.coreWitnessInv_toClauseTrailOk hcw }, hent⟩
    hm (fun _ hf => False.elim hf) ?_
  rintro ⟨ok, ⟨⟩⟩ h' vs' m'
    ⟨_, ⟨te', prop', cl', unass', unfl', inc', ta', ba', hl', qsi', qss', qf', ql', rfl⟩,
      hpst⟩ hm'
  dsimp only [Proofs.Clause.assignUnitC] at hm'
  let vs'' := ArrVals.patch Spec.Clause.assignUnitArrs vs vs'
  have hlen'' : Spec.Dense.ArrLensOk _ as vs'' := ArrLensOk.patch rfl hlen hpst.ok_post.arr_lens
  have e_ar : vs''.arena = vs.arena := ArrVals.patch_get_of_not_mem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs.watch_vec :=
    ArrVals.patch_get_of_not_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs.watch_stk :=
    ArrVals.patch_get_of_not_mem (a := .watch_stk) (by decide)
  have hcw'' := coreWitness_lvl0_of_trail hpst.ok_post.trail_ok hpst.cur_level_zero
    (by change ArenaClausesInv F_cur _ _ vs''.arena; rw [e_ar]; exact hcw.arena)
    (by change ModeWatchesInv F_cur _ _ _ _ vs''.arena vs''.watch_vec vs''.watch_stk
        rw [e_ar, e_wv, e_ws]; exact hcw.watches)
    (by change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vs''.arena _) vs''.arena
        rw [e_ar]; exact hcw.srch_ok)
    (ArrVals.patch_get_of_mem (a := .values) (by decide))
    (ArrVals.patch_get_of_mem (a := .level) (by decide))
    (ArrVals.patch_get_of_mem (a := .reason) (by decide))
    (ArrVals.patch_get_of_mem (a := .trail) (by decide))
    (ArrVals.patch_get_of_mem (a := .trail_pos) (by decide))
    (ArrVals.patch_get_of_mem (a := .frame_trail) (by decide))
  exact hQ ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs'' m'
    (denseHdrBounds_of_assignUnit hb hpst.ok_post) hlen'' hcw'' hpst.cur_level_zero
    (fun _ hnot => ArrVals.patch_get_of_not_mem hnot) hpst.on_false_lt hm'

/-! ## 7. `Vivify` Adapters (`Proofs.Vivify.deps`) -/

private theorem watchSliceOk_of_defrag {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk0 wstk' : List (BitVec 32)} {lit p0 p' len : Nat}
    (hslice : Spec.Dense.WatchSliceOk F_cur cv alen ar wstk0 lit p0 len)
    (hdiff : ∀ k < len, wstk'[p' + k]? = wstk0[p0 + k]?) :
    Spec.Dense.WatchSliceOk F_cur cv alen ar wstk' lit p' len := by
  induction hslice generalizing p' with
  | empty => exact .empty
  | @bin p0 rem w0 h0 hf hn hl he _ ih =>
    have h0' : wstk'[p']? = some w0 := by
      simpa only [Nat.add_zero] using (hdiff 0 (by omega)).trans h0
    refine .bin h0' hf hn hl he (ih fun k hk => ?_)
    have hk' := hdiff (k + 1) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hk'
  | @large p0 rem w0 cref h0 h1 hf hc hr _ ih =>
    have h0' : wstk'[p']? = some w0 := by
      simpa only [Nat.add_zero] using (hdiff 0 (by omega)).trans h0
    have h1' : wstk'[p' + 1]? = some cref := (hdiff 1 (by omega)).trans h1
    refine .large h0' h1' hf hc hr (ih fun k hk => ?_)
    have hk' := hdiff (k + 2) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm 2 k] using hk'

public theorem viv_unwatchLarge_le :
    Proofs.Vivify.unwatchLargeSpec.Le Spec.Watch.unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmx, hwc, hcv, hwl, hwv, hws, hlay, hm, hQ⟩
  let vs : ArrVals := (ArrVals.empty.set .watch_vec wvec).set .watch_stk wstk
  refine Proofs.Watch.unwatchLargeC_le (hp, lit, cref, ()) m Q X
    ⟨(), h, vs, R, ⟨⟨hmx, hwc, hcv, hwl⟩, by arr_lens_ok, hlay⟩,
      by simp only [Proofs.Watch.unwatchLargeC, Spec.Watch.watchBaseArrs, ArrSet.cons, ArrSet.nil,
           arrset_simp, sep_emp, Proofs.Vivify.vivEmpFrame, vs] at hm ⊢
         fperm hm,
      fun _ hf => False.elim hf, ?_⟩
  rintro ⟨⟩ h' vs' m' ⟨_, ⟨wu', rfl⟩, hlen', hlay', hmw, hsubl, hnc⟩ hm'
  refine hQ wu' vs'.watch_vec vs'.watch_stk m'
    (hlen' .watch_vec (by decide)) (hlen' .watch_stk (by decide)) hlay' hmw hsubl hnc ?_
  simp only [Proofs.Watch.unwatchLargeC, Spec.Watch.watchBaseArrs, ArrSet.cons, ArrSet.nil,
    arrset_simp, sep_emp, Proofs.Vivify.vivEmpFrame, FullHdr.set_wusable] at hm' ⊢
  fperm hm'

/-! ## 8. `Backbone` Adapters (`Proofs.Backbone.deps`) -/

public theorem bb_backtrack_le :
    Proofs.Backbone.bbBacktrackSpec.Le Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hcw, hdw, htl, _, _, _, _, hm, hQ⟩
  have hsub : backtrackArrs ⊆ Spec.Dense.enterDenseArrs := by decide
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Dense.enterDenseArrs vs ⋆ R) m := by
    simpa only [Proofs.Backbone.backboneEmpFrame, sep_emp, sep_assoc] using hm
  refine backtrack_cw_le Spec.Dense.enterDenseArrs_nodup hsub (dimacs2_lt_i31 hb.max_vars_lt)
    hb.cur_vars_le hb.trail_end_le hb.propagated_le hlen hcw hm0 fun h' vs' m' bm hl' hcw' hun
      hm' => ?_
  have hcl0 : h'.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by rw [bm.cl_min, htl]; simp)
  have e_ar := hun .arena (by decide)
  have ⟨hcf, hcv, htmp, hmcl, hext, _, hdc, hdv⟩ := bm.df
  have hdw' : h'.oom = 0#64 → DenseWatchLargeOk h' vs' := fun hoom' =>
    Proofs.Dense.denseWatchLargeOk_congr (hdw (bm.oom.symm.trans hoom')) bm.dm bm.df.cur_vars
      bm.al bm.oom e_ar (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  refine hQ h' vs' m' ⟨hcf, hcv, htmp, hmcl, hext, hdc, hdv, bm.fr⟩ (bm.denseBounds hb) hl' hcw'
    hdw' hcl0 bm.dm bm.prb bm.oom bm.fl bm.al e_ar (hun .last_learned (by decide))
    (hun .lit_mark (by decide)) (congrArg (·[23]?) (hun .glue_used (by decide))) ?_
  simpa only [Proofs.Backbone.backboneEmpFrame, sep_emp, sep_assoc] using hm'

public theorem bb_assignUnit_le :
    Proofs.Backbone.bbAssignUnitSpec.Le Spec.Clause.assignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hcw, hdw, hno, hll, hcl0, hdm, hlit,
    hent, hm, hQ⟩
  have hsub : Spec.Clause.assignUnitArrs ⊆ Spec.Dense.enterDenseArrs := by decide
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Dense.enterDenseArrs vs ⋆ R) m := by
    simpa only [Proofs.Backbone.backboneEmpFrame, sep_emp, sep_assoc] using hm
  refine assignUnit_core_le Spec.Dense.enterDenseArrs_nodup hsub hb hlen hcw (fun _ => hent) hm0 ?_
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h'
    hb' hlen' hcw' hcl0' hunown hfail hm'
  have e_ar : vs'.arena = vs.arena := hunown .arena (by decide)
  have e_ll : vs'.last_learned = vs.last_learned := hunown .last_learned (by decide)
  have hdw' : h'.oom = 0#64 → DenseWatchLargeOk h' vs' := fun hoom' =>
    Proofs.Dense.denseWatchLargeOk_congr (hdw hoom') rfl rfl rfl rfl e_ar
      (hunown .watch_vec (by decide)) (hunown .watch_stk (by decide))
  refine hQ ok h' vs' m' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb' hlen' hcw' hdw' hcl0' hdm rfl
    rfl rfl e_ar e_ll (hunown .lit_mark (by decide))
    (congrArg (·[23]?) (hunown .glue_used (by decide))) (fun hok => (hfail hlit hok).1) ?_
  simpa only [Proofs.Backbone.backboneEmpFrame, sep_emp, sep_assoc] using hm'

private theorem prioBin_core_le {as : List ArrayFieldTag} {P : Prop}
    (hnd : as.Nodup) (hsub : Spec.Watch.prioBinArrs ⊆ as)
    {hp : Val i64} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hb : Spec.Dense.DenseHdrBounds h) (hcap : Spec.Dense.DenseM6CapBounds h)
    (hlen : Spec.Dense.ArrLensOk h as vs) (hcw : Spec.Dense.CoreWitnessInv F0 F_cur h vs)
    (hdw : P → DenseWatchLargeOk h vs) (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hQ : ∀ (ok : Bool) (wstk' scr' : List (BitVec 32)) (m' : Mem 64),
      let vs' : ArrVals := { vs with watch_stk := wstk', scratch_buf := scr' }
      Spec.Dense.ArrLensOk h as vs' → Spec.Dense.CoreWitnessInv F0 F_cur h vs' →
      (P → DenseWatchLargeOk h vs') →
      (Eq (h.At hp) ⋆ ArrSet h as vs' ⋆ R) m' → Q (ok, ()) m') :
    Spec.Watch.prioritizeBinariesSpec (hp, ()) m Q X := by
  have hw0 : Spec.Dense.WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hcw.watches; rw [hdm] at hw; exact hw
  refine ArrContract.widen_bare
    (Proofs.Watch.prioritizeBinariesC_widen hsub hnd frameCfgStable_emp)
    (F_cur, h.arena_len.toNat, vs.arena) h vs R
    ⟨⟨watchHdrBounds_of_dense hb, hcap.scratch_cap_lt⟩, ArrLensOk.subset hsub hlen, hdm, hw0⟩
    hm (fun _ hf => False.elim hf) ?_
  rintro ⟨ok, ⟨⟩⟩ h' vs_out m' ⟨_, hh_eq, hwv_eq, hlen', hwat', hlp_eq⟩ hm'
  subst h'
  dsimp only [Proofs.Watch.prioritizeBinariesC] at hm'
  let vs' : ArrVals := { vs with watch_stk := vs_out.watch_stk, scratch_buf := vs_out.scratch_buf }
  have hvs_eq : ArrVals.patch Spec.Watch.prioBinArrs vs vs_out = vs' := by
    dsimp only [Spec.Watch.prioBinArrs, ArrVals.patch, ArrVals.set, ArrVals.get]
    rw [hwv_eq]
  rw [hvs_eq] at hm'
  have hlen'' : Spec.Dense.ArrLensOk h as vs' :=
    ArrLensOk.of_patch_eq rfl hlen hlen' hvs_eq.symm
  have hmwi' : Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    change Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs_out.watch_stk
    rw [Spec.Dense.ModeWatchesInv, ite_eq_left hdm]; exact hwat'
  have hdw' : P → DenseWatchLargeOk h vs' := fun hoom hdm0 l hl => by
    change Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat)
      vs.arena h.oom h.cur_vars.toNat l
      (Spec.Arena.arenaWatchLargePairs vs_out.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
    rw [hlp_eq l hl]
    exact hdw hoom hdm0 l hl
  exact hQ ok vs_out.watch_stk vs_out.scratch_buf m' hlen'' { hcw with watches := hmwi' } hdw' hm'

/-! ## 9. `Transitive` Adapters (`Proofs.Transitive.deps`) -/

public theorem trans_removeBinWatch_le :
    (Proofs.Transitive.removeBinWatchCtxSpec Proofs.Transitive.EmpCtx).Le
      Spec.Watch.removeBinaryWatchSpec := by
  rintro ⟨hp, lit, _other, ⟨⟩⟩ m Q X ⟨h, vs, R_ctx, R, hb, hlen, hws, hectx, hm, hQ⟩
  have hsub : Spec.Watch.watchBaseArrs ⊆ Spec.Transitive.transLitArrs := by decide
  have hnd : Spec.Transitive.transLitArrs.Nodup := by decide
  subst hectx
  refine ArrContract.widen_bare
    (Proofs.Watch.removeBinaryWatchC_widen hsub hnd frameCfgStable_emp)
    () h vs R ⟨watchHdrBounds_of_dense hb, ArrLensOk.subset hsub hlen, hws⟩
    (by dsimp only [Proofs.Watch.removeBinaryWatchC]; simpa only [sep_emp, sep_assoc] using hm)
    (fun _ hf => False.elim hf) ?_
  rintro ⟨⟩ h' vs' m' ⟨_, ⟨wu', rfl⟩, hlen', hself, hother, hstk, hslice, _, hlay, _, hsubl⟩ hm'
  dsimp only [Proofs.Watch.removeBinaryWatchC] at hm'
  let vsOut : ArrVals := (vs.set .watch_vec vs'.watch_vec).set .watch_stk vs'.watch_stk
  have hvs_eq : ArrVals.patch Spec.Watch.watchBaseArrs vs vs' = vsOut := rfl
  rw [hvs_eq] at hm'
  have hlen'' : Spec.Dense.ArrLensOk _ Spec.Transitive.transLitArrs vsOut :=
    ArrLensOk.of_patch_eq rfl hlen hlen' hvs_eq.symm
  refine hQ vs'.watch_vec vs'.watch_stk wu' emp m' hlen''
    hself hother hstk (fun F_cur hs => hslice F_cur h.arena_len.toNat vs.arena hs)
    hlay (fun F_cur hs => hsubl F_cur h.arena_len.toNat vs.arena hs) rfl ?_
  simpa only [sep_emp, sep_assoc] using hm'

public theorem trans_assignUnit_le :
    (Proofs.Transitive.assignUnitCtxSpec Proofs.Transitive.EmpCtx).Le
      Spec.Clause.assignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R_ctx, R, hb, hlen, hcw, hdw, hdm, hent, hectx,
    hm, hQ⟩
  have hsub : Spec.Clause.assignUnitArrs ⊆ Spec.Transitive.transLitArrs := by decide
  have hnd : Spec.Transitive.transLitArrs.Nodup := by decide
  subst hectx
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Transitive.transLitArrs vs ⋆ R) m := by
    simpa only [sep_emp, sep_assoc] using hm
  refine assignUnit_core_le hnd hsub hb hlen hcw hent hm0 ?_
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h'
    hb' hlen' hcw' hcl0' hunown hfail hm'
  have e_ar : vs'.arena = vs.arena := hunown .arena (by decide)
  have hdw' : DenseWatchLargeOk h' vs' :=
    Proofs.Dense.denseWatchLargeOk_congr hdw rfl rfl rfl rfl e_ar
      (hunown .watch_vec (by decide)) (hunown .watch_stk (by decide))
  refine hQ ok h' vs' emp m' ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, hdm, hcl0'⟩ e_ar hb' hlen' hcw' hdw' (fun hl hf => (hfail hl hf).1) rfl ?_
  simpa only [sep_emp, sep_assoc] using hm'

public theorem trans_backtrack_le :
    (Proofs.Transitive.backtrackCtxSpec Proofs.Transitive.EmpCtx).Le
      Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R_ctx, R, hb, hlen, hcw, hdw, hdm, htl, hectx,
    hm, hQ⟩
  have hsub : backtrackArrs ⊆ Spec.Transitive.transReductionArrs := by decide
  have hnd : Spec.Transitive.transReductionArrs.Nodup := by decide
  subst hectx
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Transitive.transReductionArrs vs ⋆ R) m := by
    simpa only [sep_emp, sep_assoc] using hm
  refine backtrack_cw_le hnd hsub (dimacs2_lt_i31 hb.max_vars_lt)
    hb.cur_vars_le hb.trail_end_le hb.propagated_le hlen hcw hm0 fun h' vs' m' bm hl' hcw' hun
      hm' => ?_
  have hcl0 : h'.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by rw [bm.cl_min, htl]; simp)
  have e_ar := hun .arena (by decide)
  have hdw' : h'.oom = 0#64 → DenseWatchLargeOk h' vs' := fun hoom' =>
    Proofs.Dense.denseWatchLargeOk_congr (hdw (bm.oom ▸ hoom')) bm.dm bm.df.cur_vars bm.al bm.oom
      e_ar (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  refine hQ h' vs' emp m' ⟨bm.df, bm.al, bm.fr, bm.prb, bm.dm.trans hdm, hcl0,
      bm.fl ▸ Nat.le_refl _⟩
    e_ar (hun .work_stk1 (by decide)) bm.flags bm.fl (bm.denseBounds hb)
    hl' hcw' hdw' (congrArg (·[23]?) (hun .glue_used (by decide))) rfl ?_
  simpa only [sep_emp, sep_assoc] using hm'

public theorem trans_defragVectors_le :
    (Proofs.Transitive.defragVectorsCtxSpec Proofs.Transitive.EmpCtx).Le
      Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R_ctx, R, hb, hlen, hcw, hdw, hcl0, hdm, hectx,
    hm, hQ⟩
  have hsub : Spec.Watch.watchPushArrs ⊆ Spec.Transitive.transReductionArrs := by decide
  have hnd : Spec.Transitive.transReductionArrs.Nodup := by decide
  subst hectx
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Transitive.transReductionArrs vs ⋆ R) m := by
    simpa only [sep_emp, sep_assoc] using hm
  have hlay : Spec.Dense.WatchStackLayout
      h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hw := hcw.watches; rw [hdm] at hw
    simp only [Spec.Dense.ModeWatchesInv, ↓reduceIte] at hw; exact hw.layout
  refine defragVectors_core_le hnd hsub (watchHdrBounds_of_dense hb) hlen hlay hm0 ?_
  intro wlen' wvec' wstk' wsort' m' hwb' hlen_sub hlay' _ heff hm'
  let h' := Spec.Watch.defragHdr h wlen'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hlen' : Spec.Dense.ArrLensOk h' Spec.Transitive.transReductionArrs vs' :=
    ArrLensOk.of_patch_eq (sub := Spec.Watch.watchPushArrs) (vs' := vs') rfl hlen hlen_sub rfl
  have hw0 : Spec.Dense.WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hcw.watches; rw [hdm] at hw; simp only [Spec.Dense.ModeWatchesInv, ↓reduceIte] at hw
    exact hw
  have hmwi' : Spec.Dense.ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    change Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs.arena wvec' wstk'
    rw [Spec.Dense.ModeWatchesInv, ite_eq_left hdm]
    refine ⟨hlay', fun l hl => ?_⟩
    rw [(heff l hl).1]
    exact watchSliceOk_of_defrag (hw0.slices l hl) (heff l hl).2
  have har' : Spec.Dense.ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena := by
    change Spec.Dense.ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
    exact hcw.arena
  have hcw' := coreWitness_preserve_level0_watches hcw
    (show h'.cur_level = 0#64 from hcl0) (show h'.dense_mode = 0#64 from hdm) rfl rfl har' hmwi'
    (by change Spec.Arena.arenaLargeSrchOk
          (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
        exact hcw.srch_ok)
    rfl rfl rfl rfl rfl rfl rfl hcl0
  have hdw' : h'.oom = 0#64 → DenseWatchLargeOk h' vs' := fun hoom' hdm0 l hl => by
    have hel := heff l hl
    change Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
      h.oom h.cur_vars.toNat l
      (Spec.Arena.arenaWatchLargePairs wstk'
        (Spec.Dense.watchOff wvec' l) (Spec.Dense.watchSize wvec' l))
    rw [hel.1, Proofs.Dense.arenaWatchLargePairs_congr_slice hel.2]
    exact hdw hoom' hdm0 l hl
  refine hQ h' vs' emp m' ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hdm, hcl0,
    Nat.le_refl _⟩ rfl
    ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le,
      hwb'.wlen_le, hb.trail_end_le, hb.propagated_le⟩
    hlen' hcw' hdw' rfl rfl ?_
  simpa only [sep_emp, sep_assoc] using hm'

public theorem trans_prioritizeBin_le :
    (Proofs.Transitive.prioritizeBinariesCapCtxSpec Proofs.Transitive.EmpCtx).Le
      Spec.Watch.prioritizeBinariesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R_ctx, R, hb, hcap, hlen, hcw, hdw, _, hdm, hectx,
    hm, hQ⟩
  subst hectx
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Transitive.transReductionArrs vs ⋆ R) m := by
    simpa only [sep_emp, sep_assoc] using hm
  refine prioBin_core_le (P := h.oom = 0#64) (by decide) (by decide) hb hcap hlen hcw hdw hdm hm0 ?_
  intro ok wstk' scr' m' _vs' hlen' hcw' hdw' hm'
  exact hQ ok { vs with watch_stk := wstk', scratch_buf := scr' } emp m'
    rfl rfl rfl rfl hlen' hcw' hdw' rfl rfl (by simpa only [sep_emp, sep_assoc] using hm')

/-! ## 10. `Substitute` Adapters (`Proofs.Substitute.deps`) -/

public theorem subst_backtrack_le :
    Proofs.Substitute.substBacktrackSpec.Le Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hcw, htl, _, hm, hQ⟩
  have hsub : backtrackArrs ⊆ Spec.Dense.denseUnitArrs := by decide
  refine backtrack_cw_le Spec.Dense.denseUnitArrs_nodup hsub (dimacs2_lt_i31 hb.max_vars_lt)
    hb.cur_vars_le hb.trail_end_le hb.propagated_le hlen hcw hm fun h' vs' m' bm hl' hcw' hun
      hm' => ?_
  have hcl0 : h'.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by rw [bm.cl_min, htl]; simp)
  have e_ar := hun .arena (by decide)
  exact hQ h' vs' m' bm.df (bm.denseBounds hb) hl' hcw'
    (fun hdw => Proofs.Dense.denseWatchLargeOk_congr hdw bm.dm bm.df.cur_vars bm.al bm.oom
      e_ar (hun .watch_vec (by decide)) (hun .watch_stk (by decide)))
    hcl0 bm.dm bm.fl bm.al bm.fr e_ar hm'

/-! ## 11. `Dense` Adapters (`Proofs.Dense.deps`) -/

public theorem sparseCollect_core_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Collect.sparseCollectArrs ⊆ as)
    {hp : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hb : Spec.Dense.DenseHdrBounds h) (hm6 : Spec.Dense.DenseM6CapBounds h)
    (hlen : Spec.Dense.ArrLensOk h as vs) (hl0 : Spec.Dense.Level0WitnessInv F0 F_cur h vs)
    (hnodup : Spec.Dense.ArenaVarsNodup h.arena_len.toNat vs.arena) (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      Spec.Dense.DenseHdrFrame h h' → Spec.Dense.DenseHdrBounds h' →
      Spec.Dense.ArrLensOk h' as vs' → Spec.Dense.Level0WitnessInv F0 F_cur h' vs' →
      DenseWatchLargeOk h' vs' →
      Spec.Dense.ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      Spec.Dense.LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      Spec.Dense.FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      h'.dense_mode = 0#64 → h'.fuel = h.fuel → h.trail_end.toNat ≤ h'.trail_end.toNat →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (r = 1#64 → h.trail_end.toNat < h'.trail_end.toNat) →
      (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
        vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) →
      (r = 3#64 → h'.oom ≠ 0#64) →
      (∀ a, a ∉ Spec.Collect.sparseCollectArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' → Q (r, ()) m') :
    Spec.Collect.sparseCollectSpec (hp, ()) m Q X := by
  have hcl0_zero : 0 < h.cur_level.toNat → False := fun hgt => by
    have hz : h.cur_level.toNat = 0 := by rw [hl0.cur_level_zero]; rfl
    omega
  refine ArrContract.widen_bare
    (Proofs.Collect.sparseCollectC_widen hsub hnd frameCfgStable_emp)
    (F0, F_cur) h vs R
    ⟨hb, hm6.scratch_cap_lt, ArrLensOk.subset hsub hlen,
      ⟨h.dense_mode, h.oom, fun hgt => False.elim (hcl0_zero hgt), by cases h; exact hl0.toCore0⟩,
      fun hgt => False.elim (hcl0_zero hgt), hnodup, hdm, fun hgt => False.elim (hcl0_zero hgt)⟩
    hm (fun _ hf => False.elim hf) ?_
  rintro ⟨r, ⟨⟩⟩ h' vs' m'
    ⟨_, hfr, hb', hlen', _hun_c, hret, hll', hfrok', hcw', hdw', hnd', _hgarb', _h0garb,
      hcl_le, h01, _hpos_c, hte_le, h1, hvp, h1u, h2, h3⟩ hm'
  dsimp only [Proofs.Collect.sparseCollectC, Proofs.Collect.sparseCollectImplC] at hm'
  obtain ⟨vs'', hvs''⟩ : ∃ vs'', vs'' = ArrVals.patch Spec.Collect.sparseCollectArrs vs vs' :=
    ⟨_, rfl⟩
  rw [← hvs''] at hm'
  have pMem {a} (ha : a ∈ Spec.Collect.sparseCollectArrs) : vs'' a = vs' a :=
    hvs'' ▸ ArrVals.patch_get_of_mem ha
  have pNot {a} (ha : a ∉ Spec.Collect.sparseCollectArrs) : vs'' a = vs a :=
    hvs'' ▸ ArrVals.patch_get_of_not_mem ha
  have hlen'' : Spec.Dense.ArrLensOk h' as vs'' := hvs'' ▸ ArrLensOk.patch hfr.cfg hlen hlen'
  have hcl0' : h'.cur_level = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hz : h.cur_level.toNat = 0 := by rw [hl0.cur_level_zero]; rfl
    change h'.cur_level.toNat = 0; omega
  have hl0_raw := hcw'.toLevel0 hcl0'
  have e_ar : vs''.arena = vs'.arena := pMem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs'.watch_vec := pMem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := pMem (a := .watch_stk) (by decide)
  have e_va : vs''.values = vs'.values := pMem (a := .values) (by decide)
  have e_ll : vs''.last_learned = vs'.last_learned := pMem (a := .last_learned) (by decide)
  have hl0'' := level0Witness_congr hl0_raw hl0_raw.cur_level_zero rfl rfl rfl
    (by change ArenaClausesInv F_cur _ _ vs''.arena; rw [e_ar]; exact hl0_raw.arena)
    (by change ModeWatchesInv F_cur _ _ _ _ vs''.arena vs''.watch_vec vs''.watch_stk
        rw [e_ar, e_wv, e_ws]; exact hl0_raw.watches)
    (by change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vs''.arena _) vs''.arena
        rw [e_ar]; exact hl0_raw.srch_ok)
    e_va (pMem (a := .level) (by decide)) (pMem (a := .reason) (by decide))
    (pMem (a := .trail) (by decide)) (pMem (a := .trail_pos) (by decide))
  exact hQ r h' vs'' m'
    ⟨hfr.cfg, hfr.cur_vars, hfr.tmp_len, hfr.min_clr_len, hfr.extend_len,
     hfr.delayed_len, hfr.d_cur, hfr.d_val⟩
    hb' hlen'' hl0''
    (Proofs.Dense.denseWatchLargeOk_congr hdw' rfl rfl rfl rfl e_ar e_wv e_ws)
    (by rw [e_ar]; exact hnd') (by rw [e_ar, e_ll]; exact hll')
    (by rw [Spec.Dense.FirstReducibleOk, e_ar]; exact hfrok')
    (hfr.dense_mode.trans hdm) hfr.fuel (hte_le hl0.cur_level_zero) hret h01
    (fun h1r => (h1 h1r).2 hl0.cur_level_zero)
    (fun h0 l hl hne => by simpa only [e_va] using hvp h0 l hl hne)
    (fun h1r => by simpa only [e_va] using h1u h1r)
    h2 h3 (fun _ ha => pNot ha) hm'

public theorem dense_backtrack_le :
    Proofs.Dense.backtrackSpec.Le Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hcw, hdw, htl, _, hm, hQ⟩
  have hsub : backtrackArrs ⊆ Spec.Dense.enterDenseArrs := by decide
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Dense.enterDenseArrs vs ⋆ R) m := by
    simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm
  refine backtrack_cw_le Spec.Dense.enterDenseArrs_nodup hsub (dimacs2_lt_i31 hb.max_vars_lt)
    hb.cur_vars_le hb.trail_end_le hb.propagated_le hlen hcw hm0 fun h' vs' m' bm hl' hcw' hun
      hm' => ?_
  have hcl0 : h'.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by rw [bm.cl_min, htl]; simp)
  have e_ar := hun .arena (by decide)
  have hdw' : h'.oom = 0#64 → DenseWatchLargeOk h' vs' := fun hoom' =>
    Proofs.Dense.denseWatchLargeOk_congr (hdw (bm.oom ▸ hoom')) bm.dm bm.df.cur_vars bm.al bm.oom
      e_ar (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  refine hQ h' vs' m' bm.df (bm.denseBounds hb) hl' hcw' hdw' hcl0 bm.dm bm.oom bm.fl bm.al bm.fr
    e_ar (hun .last_learned (by decide)) (congrArg (·[23]?) (hun .glue_used (by decide)))
    (hun .lit_mark (by decide)) ?_
  simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm'

public theorem dense_sparseCollect_le :
    Proofs.Dense.sparseCollectSpec.Le Spec.Collect.sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hm6, hlen, hl0, _hdw_or, hnodup, hdm, hm, hQ⟩
  have hsub : Spec.Collect.sparseCollectArrs ⊆ Proofs.Dense.sparseCollectArrs := by decide
  have hnd : Proofs.Dense.sparseCollectArrs.Nodup := by decide
  exact sparseCollect_core_le hnd hsub hb hm6 hlen hl0 hnodup hdm hm fun r h' vs' m' hfr hb'
    hlen' hl0' hdw' hnd' hll' hfrok' hdm' hfl' hte' hret h01 h1 _hvp _h1u h2 _ _ hm' =>
    hQ r h' vs' m' hfr hb' hlen' hl0' hdw' hnd' hll' hfrok' hdm' hfl' hte' hret h1 h2 hm'

public theorem dense_flushBinaryWatches_le :
    Proofs.Dense.flushBinaryWatchesSpec.Le Spec.Collect.flushBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hcw, _hdw, hcl0, hdm, hm, hQ⟩
  have hsub : Spec.Collect.collectFlushArrs ⊆ Spec.Dense.enterDenseArrs := by decide
  refine ArrContract.widen_bare
    (Proofs.Collect.flushBinaryWatchesC_widen hsub
      Spec.Dense.enterDenseArrs_nodup frameCfgStable_emp)
    (F_cur, h.arena_len.toNat, vs.arena) h vs R
    ⟨watchHdrBounds_of_dense hb, ArrLensOk.subset hsub hlen, hcw.watches⟩
    (by
      dsimp only [Proofs.Collect.flushBinaryWatchesC, Proofs.Collect.flushBinaryWatchesImplC]
      simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm)
    (fun _ hf => False.elim hf) ?_
  rintro ⟨⟩ h' vs' m' ⟨_, hv_eq, hl_eq, ⟨wlen', wu', nb', rfl⟩, hwhb', hlen', hbin'⟩ hm'
  dsimp only [Proofs.Collect.flushBinaryWatchesC, Proofs.Collect.flushBinaryWatchesImplC] at hm'
  let vs'' := ArrVals.patch Spec.Collect.collectFlushArrs vs vs'
  have hlen'' : Spec.Dense.ArrLensOk _ Spec.Dense.enterDenseArrs vs'' :=
    ArrLensOk.patch rfl hlen hlen'
  have e_va : vs''.values = vs.values :=
    (ArrVals.patch_get_of_mem (a := .values) (by decide)).trans hv_eq
  have e_lv : vs''.level = vs.level :=
    (ArrVals.patch_get_of_mem (a := .level) (by decide)).trans hl_eq
  have e_wv : vs''.watch_vec = vs'.watch_vec :=
    ArrVals.patch_get_of_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk :=
    ArrVals.patch_get_of_mem (a := .watch_stk) (by decide)
  have e_ar : vs''.arena = vs.arena := ArrVals.patch_get_of_not_mem (a := .arena) (by decide)
  have e_ll : vs''.last_learned = vs.last_learned :=
    ArrVals.patch_get_of_not_mem (a := .last_learned) (by decide)
  have hds : ∀ l p s, Spec.Collect.BinOnlyWatchSliceOk F_cur h.cur_vars.toNat vs'.watch_stk l p s →
      Spec.Dense.DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs''.arena
        vs'.watch_stk l p s := fun l p s hs => by
    induction hs with
    | empty => exact .empty
    | bin a b c d e _ ih => exact .bin a b c d e ih
  have hws : ∀ l p s, Spec.Collect.BinOnlyWatchSliceOk F_cur h.cur_vars.toNat vs'.watch_stk l p s →
      Spec.Dense.WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs''.arena
        vs'.watch_stk l p s := fun l p s hs => by
    induction hs with
    | empty => exact .empty
    | bin a b c d e _ ih => exact .bin a b c d e ih
  have hdw' : Spec.Dense.DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      vs''.arena vs''.watch_vec vs''.watch_stk := by
    rw [e_wv, e_ws]; exact ⟨hbin'.layout, fun l hl => hds l _ _ (hbin'.slices l hl)⟩
  have hmwi' : Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    rw [Spec.Dense.ModeWatchesInv, ite_eq_left hdm, e_wv, e_ws]
    exact ⟨hbin'.layout, fun l hl => hws l _ _ (hbin'.slices l hl)⟩
  have hcw' := coreWitness_preserve_level0_watches
    (h' := Spec.Collect.collectFlushHdr h wlen' wu' nb')
    hcw (show _ = 0#64 from hcl0) (show _ = 0#64 from hdm) rfl rfl
    (by change ArenaClausesInv F_cur _ _ vs''.arena; rw [e_ar]; exact hcw.arena)
    hmwi'
    (by change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vs''.arena _) vs''.arena
        rw [e_ar]; exact hcw.srch_ok)
    e_va e_lv (ArrVals.patch_get_of_not_mem (a := .reason) (by decide))
    (ArrVals.patch_get_of_not_mem (a := .trail) (by decide))
    (ArrVals.patch_get_of_not_mem (a := .trail_pos) (by decide))
    (ArrVals.patch_get_of_not_mem (a := .frame_trail) (by decide)) rfl hcl0
  refine hQ (Spec.Collect.collectFlushHdr h wlen' wu' nb') vs'' m'
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    { max_vars_lt := hb.max_vars_lt, arena_cap_lt := hb.arena_cap_lt, wcap_lt := hb.wcap_lt
      cur_vars_le := hb.cur_vars_le, arena_len_le := hb.arena_len_le, wlen_le := hwhb'.wlen_le
      trail_end_le := hb.trail_end_le, propagated_le := hb.propagated_le }
    hlen'' hcw' hdw' hcl0 hdm rfl rfl rfl e_ar e_ll
    (congrArg (·[23]?) (ArrVals.patch_get_of_not_mem (a := .glue_used) (by decide)))
    (ArrVals.patch_get_of_not_mem (a := .lit_mark) (by decide)) ?_
  simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm'

public theorem dense_assignAtLevel_le :
    Proofs.Dense.assignAtLevelSpec.Le Spec.Backtrack.assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlit, hte, hvals, hal, hm, hQ⟩
  have hsub : assignDeactArrs ⊆ Spec.Dense.densePropArrs := by decide
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Dense.densePropArrs vs ⋆ R) m := by
    simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm
  refine assignAtLevel_deact_core_le Spec.Dense.densePropArrs_nodup hsub
    (dimacs2_lt_i31 hb.max_vars_lt) hb.cur_vars_le hlen hm0 (fun hbad => by
      rcases hbad with h1 | h2 | h3
      · omega
      · have := hb.cur_vars_le; omega
      · simp [hvals] at h3) ?_
  intro _ flags' unass' qsi' qss' qf' ql' hl' qp' qn' hp' ps' phases' m'
    hfl hph hqp hqn hhp hps _ h' vs' hm'
  dsimp only [h', vs'] at hm'; rw [hal] at hm'; simp only [↓reduceIte] at hm'
  refine hQ flags' phases' unass' (h.unflushed + 1#64) qsi' qss' qf' ql' hl' qp' qn' hp' ps' m'
    hfl hph hqp hqn hhp hps ?_
  dsimp only [Proofs.Dense.denseEmpFrame]
  simpa only [sep_emp, sep_assoc] using hm'

public theorem dense_assignUnit_le :
    Proofs.Dense.assignUnitSpec.Le Spec.Clause.assignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hcw, hcl0, hdm, hlit, hent, hm, hQ⟩
  have hsub : Spec.Clause.assignUnitArrs ⊆ Spec.Dense.denseUnitArrs := by decide
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Dense.denseUnitArrs vs ⋆ R) m := by
    simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm
  refine assignUnit_core_le Spec.Dense.denseUnitArrs_nodup hsub hb hlen hcw (fun _ => hent) hm0 ?_
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h'
    hb' hlen' hcw' hcl0' hunown hfail hm'
  have har : vs'.arena = vs.arena := hunown .arena (by decide)
  have hdpf : Spec.Dense.DensePropFrame h h' vs vs' :=
    { hdr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      arena_len := rfl, first_reducible := rfl, wlen := rfl, fuel := rfl, dense_mode := rfl
      watch_vec := hunown .watch_vec (by decide), watch_stk := hunown .watch_stk (by decide)
      arena_refs := by rw [har]; rfl
      arena_tail := fun _ _ => by rw [har] }
  refine hQ ok h' vs' m' hdpf hb' hlen' hcw' hcl0' har (hfail hlit) ?_
  dsimp only [Proofs.Dense.denseEmpFrame]
  simpa only [sep_emp, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Full
