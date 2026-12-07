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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers

/-!
# Shard 3 `Spec.Le` Callee-Weakening Adapters (`Proofs.Full.Adapters3`)

Provides canonical `localDepSpec.Le Spec.<Callee>.<fn>Spec` adapters for the Shard 3
Kissat hubs (`Vivify`, `Backbone`, `Transitive`, `Substitute`, `Dense`, `Search`) and
re-exports `Adapters3Part1` (`Parse`, `Compact`, `Reduce`, `Lucky`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open scoped LeanQbe.T.FC

private theorem assignUnitArrs_nodup : Spec.Clause.assignUnitArrs.Nodup := by decide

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
  have hm0 := arrSet_carve_mem hsub hnd assignUnitArrs_nodup hp h vs hm
  refine ⟨F0, F_cur, h, vs, ArrSet h (as.filter (· ∉ Spec.Clause.assignUnitArrs)) vs ⋆ R,
    { max_vars_lt := hb.max_vars_lt, cur_vars_le := hb.cur_vars_le
      trail_end_le := hb.trail_end_le, propagated_le := hb.propagated_le
      cur_level_lt := BitVec.isLt _, arr_lens := arrLensOk_sub hsub hlen
      trail_ok := Proofs.Clause.coreWitnessInv_toClauseTrailOk hcw }, hent, hm0, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h' hpst hm'
  let vs'' := patchArr Spec.Clause.assignUnitArrs vs' vs
  have hm2 := arrSet_merge_mem hsub hnd assignUnitArrs_nodup hp (h := h) (h' := h') rfl hm'
  have hlen'' : Spec.Dense.ArrLensOk h' as vs'' := arrLensOk_patch rfl hpst.ok_post.arr_lens hlen
  have e_ar : vs''.arena = vs.arena := patchArr_not_mem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs.watch_vec := patchArr_not_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs.watch_stk := patchArr_not_mem (a := .watch_stk) (by decide)
  have hcw'' := coreWitness_lvl0_of_trail hpst.ok_post.trail_ok hpst.cur_level_zero
    (by change ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs''.arena
        rw [e_ar]; exact hcw.arena)
    (by change ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk
        rw [e_ar, e_wv, e_ws]; exact hcw.watches)
    (by change Spec.Arena.arenaLargeSrchOk
          (arenaClauseRefs vs''.arena h'.arena_len.toNat) vs''.arena
        rw [e_ar]; exact hcw.srch_ok)
    (patchArr_mem (a := .values) (by decide)) (patchArr_mem (a := .level) (by decide))
    (patchArr_mem (a := .reason) (by decide)) (patchArr_mem (a := .trail) (by decide))
    (patchArr_mem (a := .trail_pos) (by decide)) (patchArr_mem (a := .frame_trail) (by decide))
  exact hQ ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs'' m'
    (denseHdrBounds_of_assignUnit hb hpst.ok_post) hlen'' hcw'' hpst.cur_level_zero
    (fun _ hnot => patchArr_not_mem hnot) hpst.on_false_lt hm2

/-! ## 7. `Vivify` Adapters (`Proofs.Vivify.deps`) -/

private theorem watchBaseArrs_nodup : Spec.Watch.watchBaseArrs.Nodup := by decide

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
  rintro ⟨hp, _lit, _cref, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmx, hwc, hcv, hwl, hwv, hws, hlay, hm, hQ⟩
  let vs : ArrVals := (ArrVals.empty.set .watch_vec wvec).set .watch_stk wstk
  have hwb : Spec.Watch.WatchHdrBounds h := ⟨hmx, hwc, hcv, hwl⟩
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.watchBaseArrs vs := fun a ha => by
    cases a <;> first | exact hwv | exact hws | exact absurd ha (by decide)
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Watch.watchBaseArrs vs ⋆ R) m := by
    simp only [Spec.Watch.watchBaseArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]
    exact sep_cast hm (by simp only [sep_assoc]; ac_rfl)
  refine ⟨h, vs, R, hwb, hlen, hlay, hm0, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hlay' hmw hsubl hnc hm'
  have hwv' : wvec'.length = 4 * h.max_vars.toNat := hlen' .watch_vec (by decide)
  have hws' : wstk'.length = h.wcap.toNat := hlen' .watch_stk (by decide)
  refine hQ wu' wvec' wstk' m' hwv' hws' hlay'
    (fun F_cur alen ar hw => hmw F_cur alen ar hw)
    (fun hdm F_cur alen ar ha hw l hl => hsubl hdm F_cur alen ar ha hw l hl)
    (fun hl hc hdm F_cur alen ar ha hw hnd => hnc hl hc hdm F_cur alen ar ha hw hnd)
    ?_
  simp only [Spec.Watch.watchBaseArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm'
  exact sep_cast hm' (by simp only [sep_assoc]; ac_rfl)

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
  refine hQ h' vs' m' ⟨hcf, hcv, htmp, hmcl, hext, hdc, hdv⟩ (bm.denseBounds hb) hl' hcw' hdw'
    hcl0 bm.dm bm.prb bm.oom bm.fl bm.al e_ar (hun .last_learned (by decide))
    (hun .lit_mark (by decide)) (congrArg (·[23]?) (hun .glue_used (by decide))) ?_
  simpa only [Proofs.Backbone.backboneEmpFrame, sep_emp, sep_assoc] using hm'

public theorem bb_assignUnit_le :
    Proofs.Backbone.bbAssignUnitSpec.Le Spec.Clause.assignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hcw, hdw, hno, hll, hcl0, hdm, hlit,
    hent, hm, hQ⟩
  have hsub : Spec.Clause.assignUnitArrs ⊆ Spec.Dense.enterDenseArrs := by decide
  have hnd : Spec.Dense.enterDenseArrs.Nodup := Spec.Dense.enterDenseArrs_nodup
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Dense.enterDenseArrs vs ⋆ R) m := by
    simpa only [Proofs.Backbone.backboneEmpFrame, sep_emp, sep_assoc] using hm
  refine assignUnit_core_le hnd hsub hb hlen hcw (fun _ => hent) hm0 ?_
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h'
    hb' hlen' hcw' hcl0' hunown hfail hm'
  have e_ar : vs'.arena = vs.arena := hunown .arena (by decide)
  have e_ll : vs'.last_learned = vs.last_learned := hunown .last_learned (by decide)
  have hdw' : h'.oom = 0#64 → DenseWatchLargeOk h' vs' := fun hoom' =>
    Proofs.Dense.denseWatchLargeOk_congr (hdw hoom') rfl rfl rfl rfl e_ar
      (hunown .watch_vec (by decide)) (hunown .watch_stk (by decide))
  refine hQ ok h' vs' m' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb' hlen' hcw' hdw' hcl0' hdm rfl rfl
    rfl e_ar e_ll (hunown .lit_mark (by decide))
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
  have hm0 := arrSet_carve_mem hsub hnd (by decide : Spec.Watch.prioBinArrs.Nodup) hp h vs hm
  have hwp : Spec.Watch.WatchPrioBounds h :=
    ⟨watchHdrBounds_of_dense hb, hcap.scratch_cap_lt⟩
  have hw0 : Spec.Dense.WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hcw.watches; rw [hdm] at hw; exact hw
  refine ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    ArrSet h (as.filter (· ∉ Spec.Watch.prioBinArrs)) vs ⋆ R,
    hwp, arrLensOk_sub hsub hlen, hdm, hw0, hm0, ?_⟩
  intro ok wstk' scr' m' vs_out hlen' hwat' hlp_eq hm'
  let vs' : ArrVals := { vs with watch_stk := wstk', scratch_buf := scr' }
  have hm2 := arrSet_merge_mem hsub hnd (by decide : Spec.Watch.prioBinArrs.Nodup)
    hp (h := h) (h' := h) rfl hm'
  have hvs_eq : patchArr Spec.Watch.prioBinArrs vs_out vs = vs' :=
    patchArr_eq fun a ha => by
      cases a <;> first | rfl | exact absurd (by decide) ha
  rw [hvs_eq] at hm2
  have hlen'' : Spec.Dense.ArrLensOk h as vs' := by
    intro a ha
    by_cases he : a = .watch_stk
    · subst he; exact hlen' .watch_stk (by decide)
    · by_cases hs : a = .scratch_buf
      · subst hs; exact hlen' .scratch_buf (by decide)
      · have hget : vs' a = vs a := by
          cases a <;> first | rfl | exact absurd rfl he | exact absurd rfl hs
        rw [hget]; exact hlen a ha
  have hmwi' : Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    change Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec wstk'
    rw [Spec.Dense.ModeWatchesInv, ite_eq_left hdm]; exact hwat'
  have hcw' : Spec.Dense.CoreWitnessInv F0 F_cur h vs' :=
    { hcw with watches := hmwi' }
  have hdw' : P → DenseWatchLargeOk h vs' := fun hoom hdm0 l hl => by
    change Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat)
      vs.arena h.oom h.cur_vars.toNat l
      (Spec.Arena.arenaWatchLargePairs wstk' (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
    rw [hlp_eq l hl]
    exact hdw hoom hdm0 l hl
  exact hQ ok wstk' scr' m' hlen'' hcw' hdw' hm2

public theorem bb_prioritizeBin_le :
    Proofs.Backbone.bbPrioritizeBinCapSpec.Le Spec.Watch.prioritizeBinariesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hcap, hlen, hcw, hdw, _, _, _, hdm, hm, hQ⟩
  exact prioBin_core_le (P := True) (by decide) (by decide) hb hcap hlen hcw (fun _ => hdw) hdm hm
    fun ok wstk' scr' m' hlen' hcw' hdw' hm' =>
      hQ ok wstk' scr' m' hlen' hcw' (hdw' trivial) hm'

/-! ## 9. `Transitive` Adapters (`Proofs.Transitive.deps`) -/

public theorem trans_removeBinWatch_le :
    (Proofs.Transitive.removeBinWatchCtxSpec Proofs.Transitive.EmpCtx).Le
      Spec.Watch.removeBinaryWatchSpec := by
  rintro ⟨hp, lit, _other, ⟨⟩⟩ m Q X ⟨h, vs, R_ctx, R, hb, hlen, hws, hectx, hm, hQ⟩
  have hsub : Spec.Watch.watchBaseArrs ⊆ Spec.Transitive.transLitArrs := by decide
  have hnd : Spec.Transitive.transLitArrs.Nodup := by decide
  subst hectx
  have hm0 := arrSet_carve_mem hsub hnd watchBaseArrs_nodup hp h vs
    (by simpa only [sep_emp, sep_assoc] using hm)
  refine ⟨h, vs, ArrSet h (Spec.Transitive.transLitArrs.filter (· ∉ Spec.Watch.watchBaseArrs))
    vs ⋆ R, watchHdrBounds_of_dense hb, arrLensOk_sub hsub hlen, hws, hm0, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hself hother hstk hslice _ hlay _ hsubl hm'
  have hm2 := arrSet_merge_mem hsub hnd watchBaseArrs_nodup hp (h := h) (h' := h') rfl hm'
  have hpatch : patchArr Spec.Watch.watchBaseArrs vs' vs = vs' := patchArr_eq fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  rw [hpatch] at hm2
  have hlen'' : Spec.Dense.ArrLensOk h' Spec.Transitive.transLitArrs vs' := fun a ha => by
    have := arrLensOk_patch rfl hlen' hlen a ha; rw [hpatch] at this; exact this
  refine hQ wvec' wstk' wu' emp m' hlen''
    hself hother hstk (fun F_cur hs => hslice F_cur h.arena_len.toNat vs.arena hs)
    hlay (fun F_cur hs => hsubl F_cur h.arena_len.toNat vs.arena hs) rfl ?_
  simpa only [sep_emp, sep_assoc] using hm2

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
    hdm, hcl0'⟩ e_ar hb' hlen' hcw' hdw' (fun hl hf => (hfail hl hf).1) rfl ?_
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
  refine hQ h' vs' emp m' ⟨bm.df, bm.al, bm.prb, bm.dm.trans hdm, hcl0, bm.fl ▸ Nat.le_refl _⟩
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
  have hcf : h.CfgEq h' := rfl
  have hlen' : Spec.Dense.ArrLensOk h' Spec.Transitive.transReductionArrs vs' := fun a ha => by
    cases a <;> first
      | exact hlen_sub .watch_vec (by decide)
      | exact hlen_sub .watch_stk (by decide)
      | exact hlen_sub .wsort (by decide)
      | exact hlen _ ha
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
  refine hQ h' vs' emp m' ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hdm, hcl0,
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

private theorem watchSlice_of_binExtend {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk0 wstk' : List (BitVec 32)} {l p0 p' n0 : Nat}
    (hpre : Spec.Dense.WatchSliceOk F_cur cv alen ar wstk0 l p0 n0)
    (hkep : ∀ k < n0, wstk'[p' + k]? = wstk0[p0 + k]?) :
    ∀ m, (∀ k, n0 ≤ k → k < n0 + m → ∃ w0, wstk'[p' + k]? = some w0 ∧
      (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat])) →
    Spec.Dense.WatchSliceOk F_cur cv alen ar wstk' l p' (n0 + m) := by
  intro m hm
  have h1 := watchSliceOk_of_defrag hpre hkep
  have htail : ∀ (off rem : Nat),
      (∀ k < rem, ∃ w0, wstk'[off + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      Spec.Dense.WatchSliceOk F_cur cv alen ar wstk' l off rem := by
    intro off rem hrem
    induction rem generalizing off with
    | zero => exact .empty
    | succ rem ih =>
      obtain ⟨w0, h0, hf, hne, hlt, he⟩ := hrem 0 (Nat.zero_lt_succ _)
      have h0' : wstk'[off]? = some w0 := by simpa only [Nat.add_zero] using h0
      refine .bin h0' hf hne hlt he (ih (off + 1) fun k hk => ?_)
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hrem (k + 1) (by omega)
  have h2 := htail (p' + n0) m fun k hk => by
    simpa only [Nat.add_assoc] using hm (n0 + k) (by omega) (by omega)
  exact Proofs.Transitive.watchSlice_append h1 h2

public theorem subst_assignUnit_le :
    Proofs.Substitute.substAssignUnitSpec.Le Spec.Clause.assignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hcw, _, _, hdm, hent, hm, hQ⟩
  have hsub : Spec.Clause.assignUnitArrs ⊆ Spec.Dense.denseUnitArrs := by decide
  have hnd : Spec.Dense.denseUnitArrs.Nodup := Spec.Dense.denseUnitArrs_nodup
  refine assignUnit_core_le hnd hsub hb hlen hcw hent hm ?_
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h'
    hb' hlen' hcw' hcl0' hunown hfail hm'
  have e_ar : vs'.arena = vs.arena := hunown .arena (by decide)
  have e_wv : vs'.watch_vec = vs.watch_vec := hunown .watch_vec (by decide)
  have e_ws : vs'.watch_stk = vs.watch_stk := hunown .watch_stk (by decide)
  exact hQ ok h' vs' m' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb' hlen' hcw'
    (fun hdw => Proofs.Dense.denseWatchLargeOk_congr hdw rfl rfl rfl rfl e_ar e_wv e_ws)
    (fun hdw => Proofs.Dense.denseWatchLargeOk_congr hdw rfl rfl rfl rfl e_ar e_wv e_ws)
    hcl0' hdm rfl rfl e_ar hfail hm'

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
    hcl0 bm.dm bm.fl bm.al e_ar hm'

/-! ## 11. `Dense` Adapters (`Proofs.Dense.deps`) -/

private theorem sparseCollectArrs_nodup : Spec.Collect.sparseCollectArrs.Nodup := by decide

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
  have hm0 := arrSet_carve_mem hsub hnd sparseCollectArrs_nodup hp h vs hm
  have hlen0 : Spec.Dense.ArrLensOk h Spec.Collect.sparseCollectArrs vs := arrLensOk_sub hsub hlen
  have hcw0 : Spec.Dense.CoreWitnessInv F0 F_cur h vs := hl0.toCore0
  have hcl0_zero : 0 < h.cur_level.toNat → False := fun hgt => by
    have hz : h.cur_level.toNat = 0 := by rw [hl0.cur_level_zero]; rfl
    omega
  have hdw0 : 0 < h.cur_level.toNat → DenseWatchLargeOk h vs := fun hgt =>
    False.elim (hcl0_zero hgt)
  have hmarked : 0 < h.cur_level.toNat → Spec.Collect.CollectReasonsMarked h vs := fun hgt =>
    False.elim (hcl0_zero hgt)
  have hcw0_ex : ∃ dm0 oom0 : BitVec 64, (0 < h.cur_level.toNat → dm0 = 0#64 ∧ oom0 = h.oom) ∧
      Spec.Dense.CoreWitnessInv F0 F_cur ((h.set_dense_mode dm0).set_oom oom0) vs :=
    ⟨h.dense_mode, h.oom, fun hgt => False.elim (hcl0_zero hgt), by cases h; exact hcw0⟩
  refine ⟨h, F0, F_cur, vs, ArrSet h (as.filter (· ∉ Spec.Collect.sparseCollectArrs)) vs ⋆ R,
    hb, hm6.scratch_cap_lt, hlen0, hcw0_ex, hdw0, hnodup, hdm, hmarked, hm0, ?_⟩
  intro r h' vs' m' hfr hb' hlen' _hun_c hret hll' hcw' hdw' hnd' _hgarb' _h0garb
    hcl_le h01 _hpos_c hte_le h1 hvp h1u h2 h3 hm'
  let vs'' := patchArr Spec.Collect.sparseCollectArrs vs' vs
  have hm2 := arrSet_merge_mem hsub hnd sparseCollectArrs_nodup hp (h := h) (h' := h') hfr.cfg hm'
  have hlen'' : Spec.Dense.ArrLensOk h' as vs'' := arrLensOk_patch hfr.cfg hlen' hlen
  have hvs''_mem : ∀ a ∈ Spec.Collect.sparseCollectArrs, vs'' a = vs' a :=
    fun _ ha => patchArr_mem ha
  have hvs''_nmem : ∀ a, a ∉ Spec.Collect.sparseCollectArrs → vs'' a = vs a :=
    fun _ ha => patchArr_not_mem ha
  have hcl0' : h'.cur_level = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hz : h.cur_level.toNat = 0 := by rw [hl0.cur_level_zero]; rfl
    change h'.cur_level.toNat = 0
    omega
  have hl0_raw := hcw'.toLevel0 hcl0'
  have e_ar : vs''.arena = vs'.arena := hvs''_mem .arena (by decide)
  have e_wv : vs''.watch_vec = vs'.watch_vec := hvs''_mem .watch_vec (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := hvs''_mem .watch_stk (by decide)
  have e_tr : vs''.trail = vs'.trail := hvs''_mem .trail (by decide)
  have e_va : vs''.values = vs'.values := hvs''_mem .values (by decide)
  have e_lv : vs''.level = vs'.level := hvs''_mem .level (by decide)
  have e_tp : vs''.trail_pos = vs'.trail_pos := hvs''_mem .trail_pos (by decide)
  have e_rs : vs''.reason = vs'.reason := hvs''_mem .reason (by decide)
  have e_ll : vs''.last_learned = vs'.last_learned := hvs''_mem .last_learned (by decide)
  have har_cl :
      Spec.Dense.ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs''.arena := by
    change Spec.Dense.ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs''.arena
    rw [e_ar]; exact hl0_raw.arena
  have hwat : Spec.Dense.ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    change Spec.Dense.ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk
    rw [e_ar, e_wv, e_ws]; exact hl0_raw.watches
  have hl0'' := level0Witness_congr hl0_raw hl0_raw.cur_level_zero rfl rfl rfl har_cl hwat
    (by change Spec.Arena.arenaLargeSrchOk
          (arenaClauseRefs vs''.arena h'.arena_len.toNat) vs''.arena
        rw [e_ar]; exact hl0_raw.srch_ok)
    e_va e_lv e_rs e_tr e_tp
  have hdw'' : DenseWatchLargeOk h' vs'' :=
    Proofs.Dense.denseWatchLargeOk_congr hdw' rfl rfl rfl rfl e_ar e_wv e_ws
  have hll'' : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    rw [e_ar, e_ll]; exact hll'
  have hnd'' : Spec.Dense.ArenaVarsNodup h'.arena_len.toNat vs''.arena := by
    rw [e_ar]; exact hnd'
  exact hQ r h' vs'' m'
    ⟨hfr.cfg, hfr.cur_vars, hfr.tmp_len, hfr.min_clr_len, hfr.extend_len,
     hfr.delayed_len, hfr.d_cur, hfr.d_val⟩
    hb' hlen'' hl0'' hdw'' hnd'' hll'' (hfr.dense_mode.trans hdm) hfr.fuel
    (hte_le hl0.cur_level_zero) hret h01 (fun h1r => (h1 h1r).2 hl0.cur_level_zero)
    (fun h0 l hl hne => by simpa only [e_va] using hvp h0 l hl hne)
    (fun h1r => by simpa only [e_va] using h1u h1r)
    h2 h3 hvs''_nmem hm2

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
  refine hQ h' vs' m' bm.df (bm.denseBounds hb) hl' hcw' hdw' hcl0 bm.dm bm.oom bm.fl bm.al
    e_ar (hun .last_learned (by decide)) (congrArg (·[23]?) (hun .glue_used (by decide)))
    (hun .lit_mark (by decide)) ?_
  simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm'

public theorem dense_sparseCollect_le :
    Proofs.Dense.sparseCollectSpec.Le Spec.Collect.sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hm6, hlen, hl0, _hdw_or, hnodup, hdm, hm, hQ⟩
  have hsub : Spec.Collect.sparseCollectArrs ⊆ Proofs.Dense.sparseCollectArrs := by decide
  have hnd : Proofs.Dense.sparseCollectArrs.Nodup := by decide
  exact sparseCollect_core_le hnd hsub hb hm6 hlen hl0 hnodup hdm hm fun r h' vs' m' hfr hb'
    hlen' hl0' hdw' hnd' hll' hdm' hfl' hte' hret h01 h1 _hvp _h1u h2 _ _ hm' =>
    hQ r h' vs' m' hfr hb' hlen' hl0' hdw' hnd' hll' hdm' hfl' hte' hret h1 h2 hm'

public theorem dense_flushBinaryWatches_le :
    Proofs.Dense.flushBinaryWatchesSpec.Le Spec.Collect.flushBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hcw, _hdw, hcl0, hdm, hm, hQ⟩
  have hsub : Spec.Collect.collectFlushArrs ⊆ Spec.Dense.enterDenseArrs := by decide
  have hcfnd : Spec.Collect.collectFlushArrs.Nodup := by decide
  have hm0 := arrSet_carve_mem hsub Spec.Dense.enterDenseArrs_nodup hcfnd hp h vs
    (by simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm)
  have hwhb : Spec.Watch.WatchHdrBounds h :=
    { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt
      cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le }
  refine ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    ArrSet h (Spec.Dense.enterDenseArrs.filter (· ∉ Spec.Collect.collectFlushArrs)) vs ⋆ R,
    hwhb, arrLensOk_sub hsub hlen, hcw.watches, hm0, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' nb' m' h' vs' hwhb' hlen' hbin' hm'
  let vs'' := patchArr Spec.Collect.collectFlushArrs vs' vs
  have hm2 := arrSet_merge_mem hsub Spec.Dense.enterDenseArrs_nodup hcfnd hp
    (h := h) (h' := h') rfl hm'
  have hlen'' : Spec.Dense.ArrLensOk h' Spec.Dense.enterDenseArrs vs'' :=
    arrLensOk_patch rfl hlen' hlen
  have hcf : h.CfgEq h' := rfl
  have hb' : Spec.Dense.DenseHdrBounds h' :=
    { max_vars_lt := hb.max_vars_lt, arena_cap_lt := hb.arena_cap_lt
      wcap_lt := hb.wcap_lt, cur_vars_le := hb.cur_vars_le
      arena_len_le := hb.arena_len_le, wlen_le := hwhb'.wlen_le
      trail_end_le := hb.trail_end_le, propagated_le := hb.propagated_le }
  have e_va : vs''.values = vs.values := patchArr_mem (a := .values) (by decide)
  have e_lv : vs''.level = vs.level := patchArr_mem (a := .level) (by decide)
  have e_wv : vs''.watch_vec = wvec' := patchArr_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = wstk' := patchArr_mem (a := .watch_stk) (by decide)
  have e_ar : vs''.arena = vs.arena := patchArr_not_mem (a := .arena) (by decide)
  have e_tr : vs''.trail = vs.trail := patchArr_not_mem (a := .trail) (by decide)
  have e_rs : vs''.reason = vs.reason := patchArr_not_mem (a := .reason) (by decide)
  have e_tp : vs''.trail_pos = vs.trail_pos := patchArr_not_mem (a := .trail_pos) (by decide)
  have e_ft : vs''.frame_trail = vs.frame_trail :=
    patchArr_not_mem (a := .frame_trail) (by decide)
  have e_ll : vs''.last_learned = vs.last_learned :=
    patchArr_not_mem (a := .last_learned) (by decide)
  have hds : ∀ l p s, Spec.Collect.BinOnlyWatchSliceOk F_cur h'.cur_vars.toNat wstk' l p s →
      Spec.Dense.DenseWatchSliceOk F_cur h'.cur_vars.toNat h'.arena_len.toNat vs''.arena
        wstk' l p s := fun l p s hs => by
    induction hs with
    | empty => exact .empty
    | bin a b c d e _ ih => exact .bin a b c d e ih
  have hws : ∀ l p s, Spec.Collect.BinOnlyWatchSliceOk F_cur h'.cur_vars.toNat wstk' l p s →
      Spec.Dense.WatchSliceOk F_cur h'.cur_vars.toNat h'.arena_len.toNat vs''.arena
        wstk' l p s := fun l p s hs => by
    induction hs with
    | empty => exact .empty
    | bin a b c d e _ ih => exact .bin a b c d e ih
  have hdw' : Spec.Dense.DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs''.arena vs''.watch_vec vs''.watch_stk := by
    rw [e_wv, e_ws]; exact ⟨hbin'.layout, fun l hl => hds l _ _ (hbin'.slices l hl)⟩
  have hmwi' : Spec.Dense.ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    change Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk
    rw [Spec.Dense.ModeWatchesInv, ite_eq_left hdm, e_wv, e_ws]
    exact ⟨hbin'.layout, fun l hl => hws l _ _ (hbin'.slices l hl)⟩
  have har' : Spec.Dense.ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs''.arena := by
    change Spec.Dense.ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs''.arena
    rw [e_ar]; exact hcw.arena
  have hcw' := coreWitness_preserve_level0_watches (h' := h') hcw
    (show h'.cur_level = 0#64 from hcl0) (show h'.dense_mode = 0#64 from hdm) rfl rfl har' hmwi'
    (by change Spec.Arena.arenaLargeSrchOk
          (arenaClauseRefs vs''.arena h'.arena_len.toNat) vs''.arena
        rw [e_ar]; exact hcw.srch_ok)
    e_va e_lv e_rs e_tr e_tp e_ft rfl hcl0
  refine hQ h' vs'' m' ⟨hcf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb' hlen'' hcw' hdw' hcl0 hdm
    rfl rfl e_ar e_ll rfl rfl ?_
  simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm2

private theorem watchSliceOk_binPrefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {bn p rem : Nat}, bn ≤ rem →
      (∀ j < bn, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      Spec.Dense.WatchSliceOk F_cur cv alen ar wstk lit p rem →
      (∀ k < bn, ∃ w0, wstk[p + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) ∧
      Spec.Dense.WatchSliceOk F_cur cv alen ar wstk lit (p + bn) (rem - bn) := by
  intro bn
  induction bn with
  | zero =>
    intro p rem _ _ hsl
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    simpa using hsl
  | succ bn ih =>
    intro p rem hle hbin hsl
    have hb0 := hbin 0 (Nat.zero_lt_succ _)
    cases hsl with
    | empty => omega
    | large hw _ h0 _ _ _ =>
      rw [Nat.add_zero] at hb0
      rw [hw, Option.getD_some] at hb0
      exact absurd h0 hb0
    | bin hw hnf hne hlt hent hrest =>
      have ⟨hpref, htail⟩ := ih (p := p + 1) (by omega)
        (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbin (j + 1) (by omega)) hrest
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => exact ⟨_, by simpa using hw, hnf, hne, hlt, hent⟩
        | succ k' =>
          obtain ⟨w', hw', hprops⟩ := hpref k' (by omega)
          exact ⟨w', by rw [show p + (k' + 1) = p + 1 + k' by omega]; exact hw', hprops⟩
      · rw [show p + (bn + 1) = p + 1 + bn by omega, Nat.add_sub_add_right]
        exact htail

private theorem watchSliceOk_prepend_bins {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {n p rem : Nat},
      (∀ j < n, ∃ w0, wstk'[p + j]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      Spec.Dense.WatchSliceOk F_cur cv alen ar wstk' lit (p + n) rem →
      Spec.Dense.WatchSliceOk F_cur cv alen ar wstk' lit p (rem + n) := by
  intro n
  induction n with
  | zero => intro p rem _ hsl; simpa using hsl
  | succ n ih =>
    intro p rem hbins hsl
    obtain ⟨w0, hw0, hnf, hne, hlt, hent⟩ := hbins 0 (Nat.zero_lt_succ _)
    have hsl' := ih (p := p + 1) (rem := rem)
      (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbins (j + 1) (by omega))
      (by rw [← show p + (n + 1) = p + 1 + n by omega]; exact hsl)
    rw [show rem + (n + 1) = rem + n + 1 by omega]
    exact .bin (by simpa using hw0) hnf hne hlt hent hsl'

private theorem arenaWatchLargePairs_drop_binPrefix {wstk : List (BitVec 32)} :
    ∀ {bn p rem : Nat}, bn ≤ rem →
      (∀ j < bn, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      Spec.Arena.arenaWatchLargePairs wstk p rem =
        Spec.Arena.arenaWatchLargePairs wstk (p + bn) (rem - bn)
  | 0, _, _, _, _ => by simp
  | bn + 1, p, rem + 1, hle, hbin => by
    have hp0 := hbin 0 (Nat.zero_lt_succ bn)
    simp only [Nat.add_zero] at hp0
    have hlhs : Spec.Arena.arenaWatchLargePairs wstk p (rem + 1) =
        Spec.Arena.arenaWatchLargePairs wstk (p + 1) rem := by
      cases rem <;> simp [Spec.Arena.arenaWatchLargePairs, hp0]
    rw [hlhs]
    have ih := arenaWatchLargePairs_drop_binPrefix (wstk := wstk) (bn := bn) (p := p + 1)
      (rem := rem) (by omega) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hbin (j + 1) (by omega))
    rw [show p + (bn + 1) = (p + 1) + bn by omega,
      show rem + 1 - (bn + 1) = rem - bn by omega]
    exact ih

public theorem dense_sortBinaryWatches_le :
    Proofs.Dense.sortBinaryWatchesSpec.Le Spec.Watch.sortBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hl0, hdw, hnodup, hll, hdm, hm, hQ⟩
  have hsub : Spec.Watch.watchBaseArrs ⊆ Spec.Dense.resumeSparseArrs := by decide
  have hm0 := arrSet_carve_mem hsub Spec.Dense.resumeSparseArrs_nodup watchBaseArrs_nodup hp h vs
    (by simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm)
  have hwhb : Spec.Watch.WatchHdrBounds h :=
    { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt
      cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le }
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk :=
    Proofs.Dense.modeWatchesInv_layout hl0.watches
  refine ⟨h, vs,
    ArrSet h (Spec.Dense.resumeSparseArrs.filter (· ∉ Spec.Watch.watchBaseArrs)) vs ⋆ R,
    hwhb, arrLensOk_sub hsub hlen, hlay, hm0, ?_⟩
  intro wstk' m' _ hlen_w hlay' hsort hm'
  let vs' := { vs with watch_stk := wstk' }
  have hm2 := arrSet_merge_mem hsub Spec.Dense.resumeSparseArrs_nodup watchBaseArrs_nodup hp
    (h := h) (h' := h) rfl hm'
  have hpatch : patchArr Spec.Watch.watchBaseArrs (vs.set .watch_stk wstk') vs = vs' := by
    apply ArrVals.ext; intro a
    by_cases ha : a ∈ Spec.Watch.watchBaseArrs
    · rw [patchArr_mem ha]
      cases a <;> first | rfl | exact absurd ha (by decide)
    · rw [patchArr_not_mem ha]
      cases a <;> first | rfl | exact absurd (by decide) ha
  rw [hpatch] at hm2
  have hmw0 := hl0.watches
  simp only [Spec.Dense.ModeWatchesInv, hdm, ↓reduceIte] at hmw0
  have hmw' : Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    simp only [Spec.Dense.ModeWatchesInv, hdm, ↓reduceIte]
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨bn, hbn, hpref, htail⟩ := hsort l hl
    have ⟨hbins, hsl_tail⟩ := watchSliceOk_binPrefix hbn
      (fun j hj => (hpref j hj).1) (hmw0.slices l hl)
    have hsl_tail' := watchSliceOk_of_defrag (wstk' := wstk') hsl_tail fun k hk => by
      rw [Nat.add_assoc]
      exact htail (bn + k) (by omega) (by omega)
    rw [← Nat.sub_add_cancel hbn]
    refine watchSliceOk_prepend_bins (fun j hj => ?_) hsl_tail'
    obtain ⟨k, hk, heq⟩ := (hpref j hj).2
    obtain ⟨w0, hw0, hprops⟩ := hbins k hk
    exact ⟨w0, heq.trans hw0, hprops⟩
  have hl0' : Spec.Dense.Level0WitnessInv F0 F_cur h vs' := { hl0 with watches := hmw' }
  have hdw' : DenseWatchLargeOk h vs' := by
    intro hdm' l hl
    obtain ⟨bn, hbn, hpref, htail⟩ := hsort l hl
    have hbin_new : ∀ j < bn,
        (wstk'[watchOff vs.watch_vec l + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := fun j hj => by
      obtain ⟨k, hk, heq⟩ := (hpref j hj).2
      rw [heq]
      exact (hpref k hk).1
    have hp_eq : Spec.Arena.arenaWatchLargePairs wstk'
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) =
        Spec.Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) := by
      rw [arenaWatchLargePairs_drop_binPrefix hbn hbin_new,
        arenaWatchLargePairs_drop_binPrefix hbn (fun j hj => (hpref j hj).1)]
      exact Proofs.Dense.arenaWatchLargePairs_congr fun k hk => by
        rw [Nat.add_assoc]
        exact htail (bn + k) (by omega) (by omega)
    simpa only [vs', hp_eq] using hdw hdm' l hl
  refine hQ wstk' m' hlen_w hl0' hdw' ?_
  simpa only [Proofs.Dense.denseEmpFrame, sep_emp, sep_assoc] using hm2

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
      arena_len := rfl, wlen := rfl, fuel := rfl, dense_mode := rfl
      watch_vec := hunown .watch_vec (by decide), watch_stk := hunown .watch_stk (by decide)
      arena_refs := by rw [har]; rfl
      arena_tail := fun _ _ => by rw [har] }
  refine hQ ok h' vs' m' hdpf hb' hlen' hcw' hcl0' har (hfail hlit) ?_
  dsimp only [Proofs.Dense.denseEmpFrame]
  simpa only [sep_emp, sep_assoc] using hm'

public theorem dense_litRank_le :
    Proofs.Dense.litRankSpec.Le Spec.Collect.collectLitRankSpec := by
  rintro ⟨vals_ptr, lvl_ptr, l, ⟨⟩⟩ m Q X ⟨vals, lvl, R, h1, h2, hm, hQ⟩
  exact ⟨vals, lvl, R, h1, h2, hm, hQ⟩

public theorem dense_pushWatchImpl_le :
    Proofs.Dense.pushWatchSpec.Le Spec.Watch.pushWatchImplSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, wsort, R, hmx, hwc, hcv, hwl, hwvl, hwsl, hso, hlay, h1, h2, hm, hQ⟩
  let vs : Spec.ArrVals :=
    { Spec.ArrVals.empty with watch_vec := wvec, watch_stk := wstk, wsort := wsort }
  have hwhb : Spec.Watch.WatchHdrBounds h :=
    { max_vars_lt := hmx, wcap_lt := hwc, cur_vars_le := hcv, wlen_le := hwl }
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.watchPushArrs vs := fun a ha => by
    simp only [Spec.Watch.watchPushArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · simp only [vs, Spec.Dense.expectedArrLen, Spec.ArrVals.get]; exact hwvl
    · simp only [vs, Spec.Dense.expectedArrLen, Spec.ArrVals.get]; exact hwsl
    · simp only [vs, Spec.Dense.expectedArrLen, Spec.ArrVals.get]; exact hso
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Watch.watchPushArrs vs ⋆ R) m := by
    simpa only [Spec.ArrSet, Spec.Watch.watchPushArrs, List.map, Spec.ArrSet.sepL, Spec.arrAtom,
      sep_emp, sep_assoc, vs] using hm
  refine ⟨h, vs, R, hwhb, hlen, hlay, h1, h2, hm0, ?_⟩
  intro ok wvec' wstk' wsort' wlen' wu' m' h' vs' hwhb' hlen' hlay' hother htrue hfalse hm'
  exact hQ ok wlen' wu' wvec' wstk' wsort' m' ⟨hwhb'.wlen_le, hlen' .watch_vec (by decide),
    hlen' .watch_stk (by decide), hlen' .wsort (by decide), hlay', hother, htrue,
    fun hf => (hfalse hf).1⟩ (by
      simpa only [Spec.ArrSet, Spec.Watch.watchPushArrs, List.map, Spec.ArrSet.sepL, Spec.arrAtom,
        Spec.Watch.pushWatchHdr, Spec.FullHdr.set_wlen, Spec.FullHdr.set_wusable,
        Spec.ArrVals.set, sep_emp, sep_assoc, h', vs'] using hm')

end LeanQbe.T.Examples.Kissat.Proofs.Full
