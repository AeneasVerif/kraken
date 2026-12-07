/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_search_propagate
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_beyond_conflicts
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_flush_trail
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Part1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic

/-!
# `PropSearch` Bridge Adapters (`Proofs.Full.AdaptersPropSearch`)

Closes all `12` remaining `PropSearch`-producer edges (`11` rows of
`Proofs.FullLeaf.propSearchBridgeDeps` plus `("kissat_search_propagate",
Proofs.Search.searchPropagateSpec)` in `Proofs.Search.deps`) against the canonical
`Spec.PropSearch.*` contracts (`set_option framecalc.check true`, `0` hub imports (R9),
`0` `Proof.*` imports, `0` `public section`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open scoped LeanQbe.T.FC

/-! ## 1. Shared `PropSearch` Bridge Helpers -/

private theorem propSearchArrs_nodup : Spec.PropSearch.propSearchArrs.Nodup := by decide
private theorem flushTrailArrs_nodup : Spec.PropSearch.flushTrailArrs.Nodup := by decide

private theorem propSearchHdrBounds_of_dense {h : FullHdr} (hd : DenseHdrBounds h)
    (hdl : h.delayed_cap.toNat < dimacsBound) :
    Spec.PropSearch.PropSearchHdrBounds h :=
  ⟨hd, by unfold dimacsBound at hdl ⊢; omega⟩

private theorem propSearchHdrBounds_of_dense2 {h : FullHdr} (hd : DenseHdrBounds h)
    (hdl : h.delayed_cap.toNat < 2 * dimacsBound) :
    Spec.PropSearch.PropSearchHdrBounds h :=
  ⟨hd, hdl⟩

private theorem cw_congr_arrs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (hwv : vs'.watch_vec = vs.watch_vec)
    (har : vs'.arena = vs.arena) (hws : vs'.watch_stk = vs.watch_stk)
    (hw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs' :=
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    arena := har ▸ hw.arena, watches := har ▸ hwv ▸ hws ▸ hw.watches
    cur_level_le := hw.cur_level_le, trail_lits_lt := htr ▸ hw.trail_lits_lt
    trail_vars_nodup := htr ▸ hw.trail_vars_nodup, vals_domain := hva ▸ hw.vals_domain
    vals_neg_iff := hva ▸ hw.vals_neg_iff
    trail_vals_true := htr ▸ hva ▸ hw.trail_vals_true
    vals_pos_on_trail := hva ▸ hlv ▸ htr ▸ hw.vals_pos_on_trail
    vals_lvl_le := hva ▸ hlv ▸ hw.vals_lvl_le, dec_earliest := htr ▸ hlv ▸ hrs ▸ hw.dec_earliest
    levels_inhabited := htr ▸ hlv ▸ hw.levels_inhabited
    vals_level0_sound := hva ▸ hlv ▸ hw.vals_level0_sound, trail_pos_inv :=
      htr ▸ htp ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva ▸ hlv ▸ hrs ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft ▸ hw.frame_trail_lt, frame_trail_mono := hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft ▸ hlv ▸ htr ▸ hw.frame_trail_before_lt
    reason_inv := by rw [hrs, htr, hlv, har, hva]; exact hw.reason_inv
    reason_lit_mem := by rw [hrs, htr, har]; exact hw.reason_lit_mem
    srch_ok := by rw [har]; exact hw.srch_ok }

private theorem propConflict_to_learn {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hcf : Spec.PropSearch.PropConflictOkW F_cur h vs) :
    Spec.Learn.LearnConflictOkW F_cur h vs := by
  rcases hcf.type_ok with h1 | h2
  · exact Or.inl ⟨h1, hcf.bin h1⟩
  · refine Or.inr ⟨h2, ?_, (hcf.large h2).2.2.1, (hcf.large h2).2.2.2.2⟩
    rw [Proofs.Search.reduce_arenaClauseRefs_eq_dense]; exact (hcf.large h2).2.1

private theorem level0_unsat_of_propConflict {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) (hcf : Spec.PropSearch.PropConflictOkW F_cur h vs) :
    F0.Unsat := by
  apply hw.ext_sound.2
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hfalse : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0xFF#8 → ¬(cnfClause [l]).Sat α := by
    intro l hl hval hsl
    have h1 := (hw.vals_neg_iff l hl).mp hval
    have hlt1 : l ^^^ 1 < 2 * h.cur_vars.toNat := by
      have hv := litVar_litNeg l; dsimp only [Ref.litVar, Ref.litNeg] at hv; omega
    have hlvl0 : (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by
      have := hw.vals_lvl_le (l ^^^ 1) hlt1 h1; omega
    have hent := hw.vals_level0_sound (l ^^^ 1) hlt1 h1 hlvl0
    rw [CNF.entails_clause_def] at hent
    have h1s := hent α hsat
    have h1 := (sat_cnfClause_singleton α (l ^^^ 1)).mp h1s
    have h2 := (sat_cnfClause_singleton α l).mp hsl
    have hv : litVar (l ^^^ 1) = litVar l := litVar_litNeg l
    have hs : litSign (l ^^^ 1) = !(litSign l) := litSign_litNeg l
    rw [hv, hs, Bool.not_not] at h1; simp [h1] at h2
  rcases hcf.type_ok with hc1 | hc2
  · obtain ⟨hl0_lt, hl1_lt, hv0, hv1, hent⟩ := hcf.bin hc1
    rw [CNF.entails_clause_def] at hent
    have hcl := hent α hsat; rw [clause_sat_cnfClause_iff] at hcl
    rcases hcl with ⟨l, hlmem, hlsat⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlmem
    rcases hlmem with rfl | rfl
    · exact hfalse _ hl0_lt hv0 ((sat_cnfClause_singleton α _).mpr hlsat)
    · exact hfalse _ hl1_lt hv1 ((sat_cnfClause_singleton α _).mpr hlsat)
  · obtain ⟨_, href, hng, _, hvs⟩ := hcf.large hc2
    have hent := hw.arena.entails h.confl_ref.toNat href hng
    rw [CNF.entails_clause_def] at hent
    have hcl := hent α hsat; rw [clause_sat_cnfClause_iff] at hcl
    obtain ⟨l, hlmem, hlsat⟩ := hcl
    exact hfalse l (hw.arena.lits_lt h.confl_ref.toNat href hng l hlmem)
      (hvs l hlmem) ((sat_cnfClause_singleton α l).mpr hlsat)

private theorem arenaPermEq_pres_lastLearned {alen : Nat} {ar ar' ll : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hll : LastLearnedWf alen ar ll) :
    LastLearnedWf alen ar' ll := fun i hi => by
  rw [hperm.1]; exact hll i hi

private theorem propTrailExt_congr_arrs {h h' : FullHdr} {vs vs_p vs' : ArrVals}
    (hva : vs'.values = vs_p.values) (hlv : vs'.level = vs_p.level)
    (htr : vs'.trail = vs_p.trail) (htp : vs'.trail_pos = vs_p.trail_pos)
    (hte : Spec.PropSearch.PropTrailExt h h' vs vs_p) :
    Spec.PropSearch.PropTrailExt h h' vs vs' :=
  { trail_end_ge := hte.trail_end_ge
    trail_pres := fun i hi => by rw [htr]; exact hte.trail_pres i hi
    values_pres := fun l hl hv => by rw [hva]; exact hte.values_pres l hl hv
    level_pres := fun i hi => by rw [hlv]; exact hte.level_pres i hi
    trail_pos_pres := fun i hi => by rw [htp]; exact hte.trail_pos_pres i hi }

private theorem propSearch_core_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.PropSearch.propSearchArrs ⊆ as)
    {hp : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    (hm6 : M6Geom hp ext) (hb : Spec.PropSearch.PropSearchHdrBounds h) (hl : ArrLensOk h as vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (har_nd : ArenaVarsNodup h.arena_len.toNat vs.arena) (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆ R) m)
    (hpost : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
      (vs' : ArrVals) (m' : Mem 64),
      Spec.PropSearch.SearchPropPost true false 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r →
      ArrLensOk h' as vs' →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆ R) m' →
      Q (r, ()) m') :
    Spec.PropSearch.searchPropagateSpec (hp, ()) m Q X := by
  have hm_in : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hm0 := arrSet_carve_mem hsub hnd propSearchArrs_nodup hp h vs hm_in
  have hm1 : (Spec.PropSearch.PropSearchM6Mem hp h ext vs ⋆
      (ArrSet h (as.filter (· ∉ Spec.PropSearch.propSearchArrs)) vs ⋆ R)) m := by
    unfold Spec.PropSearch.PropSearchM6Mem; exact sep_cast hm0 (by ac_rfl)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (as.filter (· ∉ Spec.PropSearch.propSearchArrs)) vs ⋆ R,
    hm6, hb, arrLensOk_sub hsub hl, hw, fun _ => hwat, har_nd, hdm, hm1, ?_⟩
  intro r h' ext' vs_p m' sp_fn _ hm'
  have sp := sp_fn hwat
  unfold Spec.PropSearch.PropSearchM6Mem at hm'
  have hm2 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.PropSearch.propSearchArrs vs_p) ⋆
      (ArrSet h (as.filter (· ∉ Spec.PropSearch.propSearchArrs)) vs ⋆
        (array64 (hp - 2304#64) ext' ⋆ R))) m' :=
    sep_cast hm' (by ac_rfl)
  let vs' := patchArr Spec.PropSearch.propSearchArrs vs_p vs
  have hun : ∀ a ∉ Spec.PropSearch.propSearchArrs, vs' a = vs a := fun _ ha => patchArr_not_mem ha
  have hin : ∀ a ∈ Spec.PropSearch.propSearchArrs, vs' a = vs_p a := fun _ ha => patchArr_mem ha
  have hm_eq : ArrSet h' Spec.PropSearch.propSearchArrs vs' =
      ArrSet h' Spec.PropSearch.propSearchArrs vs_p :=
    ArrSet.congr_vals fun a ha => patchArr_mem ha
  have hm3 := arrSet_merge_eq hsub hnd propSearchArrs_nodup hp (h := h) (h' := h')
    sp.hdr.cfg hun (by rw [hm_eq]; exact hm2)
  have hl' := arrLensOk_patch sp.hdr.cfg sp.lens hl
  have e_va : vs'.values = vs_p.values := hin .values (by decide)
  have e_lv : vs'.level = vs_p.level := hin .level (by decide)
  have e_rs : vs'.reason = vs_p.reason := hin .reason (by decide)
  have e_tr : vs'.trail = vs_p.trail := hin .trail (by decide)
  have e_tp : vs'.trail_pos = vs_p.trail_pos := hin .trail_pos (by decide)
  have e_ft_vs : vs'.frame_trail = vs.frame_trail := hun .frame_trail (by decide)
  have e_ft : vs'.frame_trail = vs_p.frame_trail :=
    e_ft_vs.trans (sp.unowned .frame_trail (by decide)).symm
  have e_wv : vs'.watch_vec = vs_p.watch_vec := hin .watch_vec (by decide)
  have e_ar : vs'.arena = vs_p.arena := hin .arena (by decide)
  have e_ws : vs'.watch_stk = vs_p.watch_stk := hin .watch_stk (by decide)
  have e_dl : vs'.delayed = vs_p.delayed := hin .delayed (by decide)
  have e_gu : vs'.glue_used = vs_p.glue_used := hin .glue_used (by decide)
  have hcw' := cw_congr_arrs e_va e_lv e_rs e_tr e_tp e_ft e_wv e_ar e_ws sp.core
  have hwat' := Proofs.Dense.denseWatchLargeOk_congr sp.watch_ok rfl rfl rfl rfl e_ar e_wv e_ws
  have sp' :
      Spec.PropSearch.SearchPropPost true false 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r :=
    { m6 := sp.m6, ext_step := sp.ext_step, hdr := sp.hdr, bounds := sp.bounds
      lens := arrLensOk_sub hsub hl', unowned := hun
      glue_used_23_eq := by rw [e_gu]; exact sp.glue_used_23_eq
      core := hcw', watch_ok := hwat'
      nodup := by rw [e_ar]; exact sp.nodup
      arena_perm := by rw [e_ar]; exact sp.arena_perm
      values_pres := fun l hl hv => by rw [e_va]; exact sp.values_pres l hl hv
      level_pres_vals := fun l hl hv => by rw [e_lv]; exact sp.level_pres_vals l hl hv
      trail_ext := fun hnf => propTrailExt_congr_arrs e_va e_lv e_tr e_tp (sp.trail_ext hnf)
      rsns_pres := fun hnf i hi => by rw [e_rs]; exact sp.rsns_pres hnf i hi
      delayed_zero := fun hz => by rw [e_dl]; exact sp.delayed_zero hz
      fuel_le := sp.fuel_le, ret_cases := sp.ret_cases, confl_beyond := sp.confl_beyond
      on_0 := fun hr0 => by
        obtain ⟨hp_e, hfl_e, ho_e, hfu_e⟩ := sp.on_0 hr0
        refine ⟨hp_e, fun hbf => ?_, ho_e, hfu_e⟩
        obtain ⟨hc1, hc2⟩ := hfl_e hbf
        refine ⟨fun hca => ?_, hc2⟩
        rcases hc1 hca with ⟨hu, hz | ⟨hct, hte0, hrs0⟩⟩
        · exact ⟨hu, Or.inl hz⟩
        · exact ⟨hu, Or.inr ⟨hct, propTrailExt_congr_arrs e_va e_lv e_tr e_tp hte0,
            fun i hi => by rw [e_rs]; exact hrs0 i hi⟩⟩
      on_1 := fun hbf hr1 => by
        obtain ⟨hfl, hoom, hcf, href, hte1, hrs1⟩ := sp.on_1 hbf hr1
        refine ⟨hfl, hoom, ?_, href, propTrailExt_congr_arrs e_va e_lv e_tr e_tp hte1,
          fun i hi => by rw [e_rs]; exact hrs1 i hi⟩
        exact ⟨hcf.type_ok,
          fun hc1 => by have := hcf.bin hc1; rw [e_va]; exact this,
          fun hc2 => by have := hcf.large hc2; rw [e_ar, e_va]; exact this⟩
      on_2 := sp.on_2
      noop := fun hpr hnf => by
        obtain ⟨hr0, rfl, rfl, hveq⟩ := sp.noop hpr hnf
        refine ⟨hr0, rfl, rfl, ?_⟩
        change patchArr Spec.PropSearch.propSearchArrs vs_p vs = vs
        rw [hveq]; exact patchArr_eq fun _ _ => rfl
      noop_flush := fun hcf hcl hpb hpr huf => by
        obtain ⟨hr0, rfl, hveq, hhdr⟩ := sp.noop_flush hcf hcl hpb hpr huf
        refine ⟨hr0, rfl, ?_, hhdr⟩
        change patchArr Spec.PropSearch.propSearchArrs vs_p vs = vs
        rw [hveq]; exact patchArr_eq fun _ _ => rfl
      no_large_pres := fun hnol l hl => by rw [e_ws, e_wv]; exact sp.no_large_pres hnol l hl
      on_2_trail := fun hr2 => by
        obtain ⟨hte2, hrs2⟩ := sp.on_2_trail hr2
        exact ⟨propTrailExt_congr_arrs e_va e_lv e_tr e_tp hte2,
          fun i hi => by rw [e_rs]; exact hrs2 i hi⟩ }
  have hm3_out : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆ R) m' :=
    sep_cast hm3 (by ac_rfl)
  exact hpost r h' ext' vs' m' sp' hl' hm3_out

private theorem propSearch_core_oom_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.PropSearch.propSearchArrs ⊆ as)
    {hp : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    (hm6 : M6Geom hp ext) (hb : Spec.PropSearch.PropSearchHdrBounds h) (hl : ArrLensOk h as vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hwat : h.oom = 0#64 → DenseWatchLargeOk h vs)
    (har_nd : ArenaVarsNodup h.arena_len.toNat vs.arena) (hdm : h.dense_mode = 0#64)
    (hcl0 : h.cur_level = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆ R) m)
    (hpost : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
      (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → Spec.PropSearch.M6ExtStep h ext ext' →
      Spec.PropSearch.PropSearchHdrPres h h' → Spec.PropSearch.PropSearchHdrBounds h' →
      ArrLensOk h' as vs' → (∀ a ∉ Spec.PropSearch.propSearchArrs, vs' a = vs a) →
      vs'.glue_used[23]? = vs.glue_used[23]? → CoreWitnessInv F0 F_cur h' vs' →
      (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
      h'.fuel.toNat ≤ h.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
      (r = 1#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆ R) m' →
      Q (r, ()) m') :
    Spec.PropSearch.searchPropagateSpec (hp, ()) m Q X := by
  have hm_in : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hm0 := arrSet_carve_mem hsub hnd propSearchArrs_nodup hp h vs hm_in
  have hm1 : (Spec.PropSearch.PropSearchM6Mem hp h ext vs ⋆
      (ArrSet h (as.filter (· ∉ Spec.PropSearch.propSearchArrs)) vs ⋆ R)) m := by
    unfold Spec.PropSearch.PropSearchM6Mem; exact sep_cast hm0 (by ac_rfl)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (as.filter (· ∉ Spec.PropSearch.propSearchArrs)) vs ⋆ R,
    hm6, hb, arrLensOk_sub hsub hl, hw, hwat, har_nd, hdm, hm1, ?_⟩
  intro r h' ext' vs_p m' sp_fn oom_fn hm'
  unfold Spec.PropSearch.PropSearchM6Mem at hm'
  have hm2 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.PropSearch.propSearchArrs vs_p) ⋆
      (ArrSet h (as.filter (· ∉ Spec.PropSearch.propSearchArrs)) vs ⋆
        (array64 (hp - 2304#64) ext' ⋆ R))) m' :=
    sep_cast hm' (by ac_rfl)
  let vs' := patchArr Spec.PropSearch.propSearchArrs vs_p vs
  have hun : ∀ a ∉ Spec.PropSearch.propSearchArrs, vs' a = vs a := fun _ ha => patchArr_not_mem ha
  have hin : ∀ a ∈ Spec.PropSearch.propSearchArrs, vs' a = vs_p a := fun _ ha => patchArr_mem ha
  have hm_eq : ArrSet h' Spec.PropSearch.propSearchArrs vs' =
      ArrSet h' Spec.PropSearch.propSearchArrs vs_p :=
    ArrSet.congr_vals fun a ha => patchArr_mem ha
  have e_va : vs'.values = vs_p.values := hin .values (by decide)
  have e_lv : vs'.level = vs_p.level := hin .level (by decide)
  have e_rs : vs'.reason = vs_p.reason := hin .reason (by decide)
  have e_tr : vs'.trail = vs_p.trail := hin .trail (by decide)
  have e_tp : vs'.trail_pos = vs_p.trail_pos := hin .trail_pos (by decide)
  have e_wv : vs'.watch_vec = vs_p.watch_vec := hin .watch_vec (by decide)
  have e_ar : vs'.arena = vs_p.arena := hin .arena (by decide)
  have e_ws : vs'.watch_stk = vs_p.watch_stk := hin .watch_stk (by decide)
  have e_gu : vs'.glue_used = vs_p.glue_used := hin .glue_used (by decide)
  by_cases hoom_z : h.oom = 0#64
  · have sp := sp_fn (hwat hoom_z)
    have hm3 := arrSet_merge_eq hsub hnd propSearchArrs_nodup hp (h := h) (h' := h')
      sp.hdr.cfg hun (by rw [hm_eq]; exact hm2)
    have hl' := arrLensOk_patch sp.hdr.cfg sp.lens hl
    have e_ft : vs'.frame_trail = vs_p.frame_trail :=
      (hun .frame_trail (by decide)).trans (sp.unowned .frame_trail (by decide)).symm
    have hcw' := cw_congr_arrs e_va e_lv e_rs e_tr e_tp e_ft e_wv e_ar e_ws sp.core
    have hwat' := Proofs.Dense.denseWatchLargeOk_congr sp.watch_ok rfl rfl rfl rfl e_ar e_wv e_ws
    have huns : r = 1#64 → F0.Unsat := fun hr1 => by
      have hcf_raw := (sp.on_1 rfl hr1).2.2.1
      have hcf : Spec.PropSearch.PropConflictOkW F_cur h' vs' :=
        ⟨hcf_raw.type_ok,
          fun hc1 => by have := hcf_raw.bin hc1; rwa [e_va],
          fun hc2 => by have := hcf_raw.large hc2; rwa [e_ar, e_va]⟩
      exact level0_unsat_of_propConflict hcw' (sp.hdr.cur_level.trans hcl0) hcf
    exact hpost r h' ext' vs' m' sp.m6 sp.ext_step sp.hdr sp.bounds hl' hun
      (by rw [e_gu]; exact sp.glue_used_23_eq) hcw' (fun _ => hwat')
      (by rw [e_ar]; exact sp.nodup) (by rw [e_ar]; exact sp.arena_perm)
      sp.fuel_le sp.ret_cases huns (sep_cast hm3 (by ac_rfl))
  · have osp := oom_fn hoom_z
    have hm3 := arrSet_merge_eq hsub hnd propSearchArrs_nodup hp (h := h) (h' := h')
      osp.hdr.cfg hun (by rw [hm_eq]; exact hm2)
    have hl' := arrLensOk_patch osp.hdr.cfg osp.lens hl
    have e_ft : vs'.frame_trail = vs_p.frame_trail :=
      (hun .frame_trail (by decide)).trans (osp.unowned .frame_trail (by decide)).symm
    have hcw' := cw_congr_arrs e_va e_lv e_rs e_tr e_tp e_ft e_wv e_ar e_ws osp.core
    exact hpost r h' ext' vs' m' osp.m6 osp.ext_step osp.hdr osp.bounds hl' hun
      (by rw [e_gu]; exact osp.glue_used_23_eq) hcw'
      (fun h0 => absurd h0 osp.oom_nz) (by rw [e_ar]; exact osp.nodup)
      (by rw [e_ar]; exact osp.arena_perm) osp.fuel_le osp.ret_cases
      (fun hr1 => absurd hr1 osp.r_ne_1) (sep_cast hm3 (by ac_rfl))

private theorem flushTrail_core_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.PropSearch.flushTrailArrs ⊆ as)
    {hp : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    (hm6 : M6Geom hp ext) (hb : Spec.PropSearch.PropSearchHdrBounds h) (hl : ArrLensOk h as vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (har_nd : ArenaVarsNodup h.arena_len.toNat vs.arena) (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆ R) m)
    (hpost : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
      (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → Spec.PropSearch.M6ExtStep h ext ext' →
      Spec.PropSearch.FlushTrailHdrPres h h' → Spec.PropSearch.PropSearchHdrBounds h' →
      ArrLensOk h' as vs' → (∀ a ∉ Spec.PropSearch.flushTrailArrs, vs' a = vs a) →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.cur_level.toNat ≤ h.cur_level.toNat →
      h'.fuel.toNat ≤ h.fuel.toNat → (r = 20#64 → F0.Unsat) →
      (r = 1#64 → h'.cur_level = 0#64 ∧ h'.trail_end = 0#64 ∧ h'.propagated = 0#64 ∧
        h'.unflushed = 0#64 ∧ h'.inconsistent = 0#64) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆ R) m' →
      Q (r, ()) m') :
    Spec.PropSearch.flushTrailSpec (hp, ()) m Q X := by
  have hm_in : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hm0 := arrSet_carve_mem hsub hnd flushTrailArrs_nodup hp h vs hm_in
  have hm1 : (Spec.PropSearch.FlushTrailM6Mem hp h ext vs ⋆
      (ArrSet h (as.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆ R)) m := by
    unfold Spec.PropSearch.FlushTrailM6Mem; exact sep_cast hm0 (by ac_rfl)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (as.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆ R,
    hm6, hb, arrLensOk_sub hsub hl, hw, fun _ => hwat, har_nd, hdm, hm1, ?_⟩
  intro r h' ext' vs_f m' hm6' hstep hfp hb' hl_f _ hgu23 hcw_ex _ _ hdw' hnd' hperm hr hcl hfl
    _ _ _ h20 _ h1 hm'
  unfold Spec.PropSearch.FlushTrailM6Mem at hm'
  have hm2 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.PropSearch.flushTrailArrs vs_f) ⋆
      (ArrSet h (as.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆
        (array64 (hp - 2304#64) ext' ⋆ R))) m' :=
    sep_cast hm' (by ac_rfl)
  let vs' := patchArr Spec.PropSearch.flushTrailArrs vs_f vs
  have hun : ∀ a ∉ Spec.PropSearch.flushTrailArrs, vs' a = vs a := fun _ ha => patchArr_not_mem ha
  have hin : ∀ a ∈ Spec.PropSearch.flushTrailArrs, vs' a = vs_f a := fun _ ha => patchArr_mem ha
  have hm_eq : ArrSet h' Spec.PropSearch.flushTrailArrs vs' =
      ArrSet h' Spec.PropSearch.flushTrailArrs vs_f :=
    ArrSet.congr_vals fun a ha => patchArr_mem ha
  have hm3 := arrSet_merge_eq hsub hnd flushTrailArrs_nodup hp (h := h) (h' := h')
    hfp.cfg hun (by rw [hm_eq]; exact hm2)
  have hl' := arrLensOk_patch hfp.cfg hl_f hl
  have e_ar : vs'.arena = vs_f.arena := hin .arena (by decide)
  have e_wv : vs'.watch_vec = vs_f.watch_vec := hin .watch_vec (by decide)
  have e_ws : vs'.watch_stk = vs_f.watch_stk := hin .watch_stk (by decide)
  have hgu23' : vs'.glue_used[23]? = vs.glue_used[23]? := by
    change (vs' .glue_used)[23]? = (vs .glue_used)[23]?
    by_cases hg : .glue_used ∈ Spec.PropSearch.flushTrailArrs
    · rw [hin .glue_used hg]; exact hgu23
    · rw [hun .glue_used hg]
  have hcw' : ∃ F_cur', CoreWitnessInv F0 F_cur' h' vs' := by
    obtain ⟨Fc', hw'⟩ := hcw_ex
    exact ⟨Fc', cw_congr_arrs (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) e_wv e_ar e_ws hw'⟩
  have hwat' := Proofs.Dense.denseWatchLargeOk_congr (hdw'.1 hwat) rfl rfl rfl rfl e_ar e_wv e_ws
  have hm3_out : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆ R) m' :=
    sep_cast hm3 (by ac_rfl)
  exact hpost r h' ext' vs' m' hm6' hstep hfp hb' hl' hun hgu23' hcw' hwat'
    (by rw [e_ar]; exact hnd') (by rw [e_ar]; exact hperm) hr hcl hfl
    (fun h20eq => (h20 h20eq).1)
    (fun h1eq => let ⟨hc, ht, hp_0, _, hu, hi, _, _, _⟩ := h1 h1eq; ⟨hc, ht, hp_0, hu, hi⟩)
    hm3_out

/-! ## 2. All `11` `FullLeaf.propSearchBridgeDeps` Adapters -/

/-- `1`: `Parse` call to `kissat_search_propagate`. -/
public theorem parse_searchPropagate_le :
    Proofs.Parse.searchPropagateParseSpec.Le Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hw, hwat, har_nd, hcl0, hdm, hprb, hm, hQ⟩
  dsimp only [Spec.Parse.ParseM6Mem, Proofs.Parse.parseEmpFrame] at hm
  have hm_c : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h Spec.Parse.parseArrs vs ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  refine propSearch_core_le (R := R) (by decide) (by decide) hm6
    (propSearchHdrBounds_of_dense hb.dense hb.delayed_cap_lt) hl hw hwat har_nd hdm hm_c ?_
  intro r h' ext' vs' m' sp hl' hm'
  have hcfg := sp.hdr.cfg
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcfg
  have hnc : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hcfg
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have htmp : h'.tmp_len = h.tmp_len := by rw [sp.hdr.exact_eq]; rfl
  have hext_len : h'.extend_len = h.extend_len := by rw [sp.hdr.exact_eq]; rfl
  have hb' : Spec.Parse.ParseHdrBounds h' :=
    { dense := sp.bounds.dense
      mv_lt := hmv ▸ hb.mv_lt, mv_le_max := hmv ▸ hmx ▸ hb.mv_le_max
      nc_lt := hnc ▸ hb.nc_lt, delayed_cap_lt := hdl ▸ hb.delayed_cap_lt
      extend_cap_lt := hec ▸ hb.extend_cap_lt
      extend_len_le := by rw [hext_len, hec]; exact hb.extend_len_le
      tmp_len_le := by rw [htmp, hmx]; exact hb.tmp_len_le }
  have hhdr_l : h' = Proofs.Parse.propSearchHdr h h'.unassigned h'.unflushed h'.wlen h'.wusable
      h'.fuel h'.confl_type h'.confl_ref h'.confl_lit0 h'.confl_lit1 h'.oom h'.trail_end
      h'.propagated h'.search_ticks h'.q_search_idx h'.q_search_stamp h'.q_first h'.q_last
      h'.heap_len := sp.hdr.exact_eq
  have hvs_eq :
      { vs with
        values := vs'.values, flags := vs'.flags, level := vs'.level, reason := vs'.reason
        trail := vs'.trail, trail_pos := vs'.trail_pos, watch_vec := vs'.watch_vec
        arena := vs'.arena, watch_stk := vs'.watch_stk, phases := vs'.phases
        wsort := vs'.wsort, delayed := vs'.delayed
        q_prev := vs'.q_prev, q_next := vs'.q_next, q_stamp := vs'.q_stamp
        heap := vs'.heap, pos := vs'.pos, score := vs'.score, glue_used := vs'.glue_used } =
      vs' := by
    apply ArrVals.ext; intro a
    cases a <;> first | rfl | (apply Eq.symm; apply sp.unowned; decide)
  have h1_unsat : r = 1#64 → h'.oom = 0#64 ∧ F0.Unsat := fun hr1 => by
    obtain ⟨_, hoom, hcf, _⟩ := sp.on_1 rfl hr1
    exact ⟨hoom, level0_unsat_of_propConflict sp.core (sp.hdr.cur_level.trans hcl0) hcf⟩
  have hm'' : (Spec.Parse.ParseM6Mem hp h' ext' vs' ⋆ Proofs.Parse.parseEmpFrame hp h' ⋆ R) m' := by
    dsimp only [Spec.Parse.ParseM6Mem, Proofs.Parse.parseEmpFrame]
    exact sep_cast hm' (by ac_rfl)
  rw [hhdr_l] at hb' hl' sp hm'' h1_unsat
  rw [← hvs_eq] at hl' sp hm''
  exact hQ r ext' h'.unassigned h'.unflushed h'.wlen h'.wusable h'.fuel h'.confl_type
    h'.confl_ref h'.confl_lit0 h'.confl_lit1 h'.oom h'.trail_end h'.propagated h'.search_ticks
    h'.q_search_idx h'.q_search_stamp h'.q_first h'.q_last h'.heap_len
    vs'.values vs'.phases vs'.flags vs'.level vs'.reason vs'.trail vs'.trail_pos
    vs'.watch_vec vs'.arena vs'.watch_stk vs'.wsort vs'.delayed vs'.q_prev vs'.q_next
    vs'.q_stamp vs'.heap vs'.pos vs'.glue_used vs'.score m'
    sp.m6 hb' hl' sp.core sp.watch_ok sp.arena_perm sp.ret_cases
    (fun h0 => let ⟨hp_e, _, ho_e, _⟩ := sp.on_0 h0; ⟨hp_e, ho_e⟩) h1_unsat sp.on_2
    sp.glue_used_23_eq hm''

/-- `2`: `Compact` call to `kissat_flush_trail`. -/
public theorem compact_flushTrail_le :
    Spec.Compact.compactFlushSpec.Le Spec.PropSearch.flushTrailSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hm6, hb, hdl, hl, ⟨F_cur, hw⟩, hdw, har_nd, hdm,
    hm, hQ⟩
  refine flushTrail_core_le Spec.Compact.compactFlushArrs_nodup (by decide) hm6
    (propSearchHdrBounds_of_dense hb hdl) hl hw hdw har_nd hdm hm ?_
  intro r h' ext' vs' m' hm6' hstep hfp hb' hl' _ hgu23 hcw_ex hdw' hnd' hperm hr hcl hfl h20 h1 hm'
  have hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [hfp.arena_len]; exact hperm.1
  exact hQ r h' ext' vs' m' hm6' hstep.toW2aRel hfp.toDenseHdrFrame hb'.dense hl' hcw_ex hdw'
    hnd' (hfp.dense_mode.trans hdm) hrefs hcl hr hfl h20
    (fun h1eq => let ⟨_, ht, hp_0, hu, hi⟩ := h1 h1eq; ⟨hu, hp_0.trans ht.symm, hi, fun _ => ht⟩)
    hgu23 hm'

/-- `3`: `Reduce` call to `kissat_search_propagate`. -/
public theorem reduce_searchPropagate_le :
    Proofs.Reduce.searchPropagateSpec.Le Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hl_ps, rc, hm, hQ⟩
  have hb : Spec.PropSearch.PropSearchHdrBounds h :=
    ⟨⟨hl_ps.max_vars_lt, hl_ps.arena_cap_lt, hl_ps.wcap_lt, hl_ps.cur_vars_le,
      hl_ps.arena_len_le, hl_ps.wlen_le, hl_ps.trail_end_le, hl_ps.propagated_le⟩,
     hl_ps.delayed_cap_lt⟩
  have hl_arr : ArrLensOk h Spec.PropSearch.propSearchArrs vs := fun a ha => by
    cases a <;> first
      | exact absurd ha (by decide)
      | exact hl_ps.values_len | exact hl_ps.flags_len | exact hl_ps.level_len
      | exact hl_ps.reason_len | exact hl_ps.trail_len | exact hl_ps.trail_pos_len
      | exact hl_ps.watch_vec_len | exact hl_ps.arena_len_arr | exact hl_ps.watch_stk_len
      | exact hl_ps.phases_len | exact hl_ps.q_prev_len | exact hl_ps.q_next_len
      | exact hl_ps.q_stamp_len | exact hl_ps.heap_len_arr | exact hl_ps.pos_len
      | exact hl_ps.score_len | exact hl_ps.glue_used_len
      | exact hl_ps.wsort_len | exact hl_ps.delayed_len_arr
  have hcw := Proofs.Search.reduceCore_to_coreWitness rc
  have hwat := Proofs.Search.reduceCore_to_denseWatchLargeOk rc
  have har_nd := Proofs.Search.reduceArenaNodup_to_dense rc.arena_nodup
  have hm0 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h Spec.PropSearch.propSearchArrs vs ⋆ R) m := by
    simpa only [show Spec.PropSearch.propSearchArrs = Proofs.Reduce.propSearchArrays from rfl]
      using hm
  refine propSearch_core_le propSearchArrs_nodup (by decide) hm6 hb hl_arr hcw hwat har_nd
    rc.dense_zero hm0 ?_
  intro r h' ext' vs' m' sp hl' hm'
  have hl_ps' : Proofs.Reduce.PropSearchLengthsOk h' vs' :=
    { max_vars_lt := sp.bounds.dense.max_vars_lt, arena_cap_lt := sp.bounds.dense.arena_cap_lt
      wcap_lt := sp.bounds.dense.wcap_lt, delayed_cap_lt := sp.bounds.delayed_cap_lt
      cur_vars_le := sp.bounds.dense.cur_vars_le, arena_len_le := sp.bounds.dense.arena_len_le
      wlen_le := sp.bounds.dense.wlen_le, trail_end_le := sp.bounds.dense.trail_end_le
      propagated_le := sp.bounds.dense.propagated_le
      values_len := hl' .values (by decide), flags_len := hl' .flags (by decide)
      level_len := hl' .level (by decide), reason_len := hl' .reason (by decide)
      trail_len := hl' .trail (by decide), trail_pos_len := hl' .trail_pos (by decide)
      watch_vec_len := hl' .watch_vec (by decide), arena_len_arr := hl' .arena (by decide)
      watch_stk_len := hl' .watch_stk (by decide), phases_len := hl' .phases (by decide)
      q_prev_len := hl' .q_prev (by decide), q_next_len := hl' .q_next (by decide)
      q_stamp_len := hl' .q_stamp (by decide), heap_len_arr := hl' .heap (by decide)
      pos_len := hl' .pos (by decide), score_len := hl' .score (by decide)
      wsort_len := hl' .wsort (by decide), delayed_len_arr := hl' .delayed (by decide)
      glue_used_len := hl' .glue_used (by decide) }
  have e_ll : vs'.last_learned = vs.last_learned := sp.unowned .last_learned (by decide)
  have hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned := by
    rw [sp.hdr.arena_len, e_ll]
    exact arenaPermEq_pres_lastLearned sp.arena_perm
      (Proofs.Search.reduceLastLearned_to_dense rc.last_learned)
  have hrc' := Proofs.Search.coreWitnessInv_toReduceCore sp.core sp.watch_ok
    (sp.hdr.dense_mode.trans rc.dense_zero) sp.nodup hll'
  have hpost' : Proofs.Reduce.SearchPropPost F0 F_cur hp h h' ext' vs vs' r :=
    { cfg_eq := sp.hdr.cfg, m6 := sp.m6, lengths := hl_ps'
      unowned_eq := fun a ha => sp.unowned a ha, core := hrc', ret_cases := sp.ret_cases
      cur_level_eq := sp.hdr.cur_level, cur_vars_eq := sp.hdr.cur_vars, fuel_le := sp.fuel_le
      values_pres := sp.values_pres
      tmp_len_eq := by rw [sp.hdr.exact_eq]; rfl, probing_eq := sp.hdr.probing
      min_clr_len_eq := by rw [sp.hdr.exact_eq]; rfl
      extend_len_eq := by rw [sp.hdr.exact_eq]; rfl
      on_0 := fun hr0 => let ⟨hp_e, _, ho_e, _⟩ := sp.on_0 hr0; ⟨hp_e, ho_e⟩
      on_1_root := fun hr1 hl0 => level0_unsat_of_propConflict sp.core
        (sp.hdr.cur_level.trans hl0) (sp.on_1 rfl hr1).2.2.1
      glue_used23_eq := sp.glue_used_23_eq }
  exact hQ r h' ext' vs' m' hpost' (by
    simpa only [show Spec.PropSearch.propSearchArrs = Proofs.Reduce.propSearchArrays from rfl]
      using hm')

/-- `4`: `Lucky` call to `kissat_search_propagate`. -/
public theorem lucky_luckyPropagate_le :
    Proofs.Lucky.luckyPropagateSpec.Le Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hinv, hm, hQ⟩
  dsimp only [Proofs.Lucky.luckyEmpFrame] at hm
  rw [Proofs.Lucky.luckyMem_eq] at hm
  have hls := luckyLengthsOk_arrLensOk hinv.lengths
  have hb_base := Proofs.Lucky.luckyLengthsOk_toBase hinv.lengths
  have hdense : DenseHdrBounds h :=
    { max_vars_lt := hb_base.max_vars_lt, arena_cap_lt := hb_base.arena_cap_lt
      wcap_lt := hb_base.wcap_lt, cur_vars_le := hb_base.cur_vars_le
      arena_len_le := hb_base.arena_len_le, wlen_le := hb_base.wlen_le
      trail_end_le := hb_base.trail_end_le, propagated_le := hb_base.propagated_le }
  have hb : Spec.PropSearch.PropSearchHdrBounds h :=
    propSearchHdrBounds_of_dense2 hdense hb_base.delayed_cap_lt
  have hcw := Proofs.Search.reduceCore_to_coreWitness hinv.core
  have hwat := Proofs.Search.reduceCore_to_denseWatchLargeOk hinv.core
  have har_nd := Proofs.Search.reduceArenaNodup_to_dense hinv.core.arena_nodup
  have hm_c : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h Spec.Lucky.luckyArrays vs ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  refine propSearch_core_le (R := R) (by decide) (by decide) hinv.m6 hb hls hcw hwat har_nd
    hinv.core.dense_zero hm_c ?_
  intro r h' ext' vs' m' sp hl' hm'
  have hcfg := sp.hdr.cfg
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have har : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcfg
  have hbc : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hcfg
  have htmp : h'.tmp_len = h.tmp_len := by rw [sp.hdr.exact_eq]; rfl
  have hmcl : h'.min_clr_len = h.min_clr_len := by rw [sp.hdr.exact_eq]; rfl
  have hext_l : h'.extend_len = h.extend_len := by rw [sp.hdr.exact_eq]; rfl
  have hlucky_len : Spec.Lucky.LuckyLengthsOk h' vs' :=
    Proofs.Lucky.LuckyBaseLengthsOk.toLucky
      { max_vars_lt := hmx ▸ hb_base.max_vars_lt, arena_cap_lt := har ▸ hb_base.arena_cap_lt
        wcap_lt := hwc ▸ hb_base.wcap_lt, delayed_cap_lt := hdc ▸ hb_base.delayed_cap_lt
        scratch_cap_lt := hsc ▸ hb_base.scratch_cap_lt, red_cap_lt := hrc ▸ hb_base.red_cap_lt
        extend_cap_lt := hec ▸ hb_base.extend_cap_lt
        cur_vars_le := by rw [sp.hdr.cur_vars, hmx]; exact hb_base.cur_vars_le
        arena_len_le := by rw [sp.hdr.arena_len, har]; exact hb_base.arena_len_le
        wlen_le := sp.bounds.dense.wlen_le
        trail_end_le := sp.bounds.dense.trail_end_le
        propagated_le := sp.bounds.dense.propagated_le
        tmp_len_le := by rw [htmp, hmx]; exact hb_base.tmp_len_le
        min_clr_len_le := by rw [hmcl, hmx]; exact hb_base.min_clr_len_le
        mv_le_max := by rw [hmv, hmx]; exact hb_base.mv_le_max
        bva_cap_eq := by rw [hbc, hmx, hmv]; exact hb_base.bva_cap_eq
        values_len := hl' .values (by decide), lit_mark_len := hl' .lit_mark (by decide)
        mark_len := hl' .mark (by decide), flags_len := hl' .flags (by decide)
        level_len := hl' .level (by decide), reason_len := hl' .reason (by decide)
        trail_len := hl' .trail (by decide), trail_pos_len := hl' .trail_pos (by decide)
        tmp_lits_len := hl' .tmp_lits (by decide), min_clr_len_arr := hl' .min_clr (by decide)
        frame_trail_len := hl' .frame_trail (by decide)
        frame_dec_len := hl' .frame_dec (by decide)
        watch_vec_len := hl' .watch_vec (by decide), repr_len := hl' .repr (by decide)
        arena_len_arr := hl' .arena (by decide), watch_stk_len := hl' .watch_stk (by decide)
        glue_used_len := hl' .glue_used (by decide)
        phases_len := hl' .phases (by decide)
        phases_target_len := hl' .phases_target (by decide)
        phases_best_len := hl' .phases_best (by decide), walk_best_len := hl' .walk_best (by decide)
        heap_len_arr := hl' .heap (by decide), pos_len := hl' .pos (by decide)
        shrink_stk_len := hl' .shrink_stk (by decide), q_prev_len := hl' .q_prev (by decide)
        q_next_len := hl' .q_next (by decide), q_stamp_len := hl' .q_stamp (by decide)
        wsort_len := hl' .wsort (by decide), work_stk1_len := hl' .work_stk1 (by decide)
        work_stk2_len := hl' .work_stk2 (by decide), tarjan_mark_len := hl' .tarjan_mark (by decide)
        tarjan_reach_len := hl' .tarjan_reach (by decide), score_len := hl' .score (by decide)
        last_learned_len := hl' .last_learned (by decide)
        delayed_len_arr := hl' .delayed (by decide)
        red_refs_len := hl' .red_refs (by decide), extend_stk_len := hl' .extend_stk (by decide)
        scratch_buf_len := hl' .scratch_buf (by decide) }
      (by rw [hext_l, hec]; exact hinv.lengths.extend_len_le)
  have e_ll : vs'.last_learned = vs.last_learned := sp.unowned .last_learned (by decide)
  have e_fd : vs'.frame_dec = vs.frame_dec := sp.unowned .frame_dec (by decide)
  have e_mk : vs'.mark = vs.mark := sp.unowned .mark (by decide)
  have e_lm : vs'.lit_mark = vs.lit_mark := sp.unowned .lit_mark (by decide)
  have hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned := by
    rw [sp.hdr.arena_len, e_ll]
    exact arenaPermEq_pres_lastLearned sp.arena_perm
      (Proofs.Search.reduceLastLearned_to_dense hinv.core.last_learned)
  have hrc' := Proofs.Search.coreWitnessInv_toReduceCore sp.core sp.watch_ok
    (sp.hdr.dense_mode.trans hinv.core.dense_zero) sp.nodup hll'
  have hinv' : Spec.Lucky.LuckySparseInvW F0 F_cur hp h' ext' vs' :=
    { m6 := sp.m6, lengths := hlucky_len, core := hrc'
      frame_dec_ok := fun L h1 hL => by
        rw [e_fd, sp.hdr.cur_vars]; exact hinv.frame_dec_ok L h1 (sp.hdr.cur_level ▸ hL)
      mark_zero := fun v hv => by rw [e_mk]; exact hinv.mark_zero v (hmx ▸ hv)
      lit_mark_zero := fun l hl_lt => by rw [e_lm]; exact hinv.lit_mark_zero l (hmx ▸ hl_lt) }
  have hte' : (h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64) → Proofs.Lucky.LuckyTrailExt h h' vs vs' :=
    fun hnz =>
      let hte := sp.trail_ext (Or.inr hnz)
      ⟨hte.trail_end_ge, hte.trail_pres, hte.level_pres⟩
  have h1' : r = 1#64 → h'.oom = 0#64 ∧ Spec.Learn.LearnConflictOkW F_cur h' vs' := fun hr1 => by
    obtain ⟨_, hoom, hcf, _⟩ := sp.on_1 rfl hr1
    exact ⟨hoom, propConflict_to_learn hcf⟩
  have hm'' : (Spec.Lucky.LuckyMem hp h' ext' vs' ⋆ Proofs.Lucky.luckyEmpFrame hp h' ⋆ R) m' := by
    dsimp only [Proofs.Lucky.luckyEmpFrame]; rw [Proofs.Lucky.luckyMem_eq]
    exact sep_cast hm' (by ac_rfl)
  exact hQ r h' ext' vs' m' hcfg sp.ret_cases sp.hdr.cur_vars sp.hdr.cur_level sp.hdr.probing
    sp.fuel_le hinv' hte' h1' sp.glue_used_23_eq hm''

private theorem vivPropPost_of_search {canFlush isBeyond : Bool} {ignore_ref : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h' : FullHdr} {ext ext' : List (BitVec 64)} {vs vs' : ArrVals} {r : BitVec 64}
    (sp : Spec.PropSearch.SearchPropPost canFlush isBeyond ignore_ref
      F0 F_cur hp h h' ext ext' vs vs' r)
    (hbf : isBeyond = false) :
    Proofs.Vivify.VivPropPost F0 F_cur hp h h' ext ext' vs vs' r canFlush where
  m6 := sp.m6
  ext_rel := sp.ext_step.toW2aRel
  hdr := sp.hdr.toDenseHdrFrame
  bounds := sp.bounds.dense
  lens := sp.lens
  core := sp.core
  unowned := sp.unowned
  glue_used_23_eq := sp.glue_used_23_eq
  values_pres := sp.values_pres
  level_pres_vals := sp.level_pres_vals
  cur_level := sp.hdr.cur_level
  probing := sp.hdr.probing
  dense_mode := sp.hdr.dense_mode
  inconsistent := sp.hdr.inconsistent
  arena_len := sp.hdr.arena_len
  arena_perm := sp.arena_perm
  nodup_pres := fun _ => sp.nodup
  trail_end_ge := fun hnf => (sp.trail_ext hnf).trail_end_ge
  trail_pres := fun hnf => (sp.trail_ext hnf).trail_pres
  level_pres := fun hnf => (sp.trail_ext hnf).level_pres
  reason_pres := sp.rsns_pres
  fuel_le := sp.fuel_le
  watch_ok := fun _ => sp.watch_ok
  ret := by subst hbf; exact sp.ret_cases
  on_0 := fun hr0 => by
    obtain ⟨hp_e, hfl_e, ho_e, _⟩ := sp.on_0 hr0
    refine ⟨hp_e, fun hct0 => ?_, ho_e⟩
    by_cases hc : canFlush = true ∧ h.cur_level = 0#64 ∧ h.probing = 0#64
    · rcases ((hfl_e hbf).1 hc).2 with hfl | hnf
      · exact hfl.2.2.2
      · exact hnf.1.trans hct0
    · exact ((hfl_e hbf).2 hc).trans hct0
  on_1 := fun hr1 => by
    obtain ⟨_, hoom, hcf, _⟩ := sp.on_1 hbf hr1
    refine ⟨hoom, ?_⟩
    rcases hcf.type_ok with hc1 | hc2
    · obtain ⟨h0, h1, hv0, hv1, hent⟩ := hcf.bin hc1; exact Or.inl ⟨hc1, h0, h1, hent, hv0, hv1⟩
    · obtain ⟨_, hr, hg, _, hv⟩ := hcf.large hc2; exact Or.inr ⟨hc2, hr, hg, hv⟩
  on_1_root := fun hr1 hl0 => level0_unsat_of_propConflict sp.core (sp.hdr.cur_level.trans hl0)
    (sp.on_1 hbf hr1).2.2.1
  on_2 := sp.on_2
  noop := fun hnf hpr => sp.noop hpr hnf

/-- `5`: `Vivify` call to `kissat_propagate_ignore`. -/
public theorem viv_propIgnore_le :
    Proofs.Vivify.vivPropIgnoreSpec.Le Spec.PropSearch.propagateIgnoreSpec := by
  rintro ⟨hp, ignore_ref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hb, hcap, hlen, hw, hdw, har_nd, hdm, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, R, hm6, propSearchHdrBounds_of_dense hb hcap.delayed_cap_lt,
    hlen, hw, hdw, har_nd, hdm, hm, ?_⟩
  intro r h' ext' vs' m' sp hm'
  exact hQ r ext' h' vs' m' (vivPropPost_of_search sp rfl)
    (fun hr1 hc2 => (sp.on_1 rfl hr1).2.2.2.1 hc2) hm'

/-- `6`: `Vivify` call to `kissat_search_propagate`. -/
public theorem viv_searchProp_le :
    Proofs.Vivify.vivSearchPropSpec.Le Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hb, hcap, hlen, hw, hdw, har_nd, hdm, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, R, hm6, propSearchHdrBounds_of_dense hb hcap.delayed_cap_lt,
    hlen, hw, fun _ => hdw, har_nd, hdm, hm, ?_⟩
  intro r h' ext' vs' m' sp_fn _ hm'
  have sp := sp_fn hdw
  exact hQ r ext' h' vs' m' (vivPropPost_of_search sp rfl) hm'

/-- `7`: `Backbone` call to `kissat_search_propagate`. -/
public theorem backbone_bbSearchProp_le :
    Proofs.Backbone.bbSearchPropSpec.Le Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, ext, vs, R, hm6, hb, hcap, hl, hw, hdw, har_nd, hll, hcl0,
    hdm, hm, hQ⟩
  dsimp only [Proofs.Backbone.backboneEmpFrame] at hm
  have hm_c : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h enterDenseArrs vs ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  refine propSearch_core_oom_le (R := R) enterDenseArrs_nodup (by decide) hm6
    (propSearchHdrBounds_of_dense hb hcap.delayed_cap_lt) hl hw hdw har_nd hdm hcl0 hm_c ?_
  intro r h' ext' vs' m' hm6' hext' hhdr' hb' hl' hun' hgu23' hcw' hwat' hnd' hperm' hfl'
    hret' huns' hm'
  have hcfg := hhdr'.cfg
  have htmp : h'.tmp_len = h.tmp_len := by rw [hhdr'.exact_eq]; rfl
  have hmcl : h'.min_clr_len = h.min_clr_len := by rw [hhdr'.exact_eq]; rfl
  have hext_l : h'.extend_len = h.extend_len := by rw [hhdr'.exact_eq]; rfl
  have hd_cur : h'.d.cur = h.d.cur := by rw [hhdr'.exact_eq]; rfl
  have hd_val : h'.d.val = h.d.val := by rw [hhdr'.exact_eq]; rfl
  have hbb : Spec.Backbone.BbHdrFrame h h' :=
    ⟨hcfg, hhdr'.cur_vars, htmp, hmcl, hext_l, hd_cur, hd_val⟩
  have e_ll : vs'.last_learned = vs.last_learned := hun' .last_learned (by decide)
  have hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned := by
    rw [hhdr'.arena_len, e_ll]; exact arenaPermEq_pres_lastLearned hperm' hll
  have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆
      Proofs.Backbone.backboneEmpFrame hp h' ⋆ R) m' := by
    dsimp only [Proofs.Backbone.backboneEmpFrame]; exact sep_cast hm' (by ac_rfl)
  exact hQ r h' ext' vs' m' hm6' hext'.toW2aRel hbb hb'.dense hl' hcw' hwat' hnd' hll'
    (hhdr'.cur_level.trans hcl0) (hhdr'.dense_mode.trans hdm) hhdr'.probing hfl' hret' huns'
    (hun' .lit_mark (by decide)) hgu23' hm''

private theorem enterDense_flushTrail_core {hp : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop}
    (hm6 : M6Geom hp ext) (hb : DenseHdrBounds h) (hcap : DenseM6CapBounds h)
    (hl : ArrLensOk h enterDenseArrs vs) (hw : CoreWitnessInv F0 F_cur h vs)
    (hdw : DenseWatchLargeOk h vs) (har_nd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hcl0 : h.cur_level = 0#64) (hdm : h.dense_mode = 0#64)
    (hm_c : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      Spec.PropSearch.FlushTrailHdrPres h h' → DenseHdrBounds h' →
      ArrLensOk h' enterDenseArrs vs' → (∃ Fc', CoreWitnessInv F0 Fc' h' vs') →
      DenseWatchLargeOk h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.lit_mark = vs.lit_mark → vs'.glue_used[23]? = vs.glue_used[23]? →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆ R) m' →
      Q (r, ()) m') :
    Spec.PropSearch.flushTrailSpec (hp, ()) m Q X := by
  refine flushTrail_core_le (R := R) enterDenseArrs_nodup (by decide) hm6
    (propSearchHdrBounds_of_dense hb hcap.delayed_cap_lt) hl hw hdw har_nd hdm hm_c ?_
  intro r h' ext' vs' m' hm6' hstep hfp hb' hl' hun hgu23 hcw_ex hdw' hnd' hperm hret hcl hfl
    h20 _ hm'
  have e_ll : vs'.last_learned = vs.last_learned := hun .last_learned (by decide)
  have e_lm : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
  have hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned := by
    rw [hfp.arena_len, e_ll]; exact arenaPermEq_pres_lastLearned hperm hll
  have hcl0' : h'.cur_level = 0#64 := BitVec.eq_of_toNat_eq <| by
    have : h'.cur_level.toNat = 0 := by rw [hcl0] at hcl; simp at hcl; omega
    simpa using this
  exact hQ r h' ext' vs' m' hm6' hstep.toW2aRel hfp hb'.dense hl' hcw_ex hdw' hnd' hll'
    hcl0' (hfp.dense_mode.trans hdm) hfl hret h20 e_lm hgu23 hm'

/-- `7b`: `Backbone` call to `kissat_flush_trail`. -/
public theorem backbone_bbFlushTrail_le :
    Proofs.Backbone.bbFlushTrailSpec.Le Spec.PropSearch.flushTrailSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hcap, hl, ⟨F_cur, hw⟩, hdw, har_nd, hll, hcl0, hdm, hm, hQ⟩
  dsimp only [Proofs.Backbone.backboneEmpFrame] at hm
  have hm_c : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h enterDenseArrs vs ⋆ R) m := sep_cast hm (by ac_rfl)
  refine enterDense_flushTrail_core (R := R) hm6 hb hcap hl hw hdw har_nd hll hcl0 hdm hm_c
    fun r h' ext' vs' m' hm6' hext' hfp hb' hl' hcw_ex hdw' hnd' hll' hcl0' hdm' hfl hret h20
      hlm_eq hgu23 hm' => ?_
  have hdf := hfp.toDenseHdrFrame
  have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆
      Proofs.Backbone.backboneEmpFrame hp h' ⋆ R) m' := by
    dsimp only [Proofs.Backbone.backboneEmpFrame]; exact sep_cast hm' (by ac_rfl)
  exact hQ r h' ext' vs' m' hm6' hext'
    ⟨hdf.cfg, hdf.cur_vars, hdf.tmp_len, hdf.min_clr_len, hdf.extend_len, hdf.d_cur, hdf.d_val⟩
    hb' hl' hcw_ex hdw' hnd' hll' hcl0' hdm' hfp.probing hfl hret h20 hlm_eq hgu23 hm''

/-- `8`: `Transitive` call to `kissat_search_propagate`. -/
public theorem transitive_searchPropagate_le :
    (Proofs.Transitive.searchPropagateCtxSpec Proofs.Transitive.EmpCtx).Le
      Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ext, vs, R_ctx, R, hm6, hb, hcap, hl, hw, hdw, har_nd, hcl0, hdm, hcx,
      hm, hQ⟩
  subst hcx
  have hm_c : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h Spec.Transitive.transReductionArrs vs ⋆ R) m := by
    have hm' := hm
    simp only [sep_emp, sep_assoc] at hm'
    exact sep_cast hm' (by ac_rfl)
  refine propSearch_core_le (R := R) Spec.Transitive.transReductionArrs_nodup (by decide) hm6
    (propSearchHdrBounds_of_dense hb hcap.delayed_cap_lt) hl hw hdw har_nd hdm hm_c ?_
  intro r h' ext' vs' m' sp hl' hm'
  have hfr : Spec.Transitive.TransReductionFrame h h' :=
    ⟨sp.hdr.toDenseHdrFrame, sp.hdr.arena_len, sp.hdr.probing,
      sp.hdr.dense_mode.trans hdm, sp.hdr.cur_level.trans hcl0, sp.fuel_le⟩
  have huns : r = 1#64 → F0.Unsat := fun hr1 =>
    level0_unsat_of_propConflict sp.core (sp.hdr.cur_level.trans hcl0) (sp.on_1 rfl hr1).2.2.1
  have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' Spec.Transitive.transReductionArrs vs' ⋆ emp ⋆ R) m' := by
    have hm1 := sep_cast hm' (by ac_rfl :
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' Spec.Transitive.transReductionArrs vs' ⋆ R) =
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' Spec.Transitive.transReductionArrs vs' ⋆ R))
    simpa only [sep_emp, sep_assoc] using hm1
  exact hQ r h' ext' vs' emp m' sp.m6 sp.ext_step.toW2aRel hfr sp.bounds.dense hl' sp.core
    sp.watch_ok sp.arena_perm (sp.unowned .work_stk1 (by decide)) sp.ret_cases huns
    sp.glue_used_23_eq rfl hm''

/-- `9`: `Dense` call to `kissat_flush_trail`. -/
public theorem dense_flushTrail_le :
    Proofs.Dense.flushTrailSpec.Le Spec.PropSearch.flushTrailSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hcap, hl, ⟨F_cur, hw⟩, hdw, har_nd, hll, hcl0, hdm, hm, hQ⟩
  dsimp only [Proofs.Dense.denseEmpFrame] at hm
  have hm_c : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h enterDenseArrs vs ⋆ R) m := sep_cast hm (by ac_rfl)
  refine enterDense_flushTrail_core (R := R) hm6 hb hcap hl hw hdw har_nd hll hcl0 hdm hm_c
    fun r h' ext' vs' m' hm6' hext' hfp hb' hl' hcw_ex hdw' hnd' hll' hcl0' hdm' hfl _ _
      hlm_eq hgu23 hm' => ?_
  have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆
      Proofs.Dense.denseEmpFrame hp h' ⋆ R) m' := by
    dsimp only [Proofs.Dense.denseEmpFrame]; exact sep_cast hm' (by ac_rfl)
  exact hQ r h' ext' vs' m' hm6' hext' hfp.toDenseHdrFrame hb' hl' hcw_ex hdw' hnd' hll'
    hcl0' hdm' hfl hgu23 hlm_eq hm''

/-- `10`: `Dense` call to `kissat_search_propagate`. -/
public theorem dense_searchPropagate_le :
    Proofs.Dense.searchPropagateSpec.Le Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, ext, vs, R, hm6, hb, hcap, hl, hw_l0, hdw, har_nd, hdm,
    hm, hQ⟩
  have hps_eq : Spec.PropSearch.propSearchArrs = Proofs.Dense.propSearchArrs := rfl
  let vs0 : ArrVals := { vs with frame_trail := [] }
  have hagr : ∀ a ∈ Spec.PropSearch.propSearchArrs, vs0 a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hl0 : ArrLensOk h Spec.PropSearch.propSearchArrs vs0 := fun a ha => by
    rw [hagr a ha]; rw [hps_eq] at ha; exact hl a ha
  have hw_l0' : Level0WitnessInv F0 F_cur h vs0 :=
    { hw_l0 with arena := hw_l0.arena, watches := hw_l0.watches }
  have hcw : CoreWitnessInv F0 F_cur h vs0 := hw_l0'.toCore0
  have hm0 : (Spec.PropSearch.PropSearchM6Mem hp h ext vs0 ⋆ R) m := by
    unfold Spec.PropSearch.PropSearchM6Mem
    rw [ArrSet.congr_vals hagr, hps_eq]; exact hm
  refine ⟨F0, F_cur, h, ext, vs0, R, hm6, propSearchHdrBounds_of_dense hb hcap.delayed_cap_lt,
    hl0, hcw, fun _ => hdw, har_nd, hdm, hm0, ?_⟩
  intro r h' ext' vs' m' sp_fn _ hm'
  have sp := sp_fn hdw
  have hret : r = 0#64 ∨ r = 1#64 ∨ r = 2#64 := sp.ret_cases
  have huns : r = 1#64 → F0.Unsat := fun hr1 =>
    level0_unsat_of_propConflict sp.core (sp.hdr.cur_level.trans hw_l0.cur_level_zero)
      (sp.on_1 rfl hr1).2.2.1
  have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' Proofs.Dense.propSearchArrs vs' ⋆ R) m' := by
    unfold Spec.PropSearch.PropSearchM6Mem at hm'; rw [← hps_eq]; exact hm'
  exact hQ r h' ext' vs' m' sp.m6 sp.ext_step.toW2aRel sp.hdr.toDenseHdrFrame sp.bounds.dense
    (by rw [← hps_eq]; exact sp.lens)
    (sp.core.toLevel0 (sp.hdr.cur_level.trans hw_l0.cur_level_zero)) sp.watch_ok
    (sp.hdr.dense_mode.trans hdm) sp.hdr.arena_len sp.arena_perm
    sp.fuel_le hret huns sp.glue_used_23_eq hm''

/-- `11`: `Walk` call to `kissat_propagate_beyond_conflicts`. -/
public theorem walk_propBeyond_le :
    Proofs.Walk.walkPropBeyondSpec.Le Spec.PropSearch.propagateBeyondConflictsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, ext, h, vs, R, hm6, hb, hdl, hl, hw, hdw, har_nd, hdm,
    hm, hQ⟩
  have hps_eq : Spec.PropSearch.propSearchArrs = Proofs.Walk.walkPropBeyondArrs := rfl
  refine ⟨F0, F_cur, h, ext, vs, R, hm6, propSearchHdrBounds_of_dense hb hdl,
    by rw [hps_eq]; exact hl, hw, hdw, har_nd, hdm, ?_, ?_⟩
  · unfold Spec.PropSearch.PropSearchM6Mem; rw [hps_eq]; exact hm
  · intro r h' ext' vs' m' sp hm'
    have hcb := sp.confl_beyond rfl
    have hhdr_eq : h' = Proofs.Walk.walkPropBeyondHdr h h'.trail_end h'.propagated h'.unassigned
        h'.unflushed h'.wlen h'.wusable h'.fuel h'.oom h'.search_ticks
        h'.q_search_idx h'.q_search_stamp h'.q_first h'.q_last h'.heap_len := by
      rw [sp.hdr.exact_eq, hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2]; rfl
    have hret : r = 0#64 ∨ r = 2#64 := sp.ret_cases
    have h0' : r = 0#64 → h'.propagated = h'.trail_end := fun h0 => (sp.on_0 h0).1
    have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' Proofs.Walk.walkPropBeyondArrs vs' ⋆ R) m' := by
      unfold Spec.PropSearch.PropSearchM6Mem at hm'; rw [← hps_eq]; exact hm'
    have hl' : ArrLensOk h' Proofs.Walk.walkPropBeyondArrs vs' := by
      rw [← hps_eq]; exact sp.lens
    have hun' : ∀ a ∉ Proofs.Walk.walkPropBeyondArrs, vs' a = vs a := by
      rw [← hps_eq]; exact sp.unowned
    have hgu' : vs'.glue_used[23]? = vs.glue_used[23]? := sp.glue_used_23_eq
    rw [hhdr_eq] at hl' hm'' sp
    exact hQ h'.trail_end h'.propagated h'.unassigned h'.unflushed h'.wlen h'.wusable h'.fuel
      h'.oom h'.search_ticks h'.q_search_idx h'.q_search_stamp h'.q_first h'.q_last h'.heap_len
      r ext' vs' m' sp.m6 sp.bounds.dense hl' hun' hgu' sp.core sp.watch_ok
      sp.nodup sp.arena_perm sp.fuel_le hret h0' hm''

/-! ## 3. `Proofs.Search` `PropSearch` Edge -/

/-- `12`: `Search` call to `kissat_search_propagate`. -/
public theorem search_searchPropagate_le :
    Proofs.Search.searchPropagateSpec.Le Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hsb, hl, hsw, hm, hQ⟩
  dsimp only [Spec.Search.SearchPrepMem] at hm
  have hm_c : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h Spec.Search.preprocessArrs vs ⋆ (swpSchedRegion h ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  refine propSearch_core_le (R := swpSchedRegion h ⋆ R)
    Spec.Search.preprocessArrs_nodup (by decide) hm6
    (propSearchHdrBounds_of_dense hsb.dense hsb.delayed_cap_lt) hl hsw.witness hsw.watch_ok
    hsw.arena_nodup hsw.dense_zero hm_c ?_
  intro r h' ext' vs' m' sp hl' hm'
  have hcfg := sp.hdr.cfg
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcfg
  have hnc : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hcfg
  have hbv : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hcfg
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hrd : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have htmp : h'.tmp_len = h.tmp_len := by rw [sp.hdr.exact_eq]; rfl
  have hmcl : h'.min_clr_len = h.min_clr_len := by rw [sp.hdr.exact_eq]; rfl
  have hext_l : h'.extend_len = h.extend_len := by rw [sp.hdr.exact_eq]; rfl
  have hsb' : Spec.Search.SearchHdrBounds h' :=
    { dense := sp.bounds.dense
      tmp_len_le := by rw [htmp, hmx]; exact hsb.tmp_len_le
      min_clr_len_le := by rw [hmcl, hmx]; exact hsb.min_clr_len_le
      mv_lt := hmv ▸ hsb.mv_lt, nc_lt := hnc ▸ hsb.nc_lt
      bva_sum := hmv ▸ hbv ▸ hmx ▸ hsb.bva_sum
      delayed_cap_lt := hdl ▸ hsb.delayed_cap_lt, red_cap_lt := hrd ▸ hsb.red_cap_lt
      extend_cap_lt := hec ▸ hsb.extend_cap_lt, scratch_cap_lt := hsc ▸ hsb.scratch_cap_lt }
  have e_ll : vs'.last_learned = vs.last_learned := sp.unowned .last_learned (by decide)
  have e_fd : vs'.frame_dec = vs.frame_dec := sp.unowned .frame_dec (by decide)
  have e_mk : vs'.mark = vs.mark := sp.unowned .mark (by decide)
  have e_lm : vs'.lit_mark = vs.lit_mark := sp.unowned .lit_mark (by decide)
  have hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned := by
    rw [sp.hdr.arena_len, e_ll]; exact arenaPermEq_pres_lastLearned sp.arena_perm hsw.last_learned
  have hsw' : Spec.Search.SearchSparseInvW F0 F_cur h' vs' :=
    { witness := sp.core, watch_ok := sp.watch_ok
      frame_dec_ok := fun L h1 hL => by
        rw [e_fd, sp.hdr.cur_vars]; exact hsw.frame_dec_ok L h1 (sp.hdr.cur_level ▸ hL)
      marks_clear :=
        ⟨fun v hv => by rw [e_mk]; exact hsw.marks_clear.1 v (hmx ▸ hv),
         fun l hl_lt => by rw [e_lm]; exact hsw.marks_clear.2 l (hmx ▸ hl_lt)⟩
      arena_nodup := sp.nodup, last_learned := hll'
      extend_len_le := by rw [hext_l, hec]; exact hsw.extend_len_le
      dense_zero := sp.hdr.dense_mode.trans hsw.dense_zero
      swp_sched_len_le := by rw [sp.glue_used_23_eq, hmx]; exact hsw.swp_sched_len_le }
  have h0' : r = 0#64 → h'.propagated = h'.trail_end ∧ (h.oom = 0#64 → h'.oom = 0#64) ∧
      (h.propagated.toNat < h.trail_end.toNat → h'.fuel.toNat < h.fuel.toNat) := fun hr0 =>
    let ⟨hp_e, _, ho_e, hfl_lt⟩ := sp.on_0 hr0; ⟨hp_e, ho_e, hfl_lt⟩
  have h1' : r = 1#64 → h'.fuel.toNat < h.fuel.toNat ∧ h'.oom = 0#64 ∧
      Spec.Learn.LearnConflictOkW F_cur h' vs' := fun hr1 =>
    let ⟨hfl_lt, hoom, hcf, _⟩ := sp.on_1 rfl hr1
    ⟨hfl_lt, hoom, propConflict_to_learn hcf⟩
  have hm'' : (Spec.Search.SearchPrepMem hp h' ext' vs' ⋆ R) m' := by
    dsimp only [Spec.Search.SearchPrepMem]
    rw [← swpSchedRegion_cfgEq hcfg] at hm'
    exact sep_cast hm' (by ac_rfl)
  exact hQ r h' ext' vs' m' sp.m6 hcfg hsb' hl' hsw' sp.hdr.cur_vars sp.hdr.cur_level
    sp.fuel_le (fun hnz => (sp.trail_ext (Or.inr (Or.inl hnz))).trail_end_ge)
    sp.values_pres sp.ret_cases h0' h1' sp.on_2 hm''

end LeanQbe.T.Examples.Kissat.Proofs.Full
