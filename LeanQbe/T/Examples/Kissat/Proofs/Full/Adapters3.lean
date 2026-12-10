/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Base
public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Part1
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Part2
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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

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
open LeanQbe.T.Examples.Kissat.Spec.Lib
open scoped LeanQbe.T.FC

/-! ## 12. `Search` Adapters (`Proofs.Search.deps`) -/

private theorem sep_prep_swp_in {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B ⋆ C ⋆ D) ⋆ R) m) : ((A ⋆ C) ⋆ (B ⋆ (D ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem sep_prep_swp_out {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ C) ⋆ (B ⋆ (D ⋆ R))) m) : ((A ⋆ B ⋆ C ⋆ D) ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem search_carve_m6 {big sub : List ArrayFieldTag}
    (hbnd : big.Nodup) (hsnd : sub.Nodup) (hsub : sub ⊆ big)
    (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h big vs ⋆
      swpSchedRegion h) ⋆ R) m) :
    ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h sub vs) ⋆
      (ArrSet h (big.filter (· ∉ sub)) vs ⋆ (swpSchedRegion h ⋆ R))) m :=
  sep_cast (arrSet_carve_mem hsub hbnd hsnd hp h vs (sep_prep_swp_in hm)) (by ac_rfl)

private theorem search_merge_m6 {big sub : List ArrayFieldTag}
    (hbnd : big.Nodup) (hsnd : sub.Nodup) (hsub : sub ⊆ big)
    {hp : BitVec 64} {h h' : FullHdr} (hcf : h.CfgEq h')
    {ext' : List (BitVec 64)} {vs' vs : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : ((Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs') ⋆
      (ArrSet h (big.filter (· ∉ sub)) vs ⋆ (swpSchedRegion h ⋆ R))) m') :
    ((Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' big (patchArr sub vs' vs) ⋆
      swpSchedRegion h') ⋆ R) m' := by
  have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' sub vs') ⋆
      (ArrSet h (big.filter (· ∉ sub)) vs ⋆
        (array64 (hp - 2304#64) ext' ⋆ (swpSchedRegion h ⋆ R)))) m' := sep_cast hm' (by ac_rfl)
  have hm2 := arrSet_merge_mem hsub hbnd hsnd hp (h := h) (h' := h') hcf hm1
  rw [← swpSchedRegion_cfgEq hcf] at hm2
  exact sep_prep_swp_out hm2

private theorem search_carve_noext {big sub : List ArrayFieldTag}
    (hbnd : big.Nodup) (hsnd : sub.Nodup) (hsub : sub ⊆ big)
    (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h big vs ⋆
      swpSchedRegion h) ⋆ R) m) :
    ((Eq (h.At hp) ⋆ ArrSet h sub vs) ⋆
      (ArrSet h (big.filter (· ∉ sub)) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ (swpSchedRegion h ⋆ R)))) m :=
  arrSet_carve_mem hsub hbnd hsnd hp h vs (sep_prep_swp_in hm)

private theorem search_merge_noext {big sub : List ArrayFieldTag}
    (hbnd : big.Nodup) (hsnd : sub.Nodup) (hsub : sub ⊆ big)
    {hp : BitVec 64} {h h' : FullHdr} (hcf : h.CfgEq h')
    {ext : List (BitVec 64)} {vs' vs : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : ((Eq (h'.At hp) ⋆ ArrSet h' sub vs') ⋆
      (ArrSet h (big.filter (· ∉ sub)) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ (swpSchedRegion h ⋆ R)))) m') :
    ((Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' big (patchArr sub vs' vs) ⋆
      swpSchedRegion h') ⋆ R) m' := by
  have hm2 := arrSet_merge_mem hsub hbnd hsnd hp (h := h) (h' := h') hcf hm'
  rw [← swpSchedRegion_cfgEq hcf] at hm2
  exact sep_prep_swp_out hm2

private theorem searchM6CapBounds {h : Spec.FullHdr} (hb : Spec.Search.SearchHdrBounds h) :
    Spec.Dense.DenseM6CapBounds h := ⟨hb.delayed_cap_lt, hb.scratch_cap_lt⟩

private theorem searchHdrBounds_of_cfg {h h' : Spec.FullHdr} (hcf : h.CfgEq h')
    (hb : Spec.Search.SearchHdrBounds h) (hd : Spec.Dense.DenseHdrBounds h')
    (htmp : h'.tmp_len.toNat ≤ h'.max_vars.toNat)
    (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat) : Spec.Search.SearchHdrBounds h' :=
  have hm : h'.d.mv = h.d.mv := congrArg Spec.FullHdrCfg.mv hcf
  have hn : h'.d.nc = h.d.nc := congrArg Spec.FullHdrCfg.nc hcf
  have hbv : h'.bva_cap = h.bva_cap := congrArg Spec.FullHdrCfg.bva_cap hcf
  have hmx : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hcf
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg Spec.FullHdrCfg.delayed_cap hcf
  have hrd : h'.red_cap = h.red_cap := congrArg Spec.FullHdrCfg.red_cap hcf
  have hex : h'.extend_cap = h.extend_cap := congrArg Spec.FullHdrCfg.extend_cap hcf
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg Spec.FullHdrCfg.scratch_cap hcf
  { dense := hd, tmp_len_le := htmp, min_clr_len_le := hmcl, mv_lt := hm ▸ hb.mv_lt
    nc_lt := hn ▸ hb.nc_lt, bva_sum := hm ▸ hbv ▸ hmx ▸ hb.bva_sum
    delayed_cap_lt := hdl ▸ hb.delayed_cap_lt, red_cap_lt := hrd ▸ hb.red_cap_lt
    extend_cap_lt := hex ▸ hb.extend_cap_lt, scratch_cap_lt := hsc ▸ hb.scratch_cap_lt }

private theorem marksClear_congr {h h' : Spec.FullHdr} {vs vs' : Spec.ArrVals}
    (hmv : h'.max_vars = h.max_vars) (hmk : vs'.mark = vs.mark) (hlm : vs'.lit_mark = vs.lit_mark)
    (hmc : Spec.Search.MarksClear h vs) : Spec.Search.MarksClear h' vs' :=
  ⟨by unfold Spec.Search.VarMarksClear at *; rw [hmk, hmv]; exact hmc.1,
   by unfold Spec.Search.LitMarksClear at *; rw [hlm, hmv]; exact hmc.2⟩

private theorem coreWitness_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : Spec.FullHdr} {vs vs' : Spec.ArrVals}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent = h.inconsistent) (hva : vs'.values = vs.values)
    (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hwv : vs'.watch_vec = vs.watch_vec) (har : vs'.arena = vs.arena)
    (hws : vs'.watch_stk = vs.watch_stk) (hw : Spec.Dense.CoreWitnessInv F0 F_cur h vs) :
    Spec.Dense.CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := hcv ▸ hw.ext_sound, inconsistent_sound := hinc ▸ hw.inconsistent_sound
    arena := by change Spec.Dense.ArenaClausesInv _ _ _ _; rw [hcv, hal, har]; exact hw.arena
    watches := by
      change Spec.Dense.ModeWatchesInv _ _ _ _ _ _ _ _
      rw [hcv, hal, hwl, hdm, har, hwv, hws]; exact hw.watches
    cur_level_le := hcl ▸ hte ▸ hw.cur_level_le, trail_lits_lt := hte ▸ hcv ▸ htr ▸ hw.trail_lits_lt
    trail_vars_nodup := hte ▸ htr ▸ hw.trail_vars_nodup, vals_domain := hcv ▸ hva ▸ hw.vals_domain
    vals_neg_iff := hcv ▸ hva ▸ hw.vals_neg_iff
    trail_vals_true := hte ▸ hva ▸ htr ▸ hw.trail_vals_true
    vals_pos_on_trail := hte ▸ hcv ▸ hva ▸ hlv ▸ htr ▸ hw.vals_pos_on_trail
    vals_lvl_le := hcv ▸ hcl ▸ hva ▸ hlv ▸ hw.vals_lvl_le
    dec_earliest := hte ▸ hlv ▸ hrs ▸ htr ▸ hw.dec_earliest
    levels_inhabited := hcl ▸ hte ▸ hlv ▸ htr ▸ hw.levels_inhabited
    vals_level0_sound := hcv ▸ hva ▸ hlv ▸ hw.vals_level0_sound
    trail_pos_inv := hte ▸ htp ▸ htr ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hcv ▸ hva ▸ hlv ▸ hrs ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hcl ▸ hte ▸ hft ▸ hw.frame_trail_lt
    frame_trail_mono := hcl ▸ hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hcl ▸ hft ▸ hlv ▸ htr ▸ hw.frame_trail_before_lt
    reason_inv := by rw [hte, hcv, hal, hrs, htr, hlv, har, hva]; exact hw.reason_inv
    reason_lit_mem := by rw [hte, hrs, htr, har]; exact hw.reason_lit_mem
    srch_ok := by rw [hal, har]; exact hw.srch_ok }

private theorem coreWitness_patch_unowned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : Spec.FullHdr} {sub : List ArrayFieldTag} {vs' vs : Spec.ArrVals}
    (hcw : Spec.Dense.CoreWitnessInv F0 F_cur h' vs')
    (hunown : ∀ a, a ∉ sub → vs' a = vs a) :
    Spec.Dense.CoreWitnessInv F0 F_cur h' (patchArr sub vs' vs) :=
  Proofs.Search.coreWitnessInv_congr_compact (fun a _ => by
    by_cases ha : a ∈ sub
    · exact patchArr_mem ha
    · exact (patchArr_not_mem ha).trans (hunown a ha).symm) hcw

private theorem coreWitness_patch_owned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : Spec.FullHdr} (sub : List ArrayFieldTag) {vs' vs : Spec.ArrVals}
    (hcw : Spec.Dense.CoreWitnessInv F0 F_cur h' vs')
    (hmem : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
        .watch_vec, .arena, .watch_stk] : List ArrayFieldTag), a ∈ sub) :
    Spec.Dense.CoreWitnessInv F0 F_cur h' (patchArr sub vs' vs) :=
  coreWitness_congr_hdr rfl rfl rfl rfl rfl rfl rfl
    (patchArr_mem (hmem .values (by decide))) (patchArr_mem (hmem .level (by decide)))
    (patchArr_mem (hmem .reason (by decide))) (patchArr_mem (hmem .trail (by decide)))
    (patchArr_mem (hmem .trail_pos (by decide))) (patchArr_mem (hmem .frame_trail (by decide)))
    (patchArr_mem (hmem .watch_vec (by decide))) (patchArr_mem (hmem .arena (by decide)))
    (patchArr_mem (hmem .watch_stk (by decide))) hcw

private theorem searchSparseInv_build {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : Spec.FullHdr} {vs vs'' : Spec.ArrVals}
    (hw : Spec.Search.SearchSparseInvW F0 F_cur h vs)
    (hcw : Spec.Dense.CoreWitnessInv F0 F_cur h' vs'')
    (hdw : Spec.Dense.DenseWatchLargeOk h' vs'')
    (hfd : Spec.Search.SearchFrameDecOk h' vs''.frame_dec)
    (hmc : Spec.Search.MarksClear h' vs'')
    (hnd : Spec.Dense.ArenaVarsNodup h'.arena_len.toNat vs''.arena)
    (hll : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned)
    (hfrok : Spec.Dense.FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs''.arena)
    (hext : h'.extend_len.toNat ≤ h'.extend_cap.toNat)
    (hdm : h'.dense_mode = 0#64) (hmv : h'.max_vars = h.max_vars)
    (hgu : vs''.glue_used[23]? = vs.glue_used[23]?) :
    Spec.Search.SearchSparseInv F0 h' vs'' :=
  ⟨F_cur,
    { witness := hcw, watch_ok := hdw, frame_dec_ok := hfd, marks_clear := hmc
      arena_nodup := hnd, last_learned := hll, first_red_ok := hfrok
      extend_len_le := hext, dense_zero := hdm
      swp_sched_len_le := by rw [hgu, hmv]; exact hw.swp_sched_len_le }⟩

private theorem searchSparseInv_pres_arena {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : Spec.FullHdr} {vs vs'' : Spec.ArrVals}
    (hw : Spec.Search.SearchSparseInvW F0 F_cur h vs)
    (hcw : Spec.Dense.CoreWitnessInv F0 F_cur h' vs'')
    (hmv : h'.max_vars = h.max_vars) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hfr : h'.first_reducible = h.first_reducible)
    (hdm : h'.dense_mode = h.dense_mode) (hoom : h'.oom = h.oom)
    (har : vs''.arena = vs.arena) (hwv : vs''.watch_vec = vs.watch_vec)
    (hws : vs''.watch_stk = vs.watch_stk) (hll : vs''.last_learned = vs.last_learned)
    (hmk : vs''.mark = vs.mark) (hlm : vs''.lit_mark = vs.lit_mark)
    (hgu : vs''.glue_used[23]? = vs.glue_used[23]?)
    (hext : h'.extend_len.toNat ≤ h'.extend_cap.toNat)
    (hfd : Spec.Search.SearchFrameDecOk h' vs''.frame_dec) :
    Spec.Search.SearchSparseInv F0 h' vs'' :=
  searchSparseInv_build hw hcw
    (Proofs.Dense.denseWatchLargeOk_congr hw.watch_ok hdm hcv hal hoom har hwv hws)
    hfd (marksClear_congr hmv hmk hlm hw.marks_clear)
    (by rw [har, hal]; exact hw.arena_nodup)
    (by rw [har, hll, hal]; exact hw.last_learned)
    (by rw [har, hal, hfr]; exact hw.first_red_ok) hext (hdm.trans hw.dense_zero) hmv hgu

public theorem search_sparseCollect_le :
    Proofs.Search.sparseCollectSpec.Le Spec.Collect.sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hsb, hlen, ⟨F_cur, hw⟩, hcl0, hm, hQ⟩
  refine sparseCollect_core_le Spec.Search.preprocessArrs_nodup (by decide) hsb.dense
    (searchM6CapBounds hsb) hlen (hw.witness.toLevel0 hcl0) hw.arena_nodup hw.dense_zero
    (sep_prep_swp_in hm) ?_
  intro r h' vs' m' hfr hb' hlen' hl0' hdw' hnd' hll' hfrok' hdm' hfl' _ hret h01 _ hvp h1u h2
    h3 hunown hm'
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hfr.cfg
  have hex : h'.extend_cap = h.extend_cap := congrArg Spec.FullHdrCfg.extend_cap hfr.cfg
  have hsb' := searchHdrBounds_of_cfg hfr.cfg hsb hb'
    (by rw [hfr.tmp_len, hmv]; exact hsb.tmp_len_le)
    (by rw [hfr.min_clr_len, hmv]; exact hsb.min_clr_len_le)
  have hs' := searchSparseInv_build hw hl0'.toCore0 hdw'
    (Spec.Search.searchFrameDecOk_of_zero hl0'.cur_level_zero _)
    (marksClear_congr hmv (hunown .mark (by decide)) (hunown .lit_mark (by decide)) hw.marks_clear)
    hnd' hll' hfrok' (by rw [hfr.extend_len, hex]; exact hw.extend_len_le) hdm' hmv
    (congrArg (·[23]?) (hunown .glue_used (by decide)))
  rw [← swpSchedRegion_cfgEq hfr.cfg] at hm'
  exact hQ r h' ext vs' m' hm6 hfr.cfg hsb' hlen' hs' hfr.cur_vars hl0'.cur_level_zero hfl'
    hret h01 (hvp hcl0) (fun hr1 => let ⟨l, hl, hv1, hv0⟩ := h1u hr1; ⟨l, hl, hv1, hv0 hcl0⟩)
    h2 h3 (sep_prep_swp_out hm')

public theorem search_scaleDeltaProbe_le :
    Proofs.Search.scaleDeltaProbeSpec.Le Spec.Limits.scaleDeltaProbeSpec := by
  rintro ⟨hp, _b, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩; exact ⟨h, R, hm, hQ⟩

public theorem search_probe_le :
    Proofs.Search.probeSpec.Le Spec.Probe.probeSpec := by
  rintro ⟨hp, _i, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hsb, hlen, ⟨F_cur, hw⟩, hcl0, hm, hQ⟩
  have har_eq : Spec.Search.preprocessArrs = Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆ R) m := by
    simpa only [Spec.Search.SearchPrepMem, Spec.Probe.ProbeMem, har_eq] using hm
  refine ⟨F0, h, ext, vs, R, hm6,
    { dense := hsb.dense, caps := searchM6CapBounds hsb, tmp_len_le := hsb.tmp_len_le
      min_clr_len_le := hsb.min_clr_len_le, extend_cap_lt := hsb.extend_cap_lt
      red_cap_lt := hsb.red_cap_lt, extend_len_le := hw.extend_len_le },
    har_eq ▸ hlen, ⟨F_cur, ⟨hw.witness, fun _ => hw.watch_ok, hcl0, hw.marks_clear,
      hw.arena_nodup, hw.last_learned, hw.first_red_ok, hw.dense_zero, hw.swp_sched_len_le⟩⟩,
    hm0, ?_⟩
  intro r h' ext' vs' m' hm6' hcfg hpb' hlen' hfl' hret h20 h1 hm'
  have hsb' := searchHdrBounds_of_cfg hcfg hsb hpb'.dense hpb'.tmp_len_le hpb'.min_clr_len_le
  have hm'' : (Spec.Search.SearchPrepMem hp h' ext' vs' ⋆ R) m' := by
    simpa only [Spec.Search.SearchPrepMem, Spec.Probe.ProbeMem, har_eq] using hm'
  refine hQ r h' ext' vs' m' hm6' hcfg hsb' (har_eq ▸ hlen') hfl' hret h20
    (fun hr1 hinc => (h1 hr1).choose_spec.witness.ext_sound.2
      ((h1 hr1).choose_spec.witness.inconsistent_sound hinc))
    (fun hr1 hoom' => ?_) hm''
  obtain ⟨Fc', hp'⟩ := h1 hr1
  exact ⟨⟨Fc',
    { witness := hp'.witness, watch_ok := hp'.watch_ok hoom'
      frame_dec_ok := Spec.Search.searchFrameDecOk_of_zero hp'.cur_level_zero _
      marks_clear := hp'.marks_clear, arena_nodup := hp'.arena_nodup
      last_learned := hp'.last_learned, first_red_ok := hp'.first_red_ok
      extend_len_le := hpb'.extend_len_le
      dense_zero := hp'.dense_zero, swp_sched_len_le := hp'.swp_sched_len_le }⟩,
    hp'.cur_level_zero⟩

public theorem search_backtrack_le :
    Proofs.Search.backtrackSpec.Le Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _, hm6, hsb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  refine backtrack_cw_le Spec.Search.preprocessArrs_nodup (by decide)
    (dimacs2_lt_i31 hsb.dense.max_vars_lt) hsb.dense.cur_vars_le hsb.dense.trail_end_le
    hsb.dense.propagated_le hlen hw.witness (sep_prep_swp_in hm) ?_
  intro h' vs' m' bm hlen' hcw' hunown hm'
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars bm.df.cfg
  have hex : h'.extend_cap = h.extend_cap := congrArg Spec.FullHdrCfg.extend_cap bm.df.cfg
  have hsb' := searchHdrBounds_of_cfg bm.df.cfg hsb (bm.denseBounds hsb.dense)
    (by rw [bm.df.tmp_len, hmv]; exact hsb.tmp_len_le)
    (by rw [bm.df.min_clr_len, hmv]; exact hsb.min_clr_len_le)
  have e_fd : vs'.frame_dec = vs.frame_dec := hunown .frame_dec (by decide)
  have hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat := by
    rw [bm.cl_min]; exact Nat.min_le_left _ _
  have hs' := searchSparseInv_pres_arena hw hcw' hmv bm.df.cur_vars bm.al bm.fr bm.dm bm.oom
    (hunown .arena (by decide)) (hunown .watch_vec (by decide)) (hunown .watch_stk (by decide))
    (hunown .last_learned (by decide)) (hunown .mark (by decide)) (hunown .lit_mark (by decide))
    (congrArg (·[23]?) (hunown .glue_used (by decide)))
    (by rw [bm.df.extend_len, hex]; exact hw.extend_len_le)
    (fun L h1 hL => by
      rw [e_fd, bm.df.cur_vars]; exact hw.frame_dec_ok L h1 (Nat.le_trans hL hcl_le))
  rw [← swpSchedRegion_cfgEq bm.df.cfg] at hm'
  exact hQ h' ext vs' m' hm6 bm.df.cfg hsb' hlen' hs' bm.cl_min bm.fl bm.oom bm.inc
    (sep_prep_swp_out hm')

public theorem search_eliminate_le :
    Proofs.Search.eliminateSpec.Le Spec.Eliminate.eliminateSpec := by
  rintro ⟨hp, _i, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hsb, hlen, ⟨F_cur, hw⟩, hcl0, hm, hQ⟩
  have hsub : Spec.Eliminate.eliminateArrs ⊆ Spec.Search.preprocessArrs := by decide
  have helnd := Spec.Eliminate.eliminateArrs_nodup
  have hem : Spec.Eliminate.ElimM6CapBounds h :=
    { vars := { elim := { scratch_cap_lt := hsb.scratch_cap_lt, extend_cap_lt := hsb.extend_cap_lt
                          extend_len_le := hw.extend_len_le, tmp_len_le := hsb.tmp_len_le }
                red_cap_lt := hsb.red_cap_lt }, delayed_cap_lt := hsb.delayed_cap_lt }
  refine ⟨h, F0, ext, vs, _, hm6, hsb.dense, hem, arrLensOk_sub hsub hlen, ⟨F_cur, hw.witness⟩,
    hw.watch_ok, hw.marks_clear.2, hw.arena_nodup, hw.last_learned, hw.first_red_ok, hcl0,
    hw.dense_zero, search_carve_m6 Spec.Search.preprocessArrs_nodup helnd hsub hp h ext vs hm, ?_⟩
  intro r h' ext' vs' m' hm6' _ hef hb' hlen' ⟨F_cur', hcw'⟩ hdw' hlm' hnd' hll' hfrok' hret
    h20 hgu23' hm'
  let vs'' := patchArr Spec.Eliminate.eliminateArrs vs' vs
  have hm2 := search_merge_m6 Spec.Search.preprocessArrs_nodup helnd hsub hef.cfg hm'
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hef.cfg
  have hsb' := searchHdrBounds_of_cfg hef.cfg hsb hb' hef.tmp_len_le
    (by rw [hef.min_clr_len, hmv]; exact hsb.min_clr_len_le)
  have e_ar : vs''.arena = vs'.arena := patchArr_mem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs'.watch_vec := patchArr_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := patchArr_mem (a := .watch_stk) (by decide)
  have e_mk : vs''.mark = vs.mark := patchArr_not_mem (a := .mark) (by decide)
  have e_lm : vs''.lit_mark = vs'.lit_mark := patchArr_mem (a := .lit_mark) (by decide)
  have e_ll : vs''.last_learned = vs'.last_learned := patchArr_mem (a := .last_learned) (by decide)
  have e_gu : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [show vs''.glue_used = vs'.glue_used from patchArr_mem (a := .glue_used) (by decide), hgu23']
  have hcw'' := coreWitness_patch_owned (vs := vs) Spec.Eliminate.eliminateArrs hcw' (by decide)
  have hs' : r = 1#64 → h'.oom = 0#64 → Spec.Search.SearchSparseInv F0 h' vs'' := fun hr1 hoom =>
    ⟨F_cur',
      { witness := hcw''
        watch_ok := Proofs.Dense.denseWatchLargeOk_congr (hdw' hr1 hoom) rfl rfl rfl rfl
          e_ar e_wv e_ws
        frame_dec_ok := Spec.Search.searchFrameDecOk_of_zero hef.cur_level_zero _
        marks_clear :=
          ⟨by unfold Spec.Search.VarMarksClear at *; rw [e_mk, hmv]; exact hw.marks_clear.1,
           by unfold Spec.Search.LitMarksClear; rw [e_lm]; exact hlm'⟩
        arena_nodup := by rw [e_ar]; exact hnd'
        last_learned := by rw [e_ar, e_ll]; exact hll'
        first_red_ok := by rw [e_ar]; exact hfrok'
        extend_len_le := hef.extend_len_le, dense_zero := hef.dense_mode_zero
        swp_sched_len_le := by rw [e_gu, hmv]; exact hw.swp_sched_len_le }⟩
  exact hQ r h' ext' vs'' m' hm6' hef.cfg hsb' (arrLensOk_patch hef.cfg hlen' hlen) hef.fuel_le
    hret h20 (fun hinc => hcw''.ext_sound.2 (hcw''.inconsistent_sound hinc))
    (fun hr1 hoom => ⟨hs' hr1 hoom, hef.cur_level_zero⟩) hm2

public theorem search_classify_le :
    (Proofs.Search.m6ScalarUpdateSpec []).Le Spec.Internal.kissatClassifySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩; refine ⟨h, ext, R, hm6, hm, ?_⟩
  intro _ _ _ _ ext' m' hext' hm'
  exact hQ h ext' m'
    ⟨hm6.cfg, by rw [hext']; unfold Spec.Float64.wm4Write; split <;> simp [hm6.len]⟩
    rfl rfl rfl hm'

public theorem search_setWatermark_le :
    (Proofs.Search.m6ScalarUpdateSpec [i64, i64]).Le Spec.Tiers.setWatermarkSpec := by
  rintro ⟨hp, kind, val, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  dsimp only at hm hm6; unfold Spec.Tiers.setWatermarkSpec
  by_cases hk : kind.toNat < 8
  · simp only [ite_eq_left hk]; unfold Spec.Tiers.wmSetSpec
    have hlen := Spec.FullHdr.toBytes_length h; have hsl := Spec.FullHdr.slice_switched h
    let R1 := bytes hp (h.toBytes.take 560) ⋆ bytes (hp + 568#64) (h.toBytes.drop 568) ⋆ R
    refine ⟨false, ext, h.switched, R1, hk, hm6.len, fun h0 => absurd h0 (by decide), ?_, ?_⟩
    · unfold Spec.Config.wmMem
      simp only [Bool.false_eq_true, ↓reduceIte, Spec.Config.m6ExtBytes, Spec.Config.m6SwitchedOff]
      rw [show Eq (Spec.FullHdr.At h hp) = bytes hp h.toBytes from rfl,
        bytes_slice hp h.toBytes 560 8 (by omega) (by omega), hsl] at hm
      dsimp only [R1]; framecalc
    · intro ext' m' hinit' _ _ hm'
      unfold Spec.Config.wmMem at hm'
      simp only [Bool.false_eq_true, ↓reduceIte, Spec.Config.m6ExtBytes,
        Spec.Config.m6SwitchedOff] at hm'
      dsimp only [R1] at hm'; refine hQ h ext' m' ⟨hm6.cfg, hinit'.1⟩ rfl rfl rfl ?_
      rw [show Eq (Spec.FullHdr.At h hp) = bytes hp h.toBytes from rfl,
        bytes_slice hp h.toBytes 560 8 (by omega) (by omega), hsl]
      framecalc
  · simp only [ite_eq_right hk]; exact hQ h ext m hm6 rfl rfl rfl hm

public theorem search_restarting_le :
    Proofs.Search.restartingSpec.Le Spec.Restart.restartingSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  refine ⟨h, array64 (hp - 2304#64) ext ⋆ R, (by rw [← sep_assoc]; exact hm), ?_⟩
  intro rt' rl' r m' _ _ h' hm'; exact hQ r h' ext m' hm6 rfl rfl rfl (by rw [sep_assoc]; exact hm')

public theorem search_restart_le :
    Proofs.Search.restartSpec.Le Spec.Restart.restartSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hsb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Restart.restartArrs ⊆ Spec.Search.searchArrs := by decide
  have hrnd : Spec.Restart.restartArrs.Nodup := by decide
  refine ⟨F0, F_cur, h, vs, _, hsb.dense, arrLensOk_sub hsub hlen, hw.witness,
    search_carve_noext Spec.Search.searchArrs_nodup hrnd hsub hp h ext vs hm, ?_⟩
  intro h' vs' m' hrpst hm'
  let vs'' := patchArr Spec.Restart.restartArrs vs' vs
  have hcf : h.CfgEq h' := by rw [hrpst.hdr_eq]; rfl
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hcf
  have hcv_eq : h'.cur_vars = h.cur_vars := by rw [hrpst.hdr_eq]; rfl
  have e_fd : vs''.frame_dec = vs.frame_dec :=
    (patchArr_mem (a := .frame_dec) (by decide)).trans hrpst.read_only_eq.2.2.1
  have e_gu : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [show vs''.glue_used = vs'.glue_used from patchArr_mem (a := .glue_used) (by decide)]
    exact hrpst.gu_pres 23 (by decide)
  have hs' := searchSparseInv_pres_arena hw
    (coreWitness_patch_unowned hrpst.witness hrpst.unowned_eq)
    hmv hcv_eq (by rw [hrpst.hdr_eq]; rfl) (by rw [hrpst.hdr_eq]; rfl)
    (by rw [hrpst.hdr_eq]; rfl) (by rw [hrpst.hdr_eq]; rfl)
    (patchArr_not_mem (a := .arena) (by decide)) (patchArr_not_mem (a := .watch_vec) (by decide))
    (patchArr_not_mem (a := .watch_stk) (by decide))
    (patchArr_not_mem (a := .last_learned) (by decide))
    (patchArr_not_mem (a := .mark) (by decide)) (patchArr_not_mem (a := .lit_mark) (by decide))
    e_gu (by rw [hrpst.hdr_eq]; exact hw.extend_len_le)
    (fun L h1 hL => by
      rw [e_fd, hcv_eq]; exact hw.frame_dec_ok L h1 (Nat.le_trans hL hrpst.cur_level_le))
  exact hQ h' ext vs'' m' hm6 hcf
    (searchHdrBounds_of_cfg hcf hsb hrpst.bounds
      (by rw [hrpst.hdr_eq]; exact hsb.tmp_len_le) (by rw [hrpst.hdr_eq]; exact hsb.min_clr_len_le))
    (arrLensOk_patch hcf hrpst.lens_ok hlen) hs' (by rw [hrpst.hdr_eq]; rfl)
    hrpst.cur_level_le (search_merge_noext Spec.Search.searchArrs_nodup hrnd hsub hcf hm')

private theorem searchReorderOk {h : Spec.FullHdr} {vs : Spec.ArrVals}
    (hd : Spec.Dense.DenseHdrBounds h) (hl : Spec.Dense.ArrLensOk h Spec.Search.searchArrs vs) :
    Spec.Reorder.ReorderOk h vs := by
  have hmv := hd.max_vars_lt; have hac := hd.arena_cap_lt; have hwc := hd.wcap_lt
  have hcv := hd.cur_vars_le; have hal := hd.arena_len_le; have hwl := hd.wlen_le
  unfold Ref.dimacsBound at hmv hac hwc
  have l_va := hl .values (by decide); change vs.values.length = 2 * h.max_vars.toNat at l_va
  have l_fl := hl .flags (by decide); change vs.flags.length = h.max_vars.toNat at l_fl
  have l_ar := hl .arena (by decide); change vs.arena.length = h.arena_cap.toNat at l_ar
  have l_wv := hl .watch_vec (by decide); change vs.watch_vec.length = 4 * h.max_vars.toNat at l_wv
  have l_ws := hl .watch_stk (by decide); change vs.watch_stk.length = h.wcap.toNat at l_ws
  have l_so := hl .wsort (by decide); change vs.wsort.length = 2 * h.max_vars.toNat at l_so
  have l_qp := hl .q_prev (by decide); change vs.q_prev.length = h.max_vars.toNat at l_qp
  have l_qn := hl .q_next (by decide); change vs.q_next.length = h.max_vars.toNat at l_qn
  have l_qs := hl .q_stamp (by decide); change vs.q_stamp.length = h.max_vars.toNat at l_qs
  have l_tm := hl .tarjan_mark (by decide)
  change vs.tarjan_mark.length = 2 * h.max_vars.toNat at l_tm
  have l_tr := hl .tarjan_reach (by decide)
  change vs.tarjan_reach.length = 2 * h.max_vars.toNat at l_tr
  have l_sc := hl .score (by decide); change vs.score.length = h.max_vars.toNat at l_sc
  have l_hp := hl .heap (by decide); change vs.heap.length = h.max_vars.toNat at l_hp
  have l_ps := hl .pos (by decide); change vs.pos.length = h.max_vars.toNat at l_ps
  exact
    { cur_vars_lt := by omega, arena_len_lt := by omega, wlen_lt := by omega
      vals_len := by omega, vals_lt := by omega, flags_len := by omega
      arena_ok := { len_le := hal, cap := l_ar, cap_lt := by omega }
      wvec_len := by omega, wstk_len := by omega, wsort_len := by omega
      q_prev_len := by omega, q_next_len := by omega, q_stamp_len := by omega
      tmk_even := by omega, tmk_len := by omega, trc_even := by omega, trc_len := by omega
      score_len := by omega, heap_len := by omega, pos_len := by omega }

public theorem search_reorder_le :
    Proofs.Search.reorderSpec.Le Spec.Reorder.reorderSpec := by
  rintro ⟨hp, _b, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hsb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Reorder.reorderArrs ⊆ Spec.Search.searchArrs := by decide
  have hrnd : Spec.Reorder.reorderArrs.Nodup := by decide
  have hm0 := search_carve_noext (R := R) Spec.Search.searchArrs_nodup hrnd hsub hp h ext vs hm
  refine ⟨h, vs, _, searchReorderOk hsb.dense hlen, by unfold Spec.Reorder.ReorderMem; exact hm0,
    ?_⟩
  intro r h' vs' m' ⟨_, _, _, _, _, _, heq⟩ hap _ hm'
  have hcf : h.CfgEq h' := by rw [heq]; rfl
  have hvw : Proofs.Search.searchView h' = Proofs.Search.searchView h := by rw [heq]; rfl
  let vs'' := patchArr Spec.Reorder.reorderArrs vs' vs
  unfold Spec.Reorder.ReorderMem at hm'
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hcf
  have hlen_sub : Spec.Dense.ArrLensOk h' Spec.Reorder.reorderArrs vs' :=
    ArrLensOk.congr_hdr hcf <|
      ArrLensOk.cons ((congrArg List.length hap.values_eq).trans (hlen .values (by decide))) <|
      ArrLensOk.cons ((congrArg List.length hap.flags_eq).trans (hlen .flags (by decide))) <|
      ArrLensOk.cons ((congrArg List.length hap.arena_eq).trans (hlen .arena (by decide))) <|
      ArrLensOk.cons
        ((congrArg List.length hap.watch_vec_eq).trans (hlen .watch_vec (by decide))) <|
      ArrLensOk.cons
        ((congrArg List.length hap.watch_stk_eq).trans (hlen .watch_stk (by decide))) <|
      ArrLensOk.cons (hap.wsort_len.trans (hlen .wsort (by decide))) <|
      ArrLensOk.cons (hap.q_prev_len.trans (hlen .q_prev (by decide))) <|
      ArrLensOk.cons (hap.q_next_len.trans (hlen .q_next (by decide))) <|
      ArrLensOk.cons (hap.q_stamp_len.trans (hlen .q_stamp (by decide))) <|
      ArrLensOk.cons (hap.tmk_len.trans (hlen .tarjan_mark (by decide))) <|
      ArrLensOk.cons (hap.trc_len.trans (hlen .tarjan_reach (by decide))) <|
      ArrLensOk.cons (hap.score_len.trans (hlen .score (by decide))) <|
      ArrLensOk.cons (hap.heap_len.trans (hlen .heap (by decide))) <|
      ArrLensOk.cons (hap.pos_len.trans (hlen .pos (by decide))) ArrLensOk.nil
  have e_ar : vs''.arena = vs.arena := (patchArr_mem (a := .arena) (by decide)).trans hap.arena_eq
  have e_wv : vs''.watch_vec = vs.watch_vec :=
    (patchArr_mem (a := .watch_vec) (by decide)).trans hap.watch_vec_eq
  have e_ws : vs''.watch_stk = vs.watch_stk :=
    (patchArr_mem (a := .watch_stk) (by decide)).trans hap.watch_stk_eq
  have e_fd : vs''.frame_dec = vs.frame_dec := patchArr_not_mem (a := .frame_dec) (by decide)
  have hcv_eq : h'.cur_vars = h.cur_vars := by rw [heq]; rfl
  have hcl_eq : h'.cur_level = h.cur_level := by rw [heq]; rfl
  have hcw'' := coreWitness_congr_hdr hcv_eq (by rw [heq]; rfl) (by rw [heq]; rfl)
    (by rw [heq]; rfl) (by rw [heq]; rfl) hcl_eq (by rw [heq]; rfl)
    ((patchArr_mem (a := .values) (by decide)).trans hap.values_eq)
    (patchArr_not_mem (a := .level) (by decide)) (patchArr_not_mem (a := .reason) (by decide))
    (patchArr_not_mem (a := .trail) (by decide)) (patchArr_not_mem (a := .trail_pos) (by decide))
    (patchArr_not_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hw.witness
  have hs' := searchSparseInv_pres_arena hw hcw'' hmv hcv_eq (by rw [heq]; rfl) (by rw [heq]; rfl)
    (by rw [heq]; rfl) (by rw [heq]; rfl) e_ar e_wv e_ws
    (patchArr_not_mem (a := .last_learned) (by decide))
    (patchArr_not_mem (a := .mark) (by decide)) (patchArr_not_mem (a := .lit_mark) (by decide))
    (congrArg (·[23]?) (patchArr_not_mem (a := .glue_used) (by decide)))
    (by rw [heq]; exact hw.extend_len_le)
    (by unfold Spec.Search.SearchFrameDecOk; rw [e_fd, hcv_eq, hcl_eq]; exact hw.frame_dec_ok)
  exact hQ r h' ext vs'' m' hm6 hcf (Proofs.Search.searchHdrBounds_of_view hvw hsb)
    (arrLensOk_patch hcf hlen_sub hlen) hs' hcl_eq (by rw [heq]; rfl)
    (search_merge_noext Spec.Search.searchArrs_nodup hrnd hsub hcf hm')

public theorem search_decide_le :
    Proofs.Search.decideSpec.Le Spec.Decide.decideSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hsb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Decide.decideArrs ⊆ Spec.Search.searchArrs := by decide
  have hdnd : Spec.Decide.decideArrs.Nodup := by decide
  refine ⟨F0, F_cur, h, ext, vs, _, hm6, hsb.dense, arrLensOk_sub hsub hlen, hw.witness,
    hw.frame_dec_ok, search_carve_m6 Spec.Search.searchArrs_nodup hdnd hsub hp h ext vs hm, ?_⟩
  intro r h' ext' vs' m' hm6' hdp _ _ hm'
  let vs'' := patchArr Spec.Decide.decideArrs vs' vs
  have hcf : h.CfgEq h' := by rw [hdp.hdr_eq]; rfl
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hcf
  have e_fd : vs''.frame_dec = vs'.frame_dec := patchArr_mem (a := .frame_dec) (by decide)
  have e_gu : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [show vs''.glue_used = vs'.glue_used from patchArr_mem (a := .glue_used) (by decide)]
    exact hdp.gu_pres 23 (by decide)
  have hs' := searchSparseInv_pres_arena hw (coreWitness_patch_unowned hdp.witness hdp.unowned_eq)
    hmv (by rw [hdp.hdr_eq]; rfl) (by rw [hdp.hdr_eq]; rfl) (by rw [hdp.hdr_eq]; rfl)
    (by rw [hdp.hdr_eq]; rfl) (by rw [hdp.hdr_eq]; rfl)
    (patchArr_not_mem (a := .arena) (by decide))
    (patchArr_not_mem (a := .watch_vec) (by decide))
    (patchArr_not_mem (a := .watch_stk) (by decide))
    (patchArr_not_mem (a := .last_learned) (by decide))
    (patchArr_not_mem (a := .mark) (by decide)) (patchArr_not_mem (a := .lit_mark) (by decide))
    e_gu (by rw [hdp.hdr_eq]; exact hw.extend_len_le) (by rw [e_fd]; exact hdp.frame_dec_ok)
  exact hQ r h' ext' vs'' m' hm6' hcf
    (searchHdrBounds_of_cfg hcf hsb hdp.bounds
      (by rw [hdp.hdr_eq]; exact hsb.tmp_len_le) (by rw [hdp.hdr_eq]; exact hsb.min_clr_len_le))
    (arrLensOk_patch hcf hdp.lens_ok hlen) hs' (by rw [hdp.hdr_eq]; rfl) hdp.ret_cases hdp.on_1
    (search_merge_m6 Spec.Search.searchArrs_nodup hdnd hsub hcf hm')

public theorem search_switchMode_le :
    (Proofs.Search.searchM6ScalarSpecWith [] Proofs.Search.empHdrFrame).Le
      Spec.Restart.switchModeSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hsb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Restart.switchModeArrs ⊆ Spec.Search.searchArrs := by decide
  have hnd : Spec.Restart.switchModeArrs.Nodup := by decide
  have hm0 : ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h Spec.Search.searchArrs vs ⋆
      swpSchedRegion h) ⋆ R) m := by
    simpa only [Spec.Search.SearchMem, Proofs.Search.empHdrFrame, sep_emp, sep_assoc] using hm
  have hcv_le := hsb.dense.cur_vars_le
  have hmx_lt := hsb.dense.max_vars_lt
  unfold Ref.dimacsBound at hmx_lt
  refine ⟨h, ext, vs, _, hm6,
    { cur_vars_lt := by omega
      flags_le := (hlen .flags (by decide)).symm ▸ hcv_le
      heap_le := (hlen .heap (by decide)).symm ▸ hcv_le
      pos_le := (hlen .pos (by decide)).symm ▸ hcv_le
      score_le := (hlen .score (by decide)).symm ▸ hcv_le
      q_stamp_le := (hlen .q_stamp (by decide)).symm ▸ hcv_le
      glue_used_len := hlen .glue_used (by decide) },
    search_carve_m6 Spec.Search.searchArrs_nodup hnd hsub hp h ext vs hm0, ?_⟩
  intro h' ext' vs' m' hpst hm'
  have hcf : h.CfgEq h' := by rw [hpst.hdr_eq]; rfl
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hcf
  let vs'' := patchArr Spec.Restart.switchModeArrs vs' vs
  have hlen_sub : Spec.Dense.ArrLensOk h' Spec.Restart.switchModeArrs vs' :=
    ArrLensOk.cons (by change vs'.flags.length = h'.max_vars.toNat
                       rw [hpst.ro_eq.1, hmv]; exact hlen .flags (by decide)) <|
    ArrLensOk.cons (by change vs'.heap.length = h'.max_vars.toNat
                       rw [hpst.heap_len_eq, hmv]; exact hlen .heap (by decide)) <|
    ArrLensOk.cons (by change vs'.pos.length = h'.max_vars.toNat
                       rw [hpst.pos_len_eq, hmv]; exact hlen .pos (by decide)) <|
    ArrLensOk.cons (by change vs'.score.length = h'.max_vars.toNat
                       rw [hpst.ro_eq.2.1, hmv]; exact hlen .score (by decide)) <|
    ArrLensOk.cons (by change vs'.q_stamp.length = h'.max_vars.toNat
                       rw [hpst.ro_eq.2.2, hmv]; exact hlen .q_stamp (by decide)) <|
    ArrLensOk.cons (by change vs'.glue_used.length = 64; exact hpst.gu_len) ArrLensOk.nil
  have e_ar : vs''.arena = vs.arena := patchArr_not_mem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs.watch_vec := patchArr_not_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs.watch_stk := patchArr_not_mem (a := .watch_stk) (by decide)
  have e_fd : vs''.frame_dec = vs.frame_dec := patchArr_not_mem (a := .frame_dec) (by decide)
  have e_gu : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [show vs''.glue_used = vs'.glue_used from patchArr_mem (a := .glue_used) (by decide)]
    exact hpst.gu_pres 23 (by decide)
  have hcv' : h'.cur_vars = h.cur_vars := by rw [hpst.hdr_eq]; rfl
  have hcl' : h'.cur_level = h.cur_level := by rw [hpst.hdr_eq]; rfl
  have hcw'' := coreWitness_congr_hdr hcv' (by rw [hpst.hdr_eq]; rfl) (by rw [hpst.hdr_eq]; rfl)
    (by rw [hpst.hdr_eq]; rfl) (by rw [hpst.hdr_eq]; rfl) hcl' (by rw [hpst.hdr_eq]; rfl)
    (patchArr_not_mem (a := .values) (by decide)) (patchArr_not_mem (a := .level) (by decide))
    (patchArr_not_mem (a := .reason) (by decide)) (patchArr_not_mem (a := .trail) (by decide))
    (patchArr_not_mem (a := .trail_pos) (by decide))
    (patchArr_not_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hw.witness
  have hs'' := searchSparseInv_pres_arena hw hcw'' hmv hcv' (by rw [hpst.hdr_eq]; rfl)
    (by rw [hpst.hdr_eq]; rfl) (by rw [hpst.hdr_eq]; rfl) (by rw [hpst.hdr_eq]; rfl)
    e_ar e_wv e_ws
    (patchArr_not_mem (a := .last_learned) (by decide))
    (patchArr_not_mem (a := .mark) (by decide)) (patchArr_not_mem (a := .lit_mark) (by decide))
    e_gu (by rw [hpst.hdr_eq]; exact hw.extend_len_le)
    (by unfold Spec.Search.SearchFrameDecOk; rw [e_fd, hcv', hcl']; exact hw.frame_dec_ok)
  have hm_out :
      (Spec.Search.SearchMem hp h' ext' vs'' ⋆ Proofs.Search.empHdrFrame hp h' ⋆ R) m' := by
    have hm3 := search_merge_m6 Spec.Search.searchArrs_nodup hnd hsub hcf hm'
    simpa only [Spec.Search.SearchMem, Proofs.Search.empHdrFrame, sep_emp, sep_assoc] using hm3
  exact hQ h' ext' vs'' m' hpst.m6 (by rw [hpst.hdr_eq]; rfl) (by rw [hpst.hdr_eq]; rfl)
    (by rw [hpst.hdr_eq]; rfl) (arrLensOk_patch hcf hlen_sub hlen) hs'' hm_out

public theorem search_parseDimacsBody_le :
    Proofs.Search.parseDimacsBodySpec.Le Spec.Parse.parseDimacsBodySpec := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X
    ⟨h, ext, vs, cnf_ptr, cnfBytes, i0, R,
      hcend, hfit, hi0, hhdr, hcv, hdcur, hcl0, hte0, hpr0, hal0, hoom0, hprob0, hinc0,
      hvals0, hwvec0, hm6, hsb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Parse.parseArrs ⊆ Spec.Search.preprocessArrs := by decide
  have hpnd : Spec.Parse.parseArrs.Nodup := by decide
  have hm00 : ((Eq (h.At hp) ⋆ ArrSet h Spec.Search.preprocessArrs vs) ⋆
      (array64 (hp - 2304#64) ext ⋆ (bytes cnf_ptr cnfBytes ⋆ swpSchedRegion h ⋆ R))) m := by
    dsimp only [Spec.Search.SearchPrepMem] at hm; exact sep_cast hm (by ac_rfl)
  have hm0 := arrSet_carve_mem hsub Spec.Search.preprocessArrs_nodup hpnd hp h vs hm00
  have hm_in : (bytes cnf_ptr cnfBytes ⋆ Spec.Parse.ParseM6Mem hp h ext vs ⋆
      (ArrSet h (Spec.Search.preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
        (swpSchedRegion h ⋆ R))) m := by
    dsimp only [Spec.Parse.ParseM6Mem]; exact sep_cast hm0 (by ac_rfl)
  have hpre : Spec.Parse.ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs :=
    { m6 := hm6
      bounds :=
        { dense := hsb.dense, mv_lt := hsb.mv_lt, mv_le_max := by have := hsb.bva_sum; omega
          nc_lt := hsb.nc_lt, delayed_cap_lt := hsb.delayed_cap_lt
          extend_cap_lt := hsb.extend_cap_lt, extend_len_le := hw.extend_len_le
          tmp_len_le := hsb.tmp_len_le }
      lens := arrLensOk_sub hsub hlen, cend_eq := hcend, cnf_fit := hfit
      i0_le := hi0, header_ok := hhdr, cur_vars_eq := hcv, d_cur_eq := hdcur
      cur_level_zero := hcl0, trail_end_zero := hte0, propagated_zero := hpr0
      arena_len_zero := hal0, oom_zero := hoom0, probing_zero := hprob0
      inconsistent_zero := hinc0, values_zero := hvals0, wvec_zero := hwvec0
      sparse := ⟨F_cur,
        { witness := hw.witness, watch_ok := hw.watch_ok, cur_level_zero := hcl0
          marks_clear := hw.marks_clear, arena_nodup := hw.arena_nodup
          last_learned := hw.last_learned, first_red_ok := hw.first_red_ok
          extend_len_le := hw.extend_len_le
          dense_zero := hw.dense_zero }⟩ }
  refine ⟨cnf_ptr, cnfBytes, i0, h, ext, vs, _, hpre, hm_in, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let vs'' := patchArr Spec.Parse.parseArrs vs' vs
  have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.Parse.parseArrs vs') ⋆
      (ArrSet h (Spec.Search.preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
        (array64 (hp - 2304#64) ext' ⋆ (bytes cnf_ptr cnfBytes ⋆ swpSchedRegion h ⋆ R)))) m' := by
    dsimp only [Spec.Parse.ParseM6Mem] at hm'; exact sep_cast hm' (by ac_rfl)
  have hm2 := arrSet_merge_mem hsub Spec.Search.preprocessArrs_nodup hpnd hp
    (h := h) (h' := h') hpst.cfg hm1
  have hm_out : (bytes cnf_ptr cnfBytes ⋆ Spec.Search.SearchPrepMem hp h' ext' vs'' ⋆ R) m' := by
    dsimp only [Spec.Search.SearchPrepMem]
    rw [← swpSchedRegion_cfgEq hpst.cfg] at hm2
    exact sep_cast hm2 (by ac_rfl)
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hpst.cfg
  have hsb' := searchHdrBounds_of_cfg hpst.cfg hsb hpst.bounds.dense hpst.bounds.tmp_len_le
    (by rw [hpst.min_clr_len, hmv]; exact hsb.min_clr_len_le)
  refine hQ r h' ext' vs'' m' hpst.m6 hpst.cfg hsb' (arrLensOk_patch hpst.cfg hpst.lens hlen)
    hpst.ret_cases hpst.fuel hpst.oom_ok hpst.probing hpst.r20_unsat (fun hr1 => ?_)
    hpst.unit_trace hm_out
  obtain ⟨cnf, hc_ok, ⟨F_cur', hw'⟩, hcl0'⟩ := hpst.r1_inv hr1
  have e_ar : vs''.arena = vs'.arena := patchArr_mem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs'.watch_vec := patchArr_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := patchArr_mem (a := .watch_stk) (by decide)
  have e_ll : vs''.last_learned = vs'.last_learned := patchArr_mem (a := .last_learned) (by decide)
  have e_gu : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [show vs''.glue_used = vs'.glue_used from patchArr_mem (a := .glue_used) (by decide),
      hpst.glue_used23_eq]
  refine ⟨cnf, hc_ok, ⟨F_cur',
    { witness := coreWitness_patch_owned Spec.Parse.parseArrs hw'.witness (by decide)
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hw'.watch_ok rfl rfl rfl rfl e_ar e_wv e_ws
      frame_dec_ok := Spec.Search.searchFrameDecOk_of_zero hcl0' _
      marks_clear := marksClear_congr rfl (patchArr_mem (a := .mark) (by decide))
        (patchArr_mem (a := .lit_mark) (by decide)) hw'.marks_clear
      arena_nodup := by rw [e_ar]; exact hw'.arena_nodup
      last_learned := by rw [e_ar, e_ll]; exact hw'.last_learned
      first_red_ok := by rw [e_ar]; exact hw'.first_red_ok
      extend_len_le := hw'.extend_len_le, dense_zero := hw'.dense_zero
      swp_sched_len_le := by rw [e_gu, hmv]; exact hw.swp_sched_len_le }⟩, hcl0'⟩

private def initVsOfDynArrs (h : FullHdr)
    (a : Spec.Internal.InitDynArrs h.max_vars.toNat h.arena_cap.toNat h.wcap.toNat
      h.delayed_cap.toNat h.red_cap.toNat h.extend_cap.toNat h.scratch_cap.toNat) : Spec.ArrVals :=
  let mx := h.max_vars.toNat
  let md := Spec.Internal.fullMinDepthOf mx
  { values := List.replicate (2 * mx) 0#8
    lit_mark := List.replicate (2 * mx) 0#8
    mark := List.replicate mx 0#8
    flags := List.replicate mx 0#32
    level := List.replicate mx 0#32
    reason := List.replicate mx 0xFFFFFFFF#32
    trail := a.trl
    trail_pos := a.tpos
    tmp_lits := a.tmp
    min_clr := a.mclr
    frame_trail := List.replicate (mx + 1) 0#32
    frame_dec := List.replicate (mx + 1) 0xFFFFFFFF#32
    watch_vec := List.replicate (4 * mx) 0#32
    repr := (List.range (2 * mx)).map (BitVec.ofNat 32)
    min_stk := List.replicate (2 * md) 0#32
    arena := a.arena
    watch_stk := a.wstk
    walk_vals := List.replicate (2 * mx) 0#8
    phases := List.replicate mx 0#8
    phases_target := List.replicate mx 0#8
    phases_best := List.replicate mx 0#8
    walk_best := List.replicate mx 1#8
    heap := List.replicate mx 0#32
    pos := List.replicate mx 0xFFFFFFFF#32
    shrink_stk := a.shrk
    q_prev := List.replicate mx 0xFFFFFFFF#32
    q_next := List.replicate mx 0xFFFFFFFF#32
    q_stamp := List.replicate mx 0#32
    wsort := a.wsort
    work_stk1 := a.ws1
    work_stk2 := a.ws2
    tarjan_mark := List.replicate (2 * mx) 0#32
    tarjan_reach := List.replicate (2 * mx) 0#32
    score := List.replicate mx 0#64
    sim_sig := List.replicate mx 0#64
    glue_used := List.replicate 64 0#32
    last_learned := List.replicate 16 0xFFFFFFFF#32
    delayed := a.del
    red_refs := a.red
    extend_stk := a.ext
    scratch_buf := a.sbuf }

private theorem init_arrs_mem_to_arrSet {hd : FullHdr} {avail : Nat}
    (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    {m : Mem 64} (hm : Spec.Internal.initStateArrsMem hd avail a m) :
    (ArrSet hd ArrayFieldTag.all (initVsOfDynArrs hd a) ⋆ Spec.Internal.initPad hd avail) m := by
  unfold Spec.Internal.initStateArrsMem Spec.Internal.initZeroedPart1Arrs
    Spec.Internal.initZeroedPart2Arrs Spec.Internal.initDynArrsMem Spec.Internal.initPad
    Spec.Internal.initPadBytes Spec.Internal.initPadU32A Spec.Internal.initPadU32B
    Spec.Internal.initPadU32C at hm
  unfold ArrSet ArrayFieldTag.all ArrayFieldTag.coreArrays ArrayFieldTag.scratchArrays
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL,
    sep_emp, arrset_simp, initVsOfDynArrs, i8, i32, array64_eq_array] at hm ⊢
  dsimp only [Spec.Internal.initPad, Spec.Internal.initPadBytes, Spec.Internal.initPadU32A,
    Spec.Internal.initPadU32B, Spec.Internal.initPadU32C]
  framecalc using hm

private theorem init_arr_regions_to_init_regs {hd : FullHdr} {avail : Nat}
    (hmd : hd.min_depth.toNat = Spec.Internal.fullMinDepthOf hd.max_vars.toNat)
    {m : Mem 64}
    (hm : (Proofs.Search.ArrRegionSet hd ArrayFieldTag.all ⋆ Spec.Internal.initPad hd avail) m) :
    Proofs.Internal.initArrsRegionsMem hd avail m := by
  unfold Proofs.Search.ArrRegionSet ArrayFieldTag.all ArrayFieldTag.coreArrays
    ArrayFieldTag.scratchArrays expectedArrLen ArrayFieldTag.ptr ArrayFieldTag.elemTy
    Ty.bytes Ty.size i8 i32 i64 at hm
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL,
    sep_emp, hmd] at hm
  have h1 : (8 + 7) / 8 = 1 := rfl
  have h4 : (32 + 7) / 8 = 4 := rfl
  have h8 : (64 + 7) / 8 = 8 := rfl
  simp only [h1, h4, h8, Nat.mul_one, show ∀ n : Nat, 2 * n * 4 = 8 * n from fun _ => by omega,
    show ∀ n : Nat, 4 * n * 4 = 16 * n from fun _ => by omega,
    show ∀ n : Nat, 3 * n * 4 = 12 * n from fun _ => by omega,
    show 64 * 4 = 256 from rfl, show 16 * 4 = 64 from rfl,
    Nat.mul_comm hd.max_vars.toNat 4, Nat.mul_comm hd.max_vars.toNat 8,
    Nat.mul_comm (hd.max_vars.toNat + 1) 4, Nat.mul_comm hd.arena_cap.toNat 4,
    Nat.mul_comm hd.wcap.toNat 4, Nat.mul_comm hd.red_cap.toNat 4,
    Nat.mul_comm hd.extend_cap.toNat 4, Nat.mul_comm hd.scratch_cap.toNat 4] at hm
  dsimp only [Proofs.Internal.initArrsRegionsMem, Spec.Internal.initPad] at hm ⊢
  framecalc using hm

private theorem init_sparse_inv_empty {h0 : FullHdr} {hp : BitVec 64} {avail : Nat}
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {j : Nat} {rest : List UInt8}
    {fuel : BitVec 64}
    (hsOk : Spec.Internal.InitStateHdrOk h0 hp avail cnf_ptr cnfBytes j rest fuel)
    (a : Spec.Internal.InitDynArrs h0.max_vars.toNat h0.arena_cap.toNat h0.wcap.toNat
      h0.delayed_cap.toNat h0.red_cap.toNat h0.extend_cap.toNat h0.scratch_cap.toNat) :
    let vs0 := initVsOfDynArrs h0 a
    Spec.Search.SearchSparseInv (shiftDownCnf CNF.empty) h0 vs0 := by
  intro vs0
  have hh := hsOk.header_eq
  have hcv : h0.cur_vars = h0.d.mv := by rw [← hh]; cases h0; rfl
  have hal : h0.arena_len = 0#64 := by rw [← hh]; rfl
  have hwl : h0.wlen = 1#64 := by rw [← hh]; rfl
  have hte : h0.trail_end = 0#64 := by rw [← hh]; rfl
  have hcl : h0.cur_level = 0#64 := by rw [← hh]; rfl
  have hinc : h0.inconsistent = 0#64 := by rw [← hh]; rfl
  have hdm : h0.dense_mode = 0#64 := by rw [← hh]; rfl
  have hex : h0.extend_len = 0#64 := by rw [← hh]; rfl
  have hal0 : h0.arena_len.toNat = 0 := by rw [hal]; rfl
  have hwl1 : h0.wlen.toNat = 1 := by rw [hwl]; rfl
  have hte0 : h0.trail_end.toNat = 0 := by rw [hte]; rfl
  have hcl0 : h0.cur_level.toNat = 0 := by rw [hcl]; rfl
  have hrefs : arenaClauseRefs vs0.arena h0.arena_len.toNat = [] := by
    rw [hal0]; rfl
  have hw0 : ∀ l, watchOff vs0.watch_vec l = 0 ∧ watchSize vs0.watch_vec l = 0 := fun l => by
    simp only [watchOff, watchSize, vs0, initVsOfDynArrs, List.getElem?_replicate]
    constructor <;> split <;> rfl
  have hlay : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk :=
    { bounds := fun l _ => by rw [hwl1, (hw0 l).1, (hw0 l).2]; omega
      pos_off := fun l _ h => by rw [(hw0 l).2] at h; omega
      disjoint := fun l1 _ _ _ _ h => by rw [(hw0 l1).2] at h; omega
      no_sentinel := fun l _ _ h => by rw [(hw0 l).2] at h; omega }
  have hwat : DenseWatchLargeOk h0 vs0 := fun _ l _ =>
    ⟨by rw [(hw0 l).2]; simp [Spec.Arena.arenaWatchLargePairs],
     fun _ hm => by rw [(hw0 l).2] at hm; simp [Spec.Arena.arenaWatchLargePairs] at hm⟩
  have hcw : CoreWitnessInv (shiftDownCnf CNF.empty) [] h0 vs0 :=
    { ext_sound := ⟨fun _ h => by simp at h,
        fun hu =>
          absurd ((Ref.cnf_sat_cnfOfClauses_iff (fun _ => true) []).mpr fun _ hc => nomatch hc)
            ((Std.Sat.CNF.unsat_iff_not_sat.mp hu) (fun _ => true))⟩
      inconsistent_sound := fun h => absurd hinc h
      arena :=
        { len_ok := Or.inl hal0
          refs_wf := fun _ h => by rw [hrefs] at h; cases h
          shrk_term := fun _ h => by rw [hrefs] at h; cases h
          lits_lt := fun _ h => by rw [hrefs] at h; cases h
          entails := fun _ h => by rw [hrefs] at h; cases h }
      watches := by
        unfold ModeWatchesInv
        rw [ite_eq_left hdm]
        exact ⟨hlay, fun l _ => by rw [(hw0 l).2]; exact .empty⟩
      cur_level_le := by rw [hcl0, hte0]; omega
      trail_lits_lt := fun i hi => by omega
      trail_vars_nodup := fun i _ hi => by omega
      vals_domain := fun l _ => by
        left; simp [vs0, initVsOfDynArrs, List.getElem?_replicate]; split <;> rfl
      vals_neg_iff := fun l _ =>
        ⟨fun h => by
          simp only [vs0, initVsOfDynArrs, List.getElem?_replicate] at h
          split at h <;> exact absurd h (by decide),
         fun h => by
          simp only [vs0, initVsOfDynArrs, List.getElem?_replicate] at h
          split at h <;> exact absurd h (by decide)⟩
      trail_vals_true := fun i hi => by omega
      vals_pos_on_trail := fun l _ h1 _ => by
        simp only [vs0, initVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      vals_lvl_le := fun l _ h1 => by
        simp only [vs0, initVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      dec_earliest := fun i _ hi => by omega
      levels_inhabited := fun L h1 hL => by omega
      vals_level0_sound := fun l _ h1 => by
        simp only [vs0, initVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      trail_pos_inv := fun i hi => by omega
      vals_level0_rsn_none := fun l _ h1 => by
        simp only [vs0, initVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      frame_trail_lt := fun L hL => by
        rw [hcl0] at hL; have hLz : L = 0 := Nat.le_zero.mp hL; subst hLz; simp [hte0]
      frame_trail_mono := fun L1 L2 _ hL2 => by
        simp only [vs0, initVsOfDynArrs, List.getElem?_replicate]
        split <;> split <;> simp
      frame_trail_before_lt := fun L h1 hL => by omega
      reason_inv := fun idx hi => by omega
      reason_lit_mem := fun idx hi => by omega
      srch_ok := fun _ h => by rw [hrefs] at h; cases h }
  refine ⟨[],
    { witness := hcw
      watch_ok := hwat
      frame_dec_ok := Spec.Search.searchFrameDecOk_of_zero hcl _
      marks_clear :=
        ⟨fun v _ => by simp [vs0, initVsOfDynArrs, List.getElem?_replicate]; split <;> rfl,
         fun l _ => by simp [vs0, initVsOfDynArrs, List.getElem?_replicate]; split <;> rfl⟩
      arena_nodup := fun _ h => by rw [hrefs] at h; cases h
      last_learned := fun i _ => Or.inl (by
        simp only [vs0, initVsOfDynArrs, List.getElem?_replicate]
        split <;> rfl)
      first_red_ok := Or.inl (by rw [← hh]; rfl)
      extend_len_le := by rw [hex]; simp
      dense_zero := hdm
      swp_sched_len_le := by
        have h23 : (List.replicate 64 (0#32 : BitVec 32))[23]? = some 0#32 := rfl
        change (((List.replicate 64 (0#32 : BitVec 32))[23]?.getD 0#32).toNat ≤ _)
        rw [h23]; simp }⟩

public theorem search_initWorkspace_le :
    Proofs.Search.initWorkspaceSpec.Le Spec.Internal.kissatInitWorkspaceFullSpec := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hFail, hOk⟩
  refine ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hFail, ?_⟩
  · intro h0 ext0 a j rest m' hp hav3456 hext0 hsOk hm'
    let vs0 := initVsOfDynArrs h0 a
    let mx0 := h0.max_vars.toNat
    let used0 := Spec.Internal.fullFixedBytes mx0 + 4 * h0.arena_cap.toNat + 4 * h0.wcap.toNat +
      12 * h0.delayed_cap.toNat + 4 * h0.red_cap.toNat + 4 * h0.extend_cap.toNat +
      4 * h0.scratch_cap.toNat
    let Pad : Mem 64 → Prop :=
      Spec.Internal.initPadBytes h0 ⋆ Spec.Internal.initPadU32A h0 ⋆
        Spec.Internal.initPadU32B h0 ⋆ Spec.Internal.initPadU32C h0 ⋆
        region (h0.scratch_buf + BitVec.ofNat 64 (4 * h0.scratch_cap.toNat))
          ((avail.toNat - 2304) - used0)
    have hh := hsOk.header_eq
    have hpt := hsOk.ptrs_eq
    have hswp_eq : swpSchedRegion h0 =
        region (h0.last_learned + 64#64) (Spec.Internal.u32FullBytes mx0) := by
      unfold swpSchedRegion swpSchedBytes Spec.Internal.u32FullBytes
      have h1 : h0.arena = (Spec.Internal.initPtrsUpd h0 hp mx0).arena :=
        congrArg FullHdr.arena hpt.symm
      have h2 : h0.last_learned = (Spec.Internal.initPtrsUpd h0 hp mx0).last_learned :=
        congrArg FullHdr.last_learned hpt.symm
      have har_eq : h0.arena =
          h0.last_learned + 64#64 +
            BitVec.ofNat 64 (((4 * (h0.max_vars.toNat + 1) + 7) / 8) * 8) := by
        rw [h1, h2]; rfl
      rw [har_eq, BitVec.add_sub_cancel]
    have hhp_ne : hp ≠ 0#64 := by
      have hp_to : hp.toNat = work_base.toNat + 2304 := by grind
      intro hz; rw [hz] at hp_to; simp at hp_to
    have hm60 : M6Geom hp ext0 :=
      { cfg := by change 2304 ≤ (work_base + 2304#64).toNat; grind
        len := hext0 }
    have hcv_eq : h0.cur_vars = h0.d.mv := by rw [← hh]; cases h0; rfl
    have hal_eq : h0.arena_len = 0#64 := by rw [← hh]; rfl
    have hwl_eq : h0.wlen = 1#64 := by rw [← hh]; rfl
    have hte_eq : h0.trail_end = 0#64 := by rw [← hh]; rfl
    have hpr_eq : h0.propagated = 0#64 := by rw [← hh]; rfl
    have htmp_eq : h0.tmp_len = 0#64 := by rw [← hh]; rfl
    have hmclr_eq : h0.min_clr_len = 0#64 := by rw [← hh]; rfl
    have hmd_eq : h0.min_depth.toNat = Spec.Internal.fullMinDepthOf h0.max_vars.toNat := by
      have := Proofs.Internal.fullMinDepthOf_le h0.max_vars.toNat
      have hmx := hsOk.max_vars_lt; unfold Ref.dimacsBound at hmx
      rw [← hpt]
      dsimp only [Spec.Internal.initPtrsUpd]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmd_le : h0.min_depth.toNat ≤ 1000 := by
      rw [hmd_eq]; exact Proofs.Internal.fullMinDepthOf_le _
    have hsb0 : Spec.Search.SearchHdrBounds h0 :=
      { dense :=
          { max_vars_lt := hsOk.max_vars_lt
            arena_cap_lt := hsOk.arena_cap_lt
            wcap_lt := hsOk.wcap_lt
            cur_vars_le := by rw [hcv_eq, hsOk.max_vars_eq]; omega
            arena_len_le := by rw [hal_eq]; simp
            wlen_le := by rw [hwl_eq]; exact hsOk.wcap_pos
            trail_end_le := by rw [hte_eq]; simp
            propagated_le := by rw [hpr_eq]; simp }
        tmp_len_le := by rw [htmp_eq]; simp
        min_clr_len_le := by rw [hmclr_eq]; simp
        mv_lt := hsOk.mv_lt
        nc_lt := hsOk.nc_lt
        bva_sum := by
          have hbva : h0.bva_cap = h0.max_vars - h0.d.mv := by rw [← hh]; rfl
          have hle : h0.d.mv.toNat ≤ h0.max_vars.toNat := by rw [hsOk.max_vars_eq]; omega
          rw [hbva, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
          omega
        delayed_cap_lt := hsOk.delayed_cap_lt
        red_cap_lt := hsOk.red_cap_lt
        extend_cap_lt := hsOk.extend_cap_lt
        scratch_cap_lt := hsOk.scratch_cap_lt }
    have hlen0 : Spec.Dense.ArrLensOk h0 ArrayFieldTag.all vs0 := fun t _ => by
      rcases a.ok with ⟨htrl, htpos, htmp, hmclr, hshrk, hws, hws1, hws2, har, hwc, hdel,
        hred, hext, hsbuf⟩
      change (Spec.ArrVals.get vs0 t).length = Spec.Dense.expectedArrLen h0 t
      cases t <;>
        (dsimp only [Spec.ArrVals.get, ArrayFieldTag.elemTy, Val, Spec.Dense.expectedArrLen,
          vs0, initVsOfDynArrs]
         try rw [hmd_eq]
         try rw [List.length_replicate]
         try rw [List.length_map, List.length_range]
         all_goals first
           | rfl | exact htrl | exact htpos | exact htmp | exact hmclr | exact hshrk
           | exact hws | exact hws1 | exact hws2 | exact har | exact hwc | exact hdel
           | exact hred | exact hext | exact hsbuf)
    have hreg : ∀ m_body,
        (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
          Proofs.Search.ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
        region work_base avail.toNat m_body := by
      intro m_body hbdy
      have hg : Proofs.Internal.InitGeom h0 hp (avail.toNat - 2304) :=
        { mx_lt := hsOk.max_vars_lt, ac_lt := hsOk.arena_cap_lt, wc_lt := hsOk.wcap_lt
          dc_lt := hsOk.delayed_cap_lt, rc_lt := hsOk.red_cap_lt, ec_lt := hsOk.extend_cap_lt
          sc_lt := hsOk.scratch_cap_lt, avail_ge := hsOk.avail_ge, hp_fit := hsOk.hp_fit
          hsize := hsOk.hsize, ptrs_eq := hsOk.ptrs_eq, watch_stk_eq := hsOk.watch_stk_eq
          delayed_eq := hsOk.delayed_eq, red_refs_eq := hsOk.red_refs_eq
          extend_stk_eq := hsOk.extend_stk_eq, scratch_buf_eq := hsOk.scratch_buf_eq }
      have hbdy0 : (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
          Proofs.Search.ArrRegionSet h0 ArrayFieldTag.all ⋆
            Spec.Internal.initPad h0 (avail.toNat - 2304)) m_body := by
        dsimp only [Spec.Internal.initPad, Pad] at hbdy ⊢
        rw [hswp_eq] at hbdy
        framecalc using hbdy
      have hbdy1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
          (Proofs.Search.ArrRegionSet h0 ArrayFieldTag.all ⋆
            Spec.Internal.initPad h0 (avail.toNat - 2304))) m_body := by
        have hwb : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
        rw [← hwb]; framecalc using hbdy0
      have hm1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
          region (hp + 1152#64) ((avail.toNat - 2304) - 1152)) m_body :=
        sep_mono_r
          (fun _ hx => Proofs.Internal.initArrsRegionsMem_to_region hg
            (init_arr_regions_to_init_regs hmd_eq hx))
          hbdy1
      have hsum1 : avail.toNat - 2304 = 1152 + ((avail.toNat - 2304) - 1152) := by
        omega
      have hsp_hp : region hp (avail.toNat - 2304) =
          (region hp 1152 ⋆ region (hp + 1152#64) ((avail.toNat - 2304) - 1152)) := by
        have hsp := region_split (a := hp) (n1 := 1152) (n2 := (avail.toNat - 2304) - 1152)
          (by omega)
        rwa [← hsum1] at hsp
      have hsum2 : avail.toNat = 2304 + (avail.toNat - 2304) := by omega
      have hsp_wb : region work_base avail.toNat =
          (region work_base 2304 ⋆ region hp (avail.toNat - 2304)) := by
        have hsp := region_split (a := work_base) (n1 := 2304) (n2 := avail.toNat - 2304)
          (by omega)
        rwa [← hsum2] at hsp
      rw [hsp_wb, hsp_hp]
      framecalc using hm1
    have hm_out : (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
        ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆ R) m' := by
      rw [BitVec.add_sub_cancel]
      have hm1 : ((bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp)) ⋆
          (ArrSet h0 ArrayFieldTag.all vs0 ⋆ Spec.Internal.initPad h0 (avail.toNat - 2304)) ⋆
            R) m' :=
        sep_mono_mid (fun _ hx => init_arrs_mem_to_arrSet a hx) hm'
      dsimp only [Spec.Internal.initPad] at hm1
      dsimp only [Pad]; rw [hswp_eq]
      framecalc using hm1
    exact hOk h0 ext0 vs0 j rest Pad m' hhp_ne hm60 hsb0 hmd_le hlen0
      (init_sparse_inv_empty hsOk a) hsOk.parse_ok hsOk.j_le hsOk.drop_eq
      (by rw [← hh]; cases h0; rfl) hsOk.d_cur_eq (by rw [← hh]; rfl) (by rw [← hh]; rfl)
      (by rw [← hh]; rfl) (by rw [← hh]; rfl) (by rw [← hh]; rfl) (by rw [← hh]; rfl)
      (by rw [← hh]; rfl) (by rw [← hh]; rfl) (by rw [← hh]; rfl) rfl rfl hreg hm_out

public theorem search_rephase_le :
    Proofs.Search.rephaseSpec.Le Spec.Walk.rephaseSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hsb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Walk.walkArrs ⊆ Spec.Search.searchArrs := by decide
  have hwnd := Spec.Walk.walkArrs_nodup
  refine ⟨h, F0, F_cur, ext, vs, _, hm6, ⟨hsb.dense, hsb.scratch_cap_lt⟩, hsb.delayed_cap_lt,
    arrLensOk_sub hsub hlen, hw.witness, hw.watch_ok, hw.marks_clear.2, hw.arena_nodup,
    hw.dense_zero, search_carve_m6 Spec.Search.searchArrs_nodup hwnd hsub hp h ext vs hm, ?_⟩
  intro unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
    ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim' ext' vs' m' _ hm6' hwb' hlen' hunown
    hgu23 hcw' hdw' hlm' hnd' hperm _ hcl_le hfl_le hfd_cl hm'
  let h' := Spec.Walk.rephaseHdr h unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql'
    ta' ba' oom' fuel' ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim'
  let vs'' := patchArr Spec.Walk.walkArrs vs' vs
  have hcf : h.CfgEq h' := rfl
  have hsb' := searchHdrBounds_of_cfg hcf hsb hwb'.dense hsb.tmp_len_le hsb.min_clr_len_le
  have e_ar : vs''.arena = vs'.arena := patchArr_mem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs'.watch_vec := patchArr_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := patchArr_mem (a := .watch_stk) (by decide)
  have e_fd : vs''.frame_dec = vs'.frame_dec := patchArr_mem (a := .frame_dec) (by decide)
  have e_mk : vs''.mark = vs.mark := patchArr_not_mem (a := .mark) (by decide)
  have e_lm : vs''.lit_mark = vs'.lit_mark := patchArr_mem (a := .lit_mark) (by decide)
  have e_ll : vs''.last_learned = vs.last_learned :=
    patchArr_not_mem (a := .last_learned) (by decide)
  have e_gu : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [show vs''.glue_used = vs'.glue_used from patchArr_mem (a := .glue_used) (by decide), hgu23]
  have hs' := searchSparseInv_build hw (coreWitness_patch_unowned hcw' hunown)
    (Proofs.Dense.denseWatchLargeOk_congr hdw' rfl rfl rfl rfl e_ar e_wv e_ws)
    (by
      by_cases hcz : h'.cur_level = 0#64
      · exact Spec.Search.searchFrameDecOk_of_zero hcz _
      · intro L h1 hL; rw [e_fd, hfd_cl hcz]; exact hw.frame_dec_ok L h1 (Nat.le_trans hL hcl_le))
    ⟨by unfold Spec.Search.VarMarksClear at *; rw [e_mk]; exact hw.marks_clear.1,
     by unfold Spec.Search.LitMarksClear; rw [e_lm]; exact hlm'⟩
    (by rw [e_ar]; exact hnd')
    (fun i hi => by
      rw [e_ar, e_ll]
      change (vs.last_learned[i]?.getD 0xFFFFFFFF#32) = 0xFFFFFFFF#32 ∨
        (vs.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈
          arenaClauseRefs vs'.arena h'.arena_len.toNat
      have hal : h'.arena_len.toNat = h.arena_len.toNat := rfl
      rw [hal, hperm.1]; exact hw.last_learned i hi)
    (by
      rw [Spec.Dense.FirstReducibleOk, e_ar]
      have hal : h'.arena_len.toNat = h.arena_len.toNat := rfl
      have hfr : h'.first_reducible = h.first_reducible := rfl
      rw [hal, hfr, hperm.1]; exact hw.first_red_ok)
    hw.extend_len_le hw.dense_zero rfl e_gu
  exact hQ h' ext' vs'' m' hm6' hcf hsb' (arrLensOk_patch hcf hlen' hlen) hs' hcl_le hfl_le
    (search_merge_m6 Spec.Search.searchArrs_nodup hwnd hsub hcf hm')

end LeanQbe.T.Examples.Kissat.Proofs.Full
