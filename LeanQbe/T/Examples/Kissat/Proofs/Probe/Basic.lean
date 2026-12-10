/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Probe.Base
public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Framing, `ProbeMem` Splits & Invariant Transport Helpers (`Proofs.Probe.Basic`)

Provides:
1. `ProbeDenseInvW` / `ProbeDenseInv` for dense-mode probing phases.
2. Footprint subset / `ArrSet` carve-and-merge lemmas over `probeArrs` (`39` arrays).
3. `ProbeCoreView` (`probeView`) non-witness header update transport (`probing`, `probings`,
   `probe_limit`, `glue_used`).
4. Postcondition transport across `enter_dense_mode*`, `forward_dense_roundtrip`,
   `resume_sparse_nosort`, and `transitive_reduction`, plus `wmMem` splitting via
   `Proofs.Tiers.fullHdr_eq_switched_sep`.

`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Proofs.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Dense-Mode Probing Invariant & Footprint Lemmas -/

/-- Explicit-witness dense-mode probing invariant (`ProbeSparseInvW` with `dense_mode ≠ 0#64`). -/
public structure ProbeDenseInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  witness : CoreWitnessInv F0 F_cur h vs
  watch_ok : DenseWatchLargeOk h vs
  cur_level_zero : h.cur_level = 0#64
  marks_clear : ProbeMarksZero h vs.mark vs.lit_mark
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  last_learned : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena
  dense_nz : h.dense_mode ≠ 0#64
  swp_sched_len_le : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1

/-- Existentially witnessed dense-mode probing invariant (`ProbeDenseInv`). -/
@[expose] public def ProbeDenseInv (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) : Prop :=
  ∃ F_cur, ProbeDenseInvW F0 F_cur h vs

public theorem probeArrs_nodup : probeArrs.Nodup := by decide
public theorem probeArrs_length : probeArrs.length = 39 := by decide
public theorem enterDenseArrs_subset_probeArrs : enterDenseArrs ⊆ probeArrs := by decide
public theorem resumeSparseArrs_subset_probeArrs : resumeSparseArrs ⊆ probeArrs := by decide
public theorem transReductionArrs_subset_probeArrs : transReductionArrs ⊆ probeArrs := by decide
public theorem flags_mem_probeArrs : ArrayFieldTag.flags ∈ probeArrs := by decide
public theorem glueUsed_mem_probeArrs : ArrayFieldTag.glue_used ∈ probeArrs := by decide

/-- Merge updated array values for subset `sub` onto existing `ArrVals`. -/
@[expose] public def mergeArrVals (sub : List ArrayFieldTag) (vs' vs : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a

public theorem mergeArrVals_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ sub) : mergeArrVals sub vs' vs a = vs' a := by
  unfold mergeArrVals
  rw [ArrVals.get_ofFn]
  simp [ha]

public theorem mergeArrVals_not_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ sub) : mergeArrVals sub vs' vs a = vs a := by
  unfold mergeArrVals
  rw [ArrVals.get_ofFn]
  simp [ha]

/-! ## 2. `ProbeMem` Carve/Merge & `wmMem` Splitting -/

public theorem probeMem_carve_sub (sub : List ArrayFieldTag) (hsub : sub ⊆ probeArrs)
    (hnd : sub.Nodup) (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (Rest : Mem 64 → Prop) (m : Mem 64)
    (hm : (ProbeMem hp h ext vs ⋆ Rest) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h sub vs ⋆
      (ArrSet h (probeArrs.filter (· ∉ sub)) vs ⋆ swpSchedRegion h ⋆ Rest)) m := by
  unfold ProbeMem at hm
  rw [ArrSet.carve sub hsub probeArrs_nodup hnd] at hm
  framecalc using hm

public theorem probeMem_merge_sub (sub : List ArrayFieldTag) (hsub : sub ⊆ probeArrs)
    (hnd : sub.Nodup) (hp : BitVec 64) {h h' : FullHdr} (hc : h.CfgEq h')
    {ext' : List (BitVec 64)} {vs vs' : ArrVals} {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (probeArrs.filter (· ∉ sub)) vs ⋆ swpSchedRegion h ⋆ Rest)) m') :
    (ProbeMem hp h' ext' (mergeArrVals sub vs' vs) ⋆ Rest) m' := by
  let vs'' := mergeArrVals sub vs' vs
  have h1 : ArrSet h' sub vs' = ArrSet h' sub vs'' :=
    ArrSet.congr_vals fun a ha => (mergeArrVals_mem ha).symm
  have h2 : ArrSet h (probeArrs.filter (· ∉ sub)) vs =
      ArrSet h' (probeArrs.filter (· ∉ sub)) vs'' := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (mergeArrVals_not_mem ha.2).symm
  unfold ProbeMem
  rw [← ArrSet.merge sub hsub probeArrs_nodup hnd, ← h1, ← h2, swpSchedRegion_cfgEq hc]
  framecalc using hm'

public theorem arrLensOk_merge_sub {sub : List ArrayFieldTag} {h h' : FullHdr} (hc : h.CfgEq h')
    {vs vs' : ArrVals} (hl_sub : ArrLensOk h' sub vs') (hl_all : ArrLensOk h probeArrs vs) :
    ArrLensOk h' probeArrs (mergeArrVals sub vs' vs) := fun a ha => by
  by_cases hs : a ∈ sub
  · rw [mergeArrVals_mem hs]; exact hl_sub a hs
  · rw [mergeArrVals_not_mem hs, expectedArrLen_congr_hdr hc a]; exact hl_all a ha

public theorem probeMem_to_wmMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) :
    (ProbeMem hp h ext vs ⋆ R) =
      (wmMem false hp h.switched ext ⋆
        ((bytes hp ((FullHdr.toBytes h).take 560) ⋆
          bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆
          ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ R)) := by
  unfold ProbeMem
  rw [fullHdr_eq_switched_sep h hp, wmMem_false_eq]
  funext m
  exact propext ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

/-! ## 3. `ProbeCoreView` Header Transport & State Updates -/

/-- Non-witness-free `FullHdr` projection preserved by local probing metadata writes. -/
public structure ProbeCoreView where
  cfg : FullHdrCfg
  cur_vars : BitVec 64
  arena_len : BitVec 64
  wlen : BitVec 64
  trail_end : BitVec 64
  propagated : BitVec 64
  cur_level : BitVec 64
  tmp_len : BitVec 64
  min_clr_len : BitVec 64
  extend_len : BitVec 64
  dense_mode : BitVec 64
  inconsistent : BitVec 64
  oom : BitVec 64
  first_reducible : BitVec 64

/-- Reducible projection `FullHdr → ProbeCoreView`. -/
@[expose, reducible] public def probeView (h : FullHdr) : ProbeCoreView :=
  ⟨h.cfg, h.cur_vars, h.arena_len, h.wlen, h.trail_end, h.propagated, h.cur_level,
   h.tmp_len, h.min_clr_len, h.extend_len, h.dense_mode, h.inconsistent, h.oom,
   h.first_reducible⟩

public theorem probeView_set_probing (h : FullHdr) (v : BitVec 64) :
    probeView (h.set_probing v) = probeView h := rfl

public theorem probeView_set_probings (h : FullHdr) (v : BitVec 64) :
    probeView (h.set_probings v) = probeView h := rfl

public theorem probeView_set_probe_limit (h : FullHdr) (v : BitVec 64) :
    probeView (h.set_probe_limit v) = probeView h := rfl

public theorem probeHdrBounds_of_view {h h' : FullHdr} (hv : probeView h' = probeView h)
    (hb : ProbeHdrBounds h) : ProbeHdrBounds h' := by
  have hmax : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
  have har : h'.arena_cap = h.arena_cap := congrArg (fun v => v.cfg.arena_cap) hv
  have hwc : h'.wcap = h.wcap := congrArg (fun v => v.cfg.wcap) hv
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg (fun v => v.cfg.delayed_cap) hv
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg (fun v => v.cfg.scratch_cap) hv
  have hex : h'.extend_cap = h.extend_cap := congrArg (fun v => v.cfg.extend_cap) hv
  have hrd : h'.red_cap = h.red_cap := congrArg (fun v => v.cfg.red_cap) hv
  have hcv : h'.cur_vars = h.cur_vars := congrArg ProbeCoreView.cur_vars hv
  have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
  have hwl : h'.wlen = h.wlen := congrArg ProbeCoreView.wlen hv
  have hte : h'.trail_end = h.trail_end := congrArg ProbeCoreView.trail_end hv
  have hpr : h'.propagated = h.propagated := congrArg ProbeCoreView.propagated hv
  have htl : h'.tmp_len = h.tmp_len := congrArg ProbeCoreView.tmp_len hv
  have hmc : h'.min_clr_len = h.min_clr_len := congrArg ProbeCoreView.min_clr_len hv
  have hel : h'.extend_len = h.extend_len := congrArg ProbeCoreView.extend_len hv
  exact
    { dense :=
        { max_vars_lt := hmax ▸ hb.dense.max_vars_lt
          arena_cap_lt := har ▸ hb.dense.arena_cap_lt
          wcap_lt := hwc ▸ hb.dense.wcap_lt
          cur_vars_le := hcv ▸ hmax ▸ hb.dense.cur_vars_le
          arena_len_le := hal ▸ har ▸ hb.dense.arena_len_le
          wlen_le := hwl ▸ hwc ▸ hb.dense.wlen_le
          trail_end_le := hte ▸ hcv ▸ hb.dense.trail_end_le
          propagated_le := hpr ▸ hte ▸ hb.dense.propagated_le }
      caps := { delayed_cap_lt := hdl ▸ hb.caps.delayed_cap_lt
                scratch_cap_lt := hsc ▸ hb.caps.scratch_cap_lt }
      tmp_len_le := htl ▸ hmax ▸ hb.tmp_len_le
      min_clr_len_le := hmc ▸ hmax ▸ hb.min_clr_len_le
      extend_cap_lt := hex ▸ hb.extend_cap_lt
      red_cap_lt := hrd ▸ hb.red_cap_lt
      extend_len_le := hel ▸ hex ▸ hb.extend_len_le }

public theorem probeHdrBounds_of_denseFrame {h h' : FullHdr}
    (hfr : DenseHdrFrame h h') (hd : DenseHdrBounds h') (hb : ProbeHdrBounds h) :
    ProbeHdrBounds h' :=
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hfr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr.cfg
  have hex : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr.cfg
  have hrd : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfr.cfg
  { dense := hd
    caps := ⟨hdl ▸ hb.caps.delayed_cap_lt, hsc ▸ hb.caps.scratch_cap_lt⟩
    tmp_len_le := hfr.tmp_len ▸ hmax ▸ hb.tmp_len_le
    min_clr_len_le := hfr.min_clr_len ▸ hmax ▸ hb.min_clr_len_le
    extend_cap_lt := hex ▸ hb.extend_cap_lt
    red_cap_lt := hrd ▸ hb.red_cap_lt
    extend_len_le := hfr.extend_len ▸ hex ▸ hb.extend_len_le }

public theorem coreWitnessInv_of_view {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hv : probeView h' = probeView h)
    (hw : CoreWitnessInv F0 F_cur h vs) : CoreWitnessInv F0 F_cur h' vs :=
  have hcv : h'.cur_vars = h.cur_vars := congrArg ProbeCoreView.cur_vars hv
  have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
  have hwl : h'.wlen = h.wlen := congrArg ProbeCoreView.wlen hv
  have hte : h'.trail_end = h.trail_end := congrArg ProbeCoreView.trail_end hv
  have hcl : h'.cur_level = h.cur_level := congrArg ProbeCoreView.cur_level hv
  have hdm : h'.dense_mode = h.dense_mode := congrArg ProbeCoreView.dense_mode hv
  have hin : h'.inconsistent = h.inconsistent := congrArg ProbeCoreView.inconsistent hv
  { ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := hin ▸ hw.inconsistent_sound
    arena := hcv ▸ hal ▸ hw.arena
    watches := hcv ▸ hal ▸ hwl ▸ hdm ▸ hw.watches
    cur_level_le := hcl ▸ hte ▸ hw.cur_level_le
    trail_lits_lt := hte ▸ hcv ▸ hw.trail_lits_lt
    trail_vars_nodup := hte ▸ hw.trail_vars_nodup
    vals_domain := hcv ▸ hw.vals_domain
    vals_neg_iff := hcv ▸ hw.vals_neg_iff
    trail_vals_true := hte ▸ hw.trail_vals_true
    vals_pos_on_trail := hcv ▸ hte ▸ hw.vals_pos_on_trail
    vals_lvl_le := hcv ▸ hcl ▸ hw.vals_lvl_le
    dec_earliest := hte ▸ hw.dec_earliest
    levels_inhabited := hcl ▸ hte ▸ hw.levels_inhabited
    vals_level0_sound := hcv ▸ hw.vals_level0_sound
    trail_pos_inv := hte ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hcv ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hcl ▸ hte ▸ hw.frame_trail_lt
    frame_trail_mono := hcl ▸ hw.frame_trail_mono
    frame_trail_before_lt := hcl ▸ hw.frame_trail_before_lt
    reason_inv := hte ▸ hcv ▸ hal ▸ hw.reason_inv
    reason_lit_mem := hte ▸ hw.reason_lit_mem
    srch_ok := hal ▸ hw.srch_ok }

public theorem coreWitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : CoreWitnessInv F0 F_cur h vs₁) : CoreWitnessInv F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := har.symm ▸ hw.arena
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    cur_level_le := hw.cur_level_le
    trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup
    vals_domain := hva.symm ▸ hw.vals_domain
    vals_neg_iff := hva.symm ▸ hw.vals_neg_iff
    trail_vals_true := hva.symm ▸ htr.symm ▸ hw.trail_vals_true
    vals_pos_on_trail := hva.symm ▸ hlv.symm ▸ htr.symm ▸ hw.vals_pos_on_trail
    vals_lvl_le := hva.symm ▸ hlv.symm ▸ hw.vals_lvl_le
    dec_earliest := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hw.dec_earliest
    levels_inhabited := hlv.symm ▸ htr.symm ▸ hw.levels_inhabited
    vals_level0_sound := hva.symm ▸ hlv.symm ▸ hw.vals_level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva.symm ▸ hlv.symm ▸ hrs.symm ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hft.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft.symm ▸ hlv.symm ▸ htr.symm ▸ hw.frame_trail_before_lt
    reason_inv := hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_inv
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hw.srch_ok }

public theorem level0WitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hwv : vs₂.watch_vec = vs₁.watch_vec)
    (har : vs₂.arena = vs₁.arena) (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : Level0WitnessInv F0 F_cur h vs₁) : Level0WitnessInv F0 F_cur h vs₂ :=
  { cur_level_zero := hw.cur_level_zero, ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound, arena := har.symm ▸ hw.arena
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup, vals_domain := hva.symm ▸ hw.vals_domain
    vals_neg_iff := hva.symm ▸ hw.vals_neg_iff
    trail_vals_true := hva.symm ▸ htr.symm ▸ hw.trail_vals_true
    vals_lvl_zero := hva.symm ▸ hlv.symm ▸ hw.vals_lvl_zero
    vals_level0_sound := hva.symm ▸ hw.vals_level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva.symm ▸ hrs.symm ▸ hw.vals_level0_rsn_none
    srch_ok := har.symm ▸ hw.srch_ok }

public theorem probeSparseInv_of_view {F0 : CNF Nat} {h h' : FullHdr} {vs : ArrVals}
    (hv : probeView h' = probeView h) (hsp : ProbeSparseInv F0 h vs) :
    ProbeSparseInv F0 h' vs :=
  have hmax : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
  have hcv : h'.cur_vars = h.cur_vars := congrArg ProbeCoreView.cur_vars hv
  have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
  have hcl : h'.cur_level = h.cur_level := congrArg ProbeCoreView.cur_level hv
  have hdm : h'.dense_mode = h.dense_mode := congrArg ProbeCoreView.dense_mode hv
  have hoom : h'.oom = h.oom := congrArg ProbeCoreView.oom hv
  have hfr : h'.first_reducible = h.first_reducible :=
    congrArg ProbeCoreView.first_reducible hv
  let ⟨F_cur, hw⟩ := hsp
  ⟨F_cur,
    { witness := coreWitnessInv_of_view hv hw.witness
      watch_ok := fun hoom' =>
        denseWatchLargeOk_congr (hw.watch_ok (hoom ▸ hoom')) hdm hcv hal hoom rfl rfl rfl
      cur_level_zero := hcl ▸ hw.cur_level_zero
      marks_clear := ⟨fun v hv => hw.marks_clear.1 v (hmax ▸ hv),
        fun l hl => hw.marks_clear.2 l (hmax ▸ hl)⟩
      arena_nodup := hal ▸ hw.arena_nodup
      last_learned := hal ▸ hw.last_learned
      first_red_ok := hal ▸ hfr ▸ hw.first_red_ok
      dense_zero := hdm ▸ hw.dense_zero
      swp_sched_len_le := hmax ▸ hw.swp_sched_len_le }⟩

public theorem probeDenseInv_of_view {F0 : CNF Nat} {h h' : FullHdr} {vs : ArrVals}
    (hv : probeView h' = probeView h) (hdn : ProbeDenseInv F0 h vs) :
    ProbeDenseInv F0 h' vs :=
  have hmax : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
  have hcv : h'.cur_vars = h.cur_vars := congrArg ProbeCoreView.cur_vars hv
  have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
  have hcl : h'.cur_level = h.cur_level := congrArg ProbeCoreView.cur_level hv
  have hdm : h'.dense_mode = h.dense_mode := congrArg ProbeCoreView.dense_mode hv
  have hoom : h'.oom = h.oom := congrArg ProbeCoreView.oom hv
  have hfr : h'.first_reducible = h.first_reducible :=
    congrArg ProbeCoreView.first_reducible hv
  let ⟨F_cur, hw⟩ := hdn
  ⟨F_cur,
    { witness := coreWitnessInv_of_view hv hw.witness
      watch_ok := denseWatchLargeOk_congr hw.watch_ok hdm hcv hal hoom rfl rfl rfl
      cur_level_zero := hcl ▸ hw.cur_level_zero
      marks_clear := ⟨fun v hv => hw.marks_clear.1 v (hmax ▸ hv),
        fun l hl => hw.marks_clear.2 l (hmax ▸ hl)⟩
      arena_nodup := hal ▸ hw.arena_nodup
      last_learned := hal ▸ hw.last_learned
      first_red_ok := hal ▸ hfr ▸ hw.first_red_ok
      dense_nz := hdm ▸ hw.dense_nz
      swp_sched_len_le := hmax ▸ hw.swp_sched_len_le }⟩

public theorem probeDenseInv_set_glueUsed {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    (xs : List (BitVec 32))
    (hx : (xs[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1)
    (hdn : ProbeDenseInv F0 h vs) :
    ProbeDenseInv F0 h (vs.set .glue_used xs) :=
  let ⟨F_cur, hw⟩ := hdn
  ⟨F_cur,
    { witness := coreWitnessInv_congr_vals (vs₁ := vs) (vs₂ := vs.set .glue_used xs)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hw.witness
      watch_ok := hw.watch_ok
      cur_level_zero := hw.cur_level_zero
      marks_clear := hw.marks_clear
      arena_nodup := hw.arena_nodup
      last_learned := hw.last_learned
      first_red_ok := hw.first_red_ok
      dense_nz := hw.dense_nz
      swp_sched_len_le := hx }⟩

/-! ## 4. Invariant Transitions for `Dense`, `Forward`, and `Transitive` Callees -/

public theorem probeSparseInv_inconsistent_unsat {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    (hsp : ProbeSparseInv F0 h vs) (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  let ⟨_, hw⟩ := hsp
  hw.witness.ext_sound.2 (hw.witness.inconsistent_sound hinc)

private theorem probeEnterCore_of_sparse {F0 : CNF Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    (hfr : DenseHdrFrame h h') (hsp : ProbeSparseInv F0 h vs)
    (hw' : ∃ F_cur', CoreWitnessInv F0 F_cur' h' vs')
    (hwat' : h'.oom = 0#64 → DenseWatchLargeOk h' vs')
    (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned)
    (hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena)
    (hlm' : (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) :
    let vs'' := mergeArrVals enterDenseArrs vs' vs
    ∃ F_cur', CoreWitnessInv F0 F_cur' h' vs'' ∧
      (h'.oom = 0#64 → DenseWatchLargeOk h' vs'') ∧
      ProbeMarksZero h' vs''.mark vs''.lit_mark ∧
      ArenaVarsNodup h'.arena_len.toNat vs''.arena ∧
      LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned ∧
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs''.arena := by
  let vs'' := mergeArrVals enterDenseArrs vs' vs
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  obtain ⟨_, hspW⟩ := hsp
  obtain ⟨F_cur', hc'⟩ := hw'
  have hc'' : CoreWitnessInv F0 F_cur' h' vs'' :=
    coreWitnessInv_congr_vals (vs₁ := vs') (vs₂ := vs'')
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .arena) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide)) hc'
  have hmk : vs''.mark = vs.mark := mergeArrVals_not_mem (a := .mark) (by decide)
  have hlm : vs''.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
  have har : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hwv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have hws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hll : vs''.last_learned = vs'.last_learned :=
    mergeArrVals_mem (a := .last_learned) (by decide)
  have hwat'' : h'.oom = 0#64 → DenseWatchLargeOk h' vs'' := fun hoom' =>
    denseWatchLargeOk_congr (hwat' hoom') rfl rfl rfl rfl har hwv hws
  exact ⟨F_cur', hc'', hwat'', ⟨fun v hv => by rw [hmk]; exact hspW.marks_clear.1 v (hmax ▸ hv),
      fun l hl => by rw [hlm]; exact hlm' hspW.marks_clear.2 l hl⟩,
    har ▸ hnd', har ▸ hll ▸ hll', har ▸ hfrok'⟩

public theorem probeDenseInv_of_enterDense {F0 : CNF Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    (hfr : DenseHdrFrame h h') (hsp : ProbeSparseInv F0 h vs)
    (hw' : ∃ F_cur', CoreWitnessInv F0 F_cur' h' vs')
    (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned)
    (hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena)
    (hcl0' : h'.cur_level = 0#64) (hdm_nz : h'.dense_mode ≠ 0#64)
    (hgu23 : vs'.glue_used[23]? = vs.glue_used[23]?)
    (hlm' : (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) :
    ProbeDenseInv F0 h' (mergeArrVals enterDenseArrs vs' vs) :=
  let ⟨_, hspW⟩ := hsp
  let hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  let hgu_mem : (mergeArrVals enterDenseArrs vs' vs).glue_used = vs'.glue_used :=
    mergeArrVals_mem (a := .glue_used) (by decide)
  let ⟨F_cur', hc'', _, hm'', hnd'', hll'', hfrok''⟩ :=
    probeEnterCore_of_sparse hfr hsp hw' (fun _ => denseWatchLargeOk_of_dense_nz hdm_nz)
      hnd' hll' hfrok' hlm'
  ⟨F_cur', ⟨hc'', fun hdm0 => absurd hdm0 hdm_nz, hcl0', hm'', hnd'', hll'', hfrok'', hdm_nz,
    by rw [hgu_mem, hgu23, hmax]; exact hspW.swp_sched_len_le⟩⟩

public theorem probeSparseInv_of_enterDense_fail {F0 : CNF Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    (hfr : DenseHdrFrame h h') (hsp : ProbeSparseInv F0 h vs)
    (hw' : ∃ F_cur', CoreWitnessInv F0 F_cur' h' vs')
    (hwat' : h'.oom = 0#64 → DenseWatchLargeOk h' vs')
    (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned)
    (hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena)
    (hcl0' : h'.cur_level = 0#64) (hdm0 : h'.dense_mode = 0#64)
    (hgu23 : vs'.glue_used[23]? = vs.glue_used[23]?)
    (hlm' : (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) :
    ProbeSparseInv F0 h' (mergeArrVals enterDenseArrs vs' vs) :=
  let ⟨_, hspW⟩ := hsp
  let hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  let hgu_mem : (mergeArrVals enterDenseArrs vs' vs).glue_used = vs'.glue_used :=
    mergeArrVals_mem (a := .glue_used) (by decide)
  let ⟨F_cur', hc'', hwat'', hm'', hnd'', hll'', hfrok''⟩ :=
    probeEnterCore_of_sparse hfr hsp hw' hwat' hnd' hll' hfrok' hlm'
  ⟨F_cur', ⟨hc'', hwat'', hcl0', hm'', hnd'', hll'', hfrok'', hdm0,
    by rw [hgu_mem, hgu23, hmax]; exact hspW.swp_sched_len_le⟩⟩

public theorem probeDenseInv_after_roundtrip {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hdW : ProbeDenseInvW F0 F_cur h vs)
    (oom' wlen' wusable' nb' : BitVec 64)
    (lm' : List (BitVec 8)) (wvec' wstk' wsort' scr' : List (BitVec 32))
    (hlm' : LitMarksClear h.max_vars.toNat lm')
    (hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs.arena wvec' wstk') :
    let h' := (((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_num_binary nb'
    let vs' := ((((vs.set .lit_mark lm').set .watch_vec wvec').set .watch_stk wstk').set
      .wsort wsort').set .scratch_buf scr'
    ProbeDenseInv F0 h' vs' := by
  intro h' vs'
  have hcv : h'.cur_vars = h.cur_vars := rfl
  have hal : h'.arena_len = h.arena_len := rfl
  have hwl : h'.wlen = wlen' := rfl
  have hte : h'.trail_end = h.trail_end := rfl
  have hcl : h'.cur_level = h.cur_level := rfl
  have hdm : h'.dense_mode = h.dense_mode := rfl
  have hin : h'.inconsistent = h.inconsistent := rfl
  have hmax : h'.max_vars = h.max_vars := rfl
  have hw_base := hdW.witness
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hcv ▸ hw_base.ext_sound
      inconsistent_sound := hin ▸ hw_base.inconsistent_sound
      arena := hcv ▸ hal ▸ hw_base.arena
      watches := by
        change ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk
        rw [hcv, hal, hwl, hdm]
        exact hmw'
      cur_level_le := hcl ▸ hte ▸ hw_base.cur_level_le
      trail_lits_lt := hte ▸ hcv ▸ hw_base.trail_lits_lt
      trail_vars_nodup := hte ▸ hw_base.trail_vars_nodup
      vals_domain := hcv ▸ hw_base.vals_domain
      vals_neg_iff := hcv ▸ hw_base.vals_neg_iff
      trail_vals_true := hte ▸ hw_base.trail_vals_true
      vals_pos_on_trail := hcv ▸ hte ▸ hw_base.vals_pos_on_trail
      vals_lvl_le := hcv ▸ hcl ▸ hw_base.vals_lvl_le
      dec_earliest := hte ▸ hw_base.dec_earliest
      levels_inhabited := hcl ▸ hte ▸ hw_base.levels_inhabited
      vals_level0_sound := hcv ▸ hw_base.vals_level0_sound
      trail_pos_inv := hte ▸ hw_base.trail_pos_inv
      vals_level0_rsn_none := hcv ▸ hw_base.vals_level0_rsn_none
      frame_trail_lt := hcl ▸ hte ▸ hw_base.frame_trail_lt
      frame_trail_mono := hcl ▸ hw_base.frame_trail_mono
      frame_trail_before_lt := hcl ▸ hw_base.frame_trail_before_lt
      reason_inv := hte ▸ hcv ▸ hal ▸ hw_base.reason_inv
      reason_lit_mem := hte ▸ hw_base.reason_lit_mem
      srch_ok := hal ▸ hw_base.srch_ok }
  exact ⟨F_cur,
    { witness := hw'
      watch_ok := denseWatchLargeOk_of_dense_nz (hdm ▸ hdW.dense_nz)
      cur_level_zero := hdW.cur_level_zero
      marks_clear := ⟨hdW.marks_clear.1, hmax ▸ hlm'⟩
      arena_nodup := hdW.arena_nodup
      last_learned := hdW.last_learned
      first_red_ok := hdW.first_red_ok
      dense_nz := hdW.dense_nz
      swp_sched_len_le := hdW.swp_sched_len_le }⟩

private theorem level0_toCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hw.cur_level_zero]; rfl
  refine
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      cur_level_le := by omega
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := fun l hl h1 _ => by have := hw.vals_lvl_zero l hl h1; omega
      vals_lvl_le := fun l hl h1 => by rw [hw.vals_lvl_zero l hl h1]; omega
      dec_earliest := fun _ j _ hj _ _ => by have := hw.lvl_zero j hj; omega
      levels_inhabited := fun _ _ hle => by omega
      vals_level0_sound := fun l hl h1 _ => hw.vals_level0_sound l hl h1
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 _ => hw.vals_level0_rsn_none l hl h1
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; simp
      frame_trail_mono := fun L1 L2 _ hL2 => by
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1 h2; exact Nat.le_refl _
      frame_trail_before_lt := fun _ h1 hL => by omega
      reason_inv := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      srch_ok := hw.srch_ok }

public theorem probeSparseInv_of_resume {F0 : CNF Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    (hfr : DenseHdrFrame h h') (hdn : ProbeDenseInv F0 h vs)
    (hw' : ∃ F_cur', Level0WitnessInv F0 F_cur' h' vs')
    (hwat' : h'.oom = 0#64 → DenseWatchLargeOk h' vs')
    (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned)
    (hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena)
    (hdm0 : h'.dense_mode = 0#64)
    (hgu23 : vs'.glue_used[23]? = vs.glue_used[23]?) :
    ProbeSparseInv F0 h' (mergeArrVals resumeSparseArrs vs' vs) := by
  let vs'' := mergeArrVals resumeSparseArrs vs' vs
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  obtain ⟨_, hdW⟩ := hdn
  obtain ⟨F_cur', hl0'⟩ := hw'
  have hl0'' : Level0WitnessInv F0 F_cur' h' vs'' :=
    level0WitnessInv_congr_vals (vs₁ := vs') (vs₂ := vs'')
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .arena) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide)) hl0'
  have hmk : vs''.mark = vs.mark := mergeArrVals_not_mem (a := .mark) (by decide)
  have hlm : vs''.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have har : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hwv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have hws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hll : vs''.last_learned = vs'.last_learned :=
    mergeArrVals_mem (a := .last_learned) (by decide)
  have hgu : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  exact ⟨F_cur',
    { witness := level0_toCore hl0''
      watch_ok := fun hoom' =>
        denseWatchLargeOk_congr (hwat' hoom') rfl rfl rfl rfl har hwv hws
      cur_level_zero := hl0'.cur_level_zero
      marks_clear := ⟨fun v hv => by rw [hmk]; exact hdW.marks_clear.1 v (hmax ▸ hv),
        fun l hl => by rw [hlm]; exact hdW.marks_clear.2 l (hmax ▸ hl)⟩
      arena_nodup := har ▸ hnd'
      last_learned := har ▸ hll ▸ hll'
      first_red_ok := har ▸ hfrok'
      dense_zero := hdm0
      swp_sched_len_le := by rw [hgu, hgu23, hmax]; exact hdW.swp_sched_len_le }⟩

public theorem arenaPermEq_pres_nodup {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr
  obtain ⟨_, hg, hp⟩ := hperm.2 r hr
  rw [hg] at hng
  exact (hp.map (· / 2)).nodup_iff.mpr (hnd r hr hng)

public theorem arenaPermEq_pres_lastLearned {alen : Nat} {ar ar' ll : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hll : LastLearnedWf alen ar ll) :
    LastLearnedWf alen ar' ll := fun i hi => by
  rw [hperm.1]; exact hll i hi

public theorem arenaPermEq_pres_firstReducible {alen : Nat} {fred : BitVec 64}
    {ar ar' : List (BitVec 32)} (hperm : ArenaPermEq alen ar ar')
    (hfrok : FirstReducibleOk alen fred ar) :
    FirstReducibleOk alen fred ar' := by
  unfold FirstReducibleOk at hfrok ⊢; rwa [hperm.1]

public theorem probeSparseInv_of_transReduction {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hfr : TransReductionFrame h h')
    (hsp : ProbeSparseInv F0 h vs) (hw' : CoreWitnessInv F0 F_cur h' vs')
    (hwat' : h'.oom = 0#64 → DenseWatchLargeOk h' vs')
    (hperm : ArenaPermEq h.arena_len.toNat vs.arena vs'.arena)
    (hgu23 : vs'.glue_used[23]? = vs.glue_used[23]?) :
    ProbeSparseInv F0 h' (mergeArrVals transReductionArrs vs' vs) := by
  let vs'' := mergeArrVals transReductionArrs vs' vs
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.hdr.cfg
  obtain ⟨_, hspW⟩ := hsp
  have hc'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals (vs₁ := vs') (vs₂ := vs'')
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .arena) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide)) hw'
  have hmk : vs''.mark = vs.mark := mergeArrVals_not_mem (a := .mark) (by decide)
  have hlm : vs''.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have har : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hwv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have hws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hll : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hgu : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  exact ⟨F_cur,
    { witness := hc''
      watch_ok := fun hoom' =>
        denseWatchLargeOk_congr (hwat' hoom') rfl rfl rfl rfl har hwv hws
      cur_level_zero := hfr.cur_level_zero
      marks_clear := ⟨fun v hv => by rw [hmk]; exact hspW.marks_clear.1 v (hmax ▸ hv),
        fun l hl => by rw [hlm]; exact hspW.marks_clear.2 l (hmax ▸ hl)⟩
      arena_nodup := by rw [hfr.arena_len, har]; exact arenaPermEq_pres_nodup hperm hspW.arena_nodup
      last_learned := by
        rw [hfr.arena_len, har, hll]
        exact arenaPermEq_pres_lastLearned hperm hspW.last_learned
      first_red_ok := by
        rw [FirstReducibleOk, hfr.arena_len, hfr.first_reducible, har]
        exact arenaPermEq_pres_firstReducible hperm hspW.first_red_ok
      dense_zero := hfr.dense_mode
      swp_sched_len_le := by rw [hgu, hgu23, hmax]; exact hspW.swp_sched_len_le }⟩

/-! ## 5. Arithmetic Helpers for Factor Threshold & Active Counter Loops -/

public theorem probe_max_vars_lt_2p32 {h : FullHdr} (hb : ProbeHdrBounds h) :
    h.max_vars.toNat < 2 ^ 32 := by
  have hm := hb.dense.max_vars_lt; unfold dimacsBound at hm; omega

public theorem bv64_lt_of_probe_vars {h : FullHdr} (hb : ProbeHdrBounds h) {ai : BitVec 64}
    (hlt : ai.toNat < h.cur_vars.toNat) :
    ai.toNat < h.max_vars.toNat ∧ (ai + 1#64).toNat = ai.toNat + 1 := by
  have hm := probe_max_vars_lt_2p32 hb
  have hcv := hb.dense.cur_vars_le
  exact ⟨by omega, by bv_omega⟩

end LeanQbe.T.Examples.Kissat.Proofs.Probe
