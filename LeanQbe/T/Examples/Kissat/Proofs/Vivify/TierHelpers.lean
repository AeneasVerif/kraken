/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_watches_dedup
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_collect
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_schedule
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivDecide
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public import LeanQbe.T.Logic.ControlComb

/-!
# Shared Invariants, Frame Lifting & Call Helpers for `kissat_vivify_tier`
(`Proofs.Vivify.TierHelpers`)

Standalone FrameCalc V2 helper module (`framecalc.check = true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Tiers

/-! ## 1. `M6HdrExt` Preservation & `VivTierPreInv` / `VivTierInv` Bundles -/

/-- Combined `M6ExtInitOk` preservation and `M6ExtW2bPres` across tier calls. -/
@[expose] public def VivM6Rel (ext ext' : List (BitVec 64)) : Prop :=
  Dense.M6ExtInitOk ext → Dense.M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext'

public theorem vivM6Rel_refl (ext : List (BitVec 64)) : VivM6Rel ext ext :=
  fun hi => ⟨hi, M6ExtW2bPres.refl ext⟩

public theorem vivM6Rel_trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : VivM6Rel e1 e2) (h23 : VivM6Rel e2 e3) : VivM6Rel e1 e3 := fun hi =>
  let ⟨hi2, hp12⟩ := h12 hi
  let ⟨hi3, hp23⟩ := h23 hi2
  ⟨hi3, M6ExtW2bPres.trans hp12 hp23⟩

/-- Pre-`watch_large_clauses` invariant for `kissat_vivify_tier` (`cur_level = 0`, binary-only
watches after `kissat_flush_large_watches_dedup` through `collect` and `sort_*`). -/
public structure VivTierPreInv (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (ext0 : List (BitVec 64)) (bn : BitVec 64)
    (h : FullHdr) (vs : ArrVals) : Prop where
  cfg : h0.CfgEq h
  m6 : M6Geom hp ext0
  bounds : DenseHdrBounds h
  cap : VivCapBounds h
  lens : ArrLensOk h vivFullArrs vs
  core : ∃ F_cur, CoreWitnessInv F0 F_cur h vs ∧
    BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  lm : VivLitMarksClear h.max_vars.toNat vs.lit_mark
  mrk : VivMrkZero h.max_vars.toNat vs.mark
  dm : h.dense_mode = 0#64
  lvl0 : h.cur_level = 0#64
  prob : h.probing = 1#64
  fuel : h.fuel.toNat ≤ h0.fuel.toNat
  tl : h.tmp_len = h0.tmp_len
  mcl : h.min_clr_len = h0.min_clr_len
  extl : h.extend_len = h0.extend_len
  alen : h.arena_len = h0.arena_len
  fred : h.first_reducible = h0.first_reducible
  refs : arenaClauseRefs vs.arena h.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  unowned : ∀ a, a ∉ vivFullArrs → vs a = vs0 a
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?
  bn_le : bn.toNat ≤ h.red_cap.toNat
  rr_in : h.inconsistent = 0#64 → h.oom = 0#64 → ∀ k < bn.toNat,
    (vs.red_refs[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat

/-- Loop and post-`watch_large_clauses` invariant bundle for `kissat_vivify_tier`. -/
public structure VivTierInv (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (ext0 : List (BitVec 64)) (bn : BitVec 64)
    (ext : List (BitVec 64)) (h : FullHdr) (vs : ArrVals) : Prop where
  cfg : h0.CfgEq h
  m6 : M6Geom hp ext
  m6_rel : VivM6Rel ext0 ext
  bounds : DenseHdrBounds h
  cap : VivCapBounds h
  lens : ArrLensOk h vivFullArrs vs
  core : ∃ F_cur, CoreWitnessInv F0 F_cur h vs
  fdec : VivFrameDecOk h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  lm : VivLitMarksClear h.max_vars.toNat vs.lit_mark
  mrk : VivMrkZero h.max_vars.toNat vs.mark
  dm : h.dense_mode = 0#64
  prob : h.probing = 1#64
  fuel : h.fuel.toNat ≤ h0.fuel.toNat
  tl : h.tmp_len = h0.tmp_len
  mcl : h.min_clr_len = h0.min_clr_len
  extl : h.extend_len = h0.extend_len
  alen : h.arena_len = h0.arena_len
  fred : h.first_reducible = h0.first_reducible
  refs : arenaClauseRefs vs.arena h.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  dw : DenseWatchLargeOk h vs
  unowned : ∀ a, a ∉ vivFullArrs → vs a = vs0 a
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?
  bn_le : bn.toNat ≤ h.red_cap.toNat
  rr_in : ∀ k < bn.toNat,
    (vs.red_refs[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat

/-! ## 2. Pure Header, Bounds, Arena & `CoreWitnessInv` Preservation -/

public theorem viv_capBounds_of_cfgEq {h h' : FullHdr} (hc : h.CfgEq h')
    (hb : VivCapBounds h) : VivCapBounds h' :=
  let hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hc
  let hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  let hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  { red_cap_lt := by rw [hrc]; exact hb.red_cap_lt
    scratch_cap_lt := by rw [hsc]; exact hb.scratch_cap_lt
    delayed_cap_lt := by rw [hdc]; exact hb.delayed_cap_lt }

private theorem binOnlySlice_to_watchSlice {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    WatchSliceOk F_cur cv alen ar wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin h0 h1 h2 h3 h4 _ ih => exact .bin h0 h1 h2 h3 h4 ih

private theorem binOnlySlice_largePairs_nil {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    arenaWatchLargePairs wstk p rem = [] := by
  induction hs with
  | empty => rfl
  | bin h0 hne _ _ _ _ ih =>
    unfold arenaWatchLargePairs
    rw [h0]; simp only [Option.getD_some, ite_eq_right hne]
    exact ih

private theorem viv_binOnly_to_watchesInv {F_cur : List (List Nat)} {cv alen wlen : Nat}
    {ar wvec wstk : List (BitVec 32)}
    (hb : BinOnlyWatchesInv F_cur cv wlen wvec wstk) :
    WatchesInv F_cur cv alen wlen ar wvec wstk :=
  ⟨hb.layout, fun l hl => binOnlySlice_to_watchSlice (hb.slices l hl)⟩

private theorem viv_binOnly_largePairs_nil {F_cur : List (List Nat)} {cv wlen : Nat}
    {wvec wstk : List (BitVec 32)}
    (hb : BinOnlyWatchesInv F_cur cv wlen wvec wstk) :
    ∀ l < 2 * cv, arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) = [] :=
  fun l hl => binOnlySlice_largePairs_nil (hb.slices l hl)

public theorem viv_coreWitnessInv_vivArenaPres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hvp : VivArenaVivPres h.arena_len.toNat vs.arena vs'.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk)
    (hvl : vs'.values = vs.values) (hll : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail) :
    CoreWitnessInv F0 F_cur h vs' := by
  have hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [hwv, hws]
    have hs1 : ∀ l al wstk sz,
        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk l al sz →
        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena wstk l al sz := by
      intro l al wstk sz hs
      induction hs with
      | empty => exact WatchSliceOk.empty
      | bin h0 h1 h2 h3 h4 _ ih => exact WatchSliceOk.bin h0 h1 h2 h3 h4 ih
      | large h0 h1 h2 h3 hmem _ ih =>
        exact WatchSliceOk.large h0 h1 h2 h3 (hvp.1 ▸ hmem) ih
    have hs2 : ∀ l al wstk sz,
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk l al sz →
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena wstk l al sz := by
      intro l al wstk sz hs
      induction hs with
      | empty => exact DenseWatchSliceOk.empty
      | bin h0 h1 h2 h3 h4 _ ih => exact DenseWatchSliceOk.bin h0 h1 h2 h3 h4 ih
      | occ h0 h1 h2 h3 h4 hmem _ ih =>
        exact DenseWatchSliceOk.occ h0 h1 h2 h3 h4 (hvp.1 ▸ hmem) ih
    have hwm := hw.watches
    unfold ModeWatchesInv at hwm ⊢
    split at hwm <;> simp only [*, ↓reduceIte] at *
    · exact ⟨hwm.layout, fun l hl => hs1 l _ vs.watch_stk _ (hwm.slices l hl)⟩
    · exact ⟨hwm.layout, fun l hl => hs2 l _ vs.watch_stk _ (hwm.slices l hl)⟩
  exact
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := ha'
      watches := hwt
      cur_level_le := hw.cur_level_le
      trail_lits_lt := by rw [htr]; exact hw.trail_lits_lt
      trail_vars_nodup := by rw [htr]; exact hw.trail_vars_nodup
      vals_domain := by rw [hvl]; exact hw.vals_domain
      vals_neg_iff := by rw [hvl]; exact hw.vals_neg_iff
      trail_vals_true := by rw [hvl, htr]; exact hw.trail_vals_true
      vals_pos_on_trail := by rw [hvl, hll, htr]; exact hw.vals_pos_on_trail
      vals_lvl_le := by rw [hvl, hll]; exact hw.vals_lvl_le
      dec_earliest := by rw [hll, htr, hrs]; exact hw.dec_earliest
      levels_inhabited := by rw [hll, htr]; exact hw.levels_inhabited
      vals_level0_sound := by rw [hvl, hll]; exact hw.vals_level0_sound
      trail_pos_inv := by rw [htp, htr]; exact hw.trail_pos_inv
      vals_level0_rsn_none := by rw [hvl, hll, hrs]; exact hw.vals_level0_rsn_none
      frame_trail_lt := by rw [hft]; exact hw.frame_trail_lt
      frame_trail_mono := by rw [hft]; exact hw.frame_trail_mono
      frame_trail_before_lt := by rw [hft, hll, htr]; exact hw.frame_trail_before_lt
      reason_inv := fun idx hidx => by
        dsimp only
        rw [htr, hrs, hll, hvl]
        have hr := hw.reason_inv idx hidx
        dsimp only at hr
        intro hne
        have hr1 := hr hne
        split at hr1 <;> rename_i hmask
        · split
          · exact hr1
          · contradiction
        · split
          · contradiction
          · rcases hr1 with ⟨hmem, hgb, hlits⟩
            have hpr := hvp.2 _ hmem
            refine ⟨hvp.1 ▸ hmem, hpr.1 ▸ hgb, fun q hq => ?_⟩
            rw [hpr.2.2.1] at hq
            exact hlits q hq
      reason_lit_mem := fun idx hidx => by
        dsimp only
        rw [htr, hrs]
        intro hne hmask
        have hm := hw.reason_lit_mem idx hidx hne hmask
        have hr := hw.reason_inv idx hidx hne
        simp only [hmask, ne_eq, not_true_eq_false, ↓reduceIte] at hr
        rw [(hvp.2 _ hr.1).2.2.1]; exact hm
      srch_ok := viv_arenaLargeSrchOk_of_pres hw.srch_ok hvp.1 fun r hr =>
        let p := hvp.2 r hr; ⟨p.1, p.2.1, p.2.2.2.2.2.2.2⟩ }

public theorem viv_denseWatchLargeOk_of_vivArenaPres {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    (hdw : DenseWatchLargeOk h vs) (hal : h.arena_len.toNat ≤ vs.arena.length)
    (hal' : h.arena_len.toNat ≤ vs'.arena.length)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hrefs : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hkeep : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    DenseWatchLargeOk h vs' := by
  refine viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho) hwv hws hrefs
    fun r hr => ?_
  have hwf := ha.refs_wf r hr
  have hwf' := ha'.refs_wf r (hrefs ▸ hr)
  obtain ⟨hg, hsz, hlits⟩ := hkeep r hr
  have hs34 := viv_arena_slot34_of_lits hwf.2.1
    (Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hal))
    (Nat.le_trans hwf'.2.2.1 (Nat.le_trans hwf'.2.2.2.1 hal')) hsz hlits
  exact ⟨hg, hs34.1, hs34.2⟩

public theorem viv_tier_backtrackOk {h : FullHdr} {vs : ArrVals} {tlvl : BitVec 64}
    (hdb : DenseHdrBounds h) (hcl : h.cur_level.toNat ≤ h.trail_end.toNat)
    (hlen : ArrLensOk h vivFullArrs vs) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score tlvl := by
  have hmv := hdb.max_vars_lt
  unfold dimacsBound at hmv
  have hcv := hdb.cur_vars_le
  have hte := hdb.trail_end_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hpt : vs.phases_target.length = h.max_vars.toNat := hlen .phases_target (by decide)
  have hpb : vs.phases_best.length = h.max_vars.toNat := hlen .phases_best (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hll : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hr : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have htr : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have htp : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
  have hqs : vs.q_stamp.length = h.max_vars.toNat := hlen .q_stamp (by decide)
  have hft : vs.frame_trail.length = h.max_vars.toNat + 1 := hlen .frame_trail (by decide)
  have hhp : vs.heap.length = h.max_vars.toNat := hlen .heap (by decide)
  have hps : vs.pos.length = h.max_vars.toNat := hlen .pos (by decide)
  have hsc : vs.score.length = h.max_vars.toNat := hlen .score (by decide)
  exact
    { cur_vars_le := hcv
      max_vars_lt := by clear hvl hpt hpb hfl hll hr htr htp hqs hft hhp hps hsc; omega
      trail_end_le := hte
      target_lvl_lt := fun hlt => by
        clear hvl hpt hpb hfl hll hr htr htp hqs hft hhp hps hsc; omega
      vals_len := by rw [hvl]; exact Nat.mul_le_mul_left 2 hcv
      ptgt_len := by rw [hpt]; exact hcv
      pbst_len := by rw [hpb]; exact hcv
      fl_len := by rw [hfl]; exact hcv
      lvl_len := by rw [hll]; exact hcv
      rsns_len := by rw [hr]; exact hcv
      trl_len := by rw [htr]; exact hcv
      tpos_len := by rw [htp]; exact hcv
      qs_len := by rw [hqs]; exact hcv
      ftrl_len := by rw [hft]; exact Nat.le_refl _
      hp_len := by rw [hhp]; exact hcv
      ps_len := by rw [hps]; exact hcv
      sc_len := by rw [hsc]; exact hcv }

private theorem viv_tier_bt0_lift {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    {ta' ba' hl' unass' qsi' qss' te' prop' : BitVec 64}
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hdb : DenseHdrBounds h) (hcb : VivCapBounds h)
    (hlen : ArrLensOk h vivFullArrs vs) (hw : CoreWitnessInv F0 F_cur h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlm : VivLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hmrk : VivMrkZero h.max_vars.toNat vs.mark) (hdm : h.dense_mode = 0#64)
    (hne0 : ¬ h.cur_level.toNat ≤ (0#64 : BitVec 64).toNat)
    (hbt : BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
      vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos 0#64
      hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps') :
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' 0#64
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    h.CfgEq h' ∧ DenseHdrBounds h' ∧ VivCapBounds h' ∧ ArrLensOk h' vivFullArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    VivLitMarksClear h'.max_vars.toNat vs'.lit_mark ∧
    VivMrkZero h'.max_vars.toNat vs'.mark ∧ h'.dense_mode = 0#64 ∧
    h'.cur_level = 0#64 ∧ h'.probing = h.probing ∧ h'.fuel = h.fuel ∧
    h'.arena_len = h.arena_len ∧ h'.first_reducible = h.first_reducible ∧
    h'.tmp_len = h.tmp_len ∧
    h'.min_clr_len = h.min_clr_len ∧ h'.extend_len = h.extend_len ∧
    h'.oom = h.oom ∧ (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') ∧
    (∀ a, a ∉ vivUnreasonArrs → vs' a = vs a) := by
  intro h' vs'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hfr : h'.first_reducible = h.first_reducible := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hinc : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hcl : h'.cur_level = 0#64 := by cases h; rfl
  have hprob : h'.probing = h.probing := by cases h; rfl
  have hfl : h'.fuel = h.fuel := by cases h; rfl
  have ⟨hpt, hpb, hvl, hll, hr, htr, htp, hhp, hps, hte_le, hpr_le, _⟩ := hbt
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv]; exact hdb.max_vars_lt
      arena_cap_lt := by rw [hac]; exact hdb.arena_cap_lt
      wcap_lt := by rw [hwc]; exact hdb.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact hdb.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hdb.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hdb.wlen_le
      trail_end_le := by
        have hte1 : h'.trail_end = te' := by cases h; rfl
        rw [hte1, hcv]; exact Nat.le_trans hte_le hdb.trail_end_le
      propagated_le := by
        have hte1 : h'.trail_end = te' := by cases h; rfl
        have hpr1 : h'.propagated = prop' := by cases h; rfl
        rw [hte1, hpr1]; exact hpr_le }
  have hlen_u : ArrLensOk h' vivFullArrs vs' := fun a ha => by
    have hel : expectedArrLen h' a = expectedArrLen h a := expectedArrLen_congr_hdr hcfg a
    rw [hel]
    cases a <;> first
      | exact hvl.trans (hlen .values ha)
      | exact hpt.trans (hlen .phases_target ha)
      | exact hpb.trans (hlen .phases_best ha)
      | exact hll.trans (hlen .level ha)
      | exact hr.trans (hlen .reason ha)
      | exact htr.trans (hlen .trail ha)
      | exact htp.trans (hlen .trail_pos ha)
      | exact hhp.trans (hlen .heap ha)
      | exact hps.trans (hlen .pos ha)
      | exact hlen _ ha
  have hcl_lt : (0#64 : BitVec 64).toNat < h.cur_level.toNat := Nat.lt_of_not_le hne0
  have hte_len : h.trail_end.toNat ≤ vs.trail.length := by
    have htl : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
    have := hdb.trail_end_le; have := hdb.cur_vars_le; omega
  have hw' := coreWitnessInv_of_backtrack (h' := h') (vs' := vs')
    hw hte_len hcl_lt hcv hal hwl hdm' hinc hcl rfl rfl rfl rfl hbt
  have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs' := fun hdw0 =>
    viv_denseWatchLargeOk_of_arenaKeep hdw0 hdm' hcv hal (fun ho => by cases h; exact ho)
      rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩)
  exact ⟨hcfg, hdb', viv_capBounds_of_cfgEq hcfg hcb, hlen_u, hw',
    by rw [hal]; exact hnd, by rw [hmv]; exact hlm, by rw [hmv]; exact hmrk,
    hdm'.trans hdm, hcl, hprob, hfl, hal, (by cases h; rfl),
    (by cases h; rfl), (by cases h; rfl), (by cases h; rfl), (by cases h; rfl), hdw',
    fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl⟩

/-! ## 3. Transition Helpers Across `wm`, `clause`, `prop`, `bt0` & Exits -/

private theorem viv_tier_of_wm {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext ext' : List (BitVec 64)} {bn : BitVec 64}
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs)
    (hi' : Config.M6ExtInitOk ext') (heq : Config.M6ExtInitOk ext → ext' = ext) :
    VivTierInv F0 hp h0 vs0 ext0 bn ext' h vs :=
  { hinv with
    m6 := ⟨hinv.m6.cfg, hi'.1⟩
    m6_rel := vivM6Rel_trans hinv.m6_rel fun hci => by
      have heqc := heq hci
      subst heqc
      exact ⟨hci, M6ExtW2bPres.refl _⟩ }

private theorem viv_tier_of_clause {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    {ext0 ext ext' : List (BitVec 64)} {bn : BitVec 64}
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs)
    (hcfg : h.CfgEq h') (hm6' : M6Geom hp ext') (hmrel' : VivM6Rel ext ext')
    (hdb' : DenseHdrBounds h') (hlen' : ArrLensOk h' vivFullArrs vs')
    (hw' : CoreWitnessInv F0 F_cur h' vs') (hfd' : VivFrameDecOk h' vs')
    (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hlm' : VivLitMarksClear h'.max_vars.toNat vs'.lit_mark)
    (hmrk' : VivMrkZero h'.max_vars.toNat vs'.mark) (hdm' : h'.dense_mode = 0#64)
    (hprob' : h'.probing = h.probing) (hfl' : h'.fuel.toNat ≤ h.fuel.toNat)
    (hal' : h'.arena_len = h.arena_len) (hfr' : h'.first_reducible = h.first_reducible)
    (htl' : h'.tmp_len = h.tmp_len) (hmcl' : h'.min_clr_len = h.min_clr_len)
    (hext' : h'.extend_len = h.extend_len)
    (hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs')
    (harefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrr : vs'.red_refs = vs.red_refs) (hun : ∀ a, a ∉ vivFullArrs → vs' a = vs a)
    (hgu' : vs'.glue_used[23]? = vs.glue_used[23]?) :
    VivTierInv F0 hp h0 vs0 ext0 bn ext' h' vs' :=
  have hcfg0 : h0.CfgEq h' := hinv.cfg.trans hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  { cfg := hcfg0
    m6 := hm6'
    m6_rel := vivM6Rel_trans hinv.m6_rel hmrel'
    bounds := hdb'
    cap := viv_capBounds_of_cfgEq hcfg hinv.cap
    lens := hlen'
    core := ⟨F_cur, hw'⟩
    fdec := hfd'
    nodup := hnd'
    lm := hlm'
    mrk := hmrk'
    dm := hdm'
    prob := hprob'.trans hinv.prob
    fuel := Nat.le_trans hfl' hinv.fuel
    tl := htl'.trans hinv.tl
    mcl := hmcl'.trans hinv.mcl
    extl := hext'.trans hinv.extl
    alen := hal'.trans hinv.alen
    fred := hfr'.trans hinv.fred
    refs := harefs.trans hinv.refs
    dw := hdw' hinv.dw
    unowned := fun a ha => (hun a ha).trans (hinv.unowned a ha)
    gu23 := hgu'.trans hinv.gu23
    bn_le := by rw [hrc]; exact hinv.bn_le
    rr_in := fun k hk => by rw [harefs, hrr]; exact hinv.rr_in k hk }

private theorem viv_tier_of_prop {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    {ext0 ext ext' : List (BitVec 64)} {bn r : BitVec 64}
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs)
    (hl0 : h.cur_level = 0#64)
    (hvp : VivPropPost F0 F_cur hp h h' ext ext' vs vs' r) :
    VivTierInv F0 hp h0 vs0 ext0 bn ext' h' vs' :=
  have hcfg : h.CfgEq h' := hvp.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hlen' : ArrLensOk h' vivFullArrs vs' :=
    viv_arrLensOk_merge hcfg hinv.lens hvp.lens hvp.unowned
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hvp.unowned .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hvp.unowned .mark (by decide)
  have hlm' : VivLitMarksClear h'.max_vars.toNat vs'.lit_mark := by
    rw [hmv, hlm_eq]; exact hinv.lm
  have hmrk' : VivMrkZero h'.max_vars.toNat vs'.mark := by
    rw [hmv, hmrk_eq]; exact hinv.mrk
  have hrr : vs'.red_refs = vs.red_refs := hvp.unowned .red_refs (by decide)
  { cfg := hinv.cfg.trans hcfg
    m6 := hvp.m6
    m6_rel := vivM6Rel_trans hinv.m6_rel hvp.ext_rel
    bounds := hvp.bounds
    cap := viv_capBounds_of_cfgEq hcfg hinv.cap
    lens := hlen'
    core := ⟨F_cur, hvp.core⟩
    fdec := viv_frameDecOk_of_curLevel_zero (hvp.cur_level.trans hl0)
    nodup := hvp.nodup_pres hinv.nodup
    lm := hlm'
    mrk := hmrk'
    dm := hvp.dense_mode.trans hinv.dm
    prob := hvp.probing.trans hinv.prob
    fuel := Nat.le_trans hvp.fuel_le hinv.fuel
    tl := hvp.hdr.tmp_len.trans hinv.tl
    mcl := hvp.hdr.min_clr_len.trans hinv.mcl
    extl := hvp.hdr.extend_len.trans hinv.extl
    alen := hvp.arena_len.trans hinv.alen
    fred := hvp.first_reducible.trans hinv.fred
    refs := by rw [hvp.arena_len, hvp.arena_perm.1]; exact hinv.refs
    dw := hvp.watch_ok hinv.dw
    unowned := fun a ha =>
      (hvp.unowned a (fun hs => ha (propSearchArrs_sub_full hs))).trans (hinv.unowned a ha)
    gu23 := hvp.glue_used_23_eq.trans hinv.gu23
    bn_le := by rw [hrc]; exact hinv.bn_le
    rr_in := fun k hk => by
      rw [hvp.arena_len, hvp.arena_perm.1, hrr]; exact hinv.rr_in k hk }

/-- Shared postcondition type for `vivifyTierSpec` exits. -/
public abbrev VivTierPost (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (ext0 : List (BitVec 64)) (budget : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
    ArrLensOk h' vivFullArrs vs' → (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
    ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
    VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
    (h0.cur_level = 0#64 → h'.cur_level = 0#64) → h'.probing = h0.probing →
    (budget ≠ 0#64 → h'.cur_level = 0#64) → h'.fuel.toNat ≤ h0.fuel.toNat →
    h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
    h'.extend_len = h0.extend_len → h'.arena_len = h0.arena_len →
    h'.first_reducible = h0.first_reducible →
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat →
    ((h0.oom = 0#64 → DenseWatchLargeOk h0 vs0) → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
    (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
    Q (r, ()) m'

public theorem viv_tier_set_res_sz_probing {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {bn budget res bi : BitVec 64}
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs) (hcl : h.cur_level = 0#64)
    (hres : res = 1#64 ∨ res = 2#64 ∨ res = 20#64) (huns : res = 20#64 → F0.Unsat)
    {Q : Post [i64]} {m : Mem 64} {R : Mem 64 → Prop}
    (hQ : VivTierPost F0 hp h0 vs0 ext0 budget R Q)
    (hm : (Eq (((h.set_res_sz bi).set_probing h0.probing).At hp) ⋆
      array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    Q (res, ()) m := by
  let h' := (h.set_res_sz bi).set_probing h0.probing
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hfr : h'.first_reducible = h.first_reducible := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hte : h'.trail_end = h.trail_end := by cases h; rfl
  have hpr : h'.propagated = h.propagated := by cases h; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hcl' : h'.cur_level = h.cur_level := by cases h; rfl
  have hinc' : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hfl' : h'.fuel = h.fuel := by cases h; rfl
  have hprob' : h'.probing = h0.probing := by cases h; rfl
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv]; exact hinv.bounds.max_vars_lt
      arena_cap_lt := by rw [hac]; exact hinv.bounds.arena_cap_lt
      wcap_lt := by rw [hwc]; exact hinv.bounds.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact hinv.bounds.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hinv.bounds.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hinv.bounds.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hinv.bounds.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hinv.bounds.propagated_le }
  have ⟨F_cur, hw⟩ := hinv.core
  have hw' : CoreWitnessInv F0 F_cur h' vs :=
    viv_core_congr hw hcv hal hwl hte hcl' hdm' hinc' rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have htl' : h'.tmp_len = h.tmp_len := by cases h; rfl
  have hmcl' : h'.min_clr_len = h.min_clr_len := by cases h; rfl
  have hext' : h'.extend_len = h.extend_len := by cases h; rfl
  have hdw' : (h0.oom = 0#64 → DenseWatchLargeOk h0 vs0) →
      h'.oom = 0#64 → DenseWatchLargeOk h' vs := fun _ _ =>
    viv_denseWatchLargeOk_of_arenaKeep hinv.dw hdm' hcv hal (fun ho => by cases h; exact ho)
      rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩)
  rw [ArrSet.congr_hdr hcfg] at hm
  exact hQ res ext h' vs m (hinv.cfg.trans hcfg) hinv.m6 hinv.m6_rel hdb'
    (viv_arrLensOk_of_cfgEq hcfg hinv.lens) ⟨F_cur, hw'⟩ (by rw [hal]; exact hinv.nodup)
    (by rw [hmv]; exact hinv.lm) (by rw [hmv]; exact hinv.mrk) (hdm'.trans hinv.dm)
    (fun _ => hcl'.trans hcl) hprob' (fun _ => hcl'.trans hcl) (by rw [hfl']; exact hinv.fuel)
    (htl'.trans hinv.tl) (hmcl'.trans hinv.mcl) (hext'.trans hinv.extl)
    (hal.trans hinv.alen) (hfr.trans hinv.fred) (by rw [hal]; exact hinv.refs) hdw'
    hinv.unowned hinv.gu23 hres huns hm

public theorem viv_tier_restore_probing_ret {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {bn budget res : BitVec 64}
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs) (hcl : h.cur_level = 0#64)
    (hres : res = 1#64 ∨ res = 2#64 ∨ res = 20#64) (huns : res = 20#64 → F0.Unsat)
    {Q : Post [i64]} {m : Mem 64} {R : Mem 64 → Prop}
    (hQ : VivTierPost F0 hp h0 vs0 ext0 budget R Q)
    (hm : (Eq ((h.set_probing h0.probing).At hp) ⋆
      array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    Q (res, ()) m := by
  have heq : (h.set_res_sz h.res_sz).set_probing h0.probing = h.set_probing h0.probing := by
    cases h; rfl
  exact viv_tier_set_res_sz_probing (bi := h.res_sz) hinv hcl hres huns hQ (heq.symm ▸ hm)

/-! ## 4. Small-Footprint Call Lifting Helpers -/

public theorem viv_tier_bt0_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hdb : DenseHdrBounds h) (hcb : VivCapBounds h)
    (hlen : ArrLensOk h vivFullArrs vs) (hw : CoreWitnessInv F0 F_cur h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlm : VivLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hmrk : VivMrkZero h.max_vars.toNat vs.mark) (hdm : h.dense_mode = 0#64)
    (hne0 : h.cur_level ≠ 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' → DenseHdrBounds h' → VivCapBounds h' → ArrLensOk h' vivFullArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
      h'.cur_level = 0#64 → h'.probing = h.probing → h'.fuel = h.fuel →
      h'.arena_len = h.arena_len → h'.first_reducible = h.first_reducible →
      h'.tmp_len = h.tmp_len →
      h'.min_clr_len = h.min_clr_len → h'.extend_len = h.extend_len →
      h'.oom = h.oom → (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      vs'.arena = vs.arena → vs'.red_refs = vs.red_refs → vs'.glue_used = vs.glue_used →
      (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_backtrack" [i64, i64] []
      (Arg.var hp, Arg.imm 0#64, ()) k .auto) m := by
  have hBtArr := backtrackArrSetSpec_of_spec vivFullArrs_nodup
    (by decide : vivUnreasonArrs ⊆ vivFullArrs) hBt
  have hne : ¬ h.cur_level.toNat ≤ (0#64 : BitVec 64).toNat := by
    intro hle
    have h0 : h.cur_level.toNat = 0 := Nat.le_zero.mp hle
    exact hne0 (BitVec.eq_of_toNat_eq h0)
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h vivFullArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by framecalc using hm
  refine wp_call_of_spec _ _ (hBtArr (hp, 0#64, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) ext ⋆ R,
      viv_tier_backtrackOk hdb hw.cur_level_le hlen, hm1, ?_⟩)
  dsimp only
  simp only [hne, ↓reduceIte]
  intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
    hp' ps' m' hbt hm'
  obtain ⟨hcfg1, hdb1, hcb1, hlen1, hw1, hnd1, hlm1, hmrk1, hdm1, hcl1, hprob1, hfl1, hal1, hfr1,
      htl1, hmcl1, hext1, hoom1, hdw1, hun1⟩ :=
    viv_tier_bt0_lift (ta' := ta') (ba' := ba') (hl' := hl') (unass' := unass')
      (qsi' := qsi') (qss' := qss') (te' := te') (prop' := prop')
      hdb hcb hlen hw hnd hlm hmrk hdm hne hbt
  refine hk _ _ m' hcfg1 hdb1 hcb1 hlen1 hw1 hnd1 hlm1 hmrk1 hdm1 hcl1 hprob1 hfl1 hal1 hfr1
    htl1 hmcl1 hext1 hoom1 hdw1 rfl rfl rfl
    (fun a ha => hun1 a (fun hu => ha ((by decide : vivUnreasonArrs ⊆ vivFullArrs) hu)))
    (by framecalc using hm')

public theorem viv_tier_flush_dedup_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hFlush : Γ.Has "kissat_flush_large_watches_dedup" flushLargeWatchesDedupSpec)
    {hp : BitVec 64} {ext0 : List (BitVec 64)} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg01 : h0.CfgEq h1) (hm6 : M6Geom hp ext0) (hdb1 : DenseHdrBounds h1)
    (hcb1 : VivCapBounds h1) (hlen1 : ArrLensOk h1 vivFullArrs vs1)
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1) (hnd1 : ArenaVarsNodup h1.arena_len.toNat vs1.arena)
    (hlm1 : VivLitMarksClear h1.max_vars.toNat vs1.lit_mark)
    (hmrk1 : VivMrkZero h1.max_vars.toNat vs1.mark) (hdm1 : h1.dense_mode = 0#64)
    (hl1 : h1.cur_level = 0#64) (hprob1 : h1.probing = 1#64)
    (hfl1 : h1.fuel.toNat ≤ h0.fuel.toNat) (htl1 : h1.tmp_len = h0.tmp_len)
    (hmcl1 : h1.min_clr_len = h0.min_clr_len) (hext1 : h1.extend_len = h0.extend_len)
    (hal1 : h1.arena_len = h0.arena_len) (hfr1 : h1.first_reducible = h0.first_reducible)
    (hrefs1 : arenaClauseRefs vs1.arena h1.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun1 : ∀ a, a ∉ vivFullArrs → vs1 a = vs0 a)
    (hgu1 : vs1.glue_used[23]? = vs0.glue_used[23]?)
    (hm : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h1 vivFullArrs vs1 ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h2 : FullHdr) (vs2 : ArrVals) (m' : Mem 64),
      VivTierPreInv F0 hp h0 vs0 ext0 0#64 h2 vs2 →
      (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_flush_large_watches_dedup" [i64] []
      (Arg.var hp, ()) k .auto) m := by
  have hsub := collectFlushLargeDedupArrs_sub_full
  have hwb : Watch.WatchHdrBounds h1 :=
    ⟨hdb1.max_vars_lt, hdb1.wcap_lt, hdb1.cur_vars_le, hdb1.wlen_le⟩
  refine wp_call_of_spec _ _ (hFlush (hp, ()) m _ X
    ⟨h1, F_cur, h1.arena_len.toNat, vs1.arena, vs1,
      array64 (hp - 2304#64) ext0 ⋆
        ArrSet h1 (vivFullArrs.filter (· ∉ collectFlushLargeDedupArrs)) vs1 ⋆ R,
      hwb, viv_arrLensOk_subset hsub hlen1, hw1.watches,
      viv_carve_x hsub vivFullArrs_nodup (by decide) hm,
      fun fl' lm' wvec' wstk' wsort' wlen' wu' nb' m' hwb' hlen_f hbin _ hlm_lt hlm_ge hm' => ?_⟩)
  let h2 := collectFlushHdr h1 wlen' wu' nb'
  let vs2 := ((((vs1.set .flags fl').set .lit_mark lm').set .watch_vec wvec').set .watch_stk
    wstk').set .wsort wsort'
  have hcfg12 : h1.CfgEq h2 := by cases h1; rfl
  have hun12 : ∀ a, a ∉ collectFlushLargeDedupArrs → vs2 a = vs1 a := fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | rfl
  have hdb2 : DenseHdrBounds h2 :=
    { max_vars_lt := hdb1.max_vars_lt, arena_cap_lt := hdb1.arena_cap_lt
      wcap_lt := hdb1.wcap_lt, cur_vars_le := hdb1.cur_vars_le
      arena_len_le := hdb1.arena_len_le, wlen_le := hwb'.wlen_le
      trail_end_le := hdb1.trail_end_le, propagated_le := hdb1.propagated_le }
  have hmw2 : ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      h2.dense_mode vs2.arena vs2.watch_vec vs2.watch_stk := by
    have hdm2 : h2.dense_mode = 0#64 := hdm1
    unfold ModeWatchesInv; rw [ite_eq_left hdm2]
    exact viv_binOnly_to_watchesInv hbin
  have hw2 : CoreWitnessInv F0 F_cur h2 vs2 :=
    Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h2) (vs' := vs2)
      hw1 hl1 rfl hl1 rfl (fun hinc => hw1.inconsistent_sound hinc)
      rfl rfl rfl rfl rfl rfl hw1.arena hmw2 hw1.srch_ok
  have hlm2 : VivLitMarksClear h2.max_vars.toNat vs2.lit_mark := fun l hl => by
    show lm'[l]?.getD 0#8 = 0#8
    by_cases hlt : l < 2 * h1.cur_vars.toNat
    · exact hlm_lt l hlt
    · rw [hlm_ge l (Nat.le_of_not_lt hlt)]; exact hlm1 l hl
  have hpre : VivTierPreInv F0 hp h0 vs0 ext0 0#64 h2 vs2 :=
    { cfg := hcfg01.trans hcfg12, m6 := hm6, bounds := hdb2
      cap := viv_capBounds_of_cfgEq hcfg12 hcb1
      lens := viv_arrLensOk_merge hcfg12 hlen1 hlen_f hun12
      core := ⟨F_cur, hw2, hbin⟩, nodup := hnd1, lm := hlm2, mrk := hmrk1
      dm := hdm1, lvl0 := hl1, prob := hprob1, fuel := hfl1, tl := htl1
      mcl := hmcl1, extl := hext1, alen := hal1, fred := hfr1, refs := hrefs1
      unowned := fun a ha => (hun12 a (fun hs => ha (hsub hs))).trans (hun1 a ha)
      gu23 := hgu1, bn_le := Nat.zero_le _, rr_in := fun _ _ _ hk => absurd hk (Nat.not_lt_zero _) }
  exact hk h2 vs2 m' hpre (viv_merge_x hsub vivFullArrs_nodup (by decide) hcfg12 hun12 hm')

public theorem viv_tier_collect_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat}
    (hCollect : Γ.Has "kissat_vivify_collect" vivCollectSpec)
    {hp tier_mode : BitVec 64} {ext0 : List (BitVec 64)} {h0 h1 : FullHdr}
    {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hpre : VivTierPreInv F0 hp h0 vs0 ext0 0#64 h1 vs1)
    (hm : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h1 vivFullArrs vs1 ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (bn : BitVec 64) (h2 : FullHdr) (vs2 : ArrVals) (m' : Mem 64),
      VivTierPreInv F0 hp h0 vs0 ext0 bn h2 vs2 →
      (h2.inconsistent ≠ 0#64 → F0.Unsat) →
      (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m' →
      wp Γ Q X (k (bn, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_collect" [i64, i64] [i64]
      (Arg.var hp, Arg.var tier_mode, ()) k .auto) m := by
  have hsub : vivCollectArrs ⊆ vivFullArrs := by decide
  obtain ⟨F_cur, hw1, hbin1⟩ := hpre.core
  refine wp_call_of_spec _ _ (hCollect (hp, tier_mode, ()) m _ X
    ⟨F0, F_cur, h1, vs1, array64 (hp - 2304#64) ext0 ⋆
        ArrSet h1 (vivFullArrs.filter (· ∉ vivCollectArrs)) vs1 ⋆ R,
      hpre.bounds, hpre.cap, viv_arrLensOk_subset hsub hpre.lens, hw1, hpre.nodup, hpre.dm,
      hpre.lvl0, viv_carve_x hsub vivFullArrs_nodup vivCollectArrs_nodup hm,
      fun bn h2 vs2 m' hcfg12 hdb2 hlen2 hw2 hnd2 hl2 hdm2 _ hal2 hfr2 hprob2 hfl2 htl2 hmcl2 hext2
        hbn_le hbin2 hinc2 hrr2 hrefs2 hun2 hgu2 hm' => ?_⟩)
  have hmv : h2.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hcfg12
  have hrc : h2.red_cap = h1.red_cap := congrArg FullHdrCfg.red_cap hcfg12
  have hlm_eq : vs2.lit_mark = vs1.lit_mark := hun2 .lit_mark (by decide)
  have hmrk_eq : vs2.mark = vs1.mark := hun2 .mark (by decide)
  have hpre2 : VivTierPreInv F0 hp h0 vs0 ext0 bn h2 vs2 :=
    { cfg := hpre.cfg.trans hcfg12, m6 := hpre.m6, bounds := hdb2
      cap := viv_capBounds_of_cfgEq hcfg12 hpre.cap
      lens := viv_arrLensOk_merge hcfg12 hpre.lens hlen2 hun2
      core := ⟨F_cur, hw2, hbin2 hbin1⟩, nodup := hnd2
      lm := by rw [hmv, hlm_eq]; exact hpre.lm
      mrk := by rw [hmv, hmrk_eq]; exact hpre.mrk
      dm := hdm2, lvl0 := hl2, prob := hprob2.trans hpre.prob
      fuel := by rw [hfl2]; exact hpre.fuel
      tl := htl2.trans hpre.tl, mcl := hmcl2.trans hpre.mcl, extl := hext2.trans hpre.extl
      alen := hal2.trans hpre.alen, fred := hfr2.trans hpre.fred, refs := hrefs2.trans hpre.refs
      unowned := fun a ha => (hun2 a (fun hs => ha (hsub hs))).trans (hpre.unowned a ha)
      gu23 := hgu2.trans hpre.gu23, bn_le := by rw [hrc]; exact hbn_le, rr_in := hrr2 }
  exact hk bn h2 vs2 m' hpre2 hinc2
    (viv_merge_x hsub vivFullArrs_nodup vivCollectArrs_nodup hcfg12 hun2 hm')

public theorem viv_tier_sortSift_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp bn : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hSortSift : Γ.Has "kissat_vivify_sort_sift" vivSortSiftSpec)
    (hpre : VivTierPreInv F0 hp h0 vs0 ext0 bn h vs)
    (hinc : h.inconsistent = 0#64) (hoom : h.oom = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (vs' : ArrVals) (m' : Mem 64),
      VivTierPreInv F0 hp h0 vs0 ext0 bn h vs' →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_sort_sift" [i64, i64, i64] []
      (Arg.var hp, Arg.var bn, Arg.imm 10#64, ()) k .auto) m := by
  have hsub : vivSortSiftArrs ⊆ vivFullArrs := by decide
  obtain ⟨F_cur, hw, hbin⟩ := hpre.core
  refine wp_call_of_spec _ _ (hSortSift (hp, bn, 10#64, ()) m _ X
    ⟨F_cur, h, vs, array64 (hp - 2304#64) ext0 ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivSortSiftArrs)) vs ⋆ R,
      hpre.bounds, hpre.cap, viv_arrLensOk_subset hsub hpre.lens, hw.arena, hpre.nodup,
      hpre.bn_le, Or.inr (Or.inr rfl), hpre.rr_in hinc hoom,
      viv_carve_x hsub vivFullArrs_nodup vivSortSiftArrs_nodup hm,
      fun ar' tmp' rr' scr' m' hlen_s ha' hnd' hperm hsrch' hmem' _ hm' => ?_⟩)
  let vs' := (((vs.set .arena ar').set .tmp_lits tmp').set .red_refs rr').set .scratch_buf scr'
  have hun' : ∀ a, a ∉ vivSortSiftArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | rfl
  have hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    unfold ModeWatchesInv; rw [ite_eq_left hpre.dm]
    exact viv_binOnly_to_watchesInv hbin
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h) (vs' := vs')
      hw hpre.lvl0 rfl hpre.lvl0 rfl (fun hi => hw.inconsistent_sound hi)
      rfl rfl rfl rfl rfl rfl ha' hmw' (hsrch' hw.srch_ok)
  have hpre' : VivTierPreInv F0 hp h0 vs0 ext0 bn h vs' :=
    { hpre with
      lens := viv_arrLensOk_merge (FullHdr.CfgEq.refl h) hpre.lens hlen_s hun'
      core := ⟨F_cur, hw', hbin⟩, nodup := hnd'
      refs := hperm.1.trans hpre.refs
      unowned := fun a ha => (hun' a (fun hs => ha (hsub hs))).trans (hpre.unowned a ha)
      rr_in := fun _ _ => hmem' }
  exact hk vs' m' hpre'
    (viv_merge_x hsub vivFullArrs_nodup vivSortSiftArrs_nodup rfl hun' hm')

public theorem viv_tier_sortSched_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp bn : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hSortSched : Γ.Has "kissat_vivify_sort_schedule" vivSortScheduleSpec)
    (hpre : VivTierPreInv F0 hp h0 vs0 ext0 bn h vs)
    (hinc : h.inconsistent = 0#64) (hoom : h.oom = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (vs' : ArrVals) (m' : Mem 64),
      VivTierPreInv F0 hp h0 vs0 ext0 bn h vs' →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_sort_schedule" [i64, i64] []
      (Arg.var hp, Arg.var bn, ()) k .auto) m := by
  have hsub : vivSortScheduleArrs ⊆ vivFullArrs := by decide
  obtain ⟨F_cur, hw, hbin⟩ := hpre.core
  refine wp_call_of_spec _ _ (hSortSched (hp, bn, ()) m _ X
    ⟨F_cur, h, vs, array64 (hp - 2304#64) ext0 ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivSortScheduleArrs)) vs ⋆ R,
      hpre.bounds.max_vars_lt, hpre.bounds.arena_cap_lt, hpre.cap.red_cap_lt,
      hpre.cap.scratch_cap_lt, hpre.bounds.cur_vars_le, hpre.bounds.arena_len_le,
      viv_arrLensOk_subset hsub hpre.lens, hw.arena, hpre.bn_le, hpre.rr_in hinc hoom,
      viv_carve_x hsub vivFullArrs_nodup vivSortScheduleArrs_nodup hm,
      fun rr' scr' m' hrr' hscr' hmem' hm' => ?_⟩)
  let vs' := { vs with red_refs := rr', scratch_buf := scr' }
  have hun' : ∀ a, a ∉ vivSortScheduleArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | rfl
  have hpre' : VivTierPreInv F0 hp h0 vs0 ext0 bn h vs' :=
    { hpre with
      lens := fun a ha => by cases a <;> first | exact hrr' | exact hscr' | exact hpre.lens _ ha
      core := ⟨F_cur,
        viv_core_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hbin⟩
      unowned := fun a ha => (hun' a (fun hs => ha (hsub hs))).trans (hpre.unowned a ha)
      rr_in := fun _ _ => hmem' }
  exact hk vs' m' hpre'
    (viv_merge_x hsub vivFullArrs_nodup vivSortScheduleArrs_nodup rfl hun' hm')

private theorem viv_arenaVarsNodup_of_perm {alen : Nat} {ar ar' : List (BitVec 32)}
    (hnd : ArenaVarsNodup alen ar) (hperm : ArenaPermEq alen ar ar') :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  have hr0 : r ∈ arenaClauseRefs ar alen := hperm.1 ▸ hr
  have ⟨_, hg, hp⟩ := hperm.2 r hr0
  have hng0 : arenaClauseGarb ar r = false := by rw [← hg]; exact hng
  exact (hp.map (· / 2)).nodup_iff.mpr (hnd r hr0 hng0)

private theorem viv_watchLarge_sub_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivWatchLargeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
  simp only [vivWatchLargeArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm

public theorem viv_tier_watch_large_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp bn bn_out : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hWatch : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec)
    (hpre : VivTierPreInv F0 hp h0 vs0 ext0 bn h vs)
    (hbn_out : bn_out.toNat ≤ h.red_cap.toNat)
    (hrr_ok : ∀ k < bn_out.toNat,
      (vs.red_refs[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivTierInv F0 hp h0 vs0 ext0 bn_out ext0 h' vs' →
      h'.cur_level = 0#64 →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_watch_large_clauses" [i64] []
      (Arg.var hp, ()) k .auto) m := by
  have hsub : vivWatchLargeArrs ⊆ vivFullArrs := by decide
  obtain ⟨F_cur, hw, hbin⟩ := hpre.core
  have hwlok : WatchLargeOk h vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort :=
    ⟨hpre.bounds.max_vars_lt, hpre.bounds.arena_cap_lt, hpre.bounds.wcap_lt,
     hpre.bounds.cur_vars_le, hpre.bounds.arena_len_le, hpre.bounds.wlen_le,
     hpre.lens .arena (by decide), hpre.lens .values (by decide), hpre.lens .level (by decide),
     hpre.lens .watch_vec (by decide), hpre.lens .watch_stk (by decide),
     hpre.lens .wsort (by decide), hpre.dm⟩
  have hm_c := viv_carve_x hsub vivFullArrs_nodup (by decide) hm
  rw [viv_watchLarge_sub_eq] at hm_c
  refine wp_call_of_spec _ _ (hWatch (hp, ()) m _ X
    ⟨h, F_cur, vs.arena, vs.values, vs.level, vs.watch_vec, vs.watch_stk, vs.wsort,
      array64 (hp - 2304#64) ext0 ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivWatchLargeArrs)) vs ⋆ R,
      hwlok, hw.arena, hpre.nodup, hw.srch_ok, viv_binOnly_to_watchesInv hbin,
      viv_binOnly_largePairs_nil hbin, by framecalc using hm_c,
      fun oom' wlen' wu' ar' wvec' wstk' wsort' m' hwl' ha' hsrch' hwat' hdw' hperm hm' => ?_⟩)
  let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wu'
  let vs' := { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hun : ∀ a, a ∉ vivWatchLargeArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | rfl
  have hlen_w : ArrLensOk h' vivWatchLargeArrs vs' := fun a ha => by
    have h1 :
        a ∈ ([.arena, .values, .level, .watch_vec, .watch_stk, .wsort] : List ArrayFieldTag) :=
      ha
    cases a <;> first
      | exact hwl'.ar_len | exact hwl'.vals_len | exact hwl'.lvl_len
      | exact hwl'.wvec_len | exact hwl'.wstk_len | exact hwl'.wsort_len
      | exact absurd h1 (by decide)
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := hpre.bounds.max_vars_lt, arena_cap_lt := hpre.bounds.arena_cap_lt
      wcap_lt := hpre.bounds.wcap_lt, cur_vars_le := hpre.bounds.cur_vars_le
      arena_len_le := hpre.bounds.arena_len_le, wlen_le := hwl'.wlen_le
      trail_end_le := hpre.bounds.trail_end_le, propagated_le := hpre.bounds.propagated_le }
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    have hdm' : h'.dense_mode = 0#64 := hpre.dm
    unfold ModeWatchesInv; rw [ite_eq_left hdm']; exact hwat'
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs')
      hw hpre.lvl0 rfl hpre.lvl0 rfl (fun hi => hw.inconsistent_sound hi)
      rfl rfl rfl rfl rfl rfl ha' hmw' hsrch'
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena :=
    viv_arenaVarsNodup_of_perm hpre.nodup hperm
  have hm_m : (Eq (h'.At hp) ⋆ ArrSet h' vivWatchLargeArrs vs' ⋆
      (array64 (hp - 2304#64) ext0 ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivWatchLargeArrs)) vs ⋆ R)) m' := by
    rw [viv_watchLarge_sub_eq]
    have h1 : h'.arena = h.arena := rfl
    have h2 : h'.values = h.values := rfl
    have h3 : h'.level = h.level := rfl
    have h4 : h'.watch_vec = h.watch_vec := rfl
    have h5 : h'.watch_stk = h.watch_stk := rfl
    have h6 : h'.wsort = h.wsort := rfl
    rw [h1, h2, h3, h4, h5, h6]
    framecalc using hm'
  have hinv : VivTierInv F0 hp h0 vs0 ext0 bn_out ext0 h' vs' :=
    { cfg := hpre.cfg.trans hcfg, m6 := hpre.m6, m6_rel := vivM6Rel_refl ext0
      bounds := hdb', cap := viv_capBounds_of_cfgEq hcfg hpre.cap
      lens := viv_arrLensOk_merge hcfg hpre.lens hlen_w hun
      core := ⟨F_cur, hw'⟩, fdec := viv_frameDecOk_of_curLevel_zero hpre.lvl0
      nodup := hnd', lm := hpre.lm, mrk := hpre.mrk, dm := hpre.dm, prob := hpre.prob
      fuel := hpre.fuel, tl := hpre.tl, mcl := hpre.mcl, extl := hpre.extl
      alen := hpre.alen, fred := hpre.fred, refs := hperm.1.trans hpre.refs
      dw := hdw'
      unowned := fun a ha => (hun a (fun hs => ha (hsub hs))).trans (hpre.unowned a ha)
      gu23 := hpre.gu23, bn_le := hbn_out
      rr_in := fun k hk => by
        show (vs.red_refs[k]?.getD 0#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat
        rw [hperm.1]; exact hrr_ok k hk }
  exact hk h' vs' m' hinv hpre.lvl0
    (viv_merge_x hsub vivFullArrs_nodup (by decide) hcfg hun hm_m)

public theorem viv_tier_getWm_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp bn : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec)
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
      VivTierInv F0 hp h0 vs0 ext0 bn ext' h vs →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h vivFullArrs vs ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_get_watermark" [i64, i64] [i64]
      (Arg.var hp, Arg.imm 5#64, ()) k .auto) m := by
  have hm_wm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      (ArrSet h vivFullArrs vs ⋆ R)) m := by framecalc using hm
  rw [hdr_ext_to_wmMem_false h hp ext (ArrSet h vivFullArrs vs ⋆ R)] at hm_wm
  have h5 : (5#64 : BitVec 64).toNat < 8 := by decide
  refine wp_call_of_spec _ _ (by
    have hs := hGetWm (hp, 5#64, ()) m (fun r m' => wp Γ Q X (k r) m') X
    dsimp only [getWatermarkSpec] at hs
    simp only [h5, ↓reduceIte] at hs
    exact hs ⟨false, ext, h.switched, _, h5, hinv.m6.len, (fun hc => by cases hc), hm_wm,
      fun r ext' m' hi' heq _ _ hm' => by
        rw [← hdr_ext_to_wmMem_false h hp ext' (ArrSet h vivFullArrs vs ⋆ R)] at hm'
        exact hk r ext' m' (viv_tier_of_wm hinv hi' heq) (by framecalc using hm')⟩)

public theorem viv_tier_clause_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp bn : BitVec 64} {cref : BitVec 32} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hClause : Γ.Has "kissat_vivify_clause" vivClauseSpec)
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs)
    (hoom : h.oom = 0#64)
    (hcr : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      VivTierInv F0 hp h0 vs0 ext0 bn ext' h' vs' →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_clause" [i64, i32] [i64]
      (Arg.var hp, Arg.var cref, ()) k .auto) m := by
  have ⟨F_cur, hw⟩ := hinv.core
  refine wp_call_of_spec _ _ (hClause (hp, cref, ()) m _ X
    ⟨F0, F_cur, ext, h, vs, R, hinv.m6, hinv.bounds, hinv.cap, hinv.lens, hw, hinv.fdec,
      hinv.nodup, hinv.dw, hinv.lm, hinv.mrk, hinv.dm, hoom, hcr, hm,
      fun r ext' h' vs' m' hcfg hm6' hmrel' hdb' hlen' hw' hfd' hnd' hlm' hmrk' hdm' _ hprob'
        hfl' hal' hfr' htl' hmcl' hext' hdw' harefs hrr hun hgu' hret huns hm' => ?_⟩)
  exact hk r ext' h' vs' m'
    (viv_tier_of_clause hinv hcfg hm6' hmrel' hdb' hlen' hw' hfd' hnd' hlm' hmrk' hdm'
      hprob' hfl' hal' hfr' htl' hmcl' hext' hdw' harefs hrr hun hgu') hret huns hm'

private theorem viv_tier_set_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp bn : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (huns : (cnfOfClauses F_cur).Unsat) :
    VivTierInv F0 hp h0 vs0 ext0 bn ext (h.set_inconsistent 1#64) vs :=
  let h' := h.set_inconsistent 1#64
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := hinv.bounds.max_vars_lt, arena_cap_lt := hinv.bounds.arena_cap_lt
      wcap_lt := hinv.bounds.wcap_lt, cur_vars_le := hinv.bounds.cur_vars_le
      arena_len_le := hinv.bounds.arena_len_le, wlen_le := hinv.bounds.wlen_le
      trail_end_le := hinv.bounds.trail_end_le, propagated_le := hinv.bounds.propagated_le }
  have hw' : CoreWitnessInv F0 F_cur h' vs :=
    { ext_sound := hw.ext_sound, inconsistent_sound := fun _ => huns
      arena := hw.arena, watches := hw.watches, cur_level_le := hw.cur_level_le
      trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain, vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true, vals_pos_on_trail := hw.vals_pos_on_trail
      vals_lvl_le := hw.vals_lvl_le, dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited, vals_level0_sound := hw.vals_level0_sound
      trail_pos_inv := hw.trail_pos_inv, vals_level0_rsn_none := hw.vals_level0_rsn_none
      frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := hw.frame_trail_before_lt, reason_inv := hw.reason_inv
      reason_lit_mem := hw.reason_lit_mem, srch_ok := hw.srch_ok }
  { cfg := hinv.cfg.trans hcfg, m6 := hinv.m6, m6_rel := hinv.m6_rel
    bounds := hdb', cap := viv_capBounds_of_cfgEq hcfg hinv.cap
    lens := viv_arrLensOk_of_cfgEq hcfg hinv.lens
    core := ⟨F_cur, hw'⟩
    fdec := viv_frameDecOk_congr hinv.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl
    nodup := hinv.nodup, lm := hinv.lm, mrk := hinv.mrk, dm := hinv.dm, prob := hinv.prob
    fuel := hinv.fuel, tl := hinv.tl, mcl := hinv.mcl, extl := hinv.extl, alen := hinv.alen
    fred := hinv.fred
    refs := hinv.refs
    dw := viv_denseWatchLargeOk_of_arenaKeep hinv.dw rfl rfl rfl
      (fun ho => ho) rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    unowned := hinv.unowned, gu23 := hinv.gu23, bn_le := hinv.bn_le, rr_in := hinv.rr_in }

public theorem viv_tier_prop_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp bn : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs)
    (hl0 : h.cur_level = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      VivTierInv F0 hp h0 vs0 ext0 bn ext' h' vs' →
      (r = 1#64 → VivTierInv F0 hp h0 vs0 ext0 bn ext' (h'.set_inconsistent 1#64) vs' ∧
        F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_propagate_ignore" [i64, i64] [i64]
      (Arg.var hp, Arg.imm 0xFFFFFFFF#64, ()) k .auto) m := by
  let F_cur := hinv.core.choose
  have hw : CoreWitnessInv F0 F_cur h vs := hinv.core.choose_spec
  refine wp_call_of_spec _ _ (hProp (hp, 0xFFFFFFFF#64, ()) m _ X
    ⟨F0, F_cur, ext, h, vs, ArrSet h (vivFullArrs.filter (· ∉ propSearchArrs)) vs ⋆ R,
      hinv.m6, hinv.bounds, hinv.cap, viv_arrLensOk_subset propSearchArrs_sub_full hinv.lens,
      hw, hinv.dw, hinv.nodup, hinv.dm,
      viv_carve_xin propSearchArrs_sub_full vivFullArrs_nodup propSearchArrs_nodup hm,
      fun r ext' h' vs' m' hvp _ hm' => ?_⟩)
  have hinv' := viv_tier_of_prop hinv hl0 hvp
  exact hk r ext' h' vs' m' hinv'
    (fun hr1 =>
      have hu := viv_unsat_of_conflict_lvl0 hvp.core (hvp.cur_level.trans hl0) (hvp.on_1 hr1).2
      ⟨viv_tier_set_inconsistent hinv' hvp.core hu.1, hu.2⟩)
    (viv_merge_xin propSearchArrs_sub_full vivFullArrs_nodup propSearchArrs_nodup
      hvp.hdr.cfg hvp.unowned hm')

public theorem viv_tier_of_bt0 {F0 : CNF Nat} {hp bn : BitVec 64} {h0 h h' : FullHdr}
    {vs0 vs vs' : ArrVals} {ext0 ext : List (BitVec 64)}
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn ext h vs) {F_cur : List (List Nat)}
    (hcfg : h.CfgEq h') (hdb' : DenseHdrBounds h') (hcb' : VivCapBounds h')
    (hlen' : ArrLensOk h' vivFullArrs vs') (hw' : CoreWitnessInv F0 F_cur h' vs')
    (hcl0 : h'.cur_level = 0#64)
    (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hlm' : VivLitMarksClear h'.max_vars.toNat vs'.lit_mark)
    (hmrk' : VivMrkZero h'.max_vars.toNat vs'.mark) (hdm' : h'.dense_mode = 0#64)
    (hprob' : h'.probing = h.probing) (hfl' : h'.fuel = h.fuel)
    (hal' : h'.arena_len = h.arena_len) (hfr' : h'.first_reducible = h.first_reducible)
    (htl' : h'.tmp_len = h.tmp_len)
    (hmcl' : h'.min_clr_len = h.min_clr_len) (hext' : h'.extend_len = h.extend_len)
    (hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') (har' : vs'.arena = vs.arena)
    (hrr' : vs'.red_refs = vs.red_refs) (hgu' : vs'.glue_used = vs.glue_used)
    (hun' : ∀ a, a ∉ vivFullArrs → vs' a = vs a) :
    VivTierInv F0 hp h0 vs0 ext0 bn ext h' vs' :=
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  { cfg := hinv.cfg.trans hcfg
    m6 := hinv.m6
    m6_rel := hinv.m6_rel
    bounds := hdb'
    cap := hcb'
    lens := hlen'
    core := ⟨F_cur, hw'⟩
    fdec := viv_frameDecOk_of_curLevel_zero hcl0
    nodup := hnd'
    lm := hlm'
    mrk := hmrk'
    dm := hdm'
    prob := hprob'.trans hinv.prob
    fuel := by rw [hfl']; exact hinv.fuel
    tl := htl'.trans hinv.tl
    mcl := hmcl'.trans hinv.mcl
    extl := hext'.trans hinv.extl
    alen := hal'.trans hinv.alen
    fred := hfr'.trans hinv.fred
    refs := by rw [hal', har']; exact hinv.refs
    dw := hdw' hinv.dw
    unowned := fun a ha => (hun' a ha).trans (hinv.unowned a ha)
    gu23 := by rw [hgu']; exact hinv.gu23
    bn_le := by rw [hrc]; exact hinv.bn_le
    rr_in := fun k hk => by rw [hal', har', hrr']; exact hinv.rr_in k hk }

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
