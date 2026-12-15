/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.TierHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivDecide
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DeduceBfs
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic

/-!
# Shared State Relation for `instantiate` / `finish` (`Proofs.Vivify.VivRel`)

`VivRel F0 F_cur hp h vs ext h' vs' ext'` bundles exactly the post-relation of
`vivInstSpec` / `vivFinishSpec` / `vivClauseSpec` (minus the return code), with `refl`/`trans`
and step lemmas for `kissat_backtrack`, `kissat_propagate_ignore`, `kissat_vivify_deduce`,
`kissat_vivify_commit`, and the decision assignment.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. The Relation -/

/-- Post-relation of the `instantiate` / `finish` / `clause` specs (state part). -/
public structure VivRel (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (ext : List (BitVec 64))
    (h' : FullHdr) (vs' : ArrVals) (ext' : List (BitVec 64)) : Prop where
  cfg : h.CfgEq h'
  m6 : M6Geom hp ext'
  m6_rel : VivM6Rel ext ext'
  bounds : DenseHdrBounds h'
  cap : VivCapBounds h'
  lens : ArrLensOk h' vivFullArrs vs'
  core : CoreWitnessInv F0 F_cur h' vs'
  fdec : VivFrameDecOk h' vs'
  nodup : ArenaVarsNodup h'.arena_len.toNat vs'.arena
  lm : VivLitMarksClear h'.max_vars.toNat vs'.lit_mark
  mrk : VivMrkZero h'.max_vars.toNat vs'.mark
  dm : h'.dense_mode = 0#64
  cv : h'.cur_vars = h.cur_vars
  prob : h'.probing = h.probing
  fuel : h'.fuel.toNat ≤ h.fuel.toNat
  alen : h'.arena_len = h.arena_len
  fred : h'.first_reducible = h.first_reducible
  tl : h'.tmp_len = h.tmp_len
  mcl : h'.min_clr_len = h.min_clr_len
  extl : h'.extend_len = h.extend_len
  dw : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs'
  refs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs.arena h.arena_len.toNat
  rr : vs'.red_refs = vs.red_refs
  unowned : ∀ a, a ∉ vivFullArrs → vs' a = vs a
  gu23 : vs'.glue_used[23]? = vs.glue_used[23]?

namespace VivRel

variable {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}

public theorem refl {h : FullHdr} {vs : ArrVals} {ext : List (BitVec 64)}
    (hm6 : M6Geom hp ext) (hbd : DenseHdrBounds h) (hcap : VivCapBounds h)
    (hlen : ArrLensOk h vivFullArrs vs) (hw : CoreWitnessInv F0 F_cur h vs)
    (hfd : VivFrameDecOk h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlm : VivLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hmrk : VivMrkZero h.max_vars.toNat vs.mark) (hdm : h.dense_mode = 0#64) :
    VivRel F0 F_cur hp h vs ext h vs ext :=
  ⟨FullHdr.CfgEq.refl h, hm6, vivM6Rel_refl ext, hbd, hcap, hlen, hw, hfd, hnd, hlm, hmrk, hdm,
    rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, fun hdw => hdw, rfl, rfl, fun _ _ => rfl,
    rfl⟩

public theorem trans {h1 h2 h3 : FullHdr} {vs1 vs2 vs3 : ArrVals}
    {e1 e2 e3 : List (BitVec 64)}
    (r12 : VivRel F0 F_cur hp h1 vs1 e1 h2 vs2 e2) (r23 : VivRel F0 F_cur hp h2 vs2 e2 h3 vs3 e3) :
    VivRel F0 F_cur hp h1 vs1 e1 h3 vs3 e3 :=
  ⟨r12.cfg.trans r23.cfg, r23.m6, vivM6Rel_trans r12.m6_rel r23.m6_rel, r23.bounds, r23.cap,
    r23.lens, r23.core, r23.fdec, r23.nodup, r23.lm, r23.mrk, r23.dm, r23.cv.trans r12.cv,
    r23.prob.trans r12.prob, Nat.le_trans r23.fuel r12.fuel, r23.alen.trans r12.alen,
    r23.fred.trans r12.fred, r23.tl.trans r12.tl, r23.mcl.trans r12.mcl, r23.extl.trans r12.extl,
    fun hdw => r23.dw (r12.dw hdw), r23.refs.trans r12.refs, r23.rr.trans r12.rr,
    viv_unowned_trans r12.unowned r23.unowned, r23.gu23.trans r12.gu23⟩

/-- The relation is a self-relation of its target state. -/
public theorem self {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) : VivRel F0 F_cur hp h vs e h vs e :=
  refl r.m6 r.bounds r.cap r.lens r.core r.fdec r.nodup r.lm r.mrk r.dm

/-- Header-only update preserving every field the relation reads. -/
public theorem hdr {h0 h h' : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hcfg : h.CfgEq h')
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hfr : h'.first_reducible = h.first_reducible)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent) (hpr : h'.propagated = h.propagated)
    (hprob : h'.probing = h.probing) (hfl : h'.fuel = h.fuel)
    (htl : h'.tmp_len = h.tmp_len) (hmcl : h'.min_clr_len = h.min_clr_len)
    (hext : h'.extend_len = h.extend_len) (hoom : h'.oom = h.oom) :
    VivRel F0 F_cur hp h0 vs0 e0 h' vs e := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdb : DenseHdrBounds h := r.bounds
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv]; exact hdb.max_vars_lt
      arena_cap_lt := by rw [hac]; exact hdb.arena_cap_lt
      wcap_lt := by rw [hwc]; exact hdb.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact hdb.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hdb.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hdb.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hdb.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hdb.propagated_le }
  have r1 : VivRel F0 F_cur hp h vs e h' vs e :=
    ⟨hcfg, r.m6, vivM6Rel_refl e, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
      viv_arrLensOk_of_cfgEq hcfg r.lens,
      viv_core_congr r.core hcv hal hwl hte hcl hdm hinc rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      viv_frameDecOk_congr r.fdec (by rw [hcl]; exact Nat.le_refl _) hcv rfl rfl rfl rfl,
      by rw [hal]; exact r.nodup, by rw [hmv]; exact r.lm, by rw [hmv]; exact r.mrk,
      hdm.trans r.dm, hcv, hprob, by rw [hfl]; exact Nat.le_refl _, hal, hfr, htl, hmcl, hext,
      fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw hdm hcv hal (fun ho => hoom.symm.trans ho)
        rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩),
      by rw [hal], rfl, fun _ _ => rfl, rfl⟩
  exact r.trans r1

end VivRel

/-! ## 2. Arena Glue-Preservation Transport -/

/-- `CoreWitnessInv` transport across an arena update preserving refs, garbage bits, sizes, and
literals of every live clause. -/
public theorem viv_coreWitnessInv_arenaKeep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hrefs : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hkeep : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h.arena_len.toNat) vs'.arena)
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
        exact WatchSliceOk.large h0 h1 h2 h3 (hrefs ▸ hmem) ih
    have hs2 : ∀ l al wstk sz,
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk l al sz →
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena wstk l al sz := by
      intro l al wstk sz hs
      induction hs with
      | empty => exact DenseWatchSliceOk.empty
      | bin h0 h1 h2 h3 h4 _ ih => exact DenseWatchSliceOk.bin h0 h1 h2 h3 h4 ih
      | occ h0 h1 h2 h3 h4 hmem _ ih =>
        exact DenseWatchSliceOk.occ h0 h1 h2 h3 h4 (hrefs ▸ hmem) ih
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
            have hpr := hkeep _ hmem
            refine ⟨hrefs ▸ hmem, hpr.1 ▸ hgb, fun q hq => ?_⟩
            rw [hpr.2.2] at hq
            exact hlits q hq
      reason_lit_mem := fun idx hidx => by
        dsimp only
        rw [htr, hrs]
        intro hne hmask
        have hm := hw.reason_lit_mem idx hidx hne hmask
        have hr := hw.reason_inv idx hidx hne
        simp only [hmask, ne_eq, not_true_eq_false, ↓reduceIte] at hr
        rw [(hkeep _ hr.1).2.2]; exact hm
      srch_ok := hsrch' }

/-- `CoreWitnessInv` transport across a `VivArenaGluePres` arena update. -/
private theorem viv_coreWitnessInv_arenaGluePres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hvp : VivArenaGluePres h.arena_len.toNat vs.arena vs'.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk)
    (hvl : vs'.values = vs.values) (hll : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail) :
    CoreWitnessInv F0 F_cur h vs' :=
  viv_coreWitnessInv_arenaKeep hw ha' hvp.1
    (fun r hr => ⟨(hvp.2 r hr).1, (hvp.2 r hr).2.1, (hvp.2 r hr).2.2.1⟩)
    (viv_arenaLargeSrchOk_of_pres hw.srch_ok hvp.1 fun r hr =>
      let p := hvp.2 r hr; ⟨p.1, p.2.1, p.2.2.2.2.2.2.2⟩)
    hwv hws hvl hll hrs htr htp hft

/-! ## 3. Backtrack -/

public theorem viv_rel_bt_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (targ : Arg Val i64)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e →
      h'.cur_level.toNat = min h.cur_level.toNat targ.val.toNat →
      h'.oom = h.oom →
      (∀ a, a ∉ vivUnreasonArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_backtrack" [i64, i64] []
      (Arg.var hp, targ, ()) k .auto) m := by
  have hBtArr := backtrackArrSetSpec_of_spec vivFullArrs_nodup
    (by decide : vivUnreasonArrs ⊆ vivFullArrs) hBt
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h vivFullArrs vs ⋆
      (array64 (hp - 2304#64) e ⋆ R)) m := by framecalc using hm
  refine wp_call_of_spec _ _ (hBtArr (hp, targ.val, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) e ⋆ R,
      viv_tier_backtrackOk r.bounds r.core.cur_level_le r.lens, hm1, ?_⟩)
  dsimp only
  split
  · rename_i hle
    exact hk h vs m (r.trans (VivRel.self r)) (Nat.min_eq_left hle).symm rfl
      (fun _ _ => rfl) hm
  · rename_i hne
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' hbt hm'
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' targ.val
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    have hcfg : h.CfgEq h' := by cases h; rfl
    have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
    have hal : h'.arena_len = h.arena_len := by cases h; rfl
    have hwl : h'.wlen = h.wlen := by cases h; rfl
    have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
    have hinc : h'.inconsistent = h.inconsistent := by cases h; rfl
    have hcl : h'.cur_level = targ.val := by cases h; rfl
    have hprob : h'.probing = h.probing := by cases h; rfl
    have hfl : h'.fuel = h.fuel := by cases h; rfl
    have hte1 : h'.trail_end = te' := by cases h; rfl
    have hpr1 : h'.propagated = prop' := by cases h; rfl
    have ⟨hpt, hpb, hvl, hll, hrl, htrl, htp, hhp, hps, hte_le, hpr_le, _⟩ := hbt
    have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
    have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
    have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
    have hdb : DenseHdrBounds h := r.bounds
    have hdb' : DenseHdrBounds h' :=
      { max_vars_lt := by rw [hmv]; exact hdb.max_vars_lt
        arena_cap_lt := by rw [hac]; exact hdb.arena_cap_lt
        wcap_lt := by rw [hwc]; exact hdb.wcap_lt
        cur_vars_le := by rw [hcv, hmv]; exact hdb.cur_vars_le
        arena_len_le := by rw [hal, hac]; exact hdb.arena_len_le
        wlen_le := by rw [hwl, hwc]; exact hdb.wlen_le
        trail_end_le := by rw [hte1, hcv]; exact Nat.le_trans hte_le hdb.trail_end_le
        propagated_le := by rw [hte1, hpr1]; exact hpr_le }
    have hlen : ArrLensOk h vivFullArrs vs := r.lens
    have hlen_u : ArrLensOk h' vivFullArrs vs' := fun a ha => by
      have hel : expectedArrLen h' a = expectedArrLen h a := expectedArrLen_congr_hdr hcfg a
      rw [hel]
      cases a <;> first
        | exact hvl.trans (hlen .values ha)
        | exact hpt.trans (hlen .phases_target ha)
        | exact hpb.trans (hlen .phases_best ha)
        | exact hll.trans (hlen .level ha)
        | exact hrl.trans (hlen .reason ha)
        | exact htrl.trans (hlen .trail ha)
        | exact htp.trans (hlen .trail_pos ha)
        | exact hhp.trans (hlen .heap ha)
        | exact hps.trans (hlen .pos ha)
        | exact hlen _ ha
    have hcl_lt : targ.val.toNat < h.cur_level.toNat := Nat.lt_of_not_le hne
    have hte_len : h.trail_end.toNat ≤ vs.trail.length := by
      have htl : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
      have := hdb.trail_end_le; have := hdb.cur_vars_le; omega
    have hw' := coreWitnessInv_of_backtrack (h' := h') (vs' := vs')
      r.core hte_len hcl_lt hcv hal hwl hdm' hinc hcl rfl rfl rfl rfl hbt
    have hfd' : VivFrameDecOk h' vs' :=
      viv_frameDecOk_of_backtrack r.fdec hcv hcl hcl_lt rfl
        (coreWitnessInv_toBacktrackTrailInv r.core hte_len) hbt
    have hun : ∀ a, a ∉ vivUnreasonArrs → vs' a = vs a := fun a ha => by
      cases a <;> first | exact absurd (by decide) ha | rfl
    have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
      ⟨hcfg, r.m6, vivM6Rel_refl e, hdb', viv_capBounds_of_cfgEq hcfg r.cap, hlen_u, hw', hfd',
        by rw [hal]; exact r.nodup, by rw [hmv]; exact r.lm, by rw [hmv]; exact r.mrk,
        hdm'.trans r.dm, hcv, hprob, by rw [hfl]; exact Nat.le_refl _, hal, (by cases h; rfl),
        (by cases h; rfl), (by cases h; rfl), (by cases h; rfl),
        fun hdw0 => viv_denseWatchLargeOk_of_arenaKeep hdw0 hdm' hcv hal
          (fun ho => by cases h; exact ho) rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩),
        by rw [hal], rfl,
        fun a ha => hun a (fun hu => ha ((by decide : vivUnreasonArrs ⊆ vivFullArrs) hu)), rfl⟩
    exact hk h' vs' m' (r.trans r1) (by rw [hcl]; exact (Nat.min_eq_right (by omega)).symm)
      (by cases h; rfl) hun (by framecalc using hm')

/-! ## 4. `kissat_propagate_ignore` -/

public theorem viv_rel_prop_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (iarg : Arg Val i64)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (pr : BitVec 64) (e' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e' →
      VivPropPost F0 F_cur hp h h' e e' vs vs' pr →
      (pr = 1#64 → h'.confl_type = 2#64 → h'.confl_ref ≠ iarg.val) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (pr, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_propagate_ignore" [i64, i64] [i64]
      (Arg.var hp, iarg, ()) k .auto) m := by
  have hsub := propSearchArrs_sub_full
  refine wp_call_of_spec _ _ (hProp (hp, iarg.val, ()) m _ X
    ⟨F0, F_cur, e, h, vs, ArrSet h (vivFullArrs.filter (· ∉ propSearchArrs)) vs ⋆ R,
      r.m6, r.bounds, r.cap, viv_arrLensOk_subset hsub r.lens, r.core, r.dw hdw0, r.nodup, r.dm,
      viv_carve_xin hsub vivFullArrs_nodup propSearchArrs_nodup hm,
      fun pr e' h' vs' m' hvp hign hm' => ?_⟩)
  have hcfg : h.CfgEq h' := hvp.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hvp.unowned .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hvp.unowned .mark (by decide)
  have hrr : vs'.red_refs = vs.red_refs := hvp.unowned .red_refs (by decide)
  have hfd_eq : vs'.frame_dec = vs.frame_dec := hvp.unowned .frame_dec (by decide)
  have hfd' : VivFrameDecOk h' vs' := fun L h1 hL => by
    rw [hvp.cur_level] at hL
    obtain ⟨hdl_lt, hval, hlvl, hrsn⟩ := r.fdec L h1 hL
    have hne0 : vs.values[(vs.frame_dec[L]?.getD 0#32).toNat]?.getD 0#8 ≠ 0#8 := by
      rw [hval]; decide
    obtain ⟨idx, hidx, htr⟩ := r.core.vals_pos_on_trail _ hdl_lt hval (by omega)
    rw [hfd_eq, hvp.hdr.cur_vars]
    refine ⟨hdl_lt, ?_, ?_, ?_⟩
    · rw [hvp.values_pres _ hdl_lt hne0]; exact hval
    · rw [hvp.level_pres_vals _ hdl_lt hne0]; exact hlvl
    · have hrp := hvp.reason_pres (Or.inl rfl) idx hidx
      rw [htr] at hrp
      rw [hrp]; exact hrsn
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e' :=
    ⟨hcfg, hvp.m6, hvp.ext_rel, hvp.bounds, viv_capBounds_of_cfgEq hcfg r.cap,
      viv_arrLensOk_merge hcfg r.lens hvp.lens hvp.unowned, hvp.core, hfd', hvp.nodup_pres r.nodup,
      by rw [hmv, hlm_eq]; exact r.lm, by rw [hmv, hmrk_eq]; exact r.mrk,
      hvp.dense_mode.trans r.dm, hvp.hdr.cur_vars, hvp.probing, hvp.fuel_le, hvp.arena_len,
      hvp.first_reducible, hvp.hdr.tmp_len, hvp.hdr.min_clr_len, hvp.hdr.extend_len, hvp.watch_ok,
      by rw [hvp.arena_len, hvp.arena_perm.1], hrr,
      fun a ha => hvp.unowned a (fun hs => ha (hsub hs)), hvp.glue_used_23_eq⟩
  exact hk pr e' h' vs' m' (r.trans r1) hvp hign
    (viv_merge_xin hsub vivFullArrs_nodup propSearchArrs_nodup hcfg hvp.unowned hm')

/-! ## 5. `kissat_vivify_deduce` -/

public theorem viv_rel_ded_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hDed : Γ.Has "kissat_vivify_deduce" vivDeduceSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (carg sarg iarg : Arg Val i32)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hcr : carg.val.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena carg.val.toNat = false)
    (hsz : sarg.val.toNat ≤ h.max_vars.toNat)
    (htmp : ∀ k < sarg.val.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hconfl : iarg.val = 0xFFFFFFFF#32 →
      VivConflictOk F_cur h vs ∨ h.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vs.arena carg.val.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (himp : iarg.val ≠ 0xFFFFFFFF#32 →
      iarg.val.toNat < 2 * h.cur_vars.toNat ∧ vs.values[iarg.val.toNat]?.getD 0#8 = 1#8)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ (olen : BitVec 32) (asz' rsz' : BitVec 64) (ar' mclr' ws1' ws2' : List (BitVec 32))
        (mrk' lm' : List (BitVec 8)) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 ((h.set_ant_sz asz').set_res_sz rsz')
        { vs with arena := ar', min_clr := mclr', mark := mrk', lit_mark := lm',
                  work_stk1 := ws1', work_stk2 := ws2' } e →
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
        VivDeduceSubWitness F_cur h vs sarg.val.toNat) →
      (Eq (((h.set_ant_sz asz').set_res_sz rsz').At hp) ⋆ array64 (hp - 2304#64) e ⋆
        ArrSet ((h.set_ant_sz asz').set_res_sz rsz') vivFullArrs
          { vs with arena := ar', min_clr := mclr', mark := mrk', lit_mark := lm',
                    work_stk1 := ws1', work_stk2 := ws2' } ⋆ R) m' →
      wp Γ Q X (k (olen, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_deduce" [i64, i32, i32, i32] [i32]
      (Arg.var hp, carg, sarg, iarg, ()) k .auto) m := by
  have hsub : vivDeduceArrs ⊆ vivFullArrs := by decide
  refine wp_call_of_spec _ _ (hDed (hp, carg.val, sarg.val, iarg.val, ()) m _ X
    ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) e ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivDeduceArrs)) vs ⋆ R,
      r.bounds, viv_arrLensOk_subset hsub r.lens, vivDeduceCoreOk_of_core r.core, r.nodup, r.lm,
      r.mrk, hcr, hng, hsz, htmp, hconfl, himp,
      viv_carve_x hsub vivFullArrs_nodup vivDeduceArrs_nodup hm,
      fun olen ar' mclr' ws1' ws2' mrk' lm' asz' rsz' m' hlen' hd' hnd' hlc' hmz' _ hrefs
        hpres hent hwit hm' => ?_⟩)
  let h' := (h.set_ant_sz asz').set_res_sz rsz'
  let vs' : ArrVals :=
    { vs with arena := ar', min_clr := mclr', mark := mrk', lit_mark := lm',
              work_stk1 := ws1', work_stk2 := ws2' }
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hinc : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hcl : h'.cur_level = h.cur_level := by cases h; rfl
  have hprob : h'.probing = h.probing := by cases h; rfl
  have hfl : h'.fuel = h.fuel := by cases h; rfl
  have hte : h'.trail_end = h.trail_end := by cases h; rfl
  have hpr : h'.propagated = h.propagated := by cases h; rfl
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdb : DenseHdrBounds h := r.bounds
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv]; exact hdb.max_vars_lt
      arena_cap_lt := by rw [hac]; exact hdb.arena_cap_lt
      wcap_lt := by rw [hwc]; exact hdb.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact hdb.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hdb.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hdb.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hdb.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hdb.propagated_le }
  have hunD : ∀ a, a ∉ vivDeduceArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | rfl
  have ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena := by
    have := hd'.arena; rw [hcv, hal] at this; exact this
  have hw1 : CoreWitnessInv F0 F_cur h vs' :=
    viv_coreWitnessInv_arenaGluePres r.core ha' hpres rfl rfl rfl rfl rfl rfl rfl rfl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    viv_core_congr hw1 hcv hal hwl hte hcl hdm' hinc rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hlen_m : ArrLensOk h' vivFullArrs vs' := viv_arrLensOk_merge hcfg r.lens hlen' hunD
  have hal0 : h.arena_len.toNat ≤ vs.arena.length := by
    have hl : vs.arena.length = h.arena_cap.toNat := r.lens .arena (by decide)
    rw [hl]; exact hdb.arena_len_le
  have hal'_h : h.arena_len.toNat ≤ vs'.arena.length := by
    have hl : vs'.arena.length = h'.arena_cap.toNat := hlen_m .arena (by decide)
    rw [hl, hac]; exact hdb.arena_len_le
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
    ⟨hcfg, r.m6, vivM6Rel_refl e, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
      hlen_m, hw',
      viv_frameDecOk_congr r.fdec (by rw [hcl]; exact Nat.le_refl _) hcv rfl rfl rfl rfl,
      hnd', by rw [hmv]; exact hlc',
      by rw [hmv]; exact hmz', hdm'.trans r.dm, hcv, hprob, by rw [hfl]; exact Nat.le_refl _,
      hal, (by cases h; rfl), (by cases h; rfl), (by cases h; rfl), (by cases h; rfl),
      fun hdw0 => viv_denseWatchLargeOk_of_arenaKeep
        (viv_denseWatchLargeOk_of_vivArenaPres (F_cur := F_cur) hdw0 hal0 hal'_h r.core.arena
          ha' hpres.1 (fun q hq => let p := hpres.2 q hq; ⟨p.1, p.2.1, p.2.2.1⟩) rfl rfl)
        hdm' hcv hal (fun ho => by cases h; exact ho) rfl rfl (by rw [hal])
        (fun _ _ => ⟨rfl, rfl, rfl⟩),
      by rw [hal]; exact hpres.1, rfl, fun a ha => hunD a (fun hs => ha (hsub hs)), rfl⟩
  exact hk olen asz' rsz' ar' mclr' ws1' ws2' mrk' lm' m' (r.trans r1) hrefs hpres hent hwit
    (viv_merge_x hsub vivFullArrs_nodup vivDeduceArrs_nodup hcfg hunD hm')

/-! ## 6. `kissat_vivify_commit` -/

public theorem viv_rel_commit_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hCommit : Γ.Has "kissat_vivify_commit" vivCommitSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (carg oarg iarg : Arg Val i32)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hdw0 : DenseWatchLargeOk h0 vs0)
    (hoom : h.oom = 0#64)
    (hcr : carg.val.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena carg.val.toNat = false)
    (holen : oarg.val.toNat ≤ h.max_vars.toNat)
    (hent : oarg.val.toNat < arenaClauseSize vs.arena carg.val.toNat →
      (∀ i < oarg.val.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      ((vs.work_stk2.take oarg.val.toNat).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((vs.work_stk2.take oarg.val.toNat).map BitVec.toNat)))
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (cr : BitVec 64) (e' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e' →
      h'.cur_level.toNat ≤ h.cur_level.toNat →
      (cr = 1#64 ∨ cr = 2#64 ∨ cr = 20#64) → (cr = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (cr, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_commit" [i64, i32, i32, i32] [i64]
      (Arg.var hp, carg, oarg, iarg, ()) k .auto) m := by
  have hsub : vivCommitArrs ⊆ vivFullArrs := by decide
  refine wp_call_of_spec _ _ (hCommit (hp, carg.val, oarg.val, iarg.val, ()) m _ X
    ⟨F0, F_cur, e, h, vs, ArrSet h (vivFullArrs.filter (· ∉ vivCommitArrs)) vs ⋆ R,
      r.m6, r.bounds, r.cap, viv_arrLensOk_subset hsub r.lens, r.core, r.nodup, r.dw hdw0,
      r.dm, hoom, hcr, hng, holen, hent,
      viv_carve_xin hsub vivFullArrs_nodup vivCommitArrs_nodup hm,
      fun cr e' h' vs' m' hcfg hm6' hm6r hdb' hlen' hw' hfd' hnd' hdm' hcv hal hfr hprob hfl hcl_le
        htl' hmcl' hext' hdw' hrefs hun hgu' hcr' h20 hm' => ?_⟩)
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hun .mark (by decide)
  have hrr : vs'.red_refs = vs.red_refs := hun .red_refs (by decide)
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e' :=
    ⟨hcfg, hm6', hm6r, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
      viv_arrLensOk_merge hcfg r.lens hlen' hun, hw', hfd' r.fdec, hnd',
      by rw [hmv, hlm_eq]; exact r.lm, by rw [hmv, hmrk_eq]; exact r.mrk, hdm', hcv, hprob, hfl,
      hal, hfr, htl', hmcl', hext', hdw', hrefs, hrr,
      fun a ha => hun a (fun hs => ha (hsub hs)), hgu'⟩
  exact hk cr e' h' vs' m' (r.trans r1) hcl_le hcr' h20
    (viv_merge_xin hsub vivFullArrs_nodup vivCommitArrs_nodup hcfg hun hm')

/-! ## 7. Decision Frame Stores + `kissat_assign` -/

/-- Rest of `vivFullArrs` outside the decision frame arrays. -/
public abbrev vivFrameRest : List ArrayFieldTag :=
  vivFullArrs.filter (· ∉ [ArrayFieldTag.frame_trail, .frame_dec])

private theorem viv_frame_sub (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.frame_trail, .frame_dec] vs =
      (array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.frame_dec vs.frame_dec) := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]

/-- Expose `frame_trail` / `frame_dec` out of the full footprint. -/
public theorem viv_frame_carve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
      array (t := i32) h.frame_dec vs.frame_dec ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h vivFrameRest vs ⋆ R)) m := by
  rw [ArrSet.carve [ArrayFieldTag.frame_trail, .frame_dec] (by decide) vivFullArrs_nodup
    (by decide), viv_frame_sub] at hm
  framecalc using hm

/-- Fold the decision frame stores and the `cur_level` header write back into the footprint. -/
public theorem viv_frame_merge {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {ft fd : List (BitVec 32)} (hcfg : h.CfgEq h1)
    (hm : (Eq (h1.At hp) ⋆ array (t := i32) h.frame_trail ft ⋆
      array (t := i32) h.frame_dec fd ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h vivFrameRest vs ⋆ R)) m) :
    (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet h1 vivFullArrs { vs with frame_trail := ft, frame_dec := fd } ⋆ R) m := by
  have hrest : ArrSet h vivFrameRest vs =
      ArrSet h1 vivFrameRest { vs with frame_trail := ft, frame_dec := fd } := by
    rw [ArrSet.congr_hdr hcfg]
    exact (ArrSet.congr_vals fun a ha => by
      simp only [vivFrameRest, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      cases a <;> first | rfl | exact absurd ha.2 (by simp)).symm
  rw [hrest] at hm
  rw [ArrSet.carve [ArrayFieldTag.frame_trail, .frame_dec] (by decide) vivFullArrs_nodup
    (by decide), viv_frame_sub]
  have hft : h1.frame_trail = h.frame_trail := (congrArg FullHdrCfg.frame_trail hcfg)
  have hfd : h1.frame_dec = h.frame_dec := (congrArg FullHdrCfg.frame_dec hcfg)
  simp only [hft, hfd]
  framecalc using hm

public theorem viv_rel_assign_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (larg rarg : Arg Val i32)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hrsn : rarg.val = 0xFFFFFFFF#32)
    (hlit : larg.val.toNat < 2 * h.cur_vars.toNat)
    (hval0 : vs.values[larg.val.toNat]?.getD 0#8 = 0#8)
    (hm : (Eq ((h.set_cur_level (h.cur_level + 1#64)).At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet (h.set_cur_level (h.cur_level + 1#64)) vivFullArrs
        { vs with
          frame_trail := vs.frame_trail.set (h.cur_level + 1#64).toNat (h.trail_end.setWidth 32)
          frame_dec := vs.frame_dec.set (h.cur_level + 1#64).toNat larg.val } ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ m' : Mem 64,
      let h1 := h.set_cur_level (h.cur_level + 1#64)
      let vs1 : ArrVals :=
        { vs with
          frame_trail := vs.frame_trail.set (h.cur_level + 1#64).toNat (h.trail_end.setWidth 32)
          frame_dec := vs.frame_dec.set (h.cur_level + 1#64).toNat larg.val }
      let h' := assignHdrSet h1 larg.val vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat)
      let vs' := assignVals h1 vs1 larg.val 0xFFFFFFFF#32
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e →
      (h.cur_level + 1#64).toNat = h.cur_level.toNat + 1 →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_assign" [i64, i32, i32] []
      (Arg.var hp, larg, rarg, ()) k .auto) m := by
  have hAsg := assignArrSetSpec_of_spec vivFullArrs_nodup vivAssignArrs_sub_full hAssign
  obtain ⟨hnl1, hnl, hte_lt, hbd', hcfg', hlen', hw'⟩ :=
    viv_decide_assign (lit := larg.val) r.bounds r.lens r.core hlit hval0
  let h1 := h.set_cur_level (h.cur_level + 1#64)
  let vs1 : ArrVals :=
    { vs with
      frame_trail := vs.frame_trail.set (h.cur_level + 1#64).toNat (h.trail_end.setWidth 32)
      frame_dec := vs.frame_dec.set (h.cur_level + 1#64).toNat larg.val }
  have hdb := r.bounds
  have hmx := hdb.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hdb.cur_vars_le
  have hlen : ArrLensOk h vivFullArrs vs := r.lens
  have hok : AssignOk h1 vs1.values vs1.phases vs1.flags vs1.level vs1.reason vs1.trail
      vs1.trail_pos := by
    have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
    have hph : vs.phases.length = h.max_vars.toNat := hlen .phases (by decide)
    have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
    have hll : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
    have hrl : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
    have htl : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
    have htp : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
    have hcv1 : h1.cur_vars = h.cur_vars := by cases h; rfl
    have hmv1 : h1.max_vars = h.max_vars := by cases h; rfl
    refine ⟨by rw [hcv1, hmv1]; exact hcv, by rw [hmv1]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hcv1, hmv1] <;> dsimp only [vs1] <;> omega
  have hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 vivFullArrs vs1 ⋆
      (array64 (hp - 2304#64) e ⋆ R)) m := by framecalc using hm
  have hcl1_pos : 0 < h1.cur_level.toNat := by
    show 0 < (h.cur_level + 1#64).toNat; omega
  have hcl1_lt : h1.cur_level.toNat < 2 ^ 32 := by
    show (h.cur_level + 1#64).toNat < 2 ^ 32; omega
  refine wp_call_of_spec _ _ (hAsg (hp, larg.val, rarg.val, ()) m _ X
    ⟨h1, vs1, array64 (hp - 2304#64) e ⋆ R, hcl1_pos, hcl1_lt, hok, hm1, ?_⟩)
  have hcond : ¬(h1.cur_vars.toNat ≤ larg.val.toNat / 2 ∨
      h1.max_vars.toNat ≤ h1.trail_end.toNat ∨
      vs1.values[larg.val.toNat]?.getD 0#8 ≠ 0#8) := by
    show ¬(h.cur_vars.toNat ≤ larg.val.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[larg.val.toNat]?.getD 0#8 ≠ 0#8)
    intro hc; rcases hc with hc | hc | hc
    · omega
    · omega
    · exact hc hval0
  dsimp only
  rw [ite_eq_right hcond]
  intro m' hm'
  rw [hrsn] at hm'
  let h' := assignHdrSet h1 larg.val vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat)
  let vs' := assignVals h1 vs1 larg.val 0xFFFFFFFF#32
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg'
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hprob : h'.probing = h.probing := by cases h; rfl
  have hfl : h'.fuel = h.fuel := by cases h; rfl
  have hcl' : h'.cur_level.toNat = h.cur_level.toNat + 1 := by
    show (h.cur_level + 1#64).toNat = h.cur_level.toNat + 1; exact hnl1
  have hfd_len : vs.frame_dec.length = h.max_vars.toNat + 1 := hlen .frame_dec (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hrl_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have hfd' : VivFrameDecOk h' vs' := fun L h1L hL => by
    rw [hcl'] at hL
    have hL_lt_fd : L < vs.frame_dec.length := by omega
    by_cases htop : L = h.cur_level.toNat + 1
    · have hget_fd : vs'.frame_dec[L]?.getD 0#32 = larg.val := by
        show (vs.frame_dec.set (h.cur_level + 1#64).toNat larg.val)[L]?.getD 0#32 = larg.val
        rw [hnl1, htop, List.getElem?_set_self (by omega)]; rfl
      rw [hget_fd, hcv']
      have hne_flip : larg.val.toNat ≠ larg.val.toNat ^^^ 1 := by
        intro he
        have h2 := litSign_litNeg larg.val.toNat
        unfold litSign litNeg at h2
        rw [← he] at h2
        cases decide (larg.val.toNat % 2 = 0) <;> simp at h2
      have hval_l : vs'.values[larg.val.toNat]?.getD 0#8 = 1#8 := by
        show ((vs.values.set larg.val.toNat 1#8).set (larg.val.toNat ^^^ 1) 0xFF#8)[
            larg.val.toNat]?.getD 0#8 = 1#8
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
      have hlvl_l : (vs'.level[larg.val.toNat / 2]?.getD 0#32).toNat = L := by
        show ((vs.level.set (larg.val.toNat / 2)
            (BitVec.ofNat 32 h1.cur_level.toNat))[larg.val.toNat / 2]?.getD 0#32).toNat = L
        rw [List.getElem?_set_self (by omega)]
        simp only [Option.getD_some, BitVec.toNat_ofNat]
        show (h.cur_level + 1#64).toNat % 2 ^ 32 = L
        omega
      have hrsn_l : vs'.reason[larg.val.toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
        show ((vs.reason.set (larg.val.toNat / 2)
            (if BitVec.ofNat 32 h1.cur_level.toNat = 0#32 then 0xFFFFFFFF#32
              else 0xFFFFFFFF#32))[larg.val.toNat / 2]?.getD 0xFFFFFFFF#32) = 0xFFFFFFFF#32
        simp only [ite_self]
        rw [List.getElem?_set_self (by omega)]; rfl
      exact ⟨hlit, hval_l, hlvl_l, hrsn_l⟩
    · have hL_le : L ≤ h.cur_level.toNat := by omega
      have hget_fd : vs'.frame_dec[L]?.getD 0#32 = vs.frame_dec[L]?.getD 0#32 := by
        show (vs.frame_dec.set (h.cur_level + 1#64).toNat larg.val)[L]?.getD 0#32 = _
        rw [hnl1, List.getElem?_set_ne (by omega)]
      obtain ⟨hdl_lt, hval, hlvl, hrsn0⟩ := r.fdec L h1L hL_le
      let dl := vs.frame_dec[L]?.getD 0#32
      have hne_l : dl.toNat ≠ larg.val.toNat := by
        intro heq; rw [heq] at hval; rw [hval0] at hval; cases hval
      have hne_f : dl.toNat ≠ larg.val.toNat ^^^ 1 := by
        intro heq
        have hflp := (r.core.vals_neg_iff larg.val.toNat hlit).mpr (by rwa [← heq])
        rw [hval0] at hflp; cases hflp
      have hne_v : dl.toNat / 2 ≠ larg.val.toNat / 2 := by
        intro hv
        have h1 := litVar_litNeg larg.val.toNat
        have h2 := litSign_litNeg larg.val.toNat
        unfold litVar litNeg at h1
        unfold litSign litNeg at h2
        have h3 : (larg.val.toNat ^^^ 1) % 2 ≠ larg.val.toNat % 2 := by
          intro he; rw [he] at h2; cases decide (larg.val.toNat % 2 = 0) <;> simp at h2
        omega
      rw [hget_fd, hcv']
      refine ⟨hdl_lt, ?_, ?_, ?_⟩
      · show ((vs.values.set larg.val.toNat 1#8).set (larg.val.toNat ^^^ 1) 0xFF#8)[
            dl.toNat]?.getD 0#8 = 1#8
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hval
      · show ((vs.level.set (larg.val.toNat / 2)
            (BitVec.ofNat 32 h1.cur_level.toNat))[dl.toNat / 2]?.getD 0#32).toNat = L
        rw [List.getElem?_set_ne (by omega)]; exact hlvl
      · show ((vs.reason.set (larg.val.toNat / 2)
            (if BitVec.ofNat 32 h1.cur_level.toNat = 0#32 then 0xFFFFFFFF#32
              else 0xFFFFFFFF#32))[dl.toNat / 2]?.getD 0xFFFFFFFF#32) = 0xFFFFFFFF#32
        rw [List.getElem?_set_ne (by omega)]; exact hrsn0
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
    ⟨hcfg', r.m6, vivM6Rel_refl e, hbd', viv_capBounds_of_cfgEq hcfg' r.cap, hlen', hw', hfd',
      by rw [hal]; exact r.nodup, by rw [hmv]; exact r.lm, by rw [hmv]; exact r.mrk,
      hdm'.trans r.dm, hcv', hprob, by rw [hfl]; exact Nat.le_refl _, hal, (by cases h; rfl),
      (by cases h; rfl), (by cases h; rfl), (by cases h; rfl),
      fun hdw0 => viv_denseWatchLargeOk_of_arenaKeep hdw0 hdm' hcv' hal
        (fun ho => by cases h; exact ho) rfl rfl (by rw [hal]; rfl)
        (fun _ _ => ⟨rfl, rfl, rfl⟩),
      by rw [hal]; rfl, rfl,
      fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl, rfl⟩
  exact hk m' (r.trans r1) hnl1 (by framecalc using hm')

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
