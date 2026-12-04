/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.FramedDeps
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_binary_clauses_backbone`
(`Proofs.Backbone.kissat_binary_clauses_backbone`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone

/-! ## 1. Pure Arithmetic, Header & Array-Footprint Helpers -/

private theorem bb_top_mrk_sub_enterDense (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbTopArrs vs =
      (ArrSet h enterDenseArrs vs ⋆ ArrSet h [.mark, .work_stk1, .work_stk2] vs) :=
  arrSet_carve_bbTop_enterDense h vs

private theorem bb_top_merge_enterDense {h : FullHdr} {vs_ed vs_keep : ArrVals} :
    let vs' : ArrVals :=
      { vs_ed with
        mark := vs_keep.mark
        work_stk1 := vs_keep.work_stk1
        work_stk2 := vs_keep.work_stk2 }
    ArrSet h bbTopArrs vs' =
      (ArrSet h enterDenseArrs vs_ed ⋆ ArrSet h [.mark, .work_stk1, .work_stk2] vs_keep) := by
  intro vs'
  rw [arrSet_carve_bbTop_enterDense h vs']
  have h1 : ArrSet h enterDenseArrs vs' = ArrSet h enterDenseArrs vs_ed := by
    apply ArrSet.congr_vals
    intro a ha
    have hnot : a ≠ .mark ∧ a ≠ .work_stk1 ∧ a ≠ .work_stk2 := by
      revert a ha; decide
    dsimp only [vs']
    cases a <;> first
      | rfl
      | exact absurd rfl hnot.1
      | exact absurd rfl hnot.2.1
      | exact absurd rfl hnot.2.2
  have h2 : ArrSet h [.mark, .work_stk1, .work_stk2] vs' =
      ArrSet h [.mark, .work_stk1, .work_stk2] vs_keep := by
    apply ArrSet.congr_vals
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> rfl
  rw [h1, h2]

private theorem bb_top_arrLensOk_merge {h : FullHdr} {vs_ed vs_keep : ArrVals}
    (hed : ArrLensOk h enterDenseArrs vs_ed)
    (hk : ArrLensOk h bbTopArrs vs_keep) :
    let vs' : ArrVals :=
      { vs_ed with
        mark := vs_keep.mark
        work_stk1 := vs_keep.work_stk1
        work_stk2 := vs_keep.work_stk2 }
    ArrLensOk h bbTopArrs vs' := by
  intro vs' a ha
  by_cases hm : a ∈ enterDenseArrs
  · have hnot : a ≠ .mark ∧ a ≠ .work_stk1 ∧ a ≠ .work_stk2 := by
      revert a hm; decide
    have hget : vs' a = vs_ed a := by
      dsimp only [vs']
      cases a <;> first
        | rfl
        | exact absurd rfl hnot.1
        | exact absurd rfl hnot.2.1
        | exact absurd rfl hnot.2.2
    rw [hget]; exact hed a hm
  · have htail : a = .mark ∨ a = .work_stk1 ∨ a = .work_stk2 := by
      revert a ha hm; decide
    rcases htail with rfl | rfl | rfl <;> exact hk _ ha

private theorem bb_top_coreWitness_merge {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs_ed vs_keep : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs_ed) :
    let vs' : ArrVals :=
      { vs_ed with
        mark := vs_keep.mark
        work_stk1 := vs_keep.work_stk1
        work_stk2 := vs_keep.work_stk2 }
    CoreWitnessInv F0 F_cur h vs' :=
  { hw with }

private theorem bb_top_hdr_pres {F0 : CNF Nat} {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs : ArrVals}
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (htl : h'.tmp_len = h.tmp_len) (hmc : h'.min_clr_len = h.min_clr_len)
    (hel : h'.extend_len = h.extend_len) (hdc : h'.d.cur = h.d.cur) (hdv : h'.d.val = h.d.val)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h bbTopArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) :
    BbHdrFrame h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' bbTopArrs vs ∧
      CoreWitnessInv F0 F_cur h' vs := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hfr : BbHdrFrame h h' := ⟨hcfg, hcv, htl, hmc, hel, hdc, hdv⟩
  have hb' : DenseHdrBounds h' :=
    { max_vars_lt := by simpa only [hmv] using hb.max_vars_lt
      arena_cap_lt := by simpa only [hac] using hb.arena_cap_lt
      wcap_lt := by simpa only [hwc] using hb.wcap_lt
      cur_vars_le := by simpa only [hcv, hmv] using hb.cur_vars_le
      arena_len_le := by simpa only [hal, hac] using hb.arena_len_le
      wlen_le := by simpa only [hwl, hwc] using hb.wlen_le
      trail_end_le := by simpa only [hte, hcv] using hb.trail_end_le
      propagated_le := by simpa only [hpr, hte] using hb.propagated_le }
  have hlen' : ArrLensOk h' bbTopArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hcfg]; exact hlen a ha
  have hw' : CoreWitnessInv F0 F_cur h' vs :=
    { ext_sound := by simpa only [hcv] using hw.ext_sound
      inconsistent_sound := by simpa only [hinc] using hw.inconsistent_sound
      arena := by simpa only [hcv, hal] using hw.arena
      watches := by simpa only [hcv, hal, hwl, hdm] using hw.watches
      srch_ok := by simpa only [hal] using hw.srch_ok
      cur_level_le := by simpa only [hcl, hte] using hw.cur_level_le
      trail_lits_lt := fun i hi => by
        rw [hcv]; exact hw.trail_lits_lt i (by simpa only [hte] using hi)
      trail_vars_nodup := fun i j hi hj =>
        hw.trail_vars_nodup i j (by simpa only [hte] using hi) (by simpa only [hte] using hj)
      vals_domain := fun l hl => hw.vals_domain l (by simpa only [hcv] using hl)
      vals_true_iff := fun l hl => by
        simpa only [hte] using hw.vals_true_iff l (by simpa only [hcv] using hl)
      vals_false_iff := fun l hl => by
        simpa only [hte] using hw.vals_false_iff l (by simpa only [hcv] using hl)
      lvl_le := fun i hi => by
        rw [hcl]; exact hw.lvl_le i (by simpa only [hte] using hi)
      dec_earliest := fun i j hi hj =>
        hw.dec_earliest i j (by simpa only [hte] using hi) (by simpa only [hte] using hj)
      levels_inhabited := fun L h1 h2 => by
        simpa only [hte] using hw.levels_inhabited L h1 (by simpa only [hcl] using h2)
      level0_sound := fun i hi => hw.level0_sound i (by simpa only [hte] using hi)
      trail_pos_inv := fun i hi => hw.trail_pos_inv i (by simpa only [hte] using hi)
      level0_rsn_none := fun i hi => hw.level0_rsn_none i (by simpa only [hte] using hi)
      frame_trail_lt := fun L hL => by
        rw [hte]; exact hw.frame_trail_lt L (by simpa only [hcl] using hL)
      frame_trail_mono := fun L1 L2 h12 hL2 =>
        hw.frame_trail_mono L1 L2 h12 (by simpa only [hcl] using hL2)
      frame_trail_before_lt := fun L h1 hL =>
        hw.frame_trail_before_lt L h1 (by simpa only [hcl] using hL)
      reason_inv := fun idx hidx => by
        have := hw.reason_inv idx (by simpa only [hte] using hidx)
        simpa only [hcv, hal] using this
      reason_lit_mem := fun idx hidx => by
        simpa only [hal] using hw.reason_lit_mem idx (by simpa only [hte] using hidx) }
  exact ⟨hfr, hb', hlen', hw'⟩

private theorem bb_top_to_schedOk {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h bbTopArrs vs) :
    BbSchedOk h vs.flags vs.values vs.work_stk1 := by
  have hmx := hb.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hvals : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  exact
    { cur_vars_lt := by omega
      fl_len := by omega
      fl_lt := by omega
      vals_len := by omega
      vals_lt := by omega
      ws1_len := by omega
      ws1_lt := by omega }

private theorem bb_top_to_keepOk {h : FullHdr} {vs : ArrVals} {cand_n : BitVec 64}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h bbTopArrs vs)
    (hcn_le : cand_n.toNat ≤ 2 * h.cur_vars.toNat)
    (hcn_lt : ∀ i < cand_n.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) :
    BbKeepOk cand_n.toNat vs.flags vs.work_stk1 := by
  have hmx := hb.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  exact
    { cand_le := by omega
      ws1_lt := by omega
      fl_lt := by omega
      cands_lt := fun i hi => by have := hcn_lt i hi; omega }

private theorem bb_top_to_roundPre {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cand_n : BitVec 64}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h bbTopArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hcl0 : h.cur_level = 0#64)
    (hdm0 : h.dense_mode = 0#64)
    (hmrk : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8)
    (hcn_le : cand_n.toNat ≤ 2 * h.cur_vars.toNat)
    (hcn_lt : ∀ i < cand_n.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) :
    BbRoundPre F_cur h vs cand_n.toNat :=
  { hdr_ok :=
      { max_vars_lt := hb.max_vars_lt
        wcap_lt := hb.wcap_lt
        cur_vars_le := hb.cur_vars_le
        trail_end_le := hb.trail_end_le
        wlen_le := hb.wlen_le
        arrs_ok := arrLensOk_mono (by decide) hlen }
    cur_level_zero := hcl0
    trail_ok := CoreWitnessInv.to_bbRoundTrailOk hw hcl0
    watches_ok := CoreWitnessInv.to_bbWatchesOk hw hdm0 hb.wlen_le (hlen .watch_stk (by decide))
    mrk_zero := hmrk
    cand_le := hcn_le
    cands_lt := hcn_lt }

private theorem bb_top_roundPost_to_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h_in h_out : FullHdr} {vs_in vs_out : ArrVals} {keep : BitVec 64}
    (hw_in : CoreWitnessInv F0 F_cur h_in vs_in) (hcl0 : h_in.cur_level = 0#64)
    (hlen_in : ArrLensOk h_in bbTopArrs vs_in)
    (hpost : BbRoundPost F_cur h_in h_out vs_in vs_out keep.toNat) :
    let vs_m : ArrVals :=
      { vs_out with
        arena := vs_in.arena
        trail_pos := vs_in.trail_pos
        frame_trail := vs_in.frame_trail
        phases := vs_in.phases
        phases_target := vs_in.phases_target
        phases_best := vs_in.phases_best
        heap := vs_in.heap
        pos := vs_in.pos
        q_stamp := vs_in.q_stamp
        score := vs_in.score
        wsort := vs_in.wsort
        last_learned := vs_in.last_learned
        delayed := vs_in.delayed
        scratch_buf := vs_in.scratch_buf }
    BbHdrFrame h_in h_out ∧ ArrLensOk h_out bbTopArrs vs_m ∧
      CoreWitnessInv F0 F_cur h_out vs_m ∧
      ArrSet h_out bbTopArrs vs_m =
        (ArrSet h_out bbRoundArrs vs_out ⋆
          ArrSet h_in (bbTopArrs.filter (· ∉ bbRoundArrs)) vs_in) := by
  intro vs_m
  rcases hpost.hdr_rel with ⟨asz', c0', c1', rsz', rfl⟩
  let h_out := (((h_in.set_ant_sz asz').set_confl_lit0 c0').set_confl_lit1 c1').set_res_sz rsz'
  have hfr : BbHdrFrame h_in h_out := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm_top : ArrSet h_out bbTopArrs vs_m =
      (ArrSet h_out bbRoundArrs vs_out ⋆
        ArrSet h_in (bbTopArrs.filter (· ∉ bbRoundArrs)) vs_in) := by
    rw [arrSet_carve_bbTop_round h_out vs_m]
    have h1 : ArrSet h_out bbRoundArrs vs_m = ArrSet h_out bbRoundArrs vs_out := by
      apply ArrSet.congr_vals
      intro a ha
      have hnot : a ≠ .arena ∧ a ≠ .trail_pos ∧ a ≠ .frame_trail ∧ a ≠ .phases ∧
          a ≠ .phases_target ∧ a ≠ .phases_best ∧ a ≠ .heap ∧ a ≠ .pos ∧ a ≠ .q_stamp ∧
          a ≠ .score ∧ a ≠ .wsort ∧ a ≠ .last_learned ∧ a ≠ .delayed ∧ a ≠ .scratch_buf := by
        revert a ha; decide
      dsimp only [vs_m]
      cases a <;> first
        | rfl
        | exact absurd rfl hnot.1 | exact absurd rfl hnot.2.1 | exact absurd rfl hnot.2.2.1
        | exact absurd rfl hnot.2.2.2.1 | exact absurd rfl hnot.2.2.2.2.1
        | exact absurd rfl hnot.2.2.2.2.2.1 | exact absurd rfl hnot.2.2.2.2.2.2.1
        | exact absurd rfl hnot.2.2.2.2.2.2.2.1 | exact absurd rfl hnot.2.2.2.2.2.2.2.2.1
        | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.1 | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.2.1
        | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.2.2.1
        | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.2.2.2.1
        | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h2 : ArrSet h_out (bbTopArrs.filter (· ∉ bbRoundArrs)) vs_m =
        ArrSet h_in (bbTopArrs.filter (· ∉ bbRoundArrs)) vs_in := by
      rw [ArrSet.congr_hdr hfr.cfg]
      apply ArrSet.congr_vals
      intro a ha
      have hin : a = .arena ∨ a = .trail_pos ∨ a = .frame_trail ∨ a = .phases ∨
          a = .phases_target ∨ a = .phases_best ∨ a = .heap ∨ a = .pos ∨ a = .q_stamp ∨
          a = .score ∨ a = .wsort ∨ a = .last_learned ∨ a = .delayed ∨ a = .scratch_buf := by
        revert a ha; decide
      dsimp only [vs_m]
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> rfl
    rw [h1, h2]
  refine ⟨hfr, fun a ha => ?_, ?_, hm_top⟩
  · by_cases hr : a ∈ bbRoundArrs
    · have hget : vs_m a = vs_out a := by
        have hnot : a ≠ .arena ∧ a ≠ .trail_pos ∧ a ≠ .frame_trail ∧ a ≠ .phases ∧
            a ≠ .phases_target ∧ a ≠ .phases_best ∧ a ≠ .heap ∧ a ≠ .pos ∧ a ≠ .q_stamp ∧
            a ≠ .score ∧ a ≠ .wsort ∧ a ≠ .last_learned ∧ a ≠ .delayed ∧ a ≠ .scratch_buf := by
          revert a hr; decide
        dsimp only [vs_m]
        cases a <;> first
          | rfl
          | exact absurd rfl hnot.1 | exact absurd rfl hnot.2.1 | exact absurd rfl hnot.2.2.1
          | exact absurd rfl hnot.2.2.2.1 | exact absurd rfl hnot.2.2.2.2.1
          | exact absurd rfl hnot.2.2.2.2.2.1 | exact absurd rfl hnot.2.2.2.2.2.2.1
          | exact absurd rfl hnot.2.2.2.2.2.2.2.1 | exact absurd rfl hnot.2.2.2.2.2.2.2.2.1
          | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.1 | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.2.1
          | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.2.2.1
          | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.2.2.2.1
          | exact absurd rfl hnot.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hget]; exact hpost.hdr_ok.arrs_ok a hr
    · have hget : vs_m a = vs_in a := by
        have hin : a = .arena ∨ a = .trail_pos ∨ a = .frame_trail ∨ a = .phases ∨
            a = .phases_target ∨ a = .phases_best ∨ a = .heap ∨ a = .pos ∨ a = .q_stamp ∨
            a = .score ∨ a = .wsort ∨ a = .last_learned ∨ a = .delayed ∨ a = .scratch_buf := by
          revert a ha hr; decide
        dsimp only [vs_m]
        rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl <;> rfl
      rw [hget, expectedArrLen_congr_hdr hfr.cfg]; exact hlen_in a ha
  · exact CoreWitnessInv.of_bbRound hw_in hcl0 rfl rfl hcl0 rfl rfl rfl rfl rfl
      hpost.watch_vec_eq hpost.watch_stk_eq rfl rfl hpost.trail_inv

private structure BbLoopState (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6_geom : M6Geom hp ext
  ext_rel : ExtRel ext0 ext
  hdr_fr : HFr h0 h
  bounds : DenseHdrBounds h
  m6_caps : DenseM6CapBounds h
  arrs_ok : ArrLensOk h bbTopArrs vs
  witness : CoreWitnessInv F0 F_cur h vs
  watch_ok : DenseWatchLargeOk h vs
  mrk_zero : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  last_learned_wf : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  cur_level_zero : h.cur_level = 0#64
  dense_zero : h.dense_mode = 0#64
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat

private theorem bb_set_probing_self (h : FullHdr) : h.set_probing h.probing = h := by
  cases h; rfl

private theorem bb_top_ret {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {r : BitVec 64} {F : BackboneExtraFrame} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [i64]}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → h1.cur_level = h2.cur_level → F hp h1 = F hp h2)
    (hOps : BbHdrFrameOps HFr) (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    (hr : r = 1#64 ∨ r = 20#64) (hu : r = 20#64 → F0.Unsat)
    (hm : (Eq ((h.set_probing h0.probing).At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m')
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64), BbTopPostWith HFr ExtRel hp h0 h' F0 ext0 ext' vs0 vs' r →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆
        F hp h' ⋆ R) m' → Q (r, ()) m') :
    Q (r, ()) m' := by
  let h' := h.set_probing h0.probing
  have hpres := bb_top_hdr_pres (h := h) (h' := h')
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    st.bounds st.arrs_ok st.witness
  have hfr_step : BbHdrFrame h h' := hpres.1
  have htop' : BbTopOk hp h' F0 ext vs :=
    { m6_geom := st.m6_geom
      bounds := hpres.2.1
      m6_caps := denseM6CapBounds_of_cfg (h := h) (h' := h') rfl st.m6_caps
      arrs_ok := hpres.2.2.1
      witness := ⟨F_cur, hpres.2.2.2⟩
      watch_ok := denseWatchLargeOk_congr st.watch_ok rfl rfl rfl rfl rfl rfl rfl
      mrk_zero := st.mrk_zero
      arena_nodup := st.arena_nodup
      last_learned_wf := st.last_learned_wf
      dense_zero := st.dense_zero }
  refine hQ r h' ext vs m' ⟨htop', hOps.trans st.hdr_fr (hOps.of_bb hfr_step), st.ext_rel,
    st.cur_level_zero, rfl, st.fuel_le, hr, hu⟩ ?_
  rwa [← ArrSet.congr_hdr (h := h) (h' := h') rfl, ← hF hfr_step rfl]

private theorem bb_top_hdrUpdate {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h h' : FullHdr} {ext0 ext : List (BitVec 64)}
    {vs : ArrVals} (hOps : BbHdrFrameOps HFr)
    (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (htl : h'.tmp_len = h.tmp_len) (hmc : h'.min_clr_len = h.min_clr_len)
    (hel : h'.extend_len = h.extend_len) (hdc : h'.d.cur = h.d.cur) (hdv : h'.d.val = h.d.val)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent) (hfu : h'.fuel = h.fuel)
    (hoom : h'.oom = h.oom) :
    BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h' ext vs := by
  have hp' := bb_top_hdr_pres hcfg hcv htl hmc hel hdc hdv hcl hte hpr hal hwl hdm hinc
    st.bounds st.arrs_ok st.witness
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  exact
    { m6_geom := st.m6_geom
      ext_rel := st.ext_rel
      hdr_fr := hOps.trans st.hdr_fr (hOps.of_bb hp'.1)
      bounds := hp'.2.1
      m6_caps := denseM6CapBounds_of_cfg hcfg st.m6_caps
      arrs_ok := hp'.2.2.1
      witness := hp'.2.2.2
      watch_ok := denseWatchLargeOk_congr st.watch_ok hdm hcv hal hoom rfl rfl rfl
      mrk_zero := fun v hv => st.mrk_zero v (by simpa only [hmv] using hv)
      arena_nodup := by simpa only [hal] using st.arena_nodup
      last_learned_wf := by simpa only [hal] using st.last_learned_wf
      cur_level_zero := by rw [hcl, st.cur_level_zero]
      dense_zero := by rw [hdm, st.dense_zero]
      fuel_le := by rw [hfu]; exact st.fuel_le }

private theorem bb_top_comp_bound (wm4 : BitVec 64) :
    let comp := ((wm4 >>> 2#64) &&& 0xFFFF#64) + 1#64
    comp.toNat ≤ 65536 ∧
    (¬ 10#64 ≤ comp → (100#64 * comp).toNat ≤ 1000) := by
  intro comp; grind

@[reducible] private def bbTopMergeEd (vs_ed vs_keep : ArrVals) : ArrVals :=
  { vs_ed with
    mark := vs_keep.mark
    work_stk1 := vs_keep.work_stk1
    work_stk2 := vs_keep.work_stk2 }

private theorem bb_top_spec_prop {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)}
    {vs : ArrVals} {F : BackboneExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    {Q' : Post [i64]} {X : XPost}
    (hOps : BbHdrFrameOps HFr) (hExt : BbExtRelOps ExtRel)
    (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆
      F hp h ⋆ R) m)
    (hK : ∀ (pr : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs_ed : ArrVals)
      (m' : Mem 64),
      BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h' ext' (bbTopMergeEd vs_ed vs) →
      h'.probing = h.probing →
      (pr = 0#64 ∨ pr = 1#64 ∨ pr = 2#64) → (pr = 1#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' bbTopArrs (bbTopMergeEd vs_ed vs) ⋆ F hp h' ⋆ R) m' →
      Q' (pr, ()) m') :
    bbTopSearchPropSpecWith F ExtRel (hp, ()) m Q' X := by
  dsimp only [bbTopSearchPropSpecWith]
  refine ⟨h, F0, F_cur, ext, vs, R,
    st.m6_geom, st.bounds, st.m6_caps, st.arrs_ok,
    st.witness, st.watch_ok, st.arena_nodup, st.last_learned_wf, st.cur_level_zero, st.dense_zero,
    hm, ?_⟩
  intro pr h' ext' vs_ed m' hm6g' hext' hfr' hb' hlen' hw' hwat' hnd' hll' hcl' hdm' hpr' hfu'
    hdom' huns' hm'
  let vs' : ArrVals :=
    { vs_ed with
      mark := vs.mark
      work_stk1 := vs.work_stk1
      work_stk2 := vs.work_stk2 }
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hst' : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h' ext' vs' :=
    { m6_geom := hm6g'
      ext_rel := hExt.trans st.ext_rel hext'
      hdr_fr := hOps.trans st.hdr_fr (hOps.of_bb hfr')
      bounds := hb'
      m6_caps := denseM6CapBounds_of_cfg hfr'.cfg st.m6_caps
      arrs_ok := bb_top_arrLensOk_merge hlen' (arrLensOk_congr_hdr hfr'.cfg st.arrs_ok)
      witness := bb_top_coreWitness_merge hw'
      watch_ok := denseWatchLargeOk_congr hwat' rfl rfl rfl rfl rfl rfl rfl
      mrk_zero := fun v hv => st.mrk_zero v (by simpa only [hmv'] using hv)
      arena_nodup := hnd'
      last_learned_wf := hll'
      cur_level_zero := hcl'
      dense_zero := hdm'
      fuel_le := Nat.le_trans hfu' st.fuel_le }
  exact hK pr h' ext' vs_ed m' hst' hpr' hdom' huns' hm'

private structure BbRndSt where
  cn : BitVec 64
  res : BitVec 64
  rnd : BitVec 64
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals

private theorem bb_top_update_flags {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs : ArrVals}
    (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    {fl' : List (BitVec 32)}
    (hfl : fl'.length = vs.flags.length) :
    BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext { vs with flags := fl' } :=
  { st with
    arrs_ok := fun a ha => by
      by_cases he : a = .flags
      · subst he; exact hfl.trans (st.arrs_ok .flags ha)
      · rw [show ({ vs with flags := fl' } : ArrVals) a = vs a by
          cases a <;> first | rfl | exact absurd rfl he]
        exact st.arrs_ok a ha
    witness := { st.witness with } }

private theorem bb_top_spec_assign {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)}
    {vs : ArrVals} {F : BackboneExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    {Q' : Post [.bool]} {X : XPost} {lit : BitVec 32} (hOps : BbHdrFrameOps HFr)
    (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆
      F hp h ⋆ R) m)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs_ed : ArrVals) (m' : Mem 64),
      BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h' ext (bbTopMergeEd vs_ed vs) →
      h'.probing = h.probing →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h' bbTopArrs (bbTopMergeEd vs_ed vs) ⋆ F hp h' ⋆ R) m' →
      Q' (ok, ()) m') :
    bbTopAssignUnitSpecWith F (hp, lit, ()) m Q' X := by
  dsimp only [bbTopAssignUnitSpecWith]
  refine ⟨h, F0, F_cur, vs, array64 (hp - 2304#64) ext ⋆ R,
    st.bounds, st.arrs_ok, st.witness, st.watch_ok, st.arena_nodup,
    st.last_learned_wf, st.cur_level_zero, st.dense_zero, hlit, hent, by framecalc, ?_⟩
  intro ok h' vs_ed m' hfr' hb' hlen' hw' hwat' hcl' hdm' hpr' hfu' hal' har' hll' huns' hm'
  let vs' := bbTopMergeEd vs_ed vs
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hst' : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h' ext vs' :=
    { m6_geom := st.m6_geom
      ext_rel := st.ext_rel
      hdr_fr := hOps.trans st.hdr_fr (hOps.of_bb hfr')
      bounds := hb'
      m6_caps := denseM6CapBounds_of_cfg hfr'.cfg st.m6_caps
      arrs_ok := bb_top_arrLensOk_merge hlen' (arrLensOk_congr_hdr hfr'.cfg st.arrs_ok)
      witness := bb_top_coreWitness_merge hw'
      watch_ok := denseWatchLargeOk_congr hwat' rfl rfl rfl rfl rfl rfl rfl
      mrk_zero := fun v hv => st.mrk_zero v (by simpa only [hmv'] using hv)
      arena_nodup := by rw [hal', har']; exact st.arena_nodup
      last_learned_wf := by rw [hal', har', hll']; exact st.last_learned_wf
      cur_level_zero := hcl'
      dense_zero := hdm'
      fuel_le := by rw [hfu']; exact st.fuel_le }
  exact hK ok h' vs_ed m' hst' hpr' huns' (by framecalc)

private structure BbAssignSt where
  res : BitVec 64
  ui : BitVec 64
  h : FullHdr
  vs : ArrVals

private theorem bb_top_idx4 (i : BitVec 64) (hi : 4 * i.toNat < 2 ^ 64) :
    (i * 4#64).toNat / 4 = i.toNat := by grind

private theorem bb_top_spec_backtrack {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    {F : BackboneExtraFrame} {R : Mem 64 → Prop} {m0 : Mem 64} {Q' : Post []} {X : XPost}
    (hOps : BbHdrFrameOps HFr) (hExt : BbExtRelOps ExtRel)
    (hok0 : BbTopOk hp h0 F0 ext0 vs0) (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hne0 : h0.cur_level ≠ 0#64)
    (hm0 : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h0 bbTopArrs vs0 ⋆
      F hp h0 ⋆ R) m0)
    (hK : ∀ (h1 : FullHdr) (vs1 : ArrVals) (m1 : Mem 64),
      BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h1 ext0 (bbTopMergeEd vs1 vs0) →
      h1.probing = h0.probing →
      (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
        ArrSet h1 bbTopArrs (bbTopMergeEd vs1 vs0) ⋆ F hp h1 ⋆ R) m1 →
      Q' () m1) :
    bbTopBacktrackSpecWith F (hp, 0#64, ()) m0 Q' X := by
  dsimp only [bbTopBacktrackSpecWith]
  refine ⟨h0, F0, F_cur, vs0, array64 (hp - 2304#64) ext0 ⋆ R,
    hok0.bounds, hok0.arrs_ok, hw0, hok0.watch_ok, rfl, hne0, hok0.dense_zero,
    hok0.arena_nodup, hok0.last_learned_wf, by framecalc, ?_⟩
  intro h1 vs1 m1 hfr1 hb1 hlen1 hw1 hwat1 hcl1 hdm1 hpr1 _ hfu1 hal1 har1 hll1 hm1
  let vs1m : ArrVals := bbTopMergeEd vs1 vs0
  have hmv1 : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hst1 : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h1 ext0 vs1m :=
    { m6_geom := hok0.m6_geom
      ext_rel := hExt.refl ext0
      hdr_fr := hOps.of_bb hfr1
      bounds := hb1
      m6_caps := denseM6CapBounds_of_cfg hfr1.cfg hok0.m6_caps
      arrs_ok := bb_top_arrLensOk_merge hlen1 (arrLensOk_congr_hdr hfr1.cfg hok0.arrs_ok)
      witness := bb_top_coreWitness_merge hw1
      watch_ok := denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl
      mrk_zero := fun v hv => hok0.mrk_zero v (by simpa only [hmv1] using hv)
      arena_nodup := by rw [hal1, har1]; exact hok0.arena_nodup
      last_learned_wf := by rw [hal1, har1, hll1]; exact hok0.last_learned_wf
      cur_level_zero := hcl1
      dense_zero := by rw [hdm1, hok0.dense_zero]
      fuel_le := by rw [hfu1]; exact Nat.le_refl _ }
  exact hK h1 vs1 m1 hst1 hpr1 (by framecalc)

private theorem bb_top_spec_prio {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)}
    {vs : ArrVals} {F : BackboneExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    {Q' : Post [.bool]} {X : XPost}
    (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆
      F hp h ⋆ R) m)
    (hK : ∀ (ok : Bool) (wstk3 scr3 : List (BitVec 32)) (m' : Mem 64),
      BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext
        { vs with watch_stk := wstk3, scratch_buf := scr3 } →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h bbTopArrs { vs with watch_stk := wstk3, scratch_buf := scr3 } ⋆
        F hp h ⋆ R) m' → Q' (ok, ()) m') :
    bbTopPrioritizeBinSpecWith F (hp, ()) m Q' X := by
  dsimp only [bbTopPrioritizeBinSpecWith]
  refine ⟨h, F0, F_cur, vs, array64 (hp - 2304#64) ext ⋆ R,
    st.bounds, st.arrs_ok, st.witness, st.watch_ok, st.arena_nodup,
    st.last_learned_wf, st.mrk_zero, st.cur_level_zero, st.dense_zero, by framecalc, ?_⟩
  intro ok wstk3 scr3 m3 hlen3 hw3 hwat3 hm3
  let vs3 : ArrVals := { vs with watch_stk := wstk3, scratch_buf := scr3 }
  have hst3 : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs3 :=
    { st with
      arrs_ok := fun a ha => by
        by_cases he : a = .watch_stk
        · subst he; exact hlen3 .watch_stk (by decide)
        · by_cases hs : a = .scratch_buf
          · subst hs; exact hlen3 .scratch_buf (by decide)
          · have hget : vs3 a = vs a := by
              cases a <;> first | rfl | exact absurd rfl he | exact absurd rfl hs
            rw [hget]; exact st.arrs_ok a ha
      witness := { hw3 with }
      watch_ok := hwat3 }
  exact hK ok wstk3 scr3 m3 hst3 (by framecalc)

private theorem bb_top_call_prio_wp {Γ : Env} {F : BackboneExtraFrame} {useCap : Bool}
    {HFr : FullHdr → FullHdr → Prop} {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {ext0 ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {k : Tup Val [.bool] → Expr Val Cont rs} {Q' : Post rs} {X : XPost}
    (hPrio : if useCap then Γ.Has "kissat_prioritize_binaries" (bbTopPrioritizeBinCapSpecWith F)
      else Γ.Has "kissat_prioritize_binaries" (bbTopPrioritizeBinSpecWith F))
    (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆
      F hp h ⋆ R) m)
    (hK : ∀ (ok : Bool) (wstk3 scr3 : List (BitVec 32)) (m' : Mem 64),
      BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext
        { vs with watch_stk := wstk3, scratch_buf := scr3 } →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h bbTopArrs { vs with watch_stk := wstk3, scratch_buf := scr3 } ⋆
        F hp h ⋆ R) m' → wp Γ Q' X (k (ok, ())) m') :
    wp Γ Q' X (.call (as := [i64]) (bs := [.bool]) "kissat_prioritize_binaries"
      (Arg.var hp, ()) k) m := by
  cases useCap
  · simp only [Bool.false_eq_true, ↓reduceIte] at hPrio
    c0_hcall hPrio
    exact bb_top_spec_prio st hm hK
  · simp only [↓reduceIte] at hPrio ⊢
    c0_hcall hPrio
    refine ⟨h, F0, F_cur, vs, array64 (hp - 2304#64) ext ⋆ R,
      st.bounds, st.m6_caps, st.arrs_ok, st.witness, st.watch_ok, st.arena_nodup,
      st.last_learned_wf, st.mrk_zero, st.cur_level_zero, st.dense_zero, by framecalc, ?_⟩
    intro ok wstk3 scr3 m3 _vs3 hlen3 hw3 hwat3 hm3
    let vs3 : ArrVals := { vs with watch_stk := wstk3, scratch_buf := scr3 }
    have hst3 : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs3 :=
      { st with
        arrs_ok := fun a ha => by
          by_cases he : a = .watch_stk
          · subst he; exact hlen3 .watch_stk (by decide)
          · by_cases hs : a = .scratch_buf
            · subst hs; exact hlen3 .scratch_buf (by decide)
            · have hget : vs3 a = vs a := by
                cases a <;> first | rfl | exact absurd rfl he | exact absurd rfl hs
              rw [hget]; exact st.arrs_ok a ha
        witness := { hw3 with }
        watch_ok := hwat3 }
    exact hK ok wstk3 scr3 m3 hst3 (by framecalc)

private theorem bb_top_spec_sched {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat}
    {FlEq : List (BitVec 32) → List (BitVec 32) → Prop}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)}
    {vs : ArrVals} {F : BackboneExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    {Q' : Post [i64]} {X : XPost}
    (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆
      F hp h ⋆ R) m)
    (hK : ∀ (cand_n0 : BitVec 64) (fl4 ws1_4 : List (BitVec 32)) (m' : Mem 64),
      BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext
        { vs with flags := fl4, work_stk1 := ws1_4 } →
      cand_n0.toNat ≤ 2 * h.cur_vars.toNat →
      (∀ i < cand_n0.toNat, (ws1_4[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h bbTopArrs { vs with flags := fl4, work_stk1 := ws1_4 } ⋆ F hp h ⋆ R) m' →
      Q' (cand_n0, ()) m') :
    bbTopSchedSpecWith F FlEq (hp, ()) m Q' X := by
  dsimp only [bbTopSchedSpecWith]
  refine ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext ⋆ R,
    bb_top_to_schedOk st.bounds st.arrs_ok, st.arrs_ok,
    ⟨st.bounds, st.witness, st.watch_ok, st.arena_nodup, st.last_learned_wf, st.mrk_zero,
      st.cur_level_zero, st.dense_zero⟩,
    by framecalc, ?_⟩
  intro cand_n0 fl4 ws1_4 m4 hfl_len _ hws1_len hcn0_le hlt0 hm4
  let vs4 : ArrVals := { vs with flags := fl4, work_stk1 := ws1_4 }
  have hst4 : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs4 :=
    { st with
      arrs_ok := fun a ha => by
        cases a with
        | flags => exact hfl_len.trans (st.arrs_ok .flags (by decide))
        | work_stk1 => exact hws1_len.trans (st.arrs_ok .work_stk1 (by decide))
        | _ => exact st.arrs_ok _ ha
      witness := { st.witness with } }
  exact hK cand_n0 fl4 ws1_4 m4 hst4 hcn0_le hlt0 (by framecalc)

@[reducible] private def bbTopMergeRound (vs_out vs_in : ArrVals) : ArrVals :=
  { vs_out with
    arena := vs_in.arena
    trail_pos := vs_in.trail_pos
    frame_trail := vs_in.frame_trail
    phases := vs_in.phases
    phases_target := vs_in.phases_target
    phases_best := vs_in.phases_best
    heap := vs_in.heap
    pos := vs_in.pos
    q_stamp := vs_in.q_stamp
    score := vs_in.score
    wsort := vs_in.wsort
    last_learned := vs_in.last_learned
    delayed := vs_in.delayed
    scratch_buf := vs_in.scratch_buf }

private theorem bb_top_roundPost_to_state {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h_s h_n : FullHdr}
    {ext0 ext_s : List (BitVec 64)} {vs_s vs_n : ArrVals} {keep_n : BitVec 64}
    {F : BackboneExtraFrame} {R : Mem 64 → Prop} {mn : Mem 64}
    (hOps : BbHdrFrameOps HFr)
    (hst_s : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_s ext_s vs_s)
    (hpost_n : BbTopRoundPost F0 F_cur HFr h_s h_n vs_s vs_n keep_n.toNat)
    (hm_n : (Eq (h_n.At hp) ⋆ ArrSet h_n bbTopArrs vs_n ⋆ F hp h_n ⋆
      (array64 (hp - 2304#64) ext_s ⋆ R)) mn) :
    BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_n ext_s vs_n ∧
    h_n.cur_vars = h_s.cur_vars ∧
    (Eq (h_n.At hp) ⋆ array64 (hp - 2304#64) ext_s ⋆ ArrSet h_n bbTopArrs vs_n ⋆
      F hp h_n ⋆ R) mn := by
  have hst_n : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_n ext_s vs_n :=
    { m6_geom := hst_s.m6_geom
      ext_rel := hst_s.ext_rel
      hdr_fr := hOps.trans hst_s.hdr_fr hpost_n.hdr_fr
      bounds := hpost_n.bounds
      m6_caps := denseM6CapBounds_of_cfg (hOps.cfg hpost_n.hdr_fr) hst_s.m6_caps
      arrs_ok := hpost_n.arrs_ok
      witness := hpost_n.witness
      watch_ok := hpost_n.watch_ok
      mrk_zero := hpost_n.mrk_zero
      arena_nodup := hpost_n.arena_nodup
      last_learned_wf := hpost_n.last_learned_wf
      cur_level_zero := hpost_n.cur_level_zero
      dense_zero := hpost_n.dense_zero
      fuel_le := by rw [hpost_n.fuel_eq]; exact hst_s.fuel_le }
  exact ⟨hst_n, hOps.cur_vars hpost_n.hdr_fr, by framecalc using hm_n⟩

private theorem bb_top_init_state {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    (hOps : BbHdrFrameOps HFr) (hExt : BbExtRelOps ExtRel)
    (hok0 : BbTopOk hp h0 F0 ext0 vs0) (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hzero : h0.cur_level = 0#64) :
    BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h0 ext0 vs0 :=
  { m6_geom := hok0.m6_geom
    ext_rel := hExt.refl ext0
    hdr_fr := hOps.refl h0
    bounds := hok0.bounds
    m6_caps := hok0.m6_caps
    arrs_ok := hok0.arrs_ok
    witness := hw0
    watch_ok := hok0.watch_ok
    mrk_zero := hok0.mrk_zero
    arena_nodup := hok0.arena_nodup
    last_learned_wf := hok0.last_learned_wf
    cur_level_zero := hzero
    dense_zero := hok0.dense_zero
    fuel_le := Nat.le_refl _ }

private theorem bb_top_spec_keep {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat}
    {KBnd : FullHdr → ArrVals → BitVec 64 → Prop}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)}
    {vs : ArrVals} {cand_n : BitVec 64} {F : BackboneExtraFrame} {R : Mem 64 → Prop}
    {m : Mem 64} {Q' : Post []} {X : XPost}
    (st : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext vs)
    (hcn : cand_n.toNat ≤ 2 * h.cur_vars.toNat)
    (hlt : ∀ i < cand_n.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hKBnd : ∀ {h : FullHdr} {vs : ArrVals} {cn : BitVec 64},
      cn.toNat ≤ 2 * h.cur_vars.toNat →
      (∀ i < cn.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      KBnd h vs cn)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆
      F hp h ⋆ R) m)
    (hK : ∀ (fl_k : List (BitVec 32)) (mk : Mem 64),
      BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h ext { vs with flags := fl_k } →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h bbTopArrs { vs with flags := fl_k } ⋆ F hp h ⋆ R) mk → Q' () mk) :
    bbTopKeepSpecWith F KBnd (hp, cand_n, ()) m Q' X := by
  dsimp only [bbTopKeepSpecWith]
  refine ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext ⋆ R,
    bb_top_to_keepOk st.bounds st.arrs_ok hcn hlt, hKBnd hcn hlt, st.arrs_ok,
    ⟨st.bounds, st.witness, st.watch_ok, st.arena_nodup, st.last_learned_wf, st.mrk_zero,
      st.cur_level_zero, st.dense_zero⟩,
    by framecalc, ?_⟩
  intro fl_k mk hfl_k hm_k
  exact hK fl_k mk (bb_top_update_flags st hfl_k) (by framecalc)

private theorem bb_top_ui_lit_ok {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h_s h_n ast_h : FullHdr}
    {ext0 ext_s : List (BitVec 64)} {vs_s vs_n ast_vs : ArrVals} {keep_n ui : BitVec 64}
    (hOps : BbHdrFrameOps HFr)
    (hst_a : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 ast_h ext_s ast_vs)
    (hpost_n : BbTopRoundPost F0 F_cur HFr h_s h_n vs_s vs_n keep_n.toNat)
    (hcv_a : ast_h.cur_vars = h_s.cur_vars) (hws2_a : ast_vs.work_stk2 = vs_n.work_stk2)
    (hui_lt : ui.toNat < (h_n.res_sz &&& 0x7FFFFFFFFFFFFFFF#64).toNat) :
    ui.toNat < ast_vs.work_stk2.length ∧
    ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ui.toNat ∧
    ∀ (hui_len : ui.toNat < ast_vs.work_stk2.length)
      (hidx4 : ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ui.toNat),
      let lit := ast_vs.work_stk2[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
        rw [hidx4]; exact hui_len)
      lit.toNat < 2 * ast_h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) := by
  have hcv_n : h_n.cur_vars = h_s.cur_vars := hOps.cur_vars hpost_n.hdr_fr
  have huc_le := hpost_n.ucnt_le
  have hmx_a := hst_a.bounds.max_vars_lt
  unfold dimacsBound at hmx_a
  have hcv_le_a := hst_a.bounds.cur_vars_le
  have hws2_len : ast_vs.work_stk2.length = 2 * ast_h.max_vars.toNat :=
    hst_a.arrs_ok .work_stk2 (by decide)
  rw [hcv_n, ← hcv_a] at huc_le
  have hui_len : ui.toNat < ast_vs.work_stk2.length := by rw [hws2_len]; omega
  have hidx4 : ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ui.toNat := by grind
  refine ⟨hui_len, hidx4, fun hui_len' hidx4' => ?_⟩
  intro lit
  have hlit_ok := hpost_n.ucnt_ok ui.toNat hui_lt
  have hlit_eq : lit = vs_n.work_stk2[ui.toNat]?.getD 0#32 := by
    dsimp only [lit]
    simp only [hidx4', ← hws2_a, List.getElem?_eq_getElem hui_len', Option.getD_some]
  exact ⟨by rw [hlit_eq, hcv_a, ← hcv_n]; exact hlit_ok.1, by rw [hlit_eq]; exact hlit_ok.2⟩

private theorem bb_top_ui_delayed_step {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h_a : FullHdr} {ext0 ext_s : List (BitVec 64)}
    {vs_a : ArrVals} {ui : BitVec 64} (hOps : BbHdrFrameOps HFr)
    (hst_a : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_a ext_s vs_a)
    (hui_len : ui.toNat < vs_a.work_stk2.length) :
    let h_d := h_a.set_delayed_len (h_a.delayed_len + 1#64)
    BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_d ext_s vs_a ∧
    (ui + 1#64).toNat = ui.toNat + 1 := by
  intro h_d
  have hmx := hst_a.bounds.max_vars_lt
  rw [dimacsBound] at hmx
  have hlen2 : vs_a.work_stk2.length = 2 * h_a.max_vars.toNat :=
    hst_a.arrs_ok .work_stk2 (by decide)
  have hst_d := bb_top_hdrUpdate hOps hst_a rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (h' := h_d)
  have hui1 : (ui + 1#64).toNat = ui.toNat + 1 := by grind
  exact ⟨hst_d, hui1⟩

private theorem bb_top_ui_delayed_mem {hp : BitVec 64} {h_a : FullHdr}
    {ext_s : List (BitVec 64)} {vs_a : ArrVals}
    (F : BackboneExtraFrame) {R : Mem 64 → Prop} {ma : Mem 64}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → h1.cur_level = h2.cur_level → F hp h1 = F hp h2)
    (hm_a : (Eq ((h_a.set_delayed_len (h_a.delayed_len + 1#64)).At hp) ⋆
      array64 (hp - 2304#64) ext_s ⋆ ArrSet h_a bbTopArrs vs_a ⋆ F hp h_a ⋆ R) ma) :
    let h_d := h_a.set_delayed_len (h_a.delayed_len + 1#64)
    (Eq (h_d.At hp) ⋆ array64 (hp - 2304#64) ext_s ⋆ ArrSet h_d bbTopArrs vs_a ⋆
      F hp h_d ⋆ R) ma := by
  intro h_d
  rw [← ArrSet.congr_hdr (h := h_a) (h' := h_d) rfl,
    ← hF (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BbHdrFrame h_a h_d) rfl]
  framecalc

private theorem bb_top_ui_keep_pres {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} (hOps : BbHdrFrameOps HFr)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h_s h_n h_p : FullHdr} {ext0 ext_s ext_p : List (BitVec 64)}
    {vs_s vs_nm vs_a vs_ed_p : ArrVals} {keep_n : BitVec 64}
    (hst_s : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_s ext_s vs_s)
    (hst_p : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_p ext_p (bbTopMergeEd vs_ed_p vs_a))
    (hpost_n : BbTopRoundPost F0 F_cur HFr h_s h_n vs_s vs_nm keep_n.toNat)
    (hws1_a : vs_a.work_stk1 = vs_nm.work_stk1) :
    keep_n.toNat ≤ 2 * h_p.cur_vars.toNat ∧
    ∀ i < keep_n.toNat,
      ((bbTopMergeEd vs_ed_p vs_a).work_stk1[i]?.getD 0#32).toNat < 2 * h_p.cur_vars.toNat := by
  have hcv_n : h_n.cur_vars = h_s.cur_vars := hOps.cur_vars hpost_n.hdr_fr
  have hcv_p : h_p.cur_vars = h_s.cur_vars :=
    (hOps.cur_vars hst_p.hdr_fr).trans (hOps.cur_vars hst_s.hdr_fr).symm
  refine ⟨by rw [hcv_p, ← hcv_n]; exact hpost_n.keep_le, fun i hi => by
    rw [show (bbTopMergeEd vs_ed_p vs_a).work_stk1 = vs_a.work_stk1 from rfl,
      hws1_a, hcv_p, ← hcv_n]
    exact hpost_n.keep_lt i hi⟩

private theorem bb_top_ui_lit_step {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} (hOps : BbHdrFrameOps HFr)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h_s h_n h_a h2 : FullHdr} {ext0 ext_s ext_a ext2 : List (BitVec 64)}
    {vs_s vs_nm vs_a vs2 : ArrVals} {keep_n ui : BitVec 64}
    (hst_s : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_s ext_s vs_s)
    (hst_a : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_a ext_a vs_a)
    (hst2 : BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h2 ext2 vs2)
    (hpost_n : BbTopRoundPost F0 F_cur HFr h_s h_n vs_s vs_nm keep_n.toNat)
    (hws2_a : vs_a.work_stk2 = vs_nm.work_stk2)
    (hui_lt : ui.toNat < (h_n.res_sz &&& 0x7FFFFFFFFFFFFFFF#64).toNat) :
    ∃ (hui_len : ui.toNat < vs_a.work_stk2.length)
      (hidx4 : ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ui.toNat),
      h2.work_stk2 = h_a.work_stk2 ∧
      let lit := vs_a.work_stk2[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
        rw [hidx4]; exact hui_len)
      lit.toNat < 2 * h_a.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) := by
  have hcv_a : h_a.cur_vars = h_s.cur_vars :=
    (hOps.cur_vars hst_a.hdr_fr).trans (hOps.cur_vars hst_s.hdr_fr).symm
  have hlu := bb_top_ui_lit_ok hOps hst_a hpost_n hcv_a hws2_a hui_lt
  have hws2_ptr : h2.work_stk2 = h_a.work_stk2 :=
    (congrArg FullHdrCfg.work_stk2 (hOps.cfg hst2.hdr_fr)).trans
      (congrArg FullHdrCfg.work_stk2 (hOps.cfg hst_a.hdr_fr)).symm
  obtain ⟨hlit_lt, hlit_ent⟩ := hlu.2.2 hlu.1 hlu.2.1
  exact ⟨hlu.1, hlu.2.1, hws2_ptr, hlit_lt, hlit_ent⟩

private theorem bb_top_ui_ws2_reinsert {hp : BitVec 64} {h_a h2 : FullHdr}
    {ext_s : List (BitVec 64)} {vs_a : ArrVals} (F : BackboneExtraFrame) {R : Mem 64 → Prop}
    {ma : Mem 64} (hws2_ptr : h2.work_stk2 = h_a.work_stk2)
    (hm_a : (Eq (h_a.At hp) ⋆ array64 (hp - 2304#64) ext_s ⋆
      (array (t := i32) h2.work_stk2 vs_a.work_stk2 ⋆
        ArrSet h_a (bbTopArrs.erase .work_stk2) vs_a) ⋆
      F hp h_a ⋆ R) ma) :
    (Eq (h_a.At hp) ⋆ array64 (hp - 2304#64) ext_s ⋆ ArrSet h_a bbTopArrs vs_a ⋆
      F hp h_a ⋆ R) ma := by
  rw [hws2_ptr] at hm_a
  change (Eq (h_a.At hp) ⋆ array64 (hp - 2304#64) ext_s ⋆
    (arrAtom h_a .work_stk2 vs_a ⋆ ArrSet h_a (bbTopArrs.erase .work_stk2) vs_a) ⋆
    F hp h_a ⋆ R) ma at hm_a
  rwa [ArrSet.insert (a := .work_stk2) (by decide)] at hm_a

/-! ## 2. Framed WP Soundness Proof (`kissat_binary_clauses_backbone_wp_framed`) -/

private theorem kissat_binary_clauses_backbone_wp_framed_aux (Γ : Env) (F : BackboneExtraFrame)
    (useCap : Bool) {FlEq : List (BitVec 32) → List (BitVec 32) → Prop}
    {KBnd : FullHdr → ArrVals → BitVec 64 → Prop}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → h1.cur_level = h2.cur_level → F hp h1 = F hp h2)
    (HFr : FullHdr → FullHdr → Prop) (hOps : BbHdrFrameOps HFr)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop) (hExt : BbExtRelOps ExtRel)
    (hBacktrack : Γ.Has "kissat_backtrack" (bbTopBacktrackSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (bbTopSearchPropSpecWith F ExtRel))
    (hPrio : if useCap then Γ.Has "kissat_prioritize_binaries" (bbTopPrioritizeBinCapSpecWith F)
      else Γ.Has "kissat_prioritize_binaries" (bbTopPrioritizeBinSpecWith F))
    (hAssign : Γ.Has "kissat_assign_unit" (bbTopAssignUnitSpecWith F))
    (hSched : Γ.Has "kissat_schedule_backbone_candidates" (bbTopSchedSpecWith F FlEq))
    (hKeep : Γ.Has "kissat_keep_backbone_candidates" (bbTopKeepSpecWith F KBnd))
    (hRound : Γ.Has "kissat_backbone_round" (bbTopRoundSpecWith F HFr))
    (hWm4Get : Γ.Has "kissat_get_watermark4" (bbTopWm4GetSpecWith F))
    (hWm4Set : Γ.Has "kissat_set_watermark4" (bbTopWm4SetSpecWith F ExtRel))
    (hKBnd : ∀ {h : FullHdr} {vs : ArrVals} {cn : BitVec 64},
      cn.toNat ≤ 2 * h.cur_vars.toNat →
      (∀ i < cn.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      KBnd h vs cn) :
    ∀ a m Q X, binaryClausesBackboneFullSpecWith F HFr ExtRel a m Q X →
      Func.wp Γ kissat_binary_clauses_backbone_body a m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨h0, F0, ext0, vs0, R, hok0, hm0, hQ⟩
  obtain ⟨F_cur, hw0⟩ := hok0.witness
  unfold Func.wp kissat_binary_clauses_backbone_body
  refine wp_join0 (fun m1 => ∃ h1 vs1,
      BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h1 ext0 vs1 ∧ h1.probing = h0.probing ∧
      (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h1 bbTopArrs vs1 ⋆
        F hp h1 ⋆ R) m1) ?_ ?_
  · rintro _ m1 ⟨h1, vs1, hst1, hpr1, hm1⟩
    have hset_self : h1.set_probing h0.probing = h1 := by
      rw [← hpr1]; exact bb_set_probing_self h1
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact bb_top_ret hF hOps hst1 (Or.inl rfl) (fun hc => by cases hc)
            (by simpa only [hset_self] using hm1) hQ
      · ftactic =>
          exact bb_top_ret hF hOps hst1 (Or.inl rfl) (fun hc => by cases hc)
            (by simpa only [hset_self] using hm1) hQ
      · ftactic =>
          exact bb_top_ret hF hOps hst1 (Or.inl rfl) (fun hc => by cases hc)
            (by simpa only [hset_self] using hm1) hQ
      · ftactic =>
          let h1p := h1.set_probing 1#64
          have hst1p := bb_top_hdrUpdate hOps hst1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            rfl rfl rfl rfl (h' := h1p)
          refine wp_call_of_spec _ _ (hProp _ _ _ _ ?_)
          dsimp only [Arg.val, vals]
          refine bb_top_spec_prop hOps hExt (R := R) hst1p ?_ ?_
          · rw [← ArrSet.congr_hdr (h := h1) (h' := h1p) rfl,
              ← hF (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BbHdrFrame h1 h1p) rfl]
            framecalc
          · intro pr0 h2 ext2 vs_ed2 m2 hst2 _ hdom2 huns2 hm2
            let vs2 := bbTopMergeEd vs_ed2 vs1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine bb_top_ret hF hOps hst2 (Or.inr rfl) (fun _ => huns2 (by assumption)) ?_ hQ
                  rw [← hpr1]; framecalc
              · ftactic =>
                  refine bb_top_ret hF hOps hst2 (Or.inl rfl) (fun hc => by cases hc) ?_ hQ
                  rw [← hpr1]; framecalc
              · ftactic =>
                  refine bb_top_call_prio_wp hPrio hst2 hm2 ?_
                  intro _ok wstk3 scr3 m3 hst3 hm3'
                  let vs3 : ArrVals := { vs2 with watch_stk := wstk3, scratch_buf := scr3 }
                  refine wp_call_of_spec _ _ (hSched _ _ _ _ ?_)
                  dsimp only [Arg.val, vals]
                  exact bb_top_spec_sched (R := R) hst3 hm3'
                      fun cand_n0 fl4 ws1_4 m4 hst4 hcn0_le hlt0 hm4' => by
                        let vs4 : ArrVals := { vs3 with flags := fl4, work_stk1 := ws1_4 }
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            let h4a := h2.set_ant_sz tick_lim
                            have hst4a := bb_top_hdrUpdate hOps hst4 rfl rfl rfl rfl rfl rfl rfl rfl
                              rfl rfl rfl rfl rfl rfl rfl rfl (h' := h4a)
                            refine wp_call_of_spec _ _ (hWm4Get _ _ _ _ ?_)
                            dsimp only [bbTopWm4GetSpecWith, Arg.val, vals]
                            refine ⟨h4a, ext2, vs4, R, hst4a.m6_geom, hst4a.bounds,
                              hst4a.arrs_ok, ?_, ?_⟩
                            { rw [← ArrSet.congr_hdr (h := h2) (h' := h4a) rfl,
                                ← hF (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BbHdrFrame h2 h4a) rfl]
                              framecalc }
                            intro wm4 mg hm_g
                            c0_hsteps_nogrp
                            refine wp_call_of_spec _ _ (hWm4Set _ _ _ _ ?_)
                            dsimp only [bbTopWm4SetSpecWith, Arg.val, vals]
                            refine ⟨h4a, ext2, vs4, R, hst4a.m6_geom, hst4a.bounds,
                              hst4a.arrs_ok, hm_g, ?_⟩
                            intro h_w ext_w vs_ed mw hmg_w hex_w hfr_w hb_w hl_w hcl_w hte_w
                              hpr_w hal_w hwl_w hdm_w hinc_w hfu_w _ hoom_w hm_w
                            let vs_w : ArrVals :=
                              { vs4 with
                                phases := vs_ed.phases, phases_target := vs_ed.phases_target,
                                phases_best := vs_ed.phases_best, heap := vs_ed.heap,
                                pos := vs_ed.pos, q_stamp := vs_ed.q_stamp, score := vs_ed.score,
                                wsort := vs_ed.wsort }
                            have hpres_w := bb_top_hdr_pres hfr_w.cfg hfr_w.cur_vars hfr_w.tmp_len
                              hfr_w.min_clr_len hfr_w.extend_len hfr_w.d_cur hfr_w.d_val hcl_w
                              hte_w hpr_w hal_w hwl_w hdm_w hinc_w hst4a.bounds hst4a.arrs_ok
                              hst4a.witness
                            let hw_w := hpres_w.2.2.2
                            have hmv_w : h_w.max_vars.toNat = h4a.max_vars.toNat :=
                              congrArg (fun c => c.max_vars.toNat) hfr_w.cfg
                            have hcv_w : h_w.cur_vars = h4a.cur_vars := hfr_w.cur_vars
                            have hst_w :
                                BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 h_w ext_w vs_w :=
                              { m6_geom := hmg_w
                                ext_rel := hExt.trans hst4a.ext_rel hex_w
                                hdr_fr := hOps.trans hst4a.hdr_fr (hOps.of_bb hfr_w)
                                bounds := hb_w
                                m6_caps := denseM6CapBounds_of_cfg hfr_w.cfg hst4a.m6_caps
                                arrs_ok := hl_w
                                witness :=
                                  { ext_sound := hw_w.ext_sound
                                    inconsistent_sound := hw_w.inconsistent_sound
                                    arena := hw_w.arena
                                    watches := hw_w.watches
                                    srch_ok := hw_w.srch_ok
                                    cur_level_le := hw_w.cur_level_le
                                    trail_lits_lt := hw_w.trail_lits_lt
                                    trail_vars_nodup := hw_w.trail_vars_nodup
                                    vals_domain := hw_w.vals_domain
                                    vals_true_iff := hw_w.vals_true_iff
                                    vals_false_iff := hw_w.vals_false_iff
                                    lvl_le := hw_w.lvl_le
                                    dec_earliest := hw_w.dec_earliest
                                    levels_inhabited := hw_w.levels_inhabited
                                    level0_sound := hw_w.level0_sound
                                    trail_pos_inv := hw_w.trail_pos_inv
                                    level0_rsn_none := hw_w.level0_rsn_none
                                    frame_trail_lt := hw_w.frame_trail_lt
                                    frame_trail_mono := hw_w.frame_trail_mono
                                    frame_trail_before_lt := hw_w.frame_trail_before_lt
                                    reason_inv := hw_w.reason_inv
                                    reason_lit_mem := hw_w.reason_lit_mem }
                                watch_ok := denseWatchLargeOk_congr hst4a.watch_ok hdm_w
                                  hfr_w.cur_vars hal_w hoom_w rfl rfl rfl
                                mrk_zero := fun v hv => hst4a.mrk_zero v (hmv_w ▸ hv)
                                arena_nodup := by simpa only [hal_w] using hst4a.arena_nodup
                                last_learned_wf := by
                                  simpa only [hal_w] using hst4a.last_learned_wf
                                cur_level_zero := by rw [hcl_w, hst4a.cur_level_zero]
                                dense_zero := by rw [hdm_w, hst4a.dense_zero]
                                fuel_le := by rw [hfu_w]; exact hst4a.fuel_le }
                            clear hPrio useCap hSched hWm4Get hWm4Set hm2 hm3' hm4' hm_g hst3
                              hst4 hst4a
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state1 (fun mr : BitVec 64 => mr)
                                  (fun mr m' => mr.toNat ≤ 1000 ∧ m' = mw) ?_ ?_
                                · intro _Jm max_rounds mm ⟨hmr_le, hmm⟩
                                  subst hmm
                                  rw [Blocks.get_here]
                                  let BrkPost : BbRndSt → Mem 64 → Prop := fun st m' =>
                                    BbLoopState HFr ExtRel F0 F_cur hp h0 ext0 st.h st.ext st.vs ∧
                                    st.cn.toNat ≤ 2 * st.h.cur_vars.toNat ∧
                                    (∀ i < st.cn.toNat,
                                      (st.vs.work_stk1[i]?.getD 0#32).toNat <
                                        2 * st.h.cur_vars.toNat) ∧
                                    (st.res = 1#64 ∨ st.res = 20#64) ∧
                                    (st.res = 20#64 → F0.Unsat) ∧
                                    (Eq (st.h.At hp) ⋆ array64 (hp - 2304#64) st.ext ⋆
                                      ArrSet st.h bbTopArrs st.vs ⋆ F hp st.h ⋆ R) m'
                                  let LpInv : BbRndSt → Mem 64 → Prop := fun st m' =>
                                    st.rnd.toNat ≤ 1000 ∧ BrkPost st m'
                                  refine wp_while_break_state
                                    (fun st : BbRndSt => (st.cn, st.res, st.rnd, ())) BrkPost
                                    (fun st : BbRndSt => (st.cn, st.res, st.rnd, ()))
                                    (fun st : BbRndSt => 1000 - st.rnd.toNat) LpInv ?_ ?_ ?_
                                  · intro _B bst m' ⟨hst_b, hcn_b, hlt_b, hdom_b, huns_b, hm_b⟩
                                    rw [Blocks.get_here]
                                    refine wp_call_of_spec _ _ (hKeep _ _ _ _ ?_)
                                    dsimp only [Arg.val, vals]
                                    refine bb_top_spec_keep (R := R) hst_b hcn_b hlt_b hKBnd hm_b ?_
                                    intro fl_k mk hst_k hm_k'
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine bb_top_ret hF hOps hst_k hdom_b huns_b ?_ hQ
                                        rw [← hpr1]; framecalc
                                  · intro _B L st m' hB hL ⟨hrnd_le, hst_s, hcn_s, hlt_s, hdom_s,
                                      huns_s, hm_s⟩
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hrnd_lt : st.rnd.toNat < 1000 := by
                                            have h1 : st.rnd.toNat < max_rounds.toNat := by
                                              assumption
                                            omega
                                          refine wp_call_of_spec _ _ (hRound _ _ _ _ ?_)
                                          dsimp only [bbTopRoundSpecWith, Arg.val, vals]
                                          refine ⟨F0, F_cur, st.h, st.vs,
                                            array64 (hp - 2304#64) st.ext ⋆ R,
                                            bb_top_to_roundPre hst_s.bounds hst_s.arrs_ok
                                              hst_s.witness hst_s.cur_level_zero hst_s.dense_zero
                                              hst_s.mrk_zero hcn_s hlt_s,
                                            hst_s.bounds, hst_s.arrs_ok, hst_s.witness,
                                            hst_s.watch_ok, hst_s.arena_nodup,
                                            hst_s.last_learned_wf,
                                            hst_s.dense_zero, by framecalc, ?_⟩
                                          intro keep_n h_n vs_n mn hpost_n hm_n
                                          let vs_nm := vs_n
                                          have hpost_st :=
                                            bb_top_roundPost_to_state (F := F) (R := R)
                                              (mn := mn) hOps hst_s hpost_n
                                              (by simpa only [Arg.val] using hm_n)
                                          rcases hpost_st with ⟨hst_n, hcv_n, hm_n'⟩
                                          clear hm_n
                                          sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                let ucnt := h_n.res_sz &&& 0x7FFFFFFFFFFFFFFF#64
                                                refine wp_join_state1 (fun res : BitVec 64 => res)
                                                  (fun res m_u => ∃ ext_u h_u vs_u,
                                                    BrkPost ⟨keep_n, res, st.rnd, h_u, ext_u,
                                                      vs_u⟩ m_u) ?_ ?_
                                                · intro _Jres res_n m_u ⟨ext_u, h_u, vs_u, hBrk_u⟩
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact hB ⟨keep_n, res_n, st.rnd, h_u, ext_u,
                                                          vs_u⟩ m_u hBrk_u
                                                    · ftactic =>
                                                        have hrnd1 : (st.rnd + 1#64).toNat =
                                                            st.rnd.toNat + 1 := by grind
                                                        refine hL ⟨keep_n, res_n, st.rnd + 1#64,
                                                          h_u, ext_u, vs_u⟩ m_u (by dsimp; omega)
                                                          ⟨by rw [hrnd1]; omega, hBrk_u⟩
                                                · intro Jres hJres
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        let UiBrkPost : BbAssignSt → Mem 64 →
                                                            Prop := fun ast ma =>
                                                          BbLoopState HFr ExtRel F0 F_cur
                                                            hp h0 ext0 ast.h st.ext ast.vs ∧
                                                          ast.vs.work_stk1 = vs_nm.work_stk1 ∧
                                                          ast.vs.work_stk2 = vs_nm.work_stk2 ∧
                                                          (ast.res = 1#64 ∨ ast.res = 20#64) ∧
                                                          (ast.res = 20#64 → F0.Unsat) ∧
                                                          (Eq (ast.h.At hp) ⋆
                                                            array64 (hp - 2304#64) st.ext ⋆
                                                            ArrSet ast.h bbTopArrs ast.vs ⋆
                                                            F hp ast.h ⋆ R) ma
                                                        let UiLpInv : BbAssignSt → Mem 64 → Prop :=
                                                          fun ast ma =>
                                                            ast.ui.toNat ≤ ucnt.toNat ∧
                                                            ast.res = st.res ∧ UiBrkPost ast ma
                                                        refine wp_while_break_state
                                                          (fun ast : BbAssignSt =>
                                                            (ast.res, ast.ui, ()))
                                                          UiBrkPost
                                                          (fun ast : BbAssignSt => (ast.ui, ()))
                                                          (fun ast : BbAssignSt =>
                                                            ucnt.toNat - ast.ui.toNat)
                                                          UiLpInv ?_ ?_ ?_
                                                        · intro _Bu ast ma ⟨hst_a, hws1_a, _,
                                                            hdom_a, huns_a, hm_a⟩
                                                          rw [Blocks.get_here]
                                                          have hcv_a :
                                                              ast.h.cur_vars = st.h.cur_vars :=
                                                            (hOps.cur_vars hst_a.hdr_fr).trans
                                                              (hOps.cur_vars hst_s.hdr_fr).symm
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                exact hB ⟨keep_n, ast.res, st.rnd,
                                                                  ast.h, st.ext, ast.vs⟩ ma
                                                                  ⟨hst_a,
                                                                    (by rw [hcv_a, ← hcv_n]; exact
                                                                      hpost_n.keep_le),
                                                                    fun i hi => (by
                                                                      rw [hws1_a, hcv_a, ← hcv_n]
                                                                      exact hpost_n.keep_lt i hi),
                                                                    hdom_a, huns_a, hm_a⟩
                                                            · ftactic =>
                                                                refine wp_call_of_spec _ _
                                                                  (hProp _ _ _ _ ?_)
                                                                dsimp only [Arg.val, vals]
                                                                refine bb_top_spec_prop hOps hExt
                                                                  (R := R) hst_a hm_a ?_
                                                                intro pr h_p ext_p vs_ed_p mp
                                                                  hst_p _ _ huns_p hm_p
                                                                let vs_p :=
                                                                  bbTopMergeEd vs_ed_p ast.vs
                                                                have ⟨hkp_le_p, hkp_lt_p⟩ :=
                                                                  bb_top_ui_keep_pres hOps
                                                                    hst_s hst_p hpost_n hws1_a
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic =>
                                                                      exact hB ⟨keep_n, 20#64,
                                                                        st.rnd, h_p, ext_p, vs_p⟩
                                                                        mp ⟨hst_p, hkp_le_p,
                                                                          hkp_lt_p, Or.inr rfl,
                                                                          fun _ => huns_p
                                                                            (by assumption), hm_p⟩
                                                                  · ftactic =>
                                                                      exact hB ⟨keep_n, ast.res,
                                                                        st.rnd, h_p, ext_p, vs_p⟩
                                                                        mp ⟨hst_p, hkp_le_p,
                                                                          hkp_lt_p, hdom_a,
                                                                          huns_a, hm_p⟩
                                                                  · ftactic =>
                                                                      exact ⟨ext_p, h_p, vs_p,
                                                                        hst_p, hkp_le_p, hkp_lt_p,
                                                                        hdom_a, huns_a, hm_p⟩
                                                        · intro Bu Lu ast ma hBu hLu
                                                            ⟨hui_le, hres_eq, hst_a, hws1_a, hws2_a,
                                                              hdom_a, huns_a, hm_a⟩
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                have hui_lt : ast.ui.toNat <
                                                                    ucnt.toNat := by assumption
                                                                obtain ⟨hui_len, hidx4, hws2_ptr,
                                                                    hlit_lt, hlit_ent⟩ :=
                                                                  bb_top_ui_lit_step hOps hst_s
                                                                    hst_a hst2 hpost_n hws2_a
                                                                    hui_lt
                                                                rw [ArrSet.extract
                                                                    (a := .work_stk2) (by decide),
                                                                  arrAtom_eq_array] at hm_a
                                                                dsimp only [ArrayFieldTag.ptr,
                                                                  ArrayFieldTag.elemTy,
                                                                  ArrVals.get] at hm_a
                                                                rw [← hws2_ptr] at hm_a
                                                                dsimp only
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  ftactic =>
                                                                    have hm_a' :=
                                                                      bb_top_ui_ws2_reinsert F
                                                                        hws2_ptr hm_a
                                                                    refine wp_call_of_spec _ _
                                                                      (hAssign _ _ _ _ ?_)
                                                                    dsimp only [Arg.val, vals]
                                                                    refine bb_top_spec_assign hOps
                                                                      (R := R) hst_a hlit_lt
                                                                      hlit_ent hm_a' ?_
                                                                    intro ok h_a vs_ed_a ma' hst_a'
                                                                      _ huns_a' hm_a'
                                                                    let vs_a' :=
                                                                      bbTopMergeEd vs_ed_a ast.vs
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      · ftactic =>
                                                                          have hstep :=
                                                                            bb_top_ui_delayed_step
                                                                              hOps
                                                                              hst_a' hui_len
                                                                          refine hLu ⟨ast.res,
                                                                            ast.ui + 1#64,
                                                                            h_a.set_delayed_len
                                                                              (h_a.delayed_len +
                                                                                1#64),
                                                                            vs_a'⟩ _
                                                                            (by
                                                                              dsimp only
                                                                              omega)
                                                                            ⟨by
                                                                                rw [hstep.2]
                                                                                omega,
                                                                              hres_eq, hstep.1,
                                                                              hws1_a, hws2_a,
                                                                              hdom_a, huns_a, ?_⟩
                                                                          apply
                                                                            bb_top_ui_delayed_mem
                                                                              F hF
                                                                          framecalc
                                                                      · ftactic =>
                                                                          exact hBu ⟨20#64, ast.ui,
                                                                            h_a, vs_a'⟩ ma'
                                                                            ⟨hst_a', hws1_a, hws2_a,
                                                                              Or.inr rfl,
                                                                              fun _ => huns_a'
                                                                                (by assumption),
                                                                              hm_a'⟩
                                                            · ftactic =>
                                                                exact hBu ⟨st.res, ast.ui, ast.h,
                                                                  ast.vs⟩ ma
                                                                  ⟨hst_a, hws1_a, hws2_a,
                                                                    hres_eq ▸ hdom_a,
                                                                    hres_eq ▸ huns_a, hm_a⟩
                                                        · intro _Bu Lu _hBu hLu
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              exact hLu ⟨st.res, 0#64, h_n, vs_nm⟩
                                                                mn
                                                                ⟨Nat.zero_le _, rfl, hst_n, rfl,
                                                                  rfl, hdom_s, huns_s, hm_n'⟩
                                                    · ftactic =>
                                                        exact ⟨st.ext, h_n, vs_nm, hst_n,
                                                          hpost_n.keep_le, hpost_n.keep_lt,
                                                          hdom_s, huns_s, hm_n'⟩
                                      all_goals ftactic =>
                                        exact ⟨hst_s, hcn_s, hlt_s, hdom_s, huns_s, hm_s⟩
                                  · intro _B L _hB hL
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hL ⟨cand_n0, 1#64, 0#64, h_w, ext_w, vs_w⟩ mm
                                          ⟨Nat.zero_le _, hst_w,
                                            by dsimp only; rw [hcv_w]; exact hcn0_le,
                                            fun i hi => by
                                              dsimp only; rw [hcv_w]; exact hlt0 i hi,
                                            Or.inl rfl,
                                            fun hc => by
                                              dsimp only at hc; exact absurd hc (by decide),
                                            (by dsimp only; framecalc)⟩
                                · intro _Jm _hJm
                                  sym =>
                                    fsteps_nogrp
                                    all_goals ftactic =>
                                      first
                                      | exact rfl
                                      | exact ⟨(bb_top_comp_bound wm4).2 (by assumption), rfl⟩
                                      | exact (bb_top_comp_bound wm4).2 (by assumption)
  · rintro _ hJ0
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_call_of_spec _ _ (hBacktrack _ _ _ _ ?_)
          dsimp only [Arg.val, vals]
          refine bb_top_spec_backtrack hOps hExt (R := R) hok0 hw0 (by assumption) hm0 ?_
          intro h1 vs1 m1 hst1 hpr1 hm1'
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨h1, bbTopMergeEd vs1 vs0, hst1, hpr1, hm1'⟩
      · ftactic =>
          exact ⟨h0, vs0, bb_top_init_state hOps hExt hok0 hw0 (by assumption), rfl, hm0⟩

/-- Parametric small-footprint WP soundness proof for `kissat_binary_clauses_backbone`. -/
public theorem kissat_binary_clauses_backbone_wp_framed (Γ : Env) (F : BackboneExtraFrame)
    {FlEq : List (BitVec 32) → List (BitVec 32) → Prop}
    {KBnd : FullHdr → ArrVals → BitVec 64 → Prop}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → h1.cur_level = h2.cur_level → F hp h1 = F hp h2)
    (HFr : FullHdr → FullHdr → Prop) (hOps : BbHdrFrameOps HFr)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop) (hExt : BbExtRelOps ExtRel)
    (hBacktrack : Γ.Has "kissat_backtrack" (bbTopBacktrackSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (bbTopSearchPropSpecWith F ExtRel))
    (hPrio : Γ.Has "kissat_prioritize_binaries" (bbTopPrioritizeBinSpecWith F))
    (hAssign : Γ.Has "kissat_assign_unit" (bbTopAssignUnitSpecWith F))
    (hSched : Γ.Has "kissat_schedule_backbone_candidates" (bbTopSchedSpecWith F FlEq))
    (hKeep : Γ.Has "kissat_keep_backbone_candidates" (bbTopKeepSpecWith F KBnd))
    (hRound : Γ.Has "kissat_backbone_round" (bbTopRoundSpecWith F HFr))
    (hWm4Get : Γ.Has "kissat_get_watermark4" (bbTopWm4GetSpecWith F))
    (hWm4Set : Γ.Has "kissat_set_watermark4" (bbTopWm4SetSpecWith F ExtRel))
    (hKBnd : ∀ {h : FullHdr} {vs : ArrVals} {cn : BitVec 64},
      cn.toNat ≤ 2 * h.cur_vars.toNat →
      (∀ i < cn.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      KBnd h vs cn) :
    ∀ a m Q X, binaryClausesBackboneFullSpecWith F HFr ExtRel a m Q X →
      Func.wp Γ kissat_binary_clauses_backbone_body a m Q X :=
  kissat_binary_clauses_backbone_wp_framed_aux Γ F false hF HFr hOps ExtRel hExt
    hBacktrack hProp hPrio hAssign hSched hKeep hRound hWm4Get hWm4Set hKBnd

/-- Small-footprint canonical WP soundness proof for `kissat_binary_clauses_backbone`. -/
public theorem kissat_binary_clauses_backbone_wp (Γ : Env)
    (hBacktrack : Γ.Has "kissat_backtrack" bbBacktrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" bbSearchPropSpec)
    (hPrio : Γ.Has "kissat_prioritize_binaries" bbPrioritizeBinCapSpec)
    (hAssign : Γ.Has "kissat_assign_unit" bbAssignUnitSpec)
    (hSched : Γ.Has "kissat_schedule_backbone_candidates" scheduleBackboneCandidatesSpec)
    (hKeep : Γ.Has "kissat_keep_backbone_candidates" keepBackboneCandidatesSpec)
    (hRound : Γ.Has "kissat_backbone_round" backboneRoundSpec)
    (hWm4Get : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hWm4Set : Γ.Has "kissat_set_watermark4" setWatermark4Spec) :
    ∀ a m Q X, binaryClausesBackboneSpec a m Q X →
      Func.wp Γ kissat_binary_clauses_backbone_body a m Q X := by
  rintro ⟨hp, _tick_lim, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hok, hm, hQ⟩
  refine kissat_binary_clauses_backbone_wp_framed_aux Γ backboneEmpFrame true (fun _ _ => rfl)
    BbHdrFrame bbHdrFrame_ops M6ExtW2aRel bbExtRel_ops
    (hBacktrack.of_le bbTopBacktrackSpecWith_le_emp)
    (hProp.of_le bbTopSearchPropSpecWith_le_emp)
    (hPrio.of_le bbTopPrioritizeBinCapSpecWith_le_emp)
    (hAssign.of_le bbTopAssignUnitSpecWith_le_emp)
    (hSched.of_le bbTopSchedSpecWith_le_emp)
    (hKeep.of_le bbTopKeepSpecWith_le_emp)
    (hRound.of_le bbTopRoundSpecWith_le_emp)
    (hWm4Get.of_le bbTopWm4GetSpecWith_le_emp)
    (hWm4Set.of_le bbTopWm4SetSpecWith_le_emp) (fun _ _ => trivial) _ m Q X
    ⟨h, F0, ext, vs, R, hok, ?_, fun r h' ext' vs' m' hpost hm' => ?_⟩
  · simpa only [backboneEmpFrame, sep_emp] using hm
  · exact hQ r h' ext' vs' m' hpost.toBbTopPost
      (by simpa only [backboneEmpFrame, sep_emp] using hm')

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
