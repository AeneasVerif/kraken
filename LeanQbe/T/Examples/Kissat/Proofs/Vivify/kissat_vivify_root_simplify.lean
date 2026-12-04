/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_has_root_lit
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_root_simplify
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_root_simplify`
(`Proofs.Vivify.kissat_vivify_root_simplify`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem root_simp_backtrackOk {h : FullHdr} {vs : ArrVals}
    (hbd : DenseHdrBounds h) (hcl : h.cur_level.toNat ≤ h.trail_end.toNat)
    (hlen : ArrLensOk h vivSimplifyArrs vs) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score 0#64 := by
  have hmv := hbd.max_vars_lt
  unfold dimacsBound at hmv
  have hcv := hbd.cur_vars_le
  have hte := hbd.trail_end_le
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
        clear hvl hpt hpb hfl hll hr htr htp hqs hft hhp hps hsc
        have : (0#64).toNat = 0 := rfl
        omega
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

private theorem root_simp_arrLens_bt {h h' : FullHdr} {vs : ArrVals}
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hcfg : h.CfgEq h') (hlen : ArrLensOk h vivSimplifyArrs vs)
    (hv : vals'.length = vs.values.length) (hpt : ptgt'.length = vs.phases_target.length)
    (hpb : pbst'.length = vs.phases_best.length) (hlv : lvl'.length = vs.level.length)
    (hr : rsns'.length = vs.reason.length) (htr : trl'.length = vs.trail.length)
    (htp : tpos'.length = vs.trail_pos.length) (hhp : hp'.length = vs.heap.length)
    (hps : ps'.length = vs.pos.length) :
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    ArrLensOk h' vivSimplifyArrs vs' := by
  intro vs'
  refine viv_arrLensOk_of_cfgEq hcfg (viv_arrLensOk_with_tag hlen fun a ha => ?_)
  cases a <;> first
    | exact hv | exact hpt | exact hpb | exact hlv | exact hr | exact htr | exact htp
    | exact hhp | exact hps | rfl | exact absurd ha (by decide)

private theorem root_simp_denseBounds_bt {h : FullHdr} (hbd : DenseHdrBounds h)
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64)
    (hte_le : te'.toNat ≤ h.trail_end.toNat) (hprop_le : prop'.toNat ≤ te'.toNat) :
    DenseHdrBounds (backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' cl') := by
  cases h
  exact
    { max_vars_lt := hbd.max_vars_lt
      arena_cap_lt := hbd.arena_cap_lt
      wcap_lt := hbd.wcap_lt
      cur_vars_le := hbd.cur_vars_le
      arena_len_le := hbd.arena_len_le
      wlen_le := hbd.wlen_le
      trail_end_le := Nat.le_trans hte_le hbd.trail_end_le
      propagated_le := hprop_le }

/-- WP soundness proof for `kissat_vivify_root_simplify` against `vivL0SimpSpec`. -/
public theorem kissat_vivify_root_simplify_wp (Γ : Env)
    (hHasL0 : Γ.Has "kissat_vivify_has_root_lit" vivHasL0Spec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hSimp : Γ.Has "kissat_vivify_simplify" vivSimplifySpec) :
    ∀ a m Q X, vivL0SimpSpec a m Q X →
      Func.wp Γ kissat_vivify_root_simplify_body a m Q X := by
  rintro ⟨hp, cref, sz, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hbd, hlen, hw, hnd, hdm, hoom, href, hng, hsz, hm, hQ⟩
  have hBtArr := backtrackArrSetSpec_of_spec vivSimplifyArrs_nodup
    (by decide : vivUnreasonArrs ⊆ vivSimplifyArrs) hBt
  have hHasSub : vivHasL0Arrs ⊆ vivSimplifyArrs := by decide
  unfold Func.wp kissat_vivify_root_simplify_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _
        (hHasL0 (hp, cref, sz, ()) m _ X
          ⟨F_cur, h, vs, ArrSet h (vivSimplifyArrs.filter (· ∉ vivHasL0Arrs)) vs ⋆ R,
            hbd.max_vars_lt, hbd.arena_cap_lt, hbd.cur_vars_le, hbd.arena_len_le,
            viv_arrLensOk_subset hHasSub hlen, hw.arena, href, hng, hsz,
            viv_carve hHasSub vivSimplifyArrs_nodup vivHasL0Arrs_nodup hm, fun r => ?_⟩)
      dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_group (ts := [])
              (fun () m1 => ∃ (h1 : FullHdr) (vs1 : ArrVals),
                h.CfgEq h1 ∧ DenseHdrBounds h1 ∧ ArrLensOk h1 vivSimplifyArrs vs1 ∧
                CoreWitnessInv F0 F_cur h1 vs1 ∧ ArenaVarsNodup h1.arena_len.toNat vs1.arena ∧
                h1.dense_mode = 0#64 ∧ h1.cur_level = 0#64 ∧
                h1.cur_vars = h.cur_vars ∧ h1.arena_len = h.arena_len ∧
                h1.probing = h.probing ∧ h1.fuel = h.fuel ∧
                h1.tmp_len = h.tmp_len ∧ h1.min_clr_len = h.min_clr_len ∧
                h1.extend_len = h.extend_len ∧ h1.oom = 0#64 ∧
                (DenseWatchLargeOk h vs → DenseWatchLargeOk h1 vs1) ∧
                arenaClauseRefs vs1.arena h1.arena_len.toNat =
                  arenaClauseRefs vs.arena h.arena_len.toNat ∧
                (∀ a, a ∉ vivSimplifyArrs → vs1 a = vs a) ∧
                cref.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat ∧
                arenaClauseGarb vs1.arena cref.toNat = false ∧
                (Eq (h1.At hp) ⋆ ArrSet h1 vivSimplifyArrs vs1 ⋆ R) m1)
              (fun _ () m1 ⟨h1, vs1, hcfg1, hbd1, hlen1, hw1, hnd1, hdm1, hcl1, hcv1, hal1, hpr1,
                  hfl1, htl1, hmcl1, hext1, hoom1, hdw1, hrefs1, hun1, href1, hng1, hm1⟩ => by
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _
                      (hSimp (hp, cref, ()) m1 _ X
                        ⟨F0, F_cur, h1, vs1, R, hbd1, hlen1, hw1, hnd1, hdm1, hcl1, hoom1,
                          href1, hng1, hm1,
                          fun sr h' vs' m' hcfg' hbd' hlen' hw' hnd' _ hdm' hcv' hal' hpr'
                            hfl' htl' hmcl' hext' hoom0' hdw' hrefs' hun' hsr h20 h0 hm' => ?_⟩)
                    exact hQ sr h' vs' m' (FullHdr.CfgEq.trans hcfg1 hcfg') hbd' hlen' hw' hnd' hdm'
                      (hcv'.trans hcv1) (hal'.trans hal1) (hpr'.trans hpr1) (hfl'.trans hfl1)
                      (htl'.trans htl1) (hmcl'.trans hmcl1) (hext'.trans hext1) hoom0'
                      (fun hdw0 => hdw' (hdw1 hdw0))
                      (hrefs'.trans hrefs1) (viv_unowned_trans hun1 hun') hsr h20 h0 hm')
              (fun _ hJ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hne : h.cur_level ≠ 0#64 := by assumption
                      have hcl_pos : (0#64).toNat < h.cur_level.toNat :=
                        Classical.byContradiction fun h0 =>
                          hne (BitVec.eq_of_toNat_eq
                            (by rw [show (0#64).toNat = 0 from rfl] at h0 ⊢; omega))
                      refine wp_call_of_spec _ _
                        (hBtArr (hp, 0#64, ()) m _ X
                          ⟨h, vs, R, root_simp_backtrackOk hbd hw.cur_level_le hlen, hm, ?_⟩)
                      dsimp only [Arg.val]
                      have hnot_le : ¬ h.cur_level.toNat ≤ (0#64).toNat := by
                        rw [show (0#64).toNat = 0 from rfl]; omega
                      simp only [hnot_le, ↓reduceIte]
                      intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst'
                        lvl' rsns' trl' tpos' hp' ps' m1 hpost hm1
                      let h1 := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' 0#64
                      let vs1 : ArrVals :=
                        { vs with
                          values := vals', phases_target := ptgt', phases_best := pbst',
                          level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
                          heap := hp', pos := ps' }
                      have ⟨hpt', hpb', hvl', hll', hr', htr', htp', hhp', hps',
                        hte_le, hprop_le, _⟩ := hpost
                      have hcfg1 : h.CfgEq h1 := by cases h; rfl
                      have hbd1 := root_simp_denseBounds_bt hbd ta' ba' hl' unass' qsi' qss' te'
                        prop' 0#64 hte_le hprop_le
                      have hlen1 := root_simp_arrLens_bt hcfg1 hlen hvl' hpt' hpb' hll' hr' htr'
                        htp' hhp' hps'
                      have hte_len : h.trail_end.toNat ≤ vs.trail.length := by
                        change h.trail_end.toNat ≤ (vs .trail).length
                        rw [hlen .trail (by decide)]
                        exact Nat.le_trans hbd.trail_end_le hbd.cur_vars_le
                      have hw1 : CoreWitnessInv F0 F_cur h1 vs1 :=
                        coreWitnessInv_of_backtrack hw hte_len hcl_pos
                          (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
                          (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
                          rfl rfl rfl rfl hpost
                      have hdw1 : DenseWatchLargeOk h vs → DenseWatchLargeOk h1 vs1 :=
                        fun hdw0 hdm' l hl => by cases h; exact hdw0 hdm' l hl
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact
                            ⟨h1, vs1, hcfg1, hbd1, hlen1, hw1, hnd, hdm, rfl, rfl, rfl, rfl, rfl,
                              (by cases h; rfl), (by cases h; rfl), (by cases h; rfl),
                              (by cases h; exact hoom), hdw1, rfl,
                              (fun a ha => by
                                cases a <;> first | rfl | exact absurd (by decide) ha),
                              href, hng, hm1⟩
                  · ftactic =>
                      have hcl0 : h.cur_level = 0#64 := by assumption
                      exact
                        ⟨h, vs, FullHdr.CfgEq.refl h, hbd, hlen, hw, hnd, hdm, hcl0, rfl, rfl, rfl,
                          rfl, rfl, rfl, rfl, hoom, id, rfl, (fun _ _ => rfl), href, hng, hm⟩)
        · ftactic =>
            exact hQ 0#64 h vs m (FullHdr.CfgEq.refl h) hbd hlen hw hnd hdm rfl rfl rfl rfl
              rfl rfl rfl (fun _ => hoom) id rfl
              (fun _ _ => rfl) (Or.inl rfl) (fun h20 => by cases h20) (fun _ => ⟨href, hng⟩) hm

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
