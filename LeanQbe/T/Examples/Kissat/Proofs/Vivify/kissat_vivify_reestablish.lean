/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reestablish
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_reestablish`
(`Proofs.Vivify.kissat_vivify_reestablish`)
-/

set_option autoImplicit false
set_option framecalc.check true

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

private theorem reest_vals_ne0_lvl_le {h : FullHdr} {vs : ArrVals}
    (hbti : BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hne : vs.values[l]?.getD 0#8 ≠ 0#8) :
    (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat := by
  rcases hbti.vals_domain l hl with h0 | h1 | hff
  · exact absurd h0 hne
  · obtain ⟨i, hi, heq⟩ := (hbti.vals_true_iff l hl).mp h1
    have hlv := hbti.lvl_le i hi
    rwa [heq] at hlv
  · obtain ⟨i, hi, heq⟩ := (hbti.vals_false_iff l hl).mp hff
    have hlv := hbti.lvl_le i hi
    rwa [heq, Clause.nat_xor1_div2] at hlv

private theorem reest_backtrackOk {h : FullHdr} {vs : ArrVals} {tlvl : BitVec 64}
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat) (hcl : h.cur_level.toNat ≤ h.trail_end.toNat)
    (hlen : ArrLensOk h vivReestablishArrs vs) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score tlvl := by
  unfold dimacsBound at hmv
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

private theorem reest_metaPres_bt (h : FullHdr)
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    VivMetaPres h (backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' cl') := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem reest_arrLensOk_bt {h : FullHdr} {vs : ArrVals}
    {ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64}
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hlen : ArrLensOk h vivReestablishArrs vs)
    (hv : vals'.length = vs.values.length) (hpt : ptgt'.length = vs.phases_target.length)
    (hpb : pbst'.length = vs.phases_best.length) (hlv : lvl'.length = vs.level.length)
    (hr : rsns'.length = vs.reason.length) (htr : trl'.length = vs.trail.length)
    (htp : tpos'.length = vs.trail_pos.length) (hhp : hp'.length = vs.heap.length)
    (hps : ps'.length = vs.pos.length) :
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' cl'
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    ArrLensOk h' vivReestablishArrs vs' := by
  intro h' vs'
  have hcfg : h.CfgEq h' := by cases h; rfl
  refine viv_arrLensOk_of_cfgEq hcfg (viv_arrLensOk_with_tag hlen fun a ha => ?_)
  cases a <;> first
    | exact hv | exact hpt | exact hpb | exact hlv | exact hr | exact htr | exact htp
    | exact hhp | exact hps | rfl | exact absurd ha (by decide)

private theorem reest_same_post {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivReestablishArrs vs ⋆ R) m)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivMetaPres h h' → ArrLensOk h' vivReestablishArrs vs' →
      vs'.arena = vs.arena → vs'.flags = vs.flags →
      vs'.frame_trail = vs.frame_trail →
      (∀ a, a ∉ vivReestablishArrs → vs' a = vs a) → h'.cur_level.toNat ≤ h.cur_level.toNat →
      ((h' = h ∧ vs' = vs) ∨ ∃ tlvl : BitVec 64, tlvl.toNat < h.cur_level.toNat ∧
        BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason vs.trail
          vs.trail_pos vs.frame_trail vs.heap vs.pos tlvl h'.heap_len h'.unassigned
          h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated vs'.values vs'.phases_target
          vs'.phases_best vs'.level vs'.reason vs'.trail vs'.trail_pos vs'.heap vs'.pos ∧
        h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len h'.unassigned
          h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated tlvl) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivReestablishArrs vs' ⋆ R) m' → Q () m')
    (hlen : ArrLensOk h vivReestablishArrs vs) : Q () m :=
  hQ h vs m (VivMetaPres.refl h) hlen rfl rfl rfl (fun _ _ => rfl) (Nat.le_refl _)
    (Or.inl ⟨rfl, rfl⟩) hm

private theorem reest_carve_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ ArrSet h vivReestablishArrs vs ⋆ R) =
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆
      ArrSet h (vivReestablishArrs.filter (· ∉ [.arena, .values, .level])) vs ⋆ R) := by
  have hc := ArrSet.carve (h := h) (as := vivReestablishArrs) (vs := vs)
    [.arena, .values, .level] (by decide) vivReestablishArrs_nodup (by decide)
  rw [hc]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem reest_uncarve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆
      ArrSet h (vivReestablishArrs.filter (· ∉ [.arena, .values, .level])) vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivReestablishArrs vs ⋆ R) m :=
  (congrFun (reest_carve_eq hp h vs R) m).mpr hm

/-- WP soundness proof for `kissat_vivify_reestablish` against `vivReestablishSpec`. -/
public theorem kissat_vivify_reestablish_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) :
    ∀ a m Q X, vivReestablishSpec a m Q X →
      Func.wp Γ kissat_vivify_reestablish_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hmv, hac, hcv, hal, hte, hcl, hlen, ha, hbti, href, hm, hQ⟩
  have hBtArr := backtrackArrSetSpec_of_spec vivReestablishArrs_nodup
    (by decide : vivUnreasonArrs ⊆ vivReestablishArrs) hBt
  unfold dimacsBound at hmv hac
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hwf := ha.refs_wf cref.toNat href
  have hcr_len : cref.toNat < vs.arena.length := by omega
  rw [reest_carve_eq hp h vs R] at hm
  unfold Func.wp kissat_vivify_reestablish_body
  sym =>
    fsteps_nogrp
    · ftactic => exact reest_same_post (reest_uncarve hm) hQ hlen
    · ftactic => exact reest_same_post (reest_uncarve hm) hQ hlen
    · ftactic =>
        have hng : arenaClauseGarb vs.arena cref.toNat = false := by
          unfold arenaClauseGarb arenaHdr
          rw [List.getElem?_eq_getElem hcr_len, Option.getD_some]
          have h0 : vs.arena[cref.toNat] &&& 0x00080000#32 = 0#32 := by assumption
          simp [h0]
        have hcr3 : (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 := by grind (instances := 0)
        have hcr4 : (cref.setWidth 64 + 4#64).toNat = cref.toNat + 4 := by grind (instances := 0)
        have hbd_ar : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by
          have := hwf.2.2.1; have := hwf.2.2.2.1; omega
        have hl0_mem : (vs.arena[cref.toNat + 3]'(by omega)).toNat ∈
            arenaClauseLits vs.arena cref.toNat := by
          rw [Dense.arenaClauseLits_mem_iff hbd_ar]
          exact ⟨0, by omega, by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
        have hl1_mem : (vs.arena[cref.toNat + 4]'(by omega)).toNat ∈
            arenaClauseLits vs.arena cref.toNat := by
          rw [Dense.arenaClauseLits_mem_iff hbd_ar]
          exact ⟨1, by omega, by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
        have hl0_lt : (vs.arena[cref.toNat + 3]'(by omega)).toNat < 2 * h.cur_vars.toNat :=
          ha.lits_lt cref.toNat href hng _ hl0_mem
        have hl1_lt : (vs.arena[cref.toNat + 4]'(by omega)).toNat < 2 * h.cur_vars.toNat :=
          ha.lits_lt cref.toNat href hng _ hl1_mem
        have hl0_lt' :
            (vs.arena[(cref.setWidth 64 + 3#64).toNat]'(by rw [hcr3]; omega)).toNat <
              2 * h.cur_vars.toNat := by simpa only [hcr3] using hl0_lt
        have hl1_lt' :
            (vs.arena[(cref.setWidth 64 + 4#64).toNat]'(by rw [hcr4]; omega)).toNat <
              2 * h.cur_vars.toNat := by simpa only [hcr4] using hl1_lt
        have hl0v_lt :
            (vs.arena[(cref.setWidth 64 + 3#64).toNat]'(by rw [hcr3]; omega)).toNat / 2 <
              h.max_vars.toNat := by omega
        have hl1v_lt :
            (vs.arena[(cref.setWidth 64 + 4#64).toNat]'(by rw [hcr4]; omega)).toNat / 2 <
              h.max_vars.toNat := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i64])
              (fun (p0, ()) m1 => m1 = m ∧ p0.toNat ≤ h.cur_level.toNat)
              (fun _ (p0, ()) m1 ⟨hm1, hp0_le⟩ => by
                subst m1; rw [Blocks.get_here]; dsimp only
                refine wp_join_group (ts := [i64])
                  (fun (p1, ()) m2 => m2 = m ∧ p1.toNat ≤ h.cur_level.toNat)
                  (fun _ (p1, ()) m2 ⟨hm2, hp1_le⟩ => by
                    subst m2; rw [Blocks.get_here]; dsimp only
                    refine wp_join_group (ts := [i64])
                      (fun (p2, ()) m3 => m3 = m ∧ p2.toNat ≤ h.cur_level.toNat)
                      (fun _ (p2, ()) m3 ⟨hm3, hp2_le⟩ => by
                        subst m3; rw [Blocks.get_here]; dsimp only
                        refine wp_join_group (ts := []) (fun () m4 => Q () m4)
                          (fun _ () m4 hq4 => by
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic => exact hq4)
                          (fun _ hJ4 => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hp2_pos : 0 < p2.toNat := by grind (instances := 0)
                                  have hlt_lvl : (p2 - 1#64).toNat < h.cur_level.toNat := by
                                    grind (instances := 0)
                                  refine wp_call_of_spec _ _
                                    (hBtArr (hp, p2 - 1#64, ()) m _ X ?_)
                                  dsimp only [backtrackArrSetSpec, vals, Arg.val]
                                  refine ⟨h, vs, R,
                                    reest_backtrackOk hmv hcv hte hcl hlen,
                                    reest_uncarve hm, ?_⟩
                                  have hnot_le : ¬ h.cur_level.toNat ≤ (p2 - 1#64).toNat := by
                                    omega
                                  simp only [hnot_le, ↓reduceIte]
                                  intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst'
                                    lvl' rsns' trl' tpos' hp' ps' m' hpost hm'
                                  let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te'
                                    prop' (p2 - 1#64)
                                  let vs' : ArrVals :=
                                    { vs with
                                      values := vals', phases_target := ptgt', phases_best := pbst',
                                      level := lvl', reason := rsns', trail := trl',
                                      trail_pos := tpos', heap := hp', pos := ps' }
                                  have ⟨hpt', hpb', hvl', hll', hr', htr', htp', hhp', hps', _⟩ :=
                                    hpost
                                  exact hJ4 () m' (hQ h' vs' m'
                                    (reest_metaPres_bt h ta' ba' hl' unass' qsi' qss' te' prop'
                                      (p2 - 1#64))
                                    (reest_arrLensOk_bt hlen hvl' hpt' hpb' hll' hr' htr' htp' hhp'
                                      hps')
                                    rfl rfl rfl
                                    (fun a ha => by
                                      cases a <;> first | rfl | exact absurd (by decide) ha)
                                    (by
                                      have hcl' : h'.cur_level = p2 - 1#64 := by cases h; rfl
                                      rw [hcl']; omega)
                                    (Or.inr ⟨p2 - 1#64, hlt_lvl, hpost, by cases h; rfl⟩) hm')
                              · ftactic => exact reest_same_post (reest_uncarve hm) hQ hlen))
                      (fun _ hJ3 => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_join_group (ts := [i64])
                                (fun (p, ()) m4 => m4 = m ∧ p.toNat ≤ h.cur_level.toNat)
                                (fun _ (p, ()) m4 ⟨hm4, hp_le⟩ => by
                                  subst m4; rw [Blocks.get_here]; dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact ⟨rfl, hp_le⟩)
                                (fun _ hJ4 => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_join_group (ts := [i64])
                                          (fun (p, ()) m5 =>
                                            m5 = m ∧ p.toNat ≤ h.cur_level.toNat)
                                          (fun _ (p, ()) m5 ⟨hm5, hp_le⟩ => by
                                            subst m5; rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact ⟨rfl, hp_le⟩)
                                          (fun _ hJ5 => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact ⟨rfl, hp0_le⟩
                                              · ftactic => exact ⟨rfl, hp1_le⟩)
                                    · ftactic =>
                                        refine wp_join_group (ts := [i64])
                                          (fun (p, ()) m5 =>
                                            m5 = m ∧ p.toNat ≤ h.cur_level.toNat)
                                          (fun _ (p, ()) m5 ⟨hm5, hp_le⟩ => by
                                            subst m5; rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact ⟨rfl, hp_le⟩)
                                          (fun _ hJ5 => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact ⟨rfl, hp0_le⟩
                                              · ftactic =>
                                                  refine wp_join_group (ts := [i64])
                                                    (fun (p, ()) m6 =>
                                                      m6 = m ∧ p.toNat ≤ h.cur_level.toNat)
                                                    (fun _ (p, ()) m6 ⟨hm6, hp_le⟩ => by
                                                      subst m6; rw [Blocks.get_here]; dsimp only
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic => exact ⟨rfl, hp_le⟩)
                                                    (fun _ hJ6 => by
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic => exact ⟨rfl, hp0_le⟩
                                                        · ftactic =>
                                                            exact ⟨rfl, by
                                                              grind (instances := 0)⟩)))
                          · ftactic =>
                              refine wp_join_group (ts := [i64])
                                (fun (p, ()) m4 => m4 = m ∧ p.toNat ≤ h.cur_level.toNat)
                                (fun _ (p, ()) m4 ⟨hm4, hp_le⟩ => by
                                  subst m4; rw [Blocks.get_here]; dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact ⟨rfl, hp_le⟩)
                                (fun _ hJ4 => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_join_group (ts := [i64])
                                          (fun (p, ()) m5 =>
                                            m5 = m ∧ p.toNat ≤ h.cur_level.toNat)
                                          (fun _ (p, ()) m5 ⟨hm5, hp_le⟩ => by
                                            subst m5; rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact ⟨rfl, hp_le⟩)
                                          (fun _ hJ5 => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact ⟨rfl, hp1_le⟩
                                              · ftactic =>
                                                  refine wp_join_group (ts := [i64])
                                                    (fun (p, ()) m6 =>
                                                      m6 = m ∧ p.toNat ≤ h.cur_level.toNat)
                                                    (fun _ (p, ()) m6 ⟨hm6, hp_le⟩ => by
                                                      subst m6; rw [Blocks.get_here]; dsimp only
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic => exact ⟨rfl, hp_le⟩)
                                                    (fun _ hJ6 => by
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic => exact ⟨rfl, hp1_le⟩
                                                        · ftactic =>
                                                            exact ⟨rfl, by grind (instances := 0)⟩))
                                    · ftactic => exact ⟨rfl, by grind (instances := 0)⟩)))
                  (fun _ hJ2 => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have h4_eq :
                              (cref.toNat + 4) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                cref.toNat + 4 := by omega
                          have hne1 : vs.values[(vs.arena[(cref.setWidth 64 + 4#64).toNat]'(
                              by rw [hcr4]; omega)).toNat]?.getD 0#8 ≠ 0#8 := by
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                            simp only [hcr4]
                            intro h0
                            have hzero : BitVec.signExtend 32
                                (vs.values[(vs.arena[(cref.toNat + 4) % 2 ^ 64 * (4 % 2 ^ 64) %
                                  2 ^ 64 / 4]'(by rw [h4_eq]; omega)).toNat]'(
                                    by simp only [h4_eq]; omega)) =
                                BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0) := by
                              simp only [h4_eq, h0]; rfl
                            contradiction
                          have hl1_lv := reest_vals_ne0_lvl_le hbti hl1_lt' hne1
                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hl1_lv
                          refine ⟨rfl, ?_⟩
                          have h1_idx :
                              ((cref.setWidth 64 + 4#64) * 4#64).toNat / 4 = cref.toNat + 4 := by
                            grind (instances := 0)
                          have h1_shr : ∀ x : BitVec 32, (x >>> 1).toNat = x.toNat / 2 :=
                            fun x => by grind (instances := 0)
                          have h1_sw : ∀ x : BitVec 32, (x.setWidth 64).toNat = x.toNat :=
                            fun x => by grind (instances := 0)
                          simp only [hcr4] at hl1_lv
                          simpa only [h1_idx, h1_shr, h1_sw] using hl1_lv
                      · ftactic => exact ⟨rfl, by grind (instances := 0)⟩))
              (fun _ hJ1 => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h3_eq :
                          (cref.toNat + 3) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            cref.toNat + 3 := by omega
                      have hne0 : vs.values[(vs.arena[(cref.setWidth 64 + 3#64).toNat]'(
                          by rw [hcr3]; omega)).toNat]?.getD 0#8 ≠ 0#8 := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                        simp only [hcr3]
                        intro h0
                        have hzero : BitVec.signExtend 32
                            (vs.values[(vs.arena[(cref.toNat + 3) % 2 ^ 64 * (4 % 2 ^ 64) %
                              2 ^ 64 / 4]'(by rw [h3_eq]; omega)).toNat]'(
                                by simp only [h3_eq]; omega)) =
                            BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0) := by
                          simp only [h3_eq, h0]; rfl
                        contradiction
                      have hl0_lv := reest_vals_ne0_lvl_le hbti hl0_lt' hne0
                      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hl0_lv
                      refine ⟨rfl, ?_⟩
                      have h0_idx :
                          ((cref.setWidth 64 + 3#64) * 4#64).toNat / 4 = cref.toNat + 3 := by
                        grind (instances := 0)
                      have h0_shr : ∀ x : BitVec 32, (x >>> 1).toNat = x.toNat / 2 :=
                        fun x => by grind (instances := 0)
                      have h0_sw : ∀ x : BitVec 32, (x.setWidth 64).toNat = x.toNat :=
                        fun x => by grind (instances := 0)
                      simp only [hcr3] at hl0_lv
                      simpa only [h0_idx, h0_shr, h0_sw] using hl0_lv
                  · ftactic => exact ⟨rfl, by grind (instances := 0)⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
