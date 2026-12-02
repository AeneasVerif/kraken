/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reuse_prefix
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_reuse_prefix`
(`Proofs.Vivify.kissat_vivify_reuse_prefix`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

private theorem reuse_backtrackOk {h : FullHdr} {vs : ArrVals} {tlvl : BitVec 64}
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat) (hcl : h.cur_level.toNat ≤ h.trail_end.toNat)
    (hlen : ArrLensOk h vivReusePrefixArrs vs) :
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

private theorem reuse_metaPres_bt (h : FullHdr)
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    VivMetaPres h (backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' cl') := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem reuse_arrLensOk_bt {h : FullHdr} {vs : ArrVals}
    {ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64}
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hlen : ArrLensOk h vivReusePrefixArrs vs)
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
    ArrLensOk h' vivReusePrefixArrs vs' := by
  intro h' vs'
  have hcfg : h.CfgEq h' := by cases h; rfl
  refine viv_arrLensOk_of_cfgEq hcfg (viv_arrLensOk_with_tag hlen fun a ha => ?_)
  cases a <;> first
    | exact hv | exact hpt | exact hpb | exact hlv | exact hr | exact htr | exact htp
    | exact hhp | exact hps | rfl | exact absurd ha (by decide)

private theorem reuse_same_post {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivReusePrefixArrs vs ⋆ R) m)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivMetaPres h h' → ArrLensOk h' vivReusePrefixArrs vs' →
      vs'.tmp_lits = vs.tmp_lits → vs'.frame_dec = vs.frame_dec → vs'.flags = vs.flags →
      vs'.frame_trail = vs.frame_trail →
      (∀ a, a ∉ vivReusePrefixArrs → vs' a = vs a) →
      h'.cur_level.toNat ≤ h.cur_level.toNat →
      ((h' = h ∧ vs' = vs) ∨
        ∃ tlvl : BitVec 64, tlvl.toNat < h.cur_level.toNat ∧
          BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason vs.trail
            vs.trail_pos vs.frame_trail vs.heap vs.pos tlvl h'.heap_len h'.unassigned
            h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated vs'.values
            vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail vs'.trail_pos
            vs'.heap vs'.pos ∧
          h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len h'.unassigned
            h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated tlvl) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivReusePrefixArrs vs' ⋆ R) m' → Q () m')
    (hlen : ArrLensOk h vivReusePrefixArrs vs) : Q () m :=
  hQ h vs m (VivMetaPres.refl h) hlen rfl rfl rfl rfl (fun _ _ => rfl) (Nat.le_refl _)
    (Or.inl ⟨rfl, rfl⟩) hm

private theorem reuse_carve_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ ArrSet h vivReusePrefixArrs vs ⋆ R) =
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
      ArrSet h (vivReusePrefixArrs.filter (· ∉
        [.tmp_lits, .frame_dec, .values, .level, .reason])) vs ⋆ R) := by
  have hc := ArrSet.carve (h := h) (as := vivReusePrefixArrs) (vs := vs)
    [.tmp_lits, .frame_dec, .values, .level, .reason] (by decide)
    vivReusePrefixArrs_nodup (by decide)
  rw [hc]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem reuse_uncarve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
      ArrSet h (vivReusePrefixArrs.filter (· ∉
        [.tmp_lits, .frame_dec, .values, .level, .reason])) vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivReusePrefixArrs vs ⋆ R) m :=
  (congrFun (reuse_carve_eq hp h vs R) m).mpr hm

/-- WP soundness proof for `kissat_vivify_reuse_prefix` against `vivReusePrefixSpec`. -/
public theorem kissat_vivify_reuse_prefix_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) :
    ∀ a m Q X, vivReusePrefixSpec a m Q X →
      Func.wp Γ kissat_vivify_reuse_prefix_body a m Q X := by
  rintro ⟨hp, cref, sz, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hcv, hte, hcl, hsz_le, hlen, hbti, htmp_lt, hm, hQ⟩
  have hBtArr := backtrackArrSetSpec_of_spec vivReusePrefixArrs_nodup
    (by decide : vivUnreasonArrs ⊆ vivReusePrefixArrs) hBt
  unfold dimacsBound at hmv
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hfd_len : vs.frame_dec.length = h.max_vars.toNat + 1 := hlen .frame_dec (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hrs_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  rw [reuse_carve_eq hp h vs R] at hm
  unfold Func.wp kissat_vivify_reuse_prefix_body
  sym =>
    fsteps_nogrp
    · ftactic => exact reuse_same_post (reuse_uncarve hm) hQ hlen
    · ftactic =>
        refine wp_while_break_state (brkTs := [i64, i32]) (lpTs := [i64, i32])
          (fun (keep_b, ib, ()) => (keep_b, ib, ()))
          (fun (keep_b, _ib, ()) mb => keep_b.toNat ≤ h.cur_level.toNat ∧ mb = m)
          (fun (keep, i, ()) => (keep, i, ()))
          (fun (_keep, i, ()) => sz.toNat - i.toNat)
          (fun (keep, i, ()) mp =>
            keep.toNat ≤ h.cur_level.toNat ∧ i.toNat ≤ sz.toNat ∧ mp = m)
          (fun _ (keep_b, _ib, ()) mb ⟨hkb_le, hmb⟩ => by
            subst mb; rw [Blocks.get_here]; dsimp only
            refine wp_while_state (ts := [i64, i32])
              (fun (kl, j, ()) => (kl, j, ())) (fun (_kl, j, ()) => sz.toNat - j.toNat)
              (fun (kl, j, ()) ml =>
                j.toNat ≤ sz.toNat ∧ kl.toNat ≤ h.cur_level.toNat ∧ ml = m)
              (fun _ hLoop2 => by
                sym =>
                  fsteps_nogrp
                  ftactic => exact hLoop2 (keep_b, 0#32, ()) m ⟨Nat.zero_le _, hkb_le, rfl⟩)
              (fun _ (kl, j, ()) ml ⟨hj_le, hkl_le, hml⟩ hLoop2 => by
                subst ml; rw [Blocks.get_here]; dsimp only
                refine wp_join0 (fun m2 => m2 = m)
                  (fun _ m2 hm2 => by
                    subst m2; rw [Blocks.get_here]
                    refine wp_join0 (fun m3 => Q () m3)
                      (fun _ m3 hq3 => by rw [Blocks.get_here]; exact hq3)
                      (fun _ hJret => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hkl_lt : kl.toNat < h.cur_level.toNat := by
                                grind (instances := 0)
                              refine wp_call_of_spec _ _
                                (hBtArr (hp, kl, ()) m _ X
                                  ⟨h, vs, R, reuse_backtrackOk hmv hcv hte hcl hlen,
                                    reuse_uncarve hm, ?_⟩)
                              dsimp only [Arg.val]
                              have hnot_le : ¬ h.cur_level.toNat ≤ kl.toNat := by omega
                              simp only [hnot_le, ↓reduceIte]
                              intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst'
                                lvl' rsns' trl' tpos' hp' ps' m1 hpost hm1
                              let h1 := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' kl
                              let vs1 : ArrVals :=
                                { vs with
                                  values := vals', phases_target := ptgt', phases_best := pbst',
                                  level := lvl', reason := rsns', trail := trl',
                                  trail_pos := tpos', heap := hp', pos := ps' }
                              have ⟨hpt', hpb', hvl', hll', hr', htr', htp', hhp', hps', _⟩ :=
                                hpost
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hQ h1 vs1 m1
                                    (reuse_metaPres_bt h ta' ba' hl' unass' qsi' qss' te' prop' kl)
                                    (reuse_arrLensOk_bt hlen hvl' hpt' hpb' hll' hr' htr' htp' hhp'
                                      hps')
                                    rfl rfl rfl rfl
                                    (fun a ha => by
                                      cases a <;> first | rfl | exact absurd (by decide) ha)
                                    (by
                                      have hcl1 : h1.cur_level = kl := by cases h; rfl
                                      rw [hcl1]; omega)
                                    (Or.inr ⟨kl, hkl_lt, hpost, by cases h; rfl⟩) hm1
                          · ftactic =>
                              exact reuse_same_post (reuse_uncarve hm) hQ hlen))
                  (fun _ hExit2 => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hj_lt : j.toNat < sz.toNat := by grind (instances := 0)
                          have hkl_pos : 0 < kl.toNat := by grind (instances := 0)
                          have hj_tmp : j.toNat < vs.tmp_lits.length := by omega
                          have hlt_l : (vs.tmp_lits[j.toNat]'hj_tmp).toNat <
                              2 * h.cur_vars.toNat := by
                            have h1 := htmp_lt j.toNat hj_lt
                            rwa [List.getElem?_eq_getElem hj_tmp, Option.getD_some] at h1
                          refine wp_join_group (ts := [i64])
                            (fun (kl', ()) mj => kl'.toNat ≤ h.cur_level.toNat ∧ mj = m)
                            (fun _ (kl', ()) mj ⟨hkl', hmj⟩ => by
                              subst mj; rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine hLoop2 (kl', j + 1#32, ()) m
                                    (by grind (instances := 0))
                                    ⟨by grind (instances := 0), hkl', rfl⟩)
                            (fun _ hJj => by
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_join_group (ts := [i64])
                                      (fun (kl', ()) mj =>
                                        kl'.toNat ≤ h.cur_level.toNat ∧ mj = m)
                                      (fun _ (kl', ()) mj ⟨hkl', hmj⟩ => by
                                        subst mj; rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact ⟨hkl', rfl⟩)
                                      (fun _ hJi => by
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact ⟨Nat.zero_le _, rfl⟩
                                          · ftactic =>
                                              refine wp_join_group (ts := [i64])
                                                (fun (kl', ()) mj =>
                                                  kl'.toNat ≤ h.cur_level.toNat ∧ mj = m)
                                                (fun _ (kl', ()) mj ⟨hkl', hmj⟩ => by
                                                  subst hmj; rw [Blocks.get_here]; dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => exact ⟨hkl', rfl⟩)
                                                (fun _ hJi2 => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact ⟨Nat.le_trans
                                                          (Nat.le_of_lt (by grind (instances := 0)))
                                                          hkl_le, rfl⟩
                                                    · ftactic => exact ⟨hkl_le, rfl⟩))
                                · ftactic => exact ⟨hkl_le, rfl⟩
                                · ftactic => exact ⟨hkl_le, rfl⟩)
                      · ftactic => exact rfl
                      · ftactic => exact rfl)))
          (fun B L (keep, i, ()) mp hB hL ⟨hkp_le, hi_le, hmp⟩ => by
            subst mp; rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hi_lt : i.toNat < sz.toNat := by grind (instances := 0)
                  have hkp_lt : keep.toNat < h.cur_level.toNat := by grind (instances := 0)
                  have hi_tmp : i.toNat < vs.tmp_lits.length := by omega
                  have hlt_l : (vs.tmp_lits[i.toNat]'hi_tmp).toNat <
                      2 * h.cur_vars.toNat := by
                    have h1 := htmp_lt i.toNat hi_lt
                    rwa [List.getElem?_eq_getElem hi_tmp, Option.getD_some] at h1
                  refine wp_join_group (ts := [i64])
                    (fun (keep', ()) mj => keep'.toNat ≤ h.cur_level.toNat ∧ mj = m)
                    (fun _ (keep', ()) mj ⟨hkp', hmj⟩ => by
                      subst mj; rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hL (keep', i + 1#32, ()) m (by grind (instances := 0))
                            ⟨hkp', by grind (instances := 0), rfl⟩)
                    (fun _ hJk => by
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨by grind (instances := 0), rfl⟩
                        · ftactic => exact ⟨hkp_le, rfl⟩
                        · ftactic => exact hB (keep, i, ()) m ⟨hkp_le, rfl⟩
                        · ftactic => exact hB (keep, i, ()) m ⟨hkp_le, rfl⟩)
              · ftactic => exact hB (keep, i, ()) m ⟨hkp_le, rfl⟩
              · ftactic => exact hB (keep, i, ()) m ⟨hkp_le, rfl⟩)
          (fun B L hB hL => by
            sym =>
              fsteps_nogrp
              ftactic => exact hL (0#64, 0#32, ()) m ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
