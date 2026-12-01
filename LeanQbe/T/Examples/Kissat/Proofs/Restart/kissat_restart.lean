/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_restart
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision_level
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_decision_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof of `kissat_restart` (`Proofs.Restart.kissat_restart`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Restart
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Restart

private theorem u32_setWidth64_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

private theorem mul8_div8_lt {x : BitVec 64} {n m : Nat}
    (hx : ¬ n ≤ x.toNat) (hn : n ≤ m) (hm : m < 2 ^ 30) :
    (x * 8#64).toNat / 8 < m := by
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
  omega

private theorem mul4_div4_lt {x : BitVec 64} {n m : Nat}
    (hx : ¬ n ≤ x.toNat) (hn : n ≤ m) (hm : m < 2 ^ 30) :
    (x * 4#64).toNat / 4 < m := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
  omega

private theorem restartHdr_restarts (h : FullHdr)
    (rt rn hl qi qs te pr cl ua ta ba : BitVec 64) :
    (restartHdr h rt rn hl qi qs te pr cl ua ta ba).restarts = rt := by
  cases h; rfl

private theorem restartHdr_rng (h : FullHdr)
    (rt rn hl qi qs te pr cl ua ta ba : BitVec 64) :
    (restartHdr h rt rn hl qi qs te pr cl ua ta ba).rng_state = rn := by
  cases h; rfl

/-- Framed soundness proof of `kissat_restart` against `restartSpecWith`. -/
public theorem kissat_restart_wp_framed
    (PHdrR PHdrN : FullHdr → FullHdr → Prop) (PVsR PVsN : ArrVals → ArrVals → Prop)
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (hSetRestarts : ∀ hp h vs F v, HInv hp h vs F → HInv hp (h.set_restarts v) vs F)
    (hNextRefl : ∀ h, PHdrN h h) (hNextVsRefl : ∀ vs, PVsN vs vs)
    (hOut : ∀ h h2 h3 h4 vs vs2 vs3 vs4 F0 F_cur reuse,
      let h1 := h.set_restarts (h.restarts + 1#64)
      CoreHdrEq h1 h2 → PHdrR h1 h2 → CoreArrsEq vs vs2 → PVsR vs vs2 →
      GuPrefixPres vs.glue_used vs2.glue_used →
      CoreHdrEq h2 h3 → PHdrN h2 h3 → CoreArrsEq vs2 vs3 → PVsN vs2 vs3 →
      BacktrackPost F0 F_cur h3 h4 vs3 vs4 reuse → POut h vs h4 vs4)
    (Γ : Env)
    (hRandLvl : Γ.Has "kissat_next_random_decision_level" (rsRandLvlSpecWith PHdrR PVsR HInv))
    (hNextDec : Γ.Has "kissat_next_decision_variable" (rsNextDecSpecWith PHdrN PVsN HInv))
    (hBack : Γ.Has "kissat_backtrack" (rsBackSpecWith HInv)) :
    ∀ xs m Q X, restartSpecWith POut HInv xs m Q X → Func.wp Γ kissat_restart_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, F, R, hb, hlen, hw, hInv, hm, hQ⟩
  unfold Func.wp kissat_restart_body
  let h1 := h.set_restarts (h.restarts + 1#64)
  have hc1 : h.CfgEq h1 := rfl
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgl : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hcv_max : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have hmax_lt := hb.max_vars_lt
  sym =>
    fsteps_nogrp
    ftactic => (
      c0_hcall hRandLvl
      have hrand_ok : RandecOk h1 vs :=
        ⟨Nat.lt_of_le_of_lt hb.cur_vars_le (Nat.lt_trans hmax_lt (by decide)),
         by change 2 * h.cur_vars.toNat ≤ vs.values.length; omega,
         by change h.cur_vars.toNat ≤ vs.flags.length; omega, hgl⟩
      refine ⟨h1, vs, F, R, hrand_ok, fun a ha => by
          rw [expectedArrLen_congr_hdr hc1 a]; exact hlen a ha,
        hSetRestarts hp h vs F (h.restarts + 1#64) hInv, ?_, ?_⟩
      · rw [← ArrSet.congr_hdr hc1]
        framecalc
      intro h2 vs2 ch0 F2 m1 h12_core h2_ph hlen2 h12_arrs h2_vp hgu2_pre hrand1 hInv2 hm2_full
      have h02_core : CoreHdrEq h h2 := (CoreHdrEq.set_restarts h _).trans h12_core
      have hgl2 : vs2.glue_used.length = 64 := hlen2 .glue_used (by decide)
      let NvInv : BitVec 64 → Mem 64 → Prop := fun nv m3 =>
        ∃ (h3 : FullHdr) (vs3 : ArrVals) (F3 : Mem 64 → Prop),
          CoreHdrEq h2 h3 ∧ PHdrN h2 h3 ∧ ArrLensOk h3 restartArrs vs3 ∧
          CoreArrsEq vs2 vs3 ∧ PVsN vs2 vs3 ∧
          (nv = 0xFFFFFFFFFFFFFFFF#64 ∨ nv.toNat < h.cur_vars.toNat) ∧ HInv hp h3 vs3 F3 ∧
          (Eq (h3.At hp) ⋆ ArrSet h3 restartArrs vs3 ⋆ F3 ⋆ R) m3
      sym =>
        fsteps_nogrp
        ftactic => (
          refine wp_join_state (ts := [i64]) (fun c : BitVec 64 => (c, ())) NvInv ?_ ?_
          · intro Jnv nv m3 ⟨h3, vs3, F3, h23_core, h3_ph, hlen3, h23_arrs, h3_vp,
              hnv_bd, hInv3, hm3'⟩
            rw [Blocks.get_here]
            have h03_core : CoreHdrEq h h3 := h02_core.trans h23_core
            have hvs03_core : CoreArrsEq vs vs3 := h12_arrs.trans h23_arrs
            have hb3 : DenseHdrBounds h3 := denseHdrBounds_congr_scratch hb h03_core.cfg
              h03_core.cur_vars h03_core.arena_len h03_core.wlen h03_core.trail_end
              h03_core.propagated
            have hw3 : CoreWitnessInv F0 F_cur h3 vs3 := coreWitness_congr_scratch hw
              h03_core.cur_vars h03_core.arena_len h03_core.wlen h03_core.dense_mode
              h03_core.cur_level h03_core.trail_end h03_core.inconsistent hvs03_core.values
              hvs03_core.level hvs03_core.reason hvs03_core.trail hvs03_core.trail_pos
              hvs03_core.frame_trail hvs03_core.arena hvs03_core.watch_vec hvs03_core.watch_stk
            have hm3_sep := hm3'
            simp only [restartArrs, ArrSet, ArrSet.sepL, List.map, arrAtom] at hm3_sep
            let ReuseInv : BitVec 64 → Mem 64 → Prop := fun reuse m' =>
              reuse.toNat ≤ h3.cur_level.toNat ∧ m' = m3
            sym =>
              fsteps_nogrp
              ftactic => (
                refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
                  ReuseInv ?_ ?_
                · intro Jbt reuse m4 ⟨hre_le, hm4⟩
                  subst m4
                  rw [Blocks.get_here]
                  clear hm3_sep
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                      c0_hcall hBack
                      have hbok : BacktrackOk F0 F_cur h3 vs3 reuse :=
                        ⟨hb3, fun a ha => hlen3 a (backtrackArrays_sub_restart ha), hw3, hre_le⟩
                      refine ⟨F0, F_cur, h3, vs3, F3, R, hbok, hInv3, hm3', ?_⟩
                      intro h4 vs4 m5 hbp hInv4 hm5
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          have hlen4 : ArrLensOk h4 restartArrs vs4 := fun a ha => by
                            by_cases hb_mem : a ∈ backtrackArrays
                            · exact hbp.lens_ok a hb_mem
                            · rw [hbp.unowned_eq a hb_mem,
                                expectedArrLen_congr_hdr (by rw [hbp.hdr_eq])]
                              exact hlen3 a ha
                          have hcl_le : h4.cur_level.toNat ≤ h.cur_level.toNat := by
                            have := hbp.cur_level_eq
                            rw [h03_core.cur_level] at this
                            omega
                          exact hQ h4 vs4 F3 m5 ⟨hbp.bounds, hlen4, hbp.witness, hcl_le⟩
                            (hOut h h2 h3 h4 vs vs2 vs3 vs4 F0 F_cur reuse
                              h12_core h2_ph h12_arrs h2_vp hgu2_pre
                              h23_core h3_ph h23_arrs h3_vp hbp)
                            hInv4 hm5))
                · intro Jbt hJbt
                  clear hm3'
                  sym =>
                    fsteps_nogrp
                    · ftactic => (
                        have h3_cv : h3.cur_vars = h.cur_vars := h03_core.cur_vars
                        have hnv_lt : nv.toNat < h.cur_vars.toNat := by
                          rw [← h3_cv]; exact by assumption
                        have hmv3 : h3.max_vars = h.max_vars :=
                          congrArg FullHdrCfg.max_vars h03_core.cfg
                        have hcv_u30 : h.cur_vars.toNat < 2 ^ 30 :=
                          Nat.lt_of_le_of_lt hb.cur_vars_le
                            (Nat.lt_trans hb.max_vars_lt (by decide))
                        have hcl_le : h3.cur_level.toNat ≤ h3.trail_end.toNat := hw3.cur_level_le
                        have hte_le : h3.trail_end.toNat ≤ h3.cur_vars.toNat := hb3.trail_end_le
                        have hcl_u30 : h3.cur_level.toNat < 2 ^ 30 := by
                          rw [h3_cv] at hte_le; omega
                        have hfd_len : vs3.frame_dec.length = h.max_vars.toNat + 1 := by
                          have h1 := hlen3 .frame_dec (by decide)
                          change vs3.frame_dec.length = h3.max_vars.toNat + 1 at h1
                          rw [hmv3] at h1; exact h1
                        have hsc_len : vs3.score.length = h.max_vars.toNat := by
                          have h1 := hlen3 .score (by decide)
                          change vs3.score.length = h3.max_vars.toNat at h1
                          rw [hmv3] at h1; exact h1
                        have hqs_len : vs3.q_stamp.length = h.max_vars.toNat := by
                          have h1 := hlen3 .q_stamp (by decide)
                          change vs3.q_stamp.length = h3.max_vars.toNat at h1
                          rw [hmv3] at h1; exact h1
                        have hnv_sc : (nv * 8#64).toNat / 8 < vs3.score.length := by
                          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                            Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
                          omega
                        have hnv_qs : (nv * 4#64).toNat / 4 < vs3.q_stamp.length := by
                          rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
                            Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
                          omega
                        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
                          ReuseInv ?_ ?_
                        · intro Jst r m_s h_s
                          rw [Blocks.get_here]
                          exact hJbt r m_s h_s
                        · intro Jst hJst
                          sym =>
                            fsteps_nogrp
                            · ftactic => (
                                refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
                                  ReuseInv ?_ ?_
                                · intro Jbr r m_br h_br
                                  rw [Blocks.get_here]
                                  exact hJst r m_br h_br
                                · intro Jbr hJbr
                                  refine wp_while_state (ts := [i64])
                                    (fun r : BitVec 64 => (r, ()))
                                    (fun r => h3.cur_level.toNat - r.toNat) ReuseInv ?_ ?_
                                  · intro L1 hL1
                                    exact hL1 0#64 m3 ⟨by simp, rfl⟩
                                  · intro L1 r m3' ⟨hr_le, hm3_eq⟩ ih
                                    subst hm3_eq
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨hr_le, rfl⟩
                                      · ftactic => exact ⟨hr_le, rfl⟩
                                      · ftactic => (
                                          have hr_lt : r.toNat < h3.cur_level.toNat := by assumption
                                          have hr1_eq : (r + 1).toNat = r.toNat + 1 :=
                                            bv64_add1_toNat (by omega)
                                          rw [hr1_eq]
                                          omega)
                                      · ftactic => (
                                          have hr_lt : r.toNat < h3.cur_level.toNat := by assumption
                                          have hr1_eq : (r + 1).toNat = r.toNat + 1 :=
                                            bv64_add1_toNat (by omega)
                                          exact ⟨by rw [hr1_eq]; omega, rfl⟩)
                                      · ftactic => exact ⟨hr_le, rfl⟩)
                            · ftactic => (
                                refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
                                  ReuseInv ?_ ?_
                                · intro Jbr r m_br h_br
                                  rw [Blocks.get_here]
                                  exact hJst r m_br h_br
                                · intro Jbr hJbr
                                  refine wp_while_state (ts := [i64])
                                    (fun r : BitVec 64 => (r, ()))
                                    (fun r => h3.cur_level.toNat - r.toNat) ReuseInv ?_ ?_
                                  · intro L2 hL2
                                    exact hL2 0#64 m3 ⟨by simp, rfl⟩
                                  · intro L2 r m3' ⟨hr_le, hm3_eq⟩ ih
                                    subst hm3_eq
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨hr_le, rfl⟩
                                      · ftactic => exact ⟨hr_le, rfl⟩
                                      · ftactic => (
                                          have hr_lt : r.toNat < h3.cur_level.toNat := by assumption
                                          have hr1_eq : (r + 1).toNat = r.toNat + 1 :=
                                            bv64_add1_toNat (by omega)
                                          rw [hr1_eq]
                                          omega)
                                      · ftactic => (
                                          have hr_lt : r.toNat < h3.cur_level.toNat := by assumption
                                          have hr1_eq : (r + 1).toNat = r.toNat + 1 :=
                                            bv64_add1_toNat (by omega)
                                          exact ⟨by rw [hr1_eq]; omega, rfl⟩)
                                      · ftactic => exact ⟨hr_le, rfl⟩))
                    · ftactic => exact ⟨by simp, rfl⟩
                    · ftactic => exact ⟨by simp, rfl⟩)
          · intro Jnv hJnv
            sym =>
              fsteps_nogrp
              · ftactic => (
                  have hmv2 : h2.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars h02_core.cfg
                  have hcv2 : h2.cur_vars = h.cur_vars := h02_core.cur_vars
                  have hnext_ok : NextDecVarOk h2 vs2 :=
                    { cur_vars_lt := by
                        rw [hcv2]
                        exact Nat.lt_of_le_of_lt hb.cur_vars_le (Nat.lt_trans hmax_lt (by decide))
                      values_le := by
                        have hle := hlen2 .values (by decide)
                        change vs2.values.length = 2 * h2.max_vars.toNat at hle
                        rw [hcv2, hle, hmv2]; omega
                      flags_le := by
                        have hle := hlen2 .flags (by decide)
                        change vs2.flags.length = h2.max_vars.toNat at hle
                        rw [hcv2, hle, hmv2]; exact hcv_max
                      heap_le := by
                        have hle := hlen2 .heap (by decide)
                        change vs2.heap.length = h2.max_vars.toNat at hle
                        rw [hcv2, hle, hmv2]; exact hcv_max
                      pos_le := by
                        have hle := hlen2 .pos (by decide)
                        change vs2.pos.length = h2.max_vars.toNat at hle
                        rw [hcv2, hle, hmv2]; exact hcv_max
                      score_le := by
                        have hle := hlen2 .score (by decide)
                        change vs2.score.length = h2.max_vars.toNat at hle
                        rw [hcv2, hle, hmv2]; exact hcv_max
                      q_prev_le := by
                        have hle := hlen2 .q_prev (by decide)
                        change vs2.q_prev.length = h2.max_vars.toNat at hle
                        rw [hcv2, hle, hmv2]; exact hcv_max
                      q_stamp_le := by
                        have hle := hlen2 .q_stamp (by decide)
                        change vs2.q_stamp.length = h2.max_vars.toNat at hle
                        rw [hcv2, hle, hmv2]; exact hcv_max }
                  c0_hcall hNextDec
                  refine ⟨h2, vs2, F2, R, hnext_ok, hlen2, hInv2, hm2_full, ?_⟩
                  intro h3 vs3 nv3 F3 m2 h23_core h3_ph hlen3 h23_arrs h3_vp hnv3 hInv3 hm3_full
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨h3, vs3, F3, h23_core, h3_ph, hlen3, h23_arrs, h3_vp,
                      Or.imp id (fun h => hcv2 ▸ h.1) hnv3, hInv3, hm3_full⟩)
              · ftactic => (
                  refine ⟨h2, vs2, F2, CoreHdrEq.refl h2, hNextRefl h2, hlen2, CoreArrsEq.refl vs2,
                    hNextVsRefl vs2, ?_, hInv2, hm2_full⟩
                  right
                  rcases hrand1 with rfl | ⟨hlt, _, _⟩
                  · exact absurd rfl (by assumption)
                  · exact hlt)))

/-- Soundness proof of `kissat_restart` against `restartSpec`. -/
public theorem kissat_restart_wp (Γ : Env)
    (hRandLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec)
    (hNextDec : Γ.Has "kissat_next_decision_variable" nextDecVarSpec)
    (hBack : Γ.Has "kissat_backtrack" backtrackSpec) :
    ∀ xs m Q X, restartSpec xs m Q X → Func.wp Γ kissat_restart_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hm, hQ⟩
  refine kissat_restart_wp_framed
    (fun h h' => ∃ rng', h' = h.set_rng_state rng')
    (fun h h' => ∃ hl' qsi' qss', h' = nextDecVarHdr h hl' qsi' qss')
    (fun vs vs' => ∃ gu', vs' = { vs with glue_used := gu' })
    (fun vs vs' => ∃ hp' ps', vs' = { vs with heap := hp', pos := ps' } ∧
      hp'.length = vs.heap.length ∧ ps'.length = vs.pos.length)
    RestartSmallOut (fun _ _ _ F => F = emp)
    (fun _ _ _ _ _ rfl => rfl)
    (fun h => ⟨h.heap_len, h.q_search_idx, h.q_search_stamp, (nextDecVarHdr_self h).symm⟩)
    (fun vs => ⟨vs.heap, vs.pos, by cases vs; rfl, rfl, rfl⟩)
    (fun h h2 h3 h4 vs vs2 vs3 vs4 F0 F_cur reuse _ h2_ph _ h2_vp hgu2
        _ h3_ph _ h3_vp hbp => ?_)
    Γ (rsRandLvl_of_small hRandLvl) (rsNextDec_of_small hNextDec) (rsBack_of_small hBack)
    (hp, ()) m Q X ⟨F0, F_cur, h, vs, emp, R, hb, hlen, hw, rfl, by framecalc, ?_⟩
  · rcases h2_ph with ⟨rng2, rfl⟩
    rcases h2_vp with ⟨gu2, rfl⟩
    rcases h3_ph with ⟨hl3, qsi3, qss3, rfl⟩
    rcases h3_vp with ⟨hp3, ps3, rfl, _, _⟩
    have h4_eq : h4 = restartHdr h (h.restarts + 1#64) rng2 h4.heap_len h4.q_search_idx
        h4.q_search_stamp h4.trail_end h4.propagated h4.cur_level h4.unassigned
        h4.target_assigned h4.best_assigned := by
      rw [hbp.hdr_eq]
      exact restartHdr_after_backtrack h (h.restarts + 1#64) rng2 hl3 qsi3 qss3
        h4.heap_len h4.q_search_idx h4.q_search_stamp h4.trail_end h4.propagated h4.cur_level
        h4.unassigned h4.target_assigned h4.best_assigned
    have hrt : h4.restarts = h.restarts + 1#64 := by
      rw [h4_eq]; exact restartHdr_restarts ..
    have hrng : h4.rng_state = rng2 := by
      rw [h4_eq]; exact restartHdr_rng ..
    have hgu_eq : vs4.glue_used = gu2 := by
      change vs4.get .glue_used = gu2
      rw [hbp.unowned_eq .glue_used (by decide)]; rfl
    refine ⟨?_, fun a ha => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hgu_eq ▸ hgu2⟩
    · rw [hrt, hrng]; exact h4_eq
    · rw [hbp.unowned_eq a (fun hm => ha (backtrackArrays_sub_restart hm))]
      cases a <;> first | exact absurd ha (by decide) | rfl
    · rw [hbp.ro_eq.1]
    · rw [hbp.ro_eq.2.1]
    · change vs4.get .frame_dec = vs.get .frame_dec
      rw [hbp.unowned_eq .frame_dec (by decide)]; rfl
    · rw [hbp.ro_eq.2.2.1]
    · change vs4.get .q_prev = vs.get .q_prev
      rw [hbp.unowned_eq .q_prev (by decide)]; rfl
    · rw [hbp.ro_eq.2.2.2]
  · intro h' vs' F' m' hrp ⟨hh', hunowned, hro, hgu⟩ rfl hm'
    exact hQ h' vs' m' ⟨hh', hrp.bounds, hrp.lens_ok, hunowned, hro, hgu, hrp.witness,
      hrp.cur_level_le⟩ (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Restart
