/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_unreason
public import LeanQbe.T.Examples.Kissat.Src.Vivify
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_unreason`
(`Proofs.Vivify.kissat_vivify_unreason`)
-/

set_option autoImplicit false
set_option framecalc.check true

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

private theorem unr_arrSet_carve (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivUnreasonArrs vs =
      (array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.reason vs.reason ⋆
        ArrSet h (vivUnreasonArrs.filter (· ∉ [.trail, .reason])) vs) := by
  have hc := ArrSet.carve (h := h) (as := vivUnreasonArrs) (vs := vs) [.trail, .reason]
    (by decide) vivUnreasonArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hc

private theorem unr_backtrackOk {h : FullHdr} {vs : ArrVals}
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat) (hcl : h.cur_level.toNat ≤ h.trail_end.toNat)
    (hlen : ArrLensOk h vivUnreasonArrs vs) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score 0#64 :=
  { cur_vars_le := hcv
    max_vars_lt := by unfold dimacsBound at hmv; omega
    trail_end_le := hte
    target_lvl_lt := fun hlt => by
      have h0 : (0#64).toNat = 0 := rfl
      have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hmv
      unfold dimacsBound at hmv_lt
      rw [h0] at hlt ⊢; omega
    vals_len := by
      change 2 * h.cur_vars.toNat ≤ (vs .values).length
      rw [hlen .values (by decide)]; exact Nat.mul_le_mul_left 2 hcv
    ptgt_len := by
      change h.cur_vars.toNat ≤ (vs .phases_target).length
      rw [hlen .phases_target (by decide)]; exact hcv
    pbst_len := by
      change h.cur_vars.toNat ≤ (vs .phases_best).length
      rw [hlen .phases_best (by decide)]; exact hcv
    fl_len := by
      change h.cur_vars.toNat ≤ (vs .flags).length
      rw [hlen .flags (by decide)]; exact hcv
    lvl_len := by
      change h.cur_vars.toNat ≤ (vs .level).length
      rw [hlen .level (by decide)]; exact hcv
    rsns_len := by
      change h.cur_vars.toNat ≤ (vs .reason).length
      rw [hlen .reason (by decide)]; exact hcv
    trl_len := by
      change h.cur_vars.toNat ≤ (vs .trail).length
      rw [hlen .trail (by decide)]; exact hcv
    tpos_len := by
      change h.cur_vars.toNat ≤ (vs .trail_pos).length
      rw [hlen .trail_pos (by decide)]; exact hcv
    qs_len := by
      change h.cur_vars.toNat ≤ (vs .q_stamp).length
      rw [hlen .q_stamp (by decide)]; exact hcv
    ftrl_len := by
      change h.max_vars.toNat + 1 ≤ (vs .frame_trail).length
      rw [hlen .frame_trail (by decide)]; exact Nat.le_refl _
    hp_len := by
      change h.cur_vars.toNat ≤ (vs .heap).length
      rw [hlen .heap (by decide)]; exact hcv
    ps_len := by
      change h.cur_vars.toNat ≤ (vs .pos).length
      rw [hlen .pos (by decide)]; exact hcv
    sc_len := by
      change h.cur_vars.toNat ≤ (vs .score).length
      rw [hlen .score (by decide)]; exact hcv }

private theorem unr_metaPres_of_backtrackHdrSet (h : FullHdr)
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    VivMetaPres h (backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' cl') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem unr_arrLensOk_of_backtrack {h h' : FullHdr} {vs : ArrVals}
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hcfg : h.CfgEq h') (hlen : ArrLensOk h vivUnreasonArrs vs)
    (hv : vals'.length = vs.values.length) (hpt : ptgt'.length = vs.phases_target.length)
    (hpb : pbst'.length = vs.phases_best.length) (hlv : lvl'.length = vs.level.length)
    (hrs : rsns'.length = vs.reason.length) (htrl : trl'.length = vs.trail.length)
    (htp : tpos'.length = vs.trail_pos.length) (hhp : hp'.length = vs.heap.length)
    (hps : ps'.length = vs.pos.length) :
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    ArrLensOk h' vivUnreasonArrs vs' := fun a ha => by
  rw [expectedArrLen_congr_hdr hcfg a]
  have ha0 := hlen a ha
  cases a with
  | values => exact hv.trans ha0
  | phases_target => exact hpt.trans ha0
  | phases_best => exact hpb.trans ha0
  | level => exact hlv.trans ha0
  | reason => exact hrs.trans ha0
  | trail => exact htrl.trans ha0
  | trail_pos => exact htp.trans ha0
  | heap => exact hhp.trans ha0
  | pos => exact hps.trans ha0
  | flags | frame_trail | q_stamp | score => exact ha0
  | _ => exact absurd ha (by decide)

private theorem unr_nonActive_of_backtrack {h h' : FullHdr} {vs : ArrVals}
    {hl' unass' qsi' qss' te' prop' : BitVec 64} {vals' ptgt' pbst' : List (BitVec 8)}
    {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hbt_inv : BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail)
    (hrsn0 : Level0RsnNone h vs) (hte_len : h.trail_end.toNat ≤ vs.trail.length)
    (hcl_pos : 0 < h.cur_level.toNat) (_ : h'.cur_level = 0#64)
    (hh_eq : h' = backtrackHdrSet h h'.target_assigned h'.best_assigned hl' unass' qsi' qss'
      te' prop' 0#64)
    (hpost : BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
      vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos 0#64 hl' unass' qsi' qss' te' prop'
      vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps') (cref : Nat) :
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    NonActiveReason h' vs' cref := by
  intro vs' idx hidx _ hrsn_ne _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv⟩ := hpost
  obtain ⟨_, hw_te, hw_trl, _, _, hw_rsns⟩ := hinv hbt_inv
  have hte'_eq : h'.trail_end = te' := by rw [hh_eq]; rfl
  have hte'_nat : idx < te'.toNat := hte'_eq ▸ hidx
  let kept := btKeptList 0 h.trail_end.toNat vs.level vs.trail vs.frame_trail
  have hte_eq : te'.toNat = kept.length := by simpa using hw_te
  have hidx_k : idx < kept.length := hte_eq ▸ hte'_nat
  let x := kept[idx]'hidx_k
  have htrl_nat : (trl'[idx]?.getD 0#32).toNat = x.toNat := by
    have h1 := hw_trl idx hte'_nat
    change (trl'[idx]?.getD 0#32).toNat = (kept[idx]?.getD 0#32).toNat at h1
    rw [List.getElem?_eq_getElem hidx_k, Option.getD_some] at h1
    exact h1
  have hmem_kept : x ∈ kept := List.getElem_mem _
  have hmem_take : ∃ k < h.trail_end.toNat,
      (vs.trail[k]?.getD 0#32).toNat = x.toNat ∧
      (vs.level[(vs.trail[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
    dsimp only [kept, btKeptList] at hmem_kept
    have hq_le : min (vs.frame_trail[1]?.getD 0#32).toNat h.trail_end.toNat ≤
        h.trail_end.toNat := Nat.min_le_right _ _
    have hq_eq : min (vs.frame_trail[1]?.getD 0#32).toNat h.trail_end.toNat =
        (vs.frame_trail[1]?.getD 0#32).toNat :=
      Nat.min_eq_left (hbt_inv.frame_trail_lt 1 hcl_pos)
    rcases List.mem_append.mp hmem_kept with hpre | hsuf
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hpre
      have hk_len : k < min (vs.frame_trail[1]?.getD 0#32).toNat h.trail_end.toNat := by
        rw [List.length_take] at hk; exact Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
      have hk_te : k < h.trail_end.toNat := Nat.lt_of_lt_of_le hk_len hq_le
      have hkl : k < vs.trail.length := Nat.lt_of_lt_of_le hk_te hte_len
      have htrl_eq : (vs.trail[k]?.getD 0#32).toNat = x.toNat := by
        rw [← hkeq, List.getElem_take, List.getElem?_eq_getElem hkl, Option.getD_some]
      have hlv0 : (vs.level[(vs.trail[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < 1 :=
        hbt_inv.frame_trail_before_lt 1 (Nat.le_refl _) hcl_pos k (hq_eq ▸ hk_len)
      exact ⟨k, hk_te, htrl_eq, by omega⟩
    · have hsuf' := List.mem_filter.mp hsuf
      obtain ⟨k0, hk0, hk0_eq⟩ := List.mem_iff_getElem.mp hsuf'.1
      have hdrop_len : ((vs.trail.take h.trail_end.toNat).drop
          (min (vs.frame_trail[1]?.getD 0#32).toNat h.trail_end.toNat)).length =
          h.trail_end.toNat - min (vs.frame_trail[1]?.getD 0#32).toNat h.trail_end.toNat := by
        rw [List.length_drop, List.length_take, Nat.min_eq_left hte_len]
      have hk0_lt : k0 < h.trail_end.toNat -
          min (vs.frame_trail[1]?.getD 0#32).toNat h.trail_end.toNat := hdrop_len ▸ hk0
      let k := min (vs.frame_trail[1]?.getD 0#32).toNat h.trail_end.toNat + k0
      have hk_te : k < h.trail_end.toNat := by omega
      have hkl : k < vs.trail.length := Nat.lt_of_lt_of_le hk_te hte_len
      have htrl_eq : (vs.trail[k]?.getD 0#32).toNat = x.toNat := by
        rw [← hk0_eq, List.getElem_drop, List.getElem_take,
          List.getElem?_eq_getElem hkl, Option.getD_some]
      have hdec := of_decide_eq_true hsuf'.2
      have hlv0 : (vs.level[(vs.trail[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
        have hk_elem : vs.trail[k]?.getD 0#32 = x := by
          rw [List.getElem?_eq_getElem hkl, Option.getD_some, ← hk0_eq, List.getElem_drop,
            List.getElem_take]
        rw [← hk_elem] at hdec; omega
      exact ⟨k, hk_te, htrl_eq, hlv0⟩
  obtain ⟨k, hk, htrl_eq, hlv0⟩ := hmem_take
  have hrs_k := hw_rsns k hk
  dsimp only at hrs_k
  have hle0 : (vs.level[(vs.trail[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ (0#64).toNat := by
    omega
  simp only [hle0, ↓reduceIte] at hrs_k
  have hrs_none : rsns'[(trl'[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    rw [htrl_nat, ← htrl_eq, hrs_k, hrsn0 k hk hlv0]
  exact absurd hrs_none hrsn_ne

/-- FrameCalc WP soundness proof for `kissat_vivify_unreason`. -/
public theorem kissat_vivify_unreason_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) :
    ∀ a m Q X, vivUnreasonSpec a m Q X →
      Func.wp Γ kissat_vivify_unreason_body a m Q X := by
  have hBtArr := backtrackArrSetSpec_of_spec vivUnreasonArrs_nodup (List.Subset.refl _) hBt
  rintro ⟨hp, cref, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hmv, hcv, hte, hcl, hlen0, hbt0, hrsn0, hm0, hQ⟩
  unfold dimacsBound at hmv
  have htrl_len : vs.trail.length = h.max_vars.toNat := hlen0 .trail (by decide)
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hlen0 .reason (by decide)
  unfold Func.wp kissat_vivify_unreason_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcl0 : h.cur_level = 0#64 := by assumption
        exact hQ h vs m0 (VivMetaPres.refl h) hlen0
          (nonActiveReason_of_level0 hcl0 hbt0.lvl_le hrsn0 cref.toNat) (Nat.le_refl _)
          (fun _ => ⟨rfl, rfl⟩) rfl (fun _ _ => rfl) (Or.inl ⟨rfl, rfl⟩) hm0
    · ftactic =>
        have hcl_ne0 : h.cur_level ≠ 0#64 := by assumption
        have hcl_pos : 0 < h.cur_level.toNat :=
          Classical.byContradiction fun h0 =>
            hcl_ne0 (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
        rw [unr_arrSet_carve] at hm0
        simp only [sep_assoc] at hm0
        refine wp_while_state_pure (ts := [i64]) (α := BitVec 64) (fun i => (i, ()))
          (fun i => h.trail_end.toNat - i.toNat)
          (fun i => i.toNat ≤ h.trail_end.toNat ∧
            ∀ idx < i.toNat,
              let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
              rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 → rsn.toNat ≠ cref.toNat) ?_ ?_
        · intro _ hLoop
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
        · intro _ i ⟨hi_le, hpre⟩ hLoop
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < h.trail_end.toNat := by assumption
                have hi_trl : i.toNat < vs.trail.length := by omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by grind (instances := 0)
                have hlit_lt := hbt0.trail_lits_lt i.toNat hi_lt
                rw [List.getElem?_eq_getElem hi_trl, Option.getD_some] at hlit_lt
                have hv_lt : (vs.trail[i.toNat]'hi_trl >>> 1#32).toNat < vs.reason.length := by
                  grind
                let rsn := vs.reason[(vs.trail[i.toNat]'hi_trl >>> 1#32).toNat]'hv_lt
                have hrsn_eq : rsn =
                    vs.reason[(vs.trail[i.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
                  have hdiv : (vs.trail[i.toNat]'hi_trl >>> 1#32).toNat =
                      (vs.trail[i.toNat]'hi_trl).toNat / 2 := by grind
                  rw [List.getElem?_eq_getElem hi_trl, Option.getD_some, ← hdiv,
                    List.getElem?_eq_getElem hv_lt, Option.getD_some]
                have hidx_norm : i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i.toNat := by omega
                have htrl_norm : ∀ h1,
                    vs.trail[i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'h1 =
                    vs.trail[i.toNat]'hi_trl := by
                  intro h1
                  apply Option.some.inj
                  rw [← List.getElem?_eq_getElem h1, ← List.getElem?_eq_getElem hi_trl, hidx_norm]
                have hrsn_norm : ∀ h1 h2,
                    vs.reason[(vs.trail[i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'h1 >>>
                      (1 : BitVec 32)).toNat]'h2 = rsn := by
                  intro h1 h2
                  apply Option.some.inj
                  rw [← List.getElem?_eq_getElem h2, htrl_norm h1,
                    show (1 : BitVec 32) = 1#32 from rfl]
                  dsimp only [rsn]
                  rw [List.getElem?_eq_getElem hv_lt]
                have hp1 : i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs.trail.length := by omega
                have hp2 :
                    (vs.trail[i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hp1 >>>
                      (1 : BitVec 32)).toNat < vs.reason.length := by
                  rw [htrl_norm hp1]; exact hv_lt
                have hrsn_lhs :
                    vs.reason[(vs.trail[i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hp1 >>>
                      (1 : BitVec 32)).toNat]'hp2 = rsn :=
                  hrsn_norm hp1 hp2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join0 (fun m' => m' = m0 ∧
                        (rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
                          rsn.toNat ≠ cref.toNat)) ?_ ?_
                    · rintro _ m' ⟨rfl, hstep⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hi1]; omega
                        · ftactic =>
                            refine ⟨by rw [hi1]; omega, fun idx hidx => ?_⟩
                            rw [hi1] at hidx
                            rcases (by omega : idx < i.toNat ∨ idx = i.toNat) with h1 | rfl
                            · exact hpre idx h1
                            · rw [← hrsn_eq]; exact hstep
                    · intro _ hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hm_back : (Eq (h.At hp) ⋆ ArrSet h vivUnreasonArrs vs ⋆ R) m0 := by
                              rw [unr_arrSet_carve]; simpa only [sep_assoc] using hm0
                            refine wp_call_of_spec _ _ (hBtArr _ m0 _ X ?_)
                            dsimp only [backtrackArrSetSpec, vals, Arg.val]
                            refine ⟨h, vs, R, unr_backtrackOk hmv hcv hte hcl hlen0, hm_back, ?_⟩
                            rw [show (0 : BitVec 64).toNat = 0 from rfl]
                            have hnotle : ¬ h.cur_level.toNat ≤ 0 := by omega
                            simp only [hnotle, ↓reduceIte]
                            intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl'
                              rsns' trl' tpos' hp' ps' m' hpost hm'
                            let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' 0#64
                            let vs' : ArrVals :=
                              { vs with
                                values := vals', phases_target := ptgt', phases_best := pbst',
                                level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
                                heap := hp', pos := ps' }
                            have hcl' : h'.cur_level = 0#64 := rfl
                            have hmpr := unr_metaPres_of_backtrackHdrSet h ta' ba' hl' unass' qsi'
                              qss' te' prop' 0#64
                            have hlen' := unr_arrLensOk_of_backtrack hmpr.cfg hlen0 hpost.2.2.1
                              hpost.1 hpost.2.1 hpost.2.2.2.1 hpost.2.2.2.2.1 hpost.2.2.2.2.2.1
                              hpost.2.2.2.2.2.2.1 hpost.2.2.2.2.2.2.2.1 hpost.2.2.2.2.2.2.2.2.1
                            have hna' := unr_nonActive_of_backtrack hbt0 hrsn0 (by omega) hcl_pos
                              hcl' rfl hpost cref.toNat
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hQ h' vs' m' hmpr hlen' hna'
                                  (by rw [hcl']; exact Nat.zero_le _)
                                  (fun h0 => absurd h0 hcl_ne0) rfl
                                  (fun a ha => by
                                    cases a <;> first | rfl | exact absurd (by decide) ha)
                                  (Or.inr ⟨hcl', hcl_pos, hpost, rfl⟩) hm'
                        · ftactic =>
                            refine ⟨rfl, fun _ _ heq => ?_⟩
                            exact absurd (hrsn_lhs.trans (BitVec.eq_of_toNat_eq heq))
                              (by assumption)
                        · ftactic =>
                            refine ⟨rfl, fun _ h0 _ => ?_⟩
                            exact absurd ((congrArg (· &&& 0x80000000#32) hrsn_lhs).trans h0)
                              (by assumption)
                        · ftactic =>
                            refine ⟨rfl, fun hne _ _ => ?_⟩
                            exact absurd (hrsn_lhs.symm.trans (by assumption)) hne
            · ftactic =>
                have hi_eq : i.toNat = h.trail_end.toNat := by omega
                have hm_back : (Eq (h.At hp) ⋆ ArrSet h vivUnreasonArrs vs ⋆ R) m0 := by
                  rw [unr_arrSet_carve]; simpa only [sep_assoc] using hm0
                exact hQ h vs m0 (VivMetaPres.refl h) hlen0
                  (fun idx hidx => hpre idx (hi_eq ▸ hidx)) (Nat.le_refl _)
                  (fun _ => ⟨rfl, rfl⟩) rfl (fun _ _ => rfl) (Or.inl ⟨rfl, rfl⟩) hm_back

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
