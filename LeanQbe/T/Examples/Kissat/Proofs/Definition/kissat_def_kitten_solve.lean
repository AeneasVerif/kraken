/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2SolvePhases
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_solve`
(`Proofs.Definition.kissat_def_kitten_solve`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

private theorem hdr_set_fuel_self (h : FullHdr) : h.set_fuel h.fuel = h := by
  cases h; rfl

private theorem hdr_set_fuel_set_fuel (h : FullHdr) (fl1 fl2 : BitVec 64) :
    (h.set_fuel fl1).set_fuel fl2 = h.set_fuel fl2 := by
  cases h; rfl

@[reducible] private def solveGetAt {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (i : Nat) (hi : i < n) : BitVec 32 :=
  xs[i]'(hlen ▸ hi)

/-- Combined `FidSolveInv` + semantic helper for setting `fkhTickLim` then
`fkhTicks = 0` at level 0. -/
private theorem solve_step_set_ticks {h : FullHdr} {hp : BitVec 64} {Fr R : Mem 64 → Prop}
    {scr0 scr1 pk1 pk2 : List (BitVec 32)} {mv nc0 : Nat} {tick_lim : BitVec 32} {m : Mem 64}
    (hk : FidSolveInv scr0 mv nc0 scr1)
    (hsem1 : DefK6Inv scr0 →
      DefK6Inv scr1 ∧ DefK6OrigPres scr0 scr1 ∧ scr1[fkhLvl]?.getD 0#32 = 0#32)
    (ha : pk1 = scr1.set 4205 tick_lim) (hb : pk2 = pk1.set 4204 0#32)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk2 ⋆ (Fr ⋆ R))) m) :
    FidSolveInv scr0 mv nc0 pk2 ∧
      (DefK6Inv scr0 →
        DefK6Inv pk2 ∧ DefK6OrigPres scr0 pk2 ∧ pk2[fkhLvl]?.getD 0#32 = 0#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk2 ⋆ Fr ⋆ R) m := by
  have hk1 := fidSolveInv_set hk 4205 tick_lim (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hst := solve_step_set (hk := ha ▸ hk1) (idx := 4204) (by decide) (by decide)
    (by decide) (by decide) (by decide) hb hm
  refine ⟨hst.1, fun hinv0 => ?_, hst.2⟩
  have ⟨hinv1, horig1, hlvl1⟩ := hsem1 hinv0
  subst ha hb
  have ⟨hinva, horiga⟩ := dk6_inv_of_set_solve_hdr (idx := 4205) (val := tick_lim)
    (Or.inr (Or.inr rfl)) hinv1
  have ⟨hinvb, horigb⟩ := dk6_inv_of_set_solve_hdr (idx := 4204) (val := 0#32)
    (Or.inr (Or.inl rfl)) hinva
  refine ⟨hinvb, dk6_origPres_trans horig1 (dk6_origPres_trans horiga horigb), ?_⟩
  rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
  exact hlvl1

/-- Combined `FidSolveInv` + semantic helper for recording a level-0 conflict into `fkhIncons`. -/
private theorem solve_step_set_incons {h : FullHdr} {hp : BitVec 64} {Fr R : Mem 64 → Prop}
    {scr0 scra pk : List (BitVec 32)} {mv nc0 : Nat} {cid : BitVec 32} {m : Mem 64}
    (hk : FidSolveInv scr0 mv nc0 scra) (hpk : pk = scra.set 4199 cid)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ (Fr ⋆ R))) m)
    (hsem : DefK6Inv scr0 →
      DefK6Inv scra ∧ DefK6OrigPres scr0 scra ∧ scra[fkhLvl]?.getD 0#32 = 0#32 ∧
      cid ≠ 0xFFFFFFFF#32 ∧ cid.toNat < (scra[fkhNc]?.getD 0#32).toNat ∧
      ∀ k < dk6Sz scra cid.toNat,
        ∃ i < (scra[fkhTrlEnd]?.getD 0#32).toNat,
          (scra[4224 + 5 * (scra[fkhMaxV]?.getD 0#32).toNat + i]?.getD 0#32).toNat =
            dk6Lit scra cid.toNat k ^^^ 1) :
    FidSolveInv scr0 mv nc0 pk ∧
      (DefK6Inv scr0 → DefK6Inv pk ∧ DefK6OrigPres scr0 pk ∧
        (20#64 = 20#64 → pk[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ Fr ⋆ R) m := by
  have hst := solve_step_set hk (idx := 4199) (by decide) (by decide)
    (by decide) (by decide) (by decide) hpk hm
  refine ⟨hst.1, fun hinv0 => ?_, hst.2⟩
  have ⟨hinva, horiga, hlvl0, hne, hlt, hfals⟩ := hsem hinv0
  subst hpk
  have h1 := dk6_inv_of_set_incons_lvl0 hinva hlvl0 hne hlt hfals
  exact ⟨h1.1, dk6_origPres_trans horiga h1.2.1, fun _ => h1.2.2⟩

/-- Frame-parametric FrameCalc WP proof for `kissat_def_kitten_solve`. -/
public theorem kissat_def_kitten_solve_wp_framed (Γ : Env) (P : SolveFrame)
    (hP_fuel : ∀ hp h len Fr fl, P hp h len Fr → P hp (h.set_fuel fl) len Fr)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (defKittenBacktrackSpecWith P))
    (hAsgn : Γ.Has "kissat_def_kitten_assign" (defKittenAssignSpecWith P))
    (hProp : Γ.Has "kissat_def_kitten_propagate" (defKittenPropagateSpecWith P))
    (hAna : Γ.Has "kissat_def_kitten_analyze" (defKittenAnalyzeSpecWith P)) :
    ∀ a m Q X, defKittenSolveSpecWith P a m Q X →
      Func.wp Γ kissat_def_kitten_solve_body a m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨h, scr0, Fr, R, hP0, hok0, hnc0, hm0, hQ⟩
  have hmv_lo := fidK6BufOk_mv_lo hok0
  have hmv_hi := fidK6BufOk_mv_hi hok0
  have hfit := fidK6BufOk_fit hok0
  have hmin := fidK6BufOk_min_len hok0
  have hlt_cap := fidK6BufOk_len_lt hok0
  have h4214 : 4214 < scr0.length := by unfold fidK6MinLen at hmin; omega
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = scr0[4214]'h4214 := fa2_list_getElem?_getD_eq h4214
  let mv := scr0[4214]'h4214
  have hmv_lo' : 256 ≤ mv.toNat := by simpa only [hmv_eq] using hmv_lo
  have hmv_hi' : mv.toNat ≤ 8192 := by simpa only [hmv_eq] using hmv_hi
  have hinv0 := fidSolveInv_refl hok0 hnc0
  have hfin : ∀ (r : BitVec 64) (fl : BitVec 64) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrf →
      fl.toNat ≤ h.fuel.toNat →
      (DefK6Inv scr0 → DefK6Inv scrf ∧ DefK6OrigPres scr0 scrf ∧
        (r = 20#64 → scrf[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) →
      (Eq ((h.set_fuel fl).At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ Fr ⋆ R) mf →
      Q (r, ()) mf := fun r fl scrf mf hkf hfl hsemf hmf =>
    hQ r scrf fl mf hkf.1 hkf.2.1 hkf.2.2.1 hkf.2.2.2.1 hkf.2.2.2.2.1
      hkf.2.2.2.2.2.1 hkf.2.2.2.2.2.2.1 hkf.2.2.2.2.2.2.2 hfl hsemf hmf
  have hfin0 : ∀ (r : BitVec 64) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrf →
      (DefK6Inv scr0 → DefK6Inv scrf ∧ DefK6OrigPres scr0 scrf ∧
        (r = 20#64 → scrf[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ Fr ⋆ R) mf →
      Q (r, ()) mf := fun r scrf mf hkf hsemf hmf =>
    hfin r h.fuel scrf mf hkf (Nat.le_refl _) hsemf (by rwa [hdr_set_fuel_self])
  unfold Func.wp kissat_def_kitten_solve_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine solve_call_backtrack hBt hP0 hinv0 hm0 ?_
      intro scr1 m1 hinv1 hsem1_raw hm1
      have hsem1 : DefK6Inv scr0 →
          DefK6Inv scr1 ∧ DefK6OrigPres scr0 scr1 ∧ scr1[fkhLvl]?.getD 0#32 = 0#32 :=
        hsem1_raw rfl
      have hl1 : scr1.length = scr0.length := hinv1.2.1
      sym =>
        fsteps_nogrp
        · ftactic =>
          refine hfin0 20#64 scr1 m1 hinv1 (fun hinv0 => ?_) hm1
          have ⟨h1, h2, _⟩ := hsem1 hinv0
          refine ⟨h1, h2, fun _ => ?_⟩
          have hinc_eq : scr1[fkhIncons]?.getD 0xFFFFFFFF#32 = scr1[4199]'(by omega) := by
            unfold fkhIncons; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hinc_eq]; assumption
        · ftactic =>
          have hst := solve_step_set_ticks hinv1 hsem1
            (by assumption) (by assumption) (by assumption)
          exact hfin0 0#64 _ _ hst.1 (fun hinv0 =>
            let ⟨h1, h2, _⟩ := hst.2.1 hinv0; ⟨h1, h2, fun h => by cases h⟩) hst.2.2
        · ftactic =>
          have hst := solve_step_set_ticks hinv1 hsem1
            (by assumption) (by assumption) (by assumption)
          exact hfin0 0#64 _ _ hst.1 (fun hinv0 =>
            let ⟨h1, h2, _⟩ := hst.2.1 hinv0; ⟨h1, h2, fun h => by cases h⟩) hst.2.2
        · ftactic =>
          have hst := solve_step_set_ticks hinv1 hsem1
            (by assumption) (by assumption) (by assumption)
          exact hfin0 0#64 _ _ hst.1 (fun hinv0 =>
            let ⟨h1, h2, _⟩ := hst.2.1 hinv0; ⟨h1, h2, fun h => by cases h⟩) hst.2.2
        · ftactic =>
          have hst := solve_step_set_ticks hinv1 hsem1
            (by assumption) (by assumption) (by assumption)
          have hl2 := hst.1.2.1
          let nv := solveGetAt hl2 4192 (by omega)
          let nc := solveGetAt hl2 4193 (by omega)
          let acap := solveGetAt hl2 4207 (by omega)
          let nuni := solveGetAt hl2 4211 (by omega)
          have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := by
            rw [← hst.1.2.2.2.2.2.2.2]; exact fa2_list_getElem?_getD_eq _
          have hshl2 : (mv <<< 2#32).toNat = 4 * mv.toNat := fa2_bv32_shl2_toNat (by omega)
          have hshl1 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa2_bv32_shl1_toNat (by omega)
          have hnv_le : nv.toNat ≤ mv.toNat := by
            have : ¬ mv.toNat < nv.toNat := by assumption
            omega
          have hnc_le : nc.toNat ≤ 4 * mv.toNat := by
            have : ¬ (mv <<< 2#32).toNat < nc.toNat := by assumption
            omega
          have hnuni_le : nuni.toNat ≤ 2 * mv.toNat := by
            have : ¬ (mv <<< 1#32).toNat < nuni.toNat := by assumption
            omega
          have hfit2 : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length := by
            have hf := hst.1.1.2.2.1
            have hmv2 := hst.1.2.2.2.2.1
            have hac2 := fa2_list_getElem?_getD_eq (hl2 ▸ (by omega : 4207 < scr0.length))
            change _[fkhAcap]?.getD 0#32 = acap at hac2
            rw [hmv2, hmv_eq, hac2, hl2] at hf; exact hf
          refine solve_unit_loop_wp hAsgn hP0 hmv_eq hnv_eq hmv_lo' hmv_hi' hnv_le hnc_le hnuni_le
            hfit2 hlt_cap
            (by rw [fa2_list_getElem?_getD_eq (hl2 ▸ (by omega : 4211 < scr0.length))]
                exact Nat.le_refl _)
            (List.getElem?_eq_getElem (hl2 ▸ (by omega : 4207 < scr0.length)))
            hst.1 hst.2.1 hst.2.2 hfin0 ?_
          intro scr3 m3 hinv3 hsem3 hm3
          refine solve_call_propagate hProp hP0 hinv3 hm3 ?_
          intro confl0 scr4 m4 hinv4 hlvl34 hprop34 hm4
          have hl4 : scr4.length = scr0.length := hinv4.2.1
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hst5 := solve_step_set_incons hinv4 (by assumption) (by assumption)
                (fun hinv0 => by
                  have ⟨hinv3s, horig3, hlvl3⟩ := hsem3 hinv0
                  have ⟨hinv4s, horig34, hconfl4⟩ := hprop34 hinv3s
                  have ⟨hc_lt, hc_fals⟩ := hconfl4 (by assumption)
                  refine ⟨hinv4s, dk6_origPres_trans horig3 horig34, by rw [hlvl34]; exact hlvl3,
                    by assumption, hc_lt, by simpa only [horig34.2.1] using hc_fals⟩)
              exact hfin0 20#64 _ _ hst5.1 hst5.2.1 hst5.2.2
            · ftactic =>
              refine wp_while_state1 (α := BitVec 32 × BitVec 64 × List (BitVec 32))
                (fun st => st.1) (fun st => st.2.1.toNat)
                (fun st ma => FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
                    (scr0[fkhOrigNc]?.getD 0#32).toNat st.2.2 ∧
                  SolveConflSem scr0 st.1 st.2.2 ∧
                  st.2.1.toNat ≤ h.fuel.toNat ∧
                  (Eq ((h.set_fuel st.2.1).At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆
                    Fr ⋆ R) ma) ?_ ?_
              · intro _ hJmain
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine hJmain (confl0, h.fuel, scr4) m4
                      ⟨hinv4, fun hinv0 => ?_, Nat.le_refl _, by rwa [hdr_set_fuel_self]⟩
                    have ⟨hinv3s, horig3, _⟩ := hsem3 hinv0
                    have ⟨hinv4s, horig34, hconfl4⟩ := hprop34 hinv3s
                    exact ⟨hinv4s, dk6_origPres_trans horig3 horig34,
                      by simpa only [horig34.2.1] using hconfl4⟩
              · rintro _ ⟨confl, fl, scra⟩ ma ⟨hka, hsema, hfl_le, hma⟩ hJmain
                dsimp only at hka hsema hfl_le hma hJmain
                rw [Blocks.get_here]
                have hla : scra.length = scr0.length := hka.2.1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    have hlvl0 : scra[fkhLvl]?.getD 0#32 = 0#32 := by
                      rw [fa2_list_getElem?_getD_eq (by unfold fkhLvl; omega)]; assumption
                    have hst := solve_step_set_incons (h := h.set_fuel (fl - 1#64))
                      (hp := hp) (Fr := Fr) (R := R) hka (by assumption)
                      (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; assumption)
                      (fun hinv0 => by
                        have ⟨hinva, horiga, hconfla⟩ := hsema hinv0
                        have ⟨hc_lt, hc_fals⟩ := hconfla (by assumption)
                        exact ⟨hinva, horiga, hlvl0, by assumption, hc_lt, hc_fals⟩)
                    exact hfin 20#64 (fl - 1#64) _ _ hst.1 (by rw [hfl1]; omega) hst.2.1 hst.2.2
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    have hlvl_ne0 : scra[fkhLvl]?.getD 0#32 ≠ 0#32 := by
                      rw [fa2_list_getElem?_getD_eq (by unfold fkhLvl; omega)]; assumption
                    have hlvl_pos : 0 < (scra[fkhLvl]?.getD 0#32).toNat :=
                      Nat.pos_of_ne_zero fun h0 => hlvl_ne0 (BitVec.eq_of_toNat_eq h0)
                    have hconfl_ne : confl ≠ 0xFFFFFFFF#32 := by assumption
                    refine solve_call_analyze hAna (hP_fuel hp h scr0.length Fr (fl - 1#64) hP0)
                      hka (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; framecalc) ?_
                    intro ok scrb mb hkb hana_ab hmb
                    have hsemb : DefK6Inv scr0 → DefK6Inv scrb ∧ DefK6OrigPres scr0 scrb := by
                      intro hinv0
                      have ⟨hinva, horiga, hconfla⟩ := hsema hinv0
                      have ⟨hc_lt, hc_fals⟩ := hconfla hconfl_ne
                      have ⟨hinvb, horig_ab⟩ := hana_ab hinva hlvl_pos hc_lt hc_fals
                      exact ⟨hinvb, dk6_origPres_trans horiga horig_ab⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        refine solve_call_propagate hProp
                          (hP_fuel hp h scr0.length Fr (fl - 1#64) hP0) hkb hmb ?_
                        intro confl' scrc mc hkc _ hprop_bc hmc
                        refine hJmain (confl', fl - 1#64, scrc) mc
                          (by dsimp only; rw [hfl1]; omega)
                          ⟨hkc, fun hinv0 => ?_, by dsimp only; rw [hfl1]; omega, hmc⟩
                        have ⟨hinvb, horigb⟩ := hsemb hinv0
                        have ⟨hinvc, horig_bc, hc'⟩ := hprop_bc hinvb
                        exact ⟨hinvc, dk6_origPres_trans horigb horig_bc,
                          by simpa only [horig_bc.2.1] using hc'⟩
                      · ftactic =>
                        exact hfin 0#64 (fl - 1#64) scrb mb hkb (by rw [hfl1]; omega)
                          (fun hinv0 => let ⟨hi, ho⟩ := hsemb hinv0; ⟨hi, ho, fun h => by cases h⟩)
                          hmb
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    exact hfin 10#64 (fl - 1#64) scra _ hka (by rw [hfl1]; omega)
                      (fun hinv0 => let ⟨hi, ho, _⟩ := hsema hinv0; ⟨hi, ho, fun h => by cases h⟩)
                      (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; framecalc)
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    exact hfin 0#64 (fl - 1#64) scra _ hka (by rw [hfl1]; omega)
                      (fun hinv0 => let ⟨hi, ho, _⟩ := hsema hinv0; ⟨hi, ho, fun h => by cases h⟩)
                      (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; framecalc)
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    exact solve_pick_wp (h := h.set_fuel (fl - 1#64)) hAsgn hProp
                      (hP_fuel hp h scr0.length Fr (fl - 1#64) hP0) hmv_eq hnv_eq hmv_lo' hmv_hi'
                      hnv_le hka (fun hinv0 => let ⟨hi, ho, _⟩ := hsema hinv0; ⟨hi, ho⟩)
                      (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; framecalc)
                      (fun r scrf mf hkf hsemf hmf => hfin r (fl - 1#64) scrf mf hkf
                        (by rw [hfl1]; omega) hsemf hmf)
                      (fun confl' scrb mb hkb hsemb hmb =>
                        hJmain (confl', fl - 1#64, scrb) mb (by dsimp only; rw [hfl1]; omega)
                          ⟨hkb, hsemb, by dsimp only; rw [hfl1]; omega, hmb⟩)
                  · ftactic =>
                    exact hfin 0#64 fl scra ma hka hfl_le
                      (fun hinv0 => let ⟨hi, ho, _⟩ := hsema hinv0; ⟨hi, ho, fun h => by cases h⟩)
                      hma

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_solve`. -/
public theorem kissat_def_kitten_solve_wp (Γ : Env)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" defKittenBacktrackSpec)
    (hAsgn : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec)
    (hProp : Γ.Has "kissat_def_kitten_propagate" defKittenPropagateSpec)
    (hAna : Γ.Has "kissat_def_kitten_analyze" defKittenAnalyzeSpec) :
    ∀ a m Q X, defKittenSolveSpec a m Q X →
      Func.wp Γ kissat_def_kitten_solve_body a m Q X :=
  fun a m Q X hsp =>
    kissat_def_kitten_solve_wp_framed Γ (fun _ _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun a m Q X h => hBt a m Q X (backtrack_with_le_canon a m Q X h))
      (fun a m Q X h => hAsgn a m Q X (assign_with_le_canon a m Q X h))
      (fun a m Q X h => hProp a m Q X (propagate_with_le_canon a m Q X h))
      (fun a m Q X h => hAna a m Q X (analyze_with_le_canon a m Q X h))
      a m Q X (solve_canon_le_with a m Q X hsp)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
