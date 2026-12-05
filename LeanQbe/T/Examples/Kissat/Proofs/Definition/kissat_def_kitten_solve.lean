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
      (Eq ((h.set_fuel fl).At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ Fr ⋆ R) mf →
      Q (r, ()) mf := fun r fl scrf mf hkf hfl hmf =>
    hQ r scrf fl mf hkf.1 hkf.2.1 hkf.2.2.1 hkf.2.2.2.1 hkf.2.2.2.2.1
      hkf.2.2.2.2.2.1 hkf.2.2.2.2.2.2.1 hkf.2.2.2.2.2.2.2 hfl hmf
  have hfin0 : ∀ (r : BitVec 64) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrf →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ Fr ⋆ R) mf →
      Q (r, ()) mf := fun r scrf mf hkf hmf =>
    hfin r h.fuel scrf mf hkf (Nat.le_refl _) (by rwa [hdr_set_fuel_self])
  unfold Func.wp kissat_def_kitten_solve_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine solve_call_backtrack hBt hP0 hinv0 hm0 ?_
      intro scr1 m1 hinv1 hm1
      have hl1 : scr1.length = scr0.length := hinv1.2.1
      sym =>
        fsteps_nogrp
        · ftactic => exact hfin0 20#64 scr1 m1 hinv1 hm1
        · ftactic =>
          have hinv1a := fidSolveInv_set hinv1 4205 tick_lim (by decide) (by decide)
            (by decide) (by decide) (by decide)
          have hstep2 := solve_step_set
            (hk := (by assumption : _ = scr1.set 4205 tick_lim) ▸ hinv1a)
            (idx := 4204) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by assumption) (by assumption)
          exact hfin0 0#64 _ _ hstep2.1 hstep2.2
        · ftactic =>
          have hinv1a := fidSolveInv_set hinv1 4205 tick_lim (by decide) (by decide)
            (by decide) (by decide) (by decide)
          have hstep2 := solve_step_set
            (hk := (by assumption : _ = scr1.set 4205 tick_lim) ▸ hinv1a)
            (idx := 4204) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by assumption) (by assumption)
          exact hfin0 0#64 _ _ hstep2.1 hstep2.2
        · ftactic =>
          have hinv1a := fidSolveInv_set hinv1 4205 tick_lim (by decide) (by decide)
            (by decide) (by decide) (by decide)
          have hstep2 := solve_step_set
            (hk := (by assumption : _ = scr1.set 4205 tick_lim) ▸ hinv1a)
            (idx := 4204) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by assumption) (by assumption)
          exact hfin0 0#64 _ _ hstep2.1 hstep2.2
        · ftactic =>
          have hinv1a := fidSolveInv_set hinv1 4205 tick_lim (by decide) (by decide)
            (by decide) (by decide) (by decide)
          have hstep2 := solve_step_set
            (hk := (by assumption : _ = scr1.set 4205 tick_lim) ▸ hinv1a)
            (idx := 4204) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by assumption) (by assumption)
          have hl2 := hstep2.1.2.1
          let nv := solveGetAt hl2 4192 (by omega)
          let nc := solveGetAt hl2 4193 (by omega)
          let acap := solveGetAt hl2 4207 (by omega)
          let nuni := solveGetAt hl2 4211 (by omega)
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
            have hf := hstep2.1.1.2.2.1
            have hmv2 := hstep2.1.2.2.2.2.1
            have hac2 := fa2_list_getElem?_getD_eq (hl2 ▸ (by omega : 4207 < scr0.length))
            change _[fkhAcap]?.getD 0#32 = acap at hac2
            rw [hmv2, hmv_eq, hac2, hl2] at hf; exact hf
          refine solve_unit_loop_wp hAsgn hP0 hmv_lo' hmv_hi' hnv_le hnc_le hnuni_le hfit2
            hlt_cap (List.getElem?_eq_getElem (hl2 ▸ (by omega : 4193 < scr0.length)))
            (List.getElem?_eq_getElem (hl2 ▸ (by omega : 4207 < scr0.length)))
            hstep2.1 hstep2.2 hfin0 ?_
          intro scr3 m3 hinv3 hm3
          refine solve_call_propagate hProp hP0 hinv3 hm3 ?_
          intro confl0 scr4 m4 hinv4 hm4
          have hl4 : scr4.length = scr0.length := hinv4.2.1
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hstep5 := solve_step_set hinv4 (idx := 4199) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by assumption) (by assumption)
              exact hfin0 20#64 _ _ hstep5.1 hstep5.2
            · ftactic =>
              refine wp_while_state1 (α := BitVec 32 × BitVec 64 × List (BitVec 32))
                (fun st => st.1) (fun st => st.2.1.toNat)
                (fun st ma => FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
                    (scr0[fkhOrigNc]?.getD 0#32).toNat st.2.2 ∧
                  st.2.1.toNat ≤ h.fuel.toNat ∧
                  (Eq ((h.set_fuel st.2.1).At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆
                    Fr ⋆ R) ma) ?_ ?_
              · intro _ hJmain
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJmain (confl0, h.fuel, scr4) m4
                      ⟨hinv4, Nat.le_refl _, by rwa [hdr_set_fuel_self]⟩
              · rintro _ ⟨confl, fl, scra⟩ ma ⟨hka, hfl_le, hma⟩ hJmain
                dsimp only at hka hfl_le hma hJmain
                rw [Blocks.get_here]
                have hla : scra.length = scr0.length := hka.2.1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    have hinv_b : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
                        (scr0[fkhOrigNc]?.getD 0#32).toNat (scra.set 4199 confl) :=
                      fidSolveInv_set hka 4199 confl (by decide) (by decide)
                        (by decide) (by decide) (by decide)
                    exact hfin 20#64 (fl - 1#64) _ _
                      ((by assumption : _ = scra.set 4199 confl) ▸ hinv_b)
                      (by rw [hfl1]; omega)
                      (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; framecalc)
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    refine solve_call_analyze hAna (hP_fuel hp h scr0.length Fr (fl - 1#64) hP0)
                      hka (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; framecalc) ?_
                    intro ok scrb mb hkb hmb
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        refine solve_call_propagate hProp
                          (hP_fuel hp h scr0.length Fr (fl - 1#64) hP0) hkb hmb ?_
                        intro confl' scrc mc hkc hmc
                        exact hJmain (confl', fl - 1#64, scrc) mc
                          (by dsimp only; rw [hfl1]; omega)
                          ⟨hkc, by dsimp only; rw [hfl1]; omega, hmc⟩
                      · ftactic => exact hfin 0#64 (fl - 1#64) scrb mb hkb (by rw [hfl1]; omega) hmb
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    exact hfin 10#64 (fl - 1#64) scra _ hka (by rw [hfl1]; omega)
                      (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; framecalc)
                  · ftactic =>
                    have hfl_pos : 0 < fl.toNat := by assumption
                    have hfl1 : (fl - 1#64).toNat = fl.toNat - 1 := fa2_bv64_sub1_toNat hfl_pos
                    exact solve_pick_wp (h := h.set_fuel (fl - 1#64)) hAsgn hProp
                      (hP_fuel hp h scr0.length Fr (fl - 1#64) hP0) hmv_eq hmv_lo' hmv_hi' hnv_le
                      hka (by rw [← hdr_set_fuel_set_fuel h fl (fl - 1#64)]; framecalc)
                      (fun r scrf mf hkf hmf => hfin r (fl - 1#64) scrf mf hkf
                        (by rw [hfl1]; omega) hmf)
                      (fun confl' scrb mb hkb hmb =>
                        hJmain (confl', fl - 1#64, scrb) mb (by dsimp only; rw [hfl1]; omega)
                          ⟨hkb, by dsimp only; rw [hfl1]; omega, hmb⟩)
                  · ftactic => exact hfin 0#64 fl scra ma hka hfl_le hma
                  · ftactic => exact hfin 0#64 fl scra ma hka hfl_le hma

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
