/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variables
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep` (`Proofs.Sweep.kissat_sweep`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

private theorem sweep_carve_tmk (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepVarsArrs vs =
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       ArrSet h (sweepVarsArrs.erase .tarjan_mark) vs) := by
  simpa only [arrset_simp] using ArrSet.extract (h := h) (as := sweepVarsArrs) (vs := vs)
    (a := .tarjan_mark) (by decide)

/-- FrameCalc `Func.wp` soundness proof for `kissat_sweep`. -/
public theorem kissat_sweep_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hVars : Γ.Has "kissat_sweep_variables" sweepVarsSpec) :
    ∀ args m Q X, sweepDenseSpec args m Q X →
      Func.wp Γ kissat_sweep_body args m Q X := by
  rintro ⟨hp, budget, tick_lim, ⟨⟩⟩ m Q X ⟨h, F0, vs, R, hg, hinv, hlen, hsched, hm, hQ⟩
  have hmv_lt := hg.dense.max_vars_lt
  have hcv_le := hg.dense.cur_vars_le
  have hscr_lt := hg.scratch_cap_lt
  have hcv64 : h.cur_vars.toNat < 2 ^ 64 := by unfold dimacsBound at hmv_lt; omega
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htmk_ptr : h.tarjan_mark = h.tarjan_mark := rfl
  unfold Func.wp kissat_sweep_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMaxV (h.scratch_cap, ()) m _ X ?_)
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hQ 1#64 h vs m (SweepDenseFrame.refl (by
              rcases hinv with ⟨F_cur, hw⟩; exact hw.cur_level_zero))
              rfl (Nat.le_refl _) hg hinv hlen rfl hsched (Or.inl rfl) (fun h => by cases h) hm
        · ftactic =>
            exact hQ 1#64 h vs m (SweepDenseFrame.refl (by
              rcases hinv with ⟨F_cur, hw⟩; exact hw.cur_level_zero))
              rfl (Nat.le_refl _) hg hinv hlen rfl hsched (Or.inl rfl) (fun h => by cases h) hm
        · ftactic =>
            exact hQ 1#64 h vs m (SweepDenseFrame.refl (by
              rcases hinv with ⟨F_cur, hw⟩; exact hw.cur_level_zero))
              rfl (Nat.le_refl _) hg hinv hlen rfl hsched (Or.inl rfl) (fun h => by cases h) hm
        · ftactic =>
            let St := BitVec 64 × List (BitVec 32)
            let Inv : St → Mem 64 → Prop := fun (i, tmk_i) mi =>
              i.toNat ≤ h.cur_vars.toNat ∧ tmk_i.length = 2 * h.max_vars.toNat ∧
              (∀ v < i.toNat, tmk_i[v]?.getD 0#32 = 0#32) ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_mark tmk_i ⋆
                ArrSet h (sweepVarsArrs.erase .tarjan_mark) vs ⋆ swpSchedRegion h ⋆ R) mi
            refine wp_while_state1 (α := St)
              (fun st => st.1) (fun st => h.cur_vars.toNat - st.1.toNat) Inv ?_ ?_
            · intro _ hLoop
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [sweep_carve_tmk] at hm
                  exact hLoop (0#64, vs.tarjan_mark) m ⟨Nat.zero_le _, htmk_len,
                    fun _ h0 => absurd h0 (Nat.not_lt_zero _), by framecalc⟩
            · rintro _ ⟨i, tmk_i⟩ mi ⟨hi_le, ht_len, ht_z, hmi⟩ hLoop
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_lt : i.toNat < h.cur_vars.toNat := by assumption
                    have hi_bd : i.toNat < tmk_i.length := by rw [ht_len]; omega
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by grind
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hLoop (i + 1#64, tmk_i.set i.toNat 0#32) _
                          (by dsimp only; rw [hi1]; omega) ⟨by omega, List.length_set.trans ht_len,
                            fun v hv => ?_, by framecalc⟩
                        rw [hi1] at hv
                        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hlt | rfl
                        · rw [List.getElem?_set_ne (by omega)]; exact ht_z v hlt
                        · rw [List.getElem?_set_self hi_bd, Option.getD_some]
                · ftactic =>
                    have hi_eq : i.toNat = h.cur_vars.toNat := by
                      have hnot : ¬ (i < h.cur_vars) := by assumption
                      grind
                    let vs1 : ArrVals := { vs with tarjan_mark := tmk_i }
                    have hlen1 : ArrLensOk h sweepVarsArrs vs1 :=
                      arrLensOk_set hlen .tarjan_mark tmk_i ht_len
                    rcases hinv with ⟨F_cur, hw⟩
                    have hw1 : SweepDenseInvW F0 F_cur h vs1 :=
                      sweepDenseInvW_congr hw rfl rfl rfl rfl hw.cur_level_zero rfl
                        hw.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
                        hw.lit_marks_clear
                    have htmk1 : SweepTmkZero h.cur_vars.toNat vs1.tarjan_mark :=
                      fun v hv => ht_z v (hi_eq ▸ hv)
                    have hm1 : (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs1 ⋆
                        swpSchedRegion h ⋆ R) mi := by
                      rw [sweep_carve_tmk]
                      have hcon : ArrSet h (sweepVarsArrs.erase .tarjan_mark) vs1 =
                          ArrSet h (sweepVarsArrs.erase .tarjan_mark) vs :=
                        ArrSet.congr_vals fun a ha => by
                          have hne : a ≠ .tarjan_mark := (sweepVarsArrs_nodup.mem_erase_iff.mp ha).1
                          cases a <;> first | exact absurd rfl hne | rfl
                      rw [hcon]
                      dsimp only [vs1]
                      framecalc
                    refine wp_call_of_spec _ _ (hVars (hp, budget, tick_lim, ()) mi _ X ?_)
                    dsimp only [sweepVarsSpec, vals, Arg.val]
                    refine ⟨h, F0, vs1, R, hg, ⟨F_cur, hw1⟩, hlen1, htmk1, hsched, hm1, ?_⟩
                    intro r h' vs' m' hfr' hcv' hfuel' hg' hinv' hlen' hrefs' htmk' hsched'
                      hr' huns' hm'
                    sym =>
                      fsteps
                      · ftactic =>
                          exact hQ 20#64 h' vs' m' hfr' hcv' hfuel' hg' hinv' hlen' hrefs' hsched'
                            (Or.inr rfl) (fun _ => huns' (by assumption)) hm'
                      · ftactic =>
                          rcases hinv' with ⟨F_cur', hw'⟩
                          have huns_f0 : F0.Unsat :=
                            sweepDenseInvW_unsat_of_inconsistent hw' (by assumption)
                          exact hQ 20#64 h' vs' m' hfr' hcv' hfuel' hg' ⟨F_cur', hw'⟩ hlen' hrefs'
                            hsched' (Or.inr rfl) (fun _ => huns_f0) hm'
                      · ftactic =>
                          exact hQ 1#64 h' vs' m' hfr' hcv' hfuel' hg' hinv' hlen' hrefs' hsched'
                            (Or.inl rfl) (fun h => by cases h) hm'

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
