/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_core
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_analyze` (`Proofs.Analyze.kissat_analyze`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Src.Analyze

public theorem kissat_analyze_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hDrUpd : Γ.Has "kissat_decision_rate_update" (acDrUpdateSpecWith F))
    (hAnaCore : Γ.Has "kissat_analyze_core" (analyzeCallSpecWith F)) :
    ∀ a m Q X, analyzeCallSpecWith F a m Q X →
      Func.wp Γ kissat_analyze_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hm, hQ⟩
  unfold Func.wp kissat_analyze_body
  dsimp only [AnalyzeMem] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcl0 : h.cur_level = 0#64 := by assumption
        have hunsat : F0.Unsat :=
          level0_unsat_of_conflict_ok hpre.sparse_inv.core hcl0 hpre.conflict_ok
        refine hQ 20#64 h ext vs m
          { cfg_eq := rfl
            ret_cases := Or.inr (Or.inr rfl)
            cur_vars_eq := rfl
            fuel_le := Nat.le_refl _
            work_stk2_eq := rfl
            on_20 := fun _ => ⟨hunsat, hpre.sparse_inv.toOtfs, Nat.le_refl _, rfl⟩
            on_0 := fun h0 => by cases h0
            on_1 := fun h1 => by cases h1 } ?_
        framecalc
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun () m2 => ∃ ext2, M6Geom hp ext2 ∧ (AnalyzeMem hp h ext2 vs ⋆ F hp h ⋆ R) m2)
          ?_ ?_
        · rintro _ ⟨⟩ m2 ⟨ext2, hm6_2, hm2⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hAnaCore (hp, ()) m2 _ X ?_)
              have hpre2 : AnalyzePre F0 F_cur hp h ext2 vs :=
                ⟨hpre.oom_zero, { hpre.sparse_inv with m6 := hm6_2 }, hpre.conflict_ok⟩
              exact ⟨F0, F_cur, h, ext2, vs, R, hpre2, hm2,
                fun r h' ext' vs' m' hpst hm' => hQ r h' ext' vs' m' hpst hm'⟩
        · intro _ hJp
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _ (hDrUpd (hp, ()) m _ X ?_)
                refine ⟨h, ext, vs, R, hpre.sparse_inv.m6, hpre.sparse_inv.lengths,
                  by dsimp only [AnalyzeMem]; framecalc, fun ext2 m2 hm6_2 hm2 => ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨ext2, hm6_2, hm2⟩
            · ftactic =>
                exact ⟨ext, hpre.sparse_inv.m6, by framecalc⟩

public theorem kissat_analyze_wp (Γ : Env)
    (hDrUpd : Γ.Has "kissat_decision_rate_update" drUpdateSpec)
    (hAnaCore : Γ.Has "kissat_analyze_core" Spec.Analyze.analyzeCoreSpec) :
    ∀ a m Q X, Spec.Analyze.analyzeSpec a m Q X →
      Func.wp Γ kissat_analyze_body a m Q X :=
  fun a m Q X hs =>
    kissat_analyze_wp_framed Γ analyzeEmpFrame
      (hDrUpd.of_le acDrUpdateSpecWith_of_spec)
      (hAnaCore.of_le (acAnalyzeCoreSpecWith_of_spec fun _ _ _ _ _ => rfl))
      a m Q X (analyzeSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
