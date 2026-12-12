/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_eliminate_variable_score
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_count_watches
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64s_add
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_eliminate_variable_score`
(`Proofs.Gates.kissat_eliminate_variable_score`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-- Canonical FrameCalc WP proof for `kissat_eliminate_variable_score`. -/
public theorem kissat_eliminate_variable_score_wp (Γ : Env)
    (hCount : Γ.Has "kissat_count_watches" countWatchesSpec)
    (hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hAdd : Γ.Has "f64s_add" f64sAddSpec) :
    ∀ a m Q X, eliminateVariableScoreSpec a m Q X →
      Func.wp Γ kissat_eliminate_variable_score_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m0 Q X ⟨h, wvec, wstk, qs, sc, ws2, R, hb, hocc, hlay, hm0, hQ⟩
  have hmx := hb.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  have hqs_len := hb.qs_len
  have hsc_len := hb.sc_len
  unfold Func.wp kissat_eliminate_variable_score_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hv_lt : v.toNat < h.cur_vars.toNat := by bv_arith
      have hplnl := bv32_pl_nl_eq v (by pruned_omega)
      have hpl : (v <<< 1#32).toNat = 2 * v.toNat := hplnl.1
      have hnl : ((v <<< 1#32) ||| 1#32).toNat = 2 * v.toNat + 1 := hplnl.2
      have hv_qs : v.toNat < qs.length := by omega
      have hv_qs64 : (v.setWidth 64).toNat < qs.length := by
        rw [bv32_setWidth64_toNat]; exact hv_qs
      have hv_sc : v.toNat < sc.length := by omega
      have hv_sc64 : (v.setWidth 64).toNat < sc.length := by
        rw [bv32_setWidth64_toNat]; exact hv_sc
      refine wp_join_group (ts := [i64, i64]) (fun _ m' => m' = m0) ?_ ?_
      · rintro _ ⟨pos0, neg0, ⟨⟩⟩ m' hm'; subst m'
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i64]) (fun _ m' => m' = m0) ?_ ?_
            · rintro _ ⟨pos1, ⟨⟩⟩ m' hm'; subst m'
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [i64]) (fun _ m' => m' = m0) ?_ ?_
                  · rintro _ ⟨neg1, ⟨⟩⟩ m' hm'; subst m'
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [i64]) (fun _ m' => m' = m0) ?_ ?_
                        · rintro _ ⟨sc_bits, ⟨⟩⟩ m' hm'; subst m'
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [i64]) (fun _ m' => m' = m0) ?_ ?_
                              · rintro _ ⟨rel_bits, ⟨⟩⟩ m' hm'; subst m'
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_call_of_spec _ _
                                      (hAdd (rel_bits, sc_bits, ()) m0 _ X fun sum1 => ?_)
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_call_of_spec _ _
                                          (hFromU64 (4000000#64, ()) m0 _ X fun o2 => ?_)
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine wp_call_of_spec _ _
                                              (hAdd (sum1, (1#64 <<< 63) ||| o2, ()) m0 _ X
                                                fun res => ?_)
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine wp_join_group (ts := [i64])
                                                  (fun _ m' => m' = m0) ?_ ?_
                                                · rintro _ ⟨nres, ⟨⟩⟩ m' hm'; subst m'
                                                  rw [Blocks.get_here]; dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine wp_join_group (ts := [i64])
                                                        (fun _ m' => m' = m0) ?_ ?_
                                                      · rintro _ ⟨retv, ⟨⟩⟩ m' hm'; subst m'
                                                        rw [Blocks.get_here]; dsimp only
                                                        sym => fsteps_nogrp
                                                      · intro _ hJ6
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic => exact rfl
                                                          · ftactic => exact rfl
                                                · intro _ hJ5
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => exact rfl
                                                    · ftactic => exact rfl
                              · intro _ hJ4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact rfl
                                  · ftactic =>
                                      refine wp_call_of_spec _ _
                                        (hFromU64 ((qs[v.toNat].setWidth 64), ()) m0 _ X
                                          fun r => ?_)
                                      sym => (fsteps_nogrp; ftactic => exact rfl)
                        · intro _ hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_call_of_spec _ _
                                  (hFromU64 (_, ()) m0 _ X fun r => ?_)
                                sym => (fsteps_nogrp; ftactic => exact rfl)
                            · ftactic =>
                                refine wp_call_of_spec _ _
                                  (hFromU64 (_, ()) m0 _ X fun r => ?_)
                                sym => (fsteps_nogrp; ftactic => exact rfl)
                  · intro _ hJ2
                    sym => fsteps_nogrp <;> ftactic => exact rfl
            · intro _ hJ1
              sym => fsteps_nogrp <;> ftactic => exact rfl
      · intro _ hJ0
        sym =>
          fsteps_nogrp
          · ftactic =>
              cases ws2 with
              | none => exact absurd ‹h.ant_sz = 1#64› hocc
              | some occ =>
                dsimp only [BveOccOk, bveOccFrame] at hocc hm0
                have hpl64 : ((v.setWidth 64) <<< (1 : Nat)).toNat = 2 * v.toNat := by
                  rw [bv64_shl1_nat_toNat (by rw [bv32_zext64_toNat]; pruned_omega),
                    bv32_zext64_toNat]
                have hnl64 : (((v.setWidth 64) <<< (1 : Nat)) ||| 1#64).toNat =
                    2 * v.toNat + 1 := by
                  rw [BitVec.toNat_or, hpl64]
                  change (2 * v.toNat) ||| 1 = 2 * v.toNat + 1
                  have h32or : (v <<< 1#32 ||| 1#32).toNat = (2 * v.toNat) ||| 1 := by
                    rw [BitVec.toNat_or, hpl]; rfl
                  exact h32or.symm.trans hnl
                have hpl_occ : ((v.setWidth 64) <<< (1 : Nat)).toNat < occ.length := by
                  pruned_omega
                have hnl_occ : (((v.setWidth 64) <<< (1 : Nat)) ||| 1#64).toNat < occ.length := by
                  pruned_omega
                sym =>
                  fsteps_nogrp
                  ftactic => exact rfl
          · ftactic =>
              refine wp_call_of_spec _ _ (hCount (hp, v <<< 1#32, ()) m0 _ X
                ⟨h, wvec, wstk,
                  array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆ bveOccFrame h ws2 ⋆ R,
                  occCountOk_of_bveVarScoreOk hb (by rw [hpl]; omega) hlay, by framecalc,
                  fun pos => ?_⟩)
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ (hCount (hp, (v <<< 1#32) ||| 1#32, ()) m0 _ X
                    ⟨h, wvec, wstk,
                      array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆ bveOccFrame h ws2 ⋆ R,
                      occCountOk_of_bveVarScoreOk hb (by rw [hnl]; omega) hlay, by framecalc,
                      fun neg => ?_⟩)
                  sym =>
                    fsteps_nogrp
                    ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Gates
