/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_calc_max_vars` (`Proofs.Internal.kissat_calc_max_vars`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Internal LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

/-- WP soundness proof for `kissat_calc_max_vars`. -/
public theorem kissat_calc_max_vars_wp (Γ : Env)
    (hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec) :
    ∀ a m Q X, kissatCalcMaxVarsSpec a m Q X →
      Func.wp Γ kissat_calc_max_vars_body a m Q X := by
  rintro ⟨avail, mv, nc, f0, ⟨⟩⟩ m Q X ⟨hmv, hnc, hf0, hfit, hQ⟩
  have hmv' := hmv; have hnc' := hnc; unfold dimacsBound at hmv' hnc'
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (bva_cap, ()) m0 => m0 = m ∧ bva_cap.toNat ≤ 32768) ?_ ?_
      · rintro _ ⟨bva_cap, ⟨⟩⟩ m0 ⟨rfl, hbva⟩
        have hmv_sum : mv.toNat + bva_cap.toNat < 2 * dimacsBound := by
          unfold dimacsBound; omega
        have hmaxv_eq : (mv + bva_cap).toNat = mv.toNat + bva_cap.toNat := by bv_omega
        have hfx_lt := fullFixedBytes_lt hmv_sum
        sym =>
          fsteps_nogrp
          ftactic =>
            c0_hcall hFixed
            refine ⟨by rw [hmaxv_eq]; exact hmv_sum, ?_⟩
            rw [hmaxv_eq]; dsimp only
            sym =>
              fsteps_nogrp
              all_goals ftactic => first
                | exact Nat.le_refl _ | (unfold dimacsBound; omega) | (rw [← hf0]; exact hfit)
                | (rw [hmaxv_eq]; exact hmv_sum) | (rw [hmaxv_eq]; omega)
                | (rw [hmaxv_eq]; bv_omega)
      · intro _ hJ
        sym =>
          fsteps_nogrp
          all_goals ftactic => first
            | exact ⟨rfl, by decide⟩
            | (sym =>
                fsteps_nogrp
                all_goals ftactic => first
                  | exact ⟨rfl, by decide⟩
                  | (refine wp_join_group (ts := [i64])
                      (fun (cand, ()) m1 => m1 = m ∧ cand.toNat ≤ 32768) ?_ ?_
                     · rintro _ ⟨cand, ⟨⟩⟩ m1 ⟨rfl, hcand⟩
                       sym =>
                         fsteps_nogrp
                         ftactic =>
                           refine wp_join_group (ts := [i64])
                             (fun (cand', ()) m2 => m2 = m1 ∧ cand'.toNat ≤ 32768) ?_ ?_
                           · rintro _ ⟨cand', ⟨⟩⟩ m2 ⟨rfl, hcand'⟩
                             sym =>
                               fsteps_nogrp
                               ftactic =>
                                 refine wp_join_group (ts := [i64])
                                   (fun (bc, ()) m3 => m3 = m2 ∧ bc.toNat ≤ 32768) ?_ ?_
                                 · rintro _ ⟨bc, ⟨⟩⟩ m3 ⟨rfl, hbc⟩
                                   sym => fsteps; ftactic => exact ⟨rfl, hbc⟩
                                 · intro _ hJb
                                   sym =>
                                     fsteps
                                     all_goals ftactic => first
                                       | exact ⟨rfl, hcand'⟩ | exact ⟨rfl, by bv_omega⟩
                           · intro _ hJc2
                             sym =>
                               fsteps
                               all_goals ftactic =>
                                 first | exact ⟨rfl, by decide⟩ | exact ⟨rfl, hcand⟩
                     · intro _ hJc1
                       sym =>
                         fsteps
                         · ftactic =>
                             have hlt : mv.toNat < 8192 := by
                               simpa only [BitVec.toNat_ofNat] using ‹mv.toNat < (8192#64).toNat›
                             have hsh2 := bv64_shl_eq 2 (x := mv) (by omega)
                             refine ⟨rfl, ?_⟩
                             change (mv <<< (2 : Nat)).toNat ≤ 32768
                             rw [hsh2, BitVec.toNat_ofNat,
                               Nat.mod_eq_of_lt (by omega : 4 * mv.toNat < 2 ^ 64)]
                             omega
                         · ftactic => exact ⟨rfl, by decide⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Internal