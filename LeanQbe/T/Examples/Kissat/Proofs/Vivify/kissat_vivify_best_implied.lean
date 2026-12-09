/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_implied
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_best_implied`
(`Proofs.Vivify.kissat_vivify_best_implied`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec.Dense
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Src.Vivify

/-- WP soundness proof for `kissat_vivify_best_implied` against `vivBestImpliedSpec`. -/
public theorem kissat_vivify_best_implied_wp (Γ : Env) :
    ∀ a m Q X, vivBestImpliedSpec a m Q X →
      Func.wp Γ kissat_vivify_best_implied_body a m Q X := by
  rintro ⟨hp, sz, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hcv, hsz, hlen, hdom, htmp, hm, hQ⟩
  unfold dimacsBound at hmv
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have htpl : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
  simp only [ArrSet, vivBestImpliedArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp] at hm
  unfold Func.wp kissat_vivify_best_implied_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32, i32, i32])
        (fun (best, _bpos, i, ()) mL =>
          mL = m ∧ i.toNat ≤ sz.toNat ∧
          (best ≠ 0xFFFFFFFF#32 →
            best.toNat < 2 * h.cur_vars.toNat ∧ vs.values[best.toNat]?.getD 0#8 = 1#8))
        (fun (_best, _bpos, i, ()) _ => sz.toNat - i.toNat)
        (fun J hLoop =>
          hLoop (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, ()) m
            ⟨rfl, Nat.zero_le _, fun hne => False.elim (hne rfl)⟩)
        (fun J (best, bpos, i, ()) mL ⟨hm_eq, hi_le, hbest⟩ hLoop => ?_)
      subst mL
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hi_lt : i.toNat < sz.toNat := by grind (instances := 0)
            have hi_bv : (i.setWidth 64 * 4#64).toNat / 4 = i.toNat := by grind (instances := 0)
            have hlit_lt : (vs.tmp_lits[i.toNat]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
              htmp i.toNat hi_lt
            have hi_len : i.toNat < vs.tmp_lits.length := by omega
            have hlit_elem : (vs.tmp_lits[i.toNat]'hi_len).toNat < 2 * h.cur_vars.toNat := by
              rwa [List.getElem?_eq_getElem hi_len, Option.getD_some] at hlit_lt
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i32, i32])
                  (fun (best', _bpos', ()) m1 =>
                    m1 = m ∧
                    (best' ≠ 0xFFFFFFFF#32 →
                      best'.toNat < 2 * h.cur_vars.toNat ∧ vs.values[best'.toNat]?.getD 0#8 = 1#8))
                  (fun _ (best', bpos', ()) m1 ⟨hm1, hbest'⟩ => by
                    subst m1; rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic => grind (instances := 0)
                      · ftactic => exact ⟨rfl, by grind (instances := 0), hbest'⟩)
                  (fun _ hJ1 => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlit := vs.tmp_lits[i.toNat]'hi_len
                      have hdom_l := hdom (vs.tmp_lits[i.toNat]'hi_len).toNat hlit_elem
                      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom_l
                      have hv1_elem : vs.values[(vs.tmp_lits[i.toNat]'hi_len).toNat]'(by omega) =
                          1#8 := by
                        have hlt0 : (0#32 : BitVec 32).slt
                            ((vs.values[(vs.tmp_lits[i.toNat]'hi_len).toNat]'(by omega)).signExtend
                              32) = true := by
                          simpa [hi_bv] using ‹_›
                        exact (Common.bv8_sext32_sgt0_iff hdom_l).mp hlt0
                      have hv1 : vs.values[(vs.tmp_lits[i.toNat]'hi_len).toNat]?.getD 0#8 =
                          1#8 := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hv1_elem
                      have hvar_lt : ((vs.tmp_lits[i.toNat]'hi_len) >>> 1#32).toNat <
                          vs.trail_pos.length := by
                        grind (instances := 0)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i32, i32])
                            (fun (best', _bpos', ()) m2 =>
                              m2 = m ∧
                              (best' ≠ 0xFFFFFFFF#32 →
                                best'.toNat < 2 * h.cur_vars.toNat ∧
                                vs.values[best'.toNat]?.getD 0#8 = 1#8))
                            (fun _ (best', bpos', ()) m2 ⟨hm2, hbest2⟩ => by
                              subst m2; rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨rfl, hbest2⟩)
                            (fun _ hJ2 => by
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic =>
                                  refine ⟨rfl, fun hne => ?_⟩
                                  first
                                  | exact ⟨by simpa [hi_bv] using hlit_elem,
                                      by simpa [hi_bv] using hv1⟩
                                  | exact hbest hne)
                  · ftactic => exact ⟨rfl, hbest⟩
        · ftactic => exact hbest

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
