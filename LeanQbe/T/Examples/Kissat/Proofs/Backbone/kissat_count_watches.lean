/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_count_watches
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_count_watches` (`Proofs.Backbone.kissat_count_watches`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone

public theorem kissat_count_watches_wp (Γ : Env) :
    ∀ a m Q X, countWatchesSpec a m Q X →
      Func.wp Γ kissat_count_watches_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, R, hok, hm, hQ⟩
  have hwv_lt := hok.wvec_lt
  have hws_lt := hok.wstk_lt
  have hlit_in := hok.lit_in
  have hslice := hok.slice_le
  have hlit64 : (lit.setWidth 64).toNat = lit.toNat := bv32_setWidth64_toNat lit
  have h2lit : ((lit.setWidth 64) <<< (1 : Nat)).toNat = 2 * lit.toNat := by
    rw [bv64_shl1_nat (by omega), hlit64]
  have hidx0 : ((lit.setWidth 64 <<< (1 : Nat)) * 4#64).toNat / 4 = 2 * lit.toNat := by
    have : (lit.setWidth 64 <<< (1 : Nat)).toNat < 2 ^ 62 := by omega
    bv_omega
  have hidx1 :
      (((lit.setWidth 64 <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 = 2 * lit.toNat + 1 := by
    have : (lit.setWidth 64 <<< (1 : Nat)).toNat < 2 ^ 62 := by omega
    bv_omega
  have h2lit_lt : 2 * lit.toNat < wvec.length := by omega
  have h2lit1_lt : 2 * lit.toNat + 1 < wvec.length := hlit_in
  have hoff_eq : (wvec[2 * lit.toNat]'h2lit_lt).toNat = watchOff wvec lit.toNat := by
    unfold watchOff; rw [List.getElem?_eq_getElem h2lit_lt, Option.getD_some]
  have hsz_eq : (wvec[2 * lit.toNat + 1]'h2lit1_lt).toNat = watchSize wvec lit.toNat := by
    unfold watchSize; rw [List.getElem?_eq_getElem h2lit1_lt, Option.getD_some]
  unfold Func.wp kissat_count_watches_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        let offv := BitVec.setWidth 64 wvec[(lit.setWidth 64 <<< 1 * 4#64).toNat / 4]
        let szv := BitVec.setWidth 64 wvec[((lit.setWidth 64 <<< 1 + 1#64) * 4#64).toNat / 4]
        have hoff_n : offv.toNat = watchOff wvec lit.toNat := by
          dsimp only [offv]; rw [bv32_setWidth64_toNat]; simp only [hidx0, hoff_eq]
        have hsz_n : szv.toNat = watchSize wvec lit.toNat := by
          dsimp only [szv]; rw [bv32_setWidth64_toNat]; simp only [hidx1, hsz_eq]
        have hend_n : (offv + szv).toNat = watchOff wvec lit.toNat + watchSize wvec lit.toNat := by
          bv_omega
        refine wp_loop_inv (ts := [i64, i64])
          (fun _ ml => ml = m)
          (fun (p, _, ()) _ => (offv + szv).toNat - p.toNat) ?_ ?_
        · intro _ hLoop
          sym =>
            fsteps_nogrp
            ftactic => rfl
        · rintro _ ⟨p, cnt, ⟨⟩⟩ ml rfl hLoop
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              have hp_lt : p.toNat < (offv + szv).toNat := by
                have hlt : p < offv + szv := by assumption
                exact BitVec.lt_def.mp hlt
              have hp_ws : p.toNat < wstk.length := by omega
              refine wp_join_group (ts := [i64])
                (fun (p', ()) m1 => m1 = ml ∧ p.toNat < p'.toNat) ?_ ?_
              · rintro _ ⟨p', ⟨⟩⟩ m1 ⟨rfl, hp_gt⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Nat.sub_lt_sub_left hp_lt hp_gt
                  · ftactic => rfl
              · intro _ hCont
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine ⟨rfl, ?_⟩
                      have : p.toNat < 2 ^ 62 := by omega
                      bv_omega
                  · ftactic =>
                      refine ⟨rfl, ?_⟩
                      have : p.toNat < 2 ^ 62 := by omega
                      bv_omega

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
