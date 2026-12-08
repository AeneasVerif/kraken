/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_less
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_transitive_less`
(`Proofs.Transitive.kissat_transitive_less`)

Verifies `Src.Transitive.kissat_transitive_less_body` against
`Spec.Transitive.transitiveLessSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Src.Transitive

private theorem bv32_ult_eq_decide (x y : BitVec 32) :
    x.ult y = decide (x.toNat < y.toNat) := by
  simp [BitVec.ult]

/-- FrameCalc WP soundness proof for `kissat_transitive_less` against
`Spec.Transitive.transitiveLessSpec`. -/
public theorem kissat_transitive_less_wp (Γ : Env) :
    ∀ xs m Q X, transitiveLessSpec xs m Q X →
      Func.wp Γ kissat_transitive_less_body xs m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨h, fl, sc, qs, R, hok, hm, hQ⟩
  have hi_to : (a >>> 1#32).toNat = a.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hj_to : (b >>> 1#32).toNat = b.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ha_fl : a.toNat / 2 < fl.length := by have := hok.a_lt_fl; omega
  have hb_fl : b.toNat / 2 < fl.length := by have := hok.b_lt_fl; omega
  have ha_sc : a.toNat / 2 < sc.length := by have := hok.a_lt_sc; omega
  have hb_sc : b.toNat / 2 < sc.length := by have := hok.b_lt_sc; omega
  have ha_qs : a.toNat / 2 < qs.length := by have := hok.a_lt_qs; omega
  have hb_qs : b.toNat / 2 < qs.length := by have := hok.b_lt_qs; omega
  have hfl_lt := hok.fl_lt
  have hsc_lt := hok.sc_lt
  have hqs_lt := hok.qs_lt
  have ha4 : (((a >>> 1#32).setWidth 64) * 4#64).toNat / 4 = a.toNat / 2 := by
    rw [← hi_to]; bv_omega
  have hb4 : (((b >>> 1#32).setWidth 64) * 4#64).toNat / 4 = b.toNat / 2 := by
    rw [← hj_to]; bv_omega
  have ha8 : (((a >>> 1#32).setWidth 64) * 8#64).toNat / 8 = a.toNat / 2 := by
    rw [← hi_to]; bv_omega
  have hb8 : (((b >>> 1#32).setWidth 64) * 8#64).toNat / 8 = b.toNat / 2 := by
    rw [← hj_to]; bv_omega
  unfold Func.wp kissat_transitive_less_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ m1 => m1 = m ∧
        ¬ ((fl[a.toNat / 2]'ha_fl &&& 512#32) = 0#32 ∧
           (fl[b.toNat / 2]'hb_fl &&& 512#32) ≠ 0#32)) ?_ ?_
      · rintro _ ⟨⟩ m1 ⟨rfl, h1⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ m2 => m2 = m1 ∧
              ((fl[a.toNat / 2]'ha_fl &&& 512#32) = 0#32 ↔
               (fl[b.toNat / 2]'hb_fl &&& 512#32) = 0#32)) ?_ ?_
            · rintro _ ⟨⟩ m2 ⟨rfl, hpq⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    unfold transLessBool
                    simp_all [Nat.shiftRight_eq_div_pow] <;> grind
                · ftactic =>
                    unfold transLessBool
                    simp_all [Nat.shiftRight_eq_div_pow] <;> grind
                · ftactic =>
                    unfold transLessBool
                    simp_all [bv32_ult_eq_decide, Nat.shiftRight_eq_div_pow] <;> grind
                · ftactic =>
                    unfold transLessBool
                    simp_all [bv32_ult_eq_decide, Nat.shiftRight_eq_div_pow] <;> grind
            · intro _ hJ2
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, by grind⟩
                · ftactic =>
                    unfold transLessBool
                    simp_all [Nat.shiftRight_eq_div_pow] <;> grind
                · ftactic => exact ⟨rfl, by grind⟩
      · intro _ hJ1
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by grind⟩
          · ftactic =>
              unfold transLessBool
              simp_all [Nat.shiftRight_eq_div_pow] <;> grind
          · ftactic => exact ⟨rfl, by grind⟩

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
