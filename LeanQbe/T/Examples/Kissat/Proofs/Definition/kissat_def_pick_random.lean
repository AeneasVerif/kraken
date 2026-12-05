/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_pick_random
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_def_pick_random`
(`Proofs.Definition.kissat_def_pick_random`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem pick_random_bound (r tmp : BitVec 32) (hr : 0 < r.toNat) :
    (BitVec.setWidth 32
      ((BitVec.setWidth 64 r * BitVec.setWidth 64 tmp) >>> 32)).toNat < r.toNat := by
  have h1 : (BitVec.setWidth 64 r * BitVec.setWidth 64 tmp).toNat = r.toNat * tmp.toNat := by
    have hmul : r.toNat * tmp.toNat < 2 ^ 64 := by
      have hr2 : r.toNat < 2 ^ 32 := r.isLt
      have ht2 : tmp.toNat < 2 ^ 32 := tmp.isLt
      calc
        r.toNat * tmp.toNat < 2 ^ 32 * 2 ^ 32 :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht2 hr)
            (Nat.mul_le_mul_right _ (Nat.le_of_lt hr2))
        _ = 2 ^ 64 := by decide
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans tmp.isLt (by decide)),
      Nat.mod_eq_of_lt hmul]
  have h2 : ((BitVec.setWidth 64 r * BitVec.setWidth 64 tmp) >>> 32).toNat =
      (r.toNat * tmp.toNat) / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow]
  have hdiv : (r.toNat * tmp.toNat) / 2 ^ 32 < r.toNat :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right tmp.isLt hr)
  have h32 : (r.toNat * tmp.toNat) / 2 ^ 32 < 2 ^ 32 := Nat.lt_trans hdiv r.isLt
  rw [BitVec.toNat_setWidth, h2, Nat.mod_eq_of_lt h32]
  exact hdiv

/-- FrameCalc WP soundness proof of `kissat_def_pick_random` against `defPickRandomSpec`. -/
public theorem kissat_def_pick_random_wp (_Γ : Env) :
    ∀ a m Q X, defPickRandomSpec a m Q X →
      Func.wp _Γ kissat_def_pick_random_body a m Q X := by
  rintro ⟨hp, r, ⟨⟩⟩ m Q X ⟨h, scr, R, hbase, hm, hQ⟩
  have hfid : fidK6Base = 4192 := rfl
  have hlo_eq : fkhGenLo = 4189 := rfl
  have hhi_eq : fkhGenHi = 4190 := rfl
  have h4190 : 4190 < scr.length := by omega
  have h4189 : 4189 < scr.length := by omega
  unfold Func.wp kissat_def_pick_random_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 0#32 scr m rfl (fun _ _ _ => rfl) (fun _ => rfl)
          (fun hr => absurd (by assumption : r = 0#32) (by
            intro heq; subst heq; simp at hr))
          hm
    · ftactic =>
        rename_i _m1 _pk1 pk_h1 _hpk1 _hm1 _m2 _pk2 pk_h2 _hpk2 _hm2
        have hr_pos : 0 < r.toNat := by
          have hne : r ≠ 0#32 := by assumption
          exact Nat.pos_of_ne_zero (fun hz => hne (BitVec.eq_of_toNat_eq hz))
        have hlen_pk :
            ((scr.set (16756 / 4)
              (BitVec.setWidth 32
                ((BitVec.setWidth 64 scr[4190] <<< 32 ||| BitVec.setWidth 64 scr[4189]) *
                  6364136223846793005#64 + 1442695040888963407#64))).set (16760 / 4)
              (BitVec.setWidth 32
                (((BitVec.setWidth 64 scr[4190] <<< 32 ||| BitVec.setWidth 64 scr[4189]) *
                  6364136223846793005#64 + 1442695040888963407#64) >>> 32))).length =
            scr.length := by
          simp [List.length_set]
        refine hQ _ _ _ ?_ ?_
          (fun hr => absurd hr (by assumption)) (fun _ => pick_random_bound r _ hr_pos)
          (by framecalc)
        · rw [pk_h2, pk_h1]; exact hlen_pk
        · intro idx hi hor
          subst pk_h2; subst pk_h1
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
end LeanQbe.T.Examples.Kissat.Proofs.Definition
