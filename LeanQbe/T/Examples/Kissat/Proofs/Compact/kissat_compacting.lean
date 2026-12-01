/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# FrameCalc WP Proof for `kissat_compacting` (`Proofs.Compact.kissat_compacting`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

/-- Canonical FrameCalc WP proof for `kissat_compacting`. -/
public theorem kissat_compacting_wp (Γ : Env) :
    ∀ a m Q X, compactNeededSpec a m Q X →
      Func.wp Γ kissat_compacting_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hs
  obtain ⟨h, R, hcv_lt, hm, hQ⟩ := hs
  unfold Func.wp kissat_compacting_body
  sym =>
    fsteps <;>
      ftactic =>
        first
        | (intro hf; cases hf)
        | (intro hres
           have hcl0 : h.cur_level = 0#64 := by c0_bound
           have hdm0 : h.dense_mode = 0#64 := by c0_bound
           have hcv_pos : 0 < h.cur_vars.toNat := by c0_bound
           have hun_lt : h.unassigned.toNat < h.cur_vars.toNat := by c0_bound
           have hsub : (h.cur_vars - h.unassigned).toNat =
               h.cur_vars.toNat - h.unassigned.toNat :=
             bv64_sub_toNat (Nat.le_of_lt hun_lt)
           have hmul : ((h.cur_vars - h.unassigned) * 10#64).toNat =
               (h.cur_vars.toNat - h.unassigned.toNat) * 10 := by
             rw [BitVec.toNat_mul, hsub, show (10#64 : BitVec 64).toNat = 10 from rfl,
               Nat.mod_eq_of_lt (by omega)]
           have hgt : BitVec.ult h.cur_vars ((h.cur_vars - h.unassigned) * 10#64) = true := hres
           rw [BitVec.ult_iff_toNat_lt, hmul] at hgt
           exact ⟨hcl0, hdm0, hcv_pos, hun_lt, by omega⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
