/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_ext_set64` (`Proofs.Limits.kissat_ext_set64`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem kissat_ext_set64_wp (_Γ : Env) :
    ∀ a m Q X, extSet64Spec a m Q X → Func.wp _Γ kissat_ext_set64_body a m Q X := by
  intro (hp, idx, val, ()) m Q X ⟨h, gu, R, hlen, hm, hQ⟩
  unfold Func.wp kissat_ext_set64_body
  sym =>
    fsteps
    · ftactic => (
        have hge : 63 ≤ idx.toNat := by assumption
        split
        · exfalso; omega
        · exact hm)
    · ftactic => (
        have hlt : ¬ (63 ≤ idx.toNat) := by assumption
        have hidx0 : (idx * 4#64).toNat / 4 = idx.toNat := by bv_omega
        have hidx1 : ((idx + 1#64) * 4#64).toNat / 4 = idx.toNat + 1 := by bv_omega
        split
        · unfold extSet64List
          rw [← hidx1, ← hidx0]
          subst_eqs
          rw [sep_assoc]
          assumption
        · exfalso; omega)

end LeanQbe.T.Examples.Kissat.Proofs.Limits
