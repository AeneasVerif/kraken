/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_dir
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Soundness Proof for `kissat_find_equivalence_gate`
(`Proofs.Gates.kissat_find_equivalence_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-- Canonical FrameCalc WP proof for `kissat_find_equivalence_gate` via
`kissat_find_equivalence_gate_dir`. -/
public theorem kissat_find_equivalence_gate_wp (Γ : Env)
    (hDir : Γ.Has "kissat_find_equivalence_gate_dir" findEquivalenceGateDirSpec) :
    ∀ a m Q X, findEquivalenceGateSpec a m Q X →
      Func.wp Γ kissat_find_equivalence_gate_body a m Q X := by
  rintro ⟨hp, np, nn, ⟨⟩⟩ m0 Q X
    ⟨h, vals, lm, scr, nv, R, hvals, hlm, hlm_clr, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  unfold Func.wp kissat_find_equivalence_gate_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_call_of_spec _ _ (hDir (hp, np, nn, false, ()) m0 _ X
        ⟨h, vals, lm, scr, nv, R, hvals, hlm, hlm_clr, hscr, hnp, hnn, hp_ok, hn_ok, hm0,
          fun ok lm' scr' m' hlen hclr hfr hm' => hQ ok lm' scr' m' hlen hclr hfr hm'⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Gates
