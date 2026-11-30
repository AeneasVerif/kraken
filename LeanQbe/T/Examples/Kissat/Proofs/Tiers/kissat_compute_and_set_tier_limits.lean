/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_compute_and_set_tier_limits
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_compute_and_set_tier_limits`
(`Proofs.Tiers.kissat_compute_and_set_tier_limits`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem kissat_compute_and_set_tier_limits_wp_gen (Γ : Env)
    {InitPost W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop}
    (hMode : ComputeModeCall Γ InitPost W2b Ok Upd) :
    ∀ (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext → Ok hp h R →
      ∀ (m : Mem 64) (Q : Post []) (X : XPost),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ h' R' (ext' : List (BitVec 64)) (m' : Mem 64),
          Upd h R h' R' → M6Geom hp ext' → InitPost ext ext' →
          (M6ExtInitOk ext → W2b ext ext') →
          (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R') m' → Q () m') →
        Func.wp Γ kissat_compute_and_set_tier_limits_body (hp, ()) m Q X := by
  intro hp h ext R hgeom hok m Q X hm hQ
  unfold Func.wp kissat_compute_and_set_tier_limits_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_pure_group ?_ ?_
      · intro J xs
        rw [Blocks.get_here]
        sym =>
          fcall
          all_goals try ftactic => assumption
          fsteps_nogrp
          ftactic => (
            rename_i h1 R1 ext1 _ hupd1 hgeom1 hi1 hpres1
            apply hQ h1 R1 ext1
            · exact hupd1
            · exact hgeom1
            · exact hi1
            · exact hpres1
            · framecalc)
      · intro J hJ
        sym =>
          fsteps_nogrp
          all_goals ftactic => exact hJ _)

public theorem kissat_compute_and_set_tier_limits_wp (Γ : Env)
    (hMode : Γ.Has "kissat_compute_tier_limits_mode" computeTierLimitsModeSpec) :
    ∀ xs m Q X, computeAndSetTierLimitsSpec xs m Q X →
      Func.wp Γ kissat_compute_and_set_tier_limits_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_compute_and_set_tier_limits_wp_gen Γ (computeModeCall_of_spec hMode)
    hp h ext R hgeom trivial m Q X hm ?_
  rintro h' R' ext' m' ⟨⟨t1', t2', rfl⟩, rfl⟩ hgeom' hi' hpres hm'
  exact hQ t1' t2' ext' m' hgeom' hi' hpres hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
