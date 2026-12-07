/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_tier1_limit
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_get_tier1_limit` (`Proofs.Tiers.kissat_get_tier1_limit`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers

@[expose] public def getTier1ValOf (stable : BitVec 64) (ext1 : List (BitVec 64))
    (vivify_mode : Bool) : BitVec 64 :=
  let st := if vivify_mode = true then 0 else if stable ≠ 0#64 then 1 else 0
  ext1.getD (m6WTier1 + st) 0#64

public theorem kissat_get_tier1_limit_wp_gen (Γ : Env)
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {PostExt : FullHdr → List (BitVec 64) → List (BitVec 64) → Prop}
    (hEnsure : EnsureWithCall Γ Ok PostExt) :
    ∀ (hp : BitVec 64) (vivify_mode : Bool) (h : FullHdr) (ext : List (BitVec 64))
      (R : Mem 64 → Prop), M6Geom hp ext → Ok hp h R →
      ∀ (m : Mem 64) (Q : Post [i64]) (X : XPost),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ (ext1 : List (BitVec 64)) (m' : Mem 64),
          M6Geom hp ext1 → M6ExtInitOk ext1 → (M6ExtInitOk ext → ext1 = ext) → PostExt h ext ext1 →
          (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ R) m' →
          Q (getTier1ValOf h.stable ext1 vivify_mode, ()) m') →
        Func.wp Γ kissat_get_tier1_limit_body (hp, vivify_mode, ()) m Q X := by
  intro hp vivify_mode h ext R hgeom hok m Q X hm hQ
  unfold Func.wp kissat_get_tier1_limit_body
  sym =>
    ftactic => (
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hEnsure
      refine ⟨h, ext, R, hgeom, hok, by framecalc, ?_⟩
      intro ext1 m1 hgeom1 hi1 heq1 hpost1 hm1
      have hlen1 : ext1.length = 288 := hgeom1.len
      sym =>
        fsteps_nogrp
        ftactic => (
          refine wp_val_group
            ((if vivify_mode then 0#64 else if h.stable ≠ 0#64 then 1#64 else 0#64), ()) ?_ ?_
          · intro J
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => (
                refine Eq.mpr (congrArg (fun x => Q (x, ()) _) ?_)
                  (hQ ext1 _ hgeom1 hi1 heq1 hpost1 (by framecalc))
                unfold getTier1ValOf m6WTier1
                cases vivify_mode <;> by_cases hst : h.stable = 0#64 <;>
                  simp [hst, List.getD, hlen1])
          · intro J hJ
            cases vivify_mode
            · sym =>
                fsteps_nogrp
                ftactic => (
                  refine wp_val_group ((if h.stable ≠ 0#64 then 1#64 else 0#64), ()) ?_ ?_
                  · intro J2
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                  · intro J2 hJ2
                    by_cases hst : h.stable = 0#64
                    · sym =>
                        fsteps_nogrp
                        all_goals ftactic => (
                          simp only [hst, not_true_eq_false, ↓reduceIte] at hJ2 ⊢
                          first | exact hJ2 | contradiction)
                    · sym =>
                        fsteps_nogrp
                        all_goals ftactic => (
                          simp only [hst, not_false_eq_true, ↓reduceIte] at hJ2 ⊢
                          first | exact hJ2 | contradiction))
            · sym =>
                fsteps_nogrp
                all_goals ftactic => (
                  dsimp at hJ ⊢
                  first | exact hJ | contradiction)))

public theorem kissat_get_tier1_limit_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, getTier1LimitSpec xs m Q X → Func.wp Γ kissat_get_tier1_limit_body xs m Q X := by
  rintro ⟨hp, vivify_mode, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_get_tier1_limit_wp_gen Γ (ensureCall_of_spec hEnsure).toWith
    hp vivify_mode h ext R hgeom trivial m Q X hm ?_
  intro ext1 m' _ _ _ hpost hm'
  rw [hpost] at hm' ⊢
  exact hQ m' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
