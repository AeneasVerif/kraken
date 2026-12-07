/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_tier2_limit
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_get_tier2_limit` (`Proofs.Tiers.kissat_get_tier2_limit`)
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

@[expose] public def getTier2ValOf (ext1 : List (BitVec 64)) (vivify_mode : Bool) : BitVec 64 :=
  let t1 := ext1.getD m6WTier1 0#64
  let t2 := ext1.getD (m6WTier2 + if vivify_mode = true then 0 else 1) 0#64
  if t2 < t1 then t1 else t2

public theorem kissat_get_tier2_limit_wp_gen (Γ : Env)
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
          Q (getTier2ValOf ext1 vivify_mode, ()) m') →
        Func.wp Γ kissat_get_tier2_limit_body (hp, vivify_mode, ()) m Q X := by
  intro hp vivify_mode h ext R hgeom hok m Q X hm hQ
  unfold Func.wp kissat_get_tier2_limit_body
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
          refine wp_val_group ((if vivify_mode then 0#64 else 1#64), ()) ?_ ?_
          · intro J
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => (
                refine wp_val_group (getTier2ValOf ext1 vivify_mode, ()) ?_ ?_
                · intro J2
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    all_goals try ftactic => exact hgeom1
                    all_goals try ftactic => exact hi1
                    all_goals try ftactic => exact heq1
                    all_goals try ftactic => exact hpost1
                    all_goals try ftactic => framecalc
                · intro J2 hJ2
                  unfold getTier2ValOf m6WTier1 m6WTier2 at hJ2
                  cases vivify_mode
                  · sym =>
                      fsteps_nogrp
                      all_goals ftactic => (
                        have h_c1 :
                            (10 + (1#64).toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 11 := rfl
                        have h_c2 : ((10#64 + 1#64) * 8#64).toNat / 8 = 11 := rfl
                        simp only [Bool.false_eq_true, ↓reduceIte,
                          show (64 / 8 : Nat) = 8 from rfl] at *
                        try rw [h_c1] at *
                        try rw [h_c2] at *
                        simp only [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (show 8 < ext1.length by omega),
                          List.getElem?_eq_getElem (show 11 < ext1.length by omega),
                          Option.getD_some] at *
                        split at hJ2
                        · first | exact hJ2 | (rw [BitVec.lt_def] at *; contradiction)
                        · first | exact hJ2 | (rw [BitVec.lt_def] at *; contradiction))
                  · sym =>
                      fsteps_nogrp
                      all_goals ftactic => (
                        have h_c1 :
                            (10 + (0#64).toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 10 := rfl
                        have h_c2 : ((10#64 + 0#64) * 8#64).toNat / 8 = 10 := rfl
                        simp only [↓reduceIte, show (64 / 8 : Nat) = 8 from rfl,
                          show (10 + 0 : Nat) = 10 from rfl] at *
                        try rw [h_c1] at *
                        try rw [h_c2] at *
                        simp only [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (show 8 < ext1.length by omega),
                          List.getElem?_eq_getElem (show 10 < ext1.length by omega),
                          Option.getD_some] at *
                        split at hJ2
                        · first | exact hJ2 | (rw [BitVec.lt_def] at *; contradiction)
                        · first | exact hJ2 | (rw [BitVec.lt_def] at *; contradiction)))
          · intro J hJ
            cases vivify_mode
            · sym =>
                fsteps_nogrp
                all_goals ftactic => (
                  dsimp at hJ ⊢
                  first | exact hJ | contradiction)
            · sym =>
                fsteps_nogrp
                all_goals ftactic => (
                  dsimp at hJ ⊢
                  first | exact hJ | contradiction)))

public theorem kissat_get_tier2_limit_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, getTier2LimitSpec xs m Q X → Func.wp Γ kissat_get_tier2_limit_body xs m Q X := by
  rintro ⟨hp, vivify_mode, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_get_tier2_limit_wp_gen Γ (ensureCall_of_spec hEnsure).toWith
    hp vivify_mode h ext R hgeom trivial m Q X hm ?_
  intro ext1 m' _ _ _ hpost hm'
  rw [hpost] at hm' ⊢
  exact hQ m' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
