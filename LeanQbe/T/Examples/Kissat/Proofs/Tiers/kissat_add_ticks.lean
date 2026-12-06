/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_add_ticks` (`Proofs.Tiers.kissat_add_ticks`)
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

public theorem kissat_add_ticks_wp_gen (Γ : Env)
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {PostExt : FullHdr → List (BitVec 64) → List (BitVec 64) → Prop}
    (hEnsure : EnsureWithCall Γ Ok PostExt) :
    ∀ (hp ticks : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext → Ok hp h R →
      ∀ (m : Mem 64) (Q : Post []) (X : XPost),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ (ext1 : List (BitVec 64)) (m' : Mem 64),
          M6Geom hp ext1 → M6ExtInitOk ext1 → (M6ExtInitOk ext → ext1 = ext) → PostExt h ext ext1 →
          (Eq ((addTicksHdr h ticks).At hp) ⋆
            array64 (hp - 2304#64)
              (ext1.set (addTicksIdx h.probing h.stable)
                (ext1.getD (addTicksIdx h.probing h.stable) 0#64 + ticks)) ⋆ R) m' →
          Q () m') →
        Func.wp Γ kissat_add_ticks_body (hp, ticks, ()) m Q X := by
  intro hp ticks h ext R hgeom hok m Q X hm hQ
  unfold Func.wp kissat_add_ticks_body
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
        · ftactic => (
            rename_i _ pk pk_h _ _
            have hne : h.probing ≠ 0#64 := by assumption
            have hpk : pk = ext1.set (addTicksIdx h.probing h.stable)
                (ext1.getD (addTicksIdx h.probing h.stable) 0#64 + ticks) := by
              rw [pk_h]
              unfold addTicksIdx
              simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, m6WmProbingTicks, m6WWmBase,
                show (232 / 8 : Nat) = 24 + 5 from rfl, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show 24 + 5 < ext1.length by omega),
                Option.getD_some]
            apply hQ ext1 _ hgeom1 hi1 heq1 hpost1
            unfold addTicksHdr
            simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
            rw [← hpk]
            framecalc)
        · ftactic => (
            refine wp_val_group ((if h.stable ≠ 0#64 then 7#64 else 6#64), ()) ?_ ?_
            · intro J
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic => (
                  rename_i _ pk pk_h _ _
                  have hpr : h.probing = 0#64 := by assumption
                  apply hQ ext1 _ hgeom1 hi1 heq1 hpost1
                  unfold addTicksHdr addTicksIdx
                  simp only [hpr, ne_eq, not_true_eq_false, ↓reduceIte,
                    m6WmStableTicks, m6WmFocusedTicks, m6WWmBase]
                  by_cases hst : h.stable = 0#64
                  · simp only [hst, eq_self, not_true_eq_false, ↓reduceIte] at pk_h ⊢
                    have hidx6 : (((24#64 + 6#64) * 8#64).toNat / 8) = 24 + 6 := rfl
                    simp only [hidx6] at pk_h
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (show 24 + 6 < ext1.length by omega),
                      Option.getD_some, ← pk_h]
                    framecalc
                  · simp only [hst, not_false_eq_true, ↓reduceIte] at pk_h ⊢
                    have hidx7 : (((24#64 + 7#64) * 8#64).toNat / 8) = 24 + 7 := rfl
                    simp only [hidx7] at pk_h
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (show 24 + 7 < ext1.length by omega),
                      Option.getD_some, ← pk_h]
                    framecalc)
            · intro J hJ
              by_cases hst : h.stable = 0#64
              · sym =>
                  fsteps_nogrp
                  all_goals ftactic => (
                    simp only [hst, eq_self, not_true_eq_false, ↓reduceIte] at hJ ⊢
                    first | exact hJ | contradiction)
              · sym =>
                  fsteps_nogrp
                  all_goals ftactic => (
                    simp only [hst, not_false_eq_true, ↓reduceIte] at hJ ⊢
                    first | exact hJ | contradiction)))

public theorem kissat_add_ticks_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, addTicksSpec xs m Q X → Func.wp Γ kissat_add_ticks_body xs m Q X := by
  rintro ⟨hp, ticks, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_add_ticks_wp_gen Γ (ensureCall_of_spec hEnsure).toWith
    hp ticks h ext R hgeom trivial m Q X hm ?_
  intro ext1 m' _ _ _ hpost hm'
  rw [hpost] at hm'
  exact hQ m' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
