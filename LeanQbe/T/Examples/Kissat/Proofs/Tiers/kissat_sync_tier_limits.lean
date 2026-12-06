/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_sync_tier_limits
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_sync_tier_limits` (`Proofs.Tiers.kissat_sync_tier_limits`)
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

@[expose] public noncomputable def syncTierHdrOf (h : FullHdr)
    (ext1 : List (BitVec 64)) : FullHdr :=
  let t1 := ext1.getD m6WTier1 0#64
  let t2 := ext1.getD (m6WTier2 + 1) 0#64
  (h.set_tier1 t1).set_tier2 (if t2 < t1 then t1 else t2)

public theorem kissat_sync_tier_limits_wp_gen (Γ : Env)
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {PostExt : FullHdr → List (BitVec 64) → List (BitVec 64) → Prop}
    (hEnsure : EnsureWithCall Γ Ok PostExt) :
    ∀ (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext → Ok hp h R →
      ∀ (m : Mem 64) (Q : Post []) (X : XPost),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ (ext1 : List (BitVec 64)) (m' : Mem 64),
          M6Geom hp ext1 → M6ExtInitOk ext1 → (M6ExtInitOk ext → ext1 = ext) → PostExt h ext ext1 →
          (Eq ((syncTierHdrOf h ext1).At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ R) m' → Q () m') →
        Func.wp Γ kissat_sync_tier_limits_body (hp, ()) m Q X := by
  intro hp h ext R hgeom hok m Q X hm hQ
  unfold Func.wp kissat_sync_tier_limits_body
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
          refine wp_val_group ((if ext1[11] < ext1[8] then ext1[8] else ext1[11], ())) ?_ ?_
          · intro J
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => (
                apply hQ ext1 _ hgeom1 hi1 heq1 hpost1
                unfold syncTierHdrOf m6WTier1 m6WTier2
                simp only [show (10 + 1 : Nat) = 11 from rfl, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show 8 < ext1.length by omega),
                  List.getElem?_eq_getElem (show 11 < ext1.length by omega),
                  Option.getD_some]
                framecalc)
          · intro J hJ
            sym =>
              fsteps_nogrp
              all_goals ftactic => (
                simp only [show (64 / 8 : Nat) = 8 from rfl, show (88 / 8 : Nat) = 11 from rfl] at *
                split at hJ
                · first | exact hJ | contradiction
                · first | exact hJ | contradiction)))

public theorem kissat_sync_tier_limits_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, syncTierLimitsSpec xs m Q X → Func.wp Γ kissat_sync_tier_limits_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_sync_tier_limits_wp_gen Γ (ensureCall_of_spec hEnsure).toWith
    hp h ext R hgeom trivial m Q X hm ?_
  intro ext1 m' _ _ _ hpost hm'
  rw [hpost] at hm'
  exact hQ m' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
