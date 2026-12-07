/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_update_tier_limits
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_update_tier_limits` (`Proofs.Tiers.kissat_update_tier_limits`)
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

public theorem kissat_update_tier_limits_wp_gen (Γ : Env)
    {InitPost W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop}
    (hEnsure : EnsureWithCall Γ Ok (fun _ _ _ => True))
    (hComp : ComputeSetCall Γ InitPost W2b Ok Upd)
    (hUpdRefl : ∀ h R, Upd h R h R) (hW2b : W2bPresLaws W2b)
    (hInitPost : ∀ ext₁ ext₂, M6ExtInitOk ext₁ → InitPost ext₁ ext₂ → M6ExtInitOk ext₂) :
    ∀ (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext → Ok hp h R →
      ∀ (m : Mem 64) (Q : Post []) (X : XPost),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ h' R' (ext' : List (BitVec 64)) (m' : Mem 64),
          Upd h R h' R' → M6Geom hp ext' → M6ExtInitOk ext' →
          (M6ExtInitOk ext → W2b ext ext') →
          (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R') m' → Q () m') →
        Func.wp Γ kissat_update_tier_limits_body (hp, ()) m Q X := by
  intro hp h ext R hgeom hok m Q X hm hQ
  unfold Func.wp kissat_update_tier_limits_body
  sym =>
    ftactic => (
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hEnsure
      refine ⟨h, ext, R, hgeom, hok, by framecalc, ?_⟩
      intro ext_ens m_ens hgeom_ens hi_ens heq_ens _ hm_ens
      have hlen1 : ext_ens.length = 288 := hgeom_ens.len
      sym =>
        fsteps_nogrp
        ftactic => (
          refine wp_join_group
            (fun _ m1 => ∃ h' R' ext', Upd h R h' R' ∧ M6Geom hp ext' ∧ M6ExtInitOk ext' ∧
              (M6ExtInitOk ext → W2b ext ext') ∧
              (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R') m1) ?_ ?_
          · rintro J _ m1 ⟨h', R', ext', hupd, hgeom', hi', hpres, hm1⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => exact hQ h' R' ext' m1 hupd hgeom' hi' hpres hm1
          · intro J hJ
            sym =>
              fsteps_nogrp
              · ftactic => (
                  refine wp_call_of_spec _ _ ?_
                  dsimp only [LeanQbe.T.vals, Arg.val]
                  apply hComp
                  refine ⟨h, ext_ens, R, hgeom_ens, hok, by framecalc, ?_⟩
                  intro h1 R1 ext1 m1 hupd1 hgeom1 hinit1 hpres1 hm1
                  have hi1 : M6ExtInitOk ext1 := hInitPost ext_ens ext1 hi_ens hinit1
                  have hlen_ext1 : ext1.length = 288 := hgeom1.len
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                      refine wp_pure_group ?_ ?_
                      · intro J2 xs
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => (
                            rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ _
                            refine ⟨h1, R1, pk2, hupd1, ⟨hgeom.cfg, by omega⟩, ?_, ?_, by framecalc⟩
                            · rw [pk2_h, pk1_h]
                              exact m6ExtInitOk_set_pos
                                (m6ExtInitOk_set_pos hi1 (by bv_omega) _) (by bv_omega) _
                            · intro hi
                              rw [pk2_h, pk1_h]
                              have h12 : W2b ext ext1 := by
                                rw [← heq_ens hi]
                                exact hpres1 hi_ens
                              exact hW2b.trans h12
                                (hW2b.trans (hW2b.set_ge8 _ (by bv_omega) _)
                                  (hW2b.set_ge8 _ (by bv_omega) _)))
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic => (
                              refine wp_pure_group ?_ ?_
                              · intro J3 xs3
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp)))
              · ftactic => (
                  refine ⟨h, R, ext_ens, hUpdRefl h R, hgeom_ens, hi_ens, ?_, by framecalc⟩
                  intro hi; rw [heq_ens hi]; exact hW2b.refl ext)))

public theorem kissat_update_tier_limits_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec)
    (hComp : Γ.Has "kissat_compute_and_set_tier_limits" computeAndSetTierLimitsSpec) :
    ∀ xs m Q X, updateTierLimitsSpec xs m Q X →
      Func.wp Γ kissat_update_tier_limits_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_update_tier_limits_wp_gen Γ (ensureCall_of_spec hEnsure).toWithTrue
    (computeSetCall_of_spec hComp) tierHdrUpdR_refl specTiersW2bLaws (fun _ _ _ hi => hi)
    hp h ext R hgeom trivial m Q X hm ?_
  rintro h' R' ext' m' ⟨⟨t1', t2', rfl⟩, rfl⟩ hgeom' hi' hpres hm'
  exact hQ t1' t2' ext' m' hgeom' hi' hpres hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
