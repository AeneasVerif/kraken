/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_bump_delay
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_bump_delay` (`Proofs.Tiers.kissat_bump_delay`)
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

public theorem kissat_bump_delay_wp_gen (Γ : Env)
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    (hEnsure : EnsureWithCall Γ Ok (fun _ _ _ => True))
    (hW2b : W2bPresLaws W2b) :
    ∀ (hp id : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext → Ok hp h R →
      ∀ (m : Mem 64) (Q : Post []) (X : XPost),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ (ext' : List (BitVec 64)) (m' : Mem 64),
          M6Geom hp ext' → (M6ExtInitOk ext → M6ExtInitOk ext' ∧ W2b ext ext') →
          (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m') →
        Func.wp Γ kissat_bump_delay_body (hp, id, ()) m Q X := by
  intro hp id h ext R hgeom hok m Q X hm hQ
  unfold Func.wp kissat_bump_delay_body
  sym =>
    fsteps_nogrp
    · ftactic => (
        apply hQ ext
        · exact hgeom
        · exact fun hi => ⟨hi, hW2b.refl ext⟩
        · framecalc)
    · ftactic => (
        refine wp_call_of_spec _ _ ?_
        dsimp only [LeanQbe.T.vals, Arg.val]
        apply hEnsure
        refine ⟨h, ext, R, hgeom, hok, by framecalc, ?_⟩
        intro ext1 m1 hgeom1 hi1 heq1 _ hm1
        have hlen1 : ext1.length = 288 := hgeom1.len
        sym =>
          fsteps_nogrp
          ftactic => (
            refine wp_pure_group ?_ ?_
            · intro J xs
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic => (
                    rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ _
                    apply hQ pk2
                    · exact ⟨hgeom.cfg, by omega⟩
                    · intro hi
                      rw [pk2_h, pk1_h]
                      exact ⟨m6ExtInitOk_set_pos
                          (m6ExtInitOk_set_pos hi1 (by bv_omega) _) (by bv_omega) _,
                        hW2b.trans (by rw [heq1 hi]; exact hW2b.refl ext)
                          (hW2b.trans (hW2b.set_ge8 _ (by bv_omega) _)
                            (hW2b.set_ge8 _ (by bv_omega) _))⟩
                    · framecalc)
            · intro J hJ
              sym =>
                fsteps_nogrp
                all_goals ftactic => exact hJ _))

public theorem kissat_bump_delay_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, bumpDelaySpec xs m Q X → Func.wp Γ kissat_bump_delay_body xs m Q X := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  exact kissat_bump_delay_wp_gen Γ (ensureCall_of_spec hEnsure).toWithTrue specTiersW2bLaws
    hp id h ext R hgeom trivial m Q X hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
