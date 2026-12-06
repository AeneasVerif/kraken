/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_decision_rate_init` (`Proofs.Tiers.kissat_decision_rate_init`)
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

public theorem kissat_decision_rate_init_wp_gen (Γ : Env)
    {W2a : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {Upd : FullHdr → FullHdr → Prop}
    (hEnsure : EnsureWithCall Γ Ok (fun _ _ _ => True)) (hUpdRefl : ∀ h, Upd h h)
    (hW2a : W2aPresLaws W2a) :
    ∀ (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext → Ok hp h R →
      ∀ (m : Mem 64) (Q : Post []) (X : XPost),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ h' (ext' : List (BitVec 64)) (m' : Mem 64),
          Upd h h' → M6Geom hp ext' → M6ExtInitOk ext' →
          (M6ExtInitOk ext → W2a ext ext') →
          (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m') →
        Func.wp Γ kissat_decision_rate_init_body (hp, ()) m Q X := by
  intro hp h ext R hgeom hok m Q X hm hQ
  unfold Func.wp kissat_decision_rate_init_body
  sym =>
    ftactic => (
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hEnsure
      refine ⟨h, ext, R, hgeom, hok, by framecalc, ?_⟩
      intro ext1 m1 hgeom1 hi1 heq1 _ hm1
      have hlen1 : ext1.length = 288 := hgeom1.len
      sym =>
        fsteps_nogrp
        · ftactic => (
            apply hQ h ext1
            · exact hUpdRefl h
            · exact hgeom1
            · exact hi1
            · intro hi; rw [heq1 hi]; exact hW2a.refl ext
            · framecalc)
        · ftactic => (
            rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ _ _ pk3 pk3_h _ _ _
              pk4 pk4_h _ _ _ pk5 pk5_h _ _ _ pk6 pk6_h _ _ _ pk7 pk7_h _ _
            apply hQ h pk7
            · exact hUpdRefl h
            · exact ⟨hgeom.cfg, by omega⟩
            · rw [pk7_h, pk6_h, pk5_h, pk4_h, pk3_h, pk2_h, pk1_h]
              exact m6ExtInitOk_set_pos (m6ExtInitOk_set_pos (m6ExtInitOk_set_pos
                (m6ExtInitOk_set_pos (m6ExtInitOk_set_pos (m6ExtInitOk_set_pos
                (m6ExtInitOk_set_pos hi1 (by decide) _) (by decide) _) (by decide) _)
                (by decide) _) (by decide) _) (by decide) _) (by decide) _
            · intro hi
              rw [pk7_h, pk6_h, pk5_h, pk4_h, pk3_h, pk2_h, pk1_h]
              exact hW2a.trans (by rw [heq1 hi]; exact hW2a.refl ext)
                (hW2a.trans (hW2a.set_dr _ (by decide) (by decide) _)
                (hW2a.trans (hW2a.set_dr _ (by decide) (by decide) _)
                (hW2a.trans (hW2a.set_dr _ (by decide) (by decide) _)
                (hW2a.trans (hW2a.set_dr _ (by decide) (by decide) _)
                (hW2a.trans (hW2a.set_dr _ (by decide) (by decide) _)
                (hW2a.trans (hW2a.set_dr _ (by decide) (by decide) _)
                (hW2a.set_dr _ (by decide) (by decide) _)))))))
            · framecalc))

public theorem kissat_decision_rate_init_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, decisionRateInitSpec xs m Q X →
      Func.wp Γ kissat_decision_rate_init_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_decision_rate_init_wp_gen Γ (ensureCall_of_spec hEnsure).toWithTrue (fun _ => rfl)
    specTiersW2aLaws hp h ext R hgeom trivial m Q X hm ?_
  rintro h' ext' m' rfl hgeom' hi' hpres hm'
  exact hQ ext' m' hgeom' hi' hpres hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
