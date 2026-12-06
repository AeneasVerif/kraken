/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_set_watermark` (`Proofs.Tiers.kissat_set_watermark`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem wmSetSpec_wp_on_gen (Γ : Env) (init : Bool)
    {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop}
    {PostExt : BitVec 64 → List (BitVec 64) → List (BitVec 64) → Prop}
    (hEnsure : EnsureWmOnWithCall init Γ Ok PostExt) :
    ∀ (h kind val sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      kind.toNat < 8 → M6ExtOk ext → (init = true → M6ExtInitOk ext) →
      (init = false → Ok h sw R) →
      ∀ (m : Mem 64) (Q : Post []), (wmMem init h sw ext ⋆ R) m →
        (∀ (ext1 : List (BitVec 64)) (m' : Mem 64),
          M6ExtOk ext1 → M6ExtInitOk ext1 → (M6ExtInitOk ext → ext1 = ext) →
          PostExt sw ext ext1 →
          (wmMem init h sw (ext1.set (m6WWmBase + kind.toNat) val) ⋆ R) m' → Q () m') →
        ∀ (X : XPost), Func.wp Γ kissat_set_watermark_body (h, kind, val, ()) m Q X := by
  intro h kind val sw ext R hkind hext hinit hok m Q hm hQ X
  unfold Func.wp kissat_set_watermark_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hEnsure
      refine ⟨sw, ext, R, hext, hinit, hok, ?_, ?_⟩
      · framecalc
      · intro ext1 m1 hext1 hi1 heq1 hpost1 hm1
        have hlen1 : ext1.length = 288 := hext1
        have hidx : (((24#64 + kind) * 8#64).toNat / 8) = m6WWmBase + kind.toNat := by
          simp only [m6WWmBase, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        cases init
        · rw [wmMem_false_eq] at hm1
          sym =>
            fsteps_nogrp
            · ftactic => (
                rename_i _ pk pk_h _ _
                rw [hidx] at pk_h
                apply hQ ext1 _ hext1 hi1 heq1 hpost1
                rw [wmMem_false_eq, ← pk_h]; framecalc)
        · rw [wmMem_true_eq] at hm1
          sym =>
            fsteps_nogrp
            · ftactic => (
                rename_i _ pk pk_h _ _
                rw [hidx] at pk_h
                apply hQ ext1 _ hext1 hi1 heq1 hpost1
                rw [wmMem_true_eq, ← pk_h]; framecalc))

public theorem wmSetSpec_wp_gen (Γ : Env)
    {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop}
    (hEnsure : EnsureWmCall Γ Ok) :
    ∀ (init : Bool) (h kind val sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      kind.toNat < 8 → M6ExtOk ext → (init = true → M6ExtInitOk ext) →
      (init = false → Ok h sw R) →
      ∀ (m : Mem 64) (Q : Post []), (wmMem init h sw ext ⋆ R) m →
        (∀ (ext' : List (BitVec 64)) (m' : Mem 64), M6ExtInitOk ext' →
          (M6ExtInitOk ext → ext' = ext.set (m6WWmBase + kind.toNat) val) →
          (¬ M6ExtInitOk ext →
            ext'[m6WWmBase + kind.toNat]? = some val ∧
            ∀ j, 26 ≤ j → j < 32 → j ≠ m6WWmBase + kind.toNat → ext'[j]? = some 0#64) →
          (wmMem init h sw ext' ⋆ R) m' → Q () m') →
        ∀ (X : XPost), Func.wp Γ kissat_set_watermark_body (h, kind, val, ()) m Q X := by
  intro init h kind val sw ext R hkind hext hinit hok m Q hm hQ X
  refine wmSetSpec_wp_on_gen Γ init (hEnsure.onWith init) h kind val sw ext R
    hkind hext hinit hok m Q hm ?_ X
  intro ext1 m' hext1 hi1 heq1 hpost1 hm'
  have hlen1 : ext1.length = 288 := hext1
  apply hQ (ext1.set (m6WWmBase + kind.toNat) val) m'
  · exact m6ExtInitOk_set_pos hi1 (by unfold m6WWmBase; omega) val
  · intro hi; rw [heq1 hi]
  · intro hnot
    refine ⟨by rw [List.getElem?_set_self]; simp [hlen1, m6WWmBase]; omega, ?_⟩
    intro j hj1 hj2 hjne
    rw [List.getElem?_set_ne (Ne.symm hjne), hpost1]
    exact m6Ensure_wm_zero sw hext hnot hj1 hj2
  · exact hm'

public theorem kissat_set_watermark_oob_wp (Γ : Env)
    (h kind val : BitVec 64) (hge : ¬ kind.toNat < 8) (m : Mem 64) (Q : Post []) (X : XPost)
    (hQ : Q () m) :
    Func.wp Γ kissat_set_watermark_body (h, kind, val, ()) m Q X := by
  unfold Func.wp kissat_set_watermark_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => exact hQ)

public theorem kissat_set_watermark_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, setWatermarkSpec xs m Q X → Func.wp Γ kissat_set_watermark_body xs m Q X := by
  rintro ⟨h, kind, val, ⟨⟩⟩ m Q X hspec
  dsimp only [setWatermarkSpec] at hspec
  split at hspec
  · rcases hspec with ⟨init, ext, sw, R, hkind, hext, hinit, hm, hQ⟩
    exact wmSetSpec_wp_gen Γ (ensureWmCall_of_spec hEnsure)
      init h kind val sw ext R hkind hext hinit (fun _ => trivial) m Q hm hQ X
  · rename_i hge
    exact kissat_set_watermark_oob_wp Γ h kind val hge m Q X hspec

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
