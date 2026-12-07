/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_get_watermark` (`Proofs.Tiers.kissat_get_watermark`)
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

public theorem wmGetSpec_wp_on_gen (Γ : Env) (init : Bool)
    {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop}
    {PostExt : BitVec 64 → List (BitVec 64) → List (BitVec 64) → Prop}
    (hEnsure : EnsureWmOnWithCall init Γ Ok PostExt) :
    ∀ (h kind sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      kind.toNat < 8 → M6ExtOk ext → (init = true → M6ExtInitOk ext) →
      (init = false → Ok h sw R) →
      ∀ (m : Mem 64) (Q : Post [i64]), (wmMem init h sw ext ⋆ R) m →
        (∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
          M6ExtOk ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → ext' = ext) →
          PostExt sw ext ext' →
          r = ext'[m6WWmBase + kind.toNat]?.getD 0#64 →
          (wmMem init h sw ext' ⋆ R) m' → Q (r, ()) m') →
        ∀ (X : XPost), Func.wp Γ kissat_get_watermark_body (h, kind, ()) m Q X := by
  intro h kind sw ext R hkind hext hinit hok m Q hm hQ X
  unfold Func.wp kissat_get_watermark_body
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
        cases init
        · rw [wmMem_false_eq] at hm1
          sym =>
            fsteps_nogrp
            · ftactic => (
                apply hQ _ ext1
                · exact hext1
                · exact hi1
                · exact heq1
                · exact hpost1
                · simp only [m6WWmBase,
                    List.getElem?_eq_getElem
                      (show 24 + kind.toNat < ext1.length by rw [hlen1]; bv_omega),
                    Option.getD_some]
                  congr 1; bv_omega
                · rw [wmMem_false_eq]; framecalc)
        · rw [wmMem_true_eq] at hm1
          sym =>
            fsteps_nogrp
            · ftactic => (
                apply hQ _ ext1
                · exact hext1
                · exact hi1
                · exact heq1
                · exact hpost1
                · simp only [m6WWmBase,
                    List.getElem?_eq_getElem
                      (show 24 + kind.toNat < ext1.length by rw [hlen1]; bv_omega),
                    Option.getD_some]
                  congr 1; bv_omega
                · rw [wmMem_true_eq]; framecalc))

public theorem wmGetSpec_wp_gen (Γ : Env)
    {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop}
    (hEnsure : EnsureWmCall Γ Ok) :
    ∀ (init : Bool) (h kind sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      kind.toNat < 8 → M6ExtOk ext → (init = true → M6ExtInitOk ext) →
      (init = false → Ok h sw R) →
      ∀ (m : Mem 64) (Q : Post [i64]), (wmMem init h sw ext ⋆ R) m →
        (∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
          M6ExtInitOk ext' → (M6ExtInitOk ext → ext' = ext) →
          (¬ M6ExtInitOk ext → ∀ j, 26 ≤ j → j < 32 → ext'[j]? = some 0#64) →
          r = ext'[m6WWmBase + kind.toNat]?.getD 0#64 →
          (wmMem init h sw ext' ⋆ R) m' → Q (r, ()) m') →
        ∀ (X : XPost), Func.wp Γ kissat_get_watermark_body (h, kind, ()) m Q X := by
  intro init h kind sw ext R hkind hext hinit hok m Q hm hQ X
  refine wmGetSpec_wp_on_gen Γ init (hEnsure.onWith init) h kind sw ext R
    hkind hext hinit hok m Q hm ?_ X
  intro r ext' m' _ hi' heq' hpost hr hm'
  exact hQ r ext' m' hi' heq'
    (fun hnot j hj1 hj2 => by rw [hpost]; exact m6Ensure_wm_zero sw hext hnot hj1 hj2) hr hm'

public theorem kissat_get_watermark_oob_wp (Γ : Env)
    (h kind : BitVec 64) (hge : ¬ kind.toNat < 8) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (0#64, ()) m) :
    Func.wp Γ kissat_get_watermark_body (h, kind, ()) m Q X := by
  unfold Func.wp kissat_get_watermark_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => exact hQ)

public theorem kissat_get_watermark_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, getWatermarkSpec xs m Q X → Func.wp Γ kissat_get_watermark_body xs m Q X := by
  rintro ⟨h, kind, ⟨⟩⟩ m Q X hspec
  dsimp only [getWatermarkSpec] at hspec
  split at hspec
  · rcases hspec with ⟨init, ext, sw, R, hkind, hext, hinit, hm, hQ⟩
    exact wmGetSpec_wp_gen Γ (ensureWmCall_of_spec hEnsure)
      init h kind sw ext R hkind hext hinit (fun _ => trivial) m Q hm hQ X
  · rename_i hge
    exact kissat_get_watermark_oob_wp Γ h kind hge m Q X hspec

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
