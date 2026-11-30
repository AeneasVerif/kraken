/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_tiers_ensure_init
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# FrameCalc WP Proof of `kissat_tiers_ensure_init` (`Proofs.Tiers.kissat_tiers_ensure_init`)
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

public theorem kissat_tiers_ensure_init_wp_gen (Γ : Env)
    {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop}
    {PostExt : BitVec 64 → List (BitVec 64) → Prop}
    (hInit : InitWithCall Γ Ok PostExt) :
    ∀ (init : Bool) (hp sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext → (init = true → M6ExtInitOk ext) → (init = false → Ok hp sw R) →
      ∀ (m : Mem 64) (Q : Post []) (X : XPost), (wmMem init hp sw ext ⋆ R) m →
        (∀ ext' m', M6ExtOk ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → ext' = ext) →
          (¬ M6ExtInitOk ext → PostExt sw ext') → (wmMem init hp sw ext' ⋆ R) m' → Q () m') →
        Func.wp Γ kissat_tiers_ensure_init_body (hp, ()) m Q X := by
  intro init hp sw ext R hext hinit hok m Q X hm hQ
  have hlen : ext.length = 288 := hext
  have h0eq : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
  unfold Func.wp kissat_tiers_ensure_init_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_join_group
        (fun _ m1 => ∃ ext', M6ExtOk ext' ∧ M6ExtInitOk ext' ∧
          (M6ExtInitOk ext → ext' = ext) ∧ (¬ M6ExtInitOk ext → PostExt sw ext') ∧
          (wmMem init hp sw ext' ⋆ R) m1) ?_ ?_
      · rintro J _ m1 ⟨ext', hext', hi', heq', hpost', hm1⟩
        rw [Blocks.get_here]
        exact hQ ext' m1 hext' hi' heq' hpost' hm1
      · intro J hJ
        by_cases hmag : ext[0]? = some m6Magic
        · have hex0 : ext[0] = 0x4D36484452455831#64 := by
            simp [h0eq, m6Magic] at hmag; exact hmag
          cases init
          · rw [wmMem_false_eq] at hm
            sym =>
              fsteps_nogrp
              all_goals try ftactic =>
                (refine ⟨ext, hext, ⟨hext, hmag⟩, fun _ => rfl,
                  fun hnot => absurd ⟨hext, hmag⟩ hnot, ?_⟩
                 rw [wmMem_false_eq]; framecalc)
          · rw [wmMem_true_eq] at hm
            sym =>
              fsteps_nogrp
              all_goals try ftactic =>
                (refine ⟨ext, hext, ⟨hext, hmag⟩, fun _ => rfl,
                  fun hnot => absurd ⟨hext, hmag⟩ hnot, ?_⟩
                 rw [wmMem_true_eq]; framecalc)
        · have hinitFalse : init = false := by
            cases init
            · rfl
            · exact absurd (hinit rfl).2 hmag
          subst hinitFalse
          have hex0 : ext[0] ≠ 0x4D36484452455831#64 := by
            simp [h0eq, m6Magic] at hmag; exact hmag
          rw [wmMem_false_eq] at hm
          sym =>
            fsteps_nogrp
            all_goals try ftactic => (rw [← wmMem_false_eq] at hm)
            all_goals try ftactic => (
              c0_hcall hInit
              refine ⟨sw, ext, R, hext, hok rfl, hm, ?_⟩
              intro ext' m' hext' hi' hpost' hm'
              sym =>
                fsteps_nogrp
                all_goals try ftactic =>
                  (refine ⟨ext', hext', hi', fun hi => absurd hi.2 hmag, fun _ => hpost', hm'⟩)))

public theorem kissat_tiers_ensure_init_wp (Γ : Env)
    (hInit : Γ.Has "kissat_tiers_init" tiersInitSpec) :
    ∀ xs m Q X, tiersEnsureInitSpec xs m Q X →
      Func.wp Γ kissat_tiers_ensure_init_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨init, sw, ext, R, hext, hinit, hm, hQ⟩
  refine kissat_tiers_ensure_init_wp_gen Γ (initCall_of_spec hInit).toWith
    init hp sw ext R hext hinit (fun _ => trivial) m Q X hm ?_
  intro ext' m' _ _ heq' hpost' hm'
  by_cases hmag : ext[0]? = some m6Magic
  · rw [heq' ⟨hext, hmag⟩, ← m6Ensure_of_init sw ⟨hext, hmag⟩] at hm'
    exact hQ m' hm'
  · have hnot : ¬ M6ExtInitOk ext := fun hi => hmag hi.2
    rw [hpost' hnot, show m6InitExt sw = m6Ensure sw ext by simp [m6Ensure, hmag]] at hm'
    exact hQ m' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
