/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_dzero` (`Arisca.Proofs.Driver.ar_dzero`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

/-- WP soundness proof for `ar_dzero` against `arDzeroSpec`. -/
public theorem ar_dzero_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arDzeroSpec xs m Q X → Func.wp Γ ar_dzero_body xs m Q X := by
  rintro ⟨dPtr, ⟨⟩⟩ m Q X ⟨d0, R, hlen0, hm, hQ⟩
  unfold Func.wp ar_dzero_body
  sym => fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (i, ()) ml => ∃ d : List (BitVec 64),
          i.toNat ≤ 16 ∧ d.length = d0.length ∧ d.drop 16 = d0.drop 16 ∧
          (∀ k < i.toNat, d.getD k 0#64 = 0#64) ∧ (array64 dPtr d ⋆ R) ml)
        (fun (i, ()) _ => 16 - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨d0, Nat.zero_le 16, rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
      · rcases hi with ⟨d, hle, hlen, hdrop, hzero, hml⟩
        sym =>
          fsteps
          · tactic => wnf_omega
          · tactic =>
              have hlt : i.toNat < 16 := by wnf_omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
              refine ⟨d.set i.toNat 0#64, by wnf_omega, by simp [hlen], ?_, ?_, ?_⟩
              · rw [List.drop_set_of_lt hlt, hdrop]
              · intro k hk
                rw [hi1] at hk
                by_cases hki : k = i.toNat
                · subst hki; exact d_getD_set_eq d 0#64 0#64 (by omega)
                · rw [getD_set_ne d 0#64 0#64 hki]; exact hzero k (by omega)
              · rename_i hm_s; fold_pk at hm_s; fperm hm_s
          · tactic =>
              have heq : i.toNat = 16 := by wnf_omega
              have hzero' : ∀ k < 16, d.getD k 0#64 = 0#64 := fun k hk => hzero k (heq ▸ hk)
              exact hQ d ml hlen hdrop hzero' (fun σ4 => denseEval64_zero σ4 d hzero') hml

end LeanQbe.T.Examples.Arisca.Proofs.Driver
