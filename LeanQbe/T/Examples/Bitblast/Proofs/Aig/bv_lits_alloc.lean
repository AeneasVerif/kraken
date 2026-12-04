/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bv_lits_alloc` (`Proofs.Aig.bv_lits_alloc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.Aig

/-- WP soundness proof for `bv_lits_alloc` against `bvLitsAllocSpec`. -/
public theorem bv_lits_alloc_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsAllocSpec xs m Q X → Func.wp Γ bv_lits_alloc_body xs m Q X := by
  rintro ⟨h, count, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  c0_hstraight; c0_hsplit
  · have hoom_ne : hdr.oom ≠ 0#32 := by c0_bv_omega [hc]
    c0_hsteps
    rw [aig_ite_f (fun ⟨h0, _⟩ => hoom_ne h0)] at hQ
    dsimp only at hQ
    rw [aig_ite_t hoom_ne] at hQ
    have hhdr : { hdr with oom := hdr.oom } = hdr := by cases hdr; rfl
    rw [hhdr] at hQ
    exact hQ m hm
  have hoom0 : hdr.oom = 0#32 := by c0_bv_omega [hc]
  clear hc
  c0_hstraight
  refine wp_join0
    (fun m_oom => m_oom = m ∧
      ¬ (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
        count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
    ?_ ?_
  · intro _ m_oom ⟨hm_oom, hbad⟩
    subst hm_oom
    c0_hsteps
    rw [aig_ite_f (fun ⟨_, h1, h2⟩ => hbad ⟨h1, h2⟩)] at hQ
    dsimp only at hQ
    rw [aig_ite_f (by intro h; exact h hoom0)] at hQ
    exact hQ m hm
  · intro Joom hJoom
    c0_hstraight; c0_hsplit
    · have hgt : ¬ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by c0_bv_omega [hc]
      c0_hsteps
      exact hJoom m ⟨rfl, fun ⟨h1, _⟩ => hgt h1⟩
    have hle1 : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by c0_bv_omega [hc]
    clear hc; c0_hstraight; c0_hsplit
    · have hgt : ¬ count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat := by
        c0_bv_omega [hc, hle1]
      c0_hsteps
      exact hJoom m ⟨rfl, fun ⟨_, h2⟩ => hgt h2⟩
    have hle2 : count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat := by
      c0_bv_omega [hc, hle1]
    clear hc hJoom
    c0_hsteps
    have hadd : (hdr.lits_len.setWidth 64 + count.setWidth 64).setWidth 32 =
        hdr.lits_len + count := by
      apply BitVec.eq_of_toNat_eq; c0_bv_omega
    have hret : (hdr.lits_len.setWidth 64).setWidth 32 = hdr.lits_len := by
      apply BitVec.eq_of_toNat_eq; c0_bv_omega
    rw [hadd] at hm
    rw [hret]
    rw [aig_ite_t ⟨hoom0, hle1, hle2⟩] at hQ
    exact hQ m hm

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
