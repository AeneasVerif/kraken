/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bv_dec_len` (`Proofs.Tseitin.bv_dec_len`)

Proves `bv_dec_len_wp` (`Γ`-parametric `Func.wp` soundness for `bv_dec_len`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

/-- WP soundness proof for `bv_dec_len` against `bvDecLenSpec`. -/
public theorem bv_dec_len_wp (Γ : Env) :
    ∀ xs m Q X, bvDecLenSpec xs m Q X → Func.wp Γ bv_dec_len_body xs m Q X := by
  rintro ⟨v, ⟨⟩⟩ m Q X hQ
  unfold bvDecLenSpec at hQ
  dsimp only at hQ
  c0_hsteps_nogrp
  · have hlt : v.toNat < 10 := by c0_bv_omega [hc]
    rw [natToBytes_lt_10 hlt] at hQ
    exact hQ
  · have hge : 10 ≤ v.toNat := by c0_bv_omega [hc]
    clear hc
    refine wp_while_state (ts := [i32, i64]) (α := Nat × Nat)
      (fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 64 p.2, ()))
      (fun p => p.1)
      (fun p ml => ml = m ∧ p.1 < 2 ^ 32 ∧ p.2 ≤ 10 ∧
        (if p.1 = 0 then p.2 = (natToBytes v.toNat).length
         else p.2 + (natToBytes p.1).length = (natToBytes v.toNat).length))
      ?_ ?_
    · intro J hJ
      c0_hsteps
      have hof : BitVec.ofNat 32 v.toNat = v := BitVec.eq_of_toNat_eq (by simp)
      have h0 := hJ (v.toNat, 0) m ⟨rfl, v.isLt, by omega, by simp [show v.toNat ≠ 0 by omega]⟩
      simpa [hof] using h0
    · intro J ⟨vc, n⟩ ml ⟨hml, hvc32, hn10, hinv⟩ ih
      subst hml
      c0_hsteps_nogrp
      · have hpos : 0 < vc := by c0_bv_omega [hc, hvc32]
        clear hc
        simp only [Nat.ne_of_gt hpos, ↓reduceIte] at hinv
        have hn1 : n + 1 ≤ 10 := by
          by_cases h10 : vc < 10
          · have : (natToBytes vc).length = 1 := by rw [natToBytes_lt_10 h10]; simp
            have hle := natToBytes_length_le_10 v.isLt
            omega
          · have hge10 : 10 ≤ vc := by omega
            rw [natToBytes_ge_10 hge10] at hinv
            simp only [List.length_append, List.length_singleton] at hinv
            have hle := natToBytes_length_le_10 v.isLt
            have := natToBytes_length_pos (vc / 10)
            omega
        have hinv' : (if vc / 10 = 0 then n + 1 = (natToBytes v.toNat).length
            else n + 1 + (natToBytes (vc / 10)).length = (natToBytes v.toNat).length) := by
          by_cases h10 : vc < 10
          · have hdiv0 : vc / 10 = 0 := Nat.div_eq_of_lt h10
            have hlen1 : (natToBytes vc).length = 1 := by rw [natToBytes_lt_10 h10]; simp
            simp only [hdiv0, ↓reduceIte]; omega
          · have hge10 : 10 ≤ vc := by omega
            have hdiv0 : vc / 10 ≠ 0 := by omega
            rw [natToBytes_ge_10 hge10] at hinv
            simp only [List.length_append, List.length_singleton] at hinv
            simp only [hdiv0, ↓reduceIte]; omega
        have heq_v : BitVec.ofNat 32 vc / 10 = BitVec.ofNat 32 (vc / 10) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_udiv]
        have heq_n : BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)]
        have hstep := ih (vc / 10, n + 1) ml (Nat.div_lt_self hpos (by decide))
          ⟨rfl, by omega, hn1, hinv'⟩
        dsimp only at hstep ⊢
        rw [heq_v, heq_n]
        exact hstep
      · have hvc0 : vc = 0 := by c0_bv_omega [hc, hvc32]
        subst hvc0
        simp only [↓reduceIte] at hinv
        rw [hinv]
        exact hQ

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
