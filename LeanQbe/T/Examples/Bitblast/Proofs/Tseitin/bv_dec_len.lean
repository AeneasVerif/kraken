/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_dec_len` (`Proofs.Tseitin.bv_dec_len`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

open scoped LeanQbe.T.C0Grind

/-- WP soundness proof for `bv_dec_len` against `bvDecLenSpec`. -/
public theorem bv_dec_len_wp (Γ : Env) :
    ∀ xs m Q X, bvDecLenSpec xs m Q X → Func.wp Γ bv_dec_len_body xs m Q X := by
  rintro ⟨v, ⟨⟩⟩ m Q X hQ
  unfold bvDecLenSpec at hQ; dsimp only at hQ
  have hle := natToBytes_length_le_10 v.isLt
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : v.toNat < 10 := by c0_grind
        rwa [natToBytes_lt_10 hlt] at hQ
    · ftactic =>
        have hge : 10 ≤ v.toNat := by c0_grind
        refine wp_while_state (ts := [i32, i64]) (α := BitVec 32 × BitVec 64)
          (fun p => (p.1, p.2, ())) (fun p => p.1.toNat)
          (fun p ml => ml = m ∧ p.2.toNat ≤ 10 ∧
            (if p.1.toNat = 0 then p.2.toNat = (natToBytes v.toNat).length
             else p.2.toNat + (natToBytes p.1.toNat).length = (natToBytes v.toNat).length))
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              exact hJ (v, 0#64) m ⟨rfl, Nat.zero_le _, by simp [show v.toNat ≠ 0 by c0_grind]⟩
        · rintro J ⟨vc, n⟩ ml ⟨hml, hn10, hinv⟩ ih
          subst hml; dsimp only at hn10 hinv
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hpos : 0 < vc.toNat := by c0_grind
                simp only [Nat.ne_of_gt hpos, ↓reduceIte] at hinv
                have hdiv : (vc / (10 : BitVec 32)).toNat = vc.toNat / 10 := by
                  rw [BitVec.toNat_udiv, show (10 : BitVec 32).toNat = 10 from rfl]
                have hn1 : n.toNat + 1 ≤ 10 := by
                  by_cases h10 : vc.toNat < 10
                  · rw [natToBytes_lt_10 h10] at hinv; simp at hinv; c0_grind
                  · rw [natToBytes_ge_10 (by c0_grind)] at hinv
                    have := natToBytes_length_pos (vc.toNat / 10)
                    simp at hinv; c0_grind
                have hn_add : (n + (1 : BitVec 64)).toNat = n.toNat + 1 := by c0_grind
                refine ih (vc / 10, n + 1) _
                  (by dsimp only; rw [hdiv]; exact Nat.div_lt_self hpos (by decide))
                  ⟨rfl, by dsimp only; c0_grind, ?_⟩
                dsimp only; rw [hdiv, hn_add]
                by_cases h10 : vc.toNat < 10
                · rw [natToBytes_lt_10 h10] at hinv
                  simp [Nat.div_eq_of_lt h10] at hinv ⊢; c0_grind
                · rw [natToBytes_ge_10 (by c0_grind)] at hinv
                  simp [show vc.toNat / 10 ≠ 0 by c0_grind] at hinv ⊢; c0_grind
            · ftactic =>
                have hvc0 : vc.toNat = 0 := by c0_grind
                simp only [hvc0, ↓reduceIte] at hinv
                have hn_eq : n = BitVec.ofNat 64 (natToBytes v.toNat).length :=
                  BitVec.eq_of_toNat_eq
                    (by rw [hinv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind)])
                rwa [hn_eq]

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
