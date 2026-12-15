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
# WP Soundness Proof for `ar_dlit` (`Arisca.Proofs.Driver.ar_dlit`)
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

/-- WP soundness proof for `ar_dlit` against `arDlitSpec`. -/
public theorem ar_dlit_wp (Γ : LeanQbe.T.Env)
    (hDzero : Γ.Has "ar_dzero" arDzeroSpec) :
    ∀ xs m Q X, arDlitSpec xs m Q X → Func.wp Γ ar_dlit_body xs m Q X := by
  rintro ⟨dPtr, j, neg, ⟨⟩⟩ m Q X ⟨d0, R, hlen0, hj4, hm, hQ⟩
  have hshl_toNat : ((1 : BitVec 32) <<< (j.toNat % 32)).toNat = 2 ^ j.toNat := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : j.toNat < 32), Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans (two_pow_lt_16 hj4) (by decide))]
  have hshl_lt : ((1 : BitVec 32) <<< (j.toNat % 32)).toNat < 16 := by
    rw [hshl_toNat]; exact two_pow_lt_16 hj4
  sym =>
    fsteps_nogrp
    fcall hDzero
    ftactic =>
      rename_i d1 m1 hlen1 hdrop1 hz1 _
      have h0_lt : 0 < d1.length := by omega
      have hshl_d1 : ((1 : BitVec 32) <<< (j.toNat % 32)).toNat < d1.length := by omega
      have hshl_d2 : ((1 : BitVec 32) <<< (j.toNat % 32)).toNat < (d1.set 0 1#64).length := by
        rw [List.length_set]; exact hshl_d1
      sym =>
        fsteps
        · tactic =>
            let d2 := (d1.set 0 1#64).set ((1 : BitVec 32) <<< (j.toNat % 32)).toNat (0#64 - 1#64)
            have hpow_ne0 : 2 ^ j.toNat ≠ 0 := two_pow_ne_zero j.toNat
            have h0_eq : d2.getD 0 0#64 = 1#64 := by
              dsimp only [d2]
              rw [getD_set_ne _ 0#64 _ (by rw [hshl_toNat]; exact hpow_ne0.symm),
                d_getD_set_eq d1 0#64 1#64 h0_lt]
            have h1_eq : d2.getD (2 ^ j.toNat) 0#64 = -1#64 := by
              dsimp only [d2]
              rw [← hshl_toNat, d_getD_set_eq (d1.set 0 1#64) 0#64 _ hshl_d2]; decide
            have hrest : ∀ k < 16, k ≠ 0 → k ≠ 2 ^ j.toNat → d2.getD k 0#64 = 0#64 := by
              intro k hk h0 h1
              dsimp only [d2]
              rw [getD_set_ne _ 0#64 _ (by rw [hshl_toNat]; exact h1),
                getD_set_ne _ 0#64 _ h0, hz1 k hk]
            refine hQ d2 _ (by simp [d2, hlen1]) ?_ (fun σ4 => ?_) ?_
            · dsimp only [d2]
              rw [List.drop_set_of_lt hshl_lt, List.drop_set_of_lt (by decide), hdrop1]
            · rw [ite_eq_left (fun h => ‹neg ≠ 0#32› (by simpa using h))]
              exact denseEval64_lit_neg σ4 d2 hj4 h0_eq h1_eq hrest
            · rename_i hm_s; (iterate 2 fold_pk at hm_s)
              dsimp only [d2]; rw [hshl_toNat]; fperm hm_s
        · tactic =>
            let d2 := d1.set ((1 : BitVec 32) <<< (j.toNat % 32)).toNat 1#64
            have h1_eq : d2.getD (2 ^ j.toNat) 0#64 = 1#64 := by
              dsimp only [d2]; rw [← hshl_toNat, d_getD_set_eq d1 0#64 1#64 hshl_d1]
            have hrest : ∀ k < 16, k ≠ 2 ^ j.toNat → d2.getD k 0#64 = 0#64 := by
              intro k hk h1
              dsimp only [d2]
              rw [getD_set_ne d1 0#64 1#64 (by rw [hshl_toNat]; exact h1), hz1 k hk]
            refine hQ d2 _ (by simp [d2, hlen1]) ?_ (fun σ4 => ?_) ?_
            · dsimp only [d2]; rw [List.drop_set_of_lt hshl_lt, hdrop1]
            · rw [ite_eq_right (fun h => h ‹neg = 0#32›)]
              exact denseEval64_lit_pos σ4 d2 hj4 h1_eq hrest
            · rename_i hm_s; fold_pk at hm_s; dsimp only [d2]; rw [hshl_toNat]; fperm hm_s

end LeanQbe.T.Examples.Arisca.Proofs.Driver
