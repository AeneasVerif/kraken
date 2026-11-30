/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_count_atoms
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Src.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_count_atoms` (`Proofs.Validate.bv_count_atoms`)

Proves `bv_count_atoms_wp` (`Γ`-parametric `Func.wp` soundness for `bv_count_atoms`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Validate

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Validate
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

private theorem countAtoms_zero_mono {bs : List UInt8} {k n : Nat} (hle : k ≤ n)
    (hk : countAtoms bs k = 0) : countAtoms bs n = 0 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact hk
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; exact hk
    · have hm := ih (by omega)
      unfold countAtoms
      simp [hm]

private theorem c0_read_u32_idx_norm {k : Nat} (hk : k < 2 ^ 32) :
    ((8 : BitVec 64) + ((BitVec.ofNat 32 k).setWidth 64 <<< (1 : Nat)) + 1).toNat =
      8 + 2 * k + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have h8 : (8 : BitVec 64).toNat = 8 := rfl
  rw [h1, h8, Nat.pow_one]
  omega

private theorem countAtoms_succ_eq (bs : List UInt8) (k : Nat) :
    countAtoms bs (k + 1) =
      (let prev := countAtoms bs k
      let vw := u32At bs (8 + 2 * k + 1)
      if (prev == 0 || decide (vw ≥ bvDimacsBound) ||
          decide (prev > bvDimacsBound - 1 - vw)) = true
      then 0 else prev + vw) := rfl

private theorem countAtoms_succ_zero {bs : List UInt8} {k : Nat}
    (_hk : countAtoms bs k ≠ 0)
    (hbad : u32At bs (8 + 2 * k + 1) ≥ bvDimacsBound ∨
      countAtoms bs k > bvDimacsBound - 1 - u32At bs (8 + 2 * k + 1)) :
    countAtoms bs (k + 1) = 0 := by
  rw [countAtoms_succ_eq]
  dsimp only
  split
  · rfl
  · exfalso
    rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases hbad with hb | hb
    · exact h (Or.inl (Or.inr hb))
    · exact h (Or.inr hb)

private theorem countAtoms_succ_ok {bs : List UInt8} {k : Nat}
    (_hk : countAtoms bs k ≠ 0)
    (h1 : u32At bs (8 + 2 * k + 1) < bvDimacsBound)
    (h2 : countAtoms bs k ≤ bvDimacsBound - 1 - u32At bs (8 + 2 * k + 1)) :
    countAtoms bs (k + 1) = countAtoms bs k + u32At bs (8 + 2 * k + 1) := by
  rw [countAtoms_succ_eq]
  dsimp only
  split
  · exfalso
    rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (h0 | h3) | h4 <;> omega
  · rfl

private theorem bv64_dimacs_sub_eq {w : Nat} (hw : w < bvDimacsBound) :
    ((268435456 : BitVec 64) - 1 - (BitVec.ofNat 32 w).setWidth 64) =
      BitVec.ofNat 64 (bvDimacsBound - 1 - w) := by
  unfold bvDimacsBound at hw ⊢
  apply BitVec.eq_of_toNat_eq
  have h1 : (268435456 : BitVec 64) - 1 = BitVec.ofNat 64 268435455 := by decide
  rw [h1, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : w < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 268435455 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 268435455 - w < 2 ^ 64)]
  omega

/-- WP soundness proof for `bv_count_atoms` against `bvCountAtomsSpec`. -/
public theorem bv_count_atoms_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec) :
    ∀ xs m Q X, bvCountAtomsSpec xs m Q X → Func.wp Γ bv_count_atoms_body xs m Q X := by
  rintro ⟨progPtr, nVars, ⟨⟩⟩ m Q X ⟨progBytes, R, hfit, hlen, hm, hQ⟩
  c0_hsteps_nogrp
  refine wp_while_state (α := Nat)
    (fun k => (BitVec.ofNat 64 (countAtoms progBytes k), BitVec.ofNat 32 k, ()))
    (fun k => nVars.toNat - k)
    (fun k ml => ml = m ∧ k ≤ nVars.toNat ∧ countAtoms progBytes k ≠ 0) ?_ ?_
  · intro J hJ
    c0_hsteps
    exact hJ 0 m ⟨rfl, Nat.zero_le _, by unfold countAtoms; omega⟩
  · intro J k ml ⟨hml, hk_le, hk_ne⟩ ih
    subst hml
    c0_hstraight
    c0_hsplit
    · have hk_lt : k < nVars.toNat := by c0_bound
      have hk32 : k < 2 ^ 32 := by omega
      c0_hstraight
      c0_call hRead
      refine ⟨progBytes, R, hfit, ?_, hm, ?_⟩
      · rw [c0_read_u32_idx_norm hk32]; omega
      · rw [c0_read_u32_idx_norm hk32]
        have hlt1 := countAtoms_lt progBytes k
        have hlt2 := u32At_lt progBytes (8 + 2 * k + 1)
        unfold u32Bound at hlt2
        have hlt1_64 : countAtoms progBytes k < 2 ^ 64 := by
          unfold bvDimacsBound at hlt1; omega
        have h268 : (268435456 : BitVec 64).toNat = 268435456 := rfl
        c0_hstraight
        c0_hsplit
        · have hw : u32At progBytes (8 + 2 * k + 1) ≥ bvDimacsBound := by
            unfold bvDimacsBound
            simp only [bv_c0, h268, Nat.mod_eq_of_lt hlt2] at hc
            omega
          have hk1_zero := countAtoms_succ_zero hk_ne (Or.inl hw)
          rw [countAtoms_zero_mono (by omega : k + 1 ≤ nVars.toNat) hk1_zero] at hQ
          exact hQ
        · have hw_lt : u32At progBytes (8 + 2 * k + 1) < bvDimacsBound := by
            unfold bvDimacsBound
            simp only [bv_c0, h268, Nat.mod_eq_of_lt hlt2] at hc
            omega
          clear hc
          have hsub := bv64_dimacs_sub_eq hw_lt
          have hsub_lt : bvDimacsBound - 1 - u32At progBytes (8 + 2 * k + 1) < 2 ^ 64 := by
            unfold bvDimacsBound at hw_lt ⊢; omega
          c0_hstraight
          refine head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
          · rw [hsub] at hc
            simp only [Arg.val, BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_of_lt hlt1_64, decide_eq_true_eq] at hc
            have hk1_zero := countAtoms_succ_zero hk_ne (Or.inr hc)
            rw [countAtoms_zero_mono (by omega : k + 1 ≤ nVars.toNat) hk1_zero] at hQ
            c0_hstraight
            exact hQ
          · c0_hstraight
            rw [hsub] at hc
            simp only [Arg.val, BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_of_lt hlt1_64, decide_eq_false_iff_not] at hc
            have hle : countAtoms progBytes k ≤
                bvDimacsBound - 1 - u32At progBytes (8 + 2 * k + 1) :=
              Nat.le_of_not_lt hc
            clear hc
            have hk1_eq := countAtoms_succ_ok hk_ne hw_lt hle
            have hk1_ne : countAtoms progBytes (k + 1) ≠ 0 := by
              rw [hk1_eq]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk_ne)
                (Nat.le_add_right ..))
            have hlt2_64 : u32At progBytes (8 + 2 * k + 1) < 2 ^ 64 :=
              Nat.lt_trans hlt2 (by decide)
            have hsum_lt : countAtoms progBytes k + u32At progBytes (8 + 2 * k + 1) < 2 ^ 64 := by
              unfold bvDimacsBound at hlt1 hw_lt
              exact Nat.lt_trans (Nat.add_lt_add hlt1 hw_lt) (by decide)
            have heq_end : BitVec.ofNat 64 (countAtoms progBytes k) +
                (BitVec.ofNat 32 (u32At progBytes (8 + 2 * k + 1))).setWidth 64 =
                BitVec.ofNat 64 (countAtoms progBytes (k + 1)) := by
              rw [hk1_eq]; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1_64,
                Nat.mod_eq_of_lt hlt2_64, Nat.mod_eq_of_lt hsum_lt]
            have heq_k : BitVec.ofNat 32 k + (1 : BitVec 32) = BitVec.ofNat 32 (k + 1) := by
              apply BitVec.eq_of_toNat_eq
              have hk1 : k + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hk_lt nVars.isLt
              have h1_32 : (1 : BitVec 32).toNat = 1 := rfl
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1_32,
                Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hk1]
            rw [heq_end, heq_k]
            exact ih (k + 1) ml (Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k))
              ⟨rfl, hk_lt, hk1_ne⟩
    · have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hk_le nVars.isLt
      rw [Nat.mod_eq_of_lt hk32] at hc
      have hk_eq : k = nVars.toNat := Nat.le_antisymm hk_le (Nat.le_of_not_lt hc)
      subst hk_eq
      simp only [wp]
      exact hQ

end LeanQbe.T.Examples.Bitblast.Proofs.Validate
