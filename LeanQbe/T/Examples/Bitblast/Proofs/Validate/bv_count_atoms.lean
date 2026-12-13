/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_count_atoms
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Src.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_count_atoms` (`Proofs.Validate.bv_count_atoms`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Validate

open LeanQbe.T LeanQbe.T.FC Std.ExtHashMap
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Validate
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

open scoped LeanQbe.T.C0Grind

private theorem countAtoms_zero_mono {bs : List UInt8} {k n : Nat} (hle : k ≤ n)
    (hk : countAtoms bs k = 0) : countAtoms bs n = 0 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by c0_grind
    subst hk0; exact hk
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; exact hk
    · unfold countAtoms; simp [ih (by c0_grind)]

private theorem countAtoms_succ_eq (bs : List UInt8) (k : Nat) :
    countAtoms bs (k + 1) =
      (let prev := countAtoms bs k
      let vw := u32At bs (8 + 2 * k + 1)
      if (prev == 0 || decide (vw ≥ bvDimacsBound) ||
          decide (prev > bvDimacsBound - 1 - vw)) = true
      then 0 else prev + vw) := rfl

private theorem countAtoms_succ_zero {bs : List UInt8} {k : Nat}
    (hbad : u32At bs (8 + 2 * k + 1) ≥ bvDimacsBound ∨
      countAtoms bs k > bvDimacsBound - 1 - u32At bs (8 + 2 * k + 1)) :
    countAtoms bs (k + 1) = 0 := by
  rw [countAtoms_succ_eq]; dsimp only; split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases hbad with hb | hb
    · exact False.elim (h (Or.inl (Or.inr hb)))
    · exact False.elim (h (Or.inr hb))

private theorem countAtoms_succ_ok {bs : List UInt8} {k : Nat}
    (hk : countAtoms bs k ≠ 0)
    (h1 : u32At bs (8 + 2 * k + 1) < bvDimacsBound)
    (h2 : countAtoms bs k ≤ bvDimacsBound - 1 - u32At bs (8 + 2 * k + 1)) :
    countAtoms bs (k + 1) = countAtoms bs k + u32At bs (8 + 2 * k + 1) := by
  rw [countAtoms_succ_eq]; dsimp only; split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (h0 | h3) | h4 <;> c0_grind
  · rfl

private theorem k_idx_toNat (k : BitVec 32) :
    ((8 : BitVec 64) + BitVec.setWidth 64 k <<< (1 : Nat) + (1 : BitVec 64)).toNat =
      8 + 2 * k.toNat + 1 := by
  wnf_omega

private theorem mod32_64_eq {x : Nat} (h : x < 4294967296) :
    x % 2 ^ 32 % 2 ^ 64 = x := by
  have h32 : x < 2 ^ 32 := Nat.lt_of_lt_of_eq h (by rfl)
  have h64 : x < 2 ^ 64 := Nat.lt_trans h (by decide)
  rw [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]

private theorem dimacs_sub_bv {vw : Nat} (h : vw < 268435456) :
    ((268435456 : BitVec 64) - (1 : BitVec 64)) - (BitVec.ofNat 32 vw).setWidth 64 =
      BitVec.ofNat 64 (268435455 - vw) := by
  apply BitVec.eq_of_toNat_eq
  have h64 : 268435456 < 2 ^ 64 := by decide
  have h32 : 268435456 < 2 ^ 32 := by decide
  have h1 : ((268435456 : BitVec 64) - (1 : BitVec 64)).toNat = 268435455 := rfl
  have h2 : ((BitVec.ofNat 32 vw).setWidth 64).toNat = vw := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h h32)]
  have hle : (BitVec.ofNat 32 vw).setWidth 64 ≤ (268435456 : BitVec 64) - (1 : BitVec 64) := by
    rw [BitVec.le_def, h1, h2]; c0_grind
  rw [BitVec.toNat_sub_of_le hle, h1, h2, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by c0_grind) h64)]

/-- WP soundness proof for `bv_count_atoms` against `bvCountAtomsSpec`. -/
public theorem bv_count_atoms_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec) :
    ∀ xs m Q X, bvCountAtomsSpec xs m Q X → Func.wp Γ bv_count_atoms_body xs m Q X := by
  rintro ⟨progPtr, nVars, ⟨⟩⟩ m Q X ⟨progBytes, R, hfit, hlen, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := BitVec 64 × BitVec 32)
        (fun st => (st.1, st.2, ()))
        (fun st => nVars.toNat - st.2.toNat)
        (fun st ml => ml = m ∧ st.2.toNat ≤ nVars.toNat ∧
          st.1.toNat = countAtoms progBytes st.2.toNat ∧
          countAtoms progBytes st.2.toNat ≠ 0) ?_ ?_
      · intro J hJ
        sym =>
          fsteps
          ftactic =>
            exact hJ (1#64, 0#32) m
              ⟨rfl, Nat.zero_le _, by simp [countAtoms], by simp [countAtoms]⟩
      · rintro J ⟨aend, k⟩ ml ⟨hml, hk_le, haend, hk_ne⟩ ih
        subst ml; dsimp only at hk_le haend hk_ne
        have hlt1 := countAtoms_lt progBytes k.toNat
        have hlt2 := u32At_lt progBytes (8 + 2 * k.toNat + 1)
        unfold u32Bound at hlt2; unfold bvDimacsBound at hlt1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k.toNat < nVars.toNat := by assumption
              have hidx := k_idx_toNat k
              refine wp_call_of_spec _ _ (hRead _ _ _ _ ⟨progBytes, R, hfit, ?_, hm, ?_⟩)
              · dsimp only [Arg.val]; rw [hidx]; c0_grind
              · dsimp only [Arg.val]; rw [hidx]
                sym =>
                  fstep; fstep; fstep
                  · fsteps
                    ftactic =>
                      simp only [BitVec.reduceToNat, mod32_64_eq hlt2] at hc
                      have hw : u32At progBytes (8 + 2 * k.toNat + 1) ≥ bvDimacsBound := hc
                      have hk1_z := countAtoms_succ_zero (k := k.toNat) (Or.inl hw)
                      rwa [countAtoms_zero_mono (by omega : k.toNat + 1 ≤ nVars.toNat) hk1_z] at hQ
                  · fstep; fstep; fstep
                    ftactic =>
                      simp only [BitVec.reduceToNat, mod32_64_eq hlt2] at hc
                      have hw_lt : u32At progBytes (8 + 2 * k.toNat + 1) < 268435456 :=
                        Nat.lt_of_not_le hc
                      clear hc
                      rw [dimacs_sub_bv hw_lt]
                      have hsub64 : 268435455 - u32At progBytes (8 + 2 * k.toNat + 1) < 2 ^ 64 :=
                        Nat.lt_of_le_of_lt
                          (Nat.sub_le 268435455 (u32At progBytes (8 + 2 * k.toNat + 1)))
                          (by decide)
                      sym =>
                        fsteps
                        · ftactic =>
                            rw [Nat.mod_eq_of_lt hsub64, haend] at hc
                            have hgt : countAtoms progBytes k.toNat >
                                bvDimacsBound - 1 - u32At progBytes (8 + 2 * k.toNat + 1) := by
                              unfold bvDimacsBound; exact hc
                            have hk1_z := countAtoms_succ_zero (k := k.toNat) (Or.inr hgt)
                            rwa [countAtoms_zero_mono (by omega : k.toNat + 1 ≤ nVars.toNat) hk1_z]
                              at hQ
                        · ftactic =>
                            rw [Nat.mod_eq_of_lt hsub64, haend] at hc
                            have hle : countAtoms progBytes k.toNat ≤
                                bvDimacsBound - 1 - u32At progBytes (8 + 2 * k.toNat + 1) := by
                              unfold bvDimacsBound; exact Nat.le_of_not_lt hc
                            have hvw_bv :
                                ((BitVec.ofNat 32
                                  (u32At progBytes (8 + 2 * k.toNat + 1))).setWidth 64).toNat =
                                  u32At progBytes (8 + 2 * k.toNat + 1) := by
                              rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq hlt2 rfl)]
                            have hk1_eq := countAtoms_succ_ok hk_ne
                              (show u32At progBytes (8 + 2 * k.toNat + 1) < bvDimacsBound
                                from hw_lt) hle
                            have hk1_nat : (k + 1#32).toNat = k.toNat + 1 := by
                              have := nVars.isLt
                              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by c0_grind)]
                            let vw32 := BitVec.ofNat 32 (u32At progBytes (8 + 2 * k.toNat + 1))
                            have ha1 : (aend + vw32.setWidth 64).toNat =
                                countAtoms progBytes (k.toNat + 1) := by
                              have hsum : countAtoms progBytes (k.toNat + 1) < 268435456 := by
                                unfold bvDimacsBound at hle; c0_grind
                              have h64 : 268435456 < 2 ^ 64 := by decide
                              rw [BitVec.toNat_add, haend, hvw_bv, ← hk1_eq,
                                Nat.mod_eq_of_lt (Nat.lt_trans hsum h64)]
                            refine ih (aend + vw32.setWidth 64, k + 1#32) m
                              (by dsimp only; rw [hk1_nat]; c0_grind)
                              ⟨rfl, by dsimp only; rw [hk1_nat]; c0_grind,
                                by dsimp only; rw [ha1, hk1_nat], ?_⟩
                            dsimp only; rw [hk1_nat, hk1_eq]; c0_grind
          · ftactic =>
              have hk_eq : k.toNat = nVars.toNat := by c0_grind
              have ha_bv : aend = BitVec.ofNat 64 (countAtoms progBytes nVars.toNat) := by
                apply BitVec.eq_of_toNat_eq; rw [haend, hk_eq, BitVec.toNat_ofNat]
                have hca := countAtoms_lt progBytes nVars.toNat
                unfold bvDimacsBound at hca
                have h64 : 268435456 < 2 ^ 64 := by decide
                exact (Nat.mod_eq_of_lt (Nat.lt_trans hca h64)).symm
              rwa [ha_bv]

end LeanQbe.T.Examples.Bitblast.Proofs.Validate
