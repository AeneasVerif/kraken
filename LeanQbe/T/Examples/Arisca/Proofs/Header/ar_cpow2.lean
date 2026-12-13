/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cpow2
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# WP Soundness Proof for `ar_cpow2` (`Arisca.Proofs.Header.ar_cpow2`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

private theorem coeff128_pow2_lo (n : Nat) (e : BitVec 32) (hlt : e.toNat < 64) :
    coeff128 n ((1 : BitVec 64) <<< ((BitVec.setWidth 64 e).toNat % 64)) 0 =
      BitVec.ofNat n (2 ^ e.toNat) := by
  have h1 : ((1 : BitVec 64) <<< ((BitVec.setWidth 64 e).toNat % 64)).toNat = 2 ^ e.toNat := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : e.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)]
  rw [coeff128, h1, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]

private theorem coeff128_pow2_hi (n : Nat) (e : BitVec 32) (hge64 : 64 ≤ e.toNat)
    (hlt128 : e.toNat < 128) :
    coeff128 n 0 ((1 : BitVec 64) <<< ((BitVec.setWidth 64 (e - 64)).toNat % 64)) =
      BitVec.ofNat n (2 ^ e.toNat) := by
  have hsub : (e - 64).toNat = e.toNat - 64 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge64)
  have hlt2 : e.toNat - 64 < 64 := by omega
  have h1 : ((1 : BitVec 64) <<< ((BitVec.setWidth 64 (e - 64)).toNat % 64)).toNat =
      2 ^ (e.toNat - 64) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hsub,
      show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : e.toNat - 64 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt2, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt2)]
  rw [coeff128, h1, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add,
    ← Nat.pow_add, Nat.add_sub_cancel' hge64]

/-- WP soundness proof for `ar_cpow2` against `arCpow2Spec`. -/
public theorem ar_cpow2_wp (Γ : Env) :
    ∀ xs m Q X, arCpow2Spec xs m Q X → Func.wp Γ ar_cpow2_body xs m Q X := by
  rintro ⟨cx, e, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    · ftactic =>
        have hlt : e.toNat < 64 := by wnf_omega
        have hlt128 : e.toNat < 128 := by omega
        rw [coeff128_mask hmasks]
        simp only [hlt128, ↓reduceIte]
        exact coeff128_pow2_lo s.modW e hlt
    · ftactic =>
        have hge64 : 64 ≤ e.toNat := by wnf_omega
        have hlt128 : e.toNat < 128 := by wnf_omega
        rw [coeff128_mask hmasks]
        simp only [hlt128, ↓reduceIte]
        exact coeff128_pow2_hi s.modW e hge64 hlt128
    · ftactic =>
        have hge128 : ¬ e.toNat < 128 := by wnf_omega
        rw [coeff128_mask hmasks]
        simp only [hge128, ↓reduceIte]
        exact coeff128_zero _

end LeanQbe.T.Examples.Arisca.Proofs.Header
