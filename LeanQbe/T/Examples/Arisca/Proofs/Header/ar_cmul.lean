/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cmul
public import LeanQbe.T.Examples.Arisca.Spec.Header.u64_mul128
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_cmul` (`Arisca.Proofs.Header.ar_cmul`)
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

/-- WP soundness proof for `ar_cmul` against `arCmulSpec`. -/
public theorem ar_cmul_wp (Γ : Env)
    (hMul : Γ.Has "u64_mul128" u64Mul128Spec) :
    ∀ xs m Q X, arCmulSpec xs m Q X → Func.wp Γ ar_cmul_body xs m Q X := by
  rintro ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    ftactic =>
      refine wp_call_of_spec _ _ (hMul _ _ _ _ fun l h hm128 => ?_)
      sym =>
        fsteps
        ftactic =>
          rw [coeff128_mask hmasks]
          have hmul_eq : coeff128 s.modW al ah * coeff128 s.modW bl bh =
              BitVec.ofNat s.modW
                ((al.toNat + 2 ^ 64 * ah.toNat) * (bl.toNat + 2 ^ 64 * bh.toNat)) := by
            apply BitVec.eq_of_toNat_eq
            simp only [coeff128, BitVec.toNat_mul, BitVec.toNat_ofNat,
              Nat.mul_mod_mod, Nat.mod_mul_mod]
          rw [hmul_eq]
          apply coeff128_eq_of_mod128 hmasks.2.1
          have hpow : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
          have hh : (h + al * bh + ah * bl).toNat =
              (h.toNat + al.toNat * bh.toNat + ah.toNat * bl.toNat) % 2 ^ 64 := by
            simp [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod, Nat.mul_mod]
          rw [hh, hpow]
          have hm1 :
              (l.toNat +
                2 ^ 64 * ((h.toNat + al.toNat * bh.toNat + ah.toNat * bl.toNat) % 2 ^ 64)) %
                (2 ^ 64 * 2 ^ 64) =
              (l.toNat + 2 ^ 64 * (h.toNat + al.toNat * bh.toNat + ah.toNat * bl.toNat)) %
                (2 ^ 64 * 2 ^ 64) := by
            rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod,
              ← Nat.mul_mod_mul_left, ← Nat.add_mod]
          rw [hm1, ← hpow]
          have hrhs : (al.toNat + 2 ^ 64 * ah.toNat) * (bl.toNat + 2 ^ 64 * bh.toNat) =
              (al.toNat * bl.toNat + 2 ^ 64 * (al.toNat * bh.toNat + ah.toNat * bl.toNat)) +
                2 ^ 128 * (ah.toNat * bh.toNat) := by
            rw [hpow]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; ac_rfl
          change l.toNat + 2 ^ 64 * h.toNat = al.toNat * bl.toNat at hm128
          rw [hrhs, Nat.add_mul_mod_self_left, ← hm128]
          congr 1; simp only [Nat.mul_add]; ac_rfl

end LeanQbe.T.Examples.Arisca.Proofs.Header
