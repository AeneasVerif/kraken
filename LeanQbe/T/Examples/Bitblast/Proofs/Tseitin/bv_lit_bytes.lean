/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_lit_bytes
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bv_lit_bytes` (`Proofs.Tseitin.bv_lit_bytes`)

Proves `bv_lit_bytes_wp` (`Γ`-parametric `Func.wp` soundness for `bv_lit_bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

/-- WP soundness proof for `bv_lit_bytes` against `bvLitBytesSpec`. -/
public theorem bv_lit_bytes_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec) :
    ∀ xs m Q X, bvLitBytesSpec xs m Q X → Func.wp Γ bv_lit_bytes_body xs m Q X := by
  rintro ⟨lit, ⟨⟩⟩ m Q X hQ
  unfold bvLitBytesSpec at hQ
  dsimp only at hQ
  c0_hstraight
  c0_call hDecLen
  unfold bvDecLenSpec
  dsimp only
  c0_hsteps
  have h1 : BitVec.ofNat 64 (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length =
      (lit &&& 1).setWidth 64 +
        BitVec.ofNat 64 (natToBytes ((lit >>> 1) + 1).toNat).length + 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [encodeDimacsLit_length_bv, bv32_lsr1_add1_toNat]
    have hlen := natToBytes_length_le_10 (n := (lit >>> 1).toNat + 1) (by
      have := lit.isLt
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] at hlen
    have h1_64 : (1 : BitVec 64).toNat = 1 := rfl
    have ha := bv_c0_toNat_and_one_32 lit
    have hand_eq : (lit &&& 1).toNat = (lit &&& 1#32).toNat := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, h1_64, hand_eq,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [Nat.mod_eq_of_lt (by omega : (natToBytes (lit.toNat / 2 + 1)).length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (lit &&& 1#32).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega :
        (lit &&& 1#32).toNat + (natToBytes (lit.toNat / 2 + 1)).length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega :
        (lit &&& 1#32).toNat + (natToBytes (lit.toNat / 2 + 1)).length + 1 < 2 ^ 64)]
  rw [← h1]
  exact hQ

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
