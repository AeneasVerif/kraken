/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_lit_bytes
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_lit_bytes` (`Proofs.Tseitin.bv_lit_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

open scoped LeanQbe.T.C0Grind

private theorem lit_bytes_eq (lit : BitVec 32) :
    BitVec.ofNat 64 (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length =
      (lit &&& 1).setWidth 64 +
        BitVec.ofNat 64 (natToBytes ((lit >>> 1) + 1).toNat).length + 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [encodeDimacsLit_length_bv, bv32_lsr1_add1_toNat, bv32_ushr1_eq_div2]
  have hlen := natToBytes_length_le_10 (n := lit.toNat / 2 + 1) (by have := lit.isLt; c0_grind)
  wnf_omega

/-- WP soundness proof for `bv_lit_bytes` against `bvLitBytesSpec`. -/
public theorem bv_lit_bytes_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec) :
    ∀ xs m Q X, bvLitBytesSpec xs m Q X → Func.wp Γ bv_lit_bytes_body xs m Q X := by
  rintro ⟨lit, ⟨⟩⟩ m Q X hQ
  unfold bvLitBytesSpec at hQ; dsimp only at hQ
  sym =>
    fsteps
    fcall! hDecLen
    fsteps
    ftactic => rwa [← lit_bytes_eq lit]

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
