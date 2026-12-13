/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_rd32
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.BytesWord

/-!
# WP Soundness Proof for `ar_rd32` (`Arisca.Proofs.Header.ar_rd32`)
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

private theorem u32LE_bv32 (b0 b1 b2 b3 : UInt8) :
    b0.toBitVec.setWidth 32 |||
      (b1.toBitVec.setWidth 32 <<< (8 : Nat)) |||
      (b2.toBitVec.setWidth 32 <<< (16 : Nat)) |||
      (b3.toBitVec.setWidth 32 <<< (24 : Nat)) =
      BitVec.ofNat 32 (u32LE b0 b1 b2 b3) := by
  have hb (b : UInt8) : b.toBitVec = BitVec.ofNat 8 b.toNat :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hb b0, hb b1, hb b2, hb b3, FC.BytesU32.u32OfBytesLE_pack]
  congr 1; unfold u32LE FC.BytesU32.u32OfBytesLE; omega

/-- WP soundness proof for `ar_rd32` against `arRd32Spec`. -/
public theorem ar_rd32_wp (Γ : Env) :
    ∀ xs m Q X, arRd32Spec xs m Q X → Func.wp Γ ar_rd32_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨base, bs, off, R, rfl, hfit, hlen, hm, hQ⟩
  sym =>
    fsteps
    ftactic =>
      refine Eq.mpr ?_ hQ
      congr 2
      simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
      exact u32LE_bv32 _ _ _ _

end LeanQbe.T.Examples.Arisca.Proofs.Header
