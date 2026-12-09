/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Src.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.Bytes

/-!
# WP Soundness Proof for `bv_read_u32` (`Proofs.Validate.bv_read_u32`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Validate

open LeanQbe.T LeanQbe.T.FC Std.ExtHashMap
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Src.Validate
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

open scoped LeanQbe.T.C0Grind

private theorem bv32_or_add {a b : BitVec 32} (h : a &&& b = 0#32) : a ||| b = a + b :=
  (BitVec.add_eq_or_of_and_eq_zero a b h).symm

private theorem u32OfBytesLE_bv32 (b0 b1 b2 b3 : UInt8) :
    (BitVec.ofNat 8 b0.toNat).setWidth 32 |||
      ((BitVec.ofNat 8 b1.toNat).setWidth 32 <<< (8 : Nat)) |||
      ((BitVec.ofNat 8 b2.toNat).setWidth 32 <<< (16 : Nat)) |||
      ((BitVec.ofNat 8 b3.toNat).setWidth 32 <<< (24 : Nat)) =
      BitVec.ofNat 32 (u32OfBytesLE b0 b1 b2 b3) := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  rw [bv32_or_add (by c0_bv_bit_grind), bv32_or_add (by c0_bv_bit_grind),
    bv32_or_add (by c0_bv_bit_grind)]
  apply BitVec.eq_of_toNat_eq; unfold u32OfBytesLE; wnf_omega

private theorem u32At_eq_of_lt (bs : List UInt8) (idx : Nat) (h : 4 * (idx + 1) ≤ bs.length) :
    u32At bs idx =
      u32OfBytesLE (bs[4 * idx]'(by c0_grind)) (bs[4 * idx + 1]'(by c0_grind))
        (bs[4 * idx + 2]'(by c0_grind)) (bs[4 * idx + 3]'(by c0_grind)) := by
  unfold u32At
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by c0_grind : 4 * idx < bs.length),
    List.getElem?_eq_getElem (by c0_grind : 4 * idx + 1 < bs.length),
    List.getElem?_eq_getElem (by c0_grind : 4 * idx + 2 < bs.length),
    List.getElem?_eq_getElem (by c0_grind : 4 * idx + 3 < bs.length),
    Option.getD_some]

private theorem bv8_ofInt_ofBytes_take1_drop {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))) =
      BitVec.ofNat 8 (bs[k]'hk).toNat := by
  have hdrop : List.take 1 (List.drop k bs) = [bs[k]'hk] := by
    induction bs generalizing k with
    | nil => contradiction
    | cons _ _ ih => cases k with | zero => simp | succ _ => exact ih (by simpa using hk)
  rw [hdrop]; apply BitVec.eq_of_toNat_eq
  have := (bs[k]'hk).toNat_lt; simp [Int.ofBytes]

/-- WP soundness proof for `bv_read_u32` against `bvReadU32Spec`. -/
public theorem bv_read_u32_wp (Γ : Env) :
    ∀ xs m Q X, bvReadU32Spec xs m Q X → Func.wp Γ bv_read_u32_body xs m Q X := by
  rintro ⟨progPtr, idx, ⟨⟩⟩ m Q X ⟨progBytes, R, hfit, hlen, hm, hQ⟩
  sym =>
    fsteps
    ftactic =>
      have hres := u32OfBytesLE_bv32 (progBytes[4 * idx.toNat]'(by c0_grind))
        (progBytes[4 * idx.toNat + 1]'(by c0_grind)) (progBytes[4 * idx.toNat + 2]'(by c0_grind))
        (progBytes[4 * idx.toNat + 3]'(by c0_grind))
      rw [← u32At_eq_of_lt progBytes idx.toNat hlen] at hres
      dsimp +zetaDelta only
      rw [bv8_ofInt_ofBytes_take1_drop (by c0_grind), bv8_ofInt_ofBytes_take1_drop (by c0_grind),
        bv8_ofInt_ofBytes_take1_drop (by c0_grind), bv8_ofInt_ofBytes_take1_drop (by c0_grind)]
      simp only [show (OfNat.ofNat 8 : Nat) = 8 from rfl,
        show (OfNat.ofNat 16 : Nat) = 16 from rfl,
        show (OfNat.ofNat 24 : Nat) = 24 from rfl, hres]
      exact hQ

end LeanQbe.T.Examples.Bitblast.Proofs.Validate
