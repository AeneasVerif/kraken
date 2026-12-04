/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_write
import LeanQbe.T.Logic.C0StepRules
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `r2b_utf8_write` (`Runtime.Proofs.Strings.r2b_utf8_write`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

private theorem uint8_ofNat_setWidth_eq (x : BitVec 64) :
    UInt8.ofNat (BitVec.setWidth 8 x).toNat = UInt8.ofNat (x.toNat % 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

private theorem u8_bv_ofNat_eq {x : BitVec 64} {n : Nat} (h : x.toNat % 256 = n % 256) :
    UInt8.ofNat (BitVec.setWidth 8 x).toNat = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 (BitVec.setWidth 8 x).toNat).toNat = (BitVec.ofNat 8 n).toNat
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_mod]
  simpa using h

private theorem cell_i8_eq_singleton (a : BitVec 64) (v : BitVec 8) :
    cell (t := i8) a v = bytes a [UInt8.ofNat v.toNat] := by
  rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
  have htn : (v.toNat : Int) = ((UInt8.ofNat v.toNat).toNat : Int) := by simp
  rw [htn]
  exact congrArg (bytes a) (toBytes_u8 _)

private theorem bytes_cons2_fc (a : BitVec 64) (x y : UInt8)
    (xs : List UInt8) (hfit : FC.Later (1 + (y :: xs).length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a [x] ⋆ bytes (a + BitVec.ofNat 64 1) (y :: xs)) m) :
    bytes a (x :: y :: xs) m :=
  FC.bytes_append_imp a [x] (y :: xs) hfit m h

private theorem utf8_b0_1_eq (cp : BitVec 64) (h1 : cp.toNat ≤ 0x7f) :
    UInt8.ofNat (BitVec.setWidth 8 cp).toNat = UInt8.ofNat cp.toNat := by
  rw [uint8_ofNat_setWidth_eq, Nat.mod_eq_of_lt (by omega)]

/-- `Γ`-parametric WP soundness proof for `r2b_utf8_write` against `r2bUtf8WriteSpec`. -/
public theorem r2b_utf8_write_wp (Γ : Env) :
    ∀ xs m Q X, r2bUtf8WriteSpec xs m Q X → Func.wp Γ r2b_utf8_write_body xs m Q X := by
  intro ⟨dst, cp, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_utf8_write_body, r2bUtf8WriteSpec] at hPre ⊢
  rcases hPre with ⟨remCap, R, hLe, hFit, hm, hk⟩
  have h127 : (127#64).toNat = 127 := rfl
  have h2047 : (2047#64).toNat = 2047 := rfl
  have h65535 : (65535#64).toNat = 65535 := rfl
  by_cases h1 : cp.toNat ≤ 0x7f
  · have hbs : utf8EncodeBytes cp.toNat = [UInt8.ofNat (BitVec.setWidth 8 cp).toNat] := by
      unfold utf8EncodeBytes; rw [ite_eq_left h1, utf8_b0_1_eq cp h1]
    rw [hbs] at hLe hk
    simp only [List.length_singleton] at hLe hk
    have hm0 : ∃ b0 : BitVec 8,
        (cell (t := i8) dst b0 ⋆ region (dst + 1#64) (remCap - 1) ⋆ R) m := by
      framecalc
    obtain ⟨b0, hm0⟩ := hm0; clear hm
    sym =>
      fsteps
      framecalc [-FC.cell_i8_eq_bytes, cell_i8_eq_singleton]
  · by_cases h2 : cp.toNat ≤ 0x7ff
    · have hbs : utf8EncodeBytes cp.toNat =
          [ UInt8.ofNat (BitVec.setWidth 8 (192#64 ||| cp >>> 6)).toNat
          , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| cp &&& 63#64)).toNat ] := by
        unfold utf8EncodeBytes; rw [ite_eq_right h1, ite_eq_left h2]
        simp only [List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩ <;>
          (apply Eq.symm; apply u8_bv_ofNat_eq
           simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl)
      rw [hbs] at hLe hk
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hLe hk
      have hm0 : ∃ b0 b1 : BitVec 8,
          (cell (t := i8) dst b0 ⋆ cell (t := i8) (dst + 1#64) b1 ⋆
            region (dst + 2#64) (remCap - 2) ⋆ R) m := by
        framecalc
      obtain ⟨b0, b1, hm0⟩ := hm0; clear hm
      sym =>
        fsteps
        framecalc [-FC.cell_i8_eq_bytes, cell_i8_eq_singleton, ← bytes_cons2_fc]
    · by_cases h3 : cp.toNat ≤ 0xffff
      · have hbs : utf8EncodeBytes cp.toNat =
            [ UInt8.ofNat (BitVec.setWidth 8 (224#64 ||| cp >>> 12)).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| (cp >>> 6 &&& 63#64))).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| cp &&& 63#64)).toNat ] := by
          unfold utf8EncodeBytes; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          simp only [List.cons.injEq, and_true]
          refine ⟨?_, ?_, ?_⟩ <;>
            (apply Eq.symm; apply u8_bv_ofNat_eq
             simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl)
        rw [hbs] at hLe hk
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hLe hk
        have hm0 : ∃ b0 b1 b2 : BitVec 8,
            (cell (t := i8) dst b0 ⋆ cell (t := i8) (dst + 1#64) b1 ⋆
              cell (t := i8) (dst + 2#64) b2 ⋆ region (dst + 3#64) (remCap - 3) ⋆ R) m := by
          framecalc
        obtain ⟨b0, b1, b2, hm0⟩ := hm0; clear hm
        sym =>
          fsteps
          framecalc [-FC.cell_i8_eq_bytes, cell_i8_eq_singleton, ← bytes_cons2_fc]
      · have hbs : utf8EncodeBytes cp.toNat =
            [ UInt8.ofNat (BitVec.setWidth 8 (240#64 ||| (cp >>> 18 &&& 7#64))).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| (cp >>> 12 &&& 63#64))).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| (cp >>> 6 &&& 63#64))).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| cp &&& 63#64)).toNat ] := by
          unfold utf8EncodeBytes; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          simp only [List.cons.injEq, and_true]
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (apply Eq.symm; apply u8_bv_ofNat_eq
             simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl)
        rw [hbs] at hLe hk
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hLe hk
        have hm0 : ∃ b0 b1 b2 b3 : BitVec 8,
            (cell (t := i8) dst b0 ⋆ cell (t := i8) (dst + 1#64) b1 ⋆
              cell (t := i8) (dst + 2#64) b2 ⋆ cell (t := i8) (dst + 3#64) b3 ⋆
              region (dst + 4#64) (remCap - 4) ⋆ R) m := by
          framecalc
        obtain ⟨b0, b1, b2, b3, hm0⟩ := hm0; clear hm
        sym =>
          fsteps
          framecalc [-FC.cell_i8_eq_bytes, cell_i8_eq_singleton, ← bytes_cons2_fc]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
