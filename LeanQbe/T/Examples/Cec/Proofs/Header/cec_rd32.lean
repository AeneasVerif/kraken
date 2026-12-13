module

public import LeanQbe.T.Examples.Cec.Src.Header
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_rd32
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Cec.Proofs.Header

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem setWidth32_u8 (b : UInt8) :
    BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rfl

public theorem cec_rd32_wp (Γ : Env) :
    ∀ xs m Q X, cecRd32Spec xs m Q X → Func.wp Γ cec_rd32_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨bs, R, hLen, hMem, hQ⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  rw [bytesMem_split p _ hLen, bytesMem_eq_bytes p _ (by simp)] at hMem
  sym =>
    fsteps
    ftactic =>
      have hTake : List.take 4 (b0 :: b1 :: b2 :: b3 :: rest) = [b0, b1, b2, b3] := rfl
      rw [hTake] at *
      have h0 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 [b0, b1, b2, b3])) = b0.toBitVec :=
        ofInt_ofBytes_singleton b0
      have h1 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 1 [b0, b1, b2, b3]))) =
          b1.toBitVec := ofInt_ofBytes_singleton b1
      have h2 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 2 [b0, b1, b2, b3]))) =
          b2.toBitVec := ofInt_ofBytes_singleton b2
      have h3 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 3 [b0, b1, b2, b3]))) =
          b3.toBitVec := ofInt_ofBytes_singleton b3
      have hRd : (Spec.rd32At (b0 :: b1 :: b2 :: b3 :: rest) 0).toBitVec =
          BitVec.ofNat 32 b0.toNat |||
            (BitVec.ofNat 32 b1.toNat <<< (8#32)) |||
              (BitVec.ofNat 32 b2.toNat <<< (16#32)) |||
                (BitVec.ofNat 32 b3.toNat <<< (24#32)) := by
        simpa [Spec.rd32At, List.getD] using u32LE_toBitVec_eq b0 b1 b2 b3
      change Q (BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes (List.take 1 [b0, b1, b2, b3]))) |||
        BitVec.setWidth 32
            (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 1 [b0, b1, b2, b3])))) <<<
          (8#32) |||
        BitVec.setWidth 32
            (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 2 [b0, b1, b2, b3])))) <<<
          (16#32) |||
        BitVec.setWidth 32
            (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 3 [b0, b1, b2, b3])))) <<<
          (24#32), ()) m
      rw [h0, h1, h2, h3, setWidth32_u8, setWidth32_u8, setWidth32_u8, setWidth32_u8, ← hRd]
      exact hQ

end LeanQbe.T.Examples.Cec.Proofs.Header
