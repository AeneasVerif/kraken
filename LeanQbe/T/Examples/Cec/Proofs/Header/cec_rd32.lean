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
      exact cec_rd32_pack4_eq b0 b1 b2 b3 rest ▸ hQ

end LeanQbe.T.Examples.Cec.Proofs.Header
