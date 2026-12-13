module

public import LeanQbe.T.Examples.Cec.Src.Header
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_rd32_at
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

public theorem cec_rd32_at_wp (Γ : Env) (hRd : Γ.Has "cec_rd32" cecRd32Spec) :
    ∀ xs m Q X, cecRd32AtSpec xs m Q X → Func.wp Γ cec_rd32_at_body xs m Q X := by
  rintro ⟨pos, endPtr, ⟨⟩⟩ m Q X ⟨bufBase, bs, R, hPos, hEnd, hMem, hQ⟩
  have hPosLt : pos.toNat < 2 ^ 64 := pos.isLt
  have hEndLt : endPtr.toNat < 2 ^ 64 := endPtr.isLt
  by_cases hOk : pos.toNat ≤ endPtr.toNat ∧ 4 ≤ endPtr.toNat - pos.toNat
  · have hOff : pos.toNat - bufBase.toNat ≤ bs.length := by omega
    have hPosEq : pos = bufBase + BitVec.ofNat 64 (pos.toNat - bufBase.toNat) :=
      (ptr_add_sub_cancel_toNat hPos).symm
    rw [bytesMem_split bufBase bs hOff, ← hPosEq] at hMem
    simp only [hOk] at hQ
    sym =>
      fsteps
      fcall hRd
      fsteps
      ftactic =>
        rw [rd32At_drop bs (pos.toNat - bufBase.toNat)]
        exact hQ
  · simp only [hOk] at hQ
    sym =>
      fsteps
      · ftactic => exact hQ
      · ftactic => exact hQ

end LeanQbe.T.Examples.Cec.Proofs.Header
