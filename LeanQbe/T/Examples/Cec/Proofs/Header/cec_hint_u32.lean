module

public import LeanQbe.T.Examples.Cec.Src.Header
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_rd32_at
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Cec.Proofs.Header

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Proofs.Common

public theorem cec_hint_u32_wp (Γ : Env) (hRdAt : Γ.Has "cec_rd32_at" cecRd32AtSpec) :
    ∀ xs m Q X, cecHintU32Spec xs m Q X → Func.wp Γ cec_hint_u32_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, bs, R, hPos, hEnd, hMem, hQ⟩
  rw [cecCtxMem_eq_At] at hMem
  by_cases hOk : s.hints_pos.toNat ≤ s.hints_end.toNat ∧ 4 ≤ s.hints_end.toNat - s.hints_pos.toNat
  · simp only [hOk] at hQ
    sym =>
      fsteps
      fcall hRdAt
      fsteps
      ftactic =>
        rw [cecCtxMem_eq_bytes, ← toCecCtx_set_hints_pos]
        framecalc
  · simp only [hOk] at hQ
    sym =>
      fsteps
      fcall hRdAt
      fsteps
      ftactic => exact hQ

end LeanQbe.T.Examples.Cec.Proofs.Header
