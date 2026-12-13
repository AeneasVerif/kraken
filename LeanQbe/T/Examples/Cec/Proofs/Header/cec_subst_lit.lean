module

public import LeanQbe.T.Examples.Cec.Src.Header
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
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

public theorem cec_subst_lit_wp (Γ : Env) :
    ∀ xs m Q X, cecSubstLitSpec xs m Q X → Func.wp Γ cec_subst_lit_body xs m Q X := by
  rintro ⟨subPtr, l, ⟨⟩⟩ m Q X ⟨sub, w, R, hLt, hGet, hMem, hQ⟩
  sym =>
    fsteps
    ftactic =>
      simp only [List.getElem?_eq_getElem hLt, Option.some.injEq] at hGet
      subst hGet
      exact hQ

end LeanQbe.T.Examples.Cec.Proofs.Header
