module

public import LeanQbe.T.Examples.Cec.Src.AigStrash
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_aig_or
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_mk_and
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.StrashLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Cec.Proofs.AigStrash

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.AigStrash
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.AigStrash

public theorem cec_aig_or_wp (Γ : Env) (hMkAnd : Γ.Has "cec_mk_and" cecMkAndSpec) :
    ∀ xs m Q X, cecAigOrSpec xs m Q X → Func.wp Γ cec_aig_or_body xs m Q X := by
  rintro ⟨cx, lhs, rhs, ⟨⟩⟩ m Q X ⟨s, newW, ht, ng, R, hInv, hLhs, hRhs, hMem, hQ⟩
  sym =>
    fsteps
    fcall hMkAnd
    · fsteps
      · ftactic =>
          rename_i out' s' newW' ht' ng' m' hInv' hPres' hExt' hPost
          refine hQ 4294967295#32 s' newW' ht' ng' m' hInv' hPres' hExt' hm ?_
          intro h
          exact absurd rfl h
      · ftactic =>
          rename_i out' s' newW' ht' ng' m' hInv' hPres' hExt' hPost
          refine hQ (out' ^^^ 1) s' newW' ht' ng' m' hInv' hPres' hExt' hm ?_
          intro _
          have hNe : out' ≠ cecNone32 := by simpa [cecNone32] using hc
          have hP := hPost hNe
          have hOutLt := lt_newLen_of_mkAndPost hInv' hP hNe
          refine ⟨by rw [xor1_ushiftRight1]; exact hOutLt, ?_⟩
          intro ρ
          rw [evalLit_xor1, (mkAndPost_ok hP hNe).2 ρ, evalLit_xor1, evalLit_xor1]
          cases ng.evalLit ρ { toBitVec := lhs } <;>
            cases ng.evalLit ρ { toBitVec := rhs } <;> rfl

end LeanQbe.T.Examples.Cec.Proofs.AigStrash
