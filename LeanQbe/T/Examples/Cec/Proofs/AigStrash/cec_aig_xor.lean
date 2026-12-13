module

public import LeanQbe.T.Examples.Cec.Src.AigStrash
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_aig_xor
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

public theorem cec_aig_xor_wp (Γ : Env) (hMkAnd : Γ.Has "cec_mk_and" cecMkAndSpec) :
    ∀ xs m Q X, cecAigXorSpec xs m Q X → Func.wp Γ cec_aig_xor_body xs m Q X := by
  rintro ⟨cx, lhs, rhs, ⟨⟩⟩ m Q X ⟨s, newW, ht, ng, R, hInv, hLhs, hRhs, hMem, hQ⟩
  sym =>
    fsteps
    fcall hMkAnd
    · fsteps
      · ftactic =>
          rename_i out1 s1 newW1 ht1 ng1 m1 hInv1 hPres1 hExt1 hPost1
          refine hQ 4294967295#32 s1 newW1 ht1 ng1 m1 hInv1 hPres1 hExt1 hm ?_
          intro h; exact absurd rfl h
      · ftactic =>
          rename_i out1 s1 newW1 ht1 ng1 m1 hInv1 hPres1 hExt1 hPost1
          have hc1 : out1 ≠ cecNone32 := by simpa [cecNone32] using hc
        fcall hMkAnd
        · fsteps
          · ftactic =>
              rename_i hm1 _hc1 out2 s2 newW2 ht2 ng2 m2 hInv2 hPres2 hExt2 hPost2
              refine hQ 4294967295#32 s2 newW2 ht2 ng2 m2 hInv2
                (strashHdrPreserved_trans hPres1 hPres2) (ngExtends_trans hExt1 hExt2) hm ?_
              intro h; exact absurd rfl h
          · ftactic =>
              rename_i hm1 _hc1 out2 s2 newW2 ht2 ng2 m2 hInv2 hPres2 hExt2 hPost2
              have hc2 : out2 ≠ cecNone32 := by simpa [cecNone32] using hc
            fcall hMkAnd
            · ftactic =>
                rename_i hm2 out3 s3 newW3 ht3 ng3 m3 hInv3 hPres3 hExt3 hPost3
                have hPres13 :=
                  strashHdrPreserved_trans hPres1 (strashHdrPreserved_trans hPres2 hPres3)
                have hExt13 := ngExtends_trans hExt1 (ngExtends_trans hExt2 hExt3)
                refine hQ out3 s3 newW3 ht3 ng3 m3 hInv3 hPres13 hExt13 hm ?_
                intro hNe3
                have hP1 := hPost1 hc1
                have hP2 := hPost2 hc2
                have hP3 := hPost3 hNe3
                have hOutLt := lt_newLen_of_mkAndPost hInv3 hP3 hNe3
                refine ⟨hOutLt, ?_⟩
                intro ρ
                have hOk1 := mkAndPost_ok hP1 hc1
                have hOk2 := mkAndPost_ok hP2 hc2
                have hOk3 := mkAndPost_ok hP3 hNe3
                have hBLhs : ({ toBitVec := lhs } : UInt32).toNat / 2 <
                    ng.A + 1 + ng.nodes.size := by
                  have := hInv.1.2.2.1
                  have hD : ({ toBitVec := lhs } : UInt32).toNat / 2 = (lhs >>> 1).toNat := by
                    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                  omega
                have hBRhs : ({ toBitVec := rhs } : UInt32).toNat / 2 <
                    ng.A + 1 + ng.nodes.size := by
                  have := hInv.1.2.2.1
                  have hD : ({ toBitVec := rhs } : UInt32).toNat / 2 = (rhs >>> 1).toNat := by
                    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                  omega
                rw [hOk3.2 ρ, evalLit_xor1, evalLit_xor1]
                rw [hExt2.2.2 _ hOk1.1 ρ, hOk1.2 ρ, hOk2.2 ρ]
                rw [evalLit_xor1, evalLit_xor1]
                rw [hExt1.2.2 _ hBLhs ρ, hExt1.2.2 _ hBRhs ρ]
                cases ng.evalLit ρ { toBitVec := lhs } <;>
                  cases ng.evalLit ρ { toBitVec := rhs } <;> rfl

end LeanQbe.T.Examples.Cec.Proofs.AigStrash
