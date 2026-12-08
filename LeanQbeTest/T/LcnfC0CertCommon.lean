module

public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
public import LeanQbe.T.Logic.Arith
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem

/-!
# Shared Arch-Neutral `LeanLCNF` Runtime/Bignum Proof Helpers (`LcnfC0CertCommon`)

Shared big-number well-formedness and representation lemmas (`nvBnRtWf_ok`, `nvBnNatA_rep_ok`,
`nvBnNatB_rep_ok`) used across `LcnfC0FullCert{,Arm64}Test` and `LcnfC0Linked{X64,Arm64}Test`.
This module never imports `Amd64`, `Arm64`, or `Kraken`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LcnfC0CertCommon

open LeanQbe.T LeanQbe.T.LeanLCNF Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum
open Runtime.Proofs.Lib

theorem nvBnRtWf_ok : BigNumRtWf nvBnRtBase nvBnRtState nvBnScr nvBnScrLimbs := by
  have hlen : nvBnScrLimbs.length = 32 := List.length_replicate
  refine ⟨?_, by decide, by decide, by decide, ?_, ?_⟩
  · unfold RtC0State.Bounded48
    decide
  · rw [hlen]
    decide
  · rw [hlen]
    decide

theorem nvBnNatA_rep_ok : natRep nvBnAddrNatA nvValNatA nvBnObjs := by
  have hge : ¬(nvValNatA < 2 ^ 63) := by decide
  simp only [natRep, hge, ↓reduceIte]
  refine ⟨by decide, nvBnNatA, by simp [nvBnObjs], rfl, ?_, rfl, rfl, rfl,
    by decide, by decide, by decide, ?_, by decide⟩
  · unfold LcnfObj.Wf LcnfObj.totalBytes
    decide
  · simp [nvBnNatA, limbsVal, nvValNatA]

theorem nvBnNatB_rep_ok : natRep nvBnAddrNatB nvValNatB nvBnObjs := by
  have hge : ¬(nvValNatB < 2 ^ 63) := by decide
  simp only [natRep, hge, ↓reduceIte]
  refine ⟨by decide, nvBnNatB, by simp [nvBnObjs], rfl, ?_, rfl, rfl, rfl,
    by decide, by decide, by decide, ?_, by decide⟩
  · unfold LcnfObj.Wf LcnfObj.totalBytes
    decide
  · simp [nvBnNatB, limbsVal, nvValNatB]


#assert_std3 nvBnRtWf_ok
#assert_std3 nvBnNatA_rep_ok
#assert_std3 nvBnNatB_rep_ok

end LeanQbeTest.T.LcnfC0CertCommon
