/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_validate_cert` (`Sundance.Spec.Check.sc_validate_cert`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- FrameCalc contract for `sc_validate_cert(state_ptr, cert_ptr, cert_len)`:
validates the 64B `CPCP` `CERT` header, extended DAG sections (`SORTX..LITX`), step framing,
and `CertDagWf prob cert`. Leaves `probBytes` and `certBytes` untouched; returns `rc ∈ {0, 1}`. -/
def scValidateCertSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨statePtr, certPtr, certLen, ⟨⟩⟩ m Q _X =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (probBytes certBytes : List UInt8)
      (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧
      ProbDagWf prob ∧
      certLen.toNat = certBytes.length ∧
      certPtr.toNat + certBytes.length < 2 ^ 64 ∧
      (SundanceStateAt statePtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes certPtr certBytes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : SundanceStateView) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt statePtr st' ⋆ bytes st.probPtr probBytes ⋆
          bytes certPtr certBytes ⋆ R) m' →
        (rc = 1#64 →
          ∃ cert : SundanceCert,
            decodeCertBytes? certBytes = some cert ∧
            CertDagWf prob cert ∧
            (∀ M₀ : Cpc.SmtLib2.Model (probToSig prob),
              evalProb prob M₀ → EvalProbInExt prob cert (liftCertModel prob cert M₀)) ∧
            st'.certPtr = certPtr ∧
            st'.certLen = certLen ∧
            st'.nSteps.toNat = cert.steps.size) →
        Q (rc, ⟨⟩) m'

end

public section

theorem scValidateCertSpec_xfree : scValidateCertSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
