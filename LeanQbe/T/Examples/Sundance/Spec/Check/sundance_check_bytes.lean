/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Top-Level Spec for `sundance_check_bytes` (`Sundance.Spec.Check.sundance_check_bytes`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- Canonical top-level 6-arg 3-buffer `Spec` for
`sundance_check_bytes(prob_ptr, prob_len, cert_ptr, cert_len, work_ptr, work_len)`:
- Zero allocation, zero externs, zero exits (`XFree`), ready for `NativeProc` &
  `FastInterp.Verified6`.
- Leaves `probBytes` and `certBytes` untouched and `work` as `region workPtr workLen`.
- Returns `rc ∈ {0, 1}`, and `rc = 1#64` proves `Cpc.SmtLib2.Unsat (probToSig prob) (evalProb prob)`
  (`SundanceUnsat prob`) `<= std3`! -/
def sundanceCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, probLen, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q _X =>
    ∃ (probBytes certBytes : List UInt8) (R : Mem 64 → Prop),
      probLen.toNat = probBytes.length ∧
      certLen.toNat = certBytes.length ∧
      probPtr.toNat + probBytes.length < 2 ^ 64 ∧
      certPtr.toNat + certBytes.length < 2 ^ 64 ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      (bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
        region workPtr workLen.toNat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
          region workPtr workLen.toNat ⋆ R) m' →
        (rc = 1#64 →
          ∃ prob : SundanceProb,
            decodeProbBytes? probBytes = some prob ∧
            SundanceUnsat prob) →
        Q (rc, ⟨⟩) m'

end

public section

theorem sundanceCheckBytesSpec_xfree : sundanceCheckBytesSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
