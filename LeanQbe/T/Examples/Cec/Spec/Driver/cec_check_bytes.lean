/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_check_bytes` (`Spec.Driver.cec_check_bytes`)

Top-level pure two-buffer `CEC2` / `CEH2` contract (`ret = 20 → MiterEquiv`,
`ret = 10 → MiterNonEquiv`, `ret = 0 → unknown/rejected`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec

/-- Top-level two-buffer CEC v2 soundness contract (`cec_check_bytes`). -/
@[expose] public def cecCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q _ =>
    ∃ (probBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop),
      probBs.length = probLen.toNat ∧
      hintsBs.length = hintsLen.toNat ∧
      workBs.length = workCap.toNat ∧
      (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = workCap.toNat →
        (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
        (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
        (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
        (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ R) m' →
        Q (res, ()) m'

end LeanQbe.T.Examples.Cec.Spec.Driver
