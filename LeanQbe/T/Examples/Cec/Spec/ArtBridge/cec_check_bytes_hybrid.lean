/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_check_bytes_hybrid` (`Spec.ArtBridge.cec_check_bytes_hybrid`)

Top-level certificate-opaque two-buffer hybrid `CEC2` / `CEH2` contract (`ret = 20 → MiterEquiv`,
`ret = 10 → MiterNonEquiv`, `ret = 0 → unknown/rejected`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec

/-- Top-level two-buffer hybrid CEC v2 soundness contract (`cec_check_bytes_hybrid`). -/
@[expose] public def cecCheckBytesHybridSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q _ =>
    ∃ (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
      (memBase memCap : BitVec 64) (R : Mem 64 → Prop),
      probBs.length = probLen.toNat ∧
      hintsBs.length = hintsLen.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
        bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
        cecWasmMem vmCtx memBase memCap ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = d.work_cap.toNat →
        (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
        (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
        (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
        (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
          cecWasmMem vmCtx memBase memCap ⋆ R) m' →
        Q (res, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
