/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_run_ctx_hybrid` (`Spec.ArtBridge.cec_run_ctx_hybrid`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver

/-- Hybrid execution contract of an initialized `CecCtx`, returning `20` (`MiterEquiv`), `10`
(`MiterNonEquiv`), or `0` (`reject/unknown`) while preserving caller byte & Wasm frames. -/
@[expose] public def cecRunCtxHybridSpec : Spec [i64, i64] [i64] :=
  fun (cxPtr, hdPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (d : CecHybDescState) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (memBase memCap : BitVec 64)
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      s.work_base.toNat ≤ s.work_end.toNat ∧
      (cecFullMem s b probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = s.work_end.toNat - s.work_base.toNat →
        (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
        (res = cecAccept64 → MiterEquiv ⟨orig, outs⟩) →
        (res = cecSat64 → MiterNonEquiv ⟨orig, outs⟩) →
        (bytesMem s.work_base workBs' ⋆ bytesMem s.prob_ptr probBs ⋆
          bytesMem s.hints_ptr hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
        Q (res, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
