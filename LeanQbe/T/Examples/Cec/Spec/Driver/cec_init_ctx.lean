/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_init_ctx` (`Spec.Driver.cec_init_ctx`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Workspace + `CEC2` problem + `CEH2` hints header initialization contract (`cec_init_ctx`). -/
@[expose] public def cecInitCtxSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, workCap, probPtr, probLen, hintsPtr, hintsLen, ()) m Q _ =>
    ∃ (workBs probBs hintsBs : List UInt8) (R : Mem 64 → Prop),
      workBs.length = workCap.toNat ∧
      probBs.length = probLen.toNat ∧
      hintsBs.length = hintsLen.toNat ∧
      (bytesMem workPtr workBs ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) m ∧
      ∀ (ctxAddr : BitVec 64) m',
        (ctxAddr ≠ 0#64 →
          ∃ (s : CecCtxState) (b : CecBufs) (orig ng : Aig) (outs : List (UInt32 × UInt32)),
            ctxAddr = workPtr ∧
            s.work_base = workPtr ∧
            s.work_end.toNat = workPtr.toNat + workCap.toNat ∧
            s.prob_ptr = probPtr ∧
            (¬ hintsBs.isEmpty → s.hints_ptr = hintsPtr) ∧
            s.out_ok = 0#32 ∧ s.cex_found = 0#32 ∧
            CecExecInv s b probBs hintsBs orig ng outs ∧
            (cecFullMem s b probBs hintsBs ⋆ R) m') →
        (ctxAddr = 0#64 →
          ∃ workBs' : List UInt8, workBs'.length = workCap.toNat ∧
            (bytesMem workPtr workBs' ⋆ bytesMem probPtr probBs ⋆
              bytesMem hintsPtr hintsBs ⋆ R) m') →
        Q (ctxAddr, ()) m'

end LeanQbe.T.Examples.Cec.Spec.Driver
