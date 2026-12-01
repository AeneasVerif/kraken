/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_exec_hint_op_hybrid` (`Spec.ArtBridge.cec_exec_hint_op_hybrid`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver

/-- Hybrid single `CEH2` opcode dispatch (`EQUIV_ART_CUT` or unchanged `cec_exec_hint_op`). -/
@[expose] public def cecExecHintOpHybridSpec : Spec [i64, i64] [.bool] :=
  fun (cxPtr, hdPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (d : CecHybDescState) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (memBase memCap : BitVec 64)
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      ¬ hintsBs.isEmpty ∧
      (cecFullMem s b probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecExecInv s' b' probBs hintsBs orig ng' outs →
        s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
        s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
        s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
        s'.n_ops = s.n_ops ∧ s'.vm_ctx = s.vm_ctx ∧ s'.wasm_fuel = s.wasm_fuel →
        (cecFullMem s' b' probBs hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
