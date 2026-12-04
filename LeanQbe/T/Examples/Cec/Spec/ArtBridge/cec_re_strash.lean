/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_re_strash` (`Spec.ArtBridge.cec_re_strash`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver

/-- `CEC_OP_RE_STRASH` handler contract (`cec_re_strash(cx, op_len)`), re-strashing selected
already-strashed `orig` gates under the current `subst` map while preserving `CecExecInv`. -/
@[expose] public def cecReStrashSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, _opLen, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      ¬ hintsBs.isEmpty ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecExecInv s' b' probBs hintsBs orig ng' outs →
        s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
        s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
        s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
        s'.n_ops = s.n_ops ∧ s'.vm_ctx = s.vm_ctx ∧ s'.wasm_fuel = s.wasm_fuel →
        (cecFullMem s' b' probBs hintsBs ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
