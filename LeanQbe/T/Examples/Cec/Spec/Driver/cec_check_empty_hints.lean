/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_check_empty_hints` (`Spec.Driver.cec_check_empty_hints`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Empty-hints full-AIG strashing + miter folding + local SAT refutation fallback contract. -/
@[expose] public def cecCheckEmptyHintsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecExecInv s' b' probBs hintsBs orig ng' outs →
        s'.work_base = s.work_base →
        s'.work_end = s.work_end →
        s'.prob_ptr = s.prob_ptr →
        s'.hints_ptr = s.hints_ptr →
        (ok = true → s'.out_ok = 1#32 ∧ MiterEquiv ⟨orig, outs⟩) →
        (cecFullMem s' b' probBs hintsBs ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.Driver
