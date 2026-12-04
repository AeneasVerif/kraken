/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_check_equiv_art_cut_aux` (`Spec.ArtBridge.cec_check_equiv_art_cut_aux`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver

/-- Certificate-opaque `CEC_OP_EQUIV_ART_CUT_AUX` handler contract (`cec_check_equiv_art_cut_aux`),
preserving `CecExecInv`, `LocalClearInv`, and caller hybrid resources on every exit. -/
@[expose] public def cecCheckEquivArtCutAuxSpec : Spec [i64, i64, i32] [.bool] :=
  fun (cxPtr, hdPtr, _opLen, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (d : CecHybDescState) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (memBase memCap : BitVec 64)
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      ¬ hintsBs.isEmpty ∧
      (cecFullMem s b probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) m',
        CecExecInv s' b' probBs hintsBs orig ng outs →
        s' = { s with hints_pos := s'.hints_pos } →
        (cecFullMem s' b' probBs hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
