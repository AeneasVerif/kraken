/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_parse_outs` (`Spec.Driver.cec_parse_outs`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header

/-- Decodes `n_out` miter output literal pairs into `out_pairs` and checks `pos_ptr == prob_end`. -/
@[expose] public def cecParseOutsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (outW : List (BitVec 64)) (probBs : List UInt8) (R : Mem 64 → Prop),
      StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs ∧
      outW.length = s.n_out.toNat ∧
      1 ≤ s.n_out.toNat ∧ s.n_out.toNat ≤ cecMaxOutNat ∧
      (cecCtxMem cxPtr s ⋆ array64 s.out_pairs outW ⋆ bytesMem s.prob_ptr probBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (outW' : List (BitVec 64)) m',
        outW'.length = s.n_out.toNat →
        { s with pos_ptr := s'.pos_ptr } = s' →
        (cecCtxMem cxPtr s' ⋆ array64 s.out_pairs outW' ⋆ bytesMem s.prob_ptr probBs ⋆ R) m' →
        (ok = true →
          ∃ outs : List (UInt32 × UInt32), OutPairsInv s' outW' outs ∧
            parseOutPairs probBs s.orig_len.toNat s.n_out.toNat
              (s.pos_ptr.toNat - s.prob_ptr.toNat) [] =
                some (outs, s'.pos_ptr.toNat - s.prob_ptr.toNat) ∧
            s'.pos_ptr = s.prob_end) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.Driver
