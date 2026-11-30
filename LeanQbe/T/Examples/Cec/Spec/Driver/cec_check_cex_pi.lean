/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_check_cex_pi` (`Spec.Driver.cec_check_cex_pi`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Bitblast.Ref

/-- `CEC_OP_CEX_PI` hint record parser and deterministic `orig_aig` simulation contract. -/
@[expose] public def cecCheckCexPiSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, opLen, ()) m Q _ =>
    ∃ (s : CecCtxState) (origW outW : List (BitVec 64)) (l2n : List (BitVec 32))
      (hintsBs : List UInt8) (orig : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      OrigAigInv s origW orig ∧
      OutPairsInv s outW outs ∧
      s.orig_len.toNat ≤ l2n.length ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecCtxMem cxPtr s ⋆ array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
        array (t := i32) s.local_to_node l2n ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (l2n' : List (BitVec 32)) m',
        l2n'.length = l2n.length →
        { s with hints_pos := s'.hints_pos, cex_found := s'.cex_found } = s' →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        (cecCtxMem cxPtr s' ⋆ array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
          array (t := i32) s.local_to_node l2n' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        (ok = true →
          4 ≤ opLen.toNat ∧
          s'.cex_found = 1#32 ∧ MiterNonEquiv ⟨orig, outs⟩) →
        (ok = false → s'.cex_found = s.cex_found) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.Driver
