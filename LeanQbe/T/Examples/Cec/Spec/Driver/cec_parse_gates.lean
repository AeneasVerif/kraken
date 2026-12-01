/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_parse_gates` (`Spec.Driver.cec_parse_gates`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Bitblast.Ref

/-- Decodes `n_gates` topological AND gate pairs from `prob` into `orig_aig`. -/
@[expose] public def cecParseGatesSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (origW : List (BitVec 64)) (probBs : List UInt8) (R : Mem 64 → Prop),
      StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs ∧
      origW.length = s.orig_len.toNat ∧
      s.n_pi.toNat + 1 + s.n_gates.toNat = s.orig_len.toNat ∧
      s.orig_len.toNat < cecMaxNodesNat ∧
      (cecCtxMem cxPtr s ⋆ array64 s.orig_aig origW ⋆ bytesMem s.prob_ptr probBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (origW' : List (BitVec 64)) m',
        origW'.length = s.orig_len.toNat →
        { s with pos_ptr := s'.pos_ptr } = s' →
        (cecCtxMem cxPtr s' ⋆ array64 s.orig_aig origW' ⋆ bytesMem s.prob_ptr probBs ⋆ R) m' →
        (ok = true →
          StreamReadable s'.prob_ptr s'.pos_ptr s'.prob_end probBs ∧
          ∃ g : Aig, OrigAigInv s' origW' g ∧
            parseGates probBs s.n_pi.toNat s.n_gates.toNat
              (s.pos_ptr.toNat - s.prob_ptr.toNat) 0 #[] =
                some (g.nodes, s'.pos_ptr.toNat - s.prob_ptr.toNat) ∧
            s'.pos_ptr = s.pos_ptr + BitVec.ofNat 64 (8 * s.n_gates.toNat)) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.Driver
