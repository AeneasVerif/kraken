/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_eval_orig_cex` (`Spec.Driver.cec_eval_orig_cex`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Deterministic `O(|orig|)` simulation of `orig_aig` on packed PI assignment `bits_ptr`. -/
@[expose] public def cecEvalOrigCexSpec : Spec [i64, i32, i64] [.bool] :=
  fun (cxPtr, nWords, bitsPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (origW outW : List (BitVec 64)) (l2n : List (BitVec 32))
      (piBytes : List UInt8) (orig : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      OrigAigInv s origW orig ∧
      OutPairsInv s outW outs ∧
      s.orig_len.toNat ≤ l2n.length ∧
      4 * nWords.toNat ≤ piBytes.length ∧
      (cecCtxMem cxPtr s ⋆ array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
        array (t := i32) s.local_to_node l2n ⋆ bytesMem bitsPtr piBytes ⋆ R) m ∧
      ∀ (ok : Bool) (l2n' : List (BitVec 32)) m',
        l2n'.length = l2n.length →
        (cecCtxMem cxPtr s ⋆ array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
          array (t := i32) s.local_to_node l2n' ⋆ bytesMem bitsPtr piBytes ⋆ R) m' →
        (ok = true → MiterNonEquiv ⟨orig, outs⟩) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.Driver
