/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base

/-!
# Specification of `cec_aig_xor` (`Spec.AigStrash.cec_aig_xor`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.AigStrash

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Strashed AIG XOR combinator contract for `cec_aig_xor(cx, a, b)`. -/
@[expose] public def cecAigXorSpec : Spec [i64, i32, i32] [i32] :=
  fun (cxPtr, a, b, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (ht : List (BitVec 32))
      (ng : Aig) (R : Mem 64 → Prop),
      StrashInv s newW ht ng ∧
      (a >>> 1).toNat < s.new_len.toNat ∧
      (b >>> 1).toNat < s.new_len.toNat ∧
      (strashStateMem cxPtr s newW ht ⋆ R) m ∧
      ∀ (out : BitVec 32) (s' : CecCtxState) (newW' : List (BitVec 64))
        (ht' : List (BitVec 32)) (ng' : Aig) m',
        StrashInv s' newW' ht' ng' →
        StrashHdrPreserved s s' →
        NgExtends ng ng' →
        (strashStateMem cxPtr s' newW' ht' ⋆ R) m' →
        (out ≠ cecNone32 →
          (out >>> 1).toNat < s'.new_len.toNat ∧
          ∀ ρ, ng'.evalLit ρ (UInt32.ofBitVec out) =
            xor (ng.evalLit ρ (UInt32.ofBitVec a)) (ng.evalLit ρ (UInt32.ofBitVec b))) →
        Q (out, ()) m'

end LeanQbe.T.Examples.Cec.Spec.AigStrash
