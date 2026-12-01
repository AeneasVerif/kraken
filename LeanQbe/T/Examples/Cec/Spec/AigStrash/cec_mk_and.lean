/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base

/-!
# Specification of `cec_mk_and` (`Spec.AigStrash.cec_mk_and`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.AigStrash

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Deterministic complete strashed AND node insertion contract for `cec_mk_and(cx, lhs, rhs)`. -/
@[expose] public def cecMkAndSpec : Spec [i64, i32, i32] [i32] :=
  fun (cxPtr, lhs, rhs, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (ht : List (BitVec 32))
      (ng : Aig) (R : Mem 64 → Prop),
      StrashInv s newW ht ng ∧
      (strashStateMem cxPtr s newW ht ⋆ R) m ∧
      ∀ (out : BitVec 32) (s' : CecCtxState) (newW' : List (BitVec 64))
        (ht' : List (BitVec 32)) (ng' : Aig) m',
        StrashInv s' newW' ht' ng' →
        StrashHdrPreserved s s' →
        NgExtends ng ng' →
        (strashStateMem cxPtr s' newW' ht' ⋆ R) m' →
        (out ≠ cecNone32 →
          MkAndPost ng ng' (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) (UInt32.ofBitVec out)) →
        Q (out, ()) m'

end LeanQbe.T.Examples.Cec.Spec.AigStrash
