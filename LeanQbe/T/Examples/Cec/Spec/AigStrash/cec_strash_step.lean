/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base

/-!
# Specification of `cec_strash_step` (`Spec.AigStrash.cec_strash_step`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.AigStrash

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Forward non-speculative `STRASH` range execution contract (`0` `just_ref`). -/
@[expose] public def cecStrashStepSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, stopNode, ()) m Q _ =>
    ∃ (s : CecCtxState) (origW newW : List (BitVec 64)) (sub ht : List (BitVec 32))
      (orig ng : Aig) (R : Mem 64 → Prop),
      OrigAigInv s origW orig ∧
      StrashInv s newW ht ng ∧
      SubstInv s sub ∧
      SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
      (strashStepMem cxPtr s origW newW sub ht ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (newW' : List (BitVec 64))
        (sub' ht' : List (BitVec 32)) (ng' : Aig) m',
        StrashInv s' newW' ht' ng' →
        SubstInv s' sub' →
        { s with cur := s'.cur, new_len := s'.new_len } = s' →
        SubstOk orig ng' (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat →
        NgExtends ng ng' →
        (strashStepMem cxPtr s' origW newW' sub' ht' ⋆ R) m' →
        (ok = true → s'.cur = stopNode ∧ s.cur.toNat ≤ stopNode.toNat ∧
          stopNode.toNat ≤ s.orig_len.toNat) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.AigStrash
