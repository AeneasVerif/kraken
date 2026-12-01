/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_write_cone_dimacs` (`Spec.ConeSat.cec_write_cone_dimacs`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Kissat.Ref

/-- Local cone ASCII DIMACS serializer contract matching `parseDimacs` to `coneCnf1`. -/
@[expose] public def cecWriteConeDimacsSpec : Spec [i64, i32, i32, i32, i32] [i64] :=
  fun (cxPtr, lhs, rhs, nCone, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (dimBs : List UInt8) (need : Nat) (R : Mem 64 → Prop),
      need = coneDimacsLenNat newW n2l cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      need ≤ s.dimacs_cap.toNat ∧
      s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
      dimBs.length = s.dimacs_cap.toNat ∧
      ConeAssignedInv s newW n2l l2n cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs ⋆ R) m ∧
      ∀ (written : BitVec 64) (dimBs' : List UInt8) m',
        written = BitVec.ofNat 64 need →
        dimBs'.length = s.dimacs_cap.toNat →
        parseDimacs (dimBs'.take need) = some (coneCnf1 newW n2l cone
          (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat) →
        (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
        Q (written, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
