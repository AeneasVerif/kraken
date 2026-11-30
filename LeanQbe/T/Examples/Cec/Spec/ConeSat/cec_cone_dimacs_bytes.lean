/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_cone_dimacs_bytes` (`Spec.ConeSat.cec_cone_dimacs_bytes`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Exact DIMACS byte-count calculation contract for `cec_cone_dimacs_bytes`. -/
@[expose] public def cecConeDimacsBytesSpec : Spec [i64, i32, i32, i32, i32] [i64] :=
  fun (cxPtr, lhs, rhs, nCone, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (R : Mem 64 → Prop),
      ConeAssignedInv s newW n2l l2n cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ R) m ∧
      Q (BitVec.ofNat 64 (coneDimacsLenNat newW n2l cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat), ()) m

end LeanQbe.T.Examples.Cec.Spec.ConeSat
