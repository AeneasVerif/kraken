/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_map_local` (`Spec.ConeSat.cec_map_local`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Stamp-free local variable assignment contract for `cec_map_local(cx, lit, nv)`. -/
@[expose] public def cecMapLocalSpec : Spec [i64, i32, i32] [i32, i32] :=
  fun (cxPtr, lit, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l l2n : List (BitVec 32)) (R : Mem 64 → Prop),
      (lit >>> 1).toNat < s.new_len.toNat ∧
      ConePartialMap s.new_len.toNat s.new_cap.toNat nv.toNat n2l l2n ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ R) m ∧
      ∀ (locLit nv' : BitVec 32) (n2l' l2n' : List (BitVec 32)) m',
        ConePartialMap s.new_len.toNat s.new_cap.toNat nv'.toNat n2l' l2n' →
        (∃ v, n2l'[(lit >>> 1).toNat]? = some v ∧ v.toNat < nv'.toNat ∧
          locLit = (v <<< 1) ||| (lit &&& 1#32)) →
        (∀ k, k < nv.toNat → l2n'[k]? = l2n[k]?) →
        (∀ nd, nd < s.new_cap.toNat → nd ≠ (lit >>> 1).toNat → n2l'[nd]? = n2l[nd]?) →
        (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l' ⋆
          array (t := i32) s.local_to_node l2n' ⋆ R) m' →
        Q (locLit, nv', ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
