/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_init_tables` (`Spec.Driver.cec_init_tables`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Initializes `subst[0..n_pi]`, empty `ht`, cleared `node_to_local`, and cursor `cur = n_pi+1`. -/
@[expose] public def cecInitTablesSpec : Spec [i64] [] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (sub ht n2l : List (BitVec 32))
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      s.n_pi.toNat + 1 ≤ s.orig_len.toNat ∧
      s.orig_len.toNat ≤ s.new_cap.toNat ∧
      s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
      (newW.length = s.new_cap.toNat ∧ sub.length = s.orig_len.toNat) ∧
      (ht.length = s.ht_cap.toNat ∧ n2l.length = s.new_cap.toNat) ∧
      (16 ≤ s.ht_cap.toNat ∧ s.ht_cap.toNat ≤ 0x10000000) ∧
      2 * s.new_cap.toNat ≤ s.ht_cap.toNat ∧
      (∃ k, s.ht_cap.toNat = 2 ^ k) ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.subst sub ⋆
        array (t := i32) s.ht ht ⋆ array (t := i32) s.node_to_local n2l ⋆ R) m ∧
      ∀ (s' : CecCtxState) (sub' ht' n2l' : List (BitVec 32)) m',
        let emptyNg : Aig := { A := s.n_pi.toNat, nodes := #[] }
        NewAigInv s' newW emptyNg →
        HtInv s' newW ht' →
        SubstInv s' sub' →
        LocalClearInv s.new_cap.toNat n2l' →
        s' = { s with cur := BitVec.ofNat 32 (s.n_pi.toNat + 1),
                      new_len := BitVec.ofNat 32 (s.n_pi.toNat + 1),
                      out_ok := 0#32,
                      cex_found := 0#32 } →
        (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.subst sub' ⋆
          array (t := i32) s.ht ht' ⋆ array (t := i32) s.node_to_local n2l' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Cec.Spec.Driver
