/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_compact` (`Arisca.Spec.Poly.ar_compact`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_compact(cx)` ping-ponging live `T` monomials. -/
@[expose] def arCompactSpec : Spec [i64] [] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (σ : Nat → Bool) (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      let srcTm := if s.tc.toNat = 0 then tm0 else tm1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tn.toNat ≤ s.tcap.toNat ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.ptop.toNat ≤ s.pcap.toNat ∧
      s.pcap.toNat < 2 ^ 32 ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      (∀ i < s.tn.toNat, MonoSliceOk srcPool (srcTm.getD i 0#32).toNat srcPool.length) ∧
      monoTotalWords srcPool srcTm s.tn.toNat ≤ s.pcap.toNat ∧
      (arCtxMem cx s ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m ∧
      (∀ (s' : ArCtxState) (tm0' tm1' pool0' pool1' : List (BitVec 32)) (m' : Mem 64),
        let dstPool := if s.pc.toNat = 0 then pool1' else pool0'
        let dstTm := if s.tc.toNat = 0 then tm0' else tm1'
        let dstTl := if s.tc.toNat = 0 then tl0 else tl1
        let dstTh := if s.tc.toNat = 0 then th0 else th1
        s'.pc.toNat = 1 - s.pc.toNat →
        s' = { s with pc := s'.pc, ptop := s'.ptop } →
        s'.ptop.toNat = monoTotalWords srcPool srcTm s.tn.toNat →
        s'.ptop.toNat ≤ s.pcap.toNat →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        (if s.pc.toNat = 0 then pool0' = pool0 else pool1' = pool1) →
        (if s.tc.toNat = 0 then tm1' = tm1 else tm0' = tm0) →
        (∀ i < s.tn.toNat,
          symListAt dstPool (dstTm.getD i 0#32).toNat =
            symListAt srcPool (srcTm.getD i 0#32).toNat ∧
          MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat) →
        monoTotalWords dstPool dstTm s.tn.toNat = s'.ptop.toNat →
        polyEval s.modW σ dstPool dstTm dstTl dstTh s.tn.toNat =
          polyEval s.modW σ srcPool srcTm dstTl dstTh s.tn.toNat →
        (arCtxMem cx s' ⋆ tMem s' tm0' tm1' ts0 tl0 th0 ts1 tl1 th1 pool0' pool1' ⋆ R) m' →
        Q () m')

theorem arCompactSpec_xfree : Spec.XFree arCompactSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
