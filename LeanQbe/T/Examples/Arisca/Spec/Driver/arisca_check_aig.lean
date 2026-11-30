/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `arisca_check_aig` (`Arisca.Spec.Driver.arisca_check_aig`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `arisca_check_aig(cx, art, art_len)` on already-parsed AIG arrays. -/
@[expose] def ariscaCheckAigSpec : Spec [i64, i64, i64] [.bool] :=
  fun ⟨cx, art, artLen, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.aig = s.w + 776#64 ∧
      s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)) ∧
      AigArraysRep g aig olit ∧
      s.M.toNat = g.M ∧ s.I.toNat = g.I ∧
      s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧
      s.pc = 0#32 ∧ s.tc = 0#32 ∧ s.cur_nr = 0#32 ∧
      artLen.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      (arCtxMem cx s ⋆
        array64 s.aig aig ⋆
        array (t := i32) s.olit olit ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
        bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m')

theorem ariscaCheckAigSpec_xfree : Spec.XFree ariscaCheckAigSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
