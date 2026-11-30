/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.Base

/-!
# Specification of `ar_parse_aig` (`Arisca.Spec.Parse.ar_parse_aig`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_parse_aig(cx, b, n)`. -/
@[expose] def arParseAigSpec : Spec [i64, i64, i64] [.bool] :=
  fun ⟨cx, b, n, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (aigBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.top = 776#64 ∧
      776 ≤ s.wlen.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      n.toNat = aigBytes.length ∧
      (arCtxMem cx s ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes b aigBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        ((ok = false ∧ ∃ s' : ArCtxState,
            s'.w = s.w ∧ s'.wlen = s.wlen ∧
            s'.art = s.art ∧ s'.nw = s.nw ∧ s'.pos = s.pos ∧
            s'.rs_n = s.rs_n ∧ s'.rs_ptop = s.rs_ptop ∧
            s'.rs_cap = s.rs_cap ∧ s'.rs_pcap = s.rs_pcap ∧
            (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
              bytes b aigBytes ⋆ R) m') ∨
         (ok = true ∧ ∃ (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
            (s' : ArCtxState),
            parseAig (toNatBytes aigBytes) = some g ∧
            AigRep g aig olit ∧
            g.M ≤ 0x3FFFFFF0 ∧
            s'.w = s.w ∧ s'.wlen = s.wlen ∧
            s'.art = s.art ∧ s'.nw = s.nw ∧ s'.pos = s.pos ∧
            s'.rs_n = s.rs_n ∧ s'.rs_ptop = s.rs_ptop ∧
            s'.rs_cap = s.rs_cap ∧ s'.rs_pcap = s.rs_pcap ∧
            s'.ptop = s.ptop ∧ s'.tn = s.tn ∧ s'.qn = s.qn ∧
            s'.pc = s.pc ∧ s'.tc = s.tc ∧ s'.cur_nr = s.cur_nr ∧
            s'.M.toNat = g.M ∧ s'.I.toNat = g.I ∧
            s'.A.toNat = g.ands.length ∧ s'.O.toNat = g.outs.length ∧
            s'.aig = s.w + 776#64 ∧
            s'.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)) ∧
            s'.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length ∧
            s'.top.toNat ≤ s'.wlen.toNat ∧
            (arCtxMem cx s' ⋆
              array64 s'.aig aig ⋆
              array (t := i32) s'.olit olit ⋆
              region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆
              bytes b aigBytes ⋆ R) m')) →
        Q (ok, ⟨⟩) m')

theorem arParseAigSpec_xfree : Spec.XFree arParseAigSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Parse

end
