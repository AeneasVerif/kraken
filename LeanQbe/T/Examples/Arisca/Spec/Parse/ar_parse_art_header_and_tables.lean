/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.Base

/-!
# Specification of `ar_parse_art_header_and_tables`
(`Arisca.Spec.Parse.ar_parse_art_header_and_tables`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_parse_art_header_and_tables(cx, art, art_len)`. -/
@[expose] def arParseArtHeaderAndTablesSpec : Spec [i64, i64, i64] [.bool] :=
  fun ⟨cx, art, art_len, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.aig = s.w + 776#64 ∧
      s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)) ∧
      AigRep g aig olit ∧
      g.M ≤ 0x3FFFFFF0 ∧
      s.M.toNat = g.M ∧ s.I.toNat = g.I ∧
      s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      art_len.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      (arCtxMem cx s ⋆
        array64 s.aig aig ⋆
        array (t := i32) s.olit olit ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
        bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        ((ok = false ∧ ∃ s' : ArCtxState,
            s'.w = s.w ∧ s'.wlen = s.wlen ∧
            (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
              bytes art artBytes ⋆ R) m') ∨
         (ok = true ∧ ∃ (s' : ArCtxState)
            (bindArr ruleOff ruleN partnerArr : List (BitVec 32))
            (flippedArr : List (BitVec 8))
            (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
            (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32))
            (gcl gch : List (BitVec 64)),
            s'.w = s.w ∧ s'.wlen = s.wlen ∧
            s'.art = art ∧ 4 * s'.nw.toNat = artBytes.length ∧
            s'.pos.toNat = 10 + s'.n_nets.toNat + s'.n_in.toNat + s'.n_out.toNat ∧
            s'.pos.toNat ≤ s'.nw.toNat ∧
            s'.M = s.M ∧ s'.I = s.I ∧ s'.A = s.A ∧ s'.O = s.O ∧
            s'.n_nets.toNat ≤ 0x3FFFFFFF ∧
            s'.spec = BitVec.ofNat 32 (wordAt artBytes 2) ∧
            (s'.spec = 0#32 ∨ s'.spec = 1#32 ∨ s'.spec = 2#32) ∧
            s'.rs_n = 0#32 ∧ s'.rs_ptop = 0#64 ∧ s'.rs_cap = 0#32 ∧ s'.rs_pcap = 0#64 ∧
            s'.ptop = s.ptop ∧ s'.tn = s.tn ∧ s'.qn = s.qn ∧
            s'.pc = s.pc ∧ s'.tc = s.tc ∧ s'.cur_nr = s.cur_nr ∧
            s'.top.toNat = tablesEndTop (g.I + 1 + g.ands.length) g.outs.length
              s'.n_nets.toNat s'.n_in.toNat s'.n_out.toNat ∧
            s'.top.toNat ≤ s'.wlen.toNat ∧
            TablesGeom s' (g.I + 1 + g.ands.length) g.outs.length
              s'.n_nets.toNat s'.n_in.toNat s'.n_out.toNat s'.top.toNat ∧
            MasksOk s'.modW s'.mlo s'.mhi ∧
            BindRep s' g bindArr inNetArr outRefArr ∧
            bindArr.length = s'.n_nets.toNat ∧
            ruleOff.length = s'.n_nets.toNat ∧
            ruleN.length = s'.n_nets.toNat ∧
            partnerArr.length = s'.n_nets.toNat ∧
            flippedArr.length = s'.n_nets.toNat ∧
            inNetArr.length = s'.n_in.toNat ∧
            outRefArr.length = s'.n_out.toNat ∧
            stkN.length = arTTStk ∧ stkP.length = arTTStk ∧
            memoN.length = arTTMaxAnd ∧ memoV.length = arTTMaxAnd ∧
            dense.length = 128 ∧ gsy.length = 85 ∧ gcl.length = 16 ∧ gch.length = 16 ∧
            (∀ i < s'.n_nets.toNat, flippedArr.getD i 0#8 = 0#8) ∧
            (∀ σ : Nat → Bool, PartnerRep σ s'.n_nets.toNat partnerArr ∧
              RulesRep s'.modW σ s' ruleOff ruleN [] [] [] []) ∧
            (arCtxMem cx s' ⋆
              aigArraysMem s' aig olit ⋆
              netTablesMem s' bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
              gateScratchMem s' stkN stkP memoN memoV dense gsy gcl gch ⋆
              region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆
              bytes art artBytes ⋆ R) m')) →
        Q (ok, ⟨⟩) m')

theorem arParseArtHeaderAndTablesSpec_xfree : Spec.XFree arParseArtHeaderAndTablesSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Parse

end
