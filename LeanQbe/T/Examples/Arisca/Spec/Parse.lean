/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Specification Module for `Parse` (`Arisca.Spec.Parse`)

Static AIG/ART/scratch slab geometry (`tablesEndTop`, `TablesGeom`), all `5` `Parse` function
contracts, and the canonical `specs` table (`specs_nodup`, `specs_noExit`, `specs_xfree`, `has_*`).
Zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-! ## 1. Static AIG/ART/Scratch Slab Geometry -/

/-- Total byte offset at the end of the `17` static/AIG/table/scratch slabs (`776 + ...`). -/
@[expose] def tablesEndTop (aigLen O nNets nIn nOut : Nat) : Nat :=
  let t0 := 776 + 8 * aigLen + align8 (4 * O)
  let t1 := t0 + align8 (4 * nNets)
  let t2 := t1 + align8 (4 * nNets)
  let t3 := t2 + align8 (4 * nNets)
  let t4 := t3 + align8 (4 * nNets)
  let t5 := t4 + align8 nNets
  let t6 := t5 + align8 (4 * nIn)
  let t7 := t6 + align8 (4 * nOut)
  t7 + 4 * arTTStk + 4 * arTTStk + 4 * arTTMaxAnd + 8 * arTTMaxAnd +
    8 * 128 + align8 (4 * 85) + 8 * 16 + 8 * 16

/-- Exact contiguous pointer geometry for `aigArraysMem`, `netTablesMem`, and `gateScratchMem`. -/
structure TablesGeom (s : ArCtxState) (aigLen O nNets nIn nOut top0 : Nat) : Prop where
  top_eq : top0 = tablesEndTop aigLen O nNets nIn nOut
  aig_eq : s.aig = s.w + 776#64
  olit_eq : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * aigLen)
  bind_eq :
    s.bind = s.w + BitVec.ofNat 64 (776 + 8 * aigLen + align8 (4 * O))
  rule_off_eq : s.rule_off = s.bind + BitVec.ofNat 64 (align8 (4 * nNets))
  rule_n_eq : s.rule_n = s.rule_off + BitVec.ofNat 64 (align8 (4 * nNets))
  partner_eq : s.partner = s.rule_n + BitVec.ofNat 64 (align8 (4 * nNets))
  flipped_eq : s.flipped = s.partner + BitVec.ofNat 64 (align8 (4 * nNets))
  in_net_eq : s.in_net = s.flipped + BitVec.ofNat 64 (align8 nNets)
  out_ref_eq : s.out_ref = s.in_net + BitVec.ofNat 64 (align8 (4 * nIn))
  stk_n_eq : s.stk_n = s.out_ref + BitVec.ofNat 64 (align8 (4 * nOut))
  stk_p_eq : s.stk_p = s.stk_n + BitVec.ofNat 64 (4 * arTTStk)
  memo_n_eq : s.memo_n = s.stk_p + BitVec.ofNat 64 (4 * arTTStk)
  memo_v_eq : s.memo_v = s.memo_n + BitVec.ofNat 64 (4 * arTTMaxAnd)
  dense_eq : s.dense = s.memo_v + BitVec.ofNat 64 (8 * arTTMaxAnd)
  gsy_eq : s.gsy = s.dense + BitVec.ofNat 64 (8 * 128)
  gcl_eq : s.gcl = s.gsy + BitVec.ofNat 64 (align8 (4 * 85))
  gch_eq : s.gch = s.gcl + BitVec.ofNat 64 (8 * 16)

/-! ## 2. Function Specifications -/

/-- WP specification for `ar_pnum(b, n, pos)`. -/
@[expose] def arPnumSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun ⟨b, n, pos, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes b bs ⋆ R) m ∧
      (∀ (ok : Bool) (p' : BitVec 64) (v : BitVec 32),
        (ok = true →
          pos.toNat < p'.toNat ∧ p'.toNat ≤ n.toNat ∧
          (p'.toNat < n.toNat → isDigit (bs.getD p'.toNat 0).toNat = false) ∧
          (∀ (term : Nat) {β : Type} (fail : β) (k : Nat → List Nat → β),
            p'.toNat < n.toNat → (bs.getD p'.toNat 0).toNat = term →
            pnum term fail ((toNatBytes bs).drop pos.toNat) k =
              k v.toNat ((toNatBytes bs).drop (p'.toNat + 1)))) →
        Q (ok, p', v, ⟨⟩) m)

/-- WP specification for `ar_pch(b, n, pos, c)`. -/
@[expose] def arPchSpec : Spec [i64, i64, i64, i8] [.bool, i64] :=
  fun ⟨b, n, pos, c, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes b bs ⋆ R) m ∧
      (∀ (ok : Bool) (p' : BitVec 64),
        ((pos.toNat < n.toNat ∧ (bs.getD pos.toNat 0).toNat = c.toNat →
          ok = true ∧ p' = pos + 1 ∧ p'.toNat = pos.toNat + 1 ∧ pos.toNat + 1 ≤ n.toNat) ∧
         (¬ (pos.toNat < n.toNat ∧ (bs.getD pos.toNat 0).toNat = c.toNat) →
          ok = false ∧ p' = pos)) →
        Q (ok, p', ⟨⟩) m)

/-- WP specification for `ar_pvarint(b, n, pos)`. -/
@[expose] def arPvarintSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun ⟨b, n, pos, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes b bs ⋆ R) m ∧
      (∀ (ok : Bool) (p' : BitVec 64) (v : BitVec 32),
        (ok = true →
          pos.toNat < p'.toNat ∧ p'.toNat ≤ n.toNat ∧
          (∀ {β : Type} (fail : β) (k : Nat → List Nat → β),
            pvar fail ((toNatBytes bs).drop pos.toNat) k =
              k v.toNat ((toNatBytes bs).drop p'.toNat))) →
        Q (ok, p', v, ⟨⟩) m)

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

/-! ## 3. Canonical `SpecEntry` Table & `Env.Has` Projections -/

/-- Canonical `5`-row `SpecEntry` table matching `Parse` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"ar_pnum", [i64, i64, i64], [.bool, i64, i32], arPnumSpec, true⟩
  , ⟨"ar_pch", [i64, i64, i64, i8], [.bool, i64], arPchSpec, true⟩
  , ⟨"ar_pvarint", [i64, i64, i64], [.bool, i64, i32], arPvarintSpec, true⟩
  , ⟨"ar_parse_aig", [i64, i64, i64], [.bool], arParseAigSpec, true⟩
  , ⟨"ar_parse_art_header_and_tables", [i64, i64, i64], [.bool],
      arParseArtHeaderAndTablesSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  repeat (cases he <;> first | xfree | rename_i he)

theorem has_ar_pnum {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_pnum" arPnumSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 0) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_pch {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_pch" arPchSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 1) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_pvarint {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_pvarint" arPvarintSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 2) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_parse_aig {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_parse_aig" arParseAigSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 3) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_parse_art_header_and_tables {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_parse_art_header_and_tables" arParseArtHeaderAndTablesSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 4) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

end LeanQbe.T.Examples.Arisca.Spec.Parse

end
