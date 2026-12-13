/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Ctx
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Arisca.Spec.Header.Base
public import LeanQbe.T.Examples.Arisca.Spec.Parse.Base
public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base
public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Geom
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Logic.SlabChain

/-!
# ARiSCA Top-Level Checker State, Expressions & Arena Collapse (`Arisca.Proofs.Driver.D2Arena`)

Bundled static/dynamic table structs (`CmTabArrs`, `CmDynArrs`, `CmBase`), phase projection
expressions (`cmAig1`, `cmGatesExpr`, `cmConesExpr`, `cmSp0Expr`, `cmMainExpr`), `776`-byte
zeroed-workspace conversion (`array_zero776_to_arCtxMem`), and full dynamic+static arena
collapse (`collapse_dyn_and_tables`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Parse
open LeanQbe.T.Examples.Arisca.Proofs.Poly

/-! ## 1. Bundled Checker State & Phase Expressions -/

/-- Static AIG/ART/scratch arrays allocated by `ar_parse_aig` +
`ar_parse_art_header_and_tables`. -/
public structure CmTabArrs where
  aig : List (BitVec 64)
  olit : List (BitVec 32)
  bindArr : List (BitVec 32)
  ruleOff : List (BitVec 32)
  ruleN : List (BitVec 32)
  partnerArr : List (BitVec 32)
  flippedArr : List (BitVec 8)
  inNetArr : List (BitVec 32)
  outRefArr : List (BitVec 32)
  stkN : List (BitVec 32)
  stkP : List (BitVec 32)
  memoN : List (BitVec 32)
  memoV : List (BitVec 64)
  dense : List (BitVec 64)
  gsy : List (BitVec 32)
  gcl : List (BitVec 64)
  gch : List (BitVec 64)

/-- Dynamic workspace arrays allocated by `ar_setup_dynamic`. -/
public structure CmDynArrs where
  rsM : List (BitVec 32)
  rsL : List (BitVec 64)
  rsH : List (BitVec 64)
  rsPool : List (BitVec 32)
  tm0 : List (BitVec 32)
  tm1 : List (BitVec 32)
  ts0 : List (BitVec 64)
  tl0 : List (BitVec 64)
  th0 : List (BitVec 64)
  ts1 : List (BitVec 64)
  tl1 : List (BitVec 64)
  th1 : List (BitVec 64)
  pool0 : List (BitVec 32)
  pool1 : List (BitVec 32)
  qm : List (BitVec 32)
  qs : List (BitVec 64)
  ql : List (BitVec 64)
  qh : List (BitVec 64)
  ix : List (BitVec 32)
  ix2 : List (BitVec 32)
  bx : List (BitVec 32)
  vqOff : List (BitVec 32)
  vq : List (BitVec 32)
  vqSkip : List (BitVec 8)
  rm : List (BitVec 32)
  rl : List (BitVec 64)
  rh : List (BitVec 64)
  rm2 : List (BitVec 32)
  rl2 : List (BitVec 64)
  rh2 : List (BitVec 64)
  rpool : List (BitVec 32)

/-- Static tables lengths match `(g, s0)`. -/
@[expose] public def CmTabArrs.LenOk (t : CmTabArrs) (g : Aig) (s0 : ArCtxState) : Prop :=
  t.aig.length = g.I + 1 + g.ands.length ∧ t.olit.length = g.outs.length ∧
  t.bindArr.length = s0.n_nets.toNat ∧ t.ruleOff.length = s0.n_nets.toNat ∧
  t.ruleN.length = s0.n_nets.toNat ∧ t.partnerArr.length = s0.n_nets.toNat ∧
  t.flippedArr.length = s0.n_nets.toNat ∧ t.inNetArr.length = s0.n_in.toNat ∧
  t.outRefArr.length = s0.n_out.toNat ∧
  t.stkN.length = arTTStk ∧ t.stkP.length = arTTStk ∧
  t.memoN.length = arTTMaxAnd ∧ t.memoV.length = arTTMaxAnd ∧
  t.dense.length = 128 ∧ t.gsy.length = 85 ∧ t.gcl.length = 16 ∧ t.gch.length = 16

/-- Dynamic arrays lengths match `(cap, pw = 12 * cap)`. -/
@[expose] public def CmDynArrs.LenOk (d : CmDynArrs) (cap : Nat) : Prop :=
  let pw := 12 * cap
  d.rsM.length = cap ∧ d.rsL.length = cap ∧ d.rsH.length = cap ∧ d.rsPool.length = pw ∧
  d.tm0.length = cap ∧ d.tm1.length = cap ∧
  d.ts0.length = cap ∧ d.tl0.length = cap ∧ d.th0.length = cap ∧
  d.ts1.length = cap ∧ d.tl1.length = cap ∧ d.th1.length = cap ∧
  d.pool0.length = pw ∧ d.pool1.length = pw ∧
  d.qm.length = cap ∧ d.qs.length = cap ∧ d.ql.length = cap ∧ d.qh.length = cap ∧
  d.ix.length = cap ∧ d.ix2.length = cap ∧ d.bx.length = cap ∧
  d.vqOff.length = cap + 1 ∧ d.vq.length = pw ∧ d.vqSkip.length = cap ∧
  d.rm.length = cap ∧ d.rl.length = cap ∧ d.rh.length = cap ∧
  d.rm2.length = cap ∧ d.rl2.length = cap ∧ d.rh2.length = cap ∧ d.rpool.length = pw

/-- Separation predicate for the full arena (`top0..wlen` + static tables + dynamic slabs). -/
@[expose] public def cmArenaMem (s s0 : ArCtxState) (top0 : Nat) (t : CmTabArrs)
    (d : CmDynArrs) : Mem 64 → Prop :=
  aigArraysMem s t.aig t.olit ⋆
  netTablesMem s t.bindArr t.ruleOff t.ruleN t.partnerArr t.flippedArr t.inNetArr
    t.outRefArr ⋆
  gateScratchMem s t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
  region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
  rsMem s d.rsM d.rsL d.rsH d.rsPool ⋆
  tMem s d.tm0 d.tm1 d.ts0 d.tl0 d.th0 d.ts1 d.tl1 d.th1 d.pool0 d.pool1 ⋆
  qMem s d.qm d.qs d.ql d.qh d.ix d.ix2 d.bx d.vqOff d.vq d.vqSkip ⋆
  rMem s d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool ⋆
  region (s.w + s.top) (s.wlen.toNat - s.top.toNat)

/-- Static immutable invariants fixed after `ar_setup_dynamic`. -/
public structure CmBase (s0 : ArCtxState) (g : Aig) (top0 : Nat)
    (aigBytes artBytes : List UInt8) : Prop where
  w_pos : 0 < s0.w.toNat
  w_fit : s0.w.toNat + s0.wlen.toNat < 2 ^ 64
  top0_ge : 776 ≤ top0
  top0_le_top : top0 ≤ s0.top.toNat
  top_le_wlen : s0.top.toNat ≤ s0.wlen.toNat
  cap_lo : 16 ≤ s0.qcap.toNat
  cap_hi : s0.qcap.toNat ≤ 300000000
  pcap_eq : s0.pcap.toNat = 12 * s0.qcap.toNat
  rs_cap_eq : s0.rs_cap = s0.qcap
  tcap_eq : s0.tcap = s0.qcap
  rcap_eq : s0.rcap = s0.qcap
  rs_pcap_eq : s0.rs_pcap = s0.pcap
  rpcap_eq : s0.rpcap = s0.pcap
  g_M_le : g.M ≤ 0x3FFFFFF0
  s_M : s0.M.toNat = g.M
  s_I : s0.I.toNat = g.I
  s_A : s0.A.toNat = g.ands.length
  s_O : s0.O.toNat = g.outs.length
  art_fit : s0.art.toNat + artBytes.length < 2 ^ 64
  nw4 : 4 * s0.nw.toNat = artBytes.length
  nnets_bd : s0.n_nets.toNat ≤ 0x3FFFFFFF
  spec_bd : s0.spec = 0#32 ∨ s0.spec = 1#32 ∨ s0.spec = 2#32
  spec_word : s0.spec = BitVec.ofNat 32 (wordAt artBytes 2)
  tgeom : TablesGeom s0 (g.I + 1 + g.ands.length) g.outs.length
    s0.n_nets.toNat s0.n_in.toNat s0.n_out.toNat top0
  dgeom : DynGeom s0 top0 s0.qcap.toNat
  masks : MasksOk s0.modW s0.mlo s0.mhi

noncomputable section

@[expose] public noncomputable def cmStep64 (e : Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  match e with | @Expr.let_ _ _ _ [.bits 64] _ k => k (0#64, ()) | e => e

@[expose] public noncomputable def cmStep32 (e : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  match e with | @Expr.let_ _ _ _ [.bits 32] _ k => k (0#32, ()) | e => e

@[expose] public noncomputable def cmStepB (e : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  match e with | @Expr.let_ _ _ _ [.bool] _ k => k (false, ()) | e => e

@[expose] public noncomputable def cmLoad32 (e : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  match e with | @Expr.load _ _ _ (.bits 32) _ k => k 0#32 | e => e

@[expose] public noncomputable def cmJnzF (e : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  match e with | .jnz _ _ f => f | e => e

@[expose] public noncomputable def cmGrpHere (e : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  match e with
  | .group (sig := [[.bits 32]]) b _ =>
    Blocks.get (b ((fun _ _ => False), ())) .here (0#32, ())
  | e => e

@[expose] public def cmAig1 (cx art artLen : Val i64) : Expr Val Cont [.bool] :=
  cmGrpHere (cmStep32 (cmStep32 (cmLoad32 (cmStep64 (cmJnzF (cmStepB (cmStep64 (cmLoad32
    (cmStep64 (cmStep64 (cmStep64 (cmLoad32 (cmStep64 (cmStep64 (cmLoad32 (cmStep64 (cmJnzF
      (cmStepB (cmLoad32 (cmStep64
        (arisca_check_aig_body Val Cont (cx, art, artLen, ()))))))))))))))))))))))

@[expose, irreducible] public def cmGatesExpr (cx _aig _aigLen art artLen : Val i64) :
    Expr Val Cont [.bool] :=
  match cmJnzF (cmStepB (cmLoad32 (cmStep64 (cmGrpHere (cmJnzF (cmStepB (cmLoad32
      (cmStep64 (cmAig1 cx art artLen))))))))) with
  | @Expr.call _ _ _ _ _ [.bool] _ k2 _ =>
    match k2 (true, ()) with
    | .jnz _ (@Expr.call _ _ _ _ _ [.bool] _ k3 _) _ =>
      match k3 (true, ()) with
      | .jnz _ e _ => cmStep32 (cmStep32 (cmLoad32 (cmStep64 e)))
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

@[expose, irreducible] public def cmConesExpr (cx aig aigLen art artLen : Val i64) :
    Expr Val Cont [.bool] :=
  match cmGatesExpr cx aig aigLen art artLen with
  | .group (sig := [[.bits 32]]) b _ =>
    cmJnzF (cmStepB (cmLoad32 (cmStep64
      (Blocks.get (b ((fun _ _ => False), ())) .here (0#32, ())))))
  | _ => .ret (Arg.imm false, ())

@[expose, irreducible] public def cmSp0Expr (cx aig aigLen art artLen : Val i64) :
    Expr Val Cont [.bool] :=
  match cmConesExpr cx aig aigLen art artLen with
  | .group (sig := [[.bits 32]]) b _ =>
    cmJnzF (cmStepB (cmLoad32 (cmStep64
      (Blocks.get (b ((fun _ _ => False), ())) .here (0#32, ())))))
  | _ => .ret (Arg.imm false, ())

@[expose, irreducible] public def cmMainExpr (cx aig aigLen art artLen : Val i64) :
    Expr Val Cont [.bool] :=
  match cmSp0Expr cx aig aigLen art artLen with
  | @Expr.call _ _ _ _ _ [.bool] _ k _ =>
    match k (true, ()) with
    | .jnz _ e _ => e
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

end

/-! ## 2. Arena Collapse -/

public theorem collapse_dyn_and_tables {cx aigPtr : BitVec 64} {s s0 : ArCtxState} {top0 : Nat}
    {g : Aig} {aigBytes artBytes : List UInt8} {t : CmTabArrs} {d : CmDynArrs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t.LenOk g s0) (hdLen : d.LenOk s0.qcap.toNat)
    (hDyn : DynGeom s top0 s0.qcap.toNat)
    (hs_w : s.w = s0.w) (hs_wlen : s.wlen = s0.wlen)
    (hs_top_le : s.top.toNat ≤ s.wlen.toNat)
    (hs_tgeom : TablesGeom s (g.I + 1 + g.ands.length) g.outs.length
      s0.n_nets.toNat s0.n_in.toNat s0.n_out.toNat top0)
    (hm : (arCtxMem cx s ⋆ bytes s0.art artBytes ⋆ cmArenaMem s s0 top0 t d ⋆
      bytes aigPtr aigBytes ⋆ R) m) :
    (arCtxMem cx s ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
      bytes aigPtr aigBytes ⋆ bytes s0.art artBytes ⋆ R) m := by
  have h1 : (region (s.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
      rsMem s d.rsM d.rsL d.rsH d.rsPool ⋆
      tMem s d.tm0 d.tm1 d.ts0 d.tl0 d.th0 d.ts1 d.tl1 d.th1 d.pool0 d.pool1 ⋆
      qMem s d.qm d.qs d.ql d.qh d.ix d.ix2 d.bx d.vqOff d.vq d.vqSkip ⋆
      rMem s d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
      (arCtxMem cx s ⋆ aigArraysMem s t.aig t.olit ⋆
       netTablesMem s t.bindArr t.ruleOff t.ruleN t.partnerArr t.flippedArr t.inNetArr
         t.outRefArr ⋆
       gateScratchMem s t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
       bytes aigPtr aigBytes ⋆ bytes s0.art artBytes ⋆ R)) m := by
    dsimp only [cmArenaMem] at hm; rw [← hs_w] at hm; exact sep_cast hm (by ac_rfl)
  have h2 := dyn_collapse_avail hDyn (le_trans (le_refl top0) (align8_ge top0))
    hs_top_le (by rw [hs_w, hs_wlen]; exact hb.w_fit)
    hdLen.1 hdLen.2.1 hdLen.2.2.1 hdLen.2.2.2.1 hdLen.2.2.2.2.1 hdLen.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.1 hdLen.2.2.2.2.2.2.2.1 hdLen.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.1 hdLen.2.2.2.2.2.2.2.2.2.2.1 hdLen.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.1 hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h1
  have h3 : (aigArraysMem s t.aig t.olit ⋆
      netTablesMem s t.bindArr t.ruleOff t.ruleN t.partnerArr t.flippedArr t.inNetArr
        t.outRefArr ⋆
      gateScratchMem s t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
      region (s.w + BitVec.ofNat 64 top0) (s.wlen.toNat - top0) ⋆
      (arCtxMem cx s ⋆ bytes aigPtr aigBytes ⋆ bytes s0.art artBytes ⋆ R)) m :=
    sep_cast h2 (by ac_rfl)
  have h4 := tables_collapse_avail hs_tgeom hb.top0_ge
    (le_trans hb.top0_le_top (hs_wlen ▸ hb.top_le_wlen))
    (by rw [hs_w, hs_wlen]; exact hb.w_fit)
    htLen.1 htLen.2.1 htLen.2.2.1 htLen.2.2.2.1 htLen.2.2.2.2.1 htLen.2.2.2.2.2.1
    htLen.2.2.2.2.2.2.1 htLen.2.2.2.2.2.2.2.1 htLen.2.2.2.2.2.2.2.2.1 htLen.2.2.2.2.2.2.2.2.2.1
    htLen.2.2.2.2.2.2.2.2.2.2.1 htLen.2.2.2.2.2.2.2.2.2.2.2.1 htLen.2.2.2.2.2.2.2.2.2.2.2.2.1
    htLen.2.2.2.2.2.2.2.2.2.2.2.2.2.1 htLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    htLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 htLen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    h3
  rw [hs_w, hs_wlen] at h4
  exact sep_cast h4 (by ac_rfl)

public theorem bv32_add1_lt {i n : BitVec 32} (h : i.toNat < n.toNat) :
    (i + 1#32).toNat = i.toNat + 1 := bv32_add1_lt_toNat h

public theorem tgeom_rw {s0 s : ArCtxState} {aigLen O nNets nIn nOut top0 : Nat}
    (ht : TablesGeom s0 aigLen O nNets nIn nOut top0)
    (hw : s.w = s0.w) (h1 : s.aig = s0.aig) (h3 : s.olit = s0.olit)
    (h4 : s.bind = s0.bind) (h5 : s.rule_off = s0.rule_off) (h6 : s.rule_n = s0.rule_n)
    (h7 : s.partner = s0.partner) (h8 : s.flipped = s0.flipped) (h9 : s.in_net = s0.in_net)
    (h10 : s.out_ref = s0.out_ref) (h11 : s.stk_n = s0.stk_n) (h12 : s.stk_p = s0.stk_p)
    (h13 : s.memo_n = s0.memo_n) (h14 : s.memo_v = s0.memo_v) (h15 : s.dense = s0.dense)
    (h16 : s.gsy = s0.gsy) (h17 : s.gcl = s0.gcl) (h18 : s.gch = s0.gch) :
    TablesGeom s aigLen O nNets nIn nOut top0 :=
  { top_eq := ht.top_eq, aig_eq := h1 ▸ hw ▸ ht.aig_eq,
    olit_eq := h3 ▸ hw ▸ ht.olit_eq,
    bind_eq := h4 ▸ hw ▸ ht.bind_eq, rule_off_eq := h5 ▸ h4 ▸ ht.rule_off_eq,
    rule_n_eq := h6 ▸ h5 ▸ ht.rule_n_eq, partner_eq := h7 ▸ h6 ▸ ht.partner_eq,
    flipped_eq := h8 ▸ h7 ▸ ht.flipped_eq, in_net_eq := h9 ▸ h8 ▸ ht.in_net_eq,
    out_ref_eq := h10 ▸ h9 ▸ ht.out_ref_eq, stk_n_eq := h11 ▸ h10 ▸ ht.stk_n_eq,
    stk_p_eq := h12 ▸ h11 ▸ ht.stk_p_eq, memo_n_eq := h13 ▸ h12 ▸ ht.memo_n_eq,
    memo_v_eq := h14 ▸ h13 ▸ ht.memo_v_eq, dense_eq := h15 ▸ h14 ▸ ht.dense_eq,
    gsy_eq := h16 ▸ h15 ▸ ht.gsy_eq, gcl_eq := h17 ▸ h16 ▸ ht.gcl_eq,
    gch_eq := h18 ▸ h17 ▸ ht.gch_eq }

end LeanQbe.T.Examples.Arisca.Proofs.Driver
