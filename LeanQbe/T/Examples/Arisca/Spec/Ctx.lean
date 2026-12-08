/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.SepTree
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.FrameCalc.Std.RecordSupport
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Examples.Arisca.Src.Header

/-!
# ARiSCA `ArCtx` Logical State, `c0_record_bytes!` Views & Separation Predicate (`Arisca.Spec.Ctx`)

Pure `776`-byte `ArCtx` model (`ArCtxState`, `ArCtxLengthsOk`, `arCtxTree`, `arCtxMem`,
`zeroArCtxState`) plus canonical `c0_record_bytes!` views (`ArCtx`, `ArAigDesc`, `ArBytesDesc`)
with zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec

open LeanQbe.T
open LeanQbe.T.Frontend.C0

c0_header_record_bytes! [ArCtx] "arisca_internal.h"

c0_record_bytes! [ArAigDesc, ArBytesDesc] "
typedef struct {
  u64 *aig;
  u32 *olit;
  u32 M;
  u32 I;
  u32 A;
  u32 O;
} ArAigDesc;

typedef struct {
  const u8 *aig;
  u64 aig_len;
  u64 spec;
} ArBytesDesc;
"

/-- Logical mirror of the `776`-byte C0 `ArCtx` struct (`56` `u64` scalars, `8` `u64` arrays,
`22` `u32` scalars, `5` `u32` arrays). -/
structure ArCtxState where
  w : BitVec 64
  wlen : BitVec 64
  top : BitVec 64
  mlo : BitVec 64
  mhi : BitVec 64
  aig : BitVec 64
  aig_pad : BitVec 64
  olit : BitVec 64
  art : BitVec 64
  nw : BitVec 64
  pos : BitVec 64
  bind : BitVec 64
  in_net : BitVec 64
  out_ref : BitVec 64
  rule_off : BitVec 64
  rule_n : BitVec 64
  partner : BitVec 64
  flipped : BitVec 64
  stk_n : BitVec 64
  stk_p : BitVec 64
  memo_n : BitVec 64
  memo_v : BitVec 64
  dense : BitVec 64
  gsy : BitVec 64
  gcl : BitVec 64
  gch : BitVec 64
  g_lmask : List (BitVec 64)
  g_tin : List (BitVec 64)
  g_tto : List (BitVec 64)
  rs_m : BitVec 64
  rs_l : BitVec 64
  rs_h : BitVec 64
  rs_pool : BitVec 64
  rs_ptop : BitVec 64
  rs_pcap : BitVec 64
  tm : List (BitVec 64)
  ts : List (BitVec 64)
  tl : List (BitVec 64)
  th : List (BitVec 64)
  pool : List (BitVec 64)
  ptop : BitVec 64
  pcap : BitVec 64
  qm : BitVec 64
  qs : BitVec 64
  ql : BitVec 64
  qh : BitVec 64
  ix : BitVec 64
  ix2 : BitVec 64
  bx : BitVec 64
  vq_off : BitVec 64
  vq : BitVec 64
  vq_skip : BitVec 64
  rm : BitVec 64
  rm2 : BitVec 64
  rl : BitVec 64
  rh : BitVec 64
  rl2 : BitVec 64
  rh2 : BitVec 64
  rpool : BitVec 64
  rpcap : BitVec 64
  cur_rm : BitVec 64
  cur_rl : BitVec 64
  cur_rh : BitVec 64
  cur_rp : BitVec 64
  n_out : BitVec 32
  M : BitVec 32
  I : BitVec 32
  A : BitVec 32
  O : BitVec 32
  spec : BitVec 32
  n_in : BitVec 32
  n_nets : BitVec 32
  n_gates : BitVec 32
  n_cones : BitVec 32
  n_main : BitVec 32
  rs_n : BitVec 32
  rs_cap : BitVec 32
  tc : BitVec 32
  tn : BitVec 32
  tcap : BitVec 32
  pc : BitVec 32
  qn : BitVec 32
  qcap : BitVec 32
  rcap : BitVec 32
  cur_nr : BitVec 32
  g_outs : List (BitVec 32)
  g_innet : List (BitVec 32)
  g_inneg : List (BitVec 32)
  g_lnode : List (BitVec 32)
  g_vs : List (BitVec 32)
  pad_end : BitVec 32

/-- Modulus bitwidth (`n_out / 2` in `SPEC_MITER` `spec = 2`, else `n_out`). -/
@[expose] def ArCtxState.modW (s : ArCtxState) : Nat :=
  if s.spec = 2#32 then s.n_out.toNat / 2 else s.n_out.toNat

/-- `26` leading `u64` words of `ArCtxState` (`+0 .. +200`). -/
@[expose] def ArCtxState.blk0 (s : ArCtxState) : List (BitVec 64) :=
  [ s.w, s.wlen, s.top, s.mlo, s.mhi, s.aig, s.aig_pad, s.olit, s.art, s.nw, s.pos
  , s.bind, s.in_net, s.out_ref, s.rule_off, s.rule_n, s.partner, s.flipped
  , s.stk_n, s.stk_p, s.memo_n, s.memo_v, s.dense, s.gsy, s.gcl, s.gch ]

/-- `6` rule-store `u64` words of `ArCtxState` (`+296 .. +336`). -/
@[expose] def ArCtxState.blk1 (s : ArCtxState) : List (BitVec 64) :=
  [ s.rs_m, s.rs_l, s.rs_h, s.rs_pool, s.rs_ptop, s.rs_pcap ]

/-- `24` trailing `u64` words of `ArCtxState` (`+424 .. +608`). -/
@[expose] def ArCtxState.blk2 (s : ArCtxState) : List (BitVec 64) :=
  [ s.ptop, s.pcap, s.qm, s.qs, s.ql, s.qh, s.ix, s.ix2, s.bx, s.vq_off, s.vq, s.vq_skip
  , s.rm, s.rm2, s.rl, s.rh, s.rl2, s.rh2, s.rpool, s.rpcap
  , s.cur_rm, s.cur_rl, s.cur_rh, s.cur_rp ]

/-- `21` scalar `u32` words of `ArCtxState` (`+616 .. +696`). -/
@[expose] def ArCtxState.u32Blk (s : ArCtxState) : List (BitVec 32) :=
  [ s.n_out, s.M, s.I, s.A, s.O, s.spec, s.n_in, s.n_nets, s.n_gates, s.n_cones, s.n_main
  , s.rs_n, s.rs_cap, s.tc, s.tn, s.tcap, s.pc, s.qn, s.qcap, s.rcap, s.cur_nr ]

/-- Length invariant for the `13` fixed embedded arrays of `ArCtxState`. -/
structure ArCtxLengthsOk (s : ArCtxState) : Prop where
  g_lmask : s.g_lmask.length = 6
  g_tin : s.g_tin.length = 3
  g_tto : s.g_tto.length = 2
  tm : s.tm.length = 2
  ts : s.ts.length = 2
  tl : s.tl.length = 2
  th : s.th.length = 2
  pool : s.pool.length = 2
  g_outs : s.g_outs.length = 2
  g_innet : s.g_innet.length = 3
  g_inneg : s.g_inneg.length = 3
  g_lnode : s.g_lnode.length = 6
  g_vs : s.g_vs.length = 4

/-- Balanced `18`-leaf `SepTree` for `ArCtx` at `cx`. -/
@[expose] def arCtxTree (cx : BitVec 64) (s : ArCtxState) : SepTree :=
  .node
    (.node
      (.node
        (.node (.leaf (array64 cx s.blk0)) (.leaf (array64 (cx + 208) s.g_lmask)))
        (.node (.leaf (array64 (cx + 256) s.g_tin)) (.leaf (array64 (cx + 280) s.g_tto))))
      (.node
        (.node (.leaf (array64 (cx + 296) s.blk1)) (.leaf (array64 (cx + 344) s.tm)))
        (.node (.leaf (array64 (cx + 360) s.ts))
          (.node (.leaf (array64 (cx + 376) s.tl)) (.leaf (array64 (cx + 392) s.th))))))
    (.node
      (.node
        (.node (.leaf (array64 (cx + 408) s.pool)) (.leaf (array64 (cx + 424) s.blk2)))
        (.node (.leaf (array (t := i32) (cx + 616) s.u32Blk))
          (.leaf (array (t := i32) (cx + 700) s.g_outs))))
      (.node
        (.node (.leaf (array (t := i32) (cx + 708) s.g_innet))
          (.leaf (array (t := i32) (cx + 720) s.g_inneg)))
        (.node (.leaf (array (t := i32) (cx + 732) s.g_lnode))
          (.node (.leaf (array (t := i32) (cx + 756) s.g_vs))
            (.leaf (cell (t := i32) (cx + 772) s.pad_end))))))

/-- Exact `776`-byte separation predicate for `ArCtx` at `cx`, carrying `ArCtxLengthsOk s`. -/
@[expose] def arCtxMem (cx : BitVec 64) (s : ArCtxState) : Mem 64 → Prop :=
  fun m => ArCtxLengthsOk s ∧ (arCtxTree cx s).eval m

/-- Canonical all-zero `776`-byte `ArCtxState` produced by the zeroing loop. -/
@[expose] def zeroArCtxState : ArCtxState :=
  { w := 0#64, wlen := 0#64, top := 0#64, mlo := 0#64, mhi := 0#64,
    aig := 0#64, aig_pad := 0#64, olit := 0#64, art := 0#64, nw := 0#64, pos := 0#64,
    bind := 0#64, in_net := 0#64, out_ref := 0#64, rule_off := 0#64, rule_n := 0#64,
    partner := 0#64, flipped := 0#64,
    stk_n := 0#64, stk_p := 0#64, memo_n := 0#64, memo_v := 0#64,
    dense := 0#64, gsy := 0#64, gcl := 0#64, gch := 0#64,
    g_lmask := List.replicate 6 0#64, g_tin := List.replicate 3 0#64,
    g_tto := List.replicate 2 0#64,
    rs_m := 0#64, rs_l := 0#64, rs_h := 0#64, rs_pool := 0#64, rs_ptop := 0#64, rs_pcap := 0#64,
    tm := List.replicate 2 0#64, ts := List.replicate 2 0#64, tl := List.replicate 2 0#64,
    th := List.replicate 2 0#64, pool := List.replicate 2 0#64,
    ptop := 0#64, pcap := 0#64, qm := 0#64, qs := 0#64, ql := 0#64, qh := 0#64,
    ix := 0#64, ix2 := 0#64, bx := 0#64, vq_off := 0#64, vq := 0#64, vq_skip := 0#64,
    rm := 0#64, rm2 := 0#64, rl := 0#64, rh := 0#64, rl2 := 0#64, rh2 := 0#64,
    rpool := 0#64, rpcap := 0#64, cur_rm := 0#64, cur_rl := 0#64, cur_rh := 0#64, cur_rp := 0#64,
    n_out := 0#32, M := 0#32, I := 0#32, A := 0#32, O := 0#32, spec := 0#32,
    n_in := 0#32, n_nets := 0#32, n_gates := 0#32, n_cones := 0#32, n_main := 0#32,
    rs_n := 0#32, rs_cap := 0#32, tc := 0#32, tn := 0#32, tcap := 0#32,
    pc := 0#32, qn := 0#32, qcap := 0#32, rcap := 0#32, cur_nr := 0#32,
    g_outs := List.replicate 2 0#32, g_innet := List.replicate 3 0#32,
    g_inneg := List.replicate 3 0#32, g_lnode := List.replicate 6 0#32,
    g_vs := List.replicate 4 0#32, pad_end := 0#32 }

/-- Total fixed-length array coercion backing `ArCtxState.toArCtx`
(padding/truncating via `getD`). -/
@[expose] def mkC0Arr {α : Type} (n : Nat) (d : α) (xs : List α) : FC.C0Arr α n :=
  ⟨(List.range n).map (fun i => xs.getD i d), by rw [List.length_map, List.length_range]⟩

/-- Project `ArCtxState` onto the canonical generated `Spec.ArCtx` byte-record view. -/
@[expose] def ArCtxState.toArCtx (s : ArCtxState) : ArCtx :=
  { w := s.w, wlen := s.wlen, top := s.top, mlo := s.mlo, mhi := s.mhi,
    aig := s.aig, aig_pad := s.aig_pad, olit := s.olit, art := s.art, nw := s.nw, pos := s.pos,
    bind := s.bind, in_net := s.in_net, out_ref := s.out_ref, rule_off := s.rule_off,
    rule_n := s.rule_n, partner := s.partner, flipped := s.flipped,
    stk_n := s.stk_n, stk_p := s.stk_p, memo_n := s.memo_n, memo_v := s.memo_v,
    dense := s.dense, gsy := s.gsy, gcl := s.gcl, gch := s.gch,
    g_lmask := mkC0Arr 6 0#64 s.g_lmask, g_tin := mkC0Arr 3 0#64 s.g_tin,
    g_tto := mkC0Arr 2 0#64 s.g_tto,
    rs_m := s.rs_m, rs_l := s.rs_l, rs_h := s.rs_h, rs_pool := s.rs_pool,
    rs_ptop := s.rs_ptop, rs_pcap := s.rs_pcap,
    tm := mkC0Arr 2 0#64 s.tm, ts := mkC0Arr 2 0#64 s.ts, tl := mkC0Arr 2 0#64 s.tl,
    th := mkC0Arr 2 0#64 s.th, pool := mkC0Arr 2 0#64 s.pool,
    ptop := s.ptop, pcap := s.pcap, qm := s.qm, qs := s.qs, ql := s.ql, qh := s.qh,
    ix := s.ix, ix2 := s.ix2, bx := s.bx, vq_off := s.vq_off, vq := s.vq, vq_skip := s.vq_skip,
    rm := s.rm, rm2 := s.rm2, rl := s.rl, rh := s.rh, rl2 := s.rl2, rh2 := s.rh2,
    rpool := s.rpool, rpcap := s.rpcap, cur_rm := s.cur_rm, cur_rl := s.cur_rl,
    cur_rh := s.cur_rh, cur_rp := s.cur_rp,
    n_out := s.n_out, M := s.M, I := s.I, A := s.A, O := s.O, spec := s.spec,
    n_in := s.n_in, n_nets := s.n_nets, n_gates := s.n_gates, n_cones := s.n_cones,
    n_main := s.n_main, rs_n := s.rs_n, rs_cap := s.rs_cap, tc := s.tc, tn := s.tn,
    tcap := s.tcap, pc := s.pc, qn := s.qn, qcap := s.qcap, rcap := s.rcap, cur_nr := s.cur_nr,
    g_outs := mkC0Arr 2 0#32 s.g_outs, g_innet := mkC0Arr 3 0#32 s.g_innet,
    g_inneg := mkC0Arr 3 0#32 s.g_inneg, g_lnode := mkC0Arr 6 0#32 s.g_lnode,
    g_vs := mkC0Arr 4 0#32 s.g_vs, pad_end := s.pad_end }

/-- Lift a generated `Spec.ArCtx` byte-record view back into `ArCtxState`. -/
@[expose] def toArCtxState (r : ArCtx) : ArCtxState :=
  { w := r.w, wlen := r.wlen, top := r.top, mlo := r.mlo, mhi := r.mhi,
    aig := r.aig, aig_pad := r.aig_pad, olit := r.olit, art := r.art, nw := r.nw, pos := r.pos,
    bind := r.bind, in_net := r.in_net, out_ref := r.out_ref, rule_off := r.rule_off,
    rule_n := r.rule_n, partner := r.partner, flipped := r.flipped,
    stk_n := r.stk_n, stk_p := r.stk_p, memo_n := r.memo_n, memo_v := r.memo_v,
    dense := r.dense, gsy := r.gsy, gcl := r.gcl, gch := r.gch,
    g_lmask := r.g_lmask.toList, g_tin := r.g_tin.toList, g_tto := r.g_tto.toList,
    rs_m := r.rs_m, rs_l := r.rs_l, rs_h := r.rs_h, rs_pool := r.rs_pool,
    rs_ptop := r.rs_ptop, rs_pcap := r.rs_pcap,
    tm := r.tm.toList, ts := r.ts.toList, tl := r.tl.toList, th := r.th.toList,
    pool := r.pool.toList,
    ptop := r.ptop, pcap := r.pcap, qm := r.qm, qs := r.qs, ql := r.ql, qh := r.qh,
    ix := r.ix, ix2 := r.ix2, bx := r.bx, vq_off := r.vq_off, vq := r.vq, vq_skip := r.vq_skip,
    rm := r.rm, rm2 := r.rm2, rl := r.rl, rh := r.rh, rl2 := r.rl2, rh2 := r.rh2,
    rpool := r.rpool, rpcap := r.rpcap, cur_rm := r.cur_rm, cur_rl := r.cur_rl,
    cur_rh := r.cur_rh, cur_rp := r.cur_rp,
    n_out := r.n_out, M := r.M, I := r.I, A := r.A, O := r.O, spec := r.spec,
    n_in := r.n_in, n_nets := r.n_nets, n_gates := r.n_gates, n_cones := r.n_cones,
    n_main := r.n_main, rs_n := r.rs_n, rs_cap := r.rs_cap, tc := r.tc, tn := r.tn,
    tcap := r.tcap, pc := r.pc, qn := r.qn, qcap := r.qcap, rcap := r.rcap, cur_nr := r.cur_nr,
    g_outs := r.g_outs.toList, g_innet := r.g_innet.toList, g_inneg := r.g_inneg.toList,
    g_lnode := r.g_lnode.toList, g_vs := r.g_vs.toList, pad_end := r.pad_end }

end LeanQbe.T.Examples.Arisca.Spec

end
