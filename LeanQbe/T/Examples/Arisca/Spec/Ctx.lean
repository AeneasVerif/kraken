/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.SepTree

/-!
# ARiSCA `ArCtx` Logical State & Separation Predicate (`Arisca.Spec.Ctx`)

Pure `776`-byte `ArCtx` model (`ArCtxState`, `ArCtxLengthsOk`, `arCtxTree`, `arCtxMem`,
`zeroArCtxState`) with zero `Src.*` imports and zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec

open LeanQbe.T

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

end LeanQbe.T.Examples.Arisca.Spec

end
