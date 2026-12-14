/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtSoundPoly
public import LeanQbe.T.Examples.Arisca.ArtSoundAux
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.SepTree
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.FrameCalc.Std.RecordSupport
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Examples.Arisca.Src.Header

/-!
# ARiSCA Shared Core Definitions, `ArCtx` Layout, & Workspace Predicates (`Arisca.Spec.Core`)

Pure definitions shared across `Header`, `Parse`, `Poly`, `Driver`, and `Module` specifications
(`0` theorems, `0` cross-`Spec` imports, `0` `SlabChain` import, `0` `Proof.*` imports):
- `ArCtx` `776`-byte state (`ArCtxState`, `ArCtxLengthsOk`, `arCtxTree`, `arCtxMem`,
  `zeroArCtxState`) plus `c0_record_bytes!` views (`ArCtx`, `ArAigDesc`, `ArBytesDesc`)
- Word-decoding and `128`-bit modular coefficient defs (`Spec.Header.{u32LE, wordAt, maskVal64,
  MasksOk, coeff128}`)
- AIG/polynomial invariants (`AigArraysRep`, `AigRep`, `aigOfArrays`, `cSig`, `ariscaCircuitProp`,
  `sp0TargetEval`, `BindRep`, `symListAt`, `monoValL`, `termEval`, `polyEval*`, `MonoSliceOk`,
  `PartnerRep`, `RulesRep`, `CurRRep`, `sigBit`, `MonoSorted`, `SigOk`, `RulesSorted`)
- Aligned workspace slab predicates (`arrayPad`, `aigArraysMem`, `netTablesMem`, `gateScratchMem`,
  `rsMem`, `tMem`, `qMem`, `rMem`) and shared polynomial defs (`Spec.Poly.{monoTotalWords,
  SymsBound}`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Arisca

/-! ## 1. `ArCtx` `c0_record_bytes!` Views & `776`-Byte Separation Predicate -/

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

/-! ## 2. Pure Word-Decoding & 128-Bit Modular Coefficient Definitions (`Spec.Header`) -/

namespace Header

/-- Little-endian 32-bit unsigned value of `4` bytes. -/
@[expose] def u32LE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

/-- Little-endian `u32` word `idx` of byte list `bs`. -/
@[expose] def wordAt (bs : List UInt8) (idx : Nat) : Nat :=
  u32LE (bs.getD (4 * idx) 0) (bs.getD (4 * idx + 1) 0)
    (bs.getD (4 * idx + 2) 0) (bs.getD (4 * idx + 3) 0)

/-- Low `k` bits set in a `64`-bit word (`min k 64` ones). -/
@[expose] def maskVal64 (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ min k 64 - 1)

/-- Canonical `mlo`/`mhi` bitmasks matching `1 ≤ n_out ≤ 128`. -/
@[expose] def MasksOk (n_out : Nat) (mlo mhi : BitVec 64) : Prop :=
  1 ≤ n_out ∧ n_out ≤ 128 ∧ mlo = maskVal64 n_out ∧ mhi = maskVal64 (n_out - 64)

/-- `(lo, hi)` interpreted modulo `2 ^ n_out` as `BitVec n_out`. -/
@[expose] def coeff128 (n_out : Nat) (lo hi : BitVec 64) : BitVec n_out :=
  BitVec.ofNat n_out (lo.toNat + 2 ^ 64 * hi.toNat)

end Header

/-! ## 3. Constants, AIG Representation & Signal Valuation (`cSig`) -/

@[expose] def cNone32 : BitVec 32 := 0xFFFFFFFF#32
@[expose] def arAccept64 : BitVec 64 := 20#64
@[expose] def arReject64 : BitVec 64 := 0#64
@[expose] def arArtMagic32 : BitVec 32 := 0x31545241#32
@[expose] def arTTMaxAnd : Nat := 64
@[expose] def arTTStk : Nat := 160
@[expose] def arRMaxF : Nat := 24
@[expose] def arWRatio : Nat := 12

/-- Byte list converted to `List Nat` matching `ArtCore.parseAig`. -/
@[expose] def toNatBytes (bs : List UInt8) : List Nat := bs.map UInt8.toNat

/-- Low 32-bit literal unpacked from a packed AoS `u64` gate word. -/
@[expose] def aigLo32 (entry : BitVec 64) : BitVec 32 := entry.setWidth 32

/-- High 32-bit literal unpacked from a packed AoS `u64` gate word. -/
@[expose] def aigHi32 (entry : BitVec 64) : BitVec 32 := (entry >>> 32).setWidth 32

/-- Partial AIG array correspondence before `arisca_check_aig`'s runtime well-formedness checks. -/
structure AigArraysRep (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32)) : Prop where
  aig_len : aig.length = g.I + 1 + g.ands.length
  olit_len : olit.length = g.outs.length
  ands_eq : ∀ j, j < g.ands.length →
    let entry := aig.getD (g.I + 1 + j) 0#64
    let lo := (aigLo32 entry).toNat
    let hi := (aigHi32 entry).toNat
    let p := g.ands.getD j (0, 0)
    (lo = p.1 ∧ hi = p.2) ∨ (lo = p.2 ∧ hi = p.1)
  olit_eq : ∀ j, j < g.outs.length → (olit.getD j 0#32).toNat = g.outs.getD j 0

/-- Soundness invariant linking parsed `Aig` to C0's `(aig, olit)` arrays. -/
structure AigRep (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32)) : Prop where
  i_le_m : g.I ≤ g.M
  m_eq : g.M = g.I + g.ands.length
  aig_len : aig.length = g.I + 1 + g.ands.length
  olit_len : olit.length = g.outs.length
  ands_eq : ∀ j, j < g.ands.length →
    let entry := aig.getD (g.I + 1 + j) 0#64
    let lo := (aigLo32 entry).toNat
    let hi := (aigHi32 entry).toNat
    let p := g.ands.getD j (0, 0)
    (lo = p.1 ∧ hi = p.2) ∨ (lo = p.2 ∧ hi = p.1)
  olit_eq : ∀ j, j < g.outs.length → (olit.getD j 0#32).toNat = g.outs.getD j 0
  ands_wf : ∀ j, j < g.ands.length →
    (g.ands.getD j (0, 0)).1 / 2 < g.I + 1 + j ∧ (g.ands.getD j (0, 0)).2 / 2 < g.I + 1 + j
  outs_wf : ∀ j, j < g.outs.length → g.outs.getD j 0 / 2 ≤ g.M

/-- Construct an `Aig` directly from C0's `aig` (`u64`) and `olit` (`u32`) arrays (`M`, `I`). -/
@[expose] def aigOfArrays (M I : Nat) (aig : List (BitVec 64)) (olit : List (BitVec 32)) : Aig :=
  ⟨M, I, olit.map BitVec.toNat,
    (aig.drop (I + 1)).map (fun e => ((aigLo32 e).toNat, (aigHi32 e).toNat))⟩

/-- C0 polynomial signal assignment induced by AIG input valuation `ρ` and `bind` array. -/
@[expose] def cSig (g : Aig) (ρ : Nat → Bool) (bindArr : List (BitVec 32)) (x : Nat) : Bool :=
  g.litVal ρ (bindArr.getD (x / 2) 0#32).toNat ^^ (x % 2 == 1)

/-- Specification checked by ARiSCA v1.5 for circuit `g`:
- `spec = 0` / `1`: unsigned / signed multiplier (`outWord = inWord * inWord mod 2^O`)
- `spec = 2`: `w`-bit miter (`SPEC_MITER`, `O = 2*w`, `1 ≤ w ≤ 128`,
  `W(outA) ≡ W(outB) mod 2^w`). -/
@[expose] def ariscaCircuitProp (spec : BitVec 32) (g : Aig) : Prop :=
  if spec = 2#32 then
    g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧
      ∀ ρ : Nat → Bool,
        BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) =
          BitVec.ofNat (g.outs.length / 2)
            (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2))
  else
    (spec = 0#32 ∨ spec = 1#32) ∧
    ∀ ρ : Nat → Bool,
      BitVec.ofNat g.outs.length (outWord g ρ) =
        BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
          BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2))

/-- Target polynomial value `SP0` evaluated under valuation `cSig g ρ bindArr` (`mod 2^w`). -/
@[expose] def sp0TargetEval (spec : BitVec 32) (w : Nat) (g : Aig) (ρ : Nat → Bool) : BitVec w :=
  if spec = 2#32 then
    BitVec.ofNat w (outSlice g ρ 0 w) - BitVec.ofNat w (outSlice g ρ w w)
  else
    BitVec.ofNat w (outWord g ρ) -
      BitVec.ofInt w (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
        BitVec.ofInt w (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2))

/-- Soundness invariant on C0's `bind`, `in_net`, and `out_ref` tables. -/
structure BindRep (s : ArCtxState) (g : Aig)
    (bindArr inNetArr outRefArr : List (BitVec 32)) : Prop where
  nets_le : s.n_nets.toNat ≤ 0x3FFFFFFF
  bind_len : s.n_nets.toNat ≤ bindArr.length
  bind_bound : ∀ v < s.n_nets.toNat, bindArr.getD v 0#32 ≠ cNone32 →
    (bindArr.getD v 0#32).toNat ≤ 2 * g.M + 1
  spec_bd : s.spec = 0#32 ∨ s.spec = 1#32 ∨ s.spec = 2#32
  in_len : s.n_in.toNat ≤ inNetArr.length
  in_eq : s.n_in.toNat = g.I
  i_even : s.spec ≠ 2#32 → g.I % 2 = 0 ∧ 2 ≤ g.I
  in_ok : ∀ i < s.n_in.toNat,
    (s.spec = 2#32 ∧ inNetArr.getD i 0#32 = cNone32) ∨
    ((inNetArr.getD i 0#32).toNat < s.n_nets.toNat ∧
     (bindArr.getD (inNetArr.getD i 0#32).toNat 0#32).toNat = 2 * (i + 1))
  out_len : s.n_out.toNat ≤ outRefArr.length
  out_eq : s.n_out.toNat = g.outs.length
  out_even : s.spec = 2#32 → g.outs.length % 2 = 0
  out_bounds : 1 ≤ s.modW ∧ s.modW ≤ 128
  out_ok : ∀ j < s.n_out.toNat,
    (s.spec = 2#32 ∧ outRefArr.getD j 0#32 = cNone32 ∧ g.outs.getD j 0 ≤ 1) ∨
    (((outRefArr.getD j 0#32) >>> 1).toNat < s.n_nets.toNat ∧
     let b := bindArr.getD ((outRefArr.getD j 0#32) >>> 1).toNat 0#32
     b ≠ cNone32 ∧ (b ^^^ ((outRefArr.getD j 0#32) &&& 1#32)).toNat = g.outs.getD j 0)

/-! ## 4. Monomials, Polynomials, Vanishing Pairs & Rules -/

/-- List of C0 symbols stored in `pool` at monomial offset `off` (`pool[off]` = length). -/
@[expose] def symListAt (pool : List (BitVec 32)) (off : Nat) : List Nat :=
  let len := (pool.getD off 0#32).toNat
  (List.range len).map (fun i => (pool.getD (off + 1 + i) 0#32).toNat)

/-- Boolean product of a list of C0 signal variables under valuation `σ`. -/
@[expose] def monoValL (σ : Nat → Bool) : List Nat → Bool
  | [] => true
  | s :: rest => σ s && monoValL σ rest

/-- BitVec `nOut` evaluation of term `i` in SoA polynomial `(pool, mOff, cl, ch)`. -/
@[expose] def termEval (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (i : Nat) : BitVec nOut :=
  if monoValL σ (symListAt pool (mOff.getD i 0#32).toNat) then
    Header.coeff128 nOut (cl.getD i 0#64) (ch.getD i 0#64)
  else 0#nOut

/-- Sum of `termEval` over indices `lo .. lo + n - 1` modulo `2 ^ nOut`. -/
@[expose] def polyEvalRange (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (lo n : Nat) : BitVec nOut :=
  (List.range n).foldl (fun acc k => acc + termEval nOut σ pool mOff cl ch (lo + k)) 0#nOut

/-- Sum of `termEval` over indices `0 .. n - 1`. -/
@[expose] def polyEval (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (n : Nat) : BitVec nOut :=
  polyEvalRange nOut σ pool mOff cl ch 0 n

/-- Sum of `termEval` over indirect index table `ix[lo .. lo + n - 1]`. -/
@[expose] def polyEvalIdxOf (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (ix : List (BitVec 32)) (lo n : Nat) : BitVec nOut :=
  (List.range n).foldl
    (fun acc k => acc + termEval nOut σ pool mOff cl ch (ix.getD (lo + k) 0#32).toNat) 0#nOut

/-- Well-formedness of a monomial slice `pool[off .. off + pool[off]]`. -/
@[expose] def MonoSliceOk (pool : List (BitVec 32)) (off bound : Nat) : Prop :=
  off < bound ∧ off + 1 + (pool.getD off 0#32).toNat ≤ bound

/-- Soundness invariant on C0 HA vanishing pairs (`partner`). -/
@[expose] def PartnerRep (σ : Nat → Bool) (nNets : Nat) (partnerArr : List (BitVec 32)) : Prop :=
  nNets ≤ partnerArr.length ∧
  ∀ v < nNets, partnerArr.getD v 0#32 ≠ cNone32 →
    let p := (partnerArr.getD v 0#32).toNat
    p < nNets ∧ ¬ (σ (2 * v) = true ∧ σ (2 * p) = true)

/-- Soundness invariant on C0 stored gate/cone rules (`rs_m`, `rs_l`, `rs_h`, `rs_pool`). -/
@[expose] def RulesRep (nOut : Nat) (σ : Nat → Bool) (s : ArCtxState)
    (ruleOff ruleN rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
    (rsPool : List (BitVec 32)) : Prop :=
  s.n_nets.toNat ≤ ruleOff.length ∧ s.n_nets.toNat ≤ ruleN.length ∧
  s.rs_n.toNat ≤ s.rs_cap.toNat ∧ s.rs_ptop.toNat ≤ s.rs_pcap.toNat ∧
  s.rs_cap.toNat ≤ rsM.length ∧ s.rs_cap.toNat ≤ rsL.length ∧ s.rs_cap.toNat ≤ rsH.length ∧
  s.rs_pcap.toNat ≤ rsPool.length ∧
  (∀ i < s.rs_n.toNat, MonoSliceOk rsPool (rsM.getD i 0#32).toNat s.rs_ptop.toNat) ∧
  (∀ v < s.n_nets.toNat, ruleN.getD v 0#32 ≠ cNone32 →
    let off := (ruleOff.getD v 0#32).toNat
    let cnt := (ruleN.getD v 0#32).toNat
    off + cnt ≤ s.rs_n.toNat ∧
    bv nOut (σ (2 * v)) = polyEvalRange nOut σ rsPool rsM rsL rsH off cnt)

/-- Soundness invariant on C0 expanded replacement polynomial `cur_r*` for target symbol `sym`. -/
@[expose] def CurRRep (nOut : Nat) (σ : Nat → Bool) (curNr : Nat) (sym : Nat)
    (curRm : List (BitVec 32)) (curRl curRh : List (BitVec 64))
    (curRp : List (BitVec 32)) : Prop :=
  curNr ≤ curRm.length ∧ curNr ≤ curRl.length ∧ curNr ≤ curRh.length ∧
  (∀ i < curNr, MonoSliceOk curRp (curRm.getD i 0#32).toNat curRp.length) ∧
  bv nOut (σ sym) = polyEval nOut σ curRp curRm curRl curRh curNr

/-- 64-bit Bloom signature bit matching `ar_sigbit(sym)` in `Src/Poly.lean`. -/
@[expose] def sigBit (sym : BitVec 32) : BitVec 64 :=
  1#64 <<< (((sym * 0x9E3779B1#32) >>> 26).toNat)

/-- Strict ascending variable ordering on the monomial slice `pool[off .. off + pool[off]]`. -/
@[expose] def MonoSorted (pool : List (BitVec 32)) (off : Nat) : Prop :=
  (symListAt pool off).Pairwise (· < ·)

/-- Bloom signature soundness invariant for `n` polynomial terms `(pool, tm, ts)`. -/
@[expose] def SigOk (pool tm : List (BitVec 32)) (ts : List (BitVec 64)) (n : Nat) : Prop :=
  ∀ i < n, ∀ x ∈ symListAt pool (tm.getD i 0#32).toNat,
    (ts.getD i 0#64 &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64

/-- All `rs_n` stored monomials in `rs_pool[rs_m[i]]` are strictly sorted. -/
@[expose] def RulesSorted (rsPool rsM : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ i < n, MonoSorted rsPool (rsM.getD i 0#32).toNat

/-! ## 5. Shared Polynomial Size & Symbol Bounds (`Spec.Poly`) -/

namespace Poly

/-- Sum of stored monomial slice word lengths `(pool[tm[i]] + 1)` for `i < n`. -/
@[expose] def monoTotalWords (pool tm : List (BitVec 32)) (n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc i => acc + ((pool.getD (tm.getD i 0#32).toNat 0#32).toNat + 1)) 0

/-- Every symbol appearing in monomial slices `0 .. n - 1` has wire index `x / 2 < bd`. -/
@[expose] def SymsBound (pool mOff : List (BitVec 32)) (n bd : Nat) : Prop :=
  ∀ i < n, ∀ x ∈ symListAt pool (mOff.getD i 0#32).toNat, x / 2 < bd

end Poly

/-! ## 6. Aligned Workspace Slab Groups -/

/-- `array ty ptr xs` followed by `align8`-rounding to `align8 (ty.bytes * xs.length)`. -/
@[expose] def arrayPad (ty : Ty) (ptr : BitVec 64) (xs : List (Val ty)) : Mem 64 → Prop :=
  array (t := ty) ptr xs ⋆
    region (ptr + BitVec.ofNat 64 (ty.bytes * xs.length))
      (align8 (ty.bytes * xs.length) - ty.bytes * xs.length)

/-- Allocated AIG arrays (`aig`, `olit`). -/
@[expose] def aigArraysMem (s : ArCtxState) (aig : List (BitVec 64)) (olit : List (BitVec 32)) :
    Mem 64 → Prop :=
  array64 s.aig aig ⋆
  arrayPad i32 s.olit olit

/-- ART network & binding tables (`bind`, `rule_off`, `rule_n`, `partner`, `flipped`, `in_net`,
`out_ref`). -/
@[expose] def netTablesMem (s : ArCtxState) (bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr : List (BitVec 32)) : Mem 64 → Prop :=
  arrayPad i32 s.bind bindArr ⋆
  arrayPad i32 s.rule_off ruleOff ⋆
  arrayPad i32 s.rule_n ruleN ⋆
  arrayPad i32 s.partner partnerArr ⋆
  arrayPad i8 s.flipped flippedArr ⋆
  arrayPad i32 s.in_net inNetArr ⋆
  arrayPad i32 s.out_ref outRefArr

/-- Gate-validation scratch arrays (`stk_n`, `stk_p`, `memo_n`, `memo_v`, `dense`, `gsy`, `gcl`,
`gch`). -/
@[expose] def gateScratchMem (s : ArCtxState) (stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32))
    (gcl gch : List (BitVec 64)) : Mem 64 → Prop :=
  arrayPad i32 s.stk_n stkN ⋆
  arrayPad i32 s.stk_p stkP ⋆
  arrayPad i32 s.memo_n memoN ⋆
  array64 s.memo_v memoV ⋆
  array64 s.dense dense ⋆
  arrayPad i32 s.gsy gsy ⋆
  array64 s.gcl gcl ⋆
  array64 s.gch gch

/-- Dynamic rule-store arrays (`rs_m`, `rs_l`, `rs_h`, `rs_pool`). -/
@[expose] def rsMem (s : ArCtxState) (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
    (rsPool : List (BitVec 32)) : Mem 64 → Prop :=
  arrayPad i32 s.rs_m rsM ⋆
  array64 s.rs_l rsL ⋆
  array64 s.rs_h rsH ⋆
  arrayPad i32 s.rs_pool rsPool

/-- Dynamic target-polynomial ping-pong arrays (`tm[0..1]`, `ts/tl/th[0..1]`, `pool[0..1]`). -/
@[expose] def tMem (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
    (pool0 pool1 : List (BitVec 32)) : Mem 64 → Prop :=
  arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆
  array64 (s.ts.getD 0 0#64) ts0 ⋆
  array64 (s.tl.getD 0 0#64) tl0 ⋆
  array64 (s.th.getD 0 0#64) th0 ⋆
  arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆
  array64 (s.ts.getD 1 0#64) ts1 ⋆
  array64 (s.tl.getD 1 0#64) tl1 ⋆
  array64 (s.th.getD 1 0#64) th1 ⋆
  arrayPad i32 (s.pool.getD 0 0#64) pool0 ⋆
  arrayPad i32 (s.pool.getD 1 0#64) pool1

/-- Dynamic merge/substitution scratch arrays (`qm..vq_skip`). -/
@[expose] def qMem (s : ArCtxState) (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
    (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8)) : Mem 64 → Prop :=
  arrayPad i32 s.qm qm ⋆
  array64 s.qs qs ⋆
  array64 s.ql ql ⋆
  array64 s.qh qh ⋆
  arrayPad i32 s.ix ix ⋆
  arrayPad i32 s.ix2 ix2 ⋆
  arrayPad i32 s.bx bx ⋆
  arrayPad i32 s.vq_off vqOff ⋆
  arrayPad i32 s.vq vq ⋆
  arrayPad i8 s.vq_skip vqSkip

/-- Dynamic `FLIP`-expansion scratch arrays (`rm`, `rl`, `rh`, `rm2`, `rl2`, `rh2`, `rpool`). -/
@[expose] def rMem (s : ArCtxState) (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
    (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64))
    (rpool : List (BitVec 32)) : Mem 64 → Prop :=
  arrayPad i32 s.rm rm ⋆
  array64 s.rl rl ⋆
  array64 s.rh rh ⋆
  arrayPad i32 s.rm2 rm2 ⋆
  array64 s.rl2 rl2 ⋆
  array64 s.rh2 rh2 ⋆
  arrayPad i32 s.rpool rpool

end LeanQbe.T.Examples.Arisca.Spec

end
