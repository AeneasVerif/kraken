/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Model.ConeTseitin
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin

/-!
# CEC v2 Shared Specification State, Memory Footprint & Invariants (`Cec/Spec/Core.lean`)

Pure separation-logic state (`CecCtxState`, `cecCtxMem`), AIG / strash hash-table /
substitution / cone invariants, and Tier-1 Kitten / Tier-2 Kissat sub-workspace predicates
shared across `Cec.Spec.{Header,AigStrash,ConeSat,Driver}`.

Strictly pure (`0` `Proofs` imports, `0` `Src` imports, `0` `HdrRecord` imports, `0` theorems,
`0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. Pure Protocol Constants -/

@[expose] public def cec2Magic32 : BitVec 32 := 0x32434543#32
@[expose] public def cec2Version32 : BitVec 32 := 2#32
@[expose] public def ceh2Magic32 : BitVec 32 := 0x32484543#32
@[expose] public def cecNone32 : BitVec 32 := 0xFFFFFFFF#32
@[expose] public def cecMaxNodesNat : Nat := 0x04000000
@[expose] public def cecMaxOutNat : Nat := 1048576
@[expose] public def cecDimacsBoundNat : Nat := 268435456
@[expose] public def cecKittenMinAvailNat : Nat := 524288
@[expose] public def cecK6MaxVNat : Nat := 8192
@[expose] public def cecK6TickLim64 : BitVec 64 := 16384#64
@[expose] public def cecK6TickMax64 : BitVec 64 := 1048576#64
@[expose] public def cecKittenQueryFuel64 : BitVec 64 := 1000000#64
@[expose] public def cecSimMaxCutNat : Nat := 12
@[expose] public def cecCtxBytesNat : Nat := 240
@[expose] public def cecAccept64 : BitVec 64 := 20#64
@[expose] public def cecSat64 : BitVec 64 := 10#64
@[expose] public def cecReject64 : BitVec 64 := 0#64

/-! ## 2. Pure `CecCtx` State & Separation-Logic Footprint (`cecCtxMem`) -/

/-- Pure record mirroring the `240`-byte `CecCtx` struct (`23` `u64` + `14` `u32` fields). -/
public structure CecCtxState where
  work_base : BitVec 64
  work_end : BitVec 64
  prob_ptr : BitVec 64
  pos_ptr : BitVec 64
  prob_end : BitVec 64
  hints_ptr : BitVec 64
  hints_pos : BitVec 64
  hints_end : BitVec 64
  orig_aig : BitVec 64
  new_aig : BitVec 64
  subst : BitVec 64
  ht : BitVec 64
  out_pairs : BitVec 64
  node_to_local : BitVec 64
  local_to_node : BitVec 64
  cone_buf : BitVec 64
  lits_buf : BitVec 64
  dimacs_buf : BitVec 64
  sub_work : BitVec 64
  kissat_hdr : BitVec 64
  vm_ctx : BitVec 64
  wasm_fuel : BitVec 64
  sat_fuel : BitVec 64
  n_pi : BitVec 32
  n_gates : BitVec 32
  orig_len : BitVec 32
  n_out : BitVec 32
  n_ops : BitVec 32
  cur : BitVec 32
  new_len : BitVec 32
  new_cap : BitVec 32
  ht_cap : BitVec 32
  dimacs_cap : BitVec 32
  kitten_ok : BitVec 32
  kitten_max_v : BitVec 32
  out_ok : BitVec 32
  cex_found : BitVec 32
  deriving DecidableEq, Repr

/-- Extract the `23`-word `u64` prefix of `CecCtxState` (`[0, 184)` bytes). -/
@[expose] public def CecCtxState.u64s (s : CecCtxState) : List (BitVec 64) :=
  [ s.work_base, s.work_end, s.prob_ptr, s.pos_ptr, s.prob_end
  , s.hints_ptr, s.hints_pos, s.hints_end, s.orig_aig, s.new_aig
  , s.subst, s.ht, s.out_pairs, s.node_to_local, s.local_to_node
  , s.cone_buf, s.lits_buf, s.dimacs_buf, s.sub_work, s.kissat_hdr
  , s.vm_ctx, s.wasm_fuel, s.sat_fuel ]

/-- Extract the `14`-word `u32` suffix of `CecCtxState` (`[184, 240)` bytes). -/
@[expose] public def CecCtxState.u32s (s : CecCtxState) : List (BitVec 32) :=
  [ s.n_pi, s.n_gates, s.orig_len, s.n_out, s.n_ops
  , s.cur, s.new_len, s.new_cap, s.ht_cap, s.dimacs_cap
  , s.kitten_ok, s.kitten_max_v, s.out_ok, s.cex_found ]

/-- Pure separation-logic footprint of the `240`-byte `CecCtx` struct at `cxPtr`. -/
@[expose] public def cecCtxMem (cxPtr : BitVec 64) (s : CecCtxState) : Mem 64 → Prop :=
  array64 cxPtr s.u64s ⋆ array (t := i32) (cxPtr + 184#64) s.u32s

/-! ## 3. Gate-Word Encoding & AIG / Hash-Table / Substitution Invariants -/

/-- Pack two `UInt32` literals `(lhs, rhs)` into one `64`-bit AIG gate word. -/
@[expose] public def encodeGate64 (l r : UInt32) : BitVec 64 :=
  (l.toBitVec.zeroExtend 64) ||| ((r.toBitVec.zeroExtend 64) <<< 32)

/-- Unpack a `64`-bit AIG gate word into `(lhs, rhs)` `UInt32` literals. -/
@[expose] public def decodeGate64 (w : BitVec 64) : UInt32 × UInt32 :=
  (UInt32.ofBitVec (w.truncate 32), UInt32.ofBitVec ((w >>> 32).truncate 32))

/-- Byte-slice predicate matching `bytes : List UInt8` at address `ptr`. -/
@[expose] public def bytesMem (ptr : BitVec 64) (bs : List UInt8) : Mem 64 → Prop :=
  array (t := i8) ptr (bs.map UInt8.toBitVec)

/-- Read a `32`-bit little-endian integer from byte list `bs` at byte offset `off`. -/
@[expose] public def rd32At (bs : List UInt8) (off : Nat) : UInt32 :=
  let b0 := (bs.getD off 0).toUInt32
  let b1 := (bs.getD (off + 1) 0).toUInt32
  let b2 := (bs.getD (off + 2) 0).toUInt32
  let b3 := (bs.getD (off + 3) 0).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- 64-bit multiply-xorshift hash matching `Bitblast.Src.Aig.bv_hash_pair`. -/
@[expose] public def cecHashPairSpecVal (lhs rhs : BitVec 32) : BitVec 32 :=
  let x0 : BitVec 64 := (lhs.zeroExtend 64) * 2654435761#64 ^^^
                        (rhs.zeroExtend 64) * 2246822519#64
  let x1 : BitVec 64 := (x0 ^^^ (x0 >>> 16)) * 0x45d9f3b#64
  (x1 ^^^ (x1 >>> 16)).truncate 32

/-- `orig_aig` word array agrees with `g : Aig` on indices `g.A + 1 .. origLen - 1`. -/
@[expose] public def OrigAigInv (s : CecCtxState) (origW : List (BitVec 64)) (g : Aig) : Prop :=
  g.Wf ∧
  s.n_pi.toNat = g.A ∧
  s.orig_len.toNat = g.A + 1 + g.nodes.size ∧
  s.orig_len.toNat < cecMaxNodesNat ∧
  origW.length = s.orig_len.toNat ∧
  ∀ i, g.A + 1 ≤ i → i < s.orig_len.toNat →
    ∃ gate, g.nodes[i - (g.A + 1)]? = some gate ∧
      origW[i]? = some (encodeGate64 gate.1 gate.2) ∧
      gate.1.toNat / 2 < i ∧ gate.2.toNat / 2 < i

/-- `new_aig` word array agrees with working `Aig` `ng` on indices `ng.A + 1 .. newLen - 1`. -/
@[expose] public def NewAigInv (s : CecCtxState) (newW : List (BitVec 64)) (ng : Aig) : Prop :=
  ng.Wf ∧
  s.n_pi.toNat = ng.A ∧
  s.new_len.toNat = ng.A + 1 + ng.nodes.size ∧
  s.new_len.toNat ≤ s.new_cap.toNat ∧
  s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
  newW.length = s.new_cap.toNat ∧
  ∀ i, ng.A + 1 ≤ i → i < s.new_len.toNat →
    ∃ gate, ng.nodes[i - (ng.A + 1)]? = some gate ∧
      newW[i]? = some (encodeGate64 gate.1 gate.2) ∧
      2 ≤ gate.1.toNat ∧ 2 ≤ gate.2.toNat ∧
      gate.1.toNat ≤ gate.2.toNat ∧
      gate.1.toNat / 2 < i ∧ gate.2.toNat / 2 < i

/-- Unconditional monotone AIG extension preserving PI count, size, and existing literals. -/
@[expose] public def NgExtends (ng ng' : Aig) : Prop :=
  ng'.A = ng.A ∧
  ng.nodes.size ≤ ng'.nodes.size ∧
  ∀ l : UInt32, l.toNat / 2 < ng.A + 1 + ng.nodes.size →
    ∀ ρ : Nat → Bool, ng'.evalLit ρ l = ng.evalLit ρ l

/-- Power-of-2 strash hash-table invariant (`I2`: `2 * new_cap ≤ ht_cap`, gapless probes). -/
@[expose] public def HtInv (s : CecCtxState) (newW : List (BitVec 64))
    (ht : List (BitVec 32)) : Prop :=
  let cap := s.ht_cap.toNat
  ht.length = cap ∧
  16 ≤ cap ∧ cap ≤ 0x10000000 ∧
  (∃ k : Nat, cap = 2 ^ k) ∧
  2 * s.new_cap.toNat ≤ cap ∧
  (∀ slot, slot < cap →
    match ht[slot]? with
    | some idx =>
      idx = cecNone32 ∨ (s.n_pi.toNat < idx.toNat ∧ idx.toNat < s.new_len.toNat)
    | none => False) ∧
  (∀ i j, i < cap → j < cap → i ≠ j →
    ∀ idx, ht[i]? = some idx → idx ≠ cecNone32 → ht[j]? ≠ some idx) ∧
  (∀ nid, s.n_pi.toNat < nid → nid < s.new_len.toNat →
    ∃ slot, slot < cap ∧ ht[slot]? = some (BitVec.ofNat 32 nid)) ∧
  (∀ slot idx, slot < cap → ht[slot]? = some idx → idx ≠ cecNone32 →
    ∃ w, newW[idx.toNat]? = some w ∧
      let (l, r) := decodeGate64 w
      let start := (cecHashPairSpecVal l.toBitVec r.toBitVec).toNat % cap
      ∃ steps, steps < cap ∧ (start + steps) % cap = slot ∧
        ∀ t, t < steps → ∃ entry, ht[(start + t) % cap]? = some entry ∧ entry ≠ cecNone32)

/-- Substitution array invariant mapping `[0, cur)` in `orig` into `[0, new_len)` in `ng`. -/
@[expose] public def SubstInv (s : CecCtxState) (sub : List (BitVec 32)) : Prop :=
  sub.length = s.orig_len.toNat ∧
  s.n_pi.toNat + 1 ≤ s.cur.toNat ∧
  s.cur.toNat ≤ s.orig_len.toNat ∧
  sub[0]? = some 0#32 ∧
  (∀ i, 1 ≤ i → i ≤ s.n_pi.toNat → sub[i]? = some (BitVec.ofNat 32 (2 * i))) ∧
  ∀ i, i < s.cur.toNat → ∃ v, sub[i]? = some v ∧ v.toNat / 2 < s.new_len.toNat

/-- Output miter pairs invariant (`1 ≤ n_out ≤ 1048576`, literals `< 2 * orig_len`). -/
@[expose] public def OutPairsInv (s : CecCtxState) (outW : List (BitVec 64))
    (outs : List (UInt32 × UInt32)) : Prop :=
  1 ≤ s.n_out.toNat ∧ s.n_out.toNat ≤ cecMaxOutNat ∧
  outs.length = s.n_out.toNat ∧ outW.length = s.n_out.toNat ∧
  ∀ j, j < s.n_out.toNat →
    ∃ p, outs[j]? = some p ∧ outW[j]? = some (encodeGate64 p.1 p.2) ∧
      p.1.toNat / 2 < s.orig_len.toNat ∧ p.2.toNat / 2 < s.orig_len.toNat

/-- Between cone queries, `node_to_local` is completely cleared to `CEC_NONE`. -/
@[expose] public def LocalClearInv (newCap : Nat) (n2l : List (BitVec 32)) : Prop :=
  n2l.length = newCap ∧ ∀ i, i < newCap → n2l[i]? = some cecNone32

/-- Valid local cone entries stored in `cone_buf[0 .. nCone - 1]`. -/
@[expose] public def ConeBufValid (nPi newLen nCone : Nat) (cone : List (BitVec 32)) : Prop :=
  nCone ≤ newLen ∧ nCone ≤ cone.length ∧
  (∀ i, i < nCone → ∃ nd, cone[i]? = some nd ∧ nPi < nd.toNat ∧ nd.toNat < newLen) ∧
  ∀ i, i + 1 < nCone → ∃ a b, cone[i]? = some a ∧ cone[i + 1]? = some b ∧ a.toNat < b.toNat

/-! ## 4. Tier-1 Kitten & Tier-2 Kissat Sub-Workspace Predicates (`0` `Proof.*` imports) -/

/-- Exact Pure formula for `Kissat.Src.Kitten.kitten_max_vars(cap)`. -/
@[expose] public def kittenMaxVarsNat (cap : Nat) : Nat :=
  if cap < 24576 then 0
  else if cap ≥ 524288 then cecK6MaxVNat
  else
    let raw := (((cap - 1312) / 45) / 64) * 64
    if raw < 512 then 512 else min raw cecK6MaxVNat

/-- Uninitialized / raw byte ownership of the `[sub_work, work_end)` sub-workspace. -/
@[expose] public def cecSubWorkRaw (subWork : BitVec 64) (subAvail : Nat) : Mem 64 → Prop :=
  fun m => ∃ bs : List UInt8, bs.length = subAvail ∧ bytesMem subWork bs m

/-- Full `FullHdr` geometry, pointer-chain, and cursor invariants sufficient to reconstruct
`FullCfg` and `FullM6HdrMem` from the trailing raw byte region (`0` `Proof.*` imports). -/
@[expose] public def CecKittenHdrOk (h : FullHdr) (hp : BitVec 64)
    (avail maxV : Nat) : Prop :=
  h.d.mv.toNat < Kissat.Ref.dimacsBound ∧
  h.max_vars.toNat = h.d.mv.toNat + h.bva_cap.toNat ∧
  h.max_vars.toNat < 2 * Kissat.Ref.dimacsBound ∧
  h.d.nc.toNat < Kissat.Ref.dimacsBound ∧
  h.arena_cap.toNat < 2 * Kissat.Ref.dimacsBound ∧
  h.wcap.toNat < 2 * Kissat.Ref.dimacsBound ∧
  h.delayed_cap.toNat < Kissat.Ref.dimacsBound ∧
  h.red_cap.toNat < 2 * Kissat.Ref.dimacsBound ∧
  h.extend_cap.toNat < Kissat.Ref.dimacsBound ∧
  h.scratch_cap.toNat < Kissat.Ref.dimacsBound ∧
  24576 ≤ h.scratch_cap.toNat ∧
  maxV = kittenMaxVarsNat h.scratch_cap.toNat ∧
  0 < maxV ∧
  1152 ≤ avail ∧
  hp.toNat + avail < 2 ^ 64 ∧
  fullFixedBytes h.max_vars.toNat + 4 * h.arena_cap.toNat + 4 * h.wcap.toNat +
    12 * h.delayed_cap.toNat + 4 * h.red_cap.toNat +
    4 * h.extend_cap.toNat + 4 * h.scratch_cap.toNat ≤ avail ∧
  initPtrsUpd h hp h.max_vars.toNat = h ∧
  h.watch_stk = h.arena + BitVec.ofNat 64 (4 * h.arena_cap.toNat) ∧
  h.delayed = h.watch_stk + BitVec.ofNat 64 (4 * h.wcap.toNat) ∧
  h.red_refs = h.delayed + BitVec.ofNat 64 (12 * h.delayed_cap.toNat) ∧
  h.extend_stk = h.red_refs + BitVec.ofNat 64 (4 * h.red_cap.toNat) ∧
  h.scratch_buf = h.extend_stk + BitVec.ofNat 64 (4 * h.extend_cap.toNat) ∧
  h.cur_vars.toNat ≤ h.max_vars.toNat ∧
  h.arena_len.toNat ≤ h.arena_cap.toNat ∧
  h.wlen.toNat ≤ h.wcap.toNat ∧
  h.trail_end.toNat ≤ h.cur_vars.toNat ∧
  h.propagated.toNat ≤ h.trail_end.toNat ∧
  h.tmp_len.toNat ≤ h.max_vars.toNat ∧
  h.min_clr_len.toNat ≤ h.max_vars.toNat

/-- Initialized Tier-1 Kitten workspace (`M6HdrExt` + `FullHdr` + raw trailing region)
owning `[subWork, subWork + subAvail)` cleanly without `Proof.*` imports or `gu[33] = 0`. -/
@[expose] public def cecKittenMem (subWork : BitVec 64) (subAvail : Nat)
    (hp : BitVec 64) (maxV : Nat) : Mem 64 → Prop :=
  fun m =>
    (∃ bs : List UInt8, bs.length = subAvail ∧ bytesMem subWork bs m) ∧
    ∃ (h : FullHdr) (ext : List (BitVec 64)),
      cecKittenMinAvailNat ≤ subAvail ∧
      hp = subWork + 2304#64 ∧
      subWork.toNat + subAvail < 2 ^ 64 ∧
      ext.length = 288 ∧
      CecKittenHdrOk h hp (subAvail - 2304) maxV ∧
      (array64 subWork ext ⋆ Eq (h.At hp) ⋆
        region (hp + 1152#64) (subAvail - 3456)) m

/-- Unified sub-workspace ownership indexed by `kitten_ok`. -/
@[expose] public def cecSubWorkMem (subWork : BitVec 64) (subAvail : Nat)
    (kittenOk : Bool) (hp : BitVec 64) (maxV : Nat) : Mem 64 → Prop :=
  if kittenOk then cecKittenMem subWork subAvail hp maxV else cecSubWorkRaw subWork subAvail

/-! ## 5. Combined Checker Buffer Bundle (`CecBufs` & `cecArenaMem`) -/

/-- Dynamic arena buffer contents carved out of `[work_base + 240, work_end)`. -/
public structure CecBufs where
  origW : List (BitVec 64)
  newW : List (BitVec 64)
  sub : List (BitVec 32)
  subPad : List UInt8
  ht : List (BitVec 32)
  outW : List (BitVec 64)
  n2l : List (BitVec 32)
  l2n : List (BitVec 32)
  cone : List (BitVec 32)
  lits : List (BitVec 32)
  dimBs : List UInt8

/-- Full spatial footprint of `CecCtx` plus all carved arena slices and `sub_work`. -/
@[expose] public def cecArenaMem (s : CecCtxState) (b : CecBufs) : Mem 64 → Prop :=
  cecCtxMem s.work_base s ⋆
  array64 s.orig_aig b.origW ⋆
  array64 s.new_aig b.newW ⋆
  array (t := i32) s.subst b.sub ⋆
  bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
  array (t := i32) s.ht b.ht ⋆
  array64 s.out_pairs b.outW ⋆
  array (t := i32) s.node_to_local b.n2l ⋆
  array (t := i32) s.local_to_node b.l2n ⋆
  array (t := i32) s.cone_buf b.cone ⋆
  array (t := i32) s.lits_buf b.lits ⋆
  bytesMem s.dimacs_buf b.dimBs ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat

/-- Well-typed pointer/capacity layout invariant matching `cec_compute_layout`. -/
@[expose] public def CecLayoutInv (s : CecCtxState) (b : CecBufs) : Prop :=
  s.work_base.toNat % 8 = 0 ∧
  s.new_cap.toNat % 2 = 0 ∧
  s.ht_cap.toNat % 2 = 0 ∧
  s.dimacs_cap.toNat % 8 = 0 ∧
  b.subPad.length = 4 * (s.orig_len.toNat % 2) ∧
  s.orig_aig = s.work_base + BitVec.ofNat 64 cecCtxBytesNat ∧
  s.new_aig = s.orig_aig + BitVec.ofNat 64 (8 * s.orig_len.toNat) ∧
  s.subst = s.new_aig + BitVec.ofNat 64 (8 * s.new_cap.toNat) ∧
  s.ht = s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat + b.subPad.length) ∧
  s.out_pairs = s.ht + BitVec.ofNat 64 (4 * s.ht_cap.toNat) ∧
  s.node_to_local = s.out_pairs + BitVec.ofNat 64 (8 * s.n_out.toNat) ∧
  s.local_to_node = s.node_to_local + BitVec.ofNat 64 (4 * s.new_cap.toNat) ∧
  s.cone_buf = s.local_to_node + BitVec.ofNat 64 (4 * s.new_cap.toNat) ∧
  s.lits_buf = s.cone_buf + BitVec.ofNat 64 (4 * s.new_cap.toNat) ∧
  s.dimacs_buf = s.lits_buf + 16#64 ∧
  s.sub_work = s.dimacs_buf + BitVec.ofNat 64 s.dimacs_cap.toNat ∧
  s.sub_work.toNat = s.work_base.toNat + cecCtxBytesNat +
    8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
    b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat +
    12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat ∧
  s.sub_work.toNat < s.work_end.toNat ∧
  64 ≤ s.dimacs_cap.toNat ∧ s.dimacs_cap.toNat ≤ cecDimacsBoundNat ∧
  b.origW.length = s.orig_len.toNat ∧
  b.newW.length = s.new_cap.toNat ∧
  b.sub.length = s.orig_len.toNat ∧
  b.ht.length = s.ht_cap.toNat ∧
  b.outW.length = s.n_out.toNat ∧
  b.n2l.length = s.new_cap.toNat ∧
  b.l2n.length = s.new_cap.toNat ∧
  b.cone.length = s.new_cap.toNat ∧
  b.lits.length = 4 ∧
  b.dimBs.length = s.dimacs_cap.toNat

/-- Full invariant linking C0 memory buffers `b` with abstract `CecModel` `(orig, ng, outs)`. -/
@[expose] public def CecModelInv (s : CecCtxState) (b : CecBufs)
    (orig ng : Aig) (outs : List (UInt32 × UInt32)) : Prop :=
  CecLayoutInv s b ∧
  OrigAigInv s b.origW orig ∧
  NewAigInv s b.newW ng ∧
  HtInv s b.newW b.ht ∧
  SubstInv s b.sub ∧
  OutPairsInv s b.outW outs ∧
  LocalClearInv s.new_cap.toNat b.n2l

namespace Header

/-- Pure stream read from `(pos, endPtr)` backing buffer `bs` starting at `bufBase`. -/
@[expose] public def StreamReadable (bufBase pos endPtr : BitVec 64) (bs : List UInt8) : Prop :=
  bufBase.toNat ≤ pos.toNat ∧
  pos.toNat ≤ endPtr.toNat ∧
  endPtr.toNat = bufBase.toNat + bs.length

end Header

namespace ConeSat

/-- Bijective partial cone map `[0, nv) ↔ {nd | n2l[nd] ≠ CEC_NONE}` inside `[0, newLen)`. -/
@[expose] public def ConePartialMap (newLen newCap nv : Nat)
    (n2l l2n : List (BitVec 32)) : Prop :=
  n2l.length = newCap ∧
  l2n.length = newCap ∧
  nv ≤ newLen ∧
  newLen ≤ newCap ∧
  (∀ k, k < nv → ∃ nd, l2n[k]? = some nd ∧ nd.toNat < newLen ∧
    n2l[nd.toNat]? = some (BitVec.ofNat 32 k)) ∧
  (∀ k1 k2, k1 < nv → k2 < nv → k1 ≠ k2 → l2n[k1]? ≠ l2n[k2]?) ∧
  (∀ nd, nd < newCap → (∀ k, k < nv → l2n[k]? ≠ some (BitVec.ofNat 32 nd)) →
    n2l[nd]? = some cecNone32)

/-- Full `ConeSat` memory slice (`cecArenaMem` excluding `orig_aig` / `out_pairs` when framed). -/
@[expose] public def coneSatMem (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (dimBs : List UInt8) : Mem 64 → Prop :=
  cecCtxMem s.work_base s ⋆
  array64 s.new_aig newW ⋆
  array (t := i32) s.node_to_local n2l ⋆
  array (t := i32) s.local_to_node l2n ⋆
  array (t := i32) s.cone_buf cone ⋆
  array (t := i32) s.lits_buf lits ⋆
  bytesMem s.dimacs_buf dimBs ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat

/-- Minimal `ConeSat` buffer shape invariants (`l2n`, `cone`, `lits`, `dimacs_buf`, `sub_work`). -/
@[expose] public def ConeSatBufsOk (s : CecCtxState)
    (l2n cone lits : List (BitVec 32)) (dimBs : List UInt8) : Prop :=
  l2n.length = s.new_cap.toNat ∧
  cone.length = s.new_cap.toNat ∧
  lits.length = 4 ∧
  64 ≤ s.dimacs_cap.toNat ∧
  s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
  dimBs.length = s.dimacs_cap.toNat ∧
  s.sub_work.toNat ≤ s.work_end.toNat

end ConeSat

namespace Driver

/-- Full runtime state invariant maintained across `cec_init_ctx` and `cec_exec_hint_op`. -/
@[expose] public def CecExecInv (s : CecCtxState) (b : CecBufs)
    (probBs hintsBs : List UInt8) (orig ng : Aig) (outs : List (UInt32 × UInt32)) : Prop :=
  CecModelInv s b orig ng outs ∧
  SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
  parseCecProb probBs = some ⟨orig, outs⟩ ∧
  s.prob_ptr.toNat + probBs.length = s.prob_end.toNat ∧
  (if hintsBs.isEmpty then s.hints_ptr = 0#64 ∧ s.hints_end = 0#64
   else Header.StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs) ∧
  (s.out_ok ≠ 0#32 → MiterEquiv ⟨orig, outs⟩) ∧
  (s.cex_found ≠ 0#32 → MiterNonEquiv ⟨orig, outs⟩) ∧
  s.orig_len.toNat ≤ s.new_cap.toNat

/-- Combined problem + hints + work arena separation-logic footprint. -/
@[expose] public def cecFullMem (s : CecCtxState) (b : CecBufs)
    (probBs hintsBs : List UInt8) : Mem 64 → Prop :=
  cecArenaMem s b ⋆ bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs

end Driver

end LeanQbe.T.Examples.Cec.Spec
