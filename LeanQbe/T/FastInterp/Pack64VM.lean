/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64Dec
public import LeanQbe.T.FastInterp.VM

/-!
# Fuel-Free Packed 8-Byte Bytecode VM (`Pack64VM`)

Pure-Lean fuel-free packed VM (`runPackedSafe` / `runPackedLoop`) executing `PackedProg` (`Pack64`)
in a single tight `UInt8` dispatch loop over pooled flat `Frame` buffers and `Mem` linear memory,
with lazy operand decoding (`pb1..pb5`, `pimm`), zero runtime bounds checks, and `<= 6` register ABI
arguments (`env`, `words`, `pc`, `hi`, `mem`, `ctl`). Cold operations delegate via `@[noinline]`
`stepPackCold`, and calls/returns reuse `VM.execCall` / `VM.execRet`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Immutable packed VM runtime environment (`fns`, 64-bit `consts` pool, `cold` escape table). -/
public structure PackEnv where
  fns : Array FnInfo
  consts : ByteArray
  cold : Array Instr
  deriving Inhabited

@[expose, always_inline] public def packSext8 (x : UInt64) : Int64 :=
  ((x <<< (56 : UInt8).toUInt64).toInt64) >>> (56 : UInt8).toUInt64.toInt64

@[expose, always_inline] public def packSext8Cmp (a b : UInt64) : Bool :=
  packSext8 b ≤ packSext8 a

public theorem cast_hins {P : Prog} {s : VM.State} {i1 i2 : Instr}
    (heq : i1 = i2) (h : VM.InstrSafe P s i1) : VM.InstrSafe P s i2 :=
  heq ▸ h

public theorem pack_call_arg {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    fnIdx.toNat < fns.size := by
  cases hfns; exact h.1

public theorem pack_call_slice {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    Frame.SliceOk s.hi ab (fns[fnIdx.toNat]'(pack_call_arg hfns h)).arity := by
  cases hfns; exact (h.2 h.1).1

public theorem pack_call_ar {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    (fns[fnIdx.toNat]'(pack_call_arg hfns h)).arity.toNat ≤
      (fns[fnIdx.toNat]'(pack_call_arg hfns h)).numSlots.toNat := by
  cases hfns; exact (h.2 h.1).2

@[expose, always_inline] public def pg1 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps1 w o hf hz)) : UInt64 :=
  Frame.get hi (ps1 w o hf hz) hs hhi

@[expose, always_inline] public def pg2 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps2 w o hf hz)) : UInt64 :=
  Frame.get hi (ps2 w o hf hz) hs hhi

@[expose, always_inline] public def pg3 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps3 w o hf hz)) : UInt64 :=
  Frame.get hi (ps3 w o hf hz) hs hhi

@[expose, always_inline] public def pg4 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps4 w o hf hz)) : UInt64 :=
  Frame.get hi (ps4 w o hf hz) hs hhi

@[expose, always_inline] public def pg5 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps5 w o hf hz)) : UInt64 :=
  Frame.get hi (ps5 w o hf hz) hs hhi

/-- Out-of-line cold instruction fallback delegating via `env.cold[idx]` directly to
`VM.stepSafeAux` (`6` runtime C arguments: `env`, `pc`, `hi`, `mem`, `ctl`, `idx`). -/
@[expose, noinline] public def stepPackCold (P : Prog) (env : PackEnv)
    (hfns : env.fns = P.fns) (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hpool : VM.PoolOk ctl.pool)
    (idx : UInt32) (hidx : idx.toNat < env.cold.size)
    (hsafe : VM.InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ (env.cold[idx.toNat]'hidx)) :
    VM.LoopOut :=
  have hidx' : idx.toUSize.toNat < env.cold.size := pack_u32_toUSize_lt hidx
  have hsafe' : VM.InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩
      (env.cold.uget idx.toUSize hidx') := by
    simpa [Array.uget, UInt32.toNat_toUSize] using hsafe
  VM.stepSafeAux P env.fns hfns pc hi mem ctl hmem hhi hpool false
    (fun h => Bool.noConfusion h) (env.cold.uget idx.toUSize hidx') hsafe'

/-- Fast packed single-step dispatch (`@[always_inline]` so `runPackedLoop` compiles into one
flat jump-table loop with zero `LoopOut` allocation and zero out-of-line memory/slot calls). -/
@[expose, always_inline] public def stepPacked (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hs : VM.PoolSafe P ⟨pc, hi, mem, ctl⟩) : VM.LoopOut :=
  have hmem : mem.size < USize.size := hs.hmem
  have hhi : hi.size < USize.size := hs.hhi
  have hpool : VM.PoolOk ctl.pool := hs.hpool
  have hm : checkMeta P pp = true := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpc : pc.toNat < P.code.size := hs.hpc
  let o : USize := pc * 8
  have hf : o.toNat + 8 ≤ w.size := by
    dsimp only [o]; rw [hw, pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega
  have hdec : decodeWord w env.consts env.cold o hf hz = some (P.code.uget pc hpc) := by
    subst hw; subst henv; exact decodeWord_of_checkPacked hchk hpc
  let set1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : VM.LoopOut :=
    .next (pc + 1) (Frame.set hi d v hd hhi) mem ctl
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64)
      (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : VM.LoopOut :=
    let hi1 := Frame.set hi d0 v0 hd0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
    .next (pc + 1) (Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)) mem ctl
  let br (cond : Bool) : VM.LoopOut :=
    .next (if cond then (pimm w o hf hz).toUSize else pc + 1) hi mem ctl
  let ldPool (idx : UInt8) (hcb : idx.toNat * 8 + 8 ≤ env.consts.size) : UInt64 :=
    env.consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le hcb)
  match hOp : pb0 w hf with
  | 0 => .next (pimm w o hf hz).toUSize hi mem ctl
  | 1 =>
    have h := cast_hins (dec_op1 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) h.1
  | 2 =>
    have h := cast_hins (dec_op2 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) h.1
  | 3 =>
    have h := cast_hins (dec_op3 hOp hdec) hs.hins
    br (pg1 w o hf hz hi hhi h.1 < pg2 w o hf hz hi hhi h.2)
  | 4 =>
    have h := cast_hins (dec_op4 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) h.1
  | 5 =>
    have h := cast_hins (dec_op5 hOp hdec) hs.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
      (pimm w o hf hz).toUInt64
    set1 (ps1 w o hf hz) (ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) h.1
  | 6 =>
    have h := cast_hins (dec_op6 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pimm w o hf hz).toUInt64 h
  | 7 =>
    have h := cast_hins (dec_op7 hOp hdec) hs.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    set1 (ps1 w o hf hz) (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 8 =>
    have h := cast_hins (dec_op8 hOp hdec) hs.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    set1 (ps1 w o hf hz) (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 9 =>
    have h := cast_hins (dec_op9 hOp hdec) hs.hins
    br (pg1 w o hf hz hi hhi h != 0)
  | 10 =>
    have h := cast_hins (dec_op10 hOp hdec) hs.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | 11 =>
    have h := cast_hins (dec_op11 hOp hdec) hs.hins
    br (pg1 w o hf hz hi hhi h == (pb2 w o hf hz).toUInt64)
  | 12 =>
    have h := cast_hins (dec_op12 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 >>> (pb3 w o hf hz).toUInt64) h.1
  | 13 =>
    have h := cast_hins (dec_op13 hOp hdec) hs.hins
    br (pg1 w o hf hz hi hhi h != (pb2 w o hf hz).toUInt64)
  | 14 =>
    have h := cast_hins (dec_op14 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) ((pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) &&& 0xffffffff) h.1
  | 15 =>
    have h := cast_hins (dec_op15 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2) h.1
  | 16 =>
    have h := cast_hins (dec_op16 hOp hdec) hs.hins
    br (pg2 w o hf hz hi hhi h.2 ≤ pg1 w o hf hz hi hhi h.1)
  | 17 =>
    have h := cast_hins (dec_op17 hOp hdec) hs.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
      (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) ctl
  | 18 =>
    have h := cast_hins (dec_op18 hOp hdec) hs.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    set1 (ps1 w o hf hz) (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 19 =>
    have h := cast_hins (dec_op19 hOp hdec) hs.hins
    br ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) != 0)
  | 20 =>
    have h := cast_hins (dec_op20 hOp hdec) hs.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | 21 =>
    have h := cast_hins (dec_op21 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) h.1
  | 22 =>
    have h := cast_hins (dec_op22 hOp hdec) hs.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) ctl
  | 23 =>
    have h := cast_hins (dec_op23 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& (pimm w o hf hz).toUInt64) h.1
  | 24 =>
    have h := cast_hins (dec_op24 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (if (pimm w o hf hz).toUInt64 ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0) h.1
  | 25 =>
    have h := cast_hins (dec_op25 hOp hdec) hs.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
      (pimm w o hf hz).toUInt64
    set1 (ps1 w o hf hz) (ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) h.1
  | 26 =>
    have h := cast_hins (dec_op26 hOp hdec) hs.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    set1 (ps1 w o hf hz) (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) h.1
  | 27 =>
    have h := cast_hins (dec_op27 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xffffffff) h.1
  | 28 =>
    have h := cast_hins (dec_op28 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (if pg2 w o hf hz hi hhi h.2 < (pimm w o hf hz).toUInt64 then 1 else 0) h.1
  | 29 =>
    have h := cast_hins (dec_op29 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
  | 30 =>
    have h := cast_hins (dec_op30 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 ||| pg3 w o hf hz hi hhi h.2.2) h.1
  | 31 =>
    have h := cast_hins (dec_op31 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) ((pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) &&& 0xffffffff)
      h.1
  | 32 =>
    have h := cast_hins (dec_op32 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) h.1
  | 33 =>
    have h := cast_hins (dec_op33 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ^^^ (pimm w o hf hz).toUInt64) h.1
  | 34 =>
    have h := cast_hins (dec_op34 hOp hdec) hs.hins
    let v := (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) &&& 0xffffffff
    set1 (ps1 w o hf hz) v h.1
  | 35 =>
    have h := cast_hins (dec_op35 hOp hdec) hs.hins
    br (pg1 w o hf hz hi hhi h.1 == pg2 w o hf hz hi hhi h.2)
  | 36 =>
    have h := cast_hins (dec_op36 hOp hdec) hs.hins
    let i := ps1 w o hf hz
    let lim := ps2 w o hf hz
    let vi := Frame.get hi i h.1 hhi + 1
    let hi' := Frame.set hi i vi h.1 hhi
    have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    .next (if vi < vlim then (pimm w o hf hz).toUSize else pc + 1) hi' mem ctl
  | 37 =>
    have h := cast_hins (dec_op37 hOp hdec) hs.hins
    br ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) == 0)
  | 38 =>
    have h := cast_hins (dec_op38 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ||| (pimm w o hf hz).toUInt64) h.1
  | 39 =>
    have h := cast_hins (dec_op39 hOp hdec) hs.hins
    let v := (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) &&& 0xffffffff
    set1 (ps1 w o hf hz) v h.1
  | 40 =>
    have h := cast_hins (dec_op40 hOp hdec) hs.hins
    VM.execRet hi mem ctl (ps1 w o hf hz) hhi hpool h.1 h.2
  | 41 =>
    have h := cast_hins (dec_op41 hOp hdec) hs.hins
    VM.execCall env.fns pc hi mem ctl (pimm w o hf hz) (ps1 w o hf hz) (ps2 w o hf hz)
      hhi hpool (pack_call_arg hfns h) (pack_call_slice hfns h) (pack_call_ar hfns h)
  | 42 =>
    have hcb := dec_op42_bound hOp hdec
    have h := cast_hins (dec_op42 hOp hdec) hs.hins
    br ((pg1 w o hf hz hi hhi h &&& ldPool (pb2 w o hf hz) hcb) != 0)
  | 43 =>
    have hcb := dec_op43_bound hOp hdec
    have h := cast_hins (dec_op43 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ||| ldPool (pb3 w o hf hz) hcb) h.1
  | 44 =>
    have h := cast_hins (dec_op44 hOp hdec) hs.hins
    br (pg1 w o hf hz hi hhi h.1 != pg2 w o hf hz hi hhi h.2)
  | 45 =>
    have h := cast_hins (dec_op45 hOp hdec) hs.hins
    let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
      (h.2.2 hhi h.1 h.2.1)
    br ((v &&& 0x80) == 0)
  | 46 =>
    have h := cast_hins (dec_op46 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 ^^^ pg3 w o hf hz hi hhi h.2.2) h.1
  | 47 =>
    have hcb := dec_op47_bound hOp hdec
    have h := cast_hins (dec_op47 hOp hdec) hs.hins
    br ((pg1 w o hf hz hi hhi h &&& ldPool (pb2 w o hf hz) hcb) == 0)
  | 48 =>
    have hcb := dec_op48_bound hOp hdec
    have h := cast_hins (dec_op48 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& ldPool (pb3 w o hf hz) hcb) h.1
  | 49 =>
    have h := cast_hins (dec_op49 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 * pg3 w o hf hz hi hhi h.2.2) h.1
  | 50 =>
    have h := cast_hins (dec_op50 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 >>> (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
  | 51 =>
    have h := cast_hins (dec_op51 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 &&& pg3 w o hf hz hi hhi h.2.2) h.1
  | 52 =>
    have hcb := dec_op52_bound hOp hdec
    have h := cast_hins (dec_op52 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      (if ldPool (pb3 w o hf hz) hcb ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0) h.1
  | 53 =>
    have h := cast_hins (dec_op53 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 <<< (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
  | 54 =>
    have h := cast_hins (dec_op54 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xff) h.1
  | 55 =>
    have h := cast_hins (dec_op55 hOp hdec) hs.hins
    br ((pg1 w o hf hz hi hhi h &&& 0x80) != 0)
  | 56 =>
    have hcb := dec_op56_bound hOp hdec
    have h := cast_hins (dec_op56 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2 < ldPool (pb3 w o hf hz) hcb then 1 else 0) h.1
  | 57 =>
    have h := cast_hins (dec_op57 hOp hdec) hs.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | 58 =>
    have h := cast_hins (dec_op58 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) h.1
  | 59 =>
    have h := cast_hins (dec_op59 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (~~~pg2 w o hf hz hi hhi h.2) h.1
  | 60 =>
    have hcb := dec_op60_bound hOp hdec
    have h := cast_hins (dec_op60 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (ldPool (pb2 w o hf hz) hcb) h
  | 61 =>
    have hcb := dec_op61_bound hOp hdec
    have h := cast_hins (dec_op61 hOp hdec) hs.hins
    br (pg1 w o hf hz hi hhi h != ldPool (pb2 w o hf hz) hcb)
  | 62 =>
    have hcb := dec_op62_bound hOp hdec
    have h := cast_hins (dec_op62 hOp hdec) hs.hins
    br (pg1 w o hf hz hi hhi h == ldPool (pb2 w o hf hz) hcb)
  | 63 =>
    have h := cast_hins (dec_op63 hOp hdec) hs.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2.1
    let cin : UInt64 := (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    set2 (ps1 w o hf hz) (ps2 w o hf hz) (va - vb - cin) r1 h.1 h.2.1
  | 64 =>
    have h := cast_hins (dec_op64 hOp hdec) hs.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let s1 := va + pg4 w o hf hz hi hhi h.2.2.2.1
    let s2 := s1 + (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
    let r1 : UInt64 := (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
    set2 (ps1 w o hf hz) (ps2 w o hf hz) s2 r1 h.1 h.2.1
  | 65 =>
    have h := cast_hins (dec_op65 hOp hdec) hs.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2
    set2 (ps1 w o hf hz) (ps2 w o hf hz) (va * vb) (VM.vmMulHi64 va vb) h.1 h.2.1
  | 66 =>
    have h := cast_hins (dec_op66 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2 != (pimm w o hf hz).toUInt64 then 1 else 0) h.1
  | 67 =>
    have h := cast_hins (dec_op67 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2 == (pimm w o hf hz).toUInt64 then 1 else 0) h.1
  | 68 =>
    have h := cast_hins (dec_op68 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (if pg2 w o hf hz hi hhi h.2 ≤ (pimm w o hf hz).toUInt64 then 1 else 0) h.1
  | 69 =>
    have h := cast_hins (dec_op69 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (if (pimm w o hf hz).toUInt64 < pg2 w o hf hz hi hhi h.2 then 1 else 0) h.1
  | 70 =>
    have h := cast_hins (dec_op70 hOp hdec) hs.hins
    let v := if packSext8Cmp (pg2 w o hf hz hi hhi h.2) (pimm w o hf hz).toUInt64 then 1 else 0
    set1 (ps1 w o hf hz) v h.1
  | 71 =>
    have h := cast_hins (dec_op71 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      (if (pg2 w o hf hz hi hhi h.2).toInt64 < (pimm w o hf hz).toUInt64.toInt64 then 1 else 0) h.1
  | 72 =>
    have h := cast_hins (dec_op72 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (if pg3 w o hf hz hi hhi h.2.2 ≤ pg2 w o hf hz hi hhi h.2.1 then 1 else 0)
      h.1
  | 73 =>
    have h := cast_hins (dec_op73 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (if pg2 w o hf hz hi hhi h.2.1 < pg3 w o hf hz hi hhi h.2.2 then 1 else 0)
      h.1
  | 74 =>
    have h := cast_hins (dec_op74 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (if pg2 w o hf hz hi hhi h.2.1 ≤ pg3 w o hf hz hi hhi h.2.2 then 1 else 0)
      h.1
  | 75 =>
    have h := cast_hins (dec_op75 hOp hdec) hs.hins
    set1 (ps1 w o hf hz) (if pg3 w o hf hz hi hhi h.2.2 < pg2 w o hf hz hi hhi h.2.1 then 1 else 0)
      h.1
  | 76 =>
    have h := cast_hins (dec_op76 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2.1 == pg3 w o hf hz hi hhi h.2.2 then 1 else 0) h.1
  | 77 =>
    have h := cast_hins (dec_op77 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2.1 != pg3 w o hf hz hi hhi h.2.2 then 1 else 0) h.1
  | 78 =>
    have h := cast_hins (dec_op78 hOp hdec) hs.hins
    set1 (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
  | 79 =>
    have h := cast_hins (dec_op79 hOp hdec) hs.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
      (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)) ctl
  | 80 =>
    have hidx := decodeWord_cold_bound hOp hdec
    have hsafe := cast_hins (decodeWord_cold_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns pc hi mem ctl hmem hhi hpool (pimm w o hf hz) hidx hsafe
  | _ => .next pc hi mem ctl

/-! ## One-Step Refinement Helper Lemmas (`stepPacked = VM.stepLoop`) -/

private theorem u64_and_allOnes (x : UInt64) : x &&& 0xffffffffffffffff = x := by
  apply UInt64.eq_of_toBitVec_eq
  change x.toBitVec &&& BitVec.allOnes 64 = x.toBitVec
  exact BitVec.and_allOnes

private theorem ld1_and_ff (mem : ByteArray) (off : USize) (h : off.toNat < mem.size) :
    ld1 mem off h &&& 0xff = ld1 mem off h := by
  unfold ld1
  apply UInt64.toNat.inj
  have hb : (mem.uget off h).toNat < 256 := (mem.uget off h).toFin.isLt
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
  change (mem.uget off h).toNat &&& (2 ^ 8 - 1) = (mem.uget off h).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]

private theorem ld4_and_ffffffff (mem : ByteArray) (off : USize)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    ld4 mem off h hsz &&& 0xffffffff = ld4 mem off h hsz := by
  unfold ld4
  apply UInt64.toNat.inj
  have hw : (mem.ugetUInt32LE off (by omega)).toNat < 2 ^ 32 :=
    (mem.ugetUInt32LE off (by omega)).toFin.isLt
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64]
  change (mem.ugetUInt32LE off (by omega)).toNat &&& (2 ^ 32 - 1) =
    (mem.ugetUInt32LE off (by omega)).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw]

private theorem u64_mod64_eq_and63 (x : UInt64) : x % (64 : UInt8).toUInt64 = x &&& 63 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_and]
  change x.toNat % 64 = x.toNat &&& (2 ^ 6 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem sext64_0_eq (x : UInt64) : sext64 0 x = x.toInt64 := by
  unfold sext64
  apply Int64.toBitVec.inj
  change (x.toBitVec <<< 0).sshiftRight 0 = x.toBitVec
  simp

private theorem packSext8Cmp_eq (a b : UInt64) :
    packSext8Cmp a b = decide (sext64 56 b ≤ sext64 56 a) := rfl

private theorem vmEvalCmp_eq_0 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 0 sh a b = if a == b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]

private theorem vmEvalCmp_eq_1 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 1 sh a b = if a != b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]

private theorem vmEvalCmp_eq_2 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 2 sh a b = if a < b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]; simp

private theorem vmEvalCmp_eq_3 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 3 sh a b = if a ≤ b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]; simp

private theorem vmEvalCmp_eq_4 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 4 sh a b = if b < a then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]; simp

private theorem vmEvalCmp_eq_5 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 5 sh a b = if b ≤ a then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]; simp

private theorem vmEvalCmp_eq_sge8 (a b : UInt64) :
    VM.vmEvalCmp 9 56 a b = if packSext8Cmp a b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]
  by_cases h : sext64 56 b ≤ sext64 56 a <;> simp [packSext8Cmp_eq, h]

private theorem vmEvalCmp_eq_sge64 (a b : UInt64) :
    VM.vmEvalCmp 9 0 a b = if b.toInt64 ≤ a.toInt64 then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]
  rw [sext64_0_eq, sext64_0_eq]
  simp

private theorem vmEvalCmp_eq_slt64 (a b : UInt64) :
    VM.vmEvalCmp 6 0 a b = if a.toInt64 < b.toInt64 then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]
  rw [sext64_0_eq, sext64_0_eq]
  simp

private theorem stepLoop_of_instr_eq {P : Prog} {c : VM.LoopCfg} (hc : VM.PoolSafe P c)
    {ins : Instr} (heq : P.code.uget c.pc hc.hpc = ins)
    (hins : VM.InstrSafe P ⟨c.pc, c.hi, c.mem, c.ctl.stk, c.ctl.retCount⟩ ins) :
    VM.stepLoop P c hc =
      VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem c.ctl hc.hmem hc.hhi hc.hpool false
        (fun h => Bool.noConfusion h) ins hins := by
  unfold VM.stepLoop
  revert hins
  rw [← heq]
  intro hins'
  rfl

private theorem stepPackCold_eq_stepLoop {P : Prog} {env : PackEnv} (hfns : env.fns = P.fns)
    {c : VM.LoopCfg} (hc : VM.PoolSafe P c)
    {idx : UInt32} (hidx : idx.toNat < env.cold.size)
    (heq : env.cold[idx.toNat]'hidx = P.code.uget c.pc hc.hpc)
    (hsafe : VM.InstrSafe P ⟨c.pc, c.hi, c.mem, c.ctl.stk, c.ctl.retCount⟩
      (env.cold[idx.toNat]'hidx)) :
    stepPackCold P env hfns c.pc c.hi c.mem c.ctl hc.hmem hc.hhi hc.hpool idx hidx hsafe =
      VM.stepLoop P c hc := by
  unfold stepPackCold
  have h1 : P.code.uget c.pc hc.hpc = env.cold.uget idx.toUSize (pack_u32_toUSize_lt hidx) := by
    simpa [Array.uget, UInt32.toNat_toUSize] using heq.symm
  rw [stepLoop_of_instr_eq hc h1 (by simpa [Array.uget, UInt32.toNat_toUSize] using hsafe)]
  rcases env with ⟨fns, consts, cold⟩
  dsimp only at hfns hsafe ⊢
  subst hfns
  rfl

private theorem execCall_congr_fns {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk) (fnIdx : UInt32) (ab rb : Slot)
    (hhi : hi.size < USize.size) (hpool : VM.PoolOk ctl.pool)
    (h1 : fnIdx.toNat < fns.size) (h2 : Frame.SliceOk hi ab (fns[fnIdx.toNat]'h1).arity)
    (h3 : (fns[fnIdx.toNat]'h1).arity.toNat ≤ (fns[fnIdx.toNat]'h1).numSlots.toNat)
    (h1' : fnIdx.toNat < P.fns.size) (h2' : Frame.SliceOk hi ab (P.fns[fnIdx.toNat]'h1').arity)
    (h3' : (P.fns[fnIdx.toNat]'h1').arity.toNat ≤ (P.fns[fnIdx.toNat]'h1').numSlots.toNat) :
    VM.execCall fns pc hi mem ctl fnIdx ab rb hhi hpool h1 h2 h3 =
      VM.execCall P.fns pc hi mem ctl fnIdx ab rb hhi hpool h1' h2' h3' := by
  revert h1 h2 h3; rw [hfns]; intros; rfl

private theorem u8_eq_iff (a b : UInt8) : (a = b) ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt8.toNat, UInt8.toNat.inj⟩

private theorem br_decide_eq {P : Prop} [Decidable P] {α : Type} (t f : α) :
    (if decide P = true then t else f) = (if P then t else f) := by
  by_cases h : P <;> simp [h]

section
local macro "pack_close" : tactic =>
  `(tactic|
    first
    | done
    | (dsimp only [VM.stepSafeAux]
       simp only [pg1, pg2, pg3, pg4, pg5, ld1_and_ff, ld4_and_ffffffff,
         u64_and_allOnes, u64_mod64_eq_and63, vmEvalCmp_eq_0, vmEvalCmp_eq_1, vmEvalCmp_eq_2,
         vmEvalCmp_eq_3, vmEvalCmp_eq_4, vmEvalCmp_eq_5, vmEvalCmp_eq_sge8,
         vmEvalCmp_eq_sge64, vmEvalCmp_eq_slt64, br_decide_eq,
         Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
       try rfl))

set_option linter.unusedSimpArgs false in
/-- Single-step equivalence: `stepPacked` matches `VM.stepLoop` identically on all opcodes. -/
public theorem stepPacked_eq_stepLoop (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hs : VM.PoolSafe P ⟨pc, hi, mem, ctl⟩) :
    stepPacked P pp hchk env henv w hw pc hi mem ctl hs =
    VM.stepLoop P ⟨pc, hi, mem, ctl⟩ hs := by
  cases henv; cases hw
  have hdec := decodeWord_of_checkPacked hchk hs.hpc
  unfold stepPacked
  dsimp only
  split
  · next hOp =>
    rw [stepLoop_of_instr_eq hs (dec_op0 hOp hdec) (by trivial)] <;> rfl
  · next hOp =>
    have h := dec_op1 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op2 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op3 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]
    rw [br_decide_eq]; dsimp only [VM.stepSafeAux]; unfold pg1 pg2; rfl
  · next hOp =>
    have h := dec_op4 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op5 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op6 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)] <;> rfl
  · next hOp =>
    have h := dec_op7 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op8 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op9 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op10 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op11 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op12 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op13 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op14 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op15 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op16 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]
    rw [br_decide_eq]; dsimp only [VM.stepSafeAux]; unfold pg1 pg2; rfl
  · next hOp =>
    have h := dec_op17 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op18 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op19 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op20 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op21 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op22 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op23 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op24 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op25 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op26 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op27 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op28 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op29 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op30 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op31 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op32 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op33 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op34 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op35 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op36 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)] <;> rfl
  · next hOp =>
    have h := dec_op37 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op38 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op39 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op40 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)] <;> rfl
  · next hOp =>
    have h := dec_op41 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]
    dsimp only [VM.stepSafeAux]
    exact execCall_congr_fns (checkMeta_fns_eq (checkPacked_sound hchk).1)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · next hOp =>
    have h := dec_op42 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op43 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op44 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op45 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op46 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op47 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op48 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op49 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op50 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op51 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op52 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op53 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op54 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op55 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op56 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op57 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op58 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op59 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op60 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)] <;> rfl
  · next hOp =>
    have h := dec_op61 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op62 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op63 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op64 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op65 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op66 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op67 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op68 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op69 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op70 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]
    dsimp only [VM.stepSafeAux]
    simp only [pg2, vmEvalCmp_eq_sge8]
    rfl
  · next hOp =>
    have h := dec_op71 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op72 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op73 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op74 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op75 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op76 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op77 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op78 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    have h := dec_op79 hOp hdec
    rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
  · next hOp =>
    exact stepPackCold_eq_stepLoop _ hs (decodeWord_cold_bound hOp hdec)
      (decodeWord_cold_ins hOp hdec) _
  · exfalso
    have hlt := decodeWord_lt_81 hdec
    simp only [u8_eq_iff, UInt8.reduceToNat, imp_false] at *
    omega
end

/-- Fuel-free proof-carrying packed VM loop (`≤ 6` runtime C args: `env`, `w`, `pc`, `hi`,
`mem`, `ctl`). Terminates well-foundedly on `VM.PoolHalts` via `stepPacked_eq_stepLoop`. -/
@[expose] public def runPackedLoop (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (h : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩) : List UInt64 × ByteArray :=
  match hres : stepPacked P pp hchk env henv w hw pc hi mem ctl h.poolSafe with
  | .done rs mem' => (rs, mem')
  | .next pc' hi' mem' ctl' =>
    have hres' : VM.stepLoop P ⟨pc, hi, mem, ctl⟩ h.poolSafe = .next pc' hi' mem' ctl' :=
      (stepPacked_eq_stepLoop P pp hchk env henv w hw pc hi mem ctl h.poolSafe).symm.trans hres
    runPackedLoop P pp hchk env henv w hw pc' hi' mem' ctl' (h.next hres')
termination_by (⟨⟨pc, hi, mem, ctl⟩, h⟩ : { c : VM.LoopCfg // VM.PoolHalts P c })
decreasing_by exact hres'

/-- Fuel-free packed VM entrypoint taking `checkPacked P pp = true` and `VM.SafeHalts P s`,
matching `VM.runSafe`'s signature (zero fuel, zero heap instruction boxes). -/
@[expose, inline] public def runPackedSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit)
    (hi mem : ByteArray) (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  runPackedLoop P pp hchk ⟨pp.fns, pp.consts, pp.cold⟩ rfl pp.words rfl
    pc hi mem ⟨stk, [], retCount, 0⟩ (VM.PoolHalts.of_safeHalts h)

end LeanQbe.T.FastInterp
