/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Ffi` (`Runtime.Spec.Ffi`)

Re-exports all `15` per-function `Ffi` contracts and defines `specs` (`noExit = true`,
`XFree`), `specs_nodup`, `specs_xfree`, `mem_*`, name-keyed `has_*` over `Γ.Sat specs`
(via `Env.Sat.has`), plus the `2` extern rows (`externSpecs`, `allSpecs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

/-- Metadata preserved across a temporary top-down `s_end` scratch carve (every field of
`PreservesMeta` except `s_end`). -/
@[expose] public def RtC0State.PreservesMetaExceptEnd (st st' : RtC0State) : Prop :=
  st'.extraArgs = st.extraArgs ∧
  st'.globals = st.globals ∧
  st'.hdr.s_ba_empty = st.hdr.s_ba_empty ∧
  st'.hdr.s_work = st.hdr.s_work ∧
  st'.hdr.s_work_cap = st.hdr.s_work_cap ∧
  st'.hdr.s_chunks = st.hdr.s_chunks ∧
  st'.hdr.s_nchunks = st.hdr.s_nchunks ∧
  st'.hdr.s_chunks_cap = st.hdr.s_chunks_cap

/-- Update only `s_end` on an `RtC0State`, preserving every other field. -/
@[expose] public def RtC0State.withEnd (st : RtC0State) (newEnd : BitVec 64)
    (hle : st.hdr.s_cur.toNat ≤ newEnd.toNat) : RtC0State where
  extraArgs := st.extraArgs
  globals := st.globals
  freeList := st.freeList
  hdr := { st.hdr with s_end := newEnd }
  workBuf := st.workBuf
  smallPools := st.smallPools
  largeNodes := st.largeNodes
  extraLen := st.extraLen
  globalsLen := st.globalsLen
  freeListLen := st.freeListLen
  workLen := st.workLen
  curLeEnd := hle
  arenaAlign := st.arenaAlign
  curNz := st.curNz

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-! ## 1. Top-Down `s_end` Scratch Carve Definitions & Core Properties -/

/-- 8-byte aligned ceiling `s_end & ~7`. -/
@[expose] public def ffiCarveWend (sEnd : BitVec 64) : BitVec 64 :=
  sEnd &&& 0xfffffffffffffff8#64

/-- 8-byte aligned scratch capacity for `reqBytes`. -/
@[expose] public def ffiCarveWcap (reqBytes : BitVec 64) : Nat :=
  align8 reqBytes.toNat

/-- Headroom predicate for `lcnf_ffi_carve_scratch(rt, reqBytes)`. -/
@[expose] public def ffiCarveOk (st : RtC0State) (reqBytes : BitVec 64) : Prop :=
  reqBytes ≠ 0#64 ∧
  reqBytes.toNat ≤ 2 ^ 64 - 8 ∧
  st.hdr.s_cur.toNat ≤ (ffiCarveWend st.hdr.s_end).toNat ∧
  ffiCarveWcap reqBytes ≤ (ffiCarveWend st.hdr.s_end).toNat - st.hdr.s_cur.toNat

public instance instDecidableFfiCarveOk (st : RtC0State) (reqBytes : BitVec 64) :
    Decidable (ffiCarveOk st reqBytes) := by
  unfold ffiCarveOk
  infer_instance

/-- Carved top-down workspace base pointer `wend - wcap`. -/
@[expose] public def ffiCarveWptr (st : RtC0State) (reqBytes : BitVec 64) : BitVec 64 :=
  ffiCarveWend st.hdr.s_end - BitVec.ofNat 64 (ffiCarveWcap reqBytes)

public theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff8#64).toNat = (x.toNat / 8) * 8 := by
  have hbits : x &&& 0xfffffffffffffff8#64 = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hm : (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = decide (3 ≤ i) := by
      revert i; decide
    rw [hm]
    by_cases h3 : i < 3
    · have hnot : ¬ (3 ≤ i) := by omega
      simp [h3, hnot]
    · have h3le : 3 ≤ i := by omega
      simp [h3le, hi, h3]
  rw [hbits, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl]
  have hx := x.isLt
  have hlt : x.toNat / 8 * 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]

public theorem ffiCarveWend_props (sEnd : BitVec 64) :
    (ffiCarveWend sEnd).toNat ≤ sEnd.toNat ∧
    (ffiCarveWend sEnd).toNat % 8 = 0 ∧
    sEnd.toNat - (ffiCarveWend sEnd).toNat < 8 := by
  unfold ffiCarveWend
  rw [bv64_and_not7_toNat]
  omega

public theorem ffiCarveWptr_props {st : RtC0State} {reqBytes : BitVec 64}
    (hok : ffiCarveOk st reqBytes) :
    let wend := ffiCarveWend st.hdr.s_end
    let wcap := ffiCarveWcap reqBytes
    let wptr := ffiCarveWptr st reqBytes
    8 ≤ wcap ∧ wcap % 8 = 0 ∧ wcap < 2 ^ 64 ∧
    wptr.toNat = wend.toNat - wcap ∧
    st.hdr.s_cur.toNat ≤ wptr.toNat ∧
    wptr ≠ 0#64 ∧ wptr.toNat % 8 = 0 ∧
    st.hdr.s_cur + BitVec.ofNat 64 (wptr.toNat - st.hdr.s_cur.toNat) = wptr ∧
    wptr + BitVec.ofNat 64 wcap = wend := by
  rcases hok with ⟨hnz, hhi, hcurLe, hwcapLe⟩
  have hreqPos : 0 < reqBytes.toNat := Nat.pos_of_ne_zero fun h0 =>
    hnz (BitVec.eq_of_toNat_eq h0)
  have hwcapLo : 8 ≤ ffiCarveWcap reqBytes := by unfold ffiCarveWcap align8; omega
  have hwcapMod : ffiCarveWcap reqBytes % 8 = 0 := by unfold ffiCarveWcap align8; omega
  have hwcapLt : ffiCarveWcap reqBytes < 2 ^ 64 := by unfold ffiCarveWcap align8; omega
  have hwendProps := ffiCarveWend_props st.hdr.s_end
  have hwcapLeWend : ffiCarveWcap reqBytes ≤ (ffiCarveWend st.hdr.s_end).toNat := by omega
  have hbvLe : BitVec.ofNat 64 (ffiCarveWcap reqBytes) ≤ ffiCarveWend st.hdr.s_end := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
    exact hwcapLeWend
  have hwptrNat : (ffiCarveWptr st reqBytes).toNat =
      (ffiCarveWend st.hdr.s_end).toNat - ffiCarveWcap reqBytes := by
    unfold ffiCarveWptr
    rw [BitVec.toNat_sub_of_le hbvLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
  have hcurLeWptr : st.hdr.s_cur.toNat ≤ (ffiCarveWptr st reqBytes).toNat := by omega
  have hcurPos : 0 < st.hdr.s_cur.toNat := Nat.pos_of_ne_zero fun h0 =>
    st.curNz (BitVec.eq_of_toNat_eq h0)
  have hwptrNz : ffiCarveWptr st reqBytes ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  have hwptrMod : (ffiCarveWptr st reqBytes).toNat % 8 = 0 := by
    rw [hwptrNat]; omega
  have hadd1 : st.hdr.s_cur +
      BitVec.ofNat 64 ((ffiCarveWptr st reqBytes).toNat - st.hdr.s_cur.toNat) =
      ffiCarveWptr st reqBytes := by
    apply BitVec.eq_of_toNat_eq
    have hwlt := (ffiCarveWptr st reqBytes).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hadd2 : ffiCarveWptr st reqBytes + BitVec.ofNat 64 (ffiCarveWcap reqBytes) =
      ffiCarveWend st.hdr.s_end := by
    unfold ffiCarveWptr
    bv_omega
  exact ⟨hwcapLo, hwcapMod, hwcapLt, hwptrNat, hcurLeWptr, hwptrNz, hwptrMod, hadd1, hadd2⟩

/-! ## 2. Canonical `FfiRes.ok`, `RtMpzNatCanon`, `RtNatRep`, and Limb Packing -/

/-- Construct a canonical `FfiRes.ok(val)` heap object (`16` B, ctor 0, 1 object field). -/
@[expose] public def mkFfiResOkObj (addr val : BitVec 64) : LcnfObj :=
  { addr := addr
    rc := 1#32
    csSz := 16
    other := 1
    tag := 0
    fields := [val] }

/-- Canonical invariant for a freshly allocated `FfiRes.ok(val)` constructor cell. -/
@[expose] public def FfiResOkCanon (o : LcnfObj) (val : BitVec 64) : Prop :=
  o.addr ≠ 0#64 ∧ o.addr.toNat % 8 = 0 ∧ o.rc = 1#32 ∧
  o.csSz = 16 ∧ o.other = 1 ∧ o.tag = 0 ∧ o.fields = [val] ∧ o.scalarData = []

/-- Canonical boxed `MPZ` `Nat` invariant over R0's unified `LcnfObj` (`tag 250`, `other = 0`,
trimmed limbs, `val ≥ 2^63`). -/
@[expose] public def RtMpzNatCanon (obj : LcnfObj) (n : Nat) : Prop :=
  obj.Wf ∧
  obj.tag = mpzTag ∧
  obj.other = 0 ∧
  obj.arrSize = obj.limbs.length ∧
  1 ≤ obj.limbs.length ∧
  obj.limbs.length ≤ ffiMpzMaxLimbs ∧
  obj.limbs.getLast! ≠ 0#64 ∧
  limbsVal obj.limbs = n ∧
  2 ^ 63 ≤ n

/-- Unified R0 representation predicate for Lean runtime `Nat` values (`(2*n+1)` scalar or boxed
`MPZ`). -/
@[expose] public def RtNatRep (w : BitVec 64) (n : Nat) (objs : List LcnfObj) : Prop :=
  if n < 2 ^ 63 then w = BitVec.ofNat 64 (2 * n + 1)
  else (w &&& 1#64) = 0#64 ∧ ∃ obj ∈ objs, obj.addr = w ∧ RtMpzNatCanon obj n

/-- Construct a fresh `MPZ` `LcnfObj` (`rc = 1, csSz = 0, other = 0, tag = 250`) satisfying BOTH
`RtMpzNatCanon` (R1 BigNum) and `MpzCanon` (R2b Strings). -/
@[expose] public def mkMpzNatObj (addr : BitVec 64) (limbs : List (BitVec 64)) : LcnfObj :=
  { addr := addr
    rc := 1#32
    csSz := 0
    other := 0
    tag := mpzTag
    cap := limbs.length
    arrSize := limbs.length
    limbs := limbs }

/-- Limb count required for a boxed sentineled `Nat` (`len / 8 + 1`). -/
@[expose] public def natSLimbCount (len : Nat) : Nat :=
  len / 8 + 1

/-- Heap bytes allocated by `lcnf_ffi_nat_of_bytes` (`0` for `len ≤ 7`, `16 + 8*(len/8 + 1)` for
`len ≥ 8`). -/
@[expose] public def natSAllocBytes (len : Nat) : Nat :=
  if len ≤ 7 then 0 else 16 + 8 * natSLimbCount len

/-- Pack a byte list of length `8 * k` into `k` little-endian 64-bit limbs. -/
@[expose] public def bytesToLimbs64 : Nat → List UInt8 → List (BitVec 64)
  | 0, _ => []
  | k + 1, bs => BitVec.ofNat 64 (bytesToNatLE (bs.take 8)) :: bytesToLimbs64 k (bs.drop 8)

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-! ### `lcnf_ffi_get_end` -/

/-- `lcnf_ffi_get_end(rt) -> s_end`: reads the current arena high-water mark `r->s.end`. -/
@[expose] public def ffiGetEndSpec : Spec [i64] [i64] := fun (rt, ()) m Q _ =>
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    (rtC0Inv rt st ⋆ R) m ∧ Q (st.hdr.s_end, ()) m

public theorem ffiGetEndSpec_xfree : Spec.XFree ffiGetEndSpec := by xfree

/-! ### `lcnf_ffi_carve_scratch` -/

/-- `lcnf_ffi_carve_scratch(rt, reqBytes) -> wptr`:
Top-down carve from `s_end`. Returns `0#64` with state unchanged on OOM/invalid request
(`XPost := False`, never panics); on success returns 8B-aligned `wptr ≠ 0#64` and splits
`rtC0Inv` into reduced-`s_end` `rtC0Inv rt stCarved ⋆ region wptr wcap ⋆ region wend tailPad`. -/
@[expose] public def ffiCarveScratchSpec : Spec [i64, i64] [i64] := fun (rt, reqBytes, ()) m Q _ =>
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    (rtC0Inv rt st ⋆ R) m ∧
    if hok : ffiCarveOk st reqBytes then
      let wend := ffiCarveWend st.hdr.s_end
      let wcap := ffiCarveWcap reqBytes
      let wptr := ffiCarveWptr st reqBytes
      let hle : st.hdr.s_cur.toNat ≤ wptr.toNat := (ffiCarveWptr_props hok).2.2.2.2.1
      let stCarved := st.withEnd wptr hle
      let tailPad := st.hdr.s_end.toNat - wend.toNat
      ∀ m',
        wptr ≠ 0#64 → wptr.toNat % 8 = 0 →
        reqBytes.toNat ≤ wcap →
        stCarved.PreservesMetaExceptEnd st →
        stCarved.hdr.s_end = wptr →
        (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆ region wend tailPad ⋆ R) m' →
        Q (wptr, ()) m'
    else
      Q (0#64, ()) m

public theorem ffiCarveScratchSpec_xfree : Spec.XFree ffiCarveScratchSpec := by xfree

/-! ### `lcnf_ffi_restore_scratch` -/

/-- `lcnf_ffi_restore_scratch(rt, savedEnd) -> ()`:
Restores `r->s.end = savedEnd` and merges the carved scratch `[wptr, wend)` and alignment pad
`[wend, savedEnd)` back into `stMid`'s bump arena with 100% reclaim. -/
@[expose] public def ffiRestoreScratchSpec : Spec [i64, i64] [] := fun (rt, savedEnd, ()) m Q _ =>
  ∃ (stMid : RtC0State) (wptr wend : BitVec 64) (wcap tailPad : Nat) (R : Mem 64 → Prop),
    stMid.hdr.s_end = wptr ∧
    wptr + BitVec.ofNat 64 wcap = wend ∧
    wptr.toNat + wcap = wend.toNat ∧
    wend.toNat + tailPad = savedEnd.toNat ∧
    (rtC0Inv rt stMid ⋆ region wptr wcap ⋆ region wend tailPad ⋆ R) m ∧
    ∀ stRestored m',
      stRestored.PreservesMetaExceptEnd stMid →
      stRestored.hdr.s_end = savedEnd →
      stRestored.rem = stMid.rem + wcap + tailPad →
      (rtC0Inv rt stRestored ⋆ R) m' →
      Q () m'

public theorem ffiRestoreScratchSpec_xfree : Spec.XFree ffiRestoreScratchSpec := by xfree

/-! ### `lcnf_ffi_ba_ptr` -/

/-- `lcnf_ffi_ba_ptr(ba) -> ba + 24`: zero-copy payload pointer for any `ByteArray`. -/
@[expose] public def ffiBaPtrSpec : Spec [i64] [i64] := fun (ba, ()) m Q _ =>
  Q (ba + 24#64, ()) m

public theorem ffiBaPtrSpec_xfree : Spec.XFree ffiBaPtrSpec := by xfree

/-! ### `lcnf_ffi_ba_len` -/

/-- `lcnf_ffi_ba_len(ba) -> len`: reads exact byte length of a canonical `ByteArray`. -/
@[expose] public def ffiBaLenSpec : Spec [i64] [i64] := fun (ba, ()) m Q _ =>
  ∃ (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧ (lcnfObjMem baObj ⋆ R) m ∧
    Q (BitVec.ofNat 64 baObj.scalarData.length, ()) m

public theorem ffiBaLenSpec_xfree : Spec.XFree ffiBaLenSpec := by xfree

/-! ### `lcnf_ffi_mk_ok` -/

/-- `lcnf_ffi_mk_ok(rt, val) -> res`: allocates `FfiRes.ok(val)` (`16` B) when `16 ≤ st.rem`,
or returns `5#64 = FfiRes.oom` with memory unchanged (non-aborting OOM). -/
@[expose] public def ffiMkOkSpec : Spec [i64, i64] [i64] := fun (rt, val, ()) m Q _ =>
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    (rtC0Inv rt st ⋆ R) m ∧
    if 16 ≤ st.rem then
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
        FfiResOkCanon (mkFfiResOkObj p val) val →
        (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p val) ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (ffiResOomWord, ()) m

public theorem ffiMkOkSpec_xfree : Spec.XFree ffiMkOkSpec := by xfree

/-! ### `lcnf_ffi_ba_of_bytes` -/

/-- `lcnf_ffi_ba_of_bytes(rt, srcPtr, len) -> p`: allocates canonical `ByteArray` copying `len`
bytes from `srcPtr`, or returns `0#64` on OOM / `len > baMaxCap` (non-aborting). -/
@[expose] public def ffiBaOfBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, srcPtr, len, ()) m Q _ =>
  ∃ (st : RtC0State) (srcData : List UInt8) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧
    (rtC0Inv rt st ⋆ bytes srcPtr srcData ⋆ R) m ∧
    if len.toNat ≤ ffiBaMaxCap ∧ baAllocBytes len.toNat ≤ st.rem then
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - baAllocBytes len.toNat ≤ st'.rem →
        let baObj := mkBaObj p 1#32 len.toNat srcData
        BaCanon baObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem baObj ⋆ bytes srcPtr srcData ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (0#64, ()) m

public theorem ffiBaOfBytesSpec_xfree : Spec.XFree ffiBaOfBytesSpec := by xfree

/-! ### `lcnf_ffi_ba_wrap_ok` -/

/-- `lcnf_ffi_ba_wrap_ok(rt, srcPtr, len) -> res`: allocates `FfiRes.ok(ba)` copying `len` bytes
from `srcPtr`, or returns `5#64 = FfiRes.oom` with `0` allocations on OOM (non-aborting). -/
@[expose] public def ffiBaWrapOkSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, srcPtr, len, ()) m Q _ =>
  ∃ (st : RtC0State) (srcData : List UInt8) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧
    (rtC0Inv rt st ⋆ bytes srcPtr srcData ⋆ R) m ∧
    if len.toNat ≤ ffiBaMaxCap ∧ baAllocBytes len.toNat + 16 ≤ st.rem then
      ∀ p ba st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 → ba ≠ 0#64 → ba.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - (baAllocBytes len.toNat + 16) ≤ st'.rem →
        let baObj := mkBaObj ba 1#32 len.toNat srcData
        let okObj := mkFfiResOkObj p ba
        BaCanon baObj → FfiResOkCanon okObj ba →
        (rtC0Inv rt st' ⋆ lcnfObjMem okObj ⋆ lcnfObjMem baObj ⋆ bytes srcPtr srcData ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (ffiResOomWord, ()) m

public theorem ffiBaWrapOkSpec_xfree : Spec.XFree ffiBaWrapOkSpec := by xfree

/-! ### `lcnf_ffi_sentinel_byte_idx` -/

/-- `lcnf_ffi_sentinel_byte_idx(w) -> k`: pure word scan returning `sentinelByteIdx w`. -/
@[expose] public def ffiSentinelByteIdxSpec : Spec [i64] [i64] := fun (w, ()) m Q _ =>
  Q (BitVec.ofNat 64 (sentinelByteIdx w), ()) m

public theorem ffiSentinelByteIdxSpec_xfree : Spec.XFree ffiSentinelByteIdxSpec := by xfree

/-! ### `lcnf_ffi_nat_bytes_len` -/

/-- `lcnf_ffi_nat_bytes_len(a) -> len`: validates sentineled `Nat` (tagged or boxed MPZ),
returning exact byte length `bs.length` if `bytesOfNatS val = some bs`, else `ffiInvalidLen`. -/
@[expose] public def ffiNatBytesLenSpec : Spec [i64] [i64] := fun (a, ()) m Q _ =>
  ∃ (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    RtNatRep a val objs ∧ (lcnfHeap objs ⋆ R) m ∧
    match bytesOfNatS val with
    | some bs => Q (BitVec.ofNat 64 bs.length, ()) m
    | none => Q (ffiInvalidLen, ()) m

public theorem ffiNatBytesLenSpec_xfree : Spec.XFree ffiNatBytesLenSpec := by xfree

/-! ### `lcnf_ffi_nat_bytes_ptr` -/

/-- `lcnf_ffi_nat_bytes_ptr(rt, a) -> ptr`:
- For `L ≤ 7` (tagged scalar): stages `a >> 1` into `rt->scratch[0]` (returning `0#64` if
  `scr = 0 ∨ scrLimbs = []`) and returns `scr`.
- For `L ≥ 8` (boxed `MPZ`): zero-copy returns `a + 16#64` without touching memory. -/
@[expose] public def ffiNatBytesPtrSpec : Spec [i64, i64] [i64] := fun (rt, a, ()) m Q _ =>
  if (a &&& 1#64) ≠ 0#64 then
    ∃ (scr : BitVec 64) (scrLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
      scrLimbs.length < 2 ^ 64 ∧
      (cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr scrLimbs ⋆ R) m ∧
      if scr = 0#64 ∨ scrLimbs.length = 0 then
        Q (0#64, ()) m
      else
        ∀ m',
          (cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
            array64 scr (scrLimbs.set 0 (a >>> 1)) ⋆ R) m' →
          Q (scr, ()) m'
  else
    Q (a + 16#64, ()) m

public theorem ffiNatBytesPtrSpec_xfree : Spec.XFree ffiNatBytesPtrSpec := by xfree

/-! ### `lcnf_ffi_nat_of_bytes` -/

/-- `lcnf_ffi_nat_of_bytes(rt, srcPtr, len) -> w`:
Constructs canonical sentineled `Nat` representing `natOfBytesS srcData`:
- `len ≤ 7`: zero heap allocation, returns tagged `boxNat (natOfBytesS srcData)`.
- `8 ≤ len ≤ ffiNatMaxBytes` and `natSAllocBytes len ≤ st.rem`: allocates canonical `MPZ`
  (`RtMpzNatCanon` & `MpzCanon` automatically via sentinel `0x01` byte!).
- Otherwise: returns `0#64` with memory unchanged (non-aborting OOM). -/
@[expose] public def ffiNatOfBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, srcPtr, len, ()) m Q _ =>
  ∃ (st : RtC0State) (srcData : List UInt8) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧
    (rtC0Inv rt st ⋆ bytes srcPtr srcData ⋆ R) m ∧
    if len.toNat ≤ 7 then
      Q (boxNat (natOfBytesS srcData), ()) m
    else if len.toNat ≤ ffiNatMaxBytes ∧ natSAllocBytes len.toNat ≤ st.rem then
      ∀ p st' newObj m',
        p ≠ 0#64 → p.toNat % 8 = 0 → (p &&& 1#64) = 0#64 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - natSAllocBytes len.toNat ≤ st'.rem →
        newObj.addr = p →
        RtMpzNatCanon newObj (natOfBytesS srcData) →
        MpzCanon newObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem newObj ⋆ bytes srcPtr srcData ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (0#64, ()) m

public theorem ffiNatOfBytesSpec_xfree : Spec.XFree ffiNatOfBytesSpec := by xfree

/-! ### `lcnf_ffi_nat_wrap_ok` -/

/-- `lcnf_ffi_nat_wrap_ok(rt, srcPtr, len) -> res`:
Wraps `lcnf_ffi_nat_of_bytes` into `FfiRes Nat` with combined headroom pre-check:
returns `FfiRes.ok(val)` on success, or `5#64 = FfiRes.oom` with `0` allocations on OOM. -/
@[expose] public def ffiNatWrapOkSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, srcPtr, len, ()) m Q _ =>
  ∃ (st : RtC0State) (srcData : List UInt8) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧
    (rtC0Inv rt st ⋆ bytes srcPtr srcData ⋆ R) m ∧
    if len.toNat ≤ 7 then
      if 16 ≤ st.rem then
        let v := boxNat (natOfBytesS srcData)
        ∀ p st' m',
          p ≠ 0#64 → p.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
          FfiResOkCanon (mkFfiResOkObj p v) v →
          (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p v) ⋆ bytes srcPtr srcData ⋆ R) m' →
          Q (p, ()) m'
      else
        Q (ffiResOomWord, ()) m
    else if len.toNat ≤ ffiNatMaxBytes ∧ natSAllocBytes len.toNat + 16 ≤ st.rem then
      ∀ p natP st' newObj m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        natP ≠ 0#64 → natP.toNat % 8 = 0 → (natP &&& 1#64) = 0#64 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - (natSAllocBytes len.toNat + 16) ≤ st'.rem →
        newObj.addr = natP →
        RtMpzNatCanon newObj (natOfBytesS srcData) →
        MpzCanon newObj →
        FfiResOkCanon (mkFfiResOkObj p natP) natP →
        (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p natP) ⋆ lcnfObjMem newObj ⋆
          bytes srcPtr srcData ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (ffiResOomWord, ()) m

public theorem ffiNatWrapOkSpec_xfree : Spec.XFree ffiNatWrapOkSpec := by xfree

/-! ### `lcnf_ffi_ba_to_nat_s` -/

/-- `lcnf_ffi_ba_to_nat_s(rt, ba) -> res`: `O(N)` conversion from borrowed `ByteArray` to
`FfiRes Nat` encoding `natOfBytesS baObj.scalarData`. -/
@[expose] public def ffiBaToNatSSpec : Spec [i64, i64] [i64] := fun (rt, ba, ()) m Q _ =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
    let bs := baObj.scalarData
    if bs.length ≤ 7 then
      if 16 ≤ st.rem then
        let v := boxNat (natOfBytesS bs)
        ∀ p st' m',
          p ≠ 0#64 → p.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
          FfiResOkCanon (mkFfiResOkObj p v) v →
          (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p v) ⋆ lcnfObjMem baObj ⋆ R) m' →
          Q (p, ()) m'
      else
        Q (ffiResOomWord, ()) m
    else if natSAllocBytes bs.length + 16 ≤ st.rem then
      ∀ p natP st' newObj m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        natP ≠ 0#64 → natP.toNat % 8 = 0 → (natP &&& 1#64) = 0#64 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - (natSAllocBytes bs.length + 16) ≤ st'.rem →
        newObj.addr = natP →
        RtMpzNatCanon newObj (natOfBytesS bs) →
        MpzCanon newObj →
        FfiResOkCanon (mkFfiResOkObj p natP) natP →
        (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p natP) ⋆ lcnfObjMem newObj ⋆
          lcnfObjMem baObj ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (ffiResOomWord, ()) m

public theorem ffiBaToNatSSpec_xfree : Spec.XFree ffiBaToNatSSpec := by xfree

/-! ### `lcnf_ffi_nat_s_to_ba` -/

/-- `lcnf_ffi_nat_s_to_ba(rt, a) -> res`: `O(N)` conversion from borrowed sentineled `Nat` to
`FfiRes ByteArray`:
- invalid sentinel -> `3#64 = FfiRes.invalidInput` (0 alloc)
- tagged (`L ≤ 7`) with missing scratch -> `5#64 = FfiRes.oom` (0 alloc)
- valid & sufficient headroom -> `FfiRes.ok(ba)` with `ba.scalarData = bs`
- valid & OOM -> `5#64 = FfiRes.oom` (0 alloc) -/
@[expose] public def ffiNatSToBaSpec : Spec [i64, i64] [i64] := fun (rt, a, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
      (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    scrLimbs.length < 2 ^ 64 ∧
    RtNatRep a val objs ∧
    (rtC0Inv rt st ⋆
      cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrLimbs ⋆
      lcnfHeap objs ⋆ R) m ∧
    match bytesOfNatS val with
    | none => Q (ffiResInvalidInputWord, ()) m
    | some bs =>
      if bs.length ≤ 7 ∧ (scr = 0#64 ∨ scrLimbs.length = 0) then
        Q (ffiResOomWord, ()) m
      else
        let scrLimbs' :=
          if bs.length ≤ 7 then scrLimbs.set 0 (BitVec.ofNat 64 (natOfBytesS bs))
          else scrLimbs
        if bs.length ≤ ffiBaMaxCap ∧ baAllocBytes bs.length + 16 ≤ st.rem then
          ∀ p ba st' m',
            p ≠ 0#64 → p.toNat % 8 = 0 → ba ≠ 0#64 → ba.toNat % 8 = 0 →
            st'.PreservesMeta st → st'.rem ≤ st.rem →
            st.rem - (baAllocBytes bs.length + 16) ≤ st'.rem →
            let baObj := mkBaObj ba 1#32 bs.length bs
            let okObj := mkFfiResOkObj p ba
            BaCanon baObj → FfiResOkCanon okObj ba →
            (rtC0Inv rt st' ⋆
              cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
              array64 scr scrLimbs' ⋆
              lcnfObjMem okObj ⋆ lcnfObjMem baObj ⋆ lcnfHeap objs ⋆ R) m' →
            Q (p, ()) m'
        else
          ∀ m',
            (rtC0Inv rt st ⋆
              cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
              array64 scr scrLimbs' ⋆
              lcnfHeap objs ⋆ R) m' →
            Q (ffiResOomWord, ()) m'

public theorem ffiNatSToBaSpec_xfree : Spec.XFree ffiNatSToBaSpec := by xfree

/-! ### `Ffi` Spec Table & Lemmas -/

/-- Canonical `15`-row `SpecEntry` table (`noExit = true`). -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"lcnf_ffi_get_end", [i64], [i64], ffiGetEndSpec, true⟩
  , ⟨"lcnf_ffi_carve_scratch", [i64, i64], [i64], ffiCarveScratchSpec, true⟩
  , ⟨"lcnf_ffi_restore_scratch", [i64, i64], [], ffiRestoreScratchSpec, true⟩
  , ⟨"lcnf_ffi_ba_ptr", [i64], [i64], ffiBaPtrSpec, true⟩
  , ⟨"lcnf_ffi_ba_len", [i64], [i64], ffiBaLenSpec, true⟩
  , ⟨"lcnf_ffi_mk_ok", [i64, i64], [i64], ffiMkOkSpec, true⟩
  , ⟨"lcnf_ffi_ba_of_bytes", [i64, i64, i64], [i64], ffiBaOfBytesSpec, true⟩
  , ⟨"lcnf_ffi_ba_wrap_ok", [i64, i64, i64], [i64], ffiBaWrapOkSpec, true⟩
  , ⟨"lcnf_ffi_sentinel_byte_idx", [i64], [i64], ffiSentinelByteIdxSpec, true⟩
  , ⟨"lcnf_ffi_nat_bytes_len", [i64], [i64], ffiNatBytesLenSpec, true⟩
  , ⟨"lcnf_ffi_nat_bytes_ptr", [i64, i64], [i64], ffiNatBytesPtrSpec, true⟩
  , ⟨"lcnf_ffi_nat_of_bytes", [i64, i64, i64], [i64], ffiNatOfBytesSpec, true⟩
  , ⟨"lcnf_ffi_nat_wrap_ok", [i64, i64, i64], [i64], ffiNatWrapOkSpec, true⟩
  , ⟨"lcnf_ffi_ba_to_nat_s", [i64, i64], [i64], ffiBaToNatSSpec, true⟩
  , ⟨"lcnf_ffi_nat_s_to_ba", [i64, i64], [i64], ffiNatSToBaSpec, true⟩ ]

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact ffiGetEndSpec_xfree
  · exact ffiCarveScratchSpec_xfree
  · exact ffiRestoreScratchSpec_xfree
  · exact ffiBaPtrSpec_xfree
  · exact ffiBaLenSpec_xfree
  · exact ffiMkOkSpec_xfree
  · exact ffiBaOfBytesSpec_xfree
  · exact ffiBaWrapOkSpec_xfree
  · exact ffiSentinelByteIdxSpec_xfree
  · exact ffiNatBytesLenSpec_xfree
  · exact ffiNatBytesPtrSpec_xfree
  · exact ffiNatOfBytesSpec_xfree
  · exact ffiNatWrapOkSpec_xfree
  · exact ffiBaToNatSSpec_xfree
  · exact ffiNatSToBaSpec_xfree

public theorem mem_lcnf_ffi_get_end :
    ⟨"lcnf_ffi_get_end", [i64], [i64], ffiGetEndSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_lcnf_ffi_get_end {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_get_end" ffiGetEndSpec :=
  Env.Sat.has h mem_lcnf_ffi_get_end ffiGetEndSpec_xfree

public theorem mem_lcnf_ffi_carve_scratch :
    ⟨"lcnf_ffi_carve_scratch", [i64, i64], [i64], ffiCarveScratchSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_lcnf_ffi_carve_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_carve_scratch" ffiCarveScratchSpec :=
  Env.Sat.has h mem_lcnf_ffi_carve_scratch ffiCarveScratchSpec_xfree

public theorem mem_lcnf_ffi_restore_scratch :
    ⟨"lcnf_ffi_restore_scratch", [i64, i64], [], ffiRestoreScratchSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_lcnf_ffi_restore_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_restore_scratch" ffiRestoreScratchSpec :=
  Env.Sat.has h mem_lcnf_ffi_restore_scratch ffiRestoreScratchSpec_xfree

public theorem mem_lcnf_ffi_ba_ptr :
    ⟨"lcnf_ffi_ba_ptr", [i64], [i64], ffiBaPtrSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_lcnf_ffi_ba_ptr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_ptr" ffiBaPtrSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_ptr ffiBaPtrSpec_xfree

public theorem mem_lcnf_ffi_ba_len :
    ⟨"lcnf_ffi_ba_len", [i64], [i64], ffiBaLenSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem has_lcnf_ffi_ba_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_len" ffiBaLenSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_len ffiBaLenSpec_xfree

public theorem mem_lcnf_ffi_mk_ok :
    ⟨"lcnf_ffi_mk_ok", [i64, i64], [i64], ffiMkOkSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem has_lcnf_ffi_mk_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_mk_ok" ffiMkOkSpec :=
  Env.Sat.has h mem_lcnf_ffi_mk_ok ffiMkOkSpec_xfree

public theorem mem_lcnf_ffi_ba_of_bytes :
    ⟨"lcnf_ffi_ba_of_bytes", [i64, i64, i64], [i64], ffiBaOfBytesSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem has_lcnf_ffi_ba_of_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_of_bytes" ffiBaOfBytesSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_of_bytes ffiBaOfBytesSpec_xfree

public theorem mem_lcnf_ffi_ba_wrap_ok :
    ⟨"lcnf_ffi_ba_wrap_ok", [i64, i64, i64], [i64], ffiBaWrapOkSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem has_lcnf_ffi_ba_wrap_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_wrap_ok" ffiBaWrapOkSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_wrap_ok ffiBaWrapOkSpec_xfree

public theorem mem_lcnf_ffi_sentinel_byte_idx :
    ⟨"lcnf_ffi_sentinel_byte_idx", [i64], [i64], ffiSentinelByteIdxSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem has_lcnf_ffi_sentinel_byte_idx {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_sentinel_byte_idx" ffiSentinelByteIdxSpec :=
  Env.Sat.has h mem_lcnf_ffi_sentinel_byte_idx ffiSentinelByteIdxSpec_xfree

public theorem mem_lcnf_ffi_nat_bytes_len :
    ⟨"lcnf_ffi_nat_bytes_len", [i64], [i64], ffiNatBytesLenSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem has_lcnf_ffi_nat_bytes_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_bytes_len" ffiNatBytesLenSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_bytes_len ffiNatBytesLenSpec_xfree

public theorem mem_lcnf_ffi_nat_bytes_ptr :
    ⟨"lcnf_ffi_nat_bytes_ptr", [i64, i64], [i64], ffiNatBytesPtrSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 10) rfl

public theorem has_lcnf_ffi_nat_bytes_ptr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_bytes_ptr" ffiNatBytesPtrSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_bytes_ptr ffiNatBytesPtrSpec_xfree

public theorem mem_lcnf_ffi_nat_of_bytes :
    ⟨"lcnf_ffi_nat_of_bytes", [i64, i64, i64], [i64], ffiNatOfBytesSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 11) rfl

public theorem has_lcnf_ffi_nat_of_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_of_bytes" ffiNatOfBytesSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_of_bytes ffiNatOfBytesSpec_xfree

public theorem mem_lcnf_ffi_nat_wrap_ok :
    ⟨"lcnf_ffi_nat_wrap_ok", [i64, i64, i64], [i64], ffiNatWrapOkSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 12) rfl

public theorem has_lcnf_ffi_nat_wrap_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_wrap_ok ffiNatWrapOkSpec_xfree

public theorem mem_lcnf_ffi_ba_to_nat_s :
    ⟨"lcnf_ffi_ba_to_nat_s", [i64, i64], [i64], ffiBaToNatSSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 13) rfl

public theorem has_lcnf_ffi_ba_to_nat_s {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_to_nat_s" ffiBaToNatSSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_to_nat_s ffiBaToNatSSpec_xfree

public theorem mem_lcnf_ffi_nat_s_to_ba :
    ⟨"lcnf_ffi_nat_s_to_ba", [i64, i64], [i64], ffiNatSToBaSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 14) rfl

public theorem has_lcnf_ffi_nat_s_to_ba {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_s_to_ba" ffiNatSToBaSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_s_to_ba ffiNatSToBaSpec_xfree

/-- The `2` extern rows required by `Ffi` (`noExit = false`). -/
@[expose] public def externSpecs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ]

public theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

public theorem mem_r2_mem_copy_bytes :
    ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_r2_mem_copy_bytes {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_mem_copy_bytes rfl

/-- Complete `17`-row `Ffi` specification table (`specs ++ externSpecs`). -/
@[expose] public def allSpecs : List SpecEntry := specs ++ externSpecs

public theorem allSpecs_nodup : (allSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
