/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Shared Scratch-Carve & Carrier Representation Definitions for `Ffi` (`Runtime.Spec.Ffi.Base`)

Top-down `s_end` scratch carve/reclaim definitions (`RtC0State.PreservesMetaExceptEnd`,
`RtC0State.withEnd`, `ffiCarveWend`, `ffiCarveWcap`, `ffiCarveOk`, `ffiCarveWptr`,
`ffiCarveWptr_props`), canonical `FfiRes.ok`, `RtMpzNatCanon`, `RtNatRep`, `mkMpzNatObj`,
`natSLimbCount`, `natSAllocBytes`, and `bytesToLimbs64` shared across the `15` per-function
`Runtime.Spec.Ffi.<c_fn>` leaves.

Zero `: Spec` definitions, zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`.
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
