/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Shared `LcnfC0Rt` State Updaters & Worklist Focus Lemmas
(`Runtime.Proofs.Lib.RtAccessors`)

Pure `RtC0State` field updaters, `lcnfObjBody` / `SameNonRc` definitions, and `rtC0Inv` header /
worklist focus helpers (`0` legacy `C0Step*`/`ProofKit` imports, `0` `@[c0_load]`/`@[c0_store]`,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon

open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] public def RtC0State.withWorkBuf (st : RtC0State) (wb : List (BitVec 64))
    (hlen : wb.length = st.hdr.s_work_cap.toNat) : RtC0State where
  extraArgs := st.extraArgs
  globals := st.globals
  freeList := st.freeList
  hdr := st.hdr
  workBuf := wb
  smallPools := st.smallPools
  largeNodes := st.largeNodes
  extraLen := st.extraLen
  globalsLen := st.globalsLen
  freeListLen := st.freeListLen
  workLen := hlen
  curLeEnd := st.curLeEnd
  arenaAlign := st.arenaAlign
  curNz := st.curNz

@[expose] public def RtC0State.withColdDecs (st : RtC0State) (v : BitVec 64) : RtC0State where
  extraArgs := st.extraArgs
  globals := st.globals
  freeList := st.freeList
  hdr := { st.hdr with s_st_cold_decs := v }
  workBuf := st.workBuf
  smallPools := st.smallPools
  largeNodes := st.largeNodes
  extraLen := st.extraLen
  globalsLen := st.globalsLen
  freeListLen := st.freeListLen
  workLen := st.workLen
  curLeEnd := st.curLeEnd
  arenaAlign := st.arenaAlign
  curNz := st.curNz

@[expose] public def RtC0State.withColdDecsInc (st : RtC0State) : RtC0State :=
  RtC0State.withColdDecs st (st.hdr.s_st_cold_decs + 1#64)

@[expose] public def RtC0State.withPersist (st : RtC0State) (v : BitVec 64) : RtC0State where
  extraArgs := st.extraArgs
  globals := st.globals
  freeList := st.freeList
  hdr := { st.hdr with s_st_persistent := v }
  workBuf := st.workBuf
  smallPools := st.smallPools
  largeNodes := st.largeNodes
  extraLen := st.extraLen
  globalsLen := st.globalsLen
  freeListLen := st.freeListLen
  workLen := st.workLen
  curLeEnd := st.curLeEnd
  arenaAlign := st.arenaAlign
  curNz := st.curNz

@[expose] public def RtC0State.withPersistInc (st : RtC0State) : RtC0State :=
  RtC0State.withPersist st (st.hdr.s_st_persistent + 1#64)

@[expose] public def lcnfObjBody (o : LcnfObj) : Mem 64 → Prop :=
  if o.tag = closureTag then
    cell64 (o.addr + 8#64) o.funId ⋆ cell64 (o.addr + 16#64) o.cloMeta ⋆
      array64 (o.addr + 24#64) o.fields ⋆
      region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
        (o.csSz - (24 + 8 * o.fields.length))
  else if o.tag = arrayTag then
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.fields.length) ⋆
      cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆ array64 (o.addr + 24#64) o.fields ⋆
      region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
        (8 * (o.cap - o.fields.length))
  else if o.tag = sarrayTag then
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
      cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
      bytes (o.addr + 24#64) o.scalarData ⋆
      region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
        (o.totalBytes - (24 + o.scalarData.length))
  else if o.tag = stringTag then
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
      cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
      cell64 (o.addr + 24#64) (BitVec.ofNat 64 o.strLen) ⋆
      bytes (o.addr + 32#64) o.scalarData ⋆
      region (o.addr + BitVec.ofNat 64 (32 + o.scalarData.length))
        (o.totalBytes - (32 + o.scalarData.length))
  else if o.tag = mpzTag then
    cell64 (o.addr + 8#64) o.mpzMeta ⋆ array64 (o.addr + 16#64) o.limbs
  else
    let soff := 8 + 8 * o.fields.length
    array64 (o.addr + 8#64) o.fields ⋆
      bytes (o.addr + BitVec.ofNat 64 soff) o.scalarData ⋆
      region (o.addr + BitVec.ofNat 64 (soff + o.scalarData.length))
        (o.csSz - (soff + o.scalarData.length))

@[expose] public def SameNonRc (a b : LcnfObj) : Prop :=
  b.addr = a.addr ∧ b.csSz = a.csSz ∧ b.other = a.other ∧ b.tag = a.tag ∧
  b.funId = a.funId ∧ b.arity = a.arity ∧ b.cap = a.cap ∧ b.arrSize = a.arrSize ∧
  b.strLen = a.strLen ∧ b.fields = a.fields ∧ b.scalarData = a.scalarData ∧ b.limbs = a.limbs

@[expose] public def objFieldsOff (o : LcnfObj) : BitVec 64 :=
  if o.tag = closureTag ∨ o.tag = arrayTag then 24#64 else 8#64

@[expose] public def unmarkedCount (objs : List LcnfObj) : Nat :=
  (objs.filter (fun o => o.rc != 0#32)).length

/-- Opaque non-header slice of `rtC0Inv`, keeping `extraArgs`, `globals`, `freeList`, `workBuf`,
`smallPoolsAt`, `largeFreeList`, and `region` grouped as a single frame atom while mutating
`LcnfC0Rt.At`. -/
@[expose] public def rtNonHdrRest (rt : BitVec 64) (st : RtC0State) : Mem 64 → Prop :=
  array64 rt st.extraArgs ⋆
  array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
  array64 (rt + 33024#64) st.freeList ⋆
  array64 st.hdr.s_work st.workBuf ⋆
  smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
  largeFreeList st.hdr.s_large_free st.largeNodes ⋆
  region st.hdr.s_cur st.rem

public theorem rtC0Inv_eq_hdr_rest (rt : BitVec 64) (st : RtC0State) :
    rtC0Inv rt st = (LcnfC0Rt.At rt st.hdr ⋆ rtNonHdrRest rt st) := by
  unfold rtC0Inv rtNonHdrRest
  sep_perm

public theorem rtC0Inv_focus_hdr {rt : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) :
    (LcnfC0Rt.At rt st.hdr ⋆ rtNonHdrRest rt st ⋆ R) m := by
  rw [rtC0Inv_eq_hdr_rest] at hm
  fperm hm

/-- Swap `st.hdr` to `st'.hdr` inside `rtC0Inv` while keeping all non-header runtime atoms
completely opaque inside `rtNonHdrRest`. -/
public theorem rtC0Inv_withHdr {rt : BitVec 64} {st st' : RtC0State} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hrest : rtNonHdrRest rt st = rtNonHdrRest rt st' := by rfl)
    (hm : (LcnfC0Rt.At rt st'.hdr ⋆ rtNonHdrRest rt st ⋆ R) m) :
    (rtC0Inv rt st' ⋆ R) m := by
  rw [rtC0Inv_eq_hdr_rest, ← hrest]
  fperm hm

public theorem rtC0Inv_hdr_focus {rt : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : (LcnfC0Rt.At rt st.hdr ⋆
    (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) st.freeList ⋆ array64 st.hdr.s_work st.workBuf ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
    largeFreeList st.hdr.s_large_free st.largeNodes ⋆ region st.hdr.s_cur st.rem ⋆ R)) m := by
  unfold rtC0Inv at hm; fperm hm

private theorem rtC0Inv_work_focus {rt : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : (array64 st.hdr.s_work st.workBuf ⋆
    (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) st.freeList ⋆ LcnfC0Rt.At rt st.hdr ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
    largeFreeList st.hdr.s_large_free st.largeNodes ⋆ region st.hdr.s_cur st.rem ⋆ R)) m := by
  unfold rtC0Inv at hm; fperm hm

public theorem rtC0Inv_load_work {rt : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop}
    {m : Mem 64} {i : Nat} (hi : i < st.workBuf.length) (hm : (rtC0Inv rt st ⋆ R) m) :
    loadVal m i64 (st.hdr.s_work + BitVec.ofNat 64 (8 * i)) = some (st.workBuf[i]'hi) :=
  loadVal_array64 hi (rtC0Inv_work_focus hm)

public theorem rtC0Inv_store_work {rt : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop}
    {m : Mem 64} {i : Nat} (hi : i < st.workBuf.length) (v : BitVec 64)
    (hm : (rtC0Inv rt st ⋆ R) m) : storeOk m i64 (st.hdr.s_work + BitVec.ofNat 64 (8 * i)) ∧
    (rtC0Inv rt (RtC0State.withWorkBuf st (st.workBuf.set i v)
    (by rw [List.length_set]; exact st.workLen))
    ⋆ R) (storeMem m i64 (st.hdr.s_work + BitVec.ofNat 64 (8 * i)) v) := by
  have h1 := store_array64 v hi (rtC0Inv_work_focus hm)
  refine ⟨h1.1, ?_⟩
  dsimp only [rtC0Inv, RtC0State.withWorkBuf, RtC0State.rem]; fperm h1.2

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
