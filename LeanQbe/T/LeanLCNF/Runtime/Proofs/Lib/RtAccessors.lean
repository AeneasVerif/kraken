/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import Kraken.Separation

/-!
# Shared `LcnfC0Rt` State Updaters & Scoped `c0_load`/`c0_store` Accessors
(`Runtime.Proofs.Lib.RtAccessors`)

Extracted from `LcnfC0RtProofCommon.lean` (§1–§2a). Zero legacy `LcnfC0*Proof/Spec` imports,
zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.C0Step
open Std.ExtHashMap
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-! ## 1. Baseline `c0_load` / `c0_store` Theorems in `LeanQbe.T.LeanLCNF` -/

@[local c0_load] public theorem c0_load_cell64_add8_imm
    {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem
    64} (h : (cell64 (a + 8#64) v ⋆ R) m) : loadVal m i64 (a + 8) = some v := loadVal_cell64 h

@[local c0_store] public theorem c0_store_cell64_add8_imm
    {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64
    → Prop} {m : Mem 64} (h : (cell64 (a + 8#64) v0 ⋆ R) m) : storeOk m i64 (a + 8) ∧ (cell64 (a +
    8#64) v ⋆ R) (storeMem m i64 (a + 8) v) := store_cell64 v h

@[local c0_load] public theorem c0_load_cell64_add16_imm
    {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem
    64} (h : (cell64 (a + 16#64) v ⋆ R) m) : loadVal m i64 (a + 16) = some v := loadVal_cell64 h

@[local c0_store] public theorem c0_store_cell64_add16_imm
    {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64
    → Prop} {m : Mem 64} (h : (cell64 (a + 16#64) v0 ⋆ R) m) : storeOk m i64 (a + 16) ∧ (cell64 (a
    + 16#64) v ⋆ R) (storeMem m i64 (a + 16) v) := store_cell64 v h

@[local c0_load] public theorem c0_load_array64_fl
    {rt i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64
    → Prop} {m : Mem 64} (h : (array64 (rt + 33024#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (rt + 33024 + i * 8) = some (xs[i.toNat]'hi) := c0_load_array64 h hi

@[local c0_store] public theorem c0_store_array64_fl {rt i : BitVec 64} {xs : List (BitVec 64)} (v :
    BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (rt + 33024#64) xs ⋆ R) m) (hi :
    i.toNat < xs.length) : storeOk m i64 (rt + 33024 + i * 8) ∧ (array64 (rt + 33024#64) (xs.set
    i.toNat v) ⋆ R) (storeMem m i64 (rt + 33024 + i * 8) v) := c0_store_array64 v h hi

private theorem shl3_eq_mul8_priv (i : BitVec 64) : i <<< 3#64 = i * 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_comm]

@[local c0_load] public theorem c0_load_array64_shl3 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + (i <<< 3#64)) = some (xs[i.toNat]'hi) := by
  rw [shl3_eq_mul8_priv]; exact c0_load_array64 h hi

@[local c0_store] public theorem c0_store_array64_shl3 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) : storeOk m i64 (a + (i <<< 3#64)) ∧
    (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + (i <<< 3#64)) v) := by
  rw [shl3_eq_mul8_priv]; exact c0_store_array64 v h hi

@[local c0_load] public theorem c0_load_array64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 8#64 * i) = some (xs[i.toNat]'hi) := by
  rw [BitVec.mul_comm 8#64 i]; exact c0_load_array64 h hi

@[local c0_store] public theorem c0_store_array64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) : storeOk m i64 (a + 8#64 * i) ∧
    (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + 8#64 * i) v) := by
  rw [BitVec.mul_comm 8#64 i]; exact c0_store_array64 v h hi

namespace RtCommon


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

/-! ### Scoped `c0_load` / `c0_store` Lemmas -/

@[scoped c0_load] public theorem load_cell64_var
    {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (h :
    (cell64 a v ⋆ R) m) : loadVal m i64 a = some v := loadVal_cell64 h
@[scoped c0_store] public theorem store_cell64_var
    {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a v0 ⋆ R) m) : storeOk m i64 a ∧ (cell64 a v ⋆ R) (storeMem m i64 a
    v) := store_cell64 v h
@[scoped c0_load] public theorem load_cell64_add8_imm
    {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (a + 8#64) v ⋆ R) m) : loadVal m i64 (a + 8) = some v := loadVal_cell64 h
@[scoped c0_load] public theorem load_cell64_add8_imm64
    {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem
    64} (h : (cell64 (a + 8#64) v ⋆ R) m) : loadVal m i64 (a + 8#64) = some v := loadVal_cell64 h
@[scoped c0_store] public theorem store_cell64_add8_imm
    {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 →
    Prop} {m : Mem 64} (h : (cell64 (a + 8#64) v0 ⋆ R) m) : storeOk m i64 (a + 8) ∧ (cell64 (a +
    8#64) v ⋆ R) (storeMem m i64 (a + 8) v) := store_cell64 v h
@[scoped c0_store] public theorem store_cell64_add8_imm64
    {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64
    → Prop} {m : Mem 64} (h : (cell64 (a + 8#64) v0 ⋆ R) m) : storeOk m i64 (a + 8#64) ∧ (cell64
    (a + 8#64) v ⋆ R) (storeMem m i64 (a + 8#64) v) := store_cell64 v h
@[scoped c0_load] public theorem load_cell64_add16_imm
    {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (a + 16#64) v ⋆ R) m) : loadVal m i64 (a + 16) = some v := loadVal_cell64 h
@[scoped c0_load] public theorem load_cell64_add16_imm64
    {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem
    64} (h : (cell64 (a + 16#64) v ⋆ R) m) : loadVal m i64 (a + 16#64) = some v := loadVal_cell64
    h
@[scoped c0_store] public theorem store_cell64_add16_imm
    {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 →
    Prop} {m : Mem 64} (h : (cell64 (a + 16#64) v0 ⋆ R) m) : storeOk m i64 (a + 16) ∧ (cell64 (a +
    16#64) v ⋆ R) (storeMem m i64 (a + 16) v) := store_cell64 v h
@[scoped c0_store] public theorem store_cell64_add16_imm64
    {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64
    → Prop} {m : Mem 64} (h : (cell64 (a + 16#64) v0 ⋆ R) m) : storeOk m i64 (a + 16#64) ∧ (cell64
    (a + 16#64) v ⋆ R) (storeMem m i64 (a + 16#64) v) := store_cell64 v h
@[scoped c0_load] public theorem load_array64_fl
    {rt i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 →
    Prop} {m : Mem 64} (h : (array64 (rt + 33024#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (rt + 33024 + i * 8) = some (xs[i.toNat]'hi) := c0_load_array64 h hi
@[scoped c0_load] public theorem load_array64_fl64
    {rt i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64
    → Prop} {m : Mem 64} (h : (array64 (rt + 33024#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (rt + 33024#64 + i * 8#64) = some (xs[i.toNat]'hi) := c0_load_array64 h hi
@[scoped c0_store] public theorem store_array64_fl
    {rt i : BitVec 64} {xs : List (BitVec 64)} (v : BitVec
    64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (rt + 33024#64) xs ⋆ R) m) (hi : i.toNat <
    xs.length) : storeOk m i64 (rt + 33024 + i * 8) ∧ (array64 (rt + 33024#64) (xs.set i.toNat v)
    ⋆ R) (storeMem m i64 (rt + 33024 + i * 8) v) := c0_store_array64 v h hi
@[scoped c0_store] public theorem store_array64_fl64 {rt i : BitVec 64} {xs : List (BitVec 64)} (v :
    BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (rt + 33024#64) xs ⋆ R) m) (hi :
    i.toNat < xs.length) : storeOk m i64 (rt + 33024#64 + i * 8#64) ∧ (array64 (rt + 33024#64)
    (xs.set i.toNat v) ⋆ R) (storeMem m i64 (rt + 33024#64 + i * 8#64) v) := c0_store_array64 v h
    hi
@[scoped c0_load] public theorem load_array64_shl3
    {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64
    → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) : loadVal m i64 (a
    + (i <<< 3#64)) = some (xs[i.toNat]'hi) := c0_load_array64_shl3 h hi
@[scoped c0_store] public theorem store_array64_shl3 {a i : BitVec 64} {xs : List (BitVec 64)} (v :
    BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat <
    xs.length) : storeOk m i64 (a + (i <<< 3#64)) ∧ (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m
    i64 (a + (i <<< 3#64)) v) := c0_store_array64_shl3 v h hi
@[scoped c0_load] public theorem load_array64_mul8
    {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64
    → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) : loadVal m i64 (a
    + 8#64 * i) = some (xs[i.toNat]'hi) := c0_load_array64_mul8 h hi
@[scoped c0_store] public theorem store_array64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)} (v :
    BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat <
    xs.length) : storeOk m i64 (a + 8#64 * i) ∧ (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64
    (a + 8#64 * i) v) := c0_store_array64_mul8 v h hi
@[scoped c0_load] public theorem load_array64_8mul {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 8 * i) = some (xs[i.toNat]'hi) := by
  rw [BitVec.mul_comm 8 i]; exact c0_load_array64 h hi
@[scoped c0_store] public theorem store_array64_8mul {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) : storeOk m i64 (a + 8 * i) ∧
    (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + 8 * i) v) := by
  rw [BitVec.mul_comm 8 i]; exact c0_store_array64 v h hi
@[scoped c0_load] public theorem load_array64_24_8mul {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 24#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 24 + 8 * i) = some (xs[i.toNat]'hi) := by
  rw [show (a + 24 + 8 * i : BitVec 64) = (a + 24#64) + i * 8 by rw [BitVec.mul_comm 8 i]; rfl]
  exact c0_load_array64 h hi
@[scoped c0_store] public theorem store_array64_24_8mul {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 24#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 24 + 8 * i) ∧ (array64 (a + 24#64) (xs.set i.toNat v) ⋆ R)
    (storeMem m i64 (a + 24 + 8 * i) v) := by
  rw [show (a + 24 + 8 * i : BitVec 64) = (a + 24#64) + i * 8 by rw [BitVec.mul_comm 8 i]; rfl]
  exact c0_store_array64 v h hi
@[scoped c0_load] public theorem load_array64_24_8mul64
    {a i : BitVec 64} {xs : List (BitVec 64)} {R :
    Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 24#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 24#64 + 8#64 * i) = some (xs[i.toNat]'hi) := load_array64_24_8mul h hi
@[scoped c0_store] public theorem store_array64_24_8mul64
    {a i : BitVec 64} {xs : List (BitVec 64)} (v :
    BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 24#64) xs ⋆ R) m) (hi : i.toNat
    < xs.length) : storeOk m i64 (a + 24#64 + 8#64 * i) ∧ (array64 (a + 24#64) (xs.set i.toNat v)
    ⋆ R) (storeMem m i64 (a + 24#64 + 8#64 * i) v) := store_array64_24_8mul v h hi
@[scoped c0_load] public theorem load_array64_mul8_l64
    {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem
    64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) : loadVal m i64
    (a + i * 8#64) = some (xs[i.toNat]'hi) := c0_load_array64 h hi
@[scoped c0_store] public theorem store_array64_mul8_l64
    {a i : BitVec 64} {xs : List (BitVec 64)} (v :
    BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat <
    xs.length) : storeOk m i64 (a + i * 8#64) ∧ (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64
    (a + i * 8#64) v) := c0_store_array64 v h hi
@[scoped c0_load] public theorem load_rtAt_large_free64 {p : BitVec 64} {s : LcnfC0Rt} {R : Mem 64 →
    Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : loadVal m i64 (p + 33536#64) = some
    s.s_large_free := LcnfC0Rt.load_s_large_free h
@[scoped c0_store] public theorem store_rtAt_large_free64
    {p : BitVec 64} {s : LcnfC0Rt} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : storeOk m i64 (p + 33536#64)
    ∧ (LcnfC0Rt.At p { s with s_large_free := v } ⋆ R) (storeMem m i64 (p + 33536#64) v) :=
    LcnfC0Rt.store_s_large_free v h
@[scoped c0_load] public theorem load_rtAt_cur64
    {p : BitVec 64} {s : LcnfC0Rt} {R : Mem 64 → Prop} {m :
    Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : loadVal m i64 (p + 33552#64) = some s.s_cur :=
    LcnfC0Rt.load_s_cur h
@[scoped c0_store] public theorem store_rtAt_cur64
    {p : BitVec 64} {s : LcnfC0Rt} (v : BitVec 64) {R :
    Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : storeOk m i64 (p + 33552#64) ∧
    (LcnfC0Rt.At p { s with s_cur := v } ⋆ R) (storeMem m i64 (p + 33552#64) v) :=
    LcnfC0Rt.store_s_cur v h
@[scoped c0_load] public theorem load_rtAt_end64
    {p : BitVec 64} {s : LcnfC0Rt} {R : Mem 64 → Prop} {m :
    Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : loadVal m i64 (p + 33560#64) = some s.s_end :=
    LcnfC0Rt.load_s_end h
@[scoped c0_load] public theorem load_rtAt_work64
    {p : BitVec 64} {s : LcnfC0Rt} {R : Mem 64 → Prop} {m :
    Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : loadVal m i64 (p + 33568#64) = some s.s_work :=
    LcnfC0Rt.load_s_work h
@[scoped c0_load] public theorem load_rtAt_work_cap64
    {p : BitVec 64} {s : LcnfC0Rt} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : loadVal m i64 (p + 33576#64) = some s.s_work_cap
    := LcnfC0Rt.load_s_work_cap h
@[scoped c0_load] public theorem load_rtAt_persistent64 {p : BitVec 64} {s : LcnfC0Rt} {R : Mem 64 →
    Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : loadVal m i64 (p + 33640#64) = some
    s.s_st_persistent := LcnfC0Rt.load_s_st_persistent h
@[scoped c0_store] public theorem store_rtAt_persistent64
    {p : BitVec 64} {s : LcnfC0Rt} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : storeOk m i64 (p + 33640#64)
    ∧ (LcnfC0Rt.At p { s with s_st_persistent := v } ⋆ R) (storeMem m i64 (p + 33640#64) v) :=
    LcnfC0Rt.store_s_st_persistent v h
@[scoped c0_load] public theorem load_rtAt_reused64
    {p : BitVec 64} {s : LcnfC0Rt} {R : Mem 64 → Prop} {m
    : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : loadVal m i64 (p + 33648#64) = some s.s_st_reused :=
    LcnfC0Rt.load_s_st_reused h
@[scoped c0_store] public theorem store_rtAt_reused64
    {p : BitVec 64} {s : LcnfC0Rt} (v : BitVec 64) {R :
    Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : storeOk m i64 (p + 33648#64) ∧
    (LcnfC0Rt.At p { s with s_st_reused := v } ⋆ R) (storeMem m i64 (p + 33648#64) v) :=
    LcnfC0Rt.store_s_st_reused v h
@[scoped c0_load] public theorem load_rtAt_cold_decs64
    {p : BitVec 64} {s : LcnfC0Rt} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : loadVal m i64 (p + 33656#64) = some
    s.s_st_cold_decs := LcnfC0Rt.load_s_st_cold_decs h
@[scoped c0_store] public theorem store_rtAt_cold_decs64
    {p : BitVec 64} {s : LcnfC0Rt} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) : storeOk m i64 (p + 33656#64)
    ∧ (LcnfC0Rt.At p { s with s_st_cold_decs := v } ⋆ R) (storeMem m i64 (p + 33656#64) v) :=
    LcnfC0Rt.store_s_st_cold_decs v h
public theorem rtC0Inv_hdr_focus {rt : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : (LcnfC0Rt.At rt st.hdr ⋆
    (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) st.freeList ⋆ array64 st.hdr.s_work st.workBuf ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
    largeFreeList st.hdr.s_large_free st.largeNodes ⋆ region st.hdr.s_cur st.rem ⋆ R)) m := by
  unfold rtC0Inv at hm; exact sep_cast hm (by ac_rfl)

public theorem rtC0Inv_work_focus {rt : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : (array64 st.hdr.s_work st.workBuf ⋆
    (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) st.freeList ⋆ LcnfC0Rt.At rt st.hdr ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
    largeFreeList st.hdr.s_large_free st.largeNodes ⋆ region st.hdr.s_cur st.rem ⋆ R)) m := by
  unfold rtC0Inv at hm; exact sep_cast hm (by ac_rfl)

@[scoped c0_load] public theorem load_rtC0Inv_s_work {rt : BitVec 64} {st : RtC0State} {R : Mem 64 →
    Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : loadVal m i64 (rt + 33568) = some
    st.hdr.s_work := LcnfC0Rt.load_s_work (rtC0Inv_hdr_focus hm)

@[scoped c0_load] public theorem load_rtC0Inv_s_work64
    {rt : BitVec 64} {st : RtC0State} {R : Mem 64 →
    Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : loadVal m i64 (rt + 33568#64) = some
    st.hdr.s_work := LcnfC0Rt.load_s_work (rtC0Inv_hdr_focus hm)

@[scoped c0_load] public theorem load_rtC0Inv_s_work_cap
    {rt : BitVec 64} {st : RtC0State} {R : Mem 64 →
    Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : loadVal m i64 (rt + 33576) = some
    st.hdr.s_work_cap := LcnfC0Rt.load_s_work_cap (rtC0Inv_hdr_focus hm)

@[scoped c0_load] public theorem load_rtC0Inv_s_work_cap64
    {rt : BitVec 64} {st : RtC0State} {R : Mem 64
    → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : loadVal m i64 (rt + 33576#64) = some
    st.hdr.s_work_cap := LcnfC0Rt.load_s_work_cap (rtC0Inv_hdr_focus hm)

@[scoped c0_load] public theorem load_rtC0Inv_s_st_cold_decs
    {rt : BitVec 64} {st : RtC0State} {R : Mem
    64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : loadVal m i64 (rt + 33656) = some
    st.hdr.s_st_cold_decs := LcnfC0Rt.load_s_st_cold_decs (rtC0Inv_hdr_focus hm)

@[scoped c0_load] public theorem load_rtC0Inv_s_st_cold_decs64
    {rt : BitVec 64} {st : RtC0State} {R : Mem
    64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : loadVal m i64 (rt + 33656#64) = some
    st.hdr.s_st_cold_decs := LcnfC0Rt.load_s_st_cold_decs (rtC0Inv_hdr_focus hm)

@[scoped c0_store] public theorem store_rtC0Inv_s_st_cold_decs {rt : BitVec 64} {st : RtC0State}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) :
    storeOk m i64 (rt + 33656) ∧
    (rtC0Inv rt (RtC0State.withColdDecs st v) ⋆ R) (storeMem m i64 (rt + 33656) v) := by
  have h1 := LcnfC0Rt.store_s_st_cold_decs v (rtC0Inv_hdr_focus hm)
  refine ⟨h1.1, ?_⟩
  unfold rtC0Inv RtC0State.withColdDecs; exact sep_cast h1.2 (by ac_rfl)

@[scoped c0_store] public theorem store_rtC0Inv_s_st_cold_decs64 {rt : BitVec 64} {st : RtC0State}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) :
    storeOk m i64 (rt + 33656#64) ∧
    (rtC0Inv rt (RtC0State.withColdDecs st v) ⋆ R) (storeMem m i64 (rt + 33656#64) v) :=
  store_rtC0Inv_s_st_cold_decs v hm

@[scoped c0_load] public theorem load_rtC0Inv_s_st_persistent
    {rt : BitVec 64} {st : RtC0State} {R : Mem
    64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : loadVal m i64 (rt + 33640) = some
    st.hdr.s_st_persistent := LcnfC0Rt.load_s_st_persistent (rtC0Inv_hdr_focus hm)

@[scoped c0_load] public theorem load_rtC0Inv_s_st_persistent64
    {rt : BitVec 64} {st : RtC0State} {R :
    Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) : loadVal m i64 (rt + 33640#64) =
    some st.hdr.s_st_persistent := LcnfC0Rt.load_s_st_persistent (rtC0Inv_hdr_focus hm)

@[scoped c0_store] public theorem store_rtC0Inv_s_st_persistent {rt : BitVec 64} {st : RtC0State}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) :
    storeOk m i64 (rt + 33640) ∧
    (rtC0Inv rt (RtC0State.withPersist st v) ⋆ R) (storeMem m i64 (rt + 33640) v) := by
  have h1 := LcnfC0Rt.store_s_st_persistent v (rtC0Inv_hdr_focus hm)
  refine ⟨h1.1, ?_⟩
  unfold rtC0Inv RtC0State.withPersist; exact sep_cast h1.2 (by ac_rfl)

@[scoped c0_store] public theorem store_rtC0Inv_s_st_persistent64 {rt : BitVec 64} {st : RtC0State}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) :
    storeOk m i64 (rt + 33640#64) ∧
    (rtC0Inv rt (RtC0State.withPersist st v) ⋆ R) (storeMem m i64 (rt + 33640#64) v) :=
  store_rtC0Inv_s_st_persistent v hm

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
  unfold rtC0Inv RtC0State.withWorkBuf; exact sep_cast h1.2 (by ac_rfl)

end RtCommon

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
