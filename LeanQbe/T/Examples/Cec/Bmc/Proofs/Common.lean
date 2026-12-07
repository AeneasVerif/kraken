/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Bmc.Spec.Core
public import LeanQbe.T.Examples.Cec.Bmc.Spec.HdrRecord
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# BMC Unroller Memory Bridges (`Cec/Bmc/Proofs/Common.lean`)

Provides:
- `BmcDescState` ↔ `Spec.BmcDesc` and `BmcCtxState` ↔ `Spec.BmcCtx` bijections
  (`bmcDescMem_eq_At`, `bmcCtxMem_eq_At`), `region`/`bytesMem` conversions for `BmcCtx`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Bmc.Spec

/-! ## 1. `BmcDescState` ↔ `Spec.BmcDesc` -/

@[expose] public def toBmcDesc (d : BmcDescState) : Spec.BmcDesc :=
  { aig_ptr := d.aig_ptr, aig_len := d.aig_len, work_ptr := d.work_ptr
  , work_cap := d.work_cap, prop := d.prop, k := d.k, _rsvd := d.rsvd }

@[simp] public theorem bmcDescState_u64s_len (d : BmcDescState) : d.u64s.length = 4 := rfl

public theorem bmcDescMem_eq_At (dp : BitVec 64) (d : BmcDescState) :
    bmcDescMem dp d = Eq ((toBmcDesc d).At dp) := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  have hl1 : (bytesOf (t := i64) d.u64s).length = 32 := by
    rw [bytesOf_length, hb8, bmcDescState_u64s_len]
  have hl2 : (bytesOf (t := i32) [d.prop, d.k]).length = 8 := by
    rw [bytesOf_length, hb4]; rfl
  have hl3 : (bytesOf (t := i64) [d.rsvd]).length = 8 := by
    rw [bytesOf_length, hb8]; rfl
  unfold bmcDescMem
  rw [array64_eq_bytes dp d.u64s (by simp),
    array_i32_eq_bytes (dp + 32#64) [d.prop, d.k] (by simp),
    array64_eq_bytes (dp + 40#64) [d.rsvd] (by simp)]
  rw [← bytesMem_eq_bytes dp _ (by omega), ← bytesMem_eq_bytes (dp + 32#64) _ (by omega),
    ← bytesMem_eq_bytes (dp + 40#64) _ (by omega)]
  have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 (bytesOf (t := i64) d.u64s).length := by
    rw [hl1]
  have h40 : dp + 40#64 = dp + BitVec.ofNat 64
      (bytesOf (t := i64) d.u64s ++ bytesOf (t := i32) [d.prop, d.k]).length := by
    rw [List.length_append, hl1, hl2]
  rw [h32, h40, ← bytesMem_append, ← bytesMem_append]
  rw [bytesMem_eq_bytes dp _ (by simp [hl1, hl2, hl3])]
  have hby : bytesOf (t := i64) d.u64s ++ bytesOf (t := i32) [d.prop, d.k] ++
      bytesOf (t := i64) [d.rsvd] = (toBmcDesc d).toBytes := by
    simp only [BmcDescState.u64s, bytesOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, toInt_i64_setWidth, toInt_i32_setWidth, hb8, hb4, Spec.BmcDesc.toBytes,
      toBmcDesc, List.append_assoc]
  rw [hby]
  rfl

/-! ## 2. `BmcCtxState` ↔ `Spec.BmcCtx` Bijection & Footprints -/

@[expose] public def toBmcCtx (b : BmcCtxState) : Spec.BmcCtx :=
  { lm0 := b.lm0, lm1 := b.lm1, gate0 := b.gate0, out0 := b.out0
  , n_pi := b.n_pi, blk := b.blk, prop := b.prop, k := b.k }

@[expose] public def ofBmcCtx (r : Spec.BmcCtx) : BmcCtxState :=
  { lm0 := r.lm0, lm1 := r.lm1, gate0 := r.gate0, out0 := r.out0
  , n_pi := r.n_pi, blk := r.blk, prop := r.prop, k := r.k }

@[simp] public theorem ofBmcCtx_toBmcCtx (b : BmcCtxState) : ofBmcCtx (toBmcCtx b) = b := by
  cases b; rfl
@[simp] public theorem toBmcCtx_ofBmcCtx (r : Spec.BmcCtx) : toBmcCtx (ofBmcCtx r) = r := by
  cases r; rfl
@[simp] public theorem bmcCtxState_u64s_len (b : BmcCtxState) : b.u64s.length = 4 := rfl
@[simp] public theorem bmcCtxState_u32s_len (b : BmcCtxState) : b.u32s.length = 4 := rfl
@[simp] public theorem toBmcCtx_toBytes_len (b : BmcCtxState) :
    (toBmcCtx b).toBytes.length = bmcCtxBytesNat :=
  Spec.BmcCtx.toBytes_length (toBmcCtx b)

public theorem bmcCtxMem_eq_At (bx : BitVec 64) (b : BmcCtxState) :
    bmcCtxMem bx b = Eq ((toBmcCtx b).At bx) := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  have hl1 : (bytesOf (t := i64) b.u64s).length = 32 := by
    rw [bytesOf_length, hb8, bmcCtxState_u64s_len]
  have hl2 : (bytesOf (t := i32) b.u32s).length = 16 := by
    rw [bytesOf_length, hb4, bmcCtxState_u32s_len]
  have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 (bytesOf (t := i64) b.u64s).length := by
    rw [hl1]
  unfold bmcCtxMem
  rw [array64_eq_bytes bx b.u64s (by simp), array_i32_eq_bytes (bx + 32#64) b.u32s (by simp)]
  rw [← bytesMem_eq_bytes bx _ (by omega), ← bytesMem_eq_bytes (bx + 32#64) _ (by omega)]
  rw [h32, ← bytesMem_append]
  rw [bytesMem_eq_bytes bx _ (by simp [hl1, hl2])]
  have hby : bytesOf (t := i64) b.u64s ++ bytesOf (t := i32) b.u32s = (toBmcCtx b).toBytes := by
    simp only [BmcCtxState.u64s, BmcCtxState.u32s, bytesOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, toInt_i64_setWidth, toInt_i32_setWidth, hb8, hb4, Spec.BmcCtx.toBytes,
      toBmcCtx, List.append_assoc]
  rw [hby]
  rfl

public theorem region_to_bmcCtxMem_frame {bx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region bx bmcCtxBytesNat ⋆ R) m) : ∃ b : BmcCtxState, (bmcCtxMem bx b ⋆ R) m := by
  obtain ⟨r, hr⟩ := Spec.BmcCtx.of_region_frame hm
  refine ⟨ofBmcCtx r, ?_⟩
  rwa [bmcCtxMem_eq_At, toBmcCtx_ofBmcCtx]

public theorem bmcCtxMem_to_bytesMem_frame {bx : BitVec 64} {b : BmcCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bmcCtxMem bx b ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = bmcCtxBytesNat ∧ (bytesMem bx bs ⋆ R) m := by
  refine ⟨(toBmcCtx b).toBytes, toBmcCtx_toBytes_len b, ?_⟩
  rw [bmcCtxMem_eq_At] at hm
  exact sep_mono (fun _ h => bytes_to_bytesMem (by simp [bmcCtxBytesNat]) h) hm

end LeanQbe.T.Examples.Cec.Bmc.Proofs
