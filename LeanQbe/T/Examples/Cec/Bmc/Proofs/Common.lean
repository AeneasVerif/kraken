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
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# BMC Unroller Memory Bridges & Accessors (`Cec/Bmc/Proofs/Common.lean`)

Provides:
- `BmcDescState` ↔ `Spec.BmcDesc` and `BmcCtxState` ↔ `Spec.BmcCtx` bijections
  (`bmcDescMem_eq_At`, `bmcCtxMem_eq_At`), `region`/`bytesMem` conversions for `BmcCtx`.
- `@[c0_load]` accessors for all read `BmcDesc` fields and `@[c0_load]` / `@[c0_store]`
  accessors for all `BmcCtx` fields.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Bmc.Spec

/-! ## 1. Byte-Level Helpers -/

private theorem array64_eq_bytes_bmc (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = bytes a (bytesOf (t := i64) xs) := by
  have hb8 : i64.bytes = 8 := by decide
  funext m; apply propext; constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact (array_eq_bytesOf (t := i64) a xs (hb8 ▸ hfit) hm).symm
  · intro hm
    rw [← hm, array64_eq_array]
    exact array_bytes (t := i64) a xs (hb8 ▸ hfit)

private theorem array32_eq_bytes_bmc (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = bytes a (bytesOf (t := i32) xs) := by
  have hb4 : i32.bytes = 4 := by decide
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i32) a xs (hb4 ▸ hfit) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i32) a xs (hb4 ▸ hfit)

private theorem toInt_i64_bmc (x : BitVec 64) :
    ((toBits i64 x).setWidth (8 * i64.bytes)).toInt = x.toInt := rfl

private theorem toInt_i32_bmc (x : BitVec 32) :
    ((toBits i32 x).setWidth (8 * i32.bytes)).toInt = x.toInt := rfl

/-! ## 2. `BmcDescState` ↔ `Spec.BmcDesc` -/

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
  rw [array64_eq_bytes_bmc dp d.u64s (by simp),
    array32_eq_bytes_bmc (dp + 32#64) [d.prop, d.k] (by simp),
    array64_eq_bytes_bmc (dp + 40#64) [d.rsvd] (by simp)]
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
      List.append_nil, toInt_i64_bmc, toInt_i32_bmc, hb8, hb4, Spec.BmcDesc.toBytes, toBmcDesc,
      List.append_assoc]
  rw [hby]
  rfl

section BmcDescAccessors
variable {dp : BitVec 64} {d : BmcDescState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_bmc_desc_u64 (i : Nat) (hi : i < 4) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + off) =
      some (d.u64s[i]'(by rw [bmcDescState_u64s_len]; exact hi)) := by
  unfold bmcDescMem at hm; simp only [sep_assoc] at hm
  exact hoff ▸ loadVal_array64 (by rw [bmcDescState_u64s_len]; exact hi) hm

private theorem load_bmc_desc_u32 (i : Nat) (hi : i < 2) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (32 + 4 * i)) (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i32 (dp + off) = some ([d.prop, d.k][i]'(by simpa using hi)) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold bmcDescMem at hm
  have hm' : (array (t := i32) (dp + 32#64) [d.prop, d.k] ⋆
      (array64 dp d.u64s ⋆ array64 (dp + 40#64) [d.rsvd] ⋆ R)) m := by
    framecalc using hm
  have hL := loadVal_array (t := i32) (by decide) (by simpa using hi) hm'
  rw [hb4, ptr_add_ofNat_assoc, ← hoff] at hL
  exact hL

@[c0_load] public theorem load_bmc_desc_aig_ptr (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i64 dp = some d.aig_ptr := by
  have h := load_bmc_desc_u64 0 (by decide) 0 rfl hm
  rwa [show dp + 0 = dp from BitVec.add_zero dp] at h
@[c0_load] public theorem load_bmc_desc_aig_ptr_off0 (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 0) = some d.aig_ptr := load_bmc_desc_u64 0 (by decide) 0 rfl hm
@[c0_load] public theorem load_bmc_desc_aig_len (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 8) = some d.aig_len := load_bmc_desc_u64 1 (by decide) 8 rfl hm
@[c0_load] public theorem load_bmc_desc_work_ptr (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 16) = some d.work_ptr := load_bmc_desc_u64 2 (by decide) 16 rfl hm
@[c0_load] public theorem load_bmc_desc_work_cap (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 24) = some d.work_cap := load_bmc_desc_u64 3 (by decide) 24 rfl hm
@[c0_load] public theorem load_bmc_desc_prop (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i32 (dp + 32) = some d.prop := load_bmc_desc_u32 0 (by decide) 32 rfl hm
@[c0_load] public theorem load_bmc_desc_k (hm : (bmcDescMem dp d ⋆ R) m) :
    loadVal m i32 (dp + 36) = some d.k := load_bmc_desc_u32 1 (by decide) 36 rfl hm

end BmcDescAccessors

/-! ## 3. `BmcCtxState` ↔ `Spec.BmcCtx` Bijection & Footprints -/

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
  rw [array64_eq_bytes_bmc bx b.u64s (by simp), array32_eq_bytes_bmc (bx + 32#64) b.u32s
    (by simp)]
  rw [← bytesMem_eq_bytes bx _ (by omega), ← bytesMem_eq_bytes (bx + 32#64) _ (by omega)]
  rw [h32, ← bytesMem_append]
  rw [bytesMem_eq_bytes bx _ (by simp [hl1, hl2])]
  have hby : bytesOf (t := i64) b.u64s ++ bytesOf (t := i32) b.u32s = (toBmcCtx b).toBytes := by
    simp only [BmcCtxState.u64s, BmcCtxState.u32s, bytesOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, toInt_i64_bmc, toInt_i32_bmc, hb8, hb4, Spec.BmcCtx.toBytes, toBmcCtx,
      List.append_assoc]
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

/-! ## 4. `@[c0_load]` / `@[c0_store]` Accessors for `BmcCtxState` -/

section BmcCtxAccessors
variable {bx : BitVec 64} {b : BmcCtxState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_bmc_u64 (i : Nat) (hi : i < 4) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i64 (bx + off) = some (b.u64s[i]'(by rw [bmcCtxState_u64s_len]; exact hi)) := by
  unfold bmcCtxMem at hm; rw [sep_assoc] at hm
  exact hoff ▸ loadVal_array64 (by rw [bmcCtxState_u64s_len]; exact hi) hm

private theorem load_bmc_u32 (i : Nat) (hi : i < 4) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (32 + 4 * i)) (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i32 (bx + off) = some (b.u32s[i]'(by rw [bmcCtxState_u32s_len]; exact hi)) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold bmcCtxMem at hm
  rw [sep_comm (array64 bx b.u64s), sep_assoc] at hm
  have hL := loadVal_array (t := i32) (by decide) (by rw [bmcCtxState_u32s_len]; exact hi) hm
  rw [hb4, ptr_add_ofNat_assoc, ← hoff] at hL
  exact hL

private theorem store_bmc_u64 (i : Nat) (hi : i < 4) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (bmcCtxMem bx b ⋆ R) m)
    (v : BitVec 64) (b' : BmcCtxState)
    (hb' : b'.u64s = b.u64s.set i v) (hb32 : b'.u32s = b.u32s) :
    storeOk m i64 (bx + off) ∧ (bmcCtxMem bx b' ⋆ R) (storeMem m i64 (bx + off) v) := by
  unfold bmcCtxMem at hm ⊢; rw [sep_assoc] at hm
  obtain ⟨hok, hm'⟩ := store_array64 v (by rw [bmcCtxState_u64s_len]; exact hi) hm
  refine ⟨hoff ▸ hok, ?_⟩
  rw [hb', hb32, sep_assoc]
  exact hoff ▸ hm'

private theorem store_bmc_u32 (i : Nat) (hi : i < 4) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (32 + 4 * i)) (hm : (bmcCtxMem bx b ⋆ R) m)
    (v : BitVec 32) (b' : BmcCtxState)
    (hb64 : b'.u64s = b.u64s) (hb' : b'.u32s = b.u32s.set i v) :
    storeOk m i32 (bx + off) ∧ (bmcCtxMem bx b' ⋆ R) (storeMem m i32 (bx + off) v) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold bmcCtxMem at hm ⊢
  rw [sep_comm (array64 bx b.u64s), sep_assoc] at hm
  obtain ⟨hok, hm'⟩ :=
    store_array (t := i32) v (by decide) (by rw [bmcCtxState_u32s_len]; exact hi) hm
  have hp : bx + 32#64 + BitVec.ofNat 64 (i32.bytes * i) = bx + off := by
    rw [hb4, ptr_add_ofNat_assoc, ← hoff]
  rw [hp] at hok hm'
  refine ⟨hok, ?_⟩
  rw [hb64, hb', sep_comm (array64 bx b.u64s), sep_assoc]
  exact hm'

@[c0_load] public theorem load_bmc_lm0 (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i64 bx = some b.lm0 := by
  have h := load_bmc_u64 0 (by decide) 0 rfl hm
  rwa [show bx + 0 = bx from BitVec.add_zero bx] at h
@[c0_load] public theorem load_bmc_lm0_off0 (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i64 (bx + 0) = some b.lm0 := load_bmc_u64 0 (by decide) 0 rfl hm
@[c0_load] public theorem load_bmc_lm1 (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i64 (bx + 8) = some b.lm1 := load_bmc_u64 1 (by decide) 8 rfl hm
@[c0_load] public theorem load_bmc_gate0 (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i64 (bx + 16) = some b.gate0 := load_bmc_u64 2 (by decide) 16 rfl hm
@[c0_load] public theorem load_bmc_out0 (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i64 (bx + 24) = some b.out0 := load_bmc_u64 3 (by decide) 24 rfl hm
@[c0_load] public theorem load_bmc_n_pi (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i32 (bx + 32) = some b.n_pi := load_bmc_u32 0 (by decide) 32 rfl hm
@[c0_load] public theorem load_bmc_blk (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i32 (bx + 36) = some b.blk := load_bmc_u32 1 (by decide) 36 rfl hm
@[c0_load] public theorem load_bmc_prop (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i32 (bx + 40) = some b.prop := load_bmc_u32 2 (by decide) 40 rfl hm
@[c0_load] public theorem load_bmc_k (hm : (bmcCtxMem bx b ⋆ R) m) :
    loadVal m i32 (bx + 44) = some b.k := load_bmc_u32 3 (by decide) 44 rfl hm

@[c0_store] public theorem store_bmc_lm0 (v : BitVec 64) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i64 bx ∧ (bmcCtxMem bx { b with lm0 := v } ⋆ R) (storeMem m i64 bx v) := by
  have h := store_bmc_u64 0 (by decide) 0 rfl hm v { b with lm0 := v } rfl rfl
  rwa [show bx + 0 = bx from BitVec.add_zero bx] at h
@[c0_store] public theorem store_bmc_lm0_off0 (v : BitVec 64) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i64 (bx + 0) ∧
      (bmcCtxMem bx { b with lm0 := v } ⋆ R) (storeMem m i64 (bx + 0) v) :=
  store_bmc_u64 0 (by decide) 0 rfl hm v { b with lm0 := v } rfl rfl
@[c0_store] public theorem store_bmc_lm1 (v : BitVec 64) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i64 (bx + 8) ∧
      (bmcCtxMem bx { b with lm1 := v } ⋆ R) (storeMem m i64 (bx + 8) v) :=
  store_bmc_u64 1 (by decide) 8 rfl hm v { b with lm1 := v } rfl rfl
@[c0_store] public theorem store_bmc_gate0 (v : BitVec 64) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i64 (bx + 16) ∧
      (bmcCtxMem bx { b with gate0 := v } ⋆ R) (storeMem m i64 (bx + 16) v) :=
  store_bmc_u64 2 (by decide) 16 rfl hm v { b with gate0 := v } rfl rfl
@[c0_store] public theorem store_bmc_out0 (v : BitVec 64) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i64 (bx + 24) ∧
      (bmcCtxMem bx { b with out0 := v } ⋆ R) (storeMem m i64 (bx + 24) v) :=
  store_bmc_u64 3 (by decide) 24 rfl hm v { b with out0 := v } rfl rfl
@[c0_store] public theorem store_bmc_n_pi (v : BitVec 32) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i32 (bx + 32) ∧
      (bmcCtxMem bx { b with n_pi := v } ⋆ R) (storeMem m i32 (bx + 32) v) :=
  store_bmc_u32 0 (by decide) 32 rfl hm v { b with n_pi := v } rfl rfl
@[c0_store] public theorem store_bmc_blk (v : BitVec 32) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i32 (bx + 36) ∧
      (bmcCtxMem bx { b with blk := v } ⋆ R) (storeMem m i32 (bx + 36) v) :=
  store_bmc_u32 1 (by decide) 36 rfl hm v { b with blk := v } rfl rfl
@[c0_store] public theorem store_bmc_prop (v : BitVec 32) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i32 (bx + 40) ∧
      (bmcCtxMem bx { b with prop := v } ⋆ R) (storeMem m i32 (bx + 40) v) :=
  store_bmc_u32 2 (by decide) 40 rfl hm v { b with prop := v } rfl rfl
@[c0_store] public theorem store_bmc_k (v : BitVec 32) (hm : (bmcCtxMem bx b ⋆ R) m) :
    storeOk m i32 (bx + 44) ∧
      (bmcCtxMem bx { b with k := v } ⋆ R) (storeMem m i32 (bx + 44) v) :=
  store_bmc_u32 3 (by decide) 44 rfl hm v { b with k := v } rfl rfl

end BmcCtxAccessors

end LeanQbe.T.Examples.Cec.Bmc.Proofs
